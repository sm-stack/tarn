# Yul verbatim fragments

`adder fragment` emits a stack operation for standalone Yul.
The independent Rust lifter checks the emitted arithmetic.
There is no Lean bytecode theorem for this path.

Use [packaging](packaging.md) for a separately deployed verified
runtime. Its proof describes a call from an initial machine.
Embedding bytes inside another program changes that initial state
and the continuation after the computation.

## Commands

[main.rs](../../src/main.rs) exposes three operations.

```text
adder fragment <graph> <outdir> <name> [search]
adder inline <ir.yul> <function-prefix> <fragment.hex> <out.yul>
adder yul <in.yul> <out.hex>
```

The first writes `<name>.frag.hex` and a wrapper `<name>.yul`.
Check both the diagnostic and the output files. A layout failure
can report that nothing was emitted.
Use a clean output directory to avoid reading an older fragment.

The second replaces one function body in Yul IR.
The third invokes solc on standalone Yul.
Select the expected compiler with `SOLC` and record its version.

## Stack interface

The fragment consumes its declared arguments with the first on top.
It leaves the results in their place with the last output on top.
Stack entries below the input window belong to the caller.
The declared input and output counts determine the Yul builtin name.

A fragment cannot rely on an absolute program counter.
The surrounding compiler can move or duplicate the block.
The straight arithmetic path needs no jumps or scratch memory.
A complete RETURN or REVERT would terminate the surrounding invocation.

## Independent check

1. Read a total graph and its input offsets.
2. Lower its arithmetic and request a fragment layout.
3. Lift the emitted instructions using the declared inputs and modulus.
4. Compare the lifted result to the graph outputs.
5. Serialize the fragment and wrapper.

Keep [lift.rs](../../src/lift.rs) independent from the emitter.
A successful lift checks this fragment within the supported subset.
It supplies no evidence about surrounding Solidity control flow.

## Wrapper

[yul.rs](../../src/yul.rs) creates a runtime object.
It reads inputs with `calldataload` at the graph offsets.
One verbatim invocation binds the outputs.
The wrapper stores each word at its consecutive memory offset and
returns the result range.

The wrapper's calldata loads and stores lie outside the fragment.
Check the offsets independently against the intended wire format.
A raw load alone performs no selector or length validation.

## Replacing a function

`inline` matches a function name by prefix and requires a return list.
Use a unique prefix. Preserve argument and result order.
The implementation finds the closing brace by counting braces.
Review the generated IR, including braces in comments.

Solidity inline assembly does not provide the standalone Yul builtin.
The IR workflow therefore introduces a separate compilation step.
Review the final runtime after optimization, including duplicated
copies at multiple call sites and the total code size.

## Integration checks

Compare the original implementation and rewritten caller with the same
inputs. Include edge words, repeated calls and surrounding computations
that keep values live across the fragment. Inspect final code length,
opcode traces and gas on the intended fork.

A performance result depends on the number of call sites and the
caller layout. A locally cheaper fragment can increase code deposit.
State those assumptions with any reported savings.
