# Ordered array call windows

From the repository root run `sh tests/stress/windows/check.sh`. The script
compiles each input, reads its `.local` file, writes the discovered Lean
witness to a temporary directory and asks the kernel to check it. Each
`Verified.bytecode` is for the original ordered entry and the hand-assembled
runtime. The axiom guard permits exactly `[propext, Quot.sound]`.

| Input | Accepted execution | Rejected mutation |
| --- | --- | --- |
| Nested | Two calls of a parent with its own local call | Remove the nested landing pad or interleave site owners |
| Scalar | Return two new bindings over one suspended word | Drop one result at the site or omit it from `used` |
| Turn | Copy `i` bytes after two calls and again on loop exit | Redirect the back edge to the turn body |
| Mixed | Call one local reader before and after a remote update | The remote account remains an explicit deployment premise |

The script also runs the export driver with a stub optimizer. A stale
`Witness.local` must be cleared before the first candidate and again when
an oversized layout forces an offset redraw.

## Witness format

Use decimal numbers, one token per list, comma separators and `-` for an
empty list. Name the sidecar with the same stem as the runtime.

```
local root <fill>
local child <k> <start> <base> <count> <cursor> <link> <params> <quiet> <results> <nrows>
<exactly nrows OrderedText graph rows>
local site <k> <owner> <turns> <pc> <back> <skip> <steps> <limit> <params> <results> <pairs> <used>
```

Child indices start at zero. Parents precede children. Sites follow all
children in owner groups, first `root` and then increasing child IDs.
Within a group use source order. A child owner must precede the callee.
Include every caller result in `used`.

A turn path lists enclosing head index IDs from outermost to innermost.
Count whole steps from the beginning of that sequence, excluding
the initial zero fill and the final turn transfer. Use `caller:child` pairs.
The first interval determines the body. Every site must match it. A parent
with its own calls maps the fill index to a stable length slot distinct from
link, arguments and suspended words. The link is above the arguments on
entry and above the results at the return jump.

Local sites inside turns use a fixed cursor and a straight back edge.
A nested allocation is one complete step. Keep its interior inline. Calls
in other accounts use the existing array frames and deployment premises.
