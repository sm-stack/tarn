/-
Reads an ordinary Lean function as a kernel.

`plain_kernel f`, for a function `f` of numbers that returns a number, a
list of numbers or an `Outcome`, declares

    f.read     the modulus and the body, as the reader found them
    f.expr     the body as bindings, requirements and what it returns
               (`Expr.lean`), its parameters the calldata words at 4, 36, …,
               after the call itself if the function takes it first
    f.link     that body is the function, with the
               modulus the function's field arithmetic names
    f.kernel   the kernel its nodes are, of `Kernel.lean`
    f.ordered  those nodes read only earlier nodes
    f.denote   `f.kernel.denote cd = f (cd 4) (cd 36) …`, or for a function
               that returns an `Outcome`,
    f.outcome  `f.kernel.outcome cd = f (cd 4) (cd 36) …`

so that a theorem about `f.kernel`'s bytecode becomes one about `f`.

A function marked `@[plain_fn]`, of numbers, that returns a number or a
tuple of numbers, is kept a function of the kernel where `f` or another
such function calls it: its body is read once, on its own, and each use is
a call. Its arguments and its results are words. `f` then gets a second
kernel, `f.placed.kernel` with `f.placed.denote` or `f.placed.outcome`,
where every function is written out where it is called, as with no mark:
both theorems state `f`, so which kernel the bytes were laid out from does
not show in what is proved of them. The optimizer lays out both and keeps
the cheaper. `plain_kernel f called` declares the first alone, for a
function whose second kernel is not wanted: reading that one costs what a
kernel of its size costs, which may be many times the first. A loop inside
a loop is written as a loop in a function that
the outer loop's body calls.

The function is written with the operations of `Plain.lean`, `let`, and
anything Lean can work out while the function is read: other functions,
pairs and structures of numbers and `match` on them, lists of constants
and what walks them (`List.foldl`). The reader follows the function as
Lean would evaluate it, with the numbers it does not know (the parameters,
and what an operation leaves from them) standing for themselves. Each
number that gets a name (a `let`, an argument of a function, a component
of a pair) becomes one binding of the body, in the order it is met. A
`match` or a recursion on a number that is not known then is refused, as is
a number of 2^256 or more: a word cannot hold it. A kernel has one modulus:
`fadd` and the like are modulo p, `Mod.add m` and the like modulo the `m`
they name. Other moduli use word operations, as does array arithmetic.

`iterate n init step` on a number `n` not known as the function is read is
a loop of the kernel. Its step is read once, as a body of its own, and what
the step takes from outside the loop is listed for the kernel to carry in
its state. The kernel keeps a component of the state as a residue where it
is field arithmetic from the start and after each turn, and as the word it
is anywhere else; what is taken from outside it keeps as a residue where
the step gives it to field arithmetic alone, and else as a word. On a
number of turns that is known, `iterate` is written out like any recursion.

A function may take the call first, `cd : Call`: then `cd o` is a calldata
word at an offset that may be computed, `dataSize cd` and `callValue cd`
are the call's two numbers, `keccakOf cd [(a, start, len), ...]` is the hash
of bytes of words, and `keccak cd [a, b]` is the hash of two words
(or of one).

A function that returns `May (List Nat)` is written with `do`: `throw`
raises the bytes of a revert, and its theorem is `f.outcome`, of
`Outcome.of (f (cd 4) …)`. It is read as a `Dp` (`Do.lean`: `f.body`, with
`f.fits`, that it passes, and `f.expr` the body made of it): `if c then
throw data` and `unless c do throw data` are requirements, an `if` that
assigns or raises on a side is joined before what follows it, which is
read once, and Nat's `+`, `*` and `-` on numbers not known are the word's
operations where the requirements before them bound what they take; where
none does the reader refuses, with the operation. A test is `<`, `≤`, `>`,
`≥`, `=` or `≠` of two numbers, and `¬`, `∨`, `∧` of tests. A helper
may return a word or a tuple by cases. A pure choice of words by comparison
is `choose` of `weq` or `wlt`. The link is by unfolding or, where a helper leaves
a bind around a loop or choice, by the equations in `inlineLink`.

A function of that kind that keeps an `Array Nat` is read as an `Ap`
(`DoArr.lean`: `f.body` with `f.fns`, its functions, and `f.checked`),
and its theorem is `f.outcome` by `arr_plain` (`ArrPlain.lean`). An array
is made by `Array.replicate n 0`, which the code's checker follows only
after `if n ≥ 2 ^ 32 then throw []`, read by `a[i]!` and `a.size`,
written by `a := a.set! i v`, and hashed by
`keccakBytes cd (arrBytes a 0 a.size 32)`; it may be a state of a `for`,
and an argument and a result of a `@[plain_fn]` function. A closed
literal array is read by value and shared within its scope. It has
no mutable state to carry. A literal with runtime fields is built by
writes to a fresh array. A call to `Array.replicate` remains a fresh
allocation even at constant arguments. A wide loop may drop captures
unused by both the turn and the rest of the program. For these entries
`f.beforeThin` is the scheduled body, `f.body` is `Ap.thin f.beforeThin`,
and `Ap.thin_sound` connects their runs.
A `for` over `[0:8]`, its count written out, is read like one over
`[0:n]`. A range `[a:n]` takes `n - a` turns (truncated subtraction).
An early return carries an option tag and a fixed number of payload words.
A branch or turn may allocate. For one-sided loops and temporary rows
the reader can give the kernel a different schedule, with a separate
proof relating its run to the direct reading. A failing loop must
be unconditional after scheduling.
Not read of such a function: field arithmetic,
Nat arithmetic without a word bound, a `throw` in a kept function,
a call in a side of an `if`, an array a function takes and does not return, and
`plain_kernel f called`. A `throw` in a turn of a `for`, under its
`if`s or not, is a requirement of the turn's body, asked under the
tests around it, and the kernel asks that the loop ran (`DoArr.lean`).
An array loop with no assignments has state `PUnit`. It gives no results,
so a projection of a carried word names the loop for that requirement.

`adder_do` supplies a Core loop and explicit state. The state is what the body
assigns; an `if` in the body joins; `i` is the count less the turns left,
and `n - i` the turns left. A body with `break` or `throw` is read as a
`fore` (`Do.lean`): each is an end of the turn under the `if`s around it,
and where one side of an `if` ends the turn and the other goes on, what
follows the `if` is read as that side's. An `if` with a call on each side
is two calls and a choice of what they give. Nested ranges use separate
frames. A pure loop's Boolean fields become words by `loopId_link`.

A function marked `plain_fn` that loops a count given it, where every
place it is called gives a count with a bound the reader knows (a mask, a
remainder, a number written less such a one; at most `uptoMost`), is
declared once more by cases of the count, each case the loop written out
(`g.upto<n>`, and `g.upto<n>.same` by `upto_eq` while the count is within
the bound), and what calls it once more with that one in its place
(`f.upto`, the condition discharged at each call by `plain_bound`):
`plain_kernel f placing` declares the kernel read from it, stating `f`.
Not so read: a loop in the function's own body whose count has a bound,
and a function that returns more than a number.

Nothing here is trusted: what it declares, Lean's kernel checks. It enters a
`let`, a function and the arm of a `match` without substituting into them,
and keeps an argument that is a function, or the rest of a body that may
revert, as it is written until it is used. So its work grows with what it
reads and not with its square.

Base supports Reify and Transform. Program emits the original literals,
Link proves the source equations and Driver checks the pure ApPass rewrites
and installs the commands. Import this facade for the complete reader API.
-/
import Adder.Surface.Read.Driver
