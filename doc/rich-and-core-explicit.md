# The rich and the core explicit model

An explicit model is a Clafer model that the compiler does not transform any further:
compiled again, it prints itself. Clafer has two explicit models, both fixpoints:

| | `clafer -m clafer` | `clafer -m clafer --core` |
|---|---|---|
| name | rich explicit model | explicit core model |
| keeps | the modeling intent: enumerations, initializers, behavioral patterns, transitions | the core language only |
| for | reading, editing, storing, diffing; what the backends read (see [the roles](#the-roles-of-the-two-models)) | the meaning: explaining each construct, and the oracle for the backends |
| IR | the IR as resolved; `-m json` prints it | the IR after `lowerToCore`; `-m json --core` prints it |
| file | `model.des.cfr`, first line `//# OPTIONS --explicit` | `model.core.cfr`, first line `//# OPTIONS --explicit --core` |

Each file declares its options in its first line, so it compiles to itself without options on
the command line: `clafer -m clafer model.core.cfr` prints the core again.

Up to Clafer 0.5.8 there was one explicit model, in which everything that is not a default was
desugared: enumerations became clafers, initializers constraints, and behavioral patterns and
transitions LTL formulas. It showed what the backends solve, but the modeling intent was lost,
and the model was hard to read and to map back to what was written: for example,
`never p between q and r` was `G (((q && no r) && F r) => (no p U r))`.

## The roles of the two models

Decided for 0.6.0 (gsdlab/clafer-semantics#200; the design is in clafer-tools'
`design/explicit-core.md`):

- **The rich explicit model is what the backends read.** Each backend lowers it to what it
  encodes best: the backends' capabilities are not nested (Choco-solver has no temporal logic, Alloy
  bounds the traces, SMV is finite-state), so no single lowered level suits all of them, and
  a core lowered for one backend would take from the others the constructs they encode
  natively, e.g., enumerations and finality. There are no lowering profiles: a backend that
  has no native encoding of a construct uses that construct's lowering.
- **The explicit core model is the full lowering, for explaining the meaning.** Every
  construct whose meaning Clafer defines is replaced by its definition, written in a
  vocabulary whose meaning the reader already knows ([below](#the-principle-of-the-core)). It
  is also the oracle: for any backend, the rich and the core model of a model must give the
  same instances, traces and counterexamples, and a second implementation of the lowering (the
  planned Java frontend) must print the same core.
- **The origin is for tracing, not for recovering the intent.** It maps the core back to the
  rich construct and its position, for messages, unsat cores and the IDE.

The backends of the Haskell compiler still get the core IR (see [the pipeline](#the-pipeline)),
which is correct, since the core is a subset of the rich language; the Java toolchain
reads the rich model.

## The principle of the core

"Lower everything that can be lowered" has no useful end: `a => b` is `!a || b`, and
`once p` is `true since p`. The semantics does lower that far: `Formula.lower`
(gsdlab/clafer-semantics, `Clafer/Behavioral/Lowering.lean`) leaves only `not`, `and`, `or`,
`next`, `eventually`, `always`, `strongUntil`, `weakUntil`, `previous`, `since` and the
quantifiers, with a lifetime guard on every temporal operator, which is a normal form for
proofs. Printed as Clafer it would explain nothing about Clafer: those rewrites are
equivalences of the logic, not definitions of Clafer. So the core follows the semantics in
*which constructs are lowered*, not operator by operator, by a criterion with two parts.

**1. The vocabulary of the core is fixed in advance.** It is the formalisms on which the
Clafer papers and the formalization build, whose meaning a reader is assumed to know:

- **Structure, as in class and feature modeling:**
  - clafers with containment and inheritance
  - multiplicities (as in UML)
  - group cardinalities (as in cardinality-based feature models)
  - set and bag references (unique and non-unique association ends)

  These are the primitives of the structural semantics (`Reference.set` and `.bag`,
  `Multiplicity`, `GroupCard`).
- **Relational first-order logic with arithmetic, as in Alloy:**
  - navigation and the set operators
  - membership and the comparisons
  - all the connectives: `!`, `&&`, `||`, `=>`, `<=>`, `xor`, `if then else`
  - the quantifiers, over variables (`all x : X | p`) and over a set (`some x`, `no x`,
    `lone x`, `one x`), and `let`
  - `#`, `sum`, `product`, `min`, `max`
- **Linear temporal logic with past, as in Alloy 6 and nuXmv:** `F`, `G`, `X`, `U`, `W`,
  `previous`, `once`, `historically`, `since`, `triggered`.
- **One evaluation rule:** a constraint holds for each instance of its context, and its
  temporal operators range over the lifetime of that instance. It is stated once, as the
  meaning of the core, not lowered at each operator.

In the formalization this is the level of `Formula` (`Clafer/Behavioral/Formula.lean`),
without `initially` and `finally`, over the structural core.

**2. Every construct outside the vocabulary is lowered into it, and nothing inside it is.**
- A construct outside the vocabulary is specific to Clafer: its meaning is defined in terms
  of the vocabulary, the core replaces it with that definition, and so the core explains it.
- A construct that the literature defines as an abbreviation for formulas of the logic is
  outside, even when it is standard. Dwyer's patterns are LTL templates. Enumerations are
  an abstract clafer with `1..1` literal clafers, as Alloy defines its `enum` too.

The criterion decides each construct:

| Construct | In the core | Why |
|---|---|---|
| `enum Color = red \| green` | no: an abstract clafer and a clafer for each literal | an abbreviation for clafers |
| `final x`, `finalref x`, `finaltarget x` | no: constraints in `x` with `X` and `previous`, e.g., `[ all c : this \| X (c in parent.x) ]` and `[ all c : this \| previous (some parent) => previous (c in parent.x) ]` for the instances of a final `x` | stability over a lifetime, defined with the temporal operators |
| `initial x` | no: `[ ((some this) && (!(previous (some this)))) => (some this.x) ]` in the parent, `[ (!(previous (some root))) => (some x) ]` at the top level | defined with `initially` |
| the multiplicity of a top-level abstract clafer, e.g., `abstract Tools 3..6` | no: `[ (#Tools >= 3) && (#Tools <= 6) ]` next to it, and `abstract Tools 0..*` | a global count over all the instances of its subclafers, defined with a constraint |
| the multiplicity of a nested abstract clafer | yes, see [below](#the-anchors-and-the-abstract-multiplicities) | an ordinary multiplicity, counted over the instances of its subclafers |
| `initially p`, `finally p` | no: guards on the birth and the death of the instance, see [below](#the-anchors-and-the-abstract-multiplicities) | anchored to the lifetime of an instance |
| behavioral patterns, e.g., `never p between q and r` | no: their LTL formula | LTL templates |
| transitions, e.g., `on --> off` | no: their LTL formula | as the patterns |
| `x -> T = e` | no: `[ some x => x.dref = e ]` in the parent | defined with a constraint |
| `x -> T := e`, in a static model, per instance with a value without temporal operators, of a collection, or at time zero | no: a constraint, with `initially` in a temporal model | as `=` |
| `x -> T := e`, per instance, with a value with temporal operators | no: `[ all c : this.x \| (not previous (c in this.x)) => (c.dref = e) ]` in the parent | defined with the past-time operator `previous` |
| concrete multiplicities, group cardinalities, set and bag references | yes | the structural vocabulary |
| the connectives, quantifiers, temporal and past-time operators | yes | the logic of the vocabulary |

The last row was the one exception until 0.6.0. The value of such an initializer is evaluated
in the parent's context, when the instance appears (gsdlab/clafer#123). The core can write
`initially` only in the context of `x`, where the temporal operators of the value would mean
something else, and in the context of the parent, "the instance appears now" needs a
past-time operator: `not previous (c in this.x)`. Since Clafer has the past-time operators
(gsdlab/clafer#127), the `:=` is lowered to that constraint in the parent, which holds in every
state of the parent, so the core has no rich construct left (gsdlab/clafer#126). The past-time
operators themselves are core operators: `previous`, `once`, `historically`, `since` and
`triggered` (see the cheat sheet).

The defaults have a single obvious expansion, and both explicit models write them out, so the
rich explicit model loses no intent by them: the keyword multiplicities (`?`, `*`, `+`) and
group cardinalities (`xor`, `or`, `mux`, `opt`), the completion of paths (`x` is `this.x` or
`parent.x`), the automatic `dref`, `: integer` for `-> integer`, `-> 1` for `-> integer = 1`,
and the keywords `eventually`, `globally`, `next`, `until` and `weakuntil` for `F`, `G`, `X`,
`U` and `W`.

### When the core is finished

The criterion makes it checkable:

- the core has no construct outside the vocabulary;
- every rich construct has its lowering here and a theorem in the semantics that defines its
  meaning, e.g., `expandAnchors_agrees`, `Modifiers.stable_iff_adjacent`,
  `Initializers.expansion_agrees`, `Chain.expand_agrees` and
  `AbstractMultiplicity.valid_iff_global`;
- lowering a core model changes nothing.

A new construct is then either inside the vocabulary, a primitive with its own meaning in
the semantics, or outside it, with its lowering and the theorem.

### The anchors and the abstract multiplicities

**The anchors `initially p` and `finally p` are lowered,** since they are outside the
vocabulary: they anchor `p` to the lifetime of the context instance, not to the start of the
trace. The core writes them with the birth and the death of the instance, as the semantics
does (`expandAnchors`, with `birth` and `death`: the instance is present now and was not in
the previous state, or will not be in the next one):

- `initially p` is `((some this) && (!(previous (some this)))) => p`;
- `finally p` is `((some this) && (X (no this))) => p`.

`previous` and `X` look within the lifetime of the parent, so the birth of an instance whose
parent is born with it is its first state, and its death with the parent's is its last. `this`
is the context instance while it exists and empty otherwise, so `some this` is its presence,
and no quantifier has to capture it. The birth needs the presence: under `X`, the anchor is
evaluated in later states, where the instance may be gone, and `!(previous (some this))` alone
would hold in the second state of an absence, a birth that did not happen
(gsdlab/clafer-semantics#200, `nested_initially_requires_current_presence`).

**An anchor has the sign of its place.** In the semantics, a negation goes into the anchor:
`!(initially p)` is `initially !p`, which holds wherever the instance is not born
(`Formula.denote`, `negation_at_inactive_root_birth`). So a positive anchor is `birth => p`, and
a negative one `birth && p`, whose negation is `birth => !p`: `[ !(initially b) ]` is
`[ !(((some this) && (!(previous (some this)))) && (some this.b)) ]`. The sign changes under `!`, on the left of `=>` and in the body
of `no x : X |`, and stays under the other connectives, the temporal operators and `all` and
`some`. The operands of `<=>`, `xor` and `if then else` have both signs, so these are written
out with `=>`, `&&` and `||` when they have an anchor, e.g., `a <=> b` as
`(a => b) && (b => a)`, and `!(some x)` written out as `no x`, as the compiler reads it. The
bodies of `one` and `lone` count their witnesses classically, and an `if then else` that is a
value, e.g. `n = (if initially c then 1 else 2)`, is a term, not a formula: their anchors are
positive guards, under classical negation (test model `tmp_anchor_signs`).

At the top level, the context is the root, which lives in every state, so its only birth is
the first state of the trace, as in the semantics (`Trace.Starts`, `root_live`):

- `initially p` at the top level is `(!(previous (some root))) => p`;
- `finally p` at the top level is `((some root) && (X (no root))) => p`, which holds
  vacuously, since the root never dies (`Trace.Ends` has no end for a permanent life).

The temporal Alloy generator wrote the anchors in the same way before (`(not before this in
alive_x) implies p`), and Alloy checks the top-level forms equivalent: each implies the other
on every trace. `initial x` and the initializers are lowered through the anchors, so the
explicit core has no `initially` or `finally`.

**The core keeps the truth of an anchor, not its definedness.** An anchor reads its body only
at the birth or the death, so `[ initially ((1 / x) = 1) ]` divides by `x` in that state alone.
Its lowering, `[ (!(previous (some root))) => ((1 / x) = 1) ]`, is the same text as that
implication written by hand, which reads `1 / x` in every state: in a semantics where a term
can be undefined, as in the strict domain of the formalization
(`Clafer/Behavioral/PartialLowering.lean`), the first is defined on a trace where `x` is `0`
after the first state and the second is not. Both hold on the same traces, which is what the
core preserves and what the backends solve, but a reader of the core cannot tell the two
apart (gsdlab/clafer-semantics#200). **Definedness is a property of the rich model:** a checker of
definedness reads the rich explicit model, which keeps `initially` and `finally` as written, as
the semantics computes the domain from the source formula, before the lowering
(`Formula.checkedCore`, `domainFormula`). Clafer does not check definedness itself.

**The multiplicity of a nested abstract clafer stays in the core,** since it is inside the
vocabulary. It is an ordinary per-parent multiplicity, counted over the instances of all its
subclafers, as a UML property typed by an abstract class counts the instances of all its
subclasses. The semantics shows it (`AbstractMultiplicity.nested`, `valid_iff_global`):
structural validity already enforces a nested abstract bound, and only the top-level one adds
an obligation, so only that one is lowered, to the global `#` constraint. The backends of this
compiler read the multiplicity of each clafer as the number of its own instances, so they get
the nested bound as a constraint too, `#this.Rack` in the parent.

**The unused abstract clafers stay.** Both explicit models represent the model as written, so
the optimizer neither removes an abstract clafer that nothing needs nor changes its
multiplicity: the written multiplicity is the only one of an abstract clafer in the IR, as the
semantics' `authoredMultiplicity` is, and the explicit models and the JSON output keep it.
Removing such a clafer and giving it no instances are optimizations for solving, the backends'
choice. The Alloy and Choco-solver outputs leave out the abstract clafers that nothing needs, unless
`-k` keeps them (`Optimizer.removeUnusedAbstracts`). An Alloy abstract signature without
extensions has atoms of its own, so the Alloy backend gives an abstract clafer that nothing
extends no instances (`Optimizer.zeroUnusedAbstracts`), while chocosolver's abstract clafers
have only the instances of their subclafers.

## The pipeline

```
model.cfr ── parse, desugar the defaults, resolve ──▶ IR (rich) ──▶ -m clafer, -m json
                                                       │
                                               lowerToCore (Core.hs)
                                                       │
                                                       ▼
                                                   IR (core) ──▶ -m clafer --core, -m json --core
                                                       │
                                     ┌─────────────────┼─────────────────┐
                                     ▼                 ▼                 ▼
                               static Alloy      temporal Alloy        Choco-solver
```

In this compiler every backend gets the core, so the explicit core model is what they solve,
with the bounds of the nested abstract clafers as constraints and, for Alloy, no instances of
an abstract clafer that nothing extends (the Java toolchain will read the rich model instead, see
[the roles](#the-roles-of-the-two-models)), and the meaning of each rich construct has a single
definition: its lowering, in
`Language.Clafer.Intermediate.Core` (and `Initializers` for the initializers). The backends
interpret only the constructs that remain in the core.

A backend may still use a rich form when it generates better code from it, as long as it
agrees with the lowering, which can be checked by comparing the instances, traces and
counterexamples of the two levels. The core IR keeps the trace back to the rich construct:
every clafer and constraint that a lowering made has its `origin` (`_cOrigin`, `_eOrigin`: the
construct and its position), also without `--record-provenance`, which only prints it. The
origin names the construct, not its arguments, so a backend that needs those reads the rich IR,
which `generate` has next to the core. The temporal Alloy generator does this twice: it declares
the relations of the clafers that are final with all their ancestors in the rich IR without
`var` (`staticClafers` in `Finality`), which the core constraints of the finality modifiers
allow, and it encodes the literals of an enumeration as constants (`enumLiterals` in `Core`):
a `one sig` without a parent relation, whose finality constraints, which hold trivially, it
leaves out by their origin. Static Alloy and Choco-solver use the core alone. The scopes of all the
backends are computed from the rich IR: the multiplicities of the abstract clafers, the set
references and the counting constraints as written. Other backends could
do the same, e.g., an SMV backend for the patterns or a state machine view for the transitions.

Consumers outside the compiler read either level:
- The JSON output of the rich IR (`-m json`) has the operators of the rich constructs, the
  initializers and the `_enum` modifier. A consumer that does not read them uses
  `-m json --core`.
- chocosolver reads both explicit models of a static model and lowers the rich one with its own
  port of this lowering (`ToCore`), which prints the same core; it refuses temporal models.

## The rich constructs and their lowering

### Enumerations

`enum Color = red | green` is an abstract clafer with a concrete clafer `1..1` for each
literal, marked as an enumeration (`_enum` in the modifiers of the IR). The rich explicit
model prints the enumeration; the core prints the clafers:

```
enum Color = red | green                  // rich
abstract 0..* Color 0..* {}               // core
0..* red : Color 1..1 {}
0..* green : Color 1..1 {}
```

In a temporal model, the enumeration and its literals are final, in both.

### Initializers

`x -> T = e` and `x -> T := e` are an element of `x` in the IR (`IEInitializer`), with the
equation `x.dref = e` in the context of the parent of `x`. The rich explicit model prints
them after the multiplicity, with the clock of every `:=` (gsdlab/clafer-semantics#194), e.g.,
`0..* x -> int 0..1 := each this.A__y.dref + 1 {` and `0..* xs -> int 0..* := together 1 ++ 2 {}`,
so that its meaning does not depend on the multiplicity; an abstract clafer always has its
multiplicity, `0..*` when none was written. The core:

- `=`, and `:=` in a static model: `[ some x => x.dref = e ]` in the parent.
- `:= each e` of a concrete clafer with more than one instance under a parent, in a static
  model: `[ all c : this.xs | c.dref = e ]` in the parent, one equation for each instance,
  which `xs.dref = e` is not (`:= each 1, 2` has no instance, while two instances satisfy
  `xs.dref = 1, 2` together).
- `:=` of each instance, in a temporal model: `[ initially (this.dref = e') ]` in `x`, where
  `e'` is `e` with `this.parent` for `this`, which the core writes with the birth of the
  instance, `[ ((some this) && (!(previous (some this)))) => (this.dref = e') ]` (see
  [the anchors](#the-anchors-and-the-abstract-multiplicities)), and so the `initially` of the
  next one.
- `:=` of a set of instances (`xs -> T * := e`, gsdlab/clafer-semantics#170):
  `[ initially (some xs => xs.dref = e) ]` in the parent, also when `e` has temporal
  operators, since the parent is the context of `e`; for a top-level abstract clafer with `*`,
  `[ initially (some X => X.dref = e) ]` at the top level (time zero).
- `:=` of each instance, in a temporal model, when `e` has temporal operators:
  `[ all c : this.x | (not previous (c in this.x)) => (c.dref = e) ]` in the parent, with a
  name for `c` that no clafer has (`x_1`): each instance that appears, i.e., that was not an
  instance of `x` under the parent in the previous state, has the value of `e` in the
  parent's context then. The temporal Alloy output of `tmp_initialValue07` is equivalent to the
  interpretation of `:=` by the temporal Alloy generator of 0.5.8, which Alloy checks.

So the rich explicit model keeps every `=` and `:=` as written, and the core has none (test
case `CoreInitializers`). See
[initial-value.md](initial-value.md) for the meaning.

The clock is written because, without it, a written `*` or `0..*` made `:=` a set initializer
(gsdlab/clafer-semantics#170). The rich explicit model then had to leave out the multiplicity of
an abstract clafer with a per-instance `:=`, so its meaning depended on a missing token.

### Temporal modifiers

`final`, `finalref` and `finaltarget` (gsdlab/clafer-semantics#192,
`Language.Clafer.Intermediate.Finality`) each keep a set from one state to the next while the
parent exists, without additions (`previous`) and without losses (`X`). The constraints are in
the context of the clafer, where a quantifier captures the instance, since `this` is empty in a
state in which the instance does not exist. The temporal Alloy output of the test models is
equivalent to the one of 0.5.8 (Alloy, up to 10 states).

`initial x` is `[ initially (some this.x) ]` in the parent (gsdlab/clafer-semantics#195): the
parent has an `x` in the first state of each of its lifetimes. At the top level, the model has
an `x` at the start of the trace. The core writes it with the birth of the parent,
`[ ((some this) && (!(previous (some this)))) => (some this.x) ]`, and `[ (!(previous (some root))) => (some x) ]`
at the top level. The temporal Alloy output is equivalent to the one of 0.5.8.

### Behavioral patterns

The patterns of Dwyer et al. (Patterns in Property Specifications for Finite-State
Verification, ICSE 1999), `never`, `sometime`, `lonce`, `always`, `s must precede p` and
`s must follow p`, in the scopes globally, `before r`, `after q`, `between q and r` and
`after q until r`, are operators of the IR, e.g., `never between` with the arguments
`p`, `q`, `r`. The core is their LTL formula.

The patterns and transitions in the rich and the core explicit model of a constraint:

```
[never (some p) between (some q) and (some r)]
[G ((((some q) && (no r)) && (F (some r))) => ((no p) U (some r)))]

[(some this.on) --> (some this.off) --> (some this.on)]
[(some this.on) => (X ((some this.off) && (X (some this.on))))]
```

### Transitions

`a --> b`, `a -[g]-> b`, `a -->> b` and `a -[g]->> b`, and the transition of a clafer
(`on --> off`, which is `[ this --> off ]` in `on`), are operators of the IR; a chain
`a --> b --> c` is a sequence. The core is their LTL formula: `a --> b` is `a => X b`,
`a --> b --> c` is `a => X (b && X c)`, and `a -->> b` is `a => ((this && a) U b)`.

## Provenance

With `--record-provenance`, the explicit core model shows where each lowered construct comes
from: a comment after each clafer and constraint that a lowering made names the rich construct
and its position, `file:line:column` as in the messages, so that tools can find it; the line is
the one in its file, also in a model with imports. The file is its name only, without the
folders, which depend on where the compiler runs.

```
[((#Tools) >= 1) && ((#Tools) <= 3)] // abstract 1..3, model.cfr:2:1
abstract 0..* Color 0..* {} // enum, model.cfr:1:1
0..* a 0..1 {
  0..* b 0..1 {
    [all b_1 : this | X (b_1 in this.parent.b)] // final, model.cfr:5:5
  }
}
0..* x -> int 1..1 {
  [((some this) && (!(previous (some this)))) => (this.dref = 1)] // :=, model.cfr:6:1
}
```

The construct is named by its syntax as written, its keywords without their arguments:
`enum`, `=`, `:=`, `:= each`, `:= together`, `initial`, `final`, `finalref`, `finaltarget`, the
multiplicity of an abstract clafer (e.g., `abstract 1..3` for `abstract Tools 1..3`), the
transitions `-->`, `-[]->`, `-->>` and `-[]->>` (the guard left out), and the patterns with
their scopes (e.g., `never before` for `never p before r`, and `must precede between and` for
`s must precede p between q and r`). The IR records the
origin (`_cOrigin` of a clafer, `_eOrigin` of a constraint, with the position in the file, in
`-m json --core`). The flag is off by default: the comments are for reading the core against
the model, and the core without them is what the backends get. A comment does not change the
model, so the core with comments compiles to the same core: the positive suite checks it without
the comments, and keeps the cores with them as regressions (`*.core.cfr.reg`), for review.

## Checks

- Each rich and each core explicit model of the test models compiles to itself (the positive
  suite validates both, `-m clafer` and `-m clafer --core`), and both are regressions,
  `test/regression/*.des.cfr.reg` and `*.core.cfr.reg`, so a change of a lowering shows in the
  core directly. The models with `real` and `double` are among them: both explicit models
  print them, although no backend solves them (test case `RealsPrinted`), a double literal
  with its exponent, e.g., `1.2e2`, as its token requires. The scope file has no ranges for
  them, since no backend uses one.
- The core of each rich explicit model is the core of the model (check 2): for each test model
  `P.cfr`, `clafer -m clafer --core P.des.cfr` gives `P.core.cfr` without the provenance
  comments, which have positions of `P.des.cfr` there (`test/check-rich-to-core.sh`, in the
  positive suite).
- Both explicit models print the quantifiers over a set as written, `some x`, `no x`,
  `lone x`, `one x`, never as the size of the set (`(#x) >= 1`, which 0.5.7 and 0.5.8
  printed). They are quantifiers of the vocabulary, so the core keeps them, and nothing inside
  the vocabulary is rewritten; a backend can also answer `some x` from one element of `x`,
  without counting. Read back, it is the same quantifier, so the lowering of the rich model, e.g., `no x` for
  the negation of `some x` in a pattern, is the lowering of the model.
- Before 0.6.0 lowered the temporal modifiers and the multiplicities of abstract clafers, the
  core of each test model was the explicit model that Clafer 0.5.8, which desugared everything,
  printed for it, except for a `:=` whose value has temporal operators (`tmp_initialValue07`),
  which 0.5.8 kept and 0.6.0 lowers with `previous`.
- The pattern expansions are verified: for every pattern and scope, nuXmv checks that the
  formula of the core is equivalent, on all traces, to a reference written from the
  definition of the pattern with past-time operators. All 30 pairs of pattern and scope are
  equivalent ([`test/patterns/check-patterns.py`](../test/patterns/check-patterns.py)); for
  example, `never p before r` is `F r => (no p U r)` in the core, and its reference is
  `F r -> G (!(O r) -> !p)`: if r occurs, no p before its first occurrence. Each reference is
  also written as a Clafer constraint with the past-time operators, compiled, and checked
  equivalent to itself, and the encoding of the past-time operators in the temporal Alloy
  output is proved against a definition of each operator by recursion on the states (also in
  Alloy, bounded: [`test/patterns/past-encoding.als`](../test/patterns/past-encoding.als)).
- `RichAndCoreExplicit` and `CoreInitializers` (test-suite) check the rich constructs in both
  models.

## The print of the core

The explicit core is compared as text. A second lowering, chocosolver's `ToCore` today and the
Java frontend's later, must print the core that `Core.hs` prints, character for character, with
the provenance comments. These rules fix that text. The rest of the line, i.e., the clafers
with their group cardinalities, super clafers, references and multiplicities, is the explicit
form's (`Language.Clafer.Generator.Explicit`), the same in the rich model. The core starts with
`//# OPTIONS --explicit --core`, and ` --tl=N` for a temporal model.

### What a lowering writes

- **The vocabulary as written.** Nothing inside the vocabulary is rewritten, by a lowering or
  by the printer: a connective, a quantifier or a temporal operator is printed as the rich
  model has it. In particular `some x`, `no x`, `lone x` and `one x` are quantifiers of the
  core, and are printed as such, never as the size of the set (`(#x) >= 1`, as 0.5.7 and 0.5.8
  printed them).
- **The definition, and nothing else.** A lowering writes the formula of its definition (the
  tables of [the rich constructs](#the-rich-constructs-and-their-lowering)), with the operators
  of the definition, nested as the definition nests them, e.g., `(a && b) && c` for the
  `q ∧ ¬r ∧ ◇r` of a pattern, which is left-associative.
- **One simplification.** Where a pattern negates an argument `some p`, it writes `no p`, as the
  desugarer writes `!(some p)`; any other negated argument is `!p`. The anchors write their
  guards in full: `(some this) && (!(previous (some this)))`, `(some this) && (X (no this))`, and
  write out `<=>`, `xor` and `if then else` around an anchor, as its sign requires.

### Names

- **No generated clafers.** A lowering makes only constraints. The clafers of an enumeration
  keep the names of the enumeration and its literals.
- **Local variables** are named after the clafer they range over: its name (not its UID),
  `_`, and the smallest `k ≥ 1` such that no clafer of the model has that name or UID and no
  quantifier of the model declares it, e.g., `xs_1`. The names taken are those of the whole
  model before the lowering, so two lowerings may give the same name in different
  constraints.
  - `final`, `finalref`: the variable over the instances is the first free name, e.g., `a_1`.
  - `finalref`, `finaltarget`: the variable over the targets is the first free name other than
    that one, e.g., `motor3_2`, also when the constraint has no variable over the instances.
  - `:= each` in a static model, `:=` with temporal operators: the first free name.
- **The context** is `this`, `this.parent` its parent, and `root` the context of a top-level
  anchor. The instances of a top-level clafer are written by its UID, `x`, not `root.x`.

### Place and order

- **The declarations where they were written:** at the top level the clafers, enumerations
  and constraints, in a clafer the constraints of its reference first, then its constraints
  and subclafers. A constraint that contains a pattern, a transition or an anchor stays where
  it is, lowered in place, as do the assertions and objectives.
- **An enumeration** is its abstract clafer followed by a clafer `1..1` for each literal, in the
  order of the literals, at the place of the enumeration.
- **Right after a clafer `x`, in its parent** (at the top level for a top-level `x`): the
  bound of `x`, if `x` is a top-level abstract clafer with a multiplicity, then the constraints
  of the initializers of `x` that the parent's context needs: `=`, `:=` in a static model,
  `:= together`, and a per-instance `:=` with temporal operators in a temporal model.
- **At the end of the block of `x`**, after its written constraints and subclafers and the
  constraint of its own transition (`on --> off`), in this order:
  1. a per-instance `:=` of a temporal model whose value has no temporal operators;
  2. the finality constraints: of `final` the two constraints of the instances (`X`, then
     `previous`), then the one of the references (`final` with a reference, or `finalref`),
     then the two of `finaltarget` (`X`, then `previous`);
  3. one `initial` constraint for each `initial` subclafer of `x`, in the order of the
     subclafers.
- **The top level** takes the `initial` constraints of the top-level clafers at its end, before
  the objectives and the assertions.

### Parentheses

- A constraint, an assertion or an objective is `[e]`, `assert [e]` or `<< max e >>`, with `e`
  not in parentheses.
- An operand is in parentheses unless it is an atom: a name, `this`, a literal, `noclafer`,
  a navigation (`a.b`, `a.dref`, `a.parent`) or `concat(a, b)`. So `(some x) && (no y)`,
  `!(previous (some this))`, `#this.x`, `#(a ++ b)` and `(#Tools) >= 3`.
- Every operator is printed with its operands, never as a chain: `a && b && c` of the IR is
  `(a && b) && c` or `a && (b && c)`, as it is nested.
- The body of a quantifier with declarations is not in parentheses: `all x_1 : xs | x_1.dref = 1`,
  `all a_1 : this | X (a_1 in a)`; nested quantifiers follow each other,
  `all c : this | all t : c.dref | …`.
- The word operators (`F`, `G`, `X`, `previous`, `once`, `historically`, the quantifiers) have
  a space before their operand, `!` and `#` none. The negation of a constant number is `-(1)`.

### Provenance comments

With `--record-provenance`, each clafer and constraint that a lowering made ends with
` // construct, file:line:column`, or ` // construct` when the construct has no position (see
[Provenance](#provenance)). Nothing else has a comment.

- **The constructs** are named by their syntax as written, the keywords without the arguments:
  `enum`, `=`, `:=`, `:= each`, `:= together`, `initial`, `final`, `finalref`, `finaltarget`,
  the multiplicity of an abstract clafer as the core prints a multiplicity (`abstract 3..6`
  for `abstract Tools 3..6`, `abstract 0..0` for `abstract a 0`), the transitions `-->`,
  `-[]->`, `-->>` and `-[]->>` (the guard left out), and the patterns with their scopes
  (`never`, `never before`, `always between and`, `must precede after until` for
  `s must precede p after q until r`, …). `:= each` and `:= together` are the clocks as written:
  from a model, `:=` when the clock was not written; from a rich explicit model, which writes
  every clock, always the clock.
- **The position** is the one of the rich construct:
  - of the clafer for `enum` (of each literal for the literal's clafer), the initializers,
    the finality modifiers and the abstract multiplicity;
  - of the `initial` clafer, although the constraint is in its parent;
  - of the first pattern or transition of the constraint, in preorder, for a constraint with
    patterns or transitions. The position of an infix pattern or transition (`s must precede p`,
    `a --> b`) is the one of its first operand, recursively, without the parentheses.
- **The anchors are not marked:** a constraint that only an `initially` or a `finally` changed
  has no comment.
- `file` is the name of the file without its folders, `line` the line in that file, `column`
  from 1. So the comments of the core of `P.des.cfr` have the positions in `P.des.cfr`, and
  check 2 compares without them.

[The checks](#checks) hold the print to these rules: each core of the suite compiles to itself,
and the core of each rich model is the core of the model. chocosolver's `ToCoreTest` holds its
lowering to the same text: the core of each rich model is the `*.core.cfr.reg` without the
comments, and each core lowered again prints itself, with them.
