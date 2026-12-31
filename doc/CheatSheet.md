# Clafer Cheat Sheet

The cheat sheet is based on the [grammar](https://github.com/gsdlab/clafer/blob/master/src/clafer.cf) and the [generated syntax documentation](https://github.com/gsdlab/clafer/raw/master/doc/clafer.pdf).
The cheat sheet additionally provides commentary and type information, while sacrificing formality of the grammar.

## Compile and solve (implementation in Java) (0.6.1)

Use Java 21+ and the `claferc` and `clafersg` launchers with their companion jars. Compile a model, inspect its explicit form, then solve the source directly:

```sh
claferc model.cfr                                        # produces model.als
claferc -m clafer model.cfr                              # produces model.des.cfr (rich explicit syntax)
claferc -m clafer --core --record-provenance model.cfr   # produces model.core.cfr (core explicit syntax)
clafersg --file model.cfr --repl --prettify              # starts a solution generator using automatically selected backend (Alloy, Choco, or Z3)
clafersg --file model.cfr -v
```

Alloy has no decimals, reals or doubles, so for a model with them, choose another mode of `claferc`, e.g., `-m html` or `-m clafer`, instead of the default `-m alloy`.
The core explicit syntax model includes source origins.
Compilation alone does not prove that a model has instances.
In the solution generator, `n` requests another solution and `check` checks assertions; `-v` checks assertions without entering the REPL.
No counterexample is a bounded result: record scopes, integer range and, for temporal models, trace length.

By default (`--backend auto`), `clafersg` chooses the backend: Choco for static models, Z3 for static models with `real` or `double` values, and Alloy for temporal models;
it also falls back to Z3 when Choco cannot represent a model's integer bounds.
`--backend choco`, `--backend alloy` and `--backend z3` select a backend.
See Backend Compatibility below for what each backend solves and the language features it supports.

## Compile and solve (implementation in Haskell)

Legacy workflows using the compiler `clafer` and instance generator `claferIG` implemented in Haskell remain available.
The implementation in Java achieved [feature parity](https://github.com/gsdlab/chocosolver/issues/117).

## Predefined sets

### Sets of primitive values

`decimal` is a number with a fixed number of fractional digits, the decimal scale of the model: the most fractional digits of the model's decimal literals, unless given by `--decimal-digits`.
`decimal * decimal` and divisions with a decimal round to the scale, half away from zero (`19.99 * 0.13` is `2.6` with 2 digits); a division of integers stays an integer division (`2 / 3` is `0`).
Equality is exact, after rounding, so a constraint holds only on the grid of the scale: `x * x = 2` has no instance with 2 digits, since `1.41 * 1.41` is `1.99` and `1.42 * 1.42` is `2.02`.
Either use more digits (with `--decimal-digits=4`, `x` is `±1.4142`), or allow a tolerance with two inequalities: `[ x * x >= 1.98 && x * x <= 2.02 ]` gives `x` is `±1.41` and `±1.42`.
Decimals are supported by the Choco and Z3 backends.
`double` is a double precision floating point number (IEEE 754 binary64), supported by the Z3 backend only (since 0.6.1; `clafersg` chooses Z3 for a static model with doubles).
Arithmetic on doubles rounds to the nearest double (`0.1e0 + 0.2e0` is `0.30000000000000004`), and `=` does not tell `0.0` and `-0.0` apart; Z3 solves divisions of doubles slowly, and does not optimize doubles.
`real` is an algebraic real, also supported by the Z3 backend only, which solves it exactly: `x * x = 2` has a solution.
The Z3 backend's integers are unbounded and do not wrap around, and its strings are not limited to Choco's alphabet.

Integers are decimals, and decimals and doubles are reals. A decimal and a double have only `real` in common, since most decimals are not doubles (`0.1` is not), so an expression with both is a real.
An integer is also a double where a double is expected: `1, 2.5e0` is a set of doubles, and `1, 2.5, 1.5e0` a set of reals.

```
integer
decimal
double
real
string
```

### Set of all clafer instances

```
clafer
```

### Empty set

```
noclafer
```

## Declarations of model elements

### Element

A clafer model consists of clafers, enums, constraints, assertions, optimization objectives, and escapes:

`<element>`:
```
<clafer>
<enum>
<constraint>
<assertion>
<objective>
<Alloy escape>
<ChocoSolver escape>
```

### Clafer

A clafer defines a set of its instances.
Clafer nesting defines the nesting (structure) of instances.
The only mandatory part of clafer declaration is `<name>`:.

`<clafer>`:
```
<abstract?> <temporal modifier*> <group cardinality?> <name> <super?> <reference?> <multiplicity?> <initializer?> <transition?>
    <elements*>
```

An abstract clafer does not have any instances directly, only through concrete clafers extending it.
By default, clafers are concrete (not abstract).

`<abstract>`:
```
abstract
```

Group cardinality restricts the valid number of children of the clafer:
`xor` = `1..1`,
`or` = `1..*`,
`mux` = `0..1`,
`opt` = `0..*`,
or a range `n..m`.
The default group cardinality is `0..*`.

`<group cardinality>`:
```
xor
or
mux
opt
<int literal>..<int literal>
```

A clafer inherits group cardinality, children, and reference of its super clafer.
The super clafer is abstract, given by its name or by a path to it.
A name is the nearest abstract clafer with the name, a sibling or a child that the parent inherits, or else the only one in the model.
In a path, e.g., `Person.Head`, the first name is a clafer, and each next name is a child of the previous clafer: its own or, if it has none with the name, an inherited one.
So under `Ella : Person`, `Ella.Head` is `Person.Head`, unless Ella redefines `Head`, e.g., with `abstract Head : Head`, a new abstract clafer that extends `Person.Head` and can add children.
A path also tells apart abstract clafers with the same name, e.g., `Person.Head` and `Dog.Head`.

`<super>`:
```
: <name>
: <name>.<name>...
```

Instances of a reference clafer point to instances from the target set expression.
When declared using `->` (set), the instances pointed to cannot repeat per each instance of its parent,
whereas duplicate values are allowed when declared using `->>` (bag).
This holds for the instances of each clafer, also one that inherits the reference: under `abstract Ref -> T`, the instances of `r : Ref 2` under one parent point to different targets, while `a : Ref` and `b : Ref` may point to the same one.
Where a value is expected, a reference clafer stands for its target: `[ speed = 3 ]` is `[ speed.dref = 3 ]`.
A comparison (`=`, `!=`, `in`, `not in`), an intersection (`**`) or a difference (`--`) of two reference clafers is of their targets: `this.a = parent.b.a` is `this.a.dref = parent.b.a.dref`, since the instances of `a` under different parents are never the same.
To compare the instances themselves, compare `this` or a variable, or write `dref` on one side.
After `dref`, a name is a child of the target: `this.dref.speed` is the target's `speed`.

`<reference>`:
```
-> <set expression>
->> <set expression>
```

The number of instances of a clafer per each instance of its parent is restricted by multiplicity.
The default multiplicity depends on the parent clafer's group cardinality:
if the clafer has no group cardinality (or `0..*`), the default multiplicity is `1`;
for a keyword (`xor`, `or`, `mux`, `opt`) or another range, it is `0..1`.
Useful shorthands are
`?` = `0..1`,
`*` = `0..*`
`+` = `1..*`

`<multiplicity>`:
```
?
*
+
<int literal>
<int literal>..<int literal>
<int literal>..*
```

The multiplicity of an abstract clafer bounds the number of all its instances, of all its subclafers together ([#129](https://github.com/gsdlab/clafer/issues/129)): `abstract Tools 3..6` with `hammer : Tools *` and `saw : Tools *` has three to six tools in all, and `hammer : Tools 4` with `saw : Tools 4` has no instance.
For a top-level abstract clafer, the count is global, across all parents; for a nested one, it is per instance of its declared parent; in a temporal model, the bound holds in every state.
Without a multiplicity, the number is unrestricted, and the multiplicity of a subclafer is not checked against the abstract clafer's.

Reference clafers can be given values using an initializer:
a constant using `=`, and an initial value using `:=`.

`<initializer>`:
```
= <set expression>
:= <set expression>
:= each <set expression>
:= together <set expression>
```

`x -> integer ? = 10` is the constraint `[ some x => x.dref = 10 ]` in the parent's context: an optional `x` stays optional, and in a temporal model the value holds in every state.
`x -> integer ? := 10` gives the value that `x` starts with ([initial-value.md](initial-value.md)):

* In a static model, which has a single state, `:=` is the same as `=`. An initializer does not make a model temporal.
* In a temporal model, every lifetime of `x` starts with the value, and the value may change afterwards: `[ initially this.dref = 10 ]` in the context of `x`. The value is written in the parent's context and keeps its meaning there: `this` is the parent, and a name `y` is the sibling `y` even if `x` has a child `y`.
* A set initializer, `xs -> integer * := 1, 2`, constrains the instances under the parent, so it stays in the parent's context: `[ initially (some xs => xs.dref = 1, 2) ]`. The instances created later are not initialized.
* A `final` or `finalref` reference keeps the value it starts with: with `finalref x -> integer := y`, `x` takes the value of `y` when its lifetime starts, and keeps it when `y` changes, which `= y` would contradict. With a constant, `:=` is the same as `=` there.

`:=` is not a default value in the sense of "unless something else is required": with `[ x = 5 ]`, `x -> integer := 10` has no instance.

An initializer of an abstract clafer holds for all its subclafers, and a subclafer cannot replace it.
As for the other redefinitions, the subclafer's own initializer is added to the inherited one, so it can only strengthen it:

* `= 2` under `:= 2` strengthens the initial value to the value in every state.
* `:= 2` under `= 2` repeats the value, which `=` fixes in every state, and `:= 3` under `= 2` has no instance. Both hold, and the compiler warns that a `:=` does not redefine an inherited `=`.
* Another value, `:= 3` or `= 3` under `:= 2`, has no instance.

The clock of `:=` says when the value is checked ([gsdlab/clafer-semantics#194](https://github.com/gsdlab/clafer-semantics/issues/194)):

* `:= each e`: each instance at its birth, also one born later or born again.
* `:= together e`: all the instances under the parent at the parent's birth, and all the instances of a top-level abstract clafer at time zero. An instance born later under the same parent is not initialized.
* `:= e`, without a clock: the multiplicity decides, as below, so `xs -> integer * := e` is `:= together e`, and `x -> integer ? := e` is `:= each e`.

A written clock does not depend on the multiplicity: `xs -> integer * := each 1` initializes each instance of `xs`. In a static model, `:= each e` of a clafer with several instances is an equation for each instance, and `:= together e` one for all of them: `xs -> integer * := each 1, 2` has no instance (a single reference cannot equal two values; the compiler warns), while `:= together 1, 2` lets two instances have 1 and 2.

An inherited initializer keeps its clock, which the abstract clafer's own clock or multiplicity decides ([gsdlab/clafer-semantics#170](https://github.com/gsdlab/clafer-semantics/issues/170)):

* Without a multiplicity, `abstract Val -> integer := 1` initializes each instance when it is born, also one born later.
* With `:= together`, or with `*`, `abstract Val -> integer * := 1` is a set initializer: in `abstract Base`, it constrains the instances under a `Base` when the `Base` is born, and a top-level one the instances in the first state. So under `P : Base` with `x : Base.Val ?`, a `P` born without an `x` may later get an `x` with any value, which the first form forbids. A subclafer that narrows the multiplicity, e.g., to `?`, keeps the clock.

Two forms have no meaning, so the compiler rejects them ([#126](https://github.com/gsdlab/clafer/issues/126)), in every mode, also `-m clafer`:

* A per-instance `:=` of an abstract clafer needs a value with at most one element, which the compiler establishes from the declarations, without the constraints: `abstract Val -> integer := 1, 2` and `:= pool.dref` with `pool -> integer *` are errors, while `:= 1`, `:= seed.dref` with `seed -> integer ?`, `:= #pool` and `:= pool.dref ** 1` are not. To initialize all the instances together, write `:= together`.
* On a top-level abstract clafer with `:=` without a clock, only `*` (or `0..*`) has a meaning: `abstract Val -> integer ? := 1` is an error, which asks for `:= each` or `:= together`. With a clock, every multiplicity is allowed, e.g., `abstract Val -> integer 0..3 := together 1`.

A single reference with several values, e.g., `x -> integer ? := 1, 2` or `= 1, 2`, has no instance, and nor does `xs -> integer * := each 1, 2`: the compiler warns.

To give the subclafers different initial values, put the shared one in an intermediate abstract clafer, which the other subclafers do not extend:

```
abstract Val -> integer
abstract DefaultVal : Val := 2
useDefault : DefaultVal      // starts with 2
override : Val := 3          // starts with 3
```

#### Examples

* We declare two concrete clafers, `B` nested under `A`.
Both have group cardinality `0..*`, , no super, no reference, no initializer, and multiplicity `1`.

```
A
    B
```

* An abstract clafer `A`,
with group cardinality `xor`,
which inherits from `B`,
whose instances can only point to instances from set `C ++ D`,
whose each instance points to a different instance from set `CD`.

```
abstract xor A : B -> C ++ D 1..* = CD
```

### Enum

An enumeration is syntactic sugar to declare an abstract clafer and concrete clafers inheriting from it to represent its literals.

```
enum <name> = <literal> | <...>
```

#### Examples

An enumeration `A` with literals `B`, `C`, and `D`.

```
enum A = B | C | D
```

which is desugared to

```
abstract A
B : A
C : A
D : A
```

### Constraint

Constraint is a boolean expression that we require to be true.

A constraint can be top-level, meaning it must be true for each instance of the model:

```
[ <boolean expression> ]
```

Or nested, meaning it must be true for each instance of the context clafer:

```
<clafer>
    [ <boolean expression> ]
```

A model instance is correct iff all constraints hold.
Constraints are used for instance generation.

### Assertion

An assertion is a boolean expression that we are checking whether it is true for all instances of the model.
A failed assertion means there exists an instance for which the boolean expression is not true.
An assertion can be nested in a clafer; it then holds for each of its instances.
To check the assertions of a model, use `check` in `clafersg --file model.cfr --repl`, `clafersg --file model.cfr -v`, or the button Check of ClaferIDE. The optional legacy `claferIG` also has `check`.
Each failed assertion gives a counterexample.
The check is bounded: no counterexample means that the assertion holds within the scopes and the maximum trace length, not in general.

```
assert [ <boolean expression> ]
```

Assertions are used for verifying universal properties of a model.

### Objective

Objectives guide the instance generation process to minimize or maximize the values of the given numeric expressions.
All objectives in a model are equally important and optimal instances trade a worse value of one objective for an improved value of another one.
`clafersg` finds these Pareto-optimal instances with Choco, or with Z3 (`--backend z3`), also for objectives over decimals and reals.
Z3 also optimizes temporal models, with a policy that says which value of an objective counts: `--z3-temporal-objectives initial` (in the first state) or `worst` (the worst along the trace).

Minimize

```
<< minimize <numeric expression> >>
```

Maximize

```
<< maximize <numeric expression> >>
```

## Expressions

### Boolean expressions

These expressions produce either true or false.
There are no true and false literals in the language.

Boolean logic:

`<boolean expression>`:
```
if <boolean expression> then <boolean expression> else <boolean expression>
<boolean expression> <=> <boolean expression>
<boolean expression> => <boolean expression>
<boolean expression> || <boolean expression>
<boolean expression> xor <boolean expression>
<boolean expression> && <boolean expression>
! <boolean expression>
```

Quantified expressions:

Simply quantified:

`lone` means less than one.
`some` means at least one.
`not` is a synonym of `no`.

`<boolean expression>`:
```
lone <set expression>
one <set expression>
some <set expression>
no <set expression>
not <set expression>
```

Quantified with local declarations:

`<boolean expression>`:
```
all disj <local declarations> | <boolean expression>
all <local declarations> | <boolean expression>
one disj <local declarations> | <boolean expression>
one <local declarations> | <boolean expression>
some disj <local declarations> | <boolean expression>
some <local declarations> | <boolean expression>
no disj <local declarations> | <boolean expression>
no <local declarations> | <boolean expression>
```

`<local declarations>`:
```
<name> : <set expression> ; <...>
```

Numeric comparisons:

`<boolean expression>`:
```
<numeric expression> < <numeric expression>
<numeric expression> > <numeric expression>
<numeric expression> <= <numeric expression>
<numeric expression> >= <numeric expression>
```

Overloaded comparisons (can be sets of instances or primitive values):

`<boolean expression>`:
```
<set expression> = <set expression>
<set expression> != <set expression>
<set expression> in <set expression>
<set expression> not in <set expression>
```

### Numeric expressions

`#` computes the set cardinality.

There is no `real` literal: an integer or a decimal literal is a real where a real is expected, and a double literal (with an exponent) is a double.
An operation keeps the kind of its operands, so it is exact only with a real operand: `2 / 3` is `0` (integers), `2.0 / 3` is `0.67` with 2 decimal digits, and `x / 3` with `x -> real` is exact.
To give a real a value that has no finite decimal expansion, e.g., 54/17, constrain a product instead of writing a division: `[ val = 54/17 ]` gives `3`, and `[ val = 54.0/17 ]` gives `3.2` (1 decimal digit), but
```
val -> real
[ val * 17 = 54 ]       // val -> 54/17
```
Exact rational values, e.g., `val -> 54/17`, are proposed in [#138](https://github.com/gsdlab/clafer/issues/138).

`<numeric expression>`:
```
<int literal>              // e.g., 3
<decimal literal>          // e.g., 19.99
<double literal>           // e.g., 1.5e-3 or 19.99e0
<numeric expression> + <numeric expression>
<numeric expression> - <numeric expression>
<numeric expression> * <numeric expression>
<numeric expression> / <numeric expression>
<numeric expression> % <numeric expression>
- <numeric expression>
sum <numeric expression>
product <numeric expression>
# <set expression>
```

An integer collection used in arithmetic is converted to the sum of its distinct
values. An absent optional integer therefore contributes `0`, including in
multiplication. This does not turn an empty collection into a present zero:
with `[ no a ]`, `[ a = 0 ]` is false, while `[ a + 0 = 0 ]` is true.

Explicit `sum` and `product` aggregate reference occurrences. An absent reference
contributes no occurrence; an empty sum is `0` and an empty product is `1`.
For `a -> integer ? = 2` and `b -> integer ? = 3`:

| Present references | `a + b` | `a * b` | `product (a ++ b)` |
| --- | ---: | ---: | ---: |
| neither | 0 | 0 | 1 |
| only `a` | 2 | 0 | 2 |
| only `b` | 3 | 0 | 3 |
| both | 5 | 6 | 6 |

Use `product (a ++ b)` to multiply only present values (Choco and Z3; Alloy does
not support `product`). Repeated reference targets count once in implicit
arithmetic conversion but once per reference occurrence in explicit aggregates.
These are the accepted [integer-set conversion](https://github.com/gsdlab/clafer-semantics/blob/b87c1425494c22c3456b8ec80129531141d2b738/docs/behavioral-structure.md#integer-set-conversion)
and [aggregate rules](https://github.com/gsdlab/clafer-semantics/blob/b87c1425494c22c3456b8ec80129531141d2b738/docs/behavioral-structure.md#aggregates-and-extrema),
resolving the missing-value question in [#65](https://github.com/gsdlab/clafer/issues/65).

### String expressions

`<string expression>`:
```
"<character>*"
```

### Set expressions

Expressions which result in sets.

`.` is relational join.
`,` is a synonym for union `++`.

`<set expression>`:
```
<numeric expression>
<string expression>
<identifier>
if <boolean expression> then <set expression> else <set expression>
<set expression> ++ <set expression>
<set expression> , <set expression>
<set expression> -- <set expression>
<set expression> ** <set expression>
<set expression> . <relation expression>
```

### Relational expressions

`:>` is range restriction.
`<:` is domain restriction.

`<relation expression>`:
```
<identifier>
<relation expression> :> <set expression>
<set expression> <: <relation expression>
```

### Identifiers

`this` is a singleton set referring to an instance of the context clafer.
`parent` is a relation from the context clafer to its parent.

Navigation preserves absence: `x.k.parent` contains only instances of `x` that
have a `k`. When `x.k` is empty, its parent set is empty too. A union such as
`(x ++ y).k.parent` selects whichever of `x` and `y` actually have a `k`.
The Haskell compiler does not support a reference target ending in `parent`, such
as `r -> x.k.parent`. Declare `r -> x` and add `[ r.dref in x.k.parent ]` instead.
This constraint requires a child to exist whenever the reference exists; it
does not replace the navigation with `x`.

`dref` is a relation from the context reference clafer to its target set.
`root` is the parent of the instances of the top-level clafers. It is synthetic: a navigation from it is a navigation from the top level, so in a top-level clafer `b`, `parent.a` is `root.a`, i.e., the top-level clafer `a`. `some root` holds and `#root` is 1, but `root` cannot be used as a set otherwise. The parent of a set of instances of a top-level clafer, e.g., `a.parent` for `a ?`, is the root when an instance exists and empty otherwise: `some a.parent` is `some a`, and `a.parent.c` is `c` when `a` exists. In an abstract clafer whose subclafers are at the top level and nested, the parent of `this` is the root for the instances of the top-level ones.
`clafer` is the set of all instances of all clafers, the root excluded: the union of the clafers that have no super clafer, nested ones included (static models only).
`noclafer` is the empty set: no instance of any clafer. Its type is below every clafer type, so `a ++ noclafer` and `if c then a else noclafer` have the type of `a`; `a ++ noclafer = a`, `a ** noclafer = noclafer`, `noclafer in a`, `no noclafer` and `#noclafer = 0` hold. A navigation from it, e.g., `noclafer.d`, is `noclafer`; the compiler warns about it, as about `x = x`, which is always true. Like `root` and `clafer`, it is a reserved name. An explicit model, which writes everything out, uses it where Clafer has no other way to write the empty set.


`<identifier>`:
```
<name>
this
parent
dref
```

## Temporal models

A model with temporal modifiers or operators is dynamic: its instances are traces, sequences of states, each of them an instance of the model.
A trace is a lasso: after the last state, it loops back to an earlier state and repeats from there forever.
A clafer can come and go between the states.
An instance may disappear and reappear, and it keeps its parent, also across its absences.
A scope bounds the instances of a clafer over the whole trace, not in each state: a mandatory clafer whose instance is replaced by another needs a scope of 2.
Temporal models are supported by the Alloy backend (claferIG, and `clafersg`, which uses Alloy for them by default) and, since 0.6.1, by the Z3 backend (`clafersg --backend z3`), with `real`, `double` and integers that do not wrap around.
Both find the traces up to the maximum trace length (`tl`, default 10), so no trace, or no counterexample, holds only up to it.

The behaviour can be written in three styles, which can be mixed.
For a complete model, see the example `CoffeeMachine.cfr` in ClaferIDE.

### Temporal modifiers

`initial` means that the clafer is present in the first state of its parent, in each of its lifetimes: in the explicit core model, `initial x` is `[ initially (some this.x) ]` in the parent.
`final` means that the clafer, and its reference, do not change during a trace. Another trace can have other values, so `final` suits the features of a product line.
`finalref` fixes only the reference of each instance of the clafer, while that instance exists. `finaltarget` fixes only the set of targets of the clafer's instances, while their parent instance exists: the instances may change and swap their targets, but a new instance points to one of the targets. `final` implies both, and `finalref finaltarget` means both.
A clafer that inherits its reference can add these modifiers: `final motor : engine` fixes the reference that `motor` inherits from `abstract engine -> Engine`.
In the explicit core model (`-m clafer --core`), the modifiers are constraints in the context of the clafer ([gsdlab/clafer-semantics#192](https://github.com/gsdlab/clafer-semantics/issues/192)), which exclude both additions and losses while the parent exists, e.g., for `final x`: `[ all c : this | X (c in parent.x) ]` and `[ all c : this | previous (some parent) => previous (c in parent.x) ]`.

`<temporal modifier>`:
```
initial
final
finalref
finaltarget
```

### Transitions

A transition is a boolean expression that holds whenever its source does.
`a --> b` says that from `a` the next state is `b`, and `a -->> b` that `a` lasts until `b`, however long that takes.
A guard strengthens the source: the transition holds only when the guard also holds.

`<boolean expression>`:
```
<boolean expression> --> <boolean expression>          // a => X b
<boolean expression> -->> <boolean expression>         // a => (this && a) U b
<boolean expression> -[ <guard> ]-> <boolean expression>    // a && g => X b
<boolean expression> -[ <guard> ]->> <boolean expression>   // a && g => (this && a) U b
```

A clafer can declare its own transition, which is a constraint of the clafer.

`<transition>`:
```
--> <boolean expression>
-->> <boolean expression>
-[ <guard> ]-> <boolean expression>
-[ <guard> ]->> <boolean expression>
```

`<guard>`:
```
<boolean expression>
```

A chain is a sequence: `a --> b --> c` is `a => X (b && X c)`.
With `initially`, it is a scenario, which holds once, at the start of the trace.

* A transition says only what happens when it fires: it does not keep the other clafers from changing, and it does not keep the state from changing without it.
* A clafer has one transition. Give a state more ways out with constraints in the state, e.g., `[ this -[ g ]-> c ]` in `a`. A constraint `[ a -[ g ]-> c ]` in the parent of `a` lasts while the parent's parent exists, so it is not left with the parent.
* The transition of a nested state disappears when its enclosing state is left.
* A clafer that starts with `xor` cannot follow a transition, because `xor` continues the expression: declare it first, or write the transition as a constraint.

#### Examples

```
final milk ?
coin ?

xor machine
    initial idle -[ coin ]-> brewing
    brewing -[ milk ]->> frothing
        [ this -[ no milk ]->> ready ]
    frothing --> ready
    ready --> idle

[ initially (machine.idle --> machine.brewing) ]
```

### Temporal logic

A constraint holds in every state by default, as if it started with `G`: its context is present in that state.
What a constraint requires of later states (`X`, `F`, `G`, `U`) lasts while the parent of its context exists, also after the context itself is gone, e.g., `[ req=down --> movingDown ]` in the state `movingUp` leads to `movingDown`.
To make a constraint last longer, place it higher in the hierarchy, or at the top level.
An instance has a value only while it exists, so a requirement on the value of an instance in a later state, e.g., `[ X (this.dref = 7) ]`, also requires the instance to exist then.
This holds for negated obligations too: the negations are pushed inside the temporal operators first (`!F a` is `G !a`, `!X a` is `X !a`, `!(a U b)` is `!b W (!a && !b)`), so `[ !(F error) ]`, like `[ G !error ]`, lets the parent disappear.
So a formula and its negation can both hold, on a lifetime that ends before their obligations are due, e.g., `F error` and `!(F error)`.
Under `one` and `lone`, the negation stays classical.
Use `initially` to anchor a constraint to the first state of its context, which at the top level is the start of the trace, so `[ initially (sometime a) ]` means once, whereas `[ sometime a ]` means again and again.
`finally` anchors a constraint to the last state of its context instance, before it disappears.

Each operator has a symbol and a keyword.

`<boolean expression>`:
```
X <boolean expression>                                 // next
F <boolean expression>                                 // eventually
G <boolean expression>                                 // globally
<boolean expression> U <boolean expression>            // until
<boolean expression> W <boolean expression>            // weakuntil
next <boolean expression>
eventually <boolean expression>
globally <boolean expression>
<boolean expression> until <boolean expression>
<boolean expression> weakuntil <boolean expression>
initially <boolean expression>
finally <boolean expression>
```

The past-time operators of LTL with past ([#127](https://github.com/gsdlab/clafer/issues/127)), with the names of NuSMV's glosses, have keywords only:

```
previous <boolean expression>                          // NuSMV's Y, Alloy's before
once <boolean expression>                              // O
historically <boolean expression>                      // H
<boolean expression> since <boolean expression>        // S
<boolean expression> triggered <boolean expression>    // T, not ((not a) since (not b))
```

`previous a` holds when there is a previous state and `a` held in it, `once a` when `a` held now or earlier, `historically a` when `a` held now and in every earlier state, and `a since b` when `b` held now or earlier and `a` in every state after it up to now.
They look back while the parent of the context exists, in its current lifetime, as the future operators require while the parent exists: a previous lifetime of the parent is not visible, and in the first state of the parent's lifetime, `previous a` is false and `!(previous !a)` is true, as in the first state of the trace.
At the top level and in a top-level clafer, they look back to the start of the trace.
`previous`, `once`, `historically`, `since` and `triggered` are reserved words.

### Dwyer's patterns

Specification patterns say what must hold in a part of the trace, without temporal operators: they read as requirements.
A pattern without a scope holds on the whole trace.
`after q` starts at the first `q`; `between q and r` and `after q until r` start at each `q` and end at the next `r`.
A top-level constraint holds in every state, so there every `q` starts a scope of `after q`; `[ initially (s must precede p after q) ]` starts it at the first `q` of the trace.

`<boolean expression>`:
```
never <boolean expression> <pattern scope?>                                    // absence
sometime <boolean expression> <pattern scope?>                                 // existence
lonce <boolean expression> <pattern scope?>                                    // at most once
always <boolean expression> <pattern scope?>                                   // universality
<boolean expression> must precede <boolean expression> <pattern scope?>        // precedence
<boolean expression> must follow <boolean expression> <pattern scope?>         // response
```

`<pattern scope>`:
```
before <boolean expression>
after <boolean expression>
between <boolean expression> and <boolean expression>
after <boolean expression> until <boolean expression>
```

#### Examples

```
[ never coin between brewing and ready ]
[ ready must follow coin ]
```

### Assertions on traces

An assertion must hold for all traces of the model, up to the maximum trace length, and a failed assertion gives a trace as a counterexample when it is checked.

```
assert [ machine.idle && no coin => X machine.idle ]
```

## Escapes

Escapes allow to write fragments of code in the target language of the clafer compiler: Alloy or ChocoSolver.
The Z3 backend does not run escapes.

### Escape to Alloy

`<Alloy escape>`:
```
[alloy|
<Alloy code>
|]
```

### Escape to ChocoSolver

`<ChocoSolver escape>`:
```
[choco|
<ChocoSolver code>
|]
```

## Compiler options in the model

The first line of a model can give options of the compiler, as on its command line:

```
//# OPTIONS <options>
```

For example, `//# OPTIONS --maxint=1000 --import=design-space.cfr`.
An unknown option is an error.
The command line takes precedence over the options in the model.

### Models in several files

A model can import other models, which are compiled with it as one model (since 0.5.4):

```
//# OPTIONS --import=<file>
```

or on the command line: `claferc SystemA.cfr --import=design-space.cfr`.

* `--import` can be repeated, to import several files. An imported file must be a `.cfr` file.
* A path is relative to the file that imports it (on the command line, to the current directory). A model and its imports can be URLs (`http://`, `https://`); an import in a model read from a URL is relative to that URL, and it can only import URLs.
* The imports are followed transitively. Each file is compiled once, before the files that import it. An import cycle is an error.
* All files share one namespace, as if they were concatenated: a clafer of one file can be used in the others, and the same top-level name in two files is an error.
* The options of all files are combined: the largest `--maxint`, the smallest `--minint`, all modes and imports. The layout (`-l`, `--nl`) must be the same in all files. Options of the compilation (e.g., `-o`, `-s`) are only allowed in the compiled model.
* Errors give the file in which they are: `Compile error at design-space.cfr:12:5`, i.e., file, line and column.
* `-v`, `--tooldir` and the options that restrict the imports (`--import-root`, `--public-imports`, `--import-base`) can only be given on the command line.

# Backend Compatibility

## Solving capabilities

What each backend of `clafersg` solves, and which backend `--backend auto`, the default, chooses:

<table>

<tr>
<th>Model</th><th>Alloy</th><th>Choco</th><th>Z3</th><th><code>auto</code></th>
</tr>

<tr>
<td>Static: instances</td>
<td>yes</td>
<td>yes</td>
<td>yes</td>
<td>Choco; Z3 with <code>real</code> or <code>double</code></td>
</tr>

<tr>
<td>Static with objectives (MOO): Pareto-optimal instances</td>
<td>&nbsp;&nbsp;&nbsp;-</td>
<td>yes</td>
<td>yes, but no objectives over <code>double</code></td>
<td>Choco; Z3 with <code>real</code> or <code>double</code></td>
</tr>

<tr>
<td>Temporal: traces</td>
<td>yes</td>
<td>&nbsp;&nbsp;&nbsp;-</td>
<td>yes</td>
<td>Alloy</td>
</tr>

<tr>
<td>Temporal with objectives (MOO): Pareto-optimal traces</td>
<td>&nbsp;&nbsp;&nbsp;-</td>
<td>&nbsp;&nbsp;&nbsp;-</td>
<td>yes, with <code>--z3-temporal-objectives initial</code> or <code>worst</code></td>
<td>&nbsp;&nbsp;&nbsp;- (select Z3)</td>
</tr>

</table>

Alloy and Z3 also check assertions (`check`, `-v`) of static and temporal models, and Choco of static models.

## Language features

The following table provides versions in which support for a given feature was added to the Alloy-based, Choco-based and Z3-based backends.

<table>

<tr>
<th>Language Feature</th><th>Alloy</th><th>Choco</th><th>Z3</th>
</tr>

<tr>
<td>Nested abstract clafers</td>
<td>0.3.9</td>
<td>0.4.3</td>
<td>0.6.1</td>
</tr>

<tr>
<td><code>assert [ ... ]</code></td>
<td>0.3.9</td>
<td>0.4.2</td>
<td>0.6.1</td>
</tr>

<tr>
<td><code>product</code></td>
<td>&nbsp;&nbsp;&nbsp;-</td>
<td>0.3.9</td>
<td>0.6.1</td>
</tr>

<tr>
<td>Modulo division <code>%</code></td>
<td>0.3.9</td>
<td>0.4.2</td>
<td>0.6.1</td>
</tr>

<tr>
<td>Group cardinality inheritance</td>
<td>0.3.9</td>
<td>0.4.2</td>
<td>0.6.1</td>
</tr>

<tr>
<td>Reference refinement and redefinition</td>
<td>0.4.0</td>
<td>0.4.4</td>
<td>0.6.1</td>
</tr>

<tr>
<td>Escapes: <code>[alloy| ... |]</code> to Alloy, <code>[choco| ... |]</code> to Choco</td>
<td>0.4.1</td>
<td>0.4.1</td>
<td>&nbsp;&nbsp;&nbsp;-</td>
</tr>

<tr>
<td><code>dref</code> and <code>**</code></td>
<td>0.4.1</td>
<td>0.4.1</td>
<td>0.6.1</td>
</tr>

<tr>
<td><code>min</code> and <code>max</code></td>
<td>0.4.3</td>
<td>0.4.2</td>
<td>0.6.1</td>
</tr>

<tr>
<td><code>&lt;:</code> and <code>:&gt;</code></td>
<td>0.3.0</td>
<td>0.4.2</td>
<td>0.6.1</td>
</tr>

<tr>
<td><code>decimal</code></td>
<td>&nbsp;&nbsp;&nbsp;-</td>
<td>0.5.5</td>
<td>0.6.1</td>
</tr>

<tr>
<td>Temporal models</td>
<td>0.5.6</td>
<td>&nbsp;&nbsp;&nbsp;-</td>
<td>0.6.1</td>
</tr>

<tr>
<td><code>double</code>, <code>real</code></td>
<td>&nbsp;&nbsp;&nbsp;-</td>
<td>&nbsp;&nbsp;&nbsp;-</td>
<td>0.6.1</td>
</tr>

<tr>
<td>Initial value <code>:=</code></td>
<td>0.5.8</td>
<td>0.5.8 (static models)</td>
<td>0.6.1</td>
</tr>

<tr>
<td>Models in several files (<code>--import</code>)</td>
<td>0.5.4</td>
<td>0.5.4</td>
<td>0.6.1</td>
</tr>

</table>
