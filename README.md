# sml-prolog

[![CI](https://github.com/sjqtentacles/sml-prolog/actions/workflows/ci.yml/badge.svg)](https://github.com/sjqtentacles/sml-prolog/actions/workflows/ci.yml)

A small **Prolog interpreter core** in pure Standard ML: first-order terms,
Robinson unification (with an optional occurs-check), a Horn-clause database,
and an **SLD-resolution** engine that yields a backtrackable, lazy stream of
solutions and implements the **cut (`!`)** with correct, clause-local
semantics.

No dependencies, no FFI, no threads, no clock, no randomness: the same program
and query always produce the same ordered solutions under **MLton** and
**Poly/ML**. Resolution is depth-first and left-to-right, matching the standard
operational semantics of Prolog. Every solving path uses the occurs-checked
unifier, so the engine never builds a cyclic term.

- **Terms** — `Var`, `Atom`, `Int`, `Compound (functor, args)`. Prolog lists
  use the classic cons encoding: `[]` is the atom `[]`, and `[H|T]` is
  `Compound (".", [H, T])` (`fromList` / `toList` convert to and from ML).
- **Unification** — `unify` (occurs-checked) and `unifyNoCheck`, plus `walk`,
  `resolve`, and `occurs`.
- **Resolution** — `prove` (raw substitution stream), `solve` (bindings
  projected onto the query variables), `solutions` (force all), and `take`.
- **Cut** — `!` prunes back to the clause activation it appears in: it discards
  the remaining clauses of the current predicate and the body's left-hand
  choice points, but is opaque to the caller. `,`/2 and `;`/2 goal terms are
  supported with the standard cut transparency; `=`/2, `true`, and `fail` are
  builtins. A variable goal is called, so a cut inside its binding is local
  to that call.

## API

```sml
structure Prolog : sig
  datatype term = Var of string | Atom of string | Int of int
                | Compound of string * term list
  datatype 'a stream = Nil | Cons of 'a * (unit -> 'a stream)

  type clause  type db  type subst
  type solution = (string * term) list

  val cut     : term                         (* the goal ! *)
  val listNil : term                         (* the atom [] *)
  val fromList : term list -> term
  val toList  : term -> term list option

  val fact    : term -> clause               (* Head. *)
  val rule    : term * term list -> clause   (* Head :- B1, .., Bn. *)
  val emptyDb : db
  val db      : clause list -> db
  val add     : db -> clause -> db

  val emptySubst   : subst
  val unify        : term * term -> subst -> subst option   (* occurs-checked *)
  val unifyNoCheck : term * term -> subst -> subst option
  val walk         : term * subst -> term
  val resolve      : subst -> term -> term
  val occurs       : string * term * subst -> bool

  val prove        : db -> term list -> subst stream
  val solve        : db -> term list -> solution stream
  val solutions    : db -> term list -> solution list
  val take         : int -> 'a stream -> 'a list
  val streamToList : 'a stream -> 'a list

  val termToString     : term -> string
  val solutionToString : solution -> string
end
```

## Example

```sml
open Prolog
fun c (f, xs) = Compound (f, xs)

(* append([],L,L).  append([H|T],L,[H|R]) :- append(T,L,R). *)
val d = db
  [ fact (c ("append", [listNil, Var "L", Var "L"])),
    rule (c ("append", [c (".", [Var "H", Var "T"]), Var "L",
                        c (".", [Var "H", Var "R"])]),
          [c ("append", [Var "T", Var "L", Var "R"])]) ]

(* ?- append(X,Y,[1,2,3]).  -> the four ordered splits *)
val sols = solutions d
  [ c ("append", [Var "X", Var "Y", fromList [Int 1, Int 2, Int 3]]) ]
val 4 = length sols
val "X=[], Y=[1,2,3]" = solutionToString (hd sols)
```

Running [`examples/demo.sml`](examples/demo.sml) with `make example` prints:

```
?- append([1,2],[3,4],X).
  1 solution(s)
    X=[1,2,3,4]

?- append(X,Y,[1,2,3]).
  4 solution(s)
    X=[], Y=[1,2,3]
    X=[1], Y=[2,3]
    X=[1,2], Y=[3]
    X=[1,2,3], Y=[]

?- member(X,[1,2,3]).
  3 solution(s)
    X=1
    X=2
    X=3

?- memberchk(X,[1,2,3]).  (cut: first only)
  1 solution(s)
    X=1

?- grandparent(X,Y).
  5 solution(s)
    X=pam, Y=ann
    X=pam, Y=pat
    X=tom, Y=ann
    X=tom, Y=pat
    X=bob, Y=jim

?- ancestor(tom,Y).
  5 solution(s)
    Y=bob
    Y=liz
    Y=ann
    Y=pat
    Y=jim
```

## Build & test

Requires [MLton](http://mlton.org/) and/or [Poly/ML](https://polyml.org/).

```sh
make test        # build + run the suite under MLton
make test-poly   # run the suite under Poly/ML
make all-tests   # both + the byte-identical gate
make example     # build + run the demo
make clean
```

## Installing with smlpkg

```sh
smlpkg add github.com/sjqtentacles/sml-prolog
smlpkg sync
```

Reference `lib/github.com/sjqtentacles/sml-prolog/prolog.mlb` from your own
`.mlb` (MLton / MLKit), or feed `sources.mlb` to `tools/polybuild` (Poly/ML).

## Layout

```
sml.pkg                                       smlpkg manifest
Makefile                                      MLton + Poly/ML targets
.github/workflows/ci.yml                      CI: MLton + Poly/ML
lib/github.com/sjqtentacles/sml-prolog/
  prolog.sig     PROLOG signature
  prolog.sml     terms, unification, SLD resolution + cut
  sources.mlb    ordered source list
  prolog.mlb     public basis
examples/
  demo.sml       append / member / family-tree walkthrough
test/
  harness.sml    shared assertion harness
  test.sml       unification + resolution + cut vectors (50 checks)
  entry.sml / main.sml
tools/polybuild  Poly/ML build wrapper
```

## Tests

50 deterministic checks whose expected solution sets are derived by hand from
the standard depth-first, left-to-right operational semantics of Prolog and
transcribed from classic textbook programs:

- **Terms & lists** — `fromList`/`toList`, list and compound pretty-printing.
- **Unification** — variable binding, structural unification, arity mismatch,
  and the **occurs-check** (`X = f(X)` fails when checked, binds when not).
- **`append/3`** (Sterling & Shapiro, *The Art of Prolog*, ch. 3) —
  `append([1,2],[3,4],X)` gives exactly `X=[1,2,3,4]`; `append(X,Y,[1,2,3])`
  gives exactly the four ordered splits.
- **`member/2` & `memberchk/2`** — `member` backtracks through all three
  elements; `memberchk(X,L) :- member(X,L), !` commits to only the first.
- **Family tree** (Bratko, *Prolog Programming for AI*, ch. 1) — `grandparent/2`
  and the recursive `ancestor/2`, asserting exact ordered pairs including the
  transitive ancestors.
- **The cut "fence"** `foo(X,Y):-a(X),!,b(Y)` (Bratko ch. 5) — 3 solutions with
  the cut vs. the full 9 without it; plus a wrapper predicate confirming the
  inner cut does **not** prune the caller's choice points, and a cut inside a
  `;`/2 disjunction confirming clause-local transparency.
- **Variable goals** are opaque to cut; `take n` never searches past its n-th
  solution; query variables spelled like internal names are not captured.

Run `make all-tests` to verify identical output under both compilers.

## License

MIT. See [LICENSE](LICENSE).
