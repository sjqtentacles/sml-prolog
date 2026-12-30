(* prolog.sig

   A small, pure Standard ML Prolog interpreter core: first-order terms,
   Robinson unification (with an optional occurs-check), a Horn-clause
   database, and an SLD-resolution engine that produces a backtrackable,
   lazy stream of solutions and implements the cut (`!`) correctly.

   The engine is depth-first and left-to-right, matching the standard
   operational semantics of Prolog (see Sterling & Shapiro, "The Art of
   Prolog", 2nd ed., MIT Press 1994, ch. 4-6, and Bratko, "Prolog
   Programming for Artificial Intelligence", ch. 2-5). No FFI, threads,
   clock or randomness: identical inputs give identical outputs under both
   MLton and Poly/ML. All solving uses the occurs-checked unifier by
   default, so the engine never builds a cyclic term.

   Terms:
     - `Var s`            a logical variable named s
     - `Atom s`           an atom / 0-arity constant (`[]`, `foo`, `!` ...)
     - `Int n`            an integer term
     - `Compound (f, xs)` a compound term with functor f and arguments xs

   Prolog lists use the classic cons encoding: the empty list is the atom
   `[]` (`listNil`) and `[H|T]` is `Compound (".", [H, T])`. `fromList`
   builds a proper list from ML terms and `toList` recovers it. *)

signature PROLOG =
sig
  datatype term =
      Var of string
    | Atom of string
    | Int of int
    | Compound of string * term list

  (* A lazy stream of solutions, forced on demand for backtracking. *)
  datatype 'a stream = Nil | Cons of 'a * (unit -> 'a stream)

  type clause                              (* a Horn clause: Head :- Body *)
  type db                                  (* an ordered clause database  *)
  type subst                               (* a variable binding environment *)
  type solution = (string * term) list     (* bindings of the query variables *)

  (* ---- term / list helpers ---- *)
  val cut     : term                       (* the goal `!`               *)
  val listNil : term                       (* the atom `[]`              *)
  val fromList : term list -> term          (* [t1,..,tn] as a cons list  *)
  val toList  : term -> term list option    (* recover a proper list      *)

  (* ---- clause / database construction ---- *)
  val fact    : term -> clause              (* `Head.`                    *)
  val rule    : term * term list -> clause  (* `Head :- B1, .., Bn.`       *)
  val emptyDb : db
  val db      : clause list -> db           (* clauses tried in list order *)
  val add     : db -> clause -> db          (* append a clause at the end  *)

  (* ---- unification (Robinson) ---- *)
  val emptySubst   : subst
  val unify        : term * term -> subst -> subst option  (* occurs-checked  *)
  val unifyNoCheck : term * term -> subst -> subst option  (* no occurs-check *)
  val walk         : term * subst -> term    (* follow top-level bindings   *)
  val resolve      : subst -> term -> term   (* apply subst everywhere      *)
  val occurs       : string * term * subst -> bool

  (* ---- SLD resolution (depth-first, left-to-right, occurs-checked) ----
     A query is a conjunction of goals (a `term list`). Cut prunes back to
     the clause activation it is syntactically in; `,`/2 and `;`/2 goal
     terms are supported with the standard cut-transparency. A goal that is
     a variable is called: a cut in the term it is bound to is local to that
     term. Residual variables of a solution are reported as `_G0, _G1, ...`,
     skipping names the query uses. `take n` searches for at most n
     solutions (none if n <= 0). *)
  val prove        : db -> term list -> subst stream
  val solve        : db -> term list -> solution stream
  val solutions    : db -> term list -> solution list  (* force all (finite) *)
  val take         : int -> 'a stream -> 'a list
  val streamToList : 'a stream -> 'a list

  (* ---- pretty printing (deterministic; lists shown as [a,b|T]) ---- *)
  val termToString     : term -> string
  val solutionToString : solution -> string
end
