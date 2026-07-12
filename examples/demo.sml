(* demo.sml - a small Prolog program run through the sml-prolog engine.

   Builds the classic append/3 and member/2 predicates plus a family tree,
   then runs a few queries and prints their solutions. Deterministic:
   identical output on every run and under both MLton and Poly/ML. *)

open Prolog

fun c (f, xs) = Compound (f, xs)
val n = Int
fun at s = Atom s

(* --- database ------------------------------------------------------- *)
(* append([],L,L).  append([H|T],L,[H|R]) :- append(T,L,R). *)
(* member(X,[X|_]).  member(X,[_|T]) :- member(X,T). *)
(* parent facts; grandparent/2 and ancestor/2 rules. *)
fun par (a, b) = fact (c ("parent", [at a, at b]))
val program = db
  [ fact (c ("append", [listNil, Var "L", Var "L"])),
    rule (c ("append", [ c (".", [Var "H", Var "T"]), Var "L",
                         c (".", [Var "H", Var "R"]) ]),
          [ c ("append", [Var "T", Var "L", Var "R"]) ]),
    fact (c ("member", [Var "X", c (".", [Var "X", Var "_a"])])),
    rule (c ("member", [Var "X", c (".", [Var "_b", Var "T"])]),
          [ c ("member", [Var "X", Var "T"]) ]),
    par ("pam", "bob"), par ("tom", "bob"), par ("tom", "liz"),
    par ("bob", "ann"), par ("bob", "pat"), par ("pat", "jim"),
    rule (c ("grandparent", [Var "X", Var "Y"]),
          [ c ("parent", [Var "X", Var "Z"]), c ("parent", [Var "Z", Var "Y"]) ]),
    rule (c ("ancestor", [Var "X", Var "Y"]),
          [ c ("parent", [Var "X", Var "Y"]) ]),
    rule (c ("ancestor", [Var "X", Var "Y"]),
          [ c ("parent", [Var "X", Var "Z"]), c ("ancestor", [Var "Z", Var "Y"]) ]),
    (* memberchk(X,L) :- member(X,L), !.  (cut commits to the first hit) *)
    rule (c ("memberchk", [Var "X", Var "L"]),
          [ c ("member", [Var "X", Var "L"]), cut ]) ]

(* --- query runner --------------------------------------------------- *)
fun run (label, goals) =
  let
    val sols = solutions program goals
    val () = print (label ^ "\n")
    val () = print ("  " ^ Int.toString (length sols) ^ " solution(s)\n")
  in
    List.app (fn s => print ("    " ^ solutionToString s ^ "\n")) sols
  end

val () = run ( "?- append([1,2],[3,4],X).",
               [ c ("append", [ fromList [n 1, n 2], fromList [n 3, n 4], Var "X" ]) ] )
val () = print "\n"
val () = run ( "?- append(X,Y,[1,2,3]).",
               [ c ("append", [ Var "X", Var "Y", fromList [n 1, n 2, n 3] ]) ] )
val () = print "\n"
val () = run ( "?- member(X,[1,2,3]).",
               [ c ("member", [ Var "X", fromList [n 1, n 2, n 3] ]) ] )
val () = print "\n"
val () = run ( "?- memberchk(X,[1,2,3]).  (cut: first only)",
               [ c ("memberchk", [ Var "X", fromList [n 1, n 2, n 3] ]) ] )
val () = print "\n"
val () = run ( "?- grandparent(X,Y).",
               [ c ("grandparent", [ Var "X", Var "Y" ]) ] )
val () = print "\n"
val () = run ( "?- ancestor(tom,Y).",
               [ c ("ancestor", [ at "tom", Var "Y" ]) ] )
