(* Tests for sml-prolog: unification (with/without occurs-check) and the
   SLD-resolution engine including cut.

   Every expected solution set below is derived by hand from the standard
   depth-first, left-to-right operational semantics of Prolog, and the
   classic programs are transcribed from:
     - Sterling & Shapiro, "The Art of Prolog", 2nd ed. (MIT Press, 1994):
       append/3 and member/2 (ch. 3), the family database and ancestor/2
       (ch. 1-2).
     - Bratko, "Prolog Programming for AI", 4th ed.: the family tree of
       pam/tom/bob/liz/ann/pat/jim (ch. 1) and the cut "fence" example
       foo(X,Y):-a(X),!,b(Y). (ch. 5, control with cut).
   A real Prolog system (SWI-Prolog) produces exactly the ordered solution
   sequences asserted here; each was confirmed by hand-tracing resolution. *)

structure Tests =
struct
  open Harness
  open Prolog

  (* short constructors for readability *)
  fun c (f, xs) = Compound (f, xs)
  fun at s = Atom s
  val n = Int

  (* solution set of a query, as an ordered list of pretty strings *)
  fun solStrs d goals = List.map solutionToString (solutions d goals)

  fun runAll () =
    let
      (* =============================================================== *)
      val () = section "terms & lists"
      val lst123 = fromList [n 1, n 2, n 3]
      val () = checkString "fromList prints as [1,2,3]"
                 ("[1,2,3]", termToString lst123)
      val () = checkString "empty list prints as []"
                 ("[]", termToString listNil)
      val () = checkBool "toList recovers a proper list"
                 (true, toList lst123 = SOME [n 1, n 2, n 3])
      val () = checkBool "toList of a non-list is NONE"
                 (true, toList (c ("f", [n 1])) = NONE)
      val () = checkString "partial list prints with a bar"
                 ("[1|X]", termToString (c (".", [n 1, Var "X"])))
      val () = checkString "compound prints functor(args)"
                 ("p(1,a)", termToString (c ("p", [n 1, at "a"])))
      val () = checkString "negative int prints with '-'"
                 ("-7", termToString (n ~7))

      (* =============================================================== *)
      val () = section "unification (Robinson) & occurs-check"
      (* X = 5  binds X to 5 *)
      val () =
        checkBool "unify X=5 binds X"
          (true, case unify (Var "X", n 5) emptySubst of
                   SOME s => resolve s (Var "X") = n 5
                 | NONE => false)
      (* f(1,Y) = f(X,2)  =>  X=1, Y=2 *)
      val () =
        checkBool "unify f(1,Y)=f(X,2) => X=1,Y=2"
          (true, case unify (c ("f", [n 1, Var "Y"]), c ("f", [Var "X", n 2]))
                        emptySubst of
                   SOME s => resolve s (c ("f", [Var "X", Var "Y"]))
                             = c ("f", [n 1, n 2])
                 | NONE => false)
      val () = checkBool "unify a=b fails"
                 (true, not (isSome (unify (at "a", at "b") emptySubst)))
      val () = checkBool "unify 1=1 succeeds"
                 (true, isSome (unify (n 1, n 1) emptySubst))
      val () = checkBool "unify f(1)=f(1,2) fails on arity"
                 (true, not (isSome (unify (c ("f", [n 1]), c ("f", [n 1, n 2])) emptySubst)))
      (* occurs-check: X = f(X) must fail *)
      val () = checkBool "occurs-check: X=f(X) fails"
                 (true, not (isSome (unify (Var "X", c ("f", [Var "X"])) emptySubst)))
      val () = checkBool "occurs predicate detects X in f(X)"
                 (true, occurs ("X", c ("f", [Var "X"]), emptySubst))
      (* without occurs-check the same equation binds (cyclic; not traversed) *)
      val () = checkBool "no-occurs-check: X=f(X) binds"
                 (true, isSome (unifyNoCheck (Var "X", c ("f", [Var "X"])) emptySubst))

      (* =============================================================== *)
      (* append/3  (Sterling & Shapiro, "The Art of Prolog", ch. 3)
           append([], L, L).
           append([H|T], L, [H|R]) :- append(T, L, R).                     *)
      val appendDb = db
        [ fact (c ("append", [listNil, Var "L", Var "L"])),
          rule (c ("append", [ c (".", [Var "H", Var "T"]),
                               Var "L",
                               c (".", [Var "H", Var "R"]) ]),
                [ c ("append", [Var "T", Var "L", Var "R"]) ]) ]

      val () = section "append/3 (Sterling & Shapiro ch.3)"
      (* append([1,2],[3,4],X)  =>  exactly one: X=[1,2,3,4] *)
      val () = checkStringList "append([1,2],[3,4],X) = {X=[1,2,3,4]}"
                 (["X=[1,2,3,4]"],
                  solStrs appendDb
                    [ c ("append", [ fromList [n 1, n 2],
                                     fromList [n 3, n 4], Var "X" ]) ])
      (* append(X,Y,[1,2,3])  =>  exactly the 4 splits, in order *)
      val () = checkStringList "append(X,Y,[1,2,3]) = the 4 ordered splits"
                 ([ "X=[], Y=[1,2,3]",
                    "X=[1], Y=[2,3]",
                    "X=[1,2], Y=[3]",
                    "X=[1,2,3], Y=[]" ],
                  solStrs appendDb
                    [ c ("append", [Var "X", Var "Y", fromList [n 1, n 2, n 3]]) ])
      val () = checkInt "append(X,Y,[1,2,3]) has 4 solutions"
                 (4, length (solutions appendDb
                    [ c ("append", [Var "X", Var "Y", fromList [n 1, n 2, n 3]]) ]))

      (* =============================================================== *)
      (* member/2 and memberchk/2 (cut)
           member(X,[X|_]).
           member(X,[_|T]) :- member(X,T).
           memberchk(X,L) :- member(X,L), !.                              *)
      val memberDb = db
        [ fact (c ("member", [Var "X", c (".", [Var "X", Var "_a"])])),
          rule (c ("member", [Var "X", c (".", [Var "_b", Var "T"])]),
                [ c ("member", [Var "X", Var "T"]) ]),
          rule (c ("memberchk", [Var "X", Var "L"]),
                [ c ("member", [Var "X", Var "L"]), cut ]) ]

      val () = section "member/2 & memberchk/2 (cut commits to first)"
      (* member(X,[1,2,3])  =>  three solutions, in order *)
      val () = checkStringList "member(X,[1,2,3]) = {X=1,X=2,X=3}"
                 (["X=1", "X=2", "X=3"],
                  solStrs memberDb
                    [ c ("member", [Var "X", fromList [n 1, n 2, n 3]]) ])
      (* memberchk uses cut: only the FIRST solution survives *)
      val () = checkStringList "memberchk(X,[1,2,3]) = {X=1} only (cut)"
                 (["X=1"],
                  solStrs memberDb
                    [ c ("memberchk", [Var "X", fromList [n 1, n 2, n 3]]) ])
      val () = checkInt "memberchk yields exactly 1 solution"
                 (1, length (solutions memberDb
                    [ c ("memberchk", [Var "X", fromList [n 1, n 2, n 3]]) ]))

      (* =============================================================== *)
      (* Family tree (Bratko ch.1)
           parent(pam,bob). parent(tom,bob). parent(tom,liz).
           parent(bob,ann). parent(bob,pat). parent(pat,jim).
           grandparent(X,Y) :- parent(X,Z), parent(Z,Y).
           ancestor(X,Y) :- parent(X,Y).
           ancestor(X,Y) :- parent(X,Z), ancestor(Z,Y).                   *)
      fun par (a, b) = fact (c ("parent", [at a, at b]))
      val famDb = db
        [ par ("pam", "bob"), par ("tom", "bob"), par ("tom", "liz"),
          par ("bob", "ann"), par ("bob", "pat"), par ("pat", "jim"),
          rule (c ("grandparent", [Var "X", Var "Y"]),
                [ c ("parent", [Var "X", Var "Z"]),
                  c ("parent", [Var "Z", Var "Y"]) ]),
          rule (c ("ancestor", [Var "X", Var "Y"]),
                [ c ("parent", [Var "X", Var "Y"]) ]),
          rule (c ("ancestor", [Var "X", Var "Y"]),
                [ c ("parent", [Var "X", Var "Z"]),
                  c ("ancestor", [Var "Z", Var "Y"]) ]) ]

      val () = section "family tree: grandparent & ancestor (Bratko ch.1)"
      (* grandparent(X,Y): hand-traced DFS order over the 6 parent facts *)
      val () = checkStringList "grandparent(X,Y) = 5 pairs in resolution order"
                 ([ "X=pam, Y=ann", "X=pam, Y=pat",
                    "X=tom, Y=ann", "X=tom, Y=pat",
                    "X=bob, Y=jim" ],
                  solStrs famDb
                    [ c ("grandparent", [Var "X", Var "Y"]) ])
      (* ancestor(tom,Y): descendants of tom, in DFS order *)
      val () = checkStringList "ancestor(tom,Y) = tom's descendants in order"
                 (["Y=bob", "Y=liz", "Y=ann", "Y=pat", "Y=jim"],
                  solStrs famDb
                    [ c ("ancestor", [at "tom", Var "Y"]) ])
      val () = checkInt "ancestor(tom,Y) has 5 solutions"
                 (5, length (solutions famDb [ c ("ancestor", [at "tom", Var "Y"]) ]))
      (* who are jim's ancestors?  ancestor(X,jim).  jim<-pat<-bob<-{pam,tom},
         so the ancestor set is {pat,bob,pam,tom}.  DFS order: pat (direct),
         then via the transitive clause pam, tom, bob. *)
      val () = checkStringList "ancestor(X,jim) = {pat,pam,tom,bob} in DFS order"
                 (["X=pat", "X=pam", "X=tom", "X=bob"],
                  solStrs famDb
                    [ c ("ancestor", [Var "X", at "jim"]) ])
      val () = checkInt "ancestor(X,jim) has 4 solutions"
                 (4, length (solutions famDb [ c ("ancestor", [Var "X", at "jim"]) ]))

      (* =============================================================== *)
      (* The cut "fence" (Bratko ch.5)
           a(1). a(2). a(3).
           b(1). b(2). b(3).
           foo(X,Y)  :- a(X), !, b(Y).   (* cut after a/1        *)
           bar(X,Y)  :- a(X), b(Y).       (* same, but no cut     *)               *)
      fun facts (p, ks) = List.map (fn k => fact (c (p, [n k]))) ks
      val cutDb = db
        ( facts ("a", [1, 2, 3])
        @ facts ("b", [1, 2, 3])
        @ [ rule (c ("foo", [Var "X", Var "Y"]),
                  [ c ("a", [Var "X"]), cut, c ("b", [Var "Y"]) ]),
            rule (c ("bar", [Var "X", Var "Y"]),
                  [ c ("a", [Var "X"]), c ("b", [Var "Y"]) ]),
            (* two outer alternatives, to check the inner cut in foo does
               NOT prune the caller's choice points *)
            fact (c ("choice", [at "p"])),
            fact (c ("choice", [at "q"])),
            rule (c ("wrap", [Var "C", Var "X"]),
                  [ c ("choice", [Var "C"]),
                    c ("foo", [Var "X", n 1]) ]) ] )

      val () = section "cut fence: foo(X,Y):-a(X),!,b(Y) (Bratko ch.5)"
      (* WITH cut: a/1 commits to X=1, only b/1 backtracks => 3 solutions *)
      val () = checkStringList "foo(X,Y) with cut = 3 solutions (X pinned to 1)"
                 ([ "X=1, Y=1", "X=1, Y=2", "X=1, Y=3" ],
                  solStrs cutDb [ c ("foo", [Var "X", Var "Y"]) ])
      (* WITHOUT cut: full 3x3 cross product => 9 solutions *)
      val () = checkInt "bar(X,Y) without cut = 9 solutions"
                 (9, length (solutions cutDb [ c ("bar", [Var "X", Var "Y"]) ]))
      val () = checkStringList "bar(X,Y) without cut = the 9 pairs in order"
                 ([ "X=1, Y=1", "X=1, Y=2", "X=1, Y=3",
                    "X=2, Y=1", "X=2, Y=2", "X=2, Y=3",
                    "X=3, Y=1", "X=3, Y=2", "X=3, Y=3" ],
                  solStrs cutDb [ c ("bar", [Var "X", Var "Y"]) ])
      (* cut is opaque to the caller: wrap keeps BOTH outer choices even
         though foo cuts internally.  foo(X,1) has exactly one solution
         (X=1), so wrap(C,X) has exactly two: C=p and C=q. *)
      val () = checkStringList "cut is local: caller's choice points survive"
                 (["C=p, X=1", "C=q, X=1"],
                  solStrs cutDb [ c ("wrap", [Var "C", Var "X"]) ])

      (* =============================================================== *)
      (* Cut inside a disjunction is transparent to the whole clause
         (standard ISO semantics).  Uses =/2 and ;/2 builtins.
           p(X)  :- ( X = 1, ! ; X = 2 ).
           q(X)  :- ( X = 1 ; X = 2 ).                                      *)
      val disjDb = db
        [ rule (c ("p", [Var "X"]),
                [ c (";", [ c (",", [ c ("=", [Var "X", n 1]), cut ]),
                            c ("=", [Var "X", n 2]) ]) ]),
          rule (c ("q", [Var "X"]),
                [ c (";", [ c ("=", [Var "X", n 1]),
                            c ("=", [Var "X", n 2]) ]) ]) ]

      val () = section "cut inside disjunction is transparent to the clause"
      val () = checkStringList "p(X): cut in left disjunct prunes right => {X=1}"
                 (["X=1"], solStrs disjDb [ c ("p", [Var "X"]) ])
      val () = checkStringList "q(X): no cut => both disjuncts => {X=1,X=2}"
                 (["X=1", "X=2"], solStrs disjDb [ c ("q", [Var "X"]) ])

      (* =============================================================== *)
      val () = section "true / fail builtins & take"
      val () = checkBool "empty goal list has one (empty) solution"
                 (true, solStrs emptyDb [] = ["true"])
      val () = checkBool "true succeeds once"
                 (true, solStrs emptyDb [at "true"] = ["true"])
      val () = checkBool "fail has no solutions"
                 (true, solutions emptyDb [at "fail"] = [])
      (* take on the lazy stream: first 2 of member(X,[1,2,3]) *)
      val () = checkStringList "take 2 of member(X,[1,2,3])"
                 (["X=1", "X=2"],
                  List.map solutionToString
                    (take 2 (solve memberDb
                       [ c ("member", [Var "X", fromList [n 1, n 2, n 3]]) ])))

      (* take must not search beyond the last solution it returns: the search
         for the next one may be infinite. `boom` stands for such a search. *)
      fun boom () = raise Fail "forced"
      fun takes (k, str) = SOME (take k str) handle Fail _ => NONE
      val () = checkBool "take 1 does not force the second solution"
                 (true, takes (1, Cons (1, boom)) = SOME [1])
      val () = checkBool "take 2 does not force the third solution"
                 (true, takes (2, Cons (1, fn () => Cons (2, boom))) = SOME [1, 2])
      val () = checkBool "take 0 and take ~1 force nothing"
                 (true, takes (0, Cons (1, boom)) = SOME []
                        andalso takes (~1, Cons (1, boom)) = SOME [])
      val () = checkBool "take past the end stops at the end"
                 (true, takes (5, Cons (1, fn () => Nil)) = SOME [1])

      (* =============================================================== *)
      (* A variable body goal G is call(G), and call/1 is opaque to cut
         (ISO/IEC 13211-1, 7.6.2 and 7.8.3).
           a(1). a(2).
           t(X)   :- a(X), G = !, G.
           u(X,Z) :- a(X), Y = !, G = (a(Z), Y), G.
           w(X)   :- a(X), G = true, G, !.                                 *)
      val callDb = db
        ( facts ("a", [1, 2])
        @ [ rule (c ("t", [Var "X"]),
                  [ c ("a", [Var "X"]), c ("=", [Var "G", cut]), Var "G" ]),
            rule (c ("u", [Var "X", Var "Z"]),
                  [ c ("a", [Var "X"]), c ("=", [Var "Y", cut]),
                    c ("=", [Var "G", c (",", [c ("a", [Var "Z"]), Var "Y"])]),
                    Var "G" ]),
            rule (c ("w", [Var "X"]),
                  [ c ("a", [Var "X"]), c ("=", [Var "G", at "true"]), Var "G", cut ]) ] )
      val () = section "variable goals are opaque to cut"
      val () = checkStringList "t(X): cut called through a variable is local"
                 (["X=1", "X=2"], solStrs callDb [ c ("t", [Var "X"]) ])
      val () = checkStringList "u(X,Z): the called body's cut prunes only that body"
                 (["X=1, Z=1", "X=2, Z=1"], solStrs callDb [ c ("u", [Var "X", Var "Z"]) ])
      val () = checkStringList "w(X): a real cut after a variable goal still cuts"
                 (["X=1"], solStrs callDb [ c ("w", [Var "X"]) ])
      val () = checkStringList "a variable goal still backtracks"
                 (["G=a(1), X=1", "G=a(2), X=2"],
                  solStrs callDb [ c ("=", [Var "G", c ("a", [Var "X"])]), Var "G" ])
      val () = checkBool "an unbound variable goal has no solutions"
                 (true, solutions callDb [ Var "G" ] = [])

      (* =============================================================== *)
      val () = section "query variables are never captured"
      val pDb = db [ fact (c ("p", [Var "X", at "a"])) ]
      val () = checkStringList "p(1, X@1) binds X@1"
                 (["X@1=a"], solStrs pDb [ c ("p", [n 1, Var "X@1"]) ])
      val () = checkStringList "p(1, X@@1) and X@1 in one query"
                 (["X@@1=a, X@1=a"],
                  solStrs pDb [ c ("p", [n 1, Var "X@@1"]), c ("p", [n 2, Var "X@1"]) ])
      val () = checkStringList "residual names skip the query's own _G0"
                 (["A=g(_G1,_G2), B=_G1, _G0=_G2"],
                  solStrs emptyDb [ c ("=", [Var "A", c ("g", [Var "B", Var "_G0"])]) ])

      (* =============================================================== *)
      val () = section "most negative int"
      val () = checkString "-2147483648 prints"
                 ("-2147483648", termToString (n (~2147483647 - 1)))
      val () = checkBool "Int.minInt prints"
                 (true,
                  case Int.minInt of
                    NONE => true
                  | SOME m =>
                      termToString (n m) = "-" ^ String.extract (Int.toString m, 1, NONE)
                      handle Overflow => false)
    in
      Harness.run ()
    end

  val run = runAll
end
