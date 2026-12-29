(* prolog.sml

   A pure SML Prolog interpreter core: first-order terms, Robinson
   unification with an optional occurs-check, a Horn-clause database, and an
   SLD-resolution engine implemented in success/failure continuation-passing
   style (the classic technique for embedding Prolog in ML — it threads a
   "cut barrier" continuation so that cut prunes exactly the choice points of
   its own clause activation).

   Nothing here uses FFI, threads, the clock or randomness; results are a
   deterministic function of the inputs, byte-identical under MLton and
   Poly/ML. Internal variable renaming uses a per-query counter, and every
   reported solution has its residual variables renamed to canonical
   `_G0, _G1, ...` names in order of first appearance, so the printed output
   never depends on the counter's exact values. *)

structure Prolog :> PROLOG =
struct

  datatype term =
      Var of string
    | Atom of string
    | Int of int
    | Compound of string * term list

  datatype 'a stream = Nil | Cons of 'a * (unit -> 'a stream)

  (* a clause is Head :- Body (Body = [] for a fact) *)
  type clause = term * term list
  type db = clause list
  type subst = (string * term) list
  type solution = (string * term) list

  (* ---------------------------------------------------------------- *)
  (* term / list helpers                                              *)
  (* ---------------------------------------------------------------- *)
  val cut = Atom "!"
  val listNil = Atom "[]"
  fun cons (h, t) = Compound (".", [h, t])
  fun fromList xs = List.foldr cons listNil xs

  fun toList t =
    case t of
      Atom "[]" => SOME []
    | Compound (".", [h, tl]) =>
        (case toList tl of SOME rest => SOME (h :: rest) | NONE => NONE)
    | _ => NONE

  (* ---------------------------------------------------------------- *)
  (* clause / database construction                                   *)
  (* ---------------------------------------------------------------- *)
  fun fact h = (h, [])
  fun rule (h, b) = (h, b)
  val emptyDb : db = []
  fun db cs = cs
  fun add d c = d @ [c]

  fun functorArity t =
    case t of
      Atom s => SOME (s, 0)
    | Compound (f, xs) => SOME (f, List.length xs)
    | _ => NONE

  (* ---------------------------------------------------------------- *)
  (* substitution & unification                                       *)
  (* ---------------------------------------------------------------- *)
  val emptySubst : subst = []

  fun lookup (x, s) =
    case List.find (fn (y, _) => y = x) s of
      SOME (_, t) => SOME t
    | NONE => NONE

  (* follow variable bindings at the top level only *)
  fun walk (t, s) =
    case t of
      Var x => (case lookup (x, s) of SOME t' => walk (t', s) | NONE => t)
    | _ => t

  (* does variable x occur anywhere in t (after walking)? *)
  fun occurs (x, t, s) =
    case walk (t, s) of
      Var y => x = y
    | Compound (_, args) => List.exists (fn a => occurs (x, a, s)) args
    | _ => false

  (* Robinson unification. `occ` toggles the occurs-check. *)
  fun unifyWith occ =
    let
      fun uni (t1, t2) s =
        let val t1 = walk (t1, s) and t2 = walk (t2, s)
        in
          case (t1, t2) of
            (Var x, Var y) => if x = y then SOME s else SOME ((x, t2) :: s)
          | (Var x, _) =>
              if occ andalso occurs (x, t2, s) then NONE else SOME ((x, t2) :: s)
          | (_, Var y) =>
              if occ andalso occurs (y, t1, s) then NONE else SOME ((y, t1) :: s)
          | (Atom a, Atom b) => if a = b then SOME s else NONE
          | (Int a, Int b) => if a = b then SOME s else NONE
          | (Compound (f, a1), Compound (g, a2)) =>
              if f = g andalso List.length a1 = List.length a2
              then uniList (a1, a2) s
              else NONE
          | _ => NONE
        end
      and uniList ([], []) s = SOME s
        | uniList (x :: xs, y :: ys) s =
            (case uni (x, y) s of SOME s' => uniList (xs, ys) s' | NONE => NONE)
        | uniList _ _ = NONE
    in
      uni
    end

  fun unify (a, b) s = unifyWith true (a, b) s
  fun unifyNoCheck (a, b) s = unifyWith false (a, b) s

  (* fully apply a substitution to a term *)
  fun resolve s t =
    case walk (t, s) of
      Compound (f, args) => Compound (f, List.map (resolve s) args)
    | other => other

  (* ---------------------------------------------------------------- *)
  (* variable renaming (fresh clause instances)                       *)
  (* ---------------------------------------------------------------- *)
  fun renameTerm (sep, gen) t =
    case t of
      Var x => Var (x ^ sep ^ Int.toString gen)
    | Compound (f, args) => Compound (f, List.map (renameTerm (sep, gen)) args)
    | other => other

  fun renameClause tag (h, b) =
    (renameTerm tag h, List.map (renameTerm tag) b)

  (* A separator that occurs in no variable name of the query ("@" unless
     the query itself uses it), so that a renamed clause variable can never
     be spelled like one of the query's own variables. *)
  fun separatorFor goals =
    let
      fun mentions sep t =
        case t of
          Var x => String.isSubstring sep x
        | Compound (_, args) => List.exists (mentions sep) args
        | _ => false
      fun pick sep = if List.exists (mentions sep) goals then pick (sep ^ "@") else sep
    in
      pick "@"
    end

  (* The body a variable goal stands for: bindings are followed through `,`
     and `;`, so that control constructs reached through inner variables are
     already in place when the body is called. *)
  fun calledBody s t =
    case walk (t, s) of
      t' as Compound (f, [a, b]) =>
        if f = "," orelse f = ";"
        then Compound (f, [calledBody s a, calledBody s b])
        else t'
    | t' => t'

  (* ---------------------------------------------------------------- *)
  (* SLD resolution (CPS with a cut barrier)                          *)
  (*                                                                  *)
  (*   sc : subst -> (unit -> subst stream) -> subst stream           *)
  (*        success continuation; given the solution's subst and a    *)
  (*        failure continuation for further solutions, yields the    *)
  (*        remaining answer stream.                                  *)
  (*   fc : unit -> subst stream    backtracking continuation.        *)
  (*   cutfc : unit -> subst stream the failure continuation in       *)
  (*        effect when the current clause body was entered; running  *)
  (*        it discards every choice point created since then.        *)
  (* ---------------------------------------------------------------- *)
  fun prove (clauses : db) (goals : term list) : subst stream =
    let
      val counter = ref 0
      val sep = separatorFor goals
      fun fresh () = (counter := !counter + 1; (sep, !counter))

      (* solve a conjunction of goals *)
      fun solveSeq [] s cutfc sc fc = sc s fc
        | solveSeq (g :: gs) s cutfc sc fc =
            solveGoal g gs s cutfc sc fc

      (* solve goal g, then the remaining conjunction gs *)
      and solveGoal (g as Var _) gs s cutfc sc fc =
            (* a variable goal G is call(G), which is opaque to cut: run its
               binding with `fc` as its own cut barrier. *)
            (case calledBody s g of
               Var _ => fc ()
             | body =>
                 solveGoal body [] s fc
                   (fn s' => fn fc' => solveSeq gs s' cutfc sc fc')
                   fc)
        | solveGoal g gs s cutfc sc fc =
        case g of
          Atom "!" =>
            (* cut: continue with gs, but backtracking past the cut jumps to
               the clause's cut barrier, discarding left choice points and
               remaining clauses of this predicate. *)
            solveSeq gs s cutfc sc cutfc
        | Atom "true" => solveSeq gs s cutfc sc fc
        | Atom "fail" => fc ()
        | Atom "false" => fc ()
        | Compound (",", [a, b]) =>
            (* conjunction is transparent to cut: same cutfc *)
            solveSeq (a :: b :: gs) s cutfc sc fc
        | Compound (";", [a, b]) =>
            (* disjunction is transparent to cut: both branches share cutfc,
               so a cut inside either commits the whole enclosing clause. *)
            solveSeq (a :: gs) s cutfc sc
              (fn () => solveSeq (b :: gs) s cutfc sc fc)
        | Compound ("=", [a, b]) =>
            (* unification builtin (occurs-checked) *)
            (case unify (a, b) s of
               SOME s' => solveSeq gs s' cutfc sc fc
             | NONE => fc ())
        | goal =>
            (* user-defined predicate: try each matching clause in order *)
            let
              val fa = functorArity goal
              fun matches (h, _) =
                (case (fa, functorArity h) of
                   (SOME p, SOME q) => p = q
                 | _ => false)
              val candidates = List.filter matches clauses
              fun tryClauses [] = fc ()
                | tryClauses (cl :: more) =
                    let
                      val (h, b) = renameClause (fresh ()) cl
                    in
                      case unify (goal, h) s of
                        NONE => tryClauses more
                      | SOME s' =>
                          (* The cut barrier for this clause body is `fc`: a
                             cut discards all remaining clauses of this call
                             AND the body's own left choice points, returning
                             control to the caller's alternatives.  When the
                             body succeeds we continue with the caller's goals
                             gs under the CALLER's cut barrier `cutfc`. *)
                          solveSeq b s' fc
                            (fn s'' => fn fc'' =>
                               solveSeq gs s'' cutfc sc fc'')
                            (fn () => tryClauses more)
                    end
            in
              tryClauses candidates
            end

      val topFail = fn () => Nil
    in
      solveSeq goals emptySubst topFail
        (fn s => fn fc => Cons (s, fc))
        topFail
    end

  (* ---------------------------------------------------------------- *)
  (* projecting solutions onto the query variables                    *)
  (* ---------------------------------------------------------------- *)
  fun addVar (x, acc) = if List.exists (fn y => y = x) acc then acc else acc @ [x]

  fun varsOf (t, acc) =
    case t of
      Var x => addVar (x, acc)
    | Compound (_, args) => List.foldl (fn (a, ac) => varsOf (a, ac)) acc args
    | _ => acc

  fun queryVars goals = List.foldl (fn (g, ac) => varsOf (g, ac)) [] goals

  (* rename residual variables of a solution to canonical _G0, _G1, ... in
     order of first appearance, so output is counter-independent. Names that
     the query itself uses are skipped. *)
  fun canonicalize bindings =
    let
      val vs = List.foldl (fn ((_, t), ac) => varsOf (t, ac)) [] bindings
      fun name _ [] = []
        | name i (v :: rest) =
            let val g = "_G" ^ Int.toString i
            in
              if List.exists (fn (q, _) => q = g) bindings then name (i + 1) (v :: rest)
              else (v, g) :: name (i + 1) rest
            end
      val renaming = name 0 vs
      fun rn t =
        case t of
          Var x => (case List.find (fn (y, _) => y = x) renaming of
                      SOME (_, z) => Var z | NONE => Var x)
        | Compound (f, args) => Compound (f, List.map rn args)
        | other => other
    in
      List.map (fn (n, t) => (n, rn t)) bindings
    end

  fun toSolution goals s =
    canonicalize (List.map (fn x => (x, resolve s (Var x))) (queryVars goals))

  fun mapStream f str =
    case str of
      Nil => Nil
    | Cons (x, k) => Cons (f x, fn () => mapStream f (k ()))

  fun solve d goals = mapStream (toSolution goals) (prove d goals)

  fun streamToList str =
    case str of Nil => [] | Cons (x, k) => x :: streamToList (k ())

  fun solutions d goals = streamToList (solve d goals)

  (* never forces the stream beyond the k-th element *)
  fun take k str =
    if k <= 0 then []
    else
      case str of
        Nil => []
      | Cons (x, kf) => if k = 1 then [x] else x :: take (k - 1) (kf ())

  (* ---------------------------------------------------------------- *)
  (* pretty printing                                                  *)
  (* ---------------------------------------------------------------- *)
  (* no negation: ~n overflows on the most negative int *)
  fun intStr n =
    String.map (fn #"~" => #"-" | ch => ch) (Int.toString n)

  fun termToString t =
    case t of
      Var x => x
    | Int n => intStr n
    | Atom a => a
    | Compound (".", [_, _]) => "[" ^ listBody t ^ "]"
    | Compound (f, args) =>
        f ^ "(" ^ String.concatWith "," (List.map termToString args) ^ ")"
  and listBody t =
    case t of
      Compound (".", [h, tl]) =>
        (case tl of
           Atom "[]" => termToString h
         | Compound (".", [_, _]) => termToString h ^ "," ^ listBody tl
         | other => termToString h ^ "|" ^ termToString other)
    | other => termToString other

  fun solutionToString [] = "true"
    | solutionToString bs =
        String.concatWith ", "
          (List.map (fn (n, t) => n ^ "=" ^ termToString t) bs)

end
