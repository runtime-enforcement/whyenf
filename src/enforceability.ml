open Base
open MFOTL_lib

(* Save a reference to the library-level FormulaError exception before
   any local [Errors] module can shadow the name. *)
let raise_formula_error msg = raise (Errors.FormulaError msg)

open Tyformula
open Nformula

module Var = Tterm.TypedVar
module Term = Tterm

(* ------------------------------------------------------------------ *)
(* Guardedness helpers                                                  *)
(* ------------------------------------------------------------------ *)

(*
let non_monotone_predicates_of_trigger
    ~let_ctxt_mon:(let_ctxt_mon:(string, (string, Base.String.comparator_witness) Base.Set.t, Base.String.comparator_witness) Base.Map.t)
    ~let_ctxt_anti_mon:(let_ctxt_anti_mon:(string, (string, Base.String.comparator_witness) Base.Set.t, Base.String.comparator_witness) Base.Map.t)
    (p : bool) (trigger : Trigger.t) =
  let filter_mon, filter_anti_mon =
    non_monotone_predicates ~let_ctxt_mon ~let_ctxt_anti_mon trigger.Trigger.filter in
  let guard_maps = List.map trigger.Trigger.guards ~f:(fun fs ->
      non_monotone_predicates ~let_ctxt_mon ~let_ctxt_anti_mon (make_dummy (And (N, fs)))) in
  let guard_mon, guard_anti_mon =
    List.fold guard_maps
      ~f:(fun (init_mon, init_anti_mon) (mon, anti_mon) ->
          Set.union init_mon mon, Set.union init_anti_mon anti_mon)
      ~init:(Set.empty (module String), Set.empty (module String)) in
  match trigger.Trigger.guards with
  | [] ->
    if p then filter_mon, filter_anti_mon else filter_anti_mon, filter_mon
  | _ ->
    let guard_mon, guard_anti_mon =
      if p then guard_mon, guard_anti_mon else guard_anti_mon, guard_mon in
    Set.union guard_mon filter_mon,
    Set.union guard_anti_mon filter_anti_mon*)

let allow_table_guards = ref false
let table_guard_warnings : (string * string) list ref = ref []

(* The (table-name, body) pairs for every unbounded table that was pulled as a
   guard during the most recent [enforce] call.  This is an over-approximation:
   guards pulled to characterise filter-only let definitions are never scanned
   at run time.  Callers filter this against the compiled program's complexity
   before reporting (see [Compiler.run]). *)
let last_table_guard_warnings () : (string * string) list =
  List.rev !table_guard_warnings

(* Set [ENFGUARD_DEBUG_TYPES] in the environment to dump the per-formula
   enforceability typing trace ([types: …] / [type(…) = …]).  Off by default so
   it does not pollute the tool's stdout (which tests diff against expected). *)
let debug_types =
  match Stdlib.Sys.getenv_opt "ENFGUARD_DEBUG_TYPES" with
  | Some ("1" | "true" | "yes") -> true
  | _ -> false

let rec pull_guard (m : GuardInfo.map) (x : Var.t) (p : bool) (trigger : Trigger.t) : Trigger.t option =
  let npg = pull_guard m x in

  let guard_quality r =
    let ld_opt = Map.find m r in
    let is_unguardable =
      match ld_opt with
      | Some ld -> Option.is_none ld.switch_pos_opt
      | None -> false
    in
    let is_table =
      match ld_opt with
      | Some ld ->
        (match ld.switch_pos_opt with
         | Some (Switch.Once _) | Some (Switch.Prev _) | Some (Switch.Since _)
         | Some (Switch.Agg _) | Some (Switch.Top _) -> true
         | _ -> false)
      | None -> false
    in
    is_unguardable, is_table, ld_opt in
  let try_pulling_guard allow_table =
    let with_existing_guard = (not (List.is_empty trigger.Trigger.guards)) &&
                              List.for_all trigger.Trigger.guards ~f:(
                                List.exists ~f:(fun guard -> match guard.form with
                                    | Predicate (r, trms) ->
                                      let is_unguardable, is_table, _ = guard_quality r in
                                      if is_unguardable || is_table && not allow_table then false
                                      else List.exists ~f:(Term.equal (Term.dummy_var x)) trms
                                    | _ -> false)) in
    if with_existing_guard
    then Some trigger
    else begin
      let base_guards = if List.is_empty trigger.Trigger.guards then [[]] else trigger.Trigger.guards in
      let rec aux p filter =
        let r =
          match filter.form, p with
          | TT, false -> Some trigger
          | FF, true  -> Some trigger
          | Predicate (r, trms), true when List.exists ~f:(Term.core_equal (Term.dummy_var x)) trms ->
            let is_unguardable, is_table, ld_opt = guard_quality r in
            if is_unguardable || (is_table && not allow_table) then (
              (*print_endline (Printf.sprintf "%s.%s is unguardable (is_unguardable=%b, is_table=%b, allow_table=%b)" r (Var.to_string x) is_unguardable is_table allow_table);*)
              None
            )
            else begin
              (if is_table then
                 let body_str = match ld_opt with
                   | Some ld -> ld.body_str
                   | None -> "?" in
                 let entry = (r, body_str) in
                 if not (List.exists !table_guard_warnings ~f:(fun (n, _) -> String.equal n r)) then
                   table_guard_warnings := entry :: !table_guard_warnings);
              Some { Trigger.guards = List.map ~f:(fun fs -> filter :: fs) base_guards;
                     filter = make_dummy TT }
            end
          | EqConst (trm, _), true when Term.equal (Term.dummy_var x) trm ->
            Some { Trigger.guards = List.map ~f:(fun fs -> filter :: fs) base_guards;
                   filter = make_dummy TT }
          | Neg f, _ ->
            Option.map (aux (not p) f) ~f:(fun trigger ->
                { trigger with Trigger.filter = ac_simplify (make_dummy (Neg trigger.Trigger.filter)) })
          | And (_, fs), true ->
            Option.map ~f:(fun (i, trigger) ->
                let a, b = List.split_n fs i in
                let form = And (N, a @ trigger.Trigger.filter :: (List.tl_exn b)) in
                let filter = ac_simplify { filter with form } in
                { trigger with Trigger.filter })
              (List.find_mapi ~f:(fun i f ->
                   Option.map ~f:(fun trigger -> (i, trigger)) (aux true f)) fs)
          | And (_, fs), false ->
            Option.map (Option.all (List.map ~f:(aux false) fs)) ~f:(fun triggers ->
                let guards = List.concat_map ~f:(fun t -> t.Trigger.guards) triggers in
                let filter = ac_simplify (make_dummy (
                    And (N, List.map ~f:(Trigger.to_formula false) triggers))) in
                { Trigger.guards; filter })
          | Or (_, fs), false ->
            Option.map ~f:(fun (i, trigger) ->
                let a, b = List.split_n fs i in
                let form = Or (N, a @ trigger.Trigger.filter :: (List.tl_exn b)) in
                let filter = ac_simplify { filter with form } in
                { trigger with Trigger.filter })
              (List.find_mapi ~f:(fun i f ->
                   Option.map ~f:(fun trigger -> (i, trigger)) (aux false f)) fs)
          | Or (_, fs), true ->
            Option.map (Option.all (List.map ~f:(aux true) fs)) ~f:(fun triggers ->
                let guards = List.concat_map ~f:(fun t -> t.Trigger.guards) triggers in
                let filter = ac_simplify (make_dummy (
                    Or (N, List.map ~f:(Trigger.to_formula true) triggers))) in
                { Trigger.guards; filter })
          | Imp (_, f1, f2), false ->
            (match aux true f1, aux false f2 with
             | Some trigger, _ ->
               Some { trigger with Trigger.filter = ac_simplify (make_dummy (Imp (N, trigger.Trigger.filter, f2))) }
             | _, Some trigger ->
               Some { trigger with Trigger.filter = ac_simplify (make_dummy (Imp (N, f1, trigger.Trigger.filter))) }
             | _ -> None)
          | Imp (_, f1, f2), true ->
            (match aux false f1, aux true f2 with
             | Some trigger1, Some trigger2 ->
               Some { trigger with Trigger.guards = trigger1.guards @ trigger2.guards }
             | _ -> None)
          | Exists (y, f), _
          | Forall (y, f), _ when not (Var.equal_ident x y) ->
            Option.map ~f:(fun trigger -> { trigger with Trigger.filter = f }) (aux p f)
          | Label (s, f), _ ->
            Option.map (aux p f) ~f:(fun trigger ->
                { trigger with Trigger.filter = { filter with form = Label (s, trigger.Trigger.filter) } })
          (* A group-by variable of an aggregation is bound by the aggregation's
             inner subformula (typically a table such as `Once`/`Since`/a let).
             Descend into that body to pull the variable's guard — this only
             succeeds for table guards, i.e. when [allow_table_guards] is set —
             while keeping the whole aggregation as the boolean filter so its
             result is still computed. *)
          | Agg (_, _, _, _, f), _
          | Top (_, _, _, _, f), _ ->
            Option.map (aux p f) ~f:(fun trigger ->
                { trigger with Trigger.filter = filter })
          | _ -> None
        in
        (*print_endline (Printf.sprintf "pull_guard.aux(%s, %s, %b) = %s"
                         (Var.to_string x) (Tyformula.to_string filter) p
                         (Option.value (Option.map ~f:Trigger.to_string r ) ~default:"None"));*)
        r in
      aux p trigger.Trigger.filter
    end in
  let _ = npg in
  let r_opt = try_pulling_guard false in
  let r_opt = match r_opt with
    | None when !allow_table_guards -> try_pulling_guard true
    | _ -> r_opt in
  (* Collapse the redundant disjuncts/conjuncts that the guard-pulling
     cross-products accumulate, so they do not compound across variables. *)
  Option.map r_opt ~f:Trigger.dedup

let normalize_trigger ?(vars=None) (m : Nformula.GuardInfo.map) (trigger : Trigger.t) (p : bool) (orig_f : Tyformula.t) : Trigger.t Verdict.v =
  let vars = match vars with
    | None -> Set.elements (fvs (trigger.Trigger.filter :: List.concat trigger.Trigger.guards))
    | Some vars -> vars in
  List.fold_right
    ~f:(fun x ->
        function
        | Verdict.Impossible e -> Verdict.Impossible e
        | Verdict.Possible [trigger] ->
          (match pull_guard m x p trigger with
           | None -> Verdict.Impossible (Verdict.Errors.ERule
                                           ("Variable " ^ Var.to_string x ^
                                            " is not guarded in " ^ Tyformula.to_string orig_f
                                            ^ " (polarity: " ^ (if p then "+" else "-") ^ ")"
                                            ^ " (computed filter: " ^ Trigger.to_string trigger ^ ")"))
           | Some trigger -> Verdict.Possible [trigger])
        | other -> other)
    ~init:(Verdict.Possible [trigger]) vars

let normalize_trigger_best_effort ?(vars=None) (m : GuardInfo.map) (trigger : Trigger.t) (p : bool) (_orig_f : Tyformula.t) : Trigger.t =
  let vars = match vars with
    | None -> Set.elements (fvs (trigger.Trigger.filter :: List.concat trigger.Trigger.guards))
    | Some vars -> vars in
  List.fold_right
    ~f:(fun x trigger ->
        match pull_guard m x p trigger with
        | None -> trigger
        | Some trigger -> trigger)
    ~init:trigger vars

(*let maps_of_lets (lets : Lformula.let_def list) =
  let pred_map =
    List.fold_left lets
      ~init:(Map.empty (module String))
      ~f:(fun lets le -> Map.update lets le.Lformula.le_name (fun _ -> predicates ~lets le.Lformula.le_body)) in
  let mon_map, anti_mon_map =
    List.fold_left lets
      ~init:(Map.empty (module String), Map.empty (module String))
      ~f:(fun (let_ctxt_mon, let_ctxt_anti_mon) le ->
          let mon, anti_mon = non_monotone_predicates ~let_ctxt_mon ~let_ctxt_anti_mon le.Lformula.le_body in
          Map.update let_ctxt_mon le.Lformula.le_name (fun _ -> mon),
          Map.update let_ctxt_anti_mon le.Lformula.le_name (fun _ -> anti_mon)) in
  pred_map, mon_map, anti_mon_map
*)
    
(* Normalize types used below: Lformula.let_extraction, Lformula.result *)

(* ------------------------------------------------------------------ *)
(* let_def / let_map types                                              *)
(* ------------------------------------------------------------------ *)

let guard_map_of_let_map (m : let_map) : GuardInfo.map =
  Map.map m ~f:(fun ld ->
      { GuardInfo.switch_pos_opt = ld.switch_pos_opt;
        body_str = Tyformula.to_string ld.body })

(* ------------------------------------------------------------------ *)
(* to_string helpers                                                    *)
(* ------------------------------------------------------------------ *)

let enf_sols_to_string enf_sols =
  Printf.sprintf "[%s]"
    (Etc.string_list_to_string (List.map enf_sols ~f:(fun (clauses, constr) ->
         Printf.sprintf "{ clauses = [%s];\n  constr = %s }"
           (Etc.string_list_to_string (List.map ~f:Clause.to_string clauses))
           (Constraints.to_string constr))))

let let_def_to_string let_def =
  let o default f x = Option.value (Option.map ~f x) ~default in
  Printf.sprintf "{ name = %s;\n  args = [%s];\n  body = %s;\n  cau_sols = %s;\n  sup_sols = %s;\n  trigger_pos_opt = %s;\n  trigger_neg_opt = %s }"
    let_def.name
    (Etc.string_list_to_string (List.map let_def.args ~f:(
         fun (v, tt_opt) -> Var.to_string v ^ o "" (fun tt -> ": " ^ Dom.tt_to_string tt) tt_opt)))
    (to_string let_def.body)
    (Verdict.to_string ~to_string:enf_sols_to_string let_def.cau_sols)
    (Verdict.to_string ~to_string:enf_sols_to_string let_def.sup_sols)
    (o "None" Switch.to_string let_def.switch_pos_opt)
    (o "None" Switch.to_string let_def.switch_neg_opt)

let let_map_to_string m =
  String.concat ~sep:"\n" (List.map ~f:(fun (key, let_def) -> key ^ " -> " ^ let_def_to_string let_def)
                             (Map.to_alist m))

(* ------------------------------------------------------------------ *)
(* merge_clauses_constr                                                 *)
(* ------------------------------------------------------------------ *)

let merge_clauses_constr clauses_constrs clauses_constrs' =
  let clauses_constrs' = Etc.cartesian [clauses_constrs; clauses_constrs'] in
  List.map clauses_constrs' ~f:(fun clauses_constrs ->
      let clauses, constrs = List.unzip clauses_constrs in
      (List.concat clauses, Constraints.ac_simplify (Constraints.CConj constrs)))

(* ------------------------------------------------------------------ *)
(* fix_predicate_names                                                  *)
(* ------------------------------------------------------------------ *)

let fix_predicate_names m pol e =
  match Map.find m e with
  | Some ({ switch_neg_opt = Some _ } as _let_def) ->
    e ^ (if pol then "_pos" else "_neg")
  | _ -> e

let fix_predicate_names_clauses_constr m =
  List.map ~f:(fun (clauses, constrs) ->
      List.map clauses ~f:(fun { Clause.trigger; effects; labels } ->
          { Clause.trigger = { Trigger.guards = List.map ~f:(List.map ~f:(map_predicate ~pol:false ~f:(fix_predicate_names m))) trigger.guards;
                               filter = map_predicate ~pol:false ~f:(fix_predicate_names m) trigger.filter };
            effects = List.map ~f:(Effect.map_predicate ~f:(fix_predicate_names m)) effects; labels }),
      constrs)

(* ------------------------------------------------------------------ *)
(* types: main enforceability type inference                            *)
(* ------------------------------------------------------------------ *)

let types (t: Enftype.t) (norm: Lformula.t) (b: Interval.v) : 'a Verdict.v =

  if debug_types then print_endline ("types: " ^ Lformula.to_string norm);

  let set_b = function
    | Interval.U a -> Interval.B (a, b)
    | B _ as i -> i in

  let dummy_for_var x = Term.dummy_for_var x in

  let lets = norm.Lformula.lets in
  let f    = norm.Lformula.formula in

  (*let _pred_map, _mon_map, _anti_mon_map = maps_of_lets lets in*)

  (* Attach a source label to every clause produced under a [Label] wrapper, so
     it propagates to the emitted rule's [@<source>] annotation. *)
  let add_clause_label (s : string) (sols : enf_sols) : enf_sols =
    Verdict.map sols ~f:(List.map ~f:(fun (clauses, constr) ->
        (List.map clauses ~f:(fun (c : Clause.t) ->
             { c with Clause.labels = s :: c.Clause.labels }), constr))) in

  (* The tables telling whether the operand of a deferred effect has held since
     its obligation started (see [Nformula.held]), as lets, in order. *)
  let held_lets : let_def list ref = ref [] in

  (* The table for ◊_i f.  [None] if its rows cannot be enumerated because a
     variable of [f] is not guarded: the effect is then applied at the
     deadline whether or not [f] has held. *)
  let held_of (m : let_map) (i : Interval.t) (f : Tyformula.t) : held option =
    let seconds s = Time.Span.min_seconds s in
    let a = seconds (Interval.left i) in
    match Interval.right i with
    | Some b when seconds b >= a ->
      let window = Interval.lclosed_rclosed_BI (Time.Span.make "0" "s")
          (Time.Span.make (Int.to_string (seconds b - a)) "s") in
      let make params f args =
        match normalize_trigger ~vars:(Some params) (guard_map_of_let_map m) (Trigger.make f) true f with
        | Possible [trigger] ->
          let trigger = { trigger with Trigger.filter = make_past_only true trigger.filter } in
          let body = make_dummy (Once (window, f)) in
          let name = match List.find !held_lets ~f:(fun h -> Tyformula.equal h.body body) with
            | Some h -> h.name
            | None ->
              let name = "Held" ^ Int.to_string (List.length !held_lets) in
              let impossible = Verdict.Impossible (Verdict.Errors.EFormula (None, f, Enftype.obs)) in
              held_lets := !held_lets @ [{
                  name; enftype_opt = None; args = List.map params ~f:(fun v -> (v, None));
                  body; origin = body; cau_sols = impossible; sup_sols = impossible;
                  switch_pos_opt = Some (Switch.Once (window, trigger));
                  switch_neg_opt = None; filter_trigger_opt = None }];
              name in
          Some { h_name = name; h_args = args; h_marker = (a = 0) }
        | _ -> None in
      let params = Set.elements (fv f) in
      (match make params f (List.map params ~f:Term.dummy_var) with
       | Some h -> Some h
       | None ->
         (* For a single event such as B(g(x)), store its arguments instead. *)
         match f.form with
         | Predicate (r, trms) ->
           (match Hashtbl.find Sig.table r with
            | Some (Sig.Pred p) ->
              let params = List.mapi p.arg_ttts ~f:(fun k (_, ttt) ->
                  match ttt with
                  | Ctxt.TConst tt -> Some ("_h" ^ Int.to_string k, tt)
                  | _ -> None) in
              (match Option.all params with
               | Some params when List.length params = List.length trms ->
                 make params (make_dummy (Predicate (r, List.map params ~f:Term.dummy_var))) trms
               | _ -> None)
            | _ -> None)
         | _ -> None)
    | _ -> None in

  (* Main auxiliary function: normalize enforceable formula *)
  let rec aux (m: let_map) (t: Enftype.t) (f: Tyformula.t) : enf_sols =
    let open Verdict in
    let  r=
      match Enftype.is_causable t, Enftype.is_suppressable t with
      | true, true -> Impossible (Errors.EFormula (Some "no formula can be both causable and suppressable", f, t))
      | true, false -> begin
          match f.form with
          | TT -> Possible [([{ Clause.trigger = Trigger.make (make_dummy TT); effects = []; labels = [] }], Constraints.CTT)]
          | Predicate (e, terms) -> begin
              match Map.find m e with
              | Some def ->
                let* solutions = def.cau_sols in
                List.map solutions ~f:(fun (clauses, constr) ->
                    [{ Clause.trigger = Trigger.make (make_dummy TT);
                       effects = [Effect.Cau ("Cau_" ^ e, terms)]; labels = [] }], constr)
              | None when Sig.mem e ->
                let enftype = Sig.enftype_of_pred e in
                if Enftype.is_causable enftype then
                  Possible [([{ Clause.trigger = Trigger.make (make_dummy TT);
                                effects = [Effect.Cau (e, terms)]; labels = [] }],
                             Constraints.CConj [Constraints.CLeq (e, enftype);
                                                Constraints.CGeq (e, Enftype.cau)])]
                else Impossible (Errors.ECast (e, Enftype.cau, enftype))
              | None -> Impossible (Errors.ECast (e, Enftype.obs, Enftype.cau))
            end
          | Neg f -> aux m (Enftype.neg t) f
          | And (_, fs) ->
            let enf_sols_list = List.map ~f:(aux m t) fs in
            let** enf_sols = all enf_sols_list in
            let solutions_comb = Etc.cartesian enf_sols in
            disjs (List.map solutions_comb ~f:(fun solutions ->
                let clauses, constrs = List.unzip solutions in
                Possible [(List.concat clauses, Constraints.CConj constrs)]))
          | Or (L, f :: fs) ->
            let* solutions = aux m t f in
            List.map solutions ~f:(fun (clauses, constr) ->
                List.map clauses ~f:(fun { Clause.trigger; effects; labels } ->
                    { Clause.trigger = { trigger with Trigger.filter = ac_simplify (make_dummy (And (N, trigger.filter :: List.map fs ~f:(fun g -> make_dummy (Neg g))))) };
                      effects; labels }),
                constr)
          | Or (R, fs) ->
            let f = List.last_exn fs in
            let fs = fs |> List.rev |> List.tl_exn |> List.rev in
            let* solutions = aux m t f in
            List.map solutions ~f:(fun (clauses, constr) ->
                List.map clauses ~f:(fun { Clause.trigger; effects; labels } ->
                    { Clause.trigger = { trigger with Trigger.filter = ac_simplify (make_dummy (And (N, trigger.filter :: List.map fs ~f:(fun g -> make_dummy (Neg g))))) };
                      effects; labels }),
                constr)
          | Or (_, fs) ->
            let rec run (left: Tyformula.t list) = function
              | [] -> Impossible (EDisj [])
              | f :: right ->
                disj (let* solutions = aux m t f in
                      List.map solutions ~f:(fun (clauses, constr) ->
                          List.map clauses ~f:(fun { Clause.trigger; effects; labels } ->
                              { Clause.trigger = { trigger with Trigger.filter = ac_simplify (make_dummy (And (N, trigger.filter :: List.map (left @ right) ~f:(fun g -> make_dummy (Neg g))))) };
                                effects; labels }),
                          constr))
                  (run (f::left) right)
            in run [] fs
          | Imp (L, f, g) ->
            let* solutions = aux m (Enftype.neg t) f in
            List.map solutions
              ~f:(fun (clauses, constr) ->
                  List.map clauses ~f:(fun { Clause.trigger; effects; labels } ->
                      { Clause.trigger = { trigger with Trigger.filter = ac_simplify (make_dummy (And (N, [trigger.filter; make_dummy (Neg g)]))) };
                        effects; labels }),
                  constr)
          | Imp (R, f, g) ->
            let* solutions = aux m t g in
            List.map solutions ~f:(fun (clauses, constr) ->
                List.map clauses ~f:(fun { Clause.trigger; effects; labels } ->
                    { Clause.trigger = { trigger with Trigger.filter = ac_simplify (make_dummy (And (N, [trigger.filter; f]))) };
                      effects; labels }),
                constr)
          | Imp (_, f, g) ->
            disj
              (let* solutions = aux m (Enftype.neg t) f in
               List.map solutions ~f:(fun (clauses, constr) ->
                   List.map clauses ~f:(fun { Clause.trigger; effects; labels } ->
                       { Clause.trigger = { trigger with Trigger.filter = ac_simplify (make_dummy (And (N, [trigger.filter; make_dummy (Neg g)]))) };
                         effects; labels }),
                   constr))
              (let* solutions = aux m t g in
               List.map solutions ~f:(fun (clauses, constr) ->
                   List.map clauses ~f:(fun { Clause.trigger; effects; labels } ->
                       { Clause.trigger = { trigger with Trigger.filter = ac_simplify (make_dummy (And (N, [trigger.filter; f]))) };
                         effects; labels }),
                   constr))
          | Exists (x, f) ->
            aux m t (subst (Map.singleton (module Var) x (dummy_for_var x)) f)
          | Forall (x, f) ->
            let** solutions = aux m t f in
            disjs (List.map solutions ~f:(fun (clauses, constr) ->
                match all (List.map clauses ~f:(fun { Clause.trigger; effects; labels } ->
                    let vars = Some (Set.elements (Effect.fvs effects)) in
                    match normalize_trigger ~vars (guard_map_of_let_map m) trigger false f with
                    | Possible [trigger] -> Possible [{ Clause.trigger; effects; labels }]
                    | Impossible error -> Impossible error)) with
                | Possible clauses -> Possible [List.concat clauses, constr]
                | Impossible errors -> Impossible errors))
          | Eventually (i, f) ->
            let** solutions = aux m t f in
            let held = held_of m (set_b i) f in
            let solutions =
              List.filter_map solutions ~f:(fun (clauses, constr) ->
                  match Option.all (List.map clauses ~f:(fun { Clause.trigger; effects; labels } ->
                      let is_trigger_trivial = match trigger.Trigger.filter.form with TT -> true | _ -> false in
                      let are_effects_simple = List.for_all effects
                          ~f:(fun effect -> match effect with Cau _ | Sup _ -> true | _ -> false) in
                      if is_trigger_trivial && are_effects_simple then
                        Some { Clause.trigger; effects = List.map effects ~f:(Effect.eventualize (set_b i) held); labels }
                      else
                        None))
                  with
                  (* Without any deferred causation, nothing guarantees that a
                     time-point exists within the interval (e.g. EVENTUALLY[5,5]
                     TRUE): only accept it if the interval contains 0. *)
                  | Some clauses when Interval.has_zero i
                                      || List.exists clauses ~f:(fun c -> not (List.is_empty c.Clause.effects)) ->
                    Some (clauses, constr)
                  | _ -> None) in
            (match solutions with
             | [] -> Impossible (
                 Errors.EFormula (Some (
                     "this is not enforceable inside " ^
                     op_to_string (make_dummy (Eventually (i, f)))), f, t))
             | solutions -> Possible solutions)
          | Until (s, i, { form = TT }, g) ->
            aux m t { f with form = Eventually (i, g) }
          | Until (_s, i, _, g) when Interval.has_zero i ->
            aux m t g
          | Next (i, f) when not (Interval.is_zero i) && Interval.has_zero i ->
            let inner_is, inner_fs = destruct_nexts f in
            let is = i :: inner_is in
            let fs = f :: inner_fs in
            (* Intermediate time-points of a chain of NEXTs are only created
               when something is due at them, so the time bounds of a chain
               cannot be guaranteed: only unbounded chains (or a single NEXT)
               are enforceable. *)
            let chain_ok = List.length is <= 1 || not (List.exists is ~f:Interval.is_bounded) in
            let is = List.map ~f:set_b is in
            let f = Option.value ~default:f (List.last fs) in
            let** solutions = aux m t f in
            let solutions = if not chain_ok then [] else solutions in
            let solutions =
              List.filter_map solutions ~f:(fun (clauses, constr) ->
                  match Option.all (List.map clauses ~f:(fun { Clause.trigger; effects; labels } ->
                      let suppressed = List.filter_map effects
                          ~f:(fun effect -> match effect with
                              | (Sup (r, trms) as p) -> Some { form = Predicate (r, trms); info = () }
                              | _ -> None) in
                      let is_trigger_trivial = match trigger.Trigger.filter.form with
                        | TT -> true
                        | _ -> List.mem suppressed trigger.filter ~equal:core_equal in
                      let are_effects_simple = List.for_all effects
                          ~f:(function Cau _ | Sup _ -> true | _ -> false) in
                      (* Causing [NEXT φ] with at least one real effect is
                         realisable (the effect is scheduled at the next time-
                         point).  Causing [NEXT ⊤] with no effect would require
                         proactively creating an empty future time-point, which
                         the runtime does not support — reject it so the formula
                         is reported non-enforceable rather than silently
                         compiled into a rule that does nothing. *)
                      if is_trigger_trivial && are_effects_simple
                         && not (List.is_empty effects) then
                        Some { Clause.trigger = Trigger.make (make_dummy TT);
                               effects = List.map effects ~f:(Effect.nextize is); labels }
                      else
                        None))
                  with | Some clauses -> Some (clauses, constr)
                       | None -> None) in
            (match solutions with
             | [] -> Impossible (
                 Errors.EFormula (Some (
                     "this is not enforceable inside " ^
                     op_to_string (make_dummy (Next (i, f)))), f, t))
             | solutions -> Possible solutions)
          | Label (s, f) -> add_clause_label s (aux m t f)
          | _ -> Impossible (Errors.EFormula (None, f, t))
        end
      | false, true -> begin
          match f.form with
          | FF -> Possible [([{ Clause.trigger = Trigger.make (make_dummy TT); effects = []; labels = [] }], Constraints.CTT)]
          | Predicate (e, terms) -> begin
              match Map.find m e with
              | Some def ->
                let* solutions = def.sup_sols in
                List.map solutions ~f:(fun (clauses, constr) ->
                    (* Sup_e is a synthetic *obligation* marker, not a present
                       event: when the suppression obligation for the let-def e
                       fires we must ASSERT (cause) Sup_e so it propagates to the
                       clauses that realise the suppression (Sup_e ⇒ ¬body).
                       Suppressing it would be a no-op under standard semantics
                       (the absent Sup_e already satisfies ¬Sup_e).  Contrast the
                       base-event case below, where e is a real present event and
                       is genuinely suppressed. *)
                    [{ Clause.trigger = Trigger.make f;
                       effects = [Effect.Cau ("Sup_" ^ e, terms)]; labels = [] }], constr)
              | None when Sig.mem e ->
                let enftype = Sig.enftype_of_pred e in
                (*print_endline ("did not find " ^ e);
                  print_endline (Printf.sprintf "case None %s %b" (Enftype.to_string enftype) (Enftype.is_suppressable enftype));*)
                if Enftype.is_suppressable enftype then
                  Possible [[{ Clause.trigger = Trigger.make f;
                               effects = [Effect.Sup (e, terms)]; labels = [] }],
                            Constraints.CConj [Constraints.CLeq (e, enftype);
                                               Constraints.CGeq (e, Enftype.sup)]]
                else Impossible (Errors.ECast (e, enftype, Enftype.sup))
              | None -> Impossible (Errors.ECast (e, Enftype.obs, Enftype.sup))
            end
          | Neg f -> aux m (Enftype.neg t) f
          | Or (_, fs) ->
            let enf_sols_list = List.map ~f:(aux m t) fs in
            let enf_sols = all enf_sols_list in
            map ~f:(fun solutions_list ->
                let solutions_comb = Etc.cartesian solutions_list in
                List.filter_map solutions_comb ~f:(fun solutions ->
                    let clauses, constrs = List.unzip solutions in
                    Some (List.concat clauses, Constraints.CConj constrs))) enf_sols
          | And (L, f :: fs) ->
            let* solutions = aux m t f in
            List.map solutions ~f:(fun (clauses, constr) ->
                List.map clauses ~f:(fun { Clause.trigger; effects; labels } ->
                    { Clause.trigger = { trigger with Trigger.filter = ac_simplify (make_dummy (And (N, trigger.filter :: fs))) };
                      effects; labels }),
                constr)
          | And (R, fs) ->
            let f = List.last_exn fs in
            let fs = fs |> List.rev |> List.tl_exn |> List.rev in
            let* solutions = aux m t f in
            List.map solutions ~f:(fun (clauses, constr) ->
                List.map clauses ~f:(fun { Clause.trigger; effects; labels } ->
                    { Clause.trigger = { trigger with Trigger.filter = ac_simplify (make_dummy (And (N, trigger.filter :: fs))) };
                      effects; labels }),
                constr)
          | And (_, fs) ->
            let rec run (left: Tyformula.t list) = function
              | [] -> Impossible (EDisj [])
              | f :: right ->
                disj (let* solutions = aux m t f in
                      List.map solutions ~f:(fun (clauses, constr) ->
                          List.map clauses ~f:(fun { Clause.trigger; effects; labels } ->
                              { Clause.trigger = { trigger with Trigger.filter = ac_simplify (make_dummy (And (N, trigger.filter :: left @ right))) };
                                effects; labels }),
                          constr))
                  (run (f::left) right)
            in run [] fs
          | Imp (L, f, g) ->
            let* solutions = aux m (Enftype.neg t) f in
            List.map solutions
              ~f:(fun (clauses, constr) ->
                  List.map clauses ~f:(fun { Clause.trigger; effects; labels } ->
                      { Clause.trigger = { trigger with Trigger.filter = ac_simplify (make_dummy (And (N, [trigger.filter; make_dummy (Neg g)]))) };
                        effects; labels }),
                  constr)
          | Imp (R, f, g) ->
            let* solutions = aux m t g in
            List.map solutions ~f:(fun (clauses, constr) ->
                List.map clauses ~f:(fun { Clause.trigger; effects; labels } ->
                    { Clause.trigger = { trigger with Trigger.filter = ac_simplify (make_dummy (And (N, [trigger.filter; f]))) };
                      effects; labels }),
                constr)
          | Imp (_, f, g) ->
            disj
              (let* solutions = aux m (Enftype.neg t) f in
               List.map solutions ~f:(fun (clauses, constr) ->
                   List.map clauses ~f:(fun { Clause.trigger; effects; labels } ->
                       { Clause.trigger = { trigger with Trigger.filter = ac_simplify (make_dummy (And (N, [trigger.filter; make_dummy (Neg g)]))) };
                         effects; labels }),
                   constr))
              (let* solutions = aux m t g in
               List.map solutions ~f:(fun (clauses, constr) ->
                   List.map clauses ~f:(fun { Clause.trigger; effects; labels } ->
                       { Clause.trigger = { trigger with Trigger.filter = ac_simplify (make_dummy (And (N, [trigger.filter; f]))) };
                         effects; labels }),
                   constr))
          | Forall (x, f) ->
            aux m t (subst (Map.singleton (module Var) x (dummy_for_var x)) f)
          | Exists (x, f) ->
            let** solutions = aux m t f in
            disjs (List.map solutions ~f:(fun (clauses, constr) ->
                match all (List.map clauses ~f:(fun { Clause.trigger; effects; labels } ->
                    let vars = Some (Set.elements (Effect.fvs effects)) in
                    match normalize_trigger ~vars (guard_map_of_let_map m) trigger true f with
                    | Possible [trigger] -> Possible [{ Clause.trigger; effects; labels }]
                    | Impossible error -> Impossible error)) with
                | Possible clauses -> Possible [List.concat clauses, constr]
                | Impossible errors -> Impossible errors))
          | Always (i, f) ->
            let* solutions = aux m t f in
            let held = held_of m (set_b i) (ac_simplify (make_dummy (Neg f))) in
            List.filter_map solutions ~f:(fun (clauses, constr) ->
                match Option.all (List.map clauses ~f:(fun { Clause.trigger; effects; labels } ->
                    let is_trigger_trivial = match trigger.Trigger.filter.form with TT -> true | _ -> false in
                    let are_effects_simple = List.for_all effects
                        ~f:(fun effect -> match effect with Cau _ -> true | _ -> false) in
                    if is_trigger_trivial && are_effects_simple then
                      Some { Clause.trigger; effects = List.map effects ~f:(Effect.eventualize (set_b i) held); labels }
                    else
                      None))
                with | Some clauses -> Some (clauses, constr)
                     | None -> None)
          | Until (s, i, f, g) when Interval.has_zero i ->
            (* f U_I g with 0 in I holds at once if g does, and later only if f holds now:
               both must be made false (making f AND g false is not enough). *)
            aux m t { f with form = Or (s, [f; g]) }
          | Until (_s, _i, f, _g) ->
            aux m t f
          | Next (i, f) when not (Interval.is_zero i) && Interval.has_zero i ->
            let inner_is, inner_fs = destruct_nexts f in
            let is = i :: inner_is in
            let fs = f :: inner_fs in
            (* Intermediate time-points of a chain of NEXTs are only created
               when something is due at them, so the time bounds of a chain
               cannot be guaranteed: only unbounded chains (or a single NEXT)
               are enforceable. *)
            let chain_ok = List.length is <= 1 || not (List.exists is ~f:Interval.is_bounded) in
            let is = List.map ~f:set_b is in
            let f = Option.value ~default:f (List.last fs) in
            let** solutions = aux m t f in
            let solutions = if not chain_ok then [] else solutions in
            let solutions =
              List.filter_map solutions ~f:(fun (clauses, constr) ->
                  match Option.all (List.map clauses ~f:(fun { Clause.trigger; effects; labels } ->
                      let are_effects_simple = List.for_all effects
                          ~f:(function Cau _ | Sup _ -> true | _ -> false) in
                      let suppressed = List.filter_map effects
                          ~f:(fun effect -> match effect with
                              | (Sup (r, trms) as p) -> Some { form = Predicate (r, trms); info = () }
                              | _ -> None) in
                      let is_trigger_trivial = match trigger.Trigger.filter.form with
                        | TT -> true
                        | _ -> List.mem suppressed trigger.filter ~equal:core_equal in
                      if is_trigger_trivial && are_effects_simple then
                        begin
                          if not (List.is_empty effects) then
                            Some { Clause.trigger = Trigger.make (make_dummy TT);
                                   effects = List.map effects ~f:(Effect.nextize is); labels }
                          else
                            None
                        end
                      else
                        None))
                  with | Some clauses -> Some (clauses, constr)
                       | None -> None) in
            (match solutions with
             | [] -> Impossible (
                 Errors.EFormula (Some (
                     "this is not enforceable inside " ^
                     op_to_string (make_dummy (Eventually (i, f)))), f, t))
             | solutions -> Possible solutions)
          | Label (s, f) -> add_clause_label s (aux m t f)
          | _ -> Impossible (Errors.EFormula (None, f, t))
        end
      | false, false -> assert false
    in
    if debug_types then
      print_endline (Printf.sprintf "type(%s, %s) = %s" (Tyformula.to_string f) (Enftype.to_string t) (Verdict.to_string r ~to_string:(fun clauses_and_constraints -> String.concat ~sep:"\n" (List.map ~f:(fun (clauses, constraints) -> "- Clauses: " ^ String.concat ~sep:"; " (List.map ~f:Clause.to_string clauses) ^ "\n    - Constraints: " ^ Constraints.to_string constraints) clauses_and_constraints))));
                     
    let r = Verdict.map r ~f:(fix_predicate_names_clauses_constr m) in
    r
  in

  let type_let_aux_sols m let_def =
    let body = let_def.body in
    let args = let_def.args |> List.map ~f:fst |> List.map ~f:Term.dummy_var in
    let cau_sols = aux m Enftype.cau body in
    let sup_sols = aux m Enftype.sup body in
    let cau_sols = Verdict.map ~f:(fix_predicate_names_clauses_constr m) cau_sols in
    let sup_sols = Verdict.map ~f:(fix_predicate_names_clauses_constr m) sup_sols in
    let set_enftype e t (clauses, constr) =
      (List.map clauses ~f:(fun (clause : Clause.t) ->
           let n =
             if Enftype.is_causable t
             then "Cau_" ^ e
             else "Sup_" ^ e in
           let g = make_dummy (Predicate (n, args)) in
           let c = { clause with Clause.
                     trigger =
                       { Trigger.guards =
                           if List.is_empty clause.trigger.guards then [[g]]
                           else List.map ~f:(fun fs -> g :: fs) clause.trigger.guards;
                         filter = clause.trigger.filter } } in
           c
         ),
       Constraints.ac_simplify (Constraints.CConj [constr; Constraints.CGeq (e, t); Constraints.CLeq (e, t)])) in
    Verdict.map ~f:(List.map ~f:(set_enftype let_def.name Enftype.cau)) cau_sols,
    Verdict.map ~f:(List.map ~f:(set_enftype let_def.name Enftype.sup)) sup_sols in

  let type_let_aux m let_def (trigger : Trigger.t) =
    let cau_sols, sup_sols = type_let_aux_sols m let_def in
    let trigger_pos = ({ trigger with Trigger.filter = make_past_only true trigger.filter } : Trigger.t)
    and trigger_neg = ({ trigger with Trigger.filter = make_past_only false trigger.filter } : Trigger.t) in
    let trigger_neg_opt =
      if equal_core_t trigger_pos.filter.form trigger_neg.filter.form
      then None
      else Some trigger_neg in
    cau_sols, sup_sols, trigger_pos, trigger_neg_opt in

  (* Detect the O(1)-incremental aggregation fast path: SUM/CNT/AVG/MIN/MAX over
     an unbounded `Once[0,∞)`.  After let-pulling, the aggregation's inner
     subformula is a [Predicate] reference to the synthesized Once let; return
     that let's name when its body is an unbounded Once. *)
  let detect_incremental_once (m : let_map) (op : Aggregation.op) (f : Tyformula.t) : string option =
    let fast = match op with
      | Aggregation.ASum | Aggregation.ACnt | Aggregation.AAvg
      | Aggregation.AMin | Aggregation.AMax -> true
      | _ -> false in
    if not fast then None
    else match (Lformula.strip_exists f).form with
      | Predicate (name, _) ->
        (match Map.find m name with
         | Some def ->
           (match (Lformula.strip_exists def.body).form with
            | Once (i, _) when Interval.is_full i -> Some name
            | _ -> None)
         | None -> None)
      | _ -> None in

  (* Lets that could only be compiled as a membership test with an unbound
     variable (see the fallback below).  Reported after the top-level formula,
     so that an unenforceable formula keeps its own error message. *)
  let unguarded_lets : Verdict.Errors.error list ref = ref [] in

  (* Type a let-bound expression *)
  let type_let ((m: let_map), (errors: Verdict.Errors.error list)) (let_def: let_def)
    : let_map * (Verdict.Errors.error list) =
    (*print_endline ("type let: " ^ let_def.name);)*)
    let open Verdict in
    let body = let_def.body in
    let args = let_def.args |> List.map ~f:fst |> List.map ~f:Term.dummy_var in
    (* Strip existential quantifiers *)
    let g = Lformula.strip_exists body in
    (* Additional check for temporal operators *)
    match g.form with
    | Since (s, i, f, g) ->
      begin
        let ft = normalize_trigger (guard_map_of_let_map m) (Trigger.make f) false body in
        let gt = normalize_trigger (guard_map_of_let_map m) (Trigger.make g) true body in
        match ft, gt with
        | Impossible error_f, Impossible error_g -> (m, error_f :: error_g :: errors)
        | Impossible error_f, _ -> (m, error_f :: errors)
        | _, Impossible error_g -> (m, error_g :: errors)
        | Possible [trigger_f], Possible [trigger_g] ->
          let _, sup_sols_f, trigger_pos_f, trigger_neg_opt_f = type_let_aux m { let_def with body = f } trigger_f in
          let cau_sols_g, sup_sols_g, trigger_pos_g, trigger_neg_opt_g = type_let_aux m { let_def with body = g } trigger_g in
          let switch_pos = Switch.Since (i, trigger_pos_f, trigger_pos_g)
          and switch_neg_opt = Option.map2 ~f:(fun trigger_neg_f trigger_neg_g -> Switch.Since (i, trigger_neg_f, trigger_neg_g)) trigger_neg_opt_f trigger_neg_opt_g in
          let cau_sols, sup_sols =
            if Interval.has_zero i then
              cau_sols_g, conj ~f:merge_clauses_constr sup_sols_f sup_sols_g
            else
              Impossible (EFormula (Some "Since's interval does not contain 0", g, Enftype.cau)),
              (* With a > 0, the witness of the since lies strictly in the
                 past, so the formula can only be falsified now by falsifying
                 its *left* operand at the current time-point. *)
              sup_sols_f
          in
          let cau_sols = Verdict.map cau_sols ~f:(fun clauses_constrs ->
              List.map clauses_constrs ~f:(fun (clauses, constr) ->
                  List.map clauses ~f:(fun { Clause.trigger; effects; labels } ->
                      let g = make_dummy (Predicate (let_def.name, args)) in
                      let filter = ac_simplify (make_dummy (
                          And (N, [trigger.filter; make_dummy (Neg g)]))) in
                      { Clause.trigger = { trigger with Trigger.filter }; effects; labels }), constr)) in
          let sup_sols = Verdict.map sup_sols ~f:(fun clauses_constrs ->
              List.map clauses_constrs ~f:(fun (clauses, constr) ->
                  List.map clauses ~f:(fun { Clause.trigger; effects; labels } ->
                      let g = make_dummy (Predicate (let_def.name, args)) in
                      let filter = ac_simplify (make_dummy (
                          And (N, [trigger.filter; g]))) in
                      { Clause.trigger = { trigger with Trigger.filter }; effects; labels }), constr)) in
          let m = Map.update m let_def.name
              ~f:(fun _ -> { let_def with cau_sols = cau_sols;
                                          sup_sols = sup_sols;
                                          switch_pos_opt = Some switch_pos;
                                          switch_neg_opt }) in
          (m, errors)
        | _ -> (m, errors)
      end
    | Once (i, f) ->
      begin
        let ft = normalize_trigger (guard_map_of_let_map m) (Trigger.make f) true body in
        match ft with
        | Impossible error_f -> (m, error_f :: errors)
        | Possible [trigger] ->
          let cau_sols, trigger_pos, trigger_neg_opt =
            if Interval.has_zero i then
              let cau_sols, _, trigger_pos, trigger_neg_opt = type_let_aux m { let_def with body = f } trigger in
              cau_sols, trigger_pos, trigger_neg_opt
            else
              let _, _, trigger_pos, trigger_neg_opt = type_let_aux m { let_def with body = f } trigger in
              Impossible (EFormula (Some "Once's interval does not contain 0", g, Enftype.cau)),
              trigger_pos, trigger_neg_opt in
          let switch_pos = Switch.Once (i, trigger_pos)
          and switch_neg_opt = Option.map ~f:(fun trigger_neg -> Switch.Now trigger_neg) trigger_neg_opt in
          let m = Map.update m let_def.name
              ~f:(fun _ -> { let_def with cau_sols = cau_sols;
                                          switch_pos_opt = Some switch_pos;
                                          switch_neg_opt }) in
          (m, errors)
        | _ -> (m, errors)
      end
    | Prev (i, f) ->
      begin
        let ft = normalize_trigger (guard_map_of_let_map m) (Trigger.make f) true body in
        match ft with
        | Impossible error_f -> (m, error_f :: errors)
        | Possible [trigger] ->
          let _, _, trigger_pos, trigger_neg_opt = type_let_aux m { let_def with body = f } trigger in
          let switch_pos = Switch.Prev (i, trigger_pos) in
          let _switch_neg_opt = Option.map ~f:(fun trigger_neg -> Switch.Now trigger_neg) trigger_neg_opt in
          let m = Map.update m let_def.name
              ~f:(fun _ -> { let_def with switch_pos_opt = Some switch_pos }) in
          (m, errors)
        | _ -> (m, errors)
      end
    | Agg (result_var, op, term, groups, f) ->
      (* Observable-only aggregation: enumerate the inner subformula f, keep the
         metadata in the switch, leave cau/sup sols Impossible. *)
      begin
        let ft = normalize_trigger (guard_map_of_let_map m) (Trigger.make f) true body in
        match ft with
        | Impossible error_f -> (m, error_f :: errors)
        | Possible [trigger] ->
          let _, _, trigger_pos, _ = type_let_aux m { let_def with body = f } trigger in
          let ai = { Nformula.ai_op = op; ai_term = term; ai_groups = groups;
                     ai_result = (result_var, snd result_var);
                     ai_incremental = detect_incremental_once m op f } in
          let m = Map.update m let_def.name
              ~f:(fun _ -> { let_def with switch_pos_opt = Some (Switch.Agg (ai, trigger_pos)) }) in
          (m, errors)
        | _ -> (m, errors)
      end
    | Top (results, fn, args, groups, f) ->
      begin
        let ft = normalize_trigger (guard_map_of_let_map m) (Trigger.make f) true body in
        match ft with
        | Impossible error_f -> (m, error_f :: errors)
        | Possible [trigger] ->
          let _, _, trigger_pos, _ = type_let_aux m { let_def with body = f } trigger in
          let ti = { Nformula.ti_fn = fn; ti_args = args; ti_groups = groups;
                     ti_results = List.map results ~f:(fun v -> (v, snd v)) } in
          let m = Map.update m let_def.name
              ~f:(fun _ -> { let_def with switch_pos_opt = Some (Switch.Top (ti, trigger_pos)) }) in
          (m, errors)
        | _ -> (m, errors)
      end
    | _ -> begin
        let arg_set = Set.of_list (module Var) (List.map ~f:fst let_def.args) in
        let vars = Set.elements (Set.union (fvs [g]) arg_set) in
        let gt = normalize_trigger ~vars:(Some vars) (guard_map_of_let_map m) (Trigger.make g) true body in
        match gt with
        | Impossible _error ->
          (*print_endline ("normalization error: " ^ Verdict.Errors.to_string _error);*)
          let filter_trigger =
            normalize_trigger_best_effort
              ~vars:(Some vars) (guard_map_of_let_map m) (Trigger.make g) true body in
          let guarded_vars = fvs (List.concat filter_trigger.guards) in
          let non_arg_fvs = Set.diff (fvs [g]) arg_set in
          let unguarded_non_args = Set.diff non_arg_fvs guarded_vars in
          let filter_trigger_opt = Some filter_trigger in
          let m = Map.update m let_def.name
              ~f:(fun _ -> { let_def with filter_trigger_opt }) in
          (* The fallback is a membership test given the let's arguments: a
             non-argument variable that no guard binds would be unbound in the
             test, which then never holds.  Reject the formula instead (the
             caller retries with table guards, which may bind it). *)
          if not (Set.is_empty unguarded_non_args) then
            unguarded_lets := !unguarded_lets @ [Verdict.Errors.ERule
                ("Variable " ^ Var.to_string (Set.min_elt_exn unguarded_non_args)
                 ^ " is not guarded in the definition of " ^ let_def.name)];
          (m, errors)
        | Possible [trigger] ->
          let cau_sols, sup_sols, trigger_pos, trigger_neg_opt = type_let_aux m let_def trigger in
          let switch_pos = Switch.Now trigger_pos
          and switch_neg_opt = Option.map ~f:(fun trigger_neg -> Switch.Now trigger_neg) trigger_neg_opt in
          let m = Map.update m let_def.name
              ~f:(fun _ -> { let_def with cau_sols = cau_sols;
                                          sup_sols = sup_sols;
                                          switch_pos_opt = Some switch_pos;
                                          switch_neg_opt }) in
          (m, errors)
        | _ -> (m, errors)
      end
  in

  let lets = List.map lets ~f:(fun le ->
      { name = le.le_name; enftype_opt = le.le_enftype; args = le.le_args;
        body = le.le_body; origin = le.le_origin;
        cau_sols = Impossible (Verdict.Errors.EFormula (None, le.le_body, Enftype.cau));
        sup_sols = Impossible (Verdict.Errors.EFormula (None, le.le_body, Enftype.sup));
        switch_pos_opt = None; switch_neg_opt = None;
        filter_trigger_opt = None }) in
  let type_let (m, errors) le =
    let m, errors = type_let (m, errors) le in
    let tag kind = Verdict.map ~f:(Constraints.tag_options (le.name ^ kind)) in
    Map.change m le.name ~f:(Option.map ~f:(fun def ->
        { def with cau_sols = tag "#cau" def.cau_sols;
                   sup_sols = tag "#sup" def.sup_sols })), errors in
  let m, errors = List.fold_left ~init:(Map.empty (module String), []) ~f:type_let lets in

  match errors with
  | [] ->
    (* The top-level formula's enforcement.  A let whose guard could not be
       pulled is recorded with [cau_sols]/[sup_sols] = Impossible but adds no
       entry to [errors] (it may still be usable as a plain filter).  If the
       top formula nevertheless depends on causing/suppressing such a let, [sols]
       comes back Impossible — surface that as an Impossible verdict so [enforce]
       retries with table guards enabled instead of handing extraction an
       unsolvable constraint system. *)
    let sols = aux m Enftype.cau f in
    (match sols, !unguarded_lets with
     | Verdict.Impossible err, _ -> Verdict.Impossible err
     | _, (_ :: _ as errs) -> Verdict.Impossible (Verdict.Errors.EConj errs)
     | _ ->
       let let_names = List.map (lets @ !held_lets) ~f:(fun le -> le.name) in
       let let_map = List.fold !held_lets ~init:m ~f:(fun m h -> Map.set m ~key:h.name ~data:h) in
       Verdict.Possible [{ let_names; let_map; sols;
                           held_names = List.map !held_lets ~f:(fun h -> h.name) }])
  | errors -> Verdict.Impossible (Verdict.Errors.EConj errors)


(* ------------------------------------------------------------------ *)
(* Error display: undo the internal rewriting so the user sees original *)
(* subformulae.  Normalization replaces temporal/existential subformulae *)
(* with fresh generated let-predicates (Exists0, Prev0, ...) whose       *)
(* [le_origin] records the original node.  When such a predicate appears  *)
(* in an error message we inline it back to its origin.                   *)
(* ------------------------------------------------------------------ *)

let inline_generated (lets : Lformula.let_def list) (form : Tyformula.t) : Tyformula.t =
  (* Generated lets are exactly those without an explicit enforcement type. *)
  let m =
    List.filter_map lets ~f:(fun le ->
        match le.Lformula.le_enftype with
        | None -> Some (le.Lformula.le_name,
                        (List.map ~f:fst le.Lformula.le_args, le.Lformula.le_origin))
        | Some _ -> None)
    |> Map.of_alist_reduce (module String) ~f:(fun a _ -> a) in
  let rec go (ff : Tyformula.t) : Tyformula.t =
    let form = match ff.form with
      | Predicate (r, trms) ->
        (match Map.find m r with
         | Some (params, origin) when List.length params = List.length trms ->
           (go (subst (Map.of_alist_exn (module Var) (List.zip_exn params trms)) origin)).form
         | _ -> ff.form)
      | TT | FF | EqConst _ -> ff.form
      | Predicate' (r, trms, f) -> Predicate' (r, trms, go f)
      | Agg (s, op, t, y, f) -> Agg (s, op, t, y, go f)
      | Top (s, op, t, y, f) -> Top (s, op, t, y, go f)
      | Exists (x, f) -> Exists (x, go f)
      | Forall (x, f) -> Forall (x, go f)
      | Let (r, e, vars, f, g) -> Let (r, e, vars, go f, go g)
      | Let' (r, e, vars, f, g) -> Let' (r, e, vars, go f, go g)
      | Neg f -> Neg (go f)
      | Prev (i, f) -> Prev (i, go f)
      | Once (i, f) -> Once (i, go f)
      | Historically (i, f) -> Historically (i, go f)
      | Eventually (i, f) -> Eventually (i, go f)
      | Always (i, f) -> Always (i, go f)
      | Next (i, f) -> Next (i, go f)
      | And (s, fs) -> And (s, List.map fs ~f:go)
      | Or (s, fs) -> Or (s, List.map fs ~f:go)
      | Imp (s, a, b) -> Imp (s, go a, go b)
      | Since (s, i, a, b) -> Since (s, i, go a, go b)
      | Until (s, i, a, b) -> Until (s, i, go a, go b)
      | Type (f, ty) -> Type (go f, ty)
      | Label (s, f) -> Label (s, go f) in
    { ff with form } in
  go form

let rec map_error_formula ~f (e : Verdict.Errors.error) : Verdict.Errors.error =
  match e with
  | Verdict.Errors.EFormula (s, form, t) -> Verdict.Errors.EFormula (s, f form, t)
  | Verdict.Errors.EConj es -> Verdict.Errors.EConj (List.map es ~f:(map_error_formula ~f))
  | Verdict.Errors.EDisj es -> Verdict.Errors.EDisj (List.map es ~f:(map_error_formula ~f))
  | (Verdict.Errors.ECast _ | Verdict.Errors.ERule _) as e -> e

(* ------------------------------------------------------------------ *)
(* Monitorability check                                                 *)
(*                                                                      *)
(* A quantified variable can only be bound by *observing* a predicate    *)
(* in which it occurs as a direct argument (or directly in an equality). *)
(* If a variable occurs only inside a function-application term — e.g.   *)
(* [y] in [A(f(x, y))] — it cannot be recovered by monitoring (the       *)
(* function is not invertible), so the formula is not monitorable and    *)
(* hence not enforceable.  Reported against the original subformula.     *)
(* ------------------------------------------------------------------ *)

let monitorability_error (orig : Tyformula.t) : (Var.t * Tyformula.t) option =
  (* Does [x] occur as a bare [Var x] argument of a predicate, or as a bare
     operand of an equality, anywhere in [f]? *)
  let binds x f =
    let is_x t = Term.equal (Term.dummy_var x) t in
    let rec go (ff : Tyformula.t) =
      match ff.form with
      | Predicate (_, trms) | Predicate' (_, trms, _) -> List.exists trms ~f:is_x
      | EqConst (trm, _) -> is_x trm
      | TT | FF -> false
      (* An aggregation binds its result variable [s] and group-by variables
         [y]: their values come from evaluating the aggregation, so they count
         as monitorable bindings. *)
      | Agg (s, _, _, y, f) -> List.mem (s :: y) x ~equal:Var.equal_ident || go f
      | Top (s, _, _, y, f) -> List.mem (s @ y) x ~equal:Var.equal_ident || go f
      | Neg f | Exists (_, f) | Forall (_, f) | Prev (_, f) | Once (_, f)
      | Historically (_, f) | Eventually (_, f) | Always (_, f) | Next (_, f)
      | Type (f, _) | Label (_, f) -> go f
      | And (_, fs) | Or (_, fs) -> List.exists fs ~f:go
      | Imp (_, a, b) | Since (_, _, a, b) | Until (_, _, a, b) -> go a || go b
      | Let (_, _, _, f, g) | Let' (_, _, _, f, g) -> go f || go g in
    go f in
  (* Smallest predicate subformula in which [x] occurs, for the message. *)
  let rec offending_pred x (ff : Tyformula.t) : Tyformula.t option =
    match ff.form with
    | Predicate (_, trms) | Predicate' (_, trms, _) ->
      if List.mem (Term.fv_list trms) x ~equal:Var.equal_ident then Some ff else None
    | TT | FF | EqConst _ -> None
    | Neg f | Exists (_, f) | Forall (_, f) | Prev (_, f) | Once (_, f)
    | Historically (_, f) | Eventually (_, f) | Always (_, f) | Next (_, f)
    | Agg (_, _, _, _, f) | Top (_, _, _, _, f) | Type (f, _) | Label (_, f) -> offending_pred x f
    | And (_, fs) | Or (_, fs) -> List.find_map fs ~f:(offending_pred x)
    | Imp (_, a, b) | Since (_, _, a, b) | Until (_, _, a, b)
    | Let (_, _, _, a, b) | Let' (_, _, _, a, b) ->
      (match offending_pred x a with Some r -> Some r | None -> offending_pred x b) in
  let rec check (ff : Tyformula.t) : (Var.t * Tyformula.t) option =
    let here = match ff.form with
      | Exists (x, f) | Forall (x, f) when Set.mem (fv f) x && not (binds x f) ->
        Some (x, Option.value (offending_pred x f) ~default:f)
      | _ -> None in
    match here with
    | Some _ -> here
    | None ->
      match ff.form with
      | TT | FF | EqConst _ | Predicate _ -> None
      | Predicate' (_, _, f)
      | Neg f | Exists (_, f) | Forall (_, f) | Prev (_, f) | Once (_, f)
      | Historically (_, f) | Eventually (_, f) | Always (_, f) | Next (_, f)
      | Agg (_, _, _, _, f) | Top (_, _, _, _, f) | Type (f, _) | Label (_, f) -> check f
      | And (_, fs) | Or (_, fs) -> List.find_map fs ~f:check
      | Imp (_, a, b) | Since (_, _, a, b) | Until (_, _, a, b)
      | Let (_, _, _, a, b) | Let' (_, _, _, a, b) ->
        (match check a with Some r -> Some r | None -> check b) in
  check orig

(* ------------------------------------------------------------------ *)
(* enforce: outer normalization + enforceability type inference        *)
(* ------------------------------------------------------------------ *)

let enforce ?(verbose=true) (norm : Lformula.t) (b : Time.Span.s) : Nformula.t =
  (*if verbose then Stdio.prerr_endline (Lformula.to_string norm);*)
  let f = norm.Lformula.formula in
  (* Report the original (pre-normalization) formula to the user, not the
     internally rewritten one. *)
  let orig = norm.Lformula.origin in
  let error_msg _f err =
    let err = map_error_formula ~f:(inline_generated norm.Lformula.lets) err in
    Stdio.print_endline ("The formula\n "
                         ^ to_string orig
                         ^ "\nis not enforceable:\n"
                         ^ Verdict.Errors.to_string (Verdict.Errors.ac_simplify err));
    raise_formula_error "this formula is not enforceable" in
  (match monitorability_error orig with
   | Some (x, sub) ->
     Stdio.print_endline ("The formula\n "
                          ^ to_string orig
                          ^ "\nis not enforceable:\nVariable "
                          ^ Var.to_string x
                          ^ " is not monitorable in "
                          ^ to_string sub
                          ^ " (it occurs only inside a function application)");
     ignore (raise_formula_error "this formula is not monitorable")
   | None -> ());
  if not (Set.is_empty (fv f)) && verbose then (
    Stdio.print_endline ("The formula\n "
                         ^ to_string orig
                         ^ "\nis not closed: free variables are "
                         ^ String.concat ~sep:", " (List.map ~f:Var.to_string (Set.elements (fv f))));
    ignore (raise_formula_error "this formula is not closed"));
  allow_table_guards := false;
  table_guard_warnings := [];
  let verdict = match types Enftype.cau norm b with
    | Verdict.Impossible _ ->
      allow_table_guards := true;
      table_guard_warnings := [];
      types Enftype.cau norm b
    | ok -> ok
  in
  (* The table-guard warnings are *not* emitted here: pulling a table guard
     while characterising a let definition does not mean the table is actually
     scanned at run time — if the let is only ever used in filter position its
     guard structure is dead.  We therefore stash the (over-approximate) list
     and let the caller emit only those that survive into the compiled
     program's per-time-point complexity (see [Compiler.run]). *)
  match verdict with
  | Verdict.Impossible err -> error_msg f err
  | Possible [nf] -> nf
  | Possible _ -> assert false
