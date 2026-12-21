(* S-expression dumps of the compiler's intermediate results, compared with those
   of the Lean port (lean-compiler/test/compare.sh).  Messages that contain
   pretty-printed formulas are left out. *)

open Base
open MFOTL_lib
open Enfflash_lib
open Nformula

let a s = Sexp.Atom s
let l xs = Sexp.List xs
let f = Tyformula.sexp_of_t
let opt g = function None -> l [] | Some x -> l [g x]
let terms ts = l (List.map ts ~f:Tterm.sexp_of_t)
let var = Tterm.TypedVar.sexp_of_t
let itv = Interval.sexp_of_t

let trigger (t : Trigger.t) = l [l (List.map t.guards ~f:(fun fs -> l (List.map fs ~f))); f t.filter]

let held h = l [a h.h_name; terms h.h_args; a (Bool.to_string h.h_marker)]

let effect = function
  | Effect.Cau (r, ts) -> l [a "Cau"; a r; terms ts]
  | Sup (r, ts) -> l [a "Sup"; a r; terms ts]
  | EventuallyCau (i, r, ts, h) -> l [a "EventuallyCau"; itv i; a r; terms ts; opt held h]
  | EventuallySup (i, r, ts, h) -> l [a "EventuallySup"; itv i; a r; terms ts; opt held h]
  | NextCau (is, r, ts) -> l [a "NextCau"; l (List.map is ~f:itv); a r; terms ts]
  | NextTT is -> l [a "NextTT"; l (List.map is ~f:itv)]
  | NextSup (is, r, ts) -> l [a "NextSup"; l (List.map is ~f:itv); a r; terms ts]

let clause (c : Clause.t) = l [trigger c.trigger; l (List.map c.effects ~f:effect); l (List.map c.labels ~f:a)]

let rec err = function
  | Verdict.Errors.ECast (e, t, t') -> l [a "ECast"; a e; Enftype.sexp_of_t t; Enftype.sexp_of_t t']
  | EFormula (s, g, t) -> l [a "EFormula"; a (if Option.is_some s then "msg" else "nomsg"); f g; Enftype.sexp_of_t t]
  | EConj es -> l (a "EConj" :: List.map es ~f:err)
  | EDisj es -> l (a "EDisj" :: List.map es ~f:err)
  | ERule _ -> a "ERule"

let verdict g = function
  | Verdict.Possible xs -> l [a "Possible"; l (List.map xs ~f:g)]
  | Impossible e -> l [a "Impossible"; err e]

let sols = verdict (fun (cs, c) -> l [l (List.map cs ~f:clause); Constraints.sexp_of_constr c])

let switch = function
  | Switch.Once (i, t) -> l [a "Once"; itv i; trigger t]
  | Prev (i, t) -> l [a "Prev"; itv i; trigger t]
  | Since (i, t1, t2) -> l [a "Since"; itv i; trigger t1; trigger t2]
  | Now t -> l [a "Now"; trigger t]
  | Agg (ai, t) ->
    l [a "Agg"; Aggregation.sexp_of_op ai.ai_op; Tterm.sexp_of_t ai.ai_term; l (List.map ai.ai_groups ~f:var);
       l [var (fst ai.ai_result); Dom.sexp_of_tt (snd ai.ai_result)]; opt a ai.ai_incremental; trigger t]
  | Top (ti, t) ->
    l [a "Top"; a ti.ti_fn; terms ti.ti_args; l (List.map ti.ti_groups ~f:var);
       l (List.map ti.ti_results ~f:(fun (v, tt) -> l [var v; Dom.sexp_of_tt tt])); trigger t]

let let_def (ld : let_def) =
  l [a ld.name; opt Enftype.sexp_of_t ld.enftype_opt;
     l (List.map ld.args ~f:(fun (v, t) -> l [var v; opt Dom.sexp_of_tt t]));
     f ld.body; f ld.origin; sols ld.cau_sols; sols ld.sup_sols;
     opt switch ld.switch_pos_opt; opt switch ld.switch_neg_opt; opt trigger ld.filter_trigger_opt]

let nformula (nf : Nformula.t) =
  l [l (List.map nf.let_names ~f:a); l (List.map nf.held_names ~f:a);
     l (List.map (Map.to_alist nf.let_map) ~f:(fun (_, ld) -> let_def ld)); sols nf.sols]

let tlet_def (ld : Tnformula.let_def) =
  let u (g : Tyformula.typed_t) = f (Tyformula.untyped g) in
  l [a ld.name; opt Enftype.sexp_of_t ld.enftype_opt;
     l (List.map ld.args ~f:(fun (v, t) -> l [var v; opt Dom.sexp_of_tt t]));
     u ld.body_pos; opt u ld.body_neg_opt;
     opt switch ld.switch_pos_opt; opt switch ld.switch_neg_opt;
     l (List.map ld.clauses ~f:clause); opt trigger ld.filter_trigger_opt;
     a (Bool.to_string ld.force_filter); a (Bool.to_string ld.probe_filter)]

let tnformula (t : Tnformula.t) =
  l [l (List.map t.let_names ~f:a);
     l (List.map (Map.to_alist t.let_map) ~f:(fun (_, ld) -> tlet_def ld));
     l (List.map t.clauses ~f:clause)]
