import Efc.Compile

/-! # Graphs and the complexity explanation

The outputs of `-edg-dot`, `-edg-dir` and `-complexity`: the event dependency graph
(`src/edg.ml`), the rule dependency graph and the waves of sections (`build_rdg`,
`rdg_export`, `waves_dot` in `src/enfflash.ml`), and the definitions that the complexity
estimate mentions (`relevant_definitions_to_string`).

The one difference with OCaml: `Graph_util.Graph.to_dot` lists the SCC clusters in the
order of a hash table; here they are in the order of their numbers. -/

namespace Efc
namespace EF

/-! ### Labelled graphs as `Graph_util.Graph` keeps them -/

/-- `Graph.edges` of the graph built by adding `ins` in order, without exact duplicates:
    the sources in decreasing order, and the edges of each source last added first. -/
def ocamlEdges {α} [BEq α] (n : Nat) (ins : List (Nat × α × Nat)) : List (Nat × α × Nat) :=
  let adj := ins.foldl (fun (adj : Array (List (α × Nat))) (u, l, v) =>
    let prev := adj[u]!
    if prev.any (fun (l', v') => v' == v && l' == l) then adj else adj.set! u ((l, v) :: prev))
    (Array.replicate n [])
  (List.range n).reverse.flatMap fun u => (adj[u]!).map fun (l, v) => (u, l, v)

def esc (s : String) : String := s.replace "\"" "'"

/-- The first of the shortest strings (`List.min_elt` by length). -/
def shortest (xs : List String) : String :=
  match xs with
  | [] => "?"
  | x :: rest => rest.foldl (fun acc y => if y.length < acc.length then y else acc) x

def sortPairs (xs : List (Nat × Nat)) : List (Nat × Nat) :=
  (xs.mergeSort fun a b => decide (a.1 < b.1 ∨ (a.1 = b.1 ∧ a.2 ≤ b.2))).eraseDups

/-- `Graph_util.Graph.to_dot` with SCC clusters (in the order of their numbers). -/
def clusteredDot (name : String) (n : Nat) (sccOf : Array Nat) (label : Nat → String)
    (edges : List (Nat × String × Nat)) : String := Id.run do
  let mut out := s!"digraph {name} \{\n  rankdir=LR;\n  node [shape=box];\n"
  let sccs := ((List.range n).map (sccOf[·]!)).mergeSort (· ≤ ·) |>.eraseDups
  for sid in sccs do
    out := out ++ s!"  subgraph cluster_{sid} \{\n    label=\"SCC {sid}\";\n"
    for v in List.range n do
      if sccOf[v]! == sid then out := out ++ s!"    n{v} [label=\"{label v}\"];\n"
    out := out ++ "  }\n"
  for (i, l, j) in edges do
    out := out ++ (if l.isEmpty then s!"  n{i} -> n{j};\n" else s!"  n{i} -> n{j} [label=\"{l}\"];\n")
  return out ++ "}\n"

/-! ### The event dependency graph (`src/edg.ml`) -/

structure EdgG where
  nodes : Array String
  /-- `(src, (clause, action), dst)`, in the order of `Graph.edges`. -/
  edges : List (Nat × (Nat × Bool) × Nat)
  sccCount : Nat
  sccOf : Array Nat

def EdgG.build (lets : AMap (List String)) (clauses : List Enf.Clause) : EdgG :=
  let trig := clauses.map (·.trigger.predicates lets)
  let effs := clauses.map (·.effects.filterMap Enf.effectAction)
  let nodes := (Enf.sortedStrings (trig.flatten ++ effs.flatten.map (·.1))).toArray
  let id (s : String) : Nat := (nodes.findIdx? (· == s)).getD 0
  let ins := ((trig.zip effs).zip (List.range clauses.length)).flatMap fun ((ts, es), k) =>
    es.flatMap fun (f, a) => ts.map fun e => (id e, (k, a == .cau), id f)
  let edges := ocamlEdges nodes.size ins
  let (sccCount, sccOf) := Enf.tarjan (Enf.Graph.ofEdges nodes.size (edges.map fun (u, _, v) => (u, v)))
  { nodes, edges, sccCount, sccOf }

def edgLabel (l : Nat × Bool) : String := s!"c{l.1}^{if l.2 then "C" else "S"}"

def EdgG.toDot (t : EdgG) : String :=
  clusteredDot "EDG" t.nodes.size t.sccOf (t.nodes[·]!) (t.edges.map fun (u, l, v) => (u, edgLabel l, v))

def EdgG.members (t : EdgG) (s : Nat) : List Nat :=
  (List.range t.nodes.size).reverse.filter (t.sccOf[·]! == s)

def EdgG.sizes (t : EdgG) : Array Nat :=
  t.sccOf.foldl (fun a s => a.modify s (· + 1)) (Array.replicate t.sccCount 0)

def EdgG.cyclic (t : EdgG) : List Nat := (List.range t.sccCount).filter (t.sizes[·]! > 1)

def isBareHelper (n : String) : Bool :=
  n == "TP" || ["Once", "Exists", "Since", "Prev", "Scope", "Label"].any (isPrefix n ·)

def isSynth (n : String) : Bool := isPrefix n "Sup_" || isPrefix n "Cau_"

def EdgG.focusedDot (t : EdgG) : String := Id.run do
  let sizes := t.sizes
  let members := (List.range t.sccCount).toArray.map fun s => (t.members s).map (t.nodes[·]!)
  let keep (s : Nat) : Bool := sizes[s]! > 1 || (match members[s]! with | [n] => !isBareHelper n | _ => true)
  let rep (s : Nat) : String :=
    let ms := members[s]!
    let real := ms.filter fun n => !isSynth n && !isBareHelper n
    shortest (if real.isEmpty then ms else real)
  let cond := sortPairs (t.edges.filterMap fun (u, _, v) =>
    let a := t.sccOf[u]!
    let b := t.sccOf[v]!
    if a != b && keep a && keep b then some (a, b) else none)
  let touched := cond.flatMap (fun (a, b) => [a, b]) ++ (List.range t.sccCount).filter (sizes[·]! > 1)
  let kept (s : Nat) : Bool := keep s && touched.contains s
  let mut out := "digraph EDG_focus {\n  rankdir=LR;\n  node [shape=box, style=filled, fontsize=10];\n  edge [color=\"#999999\", arrowsize=0.5];\n"
  for s in List.range t.sccCount do
    if kept s then
      let nm := (members[s]!).headD ""
      let color := if sizes[s]! > 1 then "#ff9999" else if isPrefix nm "Sup_" then "#ffe0b3"
        else if isPrefix nm "Cau_" then "#d9f2d9" else "#cfe8ff"
      let lbl := if sizes[s]! > 1 then s!"{esc (rep s)}\\nSCC{s} ({sizes[s]!})" else esc nm
      out := out ++ s!"  s{s} [label=\"{lbl}\", fillcolor=\"{color}\"];\n"
  for (a, b) in cond do
    if kept a && kept b then out := out ++ s!"  s{a} -> s{b};\n"
  return out ++ "}\n"

def EdgG.sccDot (t : EdgG) (s : Nat) : String := Id.run do
  let mut out := s!"digraph SCC{s} \{\n  rankdir=LR;\n  node [shape=box, fontsize=8];\n"
  for v in List.range t.nodes.size do
    if t.sccOf[v]! == s then out := out ++ s!"  n{v} [label=\"{esc t.nodes[v]!}\"];\n"
  for (u, l, v) in t.edges do
    if t.sccOf[u]! == s && t.sccOf[v]! == s then out := out ++ s!"  n{u} -> n{v} [label=\"{edgLabel l}\"];\n"
  return out ++ "}\n"

def EdgG.summary (t : EdgG) : String := Id.run do
  let mut out := s!"EDG: {t.nodes.size} event(s), {t.sccCount} SCC(s)\n"
  for s in List.range t.sccCount do
    let ms := (t.members s).map (t.nodes[·]!)
    if ms.length > 1 then out := out ++ s!"  SCC {s} (cyclic): {", ".intercalate ms}\n"
  return out

/-! ### The rule dependency graph (`build_rdg`, `rdg_export`, `waves_dot`) -/

/-- The events and relations a clause reads, as a sorted set. -/
def clauseNameSet (c : EClause) : List String := Enf.sortedStrings (clauseNames c)

/-- `trigger_polarity`: the names that occur only positively, and only negatively. -/
def polarity (c : EClause) : List String × List String :=
  let rec walk (pol : Bool) : FE → List String × List String
    | .lookup p _ => if pol then ([p], []) else ([], [p])
    | .and a b | .or a b => let (p, n) := walk pol a; let (p', n') := walk pol b; (p ++ p', n ++ n')
    | .not a => walk (!pol) a
    | _ => ([], [])
  let (p, n) := walk true c.filter
  let pos := c.patterns.flatten.filterMap (fun | .event ep => some ep.name | _ => none) ++ p
  (pos.filter (!n.contains ·), n.filter (!pos.contains ·))

structure Rdg where
  n : Nat
  edges : List (Nat × Nat)
  self : Array Bool
  labels : Array String
  events : Array String
  sccCount : Nat
  sccOf : Array Nat

partial def buildRdg (dropMonotone : Bool) (pg : Program) : Rdg := Id.run do
  let refMap : AMap (List String) :=
    let m := pg.letDefs.foldl (fun (m : AMap (List String)) ld => m.set ld.name (clauseNameSet ld.clause)) []
    let m := pg.aggLets.foldl (fun m ad => m.set ad.name (clauseNameSet ad.clause)) m
    let m := pg.topLets.foldl (fun m td => m.set td.name (clauseNameSet td.clause)) m
    pg.tables.foldl (fun m td => m.set td.name (Enf.sortedStrings
      (clauseNames td.add ++ (td.remove.map clauseNames).getD []))) m
  let rec expand (name : String) (seen : List String) : List String :=
    match refMap.find name with
    | none => seen
    | some refs => refs.foldl (fun seen r => if seen.contains r then seen else expand r (r :: seen)) seen
  let rules := pg.rules.toArray
  let n := rules.size
  let trig := rules.map fun r =>
    let direct := clauseNameSet r.trigger
    Enf.sortedStrings (direct ++ direct.flatMap (expand · []))
  let pol := rules.map (polarity ·.trigger)
  let producers (e : String) : List Nat := (List.range n).reverse.filter (rules[·]!.event == e)
  let droppable (i j : Nat) (e : String) : Bool :=
    dropMonotone && (if rules[i]!.action == .cause then (pol[j]!).1.contains e else (pol[j]!).2.contains e)
  let mut self : Array Bool := Array.replicate n false
  let mut ins : List (Nat × Unit × Nat) := []
  for j in List.range n do
    for nm in trig[j]! do
      for i in producers nm do
        if !droppable i j nm then
          if i == j then self := self.set! j true else ins := ins ++ [(i, (), j)]
  let edges := (ocamlEdges n ins).map fun (u, _, v) => (u, v)
  let (sccCount, sccOf) := Enf.tarjan (Enf.Graph.ofEdges n edges)
  let labels := rules.map fun r => (if r.action == .cause then "+" else "-") ++ r.event
  return { n, edges, self, labels, events := rules.map (·.event), sccCount, sccOf }

def isRdgHelper (n : String) : Bool := isSynth n || ["Once", "Exists", "Since", "Prev", "Scope", "Label"].any (isPrefix n ·)

def wavesDot (dropMonotone : Bool) (pg : Program) : String := Id.run do
  let waves := if dropMonotone then pg.sectionsDrop else pg.sections
  let secEdges := if dropMonotone then pg.sectionEdgesDrop else pg.sectionEdges
  if waves.isEmpty then return "digraph waves { label=\"(no sections)\"; }\n"
  let rules := pg.rules.toArray
  let repEvent (idxs : List Nat) : String :=
    let evs := idxs.filterMap fun i => if i < rules.size then some rules[i]!.event else none
    let real := evs.filter (!isRdgHelper ·)
    shortest (if real.isEmpty then evs else real)
  let mut out := "digraph waves {\n  rankdir=TB;\n  compound=true;\n  node [shape=box, style=\"filled,rounded\", fontsize=10];\n  edge [color=\"#555555\", arrowsize=0.6];\n\n"
  out := out ++ "  subgraph cluster_legend {\n    label=\"Legend\"; rank=sink;\n    style=dashed; fontsize=9; color=\"#aaaaaa\"; bgcolor=\"white\";\n    lfix  [label=\"fixpoint (sequential)\", fillcolor=\"#ff9999\"];\n    lonce [label=\"once (sequential)\",     fillcolor=\"#cfe8ff\"];\n    lfix -> lonce [style=invis];\n  }\n\n"
  let mut g := 0
  for (wave, wi) in waves.zip (List.range waves.length) do
    out := out ++ s!"  subgraph cluster_w{wi} \{\n    label=\"Wave {wi}\";\n    style=rounded; color=\"#999999\"; bgcolor=\"#f8f8ff\";\n"
    for (recursive, idxs) in wave do
      let color := if recursive then "#ff9999" else "#cfe8ff"
      let kind := if recursive then "fixpoint" else "once"
      let nr := idxs.length
      let lbl := s!"{esc (repEvent idxs)}\\n{kind}  ({nr} rule{if nr == 1 then "" else "s"})"
      out := out ++ s!"    s{g} [label=\"{lbl}\", fillcolor=\"{color}\"];\n"
      g := g + 1
    out := out ++ "  }\n"
  for (a, b) in secEdges do out := out ++ s!"  s{a} -> s{b};\n"
  return out ++ "}\n"

def rdgExport (dropMonotone : Bool) (pg : Program) : List (String × String) := Id.run do
  let r := buildRdg dropMonotone pg
  if r.n == 0 then return []
  let sc := r.sccCount
  let sizes := r.sccOf.foldl (fun a s => a.modify s (· + 1)) (Array.replicate sc 0)
  let mut recursive := Array.replicate sc false
  for i in List.range r.n do
    if r.self[i]! then recursive := recursive.set! r.sccOf[i]! true
  for s in List.range sc do
    if sizes[s]! > 1 then recursive := recursive.set! s true
  let membersEv := (List.range sc).toArray.map fun s =>
    ((List.range r.n).filter (r.sccOf[·]! == s)).map (r.events[·]!)
  let rep (s : Nat) : String :=
    let ms := membersEv[s]!
    let real := ms.filter (!isRdgHelper ·)
    shortest (if real.isEmpty then ms else real)
  let full := clusteredDot "RDG" r.n r.sccOf (fun v => esc r.labels[v]!) (r.edges.map fun (u, v) => (u, "", v))
  let mut focus := "digraph RDG_focus {\n  rankdir=LR;\n  node [shape=box, style=filled, fontsize=10];\n  edge [color=\"#999999\", arrowsize=0.5];\n"
  for s in List.range sc do
    let color := if recursive[s]! then "#ff9999" else match membersEv[s]! with
      | e :: _ => if isPrefix e "Sup_" then "#ffe0b3" else if isPrefix e "Cau_" then "#d9f2d9" else "#cfe8ff"
      | [] => "#cfe8ff"
    let lbl := if sizes[s]! > 1 then s!"{esc (rep s)}\\nsec{s} ({sizes[s]!} rules)" else s!"{esc (rep s)}\\nsec{s}"
    focus := focus ++ s!"  s{s} [label=\"{lbl}\", fillcolor=\"{color}\"];\n"
  let cond := sortPairs (r.edges.filterMap fun (u, v) =>
    let a := r.sccOf[u]!
    let b := r.sccOf[v]!
    if a != b then some (a, b) else none)
  for (a, b) in cond do focus := focus ++ s!"  s{a} -> s{b};\n"
  focus := focus ++ "}\n"
  let sccDot (s : Nat) : String := Id.run do
    let mut out := s!"digraph RDG_sec{s} \{\n  rankdir=LR;\n  node [shape=box, fontsize=8];\n"
    for i in List.range r.n do
      if r.sccOf[i]! == s then out := out ++ s!"  n{i} [label=\"{esc r.labels[i]!}\"];\n"
    for (u, v) in r.edges do
      if r.sccOf[u]! == s && r.sccOf[v]! == s then out := out ++ s!"  n{u} -> n{v};\n"
    return out ++ "}\n"
  let sccFiles := (List.range sc).filterMap fun s =>
    if recursive[s]! then some (s!"rdg_sec_{s}.dot", sccDot s) else none
  return [("rdg.dot", full), ("rdg_focus.dot", focus), ("waves.dot", wavesDot false pg),
    ("waves_drop.dot", wavesDot true pg)] ++ sccFiles

/-! ### The complexity estimate and the definitions it mentions -/

partial def Cx.cards : Cx → List String
  | .one => []
  | .card s => [s]
  | .power c _ => Cx.cards c
  | .prod cs | .sum cs => cs.flatMap Cx.cards

/-- `clause_refs`: what a clause reads, last read first. -/
def clauseRefs (c : EClause) : List String :=
  (c.patterns.flatten.filterMap (fun | .event ep => some ep.name | _ => none) ++ feNames c.filter).reverse

inductive Defn | table (d : TableDef) | let_ (d : LetDef) | agg (d : AggLet) | top (d : TopLet)

def findDefn (pg : Program) (name : String) : Option Defn :=
  match pg.tables.find? (·.name == name) with
  | some d => some (.table d)
  | none => match pg.letDefs.find? (·.name == name) with
    | some d => some (.let_ d)
    | none => match pg.aggLets.find? (·.name == name) with
      | some d => some (.agg d)
      | none => (pg.topLets.find? (·.name == name)).map .top

def Defn.clauses : Defn → List EClause
  | .table d => d.add :: d.remove.toList
  | .let_ d => [d.clause]
  | .agg d => [d.clause]
  | .top d => [d.clause]

def Defn.str : Defn → String
  | .table d => tableStr d
  | .let_ d => letStr d
  | .agg d => aggStr d
  | .top d => topStr d

partial def relevantDefinitions (pg : Program) : String := Id.run do
  let roots := Enf.sortedStrings (Cx.cards (programComplexity pg))
  let rec visit (name : String) (st : List String × List String) : List String × List String :=
    let (seen, order) := st
    if seen.contains name then st else
    let seen := name :: seen
    match findDefn pg name with
    | none => (seen, order)
    | some d => d.clauses.foldl (fun st cl => (clauseRefs cl).foldl (fun st r => visit r st) st) (seen, name :: order)
  let (_, order) := roots.foldl (fun st r => visit r st) ([], [])
  return "\n\n".intercalate (order.reverse.filterMap fun n => (findDefn pg n).map Defn.str)

/-- The output of `-complexity`. -/
def complexityReport (pg : Program) : String :=
  let defs := relevantDefinitions pg
  s!"{(programComplexity pg).toStr 0}\n" ++
    (if defs.isEmpty then "" else
      "\n── Relevant definitions (what each |·| accumulates, with dependencies unfolded) ──\n\n" ++ defs ++ "\n")

end EF
end Efc
