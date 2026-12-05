module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Neha Kuntewar, Jayalal Sarma, "Range
   Avoidance in Boolean Circuits via Turan-type Bounds", arXiv:2503.17114,
   https://arxiv.org/abs/2503.17114. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_17114.SignedCyclesCut
import Mathlib.Data.List.GetD
import Mathlib.Data.List.Nodup
import Mathlib.Tactic.Linarith

/-!
# Structural Reduction and Correctness of `findZeroMod4Cycle`

This module defines the iterative 5-case reduction (`reduceStepRaw`, `reduceStep`) and the full
cycle-finding algorithm `findZeroMod4Cycle`, and proves `findZeroMod4Cycle_spec`: every
`{1, 3}`-weighted simple bipartite graph `G` satisfying `2 ≤ |V| ∧ 3 |V| < 2 |E| + 4` contains a
simple cycle of length `≥ 4` and total weight `≡ 0 (mod 4)`, which `findZeroMod4Cycle G` finds.

Polynomial-time computability (`ComputableInPolyTime findZeroMod4Cycle`) is proved in
`SignedCycles.lean`.
-/

public section

namespace Papers.arxiv_2503_17114

/-! ### 1. Reduction Step and Full Algorithm Definitions -/

/-- One unguarded step of the 5-case reduction on `G = (V, color, E)`. -/
@[expose]
def reduceStepRaw (G : WGraph) : WGraph × Option LiftEntry × Option (List ℕ) :=
  let V := G.1
  let color := G.2.1
  let E := G.2.2
  -- Case 1: degree ≤ 1 vertex
  match V.find? fun v => vertDeg E v ≤ 1 with
  | some v =>
    let V' := V.filter fun w => w != v
    ((V', color, inducedEdges E V'), none, none)
  | none =>
    -- Case 2: disconnected
    let C1 := bfsReachable V E [V.headD 0]
    if C1.length < V.length then
      let C2 := V.filter fun v => !C1.contains v
      let E1 := inducedEdges E C1
      let E2 := inducedEdges E C2
      if 3 * C1.length < 2 * E1.length + 4 then ((C1, color, E1), none, none)
      else ((C2, color, E2), none, none)
    else
      -- Case 3: cut vertex
      match V.find? fun x =>
          let Vx := V.filter fun w => w != x
          (bfsReachable Vx E [Vx.headD 0]).length < Vx.length with
      | some x =>
        let Vx := V.filter fun w => w != x
        let A := bfsReachable Vx E [Vx.headD 0]
        let B := Vx.filter fun v => !A.contains v
        let V1 := x :: A
        let V2 := x :: B
        let E1 := inducedEdges E V1
        let E2 := inducedEdges E V2
        if 3 * V1.length < 2 * E1.length + 4 then ((V1, color, E1), none, none)
        else ((V2, color, E2), none, none)
      | none =>
        -- Case 4: 2-vertex cut `{x, y}`
        match (orderedPairs V).find? fun xy =>
            let Vxy := V.filter fun w => w != xy.1 && w != xy.2
            (bfsReachable Vxy E [Vxy.headD 0]).length < Vxy.length with
        | some xy =>
          let x := xy.1
          let y := xy.2
          let Vxy := V.filter fun w => w != x && w != y
          let A := bfsReachable Vxy E [Vxy.headD 0]
          let B := Vxy.filter fun v => !A.contains v
          let V1 := x :: y :: A
          let V2 := x :: y :: B
          let Eno := E.filter fun e => !edgeMatches x y e
          let E1 := inducedEdges Eno V1
          let E2 := inducedEdges Eno V2
          let p1 := (bfsPath V1 E1 [x] [y]).elim [x, y] id
          let p2 := (bfsPath V2 E2 [x] [y]).elim [x, y] id
          if (pathWeight E p1 + pathWeight E p2) % 4 == 0 then
            (G, none, some (cycleOfPaths p1 p2))
          else if color.getD x false != color.getD y false then
            -- Subcase 4a: opposite colors
            if hasEdge E x y && (edgeWeightOf E x y + pathWeight E p1) % 4 == 0 then
              (G, none, some p1)
            else
              let pos2 := pathWeight E p2 % 4 == 1
              let pos1 := pathWeight E p1 % 4 == 1
              if 3 * V1.length < 2 * (E1.length + 1) + 4 then
                ((V1, color, mkWEdge x y pos2 :: E1), some (x, none, y, p2), none)
              else
                ((V2, color, mkWEdge x y pos1 :: E2), some (x, none, y, p1), none)
          else
            -- Subcase 4b: same color
            if A.length == 1 then
              handleDeg2Cut color x y V2 E2 p1 p2 E
            else if B.length == 1 then
              handleDeg2Cut color x y V1 E1 p2 p1 E
            else
              let z := color.length
              let color' := color ++ [!color.getD x false]
              let pos2 := !(pathWeight E p2 % 4 == 0)
              let pos1 := !(pathWeight E p1 % 4 == 0)
              if 3 * (V1.length + 1) < 2 * (E1.length + 2) + 4 then
                ((z :: V1, color', mkWEdge x z true :: mkWEdge y z pos2 :: E1),
                  some (x, some z, y, p2), none)
              else
                ((z :: V2, color', mkWEdge x z true :: mkWEdge y z pos1 :: E2),
                  some (x, some z, y, p1), none)
        | none =>
          -- Case 5: 3-connected
          (G, none, findCycle3Conn G)

/-- Case 1 (degree `≤ 1` vertex) branch of `reduceStepRaw`. -/
theorem reduceStepRaw_of_deg1 {G : WGraph} {v : ℕ}
    (h : G.1.find? (fun v => decide (vertDeg G.2.2 v ≤ 1)) = some v) :
    reduceStepRaw G =
      ((G.1.filter fun w => w != v, G.2.1, inducedEdges G.2.2 (G.1.filter fun w => w != v)),
        none, none) := by
  simp [reduceStepRaw, h]

/-- Case 2 (disconnected) branch of `reduceStepRaw`. -/
theorem reduceStepRaw_of_disconn {G : WGraph}
    (h1 : G.1.find? (fun v => decide (vertDeg G.2.2 v ≤ 1)) = none)
    (h2 : (bfsReachable G.1 G.2.2 [G.1.headD 0]).length < G.1.length) :
    reduceStepRaw G =
      let C1 := bfsReachable G.1 G.2.2 [G.1.headD 0]
      let C2 := G.1.filter fun v => !C1.contains v
      let E1 := inducedEdges G.2.2 C1
      let E2 := inducedEdges G.2.2 C2
      if 3 * C1.length < 2 * E1.length + 4 then ((C1, G.2.1, E1), none, none)
      else ((C2, G.2.1, E2), none, none) := by
  unfold reduceStepRaw
  simp only [h1, h2, ↓reduceIte]

/-- Case 3 (cut vertex) branch of `reduceStepRaw`. -/
theorem reduceStepRaw_of_cut1 {G : WGraph} {x : ℕ}
    (h1 : G.1.find? (fun v => decide (vertDeg G.2.2 v ≤ 1)) = none)
    (h2 : ¬ (bfsReachable G.1 G.2.2 [G.1.headD 0]).length < G.1.length)
    (h3 : G.1.find? (fun x =>
      decide ((bfsReachable (G.1.filter fun w => w != x) G.2.2
        [(G.1.filter fun w => w != x).headD 0]).length <
        (G.1.filter fun w => w != x).length)) = some x) :
    reduceStepRaw G =
      let Vx := G.1.filter fun w => w != x
      let A := bfsReachable Vx G.2.2 [Vx.headD 0]
      let B := Vx.filter fun v => !A.contains v
      let V1 := x :: A
      let V2 := x :: B
      let E1 := inducedEdges G.2.2 V1
      let E2 := inducedEdges G.2.2 V2
      if 3 * V1.length < 2 * E1.length + 4 then ((V1, G.2.1, E1), none, none)
      else ((V2, G.2.1, E2), none, none) := by
  unfold reduceStepRaw
  simp only [h1, h2, h3, ↓reduceIte]

/-- Case 4 (2-vertex cut) branch of `reduceStepRaw`. -/
theorem reduceStepRaw_of_cut2 {G : WGraph} {xy : ℕ × ℕ}
    (h1 : G.1.find? (fun v => decide (vertDeg G.2.2 v ≤ 1)) = none)
    (h2 : ¬ (bfsReachable G.1 G.2.2 [G.1.headD 0]).length < G.1.length)
    (h3 : G.1.find? (fun x =>
      decide ((bfsReachable (G.1.filter fun w => w != x) G.2.2
        [(G.1.filter fun w => w != x).headD 0]).length <
        (G.1.filter fun w => w != x).length)) = none)
    (h4 : (orderedPairs G.1).find? (fun xy =>
      decide ((bfsReachable (G.1.filter fun w => w != xy.1 && w != xy.2) G.2.2
        [(G.1.filter fun w => w != xy.1 && w != xy.2).headD 0]).length <
        (G.1.filter fun w => w != xy.1 && w != xy.2).length)) = some xy) :
    reduceStepRaw G =
      let x := xy.1; let y := xy.2
      let Vxy := G.1.filter fun w => w != x && w != y
      let A := bfsReachable Vxy G.2.2 [Vxy.headD 0]
      let B := Vxy.filter fun v => !A.contains v
      let V1 := x :: y :: A; let V2 := x :: y :: B
      let Eno := G.2.2.filter fun e => !edgeMatches x y e
      let E1 := inducedEdges Eno V1; let E2 := inducedEdges Eno V2
      let p1 := (bfsPath V1 E1 [x] [y]).elim [x, y] id
      let p2 := (bfsPath V2 E2 [x] [y]).elim [x, y] id
      if (pathWeight G.2.2 p1 + pathWeight G.2.2 p2) % 4 == 0 then
        (G, none, some (cycleOfPaths p1 p2))
      else if G.2.1.getD x false != G.2.1.getD y false then
        if hasEdge G.2.2 x y && (edgeWeightOf G.2.2 x y + pathWeight G.2.2 p1) % 4 == 0 then
          (G, none, some p1)
        else
          let pos2 := pathWeight G.2.2 p2 % 4 == 1
          let pos1 := pathWeight G.2.2 p1 % 4 == 1
          if 3 * V1.length < 2 * (E1.length + 1) + 4 then
            ((V1, G.2.1, mkWEdge x y pos2 :: E1), some (x, none, y, p2), none)
          else
            ((V2, G.2.1, mkWEdge x y pos1 :: E2), some (x, none, y, p1), none)
      else
        if A.length == 1 then handleDeg2Cut G.2.1 x y V2 E2 p1 p2 G.2.2
        else if B.length == 1 then handleDeg2Cut G.2.1 x y V1 E1 p2 p1 G.2.2
        else
          let z := G.2.1.length
          let color' := G.2.1 ++ [!G.2.1.getD x false]
          let pos2 := !(pathWeight G.2.2 p2 % 4 == 0)
          let pos1 := !(pathWeight G.2.2 p1 % 4 == 0)
          if 3 * (V1.length + 1) < 2 * (E1.length + 2) + 4 then
            ((z :: V1, color', mkWEdge x z true :: mkWEdge y z pos2 :: E1),
              some (x, some z, y, p2), none)
          else
            ((z :: V2, color', mkWEdge x z true :: mkWEdge y z pos1 :: E2),
              some (x, some z, y, p1), none) := by
  unfold reduceStepRaw
  simp only [h1, h2, h3, h4, ↓reduceIte]

/-- Case 5 (3-connected) branch of `reduceStepRaw`. -/
theorem reduceStepRaw_of_3conn {G : WGraph}
    (h1 : G.1.find? (fun v => decide (vertDeg G.2.2 v ≤ 1)) = none)
    (h2 : ¬ (bfsReachable G.1 G.2.2 [G.1.headD 0]).length < G.1.length)
    (h3 : G.1.find? (fun x =>
      decide ((bfsReachable (G.1.filter fun w => w != x) G.2.2
        [(G.1.filter fun w => w != x).headD 0]).length <
        (G.1.filter fun w => w != x).length)) = none)
    (h4 : (orderedPairs G.1).find? (fun xy =>
      decide ((bfsReachable (G.1.filter fun w => w != xy.1 && w != xy.2) G.2.2
        [(G.1.filter fun w => w != xy.1 && w != xy.2).headD 0]).length <
        (G.1.filter fun w => w != xy.1 && w != xy.2).length)) = none) :
    reduceStepRaw G = (G, none, findCycle3Conn G) := by
  unfold reduceStepRaw
  simp only [h1, h2, h3, h4, ↓reduceIte]

/-- Check that every element of a `LiftEntry` has bounded label and length. -/
@[expose]
def validLiftGuard (maxVert maxLen : ℕ) (e : LiftEntry) : Bool :=
  e.1 ≤ maxVert && e.2.2.1 ≤ maxVert &&
  (e.2.1.elim true fun z => z ≤ maxVert) &&
  e.2.2.2.length ≤ maxLen && e.2.2.2.all fun w => w ≤ maxVert

/-- Semantic characterization of `validLiftGuard`. -/
theorem validLiftGuard_eq_true_iff (maxVert maxLen : ℕ) (e : LiftEntry) :
    validLiftGuard maxVert maxLen e = true ↔
      e.1 ≤ maxVert ∧ e.2.2.1 ≤ maxVert ∧
      (e.2.1.elim true fun z => decide (z ≤ maxVert)) = true ∧
      e.2.2.2.length ≤ maxLen ∧ ∀ w ∈ e.2.2.2, w ≤ maxVert := by
  simp only [validLiftGuard, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, and_assoc]

/-- Check that a candidate reduced graph satisfies the unconditional per-step size guards. -/
@[expose]
def validStepGraphGuard (G G' : WGraph) : Bool :=
  let maxVert := G.2.1.length + 1
  G'.1.length < G.1.length &&
  G'.2.1.length ≤ G.2.1.length + 1 &&
  G'.2.2.length ≤ G.2.2.length + 2 &&
  G'.1.all (fun v => v ≤ maxVert) &&
  G'.2.2.all (fun e => e.1 ≤ maxVert && e.2.1 ≤ maxVert)

/-- Semantic characterization of `validStepGraphGuard`. -/
theorem validStepGraphGuard_eq_true_iff (G G' : WGraph) :
    validStepGraphGuard G G' = true ↔
      G'.1.length < G.1.length ∧
      G'.2.1.length ≤ G.2.1.length + 1 ∧
      G'.2.2.length ≤ G.2.2.length + 2 ∧
      (∀ v ∈ G'.1, v ≤ G.2.1.length + 1) ∧
      (∀ e ∈ G'.2.2, e.1 ≤ G.2.1.length + 1 ∧ e.2.1 ≤ G.2.1.length + 1) := by
  simp only [validStepGraphGuard, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, and_assoc]

/-- Size-guarded forward reduction step ensuring unconditional polynomial state growth on all
inputs while agreeing identically with `reduceStepRaw` on every `ValidDense` graph. -/
@[expose]
def reduceStep (st : ReduceState) : ReduceState :=
  if st.2.2.isSome then st
  else
    let G := st.1
    let res := reduceStepRaw G
    let G' := res.1
    let liftOpt := res.2.1
    let foundOpt := res.2.2
    match foundOpt with
    | some c =>
      if c.length ≤ G.1.length + 1 && c.all (fun v => v ≤ G.2.1.length) then
        (G, st.2.1, some c)
      else st
    | none =>
      if validStepGraphGuard G G' then
        match liftOpt with
        | none => (G', st.2.1, none)
        | some e =>
          if validLiftGuard (G.2.1.length + 1) (G.1.length + 1) e then
            (G', e :: st.2.1, none)
          else st
      else st

/-- `reduceStep` is the identity once a cycle has been found. -/
theorem reduceStep_of_isSome {st : ReduceState} (h : st.2.2.isSome = true) :
    reduceStep st = st := by
  simp [reduceStep, h]

/-- `reduceStep` when `st.2.2 = none` and `reduceStepRaw` returns a cycle `some c`. -/
theorem reduceStep_of_found {st : ReduceState} {c : List ℕ}
    (hnone : st.2.2 = none) (hf : (reduceStepRaw st.1).2.2 = some c) :
    reduceStep st =
      if c.length ≤ st.1.1.length + 1 && c.all (fun v => v ≤ st.1.2.1.length) then
        (st.1, st.2.1, some c)
      else st := by
  simp [reduceStep, hnone, hf]

/-- `reduceStep` when `st.2.2 = none` and `reduceStepRaw` returns no cycle (`none`). -/
theorem reduceStep_of_step {st : ReduceState}
    (hnone : st.2.2 = none) (hf : (reduceStepRaw st.1).2.2 = none) :
    reduceStep st =
      if validStepGraphGuard st.1 (reduceStepRaw st.1).1 then
        match (reduceStepRaw st.1).2.1 with
        | none => ((reduceStepRaw st.1).1, st.2.1, none)
        | some e =>
          if validLiftGuard (st.1.2.1.length + 1) (st.1.1.length + 1) e then
            ((reduceStepRaw st.1).1, e :: st.2.1, none)
          else st
      else st := by
  simp [reduceStep, hnone, hf]

/-- Deterministic polynomial-time `0 (mod 4)` simple-cycle finder on `{1, 3}`-weighted simple
bipartite graphs satisfying `2 ≤ |V| ∧ 3 |V| < 2 |E| + 4`. -/
@[expose]
def findZeroMod4Cycle (G : WGraph) : Option (List ℕ) :=
  let st := reduceStep^[G.1.length] (G, [], none)
  st.2.2.map fun c => st.2.1.foldl liftStep c

/-! ### 2. Per-Step Invariant and Full Correctness -/

/-- Helper: Case 5 two-edge-connectivity of a 2-connected graph with minimum degree `≥ 2`. -/
private theorem twoEdgeConn_of_twoConn {G : WGraph} (hG : ValidWGraph G)
    (hmin_deg : ∀ v ∈ G.1, 2 ≤ vertDeg G.2.2 v)
    (h2conn : ∀ u x y, x ∈ G.1 → y ∈ G.1 → x ≠ u → y ≠ u →
      ∃ q, IsSimplePath (G.1.filter fun w => w != u) G.2.2 q x y)
    {e : WEdge} (he : e ∈ G.2.2) :
    ∃ q, IsSimplePath G.1 (G.2.2.filter fun e' => !edgeMatches e.1 e.2.1 e') q e.1 e.2.1 := by
  have heV := hG.2.2.2 e he
  have hdeg := hmin_deg e.1 heV.2.1
  have hex_other : ∃ e' ∈ G.2.2, (e'.1 = e.1 ∨ e'.2.1 = e.1) ∧ e' ≠ e := by
    set inc := G.2.2.filter fun e' => e'.1 == e.1 || e'.2.1 == e.1
    have hdeg' : 2 ≤ inc.length := hdeg
    have hnd_i : inc.Nodup := (List.Nodup.of_map _ hG.2.2.1).filter _
    cases hi : inc with
    | nil => rw [hi] at hdeg'; simp at hdeg'
    | cons a r =>
      cases r with
      | nil => rw [hi] at hdeg'; simp at hdeg'
      | cons b s =>
        rw [hi] at hnd_i
        have hne_ab : a ≠ b := fun h => (List.nodup_cons.mp hnd_i).1 (h ▸ List.mem_cons_self)
        by_cases hae : a = e
        · have hb := List.mem_filter.mp (show b ∈ inc by rw [hi]; simp)
          simp only [Bool.or_eq_true, beq_iff_eq] at hb
          exact ⟨b, hb.1, hb.2, fun h => hne_ab (hae.trans h.symm)⟩
        · have ha := List.mem_filter.mp (show a ∈ inc by rw [hi]; simp)
          simp only [Bool.or_eq_true, beq_iff_eq] at ha
          exact ⟨a, ha.1, ha.2, hae⟩
  obtain ⟨e', he', hinc', hne_ee'⟩ := hex_other
  have he'V := hG.2.2.2 e' he'
  set w := if e'.1 = e.1 then e'.2.1 else e'.1
  have hw_G : w ∈ G.1 := by
    dsimp only [w]; split_ifs
    · exact he'V.2.2.1
    · exact he'V.2.1
  have hw_ne_u : w ≠ e.1 := by
    dsimp only [w]; split_ifs with h
    · rw [← h]; exact he'V.1.ne'
    · exact h
  have hw_ne_v : w ≠ e.2.1 := by
    intro hwe
    have hp : (e'.1, e'.2.1) = (e.1, e.2.1) := by
      dsimp only [w] at hwe
      split_ifs at hwe with h
      · exact Prod.ext h hwe
      · have h2 : e'.2.1 = e.1 := hinc'.resolve_left h
        have := he'V.1; have := heV.1; omega
    exact hne_ee' (edge_eq_of_endpoints_eq hG he' he hp)
  have hnot_m : !edgeMatches e.1 e.2.1 e' = true := by
    cases hmem : edgeMatches e.1 e.2.1 e' with
    | false => rfl
    | true =>
      exfalso
      simp only [edgeMatches_eq_true_iff] at hmem
      rcases hmem with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact hne_ee' (edge_eq_of_endpoints_eq hG he' he (Prod.ext h1 h2))
      · have := he'V.1; have := heV.1; omega
  obtain ⟨q, hq⟩ := h2conn e.1 w e.2.1 hw_G heV.2.2.1 hw_ne_u heV.1.ne'
  have hu_not_q : e.1 ∉ q := fun h => by
    have := (List.mem_filter.mp (hq.2.2.2.1 _ h)).2; simp at this
  have hstep_uw : IsSimplePath G.1 (G.2.2.filter fun e'' => !edgeMatches e.1 e.2.1 e'')
      [e.1, w] e.1 w := by
    refine ⟨by simp [hw_ne_u.symm], rfl, rfl, fun z hz => ?_, fun uv huv => ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl
      · exact heV.2.1
      · exact hw_G
    · simp only [pathAdjPairs_cons_cons, pathAdjPairs_singleton, List.mem_singleton] at huv
      subst huv
      refine hasEdge_iff.mpr ⟨e', List.mem_filter.mpr ⟨he', hnot_m⟩, ?_⟩
      dsimp only [w]; split_ifs with h
      · exact Or.inl ⟨h, rfl⟩
      · exact Or.inr ⟨rfl, hinc'.resolve_left h⟩
  have hq_no_e : IsSimplePath G.1 (G.2.2.filter fun e'' => !edgeMatches e.1 e.2.1 e'')
      q w e.2.1 := by
    refine ⟨hq.1, hq.2.1, hq.2.2.1, fun z hz => (List.mem_filter.mp (hq.2.2.2.1 z hz)).1,
      fun uv huv => ?_⟩
    obtain ⟨e'', he'', hm''⟩ := hasEdge_iff.mp (hq.2.2.2.2 uv huv)
    obtain ⟨h1, h2⟩ := mem_of_mem_pathAdjPairs q uv huv
    have h1u : uv.1 ≠ e.1 := fun h => hu_not_q (h ▸ h1)
    have h2u : uv.2 ≠ e.1 := fun h => hu_not_q (h ▸ h2)
    have hne'' : !edgeMatches e.1 e.2.1 e'' = true := by
      cases hmem : edgeMatches e.1 e.2.1 e'' with
      | false => rfl
      | true =>
        exfalso
        simp only [edgeMatches_eq_true_iff] at hmem
        rcases hm'' with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> rcases hmem with ⟨hx', hy'⟩ | ⟨hx', hy'⟩
        · exact h1u (ha.symm.trans hx')
        · exact h2u (hb.symm.trans hy')
        · exact h2u (ha.symm.trans hx')
        · exact h1u (hb.symm.trans hy')
    exact hasEdge_iff.mpr ⟨e'', List.mem_filter.mpr ⟨he'', hne''⟩, hm''⟩
  exact ⟨[e.1, w] ++ q.tail, hstep_uw.append hq_no_e fun z hz1 hz2 => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz1
    rcases hz1 with rfl | rfl
    · exact absurd hz2 hu_not_q
    · rfl⟩

/-- Main per-step correctness theorem for `reduceStepRaw` on any `ValidDense G`. -/
theorem reduceStepRaw_spec {G : WGraph} (hG : ValidDense G) :
    let res := reduceStepRaw G
    (∃ c, res.2.2 = some c ∧ IsZeroMod4Cycle G c ∧ c.length ≤ G.1.length) ∨
    (res.2.2 = none ∧ ValidDense res.1 ∧
      res.1.1.length < G.1.length ∧
      res.1.2.1.length ≤ G.2.1.length + 1 ∧
      res.1.2.2.length ≤ G.2.2.length + 2 ∧
      (res.2.1 = none → ∀ c, IsZeroMod4Cycle res.1 c → IsZeroMod4Cycle G c) ∧
      (∀ e, res.2.1 = some e →
        e.1 ≤ G.2.1.length + 1 ∧ e.2.2.1 ≤ G.2.1.length + 1 ∧
        (e.2.1.elim true fun z => z ≤ G.2.1.length + 1) = true ∧
        e.2.2.2.length ≤ G.1.length ∧
        (∀ w ∈ e.2.2.2, w ≤ G.2.1.length + 1) ∧
        ∀ c, IsZeroMod4Cycle res.1 c → IsZeroMod4Cycle G (liftStep c e))) := by
  have h5 := five_le_verts_of_validDense hG
  have hV_ne : G.1 ≠ [] := by intro h; rw [h] at h5; simp at h5
  unfold reduceStepRaw
  dsimp only
  -- Case 1: degree ≤ 1 vertex
  cases hf1 : G.1.find? (fun v => vertDeg G.2.2 v ≤ 1) with
  | some v =>
    have hv_mem := List.mem_of_find?_eq_some hf1
    have hv_deg : vertDeg G.2.2 v ≤ 1 := of_decide_eq_true
      (List.find?_some (p := fun v => decide (vertDeg G.2.2 v ≤ 1)) hf1)
    set V' := G.1.filter fun w => w != v
    set E' := inducedEdges G.2.2 V'
    have hV'_nd : V'.Nodup := hG.1.1.filter _
    have hV'_sub : ∀ w ∈ V', w ∈ G.1 := fun w hw => (List.mem_filter.mp hw).1
    have hV'_len : V'.length + 1 = G.1.length := by
      have h1 := length_filter_compl G.1 (fun w => w != v)
      have h2 : (G.1.filter fun w => !(w != v)).length = 1 := by
        have hnd' := hG.1.1.filter (fun w => !(w != v))
        have hmem : ∀ w, w ∈ G.1.filter (fun w => !(w != v)) ↔ w = v := fun w => by
          simp only [List.mem_filter, Bool.not_eq_eq_eq_not, Bool.not_true,
            bne_eq_false_iff_eq, and_iff_right_iff_imp]
          exact fun h => h ▸ hv_mem
        cases hfl : G.1.filter (fun w => !(w != v)) with
        | nil => have := (hmem v).mpr rfl; rw [hfl] at this; cases this
        | cons a r =>
          have ha : a = v := (hmem a).mp (by rw [hfl]; simp); subst a
          cases r with
          | nil => rfl
          | cons b s =>
            have hb : b = v := (hmem b).mp (by rw [hfl]; simp); subst b
            rw [hfl] at hnd'; exact absurd List.mem_cons_self (List.nodup_cons.mp hnd').1
      change (G.1.filter fun w => w != v).length + 1 = G.1.length
      omega
    have hE'_len : G.2.2.length ≤ E'.length + vertDeg G.2.2 v := by
      have h1 := length_filter_compl G.2.2 (fun e => e.1 == v || e.2.1 == v)
      have hsub_e : G.2.2.filter (fun e => !(e.1 == v || e.2.1 == v)) ⊆ E' := by
        intro e he
        obtain ⟨heG, hne⟩ := List.mem_filter.mp he
        have heV := hG.1.2.2.2 e heG
        simp only [Bool.not_eq_true', Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hne
        exact List.mem_filter.mpr ⟨heG, by simp [V', heV.2.1, heV.2.2.1, hne.1, hne.2]⟩
      have hnd_f : (G.2.2.filter fun e => !(e.1 == v || e.2.1 == v)).Nodup :=
        (List.Nodup.of_map _ hG.1.2.2.1).filter _
      have hle := List.Nodup.length_le_of_subset hnd_f hsub_e
      simp only [vertDeg_eq_filter_length] at *; omega
    have hG'_valid := validWGraph_induced hG.1 hV'_nd hV'_sub
    have hV'_ge2 : 2 ≤ V'.length := by omega
    have hV'_dens : 3 * V'.length < 2 * E'.length + 4 := by have := hG.2.2; omega
    have hV'_lt : V'.length < G.1.length := by omega
    have hE'_le : E'.length ≤ G.2.2.length + 2 := (List.length_filter_le _ _).trans (by omega)
    right
    dsimp only
    refine ⟨rfl, ⟨hG'_valid, hV'_ge2, hV'_dens⟩, hV'_lt, Nat.le_succ _, hE'_le,
      fun _ c hc => isZeroMod4Cycle_of_sub hG.1 hG'_valid hV'_sub
        (fun e he => (List.mem_filter.mp he).1) hc,
      fun _ h => by simp at h⟩
  | none =>
    have hmin_deg : ∀ v ∈ G.1, 2 ≤ vertDeg G.2.2 v := fun v hv => by
      have h := List.find?_eq_none.mp hf1 v hv
      simp only [decide_eq_true_eq, not_le] at h; omega
    set C1 := bfsReachable G.1 G.2.2 [G.1.headD 0]
    have hC1_spec := bfsReachable_spec hG.1.1 G.2.2 [G.1.headD 0]
    have hv0_mem : G.1.headD 0 ∈ G.1 := by
      cases h : G.1 with
      | nil => exact absurd h hV_ne
      | cons a r => simp
    have hv0_C1 : G.1.headD 0 ∈ C1 := (hC1_spec.2.2 _).mpr ⟨G.1.headD 0, by simp, [G.1.headD 0],
      ⟨by simp, rfl, rfl, fun w hw => by simp only [List.mem_singleton] at hw; exact hw ▸ hv0_mem,
        fun _ h => by simp at h⟩⟩
    -- Case 2: disconnected
    by_cases hdisc : C1.length < G.1.length
    · simp only [hdisc, ↓reduceIte]
      set C2 := G.1.filter fun v => !C1.contains v
      set E1 := inducedEdges G.2.2 C1
      set E2 := inducedEdges G.2.2 C2
      have hC2_nd : C2.Nodup := hG.1.1.filter _
      have hC2_sub : ∀ v ∈ C2, v ∈ G.1 := fun v hv => (List.mem_filter.mp hv).1
      have hC12_len : C1.length + C2.length = G.1.length :=
        length_compl_of_sub hG.1.1 hC1_spec.1 hC1_spec.2.1
      have hC1_ge2 : 2 ≤ C1.length := by
        have hdeg := hmin_deg (G.1.headD 0) hv0_mem
        have hne_f : (G.2.2.filter fun e => e.1 == G.1.headD 0 || e.2.1 == G.1.headD 0) ≠ [] := by
          intro h; rw [vertDeg_eq_filter_length, h] at hdeg; simp at hdeg
        obtain ⟨e, he⟩ := List.exists_mem_of_ne_nil _ hne_f
        obtain ⟨heG, hinc⟩ := List.mem_filter.mp he
        have heV := hG.1.2.2.2 e heG
        simp only [Bool.or_eq_true, beq_iff_eq] at hinc
        have hnbr_in : ∀ w, w ∈ G.1 → w ≠ G.1.headD 0 →
            hasEdge G.2.2 (G.1.headD 0) w = true → w ∈ C1 := fun w hw _ hadj => by
          by_contra hnw; exact reachable_no_cross_edge hG.1.1 hv0_C1 hw hnw hadj
        have hother : ∃ w ∈ C1, w ≠ G.1.headD 0 := by
          rcases hinc with h1 | h2
          · exact ⟨e.2.1, hnbr_in e.2.1 heV.2.2.1 (by omega)
              (hasEdge_iff.mpr ⟨e, heG, Or.inl ⟨h1, rfl⟩⟩), by omega⟩
          · exact ⟨e.1, hnbr_in e.1 heV.2.1 (by omega)
              (hasEdge_iff.mpr ⟨e, heG, Or.inr ⟨rfl, h2⟩⟩), by omega⟩
        obtain ⟨w, hwC1, hwne⟩ := hother
        have hsub2 : [G.1.headD 0, w].Nodup :=
          List.nodup_cons.mpr ⟨fun h => hwne (List.mem_singleton.mp h).symm, List.nodup_singleton w⟩
        have := List.Nodup.length_le_of_subset hsub2 fun z hz => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
          rcases hz with rfl | rfl
          · exact hv0_C1
          · exact hwC1
        simpa using this
      have hC2_ge2 : 2 ≤ C2.length := by
        have hC2_ne : C2 ≠ [] := by intro h; rw [h] at hC12_len; simp at hC12_len; omega
        obtain ⟨u, huC2⟩ := List.exists_mem_of_ne_nil C2 hC2_ne
        have huG := hC2_sub u huC2
        have hdeg := hmin_deg u huG
        have hne_f : (G.2.2.filter fun e => e.1 == u || e.2.1 == u) ≠ [] := by
          intro h; rw [vertDeg_eq_filter_length, h] at hdeg; simp at hdeg
        obtain ⟨e, he⟩ := List.exists_mem_of_ne_nil _ hne_f
        obtain ⟨heG, hinc⟩ := List.mem_filter.mp he
        have heV := hG.1.2.2.2 e heG
        simp only [Bool.or_eq_true, beq_iff_eq] at hinc
        have hu_nC1 : u ∉ C1 := by have := (List.mem_filter.mp huC2).2; simpa using this
        have hnbr_C2 : ∀ w, w ∈ G.1 → hasEdge G.2.2 u w = true → w ∈ C2 := fun w hw hadj => by
          refine List.mem_filter.mpr ⟨hw, ?_⟩
          simp only [Bool.not_eq_true', Bool.eq_false_iff]
          intro hwC1
          exact reachable_no_cross_edge hG.1.1 (List.contains_iff_mem.mp hwC1) huG hu_nC1
            (by rw [hasEdge_comm]; exact hadj)
        have hother : ∃ w ∈ C2, w ≠ u := by
          rcases hinc with h1 | h2
          · exact ⟨e.2.1, hnbr_C2 e.2.1 heV.2.2.1
              (hasEdge_iff.mpr ⟨e, heG, Or.inl ⟨h1, rfl⟩⟩), by omega⟩
          · exact ⟨e.1, hnbr_C2 e.1 heV.2.1
              (hasEdge_iff.mpr ⟨e, heG, Or.inr ⟨rfl, h2⟩⟩), by omega⟩
        obtain ⟨w, hwC2, hwne⟩ := hother
        have hsub2 : [u, w].Nodup := by simp [hwne.symm]
        have := List.Nodup.length_le_of_subset hsub2 fun z hz => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
          rcases hz with rfl | rfl
          · exact huC2
          · exact hwC2
        simpa using this
      have hE12_part : E1.length + E2.length = G.2.2.length := by
        refine inducedEdges_partition ?_ ?_
        · intro e he
          have heV := hG.1.2.2.2 e he
          by_cases h1 : e.1 ∈ C1
          · by_cases h2 : e.2.1 ∈ C1
            · left; exact ⟨h1, h2⟩
            · exfalso
              exact reachable_no_cross_edge hG.1.1 h1 heV.2.2.1 h2
                (hasEdge_iff.mpr ⟨e, he, Or.inl ⟨rfl, rfl⟩⟩)
          · by_cases h2 : e.2.1 ∈ C1
            · exfalso
              exact reachable_no_cross_edge hG.1.1 h2 heV.2.1 h1
                (hasEdge_iff.mpr ⟨e, he, Or.inr ⟨rfl, rfl⟩⟩)
            · right; exact ⟨List.mem_filter.mpr ⟨heV.2.1, by simp [h1]⟩,
                List.mem_filter.mpr ⟨heV.2.2.1, by simp [h2]⟩⟩
        · intro e _ ⟨⟨h1, _⟩, ⟨h1', _⟩⟩
          have := (List.mem_filter.mp h1').2; simp [h1] at this
      have hsum : 3 * C1.length < 2 * E1.length + 4 ∨ 3 * C2.length < 2 * E2.length + 4 := by
        have := hG.2.2; omega
      have hC2_lt : C2.length < G.1.length := by omega
      right
      split_ifs with hd1
      · have hG1 := validWGraph_induced hG.1 hC1_spec.1 hC1_spec.2.1
        refine ⟨rfl, ⟨hG1, hC1_ge2, hd1⟩, hdisc, Nat.le_succ _,
          (List.length_filter_le _ _).trans (by omega),
          fun _ c hc => isZeroMod4Cycle_of_sub hG.1 hG1 hC1_spec.2.1
            (fun e he => (List.mem_filter.mp he).1) hc, fun _ h => by simp at h⟩
      · have hd2 := hsum.resolve_left hd1
        have hG2 := validWGraph_induced hG.1 hC2_nd hC2_sub
        refine ⟨rfl, ⟨hG2, hC2_ge2, hd2⟩, hC2_lt, Nat.le_succ _,
          (List.length_filter_le _ _).trans (by omega),
          fun _ c hc => isZeroMod4Cycle_of_sub hG.1 hG2 hC2_sub
            (fun e he => (List.mem_filter.mp he).1) hc, fun _ h => by simp at h⟩
    · simp only [hdisc, ↓reduceIte]
      have hconn_all : ∀ v ∈ G.1, ∃ p, IsSimplePath G.1 G.2.2 p (G.1.headD 0) v := by
        have hcompl := length_compl_of_sub hG.1.1 hC1_spec.1 hC1_spec.2.1
        have hC1_ge : G.1.length ≤ C1.length := Nat.le_of_not_lt hdisc
        have hzero : (G.1.filter fun v => !C1.contains v).length = 0 := by
          dsimp only [C1] at hC1_ge hcompl ⊢; omega
        intro v hv
        have hvC1 : v ∈ C1 := by
          by_contra hnv
          have hm : v ∈ G.1.filter fun w => !C1.contains w :=
            List.mem_filter.mpr ⟨hv, by simp [hnv]⟩
          rw [List.eq_nil_of_length_eq_zero hzero] at hm; cases hm
        obtain ⟨a, ha, p, hp⟩ := (hC1_spec.2.2 v).mp hvC1
        simp only [List.mem_singleton] at ha; subst ha; exact ⟨p, hp⟩
      -- Case 3: cut vertex `x`
      cases hf3 : G.1.find? (fun x =>
          let Vx := G.1.filter fun w => w != x
          (bfsReachable Vx G.2.2 [Vx.headD 0]).length < Vx.length) with
      | some x =>
        have hx_mem := List.mem_of_find?_eq_some hf3
        have hx_cut : (bfsReachable (G.1.filter fun w => w != x) G.2.2
            [(G.1.filter fun w => w != x).headD 0]).length <
            (G.1.filter fun w => w != x).length := of_decide_eq_true
          (List.find?_some (p := fun x => decide ((bfsReachable (G.1.filter fun w => w != x) G.2.2
            [(G.1.filter fun w => w != x).headD 0]).length <
            (G.1.filter fun w => w != x).length)) hf3)
        set Vx := G.1.filter fun w => w != x
        set A := bfsReachable Vx G.2.2 [Vx.headD 0]
        set B := Vx.filter fun v => !A.contains v
        set V1 := x :: A
        set V2 := x :: B
        set E1 := inducedEdges G.2.2 V1
        set E2 := inducedEdges G.2.2 V2
        have hVx_nd : Vx.Nodup := hG.1.1.filter _
        have hVx_len : Vx.length + 1 = G.1.length := by
          have h1 := length_filter_compl G.1 (fun w => w != x)
          have h2 : (G.1.filter fun w => !(w != x)).length = 1 := by
            have hnd' := hG.1.1.filter (fun w => !(w != x))
            have hmem : ∀ w, w ∈ G.1.filter (fun w => !(w != x)) ↔ w = x := fun w => by
              simp only [List.mem_filter, Bool.not_eq_eq_eq_not, Bool.not_true,
                bne_eq_false_iff_eq, and_iff_right_iff_imp]
              exact fun h => h ▸ hx_mem
            cases hfl : G.1.filter (fun w => !(w != x)) with
            | nil => have := (hmem x).mpr rfl; rw [hfl] at this; cases this
            | cons a r =>
              have ha : a = x := (hmem a).mp (by rw [hfl]; simp); subst a
              cases r with
              | nil => rfl
              | cons b s =>
                have hb : b = x := (hmem b).mp (by rw [hfl]; simp); subst b
                rw [hfl] at hnd'; exact absurd List.mem_cons_self (List.nodup_cons.mp hnd').1
          change (G.1.filter fun w => w != x).length + 1 = G.1.length
          omega
        have hVx_ne : Vx ≠ [] := by intro h; rw [h] at hVx_len; simp at hVx_len; omega
        have hA_spec := bfsReachable_spec hVx_nd G.2.2 [Vx.headD 0]
        have hAB_len : A.length + B.length = Vx.length :=
          length_compl_of_sub hVx_nd hA_spec.1 hA_spec.2.1
        have hA_pos : 1 ≤ A.length := by
          have hvx0 : Vx.headD 0 ∈ Vx := by
            cases h : Vx with | nil => exact absurd h hVx_ne | cons _ _ => simp
          have hmem : Vx.headD 0 ∈ A := (hA_spec.2.2 _).mpr ⟨Vx.headD 0, by simp, [Vx.headD 0],
            ⟨by simp, rfl, rfl,
              fun w hw => by simp only [List.mem_singleton] at hw; exact hw ▸ hvx0,
              fun _ h => by simp at h⟩⟩
          exact List.length_pos_of_ne_nil (List.ne_nil_of_mem hmem)
        have hB_pos : 1 ≤ B.length := by omega
        have hV1_nd : V1.Nodup := List.nodup_cons.mpr ⟨fun hx => by
          have := (List.mem_filter.mp (hA_spec.2.1 x hx)).2; simp at this, hA_spec.1⟩
        have hV2_nd : V2.Nodup := List.nodup_cons.mpr ⟨fun hx => by
          have := (List.mem_filter.mp (List.mem_filter.mp hx).1).2; simp at this, hVx_nd.filter _⟩
        have hV1_sub : ∀ v ∈ V1, v ∈ G.1 := fun v hv => by
          rcases List.mem_cons.mp hv with rfl | hv
          · exact hx_mem
          · exact (List.mem_filter.mp (hA_spec.2.1 v hv)).1
        have hV2_sub : ∀ v ∈ V2, v ∈ G.1 := fun v hv => by
          rcases List.mem_cons.mp hv with rfl | hv
          · exact hx_mem
          · exact (List.mem_filter.mp (List.mem_filter.mp hv).1).1
        have hE12_part : E1.length + E2.length = G.2.2.length := by
          refine inducedEdges_partition ?_ ?_
          · intro e he
            have heV := hG.1.2.2.2 e he
            by_cases h1x : e.1 = x
            · by_cases h2A : e.2.1 ∈ A
              · left; exact ⟨by simp [V1, h1x], List.mem_cons_of_mem x h2A⟩
              · right; exact ⟨by simp [V2, h1x], List.mem_cons_of_mem x
                  (List.mem_filter.mpr ⟨List.mem_filter.mpr
                    ⟨heV.2.2.1, by rw [← h1x]; exact bne_iff_ne.mpr heV.1.ne'⟩, by simp [h2A]⟩)⟩
            · by_cases h2x : e.2.1 = x
              · by_cases h1A : e.1 ∈ A
                · left; exact ⟨List.mem_cons_of_mem x h1A, by simp [V1, h2x]⟩
                · right; exact ⟨List.mem_cons_of_mem x
                    (List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨heV.2.1, by simp [h1x]⟩,
                      by simp [h1A]⟩), by simp [V2, h2x]⟩
              · have h1Vx : e.1 ∈ Vx := List.mem_filter.mpr ⟨heV.2.1, by simp [h1x]⟩
                have h2Vx : e.2.1 ∈ Vx := List.mem_filter.mpr ⟨heV.2.2.1, by simp [h2x]⟩
                by_cases h1A : e.1 ∈ A
                · by_cases h2A : e.2.1 ∈ A
                  · left; exact ⟨List.mem_cons_of_mem x h1A, List.mem_cons_of_mem x h2A⟩
                  · exfalso
                    exact reachable_no_cross_edge hVx_nd h1A h2Vx h2A
                      (hasEdge_iff.mpr ⟨e, he, Or.inl ⟨rfl, rfl⟩⟩)
                · by_cases h2A : e.2.1 ∈ A
                  · exfalso
                    exact reachable_no_cross_edge hVx_nd h2A h1Vx h1A
                      (hasEdge_iff.mpr ⟨e, he, Or.inr ⟨rfl, rfl⟩⟩)
                  · right
                    exact ⟨List.mem_cons_of_mem x (List.mem_filter.mpr ⟨h1Vx, by simp [h1A]⟩),
                      List.mem_cons_of_mem x (List.mem_filter.mpr ⟨h2Vx, by simp [h2A]⟩)⟩
          · intro e he ⟨⟨h1a, h2a⟩, ⟨h1b, h2b⟩⟩
            have hlt := (hG.1.2.2.2 e he).1
            have hAB_d : ∀ w, w ∈ V1 → w ∈ V2 → w = x := fun w hw1 hw2 => by
              rcases List.mem_cons.mp hw1 with rfl | hw1
              · rfl
              · rcases List.mem_cons.mp hw2 with rfl | hw2
                · rfl
                · have := (List.mem_filter.mp hw2).2; simp [hw1] at this
            have h1 := hAB_d e.1 h1a h1b; have h2 := hAB_d e.2.1 h2a h2b; omega
        have hsum : 3 * V1.length < 2 * E1.length + 4 ∨ 3 * V2.length < 2 * E2.length + 4 := by
          simp only [V1, V2, List.length_cons]; have := hG.2.2; omega
        have hV1_ge2 : 2 ≤ V1.length := by simp only [V1, List.length_cons]; omega
        have hV1_lt : V1.length < G.1.length := by simp only [V1, List.length_cons]; omega
        have hV2_ge2 : 2 ≤ V2.length := by simp only [V2, List.length_cons]; omega
        have hV2_lt : V2.length < G.1.length := by simp only [V2, List.length_cons]; omega
        right
        dsimp only
        split_ifs with hd1
        · have hG1 := validWGraph_induced hG.1 hV1_nd hV1_sub
          refine ⟨rfl, ⟨hG1, hV1_ge2, hd1⟩, hV1_lt, Nat.le_succ _,
            (List.length_filter_le _ _).trans (by omega),
            fun _ c hc => isZeroMod4Cycle_of_sub hG.1 hG1 hV1_sub
              (fun e he => (List.mem_filter.mp he).1) hc, fun _ h => by simp at h⟩
        · have hd2 := hsum.resolve_left hd1
          have hG2 := validWGraph_induced hG.1 hV2_nd hV2_sub
          refine ⟨rfl, ⟨hG2, hV2_ge2, hd2⟩, hV2_lt, Nat.le_succ _,
            (List.length_filter_le _ _).trans (by omega),
            fun _ c hc => isZeroMod4Cycle_of_sub hG.1 hG2 hV2_sub
              (fun e he => (List.mem_filter.mp he).1) hc, fun _ h => by simp at h⟩
      | none =>
        have h2conn : ∀ u x y, x ∈ G.1 → y ∈ G.1 → x ≠ u → y ≠ u →
            ∃ q, IsSimplePath (G.1.filter fun w => w != u) G.2.2 q x y :=
          conn_of_no_cut hG.1 hconn_all fun u hu => by
            have h := List.find?_eq_none.mp hf3 u hu
            simp only [decide_eq_true_eq, not_lt] at h; exact h
        -- Case 4: 2-vertex cut `(x, y)`
        cases hf4 : (orderedPairs G.1).find? (fun xy =>
            let Vxy := G.1.filter fun w => w != xy.1 && w != xy.2
            (bfsReachable Vxy G.2.2 [Vxy.headD 0]).length < Vxy.length) with
        | some xy =>
          obtain ⟨x, y⟩ := xy
          have hxy_mem := List.mem_of_find?_eq_some hf4
          obtain ⟨hx_G, hy_G, hxy_lt⟩ := mem_orderedPairs_iff.mp hxy_mem
          have hxy_cut : (bfsReachable (G.1.filter fun w => w != x && w != y) G.2.2
              [(G.1.filter fun w => w != x && w != y).headD 0]).length <
              (G.1.filter fun w => w != x && w != y).length := of_decide_eq_true
            (List.find?_some (p := fun xy : ℕ × ℕ => decide ((bfsReachable
              (G.1.filter fun w => w != xy.1 && w != xy.2) G.2.2
              [(G.1.filter fun w => w != xy.1 && w != xy.2).headD 0]).length <
              (G.1.filter fun w => w != xy.1 && w != xy.2).length)) hf4)
          set Vxy := G.1.filter fun w => w != x && w != y
          set A := bfsReachable Vxy G.2.2 [Vxy.headD 0]
          set B := Vxy.filter fun v => !A.contains v
          set V1 := x :: y :: A
          set V2 := x :: y :: B
          set Eno := G.2.2.filter fun e => !edgeMatches x y e
          set E1 := inducedEdges Eno V1
          set E2 := inducedEdges Eno V2
          have hVxy_nd : Vxy.Nodup := hG.1.1.filter _
          have hVxy_len : Vxy.length + 2 = G.1.length := by
            have h1 := length_filter_compl G.1 (fun w => w != x && w != y)
            have h2 : (G.1.filter fun w => !(w != x && w != y)).length = 2 := by
              have hnd' := hG.1.1.filter (fun w => !(w != x && w != y))
              have hsub1 : (G.1.filter fun w => !(w != x && w != y)).length ≤ [x, y].length :=
                List.Nodup.length_le_of_subset hnd' fun w hw => by
                  have := (List.mem_filter.mp hw).2
                  simp only [Bool.not_eq_true', Bool.and_eq_false_iff, bne_eq_false_iff_eq] at this
                  simp [this]
              have hsub2 : [x, y].length ≤ (G.1.filter fun w => !(w != x && w != y)).length :=
                List.Nodup.length_le_of_subset (by simp [hxy_lt.ne]) fun w hw => by
                  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
                  rcases hw with rfl | rfl
                  · exact List.mem_filter.mpr ⟨hx_G, by simp⟩
                  · exact List.mem_filter.mpr ⟨hy_G, by simp⟩
              simp only [List.length_cons, List.length_nil] at hsub1 hsub2; omega
            dsimp only [Vxy]; omega
          have hVxy_ne : Vxy ≠ [] := by intro h; rw [h] at hVxy_len; simp at hVxy_len; omega
          have hA_spec := bfsReachable_spec hVxy_nd G.2.2 [Vxy.headD 0]
          have hAB_len : A.length + B.length = Vxy.length :=
            length_compl_of_sub hVxy_nd hA_spec.1 hA_spec.2.1
          have hA_pos : 1 ≤ A.length := by
            have h0 : Vxy.headD 0 ∈ Vxy := by
              cases h : Vxy with | nil => exact absurd h hVxy_ne | cons _ _ => simp
            have hm : Vxy.headD 0 ∈ A := (hA_spec.2.2 _).mpr ⟨Vxy.headD 0, by simp, [Vxy.headD 0],
              ⟨by simp, rfl, rfl,
                fun w hw => by simp only [List.mem_singleton] at hw; exact hw ▸ h0,
                fun _ h => by simp at h⟩⟩
            exact List.length_pos_of_ne_nil (List.ne_nil_of_mem hm)
          have hB_pos : 1 ≤ B.length := by omega
          have hx_not_Vxy : x ∉ Vxy := fun h => by have := (List.mem_filter.mp h).2; simp at this
          have hy_not_Vxy : y ∉ Vxy := fun h => by have := (List.mem_filter.mp h).2; simp at this
          have hV1_nd : V1.Nodup := List.nodup_cons.mpr ⟨fun h => by
            rcases List.mem_cons.mp h with h | h
            · exact hxy_lt.ne h
            · exact hx_not_Vxy (hA_spec.2.1 x h),
            List.nodup_cons.mpr ⟨fun h => hy_not_Vxy (hA_spec.2.1 y h), hA_spec.1⟩⟩
          have hV2_nd : V2.Nodup := List.nodup_cons.mpr ⟨fun h => by
            rcases List.mem_cons.mp h with h | h
            · exact hxy_lt.ne h
            · exact hx_not_Vxy (List.mem_filter.mp h).1,
            List.nodup_cons.mpr ⟨fun h => hy_not_Vxy (List.mem_filter.mp h).1, hVxy_nd.filter _⟩⟩
          have hV1_sub : ∀ v ∈ V1, v ∈ G.1 := fun v hv => by
            rcases List.mem_cons.mp hv with rfl | hv
            · exact hx_G
            · rcases List.mem_cons.mp hv with rfl | hv
              · exact hy_G
              · exact (List.mem_filter.mp (hA_spec.2.1 v hv)).1
          have hV2_sub : ∀ v ∈ V2, v ∈ G.1 := fun v hv => by
            rcases List.mem_cons.mp hv with rfl | hv
            · exact hx_G
            · rcases List.mem_cons.mp hv with rfl | hv
              · exact hy_G
              · exact (List.mem_filter.mp (List.mem_filter.mp hv).1).1
          have hE12_part : E1.length + E2.length = Eno.length := by
            refine inducedEdges_partition ?_ ?_
            · intro e he
              obtain ⟨heG, hne_xy⟩ := List.mem_filter.mp he
              have heV := hG.1.2.2.2 e heG
              have hnot_both : ¬((e.1 = x ∧ e.2.1 = y) ∨ (e.1 = y ∧ e.2.1 = x)) := by
                intro hm; have : edgeMatches x y e = true := by
                  rw [edgeMatches_eq_true_iff]; simp [hm]
                simp [this] at hne_xy
              by_cases h1x : e.1 = x ∨ e.1 = y
              · have h2_Vxy : e.2.1 ∈ Vxy := List.mem_filter.mpr ⟨heV.2.2.1, by
                  simp only [Bool.and_eq_true, bne_iff_ne]
                  rcases h1x with rfl | rfl
                  · exact ⟨heV.1.ne', fun h => hnot_both (Or.inl ⟨rfl, h⟩)⟩
                  · exact ⟨fun h => hnot_both (Or.inr ⟨rfl, h⟩), heV.1.ne'⟩⟩
                by_cases h2A : e.2.1 ∈ A
                · left; exact ⟨by rcases h1x with rfl | rfl <;> simp [V1],
                    List.mem_cons_of_mem x (List.mem_cons_of_mem y h2A)⟩
                · right; exact ⟨by rcases h1x with rfl | rfl <;> simp [V2],
                    List.mem_cons_of_mem x (List.mem_cons_of_mem y
                      (List.mem_filter.mpr ⟨h2_Vxy, by simp [h2A]⟩))⟩
              · by_cases h2x : e.2.1 = x ∨ e.2.1 = y
                · have h1_Vxy : e.1 ∈ Vxy := List.mem_filter.mpr ⟨heV.2.1, by
                    simp only [Bool.and_eq_true, bne_iff_ne]; push Not at h1x; exact h1x⟩
                  by_cases h1A : e.1 ∈ A
                  · left; exact ⟨List.mem_cons_of_mem x (List.mem_cons_of_mem y h1A),
                      by rcases h2x with rfl | rfl <;> simp [V1]⟩
                  · right; exact ⟨List.mem_cons_of_mem x (List.mem_cons_of_mem y
                      (List.mem_filter.mpr ⟨h1_Vxy, by simp [h1A]⟩)),
                      by rcases h2x with rfl | rfl <;> simp [V2]⟩
                · push Not at h1x h2x
                  have h1_Vxy : e.1 ∈ Vxy := List.mem_filter.mpr ⟨heV.2.1, by simp [h1x]⟩
                  have h2_Vxy : e.2.1 ∈ Vxy := List.mem_filter.mpr ⟨heV.2.2.1, by simp [h2x]⟩
                  by_cases h1A : e.1 ∈ A
                  · by_cases h2A : e.2.1 ∈ A
                    · left; exact ⟨List.mem_cons_of_mem x (List.mem_cons_of_mem y h1A),
                        List.mem_cons_of_mem x (List.mem_cons_of_mem y h2A)⟩
                    · exfalso
                      exact reachable_no_cross_edge hVxy_nd h1A h2_Vxy h2A
                        (hasEdge_iff.mpr ⟨e, heG, Or.inl ⟨rfl, rfl⟩⟩)
                  · by_cases h2A : e.2.1 ∈ A
                    · exfalso
                      exact reachable_no_cross_edge hVxy_nd h2A h1_Vxy h1A
                        (hasEdge_iff.mpr ⟨e, heG, Or.inr ⟨rfl, rfl⟩⟩)
                    · right; exact ⟨List.mem_cons_of_mem x (List.mem_cons_of_mem y
                        (List.mem_filter.mpr ⟨h1_Vxy, by simp [h1A]⟩)),
                        List.mem_cons_of_mem x (List.mem_cons_of_mem y
                          (List.mem_filter.mpr ⟨h2_Vxy, by simp [h2A]⟩))⟩
            · intro e he ⟨⟨h1a, h2a⟩, ⟨h1b, h2b⟩⟩
              obtain ⟨heG, hne_xy⟩ := List.mem_filter.mp he
              have hlt := (hG.1.2.2.2 e heG).1
              have hV12 : ∀ w, w ∈ V1 → w ∈ V2 → w = x ∨ w = y := fun w hw1 hw2 => by
                rcases List.mem_cons.mp hw1 with rfl | hw1
                · exact Or.inl rfl
                · rcases List.mem_cons.mp hw1 with rfl | hw1
                  · exact Or.inr rfl
                  · rcases List.mem_cons.mp hw2 with rfl | hw2
                    · exact Or.inl rfl
                    · rcases List.mem_cons.mp hw2 with rfl | hw2
                      · exact Or.inr rfl
                      · have := (List.mem_filter.mp hw2).2; simp [hw1] at this
              rcases hV12 e.1 h1a h1b with h1 | h1 <;> rcases hV12 e.2.1 h2a h2b with h2 | h2
              · omega
              · have : edgeMatches x y e = true := by rw [edgeMatches_eq_true_iff]; simp [h1, h2]
                simp [this] at hne_xy
              · have : edgeMatches x y e = true := by rw [edgeMatches_eq_true_iff]; simp [h1, h2]
                simp [this] at hne_xy
              · omega
          have hEno_len : G.2.2.length ≤ Eno.length + 1 := by
            have h1 := length_filter_compl G.2.2 (fun e => !edgeMatches x y e)
            have hndE : G.2.2.Nodup := List.Nodup.of_map _ hG.1.2.2.1
            have h2 : (G.2.2.filter fun e => !!edgeMatches x y e).length ≤ 1 := by
              cases hfl : G.2.2.filter (fun e => !!edgeMatches x y e) with
              | nil => simp
              | cons e1 r =>
                cases r with
                | nil => simp
                | cons e2 s =>
                  exfalso
                  have hnd' := hndE.filter (fun e => !!edgeMatches x y e)
                  rw [hfl] at hnd'
                  have he1 : e1 ∈ G.2.2 ∧ edgeMatches x y e1 = true := by
                    have := List.mem_filter.mp (show e1 ∈ G.2.2.filter _ by rw [hfl]; simp)
                    simpa using this
                  have he2 : e2 ∈ G.2.2 ∧ edgeMatches x y e2 = true := by
                    have := List.mem_filter.mp (show e2 ∈ G.2.2.filter _ by rw [hfl]; simp)
                    simpa using this
                  have h1_lt := (hG.1.2.2.2 e1 he1.1).1
                  have h2_lt := (hG.1.2.2.2 e2 he2.1).1
                  simp only [edgeMatches_eq_true_iff] at he1 he2
                  have hp : (e1.1, e1.2.1) = (e2.1, e2.2.1) := by
                    rcases he1.2 with ⟨a1, a2⟩ | ⟨a1, a2⟩ <;>
                      rcases he2.2 with ⟨b1, b2⟩ | ⟨b1, b2⟩
                    · exact Prod.ext (a1.trans b1.symm) (a2.trans b2.symm)
                    · omega
                    · omega
                    · omega
                  have heq := edge_eq_of_endpoints_eq hG.1 he1.1 he2.1 hp
                  subst heq; exact (List.nodup_cons.mp hnd').1 List.mem_cons_self
            dsimp only [Eno]; omega
          have hA_ne : A ≠ [] := by intro h; rw [h] at hA_pos; simp at hA_pos
          have hB_ne : B ≠ [] := by intro h; rw [h] at hB_pos; simp at hB_pos
          obtain ⟨p1, hp1_eq, hp1_sp, hp1_len, hp1_int⟩ :=
            exists_side_path_of_2cut hx_G hy_G hxy_lt h2conn hA_ne hA_spec.2.1
              (fun u hu v hv hadj => by
                by_contra hnv; exact reachable_no_cross_edge hVxy_nd hu hv hnv hadj)
              rfl hV1_nd rfl
          obtain ⟨p2, hp2_eq, hp2_sp, hp2_len, hp2_int⟩ :=
            exists_side_path_of_2cut hx_G hy_G hxy_lt h2conn hB_ne
              (fun v hv => (List.mem_filter.mp hv).1)
              (fun u hu v hv hadj => by
                refine List.mem_filter.mpr ⟨hv, ?_⟩
                simp only [Bool.not_eq_true', Bool.eq_false_iff]
                intro hvA
                have hu_nA : u ∉ A := by have := (List.mem_filter.mp hu).2; simpa using this
                exact reachable_no_cross_edge hVxy_nd (List.contains_iff_mem.mp hvA)
                  (List.mem_filter.mp hu).1 hu_nA (by rw [hasEdge_comm]; exact hadj))
              rfl hV2_nd rfl
          have hE1_sub : ∀ e ∈ E1, e ∈ G.2.2 := fun e he =>
            (List.mem_filter.mp (List.mem_filter.mp he).1).1
          have hE2_sub : ∀ e ∈ E2, e ∈ G.2.2 := fun e he =>
            (List.mem_filter.mp (List.mem_filter.mp he).1).1
          have hp1_G : IsSimplePath G.1 G.2.2 p1 x y :=
            isSimplePath_subset_edges hp1_sp hV1_sub hE1_sub
          have hp2_G : IsSimplePath G.1 G.2.2 p2 x y :=
            isSimplePath_subset_edges hp2_sp hV2_sub hE2_sub
          have hp12_disj : ∀ v ∈ p1, v ∈ p2 → v = x ∨ v = y := fun v hv1 hv2 => by
            have hvV1 := hp1_sp.2.2.2.1 v hv1
            have hvV2 := hp2_sp.2.2.2.1 v hv2
            rcases List.mem_cons.mp hvV1 with rfl | hv1'
            · exact Or.inl rfl
            · rcases List.mem_cons.mp hv1' with rfl | hvA
              · exact Or.inr rfl
              · rcases List.mem_cons.mp hvV2 with rfl | hv2'
                · exact Or.inl rfl
                · rcases List.mem_cons.mp hv2' with rfl | hvB
                  · exact Or.inr rfl
                  · have := (List.mem_filter.mp hvB).2; simp [hvA] at this
          dsimp only
          rw [hp1_eq, hp2_eq]
          simp only [Option.elim_some, id_eq]
          by_cases hsum0 : (pathWeight G.2.2 p1 + pathWeight G.2.2 p2) % 4 = 0
          · simp only [hsum0, beq_self_eq_true, ↓reduceIte]
            obtain ⟨hc, hw⟩ :=
              isSimpleCycle_of_two_paths hp1_G hp2_G hxy_lt.ne (Or.inl hp1_len) hp12_disj
            left
            exact ⟨cycleOfPaths p1 p2, rfl,
              ⟨hc, (cycleWeight_even hG.1 hc).1, by rw [cycleOfPaths_eq_append, hw]; exact hsum0⟩,
              List.Nodup.length_le_of_subset hc.2.1 hc.2.2.1⟩
          · have hneq0 : ((pathWeight G.2.2 p1 + pathWeight G.2.2 p2) % 4 == 0) = false :=
              beq_eq_false_iff_ne.mpr hsum0
            simp only [hneq0, Bool.false_eq_true, ↓reduceIte]
            by_cases hcol : G.2.1.getD x false ≠ G.2.1.getD y false
            · -- Subcase 4a: opposite colors
              have hcb : (G.2.1.getD x false != G.2.1.getD y false) = true := bne_iff_ne.mpr hcol
              simp only [hcb, ↓reduceIte]
              have hp1_odd : pathWeight G.2.2 p1 % 2 = 1 := by
                have hpar := pathWeight_parity hG.1 hp1_G
                rw [beq_eq_false_iff_ne.mpr hcol] at hpar
                have : p1.length % 2 ≠ 1 := by
                  intro h; rw [decide_eq_true h] at hpar; cases hpar.2
                omega
              have hp2_odd : pathWeight G.2.2 p2 % 2 = 1 := by
                have hpar := pathWeight_parity hG.1 hp2_G
                rw [beq_eq_false_iff_ne.mpr hcol] at hpar
                have : p2.length % 2 ≠ 1 := by
                  intro h; rw [decide_eq_true h] at hpar; cases hpar.2
                omega
              by_cases hedge0 : hasEdge G.2.2 x y = true ∧
                  (edgeWeightOf G.2.2 x y + pathWeight G.2.2 p1) % 4 = 0
              · have hcond : (hasEdge G.2.2 x y &&
                    (edgeWeightOf G.2.2 x y + pathWeight G.2.2 p1) % 4 == 0) = true := by
                  simp [hedge0.1, hedge0.2]
                simp only [hcond, ↓reduceIte]
                have hcap : cycleAdjPairs p1 = pathAdjPairs p1 ++ [(y, x)] := by
                  cases h : p1 with
                  | nil => simp [h] at hp1_len
                  | cons u r =>
                    have hu : u = x := by have := hp1_G.2.1; rw [h] at this; simpa using this
                    subst u; simp only [cycleAdjPairs_cons]; rw [← h]
                    simpa using pathAdjPairs_append p1 [y, x] y hp1_G.2.2.1 rfl
                have hp1_sc : IsSimpleCycle G p1 := by
                  refine ⟨hp1_len, hp1_G.1, hp1_G.2.2.2.1, fun uv huv => ?_⟩
                  rw [hcap, List.mem_append, List.mem_singleton] at huv
                  rcases huv with huv | rfl
                  · exact hp1_G.2.2.2.2 uv huv
                  · rw [hasEdge_comm]; exact hedge0.1
                have hp1_cw : cycleWeight G.2.2 p1 =
                    pathWeight G.2.2 p1 + edgeWeightOf G.2.2 x y := by
                  rw [cycleWeight_eq_foldl, pathWeight_eq_foldl]
                  rw [hcap, List.foldl_append, List.foldl_cons, List.foldl_nil, edgeWeightOf_comm]
                left
                exact ⟨p1, rfl, ⟨hp1_sc, (cycleWeight_even hG.1 hp1_sc).1, by rw [hp1_cw]; omega⟩,
                  List.Nodup.length_le_of_subset hp1_sc.2.1 hp1_sc.2.2.1⟩
              · have hcond : (hasEdge G.2.2 x y &&
                    (edgeWeightOf G.2.2 x y + pathWeight G.2.2 p1) % 4 == 0) = false := by
                  rw [Bool.eq_false_iff]; intro h
                  simp only [Bool.and_eq_true, beq_iff_eq] at h; exact hedge0 h
                simp only [hcond, Bool.false_eq_true, ↓reduceIte]
                have hsum4a : 3 * V1.length < 2 * (E1.length + 1) + 4 ∨
                    3 * V2.length < 2 * (E2.length + 1) + 4 := by
                  simp only [V1, V2, List.length_cons]; have := hG.2.2; omega
                right
                split_ifs with hd1
                · have hres := reduceStep_case4a_step hG hx_G hy_G hxy_lt hcol
                    hV1_nd hV1_sub (by simp [V1]) (by simp [V1])
                    (by simp only [V1, List.length_cons]; omega) rfl hd1 hp2_G hp2_len
                    (fun w hw hwV1 => by
                      have hwB := hp2_int w hw
                      rcases List.mem_cons.mp hwV1 with rfl | hwV1
                      · exact hx_not_Vxy (List.mem_filter.mp hwB).1
                      · rcases List.mem_cons.mp hwV1 with rfl | hwA
                        · exact hy_not_Vxy (List.mem_filter.mp hwB).1
                        · have := (List.mem_filter.mp hwB).2; simp [hwA] at this) hp2_odd
                  refine ⟨rfl, hres.1, hres.2.1, hres.2.2.1, hres.2.2.2.1, fun h => by simp at h,
                    fun e he => by
                      simp only [Option.some.injEq] at he; subst he
                      exact ⟨hres.2.2.2.2.1, hres.2.2.2.2.2.1, rfl, hres.2.2.2.2.2.2.1,
                        hres.2.2.2.2.2.2.2.1, hres.2.2.2.2.2.2.2.2⟩⟩
                · have hd2 := hsum4a.resolve_left hd1
                  have hres := reduceStep_case4a_step hG hx_G hy_G hxy_lt hcol
                    hV2_nd hV2_sub (by simp [V2]) (by simp [V2])
                    (by simp only [V2, List.length_cons]; omega) rfl hd2 hp1_G hp1_len
                    (fun w hw hwV2 => by
                      have hwA := hp1_int w hw
                      rcases List.mem_cons.mp hwV2 with hwx | hwV2
                      · exact hx_not_Vxy (hwx ▸ hA_spec.2.1 w hwA)
                      · rcases List.mem_cons.mp hwV2 with hwy | hwB
                        · exact hy_not_Vxy (hwy ▸ hA_spec.2.1 w hwA)
                        · have := (List.mem_filter.mp hwB).2; simp [hwA] at this) hp1_odd
                  refine ⟨rfl, hres.1, hres.2.1, hres.2.2.1, hres.2.2.2.1, fun h => by simp at h,
                    fun e he => by
                      simp only [Option.some.injEq] at he; subst he
                      exact ⟨hres.2.2.2.2.1, hres.2.2.2.2.2.1, rfl, hres.2.2.2.2.2.2.1,
                        hres.2.2.2.2.2.2.2.1, hres.2.2.2.2.2.2.2.2⟩⟩
            · -- Subcase 4b: same color (`color[x] = color[y]`)
              push Not at hcol
              have hcb : (G.2.1.getD x false != G.2.1.getD y false) = false := by
                rw [hcol]; simp
              simp only [hcb, Bool.false_eq_true, ↓reduceIte]
              have hno_xy : hasEdge G.2.2 x y = false := by
                rw [Bool.eq_false_iff]; intro h; exact color_ne_of_hasEdge hG.1 h hcol
              have hEno_eq : Eno = G.2.2 := List.filter_eq_self.mpr fun e he => by
                by_contra hm
                have hm' : edgeMatches x y e = true := by simpa using hm
                simp only [edgeMatches_eq_true_iff] at hm'
                have := hasEdge_iff.mpr ⟨e, he, hm'⟩; rw [hno_xy] at this; cases this
              have hE12_full : E1.length + E2.length = G.2.2.length := by
                rw [hE12_part, hEno_eq]
              have hp1_even : pathWeight G.2.2 p1 % 2 = 0 := by
                have hpar := pathWeight_parity hG.1 hp1_G
                simp only [hcol, beq_self_eq_true] at hpar
                have hlen_odd : p1.length % 2 = 1 := of_decide_eq_true hpar.2.symm; omega
              have hp2_even : pathWeight G.2.2 p2 % 2 = 0 := by
                have hpar := pathWeight_parity hG.1 hp2_G
                simp only [hcol, beq_self_eq_true] at hpar
                have hlen_odd : p2.length % 2 = 1 := of_decide_eq_true hpar.2.symm; omega
              by_cases hA1 : A.length = 1
              · have hA1' : (bfsReachable (G.1.filter fun w => w != x && w != y) G.2.2
                    [(G.1.filter fun w => w != x && w != y).headD 0]).length = 1 := hA1
                simp only [hA1', beq_self_eq_true, ↓reduceIte]
                obtain ⟨a, hAeq⟩ : ∃ a, A = [a] := List.length_eq_one_iff.mp hA1
                have ha_A : a ∈ A := by rw [hAeq]; simp
                have ha_Vxy : a ∈ Vxy := hA_spec.2.1 a ha_A
                have ha_not_V2 : a ∉ V2 := fun h => by
                  rcases List.mem_cons.mp h with rfl | h
                  · exact hx_not_Vxy ha_Vxy
                  · rcases List.mem_cons.mp h with rfl | h
                    · exact hy_not_Vxy ha_Vxy
                    · have := (List.mem_filter.mp h).2; simp [hAeq] at this
                have hE1_len2 : E1.length = 2 := by
                  have hle2 : E1.length ≤ 2 := by
                    have hsub_pair : (E1.map fun e => (e.1, e.2.1)).length ≤
                        [(min x a, max x a), (min y a, max y a)].length := by
                      have hnd1 : (E1.map fun e => (e.1, e.2.1)).Nodup :=
                        hG.1.2.2.1.sublist ((List.filter_sublist.trans List.filter_sublist).map _)
                      refine List.Nodup.length_le_of_subset hnd1 fun pq hpq => ?_
                      obtain ⟨e, he, rfl⟩ := List.mem_map.mp hpq
                      have heG := hE1_sub e he
                      have heV := hG.1.2.2.2 e heG
                      have hbm := (List.mem_filter.mp he).2
                      simp only [Bool.and_eq_true, List.contains_iff_mem, V1, hAeq, List.mem_cons,
                        List.not_mem_nil, or_false] at hbm
                      have hne_xy : ¬((e.1 = x ∧ e.2.1 = y) ∨ (e.1 = y ∧ e.2.1 = x)) := fun hm => by
                        have := hasEdge_iff.mpr ⟨e, heG, hm⟩; rw [hno_xy] at this; cases this
                      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq]
                      rcases hbm.1 with h1 | h1 | h1 <;> rcases hbm.2 with h2 | h2 | h2
                      · omega
                      · exact absurd (Or.inl ⟨h1, h2⟩) hne_xy
                      · left; rw [h1, h2]; exact ⟨by omega, by omega⟩
                      · exact absurd (Or.inr ⟨h1, h2⟩) hne_xy
                      · omega
                      · right; rw [h1, h2]; exact ⟨by omega, by omega⟩
                      · left; rw [h1, h2]; exact ⟨by omega, by omega⟩
                      · right; rw [h1, h2]; exact ⟨by omega, by omega⟩
                      · omega
                    simpa using hsub_pair
                  have hge2 : 2 ≤ E1.length := by
                    have hdeg := hmin_deg a (List.mem_filter.mp ha_Vxy).1
                    have hsub_a : (G.2.2.filter fun e => e.1 == a || e.2.1 == a) ⊆ E1 := by
                      intro e he
                      obtain ⟨heG, hinc⟩ := List.mem_filter.mp he
                      have heEno : e ∈ Eno := by rw [hEno_eq]; exact heG
                      have heV := hG.1.2.2.2 e heG
                      simp only [Bool.or_eq_true, beq_iff_eq] at hinc
                      have hboth : e.1 ∈ V1 ∧ e.2.1 ∈ V1 := by
                        have hnot_B : ∀ w ∈ G.1, hasEdge G.2.2 a w = true → w ∈ V1 :=
                          fun w hw hadj => by
                            by_cases hwx : w = x
                            · simp [V1, hwx]
                            · by_cases hwy : w = y
                              · simp [V1, hwy]
                              · have hw_Vxy : w ∈ Vxy :=
                                  List.mem_filter.mpr ⟨hw, by simp [hwx, hwy]⟩
                                have hwA : w ∈ A := by
                                  by_contra hnw
                                  exact reachable_no_cross_edge hVxy_nd ha_A hw_Vxy hnw hadj
                                exact List.mem_cons_of_mem x (List.mem_cons_of_mem y hwA)
                        rcases hinc with h1 | h2
                        · exact ⟨by simp [V1, hAeq, h1],
                            hnot_B e.2.1 heV.2.2.1 (hasEdge_iff.mpr ⟨e, heG, Or.inl ⟨h1, rfl⟩⟩)⟩
                        · exact ⟨hnot_B e.1 heV.2.1 (hasEdge_iff.mpr ⟨e, heG, Or.inr ⟨rfl, h2⟩⟩),
                            by simp [V1, hAeq, h2]⟩
                      exact List.mem_filter.mpr ⟨heEno, by simp [hboth.1, hboth.2]⟩
                    have hnd_a :=
                      (List.Nodup.of_map _ hG.1.2.2.1).filter (fun e => e.1 == a || e.2.1 == a)
                    exact hdeg.trans (List.Nodup.length_le_of_subset hnd_a hsub_a)
                  omega
                have hres := handleDeg2Cut_spec hG hx_G hy_G hxy_lt hcol hV2_nd hV2_sub
                  (by simp [V2]) (by simp [V2]) ha_not_V2
                  (by simp only [V2, List.length_cons]; omega)
                  (by change inducedEdges Eno V2 = inducedEdges G.2.2 V2; rw [hEno_eq])
                  (by change E2.length + 2 = G.2.2.length; omega) hp1_G
                  (fun v hv1 hv2 => by
                    have hv1' := hp1_sp.2.2.2.1 v hv1
                    rcases List.mem_cons.mp hv1' with rfl | hv1'
                    · exact Or.inl rfl
                    · rcases List.mem_cons.mp hv1' with rfl | hvA
                      · exact Or.inr rfl
                      · rw [hAeq, List.mem_singleton] at hvA
                        exact absurd (hvA ▸ hv2) ha_not_V2)
                  hp1_len hp2_sp
                rcases hres with hfound | ⟨h1, h2, h3, h4, h5', h6, h7⟩
                · exact Or.inl hfound
                · exact Or.inr ⟨h1, h3, h4, h5'.trans (Nat.le_succ _), h6.trans (by omega),
                    fun _ => h7, fun _ he => by rw [h2] at he; simp at he⟩
              · have hA1_f : ((bfsReachable (G.1.filter fun w => w != x && w != y) G.2.2
                    [(G.1.filter fun w => w != x && w != y).headD 0]).length == 1) = false :=
                  beq_eq_false_iff_ne.mpr hA1
                simp only [hA1_f, Bool.false_eq_true, ↓reduceIte]
                by_cases hB1 : B.length = 1
                · have hB1' : (List.filter (fun v => !(bfsReachable
                      (G.1.filter fun w => w != x && w != y) G.2.2
                      [(G.1.filter fun w => w != x && w != y).headD 0]).contains v)
                      (G.1.filter fun w => w != x && w != y)).length = 1 := hB1
                  simp only [hB1', beq_self_eq_true, ↓reduceIte]
                  obtain ⟨b, hBeq⟩ : ∃ b, B = [b] := List.length_eq_one_iff.mp hB1
                  have hb_B : b ∈ B := by rw [hBeq]; simp
                  have hb_Vxy : b ∈ Vxy := (List.mem_filter.mp hb_B).1
                  have hb_not_V1 : b ∉ V1 := fun h => by
                    rcases List.mem_cons.mp h with rfl | h
                    · exact hx_not_Vxy hb_Vxy
                    · rcases List.mem_cons.mp h with rfl | h
                      · exact hy_not_Vxy hb_Vxy
                      · have := (List.mem_filter.mp hb_B).2; simp [h] at this
                  have hE2_len2 : E2.length = 2 := by
                    have hle2 : E2.length ≤ 2 := by
                      have hnd2 : (E2.map fun e => (e.1, e.2.1)).Nodup :=
                        hG.1.2.2.1.sublist ((List.filter_sublist.trans List.filter_sublist).map _)
                      have hsub_pair : (E2.map fun e => (e.1, e.2.1)).length ≤
                          [(min x b, max x b), (min y b, max y b)].length := by
                        refine List.Nodup.length_le_of_subset hnd2 fun pq hpq => ?_
                        obtain ⟨e, he, rfl⟩ := List.mem_map.mp hpq
                        have heG := hE2_sub e he
                        have heV := hG.1.2.2.2 e heG
                        have hbm := (List.mem_filter.mp he).2
                        simp only [Bool.and_eq_true, List.contains_iff_mem, V2, hBeq, List.mem_cons,
                          List.not_mem_nil, or_false] at hbm
                        have hne_xy : ¬((e.1 = x ∧ e.2.1 = y) ∨ (e.1 = y ∧ e.2.1 = x)) :=
                          fun hm => by
                            have := hasEdge_iff.mpr ⟨e, heG, hm⟩; rw [hno_xy] at this; cases this
                        simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq]
                        rcases hbm.1 with h1 | h1 | h1 <;> rcases hbm.2 with h2 | h2 | h2
                        · omega
                        · exact absurd (Or.inl ⟨h1, h2⟩) hne_xy
                        · left; rw [h1, h2]; exact ⟨by omega, by omega⟩
                        · exact absurd (Or.inr ⟨h1, h2⟩) hne_xy
                        · omega
                        · right; rw [h1, h2]; exact ⟨by omega, by omega⟩
                        · left; rw [h1, h2]; exact ⟨by omega, by omega⟩
                        · right; rw [h1, h2]; exact ⟨by omega, by omega⟩
                        · omega
                      simpa using hsub_pair
                    have hge2 : 2 ≤ E2.length := by
                      have hdeg := hmin_deg b (List.mem_filter.mp hb_Vxy).1
                      have hsub_b : (G.2.2.filter fun e => e.1 == b || e.2.1 == b) ⊆ E2 := by
                        intro e he
                        obtain ⟨heG, hinc⟩ := List.mem_filter.mp he
                        have heEno : e ∈ Eno := by rw [hEno_eq]; exact heG
                        have heV := hG.1.2.2.2 e heG
                        simp only [Bool.or_eq_true, beq_iff_eq] at hinc
                        have hboth : e.1 ∈ V2 ∧ e.2.1 ∈ V2 := by
                          have hnot_A : ∀ w ∈ G.1, hasEdge G.2.2 b w = true → w ∈ V2 :=
                            fun w hw hadj => by
                              by_cases hwx : w = x
                              · simp [V2, hwx]
                              · by_cases hwy : w = y
                                · simp [V2, hwy]
                                · have hw_Vxy : w ∈ Vxy :=
                                    List.mem_filter.mpr ⟨hw, by simp [hwx, hwy]⟩
                                  have hwB : w ∈ B := List.mem_filter.mpr ⟨hw_Vxy, by
                                    simp only [Bool.not_eq_true', Bool.eq_false_iff]
                                    intro hwA
                                    have hb_nA : b ∉ A := by
                                      have := (List.mem_filter.mp hb_B).2; simpa using this
                                    exact reachable_no_cross_edge hVxy_nd
                                      (List.contains_iff_mem.mp hwA) hb_Vxy hb_nA
                                      (by rw [hasEdge_comm]; exact hadj)⟩
                                  exact List.mem_cons_of_mem x (List.mem_cons_of_mem y hwB)
                          rcases hinc with h1 | h2
                          · exact ⟨by simp [V2, hBeq, h1],
                              hnot_A e.2.1 heV.2.2.1 (hasEdge_iff.mpr ⟨e, heG, Or.inl ⟨h1, rfl⟩⟩)⟩
                          · exact ⟨hnot_A e.1 heV.2.1 (hasEdge_iff.mpr ⟨e, heG, Or.inr ⟨rfl, h2⟩⟩),
                              by simp [V2, hBeq, h2]⟩
                        exact List.mem_filter.mpr ⟨heEno, by simp [hboth.1, hboth.2]⟩
                      have hnd_b :=
                        (List.Nodup.of_map _ hG.1.2.2.1).filter (fun e => e.1 == b || e.2.1 == b)
                      exact hdeg.trans (List.Nodup.length_le_of_subset hnd_b hsub_b)
                    omega
                  have hres := handleDeg2Cut_spec hG hx_G hy_G hxy_lt hcol hV1_nd hV1_sub
                    (by simp [V1]) (by simp [V1]) hb_not_V1
                    (by simp only [V1, List.length_cons]; omega)
                    (by change inducedEdges Eno V1 = inducedEdges G.2.2 V1; rw [hEno_eq])
                    (by change E1.length + 2 = G.2.2.length; omega) hp2_G
                    (fun v hv2 hv1 => by
                      have hv2' := hp2_sp.2.2.2.1 v hv2
                      rcases List.mem_cons.mp hv2' with rfl | hv2'
                      · exact Or.inl rfl
                      · rcases List.mem_cons.mp hv2' with rfl | hvB
                        · exact Or.inr rfl
                        · rw [hBeq, List.mem_singleton] at hvB
                          exact absurd (hvB ▸ hv1) hb_not_V1)
                    hp2_len hp1_sp
                  rcases hres with hfound | ⟨h1, h2, h3, h4, h5', h6, h7⟩
                  · exact Or.inl hfound
                  · exact Or.inr ⟨h1, h3, h4, h5'.trans (Nat.le_succ _), h6.trans (by omega),
                      fun _ => h7, fun _ he => by rw [h2] at he; simp at he⟩
                · -- Subcase 4b-i: `2 ≤ A.length ∧ 2 ≤ B.length`, add virtual vertex `z`!
                  have hB1_f : ((List.filter (fun v => !(bfsReachable
                      (G.1.filter fun w => w != x && w != y) G.2.2
                      [(G.1.filter fun w => w != x && w != y).headD 0]).contains v)
                      (G.1.filter fun w => w != x && w != y)).length == 1) = false :=
                    beq_eq_false_iff_ne.mpr hB1
                  simp only [hB1_f, Bool.false_eq_true, ↓reduceIte]
                  have hsum4b : 3 * (V1.length + 1) < 2 * (E1.length + 2) + 4 ∨
                      3 * (V2.length + 1) < 2 * (E2.length + 2) + 4 := by
                    simp only [V1, V2, List.length_cons]; have := hG.2.2; omega
                  right
                  split_ifs with hd1
                  · have hres := reduceStep_case4b_step hG hx_G hy_G hxy_lt hcol
                      hV1_nd hV1_sub (by simp [V1]) (by simp [V1])
                      (by simp only [V1, List.length_cons]; omega) rfl hd1 hp2_G hp2_len
                      (fun w hw hwV1 => by
                        have hwB := hp2_int w hw
                        rcases List.mem_cons.mp hwV1 with rfl | hwV1
                        · exact hx_not_Vxy (List.mem_filter.mp hwB).1
                        · rcases List.mem_cons.mp hwV1 with rfl | hwA
                          · exact hy_not_Vxy (List.mem_filter.mp hwB).1
                          · have := (List.mem_filter.mp hwB).2; simp [hwA] at this) hp2_even
                    refine ⟨rfl, hres.1, hres.2.1, hres.2.2.1, hres.2.2.2.1, fun h => by simp at h,
                      fun e he => by
                        simp only [Option.some.injEq] at he; subst he
                        exact ⟨hres.2.2.2.2.1, hres.2.2.2.2.2.1,
                          by simp [hres.2.2.2.2.2.2.1], hres.2.2.2.2.2.2.2.1,
                          hres.2.2.2.2.2.2.2.2.1, hres.2.2.2.2.2.2.2.2.2⟩⟩
                  · have hd2 := hsum4b.resolve_left hd1
                    have hres := reduceStep_case4b_step hG hx_G hy_G hxy_lt hcol
                      hV2_nd hV2_sub (by simp [V2]) (by simp [V2])
                      (by simp only [V2, List.length_cons]; omega) rfl hd2 hp1_G hp1_len
                      (fun w hw hwV2 => by
                        have hwA := hp1_int w hw
                        rcases List.mem_cons.mp hwV2 with hwx | hwV2
                        · exact hx_not_Vxy (hwx ▸ hA_spec.2.1 w hwA)
                        · rcases List.mem_cons.mp hwV2 with hwy | hwB
                          · exact hy_not_Vxy (hwy ▸ hA_spec.2.1 w hwA)
                          · have := (List.mem_filter.mp hwB).2; simp [hwA] at this) hp1_even
                    refine ⟨rfl, hres.1, hres.2.1, hres.2.2.1, hres.2.2.2.1, fun h => by simp at h,
                      fun e he => by
                        simp only [Option.some.injEq] at he; subst he
                        exact ⟨hres.2.2.2.2.1, hres.2.2.2.2.2.1,
                          by simp [hres.2.2.2.2.2.2.1], hres.2.2.2.2.2.2.2.1,
                          hres.2.2.2.2.2.2.2.2.1, hres.2.2.2.2.2.2.2.2.2⟩⟩
        | none =>
          -- Case 5: 3-connected!
          have h3conn : ∀ u v x y, x ∈ G.1 → y ∈ G.1 → x ≠ u → x ≠ v → y ≠ u → y ≠ v →
              ∃ q, IsSimplePath (G.1.filter fun w => w != u && w != v) G.2.2 q x y :=
            conn_of_no_2cut hG.1 h2conn fun xy hxy => by
              have h := List.find?_eq_none.mp hf4 xy hxy
              simp only [decide_eq_true_eq, not_lt] at h; exact h
          have h2edge : ∀ e ∈ G.2.2, ∃ q, IsSimplePath G.1
              (G.2.2.filter fun e' => !edgeMatches e.1 e.2.1 e') q e.1 e.2.1 :=
            fun _ he => twoEdgeConn_of_twoConn hG.1 hmin_deg h2conn he
          obtain ⟨c, hc_eq, hc_ok⟩ := findCycle3Conn_spec hG h2conn h3conn h2edge
          left
          exact ⟨c, hc_eq, hc_ok, List.Nodup.length_le_of_subset hc_ok.1.2.1 hc_ok.1.2.2.1⟩

/-- **Main correctness theorem**: for every `{1, 3}`-weighted simple bipartite graph `G` with
`2 ≤ |V|` and `3 |V| < 2 |E| + 4`, `findZeroMod4Cycle G` returns a valid simple cycle of length
`≥ 4` and total weight `≡ 0 (mod 4)`. -/
theorem findZeroMod4Cycle_spec {G : WGraph} (hG : ValidDense G) :
    ∃ c, findZeroMod4Cycle G = some c ∧ IsZeroMod4Cycle G c := by
  let Inv (k : ℕ) (st : ReduceState) : Prop :=
    (∃ c, st.2.2 = some c ∧ IsZeroMod4Cycle G (st.2.1.foldl liftStep c)) ∨
    (st.2.2 = none ∧ ValidDense st.1 ∧ st.1.1.length + k ≤ G.1.length ∧
      ∀ c, IsZeroMod4Cycle st.1 c → IsZeroMod4Cycle G (st.2.1.foldl liftStep c))
  have hiter : ∀ k, Inv k (reduceStep^[k] (G, [], none)) := by
    intro k
    induction k with
    | zero =>
      right
      exact ⟨rfl, hG, by simp, fun c hc => hc⟩
    | succ k ih =>
      simp only [Function.iterate_succ_apply']
      set st := reduceStep^[k] (G, [], none)
      rcases ih with ⟨c, hfound, hok⟩ | ⟨hnone, hGd, hlen, hlift⟩
      · left
        unfold reduceStep
        simp only [hfound, Option.isSome_some, ↓reduceIte]
        exact ⟨c, rfl, hok⟩
      · unfold reduceStep
        simp only [hnone, Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
        have hspec := reduceStepRaw_spec hGd
        rcases hspec with ⟨c, hfc, hcz, hclen⟩ | ⟨hfn, hG'd, hVlt, hClen, hElen, hlnone, hlsome⟩
        · simp only [hfc]
          have hguard : (c.length ≤ st.1.1.length + 1 &&
              c.all (fun v => v ≤ st.1.2.1.length)) = true := by
            simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
            refine ⟨by omega, fun v hv => (hGd.1.2.1 v (hcz.1.2.2.1 v hv)).le⟩
          simp only [hguard, ↓reduceIte]
          left
          exact ⟨c, rfl, hlift c hcz⟩
        · simp only [hfn]
          have hgg : validStepGraphGuard st.1 (reduceStepRaw st.1).1 = true := by
            unfold validStepGraphGuard
            simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
            refine ⟨⟨⟨⟨hVlt, hClen⟩, hElen⟩, fun v hv => ?_⟩, fun e he => ?_⟩
            · have := hG'd.1.2.1 v hv; omega
            · have heG := hG'd.1.2.2.2 e he
              have h1 := hG'd.1.2.1 _ heG.2.1; have h2 := hG'd.1.2.1 _ heG.2.2.1; omega
          simp only [hgg, ↓reduceIte]
          cases hlo : (reduceStepRaw st.1).2.1 with
          | none =>
            right
            exact ⟨rfl, hG'd, by dsimp only; omega, fun c hc => hlift c (hlnone hlo c hc)⟩
          | some e =>
            obtain ⟨he1, he2, hez, helen, hem, helift⟩ := hlsome e hlo
            have hlg : validLiftGuard (st.1.2.1.length + 1) (st.1.1.length + 1) e = true := by
              unfold validLiftGuard
              simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
              exact ⟨⟨⟨⟨he1, he2⟩, hez⟩, by omega⟩, hem⟩
            simp only [hlg, ↓reduceIte]
            right
            exact ⟨rfl, hG'd, by dsimp only; omega, fun c hc => by
              simp only [List.foldl_cons]
              exact hlift (liftStep c e) (helift c hc)⟩
  have hfin := hiter G.1.length
  set st := reduceStep^[G.1.length] (G, [], none)
  rcases hfin with ⟨c, hfound, hok⟩ | ⟨_, hGd, hlen, _⟩
  · unfold findZeroMod4Cycle
    refine ⟨st.2.1.foldl liftStep c, ?_, hok⟩
    dsimp only; rw [hfound]; rfl
  · exfalso
    have := five_le_verts_of_validDense hGd
    omega

end Papers.arxiv_2503_17114
