module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michał Szyfelbein, "Approximating the
   Average-Case Graph Search Problem with Non-Uniform Costs", arXiv:2511.06564,
   https://arxiv.org/abs/2511.06564, DOI: https://doi.org/10.1007/978-981-95-7127-7_7. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.Classes.NP
public import CslibFrontier.Computability.Complexity.Problems.Graph
public import CslibFrontier.Computability.Complexity.Problems.Graph.RotationSystem.Certificate
public import Papers.arxiv_2511_06564.Ordering
public import Papers.arxiv_2511_06564.Subdivision
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.PolyTime.Graph.RotationSystem
import CslibFrontier.Tactic.EncLen
import Mathlib.Data.List.GetD

/-!
# Encodings, Polynomial-Time Graph Predicates, and NP Membership (Appendix B)

This module defines the `Cslib.Complexity` decision-problem encodings and languages for the
Decision Tree Search Problem and the uniform-cost edge-query Tree Search Problem from Appendix B
(`main.tex:833-880`) of Michał Szyfelbein's *Approximating the Average-Case Graph Search Problem
with Non-Uniform Costs* (`arXiv:2511.06564`), together with certified multi-tape Turing-machine
polynomial-time predicates and the `NP` membership proofs (`main.tex:841-842`).

## Main definitions

* `VertexTreeSearchInstance`, `encVertexTreeSearch`: binary-encoded instances `(((G, c), w), K)` of
  vertex-query Decision Tree Search.
* `EdgeTreeSearchInstance`, `encEdgeTreeSearch`: binary-encoded instances `((G, w), K)` of
  uniform-cost edge-query Tree Search.
* `VertexTreeSearch`, `VertexTreeSearchDeg16`, `VertexTreeSearchDiam8`: decision languages for
  Decision Tree Search on trees, trees of max degree `≤ 16`, and trees of diameter `≤ 8`.
* `EdgeTreeSearchPos`, `EdgeTreeSearchDeg16`, `EdgeTreeSearchDiam4`: decision languages for
  positive-weight edge-query Tree Search on trees, max degree `≤ 16`, and diameter `≤ 4`.
* `isTreeBool`, `maxDegLeBool`, `diamLeBool`, `orderingCostLeBool`: executable polynomial-time
  checkers.

## Main results

* `vertexTreeSearch_mem_NP`, `vertexTreeSearchDeg16_mem_NP`, `vertexTreeSearchDiam8_mem_NP`:
  Decision Tree Search (general trees, `Δ(T) ≤ 16`, and `diam(T) ≤ 8`) belongs to
  `Cslib.Complexity.NP encVertexTreeSearch` (`main.tex:841-842`).
-/

public section

namespace Papers.arxiv_2511_06564

open Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

section EncodingsAndLanguages

/-- Executable association-list lookup for vertex costs/weights, defaulting to `0` if absent. -/
def lookupNat (assoc : List (ℕ × ℕ)) (v : ℕ) : ℕ :=
  ((assoc.filter fun e => decide (e.1 = v)).headD (0, 0)).2

/-- If `assoc` has distinct keys and contains `(v, val)`, then `lookupNat assoc v = val`. -/
theorem lookupNat_eq_of_nodup {assoc : List (ℕ × ℕ)} (hnd : (assoc.map Prod.fst).Nodup)
    {v val : ℕ} (hmem : (v, val) ∈ assoc) :
    lookupNat assoc v = val := by
  induction assoc with
  | nil => cases hmem
  | cons hd tl ih =>
    simp only [List.map_cons, List.nodup_cons] at hnd
    rcases List.mem_cons.mp hmem with rfl | htl
    · simp [lookupNat]
    · have hne : hd.1 ≠ v := fun hEq =>
        hnd.1 (hEq ▸ List.mem_map.mpr ⟨(v, val), htl, rfl⟩)
      simp only [lookupNat, List.filter_cons, decide_eq_true_eq, hne, ↓reduceIte]
      exact ih hnd.2 htl

/-- An instance `(((G, cList), wList), K)` of the vertex-query Decision Tree Search Problem. -/
abbrev VertexTreeSearchInstance : Type :=
  ((Cslib.Complexity.Graph × List (ℕ × ℕ)) × List (ℕ × ℕ)) × ℕ

/-- Binary framing encoding of `VertexTreeSearchInstance`. -/
abbrev encVertexTreeSearch : VertexTreeSearchInstance ↪ List Bool :=
  encPair
    (encPair
      (encPair encGraph (encList (encPair encNat encNat)))
      (encList (encPair encNat encNat)))
    encNat

/-- An instance `((G, wList), K)` of the edge-query uniform-cost Tree Search Problem. -/
abbrev EdgeTreeSearchInstance : Type :=
  (Cslib.Complexity.Graph × List (ℕ × ℕ)) × ℕ

/-- Binary framing encoding of `EdgeTreeSearchInstance`. -/
abbrev encEdgeTreeSearch : EdgeTreeSearchInstance ↪ List Bool :=
  encPair (encPair encGraph (encList (encPair encNat encNat))) encNat

/-- Decision Tree Search Problem on trees (`main.tex:834-838`): `G.induced` is a tree and admits
a vertex-query decision tree of weighted cost at most `K`. -/
def VertexTreeSearch : Set VertexTreeSearchInstance :=
  {inst | inst.1.1.1.induced.IsTree ∧
    ∃ D : DecisionTree inst.1.1.1.induced,
      cost inst.1.1.1.induced
        (fun v => lookupNat inst.1.1.2 v.1)
        (fun v => lookupNat inst.1.2 v.1) D ≤ inst.2}

/-- Decision Tree Search Problem restricted to trees with `Δ(T) ≤ 16` (`main.tex:837`). -/
def VertexTreeSearchDeg16 : Set VertexTreeSearchInstance :=
  {inst | inst ∈ VertexTreeSearch ∧ inst.1.1.1.induced.maxDegree ≤ 16}

/-- Decision Tree Search Problem restricted to trees with `diam(T) ≤ 8` (`main.tex:837`). -/
def VertexTreeSearchDiam8 : Set VertexTreeSearchInstance :=
  {inst | inst ∈ VertexTreeSearch ∧ inst.1.1.1.induced.diam ≤ 8}

/-- Edge-query, uniform-cost, positive-weight Tree Search Problem (`main.tex:844-846`). -/
def EdgeTreeSearchPos : Set EdgeTreeSearchInstance :=
  {inst | inst.1.1.induced.IsTree ∧
    (∀ v : {v // v ∈ inst.1.1.vertices}, 0 < lookupNat inst.1.2 v.1) ∧
    ∃ D : EdgeDecisionTree inst.1.1.induced,
      edgeCost inst.1.1.induced (fun v => lookupNat inst.1.2 v.1) D ≤ inst.2}

/-- Edge-query Tree Search restricted to trees with `Δ(T) ≤ 16` (`main.tex:845`). -/
def EdgeTreeSearchDeg16 : Set EdgeTreeSearchInstance :=
  {inst | inst ∈ EdgeTreeSearchPos ∧ inst.1.1.induced.maxDegree ≤ 16}

/-- Edge-query Tree Search restricted to trees with `diam(T) ≤ 4` (`main.tex:845`). -/
def EdgeTreeSearchDiam4 : Set EdgeTreeSearchInstance :=
  {inst | inst ∈ EdgeTreeSearchPos ∧ inst.1.1.induced.diam ≤ 4}

/-- Membership characterization for `VertexTreeSearch`. -/
theorem mem_vertexTreeSearch_iff {inst : VertexTreeSearchInstance} :
    inst ∈ VertexTreeSearch ↔
      inst.1.1.1.induced.IsTree ∧
        ∃ D : DecisionTree inst.1.1.1.induced,
          cost inst.1.1.1.induced
            (fun v => lookupNat inst.1.1.2 v.1)
            (fun v => lookupNat inst.1.2 v.1) D ≤ inst.2 := by
  rfl

/-- Membership characterization for `VertexTreeSearchDeg16`. -/
theorem mem_vertexTreeSearchDeg16_iff {inst : VertexTreeSearchInstance} :
    inst ∈ VertexTreeSearchDeg16 ↔
      inst ∈ VertexTreeSearch ∧ inst.1.1.1.induced.maxDegree ≤ 16 := by
  rfl

/-- Membership characterization for `VertexTreeSearchDiam8`. -/
theorem mem_vertexTreeSearchDiam8_iff {inst : VertexTreeSearchInstance} :
    inst ∈ VertexTreeSearchDiam8 ↔
      inst ∈ VertexTreeSearch ∧ inst.1.1.1.induced.diam ≤ 8 := by
  rfl

/-- Membership characterization for `EdgeTreeSearchPos`. -/
theorem mem_edgeTreeSearchPos_iff {inst : EdgeTreeSearchInstance} :
    inst ∈ EdgeTreeSearchPos ↔
      inst.1.1.induced.IsTree ∧
        (∀ v : {v // v ∈ inst.1.1.vertices}, 0 < lookupNat inst.1.2 v.1) ∧
        ∃ D : EdgeDecisionTree inst.1.1.induced,
          edgeCost inst.1.1.induced (fun v => lookupNat inst.1.2 v.1) D ≤ inst.2 := by
  rfl

/-- Membership characterization for `EdgeTreeSearchDeg16`. -/
theorem mem_edgeTreeSearchDeg16_iff {inst : EdgeTreeSearchInstance} :
    inst ∈ EdgeTreeSearchDeg16 ↔
      inst ∈ EdgeTreeSearchPos ∧ inst.1.1.induced.maxDegree ≤ 16 := by
  rfl

/-- Membership characterization for `EdgeTreeSearchDiam4`. -/
theorem mem_edgeTreeSearchDiam4_iff {inst : EdgeTreeSearchInstance} :
    inst ∈ EdgeTreeSearchDiam4 ↔
      inst ∈ EdgeTreeSearchPos ∧ inst.1.1.induced.diam ≤ 4 := by
  rfl

end EncodingsAndLanguages

section PolyTimeHelpers

/-- Looking up a binary key in a binary association list is polynomial-time. -/
theorem computableInPolyTime_lookupNat :
    ComputableInPolyTime (fun p : List (ℕ × ℕ) × ℕ => lookupNat p.1 p.2)
      (encPair (encList (encPair encNat encNat)) encNat) encNat := by
  unfold lookupNat
  fun_prop

/-- Compositional polynomial-time rule for `lookupNat`. -/
theorem computableInPolyTime_lookupNat_comp {α : Type} {enc : α ↪ List Bool}
    {assoc : α → List (ℕ × ℕ)} {v : α → ℕ}
    (hA : ComputableInPolyTime assoc enc (encList (encPair encNat encNat)))
    (hv : ComputableInPolyTime v enc encNat) :
    ComputableInPolyTime (fun x => lookupNat (assoc x) (v x)) enc encNat :=
  computableInPolyTime_lookupNat.comp (hA.prod hv)

/-- Compositional polynomial-time rule for `RotationCertificate.componentBool`. -/
theorem computableInPolyTime_componentBool_comp {α : Type} {enc : α ↪ List Bool}
    {G : α → Cslib.Complexity.Graph} {r v : α → ℕ}
    (hG : ComputableInPolyTime G enc encGraph)
    (hr : ComputableInPolyTime r enc encNat)
    (hv : ComputableInPolyTime v enc encNat) :
    ComputableInPolyTime
      (fun x => Cslib.Complexity.Graph.RotationCertificate.componentBool (G x) (r x) (v x))
      enc encBool := by
  unfold Cslib.Complexity.Graph.RotationCertificate.componentBool
  have hComp : ComputableInPolyTime
      (fun x => Cslib.Complexity.Graph.RotationCertificate.componentVertices (G x) (r x))
      enc (encList encNat) :=
    Cslib.Complexity.Graph.RotationCertificate.computableInPolyTime_componentVertices.comp
      (hG.prod hr)
  exact anyWithInput hComp (by fun_prop)

/-- One BFS expansion step `componentStep` is polynomial-time. -/
theorem computableInPolyTime_componentStep :
    ComputableInPolyTime
      (fun p : Cslib.Complexity.Graph × List ℕ =>
        Cslib.Complexity.Graph.RotationCertificate.componentStep p.1 p.2)
      (encPair encGraph (encList encNat)) (encList encNat) := by
  unfold Cslib.Complexity.Graph.RotationCertificate.componentStep encGraph
  fun_prop

/-- Vertices reachable from `u` in `G` in at most `k` edges via `k` BFS steps. -/
def ballK (k : ℕ) (G : Cslib.Complexity.Graph) (u : ℕ) : List ℕ :=
  (Cslib.Complexity.Graph.RotationCertificate.componentStep G)^[k] [u]

/-- For any fixed radius `k`, computing `ballK k G u` is polynomial-time. -/
theorem computableInPolyTime_ballK (k : ℕ) :
    ComputableInPolyTime (fun p : Cslib.Complexity.Graph × ℕ => ballK k p.1 p.2)
      (encPair encGraph encNat) (encList encNat) := by
  induction k with
  | zero =>
    have hEq : (fun p : Cslib.Complexity.Graph × ℕ => ballK 0 p.1 p.2) = fun p => [p.2] := rfl
    rw [hEq]
    fun_prop
  | succ k ih =>
    have hEq : (fun p : Cslib.Complexity.Graph × ℕ => ballK (k + 1) p.1 p.2) =
        fun p =>
          Cslib.Complexity.Graph.RotationCertificate.componentStep p.1 (ballK k p.1 p.2) := by
      funext p
      simp only [ballK, Function.iterate_succ_apply']
    rw [hEq]
    exact computableInPolyTime_componentStep.comp ((fst encGraph encNat).prod ih)

/-- Exact characterization of `ballK`: for `u ∈ G.vertices`, `v ∈ ballK k G u` iff `v` is reachable
from `u` in `G.induced` by a walk of length at most `k`. -/
theorem mem_ballK_iff {k : ℕ} {G : Cslib.Complexity.Graph} {u v : ℕ} (hu : u ∈ G.vertices) :
    v ∈ ballK k G u ↔
      ∃ hv : v ∈ G.vertices, ∃ p : G.induced.Walk ⟨u, hu⟩ ⟨v, hv⟩, p.length ≤ k := by
  induction k generalizing v with
  | zero =>
    simp only [ballK, Function.iterate_zero_apply, List.mem_singleton]
    constructor
    · rintro rfl
      exact ⟨hu, SimpleGraph.Walk.nil, le_rfl⟩
    · rintro ⟨hv, p, hp⟩
      have h0 : p.length = 0 := Nat.eq_zero_of_le_zero hp
      exact (congrArg Subtype.val (SimpleGraph.Walk.eq_of_length_eq_zero h0)).symm
  | succ k ih =>
    simp only [ballK, Function.iterate_succ_apply',
      Cslib.Complexity.Graph.RotationCertificate.componentStep, List.mem_append,
      List.mem_filter, List.any_eq_true, Cslib.Complexity.Graph.adjBool_eq_true_iff]
    constructor
    · rintro (hOld | ⟨hv, x, hxOld, hxv⟩)
      · obtain ⟨hv, p, hp⟩ := ih.mp hOld
        exact ⟨hv, p, hp.trans (Nat.le_succ k)⟩
      · obtain ⟨hx, p, hp⟩ := ih.mp hxOld
        have hstep : G.induced.Adj ⟨x, hx⟩ ⟨v, hv⟩ := hxv
        refine ⟨hv, p.append (SimpleGraph.Walk.cons hstep SimpleGraph.Walk.nil), ?_⟩
        rw [SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_cons,
          SimpleGraph.Walk.length_nil]
        omega
    · rintro ⟨hv, p, hp⟩
      by_cases hle : p.length ≤ k
      · exact Or.inl (ih.mpr ⟨hv, p, hle⟩)
      · right
        have hpos : 0 < p.length := by omega
        let rev := p.reverse
        cases hrev : rev with
        | nil =>
          have := congrArg SimpleGraph.Walk.length hrev
          simp only [rev, SimpleGraph.Walk.length_reverse, SimpleGraph.Walk.length_nil] at this
          omega
        | @cons _ mid _ hstep rest =>
          have hlen : rest.length + 1 = p.length := by
            have := congrArg SimpleGraph.Walk.length hrev
            simp only [rev, SimpleGraph.Walk.length_reverse, SimpleGraph.Walk.length_cons] at this
            omega
          have hmidOld : mid.1 ∈ ballK k G u := by
            apply ih.mpr
            refine ⟨mid.2, rest.reverse, ?_⟩
            rw [SimpleGraph.Walk.length_reverse]
            omega
          exact ⟨hv, mid.1, hmidOld, hstep.symm⟩

/-- For every declared vertex `u`, counting neighbors in `G.distinctVertices` equals its degree in
`G.induced`. -/
theorem countP_adjBool_eq_degree {G : Cslib.Complexity.Graph} (u : {v // v ∈ G.vertices}) :
    G.distinctVertices.countP (G.adjBool u.1) = G.induced.degree u := by
  classical
  rw [List.countP_eq_length_filter, SimpleGraph.degree]
  have hnd : (G.distinctVertices.filter (G.adjBool u.1)).Nodup :=
    G.nodup_distinctVertices.filter _
  rw [← List.toFinset_card_of_nodup hnd]
  refine Finset.card_bij (fun x hx => ⟨x, by
      rw [List.mem_toFinset, List.mem_filter] at hx
      exact G.mem_distinctVertices.mp hx.1⟩) ?_ ?_ ?_
  · intro x hx
    rw [List.mem_toFinset, List.mem_filter] at hx
    rw [SimpleGraph.mem_neighborFinset, Cslib.Complexity.Graph.induced_adj]
    exact (G.adjBool_eq_true_iff u.1 x).mp hx.2
  · intro x₁ _ x₂ _ hEq
    exact congrArg Subtype.val hEq
  · intro y hy
    rw [SimpleGraph.mem_neighborFinset, Cslib.Complexity.Graph.induced_adj] at hy
    refine ⟨y.1, ?_, rfl⟩
    rw [List.mem_toFinset, List.mem_filter]
    exact ⟨G.mem_distinctVertices.mpr y.2, (G.adjBool_eq_true_iff u.1 y.1).mpr hy⟩

/-- Executable polynomial-time test for `G.induced.IsTree`. -/
def isTreeBool (G : Cslib.Complexity.Graph) : Bool :=
  let vs := G.distinctVertices
  !vs.isEmpty &&
    (vs.all fun v =>
      Cslib.Complexity.Graph.RotationCertificate.componentBool G (vs.headD 0) v) &&
    decide ((vs.flatMap fun u => vs.filter fun v => G.adjBool u v).length + 2 = 2 * vs.length)

/-- `isTreeBool G = true ↔ G.induced.IsTree`. -/
theorem isTreeBool_eq_true_iff (G : Cslib.Complexity.Graph) :
    isTreeBool G = true ↔ G.induced.IsTree := by
  classical
  rw [SimpleGraph.isTree_iff_connected_and_card]
  simp only [isTreeBool, Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff,
    List.all_eq_true, decide_eq_true_eq]
  have hFlatLen :
      (G.distinctVertices.flatMap fun u =>
        G.distinctVertices.filter fun v => G.adjBool u v).length =
      2 * Nat.card G.induced.edgeSet := by
    rw [List.length_flatMap]
    have hMapEq :
        (G.distinctVertices.map fun u => (G.distinctVertices.filter (G.adjBool u)).length).sum =
        ∑ u : {v // v ∈ G.vertices}, G.induced.degree u := by
      rw [← List.sum_toFinset _ G.nodup_distinctVertices]
      refine Finset.sum_bij (fun x hx => ⟨x, G.mem_distinctVertices.mp (List.mem_toFinset.mp hx)⟩)
        (fun _ _ => Finset.mem_univ _)
        (fun _ _ _ _ h => congrArg Subtype.val h)
        (fun y _ => ⟨y.1, List.mem_toFinset.mpr (G.mem_distinctVertices.mpr y.2), rfl⟩)
        (fun x hx => by
          rw [← List.countP_eq_length_filter]
          exact countP_adjBool_eq_degree ⟨x, G.mem_distinctVertices.mp (List.mem_toFinset.mp hx)⟩)
    rw [hMapEq, SimpleGraph.sum_degrees_eq_twice_card_edges, SimpleGraph.edgeFinset,
      Set.toFinset_card, Nat.card_eq_fintype_card]
  have hCardV : G.distinctVertices.length = Nat.card {v // v ∈ G.vertices} := by
    rw [G.length_distinctVertices, G.natCard_vertexSubtype]
  constructor
  · rintro ⟨⟨hne, hAll⟩, hDegEq⟩
    have hHeadMem : G.distinctVertices.headD 0 ∈ G.vertices := by
      cases hvs : G.distinctVertices with
      | nil => exact absurd hvs hne
      | cons a tl =>
        simp only [List.headD_cons]
        exact G.mem_distinctVertices.mp (hvs ▸ List.mem_cons_self ..)
    have hConn : G.induced.Connected := by
      refine { preconnected := fun x y => ?_, nonempty := ⟨⟨G.distinctVertices.headD 0, hHeadMem⟩⟩ }
      have hx := (Cslib.Complexity.Graph.RotationCertificate.componentBool_eq_true_iff hHeadMem).mp
        (hAll x.1 (G.mem_distinctVertices.mpr x.2))
      have hy := (Cslib.Complexity.Graph.RotationCertificate.componentBool_eq_true_iff hHeadMem).mp
        (hAll y.1 (G.mem_distinctVertices.mpr y.2))
      exact hx.2.2.symm.trans hy.2.2
    refine ⟨hConn, ?_⟩
    rw [hFlatLen, hCardV] at hDegEq
    omega
  · rintro ⟨hConn, hCardEq⟩
    obtain ⟨v₀⟩ := hConn.nonempty
    have hne : G.distinctVertices ≠ [] := by
      intro hemp
      have hmem := G.mem_distinctVertices.mpr v₀.2
      rw [hemp] at hmem
      cases hmem
    have hHeadMem : G.distinctVertices.headD 0 ∈ G.vertices := by
      cases hvs : G.distinctVertices with
      | nil => exact absurd hvs hne
      | cons a tl =>
        simp only [List.headD_cons]
        exact G.mem_distinctVertices.mp (hvs ▸ List.mem_cons_self ..)
    refine ⟨⟨hne, fun v hv => ?_⟩, ?_⟩
    · rw [Cslib.Complexity.Graph.RotationCertificate.componentBool_eq_true_iff hHeadMem]
      have hvG : v ∈ G.vertices := G.mem_distinctVertices.mp hv
      exact ⟨hHeadMem, hvG, hConn ⟨G.distinctVertices.headD 0, hHeadMem⟩ ⟨v, hvG⟩⟩
    · rw [hFlatLen, hCardV]
      omega

/-- Testing `isTreeBool` is polynomial-time. -/
theorem computableInPolyTime_isTreeBool :
    ComputableInPolyTime isTreeBool encGraph encBool := by
  unfold isTreeBool
  have h1 : ComputableInPolyTime (fun G : Cslib.Complexity.Graph => !G.distinctVertices.isEmpty)
      encGraph encBool := by
    fun_prop
  have h2 : ComputableInPolyTime
      (fun G : Cslib.Complexity.Graph =>
        G.distinctVertices.all fun v =>
          Cslib.Complexity.Graph.RotationCertificate.componentBool G
            (G.distinctVertices.headD 0) v)
      encGraph encBool := by
    apply allWithInput (encA := encNat) (by fun_prop)
    exact computableInPolyTime_componentBool_comp (by fun_prop)
      ((headD (encA := encNat) (encL := encList encNat) 0).comp (by fun_prop))
      (by fun_prop)
  have hFlat : ComputableInPolyTime
      (fun G : Cslib.Complexity.Graph =>
        (G.distinctVertices.flatMap fun u =>
          G.distinctVertices.filter fun v => G.adjBool u v).length)
      encGraph encUnary := by
    have hFM : ComputableInPolyTime
        (fun G : Cslib.Complexity.Graph =>
          G.distinctVertices.flatMap fun u =>
            G.distinctVertices.filter fun v => G.adjBool u v)
        encGraph (encList encNat) := by
      apply flatMapWithInput (encA := encNat) (encB := encNat) (by fun_prop)
      apply filterWithInput (encA := encNat) (by fun_prop)
      fun_prop
    exact (length_list encNat).comp hFM
  have h3 : ComputableInPolyTime
      (fun G : Cslib.Complexity.Graph =>
        decide ((G.distinctVertices.flatMap fun u =>
          G.distinctVertices.filter fun v => G.adjBool u v).length + 2 =
            2 * G.distinctVertices.length))
      encGraph encBool := by
    have hL : ComputableInPolyTime
        (fun G : Cslib.Complexity.Graph =>
          (G.distinctVertices.flatMap fun u =>
            G.distinctVertices.filter fun v => G.adjBool u v).length + 2)
        encGraph encUnary :=
      unary_add' hFlat (const 2)
    have hR : ComputableInPolyTime
        (fun G : Cslib.Complexity.Graph => 2 * G.distinctVertices.length)
        encGraph encUnary :=
      unary_mul' (const 2) ((length_list encNat).comp (by fun_prop))
    exact hL.decide_eq' hR
  exact bool_and' (bool_and' h1 h2) h3

/-- Executable polynomial-time test for `G.induced.maxDegree ≤ k`. -/
def maxDegLeBool (k : ℕ) (G : Cslib.Complexity.Graph) : Bool :=
  G.distinctVertices.all fun u => decide (G.distinctVertices.countP (G.adjBool u) ≤ k)

/-- `maxDegLeBool k G = true ↔ G.induced.maxDegree ≤ k`. -/
theorem maxDegLeBool_eq_true_iff (k : ℕ) (G : Cslib.Complexity.Graph) :
    maxDegLeBool k G = true ↔ G.induced.maxDegree ≤ k := by
  simp only [maxDegLeBool, List.all_eq_true, decide_eq_true_eq]
  constructor
  · intro h
    apply SimpleGraph.maxDegree_le_of_forall_degree_le
    intro u
    rw [← countP_adjBool_eq_degree u]
    exact h u.1 (G.mem_distinctVertices.mpr u.2)
  · intro h u hu
    have huG : u ∈ G.vertices := G.mem_distinctVertices.mp hu
    rw [countP_adjBool_eq_degree ⟨u, huG⟩]
    exact (G.induced.degree_le_maxDegree ⟨u, huG⟩).trans h

/-- Testing `maxDegLeBool k` is polynomial-time for any fixed `k`. -/
theorem computableInPolyTime_maxDegLeBool (k : ℕ) :
    ComputableInPolyTime (maxDegLeBool k) encGraph encBool := by
  unfold maxDegLeBool
  apply allWithInput (encA := encNat) (by fun_prop)
  have hcnt : ComputableInPolyTime
      (fun p : Cslib.Complexity.Graph × ℕ => p.1.distinctVertices.countP (p.1.adjBool p.2))
      (encPair encGraph encNat) encUnary := by
    apply countPWithInput (encA := encNat) (by fun_prop)
    fun_prop
  exact unary_le' hcnt (const k)

/-- Executable polynomial-time test for `G.induced.diam ≤ k` (on connected graphs). -/
def diamLeBool (k : ℕ) (G : Cslib.Complexity.Graph) : Bool :=
  G.distinctVertices.all fun u =>
    G.distinctVertices.all fun v =>
      (ballK k G u).any fun w => decide (w = v)

/-- On any connected graph `G.induced`, `diamLeBool k G = true ↔ G.induced.diam ≤ k`. -/
theorem diamLeBool_eq_true_iff (k : ℕ) {G : Cslib.Complexity.Graph}
    (hconn : G.induced.Connected) :
    diamLeBool k G = true ↔ G.induced.diam ≤ k := by
  have : Nonempty {v // v ∈ G.vertices} := hconn.nonempty
  have hediam : G.induced.ediam ≠ ⊤ := SimpleGraph.connected_iff_ediam_ne_top.mp hconn
  simp only [diamLeBool, List.all_eq_true, List.any_eq_true, decide_eq_true_eq, exists_eq_right]
  constructor
  · intro h
    have hEd : G.induced.ediam ≤ k := by
      apply SimpleGraph.ediam_le_of_edist_le
      intro x y
      have hxy : y.1 ∈ ballK k G x.1 :=
        h x.1 (G.mem_distinctVertices.mpr x.2) y.1 (G.mem_distinctVertices.mpr y.2)
      obtain ⟨_, p, hp⟩ := (mem_ballK_iff x.2).mp hxy
      exact (SimpleGraph.edist_le p).trans (Nat.cast_le.mpr hp)
    rw [SimpleGraph.diam]
    have hcast : ((G.induced.ediam.toNat : ℕ) : ℕ∞) ≤ (k : ℕ∞) := by
      rwa [ENat.natCast_toNat hediam]
    exact Nat.cast_le.mp hcast
  · intro h u hu v hv
    have huG : u ∈ G.vertices := G.mem_distinctVertices.mp hu
    have hvG : v ∈ G.vertices := G.mem_distinctVertices.mp hv
    rw [mem_ballK_iff huG]
    obtain ⟨p, hp⟩ := (hconn ⟨u, huG⟩ ⟨v, hvG⟩).exists_walk_length_eq_edist
    have hle : (p.length : ℕ∞) ≤ (k : ℕ∞) := by
      calc (p.length : ℕ∞) = G.induced.edist ⟨u, huG⟩ ⟨v, hvG⟩ := hp
        _ ≤ G.induced.ediam := SimpleGraph.edist_le_ediam
        _ = (G.induced.diam : ℕ∞) := (ENat.natCast_toNat hediam).symm
        _ ≤ (k : ℕ∞) := Nat.cast_le.mpr h
    exact ⟨hvG, p, Nat.cast_le.mp hle⟩

/-- Testing `diamLeBool k` is polynomial-time for any fixed `k`. -/
theorem computableInPolyTime_diamLeBool (k : ℕ) :
    ComputableInPolyTime (diamLeBool k) encGraph encBool := by
  unfold diamLeBool
  apply allWithInput (encA := encNat) (by fun_prop)
  apply allWithInput (encA := encNat) (by fun_prop)
  have hBall : ComputableInPolyTime
      (fun p : (Cslib.Complexity.Graph × ℕ) × ℕ => ballK k p.1.1 p.1.2)
      (encPair (encPair encGraph encNat) encNat) (encList encNat) :=
    (computableInPolyTime_ballK k).comp (fst (encPair encGraph encNat) encNat)
  exact anyWithInput hBall (by fun_prop)

end PolyTimeHelpers

section NPMembership

/-- Subgraph of `G` restricted to vertices appearing at or after `v` in ordering `p`. -/
def afterGraph (G : Cslib.Complexity.Graph) (p : List ℕ) (v : ℕ) : Cslib.Complexity.Graph :=
  ⟨p.filter fun u => decide (p.idxOf v ≤ p.idxOf u), G.edges⟩

/-- Vertices of `p` reachable from `v` inside `afterGraph G p v`. -/
def afterCompVerts (G : Cslib.Complexity.Graph) (p : List ℕ) (v : ℕ) : List ℕ :=
  p.filter fun u =>
    Cslib.Complexity.Graph.RotationCertificate.componentBool (afterGraph G p v) v u

/-- Total weight of `afterCompVerts G p v` under association list `wList`. -/
def afterCompWeight (G : Cslib.Complexity.Graph) (wList : List (ℕ × ℕ))
    (p : List ℕ) (v : ℕ) : ℕ :=
  ((afterCompVerts G p v).map fun u => lookupNat wList u).sum

/-- Executable polynomial-time cost check for elimination ordering `p` on a vertex-query
instance. -/
def orderingCostLeBool (inst : VertexTreeSearchInstance) (p : List ℕ) : Bool :=
  let G := inst.1.1.1
  let cList := inst.1.1.2
  let wList := inst.1.2
  let K := inst.2
  decide ((p.map fun v => afterCompWeight G wList p v * lookupNat cList v).sum ≤ K)

/-- `afterGraph` is polynomial-time. -/
private theorem computableInPolyTime_afterGraph :
    ComputableInPolyTime
      (fun q : (Cslib.Complexity.Graph × List ℕ) × ℕ => afterGraph q.1.1 q.1.2 q.2)
      (encPair (encPair encGraph (encList encNat)) encNat) encGraph := by
  unfold afterGraph
  have hVerts : ComputableInPolyTime
      (fun q : (Cslib.Complexity.Graph × List ℕ) × ℕ =>
        q.1.2.filter fun u => decide (q.1.2.idxOf q.2 ≤ q.1.2.idxOf u))
      (encPair (encPair encGraph (encList encNat)) encNat) (encList encNat) := by
    apply filterWithInput (encA := encNat) (by fun_prop)
    have hL : ComputableInPolyTime
        (fun r : ((Cslib.Complexity.Graph × List ℕ) × ℕ) × ℕ => r.1.1.2.idxOf r.1.2)
        (encPair (encPair (encPair encGraph (encList encNat)) encNat) encNat) encUnary := by
      fun_prop
    have hR : ComputableInPolyTime
        (fun r : ((Cslib.Complexity.Graph × List ℕ) × ℕ) × ℕ => r.1.1.2.idxOf r.2)
        (encPair (encPair (encPair encGraph (encList encNat)) encNat) encNat) encUnary := by
      fun_prop
    exact unary_le' hL hR
  have hEdges : ComputableInPolyTime
      (fun q : (Cslib.Complexity.Graph × List ℕ) × ℕ => q.1.1.edges)
      (encPair (encPair encGraph (encList encNat)) encNat)
      (encList (encPair encNat encNat)) :=
    encGraph_edges_polyTime ((fst encGraph (encList encNat)).comp (fst _ _))
  exact encGraph_mk_polyTime hVerts hEdges

/-- `afterCompVerts` is polynomial-time. -/
private theorem computableInPolyTime_afterCompVerts :
    ComputableInPolyTime
      (fun q : (Cslib.Complexity.Graph × List ℕ) × ℕ => afterCompVerts q.1.1 q.1.2 q.2)
      (encPair (encPair encGraph (encList encNat)) encNat) (encList encNat) := by
  unfold afterCompVerts
  apply filterWithInput (encA := encNat) ((snd encGraph (encList encNat)).comp (fst _ _))
  exact computableInPolyTime_componentBool_comp
    (computableInPolyTime_afterGraph.comp (fst _ _))
    ((snd _ _).comp (fst _ _))
    (snd _ _)

/-- Compositional polynomial-time rule for `afterCompVerts`. -/
private theorem computableInPolyTime_afterCompVerts_comp {α : Type} {enc : α ↪ List Bool}
    {G : α → Cslib.Complexity.Graph} {p : α → List ℕ} {v : α → ℕ}
    (hG : ComputableInPolyTime G enc encGraph)
    (hp : ComputableInPolyTime p enc (encList encNat))
    (hv : ComputableInPolyTime v enc encNat) :
    ComputableInPolyTime (fun x => afterCompVerts (G x) (p x) (v x)) enc (encList encNat) := by
  simpa only [Function.comp_def] using
    computableInPolyTime_afterCompVerts.comp ((hG.prod hp).prod hv)

/-- Compositional polynomial-time rule for `afterCompWeight`. -/
private theorem computableInPolyTime_afterCompWeight_comp {α : Type} {enc : α ↪ List Bool}
    {G : α → Cslib.Complexity.Graph} {wList : α → List (ℕ × ℕ)} {p : α → List ℕ} {v : α → ℕ}
    (hG : ComputableInPolyTime G enc encGraph)
    (hW : ComputableInPolyTime wList enc (encList (encPair encNat encNat)))
    (hp : ComputableInPolyTime p enc (encList encNat))
    (hv : ComputableInPolyTime v enc encNat) :
    ComputableInPolyTime (fun x => afterCompWeight (G x) (wList x) (p x) (v x)) enc encNat := by
  unfold afterCompWeight
  have hVerts := computableInPolyTime_afterCompVerts_comp hG hp hv
  have hMap : ComputableInPolyTime
      (fun x => (afterCompVerts (G x) (p x) (v x)).map fun u => lookupNat (wList x) u)
      enc (encList encNat) :=
    mapWithInput hVerts
      (computableInPolyTime_lookupNat_comp (hW.comp (fst enc encNat)) (snd enc encNat))
  exact binary_sum.comp hMap

/-- Compositional polynomial-time rule for `orderingCostLeBool`. -/
private theorem computableInPolyTime_orderingCostLeBool_comp {α : Type} {enc : α ↪ List Bool}
    {inst : α → VertexTreeSearchInstance} {p : α → List ℕ}
    (hG : ComputableInPolyTime (fun x => (inst x).1.1.1) enc encGraph)
    (hC : ComputableInPolyTime (fun x => (inst x).1.1.2) enc (encList (encPair encNat encNat)))
    (hW : ComputableInPolyTime (fun x => (inst x).1.2) enc (encList (encPair encNat encNat)))
    (hK : ComputableInPolyTime (fun x => (inst x).2) enc encNat)
    (hp : ComputableInPolyTime p enc (encList encNat)) :
    ComputableInPolyTime (fun x => orderingCostLeBool (inst x) (p x)) enc encBool := by
  unfold orderingCostLeBool
  have hFst : ComputableInPolyTime (fun r : α × ℕ => r.1) (encPair enc encNat) enc :=
    fst enc encNat
  have hSnd : ComputableInPolyTime (fun r : α × ℕ => r.2) (encPair enc encNat) encNat :=
    snd enc encNat
  have hTerm : ComputableInPolyTime
      (fun r : α × ℕ =>
        afterCompWeight (inst r.1).1.1.1 (inst r.1).1.2 (p r.1) r.2 *
          lookupNat (inst r.1).1.1.2 r.2)
      (encPair enc encNat) encNat :=
    binary_mul'
      (computableInPolyTime_afterCompWeight_comp
        (hG.comp hFst) (hW.comp hFst) (hp.comp hFst) hSnd)
      (computableInPolyTime_lookupNat_comp (hC.comp hFst) hSnd)
  have hSum : ComputableInPolyTime
      (fun x => ((p x).map fun v =>
        afterCompWeight (inst x).1.1.1 (inst x).1.2 (p x) v *
          lookupNat (inst x).1.1.2 v).sum) enc encNat :=
    binary_sum.comp (mapWithInput hp hTerm)
  exact binary_le' hSum hK

/-- `orderingCostLeBool` is polynomial-time. -/
theorem computableInPolyTime_orderingCostLeBool :
    ComputableInPolyTime
      (fun q : VertexTreeSearchInstance × List ℕ => orderingCostLeBool q.1 q.2)
      (encPair encVertexTreeSearch (encList encNat)) encBool := by
  let encL := encList (encPair encNat encNat)
  let encQ := encPair encVertexTreeSearch (encList encNat)
  have h1 : ComputableInPolyTime
      (fun q : VertexTreeSearchInstance × List ℕ => q.1) encQ encVertexTreeSearch :=
    fst encVertexTreeSearch (encList encNat)
  have h11 : ComputableInPolyTime
      (fun q : VertexTreeSearchInstance × List ℕ => q.1.1)
      encQ (encPair (encPair encGraph encL) encL) :=
    (fst (encPair (encPair encGraph encL) encL) encNat).comp h1
  have h111 : ComputableInPolyTime
      (fun q : VertexTreeSearchInstance × List ℕ => q.1.1.1)
      encQ (encPair encGraph encL) :=
    (fst (encPair encGraph encL) encL).comp h11
  exact computableInPolyTime_orderingCostLeBool_comp
    ((fst encGraph encL).comp h111)
    ((snd encGraph encL).comp h111)
    ((snd (encPair encGraph encL) encL).comp h11)
    ((snd (encPair (encPair encGraph encL) encL) encNat).comp h1)
    (snd encVertexTreeSearch (encList encNat))

/-- Correspondence between `afterGraph` component membership and `afterReachable` on `G.induced`. -/
private theorem componentBool_afterGraph_iff {G : Cslib.Complexity.Graph} {p : List ℕ}
    (hmem : ∀ v, v ∈ p ↔ v ∈ G.vertices)
    (v u : {x // x ∈ G.vertices}) :
    let pSub : List {x // x ∈ G.vertices} :=
      p.attach.map fun x => ⟨x.1, (hmem x.1).mp x.2⟩
    Cslib.Complexity.Graph.RotationCertificate.componentBool (afterGraph G p v.1) v.1 u.1 = true ↔
      afterReachable G.induced pSub v u := by
  intro pSub
  have hIdxEq : ∀ x : {z // z ∈ G.vertices},
      @List.idxOf {z // z ∈ G.vertices} instBEqOfDecidableEq x pSub = p.idxOf x.1 := by
    intro x
    have hmap : pSub.map Subtype.val = p := by
      simp [pSub, List.map_map, Function.comp_def]
    have hrec : ∀ (l : List {z // z ∈ G.vertices}) (a : {z // z ∈ G.vertices}),
        @List.idxOf {z // z ∈ G.vertices} instBEqOfDecidableEq a l =
          (l.map Subtype.val).idxOf a.1 := by
      intro l a
      induction l with
      | nil => simp [List.idxOf]
      | cons b bs ih =>
        simp only [List.map_cons]
        by_cases hba : b = a
        · subst hba
          simp [List.idxOf_cons_self]
        · have hbaVal : b.1 ≠ a.1 := fun h => hba (Subtype.ext h)
          have h1 : @List.idxOf {z // z ∈ G.vertices} instBEqOfDecidableEq a (b :: bs) =
              @List.idxOf {z // z ∈ G.vertices} instBEqOfDecidableEq a bs + 1 := by
            simp [List.idxOf_cons_ne, hba]
          rw [h1, List.idxOf_cons_ne _ hbaVal, ih]
    rw [hrec pSub x, hmap]
  have hvMem : v.1 ∈ (afterGraph G p v.1).vertices := by
    simp only [afterGraph, List.mem_filter, decide_eq_true_eq]
    exact ⟨(hmem v.1).mpr v.2, le_rfl⟩
  rw [Cslib.Complexity.Graph.RotationCertificate.componentBool_eq_true_iff hvMem,
    afterReachable_iff]
  constructor
  · rintro ⟨_, huAfter, ⟨w⟩⟩
    simp only [afterGraph, List.mem_filter, decide_eq_true_eq] at huAfter
    have hvu : @List.idxOf _ instBEqOfDecidableEq v pSub ≤
        @List.idxOf _ instBEqOfDecidableEq u pSub := by
      rw [hIdxEq, hIdxEq]; exact huAfter.2
    refine ⟨hvu, ⟨?_⟩⟩
    let f : (afterGraph G p v.1).induced →g
        G.induced.induce {x | @List.idxOf _ instBEqOfDecidableEq v pSub ≤
          @List.idxOf _ instBEqOfDecidableEq x pSub} :=
      { toFun := fun x =>
          have hx : x.1 ∈ p.filter (fun z => decide (p.idxOf v.1 ≤ p.idxOf z)) := x.2
          have hxf := List.mem_filter.mp hx
          ⟨⟨x.1, (hmem x.1).mp hxf.1⟩, by
            change @List.idxOf _ instBEqOfDecidableEq v pSub ≤
              @List.idxOf _ instBEqOfDecidableEq ⟨x.1, _⟩ pSub
            rw [hIdxEq, hIdxEq]
            exact of_decide_eq_true hxf.2⟩
        map_rel' := fun h => h }
    exact w.map f
  · rintro ⟨hvu, ⟨w⟩⟩
    have hvuNat : p.idxOf v.1 ≤ p.idxOf u.1 := by
      have h1 := hIdxEq v
      have h2 := hIdxEq u
      omega
    have huAfter : u.1 ∈ (afterGraph G p v.1).vertices := by
      simp only [afterGraph, List.mem_filter, decide_eq_true_eq]
      exact ⟨(hmem u.1).mpr u.2, hvuNat⟩
    refine ⟨hvMem, huAfter, ⟨?_⟩⟩
    let f : G.induced.induce {x | @List.idxOf _ instBEqOfDecidableEq v pSub ≤
          @List.idxOf _ instBEqOfDecidableEq x pSub} →g
        (afterGraph G p v.1).induced :=
      { toFun := fun x =>
          ⟨x.1.1, by
            simp only [afterGraph, List.mem_filter, decide_eq_true_eq]
            refine ⟨(hmem x.1.1).mpr x.1.2, ?_⟩
            have hx : @List.idxOf _ instBEqOfDecidableEq v pSub ≤
                @List.idxOf _ instBEqOfDecidableEq x.1 pSub := x.2
            have h1 := hIdxEq v
            have h2 := hIdxEq x.1
            omega⟩
        map_rel' := fun h => h }
    exact w.map f

/-- When `p` enumerates `G.vertices` without repetitions, `orderingCostLeBool inst p = true`
iff the lifted subtype ordering has `orderingCost ≤ inst.2`. -/
private theorem orderingCostLeBool_eq_true_iff {inst : VertexTreeSearchInstance} {p : List ℕ}
    (hnd : p.Nodup) (hmem : ∀ v, v ∈ p ↔ v ∈ inst.1.1.1.vertices) :
    orderingCostLeBool inst p = true ↔
      orderingCost inst.1.1.1.induced (fun v => lookupNat inst.1.1.2 v.1)
        (fun v => lookupNat inst.1.2 v.1)
        (p.attach.map fun x => ⟨x.1, (hmem x.1).mp x.2⟩) ≤ inst.2 := by
  set G := inst.1.1.1
  set pSub : List {x // x ∈ G.vertices} :=
    p.attach.map fun x => ⟨x.1, (hmem x.1).mp x.2⟩
  simp only [orderingCostLeBool, decide_eq_true_eq]
  simp only [afterCompWeight, afterCompVerts]
  suffices hSumEq :
      (p.map fun v =>
        ((p.filter fun u =>
          Cslib.Complexity.Graph.RotationCertificate.componentBool (afterGraph G p v) v u).map
            fun u => lookupNat inst.1.2 u).sum * lookupNat inst.1.1.2 v).sum =
      orderingCost G.induced (fun v => lookupNat inst.1.1.2 v.1)
        (fun v => lookupNat inst.1.2 v.1) pSub by
    rw [hSumEq]
  rw [orderingCost_eq_sum, ← List.sum_toFinset _ hnd]
  refine Finset.sum_bij (fun x hx => ⟨x, (hmem x).mp (List.mem_toFinset.mp hx)⟩)
    (fun _ _ => Finset.mem_univ _)
    (fun _ _ _ _ h => congrArg Subtype.val h)
    (fun y _ => ⟨y.1, List.mem_toFinset.mpr ((hmem y.1).mpr y.2), rfl⟩)
    (fun x hx => ?_)
  congr 1
  set vSub : {z // z ∈ G.vertices} := ⟨x, (hmem x).mp (List.mem_toFinset.mp hx)⟩
  have hndF : (p.filter fun u =>
      Cslib.Complexity.Graph.RotationCertificate.componentBool (afterGraph G p x) x u).Nodup :=
    hnd.filter _
  rw [← List.sum_toFinset _ hndF]
  refine Finset.sum_bij
    (fun y hy => ⟨y, (hmem y).mp (List.mem_filter.mp (List.mem_toFinset.mp hy)).1⟩)
    (fun y hy => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hy' := List.mem_filter.mp (List.mem_toFinset.mp hy)
      exact (componentBool_afterGraph_iff hmem vSub ⟨y, (hmem y).mp hy'.1⟩).mp hy'.2)
    (fun _ _ _ _ h => congrArg Subtype.val h)
    (fun y hy => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
      refine ⟨y.1, List.mem_toFinset.mpr (List.mem_filter.mpr ⟨(hmem y.1).mpr y.2, ?_⟩), rfl⟩
      exact (componentBool_afterGraph_iff hmem vSub y).mpr hy)
    (fun _ _ => rfl)

/-- Helper: `VertexTreeSearch` coincides with the guarded ordering-existence predicate. -/
private theorem vertexTreeSearch_eq_guarded :
    VertexTreeSearch =
      {inst : VertexTreeSearchInstance | isTreeBool inst.1.1.1 = true ∧
        ∃ p : List ℕ, p.Nodup ∧ (∀ v, v ∈ p ↔ v ∈ inst.1.1.1.distinctVertices) ∧
          orderingCostLeBool inst p = true} := by
  ext inst
  simp only [VertexTreeSearch, Set.mem_ofPred_eq, isTreeBool_eq_true_iff]
  apply and_congr_right
  intro hTree
  rw [exists_decisionTree_cost_le_iff_ordering hTree.connected]
  constructor
  · rintro ⟨pSub, hndSub, hAllSub, hCost⟩
    let p : List ℕ := pSub.map Subtype.val
    have hnd : p.Nodup := hndSub.map fun _ _ h => Subtype.ext h
    have hmemG : ∀ v, v ∈ p ↔ v ∈ inst.1.1.1.vertices := fun v => by
      simp only [p, List.mem_map]
      exact ⟨fun ⟨x, _, hx⟩ => hx ▸ x.2, fun hv => ⟨⟨v, hv⟩, hAllSub ⟨v, hv⟩, rfl⟩⟩
    have hmemD : ∀ v, v ∈ p ↔ v ∈ inst.1.1.1.distinctVertices := fun v =>
      (hmemG v).trans inst.1.1.1.mem_distinctVertices.symm
    refine ⟨p, hnd, hmemD, ?_⟩
    rw [orderingCostLeBool_eq_true_iff hnd hmemG]
    have hpSubEq : p.attach.map (fun x => (⟨x.1, (hmemG x.1).mp x.2⟩ :
        {z // z ∈ inst.1.1.1.vertices})) = pSub := by
      apply List.ext_getElem (by simp [p])
      intro i hi₁ hi₂
      simp [p]
    rwa [hpSubEq]
  · rintro ⟨p, hnd, hmemD, hBool⟩
    have hmemG : ∀ v, v ∈ p ↔ v ∈ inst.1.1.1.vertices := fun v =>
      (hmemD v).trans inst.1.1.1.mem_distinctVertices
    let pSub : List {x // x ∈ inst.1.1.1.vertices} :=
      p.attach.map fun x => ⟨x.1, (hmemG x.1).mp x.2⟩
    refine ⟨pSub, ?_, ?_, (orderingCostLeBool_eq_true_iff hnd hmemG).mp hBool⟩
    · have hndAtt : p.attach.Nodup := List.nodup_attach.mpr hnd
      exact hndAtt.map fun _ _ h =>
        Subtype.ext (congrArg (Subtype.val : {z // z ∈ inst.1.1.1.vertices} → ℕ) h)
    · intro v
      simp only [pSub, List.mem_map, List.mem_attach, true_and]
      exact ⟨⟨v.1, (hmemG v.1).mpr v.2⟩, rfl⟩

/-- **NP membership (`main.tex:841-842`)**: Decision Tree Search on trees belongs to `NP`. -/
theorem vertexTreeSearch_mem_NP :
    VertexTreeSearch ∈ Cslib.Complexity.NP encVertexTreeSearch := by
  rw [vertexTreeSearch_eq_guarded]
  let V_ord := Cslib.Complexity.Graph.verifyOrdering
    (fun inst : VertexTreeSearchInstance => inst.1.1.1.distinctVertices) orderingCostLeBool
  have hLen : ∀ inst : VertexTreeSearchInstance,
      inst.1.1.1.distinctVertices.length ≤ (encVertexTreeSearch inst).length := fun inst => by
    have h1 := inst.1.1.1.length_distinctVertices_le
    enc_len [encVertexTreeSearch]
  have hVerOrd := Cslib.Complexity.Graph.isVerifier_verifyOrdering
    (enc := encVertexTreeSearch) (V := fun inst => inst.1.1.1.distinctVertices)
    (check := orderingCostLeBool) (P := fun inst p => orderingCostLeBool inst p = true)
    hLen (fun _ _ => Iff.rfl)
  have hVer := hVerOrd.guard (c := fun inst => isTreeBool inst.1.1.1)
  have hPolyOrd : ComputableInPolyTime V_ord (encPair encVertexTreeSearch encBits) encBool :=
    Cslib.Complexity.Graph.computableInPolyTime_verifyOrdering
      (by fun_prop) computableInPolyTime_orderingCostLeBool
  have hPolyGuard : ComputableInPolyTime
      (fun x : VertexTreeSearchInstance × List Bool => isTreeBool x.1.1.1.1 && V_ord x)
      (encPair encVertexTreeSearch encBits) encBool :=
    bool_and' (computableInPolyTime_isTreeBool.comp (by fun_prop)) hPolyOrd
  exact ⟨Polynomial.X ^ 2, fun x => isTreeBool x.1.1.1.1 && V_ord x, hPolyGuard, hVer⟩

/-- **NP membership with `Δ(T) ≤ 16` (`main.tex:837, 841-842`)**: Decision Tree Search restricted
to trees of maximum degree at most `16` belongs to `NP`. -/
theorem vertexTreeSearchDeg16_mem_NP :
    VertexTreeSearchDeg16 ∈ Cslib.Complexity.NP encVertexTreeSearch := by
  obtain ⟨p, V, hVPoly, hVVer⟩ := vertexTreeSearch_mem_NP
  have hSet : VertexTreeSearchDeg16 =
      {inst | maxDegLeBool 16 inst.1.1.1 = true ∧ inst ∈ VertexTreeSearch} := by
    ext inst
    simp only [VertexTreeSearchDeg16, Set.mem_ofPred_eq, maxDegLeBool_eq_true_iff, and_comm]
  rw [hSet]
  refine ⟨p, fun x => maxDegLeBool 16 x.1.1.1.1 && V x, ?_, hVVer.guard⟩
  exact bool_and' ((computableInPolyTime_maxDegLeBool 16).comp (by fun_prop)) hVPoly

/-- **NP membership with `diam(T) ≤ 8` (`main.tex:837, 841-842`)**: Decision Tree Search restricted
to trees of diameter at most `8` belongs to `NP`. -/
theorem vertexTreeSearchDiam8_mem_NP :
    VertexTreeSearchDiam8 ∈ Cslib.Complexity.NP encVertexTreeSearch := by
  obtain ⟨p, V, hVPoly, hVVer⟩ := vertexTreeSearch_mem_NP
  have hSet : VertexTreeSearchDiam8 =
      {inst | diamLeBool 8 inst.1.1.1 = true ∧ inst ∈ VertexTreeSearch} := by
    ext inst
    simp only [VertexTreeSearchDiam8, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hMem, hDiam⟩
      exact ⟨(diamLeBool_eq_true_iff 8 hMem.1.connected).mpr hDiam, hMem⟩
    · rintro ⟨hBool, hMem⟩
      exact ⟨hMem, (diamLeBool_eq_true_iff 8 hMem.1.connected).mp hBool⟩
  rw [hSet]
  refine ⟨p, fun x => diamLeBool 8 x.1.1.1.1 && V x, ?_, hVVer.guard⟩
  exact bool_and' ((computableInPolyTime_diamLeBool 8).comp (by fun_prop)) hVPoly

end NPMembership

end Papers.arxiv_2511_06564
