module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Dobler, Jakob Roithinger,
   "Layered Graph Drawing with Few Gaps and Few Crossings", arXiv:2502.20896,
   https://arxiv.org/abs/2502.20896. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Algorithms.Lean.TimeM
public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2502_20896.Defs
public import Papers.arxiv_2502_20896.Gaps
public import Papers.arxiv_2502_20896.DummyOrdering

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.Basic
import Mathlib.Tactic.Linarith

/-!
# Approximation Algorithms for OSCM-SG — Theorem 1 (`thm:oscmsg`)

Formalization of Section 3 (`main.tex:225-242`) of `arXiv:2502.20896`, including the
monotonicity of dummy-vs-real crossing counts along `π₂^dm`, the reduction algorithm `sideGapAlg`,
Theorem 1 (`thm:oscmsg`), and the exact-algorithm corollary (`α = 1`).

## Main definitions

- `leftRealCrossings`, `rightRealCrossings`: prefix/suffix real-degree crossing counts for a
  dummy node placed on the left or right of all real nodes.
- `realSubgraph`: the induced subgraph `G[V₁ ∪ V₂^r]` reindexed onto `Fin n_r`.
- `sideGapAlg`: the reduction algorithm `ℬ` of Theorem 1 (`main.tex:230-237`), instrumented in
  `Cslib.Algorithms.Lean.TimeM`.

## Main results

- `leftRealCrossings_mono`, `rightRealCrossings_anti`, `dummy_left_prefer_downward_closed`:
  monotonicity along `π₂^dm` justifying the prefix/suffix split (`main.tex:233-235`).
- `sideGapAlg_hasSimpleApproxRatio`, `sideGapAlg_hasApproxRatio`: approximation-ratio
  preservation for both simple bipartite graphs and multigraphs (`main.tex:226-240`).
- `sideGapAlg_time_le`, `thm_oscmsg`: **Theorem 1** (`thm:oscmsg`, `main.tex:226-228`).
- `exact_oscmsg_of_exact_oscm`: exact OSCM (`α = 1`) yields exact OSCM-SG (`main.tex:242`).
-/

public section

namespace Papers.arxiv_2502_20896

open Cslib.Algorithms.Lean

/-! ### Prefix/Suffix Real-Degree Crossing Counts and Monotonicity -/

section MonotonicityBasic

variable {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂] [DecidableEq V₁]

/-- Real degree of `x ∈ V₁`: total edge multiplicity between `x` and real vertices `V₂^r`. -/
def realDegreeV₁ (G : TwoLayerGraph V₁ V₂) (isDummy : V₂ → Bool) (x : V₁) : ℕ :=
  ∑ v ∈ Finset.univ.filter (fun v : V₂ ↦ isDummy v = false), G.edgeMult x v

/-- Prefix sum of real degrees strictly before `u` in `π₁`: equals `cr(G, {d}, V₂^r)` for any
degree-1 dummy node `d` adjacent to `u` (`main.tex:233-237`). -/
def leftRealCrossings (G : TwoLayerGraph V₁ V₂) (isDummy : V₂ → Bool)
    (π₁ : PermList V₁) (u : V₁) : ℕ :=
  ∑ y : V₁, if π₁.Before y u then realDegreeV₁ G isDummy y else 0

/-- Suffix sum of real degrees strictly after `u` in `π₁`: equals `cr(G, V₂^r, {d})` for any
degree-1 dummy node `d` adjacent to `u` (`main.tex:233-237`). -/
def rightRealCrossings (G : TwoLayerGraph V₁ V₂) (isDummy : V₂ → Bool)
    (π₁ : PermList V₁) (u : V₁) : ℕ :=
  ∑ y : V₁, if π₁.Before u y then realDegreeV₁ G isDummy y else 0

/-- For a degree-1 dummy node `d` with neighbor `u`, placing `d` before all real nodes incurs
`leftRealCrossings G isDummy π₁ u` crossings with `V₂^r`. -/
theorem setCrossings_dummy_real_eq_leftRealCrossings (G : TwoLayerGraph V₁ V₂)
    (isDummy : V₂ → Bool) (π₁ : PermList V₁) {d : V₂} (hd : G.degreeV₂ d = 1) :
    setCrossings G π₁ {d} (Finset.univ.filter (fun v : V₂ ↦ isDummy v = false)) =
      leftRealCrossings G isDummy π₁ (G.uniqueNeighbor hd) := by
  rw [setCrossings_eq_sum, Finset.sum_singleton]
  simp_rw [vertexPairCrossings_of_unitDegree_left G π₁ hd]
  rw [Finset.sum_comm]
  unfold leftRealCrossings realDegreeV₁
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  by_cases h : π₁.Before y (G.uniqueNeighbor hd) <;> simp [h]

/-- For a degree-1 dummy node `d` with neighbor `u`, placing `d` after all real nodes incurs
`rightRealCrossings G isDummy π₁ u` crossings with `V₂^r`. -/
theorem setCrossings_real_dummy_eq_rightRealCrossings (G : TwoLayerGraph V₁ V₂)
    (isDummy : V₂ → Bool) (π₁ : PermList V₁) {d : V₂} (hd : G.degreeV₂ d = 1) :
    setCrossings G π₁ (Finset.univ.filter (fun v : V₂ ↦ isDummy v = false)) {d} =
      rightRealCrossings G isDummy π₁ (G.uniqueNeighbor hd) := by
  rw [setCrossings_eq_sum]
  simp_rw [Finset.sum_singleton, vertexPairCrossings_of_unitDegree_right G π₁ _ hd]
  rw [Finset.sum_comm]
  unfold rightRealCrossings realDegreeV₁
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  by_cases h : π₁.Before (G.uniqueNeighbor hd) y <;> simp [h]

/-- `leftRealCrossings` is non-decreasing along `π₁`. -/
theorem leftRealCrossings_mono (G : TwoLayerGraph V₁ V₂) (isDummy : V₂ → Bool)
    (π₁ : PermList V₁) {u₁ u₂ : V₁} (hle : π₁.pos u₁ ≤ π₁.pos u₂) :
    leftRealCrossings G isDummy π₁ u₁ ≤ leftRealCrossings G isDummy π₁ u₂ := by
  unfold leftRealCrossings
  refine Finset.sum_le_sum fun y _ ↦ ?_
  by_cases h1 : π₁.Before y u₁
  · have h2 : π₁.Before y u₂ := by
      rw [PermList.before_iff_pos_lt] at h1 ⊢
      omega
    simp [h1, h2]
  · simp [h1]

/-- `rightRealCrossings` is non-increasing along `π₁`. -/
theorem rightRealCrossings_anti (G : TwoLayerGraph V₁ V₂) (isDummy : V₂ → Bool)
    (π₁ : PermList V₁) {u₁ u₂ : V₁} (hle : π₁.pos u₁ ≤ π₁.pos u₂) :
    rightRealCrossings G isDummy π₁ u₂ ≤ rightRealCrossings G isDummy π₁ u₁ := by
  unfold rightRealCrossings
  refine Finset.sum_le_sum fun y _ ↦ ?_
  by_cases h2 : π₁.Before u₂ y
  · have h1 : π₁.Before u₁ y := by
      rw [PermList.before_iff_pos_lt] at h2 ⊢
      omega
    simp [h1, h2]
  · simp [h2]

end MonotonicityBasic

section Monotonicity

variable {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂] [DecidableEq V₁] [DecidableEq V₂]

/-- Monotonicity of left-side preference along `π₂^dm` (`main.tex:234`): if `d` prefers the left
side gap and `d'` precedes `d` in `π₂^dm`, then `d'` also prefers the left side gap. -/
theorem dummy_left_prefer_downward_closed (G : TwoLayerGraph V₁ V₂) (isDummy : V₂ → Bool)
    (hunit : G.HasUnitDummyDegree isDummy) (π₁ : PermList V₁)
    {π_dm : PermList {v : V₂ // isDummy v = true}}
    (hsort : IsDummySorted G isDummy hunit π₁ π_dm)
    {d' d : {v : V₂ // isDummy v = true}} (hbef : π_dm.Before d' d)
    (hpref :
      setCrossings G π₁ {d.1} (Finset.univ.filter (fun v : V₂ ↦ isDummy v = false)) <
      setCrossings G π₁ (Finset.univ.filter (fun v : V₂ ↦ isDummy v = false)) {d.1}) :
    setCrossings G π₁ {d'.1} (Finset.univ.filter (fun v : V₂ ↦ isDummy v = false)) <
      setCrossings G π₁ (Finset.univ.filter (fun v : V₂ ↦ isDummy v = false)) {d'.1} := by
  have hd : G.degreeV₂ d.1 = 1 := (G.hasUnitDummyDegree_iff isDummy).mp hunit d.1 d.2
  have hd' : G.degreeV₂ d'.1 = 1 := (G.hasUnitDummyDegree_iff isDummy).mp hunit d'.1 d'.2
  rw [setCrossings_dummy_real_eq_leftRealCrossings G isDummy π₁ hd,
    setCrossings_real_dummy_eq_rightRealCrossings G isDummy π₁ hd] at hpref
  rw [setCrossings_dummy_real_eq_leftRealCrossings G isDummy π₁ hd',
    setCrossings_real_dummy_eq_rightRealCrossings G isDummy π₁ hd']
  have hle := (isDummySorted_iff G isDummy hunit π₁ π_dm).mp hsort d' d hbef
  have h1 := leftRealCrossings_mono G isDummy π₁ hle
  have h2 := rightRealCrossings_anti G isDummy π₁ hle
  omega

/-- Crossing count of any side-gap permutation splits cleanly into real-real crossings,
dummy-dummy crossings, and per-dummy left/right crossings against `V₂^r`. -/
theorem crossings_of_sideGap_split (G : TwoLayerGraph V₁ V₂) (isDummy : V₂ → Bool)
    (π₁ : PermList V₁) (π₂ : PermList V₂)
    {D_L R D_R : List V₂} (hsplit : π₂.toList = D_L ++ R ++ D_R)
    (hDL : ∀ v ∈ D_L, isDummy v = true) (hR : ∀ v ∈ R, isDummy v = false)
    (hDR : ∀ v ∈ D_R, isDummy v = true) :
    crossings G π₁ π₂ =
      crossings (G.restrictV₂ (Subtype.val : {v : V₂ // isDummy v = false} → V₂))
        π₁ (π₂.induced (fun v ↦ isDummy v = false)) +
      crossings (G.restrictV₂ (Subtype.val : {v : V₂ // isDummy v = true} → V₂))
        π₁ (π₂.induced (fun v ↦ isDummy v = true)) +
      (∑ u ∈ Finset.univ.filter (fun v : V₂ ↦ isDummy v = true),
        if u ∈ D_L then
          setCrossings G π₁ {u} (Finset.univ.filter (fun v : V₂ ↦ isDummy v = false))
        else
          setCrossings G π₁ (Finset.univ.filter (fun v : V₂ ↦ isDummy v = false)) {u}) := by
  rw [crossings_partition G isDummy π₁ π₂]
  congr 1
  refine Finset.sum_congr rfl fun u hu ↦ ?_
  have hu_dum : isDummy u = true := (Finset.mem_filter.mp hu).2
  have hmem_R : ∀ v, v ∈ Finset.univ.filter (fun x : V₂ ↦ isDummy x = false) → v ∈ R := by
    intro v hv
    have hv_real : isDummy v = false := (Finset.mem_filter.mp hv).2
    have hmem : v ∈ D_L ++ R ++ D_R := by rw [← hsplit]; exact π₂.complete v
    simp only [List.mem_append] at hmem
    rcases hmem with (h1 | h2) | h3
    · have := hDL v h1; rw [hv_real] at this; exact Bool.noConfusion this
    · exact h2
    · have := hDR v h3; rw [hv_real] at this; exact Bool.noConfusion this
  have hnodup_split : (D_L ++ R ++ D_R).Nodup := by rw [← hsplit]; exact π₂.nodup
  have hdisj_LR : ∀ x ∈ D_L, x ∉ R := fun x hx hxr ↦ by
    have h1 := hDL x hx
    have h2 := hR x hxr
    rw [h1] at h2
    exact Bool.noConfusion h2
  by_cases huL : u ∈ D_L
  · simp only [huL, ↓reduceIte, setCrossings_eq_sum, Finset.sum_singleton]
    refine Finset.sum_congr rfl fun v hv ↦ ?_
    have hvR : v ∈ R := hmem_R v hv
    have huv : π₂.Before u v := by
      rw [PermList.before_iff_pos_lt]
      have hpos_u : π₂.pos u < D_L.length := by
        rw [PermList.pos_eq_idxOf, hsplit, List.append_assoc, List.idxOf_append_of_mem huL]
        exact List.idxOf_lt_length_of_mem huL
      have hpos_v : D_L.length ≤ π₂.pos v := by
        have hv_notL : v ∉ D_L := fun h ↦ hdisj_LR v h hvR
        rw [PermList.pos_eq_idxOf, hsplit, List.append_assoc, List.idxOf_append_of_notMem hv_notL]
        omega
      omega
    simp [huv]
  · simp only [huL, ↓reduceIte, setCrossings_eq_sum]
    simp_rw [Finset.sum_singleton]
    have huR : u ∈ D_R := by
      have hmem : u ∈ D_L ++ R ++ D_R := by rw [← hsplit]; exact π₂.complete u
      simp only [List.mem_append] at hmem
      rcases hmem with (h1 | h2) | h3
      · exact absurd h1 huL
      · have := hR u h2; rw [hu_dum] at this; exact Bool.noConfusion this
      · exact h3
    refine Finset.sum_congr rfl fun v hv ↦ ?_
    have hvR : v ∈ R := hmem_R v hv
    have hvu : π₂.Before v u := by
      rw [PermList.before_iff_pos_lt]
      have hpos_v : π₂.pos v < (D_L ++ R).length := by
        have hv_in : v ∈ D_L ++ R := List.mem_append_right _ hvR
        rw [PermList.pos_eq_idxOf, hsplit, List.idxOf_append_of_mem hv_in]
        exact List.idxOf_lt_length_of_mem hv_in
      have hpos_u : (D_L ++ R).length ≤ π₂.pos u := by
        have hu_notLR : u ∉ D_L ++ R := by
          rw [List.mem_append]
          rintro (h1 | h2)
          · exact huL h1
          · have := hR u h2; rw [hu_dum] at this; exact Bool.noConfusion this
        rw [PermList.pos_eq_idxOf, hsplit, List.idxOf_append_of_notMem hu_notLR]
        omega
      omega
    have hnuv : ¬π₂.Before u v := π₂.before_asymm hvu
    simp [hnuv]

end Monotonicity

/-! ### Indexed Real Subgraph and Side-Gap Algorithm `ℬ` (Theorem 1) -/

/-- Canonical enumeration of real vertices `{v : Fin n₂ // isDummy v = false}` as a list in
increasing index order. -/
def realVertexList (n₂ : ℕ) (isDummy : Fin n₂ → Bool) : List (Fin n₂) :=
  (List.finRange n₂).filter (fun v ↦ !isDummy v)

/-- Number of real vertices `|V₂^r|`. -/
def realCount (n₂ : ℕ) (isDummy : Fin n₂ → Bool) : ℕ :=
  (realVertexList n₂ isDummy).length

/-- Formula for `realCount` via filtering `List.finRange n₂`. -/
theorem realCount_eq (n₂ : ℕ) (isDummy : Fin n₂ → Bool) :
    realCount n₂ isDummy = ((List.finRange n₂).filter (fun v ↦ !isDummy v)).length := by
  rfl

/-- Number of dummy vertices `|V₂^dm|`. -/
def dummyCount (n₂ : ℕ) (isDummy : Fin n₂ → Bool) : ℕ :=
  ((List.finRange n₂).filter isDummy).length

/-- Formula for `dummyCount` via filtering `List.finRange n₂`. -/
theorem dummyCount_eq (n₂ : ℕ) (isDummy : Fin n₂ → Bool) :
    dummyCount n₂ isDummy = ((List.finRange n₂).filter isDummy).length := by
  rfl

/-- Equivalence between `{v : Fin n₂ // isDummy v = false}` and `Fin (realCount n₂ isDummy)`. -/
def realEquiv (n₂ : ℕ) (isDummy : Fin n₂ → Bool) :
    {v : Fin n₂ // isDummy v = false} ≃ Fin (realCount n₂ isDummy) where
  toFun v :=
    ⟨(realVertexList n₂ isDummy).idxOf v.1,
      List.idxOf_lt_length_of_mem (List.mem_filter.mpr ⟨List.mem_finRange v.1, by simp [v.2]⟩)⟩
  invFun i :=
    ⟨(realVertexList n₂ isDummy)[i.1]'i.2, by
      have hmem : (realVertexList n₂ isDummy)[i.1]'i.2 ∈ realVertexList n₂ isDummy :=
        List.getElem_mem i.2
      have hfilt := (List.mem_filter.mp hmem).2
      simpa using hfilt⟩
  left_inv v := by
    apply Subtype.ext
    exact List.getElem_idxOf _
  right_inv i := by
    ext
    have hnodup : (realVertexList n₂ isDummy).Nodup :=
      (List.nodup_finRange n₂).filter _
    exact List.Nodup.idxOf_getElem hnodup i.1 i.2

/-- Induced subgraph `G[V₁ ∪ V₂^r]` indexed on `Fin (realCount n₂ isDummy)`. -/
def realSubgraph {n₁ n₂ : ℕ} (G : TwoLayerGraph (Fin n₁) (Fin n₂)) (isDummy : Fin n₂ → Bool) :
    TwoLayerGraph (Fin n₁) (Fin (realCount n₂ isDummy)) :=
  G.restrictV₂ (fun i ↦ ((realEquiv n₂ isDummy).symm i).1)

/-- Edge multiplicity in `realSubgraph`. -/
@[simp]
theorem realSubgraph_edgeMult {n₁ n₂ : ℕ} (G : TwoLayerGraph (Fin n₁) (Fin n₂))
    (isDummy : Fin n₂ → Bool) (u : Fin n₁) (i : Fin (realCount n₂ isDummy)) :
    (realSubgraph G isDummy).edgeMult u i = G.edgeMult u ((realEquiv n₂ isDummy).symm i).1 := by
  simp [realSubgraph]

/-- `realCount n₂ isDummy ≤ n₂`. -/
theorem realCount_le (n₂ : ℕ) (isDummy : Fin n₂ → Bool) :
    realCount n₂ isDummy ≤ n₂ := by
  unfold realCount realVertexList
  exact (List.length_filter_le _ _).trans (by simp)

/-- `dummyCount n₂ isDummy ≤ n₂`. -/
theorem dummyCount_le (n₂ : ℕ) (isDummy : Fin n₂ → Bool) :
    dummyCount n₂ isDummy ≤ n₂ := by
  unfold dummyCount
  exact (List.length_filter_le _ _).trans (by simp)

/-- `realSubgraph` preserves simplicity. -/
theorem realSubgraph_isSimple {n₁ n₂ : ℕ} {G : TwoLayerGraph (Fin n₁) (Fin n₂)}
    (hG : G.IsSimple) (isDummy : Fin n₂ → Bool) :
    (realSubgraph G isDummy).IsSimple :=
  G.isSimple_restrictV₂ hG _

/-- `realSubgraph` has at most `G.numEdges` edges. -/
theorem numEdges_realSubgraph_le {n₁ n₂ : ℕ} (G : TwoLayerGraph (Fin n₁) (Fin n₂))
    (isDummy : Fin n₂ → Bool) :
    (realSubgraph G isDummy).numEdges ≤ G.numEdges := by
  rw [TwoLayerGraph.numEdges_eq_sum, TwoLayerGraph.numEdges_eq_sum]
  refine Finset.sum_le_sum fun u _ ↦ ?_
  calc
    (∑ i : Fin (realCount n₂ isDummy), (realSubgraph G isDummy).edgeMult u i)
      = ∑ v : {v : Fin n₂ // isDummy v = false}, G.edgeMult u v.1 := by
        refine Fintype.sum_equiv (realEquiv n₂ isDummy).symm _ _ fun i ↦ ?_
        simp [realSubgraph]
    _ = ∑ v ∈ Finset.univ.filter (fun v : Fin n₂ ↦ isDummy v = false), G.edgeMult u v := by
        symm
        exact Finset.sum_subtype (p := fun v : Fin n₂ ↦ isDummy v = false)
          (Finset.univ.filter (fun v : Fin n₂ ↦ isDummy v = false)) (fun _ ↦ by simp)
          (fun v ↦ G.edgeMult u v)
    _ ≤ ∑ v : Fin n₂, G.edgeMult u v :=
        Finset.sum_le_univ_sum_of_nonneg (fun _ ↦ Nat.zero_le _)

/-- Crossing count on `realSubgraph` equals the crossing count on `{v // isDummy v = false}`. -/
theorem crossings_realSubgraph_eq {n₁ n₂ : ℕ} (G : TwoLayerGraph (Fin n₁) (Fin n₂))
    (isDummy : Fin n₂ → Bool) (π₁ : PermList (Fin n₁))
    (π_r : PermList (Fin (realCount n₂ isDummy))) :
    crossings (realSubgraph G isDummy) π₁ π_r =
      crossings (G.restrictV₂ (Subtype.val : {v : Fin n₂ // isDummy v = false} → Fin n₂))
        π₁ (π_r.mapEquiv (realEquiv n₂ isDummy).symm) := by
  rw [crossings_eq_sum, crossings_eq_sum]
  refine Fintype.sum_equiv (realEquiv n₂ isDummy).symm _ _ fun u ↦ ?_
  refine Fintype.sum_equiv (realEquiv n₂ isDummy).symm _ _ fun v ↦ ?_
  simp only [PermList.mapEquiv_before_iff, realSubgraph, vertexPairCrossings_restrictV₂]

/-- The first neighbor position of `v` in `π₁` (used as sorting key for dummy nodes; equals
`π₁.pos (G.uniqueNeighbor hv)` whenever `G.degreeV₂ v = 1`). -/
private def firstNeighborPos {n₁ n₂ : ℕ} (G : TwoLayerGraph (Fin n₁) (Fin n₂))
    (π₁ : PermList (Fin n₁)) (v : Fin n₂) : ℕ :=
  match π₁.toList.find? (fun u ↦ decide (0 < G.edgeMult u v)) with
  | some u => π₁.pos u
  | none => n₁

private theorem firstNeighborPos_eq_of_unitDegree {n₁ n₂ : ℕ}
    (G : TwoLayerGraph (Fin n₁) (Fin n₂)) (π₁ : PermList (Fin n₁))
    {v : Fin n₂} (hv : G.degreeV₂ v = 1) :
    firstNeighborPos G π₁ v = π₁.pos (G.uniqueNeighbor hv) := by
  unfold firstNeighborPos
  have hfind : π₁.toList.find? (fun u ↦ decide (0 < G.edgeMult u v)) =
      some (G.uniqueNeighbor hv) := by
    rw [List.find?_eq_some_iff_append]
    have hmem := π₁.complete (G.uniqueNeighbor hv)
    rcases List.append_of_mem hmem with ⟨xs, ys, hxy⟩
    refine ⟨?_, xs, ys, hxy, ?_⟩
    · simp [G.edgeMult_uniqueNeighbor hv]
    · intro x hx
      have hne : x ≠ G.uniqueNeighbor hv := by
        intro heq
        subst x
        have hnd := π₁.nodup
        rw [hxy, List.nodup_append] at hnd
        exact hnd.2.2 (G.uniqueNeighbor hv) hx (G.uniqueNeighbor hv) List.mem_cons_self rfl
      simp [G.edgeMult_eq_zero_of_ne_uniqueNeighbor hv hne]
  rw [hfind]

/-- Canonical computable sorted dummy permutation on `Fin n₂` sorting by `firstNeighborPos`
(breaking ties by `Fin` index). -/
noncomputable def canonicalDummyPerm {n₁ n₂ : ℕ} (G : TwoLayerGraph (Fin n₁) (Fin n₂))
    (isDummy : Fin n₂ → Bool) (π₁ : PermList (Fin n₁)) :
    PermList {v : Fin n₂ // isDummy v = true} := by
  let key : {v : Fin n₂ // isDummy v = true} → ℕ := fun v ↦ firstNeighborPos G π₁ v.1
  let r : {v : Fin n₂ // isDummy v = true} → {v : Fin n₂ // isDummy v = true} → Prop :=
    fun a b ↦ key a < key b ∨ (key a = key b ∧ a.1.1 < b.1.1)
  refine PermList.ofStrictTotalOrder r ?_ ?_ ?_
  · intro x hx
    rcases hx with h | ⟨_, h⟩ <;> exact Nat.lt_irrefl _ h
  · intro x y z hxy hyz
    rcases hxy with h1 | ⟨he1, h1⟩ <;> rcases hyz with h2 | ⟨he2, h2⟩
    · exact Or.inl (Nat.lt_trans h1 h2)
    · exact Or.inl (he2 ▸ h1)
    · exact Or.inl (he1.symm ▸ h2)
    · exact Or.inr ⟨he1.trans he2, Nat.lt_trans h1 h2⟩
  · intro x y hne
    have hne' : x.1.1 ≠ y.1.1 := fun h ↦ hne (Subtype.ext (Fin.ext h))
    by_cases h1 : key x < key y
    · exact Or.inl (Or.inl h1)
    · by_cases h2 : key y < key x
      · exact Or.inr (Or.inl h2)
      · have heq : key x = key y := by omega
        rcases lt_or_gt_of_ne hne' with h | h
        · exact Or.inl (Or.inr ⟨heq, h⟩)
        · exact Or.inr (Or.inr ⟨heq.symm, h⟩)

/-- `canonicalDummyPerm` is `IsDummySorted` whenever dummy nodes have degree 1. -/
theorem canonicalDummyPerm_isDummySorted {n₁ n₂ : ℕ} (G : TwoLayerGraph (Fin n₁) (Fin n₂))
    (isDummy : Fin n₂ → Bool) (hunit : G.HasUnitDummyDegree isDummy) (π₁ : PermList (Fin n₁)) :
    IsDummySorted G isDummy hunit π₁ (canonicalDummyPerm G isDummy π₁) := by
  rw [isDummySorted_iff]
  intro a b hab
  unfold canonicalDummyPerm at hab
  rw [PermList.ofStrictTotalOrder_before_iff] at hab
  dsimp only at hab
  have ha : G.degreeV₂ a.1 = 1 := (G.hasUnitDummyDegree_iff isDummy).mp hunit a.1 a.2
  have hb : G.degreeV₂ b.1 = 1 := (G.hasUnitDummyDegree_iff isDummy).mp hunit b.1 b.2
  rw [firstNeighborPos_eq_of_unitDegree G π₁ ha,
    firstNeighborPos_eq_of_unitDegree G π₁ hb] at hab
  rcases hab with h | ⟨h, _⟩ <;> omega

/-- Assemble a `PermList (Fin n₂)` from a real ordering `π_r` and a left/right split of dummy
nodes (`main.tex:236`). -/
noncomputable def buildSideGapPerm {n₁ n₂ : ℕ} (G : TwoLayerGraph (Fin n₁) (Fin n₂))
    (isDummy : Fin n₂ → Bool) (π₁ : PermList (Fin n₁))
    (π_r : PermList (Fin (realCount n₂ isDummy))) : PermList (Fin n₂) := by
  let π_dm := canonicalDummyPerm G isDummy π₁
  let realFinset := Finset.univ.filter (fun v : Fin n₂ ↦ isDummy v = false)
  let prefLeft : Fin n₂ → Bool :=
    fun u ↦ decide (setCrossings G π₁ {u} realFinset < setCrossings G π₁ realFinset {u})
  let D_L : List (Fin n₂) := (π_dm.toList.map Subtype.val).filter prefLeft
  let R : List (Fin n₂) := π_r.toList.map (fun i ↦ ((realEquiv n₂ isDummy).symm i).1)
  let D_R : List (Fin n₂) := (π_dm.toList.map Subtype.val).filter (fun u ↦ !prefLeft u)
  have hD_nodup : (π_dm.toList.map Subtype.val).Nodup := π_dm.nodup.map Subtype.val_injective
  have hR_nodup : R.Nodup :=
    π_r.nodup.map (Subtype.val_injective.comp (realEquiv n₂ isDummy).symm.injective)
  have hDL_dum : ∀ v ∈ D_L, isDummy v = true := by
    intro v hv
    have hv' := (List.mem_filter.mp hv).1
    rcases List.mem_map.mp hv' with ⟨x, _, rfl⟩
    exact x.2
  have hDR_dum : ∀ v ∈ D_R, isDummy v = true := by
    intro v hv
    have hv' := (List.mem_filter.mp hv).1
    rcases List.mem_map.mp hv' with ⟨x, _, rfl⟩
    exact x.2
  have hR_real : ∀ v ∈ R, isDummy v = false := by
    intro v hv
    rcases List.mem_map.mp hv with ⟨i, _, rfl⟩
    exact ((realEquiv n₂ isDummy).symm i).2
  have hnodup : (D_L ++ R ++ D_R).Nodup := by
    rw [List.nodup_append, List.nodup_append]
    refine ⟨⟨hD_nodup.filter _, hR_nodup, ?_⟩, hD_nodup.filter _, ?_⟩
    · intro a ha b hb heq
      subst heq
      have h1 := hDL_dum a ha
      have h2 := hR_real a hb
      rw [h1] at h2
      exact Bool.noConfusion h2
    · intro a ha b hb heq
      subst heq
      rw [List.mem_append] at ha
      rcases ha with haL | haR
      · have h1 := (List.mem_filter.mp haL).2
        have h2 := (List.mem_filter.mp hb).2
        rw [h1] at h2
        simp at h2
      · have h1 := hR_real a haR
        have h2 := hDR_dum a hb
        rw [h1] at h2
        exact Bool.noConfusion h2
  have hcomp : ∀ v : Fin n₂, v ∈ D_L ++ R ++ D_R := by
    intro v
    simp only [List.mem_append]
    cases hd : isDummy v
    · left; right
      refine List.mem_map.mpr ⟨realEquiv n₂ isDummy ⟨v, hd⟩, π_r.complete _, ?_⟩
      simp
    · have hv_mem : v ∈ π_dm.toList.map Subtype.val :=
        List.mem_map.mpr ⟨⟨v, hd⟩, π_dm.complete ⟨v, hd⟩, rfl⟩
      cases hp : prefLeft v
      · right
        exact List.mem_filter.mpr ⟨hv_mem, by simp [hp]⟩
      · left; left
        exact List.mem_filter.mpr ⟨hv_mem, hp⟩
  exact ⟨D_L ++ R ++ D_R, hnodup, hcomp⟩

/-- Algorithm `ℬ` of Theorem 1 (`main.tex:230-237`): runs `A` on `G[V₁ ∪ V₂^r]`, precomputes
prefix/suffix real-degree sums along `π₁`, sorts dummy nodes, splits them into left and right
side gaps, and assembles `D_L ⋆ π_r ⋆ D_R`, charging `n₁ + n₂ + G.numEdges` extra steps in
`TimeM ℕ`. -/
noncomputable def sideGapAlg (A : OSCMAlgorithm) : OSCMSideGapAlgorithm where
  run n₁ n₂ G isDummy π₁ := do
    let π_r ← A.run n₁ (realCount n₂ isDummy) (realSubgraph G isDummy) π₁
    TimeM.tick (n₁ + n₂ + G.numEdges)
    pure (buildSideGapPerm G isDummy π₁ π_r)

/-- Exact runtime formula for `sideGapAlg A` in `TimeM ℕ`. -/
theorem sideGapAlg_time_eq (A : OSCMAlgorithm) (n₁ n₂ : ℕ)
    (G : TwoLayerGraph (Fin n₁) (Fin n₂)) (isDummy : Fin n₂ → Bool) (π₁ : PermList (Fin n₁)) :
    ((sideGapAlg A).run n₁ n₂ G isDummy π₁).time =
      (A.run n₁ (realCount n₂ isDummy) (realSubgraph G isDummy) π₁).time +
        (n₁ + n₂ + G.numEdges) := by
  simp [sideGapAlg]

/-- Output of `buildSideGapPerm` is always a side-gap permutation. -/
theorem buildSideGapPerm_isSideGap {n₁ n₂ : ℕ} (G : TwoLayerGraph (Fin n₁) (Fin n₂))
    (isDummy : Fin n₂ → Bool) (π₁ : PermList (Fin n₁))
    (π_r : PermList (Fin (realCount n₂ isDummy))) :
    IsSideGapPerm isDummy (buildSideGapPerm G isDummy π₁ π_r) := by
  rw [isSideGapPerm_iff_exists_split]
  let π_dm := canonicalDummyPerm G isDummy π₁
  let realFinset := Finset.univ.filter (fun v : Fin n₂ ↦ isDummy v = false)
  let prefLeft : Fin n₂ → Bool :=
    fun u ↦ decide (setCrossings G π₁ {u} realFinset < setCrossings G π₁ realFinset {u})
  refine ⟨(π_dm.toList.map Subtype.val).filter prefLeft,
    π_r.toList.map (fun i ↦ ((realEquiv n₂ isDummy).symm i).1),
    (π_dm.toList.map Subtype.val).filter (fun u ↦ !prefLeft u), rfl, ?_, ?_, ?_⟩
  · intro v hv
    rcases List.mem_map.mp (List.mem_filter.mp hv).1 with ⟨x, _, rfl⟩
    exact x.2
  · intro v hv
    rcases List.mem_map.mp hv with ⟨i, _, rfl⟩
    exact ((realEquiv n₂ isDummy).symm i).2
  · intro v hv
    rcases List.mem_map.mp (List.mem_filter.mp hv).1 with ⟨x, _, rfl⟩
    exact x.2

/-- Exact crossing count of `buildSideGapPerm`: real-real crossings of `π_r` plus optimal
dummy-real crossings (zero dummy-dummy crossings). -/
theorem crossings_buildSideGapPerm {n₁ n₂ : ℕ} (G : TwoLayerGraph (Fin n₁) (Fin n₂))
    (isDummy : Fin n₂ → Bool) (hunit : G.HasUnitDummyDegree isDummy) (π₁ : PermList (Fin n₁))
    (π_r : PermList (Fin (realCount n₂ isDummy))) :
    crossings G π₁ (buildSideGapPerm G isDummy π₁ π_r) =
      crossings (realSubgraph G isDummy) π₁ π_r +
      ∑ u ∈ Finset.univ.filter (fun v : Fin n₂ ↦ isDummy v = true),
        min (setCrossings G π₁ {u} (Finset.univ.filter (fun v : Fin n₂ ↦ isDummy v = false)))
            (setCrossings G π₁ (Finset.univ.filter (fun v : Fin n₂ ↦ isDummy v = false)) {u}) := by
  let π := buildSideGapPerm G isDummy π₁ π_r
  let π_dm := canonicalDummyPerm G isDummy π₁
  let realFinset := Finset.univ.filter (fun v : Fin n₂ ↦ isDummy v = false)
  let prefLeft : Fin n₂ → Bool :=
    fun u ↦ decide (setCrossings G π₁ {u} realFinset < setCrossings G π₁ realFinset {u})
  let D_L := (π_dm.toList.map Subtype.val).filter prefLeft
  let R := π_r.toList.map (fun i ↦ ((realEquiv n₂ isDummy).symm i).1)
  let D_R := (π_dm.toList.map Subtype.val).filter (fun u ↦ !prefLeft u)
  have hDL : ∀ v ∈ D_L, isDummy v = true := fun v hv ↦ by
    rcases List.mem_map.mp (List.mem_filter.mp hv).1 with ⟨x, _, rfl⟩; exact x.2
  have hR : ∀ v ∈ R, isDummy v = false := fun v hv ↦ by
    rcases List.mem_map.mp hv with ⟨i, _, rfl⟩; exact ((realEquiv n₂ isDummy).symm i).2
  have hDR : ∀ v ∈ D_R, isDummy v = true := fun v hv ↦ by
    rcases List.mem_map.mp (List.mem_filter.mp hv).1 with ⟨x, _, rfl⟩; exact x.2
  have hsplit : π.toList = D_L ++ R ++ D_R := rfl
  -- Step 1: `π` induces `π_r` on real nodes
  have hreal_ind : π.induced (fun v ↦ isDummy v = false) =
      π_r.mapEquiv (realEquiv n₂ isDummy).symm := by
    apply PermList.ext
    apply List.map_injective_iff.mpr Subtype.val_injective
    rw [PermList.induced_toList_map_val, hsplit, List.filter_append, List.filter_append]
    have hfL : D_L.filter (fun v ↦ decide (isDummy v = false)) = [] :=
      List.filter_eq_nil_iff.mpr fun v hv ↦ by simp [hDL v hv]
    have hfDR : D_R.filter (fun v ↦ decide (isDummy v = false)) = [] :=
      List.filter_eq_nil_iff.mpr fun v hv ↦ by simp [hDR v hv]
    have hfR : R.filter (fun v ↦ decide (isDummy v = false)) = R :=
      List.filter_eq_self.mpr fun v hv ↦ by simp [hR v hv]
    rw [hfL, hfR, hfDR, List.nil_append, List.append_nil, PermList.mapEquiv_toList]
    simp [R]
  -- Step 2: `D_L ++ D_R = π_dm.toList.map Subtype.val`, so `π` induces `π_dm` on dummy nodes
  have hD_concat : D_L ++ D_R = π_dm.toList.map Subtype.val := by
    have hsort := canonicalDummyPerm_isDummySorted G isDummy hunit π₁
    -- Since `prefLeft` is downward closed along `π_dm`, filtering `prefLeft` then `!prefLeft`
    -- splits the list into a prefix and suffix whose concatenation equals the original list.
    have hdown : ∀ (i j : ℕ) (hi : i < (π_dm.toList.map Subtype.val).length)
        (hj : j < (π_dm.toList.map Subtype.val).length),
        i < j → prefLeft ((π_dm.toList.map Subtype.val)[j]'hj) = true →
        prefLeft ((π_dm.toList.map Subtype.val)[i]'hi) = true := by
      intro i j hi hj hij hpref_j
      have hi' : i < π_dm.toList.length := by simpa using hi
      have hj' : j < π_dm.toList.length := by simpa using hj
      have hbef : π_dm.Before (π_dm.toList[i]'hi') (π_dm.toList[j]'hj') := by
        rw [PermList.before_iff_pos_lt, π_dm.pos_getElem hi', π_dm.pos_getElem hj']
        exact hij
      simp only [List.getElem_map] at hpref_j ⊢
      simp only [prefLeft, decide_eq_true_eq] at hpref_j ⊢
      exact dummy_left_prefer_downward_closed G isDummy hunit π₁ hsort hbef hpref_j
    -- General lemma: for any list `l` and `p : α → Bool` downward-closed on `l`,
    -- `l.filter p ++ l.filter (!p ·) = l`.
    suffices ∀ (l : List (Fin n₂)),
        (∀ i j (hi : i < l.length) (hj : j < l.length),
          i < j → prefLeft (l[j]'hj) = true → prefLeft (l[i]'hi) = true) →
        l.filter prefLeft ++ l.filter (fun u ↦ !prefLeft u) = l by
      exact this _ hdown
    intro l
    induction l with
    | nil => intro _; rfl
    | cons a tl ih =>
      intro hmon
      cases ha : prefLeft a
      · have hall_false : ∀ x ∈ tl, prefLeft x = false := by
          intro x hx
          rcases List.getElem_of_mem hx with ⟨k, hk, rfl⟩
          by_contra hne
          have htrue : prefLeft (tl[k]'hk) = true := Bool.eq_true_of_not_eq_false hne
          have h0 := hmon 0 (k + 1) (by simp) (by simp [hk]) (Nat.succ_pos k)
            (by simpa using htrue)
          simp [ha] at h0
        have hf1 : tl.filter prefLeft = [] :=
          List.filter_eq_nil_iff.mpr fun x hx ↦ by simp [hall_false x hx]
        have hf2 : tl.filter (fun u ↦ !prefLeft u) = tl :=
          List.filter_eq_self.mpr fun x hx ↦ by simp [hall_false x hx]
        simp [ha, hf1, hf2]
      · have hmon_tl : ∀ i j (hi : i < tl.length) (hj : j < tl.length),
            i < j → prefLeft (tl[j]'hj) = true → prefLeft (tl[i]'hi) = true := by
          intro i j hi hj hij hj_true
          exact hmon (i + 1) (j + 1) (by simp [hi]) (by simp [hj]) (by omega)
            (by simpa using hj_true)
        simp [ha, ih hmon_tl]
  have hdum_ind : π.induced (fun v ↦ isDummy v = true) = π_dm := by
    apply PermList.ext
    apply List.map_injective_iff.mpr Subtype.val_injective
    rw [PermList.induced_toList_map_val, hsplit, List.filter_append, List.filter_append]
    have hfL : D_L.filter (fun v ↦ decide (isDummy v = true)) = D_L :=
      List.filter_eq_self.mpr fun v hv ↦ by simp [hDL v hv]
    have hfR : R.filter (fun v ↦ decide (isDummy v = true)) = [] :=
      List.filter_eq_nil_iff.mpr fun v hv ↦ by simp [hR v hv]
    have hfDR : D_R.filter (fun v ↦ decide (isDummy v = true)) = D_R :=
      List.filter_eq_self.mpr fun v hv ↦ by simp [hDR v hv]
    rw [hfL, hfR, hfDR, List.append_nil, hD_concat]
  -- Step 3: combine with `crossings_of_sideGap_split`
  rw [crossings_of_sideGap_split G isDummy π₁ π hsplit hDL hR hDR, hreal_ind, hdum_ind,
    ← crossings_realSubgraph_eq G isDummy π₁ π_r,
    crossings_dummy_eq_zero_of_isDummySorted G isDummy hunit π₁
      (canonicalDummyPerm_isDummySorted G isDummy hunit π₁),
    add_zero]
  congr 1
  refine Finset.sum_congr rfl fun u hu ↦ ?_
  have hu_dum : isDummy u = true := (Finset.mem_filter.mp hu).2
  have hu_in_dm : u ∈ π_dm.toList.map Subtype.val :=
    List.mem_map.mpr ⟨⟨u, hu_dum⟩, π_dm.complete ⟨u, hu_dum⟩, rfl⟩
  have hmem_DL : u ∈ D_L ↔
      setCrossings G π₁ {u} realFinset < setCrossings G π₁ realFinset {u} := by
    simp only [D_L, prefLeft, List.mem_filter, decide_eq_true_eq, hu_in_dm, true_and]
  by_cases hlt : setCrossings G π₁ {u} realFinset < setCrossings G π₁ realFinset {u}
  · simp only [hmem_DL.mpr hlt, ↓reduceIte]
    exact (Nat.min_eq_left (Nat.le_of_lt hlt)).symm
  · simp only [mt hmem_DL.mp hlt, ↓reduceIte]
    exact (Nat.min_eq_right (Nat.le_of_not_lt hlt)).symm

/-- Core approximation-ratio lemma for `sideGapAlg`: works for both simple-graph and multigraph
assumptions on `A`. -/
private theorem sideGapAlg_approx_core (A : OSCMAlgorithm) {α : ℝ} (hα : 1 ≤ α)
    {n₁ n₂ : ℕ} (G : TwoLayerGraph (Fin n₁) (Fin n₂)) (isDummy : Fin n₂ → Bool)
    (hunit : G.HasUnitDummyDegree isDummy) (π₁ : PermList (Fin n₁))
    (hA_inst : ∀ π_r' : PermList (Fin (realCount n₂ isDummy)),
      (crossings (realSubgraph G isDummy) π₁
        (A.run n₁ (realCount n₂ isDummy) (realSubgraph G isDummy) π₁).ret : ℝ) ≤
        α * (crossings (realSubgraph G isDummy) π₁ π_r' : ℝ)) :
    IsSideGapPerm isDummy ((sideGapAlg A).run n₁ n₂ G isDummy π₁).ret ∧
    ∀ π₂ : PermList (Fin n₂), IsSideGapPerm isDummy π₂ →
      (crossings G π₁ ((sideGapAlg A).run n₁ n₂ G isDummy π₁).ret : ℝ) ≤
        α * (crossings G π₁ π₂ : ℝ) := by
  have hret : ((sideGapAlg A).run n₁ n₂ G isDummy π₁).ret =
      buildSideGapPerm G isDummy π₁
        (A.run n₁ (realCount n₂ isDummy) (realSubgraph G isDummy) π₁).ret := by
    simp [sideGapAlg]
  rw [hret]
  refine ⟨buildSideGapPerm_isSideGap G isDummy π₁ _, ?_⟩
  intro π₂ hsg
  rw [crossings_buildSideGapPerm G isDummy hunit π₁]
  rcases (isSideGapPerm_iff_exists_split isDummy π₂).mp hsg with
    ⟨D_L, R, D_R, hsplit, hDL, hR, hDR⟩
  rw [crossings_of_sideGap_split G isDummy π₁ π₂ hsplit hDL hR hDR]
  let π_r_star : PermList (Fin (realCount n₂ isDummy)) :=
    (π₂.induced (fun v ↦ isDummy v = false)).mapEquiv (realEquiv n₂ isDummy)
  have hreal_eq :
      crossings (realSubgraph G isDummy) π₁ π_r_star =
      crossings (G.restrictV₂ (Subtype.val : {v : Fin n₂ // isDummy v = false} → Fin n₂))
        π₁ (π₂.induced (fun v ↦ isDummy v = false)) := by
    rw [crossings_realSubgraph_eq]
    have hcomp : π_r_star.mapEquiv (realEquiv n₂ isDummy).symm =
        π₂.induced (fun v ↦ isDummy v = false) := by
      apply PermList.ext_before
      intro u v
      have h1 := π_r_star.mapEquiv_before_iff (realEquiv n₂ isDummy).symm
        (realEquiv n₂ isDummy u) (realEquiv n₂ isDummy v)
      simp only [Equiv.symm_apply_apply] at h1
      rw [h1]
      exact (π₂.induced (fun x ↦ isDummy x = false)).mapEquiv_before_iff
        (realEquiv n₂ isDummy) u v
    rw [hcomp]
  have hrr_le :
      (crossings (realSubgraph G isDummy) π₁
        (A.run n₁ (realCount n₂ isDummy) (realSubgraph G isDummy) π₁).ret : ℝ) ≤
      α * (crossings (G.restrictV₂ (Subtype.val : {v : Fin n₂ // isDummy v = false} → Fin n₂))
        π₁ (π₂.induced (fun v ↦ isDummy v = false)) : ℝ) := by
    rw [← hreal_eq]
    exact hA_inst π_r_star
  have hdr_le :
      (∑ u ∈ Finset.univ.filter (fun v : Fin n₂ ↦ isDummy v = true),
        min (setCrossings G π₁ {u} (Finset.univ.filter (fun v : Fin n₂ ↦ isDummy v = false)))
            (setCrossings G π₁ (Finset.univ.filter (fun v : Fin n₂ ↦ isDummy v = false)) {u})) ≤
      ∑ u ∈ Finset.univ.filter (fun v : Fin n₂ ↦ isDummy v = true),
        if u ∈ D_L then
          setCrossings G π₁ {u} (Finset.univ.filter (fun v : Fin n₂ ↦ isDummy v = false))
        else
          setCrossings G π₁ (Finset.univ.filter (fun v : Fin n₂ ↦ isDummy v = false)) {u} := by
    refine Finset.sum_le_sum fun u _ ↦ ?_
    split_ifs
    · exact Nat.min_le_left _ _
    · exact Nat.min_le_right _ _
  have hdr_real :
      ((∑ u ∈ Finset.univ.filter (fun v : Fin n₂ ↦ isDummy v = true),
        min (setCrossings G π₁ {u} (Finset.univ.filter (fun v : Fin n₂ ↦ isDummy v = false)))
            (setCrossings G π₁ (Finset.univ.filter (fun v : Fin n₂ ↦ isDummy v = false)) {u})
        : ℕ) : ℝ) ≤
      α * ((∑ u ∈ Finset.univ.filter (fun v : Fin n₂ ↦ isDummy v = true),
        if u ∈ D_L then
          setCrossings G π₁ {u} (Finset.univ.filter (fun v : Fin n₂ ↦ isDummy v = false))
        else
          setCrossings G π₁ (Finset.univ.filter (fun v : Fin n₂ ↦ isDummy v = false)) {u}
        : ℕ) : ℝ) := by
    have hcast :
        ((∑ u ∈ Finset.univ.filter (fun v : Fin n₂ ↦ isDummy v = true),
          min (setCrossings G π₁ {u} (Finset.univ.filter (fun v : Fin n₂ ↦ isDummy v = false)))
              (setCrossings G π₁ (Finset.univ.filter (fun v : Fin n₂ ↦ isDummy v = false)) {u})
          : ℕ) : ℝ) ≤
        ((∑ u ∈ Finset.univ.filter (fun v : Fin n₂ ↦ isDummy v = true),
          if u ∈ D_L then
            setCrossings G π₁ {u} (Finset.univ.filter (fun v : Fin n₂ ↦ isDummy v = false))
          else
            setCrossings G π₁ (Finset.univ.filter (fun v : Fin n₂ ↦ isDummy v = false)) {u}
          : ℕ) : ℝ) := Nat.cast_le.mpr hdr_le
    nlinarith [Nat.cast_nonneg (α := ℝ)
      (∑ u ∈ Finset.univ.filter (fun v : Fin n₂ ↦ isDummy v = true),
        if u ∈ D_L then
          setCrossings G π₁ {u} (Finset.univ.filter (fun v : Fin n₂ ↦ isDummy v = false))
        else
          setCrossings G π₁ (Finset.univ.filter (fun v : Fin n₂ ↦ isDummy v = false)) {u})]
  have hdd_nonneg :
      (0 : ℝ) ≤
        α * (crossings
          (G.restrictV₂ (Subtype.val : {v : Fin n₂ // isDummy v = true} → Fin n₂))
          π₁ (π₂.induced (fun v ↦ isDummy v = true)) : ℝ) :=
    mul_nonneg (by linarith) (Nat.cast_nonneg _)
  push_cast at hdr_real ⊢
  linarith

/-- `sideGapAlg A` preserves approximation ratio `α` on all simple bipartite graphs. -/
theorem sideGapAlg_hasSimpleApproxRatio (A : OSCMAlgorithm) {α : ℝ}
    (hA : A.HasSimpleApproxRatio α) :
    (sideGapAlg A).HasSimpleApproxRatio α := by
  rw [OSCMSideGapAlgorithm.hasSimpleApproxRatio_iff]
  intro n₁ n₂ G isDummy hsimple hunit π₁
  exact sideGapAlg_approx_core A (A.one_le_of_hasSimpleApproxRatio hA) G isDummy hunit π₁
    (fun π_r' ↦ (A.hasSimpleApproxRatio_iff α).mp hA n₁ (realCount n₂ isDummy)
      (realSubgraph G isDummy) (realSubgraph_isSimple hsimple isDummy) π₁ π_r')

/-- `sideGapAlg A` preserves approximation ratio `α` on all two-layer (multi)graphs. -/
theorem sideGapAlg_hasApproxRatio (A : OSCMAlgorithm) {α : ℝ}
    (hA : A.HasApproxRatio α) :
    (sideGapAlg A).HasApproxRatio α := by
  rw [OSCMSideGapAlgorithm.hasApproxRatio_iff]
  intro n₁ n₂ G isDummy hunit π₁
  exact sideGapAlg_approx_core A (A.one_le_of_hasApproxRatio hA) G isDummy hunit π₁
    (fun π_r' ↦ (A.hasApproxRatio_iff α).mp hA n₁ (realCount n₂ isDummy)
      (realSubgraph G isDummy) π₁ π_r')

/-- **Theorem 1** (`thm:oscmsg`, `main.tex:226-228`): given an `α`-approximation algorithm `A` for
OSCM running in time `O(f(n, m))` (where `f` is monotone in `(n, m)` and `n ≤ f(n, m)`), there
exists an `α`-approximation algorithm `B` for OSCM-SG running in time `O(f(n, m) + m)`. -/
theorem thm_oscmsg (A : OSCMAlgorithm) {α : ℝ} {f : ℕ → ℕ → ℕ}
    (hA_approx : A.HasSimpleApproxRatio α)
    (hA_time : A.HasRuntime f)
    (hf_mono : ∀ n₁ n₂ m₁ m₂, n₁ ≤ n₂ → m₁ ≤ m₂ → f n₁ m₁ ≤ f n₂ m₂)
    (hf_lin : ∀ n m, n ≤ f n m) :
    ∃ B : OSCMSideGapAlgorithm,
      B.HasSimpleApproxRatio α ∧
      ∃ C : ℕ, ∀ (n₁ n₂ : ℕ) (G : TwoLayerGraph (Fin n₁) (Fin n₂)) (isDummy : Fin n₂ → Bool)
        (π₁ : PermList (Fin n₁)),
        (B.run n₁ n₂ G isDummy π₁).time ≤ C * (f (n₁ + n₂) G.numEdges + G.numEdges) + C := by
  refine ⟨sideGapAlg A, sideGapAlg_hasSimpleApproxRatio A hA_approx, ?_⟩
  rcases (A.hasRuntime_iff f).mp hA_time with ⟨C, hC⟩
  refine ⟨C + 1, fun n₁ n₂ G isDummy π₁ ↦ ?_⟩
  rw [sideGapAlg_time_eq]
  have hsub := hC n₁ (realCount n₂ isDummy) (realSubgraph G isDummy) π₁
  have hf_le : f (n₁ + realCount n₂ isDummy) (realSubgraph G isDummy).numEdges ≤
      f (n₁ + n₂) G.numEdges :=
    hf_mono _ _ _ _ (Nat.add_le_add_left (realCount_le n₂ isDummy) n₁)
      (numEdges_realSubgraph_le G isDummy)
  have hlin := hf_lin (n₁ + n₂) G.numEdges
  have hmul : C * f (n₁ + realCount n₂ isDummy) (realSubgraph G isDummy).numEdges ≤
      C * f (n₁ + n₂) G.numEdges := Nat.mul_le_mul_left C hf_le
  have hlin_add : n₁ + n₂ + G.numEdges ≤ f (n₁ + n₂) G.numEdges + G.numEdges := by omega
  calc
    (A.run n₁ (realCount n₂ isDummy) (realSubgraph G isDummy) π₁).time +
        (n₁ + n₂ + G.numEdges)
      ≤ C * f (n₁ + realCount n₂ isDummy) (realSubgraph G isDummy).numEdges + C +
          (f (n₁ + n₂) G.numEdges + G.numEdges) := by omega
    _ ≤ C * f (n₁ + n₂) G.numEdges + C + (f (n₁ + n₂) G.numEdges + G.numEdges) := by omega
    _ ≤ (C + 1) * (f (n₁ + n₂) G.numEdges + G.numEdges) + (C + 1) := by
        nlinarith

/-- Exact-algorithm specialization of Theorem 1 (`main.tex:242`): plugging in an exact OSCM
algorithm (`α = 1`) yields an exact OSCM-SG algorithm achieving `optOSCMSideGap`. -/
theorem exact_oscmsg_of_exact_oscm (A : OSCMAlgorithm) (hA : A.HasSimpleApproxRatio 1)
    {n₁ n₂ : ℕ} (G : TwoLayerGraph (Fin n₁) (Fin n₂)) (isDummy : Fin n₂ → Bool)
    (hsimple : G.IsSimple) (hunit : G.HasUnitDummyDegree isDummy) (π₁ : PermList (Fin n₁)) :
    IsSideGapPerm isDummy ((sideGapAlg A).run n₁ n₂ G isDummy π₁).ret ∧
    crossings G π₁ ((sideGapAlg A).run n₁ n₂ G isDummy π₁).ret =
      optOSCMSideGap G isDummy π₁ := by
  have ⟨hsg, hbound⟩ :=
    ((sideGapAlg A).hasSimpleApproxRatio_iff 1).mp (sideGapAlg_hasSimpleApproxRatio A hA)
      n₁ n₂ G isDummy hsimple hunit π₁
  refine ⟨hsg, le_antisymm ?_ (optOSCMSideGap_le G isDummy π₁ hsg)⟩
  obtain ⟨π₂_opt, hsg_opt, hopt⟩ := exists_optOSCMSideGap G isDummy π₁
  have hle := hbound π₂_opt hsg_opt
  rw [one_mul, hopt] at hle
  exact_mod_cast hle

end Papers.arxiv_2502_20896
