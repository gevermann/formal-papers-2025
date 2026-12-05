module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Moritz Stargalla, Friedrich Wagner,
   "Optimized Qubit Routing for Commuting Gates via Integer Programming", arXiv:2507.12199 (v1),
   https://arxiv.org/abs/2507.12199. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2507_12199.ConnectionPolytope
public import Papers.arxiv_2507_12199.ImplicationGammaTwo
public import Papers.arxiv_2507_12199.RoutingModels
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Aggregated Connection Models (`ZEQ`, `ZIEQ`) and $Z$-Polytope Bridges

This module formalizes the aggregated-product linearizations `ZEQ` and `ZIEQ` of the Token Meeting
Problem (TMP) and their polyhedral bridges from Sections 4.3–4.4 and Appendix B.2.1 of
`arXiv:2507.12199v1` under standard Lean axioms.

Given a finite hardware graph `H : SimpleGraph V` and algorithm graph `A : SimpleGraph Q` over a
time horizon `T : ℕ` (`1 ≤ T`, representing `T - 1` swap steps), we establish:
- the aggregated equality model `IsFeasibleZEQ` (using lifted neighborhood-dominance $1$-block
  inequalities for both edges and non-edges) and the aggregated inequality model `IsFeasibleZIEQ`
  (retaining only the non-edge inequalities),
- unique-node extraction `IsFeasibleFlowBackbone.existsUnique_node`, exact bilinear relations
  `IsFeasibleZIEQ.z_le_bilinear` and `IsFeasibleZEQ.z_eq_bilinear`, sharp backbone lifts
  `isFeasibleZEQ_of_backbone_of_eq_bilinear` and `isFeasibleZIEQ_of_backbone_of_le_bilinear`,
  projection equivalences with `IsFeasibleNetworkFlow`, soundness/completeness with `Solution H A`,
  and optimal value exactness `minSwapsAt H A (T - 1)`,
- real-valued connection slices `connectionSliceZ` and `connectionSliceZBip`, the map identity
  `bipartiteImplicationMap_directedEdges_eq_graphImplicationMap`, membership of `ZEQ` slices in
  `oneBlockCoverPolytope (symmetricExpandedGraphBlocks H)`, `bipartiteImplicationPolytope`, and
  `subPolytopeZEq H`, membership of `ZIEQ` slices in `subPolytopeZLe H`, and an explicit
  non-vacuity witness on `SimpleGraph.pathGraph 3`.

## Main declarations

- `Papers.arxiv_2507_12199.IsFeasibleZEQ`, `IsFeasibleZIEQ`, `IsFeasibleZEQ.toZIEQ`,
  `IsFeasibleFlowBackbone.existsUnique_node`, `IsFeasibleZIEQ.z_le_bilinear`,
  `IsFeasibleZEQ.z_eq_bilinear`, `IsFeasibleZIEQ.toNetworkFlow`,
  `isFeasibleZEQ_of_backbone_of_eq_bilinear`, `isFeasibleZIEQ_of_backbone_of_le_bilinear`.
- `Papers.arxiv_2507_12199.exists_isFeasibleZEQ_iff_isFeasibleNetworkFlow`,
  `exists_isFeasibleZIEQ_iff_isFeasibleNetworkFlow`,
  `exists_isFeasibleZEQ_iff_exists_isFeasibleZIEQ`, `Solution.exists_isFeasibleZEQ`,
  `Solution.exists_isFeasibleZIEQ`, `IsFeasibleZEQ.exists_solution`,
  `IsFeasibleZIEQ.exists_solution`, `iInf_isFeasibleZEQ_eq_minSwapsAt`,
  `iInf_isFeasibleZIEQ_eq_minSwapsAt`.
- `Papers.arxiv_2507_12199.connectionSliceZ`, `connectionSliceZBip`,
  `bipartiteImplicationMap_directedEdges_eq_graphImplicationMap`,
  `connectionSliceZBip_mem_oneBlockCoverPolytope_symmetric`,
  `connectionSliceZBip_mem_bipartiteImplicationPolytope_of_ZEQ`,
  `connectionSliceZ_mem_subPolytopeZEq_of_ZEQ`, `connectionSliceZ_mem_subPolytopeZLe_of_ZIEQ`,
  `exists_isFeasibleZEQ_pathGraph_three`.

## Source correspondence

- Models `ZEQ` (`model:BPZ=`, `content.tex` lines 738–751) and `ZIEQ` (`model:BPZ<`, `content.tex`
  lines 762–767): `IsFeasibleZEQ`, `IsFeasibleZIEQ`, `IsFeasibleZEQ.toZIEQ`,
  `IsFeasibleZIEQ.toNetworkFlow`, `exists_isFeasibleZEQ_iff_isFeasibleNetworkFlow`,
  `exists_isFeasibleZIEQ_iff_isFeasibleNetworkFlow`, `iInf_isFeasibleZEQ_eq_minSwapsAt`,
  `iInf_isFeasibleZIEQ_eq_minSwapsAt`.
- `sec:few_constraints` and `convexhull_Zlinearization` (`content.tex` lines 787–817 and
  1559–1597): `connectionSliceZ`, `connectionSliceZBip`,
  `bipartiteImplicationMap_directedEdges_eq_graphImplicationMap`,
  `connectionSliceZBip_mem_oneBlockCoverPolytope_symmetric`,
  `connectionSliceZBip_mem_bipartiteImplicationPolytope_of_ZEQ`,
  `connectionSliceZ_mem_subPolytopeZEq_of_ZEQ`, `connectionSliceZ_mem_subPolytopeZLe_of_ZIEQ`.

## Formalization Notes

None. All declarations in this module are verified under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2507_12199

open Function SimpleGraph
open scoped Matrix

/-! ### Aggregated Connection Models `ZEQ` and `ZIEQ` -/

section ZModels

variable {V Q : Type*} [Fintype V] [DecidableEq V] [Fintype Q]

/-- Feasibility predicate for the aggregated equality connection model `ZEQ` of the Token Meeting
Problem over horizon `T`, combining the routing flow backbone with lifted neighborhood-dominance
$1$-block inequalities for edges and non-edges. -/
def IsFeasibleZEQ (H : SimpleGraph V) [DecidableRel H.Adj] (A : SimpleGraph Q) (T : ℕ)
    (w : Fin T → Q → V → ℤ) (x : Fin (T - 1) → Q → V → V → ℤ)
    (z : Fin T → Q → Q → ℤ) : Prop :=
  IsFeasibleFlowBackbone H T w x ∧
  (∀ p q : Q, A.Adj p q → 1 ≤ ∑ t : Fin T, z t p q) ∧
  (∀ (t : Fin T) (p q : Q), A.Adj p q → ∀ i : V,
    (∑ j ∈ Finset.univ.filter (fun j ↦ H.neighborFinset i ⊆ H.neighborFinset j), w t p j) +
      (∑ j ∈ H.neighborFinset i, w t q j) ≤ 1 + z t p q) ∧
  (∀ (t : Fin T) (p q : Q), A.Adj p q → ∀ i : V,
    (∑ j ∈ Finset.univ.filter (fun j ↦ H.neighborFinset i ⊆ H.neighborFinset j), w t q j) +
      (∑ j ∈ H.neighborFinset i, w t p j) ≤ 1 + z t p q) ∧
  (∀ (t : Fin T) (p q : Q), A.Adj p q → ∀ i : V,
    (∑ j ∈ Finset.univ.filter (fun j ↦ Finset.univ \ H.neighborFinset i ⊆
        Finset.univ \ H.neighborFinset j), w t p j) -
      (∑ j ∈ H.neighborFinset i, w t q j) ≤ 1 - z t p q) ∧
  (∀ (t : Fin T) (p q : Q), A.Adj p q → ∀ i : V,
    (∑ j ∈ Finset.univ.filter (fun j ↦ Finset.univ \ H.neighborFinset i ⊆
        Finset.univ \ H.neighborFinset j), w t q j) -
      (∑ j ∈ H.neighborFinset i, w t p j) ≤ 1 - z t p q) ∧
  (∀ (t : Fin T) (p q : Q), A.Adj p q → z t p q = 0 ∨ z t p q = 1)

theorem isFeasibleZEQ_def (H : SimpleGraph V) [DecidableRel H.Adj] (A : SimpleGraph Q) (T : ℕ)
    (w : Fin T → Q → V → ℤ) (x : Fin (T - 1) → Q → V → V → ℤ) (z : Fin T → Q → Q → ℤ) :
    IsFeasibleZEQ H A T w x z =
      (IsFeasibleFlowBackbone H T w x ∧
       (∀ p q : Q, A.Adj p q → 1 ≤ ∑ t : Fin T, z t p q) ∧
       (∀ (t : Fin T) (p q : Q), A.Adj p q → ∀ i : V,
         (∑ j ∈ Finset.univ.filter (fun j ↦ H.neighborFinset i ⊆ H.neighborFinset j), w t p j) +
           (∑ j ∈ H.neighborFinset i, w t q j) ≤ 1 + z t p q) ∧
       (∀ (t : Fin T) (p q : Q), A.Adj p q → ∀ i : V,
         (∑ j ∈ Finset.univ.filter (fun j ↦ H.neighborFinset i ⊆ H.neighborFinset j), w t q j) +
           (∑ j ∈ H.neighborFinset i, w t p j) ≤ 1 + z t p q) ∧
       (∀ (t : Fin T) (p q : Q), A.Adj p q → ∀ i : V,
         (∑ j ∈ Finset.univ.filter (fun j ↦ Finset.univ \ H.neighborFinset i ⊆
             Finset.univ \ H.neighborFinset j), w t p j) -
           (∑ j ∈ H.neighborFinset i, w t q j) ≤ 1 - z t p q) ∧
       (∀ (t : Fin T) (p q : Q), A.Adj p q → ∀ i : V,
         (∑ j ∈ Finset.univ.filter (fun j ↦ Finset.univ \ H.neighborFinset i ⊆
             Finset.univ \ H.neighborFinset j), w t q j) -
           (∑ j ∈ H.neighborFinset i, w t p j) ≤ 1 - z t p q) ∧
       (∀ (t : Fin T) (p q : Q), A.Adj p q → z t p q = 0 ∨ z t p q = 1)) := by rfl

@[simp, grind =]
theorem isFeasibleZEQ_iff {H : SimpleGraph V} [DecidableRel H.Adj] {A : SimpleGraph Q} {T : ℕ}
    {w : Fin T → Q → V → ℤ} {x : Fin (T - 1) → Q → V → V → ℤ} {z : Fin T → Q → Q → ℤ} :
    IsFeasibleZEQ H A T w x z ↔
      IsFeasibleFlowBackbone H T w x ∧
      (∀ p q : Q, A.Adj p q → 1 ≤ ∑ t : Fin T, z t p q) ∧
      (∀ (t : Fin T) (p q : Q), A.Adj p q → ∀ i : V,
        (∑ j ∈ Finset.univ.filter (fun j ↦ H.neighborFinset i ⊆ H.neighborFinset j), w t p j) +
          (∑ j ∈ H.neighborFinset i, w t q j) ≤ 1 + z t p q) ∧
      (∀ (t : Fin T) (p q : Q), A.Adj p q → ∀ i : V,
        (∑ j ∈ Finset.univ.filter (fun j ↦ H.neighborFinset i ⊆ H.neighborFinset j), w t q j) +
          (∑ j ∈ H.neighborFinset i, w t p j) ≤ 1 + z t p q) ∧
      (∀ (t : Fin T) (p q : Q), A.Adj p q → ∀ i : V,
        (∑ j ∈ Finset.univ.filter (fun j ↦ Finset.univ \ H.neighborFinset i ⊆
            Finset.univ \ H.neighborFinset j), w t p j) -
          (∑ j ∈ H.neighborFinset i, w t q j) ≤ 1 - z t p q) ∧
      (∀ (t : Fin T) (p q : Q), A.Adj p q → ∀ i : V,
        (∑ j ∈ Finset.univ.filter (fun j ↦ Finset.univ \ H.neighborFinset i ⊆
            Finset.univ \ H.neighborFinset j), w t q j) -
          (∑ j ∈ H.neighborFinset i, w t p j) ≤ 1 - z t p q) ∧
      (∀ (t : Fin T) (p q : Q), A.Adj p q → z t p q = 0 ∨ z t p q = 1) := by rfl

/-- Feasibility predicate for the aggregated inequality connection model `ZIEQ` of the Token
Meeting Problem over horizon `T`, retaining the non-edge lifted $1$-block inequalities and
omitting the edge-side inequalities. -/
def IsFeasibleZIEQ (H : SimpleGraph V) [DecidableRel H.Adj] (A : SimpleGraph Q) (T : ℕ)
    (w : Fin T → Q → V → ℤ) (x : Fin (T - 1) → Q → V → V → ℤ)
    (z : Fin T → Q → Q → ℤ) : Prop :=
  IsFeasibleFlowBackbone H T w x ∧
  (∀ p q : Q, A.Adj p q → 1 ≤ ∑ t : Fin T, z t p q) ∧
  (∀ (t : Fin T) (p q : Q), A.Adj p q → ∀ i : V,
    (∑ j ∈ Finset.univ.filter (fun j ↦ Finset.univ \ H.neighborFinset i ⊆
        Finset.univ \ H.neighborFinset j), w t p j) -
      (∑ j ∈ H.neighborFinset i, w t q j) ≤ 1 - z t p q) ∧
  (∀ (t : Fin T) (p q : Q), A.Adj p q → ∀ i : V,
    (∑ j ∈ Finset.univ.filter (fun j ↦ Finset.univ \ H.neighborFinset i ⊆
        Finset.univ \ H.neighborFinset j), w t q j) -
      (∑ j ∈ H.neighborFinset i, w t p j) ≤ 1 - z t p q) ∧
  (∀ (t : Fin T) (p q : Q), A.Adj p q → z t p q = 0 ∨ z t p q = 1)

theorem isFeasibleZIEQ_def (H : SimpleGraph V) [DecidableRel H.Adj] (A : SimpleGraph Q) (T : ℕ)
    (w : Fin T → Q → V → ℤ) (x : Fin (T - 1) → Q → V → V → ℤ) (z : Fin T → Q → Q → ℤ) :
    IsFeasibleZIEQ H A T w x z =
      (IsFeasibleFlowBackbone H T w x ∧
       (∀ p q : Q, A.Adj p q → 1 ≤ ∑ t : Fin T, z t p q) ∧
       (∀ (t : Fin T) (p q : Q), A.Adj p q → ∀ i : V,
         (∑ j ∈ Finset.univ.filter (fun j ↦ Finset.univ \ H.neighborFinset i ⊆
             Finset.univ \ H.neighborFinset j), w t p j) -
           (∑ j ∈ H.neighborFinset i, w t q j) ≤ 1 - z t p q) ∧
       (∀ (t : Fin T) (p q : Q), A.Adj p q → ∀ i : V,
         (∑ j ∈ Finset.univ.filter (fun j ↦ Finset.univ \ H.neighborFinset i ⊆
             Finset.univ \ H.neighborFinset j), w t q j) -
           (∑ j ∈ H.neighborFinset i, w t p j) ≤ 1 - z t p q) ∧
       (∀ (t : Fin T) (p q : Q), A.Adj p q → z t p q = 0 ∨ z t p q = 1)) := by rfl

@[simp, grind =]
theorem isFeasibleZIEQ_iff {H : SimpleGraph V} [DecidableRel H.Adj] {A : SimpleGraph Q} {T : ℕ}
    {w : Fin T → Q → V → ℤ} {x : Fin (T - 1) → Q → V → V → ℤ} {z : Fin T → Q → Q → ℤ} :
    IsFeasibleZIEQ H A T w x z ↔
      IsFeasibleFlowBackbone H T w x ∧
      (∀ p q : Q, A.Adj p q → 1 ≤ ∑ t : Fin T, z t p q) ∧
      (∀ (t : Fin T) (p q : Q), A.Adj p q → ∀ i : V,
        (∑ j ∈ Finset.univ.filter (fun j ↦ Finset.univ \ H.neighborFinset i ⊆
            Finset.univ \ H.neighborFinset j), w t p j) -
          (∑ j ∈ H.neighborFinset i, w t q j) ≤ 1 - z t p q) ∧
      (∀ (t : Fin T) (p q : Q), A.Adj p q → ∀ i : V,
        (∑ j ∈ Finset.univ.filter (fun j ↦ Finset.univ \ H.neighborFinset i ⊆
            Finset.univ \ H.neighborFinset j), w t q j) -
          (∑ j ∈ H.neighborFinset i, w t p j) ≤ 1 - z t p q) ∧
      (∀ (t : Fin T) (p q : Q), A.Adj p q → z t p q = 0 ∨ z t p q = 1) := by rfl

/-- Every feasible `(w, x, z)` of `ZEQ` is also feasible for `ZIEQ`. -/
theorem IsFeasibleZEQ.toZIEQ {H : SimpleGraph V} [DecidableRel H.Adj] {A : SimpleGraph Q} {T : ℕ}
    {w : Fin T → Q → V → ℤ} {x : Fin (T - 1) → Q → V → V → ℤ} {z : Fin T → Q → Q → ℤ}
    (h : IsFeasibleZEQ H A T w x z) : IsFeasibleZIEQ H A T w x z := by
  rcases isFeasibleZEQ_iff.mp h with ⟨hb, hgate, _, _, hne1, hne2, hzbin⟩
  exact isFeasibleZIEQ_iff.mpr ⟨hb, hgate, hne1, hne2, hzbin⟩

end ZModels

/-! ### Equivalence, Soundness, Completeness, and Optimal Value Exactness -/

section ZEquivalence

private theorem existsUnique_of_binary_sum_one_int {ι : Type*} [Fintype ι] {v : ι → ℤ}
    (hbin : ∀ i, v i = 0 ∨ v i = 1) (hsum : ∑ i, v i = 1) :
    ∃! i : ι, v i = 1 := by
  classical
  have hnn : ∀ i, 0 ≤ v i := fun i ↦ by rcases hbin i with h | h <;> omega
  have hex : ∃ i : ι, v i = 1 := by
    by_contra hall
    push Not at hall
    have h0 : ∀ i, v i = 0 := fun i ↦ (hbin i).resolve_right (hall i)
    simp [h0] at hsum
  obtain ⟨i₀, hi₀⟩ := hex
  refine ⟨i₀, hi₀, fun i hi ↦ ?_⟩
  by_contra hne
  have hge : (1 : ℤ) + 1 ≤ ∑ k : ι, v k := by
    calc (1 : ℤ) + 1 = v i + v i₀ := by omega
      _ = ∑ k ∈ ({i, i₀} : Finset ι), v k := by rw [Finset.sum_pair hne]
      _ ≤ ∑ k : ι, v k := Finset.sum_le_univ_sum_of_nonneg hnn
  omega

variable {V Q : Type*} [Fintype V] [DecidableEq V] [Fintype Q]

/-- On any feasible flow backbone `(w, x)`, each token `p` at step `t` occupies a unique hardware
node `i` with `w t p i = 1`. -/
theorem IsFeasibleFlowBackbone.existsUnique_node {H : SimpleGraph V} [DecidableRel H.Adj]
    {T : ℕ} {w : Fin T → Q → V → ℤ} {x : Fin (T - 1) → Q → V → V → ℤ}
    (hb : IsFeasibleFlowBackbone H T w x) (t : Fin T) (p : Q) :
    ∃! i : V, w t p i = 1 := by
  rcases isFeasibleFlowBackbone_iff.mp hb with ⟨_, hw_row, _, _, _, hw_bin, _, _⟩
  exact existsUnique_of_binary_sum_one_int (hw_bin t p) (hw_row t p)

private lemma backbone_w_eq_ite {H : SimpleGraph V} [DecidableRel H.Adj] {T : ℕ}
    {w : Fin T → Q → V → ℤ} {x : Fin (T - 1) → Q → V → V → ℤ}
    (hb : IsFeasibleFlowBackbone H T w x) {t : Fin T} {p : Q} {i₀ : V}
    (hi₀ : w t p i₀ = 1) (j : V) :
    w t p j = if j = i₀ then 1 else 0 := by
  have huniq := hb.existsUnique_node t p
  have hw_bin := (isFeasibleFlowBackbone_iff.mp hb).2.2.2.2.2.1
  by_cases hj : j = i₀
  · subst hj; simpa using hi₀
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hj]
    exact (hw_bin t p j).resolve_right fun h1 ↦ hj (huniq.unique h1 hi₀)

private lemma backbone_sum_subset_eq_ite {H : SimpleGraph V} [DecidableRel H.Adj] {T : ℕ}
    {w : Fin T → Q → V → ℤ} {x : Fin (T - 1) → Q → V → V → ℤ}
    (hb : IsFeasibleFlowBackbone H T w x) {t : Fin T} {p : Q} {i₀ : V}
    (hi₀ : w t p i₀ = 1) (S : Finset V) :
    ∑ j ∈ S, w t p j = if i₀ ∈ S then 1 else 0 := by
  have hcongr : ∑ j ∈ S, w t p j = ∑ j ∈ S, if j = i₀ then (1 : ℤ) else 0 :=
    Finset.sum_congr rfl fun j _ ↦ backbone_w_eq_ite hb hi₀ j
  rw [hcongr, Finset.sum_ite_eq']

private lemma backbone_bilinear_eq_ite {H : SimpleGraph V} [DecidableRel H.Adj] {T : ℕ}
    {w : Fin T → Q → V → ℤ} {x : Fin (T - 1) → Q → V → V → ℤ}
    (hb : IsFeasibleFlowBackbone H T w x) {t : Fin T} {p q : Q} {i₀ j₀ : V}
    (hi₀ : w t p i₀ = 1) (hj₀ : w t q j₀ = 1) :
    (∑ ij ∈ directedEdges H, w t p ij.1 * w t q ij.2) = if H.Adj i₀ j₀ then 1 else 0 := by
  have hcongr : (∑ ij ∈ directedEdges H, w t p ij.1 * w t q ij.2) =
      ∑ ij ∈ directedEdges H, if ij = (i₀, j₀) then (1 : ℤ) else 0 := by
    refine Finset.sum_congr rfl fun ij _ ↦ ?_
    rw [backbone_w_eq_ite hb hi₀ ij.1, backbone_w_eq_ite hb hj₀ ij.2]
    rcases ij with ⟨a, b⟩
    by_cases ha : a = i₀ <;> by_cases hb' : b = j₀ <;> simp [ha, hb']
  rw [hcongr, Finset.sum_ite_eq']
  simp only [mem_directedEdges_iff]

/-- Every feasible `(w, x, z)` of `ZIEQ` satisfies the aggregated bilinear upper bound
`z t p q ≤ ∑_{(i, j) ∈ \bar{E}} w t p i * w t q j` for every connection `A.Adj p q`. -/
theorem IsFeasibleZIEQ.z_le_bilinear {H : SimpleGraph V} [DecidableRel H.Adj]
    {A : SimpleGraph Q} {T : ℕ} {w : Fin T → Q → V → ℤ} {x : Fin (T - 1) → Q → V → V → ℤ}
    {z : Fin T → Q → Q → ℤ} (h : IsFeasibleZIEQ H A T w x z)
    {t : Fin T} {p q : Q} (hpq : A.Adj p q) :
    z t p q ≤ ∑ ij ∈ directedEdges H, w t p ij.1 * w t q ij.2 := by
  rcases isFeasibleZIEQ_iff.mp h with ⟨hb, _, hne1, _, hzbin⟩
  obtain ⟨i₀, hi₀, _⟩ := hb.existsUnique_node t p
  obtain ⟨j₀, hj₀, _⟩ := hb.existsUnique_node t q
  rw [backbone_bilinear_eq_ite hb hi₀ hj₀]
  by_cases hadj : H.Adj i₀ j₀
  · rw [ite_eq_left_iff.mpr fun hnot ↦ absurd hadj hnot]
    rcases hzbin t p q hpq with hz | hz <;> omega
  · rw [ite_eq_right_iff.mpr fun h' ↦ absurd h' hadj]
    have hineq := hne1 t p q hpq i₀
    rw [backbone_sum_subset_eq_ite hb hi₀, backbone_sum_subset_eq_ite hb hj₀] at hineq
    have hi₀_mem : i₀ ∈ Finset.univ.filter (fun j ↦ Finset.univ \ H.neighborFinset i₀ ⊆
        Finset.univ \ H.neighborFinset j) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, Finset.Subset.rfl⟩
    have hj₀_not : j₀ ∉ H.neighborFinset i₀ := fun hm ↦
      hadj ((H.mem_neighborFinset i₀ j₀).mp hm)
    simp only [hi₀_mem, hj₀_not, ↓reduceIte] at hineq
    omega

/-- Every feasible `(w, x, z)` of `ZEQ` satisfies the exact aggregated bilinear identity
`z t p q = ∑_{(i, j) ∈ \bar{E}} w t p i * w t q j` for every connection `A.Adj p q`. -/
theorem IsFeasibleZEQ.z_eq_bilinear {H : SimpleGraph V} [DecidableRel H.Adj]
    {A : SimpleGraph Q} {T : ℕ} {w : Fin T → Q → V → ℤ} {x : Fin (T - 1) → Q → V → V → ℤ}
    {z : Fin T → Q → Q → ℤ} (h : IsFeasibleZEQ H A T w x z)
    {t : Fin T} {p q : Q} (hpq : A.Adj p q) :
    z t p q = ∑ ij ∈ directedEdges H, w t p ij.1 * w t q ij.2 := by
  have hle := h.toZIEQ.z_le_bilinear (t := t) hpq
  rcases isFeasibleZEQ_iff.mp h with ⟨hb, _, hedge1, _, _, _, hzbin⟩
  obtain ⟨i₀, hi₀, _⟩ := hb.existsUnique_node t p
  obtain ⟨j₀, hj₀, _⟩ := hb.existsUnique_node t q
  rw [backbone_bilinear_eq_ite hb hi₀ hj₀] at hle ⊢
  by_cases hadj : H.Adj i₀ j₀
  · rw [ite_eq_left_iff.mpr fun hnot ↦ absurd hadj hnot] at hle ⊢
    have hineq := hedge1 t p q hpq i₀
    rw [backbone_sum_subset_eq_ite hb hi₀, backbone_sum_subset_eq_ite hb hj₀] at hineq
    have hi₀_mem : i₀ ∈ Finset.univ.filter (fun j ↦ H.neighborFinset i₀ ⊆ H.neighborFinset j) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, Finset.Subset.rfl⟩
    have hj₀_mem : j₀ ∈ H.neighborFinset i₀ := (H.mem_neighborFinset i₀ j₀).mpr hadj
    simp only [hi₀_mem, hj₀_mem, ↓reduceIte] at hineq
    omega
  · rw [ite_eq_right_iff.mpr fun h' ↦ absurd h' hadj] at hle ⊢
    rcases hzbin t p q hpq with hz | hz <;> omega

/-- Projection of `IsFeasibleZIEQ` onto `(w, x)` implies `IsFeasibleNetworkFlow`. -/
theorem IsFeasibleZIEQ.toNetworkFlow {H : SimpleGraph V} [DecidableRel H.Adj]
    {A : SimpleGraph Q} {T : ℕ} {w : Fin T → Q → V → ℤ} {x : Fin (T - 1) → Q → V → V → ℤ}
    {z : Fin T → Q → Q → ℤ} (h : IsFeasibleZIEQ H A T w x z) :
    IsFeasibleNetworkFlow H A T w x := by
  have hb := (isFeasibleZIEQ_iff.mp h).1
  have hgate := (isFeasibleZIEQ_iff.mp h).2.1
  exact isFeasibleNetworkFlow_iff.mpr
    ⟨hb, fun p q hpq ↦ (hgate p q hpq).trans (Finset.sum_le_sum fun _ _ ↦ h.z_le_bilinear hpq)⟩

private lemma backbone_edge_block_le {H : SimpleGraph V} [DecidableRel H.Adj] {T : ℕ}
    {w : Fin T → Q → V → ℤ} {x : Fin (T - 1) → Q → V → V → ℤ}
    (hb : IsFeasibleFlowBackbone H T w x) {t : Fin T} {p q : Q} {i₀ j₀ : V}
    (hi₀ : w t p i₀ = 1) (hj₀ : w t q j₀ = 1) {zval : ℤ}
    (hz : zval = if H.Adj i₀ j₀ then 1 else 0) (i : V) :
    (∑ j ∈ Finset.univ.filter (fun j ↦ H.neighborFinset i ⊆ H.neighborFinset j), w t p j) +
      (∑ j ∈ H.neighborFinset i, w t q j) ≤ 1 + zval := by
  rw [backbone_sum_subset_eq_ite hb hi₀, backbone_sum_subset_eq_ite hb hj₀, hz]
  split_ifs with h1 h2 h3
  · omega
  · exfalso
    exact h3 ((H.mem_neighborFinset i₀ j₀).mp ((Finset.mem_filter.mp h1).2 h2))
  all_goals omega

private lemma backbone_nonedge_block_le {H : SimpleGraph V} [DecidableRel H.Adj] {T : ℕ}
    {w : Fin T → Q → V → ℤ} {x : Fin (T - 1) → Q → V → V → ℤ}
    (hb : IsFeasibleFlowBackbone H T w x) {t : Fin T} {p q : Q} {i₀ j₀ : V}
    (hi₀ : w t p i₀ = 1) (hj₀ : w t q j₀ = 1) {zval : ℤ}
    (hzbin : zval = 0 ∨ zval = 1) (hle : zval ≤ if H.Adj i₀ j₀ then 1 else 0) (i : V) :
    (∑ j ∈ Finset.univ.filter (fun j ↦ Finset.univ \ H.neighborFinset i ⊆
        Finset.univ \ H.neighborFinset j), w t p j) -
      (∑ j ∈ H.neighborFinset i, w t q j) ≤ 1 - zval := by
  rw [backbone_sum_subset_eq_ite hb hi₀, backbone_sum_subset_eq_ite hb hj₀]
  rcases hzbin with rfl | rfl
  · split_ifs <;> omega
  · have hadj : H.Adj i₀ j₀ := by
      by_contra hnot
      rw [ite_eq_right_iff.mpr fun h' ↦ absurd h' hnot] at hle
      omega
    split_ifs with h1 h2
    · omega
    · exfalso
      have hsub : H.neighborFinset i₀ ⊆ H.neighborFinset i :=
        (sdiff_neighborFinset_subset_iff H i i₀).mp (Finset.mem_filter.mp h1).2
      exact h2 (hsub ((H.mem_neighborFinset i₀ j₀).mpr hadj))
    all_goals omega

/-- **Sharp Lift to `ZEQ`**: any flow backbone `(w, x)` paired with variables `z` satisfying the
connection-sum lower bound and the exact bilinear equation
`z t p q = ∑_{(i, j) ∈ \bar{E}} w t p i * w t q j` is feasible for `IsFeasibleZEQ`. -/
theorem isFeasibleZEQ_of_backbone_of_eq_bilinear {H : SimpleGraph V} [DecidableRel H.Adj]
    {A : SimpleGraph Q} {T : ℕ} {w : Fin T → Q → V → ℤ} {x : Fin (T - 1) → Q → V → V → ℤ}
    {z : Fin T → Q → Q → ℤ} (hb : IsFeasibleFlowBackbone H T w x)
    (hgate : ∀ p q : Q, A.Adj p q → 1 ≤ ∑ t : Fin T, z t p q)
    (heq : ∀ (t : Fin T) (p q : Q), A.Adj p q →
      z t p q = ∑ ij ∈ directedEdges H, w t p ij.1 * w t q ij.2) :
    IsFeasibleZEQ H A T w x z := by
  have hz_ite : ∀ (t : Fin T) (p q : Q), A.Adj p q → ∀ {i₀ j₀ : V},
      w t p i₀ = 1 → w t q j₀ = 1 → z t p q = if H.Adj i₀ j₀ then 1 else 0 := by
    intro t p q hpq i₀ j₀ hi₀ hj₀
    rw [heq t p q hpq, backbone_bilinear_eq_ite hb hi₀ hj₀]
  have hzbin : ∀ (t : Fin T) (p q : Q), A.Adj p q → z t p q = 0 ∨ z t p q = 1 := by
    intro t p q hpq
    obtain ⟨i₀, hi₀, _⟩ := hb.existsUnique_node t p
    obtain ⟨j₀, hj₀, _⟩ := hb.existsUnique_node t q
    rw [hz_ite t p q hpq hi₀ hj₀]
    split_ifs <;> simp
  refine isFeasibleZEQ_iff.mpr ⟨hb, hgate, ?_, ?_, ?_, ?_, hzbin⟩
  · intro t p q hpq i
    obtain ⟨i₀, hi₀, _⟩ := hb.existsUnique_node t p
    obtain ⟨j₀, hj₀, _⟩ := hb.existsUnique_node t q
    exact backbone_edge_block_le hb hi₀ hj₀ (hz_ite t p q hpq hi₀ hj₀) i
  · intro t p q hpq i
    obtain ⟨i₀, hi₀, _⟩ := hb.existsUnique_node t p
    obtain ⟨j₀, hj₀, _⟩ := hb.existsUnique_node t q
    have hz' : z t p q = if H.Adj j₀ i₀ then 1 else 0 := by
      rw [hz_ite t p q hpq hi₀ hj₀]
      simp only [H.adj_comm]
    exact backbone_edge_block_le hb hj₀ hi₀ hz' i
  · intro t p q hpq i
    obtain ⟨i₀, hi₀, _⟩ := hb.existsUnique_node t p
    obtain ⟨j₀, hj₀, _⟩ := hb.existsUnique_node t q
    exact backbone_nonedge_block_le hb hi₀ hj₀ (hzbin t p q hpq)
      (hz_ite t p q hpq hi₀ hj₀).le i
  · intro t p q hpq i
    obtain ⟨i₀, hi₀, _⟩ := hb.existsUnique_node t p
    obtain ⟨j₀, hj₀, _⟩ := hb.existsUnique_node t q
    have hle' : z t p q ≤ if H.Adj j₀ i₀ then 1 else 0 := by
      rw [hz_ite t p q hpq hi₀ hj₀]
      simp only [H.adj_comm, le_refl]
    exact backbone_nonedge_block_le hb hj₀ hi₀ (hzbin t p q hpq) hle' i

/-- **Sharp Lift to `ZIEQ`**: any flow backbone `(w, x)` paired with binary variables `z`
satisfying the connection-sum lower bound and the bilinear upper bound
`z t p q ≤ ∑_{(i, j) ∈ \bar{E}} w t p i * w t q j` is feasible for `IsFeasibleZIEQ`. -/
theorem isFeasibleZIEQ_of_backbone_of_le_bilinear {H : SimpleGraph V} [DecidableRel H.Adj]
    {A : SimpleGraph Q} {T : ℕ} {w : Fin T → Q → V → ℤ} {x : Fin (T - 1) → Q → V → V → ℤ}
    {z : Fin T → Q → Q → ℤ} (hb : IsFeasibleFlowBackbone H T w x)
    (hgate : ∀ p q : Q, A.Adj p q → 1 ≤ ∑ t : Fin T, z t p q)
    (hzbin : ∀ (t : Fin T) (p q : Q), A.Adj p q → z t p q = 0 ∨ z t p q = 1)
    (hle : ∀ (t : Fin T) (p q : Q), A.Adj p q →
      z t p q ≤ ∑ ij ∈ directedEdges H, w t p ij.1 * w t q ij.2) :
    IsFeasibleZIEQ H A T w x z := by
  refine isFeasibleZIEQ_iff.mpr ⟨hb, hgate, ?_, ?_, hzbin⟩
  · intro t p q hpq i
    obtain ⟨i₀, hi₀, _⟩ := hb.existsUnique_node t p
    obtain ⟨j₀, hj₀, _⟩ := hb.existsUnique_node t q
    have hle' : z t p q ≤ if H.Adj i₀ j₀ then 1 else 0 := by
      simpa only [backbone_bilinear_eq_ite hb hi₀ hj₀] using hle t p q hpq
    exact backbone_nonedge_block_le hb hi₀ hj₀ (hzbin t p q hpq) hle' i
  · intro t p q hpq i
    obtain ⟨i₀, hi₀, _⟩ := hb.existsUnique_node t p
    obtain ⟨j₀, hj₀, _⟩ := hb.existsUnique_node t q
    have hle' : z t p q ≤ if H.Adj j₀ i₀ then 1 else 0 := by
      simpa only [backbone_bilinear_eq_ite hb hi₀ hj₀, H.adj_comm] using hle t p q hpq
    exact backbone_nonedge_block_le hb hj₀ hi₀ (hzbin t p q hpq) hle' i

/-- Exact projection equivalence
`(∃ z, IsFeasibleZEQ H A T w x z) ↔ IsFeasibleNetworkFlow H A T w x`. -/
theorem exists_isFeasibleZEQ_iff_isFeasibleNetworkFlow (H : SimpleGraph V) [DecidableRel H.Adj]
    (A : SimpleGraph Q) (T : ℕ) (w : Fin T → Q → V → ℤ) (x : Fin (T - 1) → Q → V → V → ℤ) :
    (∃ z, IsFeasibleZEQ H A T w x z) ↔ IsFeasibleNetworkFlow H A T w x := by
  constructor
  · rintro ⟨z, hz⟩
    exact hz.toZIEQ.toNetworkFlow
  · intro hnf
    rcases isFeasibleNetworkFlow_iff.mp hnf with ⟨hb, hgate⟩
    refine ⟨fun t p q ↦ ∑ ij ∈ directedEdges H, w t p ij.1 * w t q ij.2, ?_⟩
    exact isFeasibleZEQ_of_backbone_of_eq_bilinear hb hgate fun _ _ _ _ ↦ rfl

/-- Exact projection equivalence
`(∃ z, IsFeasibleZIEQ H A T w x z) ↔ IsFeasibleNetworkFlow H A T w x`. -/
theorem exists_isFeasibleZIEQ_iff_isFeasibleNetworkFlow (H : SimpleGraph V) [DecidableRel H.Adj]
    (A : SimpleGraph Q) (T : ℕ) (w : Fin T → Q → V → ℤ) (x : Fin (T - 1) → Q → V → V → ℤ) :
    (∃ z, IsFeasibleZIEQ H A T w x z) ↔ IsFeasibleNetworkFlow H A T w x := by
  constructor
  · rintro ⟨z, hz⟩
    exact hz.toNetworkFlow
  · intro hnf
    obtain ⟨z, hz⟩ := (exists_isFeasibleZEQ_iff_isFeasibleNetworkFlow H A T w x).mpr hnf
    exact ⟨z, hz.toZIEQ⟩

/-- Exact equivalence between projections of `ZEQ` and `ZIEQ` onto `(w, x)`. -/
theorem exists_isFeasibleZEQ_iff_exists_isFeasibleZIEQ (H : SimpleGraph V) [DecidableRel H.Adj]
    (A : SimpleGraph Q) (T : ℕ) (w : Fin T → Q → V → ℤ) (x : Fin (T - 1) → Q → V → V → ℤ) :
    (∃ z, IsFeasibleZEQ H A T w x z) ↔ (∃ z, IsFeasibleZIEQ H A T w x z) :=
  (exists_isFeasibleZEQ_iff_isFeasibleNetworkFlow H A T w x).trans
    (exists_isFeasibleZIEQ_iff_isFeasibleNetworkFlow H A T w x).symm

/-- **Soundness of `ZEQ`**: every TMP solution `S : Solution H A` with `S.numSteps = T - 1`
(for `1 ≤ T`) induces feasible variables `(w, x, z)` for `IsFeasibleZEQ H A T w x z` with
`networkFlowSwapCount H T x = S.numSwaps`. -/
theorem Solution.exists_isFeasibleZEQ {H : SimpleGraph V} [DecidableRel H.Adj] {A : SimpleGraph Q}
    (S : Solution H A) {T : ℕ} (hT : 1 ≤ T) (hsteps : S.numSteps = T - 1) :
    ∃ (w : Fin T → Q → V → ℤ) (x : Fin (T - 1) → Q → V → V → ℤ) (z : Fin T → Q → Q → ℤ),
      IsFeasibleZEQ H A T w x z ∧ networkFlowSwapCount H T x = S.numSwaps := by
  obtain ⟨w, x, hnf, hswaps⟩ := S.exists_isFeasibleNetworkFlow hT hsteps
  obtain ⟨z, hz⟩ := (exists_isFeasibleZEQ_iff_isFeasibleNetworkFlow H A T w x).mpr hnf
  exact ⟨w, x, z, hz, hswaps⟩

/-- **Soundness of `ZIEQ`**: every TMP solution `S : Solution H A` with `S.numSteps = T - 1`
(for `1 ≤ T`) induces feasible variables `(w, x, z)` for `IsFeasibleZIEQ H A T w x z` with
`networkFlowSwapCount H T x = S.numSwaps`. -/
theorem Solution.exists_isFeasibleZIEQ {H : SimpleGraph V} [DecidableRel H.Adj] {A : SimpleGraph Q}
    (S : Solution H A) {T : ℕ} (hT : 1 ≤ T) (hsteps : S.numSteps = T - 1) :
    ∃ (w : Fin T → Q → V → ℤ) (x : Fin (T - 1) → Q → V → V → ℤ) (z : Fin T → Q → Q → ℤ),
      IsFeasibleZIEQ H A T w x z ∧ networkFlowSwapCount H T x = S.numSwaps := by
  obtain ⟨w, x, z, hz, hswaps⟩ := S.exists_isFeasibleZEQ hT hsteps
  exact ⟨w, x, z, hz.toZIEQ, hswaps⟩

/-- **Completeness of `ZEQ`**: every feasible `(w, x, z)` of `IsFeasibleZEQ H A T w x z` (for
`1 ≤ T`) induces a TMP solution `S : Solution H A` with `S.numSteps = T - 1` and
`S.numSwaps = networkFlowSwapCount H T x`. -/
theorem IsFeasibleZEQ.exists_solution {H : SimpleGraph V} [DecidableRel H.Adj] {A : SimpleGraph Q}
    {T : ℕ} (hT : 1 ≤ T) {w : Fin T → Q → V → ℤ} {x : Fin (T - 1) → Q → V → V → ℤ}
    {z : Fin T → Q → Q → ℤ} (hfeas : IsFeasibleZEQ H A T w x z) :
    ∃ S : Solution H A,
      S.numSteps = T - 1 ∧ S.numSwaps = networkFlowSwapCount H T x ∧
        ∀ (t : Fin T) (p : Q) (i : V),
          w t p i = if stepBijection S.init S.matchings t.1 p = i then 1 else 0 :=
  hfeas.toZIEQ.toNetworkFlow.exists_solution hT

/-- **Completeness of `ZIEQ`**: every feasible `(w, x, z)` of `IsFeasibleZIEQ H A T w x z` (for
`1 ≤ T`) induces a TMP solution `S : Solution H A` with `S.numSteps = T - 1` and
`S.numSwaps = networkFlowSwapCount H T x`. -/
theorem IsFeasibleZIEQ.exists_solution {H : SimpleGraph V} [DecidableRel H.Adj] {A : SimpleGraph Q}
    {T : ℕ} (hT : 1 ≤ T) {w : Fin T → Q → V → ℤ} {x : Fin (T - 1) → Q → V → V → ℤ}
    {z : Fin T → Q → Q → ℤ} (hfeas : IsFeasibleZIEQ H A T w x z) :
    ∃ S : Solution H A,
      S.numSteps = T - 1 ∧ S.numSwaps = networkFlowSwapCount H T x ∧
        ∀ (t : Fin T) (p : Q) (i : V),
          w t p i = if stepBijection S.init S.matchings t.1 p = i then 1 else 0 :=
  hfeas.toNetworkFlow.exists_solution hT

private theorem iInf_of_exists_iff_networkFlow (H : SimpleGraph V) [DecidableRel H.Adj]
    (A : SimpleGraph Q) {T : ℕ} (hT : 1 ≤ T)
    (P : (Fin T → Q → V → ℤ) → (Fin (T - 1) → Q → V → V → ℤ) → (Fin T → Q → Q → ℤ) → Prop)
    (hiff : ∀ w x, (∃ z, P w x z) ↔ IsFeasibleNetworkFlow H A T w x) :
    (⨅ wxz : {wxz : (Fin T → Q → V → ℤ) × (Fin (T - 1) → Q → V → V → ℤ) ×
        (Fin T → Q → Q → ℤ) // P wxz.1 wxz.2.1 wxz.2.2},
      (networkFlowSwapCount H T wxz.1.2.1 : ℕ∞)) = minSwapsAt H A (T - 1) := by
  rw [← iInf_networkFlowSwapCount_eq_minSwapsAt H A hT]
  apply le_antisymm
  · refine le_iInf fun wx ↦ ?_
    obtain ⟨z, hz⟩ := (hiff wx.1.1 wx.1.2).mpr wx.2
    exact iInf_le (fun wxz : {wxz : (Fin T → Q → V → ℤ) × (Fin (T - 1) → Q → V → V → ℤ) ×
        (Fin T → Q → Q → ℤ) // P wxz.1 wxz.2.1 wxz.2.2} ↦
      (networkFlowSwapCount H T wxz.1.2.1 : ℕ∞)) ⟨(wx.1.1, wx.1.2, z), hz⟩
  · refine le_iInf fun wxz ↦ ?_
    exact iInf_le (fun wx : {wx : (Fin T → Q → V → ℤ) × (Fin (T - 1) → Q → V → V → ℤ) //
        IsFeasibleNetworkFlow H A T wx.1 wx.2} ↦
      (networkFlowSwapCount H T wx.1.2 : ℕ∞))
      ⟨(wxz.1.1, wxz.1.2.1), (hiff wxz.1.1 wxz.1.2.1).mp ⟨wxz.1.2.2, wxz.2⟩⟩

/-- Optimal value of `ZEQ` equals `minSwapsAt H A (T - 1)` for `1 ≤ T`. -/
theorem iInf_isFeasibleZEQ_eq_minSwapsAt (H : SimpleGraph V) [DecidableRel H.Adj]
    (A : SimpleGraph Q) {T : ℕ} (hT : 1 ≤ T) :
    (⨅ wxz : {wxz : (Fin T → Q → V → ℤ) × (Fin (T - 1) → Q → V → V → ℤ) ×
        (Fin T → Q → Q → ℤ) //
        IsFeasibleZEQ H A T wxz.1 wxz.2.1 wxz.2.2},
      (networkFlowSwapCount H T wxz.1.2.1 : ℕ∞)) = minSwapsAt H A (T - 1) :=
  iInf_of_exists_iff_networkFlow H A hT (IsFeasibleZEQ H A T)
    (exists_isFeasibleZEQ_iff_isFeasibleNetworkFlow H A T)

/-- Optimal value of `ZIEQ` equals `minSwapsAt H A (T - 1)` for `1 ≤ T`. -/
theorem iInf_isFeasibleZIEQ_eq_minSwapsAt (H : SimpleGraph V) [DecidableRel H.Adj]
    (A : SimpleGraph Q) {T : ℕ} (hT : 1 ≤ T) :
    (⨅ wxz : {wxz : (Fin T → Q → V → ℤ) × (Fin (T - 1) → Q → V → V → ℤ) ×
        (Fin T → Q → Q → ℤ) //
        IsFeasibleZIEQ H A T wxz.1 wxz.2.1 wxz.2.2},
      (networkFlowSwapCount H T wxz.1.2.1 : ℕ∞)) = minSwapsAt H A (T - 1) :=
  iInf_of_exists_iff_networkFlow H A hT (IsFeasibleZIEQ H A T)
    (exists_isFeasibleZIEQ_iff_isFeasibleNetworkFlow H A T)

end ZEquivalence

/-! ### Polyhedral Bridges for `ZEQ` and `ZIEQ` -/

section ZPolytopeBridges

section Slices

variable {V Q : Type*} {T : ℕ}
variable (w : Fin T → Q → V → ℤ) (z : Fin T → Q → Q → ℤ) (t : Fin T) (p q : Q)

/-- Real-valued connection slice `(w^t_p, w^t_q, z^t_{pq})` extracted from `(w, z)` for a token
pair `(p, q)` at step `t`. -/
def connectionSliceZ : (V → ℝ) × (V → ℝ) × ℝ :=
  (fun i ↦ (w t p i : ℝ), fun j ↦ (w t q j : ℝ), (z t p q : ℝ))

theorem connectionSliceZ_def :
    connectionSliceZ w z t p q =
      (fun i ↦ (w t p i : ℝ), fun j ↦ (w t q j : ℝ), (z t p q : ℝ)) := by rfl

@[simp, grind =]
theorem connectionSliceZ_fst_apply (i : V) :
    (connectionSliceZ w z t p q).1 i = (w t p i : ℝ) := by rfl

@[simp, grind =]
theorem connectionSliceZ_snd_fst_apply (j : V) :
    (connectionSliceZ w z t p q).2.1 j = (w t q j : ℝ) := by rfl

@[simp, grind =]
theorem connectionSliceZ_snd_snd :
    (connectionSliceZ w z t p q).2.2 = (z t p q : ℝ) := by rfl

/-- Two-outcome bipartite implication slice `(w^t_p, w^t_q, ![z^t_{pq}, 1 - z^t_{pq}])` extracted
from `(w, z)` for a token pair `(p, q)` at step `t`. -/
def connectionSliceZBip : (V → ℝ) × (V → ℝ) × (Fin 2 → ℝ) :=
  (fun i ↦ (w t p i : ℝ), fun j ↦ (w t q j : ℝ), ![(z t p q : ℝ), 1 - (z t p q : ℝ)])

theorem connectionSliceZBip_def :
    connectionSliceZBip w z t p q =
      (fun i ↦ (w t p i : ℝ), fun j ↦ (w t q j : ℝ),
        ![(z t p q : ℝ), 1 - (z t p q : ℝ)]) := by rfl

@[simp, grind =]
theorem connectionSliceZBip_fst_apply (i : V) :
    (connectionSliceZBip w z t p q).1 i = (w t p i : ℝ) := by rfl

@[simp, grind =]
theorem connectionSliceZBip_snd_fst_apply (j : V) :
    (connectionSliceZBip w z t p q).2.1 j = (w t q j : ℝ) := by rfl

@[simp, grind =]
theorem connectionSliceZBip_snd_snd_zero :
    (connectionSliceZBip w z t p q).2.2 0 = (z t p q : ℝ) := by rfl

@[simp, grind =]
theorem connectionSliceZBip_snd_snd_one :
    (connectionSliceZBip w z t p q).2.2 1 = 1 - (z t p q : ℝ) := by rfl

end Slices

/-- The two-outcome implication map induced by `directedEdges H` coincides with
`graphImplicationMap H`. -/
theorem bipartiteImplicationMap_directedEdges_eq_graphImplicationMap
    {V : Type*} [Fintype V] (H : SimpleGraph V) :
    bipartiteImplicationMap (directedEdges H) = graphImplicationMap H := by
  classical
  ext ⟨i, j⟩
  simp [mem_directedEdges_iff]

section Bridges

variable {V Q : Type*} [Fintype V] [DecidableEq V] [Fintype Q]

private lemma nonEdgeBlock_ineq_of_diff {H : SimpleGraph V} [DecidableRel H.Adj]
    {u v : V → ℤ} {zval : ℤ} {i : V} (hv_sum : ∑ j : V, (v j : ℝ) = 1)
    (hdiff : (∑ j ∈ Finset.univ.filter (fun j : V ↦ Finset.univ \ H.neighborFinset i ⊆
        Finset.univ \ H.neighborFinset j), u j) -
      (∑ j ∈ H.neighborFinset i, v j) ≤ 1 - zval) :
    (∑ j ∈ (expandedNonEdgeBlock H i).1, (u j : ℝ)) +
      (∑ j ∈ (expandedNonEdgeBlock H i).2, (v j : ℝ)) ≤ 1 + (1 - (zval : ℝ)) := by
  simp only [expandedNonEdgeBlock_fst, expandedNonEdgeBlock_snd]
  have hflt : (Finset.univ.filter fun j : V ↦ H.neighborFinset j ⊆ H.neighborFinset i) =
      Finset.univ.filter fun j : V ↦
        Finset.univ \ H.neighborFinset i ⊆ Finset.univ \ H.neighborFinset j := by
    ext j; simp [sdiff_neighborFinset_subset_iff]
  have hsdiff : ∑ j ∈ Finset.univ \ H.neighborFinset i, (v j : ℝ) =
      1 - ∑ j ∈ H.neighborFinset i, (v j : ℝ) := by
    linarith [Finset.sum_sdiff (Finset.subset_univ (H.neighborFinset i))
      (f := fun j ↦ (v j : ℝ)), hv_sum]
  have hcast : (∑ j ∈ Finset.univ.filter (fun j : V ↦ Finset.univ \ H.neighborFinset i ⊆
        Finset.univ \ H.neighborFinset j), (u j : ℝ)) -
      (∑ j ∈ H.neighborFinset i, (v j : ℝ)) ≤ 1 - (zval : ℝ) := by
    exact_mod_cast hdiff
  rw [hflt, hsdiff]
  linarith

/-- Every `(p, q, t)` slice of a feasible `ZEQ` solution lies in the symmetric neighborhood-
dominance $1$-block covering polytope `oneBlockCoverPolytope (symmetricExpandedGraphBlocks H)`. -/
theorem connectionSliceZBip_mem_oneBlockCoverPolytope_symmetric
    {H : SimpleGraph V} [DecidableRel H.Adj] {A : SimpleGraph Q} {T : ℕ}
    {w : Fin T → Q → V → ℤ} {x : Fin (T - 1) → Q → V → V → ℤ} {z : Fin T → Q → Q → ℤ}
    (h : IsFeasibleZEQ H A T w x z) {t : Fin T} {p q : Q} (hpq : A.Adj p q) :
    connectionSliceZBip w z t p q ∈ oneBlockCoverPolytope (symmetricExpandedGraphBlocks H) := by
  rcases isFeasibleZEQ_iff.mp h with ⟨hb, _, hedge1, hedge2, hne1, hne2, hzbin⟩
  have hw_row := (isFeasibleFlowBackbone_iff.mp hb).2.1
  have hw_bin := (isFeasibleFlowBackbone_iff.mp hb).2.2.2.2.2.1
  have hwp_sum : ∑ i : V, (w t p i : ℝ) = 1 := by exact_mod_cast hw_row t p
  have hwq_sum : ∑ j : V, (w t q j : ℝ) = 1 := by exact_mod_cast hw_row t q
  rw [mem_oneBlockCoverPolytope_iff]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; rcases hw_bin t p i with hw | hw <;> simp [hw]
  · intro j; rcases hw_bin t q j with hw | hw <;> simp [hw]
  · intro l; fin_cases l <;> rcases hzbin t p q hpq with hz | hz <;> simp [hz]
  · exact hwp_sum
  · exact hwq_sum
  · simp [Fin.sum_univ_two]
  · intro l PJ hPJ
    rcases Fin.exists_fin_two.mp ⟨l, rfl⟩ with rfl | rfl
    · rw [symmetricExpandedGraphBlocks_zero] at hPJ
      rcases hPJ with ⟨i, rfl⟩ | ⟨i, rfl⟩
      · simp only [expandedEdgeBlock_fst, expandedEdgeBlock_snd, connectionSliceZBip_fst_apply,
          connectionSliceZBip_snd_fst_apply, connectionSliceZBip_snd_snd_zero]
        exact_mod_cast hedge1 t p q hpq i
      · simp only [Prod.fst_swap, Prod.snd_swap, expandedEdgeBlock_fst, expandedEdgeBlock_snd,
          connectionSliceZBip_fst_apply, connectionSliceZBip_snd_fst_apply,
          connectionSliceZBip_snd_snd_zero]
        rw [add_comm]
        exact_mod_cast hedge2 t p q hpq i
    · rw [symmetricExpandedGraphBlocks_one] at hPJ
      rcases hPJ with ⟨i, rfl⟩ | ⟨i, rfl⟩
      · simp only [connectionSliceZBip_fst_apply, connectionSliceZBip_snd_fst_apply,
          connectionSliceZBip_snd_snd_one]
        exact nonEdgeBlock_ineq_of_diff hwq_sum (hne1 t p q hpq i)
      · simp only [Prod.fst_swap, Prod.snd_swap, connectionSliceZBip_fst_apply,
          connectionSliceZBip_snd_fst_apply, connectionSliceZBip_snd_snd_one]
        rw [add_comm]
        exact nonEdgeBlock_ineq_of_diff hwp_sum (hne2 t p q hpq i)

/-- Every `(p, q, t)` bipartite implication slice of a feasible `ZEQ` solution lies in
`bipartiteImplicationPolytope (graphImplicationMap H)` via the $1$-block covering integer-point
equivalence. -/
theorem connectionSliceZBip_mem_bipartiteImplicationPolytope_of_ZEQ
    {H : SimpleGraph V} [DecidableRel H.Adj] {A : SimpleGraph Q} {T : ℕ}
    {w : Fin T → Q → V → ℤ} {x : Fin (T - 1) → Q → V → V → ℤ} {z : Fin T → Q → Q → ℤ}
    (h : IsFeasibleZEQ H A T w x z) {t : Fin T} {p q : Q} (hpq : A.Adj p q) :
    connectionSliceZBip w z t p q ∈ bipartiteImplicationPolytope (graphImplicationMap H) := by
  let zBip : Fin 2 → ℤ := ![z t p q, 1 - z t p q]
  have hslice : connectionSliceZBip w z t p q =
      ((fun i ↦ (w t p i : ℝ)), (fun j ↦ (w t q j : ℝ)), (fun l ↦ (zBip l : ℝ))) := by
    rw [connectionSliceZBip_def]
    refine Prod.ext rfl (Prod.ext rfl (funext fun l ↦ ?_))
    fin_cases l <;> simp [zBip]
  have hmem := connectionSliceZBip_mem_oneBlockCoverPolytope_symmetric (t := t) h hpq
  rw [hslice] at hmem ⊢
  exact (oneBlockCoverPolytope_int_eq (isOneBlockFamilyCover_symmetricExpandedGraphBlocks H)
    (w t p) (w t q) zBip).mp hmem

/-- **Polyhedral Bridge for `ZEQ`**: every `(p, q, t)` connection slice of a feasible `ZEQ`
solution lies in the exact equality $Z$-linearization sub-polytope `subPolytopeZEq H`. -/
theorem connectionSliceZ_mem_subPolytopeZEq_of_ZEQ
    {H : SimpleGraph V} [DecidableRel H.Adj] {A : SimpleGraph Q} {T : ℕ}
    {w : Fin T → Q → V → ℤ} {x : Fin (T - 1) → Q → V → V → ℤ} {z : Fin T → Q → Q → ℤ}
    (h : IsFeasibleZEQ H A T w x z) {t : Fin T} {p q : Q} (hpq : A.Adj p q) :
    connectionSliceZ w z t p q ∈ subPolytopeZEq H := by
  rw [subPolytopeZEq_def, connectionSliceZ_def,
    mem_connectionPolytopeEq_iff_mem_bipartiteImplicationPolytope,
    bipartiteImplicationMap_directedEdges_eq_graphImplicationMap]
  exact connectionSliceZBip_mem_bipartiteImplicationPolytope_of_ZEQ h hpq

/-- **Polyhedral Bridge for `ZIEQ`**: every `(p, q, t)` connection slice of a feasible `ZIEQ`
solution lies in the exact inequality $Z$-linearization sub-polytope `subPolytopeZLe H`. -/
theorem connectionSliceZ_mem_subPolytopeZLe_of_ZIEQ
    {H : SimpleGraph V} [DecidableRel H.Adj] {A : SimpleGraph Q} {T : ℕ}
    {w : Fin T → Q → V → ℤ} {x : Fin (T - 1) → Q → V → V → ℤ} {z : Fin T → Q → Q → ℤ}
    (h : IsFeasibleZIEQ H A T w x z) {t : Fin T} {p q : Q} (hpq : A.Adj p q) :
    connectionSliceZ w z t p q ∈ subPolytopeZLe H := by
  rw [subPolytopeZLe_def, connectionPolytopeLe_def]
  refine subset_convexHull ℝ _ ?_
  rw [mem_connectionLeGenerators_iff]
  rcases isFeasibleZIEQ_iff.mp h with ⟨hb, _, _, _, hzbin⟩
  have hw_row := (isFeasibleFlowBackbone_iff.mp hb).2.1
  have hw_bin := (isFeasibleFlowBackbone_iff.mp hb).2.2.2.2.2.1
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; rcases hw_bin t p i with hw | hw <;> simp [hw]
  · intro j; rcases hw_bin t q j with hw | hw <;> simp [hw]
  · rcases hzbin t p q hpq with hz | hz <;> simp [hz]
  · simp only [connectionSliceZ_fst_apply]; exact_mod_cast hw_row t p
  · simp only [connectionSliceZ_snd_fst_apply]; exact_mod_cast hw_row t q
  · simp only [connectionSliceZ_fst_apply, connectionSliceZ_snd_fst_apply,
      connectionSliceZ_snd_snd]
    exact_mod_cast h.z_le_bilinear (t := t) hpq

end Bridges

/-- **Non-vacuity witness on `SimpleGraph.pathGraph 3`**: with `H = A = SimpleGraph.pathGraph 3`
and `T = 1`, there exist explicit feasible `(w, x, z)` for both `IsFeasibleZEQ` and
`IsFeasibleZIEQ` with zero swap cost whose `(0, 1)` connection slice lies in both
`subPolytopeZEq (SimpleGraph.pathGraph 3)` and `subPolytopeZLe (SimpleGraph.pathGraph 3)`. -/
theorem exists_isFeasibleZEQ_pathGraph_three :
    let H := SimpleGraph.pathGraph 3
    ∃ (w : Fin 1 → Fin 3 → Fin 3 → ℤ) (x : Fin 0 → Fin 3 → Fin 3 → Fin 3 → ℤ)
      (z : Fin 1 → Fin 3 → Fin 3 → ℤ),
      IsFeasibleZEQ H H 1 w x z ∧
      IsFeasibleZIEQ H H 1 w x z ∧
      networkFlowSwapCount H 1 x = 0 ∧
      connectionSliceZ w z 0 0 1 ∈ subPolytopeZEq H ∧
      connectionSliceZ w z 0 0 1 ∈ subPolytopeZLe H := by
  let H := SimpleGraph.pathGraph 3
  let S : Solution H H :=
    { init := Equiv.refl (Fin 3)
      matchings := []
      isMatching := fun _ h ↦ False.elim (List.not_mem_nil h)
      adj_cond := fun p q hpq ↦ ⟨0, by simp, by simpa using hpq⟩ }
  have hsteps : S.numSteps = 1 - 1 := by simp [S, Solution.numSteps_def]
  have hswaps0 : S.numSwaps = 0 := by simp [S, Solution.numSwaps_def]
  obtain ⟨w, x, z, hzeq, hswaps⟩ := S.exists_isFeasibleZEQ (T := 1) le_rfl hsteps
  have hadj01 : H.Adj 0 1 := SimpleGraph.pathGraph_adj.mpr (Or.inl rfl)
  exact ⟨w, x, z, hzeq, hzeq.toZIEQ, hswaps.trans hswaps0,
    connectionSliceZ_mem_subPolytopeZEq_of_ZEQ hzeq hadj01,
    connectionSliceZ_mem_subPolytopeZLe_of_ZIEQ hzeq.toZIEQ hadj01⟩

end ZPolytopeBridges

end Papers.arxiv_2507_12199
