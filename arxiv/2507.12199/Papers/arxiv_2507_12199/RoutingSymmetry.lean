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

public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Papers.arxiv_2507_12199.RoutingModels
public import Papers.arxiv_2507_12199.RoutingModelsZ
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Symmetry Breaking Constraints for Qubit Routing Formulations

This module formalizes graph symmetry, variable-permutation invariance of the Token Meeting Problem
(TMP) integer programming formulations, node similarity, maximal sets of non-similar hardware
nodes, and the hardware and algorithm symmetry-breaking constraints from Section 4.5 of
`arXiv:2507.12199v1` under standard Lean axioms.

Given a finite hardware graph `H : SimpleGraph V` and algorithm graph `A : SimpleGraph Q` over a
time horizon `T : ℕ` (`1 ≤ T`, representing `T - 1` swap steps), we establish:
- graph symmetry `IsSymmetricGraph` (existence of a nontrivial automorphism) and exact invariance
  of `networkFlowSwapCount`, `IsFeasibleFlowBackbone`, `IsFeasibleNetworkFlow`, `IsFeasibleZEQ`,
  and `IsFeasibleZIEQ` under simultaneous graph isomorphisms `σH : H ≃g H'` and `σA : A ≃g A'`,
- node similarity `AreSimilarNodes` as an equivalence relation on `V`, inclusion-maximal sets of
  non-similar nodes `IsMaximalNonSimilarSet`, their automorphism-orbit transversal characterization
  `isMaximalNonSimilarSet_iff_orbit_transversal`, and finite existence
  `exists_isMaximalNonSimilarSet`,
- the step-Lipschitz extended-distance bound `edist_stepBijection_le_natAbs` showing every token
  moves by at most `|(u : ℤ) - (v : ℤ)|` edges between steps `u` and `v`,
- hardware symmetry-breaking constraints `HardwareSymmetryConstraints` (Eq. (6)), their equivalence
  with `SimpleGraph.dist` on connected hardware graphs, existence of step-bounded and global
  swap-optimal solutions placing token `p` inside `K` at step `k` (including the anchor step
  `symmetryAnchorStep hT` representing `max(1, ⌊T / 2⌋)`), and preservation of the exact optimal
  value `minSwapsAt H A (T - 1)` across `NetworkFlow`, `YEQ`, `YIEQ`, `ZEQ`, and `ZIEQ`,
- algorithm symmetry-breaking constraints `AlgorithmSymmetryConstraints` (Eq. (7)) when
  `A = (⊤ : SimpleGraph Q)` (`K_n`), existence of optimal solutions realizing any prescribed
  bijection `f : Q ≃ V` at step `k`, preservation of `minSwapsAt H (⊤ : SimpleGraph Q) (T - 1)`
  across all five IP formulations, and a non-vacuity witness on `SimpleGraph.pathGraph 3`.

## Main declarations

- `Papers.arxiv_2507_12199.IsSymmetricGraph`, `permuteW`, `permuteX`, `permuteZ`,
  `networkFlowSwapCount_permuteX`, `IsFeasibleNetworkFlow.permute`, `IsFeasibleZEQ.permute`,
  `IsFeasibleZIEQ.permute`.
- `Papers.arxiv_2507_12199.AreSimilarNodes`, `IsNonSimilarSet`, `IsMaximalNonSimilarSet`,
  `isMaximalNonSimilarSet_iff_orbit_transversal`, `exists_isMaximalNonSimilarSet`,
  `edist_stepBijection_le_natAbs`, `symmetryAnchorStep`.
- `Papers.arxiv_2507_12199.HardwareSymmetryConstraints`,
  `hardwareSymmetryConstraints_iff_dist`, `Solution.exists_mapIso_stepBijection_mem`,
  `iInf_networkFlow_hardwareSymmetry_eq_minSwapsAt`,
  `iInf_isFeasibleYEQ_hardwareSymmetry_eq_minSwapsAt`,
  `iInf_isFeasibleYIEQ_hardwareSymmetry_eq_minSwapsAt`,
  `iInf_isFeasibleZEQ_hardwareSymmetry_eq_minSwapsAt`,
  `iInf_isFeasibleZIEQ_hardwareSymmetry_eq_minSwapsAt`.
- `Papers.arxiv_2507_12199.AlgorithmSymmetryConstraints`,
  `algorithmSymmetryConstraints_iff_dist`, `Solution.exists_mapIso_top_stepBijection_eq`,
  `iInf_networkFlow_algorithmSymmetry_eq_minSwapsAt`,
  `iInf_isFeasibleYEQ_algorithmSymmetry_eq_minSwapsAt`,
  `iInf_isFeasibleYIEQ_algorithmSymmetry_eq_minSwapsAt`,
  `iInf_isFeasibleZEQ_algorithmSymmetry_eq_minSwapsAt`,
  `iInf_isFeasibleZIEQ_algorithmSymmetry_eq_minSwapsAt`,
  `symmetry_pathGraph_three_witness`.

## Source correspondence

- Graph symmetry and IP model invariance (`sec:symmetries`, `content.tex` lines 822–827):
  `IsSymmetricGraph`, `permuteW`, `permuteX`, `permuteZ`, `IsFeasibleNetworkFlow.permute`,
  `IsFeasibleZEQ.permute`, `IsFeasibleZIEQ.permute`.
- Hardware symmetry and constraints `(6)` (`hardware symmetry constraints`, `content.tex` lines
  829–836): `AreSimilarNodes`, `IsNonSimilarSet`, `IsMaximalNonSimilarSet`,
  `isMaximalNonSimilarSet_iff_orbit_transversal`, `exists_isMaximalNonSimilarSet`,
  `HardwareSymmetryConstraints`, `hardwareSymmetryConstraints_iff_dist`,
  `Solution.exists_mapIso_stepBijection_mem`,
  `iInf_isFeasibleZIEQ_hardwareSymmetry_eq_minSwapsAt`.
- Algorithm symmetry for `A = K_n` and constraints `(7)` (`algorithm symmetry constraints`,
  `content.tex` lines 838–844): `AlgorithmSymmetryConstraints`,
  `algorithmSymmetryConstraints_iff_dist`, `Solution.exists_mapIso_top_stepBijection_eq`,
  `iInf_isFeasibleZIEQ_algorithmSymmetry_eq_minSwapsAt`.

## Formalization Notes

None. All declarations in this module are verified under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2507_12199

open Function SimpleGraph

/-! ### Graph Symmetry and Variable-Permutation Invariance of Routing Models -/

section ModelSymmetry

/-- A simple graph `G` is **symmetric** if it admits a nontrivial automorphism `σ ≠ Iso.refl`. -/
def IsSymmetricGraph {V : Type*} (G : SimpleGraph V) : Prop :=
  ∃ σ : G ≃g G, σ ≠ SimpleGraph.Iso.refl

theorem isSymmetricGraph_def {V : Type*} (G : SimpleGraph V) :
    IsSymmetricGraph G = (∃ σ : G ≃g G, σ ≠ SimpleGraph.Iso.refl) := by rfl

@[simp, grind =]
theorem isSymmetricGraph_iff {V : Type*} {G : SimpleGraph V} :
    IsSymmetricGraph G ↔ ∃ σ : G ≃g G, σ ≠ SimpleGraph.Iso.refl := by rfl

/-- Action of bijections `σA : Q ≃ Q'` and `σH : V ≃ V'` on location variables `w^t_{pi}`. -/
def permuteW {V V' Q Q' : Type*} {T : ℕ} (σA : Q ≃ Q') (σH : V ≃ V')
    (w : Fin T → Q → V → ℤ) : Fin T → Q' → V' → ℤ :=
  fun t p' i' ↦ w t (σA.symm p') (σH.symm i')

@[simp, grind =]
theorem permuteW_apply {V V' Q Q' : Type*} {T : ℕ} (σA : Q ≃ Q') (σH : V ≃ V')
    (w : Fin T → Q → V → ℤ) (t : Fin T) (p' : Q') (i' : V') :
    permuteW σA σH w t p' i' = w t (σA.symm p') (σH.symm i') := by rfl

/-- Action of bijections `σA : Q ≃ Q'` and `σH : V ≃ V'` on routing variables `x^t_{pij}`. -/
def permuteX {V V' Q Q' : Type*} {T : ℕ} (σA : Q ≃ Q') (σH : V ≃ V')
    (x : Fin (T - 1) → Q → V → V → ℤ) : Fin (T - 1) → Q' → V' → V' → ℤ :=
  fun t p' i' j' ↦ x t (σA.symm p') (σH.symm i') (σH.symm j')

@[simp, grind =]
theorem permuteX_apply {V V' Q Q' : Type*} {T : ℕ} (σA : Q ≃ Q') (σH : V ≃ V')
    (x : Fin (T - 1) → Q → V → V → ℤ) (t : Fin (T - 1)) (p' : Q') (i' j' : V') :
    permuteX σA σH x t p' i' j' = x t (σA.symm p') (σH.symm i') (σH.symm j') := by rfl

/-- Action of a token bijection `σA : Q ≃ Q'` on aggregated connection variables `z^t_{pq}`. -/
def permuteZ {Q Q' : Type*} {T : ℕ} (σA : Q ≃ Q')
    (z : Fin T → Q → Q → ℤ) : Fin T → Q' → Q' → ℤ :=
  fun t p' q' ↦ z t (σA.symm p') (σA.symm q')

@[simp, grind =]
theorem permuteZ_apply {Q Q' : Type*} {T : ℕ} (σA : Q ≃ Q')
    (z : Fin T → Q → Q → ℤ) (t : Fin T) (p' q' : Q') :
    permuteZ σA z t p' q' = z t (σA.symm p') (σA.symm q') := by rfl

private theorem sum_directedEdges_equiv {M : Type*} [AddCommMonoid M]
    {V V' : Type*} [Fintype V] [Fintype V']
    {H : SimpleGraph V} {H' : SimpleGraph V'} (σH : H ≃g H') (f : V × V → M) :
    ∑ ij' ∈ directedEdges H', f (σH.symm ij'.1, σH.symm ij'.2) =
      ∑ ij ∈ directedEdges H, f ij := by
  refine Finset.sum_equiv (Equiv.prodCongr σH.symm.toEquiv σH.symm.toEquiv) ?_ ?_
  · intro ij'
    simp only [mem_directedEdges_iff, Equiv.prodCongr_apply]
    change H'.Adj ij'.1 ij'.2 ↔ H.Adj (σH.symm ij'.1) (σH.symm ij'.2)
    exact σH.symm.map_rel_iff.symm
  · intro _ _
    rfl

/-- Invariance of the swap-count objective under graph isomorphism `σH : H ≃g H'` and token
relabeling `σA : Q ≃ Q'`. -/
theorem networkFlowSwapCount_permuteX {V V' Q Q' : Type*}
    [Fintype V] [Fintype V'] [Fintype Q] [Fintype Q']
    {H : SimpleGraph V} {H' : SimpleGraph V'} (σA : Q ≃ Q') (σH : H ≃g H')
    (T : ℕ) (x : Fin (T - 1) → Q → V → V → ℤ) :
    networkFlowSwapCount H' T (permuteX σA σH.toEquiv x) = networkFlowSwapCount H T x := by
  rw [networkFlowSwapCount_def, networkFlowSwapCount_def]
  congr 1
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  refine Fintype.sum_equiv σA.symm _ _ fun p' ↦ ?_
  exact sum_directedEdges_equiv σH fun ij ↦ (x t (σA.symm p') ij.1 ij.2).toNat

/-- Invariance of `IsFeasibleFlowBackbone` under `σH : H ≃g H'` and `σA : Q ≃ Q'`. -/
theorem IsFeasibleFlowBackbone.permute {V V' Q Q' : Type*}
    [Fintype V] [DecidableEq V] [Fintype V'] [DecidableEq V'] [Fintype Q] [Fintype Q']
    {H : SimpleGraph V} [DecidableRel H.Adj] {H' : SimpleGraph V'} [DecidableRel H'.Adj]
    {T : ℕ} {w : Fin T → Q → V → ℤ} {x : Fin (T - 1) → Q → V → V → ℤ}
    (σA : Q ≃ Q') (σH : H ≃g H') (hb : IsFeasibleFlowBackbone H T w x) :
    IsFeasibleFlowBackbone H' T (permuteW σA σH.toEquiv w) (permuteX σA σH.toEquiv x) := by
  rcases isFeasibleFlowBackbone_iff.mp hb with
    ⟨hw_col, hw_row, hx_out, hx_in, hx_cyc, hw_bin, hx_bin, hx_zero⟩
  refine isFeasibleFlowBackbone_iff.mpr ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro t i'
    exact (Fintype.sum_equiv σA.symm _ _ fun _ ↦ rfl).trans (hw_col t (σH.symm i'))
  · intro t p'
    exact (Fintype.sum_equiv σH.symm.toEquiv _ _ fun _ ↦ rfl).trans (hw_row t (σA.symm p'))
  · intro t p' i'
    refine (Finset.sum_equiv σH.symm.toEquiv ?_ fun _ _ ↦ rfl).trans
      (hx_out t (σA.symm p') (σH.symm i'))
    intro j'
    simp only [mem_closedNeighbors_iff]
    change j' = i' ∨ H'.Adj i' j' ↔ σH.symm j' = σH.symm i' ∨ H.Adj (σH.symm i') (σH.symm j')
    exact or_congr σH.symm.injective.eq_iff.symm σH.symm.map_rel_iff.symm
  · intro t p' i'
    refine (Finset.sum_equiv σH.symm.toEquiv ?_ fun _ _ ↦ rfl).trans
      (hx_in t (σA.symm p') (σH.symm i'))
    intro j'
    simp only [mem_closedNeighbors_iff]
    change j' = i' ∨ H'.Adj i' j' ↔ σH.symm j' = σH.symm i' ∨ H.Adj (σH.symm i') (σH.symm j')
    exact or_congr σH.symm.injective.eq_iff.symm σH.symm.map_rel_iff.symm
  · intro t i' j' hadj'
    have h1 : ∑ p' : Q', x t (σA.symm p') (σH.symm i') (σH.symm j') =
        ∑ p : Q, x t p (σH.symm i') (σH.symm j') :=
      Fintype.sum_equiv σA.symm _ _ fun _ ↦ rfl
    have h2 : ∑ p' : Q', x t (σA.symm p') (σH.symm j') (σH.symm i') =
        ∑ p : Q, x t p (σH.symm j') (σH.symm i') :=
      Fintype.sum_equiv σA.symm _ _ fun _ ↦ rfl
    exact h1.trans ((hx_cyc t _ _ (σH.symm.map_rel_iff.mpr hadj')).trans h2.symm)
  · intro t p' i'
    exact hw_bin t (σA.symm p') (σH.symm i')
  · intro t p' i' j' hj'
    refine hx_bin t (σA.symm p') (σH.symm i') (σH.symm j') ?_
    rw [mem_closedNeighbors_iff] at hj' ⊢
    exact hj'.imp (congrArg σH.symm) σH.symm.map_rel_iff.mpr
  · intro t p' i' j' ⟨hne', hnot'⟩
    exact hx_zero t (σA.symm p') (σH.symm i') (σH.symm j')
      ⟨σH.symm.injective.ne hne', fun hadj ↦ hnot' (σH.symm.map_rel_iff.mp hadj)⟩

/-- Invariance of `IsFeasibleNetworkFlow` under isomorphisms `σA : A ≃g A'` and `σH : H ≃g H'`. -/
theorem IsFeasibleNetworkFlow.permute {V V' Q Q' : Type*}
    [Fintype V] [DecidableEq V] [Fintype V'] [DecidableEq V'] [Fintype Q] [Fintype Q']
    {H : SimpleGraph V} [DecidableRel H.Adj] {H' : SimpleGraph V'} [DecidableRel H'.Adj]
    {A : SimpleGraph Q} {A' : SimpleGraph Q'} {T : ℕ}
    {w : Fin T → Q → V → ℤ} {x : Fin (T - 1) → Q → V → V → ℤ}
    (σA : A ≃g A') (σH : H ≃g H') (h : IsFeasibleNetworkFlow H A T w x) :
    IsFeasibleNetworkFlow H' A' T
      (permuteW σA.toEquiv σH.toEquiv w) (permuteX σA.toEquiv σH.toEquiv x) := by
  rcases isFeasibleNetworkFlow_iff.mp h with ⟨hb, hgate⟩
  refine isFeasibleNetworkFlow_iff.mpr ⟨hb.permute σA.toEquiv σH, fun p' q' hpq' ↦ ?_⟩
  have hsum : (∑ t : Fin T, ∑ ij' ∈ directedEdges H',
      permuteW σA.toEquiv σH.toEquiv w t p' ij'.1 *
        permuteW σA.toEquiv σH.toEquiv w t q' ij'.2) =
      ∑ t : Fin T, ∑ ij ∈ directedEdges H,
        w t (σA.symm p') ij.1 * w t (σA.symm q') ij.2 :=
    Finset.sum_congr rfl fun t _ ↦
      sum_directedEdges_equiv σH fun ij ↦ w t (σA.symm p') ij.1 * w t (σA.symm q') ij.2
  rw [hsum]
  exact hgate _ _ (σA.symm.map_rel_iff.mpr hpq')

/-- Invariance of `IsFeasibleZEQ` under isomorphisms `σA : A ≃g A'` and `σH : H ≃g H'`. -/
theorem IsFeasibleZEQ.permute {V V' Q Q' : Type*}
    [Fintype V] [DecidableEq V] [Fintype V'] [DecidableEq V'] [Fintype Q] [Fintype Q']
    {H : SimpleGraph V} [DecidableRel H.Adj] {H' : SimpleGraph V'} [DecidableRel H'.Adj]
    {A : SimpleGraph Q} {A' : SimpleGraph Q'} {T : ℕ}
    {w : Fin T → Q → V → ℤ} {x : Fin (T - 1) → Q → V → V → ℤ} {z : Fin T → Q → Q → ℤ}
    (σA : A ≃g A') (σH : H ≃g H') (h : IsFeasibleZEQ H A T w x z) :
    IsFeasibleZEQ H' A' T (permuteW σA.toEquiv σH.toEquiv w)
      (permuteX σA.toEquiv σH.toEquiv x) (permuteZ σA.toEquiv z) := by
  rcases isFeasibleZEQ_iff.mp h with ⟨hb, hgate, _, _, _, _, _⟩
  refine isFeasibleZEQ_of_backbone_of_eq_bilinear (hb.permute σA.toEquiv σH)
    (fun p' q' hpq' ↦ hgate _ _ (σA.symm.map_rel_iff.mpr hpq')) fun t p' q' hpq' ↦ ?_
  have hsum := sum_directedEdges_equiv σH fun ij ↦ w t (σA.symm p') ij.1 * w t (σA.symm q') ij.2
  exact (h.z_eq_bilinear (t := t) (σA.symm.map_rel_iff.mpr hpq')).trans hsum.symm

/-- Invariance of `IsFeasibleZIEQ` under isomorphisms `σA : A ≃g A'` and `σH : H ≃g H'`. -/
theorem IsFeasibleZIEQ.permute {V V' Q Q' : Type*}
    [Fintype V] [DecidableEq V] [Fintype V'] [DecidableEq V'] [Fintype Q] [Fintype Q']
    {H : SimpleGraph V} [DecidableRel H.Adj] {H' : SimpleGraph V'} [DecidableRel H'.Adj]
    {A : SimpleGraph Q} {A' : SimpleGraph Q'} {T : ℕ}
    {w : Fin T → Q → V → ℤ} {x : Fin (T - 1) → Q → V → V → ℤ} {z : Fin T → Q → Q → ℤ}
    (σA : A ≃g A') (σH : H ≃g H') (h : IsFeasibleZIEQ H A T w x z) :
    IsFeasibleZIEQ H' A' T (permuteW σA.toEquiv σH.toEquiv w)
      (permuteX σA.toEquiv σH.toEquiv x) (permuteZ σA.toEquiv z) := by
  rcases isFeasibleZIEQ_iff.mp h with ⟨hb, hgate, _, _, hzbin⟩
  refine isFeasibleZIEQ_of_backbone_of_le_bilinear (hb.permute σA.toEquiv σH)
    (fun p' q' hpq' ↦ hgate _ _ (σA.symm.map_rel_iff.mpr hpq'))
    (fun t p' q' hpq' ↦ hzbin t _ _ (σA.symm.map_rel_iff.mpr hpq'))
    fun t p' q' hpq' ↦ ?_
  have hsum := sum_directedEdges_equiv σH fun ij ↦ w t (σA.symm p') ij.1 * w t (σA.symm q') ij.2
  exact (h.z_le_bilinear (t := t) (σA.symm.map_rel_iff.mpr hpq')).trans_eq hsum.symm

end ModelSymmetry

/-! ### Node Similarity, Maximal Non-Similar Sets, and Step-Lipschitz Distance -/

section SimilarityAndLipschitz

/-- Two hardware nodes `i` and `j` are **similar** in `H` if an automorphism of `H` maps `i` to
`j`. -/
def AreSimilarNodes {V : Type*} (H : SimpleGraph V) (i j : V) : Prop :=
  ∃ σ : H ≃g H, σ i = j

theorem areSimilarNodes_def {V : Type*} (H : SimpleGraph V) (i j : V) :
    AreSimilarNodes H i j = (∃ σ : H ≃g H, σ i = j) := by rfl

@[simp, grind =]
theorem areSimilarNodes_iff {V : Type*} {H : SimpleGraph V} {i j : V} :
    AreSimilarNodes H i j ↔ ∃ σ : H ≃g H, σ i = j := by rfl

theorem AreSimilarNodes.refl {V : Type*} (H : SimpleGraph V) (i : V) :
    AreSimilarNodes H i i :=
  ⟨SimpleGraph.Iso.refl, rfl⟩

theorem AreSimilarNodes.symm {V : Type*} {H : SimpleGraph V} {i j : V}
    (h : AreSimilarNodes H i j) : AreSimilarNodes H j i := by
  obtain ⟨σ, rfl⟩ := h
  exact ⟨σ.symm, σ.symm_apply_apply i⟩

theorem AreSimilarNodes.trans {V : Type*} {H : SimpleGraph V} {i j k : V}
    (hij : AreSimilarNodes H i j) (hjk : AreSimilarNodes H j k) :
    AreSimilarNodes H i k := by
  obtain ⟨σ₁, rfl⟩ := hij
  obtain ⟨σ₂, rfl⟩ := hjk
  refine ⟨{ toEquiv := σ₁.toEquiv.trans σ₂.toEquiv, map_rel_iff' := fun {a b} ↦ ?_ }, rfl⟩
  exact σ₂.map_rel_iff.trans σ₁.map_rel_iff

/-- A finite set `K : Finset V` consists of pairwise non-similar nodes of `H`. -/
def IsNonSimilarSet {V : Type*} (H : SimpleGraph V) (K : Finset V) : Prop :=
  (K : Set V).Pairwise fun i j ↦ ¬ AreSimilarNodes H i j

theorem isNonSimilarSet_def {V : Type*} (H : SimpleGraph V) (K : Finset V) :
    IsNonSimilarSet H K = ((K : Set V).Pairwise fun i j ↦ ¬ AreSimilarNodes H i j) := by rfl

@[simp, grind =]
theorem isNonSimilarSet_iff {V : Type*} {H : SimpleGraph V} {K : Finset V} :
    IsNonSimilarSet H K ↔ (K : Set V).Pairwise fun i j ↦ ¬ AreSimilarNodes H i j := by rfl

/-- An inclusion-maximal finite set `K` of pairwise non-similar nodes of `H`. -/
def IsMaximalNonSimilarSet {V : Type*} (H : SimpleGraph V) (K : Finset V) : Prop :=
  IsNonSimilarSet H K ∧ ∀ K' : Finset V, IsNonSimilarSet H K' → K ⊆ K' → K = K'

theorem isMaximalNonSimilarSet_def {V : Type*}
    (H : SimpleGraph V) (K : Finset V) :
    IsMaximalNonSimilarSet H K =
      (IsNonSimilarSet H K ∧ ∀ K' : Finset V, IsNonSimilarSet H K' → K ⊆ K' → K = K') := by rfl

@[simp, grind =]
theorem isMaximalNonSimilarSet_iff {V : Type*}
    {H : SimpleGraph V} {K : Finset V} :
    IsMaximalNonSimilarSet H K ↔
      IsNonSimilarSet H K ∧ ∀ K' : Finset V, IsNonSimilarSet H K' → K ⊆ K' → K = K' := by rfl

/-- Characterization of inclusion-maximal non-similar sets as automorphism-orbit transversals: `K`
is maximal pairwise non-similar if and only if `K` is pairwise non-similar and every node `v : V`
is similar to some `i ∈ K`. -/
theorem isMaximalNonSimilarSet_iff_orbit_transversal {V : Type*}
    {H : SimpleGraph V} {K : Finset V} :
    IsMaximalNonSimilarSet H K ↔
      IsNonSimilarSet H K ∧ ∀ v : V, ∃ i ∈ K, AreSimilarNodes H v i := by
  classical
  constructor
  · rintro ⟨hK, hmax⟩
    refine ⟨hK, fun v ↦ ?_⟩
    by_contra hnone
    push Not at hnone
    have hv_not : v ∉ K := fun hv ↦ hnone v hv (AreSimilarNodes.refl H v)
    have hins : IsNonSimilarSet H (insert v K) := by
      intro x hx y hy hne
      rcases Finset.mem_insert.mp (Finset.mem_coe.mp hx) with rfl | hxK <;>
        rcases Finset.mem_insert.mp (Finset.mem_coe.mp hy) with rfl | hyK
      · exact absurd rfl hne
      · exact hnone y hyK
      · exact fun hxy ↦ hnone x hxK hxy.symm
      · exact hK hxK hyK hne
    have heq := hmax (insert v K) hins (Finset.subset_insert v K)
    exact hv_not (heq.symm ▸ Finset.mem_insert_self v K)
  · rintro ⟨hK, horb⟩
    refine ⟨hK, fun K' hK' hsub ↦ Finset.Subset.antisymm hsub fun v hv ↦ ?_⟩
    obtain ⟨i, hiK, hvi⟩ := horb v
    by_cases hveq : v = i
    · exact hveq ▸ hiK
    · exact False.elim (hK' hv (hsub hiK) hveq hvi)

private theorem exists_maximal_extension {V : Type*} [Fintype V] (H : SimpleGraph V) :
    ∀ (r : ℕ) (K : Finset V), Fintype.card V - K.card ≤ r → IsNonSimilarSet H K →
      ∃ K' : Finset V, K ⊆ K' ∧ IsMaximalNonSimilarSet H K'
  | 0, K, hr, hK => by
    refine ⟨K, Finset.Subset.rfl, hK, fun K' _ hsub ↦ Finset.eq_of_subset_of_card_le hsub ?_⟩
    have hle := Finset.card_le_univ K'
    omega
  | r + 1, K, hr, hK => by
    by_cases hmax : ∀ K' : Finset V, IsNonSimilarSet H K' → K ⊆ K' → K = K'
    · exact ⟨K, Finset.Subset.rfl, hK, hmax⟩
    · push Not at hmax
      obtain ⟨K₁, hK₁, hsub₁, hne₁⟩ := hmax
      have hlt : K.card < K₁.card :=
        Finset.card_lt_card (ssubset_iff_subset_ne.mpr ⟨hsub₁, hne₁⟩)
      have hle_univ : K₁.card ≤ Fintype.card V := Finset.card_le_univ K₁
      obtain ⟨K', hsub', hmax'⟩ :=
        exists_maximal_extension H r K₁ (by omega) hK₁
      exact ⟨K', hsub₁.trans hsub', hmax'⟩

/-- Every finite simple graph `H` admits an inclusion-maximal set of non-similar nodes. -/
theorem exists_isMaximalNonSimilarSet {V : Type*} [Finite V] (H : SimpleGraph V) :
    ∃ K : Finset V, IsMaximalNonSimilarSet H K := by
  cases nonempty_fintype V
  obtain ⟨K, _, hK⟩ :=
    exists_maximal_extension H (Fintype.card V) ∅ (by simp) (by simp [IsNonSimilarSet])
  exact ⟨K, hK⟩

/-- Each swap step moves every token by extended graph distance at most `1`. -/
theorem edist_stepBijection_succ_le {V Q : Type*} {H : SimpleGraph V} {A : SimpleGraph Q}
    (S : Solution H A) (u : ℕ) (p : Q) :
    H.edist (stepBijection S.init S.matchings u p)
      (stepBijection S.init S.matchings (u + 1) p) ≤ 1 := by
  by_cases hlt : u < S.matchings.length
  · rw [stepBijection_succ_of_lt _ _ hlt, Equiv.trans_apply, edist_le_one_iff_adj_or_eq]
    have hM : IsMatchingSet H S.matchings[u] := S.isMatching _ (List.getElem_mem _)
    set v := stepBijection S.init S.matchings u p
    by_cases hex : ∃ w, s(v, w) ∈ S.matchings[u]
    · obtain ⟨w, hvw⟩ := hex
      rw [matchingPerm_apply_of_mem hM hvw]
      exact Or.inl (hM.adj_of_mem hvw)
    · push Not at hex
      rw [matchingPerm_apply_of_not_mem hM hex]
      exact Or.inr rfl
  · have hge : S.matchings.length ≤ u := Nat.not_lt.mp hlt
    rw [stepBijection_of_length_le _ _ hge,
      stepBijection_of_length_le _ _ (Nat.le_succ_of_le hge)]
    simp

private theorem edist_stepBijection_add_le {V Q : Type*} {H : SimpleGraph V} {A : SimpleGraph Q}
    (S : Solution H A) (u d : ℕ) (p : Q) :
    H.edist (stepBijection S.init S.matchings u p)
      (stepBijection S.init S.matchings (u + d) p) ≤ (d : ℕ∞) := by
  induction d with
  | zero => simp
  | succ d' ih =>
    calc H.edist (stepBijection S.init S.matchings u p)
          (stepBijection S.init S.matchings (u + (d' + 1)) p)
        ≤ H.edist (stepBijection S.init S.matchings u p)
            (stepBijection S.init S.matchings (u + d') p) +
          H.edist (stepBijection S.init S.matchings (u + d') p)
            (stepBijection S.init S.matchings (u + d' + 1) p) := by
              rw [← Nat.add_assoc]; exact H.edist_triangle
      _ ≤ (d' : ℕ∞) + 1 := add_le_add ih (edist_stepBijection_succ_le S (u + d') p)
      _ = ((d' + 1 : ℕ) : ℕ∞) := by push_cast; rfl

/-- **Step-Lipschitz Bound**: between any steps `u` and `v`, every token `p` moves by extended
graph distance at most `((u : ℤ) - (v : ℤ)).natAbs = |u - v|`. -/
theorem edist_stepBijection_le_natAbs {V Q : Type*} {H : SimpleGraph V} {A : SimpleGraph Q}
    (S : Solution H A) (u v : ℕ) (p : Q) :
    H.edist (stepBijection S.init S.matchings u p)
      (stepBijection S.init S.matchings v p) ≤ (((u : ℤ) - (v : ℤ)).natAbs : ℕ∞) := by
  rcases le_total u v with huv | hvu
  · have habs : ((u : ℤ) - (v : ℤ)).natAbs = v - u := by omega
    rw [habs]
    simpa [Nat.add_sub_of_le huv] using edist_stepBijection_add_le S u (v - u) p
  · have habs : ((u : ℤ) - (v : ℤ)).natAbs = u - v := by omega
    rw [H.edist_comm, habs]
    simpa [Nat.add_sub_of_le hvu] using edist_stepBijection_add_le S v (u - v) p

/-- Zero-based index `(max 1 (T / 2)) - 1 : Fin T` corresponding to the 1-based anchor step
`k = max{1, ⌊T / 2⌋} ∈ [T]` from Section 4.5. -/
def symmetryAnchorStep {T : ℕ} (hT : 1 ≤ T) : Fin T :=
  ⟨max 1 (T / 2) - 1, by omega⟩

theorem symmetryAnchorStep_val {T : ℕ} (hT : 1 ≤ T) :
    (symmetryAnchorStep hT).1 = max 1 (T / 2) - 1 := by rfl

end SimilarityAndLipschitz

/-! ### Hardware Symmetry Breaking Constraints (Eq. (6)) -/

section HardwareSymmetry

/-- Hardware symmetry-breaking constraints (Eq. (6)): at anchor step `k` token `p` lies in `K`, and
at every step `t` token `p` avoids every node `j` whose extended distance from every `i ∈ K` is at
least `1 + |k - t|`. -/
def HardwareSymmetryConstraints {V Q : Type*} (H : SimpleGraph V) {T : ℕ}
    (K : Finset V) (k : Fin T) (p : Q) (w : Fin T → Q → V → ℤ) : Prop :=
  (∑ i ∈ K, w k p i = 1) ∧
    ∀ (t : Fin T) (j : V),
      (∀ i ∈ K, ((1 + ((k.1 : ℤ) - (t.1 : ℤ)).natAbs : ℕ) : ℕ∞) ≤ H.edist i j) → w t p j = 0

theorem hardwareSymmetryConstraints_def {V Q : Type*} (H : SimpleGraph V) {T : ℕ}
    (K : Finset V) (k : Fin T) (p : Q) (w : Fin T → Q → V → ℤ) :
    HardwareSymmetryConstraints H K k p w =
      ((∑ i ∈ K, w k p i = 1) ∧
        ∀ (t : Fin T) (j : V),
          (∀ i ∈ K, ((1 + ((k.1 : ℤ) - (t.1 : ℤ)).natAbs : ℕ) : ℕ∞) ≤ H.edist i j) →
            w t p j = 0) := by rfl

@[simp, grind =]
theorem hardwareSymmetryConstraints_iff {V Q : Type*} {H : SimpleGraph V} {T : ℕ}
    {K : Finset V} {k : Fin T} {p : Q} {w : Fin T → Q → V → ℤ} :
    HardwareSymmetryConstraints H K k p w ↔
      (∑ i ∈ K, w k p i = 1) ∧
        ∀ (t : Fin T) (j : V),
          (∀ i ∈ K, ((1 + ((k.1 : ℤ) - (t.1 : ℤ)).natAbs : ℕ) : ℕ∞) ≤ H.edist i j) →
            w t p j = 0 := by rfl

/-- On any connected hardware graph `H`, `HardwareSymmetryConstraints` coincides with the integer
graph-distance condition `∀ i ∈ K, 1 + |k - t| ≤ H.dist i j`. -/
theorem hardwareSymmetryConstraints_iff_dist {V Q : Type*} {H : SimpleGraph V} (hConn : H.Connected)
    {T : ℕ} {K : Finset V} {k : Fin T} {p : Q} {w : Fin T → Q → V → ℤ} :
    HardwareSymmetryConstraints H K k p w ↔
      (∑ i ∈ K, w k p i = 1) ∧
        ∀ (t : Fin T) (j : V),
          (∀ i ∈ K, 1 + ((k.1 : ℤ) - (t.1 : ℤ)).natAbs ≤ H.dist i j) → w t p j = 0 := by
  rw [hardwareSymmetryConstraints_iff]
  refine and_congr_right fun _ ↦ forall₂_congr fun t j ↦ imp_congr_left ?_
  refine forall₂_congr fun i _ ↦ ?_
  rw [← (hConn i j).coe_dist_eq_edist, Nat.cast_le]

/-- Every TMP solution `S` can be mapped via a hardware automorphism `σ : H ≃g H` to a solution
`S'` with identical step and swap counts placing token `p` inside `K` at step `k`. -/
theorem Solution.exists_mapIso_stepBijection_mem {V Q : Type*}
    {H : SimpleGraph V} {A : SimpleGraph Q}
    (S : Solution H A) {K : Finset V} (hK : IsMaximalNonSimilarSet H K) (k : ℕ) (p : Q) :
    ∃ σ : H ≃g H,
      (S.mapIso σ SimpleGraph.Iso.refl).numSteps = S.numSteps ∧
      (S.mapIso σ SimpleGraph.Iso.refl).numSwaps = S.numSwaps ∧
      stepBijection (S.mapIso σ SimpleGraph.Iso.refl).init
        (S.mapIso σ SimpleGraph.Iso.refl).matchings k p ∈ K := by
  obtain ⟨i, hiK, σ, hσ⟩ :=
    (isMaximalNonSimilarSet_iff_orbit_transversal.mp hK).2 (stepBijection S.init S.matchings k p)
  refine ⟨σ, S.numSteps_mapIso σ SimpleGraph.Iso.refl,
    S.numSwaps_mapIso σ SimpleGraph.Iso.refl, ?_⟩
  rw [S.stepBijection_mapIso]
  change σ (stepBijection S.init S.matchings k p) ∈ K
  rw [hσ]
  exact hiK

/-- Existence of a swap-optimal TMP solution placing token `p` inside `K` at step `k`. -/
theorem exists_optimal_solution_mem_nonSimilar {V Q : Type*}
    {H : SimpleGraph V} {A : SimpleGraph Q}
    (hne : Nonempty (Solution H A)) {K : Finset V} (hK : IsMaximalNonSimilarSet H K)
    (k : ℕ) (p : Q) :
    ∃ S : Solution H A,
      (S.numSwaps : ℕ∞) = minSwaps H A ∧
      stepBijection S.init S.matchings k p ∈ K := by
  obtain ⟨s, hs⟩ := ENat.ne_top_iff_exists.mp (minSwaps_ne_top_iff.mpr hne)
  obtain ⟨⟨S₀, hS₀⟩, _⟩ := minSwaps_eq_natCast_iff.mp hs.symm
  obtain ⟨σ, _, hswaps, hmem⟩ := S₀.exists_mapIso_stepBijection_mem hK k p
  exact ⟨S₀.mapIso σ SimpleGraph.Iso.refl, by rw [hswaps, hS₀, hs], hmem⟩

private theorem hardwareSymmetryConstraints_of_stepBijection_mem {V Q : Type*} [DecidableEq V]
    {H : SimpleGraph V} {A : SimpleGraph Q} {T : ℕ} {S : Solution H A}
    {K : Finset V} {k : Fin T} {p : Q} {w : Fin T → Q → V → ℤ}
    (hw : ∀ (t : Fin T) (q : Q) (i : V),
      w t q i = if stepBijection S.init S.matchings t.1 q = i then 1 else 0)
    (hmem : stepBijection S.init S.matchings k.1 p ∈ K) :
    HardwareSymmetryConstraints H K k p w := by
  refine ⟨?_, fun t j hdist ↦ ?_⟩
  · have hcongr : ∑ i ∈ K, w k p i =
        ∑ i ∈ K, if i = stepBijection S.init S.matchings k.1 p then (1 : ℤ) else 0 := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hw]
      by_cases hi : stepBijection S.init S.matchings k.1 p = i
      · subst hi; simp
      · have hne : i ≠ stepBijection S.init S.matchings k.1 p := Ne.symm hi
        simp [hi, hne]
    rw [hcongr, Finset.sum_ite_eq', ite_eq_left hmem]
  · rw [hw]
    refine ite_eq_right fun htj ↦ ?_
    have hlow := hdist _ hmem
    have hup := edist_stepBijection_le_natAbs S k.1 t.1 p
    rw [htj] at hup
    set d := ((k.1 : ℤ) - (t.1 : ℤ)).natAbs
    exact not_le_of_gt (by exact_mod_cast Nat.lt_one_add_iff.mpr le_rfl :
      (d : ℕ∞) < ((1 + d : ℕ) : ℕ∞)) (hlow.trans hup)

/-- Every `S : Solution H A` with `S.numSteps = T - 1` (`1 ≤ T`) admits a feasible network-flow
realization `(w, x)` satisfying `HardwareSymmetryConstraints H K k p w` with identical swap
count. -/
theorem Solution.exists_isFeasibleNetworkFlow_hardwareSymmetry {V Q : Type*}
    [Fintype V] [DecidableEq V] [Fintype Q]
    {H : SimpleGraph V} [DecidableRel H.Adj] {A : SimpleGraph Q}
    (S : Solution H A) {T : ℕ} (hT : 1 ≤ T) (hsteps : S.numSteps = T - 1)
    {K : Finset V} (hK : IsMaximalNonSimilarSet H K) (k : Fin T) (p : Q) :
    ∃ (w : Fin T → Q → V → ℤ) (x : Fin (T - 1) → Q → V → V → ℤ),
      IsFeasibleNetworkFlow H A T w x ∧
      HardwareSymmetryConstraints H K k p w ∧
      networkFlowSwapCount H T x = S.numSwaps := by
  obtain ⟨σ, hst', hsw', hmem'⟩ := S.exists_mapIso_stepBijection_mem hK k.1 p
  let S' := S.mapIso σ SimpleGraph.Iso.refl
  obtain ⟨w, x, hnf, hxcnt, hw, _⟩ :=
    S'.exists_isFeasibleNetworkFlow_spec hT (hst'.trans hsteps)
  exact ⟨w, x, hnf, hardwareSymmetryConstraints_of_stepBijection_mem hw hmem',
    hxcnt.trans hsw'⟩

/-- Adding `HardwareSymmetryConstraints H K k p` to `IsFeasibleNetworkFlow H A T` preserves the
exact optimal value `minSwapsAt H A (T - 1)` for every `k : Fin T` and `p : Q`. -/
theorem iInf_networkFlow_hardwareSymmetry_eq_minSwapsAt {V Q : Type*}
    [Fintype V] [DecidableEq V] [Fintype Q]
    (H : SimpleGraph V) [DecidableRel H.Adj] (A : SimpleGraph Q) {T : ℕ} (hT : 1 ≤ T)
    {K : Finset V} (hK : IsMaximalNonSimilarSet H K) (k : Fin T) (p : Q) :
    (⨅ wx : {wx : (Fin T → Q → V → ℤ) × (Fin (T - 1) → Q → V → V → ℤ) //
        IsFeasibleNetworkFlow H A T wx.1 wx.2 ∧ HardwareSymmetryConstraints H K k p wx.1},
      (networkFlowSwapCount H T wx.1.2 : ℕ∞)) = minSwapsAt H A (T - 1) := by
  apply le_antisymm
  · rw [minSwapsAt_def]
    refine le_iInf₂ fun S hsteps ↦ ?_
    obtain ⟨w, x, hnf, hsym, hswaps⟩ :=
      S.exists_isFeasibleNetworkFlow_hardwareSymmetry hT hsteps hK k p
    exact (iInf_le (fun wx : {wx : (Fin T → Q → V → ℤ) × (Fin (T - 1) → Q → V → V → ℤ) //
        IsFeasibleNetworkFlow H A T wx.1 wx.2 ∧ HardwareSymmetryConstraints H K k p wx.1} ↦
      (networkFlowSwapCount H T wx.1.2 : ℕ∞)) ⟨(w, x), hnf, hsym⟩).trans_eq
      (congrArg Nat.cast hswaps)
  · rw [← iInf_networkFlowSwapCount_eq_minSwapsAt H A hT]
    refine le_iInf fun wx ↦ ?_
    exact iInf_le (fun wx₀ : {wx₀ : (Fin T → Q → V → ℤ) × (Fin (T - 1) → Q → V → V → ℤ) //
        IsFeasibleNetworkFlow H A T wx₀.1 wx₀.2} ↦
      (networkFlowSwapCount H T wx₀.1.2 : ℕ∞)) ⟨wx.1, wx.2.1⟩

private theorem iInf_aux_symmetry_eq_networkFlow {V Q Aux : Type*}
    [Fintype V] [DecidableEq V] [Fintype Q]
    (H : SimpleGraph V) [DecidableRel H.Adj] (A : SimpleGraph Q) {T : ℕ}
    (P : (Fin T → Q → V → ℤ) → (Fin (T - 1) → Q → V → V → ℤ) → Aux → Prop)
    (Sym : (Fin T → Q → V → ℤ) → Prop)
    (hiff : ∀ w x, (∃ a, P w x a) ↔ IsFeasibleNetworkFlow H A T w x) :
    (⨅ wxa : {wxa : (Fin T → Q → V → ℤ) × (Fin (T - 1) → Q → V → V → ℤ) × Aux //
        P wxa.1 wxa.2.1 wxa.2.2 ∧ Sym wxa.1},
      (networkFlowSwapCount H T wxa.1.2.1 : ℕ∞)) =
    (⨅ wx : {wx : (Fin T → Q → V → ℤ) × (Fin (T - 1) → Q → V → V → ℤ) //
        IsFeasibleNetworkFlow H A T wx.1 wx.2 ∧ Sym wx.1},
      (networkFlowSwapCount H T wx.1.2 : ℕ∞)) := by
  apply le_antisymm
  · refine le_iInf fun wx ↦ ?_
    obtain ⟨a, ha⟩ := (hiff wx.1.1 wx.1.2).mpr wx.2.1
    exact iInf_le (fun wxa : {wxa : (Fin T → Q → V → ℤ) × (Fin (T - 1) → Q → V → V → ℤ) × Aux //
        P wxa.1 wxa.2.1 wxa.2.2 ∧ Sym wxa.1} ↦
      (networkFlowSwapCount H T wxa.1.2.1 : ℕ∞)) ⟨(wx.1.1, wx.1.2, a), ha, wx.2.2⟩
  · refine le_iInf fun wxa ↦ ?_
    exact iInf_le (fun wx : {wx : (Fin T → Q → V → ℤ) × (Fin (T - 1) → Q → V → V → ℤ) //
        IsFeasibleNetworkFlow H A T wx.1 wx.2 ∧ Sym wx.1} ↦
      (networkFlowSwapCount H T wx.1.2 : ℕ∞))
      ⟨(wxa.1.1, wxa.1.2.1), (hiff wxa.1.1 wxa.1.2.1).mp ⟨wxa.1.2.2, wxa.2.1⟩, wxa.2.2⟩

/-- Adding `HardwareSymmetryConstraints H K k p` to `IsFeasibleYEQ` preserves the optimal value
`minSwapsAt H A (T - 1)`. -/
theorem iInf_isFeasibleYEQ_hardwareSymmetry_eq_minSwapsAt {V Q : Type*}
    [Fintype V] [DecidableEq V] [Fintype Q]
    (H : SimpleGraph V) [DecidableRel H.Adj] (A : SimpleGraph Q) {T : ℕ} (hT : 1 ≤ T)
    {K : Finset V} (hK : IsMaximalNonSimilarSet H K) (k : Fin T) (p : Q) :
    (⨅ wxy : {wxy : (Fin T → Q → V → ℤ) × (Fin (T - 1) → Q → V → V → ℤ) ×
        (Fin T → Q → Q → V → V → ℤ) //
        IsFeasibleYEQ H A T wxy.1 wxy.2.1 wxy.2.2 ∧ HardwareSymmetryConstraints H K k p wxy.1},
      (networkFlowSwapCount H T wxy.1.2.1 : ℕ∞)) = minSwapsAt H A (T - 1) :=
  (iInf_aux_symmetry_eq_networkFlow H A (IsFeasibleYEQ H A T)
    (HardwareSymmetryConstraints H K k p)
    (exists_isFeasibleYEQ_iff_isFeasibleNetworkFlow H A T)).trans
    (iInf_networkFlow_hardwareSymmetry_eq_minSwapsAt H A hT hK k p)

/-- Adding `HardwareSymmetryConstraints H K k p` to `IsFeasibleYIEQ` preserves the optimal value
`minSwapsAt H A (T - 1)`. -/
theorem iInf_isFeasibleYIEQ_hardwareSymmetry_eq_minSwapsAt {V Q : Type*}
    [Fintype V] [DecidableEq V] [Fintype Q]
    (H : SimpleGraph V) [DecidableRel H.Adj] (A : SimpleGraph Q) {T : ℕ} (hT : 1 ≤ T)
    {K : Finset V} (hK : IsMaximalNonSimilarSet H K) (k : Fin T) (p : Q) :
    (⨅ wxy : {wxy : (Fin T → Q → V → ℤ) × (Fin (T - 1) → Q → V → V → ℤ) ×
        (Fin T → Q → Q → V → V → ℤ) //
        IsFeasibleYIEQ H A T wxy.1 wxy.2.1 wxy.2.2 ∧ HardwareSymmetryConstraints H K k p wxy.1},
      (networkFlowSwapCount H T wxy.1.2.1 : ℕ∞)) = minSwapsAt H A (T - 1) :=
  (iInf_aux_symmetry_eq_networkFlow H A (IsFeasibleYIEQ H A T)
    (HardwareSymmetryConstraints H K k p)
    (exists_isFeasibleYIEQ_iff_isFeasibleNetworkFlow H A T)).trans
    (iInf_networkFlow_hardwareSymmetry_eq_minSwapsAt H A hT hK k p)

/-- Adding `HardwareSymmetryConstraints H K k p` to `IsFeasibleZEQ` preserves the optimal value
`minSwapsAt H A (T - 1)`. -/
theorem iInf_isFeasibleZEQ_hardwareSymmetry_eq_minSwapsAt {V Q : Type*}
    [Fintype V] [DecidableEq V] [Fintype Q]
    (H : SimpleGraph V) [DecidableRel H.Adj] (A : SimpleGraph Q) {T : ℕ} (hT : 1 ≤ T)
    {K : Finset V} (hK : IsMaximalNonSimilarSet H K) (k : Fin T) (p : Q) :
    (⨅ wxz : {wxz : (Fin T → Q → V → ℤ) × (Fin (T - 1) → Q → V → V → ℤ) ×
        (Fin T → Q → Q → ℤ) //
        IsFeasibleZEQ H A T wxz.1 wxz.2.1 wxz.2.2 ∧ HardwareSymmetryConstraints H K k p wxz.1},
      (networkFlowSwapCount H T wxz.1.2.1 : ℕ∞)) = minSwapsAt H A (T - 1) :=
  (iInf_aux_symmetry_eq_networkFlow H A (IsFeasibleZEQ H A T)
    (HardwareSymmetryConstraints H K k p)
    (exists_isFeasibleZEQ_iff_isFeasibleNetworkFlow H A T)).trans
    (iInf_networkFlow_hardwareSymmetry_eq_minSwapsAt H A hT hK k p)

/-- Adding `HardwareSymmetryConstraints H K k p` to `IsFeasibleZIEQ` (including at the anchor step
`symmetryAnchorStep hT`) preserves the optimal value `minSwapsAt H A (T - 1)`. -/
theorem iInf_isFeasibleZIEQ_hardwareSymmetry_eq_minSwapsAt {V Q : Type*}
    [Fintype V] [DecidableEq V] [Fintype Q]
    (H : SimpleGraph V) [DecidableRel H.Adj] (A : SimpleGraph Q) {T : ℕ} (hT : 1 ≤ T)
    {K : Finset V} (hK : IsMaximalNonSimilarSet H K) (k : Fin T) (p : Q) :
    (⨅ wxz : {wxz : (Fin T → Q → V → ℤ) × (Fin (T - 1) → Q → V → V → ℤ) ×
        (Fin T → Q → Q → ℤ) //
        IsFeasibleZIEQ H A T wxz.1 wxz.2.1 wxz.2.2 ∧ HardwareSymmetryConstraints H K k p wxz.1},
      (networkFlowSwapCount H T wxz.1.2.1 : ℕ∞)) = minSwapsAt H A (T - 1) :=
  (iInf_aux_symmetry_eq_networkFlow H A (IsFeasibleZIEQ H A T)
    (HardwareSymmetryConstraints H K k p)
    (exists_isFeasibleZIEQ_iff_isFeasibleNetworkFlow H A T)).trans
    (iInf_networkFlow_hardwareSymmetry_eq_minSwapsAt H A hT hK k p)

end HardwareSymmetry

/-! ### Algorithm Symmetry Breaking Constraints for `A = K_n` (Eq. (7)) -/

section AlgorithmSymmetry

/-- Algorithm symmetry-breaking constraints (Eq. (7)) for `A = K_n`: at anchor step `k` every
token `p` is fixed at `f p`, and at every step `t` token `p` avoids every node `j` whose extended
distance from `f p` is at least `1 + |k - t|`. -/
def AlgorithmSymmetryConstraints {V Q : Type*} (H : SimpleGraph V) {T : ℕ}
    (f : Q ≃ V) (k : Fin T) (w : Fin T → Q → V → ℤ) : Prop :=
  (∀ p : Q, w k p (f p) = 1) ∧
    ∀ (t : Fin T) (p : Q) (j : V),
      ((1 + ((k.1 : ℤ) - (t.1 : ℤ)).natAbs : ℕ) : ℕ∞) ≤ H.edist (f p) j → w t p j = 0

theorem algorithmSymmetryConstraints_def {V Q : Type*} (H : SimpleGraph V) {T : ℕ}
    (f : Q ≃ V) (k : Fin T) (w : Fin T → Q → V → ℤ) :
    AlgorithmSymmetryConstraints H f k w =
      ((∀ p : Q, w k p (f p) = 1) ∧
        ∀ (t : Fin T) (p : Q) (j : V),
          ((1 + ((k.1 : ℤ) - (t.1 : ℤ)).natAbs : ℕ) : ℕ∞) ≤ H.edist (f p) j →
            w t p j = 0) := by rfl

@[simp, grind =]
theorem algorithmSymmetryConstraints_iff {V Q : Type*} {H : SimpleGraph V} {T : ℕ}
    {f : Q ≃ V} {k : Fin T} {w : Fin T → Q → V → ℤ} :
    AlgorithmSymmetryConstraints H f k w ↔
      (∀ p : Q, w k p (f p) = 1) ∧
        ∀ (t : Fin T) (p : Q) (j : V),
          ((1 + ((k.1 : ℤ) - (t.1 : ℤ)).natAbs : ℕ) : ℕ∞) ≤ H.edist (f p) j →
            w t p j = 0 := by rfl

/-- On any connected hardware graph `H`, `AlgorithmSymmetryConstraints` coincides with the integer
graph-distance condition `1 + |k - t| ≤ H.dist (f p) j`. -/
theorem algorithmSymmetryConstraints_iff_dist {V Q : Type*} {H : SimpleGraph V}
    (hConn : H.Connected) {T : ℕ} {f : Q ≃ V} {k : Fin T} {w : Fin T → Q → V → ℤ} :
    AlgorithmSymmetryConstraints H f k w ↔
      (∀ p : Q, w k p (f p) = 1) ∧
        ∀ (t : Fin T) (p : Q) (j : V),
          1 + ((k.1 : ℤ) - (t.1 : ℤ)).natAbs ≤ H.dist (f p) j → w t p j = 0 := by
  rw [algorithmSymmetryConstraints_iff]
  refine and_congr_right fun _ ↦ forall₃_congr fun t p j ↦ imp_congr_left ?_
  rw [← (hConn (f p) j).coe_dist_eq_edist, Nat.cast_le]

/-- When `A = (⊤ : SimpleGraph Q)` (`K_n`), every TMP solution `S` can be mapped via an
automorphism of `⊤` to a solution `S'` with identical step and swap counts whose bijection at step
`k` equals any prescribed bijection `f : Q ≃ V`. -/
theorem Solution.exists_mapIso_top_stepBijection_eq {V Q : Type*} {H : SimpleGraph V}
    (S : Solution H (⊤ : SimpleGraph Q)) (f : Q ≃ V) (k : ℕ) :
    ∃ σA : (⊤ : SimpleGraph Q) ≃g (⊤ : SimpleGraph Q),
      (S.mapIso SimpleGraph.Iso.refl σA).numSteps = S.numSteps ∧
      (S.mapIso SimpleGraph.Iso.refl σA).numSwaps = S.numSwaps ∧
      stepBijection (S.mapIso SimpleGraph.Iso.refl σA).init
        (S.mapIso SimpleGraph.Iso.refl σA).matchings k = f := by
  let g : Q ≃ V := stepBijection S.init S.matchings k
  let σA : (⊤ : SimpleGraph Q) ≃g (⊤ : SimpleGraph Q) :=
    { toEquiv := g.trans f.symm
      map_rel_iff' := by simp }
  refine ⟨σA, S.numSteps_mapIso SimpleGraph.Iso.refl σA,
    S.numSwaps_mapIso SimpleGraph.Iso.refl σA, ?_⟩
  ext p
  rw [S.stepBijection_mapIso]
  simp [σA, g]

/-- Existence of a swap-optimal TMP solution for `(H, K_n)` realizing any prescribed bijection
`f : Q ≃ V` at step `k`. -/
theorem exists_optimal_top_solution_stepBijection_eq {V Q : Type*} {H : SimpleGraph V}
    (hne : Nonempty (Solution H (⊤ : SimpleGraph Q))) (f : Q ≃ V) (k : ℕ) :
    ∃ S : Solution H (⊤ : SimpleGraph Q),
      (S.numSwaps : ℕ∞) = minSwaps H (⊤ : SimpleGraph Q) ∧
      stepBijection S.init S.matchings k = f := by
  obtain ⟨s, hs⟩ := ENat.ne_top_iff_exists.mp (minSwaps_ne_top_iff.mpr hne)
  obtain ⟨⟨S₀, hS₀⟩, _⟩ := minSwaps_eq_natCast_iff.mp hs.symm
  obtain ⟨σA, _, hswaps, hbij⟩ := S₀.exists_mapIso_top_stepBijection_eq f k
  exact ⟨S₀.mapIso SimpleGraph.Iso.refl σA, by rw [hswaps, hS₀, hs], hbij⟩

private theorem algorithmSymmetryConstraints_of_stepBijection_eq {V Q : Type*} [DecidableEq V]
    {H : SimpleGraph V} {T : ℕ} {S : Solution H (⊤ : SimpleGraph Q)}
    {f : Q ≃ V} {k : Fin T} {w : Fin T → Q → V → ℤ}
    (hw : ∀ (t : Fin T) (p : Q) (i : V),
      w t p i = if stepBijection S.init S.matchings t.1 p = i then 1 else 0)
    (hbij : stepBijection S.init S.matchings k.1 = f) :
    AlgorithmSymmetryConstraints H f k w := by
  refine ⟨fun p ↦ by rw [hw, hbij, ite_eq_left rfl], fun t p j hdist ↦ ?_⟩
  rw [hw]
  refine ite_eq_right fun htj ↦ ?_
  have hup := edist_stepBijection_le_natAbs S k.1 t.1 p
  rw [hbij, htj] at hup
  set d := ((k.1 : ℤ) - (t.1 : ℤ)).natAbs
  exact not_le_of_gt (by exact_mod_cast Nat.lt_one_add_iff.mpr le_rfl :
    (d : ℕ∞) < ((1 + d : ℕ) : ℕ∞)) (hdist.trans hup)

/-- Every `S : Solution H (⊤ : SimpleGraph Q)` with `S.numSteps = T - 1` (`1 ≤ T`) admits a
feasible network-flow realization `(w, x)` satisfying `AlgorithmSymmetryConstraints H f k w` with
identical swap count. -/
theorem Solution.exists_isFeasibleNetworkFlow_algorithmSymmetry {V Q : Type*}
    [Fintype V] [DecidableEq V] [Fintype Q]
    {H : SimpleGraph V} [DecidableRel H.Adj]
    (S : Solution H (⊤ : SimpleGraph Q)) {T : ℕ} (hT : 1 ≤ T) (hsteps : S.numSteps = T - 1)
    (f : Q ≃ V) (k : Fin T) :
    ∃ (w : Fin T → Q → V → ℤ) (x : Fin (T - 1) → Q → V → V → ℤ),
      IsFeasibleNetworkFlow H (⊤ : SimpleGraph Q) T w x ∧
      AlgorithmSymmetryConstraints H f k w ∧
      networkFlowSwapCount H T x = S.numSwaps := by
  obtain ⟨σA, hst', hsw', hbij'⟩ := S.exists_mapIso_top_stepBijection_eq f k.1
  let S' := S.mapIso SimpleGraph.Iso.refl σA
  obtain ⟨w, x, hnf, hxcnt, hw, _⟩ :=
    S'.exists_isFeasibleNetworkFlow_spec hT (hst'.trans hsteps)
  exact ⟨w, x, hnf, algorithmSymmetryConstraints_of_stepBijection_eq hw hbij',
    hxcnt.trans hsw'⟩

/-- Adding `AlgorithmSymmetryConstraints H f k` to `IsFeasibleNetworkFlow H (⊤ : SimpleGraph Q) T`
preserves the exact optimal value `minSwapsAt H (⊤ : SimpleGraph Q) (T - 1)`. -/
theorem iInf_networkFlow_algorithmSymmetry_eq_minSwapsAt {V Q : Type*}
    [Fintype V] [DecidableEq V] [Fintype Q]
    (H : SimpleGraph V) [DecidableRel H.Adj] {T : ℕ} (hT : 1 ≤ T)
    (f : Q ≃ V) (k : Fin T) :
    (⨅ wx : {wx : (Fin T → Q → V → ℤ) × (Fin (T - 1) → Q → V → V → ℤ) //
        IsFeasibleNetworkFlow H (⊤ : SimpleGraph Q) T wx.1 wx.2 ∧
          AlgorithmSymmetryConstraints H f k wx.1},
      (networkFlowSwapCount H T wx.1.2 : ℕ∞)) =
      minSwapsAt H (⊤ : SimpleGraph Q) (T - 1) := by
  apply le_antisymm
  · rw [minSwapsAt_def]
    refine le_iInf₂ fun S hsteps ↦ ?_
    obtain ⟨w, x, hnf, hsym, hswaps⟩ :=
      S.exists_isFeasibleNetworkFlow_algorithmSymmetry hT hsteps f k
    exact (iInf_le (fun wx : {wx : (Fin T → Q → V → ℤ) × (Fin (T - 1) → Q → V → V → ℤ) //
        IsFeasibleNetworkFlow H (⊤ : SimpleGraph Q) T wx.1 wx.2 ∧
          AlgorithmSymmetryConstraints H f k wx.1} ↦
      (networkFlowSwapCount H T wx.1.2 : ℕ∞)) ⟨(w, x), hnf, hsym⟩).trans_eq
      (congrArg Nat.cast hswaps)
  · rw [← iInf_networkFlowSwapCount_eq_minSwapsAt H (⊤ : SimpleGraph Q) hT]
    refine le_iInf fun wx ↦ ?_
    exact iInf_le (fun wx₀ : {wx₀ : (Fin T → Q → V → ℤ) × (Fin (T - 1) → Q → V → V → ℤ) //
        IsFeasibleNetworkFlow H (⊤ : SimpleGraph Q) T wx₀.1 wx₀.2} ↦
      (networkFlowSwapCount H T wx₀.1.2 : ℕ∞)) ⟨wx.1, wx.2.1⟩

/-- Adding `AlgorithmSymmetryConstraints H f k` to `IsFeasibleYEQ H (⊤ : SimpleGraph Q) T`
preserves the optimal value `minSwapsAt H (⊤ : SimpleGraph Q) (T - 1)`. -/
theorem iInf_isFeasibleYEQ_algorithmSymmetry_eq_minSwapsAt {V Q : Type*}
    [Fintype V] [DecidableEq V] [Fintype Q]
    (H : SimpleGraph V) [DecidableRel H.Adj] {T : ℕ} (hT : 1 ≤ T)
    (f : Q ≃ V) (k : Fin T) :
    (⨅ wxy : {wxy : (Fin T → Q → V → ℤ) × (Fin (T - 1) → Q → V → V → ℤ) ×
        (Fin T → Q → Q → V → V → ℤ) //
        IsFeasibleYEQ H (⊤ : SimpleGraph Q) T wxy.1 wxy.2.1 wxy.2.2 ∧
          AlgorithmSymmetryConstraints H f k wxy.1},
      (networkFlowSwapCount H T wxy.1.2.1 : ℕ∞)) =
      minSwapsAt H (⊤ : SimpleGraph Q) (T - 1) :=
  (iInf_aux_symmetry_eq_networkFlow H (⊤ : SimpleGraph Q)
    (IsFeasibleYEQ H (⊤ : SimpleGraph Q) T) (AlgorithmSymmetryConstraints H f k)
    (exists_isFeasibleYEQ_iff_isFeasibleNetworkFlow H (⊤ : SimpleGraph Q) T)).trans
    (iInf_networkFlow_algorithmSymmetry_eq_minSwapsAt H hT f k)

/-- Adding `AlgorithmSymmetryConstraints H f k` to `IsFeasibleYIEQ H (⊤ : SimpleGraph Q) T`
preserves the optimal value `minSwapsAt H (⊤ : SimpleGraph Q) (T - 1)`. -/
theorem iInf_isFeasibleYIEQ_algorithmSymmetry_eq_minSwapsAt {V Q : Type*}
    [Fintype V] [DecidableEq V] [Fintype Q]
    (H : SimpleGraph V) [DecidableRel H.Adj] {T : ℕ} (hT : 1 ≤ T)
    (f : Q ≃ V) (k : Fin T) :
    (⨅ wxy : {wxy : (Fin T → Q → V → ℤ) × (Fin (T - 1) → Q → V → V → ℤ) ×
        (Fin T → Q → Q → V → V → ℤ) //
        IsFeasibleYIEQ H (⊤ : SimpleGraph Q) T wxy.1 wxy.2.1 wxy.2.2 ∧
          AlgorithmSymmetryConstraints H f k wxy.1},
      (networkFlowSwapCount H T wxy.1.2.1 : ℕ∞)) =
      minSwapsAt H (⊤ : SimpleGraph Q) (T - 1) :=
  (iInf_aux_symmetry_eq_networkFlow H (⊤ : SimpleGraph Q)
    (IsFeasibleYIEQ H (⊤ : SimpleGraph Q) T) (AlgorithmSymmetryConstraints H f k)
    (exists_isFeasibleYIEQ_iff_isFeasibleNetworkFlow H (⊤ : SimpleGraph Q) T)).trans
    (iInf_networkFlow_algorithmSymmetry_eq_minSwapsAt H hT f k)

/-- Adding `AlgorithmSymmetryConstraints H f k` to `IsFeasibleZEQ H (⊤ : SimpleGraph Q) T`
preserves the optimal value `minSwapsAt H (⊤ : SimpleGraph Q) (T - 1)`. -/
theorem iInf_isFeasibleZEQ_algorithmSymmetry_eq_minSwapsAt {V Q : Type*}
    [Fintype V] [DecidableEq V] [Fintype Q]
    (H : SimpleGraph V) [DecidableRel H.Adj] {T : ℕ} (hT : 1 ≤ T)
    (f : Q ≃ V) (k : Fin T) :
    (⨅ wxz : {wxz : (Fin T → Q → V → ℤ) × (Fin (T - 1) → Q → V → V → ℤ) ×
        (Fin T → Q → Q → ℤ) //
        IsFeasibleZEQ H (⊤ : SimpleGraph Q) T wxz.1 wxz.2.1 wxz.2.2 ∧
          AlgorithmSymmetryConstraints H f k wxz.1},
      (networkFlowSwapCount H T wxz.1.2.1 : ℕ∞)) =
      minSwapsAt H (⊤ : SimpleGraph Q) (T - 1) :=
  (iInf_aux_symmetry_eq_networkFlow H (⊤ : SimpleGraph Q)
    (IsFeasibleZEQ H (⊤ : SimpleGraph Q) T) (AlgorithmSymmetryConstraints H f k)
    (exists_isFeasibleZEQ_iff_isFeasibleNetworkFlow H (⊤ : SimpleGraph Q) T)).trans
    (iInf_networkFlow_algorithmSymmetry_eq_minSwapsAt H hT f k)

/-- Adding `AlgorithmSymmetryConstraints H f k` to `IsFeasibleZIEQ H (⊤ : SimpleGraph Q) T`
(including at `symmetryAnchorStep hT`) preserves the optimal value
`minSwapsAt H (⊤ : SimpleGraph Q) (T - 1)`. -/
theorem iInf_isFeasibleZIEQ_algorithmSymmetry_eq_minSwapsAt {V Q : Type*}
    [Fintype V] [DecidableEq V] [Fintype Q]
    (H : SimpleGraph V) [DecidableRel H.Adj] {T : ℕ} (hT : 1 ≤ T)
    (f : Q ≃ V) (k : Fin T) :
    (⨅ wxz : {wxz : (Fin T → Q → V → ℤ) × (Fin (T - 1) → Q → V → V → ℤ) ×
        (Fin T → Q → Q → ℤ) //
        IsFeasibleZIEQ H (⊤ : SimpleGraph Q) T wxz.1 wxz.2.1 wxz.2.2 ∧
          AlgorithmSymmetryConstraints H f k wxz.1},
      (networkFlowSwapCount H T wxz.1.2.1 : ℕ∞)) =
      minSwapsAt H (⊤ : SimpleGraph Q) (T - 1) :=
  (iInf_aux_symmetry_eq_networkFlow H (⊤ : SimpleGraph Q)
    (IsFeasibleZIEQ H (⊤ : SimpleGraph Q) T) (AlgorithmSymmetryConstraints H f k)
    (exists_isFeasibleZIEQ_iff_isFeasibleNetworkFlow H (⊤ : SimpleGraph Q) T)).trans
    (iInf_networkFlow_algorithmSymmetry_eq_minSwapsAt H hT f k)

end AlgorithmSymmetry

/-! ### Non-Vacuity Witness on `SimpleGraph.pathGraph 3` -/

section NonVacuity

private def pathGraphThreeRevIso : SimpleGraph.pathGraph 3 ≃g SimpleGraph.pathGraph 3 where
  toEquiv := Fin.revPerm
  map_rel_iff' := by
    intro a b
    fin_cases a <;> fin_cases b <;> simp [SimpleGraph.pathGraph_adj]

/-- Non-vacuity witness on `H = SimpleGraph.pathGraph 3`, `A = ⊤ : SimpleGraph (Fin 3)`, and
`T = 2`: `pathGraph 3` is symmetric, `{0, 1}` is an inclusion-maximal set of non-similar nodes, and
there exist explicit `ZIEQ`-feasible variables achieving swap count `1` while simultaneously
satisfying `HardwareSymmetryConstraints` and `AlgorithmSymmetryConstraints` at the anchor step. -/
theorem symmetry_pathGraph_three_witness :
    let H := SimpleGraph.pathGraph 3
    let A := (⊤ : SimpleGraph (Fin 3))
    let K : Finset (Fin 3) := {0, 1}
    let k : Fin 2 := symmetryAnchorStep (by decide : 1 ≤ 2)
    IsSymmetricGraph H ∧
      IsMaximalNonSimilarSet H K ∧
      ∃ (w : Fin 2 → Fin 3 → Fin 3 → ℤ) (x : Fin 1 → Fin 3 → Fin 3 → Fin 3 → ℤ)
        (z : Fin 2 → Fin 3 → Fin 3 → ℤ),
        IsFeasibleZIEQ H A 2 w x z ∧
        HardwareSymmetryConstraints H K k 0 w ∧
        AlgorithmSymmetryConstraints H (Equiv.refl (Fin 3)) k w ∧
        networkFlowSwapCount H 2 x = 1 := by
  dsimp only
  set H := SimpleGraph.pathGraph 3
  set A := (⊤ : SimpleGraph (Fin 3))
  set K : Finset (Fin 3) := {0, 1}
  set k : Fin 2 := symmetryAnchorStep (by decide : 1 ≤ 2)
  have hsym : IsSymmetricGraph H := by
    refine ⟨pathGraphThreeRevIso, fun h ↦ ?_⟩
    have h0 : pathGraphThreeRevIso 0 = (SimpleGraph.Iso.refl : H ≃g H) 0 := by rw [h]
    revert h0; decide
  have hadj01 : H.Adj 0 1 := SimpleGraph.pathGraph_adj.mpr (Or.inl rfl)
  have hadj12 : H.Adj 1 2 := SimpleGraph.pathGraph_adj.mpr (Or.inl rfl)
  have hnot01 : ¬ AreSimilarNodes H 0 1 := by
    rintro ⟨σ, hσ⟩
    have hsymm1 : σ.symm 1 = 0 := σ.symm_apply_eq.mpr hσ.symm
    have h0_pre : H.Adj 0 (σ.symm 0) := by
      have := σ.symm.map_rel_iff.mpr hadj01.symm
      rwa [hsymm1] at this
    have h2_pre : H.Adj 0 (σ.symm 2) := by
      have := σ.symm.map_rel_iff.mpr hadj12
      rwa [hsymm1] at this
    simp only [H, SimpleGraph.pathGraph_adj] at h0_pre h2_pre
    have hu0 : σ.symm 0 = 1 := Fin.ext (by omega)
    have hu2 : σ.symm 2 = 1 := Fin.ext (by omega)
    have heq02 : (0 : Fin 3) = 2 := σ.symm.injective (hu0.trans hu2.symm)
    revert heq02; decide
  have hnonsim : IsNonSimilarSet H K := by
    intro i hi j hj hne
    simp only [K, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hi hj
    rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
    · exact absurd rfl hne
    · exact hnot01
    · exact fun h10 ↦ hnot01 h10.symm
    · exact absurd rfl hne
  have hmax : IsMaximalNonSimilarSet H K := by
    rw [isMaximalNonSimilarSet_iff_orbit_transversal]
    refine ⟨hnonsim, fun v ↦ ?_⟩
    fin_cases v
    · exact ⟨0, by simp [K], AreSimilarNodes.refl H 0⟩
    · exact ⟨1, by simp [K], AreSimilarNodes.refl H 1⟩
    · exact ⟨0, by simp [K], ⟨pathGraphThreeRevIso, by decide⟩⟩
  have hM : IsMatchingSet H {s((0 : Fin 3), 1)} := by
    rw [isMatchingSet_iff]
    exact ⟨fun e he ↦ by rw [Finset.mem_singleton.mp he]; exact H.mem_edgeSet.mpr hadj01,
      fun e₁ he₁ e₂ he₂ hne ↦ absurd ((Finset.mem_singleton.mp he₁).trans
        (Finset.mem_singleton.mp he₂).symm) hne⟩
  let S : Solution H A :=
    { init := Equiv.refl (Fin 3)
      matchings := [{s((0 : Fin 3), 1)}]
      isMatching := fun M hm ↦ by rw [List.mem_singleton.mp hm]; exact hM
      adj_cond := fun p q hpq ↦ by
        have hstep1 (r : Fin 3) :
            stepBijection (Equiv.refl (Fin 3)) [{s((0 : Fin 3), 1)}] 1 r =
              matchingPerm ({s((0 : Fin 3), 1)} : Finset (Sym2 (Fin 3))) r := by
          rw [stepBijection_cons_succ, stepBijection_zero, Equiv.refl_trans]
        have hm0 : matchingPerm ({s((0 : Fin 3), 1)} : Finset (Sym2 (Fin 3))) 0 = 1 :=
          matchingPerm_apply_of_mem hM (Finset.mem_singleton_self _)
        have hm2 : matchingPerm ({s((0 : Fin 3), 1)} : Finset (Sym2 (Fin 3))) 2 = 2 :=
          matchingPerm_apply_of_not_mem hM fun w hw ↦ by
            have := Sym2.eq_iff.mp (Finset.mem_singleton.mp hw)
            omega
        fin_cases p <;> fin_cases q
        · exact False.elim (hpq rfl)
        · exact ⟨0, by simp, by simpa using hadj01⟩
        · refine ⟨1, by simp, ?_⟩
          rw [hstep1, hstep1]
          change H.Adj (matchingPerm {s(0, 1)} 0) (matchingPerm {s(0, 1)} 2)
          rw [hm0, hm2]; exact hadj12
        · exact ⟨0, by simp, by simpa using hadj01.symm⟩
        · exact False.elim (hpq rfl)
        · exact ⟨0, by simp, by simpa using hadj12⟩
        · refine ⟨1, by simp, ?_⟩
          rw [hstep1, hstep1]
          change H.Adj (matchingPerm {s(0, 1)} 2) (matchingPerm {s(0, 1)} 0)
          rw [hm0, hm2]; exact hadj12.symm
        · exact ⟨0, by simp, by simpa using hadj12.symm⟩
        · exact False.elim (hpq rfl) }
  have hk0 : k = 0 := by ext; simp [k, symmetryAnchorStep_val]
  obtain ⟨w, x, hnf, hxcnt, hw, _⟩ :=
    S.exists_isFeasibleNetworkFlow_spec (T := 2) (by decide) (by simp [S, Solution.numSteps_def])
  obtain ⟨z, hz⟩ := (exists_isFeasibleZIEQ_iff_isFeasibleNetworkFlow H A 2 w x).mpr hnf
  have hhw : HardwareSymmetryConstraints H K k 0 w :=
    hardwareSymmetryConstraints_of_stepBijection_mem hw (by simp [S, K, hk0])
  have halg : AlgorithmSymmetryConstraints H (Equiv.refl (Fin 3)) k w :=
    algorithmSymmetryConstraints_of_stepBijection_eq hw (by simp [S, hk0])
  have hsw1 : S.numSwaps = 1 := by simp [S, Solution.numSwaps_def]
  exact ⟨hsym, hmax, w, x, z, hz, hhw, halg, hxcnt.trans hsw1⟩

end NonVacuity

end Papers.arxiv_2507_12199
