module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francesco Cordiano, Matin Jafarian, Bart De
   Schutter, "Uncertainty Partitioning with Probabilistic Feasibility and Performance Guarantees
   for Chance-Constrained Optimization", arXiv:2505.20927, https://arxiv.org/abs/2505.20927.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.LinearAlgebra.RandomizedSketching
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.InnerProductSpace.SingularValues
public import Mathlib.Topology.MetricSpace.HausdorffDistance

import PaperLib.Optimization.Convex.PolyhedralErrorBound
import PaperLib.LinearAlgebra.Matrix.SingularValueLimit
import TauCeti.Analysis.InnerProductSpace.SingularValues
import TauCeti.Analysis.Matrix.SingularValues

/-!
# Minkowski Hausdorff Distance, Optimal-Value Stability, and Polytope Perturbation Bounds

This module formalizes the variational and polyhedral Hausdorff-distance theory from Section IV.C
and Appendices D–E of Francesco Cordiano, Matin Jafarian, and Bart De Schutter, *"Uncertainty
Partitioning with Probabilistic Feasibility and Performance Guarantees for Chance-Constrained
Optimization"* (`arXiv:2505.20927v1`), under standard Lean axioms:

1. **Minkowski-sum Hausdorff distance**: defines `minkowskiHausdorffDist` on subsets of
   `EuclideanSpace ℝ (Fin n)`, proves attainment of the minimum and exact agreement with
   `Metric.hausdorffDist` on nonempty closed bounded sets, derives the one-sided simplification
   when `A ⊆ B`, and proves the finite-union Hausdorff upper bound.
2. **Lipschitz optimal-value perturbation**: bounds `sInf (f '' F_PP) - sInf (f '' F_RP)` between
   `0` and `L_x * Metric.hausdorffDist F_PP F_RP` (and `L_x * minkowskiHausdorffDist F_PP F_RP`
   when `F_RP` is closed) for any `L_x`-Lipschitz objective `f`, specialized to convex
   combinations `x ↦ ∑ j, hp j * J x (htheta j)` of scenario costs.
3. **Affine multi-row constraints, tightening, and relaxation**: defines `affineBranchVec`,
   `affineBranchScalar`, rowwise `affineTightening` (`τ`), and `affineRelaxation` (`γ`), proves
   nonnegativity (`0 ≤ τ`, `0 ≤ γ`, and unconditional `0 ≤ τ + γ`), establishes the exact robust
   and relaxed feasible-set reformulations (`affinePPFeasibleSet`, `affineRPFeasibleSet`), and
   proves their finite disjunctive union decompositions.
4. **Hoffman–singular-value polytope Hausdorff bounds**: defines `minSubmatrixSingularValue`
   (`σ(A)`) via `Matrix.minSingularValue`, proves via Hilbert projection, Farkas active-cone
   decomposition, and basis extension that for nonempty bounded polyhedra
   `P_tight = {x | A x ≤ b - τ}` and `P_relax = {x | A x ≤ b + γ}` with `0 ≤ τ + γ`, the Hausdorff
   distance is bounded by `‖γ + τ‖₂ / σ(A)` (and by the sharper maximum over invertible `n × n`
   row submatrices), and establishes single-mode (`Z = 1`) corollaries where `σ(A_stack) ≥ σ(C₀)`.
   Concrete counterexamples documenting the two discrepancies in the raw source formula are proven
   in `Papers.arxiv_2505_20927.PolytopeHausdorffCounterexamples`.

## Main declarations

* `Papers.arxiv_2505_20927.minkowskiHausdorffSet`,
  `Papers.arxiv_2505_20927.minkowskiHausdorffDist`,
  `Papers.arxiv_2505_20927.isLeast_minkowskiHausdorffSet`,
  `Papers.arxiv_2505_20927.minkowskiHausdorffDist_eq_hausdorffDist`,
  `Papers.arxiv_2505_20927.hausdorffDist_biUnion_le`.
* `Papers.arxiv_2505_20927.sInf_image_gap_bounds_of_hausdorffDist`,
  `Papers.arxiv_2505_20927.sInf_image_gap_bounds_of_minkowskiHausdorffDist`,
  `Papers.arxiv_2505_20927.lipschitzOn_partitionCost`,
  `Papers.arxiv_2505_20927.partitionCost_sInf_gap_le_hausdorffDist`,
  `Papers.arxiv_2505_20927.partitionCost_sInf_gap_le_minkowskiHausdorffDist`.
* `Papers.arxiv_2505_20927.affineBranchVec`, `Papers.arxiv_2505_20927.affineBranchScalar`,
  `Papers.arxiv_2505_20927.affineTightening`, `Papers.arxiv_2505_20927.affineRelaxation`,
  `Papers.arxiv_2505_20927.forall_affineBranchVec_le_zero_iff`,
  `Papers.arxiv_2505_20927.affinePPFeasibleSet`,
  `Papers.arxiv_2505_20927.affinePPFeasibleSet_def`,
  `Papers.arxiv_2505_20927.mem_affinePPFeasibleSet_iff`,
  `Papers.arxiv_2505_20927.affineRPFeasibleSet`,
  `Papers.arxiv_2505_20927.affineRPFeasibleSet_def`,
  `Papers.arxiv_2505_20927.mem_affineRPFeasibleSet_iff`,
  `Papers.arxiv_2505_20927.affinePPFeasibleSet_eq_biUnion_modeSelection`,
  `Papers.arxiv_2505_20927.affineRPFeasibleSet_eq_biUnion_modeSelection`,
  `Papers.arxiv_2505_20927.affineStackedPPPiece`,
  `Papers.arxiv_2505_20927.mem_affineStackedPPPiece_iff`,
  `Papers.arxiv_2505_20927.affineStackedRPPiece`,
  `Papers.arxiv_2505_20927.mem_affineStackedRPPiece_iff`.
* `Papers.arxiv_2505_20927.matrix_minSingularValue_unitary_mul`,
  `Papers.arxiv_2505_20927.matrix_minSingularValue_finOne`,
  `Papers.arxiv_2505_20927.minSubmatrixSingularValue`,
  `Papers.arxiv_2505_20927.polytopeTightSet`,
  `Papers.arxiv_2505_20927.polytopeTightSet_def`,
  `Papers.arxiv_2505_20927.mem_polytopeTightSet_iff`,
  `Papers.arxiv_2505_20927.polytopeRelaxSet`,
  `Papers.arxiv_2505_20927.polytopeRelaxSet_def`,
  `Papers.arxiv_2505_20927.mem_polytopeRelaxSet_iff`,
  `Papers.arxiv_2505_20927.hausdorffDist_polytope_tight_relax_le_sup_submatrix`,
  `Papers.arxiv_2505_20927.hausdorffDist_polytope_tight_relax_le`,
  `Papers.arxiv_2505_20927.hausdorffDist_biUnion_polytope_tight_relax_le`,
  `Papers.arxiv_2505_20927.hausdorffDist_singleMode_uniform_le`,
  `Papers.arxiv_2505_20927.hausdorffDist_singleMode_general_le`.

## Source correspondence

* Definition 1 and union bound (`\eqref{proof:hdist_bound:dist_for_union}`):
  `minkowskiHausdorffDist`, `minkowskiHausdorffDist_eq_hausdorffDist`,
  `isLeast_minkowskiHausdorffSet`, `hausdorffDist_biUnion_le`.
* Lemma 4 (`\label{lemma:bound_hdist}`, Appendix D): `sInf_image_gap_bounds_of_hausdorffDist`,
  `sInf_image_gap_bounds_of_minkowskiHausdorffDist`, `partitionCost_sInf_gap_le_hausdorffDist`,
  `partitionCost_sInf_gap_le_minkowskiHausdorffDist`.
* Equations `\eqref{eq:g_linear}`–`\eqref{proof:hdist_bound:tF_RP_k}`: `affineBranchVec`,
  `affineTightening`, `affineRelaxation`, `forall_affineBranchVec_le_zero_iff`,
  `affinePPFeasibleSet`, `affineRPFeasibleSet`, `affinePPFeasibleSet_eq_biUnion_modeSelection`,
  `affineRPFeasibleSet_eq_biUnion_modeSelection`, `affineStackedPPPiece`, `affineStackedRPPiece`.
* Lemma 5 (`\label{lemma:Hdist_polytopes}`, Appendix E): `minSubmatrixSingularValue`,
  `hausdorffDist_polytope_tight_relax_le_sup_submatrix`,
  `hausdorffDist_polytope_tight_relax_le`, `hausdorffDist_biUnion_polytope_tight_relax_le`,
  `hausdorffDist_singleMode_uniform_le`, `hausdorffDist_singleMode_general_le`.

## Formalization notes

In `arXiv:2505.20927v1`, Lemma 5 (`\label{lemma:Hdist_polytopes}`, p. 5) and its proof in
Appendix E (p. 11) exhibit two algebraic/geometric discrepancies:

1. **Right-hand side shift sign (`‖γ - τ‖₂` vs `‖γ + τ‖₂`)**: For `F_RP^k = {x | A^k x ≤ b^k + γ^k}`
   and `F_PP^k = {x | A^k x ≤ b^k - τ^k}`, subtracting the right-hand sides yields
   `(b^k + γ^k) - (b^k - τ^k) = γ^k + τ^k` rather than `γ^k - τ^k`. On any uncertainty cell
   symmetric around `htheta j`, `γ = τ`, making `‖γ - τ‖₂ = 0` while `F_PP ⊂neq F_RP` has positive
   Hausdorff distance (`exists_counterexample_polytope_hausdorff_sub_sign`).
2. **Stacked submatrix singular value (`σ(A^k)` vs single-block `σ(C_h)`)**: When a polyhedral
   piece simultaneously enforces constraints from distinct modes `C_{h₁}, C_{h₂}`, an active `n × n`
   basis of `A^k` can mix rows from different blocks whose combined smallest singular value is
   strictly smaller than `min_h σ(C_h)` (`exists_counterexample_stacked_polytope_singular_value`).
   Both discrepancies are resolved in `hausdorffDist_polytope_tight_relax_le` (using `γ^k + τ^k` and
   `σ(A^k)`) and specialized to single-mode (`Z = 1`) problems where duplicate rows across cells
   cannot be linearly independent, so `σ(A^k) ≥ σ(C₀)` (`hausdorffDist_singleMode_uniform_le` and
   `hausdorffDist_singleMode_general_le`).
-/

@[expose] public section

noncomputable section

open Bornology Metric Set
open scoped BigOperators Matrix Pointwise RealInnerProductSpace

namespace Papers.arxiv_2505_20927

/-! ### 1. Minkowski-sum Hausdorff distance and union bounds -/

/-- Nonnegative radii `ρ` for which `A` and `B` lie in each other's `ρ`-ball Minkowski thickening.
-/
def minkowskiHausdorffSet {n : ℕ} (A B : Set (EuclideanSpace ℝ (Fin n))) : Set ℝ :=
  {ρ : ℝ | 0 ≤ ρ ∧ A ⊆ B + ρ • Metric.closedBall 0 1 ∧ B ⊆ A + ρ • Metric.closedBall 0 1}

/-- Minkowski-sum Hausdorff distance `inf {ρ ≥ 0 | A ⊆ B + ρ B₁ ∧ B ⊆ A + ρ B₁}` on subsets of
`EuclideanSpace ℝ (Fin n)`. -/
def minkowskiHausdorffDist {n : ℕ} (A B : Set (EuclideanSpace ℝ (Fin n))) : ℝ :=
  sInf (minkowskiHausdorffSet A B)

/-- Definitional unfolding of `minkowskiHausdorffDist`. -/
theorem minkowskiHausdorffDist_def {n : ℕ} (A B : Set (EuclideanSpace ℝ (Fin n))) :
    minkowskiHausdorffDist A B =
      sInf {ρ : ℝ | 0 ≤ ρ ∧ A ⊆ B + ρ • Metric.closedBall 0 1 ∧
        B ⊆ A + ρ • Metric.closedBall 0 1} := rfl

/-- Symmetry of `minkowskiHausdorffSet`. -/
theorem minkowskiHausdorffSet_comm {n : ℕ} (A B : Set (EuclideanSpace ℝ (Fin n))) :
    minkowskiHausdorffSet A B = minkowskiHausdorffSet B A := by
  ext ρ; simp only [minkowskiHausdorffSet, Set.mem_ofPred_eq, and_congr_right_iff]
  exact fun _ ↦ and_comm

/-- Symmetry of `minkowskiHausdorffDist`. -/
theorem minkowskiHausdorffDist_comm {n : ℕ} (A B : Set (EuclideanSpace ℝ (Fin n))) :
    minkowskiHausdorffDist A B = minkowskiHausdorffDist B A := by
  rw [minkowskiHausdorffDist, minkowskiHausdorffSet_comm, minkowskiHausdorffDist]

/-- Nonnegativity of `minkowskiHausdorffDist`. -/
theorem minkowskiHausdorffDist_nonneg {n : ℕ} (A B : Set (EuclideanSpace ℝ (Fin n))) :
    0 ≤ minkowskiHausdorffDist A B := Real.sInf_nonneg fun _ hρ ↦ hρ.1

/-- `minkowskiHausdorffDist A A = 0` for any set `A`. -/
@[simp]
theorem minkowskiHausdorffDist_self {n : ℕ} (A : Set (EuclideanSpace ℝ (Fin n))) :
    minkowskiHausdorffDist A A = 0 := by
  refine le_antisymm ?_ (minkowskiHausdorffDist_nonneg A A)
  refine csInf_le ⟨0, fun _ h ↦ h.1⟩ ⟨le_rfl, ?_, ?_⟩ <;>
    exact fun a ha ↦ ⟨a, ha, 0, ⟨0, by simp, by simp⟩, by simp⟩

/-- When `A ⊆ B`, the mutual Minkowski-inclusion condition reduces to `B ⊆ A + ρ • closedBall 0 1`.
-/
theorem minkowskiHausdorffDist_of_subset {n : ℕ} {A B : Set (EuclideanSpace ℝ (Fin n))}
    (hAB : A ⊆ B) :
    minkowskiHausdorffDist A B = sInf {ρ : ℝ | 0 ≤ ρ ∧ B ⊆ A + ρ • Metric.closedBall 0 1} := by
  rw [minkowskiHausdorffDist_def]; congr 1; ext ρ; simp only [Set.mem_ofPred_eq]
  exact ⟨fun h ↦ ⟨h.1, h.2.2⟩, fun ⟨hρ, hBA⟩ ↦
    ⟨hρ, fun a ha ↦ ⟨a, hAB ha, 0, ⟨0, by simp, by simp⟩, by simp⟩, hBA⟩⟩

/-- For `0 ≤ ρ`, `x ∈ B + ρ • closedBall 0 1` iff `B` contains a point within distance `ρ` of `x`.
-/
theorem mem_add_smul_closedBall_iff_exists_dist_le {n : ℕ}
    {B : Set (EuclideanSpace ℝ (Fin n))} {x : EuclideanSpace ℝ (Fin n)} {ρ : ℝ} (hρ : 0 ≤ ρ) :
    x ∈ B + ρ • Metric.closedBall 0 1 ↔ ∃ b ∈ B, dist x b ≤ ρ := by
  constructor
  · rintro ⟨b, hb, u, ⟨z, hz, rfl⟩, rfl⟩; refine ⟨b, hb, ?_⟩
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hρ]
    exact mul_le_of_le_one_right hρ (by simpa [mem_closedBall, dist_zero_right] using hz)
  · rintro ⟨b, hb, hdist⟩
    rcases eq_or_lt_of_le hρ with rfl | hρ_pos
    · obtain rfl : x = b := dist_le_zero.mp hdist
      exact ⟨x, hb, 0, ⟨0, by simp, by simp⟩, by simp⟩
    · refine ⟨b, hb, x - b, ⟨ρ⁻¹ • (x - b), ?_, smul_inv_smul₀ hρ_pos.ne' (x - b)⟩,
        add_sub_cancel b x⟩
      rw [mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hρ)]
      rw [dist_eq_norm] at hdist; exact (inv_mul_le_iff₀ hρ_pos).mpr (by linarith)

/-- For nonempty closed `B` and `0 ≤ ρ`, `x ∈ B + ρ • closedBall 0 1 ↔ Metric.infDist x B ≤ ρ`. -/
theorem mem_add_smul_closedBall_iff_infDist_le {n : ℕ}
    {B : Set (EuclideanSpace ℝ (Fin n))} (hB_ne : B.Nonempty) (hB_cl : IsClosed B)
    {x : EuclideanSpace ℝ (Fin n)} {ρ : ℝ} (hρ : 0 ≤ ρ) :
    x ∈ B + ρ • Metric.closedBall 0 1 ↔ Metric.infDist x B ≤ ρ := by
  rw [mem_add_smul_closedBall_iff_exists_dist_le hρ]
  refine ⟨fun ⟨b, hb, hdist⟩ ↦ (Metric.infDist_le_dist_of_mem hb).trans hdist, fun hinf ↦ ?_⟩
  obtain ⟨b, hb, heq⟩ := hB_cl.exists_infDist_eq_dist hB_ne x
  exact ⟨b, hb, heq ▸ hinf⟩

/-- On nonempty closed bounded subsets of `EuclideanSpace ℝ (Fin n)`, `minkowskiHausdorffSet A B`
attains its minimum at `Metric.hausdorffDist A B`. -/
theorem isLeast_minkowskiHausdorffSet {n : ℕ} {A B : Set (EuclideanSpace ℝ (Fin n))}
    (hA_ne : A.Nonempty) (hB_ne : B.Nonempty) (hA_cl : IsClosed A) (hB_cl : IsClosed B)
    (hA_bdd : IsBounded A) (hB_bdd : IsBounded B) :
    IsLeast (minkowskiHausdorffSet A B) (Metric.hausdorffDist A B) := by
  have hfin := Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded hA_ne hB_ne hA_bdd hB_bdd
  have hfin' : Metric.hausdorffEDist B A ≠ ⊤ := by rwa [Metric.hausdorffEDist_comm]
  refine ⟨⟨Metric.hausdorffDist_nonneg, fun a ha ↦ ?_, fun b hb ↦ ?_⟩, fun ρ hρ ↦ ?_⟩
  · rw [mem_add_smul_closedBall_iff_infDist_le hB_ne hB_cl Metric.hausdorffDist_nonneg]
    exact Metric.infDist_le_hausdorffDist_of_mem ha hfin
  · rw [mem_add_smul_closedBall_iff_infDist_le hA_ne hA_cl Metric.hausdorffDist_nonneg,
      Metric.hausdorffDist_comm]
    exact Metric.infDist_le_hausdorffDist_of_mem hb hfin'
  · exact Metric.hausdorffDist_le_of_mem_dist hρ.1
      (fun a ha ↦ (mem_add_smul_closedBall_iff_exists_dist_le hρ.1).mp (hρ.2.1 ha))
      (fun b hb ↦ (mem_add_smul_closedBall_iff_exists_dist_le hρ.1).mp (hρ.2.2 hb))

/-- On nonempty closed bounded subsets of `EuclideanSpace ℝ (Fin n)`, `minkowskiHausdorffDist`
coincides with `Metric.hausdorffDist`. -/
theorem minkowskiHausdorffDist_eq_hausdorffDist {n : ℕ}
    {A B : Set (EuclideanSpace ℝ (Fin n))} (hA_ne : A.Nonempty) (hB_ne : B.Nonempty)
    (hA_cl : IsClosed A) (hB_cl : IsClosed B) (hA_bdd : IsBounded A) (hB_bdd : IsBounded B) :
    minkowskiHausdorffDist A B = Metric.hausdorffDist A B :=
  (isLeast_minkowskiHausdorffSet hA_ne hB_ne hA_cl hB_cl hA_bdd hB_bdd).csInf_eq

/-- **Finite-union Hausdorff upper bound.** Over a nonempty finite index set `S`, if each `A k` and
`B k` is nonempty and bounded, `hausdorffDist (⋃ k ∈ S, A k) (⋃ k ∈ S, B k)` is at most the maximum
of `hausdorffDist (A k) (B k)`. -/
theorem hausdorffDist_biUnion_le {α ι : Type*} [PseudoMetricSpace α]
    {S : Finset ι} (hS : S.Nonempty) {A B : ι → Set α}
    (hA_ne : ∀ k ∈ S, (A k).Nonempty) (hB_ne : ∀ k ∈ S, (B k).Nonempty)
    (hA_bdd : ∀ k ∈ S, IsBounded (A k)) (hB_bdd : ∀ k ∈ S, IsBounded (B k)) :
    Metric.hausdorffDist (⋃ k ∈ S, A k) (⋃ k ∈ S, B k) ≤
      S.sup' hS (fun k ↦ Metric.hausdorffDist (A k) (B k)) := by
  have ⟨k₀, hk₀⟩ := hS
  have hr : 0 ≤ S.sup' hS (fun k ↦ Metric.hausdorffDist (A k) (B k)) :=
    Metric.hausdorffDist_nonneg.trans
      (Finset.le_sup' (fun k ↦ Metric.hausdorffDist (A k) (B k)) hk₀)
  refine Metric.hausdorffDist_le_of_infDist hr (fun x hx ↦ ?_) (fun y hy ↦ ?_)
  · obtain ⟨k, hk, hxk⟩ := mem_iUnion₂.mp hx
    have hfin := Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded (hA_ne k hk) (hB_ne k hk)
      (hA_bdd k hk) (hB_bdd k hk)
    exact (Metric.infDist_le_infDist_of_subset (subset_biUnion_of_mem hk) (hB_ne k hk)).trans <|
      (Metric.infDist_le_hausdorffDist_of_mem hxk hfin).trans <|
        Finset.le_sup' (fun j ↦ Metric.hausdorffDist (A j) (B j)) hk
  · obtain ⟨k, hk, hyk⟩ := mem_iUnion₂.mp hy
    have hfin := Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded (hB_ne k hk) (hA_ne k hk)
      (hB_bdd k hk) (hA_bdd k hk)
    exact (Metric.infDist_le_infDist_of_subset (subset_biUnion_of_mem hk) (hA_ne k hk)).trans <|
      (Metric.infDist_le_hausdorffDist_of_mem hyk hfin).trans <| by
        rw [Metric.hausdorffDist_comm]
        exact Finset.le_sup' (fun j ↦ Metric.hausdorffDist (A j) (B j)) hk

/-- Indexed-union specialization of `hausdorffDist_biUnion_le` over a nonempty `Fintype`. -/
theorem hausdorffDist_iUnion_le_sup' {α ι : Type*} [PseudoMetricSpace α] [Fintype ι] [Nonempty ι]
    {A B : ι → Set α} (hA_ne : ∀ k, (A k).Nonempty) (hB_ne : ∀ k, (B k).Nonempty)
    (hA_bdd : ∀ k, IsBounded (A k)) (hB_bdd : ∀ k, IsBounded (B k)) :
    Metric.hausdorffDist (⋃ k, A k) (⋃ k, B k) ≤
      Finset.univ.sup' Finset.univ_nonempty (fun k ↦ Metric.hausdorffDist (A k) (B k)) := by
  simpa using hausdorffDist_biUnion_le Finset.univ_nonempty (fun k _ ↦ hA_ne k)
    (fun k _ ↦ hB_ne k) (fun k _ ↦ hA_bdd k) (fun k _ ↦ hB_bdd k)

/-! ### 2. Lipschitz optimal-value perturbation via Hausdorff distance -/

private lemma bddBelow_image_of_lipschitzOn_isBounded {n_x : ℕ}
    {f : EuclideanSpace ℝ (Fin n_x) → ℝ} {S : Set (EuclideanSpace ℝ (Fin n_x))} {L_x : ℝ}
    (hL : 0 ≤ L_x) (hne : S.Nonempty) (hbdd : IsBounded S)
    (hlip : ∀ x₁ ∈ S, ∀ x₂ ∈ S, |f x₁ - f x₂| ≤ L_x * ‖x₁ - x₂‖) : BddBelow (f '' S) := by
  obtain ⟨x₀, hx₀⟩ := hne; obtain ⟨R, hR⟩ := hbdd.subset_closedBall x₀
  refine ⟨f x₀ - L_x * max R 0, ?_⟩; rintro _ ⟨y, hy, rfl⟩
  have hdist : ‖x₀ - y‖ ≤ max R 0 := by
    have h1 : dist y x₀ ≤ R := mem_closedBall.mp (hR hy)
    rw [dist_comm, dist_eq_norm] at h1; exact h1.trans (le_max_left R 0)
  linarith [(le_abs_self (f x₀ - f y)).trans
    ((hlip x₀ hx₀ y hy).trans (mul_le_mul_of_nonneg_left hdist hL))]

/-- **Optimal-value perturbation bound via Hausdorff distance.** If `F_PP ⊆ F_RP` in
`EuclideanSpace ℝ (Fin n_x)` with `F_PP` nonempty and closed and `F_RP` bounded, and `f` is
`L_x`-Lipschitz on `F_RP` (`0 ≤ L_x`), then `sInf (f '' F_PP) - sInf (f '' F_RP)` lies in
`[0, L_x * Metric.hausdorffDist F_PP F_RP]`. -/
theorem sInf_image_gap_bounds_of_hausdorffDist {n_x : ℕ}
    {f : EuclideanSpace ℝ (Fin n_x) → ℝ} {F_PP F_RP : Set (EuclideanSpace ℝ (Fin n_x))}
    {L_x : ℝ} (hL : 0 ≤ L_x) (hsub : F_PP ⊆ F_RP) (hne_PP : F_PP.Nonempty)
    (hcl_PP : IsClosed F_PP) (hbdd_RP : IsBounded F_RP)
    (hlip : ∀ x₁ ∈ F_RP, ∀ x₂ ∈ F_RP, |f x₁ - f x₂| ≤ L_x * ‖x₁ - x₂‖) :
    0 ≤ sInf (f '' F_PP) - sInf (f '' F_RP) ∧
      sInf (f '' F_PP) - sInf (f '' F_RP) ≤ L_x * Metric.hausdorffDist F_PP F_RP := by
  have hne_RP := hne_PP.mono hsub
  have hbdd_fRP := bddBelow_image_of_lipschitzOn_isBounded hL hne_RP hbdd_RP hlip
  have hbdd_fPP := hbdd_fRP.mono (image_mono hsub)
  refine ⟨sub_nonneg.mpr (csInf_le_csInf hbdd_fRP (hne_PP.image f) (image_mono hsub)), ?_⟩
  have hfin := Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded hne_RP hne_PP hbdd_RP
    (hbdd_RP.subset hsub)
  suffices hle : sInf (f '' F_PP) - L_x * Metric.hausdorffDist F_PP F_RP ≤ sInf (f '' F_RP) by
    linarith
  refine le_csInf (hne_RP.image f) ?_; rintro _ ⟨y, hy, rfl⟩
  obtain ⟨p, hp, hdist⟩ := hcl_PP.exists_infDist_eq_dist hne_PP y
  have hp_dist : ‖p - y‖ ≤ Metric.hausdorffDist F_PP F_RP := by
    rw [← dist_eq_norm, dist_comm, ← hdist, Metric.hausdorffDist_comm]
    exact Metric.infDist_le_hausdorffDist_of_mem hy hfin
  have hfp : sInf (f '' F_PP) ≤ f p := csInf_le hbdd_fPP (mem_image_of_mem f hp)
  linarith [(le_abs_self (f p - f y)).trans
    ((hlip p (hsub hp) y hy).trans (mul_le_mul_of_nonneg_left hp_dist hL))]

/-- Specialization of `sInf_image_gap_bounds_of_hausdorffDist` to nonempty closed bounded sets
`F_PP ⊆ F_RP`, expressed in terms of `minkowskiHausdorffDist`. -/
theorem sInf_image_gap_bounds_of_minkowskiHausdorffDist {n_x : ℕ}
    {f : EuclideanSpace ℝ (Fin n_x) → ℝ} {F_PP F_RP : Set (EuclideanSpace ℝ (Fin n_x))}
    {L_x : ℝ} (hL : 0 ≤ L_x) (hsub : F_PP ⊆ F_RP) (hne_PP : F_PP.Nonempty)
    (hcl_PP : IsClosed F_PP) (hcl_RP : IsClosed F_RP) (hbdd_RP : IsBounded F_RP)
    (hlip : ∀ x₁ ∈ F_RP, ∀ x₂ ∈ F_RP, |f x₁ - f x₂| ≤ L_x * ‖x₁ - x₂‖) :
    0 ≤ sInf (f '' F_PP) - sInf (f '' F_RP) ∧
      sInf (f '' F_PP) - sInf (f '' F_RP) ≤ L_x * minkowskiHausdorffDist F_PP F_RP := by
  rw [minkowskiHausdorffDist_eq_hausdorffDist hne_PP (hne_PP.mono hsub) hcl_PP hcl_RP
    (hbdd_RP.subset hsub) hbdd_RP]
  exact sInf_image_gap_bounds_of_hausdorffDist hL hsub hne_PP hcl_PP hbdd_RP hlip

/-- Any convex combination `x ↦ ∑ j : Fin K, hp j * J x (htheta j)` (`hp ≥ 0`, `∑ j, hp j = 1`) of
functions `L_x`-Lipschitz on `X` is `L_x`-Lipschitz on every subset `F_RP ⊆ X`. -/
theorem lipschitzOn_partitionCost {n_x K : ℕ} {Θ : Type*}
    {X F_RP : Set (EuclideanSpace ℝ (Fin n_x))} (hFX : F_RP ⊆ X)
    {J : EuclideanSpace ℝ (Fin n_x) → Θ → ℝ} {htheta : Fin K → Θ} {hp : Fin K → ℝ}
    {L_x : ℝ} (hp_nonneg : ∀ j, 0 ≤ hp j) (hp_sum : ∑ j : Fin K, hp j = 1)
    (hJ_lip : ∀ j, ∀ x₁ ∈ X, ∀ x₂ ∈ X, |J x₁ (htheta j) - J x₂ (htheta j)| ≤ L_x * ‖x₁ - x₂‖) :
    ∀ x₁ ∈ F_RP, ∀ x₂ ∈ F_RP,
      |(∑ j : Fin K, hp j * J x₁ (htheta j)) - ∑ j : Fin K, hp j * J x₂ (htheta j)| ≤
        L_x * ‖x₁ - x₂‖ := by
  intro x₁ hx₁ x₂ hx₂; rw [← Finset.sum_sub_distrib]
  calc |∑ j : Fin K, (hp j * J x₁ (htheta j) - hp j * J x₂ (htheta j))|
      ≤ ∑ j : Fin K, |hp j * (J x₁ (htheta j) - J x₂ (htheta j))| := by
        simpa [mul_sub] using Finset.abs_sum_le_sum_abs
          (fun j : Fin K ↦ hp j * (J x₁ (htheta j) - J x₂ (htheta j))) Finset.univ
    _ = ∑ j : Fin K, hp j * |J x₁ (htheta j) - J x₂ (htheta j)| :=
        Finset.sum_congr rfl fun j _ ↦ by rw [abs_mul, abs_of_nonneg (hp_nonneg j)]
    _ ≤ ∑ j : Fin K, hp j * (L_x * ‖x₁ - x₂‖) := Finset.sum_le_sum fun j _ ↦
        mul_le_mul_of_nonneg_left (hJ_lip j x₁ (hFX hx₁) x₂ (hFX hx₂)) (hp_nonneg j)
    _ = L_x * ‖x₁ - x₂‖ := by rw [← Finset.sum_mul, hp_sum, one_mul]

/-- Optimal-value gap bound for `x ↦ ∑ j, hp j * J x (htheta j)` in terms of `hausdorffDist`. -/
theorem partitionCost_sInf_gap_le_hausdorffDist {n_x K : ℕ} {Θ : Type*}
    {X F_PP F_RP : Set (EuclideanSpace ℝ (Fin n_x))}
    {J : EuclideanSpace ℝ (Fin n_x) → Θ → ℝ} {htheta : Fin K → Θ} {hp : Fin K → ℝ}
    {L_x : ℝ} (hL : 0 ≤ L_x) (hp_nonneg : ∀ j, 0 ≤ hp j) (hp_sum : ∑ j : Fin K, hp j = 1)
    (hsub : F_PP ⊆ F_RP) (hFX : F_RP ⊆ X) (hne_PP : F_PP.Nonempty) (hcl_PP : IsClosed F_PP)
    (hbdd_RP : IsBounded F_RP)
    (hJ_lip : ∀ j, ∀ x₁ ∈ X, ∀ x₂ ∈ X, |J x₁ (htheta j) - J x₂ (htheta j)| ≤ L_x * ‖x₁ - x₂‖) :
    let f := fun x : EuclideanSpace ℝ (Fin n_x) ↦ ∑ j : Fin K, hp j * J x (htheta j)
    0 ≤ sInf (f '' F_PP) - sInf (f '' F_RP) ∧
      sInf (f '' F_PP) - sInf (f '' F_RP) ≤ L_x * Metric.hausdorffDist F_PP F_RP :=
  sInf_image_gap_bounds_of_hausdorffDist hL hsub hne_PP hcl_PP hbdd_RP
    (lipschitzOn_partitionCost hFX hp_nonneg hp_sum hJ_lip)

/-- Optimal-value gap bound for `x ↦ ∑ j, hp j * J x (htheta j)` in terms of
`minkowskiHausdorffDist`. -/
theorem partitionCost_sInf_gap_le_minkowskiHausdorffDist {n_x K : ℕ} {Θ : Type*}
    {X F_PP F_RP : Set (EuclideanSpace ℝ (Fin n_x))}
    {J : EuclideanSpace ℝ (Fin n_x) → Θ → ℝ} {htheta : Fin K → Θ} {hp : Fin K → ℝ}
    {L_x : ℝ} (hL : 0 ≤ L_x) (hp_nonneg : ∀ j, 0 ≤ hp j) (hp_sum : ∑ j : Fin K, hp j = 1)
    (hsub : F_PP ⊆ F_RP) (hFX : F_RP ⊆ X) (hne_PP : F_PP.Nonempty) (hcl_PP : IsClosed F_PP)
    (hcl_RP : IsClosed F_RP) (hbdd_RP : IsBounded F_RP)
    (hJ_lip : ∀ j, ∀ x₁ ∈ X, ∀ x₂ ∈ X, |J x₁ (htheta j) - J x₂ (htheta j)| ≤ L_x * ‖x₁ - x₂‖) :
    let f := fun x : EuclideanSpace ℝ (Fin n_x) ↦ ∑ j : Fin K, hp j * J x (htheta j)
    0 ≤ sInf (f '' F_PP) - sInf (f '' F_RP) ∧
      sInf (f '' F_PP) - sInf (f '' F_RP) ≤ L_x * minkowskiHausdorffDist F_PP F_RP :=
  sInf_image_gap_bounds_of_minkowskiHausdorffDist hL hsub hne_PP hcl_PP hcl_RP hbdd_RP
    (lipschitzOn_partitionCost hFX hp_nonneg hp_sum hJ_lip)

/-! ### 3. Affine multi-row constraints, tightening, relaxation, and union decompositions -/

/-- Affine vector-valued branch constraint `C_h x + D_h θ + b_h ∈ ℝ^{n_c}` for mode `h : Fin Z`. -/
def affineBranchVec {Z n_c n_x n_θ : ℕ}
    (C : Fin Z → Matrix (Fin n_c) (Fin n_x) ℝ) (D : Fin Z → Matrix (Fin n_c) (Fin n_θ) ℝ)
    (b : Fin Z → Fin n_c → ℝ) (h : Fin Z)
    (x : EuclideanSpace ℝ (Fin n_x)) (θ : Fin n_θ → ℝ) : Fin n_c → ℝ :=
  C h *ᵥ x.ofLp + D h *ᵥ θ + b h

/-- Definitional unfolding of `affineBranchVec`. -/
theorem affineBranchVec_def {Z n_c n_x n_θ : ℕ}
    (C : Fin Z → Matrix (Fin n_c) (Fin n_x) ℝ) (D : Fin Z → Matrix (Fin n_c) (Fin n_θ) ℝ)
    (b : Fin Z → Fin n_c → ℝ) (h : Fin Z)
    (x : EuclideanSpace ℝ (Fin n_x)) (θ : Fin n_θ → ℝ) :
    affineBranchVec C D b h x θ = C h *ᵥ x.ofLp + D h *ᵥ θ + b h := rfl

/-- Coordinatewise evaluation of `affineBranchVec`. -/
@[simp, grind =]
theorem affineBranchVec_apply {Z n_c n_x n_θ : ℕ}
    (C : Fin Z → Matrix (Fin n_c) (Fin n_x) ℝ) (D : Fin Z → Matrix (Fin n_c) (Fin n_θ) ℝ)
    (b : Fin Z → Fin n_c → ℝ) (h : Fin Z)
    (x : EuclideanSpace ℝ (Fin n_x)) (θ : Fin n_θ → ℝ) (l : Fin n_c) :
    affineBranchVec C D b h x θ l = (C h *ᵥ x.ofLp) l + (D h *ᵥ θ) l + b h l := rfl

/-- Scalar wrapper `max_{l : Fin n_c} (affineBranchVec C D b h x θ l)` (`[NeZero n_c]`). -/
def affineBranchScalar {Z n_c n_x n_θ : ℕ} [NeZero n_c]
    (C : Fin Z → Matrix (Fin n_c) (Fin n_x) ℝ) (D : Fin Z → Matrix (Fin n_c) (Fin n_θ) ℝ)
    (b : Fin Z → Fin n_c → ℝ) (h : Fin Z)
    (x : EuclideanSpace ℝ (Fin n_x)) (θ : Fin n_θ → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (affineBranchVec C D b h x θ)

/-- Definitional unfolding of `affineBranchScalar`. -/
theorem affineBranchScalar_def {Z n_c n_x n_θ : ℕ} [NeZero n_c]
    (C : Fin Z → Matrix (Fin n_c) (Fin n_x) ℝ) (D : Fin Z → Matrix (Fin n_c) (Fin n_θ) ℝ)
    (b : Fin Z → Fin n_c → ℝ) (h : Fin Z)
    (x : EuclideanSpace ℝ (Fin n_x)) (θ : Fin n_θ → ℝ) :
    affineBranchScalar C D b h x θ =
      Finset.univ.sup' Finset.univ_nonempty (affineBranchVec C D b h x θ) := rfl

/-- `affineBranchScalar C D b h x θ ≤ 0` iff `affineBranchVec C D b h x θ ≤ 0` rowwise. -/
@[simp, grind =]
theorem affineBranchScalar_le_zero_iff {Z n_c n_x n_θ : ℕ} [NeZero n_c]
    (C : Fin Z → Matrix (Fin n_c) (Fin n_x) ℝ) (D : Fin Z → Matrix (Fin n_c) (Fin n_θ) ℝ)
    (b : Fin Z → Fin n_c → ℝ) (h : Fin Z)
    (x : EuclideanSpace ℝ (Fin n_x)) (θ : Fin n_θ → ℝ) :
    affineBranchScalar C D b h x θ ≤ 0 ↔ affineBranchVec C D b h x θ ≤ 0 := by
  simp [affineBranchScalar, Finset.sup'_le_iff, Pi.le_def]

/-- Rowwise constraint tightening `τ_{h, l}^{(j)} = sup_{θ ∈ Dcell j} (D_h (θ - htheta j))_l`. -/
def affineTightening {K Z n_c n_θ : ℕ}
    (Dcell : Fin K → Set (Fin n_θ → ℝ)) (D : Fin Z → Matrix (Fin n_c) (Fin n_θ) ℝ)
    (htheta : Fin K → Fin n_θ → ℝ) (j : Fin K) (h : Fin Z) (l : Fin n_c) : ℝ :=
  sSup ((fun θ ↦ (D h *ᵥ (θ - htheta j)) l) '' Dcell j)

/-- Definitional unfolding of `affineTightening`. -/
theorem affineTightening_def {K Z n_c n_θ : ℕ}
    (Dcell : Fin K → Set (Fin n_θ → ℝ)) (D : Fin Z → Matrix (Fin n_c) (Fin n_θ) ℝ)
    (htheta : Fin K → Fin n_θ → ℝ) (j : Fin K) (h : Fin Z) (l : Fin n_c) :
    affineTightening Dcell D htheta j h l =
      sSup ((fun θ ↦ (D h *ᵥ (θ - htheta j)) l) '' Dcell j) := rfl

/-- Rowwise constraint relaxation `γ_{h, l}^{(j)} = sup_{θ ∈ Dcell j} (D_h (htheta j - θ))_l`. -/
def affineRelaxation {K Z n_c n_θ : ℕ}
    (Dcell : Fin K → Set (Fin n_θ → ℝ)) (D : Fin Z → Matrix (Fin n_c) (Fin n_θ) ℝ)
    (htheta : Fin K → Fin n_θ → ℝ) (j : Fin K) (h : Fin Z) (l : Fin n_c) : ℝ :=
  sSup ((fun θ ↦ (D h *ᵥ (htheta j - θ)) l) '' Dcell j)

/-- Definitional unfolding of `affineRelaxation`. -/
theorem affineRelaxation_def {K Z n_c n_θ : ℕ}
    (Dcell : Fin K → Set (Fin n_θ → ℝ)) (D : Fin Z → Matrix (Fin n_c) (Fin n_θ) ℝ)
    (htheta : Fin K → Fin n_θ → ℝ) (j : Fin K) (h : Fin Z) (l : Fin n_c) :
    affineRelaxation Dcell D htheta j h l =
      sSup ((fun θ ↦ (D h *ᵥ (htheta j - θ)) l) '' Dcell j) := rfl

private lemma bddAbove_image_mulVec_sub {n_c n_θ : ℕ} {S : Set (Fin n_θ → ℝ)}
    (hbdd : IsBounded S) (M : Matrix (Fin n_c) (Fin n_θ) ℝ) (θ₀ : Fin n_θ → ℝ) (l : Fin n_c) :
    BddAbove ((fun θ ↦ (M *ᵥ (θ - θ₀)) l) '' S) := by
  obtain ⟨R, hR⟩ := hbdd.subset_closedBall θ₀
  refine ⟨∑ m : Fin n_θ, |M l m| * max R 0, ?_⟩; rintro _ ⟨θ, hθ, rfl⟩
  have hnorm : ‖θ - θ₀‖ ≤ max R 0 :=
    ((dist_eq_norm θ θ₀) ▸ mem_closedBall.mp (hR hθ)).trans (le_max_left R 0)
  calc (M *ᵥ (θ - θ₀)) l
      ≤ |∑ m : Fin n_θ, M l m * (θ - θ₀) m| := le_abs_self _
    _ ≤ ∑ m : Fin n_θ, |M l m * (θ - θ₀) m| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ m : Fin n_θ, |M l m| * max R 0 := Finset.sum_le_sum fun m _ ↦ by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left
          ((norm_le_pi_norm (θ - θ₀) m).trans hnorm) (abs_nonneg _)

private lemma bddAbove_image_mulVec_sub' {n_c n_θ : ℕ} {S : Set (Fin n_θ → ℝ)}
    (hbdd : IsBounded S) (M : Matrix (Fin n_c) (Fin n_θ) ℝ) (θ₀ : Fin n_θ → ℝ) (l : Fin n_c) :
    BddAbove ((fun θ ↦ (M *ᵥ (θ₀ - θ)) l) '' S) := by
  have heq : (fun θ : Fin n_θ → ℝ ↦ (M *ᵥ (θ₀ - θ)) l) = fun θ ↦ ((-M) *ᵥ (θ - θ₀)) l := by
    funext θ; rw [Matrix.neg_mulVec, ← Matrix.mulVec_neg, neg_sub]
  exact heq ▸ bddAbove_image_mulVec_sub hbdd (-M) θ₀ l

/-- When `htheta j ∈ Dcell j` and `Dcell j` is bounded, `0 ≤ affineTightening Dcell D htheta j h l`.
-/
theorem affineTightening_nonneg {K Z n_c n_θ : ℕ}
    {Dcell : Fin K → Set (Fin n_θ → ℝ)} {D : Fin Z → Matrix (Fin n_c) (Fin n_θ) ℝ}
    {htheta : Fin K → Fin n_θ → ℝ} {j : Fin K} (hmem : htheta j ∈ Dcell j)
    (hbdd : IsBounded (Dcell j)) (h : Fin Z) (l : Fin n_c) :
    0 ≤ affineTightening Dcell D htheta j h l :=
  le_csSup (bddAbove_image_mulVec_sub hbdd (D h) (htheta j) l) ⟨htheta j, hmem, by simp⟩

/-- When `htheta j ∈ Dcell j` and `Dcell j` is bounded, `0 ≤ affineRelaxation Dcell D htheta j h l`.
-/
theorem affineRelaxation_nonneg {K Z n_c n_θ : ℕ}
    {Dcell : Fin K → Set (Fin n_θ → ℝ)} {D : Fin Z → Matrix (Fin n_c) (Fin n_θ) ℝ}
    {htheta : Fin K → Fin n_θ → ℝ} {j : Fin K} (hmem : htheta j ∈ Dcell j)
    (hbdd : IsBounded (Dcell j)) (h : Fin Z) (l : Fin n_c) :
    0 ≤ affineRelaxation Dcell D htheta j h l :=
  le_csSup (bddAbove_image_mulVec_sub' hbdd (D h) (htheta j) l) ⟨htheta j, hmem, by simp⟩

/-- For every nonempty bounded cell `Dcell j` (even without `htheta j ∈ Dcell j`), the sum
`affineTightening + affineRelaxation` is componentwise nonnegative. -/
theorem affineTightening_add_affineRelaxation_nonneg {K Z n_c n_θ : ℕ}
    {Dcell : Fin K → Set (Fin n_θ → ℝ)} (D : Fin Z → Matrix (Fin n_c) (Fin n_θ) ℝ)
    (htheta : Fin K → Fin n_θ → ℝ) {j : Fin K} (hne : (Dcell j).Nonempty)
    (hbdd : IsBounded (Dcell j)) (h : Fin Z) (l : Fin n_c) :
    0 ≤ affineTightening Dcell D htheta j h l + affineRelaxation Dcell D htheta j h l := by
  obtain ⟨θ₀, hθ₀⟩ := hne
  have h1 := le_csSup (bddAbove_image_mulVec_sub hbdd (D h) (htheta j) l) ⟨θ₀, hθ₀, rfl⟩
  have h2 := le_csSup (bddAbove_image_mulVec_sub' hbdd (D h) (htheta j) l) ⟨θ₀, hθ₀, rfl⟩
  have hsum : (D h *ᵥ (θ₀ - htheta j)) l + (D h *ᵥ (htheta j - θ₀)) l = 0 := by
    rw [← Pi.add_apply, ← Matrix.mulVec_add, sub_add_sub_cancel, sub_self, Matrix.mulVec_zero,
      Pi.zero_apply]
  exact hsum ▸ add_le_add h1 h2

/-- **Exact robust constraint reformulation.** Over a nonempty bounded cell `Dcell j`,
`affineBranchVec C D b h x θ ≤ 0` holds for all `θ ∈ Dcell j` iff
`C h *ᵥ x.ofLp + D h *ᵥ htheta j + b h ≤ -affineTightening Dcell D htheta j h`. -/
theorem forall_affineBranchVec_le_zero_iff {K Z n_c n_x n_θ : ℕ}
    {Dcell : Fin K → Set (Fin n_θ → ℝ)} (C : Fin Z → Matrix (Fin n_c) (Fin n_x) ℝ)
    (D : Fin Z → Matrix (Fin n_c) (Fin n_θ) ℝ) (b : Fin Z → Fin n_c → ℝ)
    (htheta : Fin K → Fin n_θ → ℝ) {j : Fin K} (hne : (Dcell j).Nonempty)
    (hbdd : IsBounded (Dcell j)) (h : Fin Z) (x : EuclideanSpace ℝ (Fin n_x)) :
    (∀ θ ∈ Dcell j, affineBranchVec C D b h x θ ≤ 0) ↔
      C h *ᵥ x.ofLp + D h *ᵥ htheta j + b h ≤ -affineTightening Dcell D htheta j h := by
  have hdecomp (θ : Fin n_θ → ℝ) (l : Fin n_c) :
      (D h *ᵥ θ) l = (D h *ᵥ htheta j) l + (D h *ᵥ (θ - htheta j)) l := by
    rw [← Pi.add_apply, ← Matrix.mulVec_add, add_sub_cancel]
  constructor
  · intro hrob l; simp only [Pi.add_apply, Pi.neg_apply]
    suffices affineTightening Dcell D htheta j h l ≤
        -((C h *ᵥ x.ofLp) l + (D h *ᵥ htheta j) l + b h l) by linarith
    refine csSup_le (hne.image _) ?_; rintro _ ⟨θ, hθ, rfl⟩
    have h0 := hrob θ hθ l; simp only [affineBranchVec_apply, Pi.zero_apply, hdecomp θ l] at h0
    linarith
  · intro htight θ hθ l
    have hl := htight l; simp only [Pi.add_apply, Pi.neg_apply] at hl
    have hsup := le_csSup (bddAbove_image_mulVec_sub hbdd (D h) (htheta j) l) ⟨θ, hθ, rfl⟩
    dsimp only at hsup
    rw [← affineTightening_def] at hsup
    change (C h *ᵥ x.ofLp) l + (D h *ᵥ θ) l + b h l ≤ 0
    rw [hdecomp θ l]
    change (C h *ᵥ x.ofLp) l + (D h *ᵥ htheta j) l + b h l ≤
      -affineTightening Dcell D htheta j h l at hl
    linarith [hl, hsup]

/-- Rowwise growth bound `g_h(x, htheta j) - g_h(x, θ) ≤ affineRelaxation Dcell D htheta j h` for
all `θ ∈ Dcell j` when `Dcell j` is bounded. -/
theorem affineBranchVec_sub_le_affineRelaxation {K Z n_c n_x n_θ : ℕ}
    {Dcell : Fin K → Set (Fin n_θ → ℝ)} (C : Fin Z → Matrix (Fin n_c) (Fin n_x) ℝ)
    (D : Fin Z → Matrix (Fin n_c) (Fin n_θ) ℝ) (b : Fin Z → Fin n_c → ℝ)
    (htheta : Fin K → Fin n_θ → ℝ) {j : Fin K} (hbdd : IsBounded (Dcell j))
    (h : Fin Z) (x : EuclideanSpace ℝ (Fin n_x)) {θ : Fin n_θ → ℝ} (hθ : θ ∈ Dcell j) :
    affineBranchVec C D b h x (htheta j) - affineBranchVec C D b h x θ ≤
      affineRelaxation Dcell D htheta j h := by
  intro l
  have hdiff : (affineBranchVec C D b h x (htheta j) - affineBranchVec C D b h x θ) l =
      (D h *ᵥ (htheta j - θ)) l := by
    simp only [Pi.sub_apply, affineBranchVec_apply]
    have hm : (D h *ᵥ (htheta j - θ)) l = (D h *ᵥ htheta j) l - (D h *ᵥ θ) l := by
      rw [Matrix.mulVec_sub, Pi.sub_apply]
    linarith
  rw [hdiff]
  exact le_csSup (bddAbove_image_mulVec_sub' hbdd (D h) (htheta j) l) ⟨θ, hθ, rfl⟩

/-- Any `x` satisfying `affineBranchVec C D b h x θ ≤ 0` for some `θ ∈ Dcell j` satisfies
`C h *ᵥ x.ofLp + D h *ᵥ htheta j + b h ≤ affineRelaxation Dcell D htheta j h`. -/
theorem affineBranchVec_htheta_le_affineRelaxation_of_le_zero {K Z n_c n_x n_θ : ℕ}
    {Dcell : Fin K → Set (Fin n_θ → ℝ)} (C : Fin Z → Matrix (Fin n_c) (Fin n_x) ℝ)
    (D : Fin Z → Matrix (Fin n_c) (Fin n_θ) ℝ) (b : Fin Z → Fin n_c → ℝ)
    (htheta : Fin K → Fin n_θ → ℝ) {j : Fin K} (hbdd : IsBounded (Dcell j))
    (h : Fin Z) (x : EuclideanSpace ℝ (Fin n_x)) {θ : Fin n_θ → ℝ} (hθ : θ ∈ Dcell j)
    (hle : affineBranchVec C D b h x θ ≤ 0) :
    C h *ᵥ x.ofLp + D h *ᵥ htheta j + b h ≤ affineRelaxation Dcell D htheta j h := by
  intro l
  have hgrow := affineBranchVec_sub_le_affineRelaxation C D b htheta hbdd h x hθ l
  have h0 := hle l
  simp only [Pi.sub_apply, affineBranchVec_apply, Pi.add_apply, Pi.zero_apply] at hgrow h0 ⊢
  linarith

/-- Partition-based feasible set `F_{PP_ε}` for affine multi-row constraints. -/
def affinePPFeasibleSet {K Z n_c n_x n_θ : ℕ}
    (X : Set (EuclideanSpace ℝ (Fin n_x))) (Dcell : Fin K → Set (Fin n_θ → ℝ))
    (C : Fin Z → Matrix (Fin n_c) (Fin n_x) ℝ) (D : Fin Z → Matrix (Fin n_c) (Fin n_θ) ℝ)
    (b : Fin Z → Fin n_c → ℝ) (htheta : Fin K → Fin n_θ → ℝ) (hp : Fin K → ℝ) (ε : ℝ) :
    Set (EuclideanSpace ℝ (Fin n_x)) := by
  classical
  exact {x ∈ X | 1 - ε ≤ ∑ j : Fin K,
    if ∃ h : Fin Z, C h *ᵥ x.ofLp + D h *ᵥ htheta j + b h ≤ -affineTightening Dcell D htheta j h
    then hp j else 0}

/-- Definitional unfolding of `affinePPFeasibleSet`. -/
theorem affinePPFeasibleSet_def {K Z n_c n_x n_θ : ℕ}
    (X : Set (EuclideanSpace ℝ (Fin n_x))) (Dcell : Fin K → Set (Fin n_θ → ℝ))
    (C : Fin Z → Matrix (Fin n_c) (Fin n_x) ℝ) (D : Fin Z → Matrix (Fin n_c) (Fin n_θ) ℝ)
    (b : Fin Z → Fin n_c → ℝ) (htheta : Fin K → Fin n_θ → ℝ) (hp : Fin K → ℝ) (ε : ℝ) :
    affinePPFeasibleSet X Dcell C D b htheta hp ε = by
      classical
      exact {x ∈ X | 1 - ε ≤ ∑ j : Fin K,
        if ∃ h : Fin Z, C h *ᵥ x.ofLp + D h *ᵥ htheta j + b h ≤ -affineTightening Dcell D htheta j h
        then hp j else 0} := rfl

/-- Membership characterization for `affinePPFeasibleSet`. -/
@[simp, grind =]
theorem mem_affinePPFeasibleSet_iff {K Z n_c n_x n_θ : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin n_x))} {Dcell : Fin K → Set (Fin n_θ → ℝ)}
    {C : Fin Z → Matrix (Fin n_c) (Fin n_x) ℝ} {D : Fin Z → Matrix (Fin n_c) (Fin n_θ) ℝ}
    {b : Fin Z → Fin n_c → ℝ} {htheta : Fin K → Fin n_θ → ℝ} {hp : Fin K → ℝ} {ε : ℝ}
    {x : EuclideanSpace ℝ (Fin n_x)} :
    x ∈ affinePPFeasibleSet X Dcell C D b htheta hp ε ↔ by
      classical
      exact x ∈ X ∧ 1 - ε ≤ ∑ j : Fin K,
        if ∃ h : Fin Z, C h *ᵥ x.ofLp + D h *ᵥ htheta j + b h ≤ -affineTightening Dcell D htheta j h
        then hp j else 0 := by
  classical
  rfl

/-- Relaxed feasible set `F_{RP_ε}` for affine multi-row constraints. -/
def affineRPFeasibleSet {K Z n_c n_x n_θ : ℕ}
    (X : Set (EuclideanSpace ℝ (Fin n_x))) (Dcell : Fin K → Set (Fin n_θ → ℝ))
    (C : Fin Z → Matrix (Fin n_c) (Fin n_x) ℝ) (D : Fin Z → Matrix (Fin n_c) (Fin n_θ) ℝ)
    (b : Fin Z → Fin n_c → ℝ) (htheta : Fin K → Fin n_θ → ℝ) (hp : Fin K → ℝ) (ε : ℝ) :
    Set (EuclideanSpace ℝ (Fin n_x)) := by
  classical
  exact {x ∈ X | 1 - ε ≤ ∑ j : Fin K,
    if ∃ h : Fin Z, C h *ᵥ x.ofLp + D h *ᵥ htheta j + b h ≤ affineRelaxation Dcell D htheta j h
    then hp j else 0}

/-- Definitional unfolding of `affineRPFeasibleSet`. -/
theorem affineRPFeasibleSet_def {K Z n_c n_x n_θ : ℕ}
    (X : Set (EuclideanSpace ℝ (Fin n_x))) (Dcell : Fin K → Set (Fin n_θ → ℝ))
    (C : Fin Z → Matrix (Fin n_c) (Fin n_x) ℝ) (D : Fin Z → Matrix (Fin n_c) (Fin n_θ) ℝ)
    (b : Fin Z → Fin n_c → ℝ) (htheta : Fin K → Fin n_θ → ℝ) (hp : Fin K → ℝ) (ε : ℝ) :
    affineRPFeasibleSet X Dcell C D b htheta hp ε = by
      classical
      exact {x ∈ X | 1 - ε ≤ ∑ j : Fin K,
        if ∃ h : Fin Z, C h *ᵥ x.ofLp + D h *ᵥ htheta j + b h ≤ affineRelaxation Dcell D htheta j h
        then hp j else 0} := rfl

/-- Membership characterization for `affineRPFeasibleSet`. -/
@[simp, grind =]
theorem mem_affineRPFeasibleSet_iff {K Z n_c n_x n_θ : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin n_x))} {Dcell : Fin K → Set (Fin n_θ → ℝ)}
    {C : Fin Z → Matrix (Fin n_c) (Fin n_x) ℝ} {D : Fin Z → Matrix (Fin n_c) (Fin n_θ) ℝ}
    {b : Fin Z → Fin n_c → ℝ} {htheta : Fin K → Fin n_θ → ℝ} {hp : Fin K → ℝ} {ε : ℝ}
    {x : EuclideanSpace ℝ (Fin n_x)} :
    x ∈ affineRPFeasibleSet X Dcell C D b htheta hp ε ↔ by
      classical
      exact x ∈ X ∧ 1 - ε ≤ ∑ j : Fin K,
        if ∃ h : Fin Z, C h *ᵥ x.ofLp + D h *ᵥ htheta j + b h ≤ affineRelaxation Dcell D htheta j h
        then hp j else 0 := by
  classical
  rfl

/-- When every cell `Dcell j` is nonempty and bounded, `affinePPFeasibleSet` coincides with the
robustified partition feasible set `{x ∈ X | 1 - ε ≤ ∑ j, if ∃ h, ∀ θ ∈ Dcell j, g_h ≤ 0 ...}`. -/
theorem affinePPFeasibleSet_eq_robust {K Z n_c n_x n_θ : ℕ}
    (X : Set (EuclideanSpace ℝ (Fin n_x))) {Dcell : Fin K → Set (Fin n_θ → ℝ)}
    (C : Fin Z → Matrix (Fin n_c) (Fin n_x) ℝ) (D : Fin Z → Matrix (Fin n_c) (Fin n_θ) ℝ)
    (b : Fin Z → Fin n_c → ℝ) (htheta : Fin K → Fin n_θ → ℝ) (hp : Fin K → ℝ) (ε : ℝ)
    (hne : ∀ j, (Dcell j).Nonempty) (hbdd : ∀ j, IsBounded (Dcell j)) :
    affinePPFeasibleSet X Dcell C D b htheta hp ε = by
      classical
      exact {x ∈ X | 1 - ε ≤ ∑ j : Fin K,
        if ∃ h : Fin Z, ∀ θ ∈ Dcell j, affineBranchVec C D b h x θ ≤ 0 then hp j else 0} := by
  classical
  ext x; simp only [affinePPFeasibleSet, Set.mem_ofPred_eq,
    forall_affineBranchVec_le_zero_iff C D b htheta (hne _) (hbdd _)]

/-- Monotonicity and inclusion `affinePPFeasibleSet ... ε₁ ⊆ affineRPFeasibleSet ... ε₂` when
`ε₁ ≤ ε₂`, `hp ≥ 0`, and every cell `Dcell j` is nonempty and bounded. -/
theorem affinePPFeasibleSet_subset_affineRPFeasibleSet {K Z n_c n_x n_θ : ℕ}
    (X : Set (EuclideanSpace ℝ (Fin n_x))) {Dcell : Fin K → Set (Fin n_θ → ℝ)}
    (C : Fin Z → Matrix (Fin n_c) (Fin n_x) ℝ) (D : Fin Z → Matrix (Fin n_c) (Fin n_θ) ℝ)
    (b : Fin Z → Fin n_c → ℝ) (htheta : Fin K → Fin n_θ → ℝ)
    {hp : Fin K → ℝ} (hp_nonneg : ∀ j, 0 ≤ hp j) {ε₁ ε₂ : ℝ} (hε : ε₁ ≤ ε₂)
    (hne : ∀ j, (Dcell j).Nonempty) (hbdd : ∀ j, IsBounded (Dcell j)) :
    affinePPFeasibleSet X Dcell C D b htheta hp ε₁ ⊆
      affineRPFeasibleSet X Dcell C D b htheta hp ε₂ := by
  classical
  rintro x ⟨hxX, hsum⟩; refine ⟨hxX, ?_⟩
  have hle_sum :
      (∑ j : Fin K,
        if ∃ h : Fin Z, C h *ᵥ x.ofLp + D h *ᵥ htheta j + b h ≤ -affineTightening Dcell D htheta j h
        then hp j else 0) ≤
      ∑ j : Fin K,
        if ∃ h : Fin Z, C h *ᵥ x.ofLp + D h *ᵥ htheta j + b h ≤ affineRelaxation Dcell D htheta j h
        then hp j else 0 := Finset.sum_le_sum fun j _ ↦ by
    split_ifs with h₁ h₂
    · exact le_rfl
    · obtain ⟨h, hh⟩ := h₁; refine (h₂ ⟨h, fun l ↦ ?_⟩).elim
      have h0 := affineTightening_add_affineRelaxation_nonneg D htheta (hne j) (hbdd j) h l
      have hhl := hh l; simp only [Pi.neg_apply] at hhl; linarith
    · exact hp_nonneg j
    · exact le_rfl
  linarith

/-- Exact disjunctive union decomposition of `affinePPFeasibleSet` over cell subsets `J` with
`1 - ε ≤ ∑ j ∈ J, hp j` and mode assignments `h_sel : J → Fin Z` (for `hp ≥ 0`). -/
theorem affinePPFeasibleSet_eq_biUnion_modeSelection {K Z n_c n_x n_θ : ℕ}
    (X : Set (EuclideanSpace ℝ (Fin n_x))) (Dcell : Fin K → Set (Fin n_θ → ℝ))
    (C : Fin Z → Matrix (Fin n_c) (Fin n_x) ℝ) (D : Fin Z → Matrix (Fin n_c) (Fin n_θ) ℝ)
    (b : Fin Z → Fin n_c → ℝ) (htheta : Fin K → Fin n_θ → ℝ)
    {hp : Fin K → ℝ} (hp_nonneg : ∀ j, 0 ≤ hp j) (ε : ℝ) :
    affinePPFeasibleSet X Dcell C D b htheta hp ε =
      ⋃ (J : Finset (Fin K)) (_ : 1 - ε ≤ ∑ j ∈ J, hp j) (h_sel : J → Fin Z),
        {x ∈ X | ∀ j : J, C (h_sel j) *ᵥ x.ofLp + D (h_sel j) *ᵥ htheta j.1 + b (h_sel j) ≤
          -affineTightening Dcell D htheta j.1 (h_sel j)} := by
  classical
  ext x; simp only [affinePPFeasibleSet, Set.mem_ofPred_eq, mem_iUnion, exists_prop]
  constructor
  · rintro ⟨hxX, hsum⟩
    let J : Finset (Fin K) := Finset.univ.filter fun j ↦
      ∃ h : Fin Z, C h *ᵥ x.ofLp + D h *ᵥ htheta j + b h ≤ -affineTightening Dcell D htheta j h
    choose h_sel hh_sel using fun j : J ↦ (Finset.mem_filter.mp j.2).2
    exact ⟨J, by rwa [Finset.sum_filter], h_sel, hxX, hh_sel⟩
  · rintro ⟨J, hJ_sum, h_sel, hxX, hh_sel⟩; refine ⟨hxX, hJ_sum.trans ?_⟩
    rw [← Finset.sum_filter]
    exact Finset.sum_le_sum_of_subset_of_nonneg
      (fun j hj ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ j, ⟨h_sel ⟨j, hj⟩, hh_sel ⟨j, hj⟩⟩⟩)
      (fun j _ _ ↦ hp_nonneg j)

/-- Exact disjunctive union decomposition of `affineRPFeasibleSet` over cell subsets `J` with
`1 - ε ≤ ∑ j ∈ J, hp j` and mode assignments `h_sel : J → Fin Z` (for `hp ≥ 0`). -/
theorem affineRPFeasibleSet_eq_biUnion_modeSelection {K Z n_c n_x n_θ : ℕ}
    (X : Set (EuclideanSpace ℝ (Fin n_x))) (Dcell : Fin K → Set (Fin n_θ → ℝ))
    (C : Fin Z → Matrix (Fin n_c) (Fin n_x) ℝ) (D : Fin Z → Matrix (Fin n_c) (Fin n_θ) ℝ)
    (b : Fin Z → Fin n_c → ℝ) (htheta : Fin K → Fin n_θ → ℝ)
    {hp : Fin K → ℝ} (hp_nonneg : ∀ j, 0 ≤ hp j) (ε : ℝ) :
    affineRPFeasibleSet X Dcell C D b htheta hp ε =
      ⋃ (J : Finset (Fin K)) (_ : 1 - ε ≤ ∑ j ∈ J, hp j) (h_sel : J → Fin Z),
        {x ∈ X | ∀ j : J, C (h_sel j) *ᵥ x.ofLp + D (h_sel j) *ᵥ htheta j.1 + b (h_sel j) ≤
          affineRelaxation Dcell D htheta j.1 (h_sel j)} := by
  classical
  ext x; simp only [affineRPFeasibleSet, Set.mem_ofPred_eq, mem_iUnion, exists_prop]
  constructor
  · rintro ⟨hxX, hsum⟩
    let J : Finset (Fin K) := Finset.univ.filter fun j ↦
      ∃ h : Fin Z, C h *ᵥ x.ofLp + D h *ᵥ htheta j + b h ≤ affineRelaxation Dcell D htheta j h
    choose h_sel hh_sel using fun j : J ↦ (Finset.mem_filter.mp j.2).2
    exact ⟨J, by rwa [Finset.sum_filter], h_sel, hxX, hh_sel⟩
  · rintro ⟨J, hJ_sum, h_sel, hxX, hh_sel⟩; refine ⟨hxX, hJ_sum.trans ?_⟩
    rw [← Finset.sum_filter]
    exact Finset.sum_le_sum_of_subset_of_nonneg
      (fun j hj ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ j, ⟨h_sel ⟨j, hj⟩, hh_sel ⟨j, hj⟩⟩⟩)
      (fun j _ _ ↦ hp_nonneg j)

/-- Stacked tightened piece `{x | ∀ h ∈ H_k, ∀ j ∈ J_k, C_h x + D_h htheta_j + b_h ≤ -τ}`. -/
def affineStackedPPPiece {K Z n_c n_x n_θ : ℕ}
    (Dcell : Fin K → Set (Fin n_θ → ℝ))
    (C : Fin Z → Matrix (Fin n_c) (Fin n_x) ℝ) (D : Fin Z → Matrix (Fin n_c) (Fin n_θ) ℝ)
    (b : Fin Z → Fin n_c → ℝ) (htheta : Fin K → Fin n_θ → ℝ)
    (H_k : Finset (Fin Z)) (J_k : Finset (Fin K)) : Set (EuclideanSpace ℝ (Fin n_x)) :=
  {x | ∀ h ∈ H_k, ∀ j ∈ J_k,
    C h *ᵥ x.ofLp + D h *ᵥ htheta j + b h ≤ -affineTightening Dcell D htheta j h}

/-- Definitional unfolding of `affineStackedPPPiece`. -/
theorem affineStackedPPPiece_def {K Z n_c n_x n_θ : ℕ}
    (Dcell : Fin K → Set (Fin n_θ → ℝ))
    (C : Fin Z → Matrix (Fin n_c) (Fin n_x) ℝ) (D : Fin Z → Matrix (Fin n_c) (Fin n_θ) ℝ)
    (b : Fin Z → Fin n_c → ℝ) (htheta : Fin K → Fin n_θ → ℝ)
    (H_k : Finset (Fin Z)) (J_k : Finset (Fin K)) :
    affineStackedPPPiece Dcell C D b htheta H_k J_k =
      {x | ∀ h ∈ H_k, ∀ j ∈ J_k,
        C h *ᵥ x.ofLp + D h *ᵥ htheta j + b h ≤ -affineTightening Dcell D htheta j h} := rfl

/-- Membership characterization for `affineStackedPPPiece`. -/
@[simp, grind =]
theorem mem_affineStackedPPPiece_iff {K Z n_c n_x n_θ : ℕ}
    {Dcell : Fin K → Set (Fin n_θ → ℝ)}
    {C : Fin Z → Matrix (Fin n_c) (Fin n_x) ℝ} {D : Fin Z → Matrix (Fin n_c) (Fin n_θ) ℝ}
    {b : Fin Z → Fin n_c → ℝ} {htheta : Fin K → Fin n_θ → ℝ}
    {H_k : Finset (Fin Z)} {J_k : Finset (Fin K)} {x : EuclideanSpace ℝ (Fin n_x)} :
    x ∈ affineStackedPPPiece Dcell C D b htheta H_k J_k ↔
      ∀ h ∈ H_k, ∀ j ∈ J_k,
        C h *ᵥ x.ofLp + D h *ᵥ htheta j + b h ≤ -affineTightening Dcell D htheta j h := Iff.rfl

/-- Stacked relaxed piece `{x | ∀ h ∈ H_k, ∀ j ∈ J_k, C_h x + D_h htheta_j + b_h ≤ γ}`. -/
def affineStackedRPPiece {K Z n_c n_x n_θ : ℕ}
    (Dcell : Fin K → Set (Fin n_θ → ℝ))
    (C : Fin Z → Matrix (Fin n_c) (Fin n_x) ℝ) (D : Fin Z → Matrix (Fin n_c) (Fin n_θ) ℝ)
    (b : Fin Z → Fin n_c → ℝ) (htheta : Fin K → Fin n_θ → ℝ)
    (H_k : Finset (Fin Z)) (J_k : Finset (Fin K)) : Set (EuclideanSpace ℝ (Fin n_x)) :=
  {x | ∀ h ∈ H_k, ∀ j ∈ J_k,
    C h *ᵥ x.ofLp + D h *ᵥ htheta j + b h ≤ affineRelaxation Dcell D htheta j h}

/-- Definitional unfolding of `affineStackedRPPiece`. -/
theorem affineStackedRPPiece_def {K Z n_c n_x n_θ : ℕ}
    (Dcell : Fin K → Set (Fin n_θ → ℝ))
    (C : Fin Z → Matrix (Fin n_c) (Fin n_x) ℝ) (D : Fin Z → Matrix (Fin n_c) (Fin n_θ) ℝ)
    (b : Fin Z → Fin n_c → ℝ) (htheta : Fin K → Fin n_θ → ℝ)
    (H_k : Finset (Fin Z)) (J_k : Finset (Fin K)) :
    affineStackedRPPiece Dcell C D b htheta H_k J_k =
      {x | ∀ h ∈ H_k, ∀ j ∈ J_k,
        C h *ᵥ x.ofLp + D h *ᵥ htheta j + b h ≤ affineRelaxation Dcell D htheta j h} := rfl

/-- Membership characterization for `affineStackedRPPiece`. -/
@[simp, grind =]
theorem mem_affineStackedRPPiece_iff {K Z n_c n_x n_θ : ℕ}
    {Dcell : Fin K → Set (Fin n_θ → ℝ)}
    {C : Fin Z → Matrix (Fin n_c) (Fin n_x) ℝ} {D : Fin Z → Matrix (Fin n_c) (Fin n_θ) ℝ}
    {b : Fin Z → Fin n_c → ℝ} {htheta : Fin K → Fin n_θ → ℝ}
    {H_k : Finset (Fin Z)} {J_k : Finset (Fin K)} {x : EuclideanSpace ℝ (Fin n_x)} :
    x ∈ affineStackedRPPiece Dcell C D b htheta H_k J_k ↔
      ∀ h ∈ H_k, ∀ j ∈ J_k,
        C h *ᵥ x.ofLp + D h *ᵥ htheta j + b h ≤ affineRelaxation Dcell D htheta j h := Iff.rfl

/-! ### 4. Submatrix singular values and Hoffman–singular-value polytope Hausdorff bounds -/

/-- `Mᵀ.minSingularValue = M.minSingularValue` for every square real matrix `M`. -/
@[simp]
theorem matrix_minSingularValue_transpose {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    Mᵀ.minSingularValue = M.minSingularValue := by
  simp only [Matrix.minSingularValue_def, Fintype.card_fin]
  have hadj : Matrix.toEuclideanLin Mᵀ = LinearMap.adjoint (Matrix.toEuclideanLin M) := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial,
      Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
  rw [hadj, LinearMap.singularValues_adjoint]

/-- Right multiplication by an orthogonal matrix preserves `Matrix.minSingularValue`. -/
theorem matrix_minSingularValue_mul_unitary {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (U : Matrix.unitaryGroup (Fin n) ℝ) :
    (M * (U : Matrix (Fin n) (Fin n) ℝ)).minSingularValue = M.minSingularValue := by
  simp only [Matrix.minSingularValue_def, Matrix.singularValues_toEuclideanLin_mul_unitary]

/-- Left multiplication by an orthogonal matrix preserves `Matrix.minSingularValue`. -/
theorem matrix_minSingularValue_unitary_mul {n : ℕ} (U : Matrix.unitaryGroup (Fin n) ℝ)
    (M : Matrix (Fin n) (Fin n) ℝ) :
    ((U : Matrix (Fin n) (Fin n) ℝ) * M).minSingularValue = M.minSingularValue := by
  simp only [Matrix.minSingularValue_def, Matrix.singularValues_toEuclideanLin_unitary_mul]

/-- The smallest singular value of a `1 × 1` real matrix `M` is `|M 0 0|`. -/
theorem matrix_minSingularValue_finOne (M : Matrix (Fin 1) (Fin 1) ℝ) :
    M.minSingularValue = |M 0 0| := by
  rw [Matrix.minSingularValue_def, Fintype.card_fin, Nat.sub_self]
  let e := EuclideanSpace.basisFun (Fin 1) ℝ
  have hM : M = Matrix.diagonal (fun _ : Fin 1 ↦ M 0 0) := by
    ext i j; rw [Subsingleton.elim i 0, Subsingleton.elim j 0]; simp
  conv_lhs => rw [hM]
  rw [Matrix.toEuclideanLin_eq_toLin_orthonormal]
  simpa [e, Real.norm_eq_abs] using
    Matrix.singularValues_toLin_diagonal e (fun _ : Fin 1 ↦ M 0 0) (Equiv.refl (Fin 1))
      (fun _ _ _ ↦ le_rfl) (0 : Fin 1)

/-- Every orthogonal `n × n` real matrix (`0 < n`) has `Matrix.minSingularValue = 1`. -/
theorem matrix_minSingularValue_of_mem_unitaryGroup {n : ℕ} (hn : 0 < n)
    (U : Matrix.unitaryGroup (Fin n) ℝ) :
    (U : Matrix (Fin n) (Fin n) ℝ).minSingularValue = 1 := by
  rw [Matrix.minSingularValue_def, Fintype.card_fin]
  have h1 : (U : Matrix (Fin n) (Fin n) ℝ) =
      (U : Matrix (Fin n) (Fin n) ℝ) * Matrix.diagonal (fun _ : Fin n ↦ (1 : ℝ)) *
        (1 : Matrix.unitaryGroup (Fin n) ℝ) := by simp
  exact Matrix.singularValues_toEuclideanLin_of_unitary_mul_diagonal_mul_unitary
    (U : Matrix (Fin n) (Fin n) ℝ) (fun _ ↦ 1) (fun _ ↦ zero_le_one)
    (fun _ _ _ ↦ le_rfl) U 1 h1 ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩

/-- Scaling a matrix by `c : ℝ` scales its `Matrix.minSingularValue` by `|c|`. -/
theorem matrix_minSingularValue_smul {n : ℕ} (c : ℝ) (M : Matrix (Fin n) (Fin n) ℝ) :
    (c • M).minSingularValue = |c| * M.minSingularValue := by
  rw [Matrix.minSingularValue_def, Matrix.minSingularValue_def, map_smul,
    LinearMap.singularValues_smul, Finsupp.smul_apply, smul_eq_mul, Real.norm_eq_abs]

/-- For `0 < n` and any invertible `M : Matrix (Fin n) (Fin n) ℝ`, `0 < M.minSingularValue`. -/
theorem matrix_minSingularValue_pos_of_isUnit_det {n : ℕ} (hn : 0 < n)
    {M : Matrix (Fin n) (Fin n) ℝ} (hM : IsUnit M.det) : 0 < M.minSingularValue := by
  rw [Matrix.minSingularValue_def, Fintype.card_fin]
  let g : GL (Fin n) ℝ := ((Matrix.isUnit_iff_isUnit_det M).mpr hM).unit
  exact Matrix.singularValues_pos_of_mem_gl g ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩

/-- Minimum over all invertible `n × n` row-submatrices `A.submatrix e id` (`e : Fin n → κ`) of
`(A.submatrix e id).minSingularValue` (`0` when `n = 0` or no invertible `n × n` submatrix exists).
-/
def minSubmatrixSingularValue {κ : Type*} [Fintype κ] {n : ℕ} (A : Matrix κ (Fin n) ℝ) : ℝ := by
  classical
  let S : Finset (Fin n → κ) := Finset.univ.filter fun e ↦ IsUnit (A.submatrix e id).det
  exact if h : S.Nonempty then S.inf' h (fun e ↦ (A.submatrix e id).minSingularValue) else 0

/-- Definitional unfolding of `minSubmatrixSingularValue`. -/
theorem minSubmatrixSingularValue_def {κ : Type*} [Fintype κ] {n : ℕ} (A : Matrix κ (Fin n) ℝ) :
    minSubmatrixSingularValue A = by
      classical
      let S : Finset (Fin n → κ) := Finset.univ.filter fun e ↦ IsUnit (A.submatrix e id).det
      exact if h : S.Nonempty then
        S.inf' h (fun e ↦ (A.submatrix e id).minSingularValue) else 0 := rfl

/-- `minSubmatrixSingularValue A` is always nonnegative. -/
theorem minSubmatrixSingularValue_nonneg {κ : Type*} [Fintype κ] {n : ℕ}
    (A : Matrix κ (Fin n) ℝ) : 0 ≤ minSubmatrixSingularValue A := by
  classical
  rw [minSubmatrixSingularValue_def]; dsimp only; split_ifs with h
  · exact (Finset.le_inf'_iff h _).mpr fun _ _ ↦ Matrix.minSingularValue_nonneg _
  · exact le_rfl

/-- For every `e : Fin n → κ` with `IsUnit (A.submatrix e id).det`,
`minSubmatrixSingularValue A ≤ (A.submatrix e id).minSingularValue`. -/
theorem minSubmatrixSingularValue_le_of_isUnit_det {κ : Type*} [Fintype κ] {n : ℕ}
    (A : Matrix κ (Fin n) ℝ) {e : Fin n → κ} (he : IsUnit (A.submatrix e id).det) :
    minSubmatrixSingularValue A ≤ (A.submatrix e id).minSingularValue := by
  classical
  rw [minSubmatrixSingularValue_def]; dsimp only; split_ifs with h
  · exact Finset.inf'_le _ (Finset.mem_filter.mpr ⟨Finset.mem_univ e, he⟩)
  · exact (h ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ e, he⟩⟩).elim

/-- Any `e : Fin n → κ` producing an invertible `n × n` submatrix `A.submatrix e id` is injective.
-/
theorem injective_of_isUnit_det_submatrix {κ : Type*} {n : ℕ} (A : Matrix κ (Fin n) ℝ)
    {e : Fin n → κ} (he : IsUnit (A.submatrix e id).det) : Function.Injective e := by
  intro i j hij; by_contra hne
  exact he.ne_zero (Matrix.det_zero_of_row_eq hne (by ext c; simp [hij]))

/-- Right multiplication of `A : Matrix κ (Fin n) ℝ` by an `n × n` orthogonal matrix `U` preserves
`minSubmatrixSingularValue`. -/
theorem minSubmatrixSingularValue_mul_unitary {κ : Type*} [Fintype κ] {n : ℕ}
    (A : Matrix κ (Fin n) ℝ) (U : Matrix.unitaryGroup (Fin n) ℝ) :
    minSubmatrixSingularValue (A * (U : Matrix (Fin n) (Fin n) ℝ)) =
      minSubmatrixSingularValue A := by
  classical
  have hU_det := Matrix.UnitaryGroup.det_isUnit U
  have hsub (e : Fin n → κ) :
      (A * (U : Matrix (Fin n) (Fin n) ℝ)).submatrix e id =
        (A.submatrix e id) * (U : Matrix (Fin n) (Fin n) ℝ) := by ext i j; simp [Matrix.mul_apply]
  have hiff (e : Fin n → κ) :
      IsUnit ((A * (U : Matrix (Fin n) (Fin n) ℝ)).submatrix e id).det ↔
        IsUnit (A.submatrix e id).det := by
    rw [hsub e, Matrix.det_mul]; exact ⟨fun h ↦ isUnit_of_mul_isUnit_left h, fun h ↦ h.mul hU_det⟩
  have hset :
      (Finset.univ.filter fun e : Fin n → κ ↦
        IsUnit ((A * (U : Matrix (Fin n) (Fin n) ℝ)).submatrix e id).det) =
      (Finset.univ.filter fun e : Fin n → κ ↦ IsUnit (A.submatrix e id).det) := by
    ext e; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hiff e]
  simp only [minSubmatrixSingularValue_def, hset]; split_ifs with h
  · exact Finset.inf'_congr h rfl fun e _ ↦ by rw [hsub e, matrix_minSingularValue_mul_unitary]
  · rfl

/-- Tightened half-space polyhedron `{x : EuclideanSpace ℝ (Fin n) | A *ᵥ x.ofLp ≤ b - τ}`. -/
def polytopeTightSet {κ : Type*} {n : ℕ}
    (A : Matrix κ (Fin n) ℝ) (b τ : κ → ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x : EuclideanSpace ℝ (Fin n) | A *ᵥ x.ofLp ≤ b - τ}

/-- Definitional unfolding of `polytopeTightSet`. -/
theorem polytopeTightSet_def {κ : Type*} {n : ℕ}
    (A : Matrix κ (Fin n) ℝ) (b τ : κ → ℝ) :
    polytopeTightSet A b τ = {x : EuclideanSpace ℝ (Fin n) | A *ᵥ x.ofLp ≤ b - τ} := rfl

/-- Membership characterization for `polytopeTightSet`. -/
@[simp, grind =]
theorem mem_polytopeTightSet_iff {κ : Type*} {n : ℕ}
    {A : Matrix κ (Fin n) ℝ} {b τ : κ → ℝ} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ polytopeTightSet A b τ ↔ A *ᵥ x.ofLp ≤ b - τ := Iff.rfl

/-- Relaxed half-space polyhedron `{x : EuclideanSpace ℝ (Fin n) | A *ᵥ x.ofLp ≤ b + γ}`. -/
def polytopeRelaxSet {κ : Type*} {n : ℕ}
    (A : Matrix κ (Fin n) ℝ) (b γ : κ → ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x : EuclideanSpace ℝ (Fin n) | A *ᵥ x.ofLp ≤ b + γ}

/-- Definitional unfolding of `polytopeRelaxSet`. -/
theorem polytopeRelaxSet_def {κ : Type*} {n : ℕ}
    (A : Matrix κ (Fin n) ℝ) (b γ : κ → ℝ) :
    polytopeRelaxSet A b γ = {x : EuclideanSpace ℝ (Fin n) | A *ᵥ x.ofLp ≤ b + γ} := rfl

/-- Membership characterization for `polytopeRelaxSet`. -/
@[simp, grind =]
theorem mem_polytopeRelaxSet_iff {κ : Type*} {n : ℕ}
    {A : Matrix κ (Fin n) ℝ} {b γ : κ → ℝ} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ polytopeRelaxSet A b γ ↔ A *ᵥ x.ofLp ≤ b + γ := Iff.rfl

private lemma polytopeSet_eq_inner {κ : Type*} {n : ℕ}
    (A : Matrix κ (Fin n) ℝ) (η : κ → ℝ) :
    polytopeRelaxSet A η 0 =
      {x : EuclideanSpace ℝ (Fin n) | ∀ r : κ, ⟪WithLp.toLp 2 (A r), x⟫ ≤ η r} := by
  ext x; simp only [mem_polytopeRelaxSet_iff, add_zero, Set.mem_ofPred_eq, Pi.le_def]
  refine forall_congr' fun r ↦ ?_
  have hinner : ⟪WithLp.toLp 2 (A r), x⟫ = (A *ᵥ x.ofLp) r := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [star_trivial, dotProduct, Matrix.mulVec]
    exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
  rw [hinner]

/-- Every half-space polyhedron `polytopeTightSet A b τ` is closed. -/
theorem isClosed_polytopeTightSet {κ : Type*} [Finite κ] {n : ℕ}
    (A : Matrix κ (Fin n) ℝ) (b τ : κ → ℝ) : IsClosed (polytopeTightSet A b τ) := by
  have heq : polytopeTightSet A b τ = polytopeRelaxSet A (b - τ) 0 := by ext x; simp
  rw [heq, polytopeSet_eq_inner]
  exact (TauCeti.isConvexPolyhedron_halfspaceInter (fun r ↦ WithLp.toLp 2 (A r)) (b - τ)).isClosed

/-- Every half-space polyhedron `polytopeRelaxSet A b γ` is closed. -/
theorem isClosed_polytopeRelaxSet {κ : Type*} [Finite κ] {n : ℕ}
    (A : Matrix κ (Fin n) ℝ) (b γ : κ → ℝ) : IsClosed (polytopeRelaxSet A b γ) := by
  have heq : polytopeRelaxSet A b γ = polytopeRelaxSet A (b + γ) 0 := by ext x; simp
  rw [heq, polytopeSet_eq_inner]
  exact (TauCeti.isConvexPolyhedron_halfspaceInter (fun r ↦ WithLp.toLp 2 (A r)) (b + γ)).isClosed

/-- Whenever `0 ≤ τ + γ` componentwise, `polytopeTightSet A b τ ⊆ polytopeRelaxSet A b γ`. -/
theorem polytopeTightSet_subset_polytopeRelaxSet {κ : Type*} {n : ℕ}
    (A : Matrix κ (Fin n) ℝ) (b τ γ : κ → ℝ) (hτγ : 0 ≤ τ + γ) :
    polytopeTightSet A b τ ⊆ polytopeRelaxSet A b γ := fun _ hx r ↦ by
  have hxr := hx r; have hr := hτγ r
  simp only [Pi.sub_apply, Pi.add_apply, Pi.zero_apply] at hxr hr ⊢; linarith

private lemma span_rows_eq_top_of_nonempty_isBounded {κ : Type*} {n : ℕ}
    {A : Matrix κ (Fin n) ℝ} {b γ : κ → ℝ}
    (hne : (polytopeRelaxSet A b γ).Nonempty) (hbdd : IsBounded (polytopeRelaxSet A b γ)) :
    Submodule.span ℝ (Set.range fun r : κ ↦ WithLp.toLp 2 (A r)) = ⊤ := by
  by_contra hne_top
  let W : Submodule ℝ (EuclideanSpace ℝ (Fin n)) :=
    Submodule.span ℝ (Set.range fun r : κ ↦ WithLp.toLp 2 (A r))
  obtain ⟨v, hvW, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (fun hbot : Wᗮ = ⊥ ↦ hne_top (Submodule.orthogonal_eq_bot_iff.mp hbot))
  have hAv (r : κ) : (A *ᵥ v.ofLp) r = 0 := by
    have horth : ⟪WithLp.toLp 2 (A r), v⟫ = 0 :=
      (Submodule.mem_orthogonal W v).mp hvW _ (Submodule.subset_span (mem_range_self r))
    rw [EuclideanSpace.inner_eq_star_dotProduct] at horth
    simpa only [star_trivial, dotProduct, Matrix.mulVec, mul_comm] using horth
  obtain ⟨y₀, hy₀⟩ := hne; obtain ⟨R, hR⟩ := hbdd.subset_closedBall y₀
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv0
  let t : ℝ := (max R 0 + 1) / ‖v‖; have ht_pos : 0 < t := div_pos (by positivity) hv_pos
  have hmem : y₀ + t • v ∈ polytopeRelaxSet A b γ := fun r ↦ by
    change (A *ᵥ (y₀.ofLp + t • v.ofLp)) r ≤ (b + γ) r
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply, hAv r, smul_zero,
      add_zero]
    exact hy₀ r
  have hdist : dist (y₀ + t • v) y₀ ≤ R := mem_closedBall.mp (hR hmem)
  rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht_pos.le,
    div_mul_cancel₀ _ hv_pos.ne'] at hdist
  linarith [le_max_left R 0]

private lemma isUnit_det_submatrix_of_linearIndependent {κ : Type*} {n : ℕ}
    (A : Matrix κ (Fin n) ℝ) {e : Fin n → κ}
    (hli : LinearIndependent ℝ (fun i : Fin n ↦ WithLp.toLp 2 (A (e i)))) :
    IsUnit (A.submatrix e id).det := by
  rw [← Matrix.isUnit_iff_isUnit_det, ← Matrix.linearIndependent_row_iff_isUnit]
  exact hli.map' (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).toLinearMap
    (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).ker

private lemma exists_submatrix_extension_of_span_eq_top {κ : Type*} [Finite κ]
    {n : ℕ} (A : Matrix κ (Fin n) ℝ) {J : Finset κ}
    (hJ : LinearIndependent ℝ (fun j : J ↦ WithLp.toLp 2 (A j.1)))
    (hspan : Submodule.span ℝ (Set.range fun r : κ ↦ WithLp.toLp 2 (A r)) = ⊤) :
    ∃ (B : Finset κ) (e : Fin n ≃ B), J ⊆ B ∧
      IsUnit (A.submatrix (fun i ↦ (e i).1) id).det := by
  classical
  let _ := Fintype.ofFinite κ
  let a : κ → EuclideanSpace ℝ (Fin n) := fun r ↦ WithLp.toLp 2 (A r)
  have hJ_on : LinearIndepOn ℝ a (J : Set κ) := hJ
  obtain ⟨B_set, _, hJB_sub, hB_span, hB_li⟩ :=
    exists_linearIndepOn_extension hJ_on (Set.subset_univ (J : Set κ))
  let B : Finset κ := B_set.toFinset
  have hB_coe : (B : Set κ) = B_set := Set.coe_toFinset B_set
  have hJB : J ⊆ B := Finset.coe_subset.mp (by rwa [hB_coe])
  have hspanB : Submodule.span ℝ (Set.range fun r : B ↦ a r.1) = ⊤ := by
    have himg : a '' B_set = Set.range (fun r : B ↦ a r.1) := by rw [← hB_coe]; ext x; simp
    rw [← himg]; exact top_unique (hspan ▸ Set.image_univ (f := a) ▸ Submodule.span_le.mpr hB_span)
  have hliB : LinearIndependent ℝ (fun r : B ↦ a r.1) := by
    change LinearIndepOn ℝ a (B : Set κ); rwa [hB_coe]
  let bBasis := Module.Basis.mk hliB hspanB.ge
  have hcard : Fintype.card B = n := by
    have hfr := Module.finrank_eq_card_basis bBasis
    rw [finrank_euclideanSpace, Fintype.card_fin] at hfr; exact hfr.symm
  let e : Fin n ≃ B := (Fintype.equivFinOfCardEq hcard).symm
  exact ⟨B, e, hJB, isUnit_det_submatrix_of_linearIndependent A (hliB.comp e e.injective)⟩

/-- If `0 < n` and `polytopeRelaxSet A b γ` is nonempty and bounded, then `A` possesses at least one
invertible `n × n` row-submatrix and `0 < minSubmatrixSingularValue A`. -/
theorem minSubmatrixSingularValue_pos_of_nonempty_isBounded {κ : Type*} [Fintype κ] {n : ℕ}
    (hn : 0 < n) {A : Matrix κ (Fin n) ℝ} {b γ : κ → ℝ}
    (hne : (polytopeRelaxSet A b γ).Nonempty) (hbdd : IsBounded (polytopeRelaxSet A b γ)) :
    0 < minSubmatrixSingularValue A := by
  classical
  have hspan := span_rows_eq_top_of_nonempty_isBounded hne hbdd
  obtain ⟨_, e, _, he_unit⟩ := exists_submatrix_extension_of_span_eq_top A
    (J := ∅) linearIndependent_empty_type hspan
  rw [minSubmatrixSingularValue_def]; dsimp only; split_ifs with hS
  · exact (Finset.lt_inf'_iff hS).mpr fun f hf ↦
      matrix_minSingularValue_pos_of_isUnit_det hn (Finset.mem_filter.mp hf).2
  · exact (hS ⟨fun i ↦ (e i).1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, he_unit⟩⟩).elim

/-- **Sharp submatrix-wise Hoffman–singular-value polytope Hausdorff bound.** Let
`P_tight = polytopeTightSet A b τ` and `P_relax = polytopeRelaxSet A b γ` with `0 < n`,
`0 ≤ τ + γ`, `P_tight.Nonempty`, and `IsBounded P_relax`. Then the set `S` of invertible `n × n`
row selections `e : Fin n → κ` is nonempty and `Metric.hausdorffDist P_tight P_relax` is bounded by
`max_{e ∈ S} ‖(γ + τ) ∘ e‖₂ / (A.submatrix e id).minSingularValue`. -/
theorem hausdorffDist_polytope_tight_relax_le_sup_submatrix {κ : Type*} [Fintype κ] {n : ℕ}
    (hn : 0 < n) (A : Matrix κ (Fin n) ℝ) (b τ γ : κ → ℝ) (hτγ : 0 ≤ τ + γ)
    (hne_tight : (polytopeTightSet A b τ).Nonempty)
    (hbdd_relax : IsBounded (polytopeRelaxSet A b γ)) :
    by
      classical
      let S : Finset (Fin n → κ) := Finset.univ.filter fun e ↦ IsUnit (A.submatrix e id).det
      exact ∃ hS : S.Nonempty,
        Metric.hausdorffDist (polytopeTightSet A b τ) (polytopeRelaxSet A b γ) ≤
          S.sup' hS (fun e ↦
            ‖WithLp.toLp 2 (fun i : Fin n ↦ (γ + τ) (e i))‖ /
              (A.submatrix e id).minSingularValue) := by
  classical
  let S : Finset (Fin n → κ) := Finset.univ.filter fun e ↦ IsUnit (A.submatrix e id).det
  have hsub_set := polytopeTightSet_subset_polytopeRelaxSet A b τ γ hτγ
  have hspan := span_rows_eq_top_of_nonempty_isBounded (hne_tight.mono hsub_set) hbdd_relax
  have hS : S.Nonempty := by
    obtain ⟨_, e, _, he⟩ := exists_submatrix_extension_of_span_eq_top A
      (J := ∅) linearIndependent_empty_type hspan
    exact ⟨fun i ↦ (e i).1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩⟩
  refine ⟨hS, ?_⟩
  let gFun : (Fin n → κ) → ℝ := fun e ↦
    ‖WithLp.toLp 2 (fun i : Fin n ↦ (γ + τ) (e i))‖ / (A.submatrix e id).minSingularValue
  let M : ℝ := S.sup' hS gFun
  have hM_nonneg : 0 ≤ M := by
    obtain ⟨e₀, he₀⟩ := hS
    exact (div_nonneg (norm_nonneg _)
      (Matrix.minSingularValue_nonneg _)).trans (Finset.le_sup' gFun he₀)
  refine Metric.hausdorffDist_le_of_mem_dist hM_nonneg
    (fun x hx ↦ ⟨x, hsub_set hx, by rw [dist_self]; exact hM_nonneg⟩) ?_
  intro y hy
  let a : κ → EuclideanSpace ℝ (Fin n) := fun r ↦ WithLp.toLp 2 (A r)
  have ha_inner (r : κ) (x : EuclideanSpace ℝ (Fin n)) : ⟪a r, x⟫ = (A *ᵥ x.ofLp) r := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [a, star_trivial, dotProduct, Matrix.mulVec]
    exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
  let P : Set (EuclideanSpace ℝ (Fin n)) := {x | ∀ r : κ, ⟪a r, x⟫ ≤ (b - τ) r}
  have hP_eq : P = polytopeTightSet A b τ := by
    ext x; simp only [P, polytopeTightSet, Set.mem_ofPred_eq, Pi.le_def, ha_inner]
  have hneP : P.Nonempty := hP_eq.symm ▸ hne_tight
  have hP_poly := TauCeti.isConvexPolyhedron_halfspaceInter a (b - τ)
  let p := GameTheory.hilbertProjection P hneP hP_poly.isClosed.isComplete hP_poly.convex y
  have hpP : p ∈ P :=
    GameTheory.hilbertProjection_mem P hneP hP_poly.isClosed.isComplete hP_poly.convex y
  obtain ⟨c₀, hc₀_nonneg, hc₀_inact, hv_sum⟩ := TauCeti.mem_active_cone_of_forall_inner_le_zero
    a (b - τ) hpP fun z hz ↦ GameTheory.inner_hilbertProjection_le_zero
      hneP hP_poly.isClosed.isComplete hP_poly.convex y hz
  obtain ⟨J, μ, hJli, hμ_nonneg, hμJ, hμ_supp, hvμ⟩ :=
    TauCeti.exists_linearIndependent_nonneg_sum_eq hc₀_nonneg hv_sum
  obtain ⟨B, e, hJB, he_unit⟩ := exists_submatrix_extension_of_span_eq_top A hJli hspan
  let f : Fin n → κ := fun i ↦ (e i).1
  have hfS : f ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ f, he_unit⟩
  have hσ_pos := matrix_minSingularValue_pos_of_isUnit_det hn he_unit
  let μVec : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun i : Fin n ↦ μ (f i))
  have hT_eq : Matrix.toEuclideanLin (A.submatrix f id)ᵀ μVec = y - p := by
    ext k; change ((A.submatrix f id)ᵀ *ᵥ μVec.ofLp) k = (y - p).ofLp k
    have hsumB : y - p = ∑ r ∈ B, μ r • a r :=
      hvμ.trans (Finset.sum_subset hJB fun r _ hrJ ↦ by simp [hμJ r hrJ])
    have hsum_e : ∑ r ∈ B, μ r • a r = ∑ i : Fin n, μ (f i) • a (f i) := by
      rw [← Finset.sum_coe_sort B]; exact (Equiv.sum_comp e (fun r : B ↦ μ r.1 • a r.1)).symm
    rw [hsumB, hsum_e, WithLp.ofLp_sum]
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.submatrix_apply, id_eq,
      μVec, a, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  have hσ_le : (A.submatrix f id).minSingularValue * ‖μVec‖ ≤ ‖y - p‖ := by
    calc (A.submatrix f id).minSingularValue * ‖μVec‖
        = (A.submatrix f id)ᵀ.minSingularValue * ‖μVec‖ := by rw [matrix_minSingularValue_transpose]
      _ ≤ ‖Matrix.toEuclideanLin (A.submatrix f id)ᵀ μVec‖ :=
          Matrix.minSingularValue_mul_norm_le (A.submatrix f id)ᵀ μVec
      _ = ‖y - p‖ := by rw [hT_eq]
  have hμ_active (r : κ) : μ r * (⟪a r, p⟫ - (b - τ) r) = 0 := by
    rcases (hpP r).eq_or_lt with heq | hlt
    · simp [heq]
    · simp [hμ_supp r (hc₀_inact r hlt)]
  let δVec : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun i : Fin n ↦ (γ + τ) (f i))
  have hsq : ‖y - p‖ ^ 2 ≤ ‖μVec‖ * ‖δVec‖ := by
    have hinner : ‖y - p‖ ^ 2 = ∑ r ∈ J, μ r * (⟪a r, y⟫ - (b - τ) r) := by
      rw [← real_inner_self_eq_norm_sq,
        show ⟪y - p, y - p⟫ = ⟪∑ r ∈ J, μ r • a r, y - p⟫ by rw [hvμ], sum_inner]
      exact Finset.sum_congr rfl fun r _ ↦ by
        rw [real_inner_smul_left, inner_sub_right]; linarith [hμ_active r]
    have hle_B : ∑ r ∈ J, μ r * (⟪a r, y⟫ - (b - τ) r) ≤ ∑ r ∈ B, μ r * (γ + τ) r := by
      calc ∑ r ∈ J, μ r * (⟪a r, y⟫ - (b - τ) r)
          ≤ ∑ r ∈ J, μ r * (γ + τ) r := Finset.sum_le_sum fun r _ ↦
            mul_le_mul_of_nonneg_left (by
              have hyr : (A *ᵥ y.ofLp) r ≤ (b + γ) r := hy r
              rw [ha_inner]; simp only [Pi.sub_apply, Pi.add_apply] at hyr ⊢; linarith)
              (hμ_nonneg r)
        _ = ∑ r ∈ B, μ r * (γ + τ) r := Finset.sum_subset hJB fun r _ hrJ ↦ by simp [hμJ r hrJ]
    have hsum_f : ∑ r ∈ B, μ r * (γ + τ) r = ⟪μVec, δVec⟫ := by
      rw [← Finset.sum_coe_sort B, ← Equiv.sum_comp e (fun r : B ↦ μ r.1 * (γ + τ) r.1),
        EuclideanSpace.inner_eq_star_dotProduct]
      simp only [star_trivial, dotProduct, μVec, δVec, f]
      exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
    exact (hinner ▸ hle_B).trans (hsum_f.trans_le (real_inner_le_norm μVec δVec))
  have hdist_le : ‖y - p‖ ≤ ‖δVec‖ / (A.submatrix f id).minSingularValue := by
    by_cases h0 : ‖y - p‖ = 0
    · rw [h0]; exact div_nonneg (norm_nonneg _) hσ_pos.le
    · have hyp_pos : 0 < ‖y - p‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
      rw [le_div_iff₀ hσ_pos]; refine le_of_mul_le_mul_left ?_ hyp_pos
      calc ‖y - p‖ * (‖y - p‖ * (A.submatrix f id).minSingularValue)
          = (A.submatrix f id).minSingularValue * ‖y - p‖ ^ 2 := by ring
        _ ≤ (A.submatrix f id).minSingularValue * (‖μVec‖ * ‖δVec‖) :=
            mul_le_mul_of_nonneg_left hsq hσ_pos.le
        _ = ((A.submatrix f id).minSingularValue * ‖μVec‖) * ‖δVec‖ := by ring
        _ ≤ ‖y - p‖ * ‖δVec‖ := mul_le_mul_of_nonneg_right hσ_le (norm_nonneg _)
  exact ⟨p, hP_eq ▸ hpP, (dist_eq_norm y p).trans_le (hdist_le.trans (Finset.le_sup' gFun hfS))⟩

private lemma norm_toLp_comp_le_of_injective {κ : Type*} [Fintype κ] {n : ℕ}
    (v : κ → ℝ) {e : Fin n → κ} (he : Function.Injective e) :
    ‖WithLp.toLp 2 (fun i : Fin n ↦ v (e i))‖ ≤ ‖WithLp.toLp 2 v‖ := by
  classical
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]; refine Real.sqrt_le_sqrt ?_
  have h1 : ∑ i : Fin n, ‖v (e i)‖ ^ 2 = ∑ r ∈ Finset.univ.image e, ‖v r‖ ^ 2 :=
    (Finset.sum_image (f := fun r ↦ ‖v r‖ ^ 2) fun _ _ _ _ h ↦ he h).symm
  exact h1.trans_le (Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _)

/-- **Repaired stacked-polytope Hausdorff bound.** For nonempty bounded polyhedra
`P_tight = {x | A x ≤ b - τ}` and `P_relax = {x | A x ≤ b + γ}` in `EuclideanSpace ℝ (Fin n)` with
`0 < n` and `0 ≤ τ + γ`,
`Metric.hausdorffDist P_tight P_relax ≤ ‖WithLp.toLp 2 (γ + τ)‖ / minSubmatrixSingularValue A`. -/
theorem hausdorffDist_polytope_tight_relax_le {κ : Type*} [Fintype κ] {n : ℕ}
    (hn : 0 < n) (A : Matrix κ (Fin n) ℝ) (b τ γ : κ → ℝ) (hτγ : 0 ≤ τ + γ)
    (hne_tight : (polytopeTightSet A b τ).Nonempty)
    (hbdd_relax : IsBounded (polytopeRelaxSet A b γ)) :
    Metric.hausdorffDist (polytopeTightSet A b τ) (polytopeRelaxSet A b γ) ≤
      ‖WithLp.toLp 2 (γ + τ)‖ / minSubmatrixSingularValue A := by
  classical
  have hσA_pos := minSubmatrixSingularValue_pos_of_nonempty_isBounded hn
    (hne_tight.mono (polytopeTightSet_subset_polytopeRelaxSet A b τ γ hτγ)) hbdd_relax
  obtain ⟨hS, hsup⟩ :=
    hausdorffDist_polytope_tight_relax_le_sup_submatrix hn A b τ γ hτγ hne_tight hbdd_relax
  refine hsup.trans <| (Finset.sup'_le_iff hS _).mpr fun e he ↦ ?_
  have he_unit : IsUnit (A.submatrix e id).det := (Finset.mem_filter.mp he).2
  exact div_le_div₀ (norm_nonneg _)
    (norm_toLp_comp_le_of_injective (γ + τ) (injective_of_isUnit_det_submatrix A he_unit))
    hσA_pos (minSubmatrixSingularValue_le_of_isUnit_det A he_unit)

/-- **Union of tightened vs. relaxed polytopes Hausdorff bound.** Over a nonempty finite family
`S : Finset ι` of nonempty bounded polyhedral pieces `P_tight k` and `P_relax k` (`0 < n`,
`0 ≤ τ k + γ k`), the Hausdorff distance between their unions is bounded by the maximum of
`‖γ k + τ k‖₂ / minSubmatrixSingularValue (A k)`. -/
theorem hausdorffDist_biUnion_polytope_tight_relax_le {ι : Type*} {κ : ι → Type*}
    [∀ k, Fintype (κ k)] {n : ℕ} (hn : 0 < n) {S : Finset ι} (hS : S.Nonempty)
    (A : ∀ k, Matrix (κ k) (Fin n) ℝ) (b τ γ : ∀ k, κ k → ℝ)
    (hτγ : ∀ k ∈ S, 0 ≤ τ k + γ k)
    (hne_tight : ∀ k ∈ S, (polytopeTightSet (A k) (b k) (τ k)).Nonempty)
    (hbdd_relax : ∀ k ∈ S, IsBounded (polytopeRelaxSet (A k) (b k) (γ k))) :
    Metric.hausdorffDist
        (⋃ k ∈ S, polytopeTightSet (A k) (b k) (τ k))
        (⋃ k ∈ S, polytopeRelaxSet (A k) (b k) (γ k)) ≤
      S.sup' hS (fun k ↦ ‖WithLp.toLp 2 (γ k + τ k)‖ / minSubmatrixSingularValue (A k)) := by
  have hne_relax (k : ι) (hk : k ∈ S) :=
    (hne_tight k hk).mono (polytopeTightSet_subset_polytopeRelaxSet _ _ _ _ (hτγ k hk))
  have hbdd_tight (k : ι) (hk : k ∈ S) :=
    (hbdd_relax k hk).subset (polytopeTightSet_subset_polytopeRelaxSet _ _ _ _ (hτγ k hk))
  refine (hausdorffDist_biUnion_le hS hne_tight hne_relax hbdd_tight hbdd_relax).trans ?_
  refine (Finset.sup'_le_iff hS _).mpr fun k hk ↦ ?_
  exact (hausdorffDist_polytope_tight_relax_le hn (A k) (b k) (τ k) (γ k) (hτγ k hk)
    (hne_tight k hk) (hbdd_relax k hk)).trans
    (Finset.le_sup' (fun j ↦ ‖WithLp.toLp 2 (γ j + τ j)‖ / minSubmatrixSingularValue (A j)) hk)

/-! ### 5. Single-mode (`Z = 1`) corollaries where repeated rows preserve `σ(C₀)` -/

/-- Stacked matrix repeating a single constraint matrix `C₀ : Matrix (Fin n_c) (Fin n_x) ℝ` across
cells `j ∈ J_k`. -/
def singleModeStackedMatrix {K n_c n_x : ℕ} (C₀ : Matrix (Fin n_c) (Fin n_x) ℝ)
    (J_k : Finset (Fin K)) : Matrix (J_k × Fin n_c) (Fin n_x) ℝ :=
  Matrix.of fun p c ↦ C₀ p.2 c

/-- Every invertible `n_x × n_x` submatrix of `singleModeStackedMatrix C₀ J_k` projects injectively
onto `n_x` distinct rows of `C₀`, so
`minSubmatrixSingularValue C₀ ≤ ((singleModeStackedMatrix C₀ J_k).submatrix e id).minSingularValue`.
-/
theorem minSubmatrixSingularValue_le_singleMode_submatrix {K n_c n_x : ℕ}
    (C₀ : Matrix (Fin n_c) (Fin n_x) ℝ) (J_k : Finset (Fin K))
    {e : Fin n_x → J_k × Fin n_c}
    (he : IsUnit ((singleModeStackedMatrix C₀ J_k).submatrix e id).det) :
    minSubmatrixSingularValue C₀ ≤
      ((singleModeStackedMatrix C₀ J_k).submatrix e id).minSingularValue := by
  have hsub : (singleModeStackedMatrix C₀ J_k).submatrix e id =
      C₀.submatrix (fun i ↦ (e i).2) id := rfl
  rw [hsub] at he ⊢; exact minSubmatrixSingularValue_le_of_isUnit_det C₀ he

/-- **Single-mode (`Z = 1`) uniform-cell polytope Hausdorff bound.** When a single constraint
matrix `C₀` is enforced across nonempty cell subsets `J_k ⊆ Fin K` with `γ^{(j)} + τ^{(j)} ≤ δ_max`
rowwise for all `j`, the Hausdorff distance between the tightened and relaxed polytope unions
satisfies the factor-free bound `‖δ_max‖₂ / minSubmatrixSingularValue C₀`. -/
theorem hausdorffDist_singleMode_uniform_le {K n_c n_x : ℕ} [NeZero K]
    (hn : 0 < n_x) (C₀ : Matrix (Fin n_c) (Fin n_x) ℝ)
    {S : Finset (Finset (Fin K))} (hS : S.Nonempty)
    (b τ γ : Fin K → Fin n_c → ℝ) (δ_max : Fin n_c → ℝ)
    (hτγ : ∀ j, 0 ≤ τ j + γ j) (hδ : ∀ j l, (γ j + τ j) l ≤ δ_max l)
    (hne_tight : ∀ J_k ∈ S,
      (polytopeTightSet (singleModeStackedMatrix C₀ J_k)
        (fun p ↦ b p.1.1 p.2) (fun p ↦ τ p.1.1 p.2)).Nonempty)
    (hbdd_relax : ∀ J_k ∈ S,
      IsBounded (polytopeRelaxSet (singleModeStackedMatrix C₀ J_k)
        (fun p ↦ b p.1.1 p.2) (fun p ↦ γ p.1.1 p.2))) :
    Metric.hausdorffDist
        (⋃ J_k ∈ S, polytopeTightSet (singleModeStackedMatrix C₀ J_k)
          (fun p ↦ b p.1.1 p.2) (fun p ↦ τ p.1.1 p.2))
        (⋃ J_k ∈ S, polytopeRelaxSet (singleModeStackedMatrix C₀ J_k)
          (fun p ↦ b p.1.1 p.2) (fun p ↦ γ p.1.1 p.2)) ≤
      ‖WithLp.toLp 2 δ_max‖ / minSubmatrixSingularValue C₀ := by
  classical
  have hδ_nonneg (l : Fin n_c) : 0 ≤ δ_max l :=
    (hτγ 0 l).trans (by simpa [add_comm] using hδ 0 l)
  have hτγ_p (J_k : Finset (Fin K)) :
      0 ≤ (fun p : J_k × Fin n_c ↦ τ p.1.1 p.2) + (fun p : J_k × Fin n_c ↦ γ p.1.1 p.2) :=
    fun p ↦ hτγ p.1.1 p.2
  have hne_relax (J_k : Finset (Fin K)) (hJ : J_k ∈ S) :=
    (hne_tight J_k hJ).mono (polytopeTightSet_subset_polytopeRelaxSet _ _ _ _ (hτγ_p J_k))
  have hbdd_tight (J_k : Finset (Fin K)) (hJ : J_k ∈ S) :=
    (hbdd_relax J_k hJ).subset (polytopeTightSet_subset_polytopeRelaxSet _ _ _ _ (hτγ_p J_k))
  refine (hausdorffDist_biUnion_le hS hne_tight hne_relax hbdd_tight hbdd_relax).trans ?_
  refine (Finset.sup'_le_iff hS _).mpr fun J_k hJ ↦ ?_
  obtain ⟨hSub, hsup⟩ := hausdorffDist_polytope_tight_relax_le_sup_submatrix hn
    (singleModeStackedMatrix C₀ J_k) (fun p ↦ b p.1.1 p.2)
    (fun p ↦ τ p.1.1 p.2) (fun p ↦ γ p.1.1 p.2) (hτγ_p J_k) (hne_tight J_k hJ) (hbdd_relax J_k hJ)
  refine hsup.trans <| (Finset.sup'_le_iff hSub _).mpr fun e he ↦ ?_
  have he_unit : IsUnit ((singleModeStackedMatrix C₀ J_k).submatrix e id).det :=
    (Finset.mem_filter.mp he).2
  have he2_unit : IsUnit (C₀.submatrix (fun i ↦ (e i).2) id).det := he_unit
  have he2_inj := injective_of_isUnit_det_submatrix C₀ he2_unit
  have hσC_pos : 0 < minSubmatrixSingularValue C₀ := by
    rw [minSubmatrixSingularValue_def]; dsimp only; split_ifs with hneC
    · exact (Finset.lt_inf'_iff hneC).mpr fun f hf ↦
        matrix_minSingularValue_pos_of_isUnit_det hn (Finset.mem_filter.mp hf).2
    · exact (hneC ⟨fun i ↦ (e i).2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, he2_unit⟩⟩).elim
  have hnorm_le :
      ‖WithLp.toLp 2 (fun i : Fin n_x ↦
        ((fun p : J_k × Fin n_c ↦ γ p.1.1 p.2) + (fun p : J_k × Fin n_c ↦ τ p.1.1 p.2)) (e i))‖ ≤
        ‖WithLp.toLp 2 δ_max‖ := by
    refine le_trans ?_ (norm_toLp_comp_le_of_injective δ_max he2_inj)
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    refine Real.sqrt_le_sqrt <| Finset.sum_le_sum fun i _ ↦ ?_
    have h0 : 0 ≤ (γ (e i).1.1 + τ (e i).1.1) (e i).2 := by
      simpa [add_comm] using hτγ (e i).1.1 (e i).2
    have h1 := hδ (e i).1.1 (e i).2
    simp only [Pi.add_apply, Real.norm_eq_abs] at h0 h1 ⊢
    rw [abs_of_nonneg h0, abs_of_nonneg (hδ_nonneg (e i).2)]
    exact pow_le_pow_left₀ h0 h1 2
  exact div_le_div₀ (norm_nonneg _) hnorm_le hσC_pos
    (minSubmatrixSingularValue_le_singleMode_submatrix C₀ J_k he_unit)

/-- **Single-mode (`Z = 1`) general non-uniform cell bound.** For arbitrary cell-dependent
perturbations `γ j + τ j` (`0 ≤ τ j + γ j`), every invertible `n_x × n_x` submatrix of
`singleModeStackedMatrix C₀ J_k` uses at most `min n_x K` cells and `n_x` distinct rows of `C₀`,
yielding `Metric.hausdorffDist ≤ √(min n_x K) * max_j ‖γ j + τ j‖₂ / σ(C₀)`. -/
theorem hausdorffDist_singleMode_general_le {K n_c n_x : ℕ} [NeZero K]
    (hn : 0 < n_x) (C₀ : Matrix (Fin n_c) (Fin n_x) ℝ)
    {S : Finset (Finset (Fin K))} (hS : S.Nonempty)
    (b τ γ : Fin K → Fin n_c → ℝ) (hτγ : ∀ j, 0 ≤ τ j + γ j)
    (hne_tight : ∀ J_k ∈ S,
      (polytopeTightSet (singleModeStackedMatrix C₀ J_k)
        (fun p ↦ b p.1.1 p.2) (fun p ↦ τ p.1.1 p.2)).Nonempty)
    (hbdd_relax : ∀ J_k ∈ S,
      IsBounded (polytopeRelaxSet (singleModeStackedMatrix C₀ J_k)
        (fun p ↦ b p.1.1 p.2) (fun p ↦ γ p.1.1 p.2))) :
    Metric.hausdorffDist
        (⋃ J_k ∈ S, polytopeTightSet (singleModeStackedMatrix C₀ J_k)
          (fun p ↦ b p.1.1 p.2) (fun p ↦ τ p.1.1 p.2))
        (⋃ J_k ∈ S, polytopeRelaxSet (singleModeStackedMatrix C₀ J_k)
          (fun p ↦ b p.1.1 p.2) (fun p ↦ γ p.1.1 p.2)) ≤
      Real.sqrt ((min n_x K : ℕ) : ℝ) *
        Finset.univ.sup' Finset.univ_nonempty (fun j : Fin K ↦ ‖WithLp.toLp 2 (γ j + τ j)‖) /
        minSubmatrixSingularValue C₀ := by
  classical
  let M_max : ℝ :=
    Finset.univ.sup' Finset.univ_nonempty (fun j : Fin K ↦ ‖WithLp.toLp 2 (γ j + τ j)‖)
  have hM_nonneg : 0 ≤ M_max :=
    (norm_nonneg _).trans (Finset.le_sup' (fun j : Fin K ↦ ‖WithLp.toLp 2 (γ j + τ j)‖)
      (Finset.mem_univ 0))
  have hτγ_p (J_k : Finset (Fin K)) :
      0 ≤ (fun p : J_k × Fin n_c ↦ τ p.1.1 p.2) + (fun p : J_k × Fin n_c ↦ γ p.1.1 p.2) :=
    fun p ↦ hτγ p.1.1 p.2
  have hne_relax (J_k : Finset (Fin K)) (hJ : J_k ∈ S) :=
    (hne_tight J_k hJ).mono (polytopeTightSet_subset_polytopeRelaxSet _ _ _ _ (hτγ_p J_k))
  have hbdd_tight (J_k : Finset (Fin K)) (hJ : J_k ∈ S) :=
    (hbdd_relax J_k hJ).subset (polytopeTightSet_subset_polytopeRelaxSet _ _ _ _ (hτγ_p J_k))
  refine (hausdorffDist_biUnion_le hS hne_tight hne_relax hbdd_tight hbdd_relax).trans ?_
  refine (Finset.sup'_le_iff hS _).mpr fun J_k hJ ↦ ?_
  obtain ⟨hSub, hsup⟩ := hausdorffDist_polytope_tight_relax_le_sup_submatrix hn
    (singleModeStackedMatrix C₀ J_k) (fun p ↦ b p.1.1 p.2)
    (fun p ↦ τ p.1.1 p.2) (fun p ↦ γ p.1.1 p.2) (hτγ_p J_k) (hne_tight J_k hJ) (hbdd_relax J_k hJ)
  refine hsup.trans <| (Finset.sup'_le_iff hSub _).mpr fun e he ↦ ?_
  have he_unit : IsUnit ((singleModeStackedMatrix C₀ J_k).submatrix e id).det :=
    (Finset.mem_filter.mp he).2
  have he2_unit : IsUnit (C₀.submatrix (fun i ↦ (e i).2) id).det := he_unit
  have he2_inj := injective_of_isUnit_det_submatrix C₀ he2_unit
  have hσC_pos : 0 < minSubmatrixSingularValue C₀ := by
    rw [minSubmatrixSingularValue_def]; dsimp only; split_ifs with hneC
    · exact (Finset.lt_inf'_iff hneC).mpr fun f hf ↦
        matrix_minSingularValue_pos_of_isUnit_det hn (Finset.mem_filter.mp hf).2
    · exact (hneC ⟨fun i ↦ (e i).2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, he2_unit⟩⟩).elim
  let C_cells : Finset (Fin K) := Finset.univ.image fun i : Fin n_x ↦ (e i).1.1
  have hcard_le : C_cells.card ≤ min n_x K :=
    le_min (Finset.card_image_le.trans (by simp)) ((Finset.card_le_univ C_cells).trans (by simp))
  have hsq_le :
      ∑ i : Fin n_x, ‖(γ (e i).1.1 + τ (e i).1.1) (e i).2‖ ^ 2 ≤
        ((min n_x K : ℕ) : ℝ) * M_max ^ 2 := by
    have hfiber :
        ∑ i : Fin n_x, ‖(γ (e i).1.1 + τ (e i).1.1) (e i).2‖ ^ 2 =
          ∑ j ∈ C_cells, ∑ i ∈ Finset.univ.filter (fun i : Fin n_x ↦ (e i).1.1 = j),
            ‖(γ j + τ j) (e i).2‖ ^ 2 := by
      rw [← Finset.sum_fiberwise_of_maps_to
        (fun i _ ↦ Finset.mem_image_of_mem (fun i : Fin n_x ↦ (e i).1.1) (Finset.mem_univ i))]
      exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i hi ↦ by
        rw [(Finset.mem_filter.mp hi).2]
    rw [hfiber]
    calc ∑ j ∈ C_cells, ∑ i ∈ Finset.univ.filter (fun i : Fin n_x ↦ (e i).1.1 = j),
            ‖(γ j + τ j) (e i).2‖ ^ 2
        ≤ ∑ j ∈ C_cells, ‖WithLp.toLp 2 (γ j + τ j)‖ ^ 2 := Finset.sum_le_sum fun j _ ↦ by
          rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
          have hinj_on : Set.InjOn (fun i : Fin n_x ↦ (e i).2)
              ↑(Finset.univ.filter (fun i : Fin n_x ↦ (e i).1.1 = j)) :=
            fun _ _ _ _ h ↦ he2_inj h
          have hsum_img :
              ∑ i ∈ Finset.univ.filter (fun i : Fin n_x ↦ (e i).1.1 = j),
                ‖(γ j + τ j) (e i).2‖ ^ 2 =
              ∑ l ∈ (Finset.univ.filter (fun i : Fin n_x ↦ (e i).1.1 = j)).image
                (fun i ↦ (e i).2), ‖(γ j + τ j) l‖ ^ 2 :=
            (Finset.sum_image (f := fun l ↦ ‖(γ j + τ j) l‖ ^ 2) hinj_on).symm
          exact hsum_img.trans_le (Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _)
      _ ≤ ∑ _j ∈ C_cells, M_max ^ 2 := Finset.sum_le_sum fun j _ ↦
          pow_le_pow_left₀ (norm_nonneg _)
            (Finset.le_sup' (fun j : Fin K ↦ ‖WithLp.toLp 2 (γ j + τ j)‖) (Finset.mem_univ j)) 2
      _ = (C_cells.card : ℝ) * M_max ^ 2 := by simp
      _ ≤ ((min n_x K : ℕ) : ℝ) * M_max ^ 2 :=
          mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard_le) (sq_nonneg _)
  have hnorm_le :
      ‖WithLp.toLp 2 (fun i : Fin n_x ↦
        ((fun p : J_k × Fin n_c ↦ γ p.1.1 p.2) + (fun p : J_k × Fin n_c ↦ τ p.1.1 p.2)) (e i))‖ ≤
        Real.sqrt ((min n_x K : ℕ) : ℝ) * M_max := by
    rw [EuclideanSpace.norm_eq]
    calc Real.sqrt (∑ i : Fin n_x, ‖(γ (e i).1.1 + τ (e i).1.1) (e i).2‖ ^ 2)
        ≤ Real.sqrt (((min n_x K : ℕ) : ℝ) * M_max ^ 2) := Real.sqrt_le_sqrt hsq_le
      _ = Real.sqrt ((min n_x K : ℕ) : ℝ) * M_max := by
          rw [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq hM_nonneg]
  exact div_le_div₀ (mul_nonneg (Real.sqrt_nonneg _) hM_nonneg) hnorm_le hσC_pos
    (minSubmatrixSingularValue_le_singleMode_submatrix C₀ J_k he_unit)

end Papers.arxiv_2505_20927
