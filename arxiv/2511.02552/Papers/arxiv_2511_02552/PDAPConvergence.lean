module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marco Mattuschka, Daniel Walter, Max von
   Danwitz, Alexander Popp, "Sparse Source Identification in Transient Advection-Diffusion
   Problems with a Primal-Dual-Active-Point Strategy", arXiv:2511.02552,
   https://arxiv.org/abs/2511.02552v2, DOI: https://doi.org/10.1016/j.cma.2026.118854. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.RadonMeasure.ActivePoint
public import Mathlib.Analysis.Convex.Combination
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Papers.arxiv_2511_02552.SparseInversion
import Mathlib.Topology.MetricSpace.Gluing

/-!
# Primal-Dual-Active-Point Convergence and Finite Element Discretization

Formalization in Lean with standard axioms of the Primal-Dual-Active-Point (PDAP) algorithm
(`alg:pdap`), its sublinear $O(1/k)$, dual-violation, finite-step stopping (`eq:residual`),
asymptotic linear, and weak* cluster-point convergence guarantees (Section 3 and Remark 3), and the
SUPG finite element discretization, discrete transpose adjoint duality (`eq:weakAD`, `eq:dis_adj`),
barycentric discrete Dirac evaluation (`eq:discret_dirac`), and piecewise-linear nodal maximum
principle (Section 4, Remark 2) from Marco Mattuschka, Daniel Walter, Max von Danwitz, and
Alexander Popp, *Sparse Source Identification in Transient Advection-Diffusion Problems with a
Primal-Dual-Active-Point Strategy* (`arXiv:2511.02552v2`).

## Main declarations

- **PDAP algorithm and convergence guarantees (Section 3 & Remark 3)**:
  `Papers.arxiv_2511_02552.PDAPDiscretization.pdapJointIter`,
  `Papers.arxiv_2511_02552.PDAPDiscretization.pdapInitialMeasure`,
  `Papers.arxiv_2511_02552.PDAPDiscretization.pdapContinuousMeasure`,
  `Papers.arxiv_2511_02552.PDAPDiscretization.pdap_sublinear_residual_rate`,
  `Papers.arxiv_2511_02552.PDAPDiscretization.pdap_dual_violation_tendsto_zero`,
  `Papers.arxiv_2511_02552.PDAPDiscretization.pdap_dual_violation_nonneg_of_ne_zero`,
  `Papers.arxiv_2511_02552.PDAPDiscretization.pdap_finite_stopping_residual_bound`,
  `Papers.arxiv_2511_02552.PDAPDiscretization.pdap_asymptotic_linear_convergence`,
  `Papers.arxiv_2511_02552.PDAPDiscretization.pdap_weakStar_cluster_optimality`.
- **SUPG finite element discretization and discrete transpose duality (Section 4)**:
  `Papers.arxiv_2511_02552.PDAPDiscretization.feMassMatrix`,
  `Papers.arxiv_2511_02552.PDAPDiscretization.feInterp`,
  `Papers.arxiv_2511_02552.PDAPDiscretization.inner_feInterp_eq_inner_feMassMatrix`,
  `Papers.arxiv_2511_02552.PDAPDiscretization.supgTau`,
  `Papers.arxiv_2511_02552.PDAPDiscretization.supgForwardStepMat`,
  `Papers.arxiv_2511_02552.PDAPDiscretization.supgAdjointStepMat`,
  `Papers.arxiv_2511_02552.PDAPDiscretization.transpose_supgForwardStepMat`,
  `Papers.arxiv_2511_02552.PDAPDiscretization.barycentricDiscreteDirac`,
  `Papers.arxiv_2511_02552.PDAPDiscretization.dotProduct_feMassMatrix_barycentricDiscreteDirac`,
  `Papers.arxiv_2511_02552.PDAPDiscretization.affine_le_max_vertex_of_convex_comb`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2511.02552v2`):

- Section 3 (`\label{sec:pdap}`, Algorithm 1 `\label{alg:pdap}`, lines 379–465) and Remark 3
  (line 667):
  `pdapJointIter`, `pdapInitialMeasure`, `pdapContinuousMeasure`, `pdap_sublinear_residual_rate`,
  `pdap_dual_violation_tendsto_zero`, `pdap_dual_violation_nonneg_of_ne_zero`,
  `pdap_finite_stopping_residual_bound`, `pdap_asymptotic_linear_convergence`,
  `pdap_weakStar_cluster_optimality`.
- Section 4 (`\label{sec:discretization}`, Remark 2, lines 510–570):
  `feMassMatrix`, `feInterp`, `inner_feInterp_eq_inner_feMassMatrix`, `supgTau`,
  `supgForwardStepMat`, `supgAdjointStepMat`, `transpose_supgForwardStepMat`,
  `barycentricDiscreteDirac`, `dotProduct_feMassMatrix_barycentricDiscreteDirac`,
  `affine_le_max_vertex_of_convex_comb`.

## Formalization Notes

None.
-/

@[expose] public section
noncomputable section

open Filter Matrix MeasureTheory PaperLib.MeasureTheory PaperLib.Optimization Set Topology
open scoped ENNReal NNReal InnerProductSpace BoundedContinuousFunction PaperLib.Optimization

namespace Papers.arxiv_2511_02552
namespace PDAPDiscretization

/-! ### 1. Primal-Dual-Active-Point Algorithm 1 and Convergence Guarantees -/

section PDAPAlgorithm

variable {K : Type*} [TopologicalSpace K] [CompactSpace K] [Nonempty K]
  [MeasurableSpace K] [BorelSpace K] {N_obs : ℕ}

/-- Coupled two-component PDAP iterate sequence over `K ⊕ K` induced by the
pre-dual operators `(FStar_I, FStar_C)`. -/
def pdapJointIter (FStar_I FStar_C : EuclideanSpace ℝ (Fin N_obs) →L[ℝ] C(K, ℝ))
    (d : EuclideanSpace ℝ (Fin N_obs)) {α : ℝ} (σ tol : ℝ) (hα : 0 < α) (k : ℕ) :
    SparseIterate (K ⊕ K) :=
  pdapIter (sumPredual FStar_I FStar_C) d α σ tol hα k

/-- Extracted initial-condition sparse measure `μ_I^k` at PDAP iteration `k`. -/
def pdapInitialMeasure (FStar_I FStar_C : EuclideanSpace ℝ (Fin N_obs) →L[ℝ] C(K, ℝ))
    (d : EuclideanSpace ℝ (Fin N_obs)) {α : ℝ} (σ tol : ℝ) (hα : 0 < α) (k : ℕ) :
    FiniteMeasure K :=
  FiniteMeasure.sumFst (pdapJointIter FStar_I FStar_C d σ tol hα k).toMeasure

/-- Extracted continuous-source sparse measure `μ_C^k` at PDAP iteration `k`. -/
def pdapContinuousMeasure (FStar_I FStar_C : EuclideanSpace ℝ (Fin N_obs) →L[ℝ] C(K, ℝ))
    (d : EuclideanSpace ℝ (Fin N_obs)) {α : ℝ} (σ tol : ℝ) (hα : 0 < α) (k : ℕ) :
    FiniteMeasure K :=
  FiniteMeasure.sumSnd (pdapJointIter FStar_I FStar_C d σ tol hα k).toMeasure

/-- Recombining `pdapInitialMeasure` and `pdapContinuousMeasure` recovers the full joint PDAP
iterate measure. -/
theorem sumCombine_pdapInitialMeasure_pdapContinuousMeasure
    (FStar_I FStar_C : EuclideanSpace ℝ (Fin N_obs) →L[ℝ] C(K, ℝ))
    (d : EuclideanSpace ℝ (Fin N_obs)) {α : ℝ} (σ tol : ℝ) (hα : 0 < α) (k : ℕ) :
    FiniteMeasure.sumCombine
        (pdapInitialMeasure FStar_I FStar_C d σ tol hα k)
        (pdapContinuousMeasure FStar_I FStar_C d σ tol hα k) =
      (pdapJointIter FStar_I FStar_C d σ tol hα k).toMeasure :=
  FiniteMeasure.sumCombine_sumFst_sumSnd _

/-- Both `pdapInitialMeasure` and `pdapContinuousMeasure` belong to the sparse measure cone at
every iteration `k`. -/
theorem pdapInitialMeasure_mem_sparseCone
    (FStar_I FStar_C : EuclideanSpace ℝ (Fin N_obs) →L[ℝ] C(K, ℝ))
    (d : EuclideanSpace ℝ (Fin N_obs)) {α : ℝ} (σ tol : ℝ) (hα : 0 < α) (k : ℕ) :
    pdapInitialMeasure FStar_I FStar_C d σ tol hα k ∈ FiniteMeasure.sparseCone K := by
  have hmem : (pdapJointIter FStar_I FStar_C d σ tol hα k).toMeasure ∈
      FiniteMeasure.sparseCone (K ⊕ K) :=
    pdapIter_toMeasure_mem_sparseCone (sumPredual FStar_I FStar_C) d α σ tol hα k
  rw [FiniteMeasure.mem_sparseCone_iff] at hmem
  obtain ⟨N, z, w, hw, heq⟩ := hmem
  rw [← sumCombine_pdapInitialMeasure_pdapContinuousMeasure] at heq
  obtain ⟨N₁, _, x₁, w₁, _, _, _, hw₁, _, h1, _⟩ :=
    FiniteMeasure.exists_split_of_weightedDiracSum_sum heq hw
  rw [h1]
  exact FiniteMeasure.weightedDiracSum_mem_sparseCone_of_nonneg (fun i ↦ (hw₁ i).le)

theorem pdapContinuousMeasure_mem_sparseCone
    (FStar_I FStar_C : EuclideanSpace ℝ (Fin N_obs) →L[ℝ] C(K, ℝ))
    (d : EuclideanSpace ℝ (Fin N_obs)) {α : ℝ} (σ tol : ℝ) (hα : 0 < α) (k : ℕ) :
    pdapContinuousMeasure FStar_I FStar_C d σ tol hα k ∈ FiniteMeasure.sparseCone K := by
  have hmem : (pdapJointIter FStar_I FStar_C d σ tol hα k).toMeasure ∈
      FiniteMeasure.sparseCone (K ⊕ K) :=
    pdapIter_toMeasure_mem_sparseCone (sumPredual FStar_I FStar_C) d α σ tol hα k
  rw [FiniteMeasure.mem_sparseCone_iff] at hmem
  obtain ⟨N, z, w, hw, heq⟩ := hmem
  rw [← sumCombine_pdapInitialMeasure_pdapContinuousMeasure] at heq
  obtain ⟨_, N₂, _, _, x₂, w₂, _, _, hw₂, _, h2⟩ :=
    FiniteMeasure.exists_split_of_weightedDiracSum_sum heq hw
  rw [h2]
  exact FiniteMeasure.weightedDiracSum_mem_sparseCone_of_nonneg (fun j ↦ (hw₂ j).le)

/-- Objective residual `r_J(μ_I, μ_C) = J(μ_I, μ_C) - inf J` for Problem
$(\mathcal{P}_{\mathcal{M}})$ (`\eqref{eq:residual}`). -/
def sparseObjectiveResidual
    (FStar_I FStar_C : EuclideanSpace ℝ (Fin N_obs) →L[ℝ] C(K, ℝ))
    (d : EuclideanSpace ℝ (Fin N_obs)) (α σ : ℝ) (μ_I μ_C : FiniteMeasure K) : ℝ :=
  radonResidual (sumPredual FStar_I FStar_C) d α σ (FiniteMeasure.sumCombine μ_I μ_C)

/-- **Section 3 (Sublinear $O(1/k)$ convergence rate, line 400)**: for exact subproblem solves
(`tol = 0`), `r_J(μ_I^k, μ_C^k) ≤ C / k` for all `k ≥ 1`. -/
theorem pdap_sublinear_residual_rate
    (FStar_I FStar_C : EuclideanSpace ℝ (Fin N_obs) →L[ℝ] C(K, ℝ))
    (d : EuclideanSpace ℝ (Fin N_obs)) {α σ : ℝ} (hα : 0 < α) (hσ : 0 < σ) :
    ∃ C > 0, ∀ k : ℕ, 1 ≤ k →
      sparseObjectiveResidual FStar_I FStar_C d α σ
        (pdapInitialMeasure FStar_I FStar_C d σ 0 hα k)
        (pdapContinuousMeasure FStar_I FStar_C d σ 0 hα k) ≤ C / (k : ℝ) := by
  obtain ⟨C, hC, hrate⟩ := exists_radonResidual_pdapIter_zero_le_div
    (sumPredual FStar_I FStar_C) d hα hσ
  refine ⟨C, hC, fun k hk ↦ ?_⟩
  simpa only [sparseObjectiveResidual, sumCombine_pdapInitialMeasure_pdapContinuousMeasure,
    pdapJointIter] using hrate k hk

/-- **Section 3 (Dual violation convergence, line 405)**: both component dual violations
`max 0 (sSup (range φ^k_I) - α)` and `max 0 (sSup (range φ^k_C) - α)` converge to `0` as
`k → ∞`. -/
theorem pdap_dual_violation_tendsto_zero
    (FStar_I FStar_C : EuclideanSpace ℝ (Fin N_obs) →L[ℝ] C(K, ℝ))
    (d : EuclideanSpace ℝ (Fin N_obs)) {α σ : ℝ} (hα : 0 < α) (hσ : 0 < σ) :
    Tendsto (fun k ↦
        let φ := SparseInversion.dualPotentials FStar_I FStar_C d σ
          (pdapInitialMeasure FStar_I FStar_C d σ 0 hα k)
          (pdapContinuousMeasure FStar_I FStar_C d σ 0 hα k)
        max 0 (sSup (range φ.1) - α)) atTop (𝓝 0) ∧
      Tendsto (fun k ↦
        let φ := SparseInversion.dualPotentials FStar_I FStar_C d σ
          (pdapInitialMeasure FStar_I FStar_C d σ 0 hα k)
          (pdapContinuousMeasure FStar_I FStar_C d σ 0 hα k)
        max 0 (sSup (range φ.2) - α)) atTop (𝓝 0) := by
  have ht := tendsto_radonDualViolation_pdapIter_zero (sumPredual FStar_I FStar_C) d hα hσ
  have hle₁ (k : ℕ) :
      0 ≤ max 0 (sSup (range (SparseInversion.dualPotentials FStar_I FStar_C d σ
        (pdapInitialMeasure FStar_I FStar_C d σ 0 hα k)
        (pdapContinuousMeasure FStar_I FStar_C d σ 0 hα k)).1) - α) ∧
      max 0 (sSup (range (SparseInversion.dualPotentials FStar_I FStar_C d σ
        (pdapInitialMeasure FStar_I FStar_C d σ 0 hα k)
        (pdapContinuousMeasure FStar_I FStar_C d σ 0 hα k)).1) - α) ≤
        radonDualViolation (sumPredual FStar_I FStar_C) d α σ
          (pdapIter (sumPredual FStar_I FStar_C) d α σ 0 hα k).toMeasure := by
    refine ⟨le_max_left _ _, max_le (radonDualViolation_nonneg _ _ _ _ _) ?_⟩
    rw [radonDualViolation_def]
    refine (sub_le_sub_right ?_ α).trans (le_max_right _ _)
    refine csSup_le (range_nonempty _) (forall_mem_range.mpr fun a ↦ ?_)
    have hpt : (SparseInversion.dualPotentials FStar_I FStar_C d σ
        (pdapInitialMeasure FStar_I FStar_C d σ 0 hα k)
        (pdapContinuousMeasure FStar_I FStar_C d σ 0 hα k)).1 a =
        radonDual (sumPredual FStar_I FStar_C) d σ
          (pdapIter (sumPredual FStar_I FStar_C) d α σ 0 hα k).toMeasure (Sum.inl a) := by
      have hcomb : FiniteMeasure.sumCombine
          (pdapInitialMeasure FStar_I FStar_C d σ 0 hα k)
          (pdapContinuousMeasure FStar_I FStar_C d σ 0 hα k) =
          (pdapIter (sumPredual FStar_I FStar_C) d α σ 0 hα k).toMeasure :=
        sumCombine_pdapInitialMeasure_pdapContinuousMeasure FStar_I FStar_C d σ 0 hα k
      rw [← hcomb, radonDual_sumPredual_sumCombine_inl]
      rfl
    rw [hpt]
    exact radonDual_le_radonDualMax _ _ _ _ _
  have hle₂ (k : ℕ) :
      0 ≤ max 0 (sSup (range (SparseInversion.dualPotentials FStar_I FStar_C d σ
        (pdapInitialMeasure FStar_I FStar_C d σ 0 hα k)
        (pdapContinuousMeasure FStar_I FStar_C d σ 0 hα k)).2) - α) ∧
      max 0 (sSup (range (SparseInversion.dualPotentials FStar_I FStar_C d σ
        (pdapInitialMeasure FStar_I FStar_C d σ 0 hα k)
        (pdapContinuousMeasure FStar_I FStar_C d σ 0 hα k)).2) - α) ≤
        radonDualViolation (sumPredual FStar_I FStar_C) d α σ
          (pdapIter (sumPredual FStar_I FStar_C) d α σ 0 hα k).toMeasure := by
    refine ⟨le_max_left _ _, max_le (radonDualViolation_nonneg _ _ _ _ _) ?_⟩
    rw [radonDualViolation_def]
    refine (sub_le_sub_right ?_ α).trans (le_max_right _ _)
    refine csSup_le (range_nonempty _) (forall_mem_range.mpr fun b ↦ ?_)
    have hpt : (SparseInversion.dualPotentials FStar_I FStar_C d σ
        (pdapInitialMeasure FStar_I FStar_C d σ 0 hα k)
        (pdapContinuousMeasure FStar_I FStar_C d σ 0 hα k)).2 b =
        radonDual (sumPredual FStar_I FStar_C) d σ
          (pdapIter (sumPredual FStar_I FStar_C) d α σ 0 hα k).toMeasure (Sum.inr b) := by
      have hcomb : FiniteMeasure.sumCombine
          (pdapInitialMeasure FStar_I FStar_C d σ 0 hα k)
          (pdapContinuousMeasure FStar_I FStar_C d σ 0 hα k) =
          (pdapIter (sumPredual FStar_I FStar_C) d α σ 0 hα k).toMeasure :=
        sumCombine_pdapInitialMeasure_pdapContinuousMeasure FStar_I FStar_C d σ 0 hα k
      rw [← hcomb, radonDual_sumPredual_sumCombine_inr]
      rfl
    rw [hpt]
    exact radonDual_le_radonDualMax _ _ _ _ _
  exact ⟨tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
      (fun k ↦ (hle₁ k).1) (fun k ↦ (hle₁ k).2),
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
      (fun k ↦ (hle₂ k).1) (fun k ↦ (hle₂ k).2)⟩

/-- **Section 3 (`\label{eq:residual}`, lines 407–410) & Remark 3 (line 667)**: for `tol > 0`,
Algorithm 1 terminates in finitely many steps `K_stop` with
`r_J(μ_I^{K_stop}, μ_C^{K_stop}) ≤ (J(0, 0) / α) * tol`, where
`J(0, 0) = (1 / (2 * σ ^ 2)) * ‖d‖ ^ 2`. -/
theorem pdap_finite_stopping_residual_bound
    (FStar_I FStar_C : EuclideanSpace ℝ (Fin N_obs) →L[ℝ] C(K, ℝ))
    (d : EuclideanSpace ℝ (Fin N_obs)) {α σ tol : ℝ} (hα : 0 < α) (hσ : 0 < σ) (htol : 0 < tol) :
    ∃ K_stop : ℕ,
      (∀ k ≥ K_stop,
        pdapJointIter FStar_I FStar_C d σ tol hα k =
          pdapJointIter FStar_I FStar_C d σ tol hα K_stop) ∧
      sparseObjectiveResidual FStar_I FStar_C d α σ
        (pdapInitialMeasure FStar_I FStar_C d σ tol hα K_stop)
        (pdapContinuousMeasure FStar_I FStar_C d σ tol hα K_stop) ≤
        ((1 / (2 * σ ^ 2)) * ‖d‖ ^ 2 / α) * tol := by
  obtain ⟨K_stop, hstat, hres⟩ := exists_pdapIter_stopping
    (sumPredual FStar_I FStar_C) d hα hσ htol
  refine ⟨K_stop, hstat, ?_⟩
  rw [radonObjective_zero] at hres
  simpa only [sparseObjectiveResidual, sumCombine_pdapInitialMeasure_pdapContinuousMeasure,
    pdapJointIter] using hres.2 K_stop (le_refl K_stop)

/-- **Section 3 (Asymptotic linear convergence, lines 411–415)**: under an active quadratic error
bound `r_J(μ_I^k, μ_C^k) ≤ κ * v^+(μ_I^k, μ_C^k)^2` from `K₀` onward, there exists `ζ ∈ (0, 1)`
such that `r_J(μ_I^{k+1}, μ_C^{k+1}) ≤ ζ * r_J(μ_I^k, μ_C^k)` for all `k ≥ K₀`. -/
theorem pdap_asymptotic_linear_convergence
    (FStar_I FStar_C : EuclideanSpace ℝ (Fin N_obs) →L[ℝ] C(K, ℝ))
    (d : EuclideanSpace ℝ (Fin N_obs)) {α σ κ : ℝ} (hα : 0 < α) (hσ : 0 < σ) (hκ : 0 < κ)
    {K₀ : ℕ}
    (herr : ∀ k ≥ K₀,
      sparseObjectiveResidual FStar_I FStar_C d α σ
        (pdapInitialMeasure FStar_I FStar_C d σ 0 hα k)
        (pdapContinuousMeasure FStar_I FStar_C d σ 0 hα k) ≤
        κ * radonDualViolation (sumPredual FStar_I FStar_C) d α σ
          (pdapJointIter FStar_I FStar_C d σ 0 hα k).toMeasure ^ 2) :
    ∃ ζ ∈ Set.Ioo (0 : ℝ) 1, ∀ k ≥ K₀,
      sparseObjectiveResidual FStar_I FStar_C d α σ
        (pdapInitialMeasure FStar_I FStar_C d σ 0 hα (k + 1))
        (pdapContinuousMeasure FStar_I FStar_C d σ 0 hα (k + 1)) ≤
        ζ * sparseObjectiveResidual FStar_I FStar_C d α σ
          (pdapInitialMeasure FStar_I FStar_C d σ 0 hα k)
          (pdapContinuousMeasure FStar_I FStar_C d σ 0 hα k) := by
  have herr' : ∀ k ≥ K₀,
      radonResidual (sumPredual FStar_I FStar_C) d α σ
        (pdapIter (sumPredual FStar_I FStar_C) d α σ 0 hα k).toMeasure ≤
        κ * radonDualViolation (sumPredual FStar_I FStar_C) d α σ
          (pdapIter (sumPredual FStar_I FStar_C) d α σ 0 hα k).toMeasure ^ 2 := fun k hk ↦ by
    simpa only [sparseObjectiveResidual, sumCombine_pdapInitialMeasure_pdapContinuousMeasure,
      pdapJointIter] using herr k hk
  obtain ⟨ζ, hζ_mem, hlin, _⟩ := exists_geometric_radonResidual_pdapIter_zero_of_error_bound
    (sumPredual FStar_I FStar_C) d hα hσ hκ herr'
  refine ⟨ζ, hζ_mem, fun k hk ↦ ?_⟩
  simpa only [sparseObjectiveResidual, sumCombine_pdapInitialMeasure_pdapContinuousMeasure,
    pdapJointIter] using hlin k hk

end PDAPAlgorithm

section PDAPWeakStarMetric

variable {K : Type*} [MetricSpace K] [CompactSpace K] [Nonempty K]
  [MeasurableSpace K] [BorelSpace K] {N_obs : ℕ}

/-- **Section 3 (Weak* cluster-point optimality, line 398)**: on a compact metric space `K`, the
joint PDAP iterates admit a weak* convergent subsequence and every weak* cluster point is a global
minimizer of Problem $(\mathcal{P}_{\mathcal{M}})$. -/
theorem pdap_weakStar_cluster_optimality
    (FStar_I FStar_C : EuclideanSpace ℝ (Fin N_obs) →L[ℝ] C(K, ℝ))
    (d : EuclideanSpace ℝ (Fin N_obs)) {α σ : ℝ} (hα : 0 < α) (hσ : 0 < σ) :
    (∃ (μStar_I μStar_C : FiniteMeasure K) (φ : ℕ → ℕ), StrictMono φ ∧
      Tendsto (fun m ↦ pdapInitialMeasure FStar_I FStar_C d σ 0 hα (φ m)) atTop (𝓝 μStar_I) ∧
      Tendsto (fun m ↦ pdapContinuousMeasure FStar_I FStar_C d σ 0 hα (φ m)) atTop (𝓝 μStar_C)) ∧
    ∀ (μStar_I μStar_C : FiniteMeasure K) (φ : ℕ → ℕ), StrictMono φ →
      Tendsto (fun m ↦ pdapInitialMeasure FStar_I FStar_C d σ 0 hα (φ m)) atTop (𝓝 μStar_I) →
      Tendsto (fun m ↦ pdapContinuousMeasure FStar_I FStar_C d σ 0 hα (φ m)) atTop (𝓝 μStar_C) →
      ∀ ν_I ν_C : FiniteMeasure K,
        SparseInversion.sparseContaminantObjective FStar_I FStar_C d α σ μStar_I μStar_C ≤
          SparseInversion.sparseContaminantObjective FStar_I FStar_C d α σ ν_I ν_C := by
  let : MetricSpace (K ⊕ K) := Metric.metricSpaceSum
  have hmain := exists_subseq_tendsto_and_isMin_pdapIter_zero (K := K ⊕ K)
    (sumPredual FStar_I FStar_C) d hα hσ
  have hint_comb (f : (K ⊕ K) →ᵇ ℝ) (μ₁ μ₂ : FiniteMeasure K) :
      (∫ z, f z ∂(FiniteMeasure.sumCombine μ₁ μ₂ : Measure (K ⊕ K))) =
        (∫ x, f.compContinuous ⟨Sum.inl, continuous_inl⟩ x ∂(μ₁ : Measure K)) +
        (∫ y, f.compContinuous ⟨Sum.inr, continuous_inr⟩ y ∂(μ₂ : Measure K)) := by
    rw [FiniteMeasure.toMeasure_sumCombine,
      integral_add_measure (f.integrable _) (f.integrable _),
      integral_map measurable_inl.aemeasurable f.continuous.aestronglyMeasurable,
      integral_map measurable_inr.aemeasurable f.continuous.aestronglyMeasurable]
    rfl
  constructor
  · obtain ⟨μStar, φ, hφ, htend⟩ := hmain.1
    rw [FiniteMeasure.tendsto_iff_forall_integral_tendsto] at htend
    refine ⟨FiniteMeasure.sumFst μStar, FiniteMeasure.sumSnd μStar, φ, hφ, ?_, ?_⟩
    · rw [FiniteMeasure.tendsto_iff_forall_integral_tendsto]
      intro g
      let gL : (K ⊕ K) →ᵇ ℝ :=
        { toContinuousMap := ⟨Sum.elim g 0, g.continuous.sumElim continuous_const⟩
          map_bounded' := ⟨2 * ‖g‖, fun z₁ z₂ ↦ by
            have hb (z : K ⊕ K) : ‖Sum.elim (⇑g) (0 : K → ℝ) z‖ ≤ ‖g‖ := by
              rcases z with x | y
              · exact g.norm_coe_le_norm x
              · simp
            calc dist (Sum.elim (⇑g) 0 z₁) (Sum.elim (⇑g) 0 z₂)
                ≤ ‖Sum.elim (⇑g) (0 : K → ℝ) z₁‖ + ‖Sum.elim (⇑g) (0 : K → ℝ) z₂‖ :=
                  dist_le_norm_add_norm _ _
              _ ≤ ‖g‖ + ‖g‖ := add_le_add (hb z₁) (hb z₂)
              _ = 2 * ‖g‖ := by ring⟩ }
      have heq (ν : FiniteMeasure (K ⊕ K)) :
          (∫ x, g x ∂(FiniteMeasure.sumFst ν : Measure K)) = ∫ z, gL z ∂(ν : Measure (K ⊕ K)) := by
        conv_rhs => rw [← FiniteMeasure.sumCombine_sumFst_sumSnd ν]
        rw [hint_comb gL]
        have hl : gL.compContinuous ⟨Sum.inl, continuous_inl⟩ = g := by ext x; rfl
        have hr : gL.compContinuous ⟨Sum.inr, continuous_inr⟩ = 0 := by ext y; rfl
        rw [hl, hr]
        simp
      simpa only [pdapInitialMeasure, pdapJointIter, heq] using htend gL
    · rw [FiniteMeasure.tendsto_iff_forall_integral_tendsto]
      intro g
      let gR : (K ⊕ K) →ᵇ ℝ :=
        { toContinuousMap := ⟨Sum.elim 0 g, continuous_const.sumElim g.continuous⟩
          map_bounded' := ⟨2 * ‖g‖, fun z₁ z₂ ↦ by
            have hb (z : K ⊕ K) : ‖Sum.elim (0 : K → ℝ) (⇑g) z‖ ≤ ‖g‖ := by
              rcases z with x | y
              · simp
              · exact g.norm_coe_le_norm y
            calc dist (Sum.elim 0 (⇑g) z₁) (Sum.elim 0 (⇑g) z₂)
                ≤ ‖Sum.elim (0 : K → ℝ) (⇑g) z₁‖ + ‖Sum.elim (0 : K → ℝ) (⇑g) z₂‖ :=
                  dist_le_norm_add_norm _ _
              _ ≤ ‖g‖ + ‖g‖ := add_le_add (hb z₁) (hb z₂)
              _ = 2 * ‖g‖ := by ring⟩ }
      have heq (ν : FiniteMeasure (K ⊕ K)) :
          (∫ y, g y ∂(FiniteMeasure.sumSnd ν : Measure K)) = ∫ z, gR z ∂(ν : Measure (K ⊕ K)) := by
        conv_rhs => rw [← FiniteMeasure.sumCombine_sumFst_sumSnd ν]
        rw [hint_comb gR]
        have hl : gR.compContinuous ⟨Sum.inl, continuous_inl⟩ = 0 := by ext x; rfl
        have hr : gR.compContinuous ⟨Sum.inr, continuous_inr⟩ = g := by ext y; rfl
        rw [hl, hr]
        simp
      simpa only [pdapContinuousMeasure, pdapJointIter, heq] using htend gR
  · intro μStar_I μStar_C φ hφ htend_I htend_C ν_I ν_C
    rw [FiniteMeasure.tendsto_iff_forall_integral_tendsto] at htend_I htend_C
    have htend_comb : Tendsto
        (fun m ↦ (pdapIter (sumPredual FStar_I FStar_C) d α σ 0 hα (φ m)).toMeasure)
        atTop (𝓝 (FiniteMeasure.sumCombine μStar_I μStar_C)) := by
      rw [FiniteMeasure.tendsto_iff_forall_integral_tendsto]
      intro f
      have hstep : (fun m ↦
          ∫ z, f z ∂((pdapIter (sumPredual FStar_I FStar_C) d α σ 0 hα (φ m)).toMeasure :
            Measure (K ⊕ K))) =
          fun m ↦
            (∫ x, f.compContinuous ⟨Sum.inl, continuous_inl⟩ x ∂
              (pdapInitialMeasure FStar_I FStar_C d σ 0 hα (φ m) : Measure K)) +
            (∫ y, f.compContinuous ⟨Sum.inr, continuous_inr⟩ y ∂
              (pdapContinuousMeasure FStar_I FStar_C d σ 0 hα (φ m) : Measure K)) := by
        ext m
        have hcomb : FiniteMeasure.sumCombine
            (pdapInitialMeasure FStar_I FStar_C d σ 0 hα (φ m))
            (pdapContinuousMeasure FStar_I FStar_C d σ 0 hα (φ m)) =
            (pdapIter (sumPredual FStar_I FStar_C) d α σ 0 hα (φ m)).toMeasure :=
          sumCombine_pdapInitialMeasure_pdapContinuousMeasure FStar_I FStar_C d σ 0 hα (φ m)
        rw [← hcomb, hint_comb f]
      rw [hstep, hint_comb f]
      exact (htend_I _).add (htend_C _)
    rw [SparseInversion.sparseContaminantObjective_eq_radonObjective,
      SparseInversion.sparseContaminantObjective_eq_radonObjective]
    exact hmain.2 (FiniteMeasure.sumCombine μStar_I μStar_C) φ hφ htend_comb _

end PDAPWeakStarMetric

/-! ### 2. SUPG Finite Element Discretization, Discrete Adjoint Duality, and Nodal Maximum -/

section FiniteElementDiscretization

/-- Finite element mass matrix `M_{ij} = ⟪φ i, φ j⟫_ℝ` generated by a nodal basis
`φ : Fin n_dof → H` in a real inner product space `H` (`\label{sec:discretization}`, line 510). -/
def feMassMatrix {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {n_dof : ℕ} (φ : Fin n_dof → H) : Matrix (Fin n_dof) (Fin n_dof) ℝ :=
  Matrix.of fun i j ↦ ⟪φ i, φ j⟫_ℝ

theorem feMassMatrix_apply {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {n_dof : ℕ} (φ : Fin n_dof → H) (i j : Fin n_dof) :
    feMassMatrix φ i j = ⟪φ i, φ j⟫_ℝ := rfl

theorem transpose_feMassMatrix {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {n_dof : ℕ} (φ : Fin n_dof → H) :
    (feMassMatrix φ)ᵀ = feMassMatrix φ := by
  ext i j; simp [feMassMatrix_apply, real_inner_comm]

/-- Nodal finite element interpolation map `I(a) = ∑ i, a i • φ i` from
`EuclideanSpace ℝ (Fin n_dof)` into `H` (line 510). -/
def feInterp {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {n_dof : ℕ} (φ : Fin n_dof → H) : EuclideanSpace ℝ (Fin n_dof) →ₗ[ℝ] H where
  toFun a := ∑ i, a i • φ i
  map_add' a b := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' c a := by simp [smul_smul, Finset.smul_sum]

theorem feInterp_apply {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {n_dof : ℕ} (φ : Fin n_dof → H) (a : EuclideanSpace ℝ (Fin n_dof)) :
    feInterp φ a = ∑ i, a i • φ i := rfl

/-- **Exact $L^2(\Omega)$-to-$M$ inner-product isometry (line 511)**:
`⟪I(a), I(b)⟫_ℝ = ⟪M *ᵥ a, b⟫_ℝ` for all coefficient vectors `a, b ∈ ℝ^{n_dof}`. -/
theorem inner_feInterp_eq_inner_feMassMatrix {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {n_dof : ℕ} (φ : Fin n_dof → H)
    (a b : EuclideanSpace ℝ (Fin n_dof)) :
    ⟪feInterp φ a, feInterp φ b⟫_ℝ =
      ⟪WithLp.toLp 2 ((feMassMatrix φ).mulVec a.ofLp), b⟫_ℝ := by
  rw [feInterp_apply, feInterp_apply, sum_inner]
  simp_rw [inner_sum]
  rw [Finset.sum_comm, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Matrix.mulVec, dotProduct, RCLike.inner_apply, conj_trivial]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [real_inner_smul_left, real_inner_smul_right, feMassMatrix_apply, real_inner_comm]
  rw [mul_comm (a.ofLp i), ← mul_assoc]

/-- SUPG stabilization parameter `τ = min (h_E ^ 2 / (2 * κ)) (h_E / v_norm)` (line 513). -/
def supgTau (h_E κ v_norm : ℝ) : ℝ :=
  min (h_E ^ 2 / (2 * κ)) (h_E / v_norm)

theorem supgTau_def (h_E κ v_norm : ℝ) :
    supgTau h_E κ v_norm = min (h_E ^ 2 / (2 * κ)) (h_E / v_norm) := rfl

theorem supgTau_pos {h_E κ v_norm : ℝ} (hh : 0 < h_E) (hκ : 0 < κ) (hv : 0 < v_norm) :
    0 < supgTau h_E κ v_norm :=
  lt_min (div_pos (sq_pos_of_pos hh) (by positivity)) (div_pos hh hv)

/-- Implicit Euler SUPG forward system matrix
`M + Δt V + Δt κ K + Δt τ S + τ Vᵀ` (`\eqref{eq:weakAD}`, line 518). -/
def supgForwardStepMat {n_dof : ℕ} (M K V S : Matrix (Fin n_dof) (Fin n_dof) ℝ)
    (Δt κ τ : ℝ) : Matrix (Fin n_dof) (Fin n_dof) ℝ :=
  M + Δt • V + (Δt * κ) • K + (Δt * τ) • S + τ • Vᵀ

/-- Implicit Euler SUPG forward right-hand-side matrix `M + τ Vᵀ` (`\eqref{eq:weakAD}`). -/
def supgForwardRhsMat {n_dof : ℕ} (M V : Matrix (Fin n_dof) (Fin n_dof) ℝ) (τ : ℝ) :
    Matrix (Fin n_dof) (Fin n_dof) ℝ :=
  M + τ • Vᵀ

/-- Discrete dual adjoint system matrix
`M + Δt Vᵀ + Δt κ K + Δt τ Sᵀ + τ V` (`\eqref{eq:dis_adj}`, line 529). -/
def supgAdjointStepMat {n_dof : ℕ} (M K V S : Matrix (Fin n_dof) (Fin n_dof) ℝ)
    (Δt κ τ : ℝ) : Matrix (Fin n_dof) (Fin n_dof) ℝ :=
  M + Δt • Vᵀ + (Δt * κ) • K + (Δt * τ) • Sᵀ + τ • V

/-- Discrete dual adjoint propagation matrix `M + τ V` (`\eqref{eq:dis_adj}`). -/
def supgAdjointPrevMat {n_dof : ℕ} (M V : Matrix (Fin n_dof) (Fin n_dof) ℝ) (τ : ℝ) :
    Matrix (Fin n_dof) (Fin n_dof) ℝ :=
  M + τ • V

/-- **Exact discrete transpose duality (`\eqref{eq:weakAD}` vs `\eqref{eq:dis_adj}`,
lines 526–530)**: when `M` and `K` are symmetric,
`(supgForwardStepMat M K V S Δt κ τ)ᵀ = supgAdjointStepMat M K V S Δt κ τ` and
`(supgForwardRhsMat M V τ)ᵀ = supgAdjointPrevMat M V τ`. -/
theorem transpose_supgForwardStepMat {n_dof : ℕ} (M K V S : Matrix (Fin n_dof) (Fin n_dof) ℝ)
    (hM : Mᵀ = M) (hK : Kᵀ = K) (Δt κ τ : ℝ) :
    (supgForwardStepMat M K V S Δt κ τ)ᵀ = supgAdjointStepMat M K V S Δt κ τ := by
  simp only [supgForwardStepMat, supgAdjointStepMat, transpose_add, transpose_smul,
    transpose_transpose, hM, hK]

theorem transpose_supgForwardRhsMat {n_dof : ℕ} (M V : Matrix (Fin n_dof) (Fin n_dof) ℝ)
    (hM : Mᵀ = M) (τ : ℝ) :
    (supgForwardRhsMat M V τ)ᵀ = supgAdjointPrevMat M V τ := by
  simp only [supgForwardRhsMat, supgAdjointPrevMat, transpose_add, transpose_smul,
    transpose_transpose, hM]

/-- Discrete barycentric Dirac vector `δ⃗_{x^{obs}} = M⁻¹ *ᵥ ∑ j, a j • e_{l j}`
(`\eqref{eq:discret_dirac}`, line 544). -/
def barycentricDiscreteDirac {n_dof m : ℕ} (M : Matrix (Fin n_dof) (Fin n_dof) ℝ)
    (l : Fin m → Fin n_dof) (a : Fin m → ℝ) : Fin n_dof → ℝ :=
  M⁻¹.mulVec (∑ j, a j • Pi.single (l j) (1 : ℝ))

/-- **Exact discrete Dirac duality pairing (lines 542–545)**: when `M` is nonsingular
(`IsUnit M.det`), pairing `M *ᵥ barycentricDiscreteDirac M l a` against nodal values `u` recovers
the barycentric interpolation `∑ j, a j * u (l j)`. -/
theorem dotProduct_feMassMatrix_barycentricDiscreteDirac {n_dof m : ℕ}
    {M : Matrix (Fin n_dof) (Fin n_dof) ℝ} (hM : IsUnit M.det)
    (l : Fin m → Fin n_dof) (a : Fin m → ℝ) (u : Fin n_dof → ℝ) :
    dotProduct (M.mulVec (barycentricDiscreteDirac M l a)) u = ∑ j, a j * u (l j) := by
  rw [barycentricDiscreteDirac, mulVec_mulVec, Matrix.mul_nonsing_inv _ hM, one_mulVec,
    sum_dotProduct]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [smul_dotProduct, single_dotProduct, one_mul, smul_eq_mul]

/-- **Remark 2 (Piecewise-linear nodal maximum principle, lines 564–570)**: for any affine
function `φ` on a finite element cell and any point `x = ∑ j, a j • v j` in the convex hull of
vertices `v_1, ..., v_m` (`0 ≤ a j`, `∑ j, a j = 1`), `φ x` is bounded above by the maximum nodal
value `max_j φ (v j)`. -/
theorem affine_le_max_vertex_of_convex_comb {E : Type*} [AddCommGroup E] [Module ℝ E]
    (φ : E →ᵃ[ℝ] ℝ) {m : ℕ} [NeZero m] (v : Fin m → E) {a : Fin m → ℝ}
    (ha_nn : ∀ j, 0 ≤ a j) (ha_sum : ∑ j, a j = 1) :
    φ (∑ j, a j • v j) ≤ Finset.univ.sup' Finset.univ_nonempty (fun j ↦ φ (v j)) := by
  have haff_sum : ∀ s : Finset (Fin m),
      φ (∑ j ∈ s, a j • v j) = φ 0 + ∑ j ∈ s, a j * (φ (v j) - φ 0) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert j s hj ih =>
      rw [Finset.sum_insert hj, Finset.sum_insert hj, ← vadd_eq_add, AffineMap.map_vadd,
        map_smul, smul_eq_mul, ih, vadd_eq_add]
      have hlin : φ.linear (v j) = φ (v j) - φ 0 := by
        have h0 : φ (v j) = φ (v j +ᵥ (0 : E)) := by rw [vadd_eq_add, add_zero]
        rw [h0, AffineMap.map_vadd, vadd_eq_add]
        ring
      rw [hlin]
      ring
  have hφ_comb : φ (∑ j, a j • v j) = ∑ j, a j * φ (v j) := by
    rw [haff_sum Finset.univ]
    have hsplit : (∑ j : Fin m, a j * (φ (v j) - φ 0)) =
        (∑ j : Fin m, a j * φ (v j)) - (∑ j : Fin m, a j) * φ 0 := by
      simp only [mul_sub, Finset.sum_sub_distrib, Finset.sum_mul]
    rw [hsplit, ha_sum, one_mul]
    ring
  rw [hφ_comb]
  calc ∑ j : Fin m, a j * φ (v j)
      ≤ ∑ j : Fin m, a j * Finset.univ.sup' Finset.univ_nonempty (fun k ↦ φ (v k)) :=
        Finset.sum_le_sum fun j _ ↦
          mul_le_mul_of_nonneg_left
            (Finset.le_sup' (fun k ↦ φ (v k)) (Finset.mem_univ j)) (ha_nn j)
    _ = (∑ j : Fin m, a j) * Finset.univ.sup' Finset.univ_nonempty (fun k ↦ φ (v k)) :=
        (Finset.sum_mul _ _ _).symm
    _ = Finset.univ.sup' Finset.univ_nonempty (fun k ↦ φ (v k)) := by rw [ha_sum, one_mul]

end FiniteElementDiscretization

end PDAPDiscretization
end Papers.arxiv_2511_02552
