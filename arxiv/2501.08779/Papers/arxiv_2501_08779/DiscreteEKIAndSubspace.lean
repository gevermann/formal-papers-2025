

/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sydney Vernon, Eviatar Bach, Oliver R. A.
   Dunbar, "Nesterov Acceleration for Ensemble Kalman Inversion and Variants", arXiv:2501.08779v2,
   https://arxiv.org/abs/2501.08779v2, DOI: https://doi.org/10.1016/j.jcp.2025.114063. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.PosDef

import Mathlib.Algebra.Order.Star.Real
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

/-!
# Discrete Ensemble Kalman Inversion, Particle Nudging, and Invariant Subspaces

This module develops the finite-ensemble discrete-time Ensemble Kalman Inversion (EKI) operator,
empirical parameter and observation means and covariances, small-timestep drift consistency as
$\Delta t \to 0$, particle-level momentum nudging, Nesterov-accelerated EKI trajectories under
arbitrary momentum schedules, and the affine and linear invariant-subspace theorems together with
their dimension bounds.

## Main declarations

* `Papers.arxiv_2501_08779.ensembleMean`, `Papers.arxiv_2501_08779.ensembleObsMean`,
  `Papers.arxiv_2501_08779.empCrossCov`, `Papers.arxiv_2501_08779.empObsCov`,
  `Papers.arxiv_2501_08779.empParamCov`: empirical ensemble parameter mean,
  observation mean, parameter-observation cross-covariance, observation covariance, and parameter
  covariance, together with `Papers.arxiv_2501_08779.toEuclideanLin_empCrossCov`, symmetry,
  positive semidefiniteness (`Papers.arxiv_2501_08779.posSemidef_empObsCov`), regularized positive
  definiteness (`Papers.arxiv_2501_08779.posDef_add_smul_empObsCov`,
  `Papers.arxiv_2501_08779.isUnit_add_smul_empObsCov`), and continuity
  (`Papers.arxiv_2501_08779.continuous_ensembleMean`,
  `Papers.arxiv_2501_08779.continuous_ensembleObsMean`,
  `Papers.arxiv_2501_08779.continuous_empCrossCov`,
  `Papers.arxiv_2501_08779.continuous_empObsCov`).
* `Papers.arxiv_2501_08779.ekiDriftField`, `Papers.arxiv_2501_08779.ekiStepField`,
  `Papers.arxiv_2501_08779.ekiStep`, `Papers.arxiv_2501_08779.ekiTrajectory`: continuous-time
  particle drift vector field, regularized discrete EKI step field, single-step EKI map, iterated
  EKI trajectory, and small-timestep consistency
  (`Papers.arxiv_2501_08779.tendsto_ekiStepField_zero`,
  `Papers.arxiv_2501_08779.tendsto_ekiStep_div_sub`,
  `Papers.arxiv_2501_08779.continuousAt_ekiStepField_zero`).
* `Papers.arxiv_2501_08779.particleNudge`, `Papers.arxiv_2501_08779.nesterovEkiSeq`,
  `Papers.arxiv_2501_08779.nesterovEkiNudged`: polymorphic particle-level momentum extrapolation,
  Nesterov-accelerated EKI ensemble trajectory, nudged intermediate ensemble, zero-momentum
  reduction to standard EKI (`Papers.arxiv_2501_08779.nesterovEkiSeq_zero_momentum`), and the
  initialization subscript discrepancy witness
  `Papers.arxiv_2501_08779.alg1_init_subscript_discrepancy`.
* `Papers.arxiv_2501_08779.ekiStepField_mem_direction_affineSpan`,
  `Papers.arxiv_2501_08779.ekiStepField_mem_span`,
  `Papers.arxiv_2501_08779.ekiStep_mem_affineSpan`, `Papers.arxiv_2501_08779.ekiStep_mem_span`,
  `Papers.arxiv_2501_08779.particleNudge_mem_affineSpan`,
  `Papers.arxiv_2501_08779.particleNudge_mem_span`,
  `Papers.arxiv_2501_08779.ekiTrajectory_mem_affineSpan`,
  `Papers.arxiv_2501_08779.ekiTrajectory_mem_span`,
  `Papers.arxiv_2501_08779.nesterovEkiSeq_mem_affineSpan`,
  `Papers.arxiv_2501_08779.nesterovEkiSeq_mem_span`,
  `Papers.arxiv_2501_08779.nesterovEkiNudged_mem_affineSpan`,
  `Papers.arxiv_2501_08779.nesterovEkiNudged_mem_span`,
  `Papers.arxiv_2501_08779.ensembleMean_nesterovEkiSeq_mem_affineSpan`,
  `Papers.arxiv_2501_08779.ensembleMean_nesterovEkiSeq_mem_span`: single-step and all-time affine
  and linear subspace invariance for classical and Nesterov-accelerated EKI under arbitrary momentum
  schedules.
* `Papers.arxiv_2501_08779.finrank_direction_affineSpan_range_le`,
  `Papers.arxiv_2501_08779.finrank_span_range_le`,
  `Papers.arxiv_2501_08779.nesterovEkiSeq_mem_affineSpan_and_finrank_le`: dimension bounds showing
  that an $N$-particle ensemble explores at most an $(N - 1)$-dimensional affine subspace and an
  $N$-dimensional linear subspace.

## Source correspondence

Read against `Revised_Manuscript.tex` (`arXiv:2501.08779v2`):

* Section 1.2, lines 216–223 (`\label{eq:eki-alg}`): `Papers.arxiv_2501_08779.ensembleMean`,
  `Papers.arxiv_2501_08779.ensembleObsMean`, `Papers.arxiv_2501_08779.empCrossCov`,
  `Papers.arxiv_2501_08779.empObsCov`, `Papers.arxiv_2501_08779.empParamCov`,
  `Papers.arxiv_2501_08779.ekiDriftField`, `Papers.arxiv_2501_08779.ekiStepField`,
  `Papers.arxiv_2501_08779.ekiStep`, `Papers.arxiv_2501_08779.ekiTrajectory`,
  `Papers.arxiv_2501_08779.tendsto_ekiStepField_zero`,
  `Papers.arxiv_2501_08779.tendsto_ekiStep_div_sub`.
* Section 1.2, line 225, Section 2, lines 278–299 (`\label{alg:nest-eki}`), and Appendix A,
  lines 440–448 (`\label{eq:disc_nest}`, `\label{eq:dt_disc_nest}`):
  `Papers.arxiv_2501_08779.particleNudge`, `Papers.arxiv_2501_08779.nesterovEkiSeq`,
  `Papers.arxiv_2501_08779.nesterovEkiNudged`, `Papers.arxiv_2501_08779.nesterovEkiSeq_succ_sub`,
  `Papers.arxiv_2501_08779.nesterovEkiSeq_zero_momentum`,
  `Papers.arxiv_2501_08779.ekiTrajectory_mem_affineSpan`,
  `Papers.arxiv_2501_08779.nesterovEkiSeq_mem_affineSpan`,
  `Papers.arxiv_2501_08779.ensembleMean_nesterovEkiSeq_mem_affineSpan`.
* Appendix D, line 643 (`\label{sec:additional_experiments}`):
  `Papers.arxiv_2501_08779.finrank_direction_affineSpan_range_le`,
  `Papers.arxiv_2501_08779.finrank_span_range_le`,
  `Papers.arxiv_2501_08779.nesterovEkiSeq_mem_affineSpan_and_finrank_le`.
-/

@[expose] public section

noncomputable section

open Filter Matrix Topology
open scoped InnerProductSpace

namespace Papers.arxiv_2501_08779

/-! ### Empirical ensemble means and covariances -/

section EmpiricalStatistics

/-- Empirical parameter mean $\overline{u} = \frac{1}{N} \sum_{n} u^{(n)}$ of a finite particle
ensemble `u : ι → EuclideanSpace ℝ d`. -/
def ensembleMean {ι d : Type*} [Fintype ι] (u : ι → EuclideanSpace ℝ d) :
    EuclideanSpace ℝ d :=
  (Fintype.card ι : ℝ)⁻¹ • ∑ n, u n

/-- Defining formula for `Optimization.ensembleMean`. -/
theorem ensembleMean_def {ι d : Type*} [Fintype ι] (u : ι → EuclideanSpace ℝ d) :
    ensembleMean u = (Fintype.card ι : ℝ)⁻¹ • ∑ n, u n :=
  rfl

@[simp, grind =]
theorem ensembleMean_apply {ι d : Type*} [Fintype ι] (u : ι → EuclideanSpace ℝ d) (i : d) :
    ensembleMean u i = (Fintype.card ι : ℝ)⁻¹ * ∑ n, u n i := by
  simp [ensembleMean]

@[simp]
theorem ensembleMean_zero {ι d : Type*} [Fintype ι] :
    ensembleMean (0 : ι → EuclideanSpace ℝ d) = 0 := by
  simp [ensembleMean]

/-- The empirical mean of a constant ensemble on a nonempty index type equals that constant. -/
@[simp]
theorem ensembleMean_const {ι d : Type*} [Fintype ι] [Nonempty ι] (x : EuclideanSpace ℝ d) :
    ensembleMean (fun _ : ι ↦ x) = x := by
  have hcard : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [ensembleMean_def, Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℝ,
    smul_smul, inv_mul_cancel₀ hcard, one_smul]

/-- `Optimization.ensembleMean` preserves pointwise addition of ensembles. -/
theorem ensembleMean_add {ι d : Type*} [Fintype ι]
    (u v : ι → EuclideanSpace ℝ d) :
    ensembleMean (u + v) = ensembleMean u + ensembleMean v := by
  simp [ensembleMean, Pi.add_apply, Finset.sum_add_distrib, smul_add]

/-- `Optimization.ensembleMean` preserves pointwise subtraction of ensembles. -/
theorem ensembleMean_sub {ι d : Type*} [Fintype ι]
    (u v : ι → EuclideanSpace ℝ d) :
    ensembleMean (u - v) = ensembleMean u - ensembleMean v := by
  simp [ensembleMean, Pi.sub_apply, Finset.sum_sub_distrib, smul_sub]

/-- `Optimization.ensembleMean` commutes with scalar multiplication. -/
theorem ensembleMean_smul {ι d : Type*} [Fintype ι]
    (c : ℝ) (u : ι → EuclideanSpace ℝ d) :
    ensembleMean (c • u) = c • ensembleMean u := by
  rw [ensembleMean_def, ensembleMean_def]
  simp only [Pi.smul_apply, ← Finset.smul_sum]
  exact smul_comm _ _ _

/-- The centered ensemble deviations sum to zero. -/
theorem sum_sub_ensembleMean {ι d : Type*} [Fintype ι] (u : ι → EuclideanSpace ℝ d) :
    ∑ n, (u n - ensembleMean u) = 0 := by
  by_cases hι : Nonempty ι
  · have hcard : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℝ,
      ensembleMean_def, smul_smul, mul_inv_cancel₀ hcard, one_smul, sub_self]
  · have : IsEmpty ι := not_nonempty_iff.mp hι
    simp

/-- Empirical observation mean
$\overline{\mathcal{G}(u)} = \frac{1}{N} \sum_{n} \mathcal{G}(u^{(n)})$ of a forward model `G`
across a finite particle ensemble `u`. -/
def ensembleObsMean {ι d k : Type*} [Fintype ι]
    (G : EuclideanSpace ℝ d → EuclideanSpace ℝ k) (u : ι → EuclideanSpace ℝ d) :
    EuclideanSpace ℝ k :=
  (Fintype.card ι : ℝ)⁻¹ • ∑ n, G (u n)

/-- Defining formula for `Optimization.ensembleObsMean`. -/
theorem ensembleObsMean_def {ι d k : Type*} [Fintype ι]
    (G : EuclideanSpace ℝ d → EuclideanSpace ℝ k) (u : ι → EuclideanSpace ℝ d) :
    ensembleObsMean G u = (Fintype.card ι : ℝ)⁻¹ • ∑ n, G (u n) :=
  rfl

/-- `Optimization.ensembleObsMean` coincides with `Optimization.ensembleMean` of `G ∘ u`. -/
theorem ensembleObsMean_eq_ensembleMean_comp {ι d k : Type*} [Fintype ι]
    (G : EuclideanSpace ℝ d → EuclideanSpace ℝ k) (u : ι → EuclideanSpace ℝ d) :
    ensembleObsMean G u = ensembleMean (G ∘ u) :=
  rfl

@[simp, grind =]
theorem ensembleObsMean_apply {ι d k : Type*} [Fintype ι]
    (G : EuclideanSpace ℝ d → EuclideanSpace ℝ k) (u : ι → EuclideanSpace ℝ d) (m : k) :
    ensembleObsMean G u m = (Fintype.card ι : ℝ)⁻¹ * ∑ n, G (u n) m := by
  simp [ensembleObsMean]

@[simp]
theorem ensembleObsMean_id {ι d : Type*} [Fintype ι] (u : ι → EuclideanSpace ℝ d) :
    ensembleObsMean id u = ensembleMean u :=
  rfl

/-- The centered observation deviations sum to zero. -/
theorem sum_sub_ensembleObsMean {ι d k : Type*} [Fintype ι]
    (G : EuclideanSpace ℝ d → EuclideanSpace ℝ k) (u : ι → EuclideanSpace ℝ d) :
    ∑ n, (G (u n) - ensembleObsMean G u) = 0 :=
  sum_sub_ensembleMean (G ∘ u)

/-- Empirical parameter-observation cross-covariance matrix
$C^{u\mathcal{G}} = \frac{1}{N} \sum_{n} (u^{(n)} - \overline{u}) \otimes
(\mathcal{G}(u^{(n)}) - \overline{\mathcal{G}(u)})$. -/
def empCrossCov {ι d k : Type*} [Fintype ι]
    (G : EuclideanSpace ℝ d → EuclideanSpace ℝ k) (u : ι → EuclideanSpace ℝ d) :
    Matrix d k ℝ :=
  fun i m ↦ (Fintype.card ι : ℝ)⁻¹ *
    ∑ n, (u n i - ensembleMean u i) * (G (u n) m - ensembleObsMean G u m)

/-- Defining formula for `Optimization.empCrossCov`. -/
theorem empCrossCov_def {ι d k : Type*} [Fintype ι]
    (G : EuclideanSpace ℝ d → EuclideanSpace ℝ k) (u : ι → EuclideanSpace ℝ d) :
    empCrossCov G u = fun i m ↦ (Fintype.card ι : ℝ)⁻¹ *
      ∑ n, (u n i - ensembleMean u i) * (G (u n) m - ensembleObsMean G u m) :=
  rfl

@[simp, grind =]
theorem empCrossCov_apply {ι d k : Type*} [Fintype ι]
    (G : EuclideanSpace ℝ d → EuclideanSpace ℝ k) (u : ι → EuclideanSpace ℝ d) (i : d) (m : k) :
    empCrossCov G u i m = (Fintype.card ι : ℝ)⁻¹ *
      ∑ n, (u n i - ensembleMean u i) * (G (u n) m - ensembleObsMean G u m) :=
  rfl

/-- Action of `Optimization.empCrossCov` on an observation-space vector `w` as a weighted sum of
centered ensemble deviations weighted by observation inner products. -/
theorem toEuclideanLin_empCrossCov {ι d k : Type*} [Fintype ι] [Fintype k] [DecidableEq k]
    (G : EuclideanSpace ℝ d → EuclideanSpace ℝ k) (u : ι → EuclideanSpace ℝ d)
    (w : EuclideanSpace ℝ k) :
    (empCrossCov G u).toEuclideanLin w =
      (Fintype.card ι : ℝ)⁻¹ • ∑ n, ⟪G (u n) - ensembleObsMean G u, w⟫_ℝ •
        (u n - ensembleMean u) := by
  ext i
  simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
    empCrossCov_apply, PiLp.smul_apply, WithLp.ofLp_sum, Finset.sum_apply, PiLp.sub_apply,
    smul_eq_mul, ensembleMean_apply, ensembleObsMean_apply, PiLp.inner_apply, RCLike.inner_apply,
    conj_trivial]
  simp_rw [mul_assoc, ← Finset.mul_sum, Finset.sum_mul]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun (n : ι) _ ↦ ?_
  refine Finset.sum_congr rfl fun (m : k) _ ↦ ?_
  ring

/-- Empirical observation covariance matrix
$C^{\mathcal{G}\mathcal{G}} = \frac{1}{N} \sum_{n}
(\mathcal{G}(u^{(n)}) - \overline{\mathcal{G}(u)}) \otimes
(\mathcal{G}(u^{(n)}) - \overline{\mathcal{G}(u)})$. -/
def empObsCov {ι d k : Type*} [Fintype ι]
    (G : EuclideanSpace ℝ d → EuclideanSpace ℝ k) (u : ι → EuclideanSpace ℝ d) :
    Matrix k k ℝ :=
  fun m₁ m₂ ↦ (Fintype.card ι : ℝ)⁻¹ *
    ∑ n, (G (u n) m₁ - ensembleObsMean G u m₁) * (G (u n) m₂ - ensembleObsMean G u m₂)

/-- Defining formula for `Optimization.empObsCov`. -/
theorem empObsCov_def {ι d k : Type*} [Fintype ι]
    (G : EuclideanSpace ℝ d → EuclideanSpace ℝ k) (u : ι → EuclideanSpace ℝ d) :
    empObsCov G u = fun m₁ m₂ ↦ (Fintype.card ι : ℝ)⁻¹ *
      ∑ n, (G (u n) m₁ - ensembleObsMean G u m₁) * (G (u n) m₂ - ensembleObsMean G u m₂) :=
  rfl

@[simp, grind =]
theorem empObsCov_apply {ι d k : Type*} [Fintype ι]
    (G : EuclideanSpace ℝ d → EuclideanSpace ℝ k) (u : ι → EuclideanSpace ℝ d) (m₁ m₂ : k) :
    empObsCov G u m₁ m₂ = (Fintype.card ι : ℝ)⁻¹ *
      ∑ n, (G (u n) m₁ - ensembleObsMean G u m₁) * (G (u n) m₂ - ensembleObsMean G u m₂) :=
  rfl

/-- `Optimization.empObsCov` coincides with `Optimization.empCrossCov id (G ∘ u)`. -/
theorem empObsCov_eq_empCrossCov_comp {ι d k : Type*} [Fintype ι]
    (G : EuclideanSpace ℝ d → EuclideanSpace ℝ k) (u : ι → EuclideanSpace ℝ d) :
    empObsCov G u = empCrossCov id (G ∘ u) :=
  rfl

/-- Action of `Optimization.empObsCov` on an observation-space vector `w`. -/
theorem toEuclideanLin_empObsCov {ι d k : Type*} [Fintype ι] [Fintype k] [DecidableEq k]
    (G : EuclideanSpace ℝ d → EuclideanSpace ℝ k) (u : ι → EuclideanSpace ℝ d)
    (w : EuclideanSpace ℝ k) :
    (empObsCov G u).toEuclideanLin w =
      (Fintype.card ι : ℝ)⁻¹ • ∑ n, ⟪G (u n) - ensembleObsMean G u, w⟫_ℝ •
        (G (u n) - ensembleObsMean G u) :=
  toEuclideanLin_empCrossCov id (G ∘ u) w

/-- Empirical parameter covariance matrix
$C^{uu} = \frac{1}{N} \sum_{n} (u^{(n)} - \overline{u}) \otimes (u^{(n)} - \overline{u})$. -/
def empParamCov {ι d : Type*} [Fintype ι] (u : ι → EuclideanSpace ℝ d) : Matrix d d ℝ :=
  empCrossCov id u

/-- Defining formula for `Optimization.empParamCov`. -/
theorem empParamCov_def {ι d : Type*} [Fintype ι] (u : ι → EuclideanSpace ℝ d) :
    empParamCov u = empCrossCov id u :=
  rfl

@[simp, grind =]
theorem empParamCov_apply {ι d : Type*} [Fintype ι] (u : ι → EuclideanSpace ℝ d) (i₁ i₂ : d) :
    empParamCov u i₁ i₂ = (Fintype.card ι : ℝ)⁻¹ *
      ∑ n, (u n i₁ - ensembleMean u i₁) * (u n i₂ - ensembleMean u i₂) :=
  rfl

/-- `Optimization.empParamCov` coincides with `Optimization.empObsCov id`. -/
theorem empParamCov_eq_empObsCov_id {ι d : Type*} [Fintype ι] (u : ι → EuclideanSpace ℝ d) :
    empParamCov u = empObsCov id u :=
  rfl

/-- The empirical observation covariance matrix is symmetric. -/
theorem isSymm_empObsCov {ι d k : Type*} [Fintype ι]
    (G : EuclideanSpace ℝ d → EuclideanSpace ℝ k) (u : ι → EuclideanSpace ℝ d) :
    (empObsCov G u).IsSymm := by
  ext m₁ m₂
  simp only [transpose_apply, empObsCov_apply]
  congr 1
  exact Finset.sum_congr rfl fun n _ ↦ mul_comm _ _

/-- The empirical observation covariance matrix is Hermitian. -/
theorem isHermitian_empObsCov {ι d k : Type*} [Fintype ι]
    (G : EuclideanSpace ℝ d → EuclideanSpace ℝ k) (u : ι → EuclideanSpace ℝ d) :
    (empObsCov G u).IsHermitian := by
  rw [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial]
  exact isSymm_empObsCov G u

/-- The empirical observation covariance matrix is positive semidefinite. -/
theorem posSemidef_empObsCov {ι d k : Type*} [Fintype ι]
    (G : EuclideanSpace ℝ d → EuclideanSpace ℝ k) (u : ι → EuclideanSpace ℝ d) :
    (empObsCov G u).PosSemidef := by
  refine ⟨isHermitian_empObsCov G u, fun x ↦ ?_⟩
  have hrew :
      (x.sum fun m₁ x₁ ↦ x.sum fun m₂ x₂ ↦ star x₁ * empObsCov G u m₁ m₂ * x₂) =
        (Fintype.card ι : ℝ)⁻¹ *
          ∑ n, (x.sum fun m xm ↦ xm * (G (u n) m - ensembleObsMean G u m)) ^ 2 := by
    let f : ι → k → ℝ := fun n m ↦ G (u n) m - ensembleObsMean G u m
    change (∑ m₁ ∈ x.support, ∑ m₂ ∈ x.support,
        star (x m₁) * ((Fintype.card ι : ℝ)⁻¹ * ∑ n : ι, f n m₁ * f n m₂) * x m₂) =
      (Fintype.card ι : ℝ)⁻¹ * ∑ n : ι, (∑ m ∈ x.support, x m * f n m) ^ 2
    have hsq : ∀ n : ι, (∑ m ∈ x.support, x m * f n m) ^ 2 =
        ∑ m₁ ∈ x.support, ∑ m₂ ∈ x.support, x m₁ * (f n m₁ * f n m₂) * x m₂ := by
      intro n
      rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun m₁ _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m₂ _ ↦ ?_
      ring
    simp_rw [star_trivial, hsq]
    conv_rhs =>
      arg 2
      rw [Finset.sum_comm]
      arg 2
      ext m₁
      rw [Finset.sum_comm]
    conv_rhs => rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m₁ _ ↦ ?_
    conv_rhs => rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m₂ _ ↦ ?_
    simp_rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    ring
  rw [hrew]
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
    (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- The empirical parameter covariance matrix is symmetric. -/
theorem isSymm_empParamCov {ι d : Type*} [Fintype ι] (u : ι → EuclideanSpace ℝ d) :
    (empParamCov u).IsSymm :=
  isSymm_empObsCov id u

/-- The empirical parameter covariance matrix is Hermitian. -/
theorem isHermitian_empParamCov {ι d : Type*} [Fintype ι] (u : ι → EuclideanSpace ℝ d) :
    (empParamCov u).IsHermitian :=
  isHermitian_empObsCov id u

/-- The empirical parameter covariance matrix is positive semidefinite. -/
theorem posSemidef_empParamCov {ι d : Type*} [Fintype ι] (u : ι → EuclideanSpace ℝ d) :
    (empParamCov u).PosSemidef :=
  posSemidef_empObsCov id u

/-- For positive-definite noise covariance `Γ` and nonnegative step size `Δt`, the regularized
observation covariance `Γ + Δt • empObsCov G u` is positive definite. -/
theorem posDef_add_smul_empObsCov {ι d k : Type*} [Fintype ι]
    (G : EuclideanSpace ℝ d → EuclideanSpace ℝ k) (u : ι → EuclideanSpace ℝ d)
    {Γ : Matrix k k ℝ} {Δt : ℝ} (hΓ : Γ.PosDef) (hΔt : 0 ≤ Δt) :
    (Γ + Δt • empObsCov G u).PosDef :=
  hΓ.add_posSemidef ((posSemidef_empObsCov G u).smul hΔt)

/-- For positive-definite noise covariance `Γ` and nonnegative step size `Δt`, the regularized
observation covariance `Γ + Δt • empObsCov G u` is an invertible matrix. -/
theorem isUnit_add_smul_empObsCov {ι d k : Type*} [Fintype ι] [Fintype k] [DecidableEq k]
    (G : EuclideanSpace ℝ d → EuclideanSpace ℝ k) (u : ι → EuclideanSpace ℝ d)
    {Γ : Matrix k k ℝ} {Δt : ℝ} (hΓ : Γ.PosDef) (hΔt : 0 ≤ Δt) :
    IsUnit (Γ + Δt • empObsCov G u) :=
  (posDef_add_smul_empObsCov G u hΓ hΔt).isUnit

end EmpiricalStatistics

/-! ### Continuity of empirical ensemble statistics -/

section ContinuityEmpirical

private lemma continuous_eval_particle {ι d : Type*} (n : ι) :
    Continuous (fun v : ι → EuclideanSpace ℝ d ↦ v n) :=
  continuous_apply n

private lemma continuousAt_sum_real {X α : Type*} [TopologicalSpace X] {x : X}
    (s : Finset α) {f : α → X → ℝ} (hf : ∀ a ∈ s, ContinuousAt (f a) x) :
    ContinuousAt (fun y ↦ ∑ a ∈ s, f a y) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousAt_const
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))

/-- `Optimization.ensembleMean` is continuous on finite ensembles in `EuclideanSpace ℝ d`. -/
@[continuity, fun_prop]
theorem continuous_ensembleMean {ι d : Type*} [Fintype ι] :
    Continuous (ensembleMean (ι := ι) (d := d)) := by
  have heq : (ensembleMean (ι := ι) (d := d)) = fun v ↦
      WithLp.toLp 2 (fun i : d ↦ (Fintype.card ι : ℝ)⁻¹ * ∑ n : ι, v n i) := by
    ext v i
    simp [ensembleMean]
  rw [heq]
  refine (PiLp.continuous_toLp 2 (fun _ : d ↦ ℝ)).comp
    (continuous_pi fun i ↦ continuous_iff_continuousAt.mpr fun v ↦ ?_)
  exact continuousAt_const.mul (continuousAt_sum_real Finset.univ fun n _ ↦
    ((PiLp.continuous_apply 2 (fun _ : d ↦ ℝ) i).comp (continuous_eval_particle n)).continuousAt)

/-- If `G` is continuous at every particle `u n`, then `Optimization.ensembleObsMean G` is
continuous at `u`. -/
theorem continuousAt_ensembleObsMean {ι d k : Type*} [Fintype ι]
    {G : EuclideanSpace ℝ d → EuclideanSpace ℝ k} {u : ι → EuclideanSpace ℝ d}
    (hG : ∀ n, ContinuousAt G (u n)) :
    ContinuousAt (ensembleObsMean G) u := by
  have heq : ensembleObsMean G = fun v : ι → EuclideanSpace ℝ d ↦
      WithLp.toLp 2 (fun m : k ↦ (Fintype.card ι : ℝ)⁻¹ * ∑ n : ι, G (v n) m) := by
    ext v m
    simp [ensembleObsMean]
  rw [heq]
  refine ContinuousAt.comp (PiLp.continuous_toLp 2 (fun _ : k ↦ ℝ)).continuousAt
    (continuousAt_pi.mpr fun m ↦ ?_)
  refine continuousAt_const.mul (continuousAt_sum_real Finset.univ fun n _ ↦ ?_)
  exact ContinuousAt.comp (PiLp.continuous_apply 2 (fun _ : k ↦ ℝ) m).continuousAt
    (ContinuousAt.comp (x := u) (hG n) (continuous_eval_particle n).continuousAt)

/-- Whenever `G` is continuous, `Optimization.ensembleObsMean G` is continuous. -/
@[continuity, fun_prop]
theorem continuous_ensembleObsMean {ι d k : Type*} [Fintype ι]
    {G : EuclideanSpace ℝ d → EuclideanSpace ℝ k} (hG : Continuous G) :
    Continuous (ensembleObsMean (ι := ι) G) :=
  continuous_iff_continuousAt.mpr fun _ ↦ continuousAt_ensembleObsMean fun _ ↦ hG.continuousAt

/-- If `G` is continuous at every particle `u n`, then `Optimization.empCrossCov G` is continuous
at `u`. -/
theorem continuousAt_empCrossCov {ι d k : Type*} [Fintype ι]
    {G : EuclideanSpace ℝ d → EuclideanSpace ℝ k} {u : ι → EuclideanSpace ℝ d}
    (hG : ∀ n, ContinuousAt G (u n)) :
    ContinuousAt (empCrossCov G) u := by
  change ContinuousAt (fun v : ι → EuclideanSpace ℝ d ↦ fun i : d ↦ fun m : k ↦
    empCrossCov G v i m) u
  rw [continuousAt_pi]
  intro i
  rw [continuousAt_pi]
  intro m
  have hmean : ContinuousAt (fun v : ι → EuclideanSpace ℝ d ↦ ensembleMean v i) u :=
    ((PiLp.continuous_apply 2 (fun _ : d ↦ ℝ) i).comp continuous_ensembleMean).continuousAt
  have hobs : ContinuousAt (fun v : ι → EuclideanSpace ℝ d ↦ ensembleObsMean G v m) u := by
    change ContinuousAt ((fun w : EuclideanSpace ℝ k ↦ w m) ∘ ensembleObsMean G) u
    exact ContinuousAt.comp (PiLp.continuous_apply 2 (fun _ : k ↦ ℝ) m).continuousAt
      (continuousAt_ensembleObsMean hG)
  refine continuousAt_const.mul (continuousAt_sum_real Finset.univ fun n _ ↦ ?_)
  have hun : ContinuousAt (fun v : ι → EuclideanSpace ℝ d ↦ v n i) u :=
    ((PiLp.continuous_apply 2 (fun _ : d ↦ ℝ) i).comp (continuous_eval_particle n)).continuousAt
  have hGn : ContinuousAt (fun v : ι → EuclideanSpace ℝ d ↦ G (v n) m) u :=
    ContinuousAt.comp (PiLp.continuous_apply 2 (fun _ : k ↦ ℝ) m).continuousAt
      (ContinuousAt.comp (x := u) (hG n) (continuous_eval_particle n).continuousAt)
  exact (hun.sub hmean).mul (hGn.sub hobs)

/-- Whenever `G` is continuous, `Optimization.empCrossCov G` is continuous. -/
@[continuity, fun_prop]
theorem continuous_empCrossCov {ι d k : Type*} [Fintype ι]
    {G : EuclideanSpace ℝ d → EuclideanSpace ℝ k} (hG : Continuous G) :
    Continuous (empCrossCov (ι := ι) G) :=
  continuous_iff_continuousAt.mpr fun _ ↦ continuousAt_empCrossCov fun _ ↦ hG.continuousAt

/-- If `G` is continuous at every particle `u n`, then `Optimization.empObsCov G` is continuous
at `u`. -/
theorem continuousAt_empObsCov {ι d k : Type*} [Fintype ι]
    {G : EuclideanSpace ℝ d → EuclideanSpace ℝ k} {u : ι → EuclideanSpace ℝ d}
    (hG : ∀ n, ContinuousAt G (u n)) :
    ContinuousAt (empObsCov G) u := by
  have hcomp : ContinuousAt (fun v : ι → EuclideanSpace ℝ d ↦ G ∘ v) u :=
    continuousAt_pi.mpr fun n ↦
      ContinuousAt.comp (x := u) (hG n) (continuous_eval_particle n).continuousAt
  exact ContinuousAt.comp (x := u) (continuous_empCrossCov continuous_id).continuousAt hcomp

/-- Whenever `G` is continuous, `Optimization.empObsCov G` is continuous. -/
@[continuity, fun_prop]
theorem continuous_empObsCov {ι d k : Type*} [Fintype ι]
    {G : EuclideanSpace ℝ d → EuclideanSpace ℝ k} (hG : Continuous G) :
    Continuous (empObsCov (ι := ι) G) :=
  continuous_iff_continuousAt.mpr fun _ ↦ continuousAt_empObsCov fun _ ↦ hG.continuousAt

/-- `Optimization.empParamCov` is continuous on finite ensembles in `EuclideanSpace ℝ d`. -/
@[continuity, fun_prop]
theorem continuous_empParamCov {ι d : Type*} [Fintype ι] :
    Continuous (empParamCov (ι := ι) (d := d)) :=
  continuous_empCrossCov continuous_id

end ContinuityEmpirical

/-! ### Discrete EKI step and small-timestep consistency -/

section DiscreteEKI

/-- Continuous-time particle EKI drift vector field
$C^{u\mathcal{G}}(u) \Gamma^{-1} (y - \mathcal{G}(u^{(n)}))$. -/
def ekiDriftField {ι d k : Type*} [Fintype ι] [Fintype k] [DecidableEq k]
    (G : EuclideanSpace ℝ d → EuclideanSpace ℝ k) (Γ : Matrix k k ℝ)
    (y : EuclideanSpace ℝ k) (u : ι → EuclideanSpace ℝ d) (n : ι) :
    EuclideanSpace ℝ d :=
  (empCrossCov G u).toEuclideanLin (Γ⁻¹.toEuclideanLin (y - G (u n)))

/-- Defining formula for `Optimization.ekiDriftField`. -/
theorem ekiDriftField_def {ι d k : Type*} [Fintype ι] [Fintype k] [DecidableEq k]
    (G : EuclideanSpace ℝ d → EuclideanSpace ℝ k) (Γ : Matrix k k ℝ)
    (y : EuclideanSpace ℝ k) (u : ι → EuclideanSpace ℝ d) (n : ι) :
    ekiDriftField G Γ y u n =
      (empCrossCov G u).toEuclideanLin (Γ⁻¹.toEuclideanLin (y - G (u n))) :=
  rfl

@[simp, grind =]
theorem ekiDriftField_apply {ι d k : Type*} [Fintype ι] [Fintype k] [DecidableEq k]
    (G : EuclideanSpace ℝ d → EuclideanSpace ℝ k) (Γ : Matrix k k ℝ)
    (y : EuclideanSpace ℝ k) (u : ι → EuclideanSpace ℝ d) (n : ι) (i : d) :
    ekiDriftField G Γ y u n i =
      ((empCrossCov G u * Γ⁻¹) *ᵥ y.ofLp) i -
        ((empCrossCov G u * Γ⁻¹) *ᵥ (G (u n)).ofLp) i := by
  simp [ekiDriftField]

/-- Centered-deviation expansion of `Optimization.ekiDriftField`. -/
theorem ekiDriftField_eq_smul_sum {ι d k : Type*} [Fintype ι] [Fintype k] [DecidableEq k]
    (G : EuclideanSpace ℝ d → EuclideanSpace ℝ k) (Γ : Matrix k k ℝ)
    (y : EuclideanSpace ℝ k) (u : ι → EuclideanSpace ℝ d) (n : ι) :
    ekiDriftField G Γ y u n =
      (Fintype.card ι : ℝ)⁻¹ • ∑ m,
        ⟪G (u m) - ensembleObsMean G u, Γ⁻¹.toEuclideanLin (y - G (u n))⟫_ℝ •
          (u m - ensembleMean u) :=
  toEuclideanLin_empCrossCov G u _

/-- Discrete EKI step vector field
$C^{u\mathcal{G}}(u) (\Gamma + \Delta t C^{\mathcal{G}\mathcal{G}}(u))^{-1}
(y - \mathcal{G}(u^{(n)}))$. -/
def ekiStepField {ι d k : Type*} [Fintype ι] [Fintype k] [DecidableEq k]
    (G : EuclideanSpace ℝ d → EuclideanSpace ℝ k) (Γ : Matrix k k ℝ)
    (y : EuclideanSpace ℝ k) (Δt : ℝ) (u : ι → EuclideanSpace ℝ d) (n : ι) :
    EuclideanSpace ℝ d :=
  (empCrossCov G u).toEuclideanLin ((Γ + Δt • empObsCov G u)⁻¹.toEuclideanLin (y - G (u n)))

/-- Defining formula for `Optimization.ekiStepField`. -/
theorem ekiStepField_def {ι d k : Type*} [Fintype ι] [Fintype k] [DecidableEq k]
    (G : EuclideanSpace ℝ d → EuclideanSpace ℝ k) (Γ : Matrix k k ℝ)
    (y : EuclideanSpace ℝ k) (Δt : ℝ) (u : ι → EuclideanSpace ℝ d) (n : ι) :
    ekiStepField G Γ y Δt u n =
      (empCrossCov G u).toEuclideanLin
        ((Γ + Δt • empObsCov G u)⁻¹.toEuclideanLin (y - G (u n))) :=
  rfl

@[simp, grind =]
theorem ekiStepField_apply {ι d k : Type*} [Fintype ι] [Fintype k] [DecidableEq k]
    (G : EuclideanSpace ℝ d → EuclideanSpace ℝ k) (Γ : Matrix k k ℝ)
    (y : EuclideanSpace ℝ k) (Δt : ℝ) (u : ι → EuclideanSpace ℝ d) (n : ι) (i : d) :
    ekiStepField G Γ y Δt u n i =
      ((empCrossCov G u * (Γ + Δt • empObsCov G u)⁻¹) *ᵥ y.ofLp) i -
        ((empCrossCov G u * (Γ + Δt • empObsCov G u)⁻¹) *ᵥ (G (u n)).ofLp) i := by
  simp [ekiStepField]

/-- At zero step size `Δt = 0`, `Optimization.ekiStepField` reduces to
`Optimization.ekiDriftField`. -/
@[simp]
theorem ekiStepField_zero {ι d k : Type*} [Fintype ι] [Fintype k] [DecidableEq k]
    (G : EuclideanSpace ℝ d → EuclideanSpace ℝ k) (Γ : Matrix k k ℝ)
    (y : EuclideanSpace ℝ k) (u : ι → EuclideanSpace ℝ d) (n : ι) :
    ekiStepField G Γ y 0 u n = ekiDriftField G Γ y u n := by
  simp [ekiStepField, ekiDriftField]

/-- Centered-deviation expansion of `Optimization.ekiStepField`. -/
theorem ekiStepField_eq_smul_sum {ι d k : Type*} [Fintype ι] [Fintype k] [DecidableEq k]
    (G : EuclideanSpace ℝ d → EuclideanSpace ℝ k) (Γ : Matrix k k ℝ)
    (y : EuclideanSpace ℝ k) (Δt : ℝ) (u : ι → EuclideanSpace ℝ d) (n : ι) :
    ekiStepField G Γ y Δt u n =
      (Fintype.card ι : ℝ)⁻¹ • ∑ m,
        ⟪G (u m) - ensembleObsMean G u,
          (Γ + Δt • empObsCov G u)⁻¹.toEuclideanLin (y - G (u n))⟫_ℝ •
            (u m - ensembleMean u) :=
  toEuclideanLin_empCrossCov G u _

/-- Single-step discrete Ensemble Kalman Inversion update
$u^{(n)} \mapsto u^{(n)} + \Delta t C^{u\mathcal{G}}(u)
(\Gamma + \Delta t C^{\mathcal{G}\mathcal{G}}(u))^{-1} (y - \mathcal{G}(u^{(n)}))$. -/
def ekiStep {ι d k : Type*} [Fintype ι] [Fintype k] [DecidableEq k]
    (G : EuclideanSpace ℝ d → EuclideanSpace ℝ k) (Γ : Matrix k k ℝ)
    (y : EuclideanSpace ℝ k) (Δt : ℝ) (u : ι → EuclideanSpace ℝ d) :
    ι → EuclideanSpace ℝ d :=
  fun n ↦ u n + Δt • ekiStepField G Γ y Δt u n

/-- Defining formula for `Optimization.ekiStep`. -/
theorem ekiStep_def {ι d k : Type*} [Fintype ι] [Fintype k] [DecidableEq k]
    (G : EuclideanSpace ℝ d → EuclideanSpace ℝ k) (Γ : Matrix k k ℝ)
    (y : EuclideanSpace ℝ k) (Δt : ℝ) (u : ι → EuclideanSpace ℝ d) :
    ekiStep G Γ y Δt u = fun n ↦ u n + Δt • ekiStepField G Γ y Δt u n :=
  rfl

@[simp, grind =]
theorem ekiStep_apply {ι d k : Type*} [Fintype ι] [Fintype k] [DecidableEq k]
    (G : EuclideanSpace ℝ d → EuclideanSpace ℝ k) (Γ : Matrix k k ℝ)
    (y : EuclideanSpace ℝ k) (Δt : ℝ) (u : ι → EuclideanSpace ℝ d) (n : ι) :
    ekiStep G Γ y Δt u n = u n + Δt • ekiStepField G Γ y Δt u n :=
  rfl

@[simp]
theorem ekiStep_zero {ι d k : Type*} [Fintype ι] [Fintype k] [DecidableEq k]
    (G : EuclideanSpace ℝ d → EuclideanSpace ℝ k) (Γ : Matrix k k ℝ)
    (y : EuclideanSpace ℝ k) (u : ι → EuclideanSpace ℝ d) :
    ekiStep G Γ y 0 u = u := by
  ext n i
  simp

/-- Discrete-time standard EKI trajectory `u_j = (ekiStep G Γ y Δt)^[j] u₀`. -/
def ekiTrajectory {ι d k : Type*} [Fintype ι] [Fintype k] [DecidableEq k]
    (G : EuclideanSpace ℝ d → EuclideanSpace ℝ k) (Γ : Matrix k k ℝ)
    (y : EuclideanSpace ℝ k) (Δt : ℝ) (u₀ : ι → EuclideanSpace ℝ d) (j : ℕ) :
    ι → EuclideanSpace ℝ d :=
  (ekiStep G Γ y Δt)^[j] u₀

/-- Defining formula for `Optimization.ekiTrajectory`. -/
theorem ekiTrajectory_def {ι d k : Type*} [Fintype ι] [Fintype k] [DecidableEq k]
    (G : EuclideanSpace ℝ d → EuclideanSpace ℝ k) (Γ : Matrix k k ℝ)
    (y : EuclideanSpace ℝ k) (Δt : ℝ) (u₀ : ι → EuclideanSpace ℝ d) (j : ℕ) :
    ekiTrajectory G Γ y Δt u₀ j = (ekiStep G Γ y Δt)^[j] u₀ :=
  rfl

@[simp]
theorem ekiTrajectory_zero {ι d k : Type*} [Fintype ι] [Fintype k] [DecidableEq k]
    (G : EuclideanSpace ℝ d → EuclideanSpace ℝ k) (Γ : Matrix k k ℝ)
    (y : EuclideanSpace ℝ k) (Δt : ℝ) (u₀ : ι → EuclideanSpace ℝ d) :
    ekiTrajectory G Γ y Δt u₀ 0 = u₀ :=
  rfl

@[simp]
theorem ekiTrajectory_succ {ι d k : Type*} [Fintype ι] [Fintype k] [DecidableEq k]
    (G : EuclideanSpace ℝ d → EuclideanSpace ℝ k) (Γ : Matrix k k ℝ)
    (y : EuclideanSpace ℝ k) (Δt : ℝ) (u₀ : ι → EuclideanSpace ℝ d) (j : ℕ) :
    ekiTrajectory G Γ y Δt u₀ (j + 1) =
      ekiStep G Γ y Δt (ekiTrajectory G Γ y Δt u₀ j) :=
  Function.iterate_succ_apply' _ j u₀

end DiscreteEKI

/-! ### Small-timestep consistency as $\Delta t \to 0$ -/

section SmallTimestepConsistency

private lemma continuousAt_toEuclideanLin_apply {X d k : Type*} [TopologicalSpace X]
    [Fintype k] [DecidableEq k] {f : X → Matrix d k ℝ} {g : X → EuclideanSpace ℝ k} {x : X}
    (hf : ContinuousAt f x) (hg : ContinuousAt g x) :
    ContinuousAt (fun a ↦ (f a).toEuclideanLin (g a)) x := by
  have hpi : ContinuousAt (fun a ↦ fun i : d ↦ ∑ m : k, f a i m * g a m) x :=
    continuousAt_pi.mpr fun i ↦ continuousAt_sum_real Finset.univ fun m _ ↦
      (ContinuousAt.comp (continuous_apply_apply i m).continuousAt hf).mul
        (ContinuousAt.comp (PiLp.continuous_apply 2 (fun _ : k ↦ ℝ) m).continuousAt hg)
  exact ContinuousAt.comp (PiLp.continuous_toLp 2 (fun _ : d ↦ ℝ)).continuousAt hpi

private lemma continuousAt_matrix_inv_of_isUnit {k : Type*} [Fintype k] [DecidableEq k]
    {A : Matrix k k ℝ} (hA : IsUnit A) :
    ContinuousAt Inv.inv A := by
  have hdet : A.det ≠ 0 := ((isUnit_iff_isUnit_det A).mp hA).ne_zero
  refine continuousAt_matrix_inv A ?_
  rw [Ring.inverse_eq_inv']
  exact continuousAt_inv₀ hdet

/-- Whenever `G` is continuous, `Optimization.ekiDriftField G Γ y` is continuous in the ensemble
`u`. -/
theorem continuous_ekiDriftField {ι d k : Type*} [Fintype ι] [Fintype k] [DecidableEq k]
    {G : EuclideanSpace ℝ d → EuclideanSpace ℝ k} (hG : Continuous G)
    (Γ : Matrix k k ℝ) (y : EuclideanSpace ℝ k) (n : ι) :
    Continuous (fun u : ι → EuclideanSpace ℝ d ↦ ekiDriftField G Γ y u n) := by
  refine continuous_iff_continuousAt.mpr fun u ↦ ?_
  have hvec : ContinuousAt (fun v : ι → EuclideanSpace ℝ d ↦ y - G (v n)) u := by
    have heq : (fun v : ι → EuclideanSpace ℝ d ↦ y - G (v n)) =
        fun v ↦ WithLp.toLp 2 (fun m : k ↦ y m - G (v n) m) := by
      ext v m
      simp
    rw [heq]
    refine ContinuousAt.comp (PiLp.continuous_toLp 2 (fun _ : k ↦ ℝ)).continuousAt
      (continuousAt_pi.mpr fun m ↦ continuousAt_const.sub ?_)
    exact ((PiLp.continuous_apply 2 (fun _ : k ↦ ℝ) m).comp
      (hG.comp (continuous_eval_particle n))).continuousAt
  exact continuousAt_toEuclideanLin_apply (continuous_empCrossCov hG).continuousAt
    (continuousAt_toEuclideanLin_apply continuousAt_const hvec)

/-- Joint continuity of `(Δt, v) ↦ ekiStepField G Γ y Δt v n` at `(0, u)` for invertible `Γ` and
pointwise continuous `G` at `u`. -/
theorem continuousAt_ekiStepField_zero_of_isUnit {ι d k : Type*} [Fintype ι]
    [Fintype k] [DecidableEq k]
    {G : EuclideanSpace ℝ d → EuclideanSpace ℝ k} {Γ : Matrix k k ℝ}
    (hΓ : IsUnit Γ) (y : EuclideanSpace ℝ k) {u : ι → EuclideanSpace ℝ d}
    (hG : ∀ m, ContinuousAt G (u m)) (n : ι) :
    ContinuousAt (fun p : ℝ × (ι → EuclideanSpace ℝ d) ↦ ekiStepField G Γ y p.1 p.2 n)
      (0, u) := by
  let P := ℝ × (ι → EuclideanSpace ℝ d)
  have hsnd : ContinuousAt (Prod.snd : P → ι → EuclideanSpace ℝ d) (0, u) :=
    continuous_snd.continuousAt
  have hcov : ContinuousAt (fun p : P ↦ empObsCov G p.2) (0, u) :=
    ContinuousAt.comp (x := (0, u)) (continuousAt_empObsCov hG) hsnd
  have hreg : ContinuousAt (fun p : P ↦ Γ + p.1 • empObsCov G p.2) (0, u) :=
    continuousAt_const.add ((continuous_fst : Continuous (Prod.fst : P → ℝ)).continuousAt.smul hcov)
  have hreg0 : Γ + (0 : ℝ) • empObsCov G u = Γ := by simp
  have hinv : ContinuousAt (fun p : P ↦ (Γ + p.1 • empObsCov G p.2)⁻¹) (0, u) := by
    refine ContinuousAt.comp (x := (0, u)) ?_ hreg
    simpa [hreg0] using continuousAt_matrix_inv_of_isUnit hΓ
  have hvec : ContinuousAt (fun p : P ↦ y - G (p.2 n)) (0, u) := by
    have heq : (fun p : P ↦ y - G (p.2 n)) =
        fun p : P ↦ WithLp.toLp 2 (fun m : k ↦ y m - G (p.2 n) m) := by
      ext p m
      simp
    rw [heq]
    refine ContinuousAt.comp (PiLp.continuous_toLp 2 (fun _ : k ↦ ℝ)).continuousAt
      (continuousAt_pi.mpr fun m ↦ continuousAt_const.sub ?_)
    have hev : ContinuousAt (fun p : P ↦ p.2 n) (0, u) :=
      ((continuous_eval_particle n).comp
        (continuous_snd : Continuous (Prod.snd : P → _))).continuousAt
    exact ContinuousAt.comp (PiLp.continuous_apply 2 (fun _ : k ↦ ℝ) m).continuousAt
      (ContinuousAt.comp (x := (0, u)) (hG n) hev)
  have hcross : ContinuousAt (fun p : P ↦ empCrossCov G p.2) (0, u) :=
    ContinuousAt.comp (x := (0, u)) (continuousAt_empCrossCov hG) hsnd
  exact continuousAt_toEuclideanLin_apply hcross
    (continuousAt_toEuclideanLin_apply hinv hvec)

/-- Joint continuity of `(Δt, v) ↦ ekiStepField G Γ y Δt v n` at `(0, u)` for positive-definite `Γ`
and pointwise continuous `G` at `u`. -/
theorem continuousAt_ekiStepField_zero {ι d k : Type*} [Fintype ι]
    [Fintype k] [DecidableEq k]
    {G : EuclideanSpace ℝ d → EuclideanSpace ℝ k} {Γ : Matrix k k ℝ}
    (hΓ : Γ.PosDef) (y : EuclideanSpace ℝ k) {u : ι → EuclideanSpace ℝ d}
    (hG : ∀ m, ContinuousAt G (u m)) (n : ι) :
    ContinuousAt (fun p : ℝ × (ι → EuclideanSpace ℝ d) ↦ ekiStepField G Γ y p.1 p.2 n)
      (0, u) :=
  continuousAt_ekiStepField_zero_of_isUnit hΓ.isUnit y hG n

/-- For any invertible `Γ`, the regularized discrete EKI step field converges to the continuous
drift field `ekiDriftField` as `Δt → 0`. -/
theorem tendsto_ekiStepField_zero_of_isUnit {ι d k : Type*} [Fintype ι]
    [Fintype k] [DecidableEq k]
    (G : EuclideanSpace ℝ d → EuclideanSpace ℝ k) {Γ : Matrix k k ℝ}
    (hΓ : IsUnit Γ) (y : EuclideanSpace ℝ k) (u : ι → EuclideanSpace ℝ d) (n : ι) :
    Tendsto (fun Δt : ℝ ↦ ekiStepField G Γ y Δt u n) (𝓝 0) (𝓝 (ekiDriftField G Γ y u n)) := by
  have hreg : ContinuousAt (fun Δt : ℝ ↦ Γ + Δt • empObsCov G u) 0 :=
    continuousAt_const.add (continuousAt_id.smul continuousAt_const)
  have hinv : ContinuousAt (fun Δt : ℝ ↦ (Γ + Δt • empObsCov G u)⁻¹) 0 := by
    refine ContinuousAt.comp ?_ hreg
    simpa using continuousAt_matrix_inv_of_isUnit hΓ
  have hfull : ContinuousAt (fun Δt : ℝ ↦ ekiStepField G Γ y Δt u n) 0 :=
    continuousAt_toEuclideanLin_apply continuousAt_const
      (continuousAt_toEuclideanLin_apply hinv continuousAt_const)
  simpa only [ekiStepField_zero] using hfull.tendsto

/-- For positive-definite `Γ`, the regularized discrete EKI step field converges to the continuous
drift field `ekiDriftField` as `Δt → 0`. -/
theorem tendsto_ekiStepField_zero {ι d k : Type*} [Fintype ι]
    [Fintype k] [DecidableEq k]
    (G : EuclideanSpace ℝ d → EuclideanSpace ℝ k) {Γ : Matrix k k ℝ}
    (hΓ : Γ.PosDef) (y : EuclideanSpace ℝ k) (u : ι → EuclideanSpace ℝ d) (n : ι) :
    Tendsto (fun Δt : ℝ ↦ ekiStepField G Γ y Δt u n) (𝓝 0) (𝓝 (ekiDriftField G Γ y u n)) :=
  tendsto_ekiStepField_zero_of_isUnit G hΓ.isUnit y u n

/-- For invertible `Γ`, the finite-difference quotient `(ekiStep G Γ y Δt u n - u n) / Δt`
converges to `ekiDriftField G Γ y u n` as `Δt → 0` through nonzero step sizes. -/
theorem tendsto_ekiStep_div_sub_of_isUnit {ι d k : Type*} [Fintype ι]
    [Fintype k] [DecidableEq k]
    (G : EuclideanSpace ℝ d → EuclideanSpace ℝ k) {Γ : Matrix k k ℝ}
    (hΓ : IsUnit Γ) (y : EuclideanSpace ℝ k) (u : ι → EuclideanSpace ℝ d) (n : ι) :
    Tendsto (fun Δt : ℝ ↦ Δt⁻¹ • (ekiStep G Γ y Δt u n - u n))
      (𝓝[≠] 0) (𝓝 (ekiDriftField G Γ y u n)) := by
  refine ((tendsto_ekiStepField_zero_of_isUnit G hΓ y u n).mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with Δt hΔt
  have hne : Δt ≠ 0 := Set.mem_compl_singleton_iff.mp hΔt
  rw [ekiStep_apply, add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hne, one_smul]

/-- For positive-definite `Γ`, the finite-difference quotient `(ekiStep G Γ y Δt u n - u n) / Δt`
converges to `ekiDriftField G Γ y u n` as `Δt → 0` through nonzero step sizes. -/
theorem tendsto_ekiStep_div_sub {ι d k : Type*} [Fintype ι]
    [Fintype k] [DecidableEq k]
    (G : EuclideanSpace ℝ d → EuclideanSpace ℝ k) {Γ : Matrix k k ℝ}
    (hΓ : Γ.PosDef) (y : EuclideanSpace ℝ k) (u : ι → EuclideanSpace ℝ d) (n : ι) :
    Tendsto (fun Δt : ℝ ↦ Δt⁻¹ • (ekiStep G Γ y Δt u n - u n))
      (𝓝[≠] 0) (𝓝 (ekiDriftField G Γ y u n)) :=
  tendsto_ekiStep_div_sub_of_isUnit G hΓ.isUnit y u n

end SmallTimestepConsistency

/-! ### Particle nudge and Nesterov-accelerated EKI -/

section NesterovEKI

/-- Particle-level momentum extrapolation ("nudge")
$v^{(n)} = u_{\mathrm{curr}}^{(n)} +
\lambda (u_{\mathrm{curr}}^{(n)} - u_{\mathrm{prev}}^{(n)})$. -/
def particleNudge {ι E : Type*} [AddCommGroup E] [Module ℝ E]
    (lam : ℝ) (uCurr uPrev : ι → E) : ι → E :=
  fun n ↦ uCurr n + lam • (uCurr n - uPrev n)

/-- Defining formula for `Optimization.particleNudge`. -/
theorem particleNudge_def {ι E : Type*} [AddCommGroup E] [Module ℝ E]
    (lam : ℝ) (uCurr uPrev : ι → E) :
    particleNudge lam uCurr uPrev = fun n ↦ uCurr n + lam • (uCurr n - uPrev n) :=
  rfl

@[simp, grind =]
theorem particleNudge_apply {ι E : Type*} [AddCommGroup E] [Module ℝ E]
    (lam : ℝ) (uCurr uPrev : ι → E) (n : ι) :
    particleNudge lam uCurr uPrev n = uCurr n + lam • (uCurr n - uPrev n) :=
  rfl

@[simp]
theorem particleNudge_zero_left {ι E : Type*} [AddCommGroup E] [Module ℝ E]
    (uCurr uPrev : ι → E) :
    particleNudge 0 uCurr uPrev = uCurr := by
  ext n
  simp

@[simp]
theorem particleNudge_self {ι E : Type*} [AddCommGroup E] [Module ℝ E]
    (lam : ℝ) (u : ι → E) :
    particleNudge lam u u = u := by
  ext n
  simp

/-- Taking the empirical ensemble mean commutes with `Optimization.particleNudge`. -/
theorem ensembleMean_particleNudge {ι d : Type*} [Fintype ι]
    (lam : ℝ) (uCurr uPrev : ι → EuclideanSpace ℝ d) :
    ensembleMean (particleNudge lam uCurr uPrev) =
      ensembleMean uCurr + lam • (ensembleMean uCurr - ensembleMean uPrev) := by
  change ensembleMean (uCurr + lam • (uCurr - uPrev)) = _
  rw [ensembleMean_add, ensembleMean_smul, ensembleMean_sub]

/-- Nesterov-accelerated EKI ensemble trajectory `u_j` under momentum schedule `lam : ℕ → ℝ`,
initialized by `u_0 = u₀`, `u_1 = ekiStep G Γ y Δt u₀`, and advancing for `j ≥ 1` by applying
`ekiStep G Γ y Δt` to the nudged ensemble `particleNudge (lam j) u_j u_{j - 1}`. -/
def nesterovEkiSeq {ι d k : Type*} [Fintype ι] [Fintype k] [DecidableEq k]
    (G : EuclideanSpace ℝ d → EuclideanSpace ℝ k) (Γ : Matrix k k ℝ)
    (y : EuclideanSpace ℝ k) (Δt : ℝ) (lam : ℕ → ℝ)
    (u₀ : ι → EuclideanSpace ℝ d) (j : ℕ) : ι → EuclideanSpace ℝ d :=
  (Nat.rec (motive := fun _ ↦ (ι → EuclideanSpace ℝ d) × (ι → EuclideanSpace ℝ d))
    (u₀, u₀)
    (fun m st ↦ (ekiStep G Γ y Δt (particleNudge (lam m) st.1 st.2), st.1)) j).1

/-- Nudged intermediate ensemble `v_j = particleNudge (lam j) u_j u_{j - 1}` of
Nesterov-accelerated EKI. -/
def nesterovEkiNudged {ι d k : Type*} [Fintype ι] [Fintype k] [DecidableEq k]
    (G : EuclideanSpace ℝ d → EuclideanSpace ℝ k) (Γ : Matrix k k ℝ)
    (y : EuclideanSpace ℝ k) (Δt : ℝ) (lam : ℕ → ℝ)
    (u₀ : ι → EuclideanSpace ℝ d) (j : ℕ) : ι → EuclideanSpace ℝ d :=
  particleNudge (lam j)
    (nesterovEkiSeq G Γ y Δt lam u₀ j)
    (nesterovEkiSeq G Γ y Δt lam u₀ (j - 1))

/-- Defining formula for `Optimization.nesterovEkiNudged`. -/
theorem nesterovEkiNudged_def {ι d k : Type*} [Fintype ι] [Fintype k] [DecidableEq k]
    (G : EuclideanSpace ℝ d → EuclideanSpace ℝ k) (Γ : Matrix k k ℝ)
    (y : EuclideanSpace ℝ k) (Δt : ℝ) (lam : ℕ → ℝ)
    (u₀ : ι → EuclideanSpace ℝ d) (j : ℕ) :
    nesterovEkiNudged G Γ y Δt lam u₀ j =
      particleNudge (lam j)
        (nesterovEkiSeq G Γ y Δt lam u₀ j)
        (nesterovEkiSeq G Γ y Δt lam u₀ (j - 1)) :=
  rfl

@[simp, grind =]
theorem nesterovEkiNudged_apply {ι d k : Type*} [Fintype ι] [Fintype k] [DecidableEq k]
    (G : EuclideanSpace ℝ d → EuclideanSpace ℝ k) (Γ : Matrix k k ℝ)
    (y : EuclideanSpace ℝ k) (Δt : ℝ) (lam : ℕ → ℝ)
    (u₀ : ι → EuclideanSpace ℝ d) (j : ℕ) (n : ι) :
    nesterovEkiNudged G Γ y Δt lam u₀ j n =
      nesterovEkiSeq G Γ y Δt lam u₀ j n +
        lam j • (nesterovEkiSeq G Γ y Δt lam u₀ j n -
          nesterovEkiSeq G Γ y Δt lam u₀ (j - 1) n) :=
  rfl

@[simp]
theorem nesterovEkiSeq_zero {ι d k : Type*} [Fintype ι] [Fintype k] [DecidableEq k]
    (G : EuclideanSpace ℝ d → EuclideanSpace ℝ k) (Γ : Matrix k k ℝ)
    (y : EuclideanSpace ℝ k) (Δt : ℝ) (lam : ℕ → ℝ)
    (u₀ : ι → EuclideanSpace ℝ d) :
    nesterovEkiSeq G Γ y Δt lam u₀ 0 = u₀ :=
  rfl

@[simp]
theorem nesterovEkiNudged_zero {ι d k : Type*} [Fintype ι] [Fintype k] [DecidableEq k]
    (G : EuclideanSpace ℝ d → EuclideanSpace ℝ k) (Γ : Matrix k k ℝ)
    (y : EuclideanSpace ℝ k) (Δt : ℝ) (lam : ℕ → ℝ)
    (u₀ : ι → EuclideanSpace ℝ d) :
    nesterovEkiNudged G Γ y Δt lam u₀ 0 = u₀ := by
  simp [nesterovEkiNudged]

/-- Black-box coupling identity: every step `u_{j + 1}` of Nesterov-accelerated EKI is the
standard `Optimization.ekiStep` applied to the nudged ensemble `v_j`. -/
theorem nesterovEkiSeq_succ_eq_ekiStep_nudged {ι d k : Type*} [Fintype ι] [Fintype k]
    [DecidableEq k] (G : EuclideanSpace ℝ d → EuclideanSpace ℝ k) (Γ : Matrix k k ℝ)
    (y : EuclideanSpace ℝ k) (Δt : ℝ) (lam : ℕ → ℝ)
    (u₀ : ι → EuclideanSpace ℝ d) (j : ℕ) :
    nesterovEkiSeq G Γ y Δt lam u₀ (j + 1) =
      ekiStep G Γ y Δt (nesterovEkiNudged G Γ y Δt lam u₀ j) := by
  cases j <;> rfl

/-- Coupled recursion formula for `Optimization.nesterovEkiSeq`. -/
theorem nesterovEkiSeq_succ {ι d k : Type*} [Fintype ι] [Fintype k] [DecidableEq k]
    (G : EuclideanSpace ℝ d → EuclideanSpace ℝ k) (Γ : Matrix k k ℝ)
    (y : EuclideanSpace ℝ k) (Δt : ℝ) (lam : ℕ → ℝ)
    (u₀ : ι → EuclideanSpace ℝ d) (j : ℕ) :
    nesterovEkiSeq G Γ y Δt lam u₀ (j + 1) =
      ekiStep G Γ y Δt
        (particleNudge (lam j)
          (nesterovEkiSeq G Γ y Δt lam u₀ j)
          (nesterovEkiSeq G Γ y Δt lam u₀ (j - 1))) :=
  nesterovEkiSeq_succ_eq_ekiStep_nudged G Γ y Δt lam u₀ j

/-- Explicit initialization `u_1 = ekiStep G Γ y Δt u₀` of Nesterov-accelerated EKI. -/
@[simp]
theorem nesterovEkiSeq_one {ι d k : Type*} [Fintype ι] [Fintype k] [DecidableEq k]
    (G : EuclideanSpace ℝ d → EuclideanSpace ℝ k) (Γ : Matrix k k ℝ)
    (y : EuclideanSpace ℝ k) (Δt : ℝ) (lam : ℕ → ℝ)
    (u₀ : ι → EuclideanSpace ℝ d) :
    nesterovEkiSeq G Γ y Δt lam u₀ 1 = ekiStep G Γ y Δt u₀ := by
  rw [nesterovEkiSeq_succ_eq_ekiStep_nudged, nesterovEkiNudged_zero]

/-- Subtraction-free form of `Optimization.nesterovEkiNudged` at index `j + 1`. -/
theorem nesterovEkiNudged_succ {ι d k : Type*} [Fintype ι] [Fintype k] [DecidableEq k]
    (G : EuclideanSpace ℝ d → EuclideanSpace ℝ k) (Γ : Matrix k k ℝ)
    (y : EuclideanSpace ℝ k) (Δt : ℝ) (lam : ℕ → ℝ)
    (u₀ : ι → EuclideanSpace ℝ d) (j : ℕ) :
    nesterovEkiNudged G Γ y Δt lam u₀ (j + 1) =
      particleNudge (lam (j + 1))
        (nesterovEkiSeq G Γ y Δt lam u₀ (j + 1))
        (nesterovEkiSeq G Γ y Δt lam u₀ j) :=
  rfl

/-- Subtraction-free two-step recursion for `Optimization.nesterovEkiSeq` at `j + 2`. -/
theorem nesterovEkiSeq_add_two {ι d k : Type*} [Fintype ι] [Fintype k] [DecidableEq k]
    (G : EuclideanSpace ℝ d → EuclideanSpace ℝ k) (Γ : Matrix k k ℝ)
    (y : EuclideanSpace ℝ k) (Δt : ℝ) (lam : ℕ → ℝ)
    (u₀ : ι → EuclideanSpace ℝ d) (j : ℕ) :
    nesterovEkiSeq G Γ y Δt lam u₀ (j + 2) =
      ekiStep G Γ y Δt
        (particleNudge (lam (j + 1))
          (nesterovEkiSeq G Γ y Δt lam u₀ (j + 1))
          (nesterovEkiSeq G Γ y Δt lam u₀ j)) :=
  nesterovEkiSeq_succ G Γ y Δt lam u₀ (j + 1)

/-- Particlewise discrete difference equation
$u_{j+1}^{(n)} - u_j^{(n)} = \lambda_j (u_j^{(n)} - u_{j-1}^{(n)}) +
\Delta t \, \mathrm{ekiStepField}(v_j, n)$ underlying the continuous-time limit analysis. -/
theorem nesterovEkiSeq_succ_sub {ι d k : Type*} [Fintype ι] [Fintype k] [DecidableEq k]
    (G : EuclideanSpace ℝ d → EuclideanSpace ℝ k) (Γ : Matrix k k ℝ)
    (y : EuclideanSpace ℝ k) (Δt : ℝ) (lam : ℕ → ℝ)
    (u₀ : ι → EuclideanSpace ℝ d) (j : ℕ) (n : ι) :
    nesterovEkiSeq G Γ y Δt lam u₀ (j + 1) n - nesterovEkiSeq G Γ y Δt lam u₀ j n =
      lam j • (nesterovEkiSeq G Γ y Δt lam u₀ j n -
        nesterovEkiSeq G Γ y Δt lam u₀ (j - 1) n) +
          Δt • ekiStepField G Γ y Δt (nesterovEkiNudged G Γ y Δt lam u₀ j) n := by
  rw [nesterovEkiSeq_succ_eq_ekiStep_nudged, ekiStep_apply, nesterovEkiNudged_apply]
  abel

/-- When the momentum schedule vanishes identically (`∀ j, lam j = 0`), Nesterov-accelerated EKI
coincides with the classical EKI trajectory at every iteration `j`. -/
theorem nesterovEkiSeq_zero_momentum {ι d k : Type*} [Fintype ι] [Fintype k] [DecidableEq k]
    (G : EuclideanSpace ℝ d → EuclideanSpace ℝ k) (Γ : Matrix k k ℝ)
    (y : EuclideanSpace ℝ k) (Δt : ℝ) {lam : ℕ → ℝ} (hlam : ∀ j, lam j = 0)
    (u₀ : ι → EuclideanSpace ℝ d) (j : ℕ) :
    nesterovEkiSeq G Γ y Δt lam u₀ j = ekiTrajectory G Γ y Δt u₀ j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [nesterovEkiSeq_succ, hlam j, particleNudge_zero_left, ih, ekiTrajectory_succ]

@[simp]
theorem nesterovEkiSeq_zero_schedule {ι d k : Type*} [Fintype ι] [Fintype k] [DecidableEq k]
    (G : EuclideanSpace ℝ d → EuclideanSpace ℝ k) (Γ : Matrix k k ℝ)
    (y : EuclideanSpace ℝ k) (Δt : ℝ) (u₀ : ι → EuclideanSpace ℝ d) (j : ℕ) :
    nesterovEkiSeq G Γ y Δt 0 u₀ j = ekiTrajectory G Γ y Δt u₀ j :=
  nesterovEkiSeq_zero_momentum G Γ y Δt (fun _ ↦ rfl) u₀ j

private lemma inv_fin_one_apply_of_ne_zero {A : Matrix (Fin 1) (Fin 1) ℝ} (hA : A 0 0 ≠ 0) :
    A⁻¹ 0 0 = (A 0 0)⁻¹ := by
  let B : Matrix (Fin 1) (Fin 1) ℝ := fun _ _ ↦ (A 0 0)⁻¹
  have hAB : A * B = 1 := by
    ext i j
    fin_cases i
    fin_cases j
    rw [Matrix.mul_apply, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
    exact mul_inv_cancel₀ hA
  rw [Matrix.inv_eq_right_inv hAB]

/-- Two-particle linear Gaussian witness (`G = id`, `Γ = 1`, `Δt = 1`, distinct particles in
`EuclideanSpace ℝ (Fin 1)`) demonstrating that the literal subscript-`1` relation printed in
lines 283–284 of Algorithm 1 does not hold for the explicit initialization step
`u₁ = ekiStep id 1 y 1 u₀`, and hence no solution of that literal implicit relation can equal
`ekiStep id 1 y 1 u₀`. -/
theorem alg1_init_subscript_discrepancy :
    ∃ (u₀ : Fin 2 → EuclideanSpace ℝ (Fin 1)) (y : EuclideanSpace ℝ (Fin 1)),
      (1 : Matrix (Fin 1) (Fin 1) ℝ).PosDef ∧
      u₀ 0 ≠ u₀ 1 ∧
      (let u₁ := ekiStep (id : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)) 1 y 1 u₀
       (fun n ↦ u₀ n + (1 : ℝ) • ekiStepField id 1 y 1 u₁ n) ≠ u₁) ∧
      ∀ u₁ : Fin 2 → EuclideanSpace ℝ (Fin 1),
        (∀ n, u₁ n = u₀ n + (1 : ℝ) • ekiStepField id 1 y 1 u₁ n) →
        u₁ ≠ ekiStep id 1 y 1 u₀ := by
  let u₀ : Fin 2 → EuclideanSpace ℝ (Fin 1) :=
    fun n ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ if n = 0 then (-1 : ℝ) else 1)
  let u₁ : Fin 2 → EuclideanSpace ℝ (Fin 1) :=
    ekiStep (id : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)) 1 0 1 u₀
  have hdiscr : (fun n ↦ u₀ n + (1 : ℝ) • ekiStepField id 1 0 1 u₁ n) ≠ u₁ := by
    have hcov0 : empObsCov (id : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)) u₀ 0 0 =
        1 := by
      rw [empObsCov_apply, Fin.sum_univ_two]
      simp [Fin.sum_univ_two, u₀]
      norm_num
    have hcross0 : empCrossCov (id : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)) u₀ 0 0 =
        1 := hcov0
    have hreg0 : ((1 : Matrix (Fin 1) (Fin 1) ℝ) + (1 : ℝ) • empObsCov id u₀) 0 0 = 2 := by
      rw [Matrix.add_apply, Matrix.one_apply_eq, Matrix.smul_apply, smul_eq_mul, hcov0]
      norm_num
    have hinv0 : ((1 : Matrix (Fin 1) (Fin 1) ℝ) + (1 : ℝ) • empObsCov id u₀)⁻¹ 0 0 = 2⁻¹ := by
      rw [inv_fin_one_apply_of_ne_zero (by linarith), hreg0]
    have hu₁0 : u₁ 0 0 = -(1 / 2 : ℝ) := by
      change (u₀ 0 + (1 : ℝ) • ekiStepField id 1 0 1 u₀ 0) 0 = _
      rw [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, one_mul, ekiStepField_apply]
      simp only [Matrix.mulVec, dotProduct, Finset.univ_unique, Fin.default_eq_zero,
        Finset.sum_singleton, Matrix.mul_apply, hcross0, hinv0]
      simp [u₀]
      norm_num
    have hu₁1 : u₁ 1 0 = (1 / 2 : ℝ) := by
      change (u₀ 1 + (1 : ℝ) • ekiStepField id 1 0 1 u₀ 1) 0 = _
      rw [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, one_mul, ekiStepField_apply]
      simp only [Matrix.mulVec, dotProduct, Finset.univ_unique, Fin.default_eq_zero,
        Finset.sum_singleton, Matrix.mul_apply, hcross0, hinv0]
      simp [u₀]
      norm_num
    have hcov1 : empObsCov (id : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)) u₁ 0 0 =
        1 / 4 := by
      rw [empObsCov_apply, Fin.sum_univ_two]
      simp [Fin.sum_univ_two, hu₁0, hu₁1]
      norm_num
    have hcross1 : empCrossCov (id : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)) u₁ 0 0 =
        1 / 4 := hcov1
    have hreg1 : ((1 : Matrix (Fin 1) (Fin 1) ℝ) + (1 : ℝ) • empObsCov id u₁) 0 0 = 5 / 4 := by
      rw [Matrix.add_apply, Matrix.one_apply_eq, Matrix.smul_apply, smul_eq_mul, hcov1]
      norm_num
    have hinv1 : ((1 : Matrix (Fin 1) (Fin 1) ℝ) + (1 : ℝ) • empObsCov id u₁)⁻¹ 0 0 = 4 / 5 := by
      rw [inv_fin_one_apply_of_ne_zero (by linarith), hreg1]
      norm_num
    intro heq
    have h0 : (u₀ 0 + (1 : ℝ) • ekiStepField id 1 0 1 u₁ 0) 0 = u₁ 0 0 :=
      congr_fun (congr_arg WithLp.ofLp (congr_fun heq 0)) 0
    rw [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, one_mul, ekiStepField_apply] at h0
    simp only [Matrix.mulVec, dotProduct, Finset.univ_unique, Fin.default_eq_zero,
      Finset.sum_singleton, Matrix.mul_apply, hcross1, hinv1, id_eq] at h0
    have hu₀0 : u₀ 0 0 = -1 := by simp [u₀]
    have hzero : (0 : EuclideanSpace ℝ (Fin 1)).ofLp 0 = 0 := rfl
    rw [hu₀0, hu₁0, hzero] at h0
    norm_num at h0
  refine ⟨u₀, 0, Matrix.PosDef.one, ?_, hdiscr, ?_⟩
  · intro h
    have h0 : u₀ 0 0 = u₀ 1 0 := congr_fun (congr_arg WithLp.ofLp h) 0
    norm_num [u₀] at h0
  · rintro w hw rfl
    exact hdiscr (funext hw).symm

end NesterovEKI

/-! ### Affine and linear invariant-subspace theorems and dimension bounds -/

section InvariantSubspace

/-- On a nonempty ensemble index type, `Optimization.ensembleMean u` lies in the affine span of
the ensemble `u`. -/
theorem ensembleMean_mem_affineSpan {ι d : Type*} [Fintype ι] [Nonempty ι]
    (u : ι → EuclideanSpace ℝ d) :
    ensembleMean u ∈ affineSpan ℝ (Set.range u) := by
  obtain ⟨n₀⟩ := ‹Nonempty ι›
  have hcard : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hn₀ : u n₀ ∈ affineSpan ℝ (Set.range u) := mem_affineSpan ℝ (Set.mem_range_self n₀)
  have hdiff : ensembleMean u -ᵥ u n₀ =
      (Fintype.card ι : ℝ)⁻¹ • ∑ n, (u n -ᵥ u n₀) := by
    simp only [vsub_eq_sub, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      ← Nat.cast_smul_eq_nsmul ℝ, smul_sub, ← ensembleMean_def, smul_smul,
      inv_mul_cancel₀ hcard, one_smul]
  have hdir : ensembleMean u -ᵥ u n₀ ∈ (affineSpan ℝ (Set.range u)).direction := by
    rw [hdiff]
    exact Submodule.smul_mem _ _ (Submodule.sum_mem _ fun n _ ↦
      AffineSubspace.vsub_mem_direction (mem_affineSpan ℝ (Set.mem_range_self n)) hn₀)
  simpa only [vsub_vadd] using AffineSubspace.vadd_mem_of_mem_direction hdir hn₀

/-- If every particle of a nonempty ensemble `u` belongs to an affine subspace `S`, then
`Optimization.ensembleMean u ∈ S`. -/
theorem ensembleMean_mem_of_mem_affineSubspace {ι d : Type*} [Fintype ι] [Nonempty ι]
    {S : AffineSubspace ℝ (EuclideanSpace ℝ d)} {u : ι → EuclideanSpace ℝ d}
    (hu : ∀ n, u n ∈ S) :
    ensembleMean u ∈ S := by
  have hle : affineSpan ℝ (Set.range u) ≤ S :=
    affineSpan_le.mpr (Set.range_subset_iff.mpr hu)
  exact hle (ensembleMean_mem_affineSpan u)

/-- `Optimization.ensembleMean u` lies in the linear span of the ensemble `u`. -/
theorem ensembleMean_mem_span {ι d : Type*} [Fintype ι] (u : ι → EuclideanSpace ℝ d) :
    ensembleMean u ∈ Submodule.span ℝ (Set.range u) :=
  Submodule.smul_mem _ _ (Submodule.sum_mem _ fun n _ ↦
    Submodule.subset_span (Set.mem_range_self n))

/-- If every particle of `u` belongs to a linear subspace `S`, then
`Optimization.ensembleMean u ∈ S`. -/
theorem ensembleMean_mem_of_mem_submodule {ι d : Type*} [Fintype ι]
    {S : Submodule ℝ (EuclideanSpace ℝ d)} {u : ι → EuclideanSpace ℝ d}
    (hu : ∀ n, u n ∈ S) :
    ensembleMean u ∈ S :=
  S.smul_mem _ (S.sum_mem fun n _ ↦ hu n)

/-- On a nonempty ensemble, every vector in the range of `(empCrossCov G u).toEuclideanLin` lies
in the direction submodule of `affineSpan ℝ (Set.range u)`. -/
theorem toEuclideanLin_empCrossCov_mem_direction_affineSpan {ι d k : Type*} [Fintype ι]
    [Nonempty ι] [Fintype k] [DecidableEq k]
    (G : EuclideanSpace ℝ d → EuclideanSpace ℝ k) (u : ι → EuclideanSpace ℝ d)
    (w : EuclideanSpace ℝ k) :
    (empCrossCov G u).toEuclideanLin w ∈ (affineSpan ℝ (Set.range u)).direction := by
  rw [toEuclideanLin_empCrossCov]
  have hmean : ensembleMean u ∈ affineSpan ℝ (Set.range u) := ensembleMean_mem_affineSpan u
  refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun n _ ↦ Submodule.smul_mem _ _ ?_)
  exact AffineSubspace.vsub_mem_direction (mem_affineSpan ℝ (Set.mem_range_self n)) hmean

/-- Every vector in the range of `(empCrossCov G u).toEuclideanLin` lies in the linear span of
`u`. -/
theorem toEuclideanLin_empCrossCov_mem_span {ι d k : Type*} [Fintype ι]
    [Fintype k] [DecidableEq k]
    (G : EuclideanSpace ℝ d → EuclideanSpace ℝ k) (u : ι → EuclideanSpace ℝ d)
    (w : EuclideanSpace ℝ k) :
    (empCrossCov G u).toEuclideanLin w ∈ Submodule.span ℝ (Set.range u) := by
  rw [toEuclideanLin_empCrossCov]
  refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun n _ ↦ Submodule.smul_mem _ _ ?_)
  exact Submodule.sub_mem _ (Submodule.subset_span (Set.mem_range_self n)) (ensembleMean_mem_span u)

/-- On a nonempty ensemble, `Optimization.ekiDriftField G Γ y u n` lies in the direction of
`affineSpan ℝ (Set.range u)`. -/
theorem ekiDriftField_mem_direction_affineSpan {ι d k : Type*} [Fintype ι] [Nonempty ι]
    [Fintype k] [DecidableEq k]
    (G : EuclideanSpace ℝ d → EuclideanSpace ℝ k) (Γ : Matrix k k ℝ)
    (y : EuclideanSpace ℝ k) (u : ι → EuclideanSpace ℝ d) (n : ι) :
    ekiDriftField G Γ y u n ∈ (affineSpan ℝ (Set.range u)).direction :=
  toEuclideanLin_empCrossCov_mem_direction_affineSpan G u _

/-- `Optimization.ekiDriftField G Γ y u n` lies in `Submodule.span ℝ (Set.range u)`. -/
theorem ekiDriftField_mem_span {ι d k : Type*} [Fintype ι] [Fintype k] [DecidableEq k]
    (G : EuclideanSpace ℝ d → EuclideanSpace ℝ k) (Γ : Matrix k k ℝ)
    (y : EuclideanSpace ℝ k) (u : ι → EuclideanSpace ℝ d) (n : ι) :
    ekiDriftField G Γ y u n ∈ Submodule.span ℝ (Set.range u) :=
  toEuclideanLin_empCrossCov_mem_span G u _

/-- On a nonempty ensemble, `Optimization.ekiStepField G Γ y Δt u n` lies in the direction of
`affineSpan ℝ (Set.range u)`. -/
theorem ekiStepField_mem_direction_affineSpan {ι d k : Type*} [Fintype ι] [Nonempty ι]
    [Fintype k] [DecidableEq k]
    (G : EuclideanSpace ℝ d → EuclideanSpace ℝ k) (Γ : Matrix k k ℝ)
    (y : EuclideanSpace ℝ k) (Δt : ℝ) (u : ι → EuclideanSpace ℝ d) (n : ι) :
    ekiStepField G Γ y Δt u n ∈ (affineSpan ℝ (Set.range u)).direction :=
  toEuclideanLin_empCrossCov_mem_direction_affineSpan G u _

/-- `Optimization.ekiStepField G Γ y Δt u n` lies in `Submodule.span ℝ (Set.range u)`. -/
theorem ekiStepField_mem_span {ι d k : Type*} [Fintype ι] [Fintype k] [DecidableEq k]
    (G : EuclideanSpace ℝ d → EuclideanSpace ℝ k) (Γ : Matrix k k ℝ)
    (y : EuclideanSpace ℝ k) (Δt : ℝ) (u : ι → EuclideanSpace ℝ d) (n : ι) :
    ekiStepField G Γ y Δt u n ∈ Submodule.span ℝ (Set.range u) :=
  toEuclideanLin_empCrossCov_mem_span G u _

/-- On a nonempty ensemble, every particle of `Optimization.ekiStep G Γ y Δt u` lies in
`affineSpan ℝ (Set.range u)`. -/
theorem ekiStep_mem_affineSpan {ι d k : Type*} [Fintype ι] [Nonempty ι]
    [Fintype k] [DecidableEq k]
    (G : EuclideanSpace ℝ d → EuclideanSpace ℝ k) (Γ : Matrix k k ℝ)
    (y : EuclideanSpace ℝ k) (Δt : ℝ) (u : ι → EuclideanSpace ℝ d) (n : ι) :
    ekiStep G Γ y Δt u n ∈ affineSpan ℝ (Set.range u) := by
  rw [ekiStep_apply, add_comm]
  exact AffineSubspace.vadd_mem_of_mem_direction
    (Submodule.smul_mem _ Δt (ekiStepField_mem_direction_affineSpan G Γ y Δt u n))
    (mem_affineSpan ℝ (Set.mem_range_self n))

/-- If every particle of a nonempty ensemble `u` belongs to an affine subspace `S`, then every
particle of `Optimization.ekiStep G Γ y Δt u` also belongs to `S`. -/
theorem ekiStep_mem_of_mem_affineSubspace {ι d k : Type*} [Fintype ι] [Nonempty ι]
    [Fintype k] [DecidableEq k]
    {S : AffineSubspace ℝ (EuclideanSpace ℝ d)}
    (G : EuclideanSpace ℝ d → EuclideanSpace ℝ k) (Γ : Matrix k k ℝ)
    (y : EuclideanSpace ℝ k) (Δt : ℝ) {u : ι → EuclideanSpace ℝ d} (hu : ∀ m, u m ∈ S) (n : ι) :
    ekiStep G Γ y Δt u n ∈ S := by
  have hle : affineSpan ℝ (Set.range u) ≤ S :=
    affineSpan_le.mpr (Set.range_subset_iff.mpr hu)
  exact hle (ekiStep_mem_affineSpan G Γ y Δt u n)

/-- Every particle of `Optimization.ekiStep G Γ y Δt u` lies in
`Submodule.span ℝ (Set.range u)`. -/
theorem ekiStep_mem_span {ι d k : Type*} [Fintype ι] [Fintype k] [DecidableEq k]
    (G : EuclideanSpace ℝ d → EuclideanSpace ℝ k) (Γ : Matrix k k ℝ)
    (y : EuclideanSpace ℝ k) (Δt : ℝ) (u : ι → EuclideanSpace ℝ d) (n : ι) :
    ekiStep G Γ y Δt u n ∈ Submodule.span ℝ (Set.range u) :=
  Submodule.add_mem _ (Submodule.subset_span (Set.mem_range_self n))
    (Submodule.smul_mem _ Δt (ekiStepField_mem_span G Γ y Δt u n))

/-- If every particle of `u` belongs to a linear subspace `S`, then every particle of
`Optimization.ekiStep G Γ y Δt u` also belongs to `S`. -/
theorem ekiStep_mem_of_mem_submodule {ι d k : Type*} [Fintype ι] [Fintype k] [DecidableEq k]
    {S : Submodule ℝ (EuclideanSpace ℝ d)}
    (G : EuclideanSpace ℝ d → EuclideanSpace ℝ k) (Γ : Matrix k k ℝ)
    (y : EuclideanSpace ℝ k) (Δt : ℝ) {u : ι → EuclideanSpace ℝ d} (hu : ∀ m, u m ∈ S) (n : ι) :
    ekiStep G Γ y Δt u n ∈ S := by
  have hle : Submodule.span ℝ (Set.range u) ≤ S :=
    Submodule.span_le.mpr (Set.range_subset_iff.mpr hu)
  exact hle (ekiStep_mem_span G Γ y Δt u n)

/-- Affine subspace closure of `Optimization.particleNudge`: if `uCurr` and `uPrev` lie particlewise
in an affine subspace `S`, then `particleNudge lam uCurr uPrev` lies particlewise in `S`. -/
theorem particleNudge_mem_affineSpan {ι E : Type*} [AddCommGroup E] [Module ℝ E]
    {S : AffineSubspace ℝ E} (lam : ℝ) {uCurr uPrev : ι → E}
    (hCurr : ∀ n, uCurr n ∈ S) (hPrev : ∀ n, uPrev n ∈ S) (n : ι) :
    particleNudge lam uCurr uPrev n ∈ S := by
  rw [particleNudge_apply, add_comm]
  exact AffineSubspace.vadd_mem_of_mem_direction
    (Submodule.smul_mem _ lam (AffineSubspace.vsub_mem_direction (hCurr n) (hPrev n)))
    (hCurr n)

/-- Linear subspace closure of `Optimization.particleNudge`: if `uCurr` and `uPrev` lie particlewise
in a submodule `S`, then `particleNudge lam uCurr uPrev` lies particlewise in `S`. -/
theorem particleNudge_mem_span {ι E : Type*} [AddCommGroup E] [Module ℝ E]
    {S : Submodule ℝ E} (lam : ℝ) {uCurr uPrev : ι → E}
    (hCurr : ∀ n, uCurr n ∈ S) (hPrev : ∀ n, uPrev n ∈ S) (n : ι) :
    particleNudge lam uCurr uPrev n ∈ S :=
  S.add_mem (hCurr n) (S.smul_mem lam (S.sub_mem (hCurr n) (hPrev n)))

/-- All-time affine subspace invariance for classical EKI: on a nonempty ensemble, every particle
of `Optimization.ekiTrajectory G Γ y Δt u₀ j` remains in `affineSpan ℝ (Set.range u₀)`. -/
theorem ekiTrajectory_mem_affineSpan {ι d k : Type*} [Fintype ι] [Nonempty ι]
    [Fintype k] [DecidableEq k]
    (G : EuclideanSpace ℝ d → EuclideanSpace ℝ k) (Γ : Matrix k k ℝ)
    (y : EuclideanSpace ℝ k) (Δt : ℝ) (u₀ : ι → EuclideanSpace ℝ d) (j : ℕ) (n : ι) :
    ekiTrajectory G Γ y Δt u₀ j n ∈ affineSpan ℝ (Set.range u₀) := by
  induction j generalizing n with
  | zero => exact mem_affineSpan ℝ (Set.mem_range_self n)
  | succ j ih =>
    rw [ekiTrajectory_succ]
    exact ekiStep_mem_of_mem_affineSubspace G Γ y Δt ih n

/-- All-time linear subspace invariance for classical EKI: every particle of
`Optimization.ekiTrajectory G Γ y Δt u₀ j` remains in `Submodule.span ℝ (Set.range u₀)`. -/
theorem ekiTrajectory_mem_span {ι d k : Type*} [Fintype ι] [Fintype k] [DecidableEq k]
    (G : EuclideanSpace ℝ d → EuclideanSpace ℝ k) (Γ : Matrix k k ℝ)
    (y : EuclideanSpace ℝ k) (Δt : ℝ) (u₀ : ι → EuclideanSpace ℝ d) (j : ℕ) (n : ι) :
    ekiTrajectory G Γ y Δt u₀ j n ∈ Submodule.span ℝ (Set.range u₀) := by
  induction j generalizing n with
  | zero => exact Submodule.subset_span (Set.mem_range_self n)
  | succ j ih =>
    rw [ekiTrajectory_succ]
    exact ekiStep_mem_of_mem_submodule G Γ y Δt ih n

/-- All-time affine subspace invariance for Nesterov-accelerated EKI: for any momentum schedule
`lam : ℕ → ℝ` and nonempty ensemble `u₀`, every particle of
`Optimization.nesterovEkiSeq G Γ y Δt lam u₀ j` remains in `affineSpan ℝ (Set.range u₀)`. -/
theorem nesterovEkiSeq_mem_affineSpan {ι d k : Type*} [Fintype ι] [Nonempty ι]
    [Fintype k] [DecidableEq k]
    (G : EuclideanSpace ℝ d → EuclideanSpace ℝ k) (Γ : Matrix k k ℝ)
    (y : EuclideanSpace ℝ k) (Δt : ℝ) (lam : ℕ → ℝ)
    (u₀ : ι → EuclideanSpace ℝ d) (j : ℕ) (n : ι) :
    nesterovEkiSeq G Γ y Δt lam u₀ j n ∈ affineSpan ℝ (Set.range u₀) := by
  suffices hpair :
      ∀ m : ℕ,
        (∀ r, nesterovEkiSeq G Γ y Δt lam u₀ m r ∈ affineSpan ℝ (Set.range u₀)) ∧
        (∀ r, nesterovEkiSeq G Γ y Δt lam u₀ (m - 1) r ∈ affineSpan ℝ (Set.range u₀)) from
    (hpair j).1 n
  intro m
  induction m with
  | zero =>
    exact ⟨fun r ↦ mem_affineSpan ℝ (Set.mem_range_self r),
      fun r ↦ mem_affineSpan ℝ (Set.mem_range_self r)⟩
  | succ m ih =>
    refine ⟨fun r ↦ ?_, ih.1⟩
    rw [nesterovEkiSeq_succ]
    exact ekiStep_mem_of_mem_affineSubspace G Γ y Δt
      (particleNudge_mem_affineSpan (lam m) ih.1 ih.2) r

/-- All-time linear subspace invariance for Nesterov-accelerated EKI: for any momentum schedule
`lam : ℕ → ℝ`, every particle of `Optimization.nesterovEkiSeq G Γ y Δt lam u₀ j` remains in
`Submodule.span ℝ (Set.range u₀)`. -/
theorem nesterovEkiSeq_mem_span {ι d k : Type*} [Fintype ι] [Fintype k] [DecidableEq k]
    (G : EuclideanSpace ℝ d → EuclideanSpace ℝ k) (Γ : Matrix k k ℝ)
    (y : EuclideanSpace ℝ k) (Δt : ℝ) (lam : ℕ → ℝ)
    (u₀ : ι → EuclideanSpace ℝ d) (j : ℕ) (n : ι) :
    nesterovEkiSeq G Γ y Δt lam u₀ j n ∈ Submodule.span ℝ (Set.range u₀) := by
  suffices hpair :
      ∀ m : ℕ,
        (∀ r, nesterovEkiSeq G Γ y Δt lam u₀ m r ∈ Submodule.span ℝ (Set.range u₀)) ∧
        (∀ r, nesterovEkiSeq G Γ y Δt lam u₀ (m - 1) r ∈ Submodule.span ℝ (Set.range u₀)) from
    (hpair j).1 n
  intro m
  induction m with
  | zero =>
    exact ⟨fun r ↦ Submodule.subset_span (Set.mem_range_self r),
      fun r ↦ Submodule.subset_span (Set.mem_range_self r)⟩
  | succ m ih =>
    refine ⟨fun r ↦ ?_, ih.1⟩
    rw [nesterovEkiSeq_succ]
    exact ekiStep_mem_of_mem_submodule G Γ y Δt
      (particleNudge_mem_span (lam m) ih.1 ih.2) r

/-- For any momentum schedule `lam : ℕ → ℝ` and nonempty ensemble `u₀`, every nudged particle
`Optimization.nesterovEkiNudged G Γ y Δt lam u₀ j n` lies in `affineSpan ℝ (Set.range u₀)`. -/
theorem nesterovEkiNudged_mem_affineSpan {ι d k : Type*} [Fintype ι] [Nonempty ι]
    [Fintype k] [DecidableEq k]
    (G : EuclideanSpace ℝ d → EuclideanSpace ℝ k) (Γ : Matrix k k ℝ)
    (y : EuclideanSpace ℝ k) (Δt : ℝ) (lam : ℕ → ℝ)
    (u₀ : ι → EuclideanSpace ℝ d) (j : ℕ) (n : ι) :
    nesterovEkiNudged G Γ y Δt lam u₀ j n ∈ affineSpan ℝ (Set.range u₀) :=
  particleNudge_mem_affineSpan (lam j)
    (nesterovEkiSeq_mem_affineSpan G Γ y Δt lam u₀ j)
    (nesterovEkiSeq_mem_affineSpan G Γ y Δt lam u₀ (j - 1)) n

/-- For any momentum schedule `lam : ℕ → ℝ`, every nudged particle
`Optimization.nesterovEkiNudged G Γ y Δt lam u₀ j n` lies in `Submodule.span ℝ (Set.range u₀)`. -/
theorem nesterovEkiNudged_mem_span {ι d k : Type*} [Fintype ι] [Fintype k] [DecidableEq k]
    (G : EuclideanSpace ℝ d → EuclideanSpace ℝ k) (Γ : Matrix k k ℝ)
    (y : EuclideanSpace ℝ k) (Δt : ℝ) (lam : ℕ → ℝ)
    (u₀ : ι → EuclideanSpace ℝ d) (j : ℕ) (n : ι) :
    nesterovEkiNudged G Γ y Δt lam u₀ j n ∈ Submodule.span ℝ (Set.range u₀) :=
  particleNudge_mem_span (lam j)
    (nesterovEkiSeq_mem_span G Γ y Δt lam u₀ j)
    (nesterovEkiSeq_mem_span G Γ y Δt lam u₀ (j - 1)) n

/-- For any momentum schedule `lam : ℕ → ℝ` and nonempty ensemble `u₀`, the empirical ensemble
mean `ensembleMean (nesterovEkiSeq G Γ y Δt lam u₀ j)` remains in `affineSpan ℝ (Set.range u₀)`
at every iteration `j`. -/
theorem ensembleMean_nesterovEkiSeq_mem_affineSpan {ι d k : Type*} [Fintype ι] [Nonempty ι]
    [Fintype k] [DecidableEq k]
    (G : EuclideanSpace ℝ d → EuclideanSpace ℝ k) (Γ : Matrix k k ℝ)
    (y : EuclideanSpace ℝ k) (Δt : ℝ) (lam : ℕ → ℝ)
    (u₀ : ι → EuclideanSpace ℝ d) (j : ℕ) :
    ensembleMean (nesterovEkiSeq G Γ y Δt lam u₀ j) ∈ affineSpan ℝ (Set.range u₀) :=
  ensembleMean_mem_of_mem_affineSubspace (nesterovEkiSeq_mem_affineSpan G Γ y Δt lam u₀ j)

/-- For any momentum schedule `lam : ℕ → ℝ`, the empirical ensemble mean
`ensembleMean (nesterovEkiSeq G Γ y Δt lam u₀ j)` remains in `Submodule.span ℝ (Set.range u₀)` at
every iteration `j`. -/
theorem ensembleMean_nesterovEkiSeq_mem_span {ι d k : Type*} [Fintype ι]
    [Fintype k] [DecidableEq k]
    (G : EuclideanSpace ℝ d → EuclideanSpace ℝ k) (Γ : Matrix k k ℝ)
    (y : EuclideanSpace ℝ k) (Δt : ℝ) (lam : ℕ → ℝ)
    (u₀ : ι → EuclideanSpace ℝ d) (j : ℕ) :
    ensembleMean (nesterovEkiSeq G Γ y Δt lam u₀ j) ∈ Submodule.span ℝ (Set.range u₀) :=
  ensembleMean_mem_of_mem_submodule (nesterovEkiSeq_mem_span G Γ y Δt lam u₀ j)

/-- Finite-dimensionality of the direction submodule of `affineSpan ℝ (Set.range u₀)` for any
finite ensemble `u₀`. -/
instance instFiniteDimensionalDirectionAffineSpanRange {ι d : Type*} [Finite ι]
    (u₀ : ι → EuclideanSpace ℝ d) :
    FiniteDimensional ℝ (affineSpan ℝ (Set.range u₀)).direction := by
  rw [direction_affineSpan]
  exact FiniteDimensional.span_of_finite ℝ ((Set.finite_range u₀).vsub (Set.finite_range u₀))

/-- Finite-dimensionality of `Submodule.span ℝ (Set.range u₀)` for any finite ensemble `u₀`. -/
instance instFiniteDimensionalSpanRange {ι d : Type*} [Finite ι]
    (u₀ : ι → EuclideanSpace ℝ d) :
    FiniteDimensional ℝ (Submodule.span ℝ (Set.range u₀)) :=
  FiniteDimensional.span_of_finite ℝ (Set.finite_range u₀)

/-- A nonempty finite ensemble of `N = Fintype.card ι` particles spans an affine subspace of
dimension at most `N - 1`. -/
theorem finrank_direction_affineSpan_range_le {ι d : Type*} [Fintype ι] [Nonempty ι]
    (u₀ : ι → EuclideanSpace ℝ d) :
    Module.finrank ℝ (affineSpan ℝ (Set.range u₀)).direction ≤ Fintype.card ι - 1 := by
  rw [direction_affineSpan]
  exact Nat.le_sub_of_add_le (finrank_vectorSpan_range_add_one_le ℝ u₀)

/-- A finite ensemble of `N = Fintype.card ι` particles spans a linear subspace of dimension at
most `N`. -/
theorem finrank_span_range_le {ι d : Type*} [Fintype ι]
    (u₀ : ι → EuclideanSpace ℝ d) :
    Module.finrank ℝ (Submodule.span ℝ (Set.range u₀)) ≤ Fintype.card ι :=
  finrank_range_le_card u₀

/-- Combined affine subspace confinement and dimension bound for Nesterov-accelerated EKI: for any
nonempty finite ensemble of size `N = Fintype.card ι` and any momentum schedule `lam : ℕ → ℝ`, all
iterates and ensemble means remain in `affineSpan ℝ (Set.range u₀)`, whose direction has dimension
at most `N - 1`. -/
theorem nesterovEkiSeq_mem_affineSpan_and_finrank_le {ι d k : Type*} [Fintype ι] [Nonempty ι]
    [Fintype k] [DecidableEq k]
    (G : EuclideanSpace ℝ d → EuclideanSpace ℝ k) (Γ : Matrix k k ℝ)
    (y : EuclideanSpace ℝ k) (Δt : ℝ) (lam : ℕ → ℝ)
    (u₀ : ι → EuclideanSpace ℝ d) :
    (∀ j n, nesterovEkiSeq G Γ y Δt lam u₀ j n ∈ affineSpan ℝ (Set.range u₀)) ∧
    (∀ j, ensembleMean (nesterovEkiSeq G Γ y Δt lam u₀ j) ∈ affineSpan ℝ (Set.range u₀)) ∧
    Module.finrank ℝ (affineSpan ℝ (Set.range u₀)).direction ≤ Fintype.card ι - 1 :=
  ⟨nesterovEkiSeq_mem_affineSpan G Γ y Δt lam u₀,
   ensembleMean_nesterovEkiSeq_mem_affineSpan G Γ y Δt lam u₀,
   finrank_direction_affineSpan_range_le u₀⟩

end InvariantSubspace

end Papers.arxiv_2501_08779
