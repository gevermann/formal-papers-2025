module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luca Giuliani, Michele Lombardi, "Robust
   Non-Linear Correlations via Polynomial Regression", arXiv:2509.09380 (v1),
   https://arxiv.org/abs/2509.09380. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Statistics.Dependence.MaximalCorrelation
public import PaperLib.Statistics.Nonparametric.HigherMoments
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Probability.UniformOn

import TauCeti.Probability.Distributions.Uniform.Finite

/-!
# Empirical Measure, Sample Statistics, and Polynomial Kernel Definitions

This module defines the finite-sample empirical measure `empiricalMeasure n` as an abbreviation for
`ProbabilityTheory.uniformOn (Set.univ : Set (Fin n))`, bridges measure-theoretic moments and
Pearson correlation under `empiricalMeasure n` to `ProbabilityTheory.sampleMean`,
`ProbabilityTheory.centerVec`, `ProbabilityTheory.sampleVariance`,
`ProbabilityTheory.sampleStdDev`, `ProbabilityTheory.sampleCovariance`, and
`ProbabilityTheory.empiricalCorrelation`, and defines empirical HGR maximal correlation
(`sampleHgr`), standard-deviation standardization (`standardizeByStd`), the normalized empirical
squared norm (`empiricalNormSq`), polynomial feature matrices (`polyFeatureMatrix`,
`centeredPolyFeatureMatrix`), the polynomial kernel-based HGR approximations (`sampleHgrKb`,
`sampleHgrSk`), and the constrained Lagrangian objective and penalty (`lagrangianObj`,
`lagrangianPenalty`) from `arXiv:2509.09380v1`.

## Main declarations

* `empiricalMeasure`, `empiricalMeasure_def`, `integral_empiricalMeasure`, `memLp_empiricalMeasure`:
  uniform empirical measure on `Fin n` via `ProbabilityTheory.uniformOn Set.univ` and its
  integration and `L²` API.
* `integral_empiricalMeasure_eq_sampleMean`, `variance_empiricalMeasure_eq_sampleVariance`,
  `covariance_empiricalMeasure_eq_sampleCovariance`,
  `pearsonCorr_empiricalMeasure_eq_empiricalCorrelation`: bridges between `empiricalMeasure n`
  measure-theoretic moments and finite-sample statistics.
* `standardizeByStd`, `empiricalNormSq`, `sampleHgr`: standard-deviation standardization,
  normalized empirical squared norm, and empirical HGR maximal correlation.
* `polyFeatureMatrix`, `centeredPolyFeatureMatrix`: polynomial feature matrices and their
  column-centered counterparts.
* `sampleHgrKb`, `sampleHgrSk`, `lagrangianObj`, `lagrangianPenalty`: kernel-based HGR
  approximations (`HGR-KB`, `HGR-SK`) and the Lagrangian objective and variance-constraint penalty.

## Source correspondence

* `\label{eq:hgr_kb}` in `arxiv.tex` (`arXiv:2509.09380v1`):
  `polyFeatureMatrix`, `sampleHgrKb`.
* `\label{eq:hgr}`, `\label{app:hgr_single_level}` in
  `arxiv.tex` (`arXiv:2509.09380v1`): `empiricalMeasure`,
  `sampleHgr`, `standardizeByStd`, `empiricalNormSq`, `centeredPolyFeatureMatrix`.
* `\label{eq:hgr_leastsquares}` in `arxiv.tex`
  (`arXiv:2509.09380v1`): `sampleHgrSk`.
* `\label{app:lagrangian_soundness}` in `arxiv.tex`
  (`arXiv:2509.09380v1`): `lagrangianObj`, `lagrangianPenalty`.
-/

public section

namespace Papers.arxiv_2509_09380

open MeasureTheory ProbabilityTheory Matrix
open scoped ENNReal

/-! ### 1. Empirical Measure on `Fin n` and Moment Bridges -/

section EmpiricalMeasure

/-- The uniform empirical measure `ProbabilityTheory.uniformOn (Set.univ : Set (Fin n))` on
`Fin n`. For `n = 0`, this evaluates to the zero measure on the empty type `Fin 0`. -/
noncomputable abbrev empiricalMeasure (n : ℕ) : Measure (Fin n) :=
  ProbabilityTheory.uniformOn (Set.univ : Set (Fin n))

/-- Definitional unfolding of `empiricalMeasure`. -/
theorem empiricalMeasure_def (n : ℕ) :
    empiricalMeasure n = ProbabilityTheory.uniformOn (Set.univ : Set (Fin n)) := by
  rfl

/-- Integration against `empiricalMeasure n` equals the arithmetic average `(n : ℝ)⁻¹ * ∑ i, x i`.
For `n = 0`, both sides equal `0`. -/
theorem integral_empiricalMeasure {n : ℕ} (x : Fin n → ℝ) :
    ∫ i, x i ∂empiricalMeasure n = (n : ℝ)⁻¹ * ∑ i, x i := by
  rw [empiricalMeasure_def, TauCeti.Probability.integral_uniformOn_univ, Fintype.card_fin,
    smul_eq_mul]

/-- Every real-valued vector on `Fin n` belongs to `L²(empiricalMeasure n)`. -/
theorem memLp_empiricalMeasure {n : ℕ} (x : Fin n → ℝ) :
    MemLp x 2 (empiricalMeasure n) := by
  have hm : AEStronglyMeasurable x (empiricalMeasure n) :=
    (measurable_of_finite x).aestronglyMeasurable
  rcases isEmpty_or_nonempty (Fin n) with hempty | _
  · refine MemLp.of_bound hm 0 (.of_forall fun i ↦ ?_)
    exact False.elim (hempty.false i)
  · obtain ⟨i₀, _, hi₀⟩ := Finset.exists_max_image Finset.univ (fun i ↦ ‖x i‖) Finset.univ_nonempty
    exact MemLp.of_bound hm ‖x i₀‖ (.of_forall fun i ↦ hi₀ i (Finset.mem_univ i))

/-- Integration against `empiricalMeasure n` equals `ProbabilityTheory.sampleMean`. -/
theorem integral_empiricalMeasure_eq_sampleMean {n : ℕ} (x : Fin n → ℝ) :
    ∫ i, x i ∂empiricalMeasure n = ProbabilityTheory.sampleMean x := by
  rw [integral_empiricalMeasure, ProbabilityTheory.sampleMean_apply, Fintype.card_fin,
    div_eq_inv_mul]

/-- Measure-theoretic variance under `empiricalMeasure n` equals
`ProbabilityTheory.sampleVariance`. -/
theorem variance_empiricalMeasure_eq_sampleVariance {n : ℕ} (x : Fin n → ℝ) :
    Var[x; empiricalMeasure n] = ProbabilityTheory.sampleVariance x := by
  rw [variance_eq_integral (measurable_of_finite x).aemeasurable]
  simp only [integral_empiricalMeasure_eq_sampleMean]
  rw [ProbabilityTheory.sampleMean_apply, ProbabilityTheory.sampleVariance_def,
    ProbabilityTheory.sampleCentralMoment_def]

/-- Measure-theoretic covariance under `empiricalMeasure n` equals
`ProbabilityTheory.sampleCovariance`. -/
theorem covariance_empiricalMeasure_eq_sampleCovariance {n : ℕ} (x y : Fin n → ℝ) :
    cov[x, y; empiricalMeasure n] = ProbabilityTheory.sampleCovariance x y := by
  rw [covariance]
  simp only [integral_empiricalMeasure_eq_sampleMean]
  rw [ProbabilityTheory.sampleMean_apply, ProbabilityTheory.sampleCovariance_def]

/-- Measure-theoretic Pearson correlation under `empiricalMeasure n` equals
`ProbabilityTheory.empiricalCorrelation`. -/
theorem pearsonCorr_empiricalMeasure_eq_empiricalCorrelation {n : ℕ} (x y : Fin n → ℝ) :
    ProbabilityTheory.pearsonCorr x y (empiricalMeasure n) =
      ProbabilityTheory.empiricalCorrelation x y := by
  rw [ProbabilityTheory.pearsonCorr_def, ProbabilityTheory.empiricalCorrelation_def,
    covariance_empiricalMeasure_eq_sampleCovariance, variance_empiricalMeasure_eq_sampleVariance,
    variance_empiricalMeasure_eq_sampleVariance, ProbabilityTheory.sampleStdDev_def,
    ProbabilityTheory.sampleStdDev_def]

end EmpiricalMeasure

/-! ### 2. Standardization, Empirical Norm, and Sample HGR -/

section SampleStatistics

private lemma sampleVariance_centerVec {n : ℕ} (x : Fin n → ℝ) :
    ProbabilityTheory.sampleVariance (ProbabilityTheory.centerVec x) =
      ProbabilityTheory.sampleVariance x := by
  simp only [ProbabilityTheory.sampleVariance_def, ProbabilityTheory.sampleCentralMoment_def,
    ProbabilityTheory.centerVec_apply, ProbabilityTheory.sampleMean_centerVec, sub_zero]

private lemma sampleCovariance_centerVec {n : ℕ} (x y : Fin n → ℝ) :
    ProbabilityTheory.sampleCovariance (ProbabilityTheory.centerVec x)
        (ProbabilityTheory.centerVec y) =
      ProbabilityTheory.sampleCovariance x y := by
  simp only [ProbabilityTheory.sampleCovariance_def, ProbabilityTheory.centerVec_apply,
    ProbabilityTheory.sampleMean_centerVec, sub_zero]

private lemma empiricalCorrelation_centerVec {n : ℕ} (x y : Fin n → ℝ) :
    ProbabilityTheory.empiricalCorrelation (ProbabilityTheory.centerVec x)
        (ProbabilityTheory.centerVec y) =
      ProbabilityTheory.empiricalCorrelation x y := by
  simp only [ProbabilityTheory.empiricalCorrelation_def, ProbabilityTheory.sampleStdDev_def,
    sampleCovariance_centerVec, sampleVariance_centerVec]

/-- Standardizing a vector `x : Fin n → ℝ` to zero sample mean and unit sample variance via
`ProbabilityTheory.centerVec x i / ProbabilityTheory.sampleStdDev x`. When `sampleStdDev x = 0`,
division by `0` evaluates to `0`. -/
noncomputable def standardizeByStd {n : ℕ} (x : Fin n → ℝ) : Fin n → ℝ :=
  fun i ↦ ProbabilityTheory.centerVec x i / ProbabilityTheory.sampleStdDev x

@[simp]
theorem standardizeByStd_apply {n : ℕ} (x : Fin n → ℝ) (i : Fin n) :
    standardizeByStd x i = ProbabilityTheory.centerVec x i / ProbabilityTheory.sampleStdDev x := by
  rfl

/-- Definitional unfolding of `standardizeByStd`. -/
theorem standardizeByStd_def {n : ℕ} (x : Fin n → ℝ) :
    standardizeByStd x =
      fun i ↦ ProbabilityTheory.centerVec x i / ProbabilityTheory.sampleStdDev x := by
  rfl

/-- The sample mean of `standardizeByStd x` is `0`. -/
theorem sampleMean_standardizeByStd {n : ℕ} (x : Fin n → ℝ) :
    ProbabilityTheory.sampleMean (standardizeByStd x) = 0 := by
  have heq : standardizeByStd x =
      fun i ↦ (ProbabilityTheory.sampleStdDev x)⁻¹ * ProbabilityTheory.centerVec x i := by
    ext i
    simp [div_eq_inv_mul]
  rw [heq, ProbabilityTheory.sampleMean_const_mul, ProbabilityTheory.sampleMean_centerVec, mul_zero]

/-- If `0 < ProbabilityTheory.sampleVariance x`, then `standardizeByStd x` has unit sample
variance `1`. -/
theorem sampleVariance_standardizeByStd {n : ℕ} {x : Fin n → ℝ}
    (hx : 0 < ProbabilityTheory.sampleVariance x) :
    ProbabilityTheory.sampleVariance (standardizeByStd x) = 1 := by
  have heq : standardizeByStd x =
      fun i ↦ (ProbabilityTheory.sampleStdDev x)⁻¹ * ProbabilityTheory.centerVec x i := by
    ext i
    simp [div_eq_inv_mul]
  rw [heq, ProbabilityTheory.sampleVariance_const_mul, sampleVariance_centerVec, inv_pow,
    ProbabilityTheory.sampleStdDev_sq, inv_mul_cancel₀ hx.ne']

/-- Standardizing both arguments preserves `ProbabilityTheory.empiricalCorrelation` whenever both
sample variances are strictly positive. -/
theorem empiricalCorrelation_standardizeByStd {n : ℕ} {x y : Fin n → ℝ}
    (hx : 0 < ProbabilityTheory.sampleVariance x) (hy : 0 < ProbabilityTheory.sampleVariance y) :
    ProbabilityTheory.empiricalCorrelation (standardizeByStd x) (standardizeByStd y) =
      ProbabilityTheory.empiricalCorrelation x y := by
  have hsx : 0 < (ProbabilityTheory.sampleStdDev x)⁻¹ :=
    inv_pos.mpr ((ProbabilityTheory.sampleStdDev_pos_iff_sampleVariance_pos x).mpr hx)
  have hsy : 0 < (ProbabilityTheory.sampleStdDev y)⁻¹ :=
    inv_pos.mpr ((ProbabilityTheory.sampleStdDev_pos_iff_sampleVariance_pos y).mpr hy)
  have hx_eq : standardizeByStd x =
      fun i ↦ (ProbabilityTheory.sampleStdDev x)⁻¹ * ProbabilityTheory.centerVec x i := by
    ext i
    simp [div_eq_inv_mul]
  have hy_eq : standardizeByStd y =
      fun i ↦ (ProbabilityTheory.sampleStdDev y)⁻¹ * ProbabilityTheory.centerVec y i := by
    ext i
    simp [div_eq_inv_mul]
  rw [hx_eq, hy_eq, ProbabilityTheory.empiricalCorrelation_const_mul_pos_left hsx,
    ProbabilityTheory.empiricalCorrelation_const_mul_pos_right hsy, empiricalCorrelation_centerVec]

/-- The normalized empirical squared norm `(n : ℝ)⁻¹ * ∑ i, x i ^ 2` on `Fin n → ℝ`. -/
noncomputable def empiricalNormSq {n : ℕ} (x : Fin n → ℝ) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i, x i ^ 2

/-- Definitional unfolding of `empiricalNormSq`. -/
theorem empiricalNormSq_def {n : ℕ} (x : Fin n → ℝ) :
    empiricalNormSq x = (n : ℝ)⁻¹ * ∑ i, x i ^ 2 := by
  rfl

@[simp]
theorem empiricalNormSq_zero (n : ℕ) :
    empiricalNormSq (0 : Fin n → ℝ) = 0 := by
  simp [empiricalNormSq]

@[simp]
theorem empiricalNormSq_neg {n : ℕ} (x : Fin n → ℝ) :
    empiricalNormSq (-x) = empiricalNormSq x := by
  simp [empiricalNormSq]

/-- Scalar multiplication scales `empiricalNormSq` by `c ^ 2`. -/
theorem empiricalNormSq_smul {n : ℕ} (c : ℝ) (x : Fin n → ℝ) :
    empiricalNormSq (c • x) = c ^ 2 * empiricalNormSq x := by
  simp only [empiricalNormSq, Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum]
  ring

/-- The normalized empirical squared norm is always nonnegative. -/
theorem empiricalNormSq_nonneg {n : ℕ} (x : Fin n → ℝ) :
    0 ≤ empiricalNormSq x := by
  rw [empiricalNormSq]
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n)) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- The normalized empirical squared norm of `ProbabilityTheory.centerVec x` equals
`ProbabilityTheory.sampleVariance x`. -/
theorem empiricalNormSq_centerVec_eq_sampleVariance {n : ℕ} (x : Fin n → ℝ) :
    empiricalNormSq (ProbabilityTheory.centerVec x) = ProbabilityTheory.sampleVariance x := by
  rw [empiricalNormSq, ProbabilityTheory.sampleVariance_def,
    ProbabilityTheory.sampleCentralMoment_eq_sum_centerVec, Fintype.card_fin, div_eq_inv_mul]

/-- For a zero-mean vector `x`, `empiricalNormSq x` equals `ProbabilityTheory.sampleVariance x`. -/
theorem empiricalNormSq_eq_sampleVariance_of_sampleMean_eq_zero {n : ℕ} {x : Fin n → ℝ}
    (hm : ProbabilityTheory.sampleMean x = 0) :
    empiricalNormSq x = ProbabilityTheory.sampleVariance x := by
  rw [← empiricalNormSq_centerVec_eq_sampleVariance]
  congr 1
  ext i
  rw [ProbabilityTheory.centerVec_apply, hm, sub_zero]

/-- If `0 < ProbabilityTheory.sampleVariance x`, then `standardizeByStd x` has unit empirical
squared norm `1`. -/
theorem empiricalNormSq_standardizeByStd {n : ℕ} {x : Fin n → ℝ}
    (hx : 0 < ProbabilityTheory.sampleVariance x) :
    empiricalNormSq (standardizeByStd x) = 1 := by
  rw [empiricalNormSq_eq_sampleVariance_of_sampleMean_eq_zero (sampleMean_standardizeByStd x),
    sampleVariance_standardizeByStd hx]

/-- The empirical Hirschfeld–Gebelein–Rényi maximal correlation coefficient
`ProbabilityTheory.hgrCorr a b (empiricalMeasure n)`. -/
noncomputable def sampleHgr {n : ℕ} (a b : Fin n → ℝ) : ℝ :=
  ProbabilityTheory.hgrCorr a b (empiricalMeasure n)

/-- Definitional unfolding of `sampleHgr`. -/
theorem sampleHgr_def {n : ℕ} (a b : Fin n → ℝ) :
    sampleHgr a b = ProbabilityTheory.hgrCorr a b (empiricalMeasure n) := by
  rfl

/-- Sample HGR maximal correlation is symmetric in its two vector arguments. -/
theorem sampleHgr_comm {n : ℕ} (a b : Fin n → ℝ) :
    sampleHgr a b = sampleHgr b a :=
  hgrCorr_comm a b (empiricalMeasure n)

/-- Sample HGR maximal correlation is always nonnegative. -/
theorem sampleHgr_nonneg {n : ℕ} (a b : Fin n → ℝ) :
    0 ≤ sampleHgr a b :=
  hgrCorr_nonneg a b (empiricalMeasure n)

/-- Sample HGR maximal correlation is at most `1`. -/
theorem sampleHgr_le_one {n : ℕ} (a b : Fin n → ℝ) :
    sampleHgr a b ≤ 1 :=
  hgrCorr_le_one a b (empiricalMeasure n)

/-- Sample HGR maximal correlation lies in the closed interval `[0, 1]`. -/
theorem sampleHgr_mem_Icc {n : ℕ} (a b : Fin n → ℝ) :
    sampleHgr a b ∈ Set.Icc 0 1 :=
  hgrCorr_mem_Icc a b (empiricalMeasure n)

end SampleStatistics

/-! ### 3. Polynomial Feature Matrices, HGR-KB/SK, and Lagrangian Objectives -/

section PolynomialKernels

/-- The `n × d` polynomial feature matrix `𝐏_x^d` with `(i, j)`-entry `x i ^ (j.val + 1)`,
representing monomials of degrees `1, …, d` evaluated at the sample vector `x : Fin n → ℝ`. -/
def polyFeatureMatrix {n : ℕ} (x : Fin n → ℝ) (d : ℕ) : Matrix (Fin n) (Fin d) ℝ :=
  Matrix.of fun i j ↦ x i ^ (j.val + 1)

@[simp]
theorem polyFeatureMatrix_apply {n : ℕ} (x : Fin n → ℝ) (d : ℕ) (i : Fin n) (j : Fin d) :
    polyFeatureMatrix x d i j = x i ^ (j.val + 1) := by
  rfl

/-- Definitional unfolding of `polyFeatureMatrix`. -/
theorem polyFeatureMatrix_def {n : ℕ} (x : Fin n → ℝ) (d : ℕ) :
    polyFeatureMatrix x d = Matrix.of fun i j ↦ x i ^ (j.val + 1) := by
  rfl

/-- Entrywise expansion of `polyFeatureMatrix x d *ᵥ w`. -/
theorem polyFeatureMatrix_mulVec_apply {n : ℕ} (x : Fin n → ℝ) (d : ℕ) (w : Fin d → ℝ)
    (i : Fin n) :
    (polyFeatureMatrix x d *ᵥ w) i = ∑ j : Fin d, x i ^ (j.val + 1) * w j := by
  simp [mulVec, dotProduct]

/-- The `n × d` zero-centered polynomial feature matrix `𝐏̃_x^d` obtained by centering each column
`k ↦ x k ^ (j.val + 1)` of `polyFeatureMatrix x d`. -/
noncomputable def centeredPolyFeatureMatrix {n : ℕ} (x : Fin n → ℝ) (d : ℕ) :
    Matrix (Fin n) (Fin d) ℝ :=
  Matrix.of fun i j ↦ ProbabilityTheory.centerVec (fun k ↦ x k ^ (j.val + 1)) i

@[simp]
theorem centeredPolyFeatureMatrix_apply {n : ℕ} (x : Fin n → ℝ) (d : ℕ) (i : Fin n) (j : Fin d) :
    centeredPolyFeatureMatrix x d i j =
      ProbabilityTheory.centerVec (fun k ↦ x k ^ (j.val + 1)) i := by
  rfl

/-- Definitional unfolding of `centeredPolyFeatureMatrix`. -/
theorem centeredPolyFeatureMatrix_def {n : ℕ} (x : Fin n → ℝ) (d : ℕ) :
    centeredPolyFeatureMatrix x d =
      Matrix.of fun i j ↦ ProbabilityTheory.centerVec (fun k ↦ x k ^ (j.val + 1)) i := by
  rfl

/-- Multiplying the centered polynomial feature matrix by `w` equals centering the uncentered
polynomial combination `polyFeatureMatrix x d *ᵥ w`. -/
theorem centeredPolyFeatureMatrix_mulVec_eq_centerVec {n : ℕ} (x : Fin n → ℝ) (d : ℕ)
    (w : Fin d → ℝ) :
    centeredPolyFeatureMatrix x d *ᵥ w =
      ProbabilityTheory.centerVec (polyFeatureMatrix x d *ᵥ w) := by
  ext i
  simp only [mulVec, dotProduct, centeredPolyFeatureMatrix_apply,
    ProbabilityTheory.centerVec_apply, polyFeatureMatrix_apply,
    ProbabilityTheory.sampleMean_apply, Fintype.card_fin]
  simp only [sub_mul, Finset.sum_sub_distrib, mul_assoc, Finset.sum_mul, div_eq_inv_mul]
  rw [← Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm]

/-- Every polynomial combination `centeredPolyFeatureMatrix x d *ᵥ w` has sample mean `0`. -/
theorem sampleMean_centeredPoly_mulVec {n : ℕ} (x : Fin n → ℝ) (d : ℕ) (w : Fin d → ℝ) :
    ProbabilityTheory.sampleMean (centeredPolyFeatureMatrix x d *ᵥ w) = 0 := by
  rw [centeredPolyFeatureMatrix_mulVec_eq_centerVec, ProbabilityTheory.sampleMean_centerVec]

/-- Sample variance of `centeredPolyFeatureMatrix x d *ᵥ w` agrees with that of
`polyFeatureMatrix x d *ᵥ w`. -/
theorem sampleVariance_centeredPoly_mulVec {n : ℕ} (x : Fin n → ℝ) (d : ℕ) (w : Fin d → ℝ) :
    ProbabilityTheory.sampleVariance (centeredPolyFeatureMatrix x d *ᵥ w) =
      ProbabilityTheory.sampleVariance (polyFeatureMatrix x d *ᵥ w) := by
  rw [centeredPolyFeatureMatrix_mulVec_eq_centerVec, sampleVariance_centerVec]

/-- Empirical Pearson correlation of polynomial combinations is invariant under replacing
`polyFeatureMatrix` by `centeredPolyFeatureMatrix`. -/
theorem empiricalCorrelation_centeredPoly_eq {n : ℕ} (a b : Fin n → ℝ) (h k : ℕ)
    (α : Fin h → ℝ) (β : Fin k → ℝ) :
    ProbabilityTheory.empiricalCorrelation (centeredPolyFeatureMatrix a h *ᵥ α)
        (centeredPolyFeatureMatrix b k *ᵥ β) =
      ProbabilityTheory.empiricalCorrelation (polyFeatureMatrix a h *ᵥ α)
        (polyFeatureMatrix b k *ᵥ β) := by
  rw [centeredPolyFeatureMatrix_mulVec_eq_centerVec, centeredPolyFeatureMatrix_mulVec_eq_centerVec,
    empiricalCorrelation_centerVec]

/-- The kernel-based HGR approximation `HGR-KB(a, b; h, k)` of degrees `(h, k)`, defined as the
supremum of `empiricalCorrelation (polyFeatureMatrix a h *ᵥ α) (polyFeatureMatrix b k *ᵥ β)` over
all coefficient vectors `α : Fin h → ℝ` and `β : Fin k → ℝ`. -/
noncomputable def sampleHgrKb {n : ℕ} (a b : Fin n → ℝ) (h k : ℕ) : ℝ :=
  sSup { r : ℝ | ∃ (α : Fin h → ℝ) (β : Fin k → ℝ),
    r = ProbabilityTheory.empiricalCorrelation (polyFeatureMatrix a h *ᵥ α)
      (polyFeatureMatrix b k *ᵥ β) }

/-- Definitional unfolding of `sampleHgrKb`. -/
theorem sampleHgrKb_def {n : ℕ} (a b : Fin n → ℝ) (h k : ℕ) :
    sampleHgrKb a b h k = sSup { r : ℝ | ∃ (α : Fin h → ℝ) (β : Fin k → ℝ),
      r = ProbabilityTheory.empiricalCorrelation (polyFeatureMatrix a h *ᵥ α)
        (polyFeatureMatrix b k *ᵥ β) } := by
  rfl

/-- `sampleHgrKb` can equivalently be written using the centered polynomial feature matrices
`centeredPolyFeatureMatrix`. -/
theorem sampleHgrKb_eq_centered {n : ℕ} (a b : Fin n → ℝ) (h k : ℕ) :
    sampleHgrKb a b h k = sSup { r : ℝ | ∃ (α : Fin h → ℝ) (β : Fin k → ℝ),
      r = ProbabilityTheory.empiricalCorrelation
        (centeredPolyFeatureMatrix a h *ᵥ α) (centeredPolyFeatureMatrix b k *ᵥ β) } := by
  rw [sampleHgrKb_def]
  congr 1
  ext r
  simp only [Set.mem_ofPred_eq, empiricalCorrelation_centeredPoly_eq]

private def hgrKbCandidateSet {n : ℕ} (a b : Fin n → ℝ) (h k : ℕ) : Set ℝ :=
  { r : ℝ | ∃ (α : Fin h → ℝ) (β : Fin k → ℝ),
    r = ProbabilityTheory.empiricalCorrelation (polyFeatureMatrix a h *ᵥ α)
      (polyFeatureMatrix b k *ᵥ β) }

private lemma zero_mem_hgrKbCandidateSet {n : ℕ} (a b : Fin n → ℝ) (h k : ℕ) :
    (0 : ℝ) ∈ hgrKbCandidateSet a b h k := by
  refine ⟨0, 0, ?_⟩
  rw [mulVec_zero, mulVec_zero, ProbabilityTheory.empiricalCorrelation_def,
    ProbabilityTheory.sampleCovariance_self, show (0 : Fin n → ℝ) = fun _ ↦ 0 from rfl,
    ProbabilityTheory.sampleVariance_const, ProbabilityTheory.sampleStdDev_const, mul_zero,
    div_zero]

private lemma nonempty_hgrKbCandidateSet {n : ℕ} (a b : Fin n → ℝ) (h k : ℕ) :
    (hgrKbCandidateSet a b h k).Nonempty :=
  ⟨0, zero_mem_hgrKbCandidateSet a b h k⟩

private lemma bddAbove_hgrKbCandidateSet {n : ℕ} (a b : Fin n → ℝ) (h k : ℕ) :
    BddAbove (hgrKbCandidateSet a b h k) := by
  refine ⟨1, ?_⟩
  rintro r ⟨α, β, rfl⟩
  exact (abs_le.mp (ProbabilityTheory.abs_empiricalCorrelation_le_one _ _)).2

/-- `sampleHgrKb a b h k` is always nonnegative. -/
theorem sampleHgrKb_nonneg {n : ℕ} (a b : Fin n → ℝ) (h k : ℕ) :
    0 ≤ sampleHgrKb a b h k :=
  le_csSup (bddAbove_hgrKbCandidateSet a b h k) (zero_mem_hgrKbCandidateSet a b h k)

/-- `sampleHgrKb a b h k` is always at most `1`. -/
theorem sampleHgrKb_le_one {n : ℕ} (a b : Fin n → ℝ) (h k : ℕ) :
    sampleHgrKb a b h k ≤ 1 := by
  refine csSup_le (nonempty_hgrKbCandidateSet a b h k) ?_
  rintro r ⟨α, β, rfl⟩
  exact (abs_le.mp (ProbabilityTheory.abs_empiricalCorrelation_le_one _ _)).2

/-- `sampleHgrKb a b h k` lies in the closed interval `[0, 1]`. -/
theorem sampleHgrKb_mem_Icc {n : ℕ} (a b : Fin n → ℝ) (h k : ℕ) :
    sampleHgrKb a b h k ∈ Set.Icc 0 1 :=
  ⟨sampleHgrKb_nonneg a b h k, sampleHgrKb_le_one a b h k⟩

/-- Any pair of polynomial weights `(α, β)` achieves empirical Pearson correlation bounded above by
`sampleHgrKb a b h k`. -/
theorem empiricalCorrelation_poly_le_sampleHgrKb {n : ℕ} (a b : Fin n → ℝ) {h k : ℕ}
    (α : Fin h → ℝ) (β : Fin k → ℝ) :
    ProbabilityTheory.empiricalCorrelation (polyFeatureMatrix a h *ᵥ α)
        (polyFeatureMatrix b k *ᵥ β) ≤
      sampleHgrKb a b h k :=
  le_csSup (bddAbove_hgrKbCandidateSet a b h k) ⟨α, β, rfl⟩

/-- Any pair of polynomial weights `(α, β)` achieves absolute empirical Pearson correlation bounded
above by `sampleHgrKb a b h k`. -/
theorem abs_empiricalCorrelation_poly_le_sampleHgrKb {n : ℕ} (a b : Fin n → ℝ) {h k : ℕ}
    (α : Fin h → ℝ) (β : Fin k → ℝ) :
    |ProbabilityTheory.empiricalCorrelation (polyFeatureMatrix a h *ᵥ α)
        (polyFeatureMatrix b k *ᵥ β)| ≤
      sampleHgrKb a b h k := by
  refine abs_le.mpr ⟨?_, empiricalCorrelation_poly_le_sampleHgrKb a b α β⟩
  rw [neg_le, ← ProbabilityTheory.empiricalCorrelation_neg_left, ← mulVec_neg]
  exact empiricalCorrelation_poly_le_sampleHgrKb a b (-α) β

/-- `sampleHgrKb` is symmetric under swapping `(a, h)` with `(b, k)`. -/
theorem sampleHgrKb_comm {n : ℕ} (a b : Fin n → ℝ) (h k : ℕ) :
    sampleHgrKb a b h k = sampleHgrKb b a k h := by
  rw [sampleHgrKb, sampleHgrKb]
  congr 1
  ext r
  constructor
  · rintro ⟨α, β, hr⟩
    exact ⟨β, α, hr.trans (ProbabilityTheory.empiricalCorrelation_comm _ _)⟩
  · rintro ⟨β, α, hr⟩
    exact ⟨α, β, hr.trans (ProbabilityTheory.empiricalCorrelation_comm _ _)⟩

/-- The single-kernel HGR approximation `HGR-SK(a, b; d)`, defined as
`max (sampleHgrKb a b d 1) (sampleHgrKb a b 1 d)`. -/
noncomputable def sampleHgrSk {n : ℕ} (a b : Fin n → ℝ) (d : ℕ) : ℝ :=
  max (sampleHgrKb a b d 1) (sampleHgrKb a b 1 d)

/-- Definitional unfolding of `sampleHgrSk`. -/
theorem sampleHgrSk_def {n : ℕ} (a b : Fin n → ℝ) (d : ℕ) :
    sampleHgrSk a b d = max (sampleHgrKb a b d 1) (sampleHgrKb a b 1 d) := by
  rfl

/-- `sampleHgrSk a b d` is always nonnegative. -/
theorem sampleHgrSk_nonneg {n : ℕ} (a b : Fin n → ℝ) (d : ℕ) :
    0 ≤ sampleHgrSk a b d :=
  le_max_of_le_left (sampleHgrKb_nonneg a b d 1)

/-- `sampleHgrSk a b d` is always at most `1`. -/
theorem sampleHgrSk_le_one {n : ℕ} (a b : Fin n → ℝ) (d : ℕ) :
    sampleHgrSk a b d ≤ 1 :=
  max_le (sampleHgrKb_le_one a b d 1) (sampleHgrKb_le_one a b 1 d)

/-- `sampleHgrSk a b d` lies in the closed interval `[0, 1]`. -/
theorem sampleHgrSk_mem_Icc {n : ℕ} (a b : Fin n → ℝ) (d : ℕ) :
    sampleHgrSk a b d ∈ Set.Icc 0 1 :=
  ⟨sampleHgrSk_nonneg a b d, sampleHgrSk_le_one a b d⟩

/-- `sampleHgrSk` is symmetric in `a` and `b`. -/
theorem sampleHgrSk_comm {n : ℕ} (a b : Fin n → ℝ) (d : ℕ) :
    sampleHgrSk a b d = sampleHgrSk b a d := by
  rw [sampleHgrSk, sampleHgrSk, sampleHgrKb_comm a b d 1, sampleHgrKb_comm a b 1 d, max_comm]

/-- The normalized squared residual objective `empiricalNormSq (𝐏̃_a^h *ᵥ α - 𝐏̃_b^k *ᵥ β)` of the
constrained polynomial HGR optimization problem. -/
noncomputable def lagrangianObj {n : ℕ} (a b : Fin n → ℝ) (h k : ℕ) (α : Fin h → ℝ)
    (β : Fin k → ℝ) : ℝ :=
  empiricalNormSq (centeredPolyFeatureMatrix a h *ᵥ α - centeredPolyFeatureMatrix b k *ᵥ β)

/-- Definitional unfolding of `lagrangianObj`. -/
theorem lagrangianObj_def {n : ℕ} (a b : Fin n → ℝ) (h k : ℕ) (α : Fin h → ℝ) (β : Fin k → ℝ) :
    lagrangianObj a b h k α β =
      empiricalNormSq
        (centeredPolyFeatureMatrix a h *ᵥ α - centeredPolyFeatureMatrix b k *ᵥ β) := by
  rfl

/-- The Lagrangian objective `lagrangianObj` is always nonnegative. -/
theorem lagrangianObj_nonneg {n : ℕ} (a b : Fin n → ℝ) (h k : ℕ) (α : Fin h → ℝ) (β : Fin k → ℝ) :
    0 ≤ lagrangianObj a b h k α β :=
  empiricalNormSq_nonneg _

/-- Simultaneously scaling `(α, β)` by `c` scales `lagrangianObj` by `c ^ 2`. -/
theorem lagrangianObj_smul {n : ℕ} (a b : Fin n → ℝ) (h k : ℕ) (c : ℝ) (α : Fin h → ℝ)
    (β : Fin k → ℝ) :
    lagrangianObj a b h k (c • α) (c • β) = c ^ 2 * lagrangianObj a b h k α β := by
  rw [lagrangianObj_def, mulVec_smul, mulVec_smul, ← smul_sub, empiricalNormSq_smul,
    ← lagrangianObj_def]

/-- The variance-constraint penalty `|sampleVariance (𝐏̃_b^k *ᵥ β) - 1|` enforcing unit sample
variance of the polynomial projection `𝐏̃_b^k *ᵥ β`. -/
noncomputable def lagrangianPenalty {n : ℕ} (b : Fin n → ℝ) (k : ℕ) (β : Fin k → ℝ) : ℝ :=
  |ProbabilityTheory.sampleVariance (centeredPolyFeatureMatrix b k *ᵥ β) - 1|

/-- Definitional unfolding of `lagrangianPenalty`. -/
theorem lagrangianPenalty_def {n : ℕ} (b : Fin n → ℝ) (k : ℕ) (β : Fin k → ℝ) :
    lagrangianPenalty b k β =
      |ProbabilityTheory.sampleVariance (centeredPolyFeatureMatrix b k *ᵥ β) - 1| := by
  rfl

/-- The Lagrangian penalty `lagrangianPenalty` is always nonnegative. -/
theorem lagrangianPenalty_nonneg {n : ℕ} (b : Fin n → ℝ) (k : ℕ) (β : Fin k → ℝ) :
    0 ≤ lagrangianPenalty b k β :=
  abs_nonneg _

/-- The Lagrangian penalty vanishes if and only if `centeredPolyFeatureMatrix b k *ᵥ β` has unit
sample variance `1`. -/
@[simp]
theorem lagrangianPenalty_eq_zero_iff {n : ℕ} (b : Fin n → ℝ) (k : ℕ) (β : Fin k → ℝ) :
    lagrangianPenalty b k β = 0 ↔
      ProbabilityTheory.sampleVariance (centeredPolyFeatureMatrix b k *ᵥ β) = 1 := by
  rw [lagrangianPenalty, abs_eq_zero, sub_eq_zero]

end PolynomialKernels

end Papers.arxiv_2509_09380

end
