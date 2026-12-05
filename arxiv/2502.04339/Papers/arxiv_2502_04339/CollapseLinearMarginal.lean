module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anand Jerry George, Rodrigo Veiga, Nicolas
   Macris, "Analysis of Diffusion Models for Manifold Data", arXiv:2502.04339 (v1),
   https://arxiv.org/abs/2502.04339, DOI: https://doi.org/10.1109/ISIT63088.2025.11195641.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_04339.Model
public import PaperLib.Probability.SpikedSampleCovariance.AsymptoticLimits
public import TauCeti.Probability.Distributions.Gaussian.Density

import PaperLib.InformationTheory.KullbackLeibler.MultivariateGaussian
import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.Analysis.Matrix.Spectrum
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Linear Hyperplane Forward Marginal, Differential Entropy, and Deterministic Isometry

This module formalizes Section 4.3 (`main.tex:308–325`) of George, Veiga, and Macris
(`arXiv:2502.04339v1`) for a linear activation `φ = id`:

1. **Linear forward marginal `P_t^+(x)` and covariance `Σ`** (`main.tex:309, 313` repaired):
   explicit evaluation `forwardComponentDensity_id_eq_multivariateGaussianPDFReal` of
   `forwardComponentDensity F id ρ μ t x` as
   `TauCeti.Probability.multivariateGaussianPDFReal (linearForwardMean F μ t)
     (linearForwardCov F ρ t) (WithLp.toLp 2 x)` with
   `linearForwardCov F ρ t = h_t • (I_d + (η_t * ρ) • sampleCovariance F)`.
2. **Exact finite-`d` differential entropy and linear collapse condition** (`main.tex:310–315`):
   closed-form normalized differential entropy `integral_forwardComponentDensity_id_mul_log` and
   equivalence with `\label{eq:collapsetimecondition_linear}` (`linearCollapseCondition_iff`).
3. **Deterministic isometry (`Fᵀ F = p I_p`)** (`main.tex:319–324`):
   determinant `(1 + c)^p` (`det_one_add_smul_sampleCovariance_of_isometric`) and closed-form
   collapse time `t_C = (1/2) log(1 + (exp(2 α / β) - 1)⁻¹)` (`isometricCollapseTime`).

## Source correspondence

- `main.tex` (Section 4.3, lines 308–325).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Filter Topology Set
open scoped ENNReal NNReal RealInnerProductSpace MatrixOrder Matrix

namespace Papers.arxiv_2502_04339

/-! ### 1. Linear hyperplane forward marginal `P_t^+(x)` and covariance `Σ` -/

section LinearForwardMarginal

/-- Linear forward covariance `Σ = h_t (I_d + (η_t ρ / p) F Fᵀ)` of `P_t^+(x)` (`main.tex:313`
repaired with `ρ` and `1 / p`). -/
@[expose] def linearForwardCov {d p : ℕ} (F : Matrix (Fin d) (Fin p) ℝ) (ρ t : ℝ) :
    Matrix (Fin d) (Fin d) ℝ :=
  ouNoiseVar t • (1 + (ouSnr t * ρ) • Matrix.sampleCovariance F)

/-- Unfolding lemma for `linearForwardCov`. -/
theorem linearForwardCov_def {d p : ℕ} (F : Matrix (Fin d) (Fin p) ℝ) (ρ t : ℝ) :
    linearForwardCov F ρ t = ouNoiseVar t • (1 + (ouSnr t * ρ) • Matrix.sampleCovariance F) :=
  rfl

/-- Linear forward mean `a_t F μ / √p ∈ ℝ^d` of `P_t^+(x)` (`main.tex:309` repaired to ambient
dimension `d`). -/
@[expose] def linearForwardMean {d p : ℕ} (F : Matrix (Fin d) (Fin p) ℝ) (μ : Fin p → ℝ) (t : ℝ) :
    EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun j ↦ ouSignalScale t * (F.mulVec μ j / Real.sqrt p)

/-- Coordinate evaluation of `linearForwardMean`. -/
@[simp, grind =]
theorem linearForwardMean_apply {d p : ℕ} (F : Matrix (Fin d) (Fin p) ℝ) (μ : Fin p → ℝ) (t : ℝ)
    (j : Fin d) :
    linearForwardMean F μ t j = ouSignalScale t * (F.mulVec μ j / Real.sqrt p) := rfl

/-- `linearForwardCov F ρ t` is Hermitian (symmetric). -/
theorem isHermitian_linearForwardCov {d p : ℕ} (F : Matrix (Fin d) (Fin p) ℝ) (ρ t : ℝ) :
    (linearForwardCov F ρ t).IsHermitian := by
  rw [linearForwardCov_def]
  exact ((Matrix.isHermitian_one (n := Fin d) (α := ℝ)).add
    ((Matrix.isHermitian_sampleCovariance F).smul (IsSelfAdjoint.all _))).smul
    (IsSelfAdjoint.all _)

private theorem posDef_one_add_smul_sampleCovariance {d p : ℕ} (F : Matrix (Fin d) (Fin p) ℝ)
    {c : ℝ} (hc : 0 ≤ c) : (1 + c • Matrix.sampleCovariance F).PosDef :=
  Matrix.PosDef.one.add_posSemidef ((Matrix.posSemidef_sampleCovariance F).smul hc)

/-- For `ρ > 0` and `t > 0`, `linearForwardCov F ρ t` is positive definite. -/
theorem posDef_linearForwardCov {d p : ℕ} (F : Matrix (Fin d) (Fin p) ℝ) {ρ t : ℝ} (hρ : 0 < ρ)
    (ht : 0 < t) : (linearForwardCov F ρ t).PosDef := by
  have hh : 0 < ouNoiseVar t := ouNoiseVar_pos ht
  have hη : 0 ≤ ouSnr t * ρ := by
    rw [ouSnr_def]; exact mul_nonneg (div_nonneg (sq_nonneg _) hh.le) hρ.le
  rw [linearForwardCov_def]
  exact (posDef_one_add_smul_sampleCovariance F hη).smul hh

/-- Determinant factorization `det Σ = h_t^d det(I_d + η_t ρ sampleCovariance F)`. -/
theorem det_linearForwardCov {d p : ℕ} (F : Matrix (Fin d) (Fin p) ℝ) (ρ t : ℝ) :
    (linearForwardCov F ρ t).det =
      ouNoiseVar t ^ d * (1 + (ouSnr t * ρ) • Matrix.sampleCovariance F).det := by
  rw [linearForwardCov_def, Matrix.det_smul, Fintype.card_fin]

/-- Sylvester companion identity: `det(I_d + c (F Fᵀ / p)) = det(I_p + c (Fᵀ F / p))`. -/
theorem det_one_add_smul_sampleCovariance_eq_companion {d p : ℕ} (F : Matrix (Fin d) (Fin p) ℝ)
    (c : ℝ) :
    (1 + c • Matrix.sampleCovariance F).det =
      (1 + c • ((1 / (p : ℝ)) • (Fᵀ * F))).det := by
  rw [Matrix.sampleCovariance_def, Fintype.card_fin]
  have hL : c • ((1 / (p : ℝ)) • (F * Fᴴ)) = ((c / (p : ℝ)) • F) * Fᵀ := by
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, smul_smul, Matrix.smul_mul]
    congr 1; ring
  have hR : c • ((1 / (p : ℝ)) • (Fᵀ * F)) = Fᵀ * ((c / (p : ℝ)) • F) := by
    rw [smul_smul, Matrix.mul_smul]
    congr 1; ring
  rw [hL, hR]
  exact Matrix.det_one_add_mul_comm _ _

private lemma prod_rpow_of_nonneg {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (z : ℝ) :
    ∏ i ∈ s, (f i) ^ z = (∏ i ∈ s, f i) ^ z := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hfa : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
    have hfs : ∀ i ∈ s, 0 ≤ f i := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    rw [Finset.prod_insert ha, Finset.prod_insert ha, ih hfs,
      Real.mul_rpow hfa (Finset.prod_nonneg hfs)]

/-- 1D completed-square Gaussian integral `∫ exp(-(κ/2) u² + β u) du = √(2π/κ) exp(β²/(2κ))`
for `κ > 0`. -/
theorem integral_exp_neg_half_mul_sq_add_mul {κ β : ℝ} (hκ : 0 < κ) :
    ∫ u : ℝ, Real.exp (-(κ / 2) * u ^ 2 + β * u) =
      Real.sqrt (2 * Real.pi / κ) * Real.exp (β ^ 2 / (2 * κ)) := by
  let v : ℝ≥0 := ⟨κ⁻¹, (inv_pos.mpr hκ).le⟩
  have hv_ne : v ≠ 0 := fun h ↦ (inv_pos.mpr hκ).ne' (congrArg NNReal.toReal h)
  have hpoint : ∀ u : ℝ, Real.exp (-(κ / 2) * u ^ 2 + β * u) =
      (Real.sqrt (2 * Real.pi / κ) * Real.exp (β ^ 2 / (2 * κ))) *
        ProbabilityTheory.gaussianPDFReal (β / κ) v u := fun u ↦ by
    simp only [ProbabilityTheory.gaussianPDFReal_def]
    have hv_coe : (v : ℝ) = κ⁻¹ := rfl
    rw [hv_coe, show 2 * Real.pi * κ⁻¹ = 2 * Real.pi / κ by ring]
    have hsqrt_ne : Real.sqrt (2 * Real.pi / κ) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    have hexp : -(κ / 2) * u ^ 2 + β * u =
        β ^ 2 / (2 * κ) + (-(u - β / κ) ^ 2 / (2 * κ⁻¹)) := by
      field_simp [hκ.ne']; ring
    rw [hexp, Real.exp_add]
    field_simp [hsqrt_ne]
  simp_rw [hpoint]
  rw [integral_const_mul, ProbabilityTheory.integral_gaussianPDFReal_eq_one (β / κ) hv_ne,
    mul_one]

private lemma woodbury_inv_sampleCovariance {d p : ℕ} (F : Matrix (Fin d) (Fin p) ℝ)
    {c : ℝ} (hc : 0 ≤ c) :
    (1 + c • Matrix.sampleCovariance F)⁻¹ =
      1 - (c / (p : ℝ)) • (F * (1 + c • ((1 / (p : ℝ)) • (Fᵀ * F)))⁻¹ * Fᵀ) := by
  let B : Matrix (Fin p) (Fin p) ℝ := (1 / (p : ℝ)) • (Fᵀ * F)
  let A : Matrix (Fin p) (Fin p) ℝ := 1 + c • B
  let M : Matrix (Fin d) (Fin d) ℝ := 1 + c • Matrix.sampleCovariance F
  have hB_psd : B.PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      (Matrix.posSemidef_conjTranspose_mul_self F).smul (by positivity : (0 : ℝ) ≤ 1 / p)
  have hA_unit : IsUnit A.det :=
    (Matrix.PosDef.one.add_posSemidef (hB_psd.smul hc)).det_pos.ne'.isUnit
  have hM_unit : IsUnit M.det := (posDef_one_add_smul_sampleCovariance F hc).det_pos.ne'.isUnit
  let N : Matrix (Fin d) (Fin d) ℝ := 1 - (c / (p : ℝ)) • (F * A⁻¹ * Fᵀ)
  have hMN : M * N = 1 := by
    have hMc : M = 1 + (c / (p : ℝ)) • (F * Fᵀ) := by
      dsimp only [M]; rw [Matrix.sampleCovariance_def, Fintype.card_fin,
        Matrix.conjTranspose_eq_transpose_of_trivial, smul_smul]; congr 2; ring
    have hFF : (c / (p : ℝ)) • (Fᵀ * F) = c • B := by
      dsimp only [B]; rw [smul_smul]; congr 1; ring
    rw [hMc]; dsimp only [N]
    rw [Matrix.mul_sub, Matrix.mul_one, Matrix.add_mul, Matrix.one_mul, Matrix.mul_smul,
      Matrix.smul_mul, smul_smul, add_sub_assoc, add_eq_left, sub_eq_zero, ← smul_smul, ← smul_add]
    have hmid : F * A⁻¹ * Fᵀ + (c / (p : ℝ)) • ((F * Fᵀ) * (F * A⁻¹ * Fᵀ)) =
        F * ((1 + c • B) * A⁻¹) * Fᵀ := by
      rw [Matrix.add_mul, Matrix.one_mul, Matrix.mul_add, Matrix.add_mul, ← hFF]
      simp only [Matrix.mul_assoc, Matrix.smul_mul, Matrix.mul_smul]
    rw [hmid]
    change (c / (p : ℝ)) • (F * Fᵀ) = (c / (p : ℝ)) • (F * (A * A⁻¹) * Fᵀ)
    rw [Matrix.mul_nonsing_inv A hA_unit, Matrix.mul_one]
  calc M⁻¹ = M⁻¹ * (M * N) := by rw [hMN, Matrix.mul_one]
    _ = N := by rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul M hM_unit, Matrix.one_mul]

private lemma inv_toEuclideanLin_hermitian_eigenvector {p : ℕ}
    {B : Matrix (Fin p) (Fin p) ℝ} (hB : B.IsHermitian) {c : ℝ} (hc : 0 ≤ c)
    (hB_psd : B.PosSemidef) (w : EuclideanSpace ℝ (Fin p)) :
    ⟪w, (1 + c • B)⁻¹.toEuclideanLin w⟫ =
      ∑ i : Fin p, (1 + c * hB.eigenvalues i)⁻¹ * ⟪w, hB.eigenvectorBasis i⟫ ^ 2 := by
  let A : Matrix (Fin p) (Fin p) ℝ := 1 + c • B
  have hA_unit : IsUnit A.det :=
    (Matrix.PosDef.one.add_posSemidef (hB_psd.smul hc)).det_pos.ne'.isUnit
  let u : EuclideanSpace ℝ (Fin p) :=
    ∑ i : Fin p, ((1 + c * hB.eigenvalues i)⁻¹ * ⟪hB.eigenvectorBasis i, w⟫) •
      hB.eigenvectorBasis i
  have hAu : A.toEuclideanLin u = w := by
    dsimp only [A, u]; rw [map_sum]
    have hterm : ∀ i : Fin p, (1 + c • B).toEuclideanLin
        (((1 + c * hB.eigenvalues i)⁻¹ * ⟪hB.eigenvectorBasis i, w⟫) • hB.eigenvectorBasis i) =
        ⟪hB.eigenvectorBasis i, w⟫ • hB.eigenvectorBasis i := fun i ↦ by
      rw [map_smul, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
        Matrix.toLpLin_one, LinearMap.id_apply, hB.toEuclideanLin_eigenvectorBasis]
      simp only [RCLike.ofReal_real_eq_id, id_eq]
      conv_lhs => arg 2; arg 1; rw [← one_smul ℝ (hB.eigenvectorBasis i)]
      rw [smul_smul, ← add_smul, smul_smul]
      have hpos : 0 < 1 + c * hB.eigenvalues i :=
        by linarith [mul_nonneg hc (hB_psd.eigenvalues_nonneg i)]
      rw [show ((1 + c * hB.eigenvalues i)⁻¹ * ⟪hB.eigenvectorBasis i, w⟫) *
        (1 + c * hB.eigenvalues i) = ⟪hB.eigenvectorBasis i, w⟫ by field_simp [hpos.ne']]
    simp_rw [hterm, hB.eigenvectorBasis.sum_repr']
  have hinv_u : A⁻¹.toEuclideanLin w = u := by
    calc A⁻¹.toEuclideanLin w = A⁻¹.toEuclideanLin (A.toEuclideanLin u) := by rw [hAu]
      _ = (A⁻¹ * A).toEuclideanLin u := by rw [Matrix.toLpLin_mul_same]; rfl
      _ = u := by rw [Matrix.nonsing_inv_mul A hA_unit, Matrix.toLpLin_one, LinearMap.id_apply]
  rw [hinv_u]; dsimp only [u]; rw [inner_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [inner_smul_right, real_inner_comm (hB.eigenvectorBasis i) w, sq]; ring

/-- **Exact Gaussian integral identity for `φ = id`**: for `t > 0`, `ρ > 0`, `p > 0`, the forward
component density `P_t^+(x)` coincides everywhere on `ℝ^d` with the multivariate Gaussian density
`multivariateGaussianPDFReal (linearForwardMean F μ t) (linearForwardCov F ρ t) (toLp 2 x)`. -/
theorem forwardComponentDensity_id_eq_multivariateGaussianPDFReal {d p : ℕ}
    (F : Matrix (Fin d) (Fin p) ℝ) {ρ : ℝ} (hρ : 0 < ρ) (μ : Fin p → ℝ) {t : ℝ} (ht : 0 < t)
    (hp : 0 < p) (x : Fin d → ℝ) :
    forwardComponentDensity F id ρ μ t x =
      TauCeti.Probability.multivariateGaussianPDFReal
        (linearForwardMean F μ t) (linearForwardCov F ρ t) (WithLp.toLp 2 x) := by
  have hh : 0 < ouNoiseVar t := ouNoiseVar_pos ht
  have ha : 0 < ouSignalScale t := ouSignalScale_pos t
  have hη : 0 ≤ ouSnr t * ρ := by
    rw [ouSnr_def]; exact mul_nonneg (div_nonneg (sq_nonneg _) hh.le) hρ.le
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp
  have hsqrtp_sq : Real.sqrt (p : ℝ) ^ 2 = p := Real.sq_sqrt hp_pos.le
  let a := ouSignalScale t; let h := ouNoiseVar t; let η := ouSnr t
  let y : Fin d → ℝ := fun j ↦ x j - a * (F.mulVec μ j / Real.sqrt p)
  let yVec : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 x - linearForwardMean F μ t
  have hyVec : ∀ j : Fin d, yVec j = y j := fun j ↦ by simp [yVec, y, a]
  let B : Matrix (Fin p) (Fin p) ℝ := (1 / (p : ℝ)) • (Fᵀ * F)
  have hB_psd : B.PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      (Matrix.posSemidef_conjTranspose_mul_self F).smul (by positivity : (0 : ℝ) ≤ 1 / p)
  have hB : B.IsHermitian := hB_psd.isHermitian
  let w : EuclideanSpace ℝ (Fin p) := WithLp.toLp 2 fun k ↦ Fᵀ.mulVec y k / Real.sqrt p
  have htrans :
      forwardComponentDensity F id ρ μ t x =
        ((2 * Real.pi * h) ^ (-(d : ℝ) / 2) * Real.exp (-((∑ j : Fin d, y j ^ 2) / (2 * h)))) *
          (2 * Real.pi * ρ) ^ (-(p : ℝ) / 2) *
          ∫ ξ : Fin p → ℝ, Real.exp (-((∑ i : Fin p, ξ i ^ 2) / (2 * ρ)) +
            (a / h) * (∑ j : Fin d, y j * (F.mulVec ξ j / Real.sqrt p)) -
            (a ^ 2 / (2 * h)) * (∑ j : Fin d, (F.mulVec ξ j / Real.sqrt p) ^ 2)) := by
    rw [forwardComponentDensity_def, ← integral_add_right_eq_self _ μ]
    have hpt : ∀ ξ : Fin p → ℝ,
        latentComponentDensity ρ μ (ξ + μ) *
          gaussianVecDensity (fun j ↦ ouSignalScale t * manifoldEmbed F id (ξ + μ) j)
            (ouNoiseVar t) x =
        ((2 * Real.pi * h) ^ (-(d : ℝ) / 2) * Real.exp (-((∑ j : Fin d, y j ^ 2) / (2 * h)))) *
          (2 * Real.pi * ρ) ^ (-(p : ℝ) / 2) *
          Real.exp (-((∑ i : Fin p, ξ i ^ 2) / (2 * ρ)) +
            (a / h) * (∑ j : Fin d, y j * (F.mulVec ξ j / Real.sqrt p)) -
            (a ^ 2 / (2 * h)) * (∑ j : Fin d, (F.mulVec ξ j / Real.sqrt p) ^ 2)) := fun ξ ↦ by
      rw [latentComponentDensity_def, gaussianVecDensity_def, gaussianVecDensity_def]
      simp_rw [show ∀ i : Fin p, (ξ + μ) i - μ i = ξ i from fun i ↦ by simp,
        manifoldEmbed_apply, id_eq]
      have hmul : ∀ j : Fin d,
          x j - a * (F.mulVec (ξ + μ) j / Real.sqrt p) =
            y j - a * (F.mulVec ξ j / Real.sqrt p) := fun j ↦ by
        rw [Matrix.mulVec_add]; dsimp only [y, a]; simp only [Pi.add_apply]; ring
      have hsq : ∑ j : Fin d, (x j - a * (F.mulVec (ξ + μ) j / Real.sqrt p)) ^ 2 =
          (∑ j : Fin d, y j ^ 2) - 2 * a * (∑ j : Fin d, y j * (F.mulVec ξ j / Real.sqrt p)) +
            a ^ 2 * (∑ j : Fin d, (F.mulVec ξ j / Real.sqrt p) ^ 2) := by
        simp_rw [hmul, sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum]
        congr 1
        · congr 1; exact Finset.sum_congr rfl fun j _ ↦ by ring
        · exact Finset.sum_congr rfl fun j _ ↦ by ring
      change (2 * Real.pi * ρ) ^ (-(p : ℝ) / 2) * Real.exp (-((∑ i : Fin p, ξ i ^ 2) / (2 * ρ))) *
          ((2 * Real.pi * h) ^ (-(d : ℝ) / 2) *
            Real.exp (-((∑ j : Fin d, (x j - a * (F.mulVec (ξ + μ) j / Real.sqrt p)) ^ 2) /
              (2 * h)))) = _
      rw [hsq]
      calc (2 * Real.pi * ρ) ^ (-(p : ℝ) / 2) * Real.exp (-((∑ i : Fin p, ξ i ^ 2) / (2 * ρ))) *
              ((2 * Real.pi * h) ^ (-(d : ℝ) / 2) *
                Real.exp (-(((∑ j : Fin d, y j ^ 2) -
                  2 * a * (∑ j : Fin d, y j * (F.mulVec ξ j / Real.sqrt p)) +
                  a ^ 2 * (∑ j : Fin d, (F.mulVec ξ j / Real.sqrt p) ^ 2)) / (2 * h))))
          = ((2 * Real.pi * h) ^ (-(d : ℝ) / 2) * (2 * Real.pi * ρ) ^ (-(p : ℝ) / 2)) *
              (Real.exp (-((∑ i : Fin p, ξ i ^ 2) / (2 * ρ))) *
                Real.exp (-(((∑ j : Fin d, y j ^ 2) -
                  2 * a * (∑ j : Fin d, y j * (F.mulVec ξ j / Real.sqrt p)) +
                  a ^ 2 * (∑ j : Fin d, (F.mulVec ξ j / Real.sqrt p) ^ 2)) / (2 * h)))) := by ring
        _ = ((2 * Real.pi * h) ^ (-(d : ℝ) / 2) * (2 * Real.pi * ρ) ^ (-(p : ℝ) / 2)) *
              (Real.exp (-((∑ j : Fin d, y j ^ 2) / (2 * h))) *
                Real.exp (-((∑ i : Fin p, ξ i ^ 2) / (2 * ρ)) +
                  (a / h) * (∑ j : Fin d, y j * (F.mulVec ξ j / Real.sqrt p)) -
                  (a ^ 2 / (2 * h)) * (∑ j : Fin d, (F.mulVec ξ j / Real.sqrt p) ^ 2))) := by
            rw [← Real.exp_add, ← Real.exp_add]; congr 2; field_simp [hh.ne']; ring
        _ = _ := by ring
    simp_rw [hpt, integral_const_mul]
  let e1 : (Fin p → ℝ) ≃ᵐ EuclideanSpace ℝ (Fin p) := MeasurableEquiv.toLp 2 (Fin p → ℝ)
  let e2m : EuclideanSpace ℝ (Fin p) ≃ᵐ EuclideanSpace ℝ (Fin p) :=
    hB.eigenvectorBasis.repr.toHomeomorph.toMeasurableEquiv
  have hm1 : MeasurePreserving e1 volume volume :=
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin p)).symm
  have hm2 : MeasurePreserving e2m.symm volume volume :=
    hB.eigenvectorBasis.repr.symm.measurePreserving
  have hcomp_int :
      ∫ ξ : Fin p → ℝ, Real.exp (-((∑ i : Fin p, ξ i ^ 2) / (2 * ρ)) +
          (a / h) * (∑ j : Fin d, y j * (F.mulVec ξ j / Real.sqrt p)) -
          (a ^ 2 / (2 * h)) * (∑ j : Fin d, (F.mulVec ξ j / Real.sqrt p) ^ 2)) =
      ∏ i : Fin p, (Real.sqrt (2 * Real.pi / (ρ⁻¹ + η * hB.eigenvalues i)) *
        Real.exp (((a / h) * ⟪w, hB.eigenvectorBasis i⟫) ^ 2 /
          (2 * (ρ⁻¹ + η * hB.eigenvalues i)))) := by
    let G : EuclideanSpace ℝ (Fin p) → ℝ := fun u ↦
      Real.exp (-((∑ i : Fin p, u i ^ 2) / (2 * ρ)) +
        (a / h) * (∑ j : Fin d, y j * (F.mulVec u.ofLp j / Real.sqrt p)) -
        (a ^ 2 / (2 * h)) * (∑ j : Fin d, (F.mulVec u.ofLp j / Real.sqrt p) ^ 2))
    have hG2 : (∫ c : Fin p → ℝ, G (e2m.symm (e1 c))) = ∫ u : EuclideanSpace ℝ (Fin p), G u := by
      rw [hm1.integral_comp' (fun c : EuclideanSpace ℝ (Fin p) ↦ G (e2m.symm c)),
        hm2.integral_comp' G]
    change (∫ ξ : Fin p → ℝ, G (e1 ξ)) = _; rw [hm1.integral_comp' G, ← hG2]
    have hGc : ∀ c : Fin p → ℝ, G (e2m.symm (e1 c)) =
        ∏ i : Fin p, Real.exp (-((ρ⁻¹ + η * hB.eigenvalues i) / 2) * c i ^ 2 +
          ((a / h) * ⟪w, hB.eigenvectorBasis i⟫) * c i) := fun c ↦ by
      let u : EuclideanSpace ℝ (Fin p) := e2m.symm (e1 c)
      have hu_sum : u = ∑ i : Fin p, c i • hB.eigenvectorBasis i := by
        rw [← hB.eigenvectorBasis.sum_repr' u]
        exact Finset.sum_congr rfl fun i _ ↦ by
          rw [← hB.eigenvectorBasis.repr_apply_apply u i]; simp [u, e2m, e1]
      have hnorm : ∑ i : Fin p, u i ^ 2 = ∑ i : Fin p, c i ^ 2 := by
        rw [← EuclideanSpace.real_norm_sq_eq,
          show ‖u‖ = ‖e1 c‖ from hB.eigenvectorBasis.repr.symm.norm_map (e1 c),
          ← EuclideanSpace.real_norm_sq_eq]; rfl
      have hquad : ∑ j : Fin d, (F.mulVec u.ofLp j / Real.sqrt p) ^ 2 =
          ∑ i : Fin p, hB.eigenvalues i * c i ^ 2 := by
        have hdot : ∑ j : Fin d, (F.mulVec u.ofLp j / Real.sqrt p) ^ 2 =
            ⟪u, B.toEuclideanLin u⟫ := by
          have h1 : ∑ j : Fin d, (F.mulVec u.ofLp j / Real.sqrt p) ^ 2 =
              (1 / (p : ℝ)) * ∑ j : Fin d, F.mulVec u.ofLp j * F.mulVec u.ofLp j := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun j _ ↦ by rw [div_pow, hsqrtp_sq]; ring
          have h2 : ∑ j : Fin d, F.mulVec u.ofLp j * F.mulVec u.ofLp j =
              u.ofLp ⬝ᵥ (Fᵀ * F).mulVec u.ofLp := by
            simp only [dotProduct, Matrix.mulVec, Matrix.mul_apply, Matrix.transpose_apply,
              Finset.mul_sum, Finset.sum_mul]
            rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
          rw [h1, h2]
          simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply, B,
            Matrix.smul_mulVec, smul_eq_mul, Pi.smul_apply, Finset.mul_sum, dotProduct]
          exact Finset.sum_congr rfl fun k _ ↦ by ring
        rw [hdot, hu_sum]
        simpa [Real.norm_eq_abs, sq_abs] using hB.inner_toEuclideanLin_sum_smul_eigenvectorBasis c
      have hlin : ∑ j : Fin d, y j * (F.mulVec u.ofLp j / Real.sqrt p) =
          ∑ i : Fin p, ⟪w, hB.eigenvectorBasis i⟫ * c i := by
        have hinner : ∑ j : Fin d, y j * (F.mulVec u.ofLp j / Real.sqrt p) = ⟪w, u⟫ := by
          simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, w, Matrix.mulVec,
            Matrix.transpose_apply, dotProduct, Finset.mul_sum, Finset.sum_div]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
        rw [hinner, hu_sum, inner_sum]
        exact Finset.sum_congr rfl fun i _ ↦ by rw [inner_smul_right]; ring
      dsimp only [G]; rw [hnorm, hquad, hlin, ← Real.exp_sum]; congr 1
      rw [Finset.sum_div, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_neg_distrib,
        ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      dsimp only [η]; rw [ouSnr_def]
      change -(c i ^ 2 / (2 * ρ)) + a / h * (⟪w, hB.eigenvectorBasis i⟫ * c i) -
          a ^ 2 / (2 * h) * (hB.eigenvalues i * c i ^ 2) =
        -((ρ⁻¹ + a ^ 2 / h * hB.eigenvalues i) / 2) * c i ^ 2 +
          (a / h * ⟪w, hB.eigenvectorBasis i⟫) * c i
      field_simp [hρ.ne', hh.ne']; ring
    simp_rw [hGc]
    rw [MeasureTheory.integral_fintype_prod_volume_eq_prod
      (fun i (z : ℝ) ↦ Real.exp (-((ρ⁻¹ + η * hB.eigenvalues i) / 2) * z ^ 2 +
        ((a / h) * ⟪w, hB.eigenvectorBasis i⟫) * z))]
    exact Finset.prod_congr rfl fun i _ ↦ integral_exp_neg_half_mul_sq_add_mul
      (add_pos_of_pos_of_nonneg (inv_pos.mpr hρ)
        (mul_nonneg (div_nonneg (sq_nonneg a) hh.le) (hB_psd.eigenvalues_nonneg i)))
  rw [htrans, hcomp_int, Finset.prod_mul_distrib]
  have hdet_factor :
      (2 * Real.pi * h) ^ (-(d : ℝ) / 2) * (2 * Real.pi * ρ) ^ (-(p : ℝ) / 2) *
          ∏ i : Fin p, Real.sqrt (2 * Real.pi / (ρ⁻¹ + η * hB.eigenvalues i)) =
        (2 * Real.pi) ^ (-(d : ℝ) / 2) * (linearForwardCov F ρ t).det ^ (-(1 : ℝ) / 2) := by
    have hpre_p : (2 * Real.pi * ρ) ^ (-(p : ℝ) / 2) =
        ∏ _i : Fin p, (Real.sqrt (2 * Real.pi * ρ))⁻¹ := by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, Real.sqrt_eq_rpow,
        ← Real.rpow_neg (by positivity), ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      congr 1; ring
    have hterm_prod :
        ∏ i : Fin p, (Real.sqrt (2 * Real.pi * ρ))⁻¹ *
            Real.sqrt (2 * Real.pi / (ρ⁻¹ + η * hB.eigenvalues i)) =
          ∏ i : Fin p, (1 + η * ρ * hB.eigenvalues i) ^ (-(1 : ℝ) / 2) := by
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      have hpos : 0 < 1 + η * ρ * hB.eigenvalues i :=
        by linarith [mul_nonneg hη (hB_psd.eigenvalues_nonneg i)]
      rw [show 2 * Real.pi / (ρ⁻¹ + η * hB.eigenvalues i) =
            (2 * Real.pi * ρ) * (1 + η * ρ * hB.eigenvalues i)⁻¹ by field_simp [hρ.ne', hpos.ne'],
        Real.sqrt_mul (by positivity) (1 + η * ρ * hB.eigenvalues i)⁻¹, Real.sqrt_inv,
        ← mul_assoc, inv_mul_cancel₀ (Real.sqrt_pos.mpr (by positivity)).ne', one_mul,
        Real.sqrt_eq_rpow, ← Real.rpow_neg hpos.le]; congr 1; ring
    have hdet_B : ∏ i : Fin p, (1 + η * ρ * hB.eigenvalues i) =
        (1 + (η * ρ) • Matrix.sampleCovariance F).det := by
      have hdet1 := hB.det_one_sub_smul (-(η * ρ)); rw [neg_smul, sub_neg_eq_add] at hdet1
      simp only [RCLike.ofReal_real_eq_id, id_eq, neg_mul, sub_neg_eq_add] at hdet1
      rw [← hdet1, det_one_add_smul_sampleCovariance_eq_companion F (η * ρ)]
    have hdet_pos : 0 < (1 + (η * ρ) • Matrix.sampleCovariance F).det :=
      (posDef_one_add_smul_sampleCovariance F hη).det_pos
    rw [mul_assoc, hpre_p, ← Finset.prod_mul_distrib, hterm_prod,
      prod_rpow_of_nonneg Finset.univ _ (fun i _ ↦
        by linarith [mul_nonneg hη (hB_psd.eigenvalues_nonneg i)]), hdet_B,
      det_linearForwardCov, Real.mul_rpow (by positivity) hdet_pos.le,
      Real.mul_rpow (by positivity) hh.le, ← Real.rpow_natCast h d, ← Real.rpow_mul hh.le,
      show (d : ℝ) * (-(1 : ℝ) / 2) = -(d : ℝ) / 2 by ring]; ring
  have hexp_factor :
      Real.exp (-((∑ j : Fin d, y j ^ 2) / (2 * h))) *
          ∏ i : Fin p, Real.exp (((a / h) * ⟪w, hB.eigenvectorBasis i⟫) ^ 2 /
            (2 * (ρ⁻¹ + η * hB.eigenvalues i))) =
        Real.exp (-⟪yVec, (linearForwardCov F ρ t)⁻¹.toEuclideanLin yVec⟫ / 2) := by
    rw [← Real.exp_sum, ← Real.exp_add]; congr 1
    have hinv_cov : (linearForwardCov F ρ t)⁻¹ =
        h⁻¹ • (1 + (η * ρ) • Matrix.sampleCovariance F)⁻¹ := by
      let M := 1 + (η * ρ) • Matrix.sampleCovariance F
      have hM_unit : IsUnit M.det := (posDef_one_add_smul_sampleCovariance F hη).det_pos.ne'.isUnit
      have hHM_unit : IsUnit (h • M).det := by
        rw [Matrix.det_smul, Fintype.card_fin]; exact (pow_ne_zero _ hh.ne').isUnit.mul hM_unit
      have hmul1 : (h • M) * (h⁻¹ • M⁻¹) = 1 := by
        rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hh.ne', one_smul,
          Matrix.mul_nonsing_inv M hM_unit]
      rw [linearForwardCov_def]
      calc (h • M)⁻¹ = (h • M)⁻¹ * ((h • M) * (h⁻¹ • M⁻¹)) := by rw [hmul1, Matrix.mul_one]
        _ = h⁻¹ • M⁻¹ := by
          rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul (h • M) hHM_unit, Matrix.one_mul]
    have hquad_y : ⟪yVec, (1 + (η * ρ) • Matrix.sampleCovariance F)⁻¹.toEuclideanLin yVec⟫ =
        (∑ j : Fin d, y j ^ 2) - (η * ρ) * ⟪w, (1 + (η * ρ) • B)⁻¹.toEuclideanLin w⟫ := by
      rw [woodbury_inv_sampleCovariance F hη]
      have hvec : (1 - (ouSnr t * ρ / (p : ℝ)) •
          (F * (1 + (ouSnr t * ρ) • B)⁻¹ * Fᵀ)).toEuclideanLin yVec =
        yVec - (η * ρ / (p : ℝ)) • (F * (1 + (η * ρ) • B)⁻¹ * Fᵀ).toEuclideanLin yVec := by
        ext j; simp [Matrix.toLpLin_apply, η]
      rw [hvec, inner_sub_right, inner_smul_right]
      have hnorm_y : ⟪yVec, yVec⟫ = ∑ j : Fin d, y j ^ 2 := by
        simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
        exact Finset.sum_congr rfl fun j _ ↦ by rw [hyVec j, sq]
      have hFy : Fᵀ.toEuclideanLin yVec = Real.sqrt p • w := by
        ext k; simp only [Matrix.toLpLin_apply, w, PiLp.smul_apply, smul_eq_mul,
          Matrix.mulVec, dotProduct]
        rw [mul_div_cancel₀ _ (Real.sqrt_pos.mpr hp_pos).ne']
        exact (Finset.sum_congr rfl fun j _ ↦ by rw [hyVec j]).symm
      have hF_quad : ⟪yVec, (F * (1 + (η * ρ) • B)⁻¹ * Fᵀ).toEuclideanLin yVec⟫ =
          (p : ℝ) * ⟪w, (1 + (η * ρ) • B)⁻¹.toEuclideanLin w⟫ := by
        calc ⟪yVec, (F * (1 + (η * ρ) • B)⁻¹ * Fᵀ).toEuclideanLin yVec⟫
            = ⟪yVec, F.toEuclideanLin (((1 + (η * ρ) • B)⁻¹).toEuclideanLin
                (Fᵀ.toEuclideanLin yVec))⟫ := by
              rw [Matrix.mul_assoc, Matrix.toLpLin_mul_same, Matrix.toLpLin_mul_same]; rfl
          _ = ⟪Fᵀ.toEuclideanLin yVec,
                ((1 + (η * ρ) • B)⁻¹).toEuclideanLin (Fᵀ.toEuclideanLin yVec)⟫ := by
              rw [← Matrix.conjTranspose_eq_transpose_of_trivial F,
                Matrix.toEuclideanLin_conjTranspose_eq_adjoint, ← LinearMap.adjoint_inner_left]
          _ = (p : ℝ) * ⟪w, (1 + (η * ρ) • B)⁻¹.toEuclideanLin w⟫ := by
              rw [hFy, map_smul, inner_smul_left, inner_smul_right, starRingEnd_apply,
                star_trivial, ← mul_assoc, ← sq, hsqrtp_sq]
      rw [hnorm_y, hF_quad]; field_simp [hp_pos.ne']
    rw [hinv_cov, map_smul, LinearMap.smul_apply, inner_smul_right, hquad_y,
      inv_toEuclideanLin_hermitian_eigenvector hB hη hB_psd w]
    have hsum_eq : ∑ i : Fin p, ((a / h) * ⟪w, hB.eigenvectorBasis i⟫) ^ 2 /
          (2 * (ρ⁻¹ + η * hB.eigenvalues i)) =
        (h⁻¹ * (η * ρ) / 2) *
          ∑ i : Fin p, (1 + η * ρ * hB.eigenvalues i)⁻¹ * ⟪w, hB.eigenvectorBasis i⟫ ^ 2 := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hpos : 0 < 1 + η * ρ * hB.eigenvalues i :=
        by linarith [mul_nonneg hη (hB_psd.eigenvalues_nonneg i)]
      dsimp only [a, h, η]; rw [ouSnr_def]
      have hden : ρ⁻¹ + ouSignalScale t ^ 2 / ouNoiseVar t * hB.eigenvalues i ≠ 0 :=
        (add_pos_of_pos_of_nonneg (inv_pos.mpr hρ)
          (mul_nonneg (div_nonneg (sq_nonneg _) hh.le) (hB_psd.eigenvalues_nonneg i))).ne'
      field_simp [hh.ne', hρ.ne', hpos.ne', hden]
    rw [hsum_eq]; ring
  rw [TauCeti.Probability.multivariateGaussianPDFReal_def]; simp only [Fintype.card_fin]
  calc (2 * Real.pi * h) ^ (-(d : ℝ) / 2) * Real.exp (-((∑ j : Fin d, y j ^ 2) / (2 * h))) *
        (2 * Real.pi * ρ) ^ (-(p : ℝ) / 2) *
        ((∏ i : Fin p, Real.sqrt (2 * Real.pi / (ρ⁻¹ + η * hB.eigenvalues i))) *
          ∏ i : Fin p, Real.exp (((a / h) * ⟪w, hB.eigenvectorBasis i⟫) ^ 2 /
            (2 * (ρ⁻¹ + η * hB.eigenvalues i))))
      = ((2 * Real.pi * h) ^ (-(d : ℝ) / 2) * (2 * Real.pi * ρ) ^ (-(p : ℝ) / 2) *
          ∏ i : Fin p, Real.sqrt (2 * Real.pi / (ρ⁻¹ + η * hB.eigenvalues i))) *
        (Real.exp (-((∑ j : Fin d, y j ^ 2) / (2 * h))) *
          ∏ i : Fin p, Real.exp (((a / h) * ⟪w, hB.eigenvectorBasis i⟫) ^ 2 /
            (2 * (ρ⁻¹ + η * hB.eigenvalues i)))) := by ring
    _ = _ := by rw [hdet_factor, hexp_factor]

end LinearForwardMarginal

/-! ### 2. Exact finite-`d` differential entropy and linear collapse condition -/

section LinearDifferentialEntropy

/-- Exact normalized differential entropy `(1/d) ∫ P_t^+(x) log P_t^+(x) dx` for a linear
activation `φ = id` (`main.tex:310–314`). -/
theorem integral_forwardComponentDensity_id_mul_log {d p : ℕ} (F : Matrix (Fin d) (Fin p) ℝ)
    {ρ : ℝ} (hρ : 0 < ρ) (μ : Fin p → ℝ) {t : ℝ} (ht : 0 < t) (hp : 0 < p) (hd : 0 < d) :
    (d : ℝ)⁻¹ * ∫ x : Fin d → ℝ,
        forwardComponentDensity F id ρ μ t x * Real.log (forwardComponentDensity F id ρ μ t x) =
      -(1 / 2 : ℝ) * Real.log (2 * Real.pi) - (1 / 2 : ℝ) * Real.log (ouNoiseVar t) -
        (2 * (d : ℝ))⁻¹ * Real.log (Matrix.det (1 + (ouSnr t * ρ) • Matrix.sampleCovariance F)) -
        (1 / 2 : ℝ) := by
  have hh : 0 < ouNoiseVar t := ouNoiseVar_pos ht
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  let m := linearForwardMean F μ t; let S := linearForwardCov F ρ t
  have hS_pd : S.PosDef := posDef_linearForwardCov F hρ ht
  have hdet_pos : 0 < S.det := hS_pd.det_pos
  have hM_det_pos : 0 < (1 + (ouSnr t * ρ) • Matrix.sampleCovariance F).det :=
    (posDef_one_add_smul_sampleCovariance F
      (mul_nonneg (div_nonneg (sq_nonneg _) hh.le) hρ.le)).det_pos
  let P := ProbabilityTheory.multivariateGaussian m S
  have hquad_exp : ∫ x, ⟪x - m, S⁻¹.toEuclideanLin (x - m)⟫ ∂P = d := by
    rw [InformationTheory.integral_inner_toEuclideanLin_sub_eq_trace_add
      IsGaussian.memLp_two_id hS_pd.inv.isHermitian m, integral_id_multivariateGaussian,
      TauCeti.Probability.covMatrix_multivariateGaussian m hS_pd.posSemidef, sub_self, map_zero,
      inner_zero_right, add_zero, Matrix.nonsing_inv_mul S hdet_pos.ne'.isUnit,
      Matrix.trace_one, Fintype.card_fin]
  have hquad_int : Integrable (fun x ↦ ⟪x - m, S⁻¹.toEuclideanLin (x - m)⟫) P :=
    InformationTheory.integrable_inner_toEuclideanLin_sub_of_memLp_two
      IsGaussian.memLp_two_id S⁻¹ m
  have hlog_pt : ∀ x : EuclideanSpace ℝ (Fin d),
      Real.log (TauCeti.Probability.multivariateGaussianPDFReal m S x) =
        (-(d : ℝ) / 2 * Real.log (2 * Real.pi) - (1 / 2 : ℝ) * Real.log S.det) -
          (1 / 2 : ℝ) * ⟪x - m, S⁻¹.toEuclideanLin (x - m)⟫ := fun x ↦ by
    rw [TauCeti.Probability.multivariateGaussianPDFReal_def]; simp only [Fintype.card_fin]
    rw [Real.log_mul (by positivity) (Real.exp_pos _).ne',
      Real.log_mul (by positivity) (Real.rpow_pos_of_pos hdet_pos _).ne',
      Real.log_rpow (by positivity), Real.log_rpow hdet_pos, Real.log_exp]; ring
  have hP_int : ∫ x : EuclideanSpace ℝ (Fin d),
      TauCeti.Probability.multivariateGaussianPDFReal m S x *
        Real.log (TauCeti.Probability.multivariateGaussianPDFReal m S x) =
      -(d : ℝ) / 2 * Real.log (2 * Real.pi) - (1 / 2 : ℝ) * Real.log S.det - (d : ℝ) / 2 := by
    have hwith : ∫ x : EuclideanSpace ℝ (Fin d),
          Real.log (TauCeti.Probability.multivariateGaussianPDFReal m S x) ∂P =
        ∫ x : EuclideanSpace ℝ (Fin d),
          TauCeti.Probability.multivariateGaussianPDFReal m S x *
            Real.log (TauCeti.Probability.multivariateGaussianPDFReal m S x) := by
      dsimp only [P]
      rw [TauCeti.Probability.multivariateGaussian_eq_withDensity hS_pd m,
        integral_withDensity_eq_integral_toReal_smul
          (TauCeti.Probability.measurable_multivariateGaussianPDF m S)
          (Eventually.of_forall (TauCeti.Probability.multivariateGaussianPDF_lt_top m S))]
      exact integral_congr_ae (Eventually.of_forall fun x ↦ by simp [smul_eq_mul])
    rw [← hwith]; simp_rw [hlog_pt]
    rw [integral_sub (integrable_const _) (hquad_int.const_mul _), integral_const,
      probReal_univ, one_smul, integral_const_mul, hquad_exp]; ring
  have heq_pi : (∫ x : Fin d → ℝ,
        forwardComponentDensity F id ρ μ t x *
          Real.log (forwardComponentDensity F id ρ μ t x)) =
      ∫ x : EuclideanSpace ℝ (Fin d),
        TauCeti.Probability.multivariateGaussianPDFReal m S x *
          Real.log (TauCeti.Probability.multivariateGaussianPDFReal m S x) := by
    simp_rw [forwardComponentDensity_id_eq_multivariateGaussianPDFReal F hρ μ ht hp,
      ← MeasurableEquiv.coe_toLp 2 (Fin d → ℝ)]
    exact (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d)).symm.integral_comp'
      (fun x : EuclideanSpace ℝ (Fin d) ↦
        TauCeti.Probability.multivariateGaussianPDFReal m S x *
          Real.log (TauCeti.Probability.multivariateGaussianPDFReal m S x))
  have hlog_det : Real.log S.det = (d : ℝ) * Real.log (ouNoiseVar t) +
      Real.log (Matrix.det (1 + (ouSnr t * ρ) • Matrix.sampleCovariance F)) := by
    dsimp only [S]
    rw [det_linearForwardCov, Real.log_mul (pow_pos hh d).ne' hM_det_pos.ne', Real.log_pow]
  rw [heq_pi, hP_int, hlog_det]; field_simp [hd_pos.ne']; ring

/-- Equivalence of the general collapse condition (`main.tex:267`) with the linear determinant
collapse condition (`\label{eq:collapsetimecondition_linear}`, `main.tex:315`). -/
theorem linearCollapseCondition_iff {d p : ℕ} (F : Matrix (Fin d) (Fin p) ℝ) {ρ : ℝ}
    (hρ : 0 < ρ) (μ : Fin p → ℝ) {t : ℝ} (ht : 0 < t) (hp : 0 < p) (hd : 0 < d) (α : ℝ) :
    α + (1 / 2 : ℝ) * Real.log (2 * Real.pi * ouNoiseVar t) +
        (d : ℝ)⁻¹ * ∫ x : Fin d → ℝ,
          forwardComponentDensity F id ρ μ t x * Real.log (forwardComponentDensity F id ρ μ t x) =
        -(1 / 2 : ℝ) ↔
      α - (2 * (d : ℝ))⁻¹ *
        Real.log (Matrix.det (1 + (ouSnr t * ρ) • Matrix.sampleCovariance F)) = 0 := by
  have hh : 0 < ouNoiseVar t := ouNoiseVar_pos ht
  rw [integral_forwardComponentDensity_id_mul_log F hρ μ ht hp hd,
    Real.log_mul (by positivity) hh.ne']
  constructor <;> intro h <;> linarith

end LinearDifferentialEntropy

/-! ### 3. Deterministic isometry (`Fᵀ F = p I_p`) -/

section DeterministicIsometry

/-- Closed-form collapse time `t_C = (1/2) log(1 + (exp(2 α / β) - 1)⁻¹)` for an isometric linear
manifold with `Fᵀ F = p I_p` (`\label{eqn:tc_linear_manifold}`, `main.tex:322`). -/
@[expose] def isometricCollapseTime (α β : ℝ) : ℝ :=
  (1 / 2 : ℝ) * Real.log (1 + (Real.exp (2 * α / β) - 1)⁻¹)

/-- Unfolding lemma for `isometricCollapseTime`. -/
theorem isometricCollapseTime_def (α β : ℝ) :
    isometricCollapseTime α β = (1 / 2 : ℝ) * Real.log (1 + (Real.exp (2 * α / β) - 1)⁻¹) :=
  rfl

/-- For `α > 0` and `β > 0`, `isometricCollapseTime α β > 0`. -/
theorem isometricCollapseTime_pos {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    0 < isometricCollapseTime α β := by
  rw [isometricCollapseTime_def]
  have hexp : 1 < Real.exp (2 * α / β) := Real.one_lt_exp_iff.mpr (by positivity)
  exact mul_pos (by norm_num) (Real.log_pos (by linarith [inv_pos.mpr (sub_pos.mpr hexp)]))

/-- Determinant of `I_d + c sampleCovariance F` when `F` has orthogonal columns of squared norm
`p` (`Fᵀ F = p I_p`). -/
theorem det_one_add_smul_sampleCovariance_of_isometric {d p : ℕ} {F : Matrix (Fin d) (Fin p) ℝ}
    (hp : 0 < p) (hF : Fᵀ * F = (p : ℝ) • 1) (c : ℝ) :
    Matrix.det (1 + c • Matrix.sampleCovariance F) = (1 + c) ^ p := by
  have hp_ne : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
  rw [det_one_add_smul_sampleCovariance_eq_companion, hF, smul_smul, smul_smul,
    show c * (1 / (p : ℝ)) * (p : ℝ) = c by field_simp [hp_ne], ← Matrix.diagonal_one,
    ← Matrix.diagonal_smul, Matrix.diagonal_add, Matrix.det_diagonal]
  simp [Finset.prod_const, Finset.card_univ]

/-- General-`ρ` isometric collapse time characterization (`Fᵀ F = p I_p`). -/
theorem isometricCollapseCondition_iff_of_pos {d p : ℕ} {F : Matrix (Fin d) (Fin p) ℝ}
    (hd : 0 < d) (hp : 0 < p) (hF : Fᵀ * F = (p : ℝ) • 1) {α ρ t : ℝ} (hα : 0 < α)
    (hρ : 0 < ρ) (ht : 0 < t) :
    α - (2 * (d : ℝ))⁻¹ *
        Real.log (Matrix.det (1 + (ouSnr t * ρ) • Matrix.sampleCovariance F)) = 0 ↔
      t = (1 / 2 : ℝ) * Real.log (1 + ρ * (Real.exp (2 * α / ((p : ℝ) / (d : ℝ))) - 1)⁻¹) := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp
  have hβ_pos : 0 < (p : ℝ) / (d : ℝ) := div_pos hp_pos hd_pos
  have hh : 0 < ouNoiseVar t := ouNoiseVar_pos ht
  have hη_pos : 0 < ouSnr t := by
    rw [ouSnr_def]; exact div_pos (sq_pos_of_pos (ouSignalScale_pos t)) hh
  have h1_pos : 0 < 1 + ouSnr t * ρ := by positivity
  rw [det_one_add_smul_sampleCovariance_of_isometric hp hF, Real.log_pow]
  have hlog_eq :
      α - (2 * (d : ℝ))⁻¹ * ((p : ℝ) * Real.log (1 + ouSnr t * ρ)) = 0 ↔
        Real.log (1 + ouSnr t * ρ) = 2 * α / ((p : ℝ) / (d : ℝ)) := by
    constructor <;> intro h
    · field_simp [hd_pos.ne', hp_pos.ne'] at h ⊢; linarith
    · rw [h]; field_simp [hd_pos.ne', hp_pos.ne']; ring
  rw [hlog_eq, ← Real.exp_eq_exp, Real.exp_log h1_pos, ouSnr_eq_inv_exp_sub_one ht]
  have hexp_gt : 1 < Real.exp (2 * α / ((p : ℝ) / (d : ℝ))) :=
    Real.one_lt_exp_iff.mpr (by positivity)
  have hexp_sub_ne : Real.exp (2 * α / ((p : ℝ) / (d : ℝ))) - 1 ≠ 0 := sub_ne_zero.mpr hexp_gt.ne'
  have hXt_ne : Real.exp (2 * t) - 1 ≠ 0 :=
    sub_ne_zero.mpr (Real.one_lt_exp_iff.mpr (by positivity)).ne'
  have hrhs_pos : 0 < 1 + ρ * (Real.exp (2 * α / ((p : ℝ) / (d : ℝ))) - 1)⁻¹ :=
    add_pos_of_pos_of_nonneg zero_lt_one
      (mul_nonneg hρ.le (inv_nonneg.mpr (sub_pos.mpr hexp_gt).le))
  calc 1 + (Real.exp (2 * t) - 1)⁻¹ * ρ = Real.exp (2 * α / ((p : ℝ) / (d : ℝ)))
      ↔ Real.exp (2 * t) - 1 = ρ * (Real.exp (2 * α / ((p : ℝ) / (d : ℝ))) - 1)⁻¹ := by
        constructor <;> intro h
        · have h' : (Real.exp (2 * t) - 1) * (Real.exp (2 * α / ((p : ℝ) / (d : ℝ))) - 1) = ρ := by
            have h1 : (Real.exp (2 * t) - 1)⁻¹ * ρ = Real.exp (2 * α / ((p : ℝ) / (d : ℝ))) - 1 :=
              by linarith
            rw [← h1]; field_simp [hXt_ne]
          rw [← h', mul_assoc, mul_inv_cancel₀ hexp_sub_ne, mul_one]
        · rw [h]; field_simp [hρ.ne', hexp_sub_ne]; ring
    _ ↔ Real.exp (2 * t) = 1 + ρ * (Real.exp (2 * α / ((p : ℝ) / (d : ℝ))) - 1)⁻¹ := by
        constructor <;> intro h <;> linarith
    _ ↔ 2 * t = Real.log (1 + ρ * (Real.exp (2 * α / ((p : ℝ) / (d : ℝ))) - 1)⁻¹) :=
        ⟨fun h ↦ by rw [← h, Real.log_exp], fun h ↦ by rw [h, Real.exp_log hrhs_pos]⟩
    _ ↔ t = (1 / 2 : ℝ) * Real.log (1 + ρ * (Real.exp (2 * α / ((p : ℝ) / (d : ℝ))) - 1)⁻¹) := by
        constructor <;> intro h <;> linarith

/-- Isometric collapse time formula at `ρ = 1` (`\label{eqn:tc_linear_manifold}`,
`main.tex:322`). -/
theorem isometricCollapseCondition_iff {d p : ℕ} {F : Matrix (Fin d) (Fin p) ℝ}
    (hd : 0 < d) (hp : 0 < p) (hF : Fᵀ * F = (p : ℝ) • 1) {α t : ℝ} (hα : 0 < α)
    (ht : 0 < t) :
    α - (2 * (d : ℝ))⁻¹ * Real.log (Matrix.det (1 + ouSnr t • Matrix.sampleCovariance F)) = 0 ↔
      t = isometricCollapseTime α ((p : ℝ) / (d : ℝ)) := by
  have h := isometricCollapseCondition_iff_of_pos hd hp hF hα zero_lt_one ht
  simpa only [mul_one, one_mul, isometricCollapseTime_def] using h

end DeterministicIsometry

end Papers.arxiv_2502_04339
