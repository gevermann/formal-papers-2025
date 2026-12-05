module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Tadashi Wadayama, "Mutual Information Estimation
via Score-to-Fisher Bridge for Nonlinear Gaussian Noise Channels", arXiv:2510.05496 (v3),
https://arxiv.org/abs/2510.05496. Original paper copyright (c) 2026 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.InformationTheory.KullbackLeibler.MutualInformation
public import PaperLib.Statistics.Bayesian.MeanSquareError
public import Papers.arxiv_2510_05496.MMSEAndDSM

import PaperLib.InformationTheory.KullbackLeibler.GreedyMixture
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.Analysis.SpecialFunctions.Log.MulLog

/-!
# General Multivariate de Bruijn Identity, MI–Fisher Relation, and Fisher Integral Representation

General `n`-dimensional (`EuclideanSpace ℝ (Fin n)`) formalization of de Bruijn's identity,
the mutual-information–Fisher relation, variance- and SNR-parameterized I–MMSE relations,
SNR scaling invariance, the random-variable mutual information bridge, Gaussian max-entropy
asymptotic vanishing, and Fisher/MMSE integral representations for arbitrary square-integrable
Borel probability measures `μ_X` (`[IsProbabilityMeasure μX]`, `MemLp id 2 μX`).

## Source correspondence

- Section I, Eq. (2) (`eq:bruijn-identity`), Section II-E, Eq. (14): `hasDerivAt_awgnDiffEntropy`.
- Section II-D, Eqs. (10)–(13): `hasDerivAt_awgnMutualInfo_eq_neg_mmse_div`,
  `hasDerivAt_awgnMutualInfoSNR`, `mutualInfoRV_smul_add_eq`, `mmseGiven_smul_add_eq`.
- Section III-A, Proposition 1, Eq. (20) (`eq:mi-fisher-relation`): `hasDerivAt_awgnMutualInfo`.
- Section I, Eq. (4) (`eq:fisher-integral-representation`), Section III-B, Eq. (24) (`int_rep`):
  `awgnMutualInfo_nonneg`, `awgnMutualInfo_le_trace_covMatrix_div`, `tendsto_awgnMutualInfo_atTop`,
  `awgnMutualInfo_eq_fisherIntegral`, `awgnMutualInfo_eq_mmseIntegral`,
  `awgnMutualInfo_eq_mutualInfoRV_toReal`, `mutualInfoRV_awgn_toReal_eq_fisherIntegral`.
-/

public section
noncomputable section

namespace Papers.arxiv_2510_05496

open Filter InformationTheory InnerProductSpace MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal RealInnerProductSpace Topology

/-! ### 1. Differential Entropy, Mutual Information, and Quadratic Log Bounds -/

section EntropyDefsAndLogBounds

/-- Multivariate AWGN output differential entropy `h(Y_t) = -∫ y, p_{Y_t}(y) log p_{Y_t}(y) dy`
for an input Borel measure `μ_X` on `EuclideanSpace ℝ (Fin n)` at noise variance `t`. -/
def awgnDiffEntropy {n : ℕ} (μX : Measure (EuclideanSpace ℝ (Fin n))) (t : ℝ) : ℝ :=
  shannonDiffEntropy (awgnMarginalPDF μX t)

theorem awgnDiffEntropy_def {n : ℕ} (μX : Measure (EuclideanSpace ℝ (Fin n))) :
    awgnDiffEntropy μX = fun t ↦ shannonDiffEntropy (awgnMarginalPDF μX t) := by rfl

@[simp, grind =]
theorem awgnDiffEntropy_apply {n : ℕ} (μX : Measure (EuclideanSpace ℝ (Fin n))) (t : ℝ) :
    awgnDiffEntropy μX t = shannonDiffEntropy (awgnMarginalPDF μX t) := by rfl

/-- Multivariate AWGN mutual information `I(X; Y_t) = h(Y_t) - h(Z_t)` for an input Borel measure
`μ_X` on `EuclideanSpace ℝ (Fin n)` at noise variance `t`. -/
def awgnMutualInfo {n : ℕ} (μX : Measure (EuclideanSpace ℝ (Fin n))) (t : ℝ) : ℝ :=
  awgnDiffEntropy μX t - shannonDiffEntropy (awgnNoisePDF n t)

theorem awgnMutualInfo_def {n : ℕ} (μX : Measure (EuclideanSpace ℝ (Fin n))) :
    awgnMutualInfo μX = fun t ↦ awgnDiffEntropy μX t - shannonDiffEntropy (awgnNoisePDF n t) := by
  rfl

@[simp, grind =]
theorem awgnMutualInfo_apply {n : ℕ} (μX : Measure (EuclideanSpace ℝ (Fin n))) (t : ℝ) :
    awgnMutualInfo μX t = awgnDiffEntropy μX t - shannonDiffEntropy (awgnNoisePDF n t) := by rfl

/-- SNR-parameterized multivariate AWGN mutual information `I(γ) = I(X; Y_{γ⁻¹})` for an input
Borel measure `μ_X` on `EuclideanSpace ℝ (Fin n)` at signal-to-noise ratio `γ`. -/
def awgnMutualInfoSNR {n : ℕ} (μX : Measure (EuclideanSpace ℝ (Fin n))) (γ : ℝ) : ℝ :=
  awgnMutualInfo μX γ⁻¹

theorem awgnMutualInfoSNR_def {n : ℕ} (μX : Measure (EuclideanSpace ℝ (Fin n))) :
    awgnMutualInfoSNR μX = fun γ ↦ awgnMutualInfo μX γ⁻¹ := by rfl

@[simp, grind =]
theorem awgnMutualInfoSNR_apply {n : ℕ} (μX : Measure (EuclideanSpace ℝ (Fin n))) (γ : ℝ) :
    awgnMutualInfoSNR μX γ = awgnMutualInfo μX γ⁻¹ := by rfl

private lemma abs_sub_le_add_of_nonneg {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : |a - b| ≤ a + b :=
  abs_le.mpr ⟨by linarith, by linarith⟩

private lemma norm_add_sq_le_two_mul_add {E : Type*} [NormedAddCommGroup E] (u v : E) :
    ‖u + v‖ ^ 2 ≤ 2 * ‖u‖ ^ 2 + 2 * ‖v‖ ^ 2 := by
  nlinarith [norm_add_le u v, norm_nonneg (u + v), norm_nonneg u, norm_nonneg v,
    sq_nonneg (‖u‖ - ‖v‖)]

private lemma norm_sub_sq_le_two_mul_add {E : Type*} [NormedAddCommGroup E] (u v : E) :
    ‖u - v‖ ^ 2 ≤ 2 * ‖u‖ ^ 2 + 2 * ‖v‖ ^ 2 := by
  simpa [sub_eq_add_neg, norm_neg] using norm_add_sq_le_two_mul_add u (-v)

private lemma coord_sq_le_norm_sq {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    v i ^ 2 ≤ ‖v‖ ^ 2 := by
  have h1 : |v i| ≤ ‖v‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le v i
  nlinarith [sq_abs (v i), abs_nonneg (v i), norm_nonneg v]

private lemma mul_exp_neg_le_one_aux (u : ℝ) : u * Real.exp (-u) ≤ 1 := by
  have h := mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp u] : u ≤ Real.exp u)
    (Real.exp_pos (-u)).le
  rwa [← Real.exp_add, add_neg_cancel, Real.exp_zero] at h

private lemma rpow_factor_aux {c x y : ℝ} (hc : 0 < c) (hx : 0 < x) :
    x ^ (-y) = c ^ y * (c * x) ^ (-y) := by
  rw [Real.mul_rpow hc.le hx.le, ← mul_assoc, ← Real.rpow_add hc, add_neg_cancel,
    Real.rpow_zero, one_mul]

private lemma isotropicGaussianPDF_le_of_le {n : ℕ} {a b s : ℝ}
    (ha : 0 < a) (has : a ≤ s) (hsb : s ≤ b) (z : EuclideanSpace ℝ (Fin n)) :
    isotropicGaussianPDF s z ≤ (b / a) ^ ((n : ℝ) / 2) * isotropicGaussianPDF b z := by
  have hs : 0 < s := ha.trans_le has; have hb : 0 < b := hs.trans_le hsb
  rw [isotropicGaussianPDF_apply hs, isotropicGaussianPDF_apply hb, finrank_euclideanSpace_fin]
  have hexp : Real.exp (-‖z‖ ^ 2 / (2 * s)) ≤ Real.exp (-‖z‖ ^ 2 / (2 * b)) :=
    Real.exp_le_exp.mpr <| by
      have hdiv := div_le_div_of_nonneg_left (sq_nonneg ‖z‖) (by positivity : 0 < 2 * s)
        (by linarith : 2 * s ≤ 2 * b)
      rw [neg_div, neg_div]; linarith
  have hpref : (2 * π * s) ^ (-(n : ℝ) / 2) ≤
      (b / a) ^ ((n : ℝ) / 2) * (2 * π * b) ^ (-(n : ℝ) / 2) := by
    rw [show -(n : ℝ) / 2 = -((n : ℝ) / 2) by ring]
    have h1 : (2 * π * s) ^ (-((n : ℝ) / 2)) ≤ (2 * π * a) ^ (-((n : ℝ) / 2)) := by
      rw [Real.rpow_neg (by positivity), Real.rpow_neg (by positivity)]
      exact inv_anti₀ (by positivity) (Real.rpow_le_rpow (by positivity)
        (by nlinarith [Real.pi_pos]) (by positivity))
    refine h1.trans_eq ?_
    rw [rpow_factor_aux (div_pos hb ha) (by positivity : 0 < 2 * π * a),
      show b / a * (2 * π * a) = 2 * π * b by field_simp [ha.ne']]
  rw [← mul_assoc]; exact mul_le_mul hpref hexp (Real.exp_pos _).le (by positivity)

private lemma one_add_norm_sq_sq_mul_isotropicGaussianPDF_le {n : ℕ} {b : ℝ} (hb : 0 < b)
    (z : EuclideanSpace ℝ (Fin n)) :
    (1 + ‖z‖ ^ 2) ^ 2 * isotropicGaussianPDF b z ≤
      (2 : ℝ) ^ ((n : ℝ) / 2) * (1 + 8 * b + 64 * b ^ 2) * isotropicGaussianPDF (2 * b) z := by
  have h2b : 0 < 2 * b := by positivity
  have hsplit_pdf : isotropicGaussianPDF b z =
      (2 : ℝ) ^ ((n : ℝ) / 2) * Real.exp (-‖z‖ ^ 2 / (4 * b)) *
        isotropicGaussianPDF (2 * b) z := by
    rw [isotropicGaussianPDF_apply hb, isotropicGaussianPDF_apply h2b, finrank_euclideanSpace_fin,
      show -(n : ℝ) / 2 = -((n : ℝ) / 2) by ring,
      rpow_factor_aux (c := 2) two_pos (by positivity : 0 < 2 * π * b),
      show 2 * (2 * π * b) = 2 * π * (2 * b) by ring,
      show Real.exp (-‖z‖ ^ 2 / (2 * b)) =
        Real.exp (-‖z‖ ^ 2 / (4 * b)) * Real.exp (-‖z‖ ^ 2 / (2 * (2 * b))) by
          rw [← Real.exp_add]; congr 1; field_simp [hb.ne']; ring]; ring
  have hpoly : (1 + ‖z‖ ^ 2) ^ 2 * Real.exp (-‖z‖ ^ 2 / (4 * b)) ≤ 1 + 8 * b + 64 * b ^ 2 := by
    have h0 : Real.exp (-‖z‖ ^ 2 / (4 * b)) ≤ 1 := Real.exp_le_one_iff.mpr
      (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity))
    have h1 : ‖z‖ ^ 2 * Real.exp (-‖z‖ ^ 2 / (4 * b)) ≤ 4 * b := by
      have hu := mul_exp_neg_le_one_aux (‖z‖ ^ 2 / (4 * b))
      rw [show ‖z‖ ^ 2 * Real.exp (-‖z‖ ^ 2 / (4 * b)) =
          4 * b * (‖z‖ ^ 2 / (4 * b) * Real.exp (-(‖z‖ ^ 2 / (4 * b)))) by
        rw [neg_div]; field_simp [hb.ne']]; nlinarith
    have h2 : ‖z‖ ^ 4 * Real.exp (-‖z‖ ^ 2 / (4 * b)) ≤ 64 * b ^ 2 := by
      have hu := mul_exp_neg_le_one_aux (‖z‖ ^ 2 / (8 * b))
      have hsq : (‖z‖ ^ 2 / (8 * b) * Real.exp (-(‖z‖ ^ 2 / (8 * b)))) ^ 2 ≤ 1 := by
        nlinarith [show 0 ≤ ‖z‖ ^ 2 / (8 * b) * Real.exp (-(‖z‖ ^ 2 / (8 * b))) by positivity]
      rw [show ‖z‖ ^ 4 * Real.exp (-‖z‖ ^ 2 / (4 * b)) =
          64 * b ^ 2 * (‖z‖ ^ 2 / (8 * b) * Real.exp (-(‖z‖ ^ 2 / (8 * b)))) ^ 2 by
        rw [mul_pow, ← Real.exp_nat_mul, show (2 : ℕ) * -(‖z‖ ^ 2 / (8 * b)) = -‖z‖ ^ 2 / (4 * b)
          by push_cast; field_simp [hb.ne']; ring]; field_simp [hb.ne']; ring]; nlinarith
    linarith [show (1 + ‖z‖ ^ 2) ^ 2 * Real.exp (-‖z‖ ^ 2 / (4 * b)) =
        Real.exp (-‖z‖ ^ 2 / (4 * b)) + 2 * (‖z‖ ^ 2 * Real.exp (-‖z‖ ^ 2 / (4 * b))) +
          ‖z‖ ^ 4 * Real.exp (-‖z‖ ^ 2 / (4 * b)) by ring]
  rw [hsplit_pdf]
  nlinarith [mul_nonneg (by positivity : 0 ≤ (2 : ℝ) ^ ((n : ℝ) / 2))
    (isotropicGaussianPDF_nonneg (2 * b) z)]

private lemma abs_quad_sub_const_mul_gaussian_le {n : ℕ} {b A B u : ℝ}
    (hb : 0 < b) (hA : 0 ≤ A) (hB : 0 ≤ B) (hu0 : 0 ≤ u) (z : EuclideanSpace ℝ (Fin n))
    (hu : u ≤ ‖z‖ ^ 2) :
    |A * u - B| * isotropicGaussianPDF b z ≤
      (2 * π * b) ^ (-(n : ℝ) / 2) * (2 * b * A + B) := by
  have habs : |A * u - B| ≤ A * ‖z‖ ^ 2 + B := by
    nlinarith [abs_sub_le_add_of_nonneg (mul_nonneg hA hu0) hB]
  calc |A * u - B| * isotropicGaussianPDF b z
      ≤ (A * ‖z‖ ^ 2 + B) * isotropicGaussianPDF b z :=
        mul_le_mul_of_nonneg_right habs (isotropicGaussianPDF_nonneg b z)
    _ = A * (‖z‖ ^ 2 * isotropicGaussianPDF b z) + B * isotropicGaussianPDF b z := by ring
    _ ≤ A * ((2 * π * b) ^ (-(n : ℝ) / 2) * (2 * b)) + B * (2 * π * b) ^ (-(n : ℝ) / 2) :=
        add_le_add (mul_le_mul_of_nonneg_left (norm_sq_mul_isotropicGaussianPDF_le hb z) hA)
          (mul_le_mul_of_nonneg_left
            (by simpa [finrank_euclideanSpace_fin] using isotropicGaussianPDF_le hb z) hB)
    _ = (2 * π * b) ^ (-(n : ℝ) / 2) * (2 * b * A + B) := by ring

private lemma continuous_gaussian_sub_prod {n : ℕ} (t : ℝ) :
    Continuous (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      isotropicGaussianPDF t (p.1 - p.2)) :=
  (contDiff_isotropicGaussianPDF t (k := ⊤)).continuous.comp (continuous_fst.sub continuous_snd)

private lemma integrable_one_add_norm_sq_mul_gaussian_x {n : ℕ}
    (μX : Measure (EuclideanSpace ℝ (Fin n))) [IsProbabilityMeasure μX]
    (hX : MemLp id 2 μX) {t : ℝ} (ht : 0 < t) (y : EuclideanSpace ℝ (Fin n)) :
    Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦
      (1 + ‖x‖ ^ 2) * isotropicGaussianPDF t (y - x)) μX := by
  have hcont : Continuous (fun x : EuclideanSpace ℝ (Fin n) ↦
      (1 + ‖x‖ ^ 2) * isotropicGaussianPDF t (y - x)) :=
    (continuous_const.add (continuous_id.norm.pow 2)).mul
      ((contDiff_isotropicGaussianPDF t (k := ⊤)).continuous.comp
        (continuous_const.sub continuous_id))
  refine (((integrable_const (1 : ℝ)).add
    ((memLp_two_iff_integrable_sq_norm aestronglyMeasurable_id).mp hX)).const_mul
      ((2 * π * t) ^ (-(n : ℝ) / 2))).mono' hcont.aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
  dsimp only [Pi.add_apply]
  rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (isotropicGaussianPDF_nonneg t _)), mul_comm]
  exact mul_le_mul_of_nonneg_right
    (by simpa [finrank_euclideanSpace_fin] using isotropicGaussianPDF_le ht (y - x)) (by positivity)

private lemma integrable_prod_one_add_norm_sq_mul_isotropicGaussianPDF {n : ℕ}
    (μX : Measure (EuclideanSpace ℝ (Fin n))) [IsProbabilityMeasure μX]
    (hX : MemLp id 2 μX) {t : ℝ} (ht : 0 < t) :
    Integrable (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      (1 + ‖p.2‖ ^ 2) * isotropicGaussianPDF t (p.1 - p.2)) (volume.prod μX) := by
  have hcont : Continuous (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      (1 + ‖p.2‖ ^ 2) * isotropicGaussianPDF t (p.1 - p.2)) :=
    (continuous_const.add (continuous_snd.norm.pow 2)).mul (continuous_gaussian_sub_prod t)
  refine (integrable_prod_iff' hcont.aestronglyMeasurable).mpr ⟨ae_of_all _ fun x ↦
    ((integrable_isotropicGaussianPDF t).comp_sub_right x).const_mul (1 + ‖x‖ ^ 2), ?_⟩
  rw [show (fun x : EuclideanSpace ℝ (Fin n) ↦
      ∫ y : EuclideanSpace ℝ (Fin n), ‖(1 + ‖x‖ ^ 2) * isotropicGaussianPDF t (y - x)‖) =
      fun x ↦ 1 + ‖x‖ ^ 2 from funext fun x ↦ by
    simp_rw [Real.norm_of_nonneg (mul_nonneg (by positivity : 0 ≤ 1 + ‖x‖ ^ 2)
      (isotropicGaussianPDF_nonneg t _))]
    rw [integral_const_mul, integral_sub_right_eq_self (isotropicGaussianPDF t) x,
      integral_isotropicGaussianPDF ht, mul_one]]
  exact (integrable_const (1 : ℝ)).add
    ((memLp_two_iff_integrable_sq_norm aestronglyMeasurable_id).mp hX)

private lemma integrable_dom_gaussian {n : ℕ}
    (μX : Measure (EuclideanSpace ℝ (Fin n))) [IsProbabilityMeasure μX]
    (hX : MemLp id 2 μX) {t : ℝ} (ht : 0 < t) :
    Integrable (fun y : EuclideanSpace ℝ (Fin n) ↦
      ∫ x, (1 + ‖x‖ ^ 2) * isotropicGaussianPDF t (y - x) ∂μX) volume :=
  (integrable_prod_one_add_norm_sq_mul_isotropicGaussianPDF μX hX ht).integral_prod_left

private lemma abs_mul_integral_le_dom {n : ℕ} (μX : Measure (EuclideanSpace ℝ (Fin n)))
    [IsProbabilityMeasure μX] (hX : MemLp id 2 μX) {b C1 C2 : ℝ} (hb : 0 < b)
    (hC1 : 0 ≤ C1) (hC2 : 0 ≤ C2) (y : EuclideanSpace ℝ (Fin n)) (g : ℝ)
    (k : EuclideanSpace ℝ (Fin n) → ℝ)
    (hg : |g| ≤ C1 * (1 + ‖y‖ ^ 2 / 2)) (hk_int : Integrable k μX)
    (hk : ∀ x, |k x| ≤ C2 * (1 + ‖y - x‖ ^ 2) * isotropicGaussianPDF b (y - x)) :
    |g * ∫ x, k x ∂μX| ≤
      (C1 * C2 * ((2 : ℝ) ^ ((n : ℝ) / 2) * (1 + 8 * b + 64 * b ^ 2))) *
        ∫ x, (1 + ‖x‖ ^ 2) * isotropicGaussianPDF (2 * b) (y - x) ∂μX := by
  set C0 : ℝ := (2 : ℝ) ^ ((n : ℝ) / 2) * (1 + 8 * b + 64 * b ^ 2)
  have hstep : |g * ∫ x, k x ∂μX| ≤ (C1 * (1 + ‖y‖ ^ 2 / 2)) * ∫ x, |k x| ∂μX := by
    rw [abs_mul]
    exact mul_le_mul hg (by simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm k)
      (abs_nonneg _) (by positivity)
  refine hstep.trans ?_
  rw [← integral_const_mul, ← integral_const_mul]
  refine integral_mono (hk_int.abs.const_mul _)
    ((integrable_one_add_norm_sq_mul_gaussian_x μX hX (by positivity : 0 < 2 * b) y).const_mul _)
    fun x ↦ ?_
  have hy_le : 1 + ‖y‖ ^ 2 / 2 ≤ (1 + ‖x‖ ^ 2) * (1 + ‖y - x‖ ^ 2) := by
    have htri : ‖y‖ ^ 2 ≤ 2 * ‖x‖ ^ 2 + 2 * ‖y - x‖ ^ 2 := by
      simpa [add_sub_cancel] using norm_add_sq_le_two_mul_add x (y - x)
    nlinarith [sq_nonneg ‖x‖, sq_nonneg ‖y - x‖]
  have h1 := mul_le_mul (mul_le_mul_of_nonneg_left hy_le hC1) (hk x) (abs_nonneg _) (by positivity)
  have h2 := one_add_norm_sq_sq_mul_isotropicGaussianPDF_le hb (y - x)
  nlinarith [mul_nonneg (mul_nonneg hC1 hC2) (by positivity : 0 ≤ 1 + ‖x‖ ^ 2)]

/-- Pointwise upper bound on `log p_{Y_t}(y)` for `t > 0`:
`log (awgnMarginalPDF μX t y) ≤ -(n / 2) * log (2πt)`. -/
theorem log_awgnMarginalPDF_le {n : ℕ} (μX : Measure (EuclideanSpace ℝ (Fin n)))
    [IsProbabilityMeasure μX] {t : ℝ} (ht : 0 < t) (y : EuclideanSpace ℝ (Fin n)) :
    Real.log (awgnMarginalPDF μX t y) ≤ (-(n : ℝ) / 2) * Real.log (2 * π * t) :=
  (Real.log_le_log (awgnMarginalPDF_pos μX ht y) (awgnMarginalPDF_le μX ht y)).trans_eq
    (Real.log_rpow (by positivity) _)

/-- Pointwise quadratic lower bound on `log p_{Y_t}(y)` via Jensen's inequality for `exp` (`t > 0`,
`MemLp id 2 μX`):
`-(n / 2) * log (2πt) - (‖y‖² + ∫ x, ‖x‖² ∂μ_X) / t ≤ log (awgnMarginalPDF μX t y)`. -/
theorem le_log_awgnMarginalPDF {n : ℕ} (μX : Measure (EuclideanSpace ℝ (Fin n)))
    [IsProbabilityMeasure μX] (hX : MemLp id 2 μX) {t : ℝ} (ht : 0 < t)
    (y : EuclideanSpace ℝ (Fin n)) :
    (-(n : ℝ) / 2) * Real.log (2 * π * t) - (‖y‖ ^ 2 + ∫ x, ‖x‖ ^ 2 ∂μX) / t ≤
      Real.log (awgnMarginalPDF μX t y) := by
  have hXsq : Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖x‖ ^ 2) μX :=
    (memLp_two_iff_integrable_sq_norm aestronglyMeasurable_id).mp hX
  have hsub_sq : Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖y - x‖ ^ 2) μX :=
    ((integrable_const (2 * ‖y‖ ^ 2)).add (hXsq.const_mul 2)).mono'
      ((continuous_const.sub continuous_id).norm.pow 2).aestronglyMeasurable (ae_of_all _ fun x ↦ by
        dsimp only [Pi.add_apply]; rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact norm_sub_sq_le_two_mul_add y x)
  let g : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ -‖y - x‖ ^ 2 / (2 * t)
  have hexp_int : Integrable (Real.exp ∘ g) μX := Integrable.of_bound
    (Real.continuous_exp.comp ((((continuous_const.sub continuous_id).norm.pow 2).neg).div_const
      _)).aestronglyMeasurable 1 (ae_of_all _ fun x ↦ by
      rw [Function.comp_apply, Real.norm_of_nonneg (Real.exp_pos _).le]
      exact Real.exp_le_one_iff.mpr
        (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)))
  have hjensen : Real.exp (∫ x, g x ∂μX) ≤ ∫ x, Real.exp (g x) ∂μX :=
    convexOn_exp.map_integral_le continuous_exp.continuousOn isClosed_univ
      (ae_of_all _ fun _ ↦ mem_univ _) ((hsub_sq.neg).div_const (2 * t)) hexp_int
  have hp_eq : awgnMarginalPDF μX t y = (2 * π * t) ^ (-(n : ℝ) / 2) * ∫ x, Real.exp (g x) ∂μX := by
    rw [awgnMarginalPDF_apply, ← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun x ↦ by
      dsimp only; rw [isotropicGaussianPDF_apply ht, finrank_euclideanSpace_fin])
  have hlog_p : Real.log (awgnMarginalPDF μX t y) =
      (-(n : ℝ) / 2) * Real.log (2 * π * t) + Real.log (∫ x, Real.exp (g x) ∂μX) := by
    rw [hp_eq, Real.log_mul (by positivity) (lt_of_lt_of_le (Real.exp_pos _) hjensen).ne',
      Real.log_rpow (by positivity)]
  have hlog_ge : ∫ x, g x ∂μX ≤ Real.log (∫ x, Real.exp (g x) ∂μX) := by
    rw [← Real.log_exp (∫ x, g x ∂μX)]; exact Real.log_le_log (Real.exp_pos _) hjensen
  have hmono : ∫ x, ‖y - x‖ ^ 2 ∂μX ≤ 2 * ‖y‖ ^ 2 + 2 * ∫ x, ‖x‖ ^ 2 ∂μX := by
    have h1 := integral_mono hsub_sq ((integrable_const (2 * ‖y‖ ^ 2)).add (hXsq.const_mul 2))
      (norm_sub_sq_le_two_mul_add y)
    simp only [Pi.add_apply] at h1
    rwa [integral_add (integrable_const _) (hXsq.const_mul 2), integral_const, probReal_univ,
      one_smul, integral_const_mul] at h1
  have hgeq : ∫ x, g x ∂μX = -((∫ x, ‖y - x‖ ^ 2 ∂μX) / (2 * t)) := by
    dsimp only [g]; rw [integral_div, integral_neg, neg_div]
  have hdiv : (∫ x, ‖y - x‖ ^ 2 ∂μX) / (2 * t) ≤ (‖y‖ ^ 2 + ∫ x, ‖x‖ ^ 2 ∂μX) / t := by
    have h1 := div_le_div_of_nonneg_right hmono (by positivity : (0 : ℝ) ≤ 2 * t)
    rwa [show (2 * ‖y‖ ^ 2 + 2 * ∫ x, ‖x‖ ^ 2 ∂μX) / (2 * t) =
        (‖y‖ ^ 2 + ∫ x, ‖x‖ ^ 2 ∂μX) / t by field_simp [ht.ne']] at h1
  linarith

/-- Quadratic absolute-value bound on `log p_{Y_t}(y)` for `t > 0` and `MemLp id 2 μX`. -/
theorem abs_log_awgnMarginalPDF_le {n : ℕ} (μX : Measure (EuclideanSpace ℝ (Fin n)))
    [IsProbabilityMeasure μX] (hX : MemLp id 2 μX) {t : ℝ} (ht : 0 < t)
    (y : EuclideanSpace ℝ (Fin n)) :
    |Real.log (awgnMarginalPDF μX t y)| ≤
      (n : ℝ) / 2 * |Real.log (2 * π * t)| + (‖y‖ ^ 2 + ∫ x, ‖x‖ ^ 2 ∂μX) / t := by
  have hup := log_awgnMarginalPDF_le μX ht y; have hlo := le_log_awgnMarginalPDF μX hX ht y
  have hnn : 0 ≤ (‖y‖ ^ 2 + ∫ x, ‖x‖ ^ 2 ∂μX) / t :=
    div_nonneg (add_nonneg (sq_nonneg _) (integral_nonneg fun _ ↦ sq_nonneg _)) ht.le
  have habs : |(-(n : ℝ) / 2) * Real.log (2 * π * t)| = (n : ℝ) / 2 * |Real.log (2 * π * t)| := by
    rw [abs_mul, neg_div, abs_neg, abs_of_nonneg (by positivity)]
  exact abs_le.mpr ⟨by linarith [neg_abs_le ((-(n : ℝ) / 2) * Real.log (2 * π * t))],
    by linarith [le_abs_self ((-(n : ℝ) / 2) * Real.log (2 * π * t))]⟩

private lemma abs_log_awgnMarginalPDF_add_le {n : ℕ} (μX : Measure (EuclideanSpace ℝ (Fin n)))
    [IsProbabilityMeasure μX] (hX : MemLp id 2 μX) {a b s : ℝ}
    (ha : 0 < a) (has : a ≤ s) (hsb : s ≤ b) (c : ℝ) (y : EuclideanSpace ℝ (Fin n)) :
    |Real.log (awgnMarginalPDF μX s y) + c| ≤
      max (|c| + (n : ℝ) / 2 * (|Real.log (2 * π * a)| + |Real.log (2 * π * b)|) +
        (∫ x, ‖x‖ ^ 2 ∂μX) / a) (2 / a) * (1 + ‖y‖ ^ 2 / 2) := by
  have hs : 0 < s := ha.trans_le has
  set M2 : ℝ := ∫ x, ‖x‖ ^ 2 ∂μX
  set C₀ : ℝ := |c| + (n : ℝ) / 2 * (|Real.log (2 * π * a)| + |Real.log (2 * π * b)|) + M2 / a
  have hlog_lo := Real.log_le_log (by positivity : 0 < 2 * π * a) (by nlinarith [Real.pi_pos] :
    2 * π * a ≤ 2 * π * s)
  have hlog_hi := Real.log_le_log (by positivity : 0 < 2 * π * s) (by nlinarith [Real.pi_pos] :
    2 * π * s ≤ 2 * π * b)
  have habs_logs : |Real.log (2 * π * s)| ≤ |Real.log (2 * π * a)| + |Real.log (2 * π * b)| :=
    abs_le.mpr ⟨by linarith [neg_abs_le (Real.log (2 * π * a)), abs_nonneg (Real.log (2 * π * b))],
      by linarith [le_abs_self (Real.log (2 * π * b)), abs_nonneg (Real.log (2 * π * a))]⟩
  have hdiv_le : (‖y‖ ^ 2 + M2) / s ≤ (‖y‖ ^ 2 + M2) / a := div_le_div_of_nonneg_left
    (add_nonneg (sq_nonneg _) (integral_nonneg fun _ ↦ sq_nonneg _)) ha has
  have htri : |Real.log (awgnMarginalPDF μX s y) + c| ≤ C₀ + ‖y‖ ^ 2 / a := by
    have h0 := abs_log_awgnMarginalPDF_le μX hX hs y
    have h1 := abs_add_le (Real.log (awgnMarginalPDF μX s y)) c
    have hmul := mul_le_mul_of_nonneg_left habs_logs (by positivity : (0 : ℝ) ≤ n / 2)
    have hsp : (‖y‖ ^ 2 + M2) / a = ‖y‖ ^ 2 / a + M2 / a := by ring
    dsimp only [C₀]; linarith
  nlinarith [le_max_left C₀ (2 / a), le_max_right C₀ (2 / a),
    show ‖y‖ ^ 2 / a = (2 / a) * (‖y‖ ^ 2 / 2) by ring, sq_nonneg ‖y‖]

/-- For every square-integrable probability measure `μ_X` on `EuclideanSpace ℝ (Fin n)` and `t > 0`,
`y ↦ awgnMarginalPDF μX t y * log (awgnMarginalPDF μX t y)` is Lebesgue-integrable. -/
theorem integrable_awgnMarginalPDF_mul_log {n : ℕ} (μX : Measure (EuclideanSpace ℝ (Fin n)))
    [IsProbabilityMeasure μX] (hX : MemLp id 2 μX) {t : ℝ} (ht : 0 < t) :
    Integrable (fun y ↦ awgnMarginalPDF μX t y * Real.log (awgnMarginalPDF μX t y)) volume := by
  have hcont : Continuous (fun y ↦ awgnMarginalPDF μX t y * Real.log (awgnMarginalPDF μX t y)) :=
    (continuous_awgnMarginalPDF μX t).mul
      ((continuous_awgnMarginalPDF μX t).log fun y ↦ (awgnMarginalPDF_pos μX ht y).ne')
  set C1 : ℝ := max (|0| + (n : ℝ) / 2 * (|Real.log (2 * π * t)| + |Real.log (2 * π * t)|) +
    (∫ x, ‖x‖ ^ 2 ∂μX) / t) (2 / t)
  have hC1 : 0 ≤ C1 := le_trans (by positivity) (le_max_right _ _)
  set K : ℝ := C1 * 1 * ((2 : ℝ) ^ ((n : ℝ) / 2) * (1 + 8 * t + 64 * t ^ 2))
  refine ((integrable_dom_gaussian μX hX (by positivity : 0 < 2 * t)).const_mul K).mono'
    hcont.aestronglyMeasurable (ae_of_all _ fun y ↦ ?_)
  rw [Real.norm_eq_abs, mul_comm]
  have hdom := abs_mul_integral_le_dom μX hX ht hC1 zero_le_one y
    (Real.log (awgnMarginalPDF μX t y)) (fun x ↦ isotropicGaussianPDF t (y - x))
    (by simpa only [add_zero] using abs_log_awgnMarginalPDF_add_le μX hX ht le_rfl le_rfl 0 y)
    (integrable_isotropicGaussianPDF_sub μX t y) fun x ↦ by
      rw [abs_of_nonneg (isotropicGaussianPDF_nonneg t (y - x)), one_mul]
      nlinarith [sq_nonneg ‖y - x‖, isotropicGaussianPDF_nonneg t (y - x)]
  rwa [← awgnMarginalPDF_apply] at hdom

end EntropyDefsAndLogBounds

/-! ### 2. Multivariate Heat Equation and Differentiation Under the Integral Sign -/

section HeatEquationAndDiff

/-- Exact variance-parameter derivative of the isotropic Gaussian kernel (`t > 0`):
`(d/dt) M_t(z) = (‖z‖² / (2 t²) - n / (2 t)) * M_t(z)`. -/
theorem hasDerivAt_isotropicGaussianPDF_var {n : ℕ} {t : ℝ} (ht : 0 < t)
    (z : EuclideanSpace ℝ (Fin n)) :
    HasDerivAt (fun s ↦ isotropicGaussianPDF s z)
      ((‖z‖ ^ 2 / (2 * t ^ 2) - (n : ℝ) / (2 * t)) * isotropicGaussianPDF t z) t := by
  have hev : (fun s ↦ isotropicGaussianPDF s z) =ᶠ[𝓝 t]
      fun s ↦ (2 * π * s) ^ (-(n : ℝ) / 2) * Real.exp ((-‖z‖ ^ 2 / 2) * s⁻¹) := by
    filter_upwards [Ioi_mem_nhds ht] with s hs
    rw [isotropicGaussianPDF_apply hs, finrank_euclideanSpace_fin]; congr 2; ring
  refine HasDerivAt.congr_of_eventuallyEq ?_ hev
  have h2pt : 0 < 2 * π * t := by positivity
  have h1 : HasDerivAt (fun s : ℝ ↦ (2 * π * s) ^ (-(n : ℝ) / 2))
      (2 * π * (-(n : ℝ) / 2) * (2 * π * t) ^ (-(n : ℝ) / 2 - 1)) t :=
    (by simpa using (hasDerivAt_id' t).const_mul (2 * π) :
      HasDerivAt (fun s : ℝ ↦ 2 * π * s) (2 * π) t).rpow_const (Or.inl h2pt.ne')
  have h2 : HasDerivAt (fun s : ℝ ↦ Real.exp ((-‖z‖ ^ 2 / 2) * s⁻¹))
      (Real.exp ((-‖z‖ ^ 2 / 2) * t⁻¹) * (‖z‖ ^ 2 / (2 * t ^ 2))) t :=
    (((hasDerivAt_inv ht.ne').const_mul (-‖z‖ ^ 2 / 2)).exp).congr_deriv (by ring)
  refine (h1.mul h2).congr_deriv ?_
  rw [isotropicGaussianPDF_apply ht, finrank_euclideanSpace_fin,
    show (-‖z‖ ^ 2 / 2) * t⁻¹ = -‖z‖ ^ 2 / (2 * t) by ring]
  have hrpow' : (2 * π * t) ^ (-(n : ℝ) / 2 - 1) * (2 * π) =
      (2 * π * t) ^ (-(n : ℝ) / 2) / t :=
    eq_div_of_mul_eq ht.ne' <| by
      rw [mul_assoc, ← Real.rpow_add_one h2pt.ne', sub_add_cancel]
  rw [show 2 * π * (-(n : ℝ) / 2) * (2 * π * t) ^ (-(n : ℝ) / 2 - 1) =
      (-(n : ℝ) / 2) * ((2 * π * t) ^ (-(n : ℝ) / 2 - 1) * (2 * π)) by ring, hrpow']
  ring

private def awgnTimeDeriv {n : ℕ} (μX : Measure (EuclideanSpace ℝ (Fin n))) (t : ℝ)
    (y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∫ x, (‖y - x‖ ^ 2 / (2 * t ^ 2) - (n : ℝ) / (2 * t)) * isotropicGaussianPDF t (y - x) ∂μX

private def awgnPartial1 {n : ℕ} (μX : Measure (EuclideanSpace ℝ (Fin n))) (t : ℝ) (i : Fin n)
    (y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∫ x, -((y i - x i) / t) * isotropicGaussianPDF t (y - x) ∂μX

private def awgnPartial2 {n : ℕ} (μX : Measure (EuclideanSpace ℝ (Fin n))) (t : ℝ) (i : Fin n)
    (y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∫ x, ((y i - x i) ^ 2 / t ^ 2 - 1 / t) * isotropicGaussianPDF t (y - x) ∂μX

private lemma integrable_timeDeriv_kernel {n : ℕ} (μX : Measure (EuclideanSpace ℝ (Fin n)))
    [IsFiniteMeasure μX] {t : ℝ} (ht : 0 < t) (y : EuclideanSpace ℝ (Fin n)) :
    Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦
      (‖y - x‖ ^ 2 / (2 * t ^ 2) - (n : ℝ) / (2 * t)) * isotropicGaussianPDF t (y - x)) μX := by
  have hcont : Continuous (fun x : EuclideanSpace ℝ (Fin n) ↦
      (‖y - x‖ ^ 2 / (2 * t ^ 2) - (n : ℝ) / (2 * t)) * isotropicGaussianPDF t (y - x)) :=
    ((((continuous_const.sub continuous_id).norm.pow 2).div_const _).sub continuous_const).mul
      ((contDiff_isotropicGaussianPDF t (k := ⊤)).continuous.comp
        (continuous_const.sub continuous_id))
  refine Integrable.of_bound hcont.aestronglyMeasurable
    ((2 * π * t) ^ (-(n : ℝ) / 2) * (2 * t * (2 * t ^ 2)⁻¹ + (n : ℝ) / (2 * t)))
    (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (isotropicGaussianPDF_nonneg t (y - x)),
    show ‖y - x‖ ^ 2 / (2 * t ^ 2) = (2 * t ^ 2)⁻¹ * ‖y - x‖ ^ 2 by ring]
  exact abs_quad_sub_const_mul_gaussian_le ht (by positivity) (by positivity) (sq_nonneg _)
    (y - x) le_rfl

private lemma abs_timeDeriv_coeff_le {n : ℕ} {a s : ℝ} (ha : 0 < a) (has : a ≤ s)
    (z : EuclideanSpace ℝ (Fin n)) :
    |‖z‖ ^ 2 / (2 * s ^ 2) - (n : ℝ) / (2 * s)| ≤
      (2 * a ^ 2)⁻¹ * ‖z‖ ^ 2 + (n : ℝ) / (2 * a) := by
  have hs : 0 < s := ha.trans_le has
  have h1 := abs_sub_le_add_of_nonneg (a := ‖z‖ ^ 2 / (2 * s ^ 2)) (b := (n : ℝ) / (2 * s))
    (by positivity) (by positivity)
  have hsq := div_le_div_of_nonneg_left (sq_nonneg ‖z‖) (by positivity : 0 < 2 * a ^ 2)
    (by nlinarith : 2 * a ^ 2 ≤ 2 * s ^ 2)
  have hlin := div_le_div_of_nonneg_left (Nat.cast_nonneg n) (by positivity : 0 < 2 * a)
    (by linarith : 2 * a ≤ 2 * s)
  rw [show (2 * a ^ 2)⁻¹ * ‖z‖ ^ 2 = ‖z‖ ^ 2 / (2 * a ^ 2) by ring]; linarith

/-- Differentiation under the integral sign in the variance parameter `t > 0` for the AWGN
marginal density `awgnMarginalPDF μX t y`. -/
theorem hasDerivAt_awgnMarginalPDF_var {n : ℕ} (μX : Measure (EuclideanSpace ℝ (Fin n)))
    [IsProbabilityMeasure μX] {t : ℝ} (ht : 0 < t) (y : EuclideanSpace ℝ (Fin n)) :
    HasDerivAt (fun s ↦ awgnMarginalPDF μX s y)
      (∫ x, (‖y - x‖ ^ 2 / (2 * t ^ 2) - (n : ℝ) / (2 * t)) *
        isotropicGaussianPDF t (y - x) ∂μX) t := by
  simp_rw [awgnMarginalPDF_apply]
  let a : ℝ := t / 2; let b : ℝ := 2 * t
  have ha : 0 < a := by positivity
  have hb : 0 < b := by positivity
  have hmem : Set.Ioo a b ∈ 𝓝 t := Ioo_mem_nhds (by dsimp [a]; linarith) (by dsimp [b]; linarith)
  set B : ℝ := (b / a) ^ ((n : ℝ) / 2) * ((2 * π * b) ^ (-(n : ℝ) / 2) *
    (2 * b * (2 * a ^ 2)⁻¹ + (n : ℝ) / (2 * a)))
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun s x ↦ isotropicGaussianPDF s (y - x))
    (F' := fun s x ↦ (‖y - x‖ ^ 2 / (2 * s ^ 2) - (n : ℝ) / (2 * s)) *
      isotropicGaussianPDF s (y - x))
    (s := Set.Ioo a b) (bound := fun _ ↦ B) hmem
    (Filter.Eventually.of_forall fun s ↦
      (integrable_isotropicGaussianPDF_sub μX s y).aestronglyMeasurable)
    (integrable_isotropicGaussianPDF_sub μX t y)
    (integrable_timeDeriv_kernel μX ht y).aestronglyMeasurable ?_ (integrable_const B)
    (ae_of_all _ fun x s hs ↦ hasDerivAt_isotropicGaussianPDF_var (ha.trans hs.1) (y - x))).2
  refine ae_of_all _ fun x s hs ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (isotropicGaussianPDF_nonneg s (y - x))]
  have h1 := mul_le_mul (abs_timeDeriv_coeff_le ha hs.1.le (y - x))
    (isotropicGaussianPDF_le_of_le ha hs.1.le hs.2.le (y - x))
    (isotropicGaussianPDF_nonneg s _) (by positivity)
  have h2 := norm_sq_mul_isotropicGaussianPDF_le hb (y - x)
  have h3 : isotropicGaussianPDF b (y - x) ≤ (2 * π * b) ^ (-(n : ℝ) / 2) := by
    simpa [finrank_euclideanSpace_fin] using isotropicGaussianPDF_le hb (y - x)
  have h4 : (2 * a ^ 2)⁻¹ * (‖y - x‖ ^ 2 * isotropicGaussianPDF b (y - x)) +
      (n : ℝ) / (2 * a) * isotropicGaussianPDF b (y - x) ≤
      (2 * π * b) ^ (-(n : ℝ) / 2) * (2 * b * (2 * a ^ 2)⁻¹ + (n : ℝ) / (2 * a)) := by
    nlinarith [show (0 : ℝ) ≤ (2 * a ^ 2)⁻¹ by positivity, show (0 : ℝ) ≤ (n : ℝ) / (2 * a) by
      positivity]
  nlinarith [show (0 : ℝ) ≤ (b / a) ^ ((n : ℝ) / 2) by positivity]

private lemma integrable_partial2_kernel {n : ℕ} (μX : Measure (EuclideanSpace ℝ (Fin n)))
    [IsFiniteMeasure μX] {t : ℝ} (ht : 0 < t) (i : Fin n) (y : EuclideanSpace ℝ (Fin n)) :
    Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦
      ((y i - x i) ^ 2 / t ^ 2 - 1 / t) * isotropicGaussianPDF t (y - x)) μX := by
  have hcont : Continuous (fun x : EuclideanSpace ℝ (Fin n) ↦
      ((y i - x i) ^ 2 / t ^ 2 - 1 / t) * isotropicGaussianPDF t (y - x)) :=
    ((((continuous_const.sub (PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) i)).pow 2).div_const
      _).sub continuous_const).mul
      ((contDiff_isotropicGaussianPDF t (k := ⊤)).continuous.comp
        (continuous_const.sub continuous_id))
  refine Integrable.of_bound hcont.aestronglyMeasurable
    ((2 * π * t) ^ (-(n : ℝ) / 2) * (2 * t * (t ^ 2)⁻¹ + 1 / t)) (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (isotropicGaussianPDF_nonneg t (y - x)),
    show (y i - x i) ^ 2 / t ^ 2 = (t ^ 2)⁻¹ * (y i - x i) ^ 2 by ring]
  exact abs_quad_sub_const_mul_gaussian_le ht (by positivity) (by positivity) (sq_nonneg _)
    (y - x) (coord_sq_le_norm_sq (y - x) i)

private lemma awgnTimeDeriv_eq_half_sum_partial2 {n : ℕ}
    (μX : Measure (EuclideanSpace ℝ (Fin n))) [IsProbabilityMeasure μX] {t : ℝ} (ht : 0 < t)
    (y : EuclideanSpace ℝ (Fin n)) :
    awgnTimeDeriv μX t y = (1 / 2 : ℝ) * ∑ i : Fin n, awgnPartial2 μX t i y := by
  rw [awgnTimeDeriv]; simp_rw [awgnPartial2]
  rw [← integral_finsetSum Finset.univ (fun i _ ↦ integrable_partial2_kernel μX ht i y),
    ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  dsimp only
  rw [← Finset.sum_mul, Finset.sum_sub_distrib, ← Finset.sum_div, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    show ∑ i : Fin n, (y i - x i) ^ 2 = ‖y - x‖ ^ 2 by
      rw [EuclideanSpace.norm_sq_eq]
      exact Finset.sum_congr rfl fun i _ ↦ by simp [Real.norm_eq_abs, sq_abs]]; ring

private lemma fderiv_awgnMarginalPDF_single {n : ℕ} (μX : Measure (EuclideanSpace ℝ (Fin n)))
    [IsProbabilityMeasure μX] {t : ℝ} (ht : 0 < t) (i : Fin n) (y : EuclideanSpace ℝ (Fin n)) :
    fderiv ℝ (awgnMarginalPDF μX t) y (EuclideanSpace.single i 1) = awgnPartial1 μX t i y := by
  rw [fderiv_awgnMarginalPDF μX ht y]
  let eval_i : (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i 1)
  change eval_i (∫ x, t⁻¹ • isotropicGaussianPDF t (y - x) • innerSL ℝ (x - y) ∂μX) = _
  rw [← eval_i.integral_comp_comm (integrable_fderiv_isotropicGaussianPDF_sub μX ht y),
    awgnPartial1]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  change t⁻¹ * (isotropicGaussianPDF t (y - x) * ⟪x - y, EuclideanSpace.single i 1⟫) = _
  rw [EuclideanSpace.inner_single_right]; simp only [one_mul, conj_trivial, PiLp.sub_apply]; ring

private lemma awgnPartial1_eq_mul_scoreVec {n : ℕ} (μX : Measure (EuclideanSpace ℝ (Fin n)))
    [IsProbabilityMeasure μX] {t : ℝ} (ht : 0 < t) (i : Fin n) (y : EuclideanSpace ℝ (Fin n)) :
    awgnPartial1 μX t i y = awgnMarginalPDF μX t y * awgnScoreVec μX t y i := by
  have hscore : awgnScoreVec μX t y i =
      (awgnMarginalPDF μX t y)⁻¹ *
        fderiv ℝ (awgnMarginalPDF μX t) y (EuclideanSpace.single i 1) := by
    rw [show awgnScoreVec μX t y i = ⟪awgnScoreVec μX t y, EuclideanSpace.single i 1⟫ by
        rw [EuclideanSpace.inner_single_right]; simp,
      awgnScoreVec_apply, inner_densityScoreVec_eq_fderiv_log,
      ((hasFDerivAt_awgnMarginalPDF μX ht y).log (awgnMarginalPDF_pos μX ht y).ne').fderiv,
      smul_apply, smul_eq_mul, fderiv_awgnMarginalPDF μX ht y]
  rw [hscore, fderiv_awgnMarginalPDF_single μX ht i y,
    mul_inv_cancel_left₀ (awgnMarginalPDF_pos μX ht y).ne']

private lemma hasDerivAt_awgnDiffEntropy_aux {n : ℕ} (μX : Measure (EuclideanSpace ℝ (Fin n)))
    [IsProbabilityMeasure μX] (hX : MemLp id 2 μX) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (awgnDiffEntropy μX)
      (-(∫ y, (Real.log (awgnMarginalPDF μX t y) + 1) * awgnTimeDeriv μX t y)) t := by
  let a : ℝ := t / 2; let b : ℝ := 2 * t
  have ha : 0 < a := by positivity
  have hb : 0 < b := by positivity
  have hmem : Set.Ioo a b ∈ 𝓝 t := Ioo_mem_nhds (by dsimp [a]; linarith) (by dsimp [b]; linarith)
  set C1 : ℝ := max (|1| + (n : ℝ) / 2 * (|Real.log (2 * π * a)| + |Real.log (2 * π * b)|) +
    (∫ x, ‖x‖ ^ 2 ∂μX) / a) (2 / a)
  set C2 : ℝ := max (2 * a ^ 2)⁻¹ ((n : ℝ) / (2 * a)) * (b / a) ^ ((n : ℝ) / 2)
  set K : ℝ := C1 * C2 * ((2 : ℝ) ^ ((n : ℝ) / 2) * (1 + 8 * b + 64 * b ^ 2))
  have hC1 : 0 ≤ C1 := le_trans (by positivity) (le_max_right _ _)
  have hC2 : 0 ≤ C2 := by positivity
  have hmeas_deriv : AEStronglyMeasurable
      (fun y : EuclideanSpace ℝ (Fin n) ↦
        (Real.log (awgnMarginalPDF μX t y) + 1) * awgnTimeDeriv μX t y) volume := by
    have hm1 : StronglyMeasurable (fun y ↦ Real.log (awgnMarginalPDF μX t y) + 1) :=
      (((continuous_awgnMarginalPDF μX t).log
        fun y ↦ (awgnMarginalPDF_pos μX ht y).ne').add continuous_const).stronglyMeasurable
    have hc2 : Continuous (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
        (‖p.1 - p.2‖ ^ 2 / (2 * t ^ 2) - (n : ℝ) / (2 * t)) *
          isotropicGaussianPDF t (p.1 - p.2)) :=
      ((((continuous_fst.sub continuous_snd).norm.pow 2).div_const _).sub continuous_const).mul
        (continuous_gaussian_sub_prod t)
    exact (hm1.mul hc2.stronglyMeasurable.integral_prod_right').aestronglyMeasurable
  have hdiff_int : HasDerivAt
      (fun s ↦ ∫ y, awgnMarginalPDF μX s y * Real.log (awgnMarginalPDF μX s y))
      (∫ y, (Real.log (awgnMarginalPDF μX t y) + 1) * awgnTimeDeriv μX t y) t := by
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := fun s y ↦ awgnMarginalPDF μX s y * Real.log (awgnMarginalPDF μX s y))
      (F' := fun s y ↦ (Real.log (awgnMarginalPDF μX s y) + 1) * awgnTimeDeriv μX s y)
      (s := Set.Ioo a b)
      (bound := fun y ↦ K * ∫ x, (1 + ‖x‖ ^ 2) * isotropicGaussianPDF (2 * b) (y - x) ∂μX)
      hmem (Filter.Eventually.mono hmem fun s hs ↦
        (integrable_awgnMarginalPDF_mul_log μX hX (ha.trans hs.1)).aestronglyMeasurable)
      (integrable_awgnMarginalPDF_mul_log μX hX ht) hmeas_deriv ?_
      ((integrable_dom_gaussian μX hX (by positivity : 0 < 2 * b)).const_mul K) ?_).2
    · refine ae_of_all _ fun y s hs ↦ ?_
      rw [Real.norm_eq_abs, awgnTimeDeriv]
      refine abs_mul_integral_le_dom μX hX hb hC1 hC2 y _ _
        (abs_log_awgnMarginalPDF_add_le μX hX ha hs.1.le hs.2.le 1 y)
        (integrable_timeDeriv_kernel μX (ha.trans hs.1) y) fun x ↦ ?_
      rw [abs_mul, abs_of_nonneg (isotropicGaussianPDF_nonneg s (y - x))]
      have habs_k : |‖y - x‖ ^ 2 / (2 * s ^ 2) - (n : ℝ) / (2 * s)| ≤
          max (2 * a ^ 2)⁻¹ ((n : ℝ) / (2 * a)) * (1 + ‖y - x‖ ^ 2) := by
        have h0 := abs_timeDeriv_coeff_le ha hs.1.le (y - x)
        nlinarith [le_max_left (2 * a ^ 2)⁻¹ ((n : ℝ) / (2 * a)),
          le_max_right (2 * a ^ 2)⁻¹ ((n : ℝ) / (2 * a)), sq_nonneg ‖y - x‖]
      have h1 := mul_le_mul habs_k (isotropicGaussianPDF_le_of_le ha hs.1.le hs.2.le (y - x))
        (isotropicGaussianPDF_nonneg s _) (by positivity)
      exact h1.trans_eq (by dsimp [C2]; ring)
    · refine ae_of_all _ fun y s hs ↦ ?_
      have hp_pos := awgnMarginalPDF_pos μX (ha.trans hs.1) y
      have hp_d := hasDerivAt_awgnMarginalPDF_var μX (ha.trans hs.1) y
      refine (hp_d.mul (hp_d.log hp_pos.ne')).congr_deriv ?_
      rw [awgnTimeDeriv]; field_simp [hp_pos.ne']
  rw [awgnDiffEntropy_def]; simp_rw [shannonDiffEntropy_apply]; exact hdiff_int.neg

end HeatEquationAndDiff

/-! ### 3. Coordinate Integration by Parts and General Multivariate de Bruijn Identity -/

section MultivariateDeBruijn

private lemma hasDerivAt_coordLine_isotropicGaussianPDF {n : ℕ} {t : ℝ} (ht : 0 < t)
    (i : Fin n) (y₀ x : EuclideanSpace ℝ (Fin n)) (u : ℝ) :
    HasDerivAt (fun r : ℝ ↦ isotropicGaussianPDF t (y₀ + r • EuclideanSpace.single i (1 : ℝ) - x))
      (-(((y₀ + u • EuclideanSpace.single i (1 : ℝ)) i - x i) / t) *
        isotropicGaussianPDF t (y₀ + u • EuclideanSpace.single i (1 : ℝ) - x)) u := by
  have hline : HasDerivAt (fun r : ℝ ↦ y₀ + r • EuclideanSpace.single i (1 : ℝ))
      (EuclideanSpace.single i 1) u := by
    simpa using ((hasDerivAt_id' u).smul_const (EuclideanSpace.single i (1 : ℝ))).const_add y₀
  refine ((hasFDerivAt_isotropicGaussianPDF_sub ht x
    (y₀ + u • EuclideanSpace.single i (1 : ℝ))).comp_hasDerivAt u hline).congr_deriv ?_
  simp only [smul_apply, innerSL_apply_apply, smul_eq_mul,
    EuclideanSpace.inner_single_right, one_mul, conj_trivial, PiLp.sub_apply]; ring

private lemma hasDerivAt_coordLine_partial1_kernel {n : ℕ} {t : ℝ} (ht : 0 < t)
    (i : Fin n) (y₀ x : EuclideanSpace ℝ (Fin n)) (u : ℝ) :
    HasDerivAt (fun r : ℝ ↦
        -(((y₀ + r • EuclideanSpace.single i (1 : ℝ)) i - x i) / t) *
          isotropicGaussianPDF t (y₀ + r • EuclideanSpace.single i (1 : ℝ) - x))
      ((((y₀ + u • EuclideanSpace.single i (1 : ℝ)) i - x i) ^ 2 / t ^ 2 - 1 / t) *
        isotropicGaussianPDF t (y₀ + u • EuclideanSpace.single i (1 : ℝ) - x)) u := by
  have h1 : HasDerivAt (fun r : ℝ ↦ -(((y₀ + r • EuclideanSpace.single i (1 : ℝ)) i - x i) / t))
      (-(1 / t)) u := by
    rw [show (fun r : ℝ ↦ -(((y₀ + r • EuclideanSpace.single i (1 : ℝ)) i - x i) / t)) =
      fun r ↦ -((y₀ i + r - x i) / t) from funext fun r ↦ by simp]
    exact ((((hasDerivAt_id' u).const_add (y₀ i)).sub_const (x i)).div_const t).neg
  exact (h1.mul (hasDerivAt_coordLine_isotropicGaussianPDF ht i y₀ x u)).congr_deriv (by ring)

private lemma hasDerivAt_coordLine_awgnMarginalPDF {n : ℕ}
    (μX : Measure (EuclideanSpace ℝ (Fin n))) [IsProbabilityMeasure μX] {t : ℝ} (ht : 0 < t)
    (i : Fin n) (y₀ : EuclideanSpace ℝ (Fin n)) (u : ℝ) :
    HasDerivAt (fun r : ℝ ↦ awgnMarginalPDF μX t (y₀ + r • EuclideanSpace.single i (1 : ℝ)))
      (awgnPartial1 μX t i (y₀ + u • EuclideanSpace.single i (1 : ℝ))) u := by
  have hline : HasDerivAt (fun r : ℝ ↦ y₀ + r • EuclideanSpace.single i (1 : ℝ))
      (EuclideanSpace.single i 1) u := by
    simpa using ((hasDerivAt_id' u).smul_const (EuclideanSpace.single i (1 : ℝ))).const_add y₀
  refine ((hasFDerivAt_awgnMarginalPDF μX ht
    (y₀ + u • EuclideanSpace.single i (1 : ℝ))).comp_hasDerivAt u hline).congr_deriv ?_
  rw [← fderiv_awgnMarginalPDF μX ht, fderiv_awgnMarginalPDF_single μX ht i]

private lemma integrable_partial1_kernel {n : ℕ} (μX : Measure (EuclideanSpace ℝ (Fin n)))
    [IsFiniteMeasure μX] {t : ℝ} (ht : 0 < t) (i : Fin n) (y : EuclideanSpace ℝ (Fin n)) :
    Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦
      -((y i - x i) / t) * isotropicGaussianPDF t (y - x)) μX := by
  have hcont : Continuous (fun x : EuclideanSpace ℝ (Fin n) ↦
      -((y i - x i) / t) * isotropicGaussianPDF t (y - x)) :=
    (((continuous_const.sub (PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) i)).div_const t).neg).mul
      ((contDiff_isotropicGaussianPDF t (k := ⊤)).continuous.comp
        (continuous_const.sub continuous_id))
  refine Integrable.of_bound hcont.aestronglyMeasurable
    (t⁻¹ * ((2 * π * t) ^ (-(n : ℝ) / 2) * (t + 1))) (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_div, abs_of_pos ht,
    abs_of_nonneg (isotropicGaussianPDF_nonneg t (y - x))]
  have hle : |y i - x i| ≤ ‖y - x‖ := by
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (y - x) i
  calc |y i - x i| / t * isotropicGaussianPDF t (y - x)
      = t⁻¹ * (|y i - x i| * isotropicGaussianPDF t (y - x)) := by ring
    _ ≤ t⁻¹ * (‖y - x‖ * isotropicGaussianPDF t (y - x)) := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hle (isotropicGaussianPDF_nonneg t _)) (by positivity)
    _ ≤ t⁻¹ * ((2 * π * t) ^ (-(n : ℝ) / 2) * (t + 1)) :=
        mul_le_mul_of_nonneg_left (norm_mul_isotropicGaussianPDF_le ht (y - x)) (by positivity)

private lemma hasDerivAt_coordLine_awgnPartial1 {n : ℕ}
    (μX : Measure (EuclideanSpace ℝ (Fin n))) [IsProbabilityMeasure μX] {t : ℝ} (ht : 0 < t)
    (i : Fin n) (y₀ : EuclideanSpace ℝ (Fin n)) (u : ℝ) :
    HasDerivAt (fun r : ℝ ↦ awgnPartial1 μX t i (y₀ + r • EuclideanSpace.single i (1 : ℝ)))
      (awgnPartial2 μX t i (y₀ + u • EuclideanSpace.single i (1 : ℝ))) u := by
  let line : ℝ → EuclideanSpace ℝ (Fin n) := fun r ↦ y₀ + r • EuclideanSpace.single i (1 : ℝ)
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun r x ↦ -((line r i - x i) / t) * isotropicGaussianPDF t (line r - x))
    (F' := fun r x ↦ ((line r i - x i) ^ 2 / t ^ 2 - 1 / t) * isotropicGaussianPDF t (line r - x))
    (s := Set.univ) (bound := fun _ ↦ (2 * π * t) ^ (-(n : ℝ) / 2) * (2 * t * (t ^ 2)⁻¹ + 1 / t))
    Filter.univ_mem
    (Filter.Eventually.of_forall fun r ↦
      (integrable_partial1_kernel μX ht i (line r)).aestronglyMeasurable)
    (integrable_partial1_kernel μX ht i (line u))
    (integrable_partial2_kernel μX ht i (line u)).aestronglyMeasurable
    ?_ (integrable_const _)
    (ae_of_all _ fun x r _ ↦ hasDerivAt_coordLine_partial1_kernel ht i y₀ x r)).2
  refine ae_of_all _ fun x r _ ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (isotropicGaussianPDF_nonneg t (line r - x)),
    show (line r i - x i) ^ 2 / t ^ 2 = (t ^ 2)⁻¹ * (line r i - x i) ^ 2 by ring]
  exact abs_quad_sub_const_mul_gaussian_le ht (by positivity) (by positivity) (sq_nonneg _)
    (line r - x) (coord_sq_le_norm_sq (line r - x) i)

private lemma integrable_log_add_one_mul_partial1_and_partial2 {n : ℕ}
    (μX : Measure (EuclideanSpace ℝ (Fin n))) [IsProbabilityMeasure μX]
    (hX : MemLp id 2 μX) {t : ℝ} (ht : 0 < t) (i : Fin n) :
    Integrable (fun y ↦
        (Real.log (awgnMarginalPDF μX t y) + 1) * awgnPartial1 μX t i y) volume ∧
    Integrable (fun y ↦
        (Real.log (awgnMarginalPDF μX t y) + 1) * awgnPartial2 μX t i y) volume := by
  have h2t : 0 < 2 * t := by positivity
  set C1 : ℝ := max (|1| + (n : ℝ) / 2 * (|Real.log (2 * π * t)| + |Real.log (2 * π * t)|) +
    (∫ x, ‖x‖ ^ 2 ∂μX) / t) (2 / t)
  have hC1 : 0 ≤ C1 := le_trans (by positivity) (le_max_right _ _)
  have hm_log : StronglyMeasurable (fun y ↦ Real.log (awgnMarginalPDF μX t y) + 1) :=
    (((continuous_awgnMarginalPDF μX t).log
      fun y ↦ (awgnMarginalPDF_pos μX ht y).ne').add continuous_const).stronglyMeasurable
  set C0 : ℝ := (2 : ℝ) ^ ((n : ℝ) / 2) * (1 + 8 * t + 64 * t ^ 2)
  have hcoord_diff : Continuous (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      p.1 i - p.2 i) :=
    ((PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) i).comp continuous_fst).sub
      ((PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) i).comp continuous_snd)
  constructor
  · have hc1 : Continuous (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
        -((p.1 i - p.2 i) / t) * isotropicGaussianPDF t (p.1 - p.2)) :=
      ((hcoord_diff.div_const t).neg).mul (continuous_gaussian_sub_prod t)
    refine ((integrable_dom_gaussian μX hX h2t).const_mul (C1 * (1 / t) * C0)).mono'
      (hm_log.mul hc1.stronglyMeasurable.integral_prod_right').aestronglyMeasurable
      (ae_of_all _ fun y ↦ ?_)
    rw [Real.norm_eq_abs, awgnPartial1]
    refine abs_mul_integral_le_dom μX hX ht hC1 (by positivity : (0 : ℝ) ≤ 1 / t) y _ _
      (abs_log_awgnMarginalPDF_add_le μX hX ht le_rfl le_rfl 1 y)
      (integrable_partial1_kernel μX ht i y) fun x ↦ ?_
    rw [abs_mul, abs_neg, abs_div, abs_of_pos ht,
      abs_of_nonneg (isotropicGaussianPDF_nonneg t (y - x))]
    have hcoord : |y i - x i| ≤ 1 + ‖y - x‖ ^ 2 := by
      have h1 : |y i - x i| ≤ ‖y - x‖ := by
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (y - x) i
      nlinarith [sq_nonneg (‖y - x‖ - 1), norm_nonneg (y - x)]
    rw [show 1 / t * (1 + ‖y - x‖ ^ 2) = (1 + ‖y - x‖ ^ 2) / t by ring]
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hcoord ht.le)
      (isotropicGaussianPDF_nonneg t (y - x))
  · have hc2 : Continuous (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
        ((p.1 i - p.2 i) ^ 2 / t ^ 2 - 1 / t) * isotropicGaussianPDF t (p.1 - p.2)) :=
      (((hcoord_diff.pow 2).div_const _).sub continuous_const).mul (continuous_gaussian_sub_prod t)
    set C2 : ℝ := max (1 / t ^ 2) (1 / t)
    refine ((integrable_dom_gaussian μX hX h2t).const_mul (C1 * C2 * C0)).mono'
      (hm_log.mul hc2.stronglyMeasurable.integral_prod_right').aestronglyMeasurable
      (ae_of_all _ fun y ↦ ?_)
    rw [Real.norm_eq_abs, awgnPartial2]
    refine abs_mul_integral_le_dom μX hX ht hC1 (le_trans (by positivity) (le_max_right _ _)) y _ _
      (abs_log_awgnMarginalPDF_add_le μX hX ht le_rfl le_rfl 1 y)
      (integrable_partial2_kernel μX ht i y) fun x ↦ ?_
    rw [abs_mul, abs_of_nonneg (isotropicGaussianPDF_nonneg t (y - x))]
    refine mul_le_mul_of_nonneg_right ?_ (isotropicGaussianPDF_nonneg t (y - x))
    have h1 := abs_sub_le_add_of_nonneg (a := (y i - x i) ^ 2 / t ^ 2) (b := 1 / t)
      (by positivity) (by positivity)
    have hdiv := div_le_div_of_nonneg_right (coord_sq_le_norm_sq (y - x) i) (sq_nonneg t)
    rw [PiLp.sub_apply] at hdiv
    nlinarith [le_max_left (1 / t ^ 2) (1 / t), le_max_right (1 / t ^ 2) (1 / t),
      show ‖y - x‖ ^ 2 / t ^ 2 = (1 / t ^ 2) * ‖y - x‖ ^ 2 by ring, sq_nonneg ‖y - x‖]

private lemma integrable_awgnMarginalPDF_mul_scoreVec_coord_sq {n : ℕ}
    (μX : Measure (EuclideanSpace ℝ (Fin n))) [IsProbabilityMeasure μX] {t : ℝ} (ht : 0 < t)
    (i : Fin n) :
    Integrable (fun y ↦ awgnMarginalPDF μX t y * awgnScoreVec μX t y i ^ 2) volume := by
  have hcont : Continuous (fun y ↦ awgnMarginalPDF μX t y * awgnScoreVec μX t y i ^ 2) :=
    (continuous_awgnMarginalPDF μX t).mul
      (((PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) i).comp
        (continuous_awgnScoreVec μX ht)).pow 2)
  refine (integrable_awgnMarginalPDF_mul_norm_awgnScoreVec_sq μX ht).mono'
    hcont.aestronglyMeasurable (ae_of_all _ fun y ↦ ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (awgnMarginalPDF_nonneg μX t y) (sq_nonneg _))]
  exact mul_le_mul_of_nonneg_left (coord_sq_le_norm_sq (awgnScoreVec μX t y) i)
    (awgnMarginalPDF_nonneg μX t y)

private lemma integral_log_add_one_mul_partial2_eq_neg {m : ℕ}
    (μX : Measure (EuclideanSpace ℝ (Fin (m + 1)))) [IsProbabilityMeasure μX]
    (hX : MemLp id 2 μX) {t : ℝ} (ht : 0 < t) (i : Fin (m + 1)) :
    ∫ y, (Real.log (awgnMarginalPDF μX t y) + 1) * awgnPartial2 μX t i y =
      -(∫ y, awgnMarginalPDF μX t y * awgnScoreVec μX t y i ^ 2) := by
  let F : EuclideanSpace ℝ (Fin (m + 1)) → ℝ :=
    fun y ↦ (Real.log (awgnMarginalPDF μX t y) + 1) * awgnPartial1 μX t i y
  let G1 : EuclideanSpace ℝ (Fin (m + 1)) → ℝ :=
    fun y ↦ (Real.log (awgnMarginalPDF μX t y) + 1) * awgnPartial2 μX t i y
  let G2 : EuclideanSpace ℝ (Fin (m + 1)) → ℝ :=
    fun y ↦ awgnMarginalPDF μX t y * awgnScoreVec μX t y i ^ 2
  have ⟨hF_int, hG1_int⟩ := integrable_log_add_one_mul_partial1_and_partial2 μX hX ht i
  have hG2_int := integrable_awgnMarginalPDF_mul_scoreVec_coord_sq μX ht i
  let e1 : (ℝ × (Fin m → ℝ)) ≃ᵐ (Fin (m + 1) → ℝ) :=
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) i).symm
  let e : (ℝ × (Fin m → ℝ)) ≃ᵐ EuclideanSpace ℝ (Fin (m + 1)) :=
    e1.trans (MeasurableEquiv.toLp 2 (Fin (m + 1) → ℝ))
  have hmp : MeasurePreserving e volume volume :=
    (PiLp.volume_preserving_toLp (Fin (m + 1))).comp
      (volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) i).symm
  have hF_comp : Integrable (F ∘ e) (volume.prod volume) :=
    (hmp.integrable_comp_emb e.measurableEmbedding).mpr hF_int
  have hG_comp : Integrable ((fun y ↦ G1 y + G2 y) ∘ e) (volume.prod volume) :=
    (hmp.integrable_comp_emb e.measurableEmbedding).mpr (hG1_int.add hG2_int)
  have hzero : ∫ y, (G1 y + G2 y) = 0 := by
    rw [← hmp.integral_comp e.measurableEmbedding (fun y ↦ G1 y + G2 y),
      show (volume : Measure (ℝ × (Fin m → ℝ))) = volume.prod volume from rfl]
    change ∫ z, ((fun y ↦ G1 y + G2 y) ∘ e) z ∂(volume.prod volume) = 0
    rw [integral_prod_symm _ hG_comp]
    have hae_F := ((integrable_prod_iff' hF_comp.aestronglyMeasurable).mp hF_comp).1
    have hae_G := ((integrable_prod_iff' hG_comp.aestronglyMeasurable).mp hG_comp).1
    have hslice_zero : (fun w : Fin m → ℝ ↦ ∫ u : ℝ, (G1 (e (u, w)) + G2 (e (u, w)))) =ᵐ[volume]
        0 := by
      filter_upwards [hae_F, hae_G] with w hFw hGw
      have he_line (r : ℝ) : e (r, w) = e (0, w) + r • EuclideanSpace.single i (1 : ℝ) := by
        ext j
        change e1 (r, w) j = e1 (0, w) j + r * (EuclideanSpace.single i (1 : ℝ)) j
        dsimp only [e1, MeasurableEquiv.piFinSuccAbove_symm_apply]
        by_cases hj : j = i
        · subst hj; simp
        · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hj; simp [Fin.succAbove_ne]
      refine integral_eq_zero_of_hasDerivAt_of_integrable (f := fun u ↦ F (e (u, w))) ?_ hGw hFw
      intro u
      have hFun : (fun r : ℝ ↦ F (e (r, w))) = fun r : ℝ ↦
          (Real.log (awgnMarginalPDF μX t (e (0, w) + r • EuclideanSpace.single i (1 : ℝ))) + 1) *
            awgnPartial1 μX t i (e (0, w) + r • EuclideanSpace.single i (1 : ℝ)) :=
        funext fun r ↦ by simp only [F, he_line r]
      rw [hFun]
      have hp_pos := awgnMarginalPDF_pos μX ht (e (0, w) + u • EuclideanSpace.single i (1 : ℝ))
      have hlog_d := ((hasDerivAt_coordLine_awgnMarginalPDF μX ht i (e (0, w)) u).log
        hp_pos.ne').add_const 1
      refine (hlog_d.mul (hasDerivAt_coordLine_awgnPartial1 μX ht i (e (0, w)) u)).congr_deriv ?_
      rw [← he_line u]; dsimp only [G1, G2]
      rw [awgnPartial1_eq_mul_scoreVec μX ht i (e (u, w))]
      field_simp [(awgnMarginalPDF_pos μX ht (e (u, w))).ne']; ring
    simp only [Function.comp_apply]
    rw [integral_congr_ae hslice_zero]; simp
  rw [integral_add hG1_int hG2_int] at hzero; linarith

/-- **General multivariate de Bruijn's identity** on `EuclideanSpace ℝ (Fin n)`:
for every square-integrable Borel probability measure `μ_X` (`[IsProbabilityMeasure μX]`,
`MemLp id 2 μX`) and every `t > 0`, `(d/dt) h(Y_t) = (1 / 2) * J(Y_t)`. -/
theorem hasDerivAt_awgnDiffEntropy {n : ℕ} (μX : Measure (EuclideanSpace ℝ (Fin n)))
    [IsProbabilityMeasure μX] (hX : MemLp id 2 μX) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (awgnDiffEntropy μX) ((1 / 2 : ℝ) * awgnFisherInfo μX t) t := by
  refine (hasDerivAt_awgnDiffEntropy_aux μX hX ht).congr_deriv ?_
  cases n with
  | zero =>
    have h0 : awgnTimeDeriv μX t = fun _ ↦ 0 :=
      funext fun y ↦ by rw [awgnTimeDeriv_eq_half_sum_partial2 μX ht y]; simp
    simp [h0]
  | succ m =>
    have hsum : ∫ y, (Real.log (awgnMarginalPDF μX t y) + 1) * awgnTimeDeriv μX t y =
        (1 / 2 : ℝ) * ∑ i : Fin (m + 1),
          ∫ y, (Real.log (awgnMarginalPDF μX t y) + 1) * awgnPartial2 μX t i y := by
      rw [show (fun y ↦ (Real.log (awgnMarginalPDF μX t y) + 1) * awgnTimeDeriv μX t y) =
            fun y ↦ (1 / 2 : ℝ) * ∑ i : Fin (m + 1),
              (Real.log (awgnMarginalPDF μX t y) + 1) * awgnPartial2 μX t i y from funext fun y ↦ by
            rw [awgnTimeDeriv_eq_half_sum_partial2 μX ht y, ← mul_assoc, mul_comm _ (1 / 2 : ℝ),
              mul_assoc, Finset.mul_sum],
        integral_const_mul, integral_finsetSum Finset.univ
          fun i _ ↦ (integrable_log_add_one_mul_partial1_and_partial2 μX hX ht i).2]
    rw [hsum]; simp_rw [integral_log_add_one_mul_partial2_eq_neg μX hX ht]
    rw [Finset.sum_neg_distrib, mul_neg, neg_neg]
    congr 1
    rw [← integral_finsetSum Finset.univ
      fun i _ ↦ integrable_awgnMarginalPDF_mul_scoreVec_coord_sq μX ht i,
      ← awgnFisherInfo_eq_integral_norm_awgnScoreVec_sq]
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    dsimp only; rw [← Finset.mul_sum, EuclideanSpace.norm_sq_eq]
    congr 1; exact Finset.sum_congr rfl fun i _ ↦ by simp [Real.norm_eq_abs, sq_abs]

end MultivariateDeBruijn

/-! ### 4. Proposition 1 (MI–Fisher), Variance & SNR I–MMSE, and SNR Scaling Invariance -/

section MIFisherAndIMMSE

/-- **Proposition 1 (Mutual-information–Fisher relation)** on `EuclideanSpace ℝ (Fin n)`:
for every square-integrable Borel probability measure `μ_X` and `t > 0`,
`(d/dt) I(X; Y_t) = (1 / 2) * J(Y_t) - n / (2 t)`. -/
theorem hasDerivAt_awgnMutualInfo {n : ℕ} (μX : Measure (EuclideanSpace ℝ (Fin n)))
    [IsProbabilityMeasure μX] (hX : MemLp id 2 μX) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (awgnMutualInfo μX)
      ((1 / 2 : ℝ) * awgnFisherInfo μX t - (n : ℝ) / (2 * t)) t := by
  have hnoise_d : HasDerivAt (fun s ↦ shannonDiffEntropy (awgnNoisePDF n s))
      ((n : ℝ) / (2 * t)) t := by
    refine HasDerivAt.congr_of_eventuallyEq ?_
      (Filter.Eventually.mono (Ioi_mem_nhds ht) fun s hs ↦ shannonDiffEntropy_awgnNoisePDF hs)
    have hpos : 0 < 2 * π * Real.exp 1 * t := by positivity
    refine ((((hasDerivAt_id' t).const_mul (2 * π * Real.exp 1)).log hpos.ne').const_mul
      ((n : ℝ) / 2)).congr_deriv ?_
    field_simp [ht.ne', Real.pi_ne_zero, (Real.exp_pos 1).ne']
  rw [awgnMutualInfo_def]; exact (hasDerivAt_awgnDiffEntropy μX hX ht).sub hnoise_d

/-- **Variance-parameterized multivariate I–MMSE relation** (`t > 0`):
`(d/dt) I(X; Y_t) = -mmse(t) / (2 t²)`. -/
theorem hasDerivAt_awgnMutualInfo_eq_neg_mmse_div {n : ℕ}
    (μX : Measure (EuclideanSpace ℝ (Fin n))) [IsProbabilityMeasure μX]
    (hX : MemLp id 2 μX) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (awgnMutualInfo μX) (-(awgnMMSE μX t) / (2 * t ^ 2)) t := by
  refine (hasDerivAt_awgnMutualInfo μX hX ht).congr_deriv ?_
  rw [awgnMMSE_eq_sub_sq_mul_awgnFisherInfo μX ht]; field_simp [ht.ne']; ring

/-- **SNR-parameterized multivariate I–MMSE relation** (`γ > 0`):
`(d/dγ) I(X; Y_{γ⁻¹}) = (1 / 2) * mmse(γ⁻¹)`. -/
theorem hasDerivAt_awgnMutualInfoSNR {n : ℕ} (μX : Measure (EuclideanSpace ℝ (Fin n)))
    [IsProbabilityMeasure μX] (hX : MemLp id 2 μX) {γ : ℝ} (hγ : 0 < γ) :
    HasDerivAt (awgnMutualInfoSNR μX) ((1 / 2 : ℝ) * awgnMMSE μX γ⁻¹) γ := by
  rw [awgnMutualInfoSNR_def]
  refine ((hasDerivAt_awgnMutualInfo_eq_neg_mmse_div μX hX (inv_pos.mpr hγ)).comp γ
    (hasDerivAt_inv hγ.ne')).congr_deriv ?_
  field_simp [hγ.ne']

/-- **SNR scaling invariance of mutual information**: for any `γ > 0` and measurable random vectors
`X, N : Ω → EuclideanSpace ℝ (Fin n)`, scaling the observation `√γ • X + N` by `(√γ)⁻¹` preserves
mutual information: `I(X; √γ • X + N) = I(X; X + (√γ)⁻¹ • N)`. -/
theorem mutualInfoRV_smul_add_eq {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X N : Ω → EuclideanSpace ℝ (Fin n)} (hX : Measurable X) (hN : Measurable N)
    {γ : ℝ} (hγ : 0 < γ) :
    mutualInfoRV X (fun ω ↦ √γ • X ω + N ω) P =
      mutualInfoRV X (fun ω ↦ X ω + (√γ)⁻¹ • N ω) P := by
  have hsq : √γ ≠ 0 := (Real.sqrt_pos.mpr hγ).ne'
  have hY₁ : Measurable fun ω ↦ √γ • X ω + N ω := (hX.const_smul √γ).add hN
  have hY₂ : Measurable fun ω ↦ X ω + (√γ)⁻¹ • N ω := hX.add (hN.const_smul (√γ)⁻¹)
  refine le_antisymm ?_ ?_
  · have hle := mutualInfoRV_comp_le (P := P) hX.aemeasurable hY₂.aemeasurable measurable_id
      (measurable_const_smul √γ)
    simpa [Function.comp_def, smul_add, smul_inv_smul₀ hsq] using hle
  · have hle := mutualInfoRV_comp_le (P := P) hX.aemeasurable hY₁.aemeasurable measurable_id
      (measurable_const_smul (√γ)⁻¹)
    simpa [Function.comp_def, smul_add, inv_smul_smul₀ hsq] using hle

/-- **SNR scaling invariance of MMSE**: for any `γ > 0` and random vectors
`X, N : Ω → EuclideanSpace ℝ (Fin n)`, rescaling the observation `√γ • X + N` by `(√γ)⁻¹`
generates the same σ-algebra and hence yields the same `ProbabilityTheory.mmseGiven`:
`mmseGiven P X (√γ • X + N) = mmseGiven P X (X + (√γ)⁻¹ • N)`. -/
theorem mmseGiven_smul_add_eq {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (P : Measure Ω) (X N : Ω → EuclideanSpace ℝ (Fin n)) {γ : ℝ} (hγ : 0 < γ) :
    ProbabilityTheory.mmseGiven P X (fun ω ↦ √γ • X ω + N ω) =
      ProbabilityTheory.mmseGiven P X (fun ω ↦ X ω + (√γ)⁻¹ • N ω) := by
  have hsq : √γ ≠ 0 := (Real.sqrt_pos.mpr hγ).ne'
  let mE : MeasurableSpace (EuclideanSpace ℝ (Fin n)) := inferInstance
  let e : EuclideanSpace ℝ (Fin n) ≃ᵐ EuclideanSpace ℝ (Fin n) :=
    (Homeomorph.smulOfNeZero (√γ)⁻¹ (inv_ne_zero hsq)).toMeasurableEquiv
  have hcomp : (fun ω ↦ X ω + (√γ)⁻¹ • N ω) = e ∘ (fun ω ↦ √γ • X ω + N ω) := funext fun ω ↦ by
    change X ω + (√γ)⁻¹ • N ω = (√γ)⁻¹ • (√γ • X ω + N ω); rw [smul_add, inv_smul_smul₀ hsq]
  have hcomap : MeasurableSpace.comap e mE = mE := le_antisymm e.measurable.comap_le <| by
    have h1 : mE = MeasurableSpace.comap e (MeasurableSpace.comap e.symm mE) := by
      rw [MeasurableSpace.comap_comp, show (e.symm ∘ e : _ → _) = id from funext e.left_inv,
        MeasurableSpace.comap_id]
    exact h1.trans_le (MeasurableSpace.comap_mono e.symm.measurable.comap_le)
  rw [ProbabilityTheory.mmseGiven_def, ProbabilityTheory.mmseGiven_def, hcomp,
    ← MeasurableSpace.comap_comp, hcomap]

end MIFisherAndIMMSE

/-! ### 5. Random-Variable MI Bridge, Gaussian Max-Entropy Bound, and Integral Representations -/

section MIBridgeAndIntegralRep

private def awgnShearEquiv (n : ℕ) :
    (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) ≃ᵐ
      (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) where
  toFun p := (p.1, p.1 + p.2); invFun p := (p.1, p.2 - p.1)
  left_inv p := by ext <;> simp
  right_inv p := by ext <;> simp
  measurable_toFun := measurable_fst.prodMk (measurable_fst.add measurable_snd)
  measurable_invFun := measurable_fst.prodMk (measurable_snd.sub measurable_fst)

private lemma continuous_gaussian_swap_prod {n : ℕ} (t : ℝ) :
    Continuous (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      isotropicGaussianPDF t (p.2 - p.1)) :=
  (contDiff_isotropicGaussianPDF t (k := ⊤)).continuous.comp (continuous_snd.sub continuous_fst)

private lemma prod_withDensity_snd_aux {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) [SigmaFinite μ] [SigmaFinite ν]
    {h : β → ℝ≥0∞} (hh : Measurable h) [SigmaFinite (ν.withDensity h)] :
    μ.prod (ν.withDensity h) = (μ.prod ν).withDensity (h ∘ Prod.snd) := by
  refine Measure.prod_eq fun s t hs ht ↦ ?_
  rw [withDensity_apply _ (hs.prod ht), ← Measure.prod_restrict s t,
    lintegral_prod (h ∘ Prod.snd) (hh.comp measurable_snd).aemeasurable]
  simp_rw [Function.comp_apply, lintegral_const, Measure.restrict_apply_univ,
    ← withDensity_apply _ ht]
  rw [mul_comm]

private lemma map_awgnShearEquiv_prod_volume {n : ℕ}
    (μX : Measure (EuclideanSpace ℝ (Fin n))) [SigmaFinite μX] :
    (μX.prod (volume : Measure (EuclideanSpace ℝ (Fin n)))).map (awgnShearEquiv n) =
      μX.prod volume := by
  symm; refine Measure.prod_eq fun s t hs ht ↦ ?_
  have he := (awgnShearEquiv n).measurable
  rw [Measure.map_apply he (hs.prod ht), Measure.prod_apply (he (hs.prod ht))]
  have hslice (x : EuclideanSpace ℝ (Fin n)) :
      (volume : Measure (EuclideanSpace ℝ (Fin n)))
        (Prod.mk x ⁻¹' ((awgnShearEquiv n) ⁻¹' (s ×ˢ t))) =
        s.indicator (fun _ ↦ volume t) x := by
    by_cases hx : x ∈ s
    · rw [show Prod.mk x ⁻¹' ((awgnShearEquiv n) ⁻¹' (s ×ˢ t)) =
          (fun z : EuclideanSpace ℝ (Fin n) ↦ x + z) ⁻¹' t by ext z; simp [awgnShearEquiv, hx],
        Set.indicator_of_mem hx, ← Measure.map_apply (measurable_const_add x) ht,
        map_add_left_eq_self]
    · rw [show Prod.mk x ⁻¹' ((awgnShearEquiv n) ⁻¹' (s ×ˢ t)) = ∅ by
          ext z; simp [awgnShearEquiv, hx], Set.indicator_of_notMem hx, measure_empty]
  simp_rw [hslice, lintegral_indicator hs, setLIntegral_const, mul_comm]

private lemma awgnMutualInfo_eq_densityKLDiv {n : ℕ}
    (μX : Measure (EuclideanSpace ℝ (Fin n))) [IsProbabilityMeasure μX]
    (hX : MemLp id 2 μX) {t : ℝ} (ht : 0 < t) :
    Integrable (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      isotropicGaussianPDF t (p.2 - p.1) *
        Real.log (isotropicGaussianPDF t (p.2 - p.1) / awgnMarginalPDF μX t p.2))
      (μX.prod volume) ∧
    densityKLDiv (μX.prod volume) (fun p ↦ isotropicGaussianPDF t (p.2 - p.1))
      (fun p ↦ awgnMarginalPDF μX t p.2) = awgnMutualInfo μX t := by
  have hprod_x1 : Integrable (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      (1 + ‖p.1‖ ^ 2) * isotropicGaussianPDF t (p.2 - p.1)) (μX.prod volume) :=
    ((Measure.measurePreserving_swap (μ := μX) (ν := volume)).integrable_comp_emb
      MeasurableEquiv.prodComm.measurableEmbedding).mpr
      (integrable_prod_one_add_norm_sq_mul_isotropicGaussianPDF μX hX ht)
  have hprod_phi : Integrable (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      isotropicGaussianPDF t (p.2 - p.1)) (μX.prod volume) :=
    hprod_x1.mono' (continuous_gaussian_swap_prod t).aestronglyMeasurable (ae_of_all _ fun p ↦ by
      rw [Real.norm_of_nonneg (isotropicGaussianPDF_nonneg t _)]
      nlinarith [sq_nonneg ‖p.1‖, isotropicGaussianPDF_nonneg t (p.2 - p.1)])
  have hprod_sq : Integrable (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      ‖p.2 - p.1‖ ^ 2 * isotropicGaussianPDF t (p.2 - p.1)) (μX.prod volume) := by
    have hc : Continuous (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
        ‖p.2 - p.1‖ ^ 2 * isotropicGaussianPDF t (p.2 - p.1)) :=
      ((continuous_snd.sub continuous_fst).norm.pow 2).mul (continuous_gaussian_swap_prod t)
    refine (integrable_prod_iff hc.aestronglyMeasurable).mpr
      ⟨ae_of_all _ fun x ↦ (integrable_norm_sq_mul_isotropicGaussianPDF t).comp_sub_right x, ?_⟩
    rw [show (fun x : EuclideanSpace ℝ (Fin n) ↦
        ∫ y : EuclideanSpace ℝ (Fin n), ‖‖y - x‖ ^ 2 * isotropicGaussianPDF t (y - x)‖) =
        fun _ ↦ (n : ℝ) * t from funext fun x ↦ by
      simp_rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (isotropicGaussianPDF_nonneg t _))]
      rw [integral_sub_right_eq_self (fun z ↦ ‖z‖ ^ 2 * isotropicGaussianPDF t z) x,
        ← densitySecondMoment_def, ← awgnNoisePDF_def]
      exact densitySecondMoment_awgnNoisePDF (n := n) ht]
    exact integrable_const _
  have h1_int : Integrable (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      isotropicGaussianPDF t (p.2 - p.1) *
        Real.log (isotropicGaussianPDF t (p.2 - p.1))) (μX.prod volume) := by
    rw [show (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
        isotropicGaussianPDF t (p.2 - p.1) * Real.log (isotropicGaussianPDF t (p.2 - p.1))) =
        fun p ↦ (-(n : ℝ) / 2 * Real.log (2 * π * t)) * isotropicGaussianPDF t (p.2 - p.1) -
          (2 * t)⁻¹ * (‖p.2 - p.1‖ ^ 2 * isotropicGaussianPDF t (p.2 - p.1)) from funext fun p ↦ by
      rw [isotropicGaussianPDF_apply ht, finrank_euclideanSpace_fin,
        Real.log_mul (by positivity) (Real.exp_pos _).ne',
        Real.log_rpow (by positivity), Real.log_exp]; ring]
    exact (hprod_phi.const_mul _).sub (hprod_sq.const_mul _)
  have h2_int : Integrable (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      isotropicGaussianPDF t (p.2 - p.1) *
        Real.log (awgnMarginalPDF μX t p.2)) (μX.prod volume) := by
    have hcont : Continuous (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
        isotropicGaussianPDF t (p.2 - p.1) * Real.log (awgnMarginalPDF μX t p.2)) :=
      (continuous_gaussian_swap_prod t).mul
        (((continuous_awgnMarginalPDF μX t).log
          fun y ↦ (awgnMarginalPDF_pos μX ht y).ne').comp continuous_snd)
    set C₀ : ℝ := (n : ℝ) / 2 * |Real.log (2 * π * t)| + (∫ x, ‖x‖ ^ 2 ∂μX) / t
    refine ((hprod_x1.const_mul (max C₀ (2 / t))).add (hprod_sq.const_mul (2 / t))).mono'
      hcont.aestronglyMeasurable (ae_of_all _ fun p ↦ ?_)
    dsimp only [Pi.add_apply]
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (isotropicGaussianPDF_nonneg t (p.2 - p.1))]
    have htri : ‖p.2‖ ^ 2 ≤ 2 * ‖p.1‖ ^ 2 + 2 * ‖p.2 - p.1‖ ^ 2 := by
      simpa [add_sub_cancel] using norm_add_sq_le_two_mul_add p.1 (p.2 - p.1)
    have hle : |Real.log (awgnMarginalPDF μX t p.2)| ≤
        C₀ + (2 / t) * ‖p.1‖ ^ 2 + (2 / t) * ‖p.2 - p.1‖ ^ 2 := by
      have h0 := abs_log_awgnMarginalPDF_le μX hX ht p.2
      have h1 := div_le_div_of_nonneg_right htri ht.le; dsimp only [C₀]
      linarith [show (‖p.2‖ ^ 2 + ∫ x, ‖x‖ ^ 2 ∂μX) / t =
          ‖p.2‖ ^ 2 / t + (∫ x, ‖x‖ ^ 2 ∂μX) / t by ring,
        show (2 * ‖p.1‖ ^ 2 + 2 * ‖p.2 - p.1‖ ^ 2) / t =
          (2 / t) * ‖p.1‖ ^ 2 + (2 / t) * ‖p.2 - p.1‖ ^ 2 by ring]
    have h1 : C₀ + (2 / t) * ‖p.1‖ ^ 2 ≤ max C₀ (2 / t) * (1 + ‖p.1‖ ^ 2) := by
      nlinarith [le_max_left C₀ (2 / t), le_max_right C₀ (2 / t), sq_nonneg ‖p.1‖]
    nlinarith [isotropicGaussianPDF_nonneg t (p.2 - p.1)]
  have hsplit : (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      isotropicGaussianPDF t (p.2 - p.1) *
        Real.log (isotropicGaussianPDF t (p.2 - p.1) / awgnMarginalPDF μX t p.2)) =
      fun p ↦ isotropicGaussianPDF t (p.2 - p.1) * Real.log (isotropicGaussianPDF t (p.2 - p.1)) -
        isotropicGaussianPDF t (p.2 - p.1) * Real.log (awgnMarginalPDF μX t p.2) :=
    funext fun p ↦ by
      rw [Real.log_div (isotropicGaussianPDF_pos ht _).ne' (awgnMarginalPDF_pos μX ht _).ne',
        mul_sub]
  refine ⟨hsplit ▸ h1_int.sub h2_int, ?_⟩
  rw [densityKLDiv_def, hsplit, integral_sub h1_int h2_int]
  have hI1 : ∫ p, isotropicGaussianPDF t (p.2 - p.1) *
      Real.log (isotropicGaussianPDF t (p.2 - p.1)) ∂(μX.prod volume) =
      -shannonDiffEntropy (awgnNoisePDF n t) := by
    rw [integral_prod _ h1_int]
    have hslice (x : EuclideanSpace ℝ (Fin n)) :
        ∫ y : EuclideanSpace ℝ (Fin n), isotropicGaussianPDF t (y - x) *
          Real.log (isotropicGaussianPDF t (y - x)) = -shannonDiffEntropy (awgnNoisePDF n t) := by
      rw [integral_sub_right_eq_self
        (fun z ↦ isotropicGaussianPDF t z * Real.log (isotropicGaussianPDF t z)) x,
        shannonDiffEntropy_apply, awgnNoisePDF_def, neg_neg]
    simp_rw [hslice, integral_const, probReal_univ, one_smul]
  have hI2 : ∫ p, isotropicGaussianPDF t (p.2 - p.1) *
      Real.log (awgnMarginalPDF μX t p.2) ∂(μX.prod volume) = -awgnDiffEntropy μX t := by
    rw [integral_prod_symm _ h2_int]
    simp_rw [integral_mul_const, ← awgnMarginalPDF_apply, awgnDiffEntropy_apply,
      shannonDiffEntropy_apply, neg_neg]
  rw [hI1, hI2, awgnMutualInfo_apply]; ring

/-- Nonnegativity of multivariate AWGN mutual information `0 ≤ awgnMutualInfo μX t` for every
square-integrable probability measure `μ_X` on `EuclideanSpace ℝ (Fin n)` and `t > 0`. -/
theorem awgnMutualInfo_nonneg {n : ℕ} (μX : Measure (EuclideanSpace ℝ (Fin n)))
    [IsProbabilityMeasure μX] (hX : MemLp id 2 μX) {t : ℝ} (ht : 0 < t) :
    0 ≤ awgnMutualInfo μX t := by
  have ⟨hint, hkl⟩ := awgnMutualInfo_eq_densityKLDiv μX hX ht
  rw [← hkl]
  have hmeas_f : Measurable (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      isotropicGaussianPDF t (p.2 - p.1)) := (continuous_gaussian_swap_prod t).measurable
  have hmeas_g : Measurable (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      awgnMarginalPDF μX t p.2) :=
    ((continuous_awgnMarginalPDF μX t).comp continuous_snd).measurable
  have hprob_f : IsProbabilityMeasure ((μX.prod volume).withDensity
      fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
        ENNReal.ofReal (isotropicGaussianPDF t (p.2 - p.1))) := ⟨by
    rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
      lintegral_prod _ hmeas_f.ennreal_ofReal.aemeasurable]
    have hs (x : EuclideanSpace ℝ (Fin n)) :
        ∫⁻ y : EuclideanSpace ℝ (Fin n), ENNReal.ofReal (isotropicGaussianPDF t (y - x)) = 1 := by
      rw [← ofReal_integral_eq_lintegral_ofReal ((integrable_isotropicGaussianPDF t).comp_sub_right
        x) (ae_of_all _ fun y ↦ isotropicGaussianPDF_nonneg t (y - x)),
        integral_sub_right_eq_self (isotropicGaussianPDF t) x,
        integral_isotropicGaussianPDF ht, ENNReal.ofReal_one]
    simp_rw [hs, lintegral_const, measure_univ, mul_one]⟩
  have hprob_g : IsProbabilityMeasure ((μX.prod volume).withDensity
      fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
        ENNReal.ofReal (awgnMarginalPDF μX t p.2)) := ⟨by
    rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
      lintegral_prod _ hmeas_g.ennreal_ofReal.aemeasurable]
    have hs : ∫⁻ y : EuclideanSpace ℝ (Fin n), ENNReal.ofReal (awgnMarginalPDF μX t y) = 1 := by
      rw [← ofReal_integral_eq_lintegral_ofReal (integrable_awgnMarginalPDF μX t)
        (ae_of_all _ (awgnMarginalPDF_nonneg μX t)),
        integral_awgnMarginalPDF_eq_one μX ht, ENNReal.ofReal_one]
    simp_rw [hs, lintegral_const, measure_univ, mul_one]⟩
  exact densityKLDiv_nonneg hmeas_f hmeas_g (fun p ↦ isotropicGaussianPDF_nonneg t (p.2 - p.1))
    (fun p ↦ awgnMarginalPDF_pos μX ht p.2) hint

private lemma map_prod_awgn_and_marginals {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P] {X Z : Ω → EuclideanSpace ℝ (Fin n)}
    (hX : Measurable X) (hZ : Measurable Z) (hindep : X ⟂ᵢ[P] Z) {t : ℝ}
    (hZ_law : P.map Z = volume.withDensity fun z ↦ ENNReal.ofReal (isotropicGaussianPDF t z)) :
    P.map (fun ω ↦ (X ω, X ω + Z ω)) = ((P.map X).prod volume).withDensity
      (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
        ENNReal.ofReal (isotropicGaussianPDF t (p.2 - p.1))) ∧
    (P.map (fun ω ↦ (X ω, X ω + Z ω))).fst.prod (P.map (fun ω ↦ (X ω, X ω + Z ω))).snd =
      ((P.map X).prod volume).withDensity
        (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
          ENNReal.ofReal (awgnMarginalPDF (P.map X) t p.2)) := by
  have : IsProbabilityMeasure (P.map X) := ⟨by simp [Measure.map_apply hX MeasurableSet.univ]⟩
  have : SigmaFinite (volume.withDensity fun z : EuclideanSpace ℝ (Fin n) ↦
      ENNReal.ofReal (isotropicGaussianPDF t z)) := SigmaFinite.withDensity_ofReal _
  have hmeas_g : Measurable fun z : EuclideanSpace ℝ (Fin n) ↦
      ENNReal.ofReal (isotropicGaussianPDF t z) :=
    (contDiff_isotropicGaussianPDF t (k := ⊤)).continuous.measurable.ennreal_ofReal
  have hprod : P.map (fun ω ↦ (X ω, Z ω)) = (P.map X).prod (P.map Z) :=
    (indepFun_iff_map_prod_eq_prod_map_map hX.aemeasurable hZ.aemeasurable).mp hindep
  have hjoint : P.map (fun ω ↦ (X ω, X ω + Z ω)) = ((P.map X).prod volume).withDensity
      (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
        ENNReal.ofReal (isotropicGaussianPDF t (p.2 - p.1))) := by
    have hcomp : (fun ω ↦ (X ω, X ω + Z ω)) = (awgnShearEquiv n) ∘ (fun ω ↦ (X ω, Z ω)) := rfl
    rw [hcomp, ← Measure.map_map (awgnShearEquiv n).measurable (hX.prodMk hZ), hprod, hZ_law,
      prod_withDensity_snd_aux (P.map X) volume hmeas_g,
      MeasurableEquiv.map_withDensity (awgnShearEquiv n),
      map_awgnShearEquiv_prod_volume (P.map X)]; rfl
  refine ⟨hjoint, ?_⟩
  have hXZ : Measurable (fun ω ↦ (X ω, X ω + Z ω)) := hX.prodMk (hX.add hZ)
  have hfst : (P.map (fun ω ↦ (X ω, X ω + Z ω))).fst = P.map X := by
    rw [Measure.fst, Measure.map_map measurable_fst hXZ]; rfl
  have hsnd : (P.map (fun ω ↦ (X ω, X ω + Z ω))).snd =
      volume.withDensity fun y ↦ ENNReal.ofReal (awgnMarginalPDF (P.map X) t y) := by
    rw [hjoint]; ext s hs
    have hpre : Prod.snd ⁻¹' s = (Set.univ : Set (EuclideanSpace ℝ (Fin n))) ×ˢ s := by
      ext ⟨x, y⟩; simp
    have hmeas_swap : AEMeasurable
        (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
          ENNReal.ofReal (isotropicGaussianPDF t (p.2 - p.1)))
        ((P.map X).prod (volume.restrict s)) :=
      (continuous_gaussian_swap_prod t).measurable.ennreal_ofReal.aemeasurable
    rw [Measure.snd_apply hs, withDensity_apply _ (measurable_snd hs), withDensity_apply _ hs,
      hpre, ← Measure.prod_restrict Set.univ s, Measure.restrict_univ,
      lintegral_prod_symm _ hmeas_swap]
    refine setLIntegral_congr_fun hs fun y _ ↦ ?_
    rw [awgnMarginalPDF_apply]
    exact (ofReal_integral_eq_lintegral_ofReal (integrable_isotropicGaussianPDF_sub (P.map X) t y)
      (ae_of_all _ fun x ↦ isotropicGaussianPDF_nonneg t (y - x))).symm
  have : SigmaFinite (volume.withDensity fun y : EuclideanSpace ℝ (Fin n) ↦
      ENNReal.ofReal (awgnMarginalPDF (P.map X) t y)) := SigmaFinite.withDensity_ofReal _
  rw [hfst, hsnd, prod_withDensity_snd_aux (P.map X) volume
    (continuous_awgnMarginalPDF (P.map X) t).measurable.ennreal_ofReal]; rfl

/-- Finiteness of random-variable mutual information `I(X; X + Z_t) ≠ ⊤` for an `L²` input `X` and
independent isotropic Gaussian noise `Z_t ∼ N(0, t I_n)` (`t > 0`). -/
theorem mutualInfoRV_awgn_ne_top {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P] {X Z : Ω → EuclideanSpace ℝ (Fin n)}
    (hX : Measurable X) (hZ : Measurable Z) (hindep : X ⟂ᵢ[P] Z)
    (hX2 : MemLp X 2 P) {t : ℝ} (ht : 0 < t)
    (hZ_law : P.map Z = volume.withDensity fun z ↦ ENNReal.ofReal (isotropicGaussianPDF t z)) :
    mutualInfoRV X (X + Z) P ≠ ⊤ := by
  have : IsProbabilityMeasure (P.map X) := ⟨by simp [Measure.map_apply hX MeasurableSet.univ]⟩
  have hX2_map : MemLp id 2 (P.map X) :=
    (memLp_map_measure_iff aestronglyMeasurable_id hX.aemeasurable).mpr hX2
  have ⟨hjoint, hmarg⟩ := map_prod_awgn_and_marginals hX hZ hindep hZ_law
  have ⟨hint, _⟩ := awgnMutualInfo_eq_densityKLDiv (P.map X) hX2_map ht
  rw [mutualInfoRV_def, mutualInfo_def]
  change klDiv (P.map fun ω ↦ (X ω, X ω + Z ω))
      ((P.map fun ω ↦ (X ω, X ω + Z ω)).fst.prod (P.map fun ω ↦ (X ω, X ω + Z ω)).snd) ≠ ⊤
  rw [hmarg, hjoint]
  exact klDiv_withDensity_ne_top (continuous_gaussian_swap_prod t).measurable
    ((continuous_awgnMarginalPDF (P.map X) t).comp continuous_snd).measurable
    (fun p ↦ isotropicGaussianPDF_nonneg t (p.2 - p.1))
    (fun p ↦ awgnMarginalPDF_pos (P.map X) ht p.2) hint

/-- **Random-variable mutual information bridge**: for an `L²` random vector `X` and independent
isotropic Gaussian noise `Z_t ∼ N(0, t I_n)` (`t > 0`), the analytic AWGN mutual information
`awgnMutualInfo (P.map X) t` equals `(mutualInfoRV X (X + Z_t) P).toReal`. -/
theorem awgnMutualInfo_eq_mutualInfoRV_toReal {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P] {X Z : Ω → EuclideanSpace ℝ (Fin n)}
    (hX : Measurable X) (hZ : Measurable Z) (hindep : X ⟂ᵢ[P] Z)
    (hX2 : MemLp X 2 P) {t : ℝ} (ht : 0 < t)
    (hZ_law : P.map Z = volume.withDensity fun z ↦ ENNReal.ofReal (isotropicGaussianPDF t z)) :
    awgnMutualInfo (P.map X) t = (mutualInfoRV X (X + Z) P).toReal := by
  have : IsProbabilityMeasure (P.map X) := ⟨by simp [Measure.map_apply hX MeasurableSet.univ]⟩
  have hX2_map : MemLp id 2 (P.map X) :=
    (memLp_map_measure_iff aestronglyMeasurable_id hX.aemeasurable).mpr hX2
  have ⟨hjoint, hmarg⟩ := map_prod_awgn_and_marginals hX hZ hindep hZ_law
  have ⟨hint, hkl⟩ := awgnMutualInfo_eq_densityKLDiv (P.map X) hX2_map ht
  have hXZ : Measurable fun ω ↦ (X ω, X ω + Z ω) := hX.prodMk (hX.add hZ)
  have hprob_joint : IsProbabilityMeasure (P.map fun ω ↦ (X ω, X ω + Z ω)) :=
    ⟨by rw [Measure.map_apply hXZ MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have hprob_f : IsProbabilityMeasure (((P.map X).prod volume).withDensity
      fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
        ENNReal.ofReal (isotropicGaussianPDF t (p.2 - p.1))) := hjoint ▸ hprob_joint
  have hprob_g : IsProbabilityMeasure (((P.map X).prod volume).withDensity
      fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
        ENNReal.ofReal (awgnMarginalPDF (P.map X) t p.2)) := hmarg ▸ inferInstance
  have hg_m : Measurable (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      awgnMarginalPDF (P.map X) t p.2) :=
    ((continuous_awgnMarginalPDF (P.map X) t).comp continuous_snd).measurable
  rw [mutualInfoRV_def, mutualInfo_def]
  change awgnMutualInfo (P.map X) t = (klDiv (P.map fun ω ↦ (X ω, X ω + Z ω))
    ((P.map fun ω ↦ (X ω, X ω + Z ω)).fst.prod (P.map fun ω ↦ (X ω, X ω + Z ω)).snd)).toReal
  rw [hmarg, hjoint,
    toReal_klDiv_withDensity_eq_densityKLDiv (continuous_gaussian_swap_prod t).measurable hg_m
      (fun p ↦ isotropicGaussianPDF_nonneg t (p.2 - p.1))
      (fun p ↦ awgnMarginalPDF_pos (P.map X) ht p.2) hint, hkl]

private lemma integrable_isotropicGaussianPDF_smul_id_vol {n : ℕ} (t : ℝ) :
    Integrable (fun z : EuclideanSpace ℝ (Fin n) ↦ isotropicGaussianPDF t z • z) volume :=
  ((integrable_isotropicGaussianPDF t).add
    (integrable_norm_sq_mul_isotropicGaussianPDF t)).mono'
    ((contDiff_isotropicGaussianPDF t (k := ⊤)).continuous.smul continuous_id).aestronglyMeasurable
    (ae_of_all _ fun z ↦ by
      rw [Pi.add_apply, norm_smul, Real.norm_of_nonneg (isotropicGaussianPDF_nonneg t z)]
      nlinarith [sq_nonneg (‖z‖ - 1), isotropicGaussianPDF_nonneg t z])

/-- **Gaussian maximum-entropy upper bound** on multivariate AWGN mutual information via Gibbs'
inequality: for every square-integrable probability measure `μ_X` on `EuclideanSpace ℝ (Fin n)`
and `t > 0`, `I(X; Y_t) ≤ tr(Cov(X)) / (2 t)`. -/
theorem awgnMutualInfo_le_trace_covMatrix_div {n : ℕ}
    (μX : Measure (EuclideanSpace ℝ (Fin n))) [IsProbabilityMeasure μX]
    (hX : MemLp id 2 μX) {t : ℝ} (ht : 0 < t) :
    awgnMutualInfo μX t ≤ (TauCeti.covMatrix μX).trace / (2 * t) := by
  cases n with
  | zero =>
    have hpdf : awgnMarginalPDF μX t = fun _ ↦ 1 := funext fun y ↦ by
      rw [awgnMarginalPDF_apply,
        show (fun x : EuclideanSpace ℝ (Fin 0) ↦ isotropicGaussianPDF t (y - x)) = fun _ ↦ 1 from
          funext fun x ↦ by
            rw [isotropicGaussianPDF_apply ht, finrank_euclideanSpace_fin]
            simp [Subsingleton.elim (y - x) 0],
        integral_const, probReal_univ, one_smul]
    rw [awgnMutualInfo_apply, awgnDiffEntropy_apply, hpdf, shannonDiffEntropy_apply,
      shannonDiffEntropy_awgnNoisePDF ht]; simp
  | succ m =>
    have hn_pos : (0 : ℝ) < (m + 1 : ℕ) := Nat.cast_pos.mpr (Nat.succ_pos m)
    set μ_mean : EuclideanSpace ℝ (Fin (m + 1)) := ∫ x, x ∂μX
    have htr_eq := integral_norm_sub_mean_sq_eq_trace_covMatrix μX hX
    set v : ℝ := (TauCeti.covMatrix μX).trace / ((m + 1 : ℕ) : ℝ)
    have hv_nn : 0 ≤ v := div_nonneg (htr_eq ▸ integral_nonneg fun _ ↦ sq_nonneg _) hn_pos.le
    set σ : ℝ := t + v; have hσ_pos : 0 < σ := by linarith
    let q : EuclideanSpace ℝ (Fin (m + 1)) → ℝ := fun y ↦ isotropicGaussianPDF σ (y - μ_mean)
    have hq_int : Integrable q volume := (integrable_isotropicGaussianPDF σ).comp_sub_right μ_mean
    have hq_one : ∫ y, q y = 1 := by
      rw [integral_sub_right_eq_self (isotropicGaussianPDF σ) μ_mean,
        integral_isotropicGaussianPDF hσ_pos]
    have hprod_m2 : Integrable (fun p : EuclideanSpace ℝ (Fin (m + 1)) ×
        EuclideanSpace ℝ (Fin (m + 1)) ↦
        ‖p.1 - μ_mean‖ ^ 2 * isotropicGaussianPDF t (p.1 - p.2)) (volume.prod μX) := by
      set C0 : ℝ := 4 * (1 + ‖μ_mean‖ ^ 2) *
        ((2 : ℝ) ^ (((m + 1 : ℕ) : ℝ) / 2) * (1 + 8 * t + 64 * t ^ 2))
      refine ((integrable_prod_one_add_norm_sq_mul_isotropicGaussianPDF μX hX
        (by positivity : 0 < 2 * t)).const_mul C0).mono'
        (((continuous_fst.sub continuous_const).norm.pow 2).mul
          (continuous_gaussian_sub_prod t)).aestronglyMeasurable
        (ae_of_all _ fun p ↦ ?_)
      rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (isotropicGaussianPDF_nonneg t _))]
      have htri1 : ‖p.1 - μ_mean‖ ^ 2 ≤ 2 * ‖p.1 - p.2‖ ^ 2 + 2 * ‖p.2 - μ_mean‖ ^ 2 := by
        simpa [sub_add_sub_cancel] using norm_add_sq_le_two_mul_add (p.1 - p.2) (p.2 - μ_mean)
      have htri2 := norm_sub_sq_le_two_mul_add p.2 μ_mean
      set A : ℝ := 4 * (1 + ‖μ_mean‖ ^ 2) * (1 + ‖p.2‖ ^ 2)
      have hA1 : 1 ≤ A := by dsimp only [A]; nlinarith [sq_nonneg ‖p.2‖, sq_nonneg ‖μ_mean‖]
      have hpoly : ‖p.1 - μ_mean‖ ^ 2 ≤ A * (1 + ‖p.1 - p.2‖ ^ 2) ^ 2 := by
        have ha : ‖p.1 - μ_mean‖ ^ 2 ≤ A + 2 * ‖p.1 - p.2‖ ^ 2 := by
          dsimp only [A]; nlinarith [sq_nonneg ‖p.2‖, sq_nonneg ‖μ_mean‖]
        nlinarith [le_mul_of_one_le_left (sq_nonneg ‖p.1 - p.2‖) hA1,
          show 0 ≤ A * (‖p.1 - p.2‖ ^ 2) ^ 2 by positivity,
          show A * (1 + ‖p.1 - p.2‖ ^ 2) ^ 2 =
            A + 2 * (A * ‖p.1 - p.2‖ ^ 2) + A * (‖p.1 - p.2‖ ^ 2) ^ 2 by ring]
      have hpdf := one_add_norm_sq_sq_mul_isotropicGaussianPDF_le ht (p.1 - p.2)
      have h1 : ‖p.1 - μ_mean‖ ^ 2 * isotropicGaussianPDF t (p.1 - p.2) ≤
          A * ((1 + ‖p.1 - p.2‖ ^ 2) ^ 2 * isotropicGaussianPDF t (p.1 - p.2)) := by
        nlinarith [isotropicGaussianPDF_nonneg t (p.1 - p.2)]
      dsimp only [C0, A] at h1 ⊢
      nlinarith [show 0 ≤ 4 * (1 + ‖μ_mean‖ ^ 2) * (1 + ‖p.2‖ ^ 2) by positivity]
    have hm2_eq_fun : (fun y ↦ ‖y - μ_mean‖ ^ 2 * awgnMarginalPDF μX t y) =
        fun y ↦ ∫ x, ‖y - μ_mean‖ ^ 2 * isotropicGaussianPDF t (y - x) ∂μX :=
      funext fun y ↦ by rw [awgnMarginalPDF_apply, ← integral_const_mul]
    have hm2_int : Integrable (fun y ↦ ‖y - μ_mean‖ ^ 2 * awgnMarginalPDF μX t y) volume :=
      hm2_eq_fun ▸ hprod_m2.integral_prod_left
    have hm2_val : ∫ y, ‖y - μ_mean‖ ^ 2 * awgnMarginalPDF μX t y = ((m + 1 : ℕ) : ℝ) * σ := by
      rw [hm2_eq_fun, integral_integral_swap hprod_m2]
      have hslice (x : EuclideanSpace ℝ (Fin (m + 1))) :
          ∫ y : EuclideanSpace ℝ (Fin (m + 1)),
            ‖y - μ_mean‖ ^ 2 * isotropicGaussianPDF t (y - x) =
            ((m + 1 : ℕ) : ℝ) * t + ‖x - μ_mean‖ ^ 2 := by
        rw [show (fun y : EuclideanSpace ℝ (Fin (m + 1)) ↦
              ‖y - μ_mean‖ ^ 2 * isotropicGaussianPDF t (y - x)) =
              fun y ↦ (fun z ↦ ‖z + (x - μ_mean)‖ ^ 2 * isotropicGaussianPDF t z) (y - x) by
            funext y; congr 2; abel,
          integral_sub_right_eq_self
            (fun z ↦ ‖z + (x - μ_mean)‖ ^ 2 * isotropicGaussianPDF t z) x]
        have hI1 := integrable_norm_sq_mul_isotropicGaussianPDF
          (E := EuclideanSpace ℝ (Fin (m + 1))) t
        have hI2 := ((integrable_isotropicGaussianPDF_smul_id_vol t).const_inner
          (x - μ_mean)).const_mul (2 : ℝ)
        have hI12 : Integrable (fun z ↦ ‖z‖ ^ 2 * isotropicGaussianPDF t z +
            2 * ⟪x - μ_mean, isotropicGaussianPDF t z • z⟫) volume := hI1.add hI2
        have hI3 := (integrable_isotropicGaussianPDF
          (E := EuclideanSpace ℝ (Fin (m + 1))) t).const_mul (‖x - μ_mean‖ ^ 2)
        rw [show (fun z : EuclideanSpace ℝ (Fin (m + 1)) ↦
              ‖z + (x - μ_mean)‖ ^ 2 * isotropicGaussianPDF t z) =
              fun z ↦ (‖z‖ ^ 2 * isotropicGaussianPDF t z +
                2 * ⟪x - μ_mean, isotropicGaussianPDF t z • z⟫) +
                ‖x - μ_mean‖ ^ 2 * isotropicGaussianPDF t z by
            funext z; rw [norm_add_sq_real, inner_smul_right, real_inner_comm]; ring,
          integral_add hI12 hI3, integral_add hI1 hI2, integral_const_mul,
          integral_const_mul, integral_isotropicGaussianPDF ht, mul_one,
          integral_inner (integrable_isotropicGaussianPDF_smul_id_vol t) (x - μ_mean),
          ← densityFirstMoment_def, densityFirstMoment_isotropicGaussianPDF, inner_zero_right,
          mul_zero, add_zero, ← densitySecondMoment_def, ← awgnNoisePDF_def,
          densitySecondMoment_awgnNoisePDF ht]
      simp_rw [hslice]
      have hX_cent : Integrable (fun x : EuclideanSpace ℝ (Fin (m + 1)) ↦ ‖x - μ_mean‖ ^ 2) μX :=
        (memLp_two_iff_integrable_sq_norm
          (aestronglyMeasurable_id.sub aestronglyMeasurable_const)).mp (hX.sub (memLp_const _))
      rw [integral_add (integrable_const _) hX_cent, integral_const, probReal_univ, one_smul,
        htr_eq]
      dsimp only [σ, v]; field_simp [hn_pos.ne']
    have hlogq_eq (y : EuclideanSpace ℝ (Fin (m + 1))) :
        awgnMarginalPDF μX t y * Real.log (q y) =
          (-((m + 1 : ℕ) : ℝ) / 2 * Real.log (2 * π * σ)) * awgnMarginalPDF μX t y -
            (2 * σ)⁻¹ * (‖y - μ_mean‖ ^ 2 * awgnMarginalPDF μX t y) := by
      dsimp only [q]
      rw [isotropicGaussianPDF_apply hσ_pos, finrank_euclideanSpace_fin,
        Real.log_mul (by positivity) (Real.exp_pos _).ne',
        Real.log_rpow (by positivity), Real.log_exp]; ring
    have hlogq_int : Integrable (fun y ↦ awgnMarginalPDF μX t y * Real.log (q y)) volume := by
      simp_rw [hlogq_eq]
      exact ((integrable_awgnMarginalPDF μX t).const_mul _).sub (hm2_int.const_mul _)
    have hlogq_val : ∫ y, awgnMarginalPDF μX t y * Real.log (q y) =
        -(((m + 1 : ℕ) : ℝ) / 2 * Real.log (2 * π * Real.exp 1 * σ)) := by
      simp_rw [hlogq_eq]
      rw [integral_sub ((integrable_awgnMarginalPDF μX t).const_mul _) (hm2_int.const_mul _),
        integral_const_mul, integral_const_mul, integral_awgnMarginalPDF_eq_one μX ht, mul_one,
        hm2_val, show 2 * π * Real.exp 1 * σ = (2 * π * σ) * Real.exp 1 by ring,
        Real.log_mul (by positivity) (Real.exp_pos 1).ne', Real.log_exp]
      field_simp [hσ_pos.ne']; ring
    have hgibbs : ∫ y, (awgnMarginalPDF μX t y - q y) ≤
        ∫ y, (awgnMarginalPDF μX t y * Real.log (awgnMarginalPDF μX t y) -
          awgnMarginalPDF μX t y * Real.log (q y)) :=
      integral_mono ((integrable_awgnMarginalPDF μX t).sub hq_int)
        ((integrable_awgnMarginalPDF_mul_log μX hX ht).sub hlogq_int) fun y ↦
          Real.sub_le_mul_log_sub_mul_log (awgnMarginalPDF_nonneg μX t y)
            (isotropicGaussianPDF_nonneg σ (y - μ_mean))
            fun h0 ↦ absurd h0 (isotropicGaussianPDF_pos hσ_pos (y - μ_mean)).ne'
    rw [integral_sub (integrable_awgnMarginalPDF μX t) hq_int,
      integral_awgnMarginalPDF_eq_one μX ht, hq_one, sub_self,
      integral_sub (integrable_awgnMarginalPDF_mul_log μX hX ht) hlogq_int, hlogq_val] at hgibbs
    have hmi_le : awgnMutualInfo μX t ≤ ((m + 1 : ℕ) : ℝ) / 2 * Real.log (σ / t) := by
      rw [awgnMutualInfo_apply, awgnDiffEntropy_apply, shannonDiffEntropy_apply,
        shannonDiffEntropy_awgnNoisePDF ht,
        show Real.log (σ / t) = Real.log (2 * π * Real.exp 1 * σ) -
          Real.log (2 * π * Real.exp 1 * t) by
            rw [← Real.log_div (by positivity) (by positivity)]
            congr 1; field_simp [ht.ne', Real.pi_ne_zero, (Real.exp_pos 1).ne']]
      linarith
    have hlog_bound : Real.log (σ / t) ≤ v / t := by
      have h1 := Real.log_le_sub_one_of_pos (div_pos hσ_pos ht)
      have h2 : σ / t - 1 = v / t := by dsimp only [σ]; field_simp [ht.ne']; ring
      linarith
    calc awgnMutualInfo μX t
        ≤ ((m + 1 : ℕ) : ℝ) / 2 * Real.log (σ / t) := hmi_le
      _ ≤ ((m + 1 : ℕ) : ℝ) / 2 * (v / t) := mul_le_mul_of_nonneg_left hlog_bound (by positivity)
      _ = (TauCeti.covMatrix μX).trace / (2 * t) := by
          dsimp only [v]; field_simp [hn_pos.ne', ht.ne']

/-- Asymptotic vanishing of multivariate AWGN mutual information in the high-noise limit:
`lim_{t → ∞} I(X; Y_t) = 0`. -/
theorem tendsto_awgnMutualInfo_atTop {n : ℕ} (μX : Measure (EuclideanSpace ℝ (Fin n)))
    [IsProbabilityMeasure μX] (hX : MemLp id 2 μX) :
    Tendsto (awgnMutualInfo μX) atTop (𝓝 0) := by
  refine squeeze_zero' (g := fun t : ℝ ↦ (TauCeti.covMatrix μX).trace / (2 * t))
    ((eventually_gt_atTop (0 : ℝ)).mono fun t ht ↦ awgnMutualInfo_nonneg μX hX ht)
    ((eventually_gt_atTop (0 : ℝ)).mono fun t ht ↦
      awgnMutualInfo_le_trace_covMatrix_div μX hX ht) ?_
  rw [show (fun t : ℝ ↦ (TauCeti.covMatrix μX).trace / (2 * t)) =
      fun t ↦ ((TauCeti.covMatrix μX).trace / 2) * t⁻¹ from funext fun _ ↦ by ring]
  simpa using tendsto_inv_atTop_zero.const_mul ((TauCeti.covMatrix μX).trace / 2)

/-- **General multivariate Fisher integral representation of mutual information** (`T > 0`):
for every square-integrable Borel probability measure `μ_X` on `EuclideanSpace ℝ (Fin n)`,
`I(X; Y_T) = (1 / 2) ∫_{t ∈ (T, ∞)} (n / t - J(Y_t)) dt`. -/
theorem awgnMutualInfo_eq_fisherIntegral {n : ℕ} (μX : Measure (EuclideanSpace ℝ (Fin n)))
    [IsProbabilityMeasure μX] (hX : MemLp id 2 μX) {T : ℝ} (hT : 0 < T) :
    awgnMutualInfo μX T = (1 / 2 : ℝ) * ∫ t in Ioi T, awgnFisherIntegrand μX t := by
  have hderiv : ∀ t ∈ Ici T,
      HasDerivAt (fun s ↦ -2 * awgnMutualInfo μX s) (awgnFisherIntegrand μX t) t := fun t ht ↦ by
    have ht_pos : 0 < t := hT.trans_le ht
    refine ((hasDerivAt_awgnMutualInfo μX hX ht_pos).const_mul (-2)).congr_deriv ?_
    rw [awgnFisherIntegrand_apply]; field_simp [ht_pos.ne']; ring
  have hnonneg : ∀ t ∈ Ioi T, 0 ≤ awgnFisherIntegrand μX t := fun t ht ↦ by
    rw [awgnFisherIntegrand_apply]; exact awgnFisherIntegrand_nonneg μX (hT.trans ht)
  have htend : Tendsto (fun s ↦ -2 * awgnMutualInfo μX s) atTop (𝓝 0) := by
    simpa using (tendsto_awgnMutualInfo_atTop μX hX).const_mul (-2)
  linarith [integral_Ioi_of_hasDerivAt_of_nonneg' hderiv hnonneg htend]

/-- **General multivariate I–MMSE integral representation of mutual information** (`T > 0`):
for every square-integrable Borel probability measure `μ_X` on `EuclideanSpace ℝ (Fin n)`,
`I(X; Y_T) = (1 / 2) ∫_{t ∈ (T, ∞)} (mmse(t) / t²) dt`. -/
theorem awgnMutualInfo_eq_mmseIntegral {n : ℕ} (μX : Measure (EuclideanSpace ℝ (Fin n)))
    [IsProbabilityMeasure μX] (hX : MemLp id 2 μX) {T : ℝ} (hT : 0 < T) :
    awgnMutualInfo μX T = (1 / 2 : ℝ) * ∫ t in Ioi T, awgnMMSE μX t / t ^ 2 := by
  rw [awgnMutualInfo_eq_fisherIntegral μX hX hT]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
  rw [awgnFisherIntegrand_apply]; exact awgnFisherIntegrand_eq_awgnMMSE_div_sq μX (hT.trans ht)

/-- **Random-variable multivariate Fisher integral representation**: for any `L²` random vector
`X : Ω → EuclideanSpace ℝ (Fin n)` and independent isotropic Gaussian noise `Z_T ∼ N(0, T I_n)`
(`T > 0`), `(mutualInfoRV X (X + Z_T) P).toReal = (1 / 2) ∫_{t ∈ (T, ∞)} (n / t - J(Y_t)) dt`. -/
theorem mutualInfoRV_awgn_toReal_eq_fisherIntegral {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P] {X Z : Ω → EuclideanSpace ℝ (Fin n)}
    (hX : Measurable X) (hZ : Measurable Z) (hindep : X ⟂ᵢ[P] Z)
    (hX2 : MemLp X 2 P) {T : ℝ} (hT : 0 < T)
    (hZ_law : P.map Z = volume.withDensity fun z ↦ ENNReal.ofReal (isotropicGaussianPDF T z)) :
    (mutualInfoRV X (X + Z) P).toReal =
      (1 / 2 : ℝ) * ∫ t in Ioi T, awgnFisherIntegrand (P.map X) t := by
  have : IsProbabilityMeasure (P.map X) := ⟨by simp [Measure.map_apply hX MeasurableSet.univ]⟩
  have hX2_map : MemLp id 2 (P.map X) :=
    (memLp_map_measure_iff aestronglyMeasurable_id hX.aemeasurable).mpr hX2
  rw [← awgnMutualInfo_eq_mutualInfoRV_toReal hX hZ hindep hX2 hT hZ_law]
  exact awgnMutualInfo_eq_fisherIntegral (P.map X) hX2_map hT

end MIBridgeAndIntegralRep

end Papers.arxiv_2510_05496
end
