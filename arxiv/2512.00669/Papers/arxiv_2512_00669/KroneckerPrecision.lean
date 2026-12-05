module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chelsea Drum, James. G. Nagy, Lucas Onisk,
   "Projected iterated Tikhonov regularization in low precision", arXiv:2512.00669,
   https://arxiv.org/abs/2512.00669v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.CompactSVD
public import PaperLib.LinearAlgebra.Matrix.Kronecker
public import PaperLib.NumericalAnalysis.FloatingPoint.Basic
public import PaperLib.NumericalAnalysis.FloatingPoint.Binade
public import PaperLib.NumericalAnalysis.FloatingPoint.BlockedDot
public import PaperLib.NumericalAnalysis.FloatingPoint.HighamGamma
public import PaperLib.NumericalAnalysis.FloatingPoint.IEEEFormat
public import PaperLib.NumericalAnalysis.FloatingPoint.MatrixError
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Kronecker Structure, Floating-Point Precision, and Effective Filter Factors (`arXiv:2512.00669`)

Formalization of the IEEE-754 low-precision arithmetic parameters,
floating-point perturbation bounds for inner products and effective filter ratios, effective filter
factor recovery, 1D *Spectra* Toeplitz Gaussian blur matrices and relative
noise level, 2D *Gauss* Kronecker SVD factorization and *Defocus*
Kronecker-sum matrix-vector action with entrywise rounding bounds, and Relative Reconstructive Error
(`RRE`) decomposition from Section 5 of C. Drum, J. G. Nagy, and L. Onisk, *Projected iterated
Tikhonov regularization in low precision* (`LowPrecPIT_paper.tex`).

## Main declarations

* **IEEE-754 parameters**: `binary{64,32,16}Format_bits`,
  `binary{64,32,16}Precision`, `binary{64,32,16}Precision_eq`, `binary{64,32,16}UnitRoundoff`,
  `binary{64,32,16}UnitRoundoff_eq_zpow`, `binary{64,32,16}UnitRoundoff_bounds`,
  `unitRoundoff_strictAnti`, `binary64UnitRoundoff_lt_binary32UnitRoundoff`,
  `binary32UnitRoundoff_lt_binary16UnitRoundoff`, `binary64UnitRoundoff_lt_binary16UnitRoundoff`,
  `isFloatRound_rnBinade_binary32`, `isFloatRound_rnBinade_binary16`.
* **Rounding & effective filter factors**: `abs_inner_sub_flDot_le`,
  `norm_sub_le_of_isFloatRound`, `norm_le_of_isFloatRound`, `abs_inner_sub_flDot_right_round_le`,
  `abs_inner_sub_flDot_both_round_le`, `abs_div_sub_div_le`, `abs_mul_div_sub_fl_le`,
  `effectiveFilterFactor`, `effectiveFilterFactor_eq_of_eq_sum`, `stationaryFilterFactor`,
  `nonstationaryFilterFactor`, `nonstationaryFilterFactor_const_eq`,
  `effectiveFilterFactor_nonstationary_eq`, `abs_effectiveFilterFactor_sub_div_flDot_le`,
  `abs_effectiveFilterFactor_sub_fl_le`, `abs_effectiveFilterFactor_sub_fl_le_of_isOrthonormalCols`.
* **1D Spectra, 2D Gauss/Defocus Kronecker & RRE**: `spectraMatrix`,
  `spectraDim`, `spectraSigma`, `spectraDefault_isSymm`, `spectraDefault_pos`,
  `relativeNoiseLevel`, `relativeNoiseLevel_eq_iff`, `relativeNoiseLevel_eq_one_iff`,
  `norm_sub_eq_of_relativeNoiseLevel`, `kronecker_svd_mul`, `kroneckerCompactSVD`,
  `isCompactSVD_kroneckerCompactSVD`, `defocusKroneckerApprox`,
  `defocusKroneckerApprox_mulVec_vec`, `defocusKroneckerApprox_two_eq_kroneckerSum`,
  `kroneckerSum_mulVec_vec`, `sum_kronecker_mulVec_vec`, `transpose_sum_kronecker_mulVec_vec`,
  `vecLinearEquiv_sum_mul_transpose`, `entryAbs_mul_mul_transpose_sub_flMatMul_le`,
  `exists_isCompactSVD_kroneckerCompactSVD_fin_four`, `relReconstError`,
  `relReconstError_sq_proj`, `relReconstError_proj_ge`.

## Source correspondence

* `LowPrecPIT_paper.tex`: `\label{effectiveFF}`, and Section 5.3.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2512_00669

open scoped InnerProductSpace Kronecker Matrix

/-! ### 1. Low-precision IEEE-754 parameters (Table 1) -/

section PrecisionParameters

/-- IEEE-754 `fp64`, `fp32`, and `fp16` bit widths `(11, 52)`, `(8, 23)`, and `(5, 10)`
(Table 1). -/
theorem binary64Format_bits :
    FloatingPoint.binary64Format.expBits = 11 ∧ FloatingPoint.binary64Format.fracBits = 52 := by
  simp [FloatingPoint.binary64Format_def]
theorem binary32Format_bits :
    FloatingPoint.binary32Format.expBits = 8 ∧ FloatingPoint.binary32Format.fracBits = 23 := by
  simp [FloatingPoint.binary32Format_def]
theorem binary16Format_bits :
    FloatingPoint.binary16Format.expBits = 5 ∧ FloatingPoint.binary16Format.fracBits = 10 := by
  simp [FloatingPoint.binary16Format_def]

/-- Canonical alias for IEEE-754 `fp64` significand precision (`p = 53`). -/
abbrev binary64Precision : ℕ := FloatingPoint.binary64Precision
/-- Canonical alias for IEEE-754 `fp32` significand precision (`p = 24`). -/
abbrev binary32Precision : ℕ := FloatingPoint.binary32Precision
/-- Canonical alias for IEEE-754 `fp16` significand precision (`p = 11`). -/
abbrev binary16Precision : ℕ := FloatingPoint.binary16Precision

theorem binary64Precision_eq : FloatingPoint.binary64Precision = 52 + 1 := by
  rw [FloatingPoint.binary64Precision_def]
theorem binary32Precision_eq : FloatingPoint.binary32Precision = 23 + 1 := rfl
theorem binary16Precision_eq : FloatingPoint.binary16Precision = 10 + 1 := rfl

/-- Canonical alias for IEEE-754 `fp64` unit roundoff (`2 ^ (-53)`). -/
noncomputable abbrev binary64UnitRoundoff : ℝ := FloatingPoint.binary64UnitRoundoff
/-- Canonical alias for IEEE-754 `fp32` unit roundoff (`2 ^ (-24)`). -/
noncomputable abbrev binary32UnitRoundoff : ℝ := FloatingPoint.binary32UnitRoundoff
/-- Canonical alias for IEEE-754 `fp16` unit roundoff (`2 ^ (-11)`). -/
noncomputable abbrev binary16UnitRoundoff : ℝ := FloatingPoint.binary16UnitRoundoff

theorem binary64UnitRoundoff_eq_zpow : FloatingPoint.binary64UnitRoundoff = (2 : ℝ) ^ (-53 : ℤ) :=
  FloatingPoint.binary64UnitRoundoff_eq
theorem binary32UnitRoundoff_eq_zpow : FloatingPoint.binary32UnitRoundoff =
    (2 : ℝ) ^ (-24 : ℤ) := by
  rw [FloatingPoint.binary32UnitRoundoff_eq]; norm_num
theorem binary16UnitRoundoff_eq_zpow : FloatingPoint.binary16UnitRoundoff =
    (2 : ℝ) ^ (-11 : ℤ) := by
  rw [FloatingPoint.binary16UnitRoundoff_eq]; norm_num

/-- Decimal enclosures matching Table 1: `1.11e-16`, `5.96e-8`, `4.88e-4`. -/
theorem binary64UnitRoundoff_bounds :
    (1.11 : ℝ) * 10 ^ (-16 : ℤ) < FloatingPoint.binary64UnitRoundoff ∧
      FloatingPoint.binary64UnitRoundoff < (1.12 : ℝ) * 10 ^ (-16 : ℤ) :=
  FloatingPoint.binary64UnitRoundoff_bounds
theorem binary32UnitRoundoff_bounds :
    (5.96 : ℝ) * 10 ^ (-8 : ℤ) < FloatingPoint.binary32UnitRoundoff ∧
      FloatingPoint.binary32UnitRoundoff < (5.97 : ℝ) * 10 ^ (-8 : ℤ) := by
  rw [FloatingPoint.binary32UnitRoundoff_eq]; norm_num
theorem binary16UnitRoundoff_bounds :
    (4.88 : ℝ) * 10 ^ (-4 : ℤ) < FloatingPoint.binary16UnitRoundoff ∧
      FloatingPoint.binary16UnitRoundoff < (4.89 : ℝ) * 10 ^ (-4 : ℤ) := by
  rw [FloatingPoint.binary16UnitRoundoff_eq]; norm_num

/-- Strict antitonicity of `FloatingPoint.unitRoundoff` and strict ordering
`binary64UnitRoundoff < binary32UnitRoundoff < binary16UnitRoundoff`. -/
theorem unitRoundoff_strictAnti : StrictAnti FloatingPoint.unitRoundoff :=
  FloatingPoint.unitRoundoff_strictAnti
theorem binary64UnitRoundoff_lt_binary32UnitRoundoff :
    FloatingPoint.binary64UnitRoundoff < FloatingPoint.binary32UnitRoundoff :=
  FloatingPoint.binary64UnitRoundoff_lt_binary32UnitRoundoff
theorem binary32UnitRoundoff_lt_binary16UnitRoundoff :
    FloatingPoint.binary32UnitRoundoff < FloatingPoint.binary16UnitRoundoff :=
  FloatingPoint.binary32UnitRoundoff_lt_binary16UnitRoundoff
theorem binary64UnitRoundoff_lt_binary16UnitRoundoff :
    FloatingPoint.binary64UnitRoundoff < FloatingPoint.binary16UnitRoundoff :=
  lt_trans FloatingPoint.binary64UnitRoundoff_lt_binary32UnitRoundoff
    FloatingPoint.binary32UnitRoundoff_lt_binary16UnitRoundoff

/-- IEEE-754 `rnBinade` projections in `binary32` and `binary16` satisfy `IsFloatRound`. -/
theorem isFloatRound_rnBinade_binary32 (x : ℝ) :
    FloatingPoint.IsFloatRound FloatingPoint.binary32UnitRoundoff x
      (FloatingPoint.rnBinade FloatingPoint.binary32Precision x) :=
  FloatingPoint.isFloatRound_rnBinade FloatingPoint.binary32Precision x
theorem isFloatRound_rnBinade_binary16 (x : ℝ) :
    FloatingPoint.IsFloatRound FloatingPoint.binary16UnitRoundoff x
      (FloatingPoint.rnBinade FloatingPoint.binary16Precision x) :=
  FloatingPoint.isFloatRound_rnBinade FloatingPoint.binary16Precision x

end PrecisionParameters

/-! ### 2. Inner-product and quotient rounding error bounds -/

section RoundingBounds

/-- Euclidean inner-product rounding bound on `EuclideanSpace ℝ (Fin d)`:
`|⟪u, v⟫_ℝ - flDot u.ofLp v.ofLp δ η| ≤ ((1 + u_prec)^d - 1) * ‖u‖ * ‖v‖`. -/
theorem abs_inner_sub_flDot_le {d : ℕ} (u v : EuclideanSpace ℝ (Fin d))
    (δ η : Fin d → ℝ) {u_prec : ℝ} (hu : 0 ≤ u_prec)
    (hδ : ∀ i, |δ i| ≤ u_prec) (hη : ∀ i, |η i| ≤ u_prec) :
    |⟪u, v⟫_ℝ - FloatingPoint.flDot u.ofLp v.ofLp δ η| ≤
      ((1 + u_prec) ^ d - 1) * ‖u‖ * ‖v‖ := by
  have hinner : ⟪u, v⟫_ℝ = ∑ i : Fin d, u.ofLp i * v.ofLp i := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [star_trivial, dotProduct]
    exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  rw [hinner]; exact FloatingPoint.abs_dot_sub_flDot_le_norm u v δ η hu hδ hη

/-- Euclidean norm error bound for entrywise `IsFloatRound u_prec` rounding:
`‖x_hat - x‖ ≤ u_prec * ‖x‖`. -/
theorem norm_sub_le_of_isFloatRound {d : ℕ} {u_prec : ℝ} (hu : 0 ≤ u_prec)
    {x x_hat : EuclideanSpace ℝ (Fin d)}
    (hx : ∀ i, FloatingPoint.IsFloatRound u_prec (x.ofLp i) (x_hat.ofLp i)) :
    ‖x_hat - x‖ ≤ u_prec * ‖x‖ := by
  have hsq : ‖x_hat - x‖ ^ 2 ≤ (u_prec * ‖x‖) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, mul_pow, EuclideanSpace.real_norm_sq_eq, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    simpa only [sq_abs, mul_pow, PiLp.sub_apply] using
      pow_le_pow_left₀ (abs_nonneg _) (hx i).abs_sub_le 2
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hu (norm_nonneg _))).mp hsq

/-- Euclidean norm propagation bound under entrywise `IsFloatRound u_prec` rounding:
`‖x_hat‖ ≤ (1 + u_prec) * ‖x‖`. -/
theorem norm_le_of_isFloatRound {d : ℕ} {u_prec : ℝ} (hu : 0 ≤ u_prec)
    {x x_hat : EuclideanSpace ℝ (Fin d)}
    (hx : ∀ i, FloatingPoint.IsFloatRound u_prec (x.ofLp i) (x_hat.ofLp i)) :
    ‖x_hat‖ ≤ (1 + u_prec) * ‖x‖ := by
  linarith [norm_sub_le_of_isFloatRound hu hx, norm_sub_norm_le x_hat x]

private lemma abs_inner_sub_flDot_step {u_prec : ℝ} (k : ℕ) (a b c : ℝ)
    (ha : a ≤ u_prec * c) (hb : b ≤ ((1 + u_prec) ^ k - 1) * (1 + u_prec) * c) :
    a + b ≤ ((1 + u_prec) ^ (k + 1) - 1) * c := by
  have halg : u_prec * c + ((1 + u_prec) ^ k - 1) * (1 + u_prec) * c =
      ((1 + u_prec) ^ (k + 1) - 1) * c := by rw [pow_succ]; ring
  linarith

/-- Euclidean inner-product rounding bound when `v_hat` is entrywise `IsFloatRound u_prec` from
`v`, giving `((1 + u_prec)^(d + 1) - 1) * ‖u‖ * ‖v‖`. -/
theorem abs_inner_sub_flDot_right_round_le {d : ℕ} (u v v_hat : EuclideanSpace ℝ (Fin d))
    (δ η : Fin d → ℝ) {u_prec : ℝ} (hu : 0 ≤ u_prec)
    (hv : ∀ i, FloatingPoint.IsFloatRound u_prec (v.ofLp i) (v_hat.ofLp i))
    (hδ : ∀ i, |δ i| ≤ u_prec) (hη : ∀ i, |η i| ≤ u_prec) :
    |⟪u, v⟫_ℝ - FloatingPoint.flDot u.ofLp v_hat.ofLp δ η| ≤
      ((1 + u_prec) ^ (d + 1) - 1) * ‖u‖ * ‖v‖ := by
  have hsplit : ⟪u, v⟫_ℝ - FloatingPoint.flDot u.ofLp v_hat.ofLp δ η =
      ⟪u, v - v_hat⟫_ℝ + (⟪u, v_hat⟫_ℝ - FloatingPoint.flDot u.ofLp v_hat.ofLp δ η) := by
    rw [inner_sub_right]; ring
  have h1 : |⟪u, v - v_hat⟫_ℝ| ≤ u_prec * (‖u‖ * ‖v‖) := by
    have hnv : ‖v - v_hat‖ ≤ u_prec * ‖v‖ := by
      rw [norm_sub_rev]; exact norm_sub_le_of_isFloatRound hu hv
    calc |⟪u, v - v_hat⟫_ℝ| ≤ ‖u‖ * ‖v - v_hat‖ := abs_real_inner_le_norm u (v - v_hat)
      _ ≤ ‖u‖ * (u_prec * ‖v‖) := mul_le_mul_of_nonneg_left hnv (norm_nonneg u)
      _ = u_prec * (‖u‖ * ‖v‖) := by ring
  have hpow_nn : 0 ≤ (1 + u_prec) ^ d - 1 := sub_nonneg.mpr (one_le_pow₀ (by linarith))
  have h2 : |⟪u, v_hat⟫_ℝ - FloatingPoint.flDot u.ofLp v_hat.ofLp δ η| ≤
      ((1 + u_prec) ^ d - 1) * (1 + u_prec) * (‖u‖ * ‖v‖) := by
    have hdot := abs_inner_sub_flDot_le u v_hat δ η hu hδ hη
    have hle := mul_le_mul_of_nonneg_left (norm_le_of_isFloatRound hu hv)
      (mul_nonneg hpow_nn (norm_nonneg u))
    linarith
  simpa only [mul_assoc] using le_trans (by rw [hsplit]; exact abs_add_le _ _)
    (abs_inner_sub_flDot_step d _ _ (‖u‖ * ‖v‖) h1 h2)

/-- Euclidean inner-product rounding bound when both `u_hat` and `v_hat` are entrywise
`IsFloatRound u_prec` from `u` and `v`, giving `((1 + u_prec)^(d + 2) - 1) * ‖u‖ * ‖v‖`. -/
theorem abs_inner_sub_flDot_both_round_le {d : ℕ}
    (u u_hat v v_hat : EuclideanSpace ℝ (Fin d)) (δ η : Fin d → ℝ)
    {u_prec : ℝ} (hu : 0 ≤ u_prec)
    (h_u : ∀ i, FloatingPoint.IsFloatRound u_prec (u.ofLp i) (u_hat.ofLp i))
    (h_v : ∀ i, FloatingPoint.IsFloatRound u_prec (v.ofLp i) (v_hat.ofLp i))
    (hδ : ∀ i, |δ i| ≤ u_prec) (hη : ∀ i, |η i| ≤ u_prec) :
    |⟪u, v⟫_ℝ - FloatingPoint.flDot u_hat.ofLp v_hat.ofLp δ η| ≤
      ((1 + u_prec) ^ (d + 2) - 1) * ‖u‖ * ‖v‖ := by
  have hsplit : ⟪u, v⟫_ℝ - FloatingPoint.flDot u_hat.ofLp v_hat.ofLp δ η =
      ⟪u - u_hat, v⟫_ℝ + (⟪u_hat, v⟫_ℝ - FloatingPoint.flDot u_hat.ofLp v_hat.ofLp δ η) := by
    rw [inner_sub_left]; ring
  have h1 : |⟪u - u_hat, v⟫_ℝ| ≤ u_prec * (‖u‖ * ‖v‖) := by
    have hnu : ‖u - u_hat‖ ≤ u_prec * ‖u‖ := by
      rw [norm_sub_rev]; exact norm_sub_le_of_isFloatRound hu h_u
    calc |⟪u - u_hat, v⟫_ℝ| ≤ ‖u - u_hat‖ * ‖v‖ := abs_real_inner_le_norm (u - u_hat) v
      _ ≤ (u_prec * ‖u‖) * ‖v‖ := mul_le_mul_of_nonneg_right hnu (norm_nonneg v)
      _ = u_prec * (‖u‖ * ‖v‖) := by ring
  have hpow_nn : 0 ≤ (1 + u_prec) ^ (d + 1) - 1 := sub_nonneg.mpr (one_le_pow₀ (by linarith))
  have h2 : |⟪u_hat, v⟫_ℝ - FloatingPoint.flDot u_hat.ofLp v_hat.ofLp δ η| ≤
      ((1 + u_prec) ^ (d + 1) - 1) * (1 + u_prec) * (‖u‖ * ‖v‖) := by
    have hdot := abs_inner_sub_flDot_right_round_le u_hat v v_hat δ η hu h_v hδ hη
    have hle := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (norm_le_of_isFloatRound hu h_u) hpow_nn) (norm_nonneg v)
    linarith
  simpa only [show d + 1 + 1 = d + 2 by ring, mul_assoc] using
    le_trans (by rw [hsplit]; exact abs_add_le _ _)
      (abs_inner_sub_flDot_step (d + 1) _ _ (‖u‖ * ‖v‖) h1 h2)

/-- Quotient perturbation bound: if `b ≠ 0`, `|a - aHat| ≤ ε_a`, and `|b - bHat| ≤ ε_b < |b|`,
then `|a / b - aHat / bHat| ≤ (ε_a * |b| + |a| * ε_b) / (|b| * (|b| - ε_b))`. -/
theorem abs_div_sub_div_le {a b aHat bHat ε_a ε_b : ℝ}
    (hb : b ≠ 0) (ha : |a - aHat| ≤ ε_a) (hb_err : |b - bHat| ≤ ε_b) (hεb : ε_b < |b|) :
    |a / b - aHat / bHat| ≤ (ε_a * |b| + |a| * ε_b) / (|b| * (|b| - ε_b)) := by
  have hεa_nn : 0 ≤ ε_a := le_trans (abs_nonneg _) ha
  have hεb_nn : 0 ≤ ε_b := le_trans (abs_nonneg _) hb_err
  have hsub_pos : 0 < |b| - ε_b := sub_pos.mpr hεb
  have hbHat_ge : |b| - ε_b ≤ |bHat| := by linarith [abs_sub_abs_le_abs_sub b bHat]
  have hbHat_ne : bHat ≠ 0 := abs_pos.mp (lt_of_lt_of_le hsub_pos hbHat_ge)
  have hid : a / b - aHat / bHat = ((a - aHat) * b + a * (bHat - b)) / (b * bHat) := by
    field_simp [hb, hbHat_ne]; ring
  rw [hid, abs_div, abs_mul]
  have hnum : |(a - aHat) * b + a * (bHat - b)| ≤ ε_a * |b| + |a| * ε_b := by
    calc |(a - aHat) * b + a * (bHat - b)| ≤ |(a - aHat) * b| + |a * (bHat - b)| := abs_add_le _ _
      _ = |a - aHat| * |b| + |a| * |b - bHat| := by rw [abs_mul, abs_mul, abs_sub_comm bHat b]
      _ ≤ ε_a * |b| + |a| * ε_b := by gcongr
  exact div_le_div₀ (by positivity) hnum (mul_pos (abs_pos.mpr hb) hsub_pos)
    (mul_le_mul_of_nonneg_left hbHat_ge (abs_nonneg b))

/-- Combined perturbation and IEEE rounding bound for `(a / b) * σ` under `IsFloatRound u_prec`
rounding on both `qHat` (quotient) and `ωHat` (product with `σ`). -/
theorem abs_mul_div_sub_fl_le {a b aHat bHat qHat ωHat σ ε_a ε_b u_prec : ℝ}
    (hu : 0 ≤ u_prec) (hb : b ≠ 0) (ha : |a - aHat| ≤ ε_a)
    (hb_err : |b - bHat| ≤ ε_b) (hεb : ε_b < |b|)
    (hq : FloatingPoint.IsFloatRound u_prec (aHat / bHat) qHat)
    (hω : FloatingPoint.IsFloatRound u_prec (qHat * σ) ωHat) :
    |(a / b) * σ - ωHat| ≤ ((ε_a * |b| + |a| * ε_b) / (|b| * (|b| - ε_b)) +
      ((1 + u_prec) ^ 2 - 1) * ((|a| + ε_a) / (|b| - ε_b))) * |σ| := by
  have hεa_nn : 0 ≤ ε_a := le_trans (abs_nonneg _) ha
  obtain ⟨δd, hδd, rfl⟩ := (FloatingPoint.isFloatRound_iff _ _ _).mp hq
  obtain ⟨δm, hδm, rfl⟩ := (FloatingPoint.isFloatRound_iff _ _ _).mp hω
  set θ : ℝ := (1 + δd) * (1 + δm) - 1
  have h1d : |1 + δd| ≤ 1 + u_prec := by linarith [abs_add_le 1 δd, show |(1 : ℝ)| = 1 by simp]
  have hθ : |θ| ≤ (1 + u_prec) ^ 2 - 1 := by
    calc |θ| = |(1 + δd) * δm + δd| := by simp only [θ]; ring_nf
      _ ≤ |1 + δd| * |δm| + |δd| := by rw [← abs_mul]; exact abs_add_le _ _
      _ ≤ (1 + u_prec) * u_prec + u_prec := by gcongr
      _ = (1 + u_prec) ^ 2 - 1 := by ring
  have hsub_pos : 0 < |b| - ε_b := sub_pos.mpr hεb
  have hbHat_ge : |b| - ε_b ≤ |bHat| := by linarith [abs_sub_abs_le_abs_sub b bHat]
  have haHat_le : |aHat| ≤ |a| + ε_a := by
    have htri : |aHat| - |a| ≤ |a - aHat| := by rw [abs_sub_comm]; exact abs_sub_abs_le_abs_sub _ _
    linarith
  have hquot_le : |aHat / bHat| ≤ (|a| + ε_a) / (|b| - ε_b) := by
    rw [abs_div]; exact div_le_div₀ (by positivity) haHat_le hsub_pos hbHat_ge
  have hdiv_err := abs_div_sub_div_le hb ha hb_err hεb
  have hsplit : (a / b) * σ - (aHat / bHat * (1 + δd)) * σ * (1 + δm) =
      ((a / b - aHat / bHat) - (aHat / bHat) * θ) * σ := by simp only [θ]; ring
  rw [hsplit, abs_mul]
  refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg σ)
  calc |a / b - aHat / bHat - aHat / bHat * θ|
      ≤ |a / b - aHat / bHat| + |aHat / bHat| * |θ| := by rw [← abs_mul]; exact abs_sub _ _
    _ ≤ (ε_a * |b| + |a| * ε_b) / (|b| * (|b| - ε_b)) +
          ((|a| + ε_a) / (|b| - ε_b)) * ((1 + u_prec) ^ 2 - 1) := by gcongr
    _ = _ := by ring

end RoundingBounds

/-! ### 3. Effective filter factors and recovery (Section 5.1) -/

section EffectiveFilterFactors

/-- Effective filter factor `ω_j = (⟪v_hat_j, y⟫_ℝ / ⟪u_hat_j, b_tilde⟫_ℝ) * σ_hat_j`
(`\label{effectiveFF}`, Section 5.1). -/
noncomputable def effectiveFilterFactor {q p : ℕ}
    (U_hat : Matrix (Fin q) (Fin p) ℝ) (σ_hat : Fin p → ℝ)
    (V_hat : Matrix (Fin p) (Fin p) ℝ) (b_tilde : EuclideanSpace ℝ (Fin q))
    (y : EuclideanSpace ℝ (Fin p)) (j : Fin p) : ℝ :=
  (⟪WithLp.toLp 2 (V_hat.col j), y⟫_ℝ / ⟪WithLp.toLp 2 (U_hat.col j), b_tilde⟫_ℝ) * σ_hat j

theorem effectiveFilterFactor_def {q p : ℕ}
    (U_hat : Matrix (Fin q) (Fin p) ℝ) (σ_hat : Fin p → ℝ)
    (V_hat : Matrix (Fin p) (Fin p) ℝ) (b_tilde : EuclideanSpace ℝ (Fin q))
    (y : EuclideanSpace ℝ (Fin p)) (j : Fin p) :
    effectiveFilterFactor U_hat σ_hat V_hat b_tilde y j =
      (⟪WithLp.toLp 2 (V_hat.col j), y⟫_ℝ / ⟪WithLp.toLp 2 (U_hat.col j), b_tilde⟫_ℝ) *
        σ_hat j := by rfl

@[simp, grind =] theorem effectiveFilterFactor_zero_y {q p : ℕ}
    (U_hat : Matrix (Fin q) (Fin p) ℝ) (σ_hat : Fin p → ℝ)
    (V_hat : Matrix (Fin p) (Fin p) ℝ) (b_tilde : EuclideanSpace ℝ (Fin q)) (j : Fin p) :
    effectiveFilterFactor U_hat σ_hat V_hat b_tilde 0 j = 0 := by simp [effectiveFilterFactor_def]

theorem effectiveFilterFactor_add_y {q p : ℕ}
    (U_hat : Matrix (Fin q) (Fin p) ℝ) (σ_hat : Fin p → ℝ)
    (V_hat : Matrix (Fin p) (Fin p) ℝ) (b_tilde : EuclideanSpace ℝ (Fin q))
    (y₁ y₂ : EuclideanSpace ℝ (Fin p)) (j : Fin p) :
    effectiveFilterFactor U_hat σ_hat V_hat b_tilde (y₁ + y₂) j =
      effectiveFilterFactor U_hat σ_hat V_hat b_tilde y₁ j +
        effectiveFilterFactor U_hat σ_hat V_hat b_tilde y₂ j := by
  simp only [effectiveFilterFactor_def, inner_add_right, add_div, add_mul]

theorem effectiveFilterFactor_smul_y {q p : ℕ}
    (U_hat : Matrix (Fin q) (Fin p) ℝ) (σ_hat : Fin p → ℝ)
    (V_hat : Matrix (Fin p) (Fin p) ℝ) (b_tilde : EuclideanSpace ℝ (Fin q))
    (c : ℝ) (y : EuclideanSpace ℝ (Fin p)) (j : Fin p) :
    effectiveFilterFactor U_hat σ_hat V_hat b_tilde (c • y) j =
      c * effectiveFilterFactor U_hat σ_hat V_hat b_tilde y j := by
  simp only [effectiveFilterFactor_def, inner_smul_right]; ring

/-- Orthonormal-column inner-product identity in `EuclideanSpace`. -/
theorem inner_toLp_col_eq_ite_of_isOrthonormalCols {n p : ℕ} {Q : Matrix (Fin n) (Fin p) ℝ}
    (hQ : Q.IsOrthonormalCols) (j i : Fin p) :
    ⟪WithLp.toLp 2 (Q.col j), WithLp.toLp 2 (Q.col i)⟫_ℝ = if j = i then 1 else 0 := by
  have hentry := congrFun (congrFun (Matrix.isOrthonormalCols_iff.mp hQ) j) i
  rw [EuclideanSpace.inner_toLp_toLp]
  simpa only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.col_apply, Matrix.one_apply,
    dotProduct, star_trivial, mul_comm] using hentry

theorem norm_toLp_col_eq_one_of_isOrthonormalCols {n p : ℕ} {Q : Matrix (Fin n) (Fin p) ℝ}
    (hQ : Q.IsOrthonormalCols) (j : Fin p) : ‖WithLp.toLp 2 (Q.col j)‖ = 1 := by
  have hsq : ‖WithLp.toLp 2 (Q.col j)‖ ^ 2 = 1 ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, inner_toLp_col_eq_ite_of_isOrthonormalCols hQ j j]; simp
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp hsq

/-- **Effective filter factor recovery**: for `V_hatᵀ * V_hat = 1` and a filtered expansion `y`,
`effectiveFilterFactor U_hat σ_hat V_hat b_tilde y j = ψ j`. -/
theorem effectiveFilterFactor_eq_of_eq_sum {q p : ℕ}
    (U_hat : Matrix (Fin q) (Fin p) ℝ) (σ_hat : Fin p → ℝ)
    (V_hat : Matrix (Fin p) (Fin p) ℝ) (b_tilde : EuclideanSpace ℝ (Fin q))
    (y : EuclideanSpace ℝ (Fin p)) (ψ : Fin p → ℝ) (j : Fin p) (hV : V_hatᵀ * V_hat = 1)
    (hy : y = ∑ i : Fin p, (ψ i * (⟪WithLp.toLp 2 (U_hat.col i), b_tilde⟫_ℝ / σ_hat i)) •
      WithLp.toLp 2 (V_hat.col i))
    (hσ : σ_hat j ≠ 0) (hb : ⟪WithLp.toLp 2 (U_hat.col j), b_tilde⟫_ℝ ≠ 0) :
    effectiveFilterFactor U_hat σ_hat V_hat b_tilde y j = ψ j := by
  have hV' : V_hat.IsOrthonormalCols := Matrix.isOrthonormalCols_iff.mpr hV
  have hinner_y : ⟪WithLp.toLp 2 (V_hat.col j), y⟫_ℝ =
      ψ j * (⟪WithLp.toLp 2 (U_hat.col j), b_tilde⟫_ℝ / σ_hat j) := by
    rw [hy, inner_sum, Finset.sum_eq_single j]
    · rw [inner_smul_right, inner_toLp_col_eq_ite_of_isOrthonormalCols hV' j j]; simp
    · intro i _ hij
      rw [inner_smul_right, inner_toLp_col_eq_ite_of_isOrthonormalCols hV' j i]; simp [hij.symm]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  rw [effectiveFilterFactor_def, hinner_y]; field_simp [hσ, hb]

/-- Stationary PIT filter factor `1 - (α ^ 2 / (σ_hat ^ 2 + α ^ 2)) ^ k` at iteration `k`. -/
noncomputable def stationaryFilterFactor (σ_hat α : ℝ) (k : ℕ) : ℝ :=
  1 - (α ^ 2 / (σ_hat ^ 2 + α ^ 2)) ^ k
theorem stationaryFilterFactor_def (σ_hat α : ℝ) (k : ℕ) :
    stationaryFilterFactor σ_hat α k = 1 - (α ^ 2 / (σ_hat ^ 2 + α ^ 2)) ^ k := by rfl

/-- Nonstationary PIT filter factor defined recursively by `ψ^{(0)} = 0` and
`ψ^{(k)} = w_k + (1 - w_k) * ψ^{(k-1)}` with `w_k = σ_hat ^ 2 / (σ_hat ^ 2 + (α k) ^ 2)`. -/
noncomputable def nonstationaryFilterFactor (σ_hat : ℝ) (α : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | k + 1 =>
      let w := σ_hat ^ 2 / (σ_hat ^ 2 + α (k + 1) ^ 2)
      w + (1 - w) * nonstationaryFilterFactor σ_hat α k

@[simp, grind =] theorem nonstationaryFilterFactor_zero (σ_hat : ℝ) (α : ℕ → ℝ) :
    nonstationaryFilterFactor σ_hat α 0 = 0 := by rfl

@[simp, grind =] theorem nonstationaryFilterFactor_succ (σ_hat : ℝ) (α : ℕ → ℝ) (k : ℕ) :
    nonstationaryFilterFactor σ_hat α (k + 1) =
      σ_hat ^ 2 / (σ_hat ^ 2 + α (k + 1) ^ 2) +
        (1 - σ_hat ^ 2 / (σ_hat ^ 2 + α (k + 1) ^ 2)) *
          nonstationaryFilterFactor σ_hat α k := by rfl

/-- Constant-parameter collapse `nonstationaryFilterFactor σ_hat (fun _ ↦ c) k =
stationaryFilterFactor σ_hat c k`. -/
theorem nonstationaryFilterFactor_const_eq {σ_hat c : ℝ} (hc : σ_hat ^ 2 + c ^ 2 ≠ 0) (k : ℕ) :
    nonstationaryFilterFactor σ_hat (fun _ ↦ c) k = stationaryFilterFactor σ_hat c k := by
  induction k with
  | zero => simp [stationaryFilterFactor_def]
  | succ m ih =>
    rw [nonstationaryFilterFactor_succ, ih, stationaryFilterFactor_def, stationaryFilterFactor_def]
    have h1w : 1 - σ_hat ^ 2 / (σ_hat ^ 2 + c ^ 2) = c ^ 2 / (σ_hat ^ 2 + c ^ 2) := by
      field_simp [hc]; ring
    have hsum : σ_hat ^ 2 / (σ_hat ^ 2 + c ^ 2) + c ^ 2 / (σ_hat ^ 2 + c ^ 2) = 1 := by
      field_simp [hc]
    rw [h1w, pow_succ (c ^ 2 / (σ_hat ^ 2 + c ^ 2)) m]; linear_combination hsum

/-- Effective filter factors recover `nonstationaryFilterFactor` on filtered PIT iterates. -/
theorem effectiveFilterFactor_nonstationary_eq {q p : ℕ}
    (U_hat : Matrix (Fin q) (Fin p) ℝ) (σ_hat : Fin p → ℝ)
    (V_hat : Matrix (Fin p) (Fin p) ℝ) (b_tilde : EuclideanSpace ℝ (Fin q))
    (α : Fin p → ℕ → ℝ) (k : ℕ) (y : EuclideanSpace ℝ (Fin p)) (j : Fin p)
    (hV : V_hatᵀ * V_hat = 1)
    (hy : y = ∑ i : Fin p, (nonstationaryFilterFactor (σ_hat i) (α i) k *
      (⟪WithLp.toLp 2 (U_hat.col i), b_tilde⟫_ℝ / σ_hat i)) • WithLp.toLp 2 (V_hat.col i))
    (hσ : σ_hat j ≠ 0) (hb : ⟪WithLp.toLp 2 (U_hat.col j), b_tilde⟫_ℝ ≠ 0) :
    effectiveFilterFactor U_hat σ_hat V_hat b_tilde y j =
      nonstationaryFilterFactor (σ_hat j) (α j) k :=
  effectiveFilterFactor_eq_of_eq_sum U_hat σ_hat V_hat b_tilde y
    (fun i ↦ nonstationaryFilterFactor (σ_hat i) (α i) k) j hV hy hσ hb

/-- Floating-point error bound for `(v_hat_j ⬝ y_hat) / (u_hat_j ⬝ b_tilde_hat) * σ_hat_j`
under entrywise `IsFloatRound u_prec` rounding and `FloatingPoint.flDot`. -/
theorem abs_effectiveFilterFactor_sub_div_flDot_le {q p : ℕ}
    (U_hat : Matrix (Fin q) (Fin p) ℝ) (σ_hat : Fin p → ℝ) (V_hat : Matrix (Fin p) (Fin p) ℝ)
    (b_tilde b_tilde_hat : EuclideanSpace ℝ (Fin q)) (y y_hat : EuclideanSpace ℝ (Fin p))
    (δ_y η_y : Fin p → ℝ) (δ_b η_b : Fin q → ℝ) {u_prec : ℝ} (hu : 0 ≤ u_prec) (j : Fin p)
    (hy : ∀ i, FloatingPoint.IsFloatRound u_prec (y.ofLp i) (y_hat.ofLp i))
    (hb_r : ∀ i, FloatingPoint.IsFloatRound u_prec (b_tilde.ofLp i) (b_tilde_hat.ofLp i))
    (hδy : ∀ i, |δ_y i| ≤ u_prec) (hηy : ∀ i, |η_y i| ≤ u_prec)
    (hδb : ∀ i, |δ_b i| ≤ u_prec) (hηb : ∀ i, |η_b i| ≤ u_prec)
    (hb : ⟪WithLp.toLp 2 (U_hat.col j), b_tilde⟫_ℝ ≠ 0)
    (hεb : ((1 + u_prec) ^ (q + 1) - 1) * ‖WithLp.toLp 2 (U_hat.col j)‖ * ‖b_tilde‖ <
      |⟪WithLp.toLp 2 (U_hat.col j), b_tilde⟫_ℝ|) :
    |effectiveFilterFactor U_hat σ_hat V_hat b_tilde y j -
        (FloatingPoint.flDot (V_hat.col j) y_hat.ofLp δ_y η_y /
          FloatingPoint.flDot (U_hat.col j) b_tilde_hat.ofLp δ_b η_b) * σ_hat j| ≤
      ((((1 + u_prec) ^ (p + 1) - 1) * ‖WithLp.toLp 2 (V_hat.col j)‖ * ‖y‖ *
          |⟪WithLp.toLp 2 (U_hat.col j), b_tilde⟫_ℝ| + |⟪WithLp.toLp 2 (V_hat.col j), y⟫_ℝ| *
          (((1 + u_prec) ^ (q + 1) - 1) * ‖WithLp.toLp 2 (U_hat.col j)‖ * ‖b_tilde‖)) /
        (|⟪WithLp.toLp 2 (U_hat.col j), b_tilde⟫_ℝ| * (|⟪WithLp.toLp 2 (U_hat.col j), b_tilde⟫_ℝ| -
          ((1 + u_prec) ^ (q + 1) - 1) * ‖WithLp.toLp 2 (U_hat.col j)‖ * ‖b_tilde‖))) *
        |σ_hat j| := by
  rw [effectiveFilterFactor_def, ← sub_mul, abs_mul]
  exact mul_le_mul_of_nonneg_right (abs_div_sub_div_le hb
    (abs_inner_sub_flDot_right_round_le _ y y_hat δ_y η_y hu hy hδy hηy)
    (abs_inner_sub_flDot_right_round_le _ b_tilde b_tilde_hat δ_b η_b hu hb_r hδb hηb) hεb)
    (abs_nonneg _)

/-- Full floating-point error bound for the rounded effective filter ratio `ωHat`, including
quotient `qHat` and product `ωHat` `IsFloatRound u_prec` rounding. -/
theorem abs_effectiveFilterFactor_sub_fl_le {q p : ℕ}
    (U_hat : Matrix (Fin q) (Fin p) ℝ) (σ_hat : Fin p → ℝ) (V_hat : Matrix (Fin p) (Fin p) ℝ)
    (b_tilde b_tilde_hat : EuclideanSpace ℝ (Fin q)) (y y_hat : EuclideanSpace ℝ (Fin p))
    (δ_y η_y : Fin p → ℝ) (δ_b η_b : Fin q → ℝ) (qHat ωHat : ℝ)
    {u_prec : ℝ} (hu : 0 ≤ u_prec) (j : Fin p)
    (hy : ∀ i, FloatingPoint.IsFloatRound u_prec (y.ofLp i) (y_hat.ofLp i))
    (hb_r : ∀ i, FloatingPoint.IsFloatRound u_prec (b_tilde.ofLp i) (b_tilde_hat.ofLp i))
    (hδy : ∀ i, |δ_y i| ≤ u_prec) (hηy : ∀ i, |η_y i| ≤ u_prec)
    (hδb : ∀ i, |δ_b i| ≤ u_prec) (hηb : ∀ i, |η_b i| ≤ u_prec)
    (hb : ⟪WithLp.toLp 2 (U_hat.col j), b_tilde⟫_ℝ ≠ 0)
    (hεb : ((1 + u_prec) ^ (q + 1) - 1) * ‖WithLp.toLp 2 (U_hat.col j)‖ * ‖b_tilde‖ <
      |⟪WithLp.toLp 2 (U_hat.col j), b_tilde⟫_ℝ|)
    (hq : FloatingPoint.IsFloatRound u_prec (FloatingPoint.flDot (V_hat.col j) y_hat.ofLp δ_y η_y /
      FloatingPoint.flDot (U_hat.col j) b_tilde_hat.ofLp δ_b η_b) qHat)
    (hω : FloatingPoint.IsFloatRound u_prec (qHat * σ_hat j) ωHat) :
    |effectiveFilterFactor U_hat σ_hat V_hat b_tilde y j - ωHat| ≤
      ((((1 + u_prec) ^ (p + 1) - 1) * ‖WithLp.toLp 2 (V_hat.col j)‖ * ‖y‖ *
          |⟪WithLp.toLp 2 (U_hat.col j), b_tilde⟫_ℝ| + |⟪WithLp.toLp 2 (V_hat.col j), y⟫_ℝ| *
          (((1 + u_prec) ^ (q + 1) - 1) * ‖WithLp.toLp 2 (U_hat.col j)‖ * ‖b_tilde‖)) /
        (|⟪WithLp.toLp 2 (U_hat.col j), b_tilde⟫_ℝ| * (|⟪WithLp.toLp 2 (U_hat.col j), b_tilde⟫_ℝ| -
          ((1 + u_prec) ^ (q + 1) - 1) * ‖WithLp.toLp 2 (U_hat.col j)‖ * ‖b_tilde‖)) +
        ((1 + u_prec) ^ 2 - 1) * ((|⟪WithLp.toLp 2 (V_hat.col j), y⟫_ℝ| +
          ((1 + u_prec) ^ (p + 1) - 1) * ‖WithLp.toLp 2 (V_hat.col j)‖ * ‖y‖) /
          (|⟪WithLp.toLp 2 (U_hat.col j), b_tilde⟫_ℝ| -
            ((1 + u_prec) ^ (q + 1) - 1) * ‖WithLp.toLp 2 (U_hat.col j)‖ * ‖b_tilde‖))) *
        |σ_hat j| :=
  abs_mul_div_sub_fl_le hu hb
    (abs_inner_sub_flDot_right_round_le _ y y_hat δ_y η_y hu hy hδy hηy)
    (abs_inner_sub_flDot_right_round_le _ b_tilde b_tilde_hat δ_b η_b hu hb_r hδb hηb) hεb hq hω

/-- Specialization of `abs_effectiveFilterFactor_sub_fl_le` when `U_hat` and `V_hat` have
orthonormal columns. -/
theorem abs_effectiveFilterFactor_sub_fl_le_of_isOrthonormalCols {q p : ℕ}
    {U_hat : Matrix (Fin q) (Fin p) ℝ} (σ_hat : Fin p → ℝ) {V_hat : Matrix (Fin p) (Fin p) ℝ}
    (hU : U_hat.IsOrthonormalCols) (hV : V_hat.IsOrthonormalCols)
    (b_tilde b_tilde_hat : EuclideanSpace ℝ (Fin q)) (y y_hat : EuclideanSpace ℝ (Fin p))
    (δ_y η_y : Fin p → ℝ) (δ_b η_b : Fin q → ℝ) (qHat ωHat : ℝ)
    {u_prec : ℝ} (hu : 0 ≤ u_prec) (j : Fin p)
    (hy : ∀ i, FloatingPoint.IsFloatRound u_prec (y.ofLp i) (y_hat.ofLp i))
    (hb_r : ∀ i, FloatingPoint.IsFloatRound u_prec (b_tilde.ofLp i) (b_tilde_hat.ofLp i))
    (hδy : ∀ i, |δ_y i| ≤ u_prec) (hηy : ∀ i, |η_y i| ≤ u_prec)
    (hδb : ∀ i, |δ_b i| ≤ u_prec) (hηb : ∀ i, |η_b i| ≤ u_prec)
    (hb : ⟪WithLp.toLp 2 (U_hat.col j), b_tilde⟫_ℝ ≠ 0)
    (hεb : ((1 + u_prec) ^ (q + 1) - 1) * ‖b_tilde‖ <
      |⟪WithLp.toLp 2 (U_hat.col j), b_tilde⟫_ℝ|)
    (hq : FloatingPoint.IsFloatRound u_prec (FloatingPoint.flDot (V_hat.col j) y_hat.ofLp δ_y η_y /
      FloatingPoint.flDot (U_hat.col j) b_tilde_hat.ofLp δ_b η_b) qHat)
    (hω : FloatingPoint.IsFloatRound u_prec (qHat * σ_hat j) ωHat) :
    |effectiveFilterFactor U_hat σ_hat V_hat b_tilde y j - ωHat| ≤
      ((((1 + u_prec) ^ (p + 1) - 1) * ‖y‖ * |⟪WithLp.toLp 2 (U_hat.col j), b_tilde⟫_ℝ| +
        |⟪WithLp.toLp 2 (V_hat.col j), y⟫_ℝ| * (((1 + u_prec) ^ (q + 1) - 1) * ‖b_tilde‖)) /
        (|⟪WithLp.toLp 2 (U_hat.col j), b_tilde⟫_ℝ| * (|⟪WithLp.toLp 2 (U_hat.col j), b_tilde⟫_ℝ| -
          ((1 + u_prec) ^ (q + 1) - 1) * ‖b_tilde‖)) +
        ((1 + u_prec) ^ 2 - 1) *
          ((|⟪WithLp.toLp 2 (V_hat.col j), y⟫_ℝ| + ((1 + u_prec) ^ (p + 1) - 1) * ‖y‖) /
          (|⟪WithLp.toLp 2 (U_hat.col j), b_tilde⟫_ℝ| -
            ((1 + u_prec) ^ (q + 1) - 1) * ‖b_tilde‖))) *
        |σ_hat j| := by
  have hnu := norm_toLp_col_eq_one_of_isOrthonormalCols hU j
  have hnv := norm_toLp_col_eq_one_of_isOrthonormalCols hV j
  simpa [hnu, hnv] using abs_effectiveFilterFactor_sub_fl_le U_hat σ_hat V_hat b_tilde b_tilde_hat
    y y_hat δ_y η_y δ_b η_b qHat ωHat hu j hy hb_r hδy hηy hδb hηb hb
    (by simpa [hnu] using hεb) hq hω

end EffectiveFilterFactors

/-! ### 4. 1D Spectra Toeplitz Gaussian blur matrix & relative noise level -/

section SpectraMatrix

/-- 1D *Spectra* symmetric Toeplitz Gaussian blur matrix of size `N × N` with blur parameter `ρ`. -/
noncomputable def spectraMatrix (N : ℕ) (ρ : ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun (i j : Fin N) ↦ (1 / (ρ * Real.sqrt (2 * Real.pi))) *
    Real.exp (-((((i : ℕ) : ℝ) - ((j : ℕ) : ℝ)) ^ 2) / (2 * ρ ^ 2))

theorem spectraMatrix_def (N : ℕ) (ρ : ℝ) :
    spectraMatrix N ρ = Matrix.of fun (i j : Fin N) ↦ (1 / (ρ * Real.sqrt (2 * Real.pi))) *
      Real.exp (-((((i : ℕ) : ℝ) - ((j : ℕ) : ℝ)) ^ 2) / (2 * ρ ^ 2)) := by rfl

@[simp, grind =] theorem spectraMatrix_apply (N : ℕ) (ρ : ℝ) (i j : Fin N) :
    spectraMatrix N ρ i j = (1 / (ρ * Real.sqrt (2 * Real.pi))) *
      Real.exp (-((((i : ℕ) : ℝ) - ((j : ℕ) : ℝ)) ^ 2) / (2 * ρ ^ 2)) := by rfl

theorem spectraMatrix_isSymm (N : ℕ) (ρ : ℝ) : (spectraMatrix N ρ).IsSymm :=
  Matrix.IsSymm.ext fun i j ↦ by simp only [spectraMatrix_apply]; congr 2; ring

theorem spectraMatrix_toeplitz (N : ℕ) (ρ : ℝ) {i₁ j₁ k : ℕ} (hi : i₁ + k < N) (hj : j₁ + k < N) :
    spectraMatrix N ρ ⟨i₁ + k, hi⟩ ⟨j₁ + k, hj⟩ =
      spectraMatrix N ρ ⟨i₁, lt_of_le_of_lt (Nat.le_add_right i₁ k) hi⟩
        ⟨j₁, lt_of_le_of_lt (Nat.le_add_right j₁ k) hj⟩ := by
  simp only [spectraMatrix_apply]; congr 2; push_cast; ring

theorem spectraMatrix_pos {N : ℕ} {ρ : ℝ} (hρ : 0 < ρ) (i j : Fin N)
    : 0 < spectraMatrix N ρ i j := by
  rw [spectraMatrix_apply]; have hpi : 0 < Real.pi := Real.pi_pos; positivity
theorem spectraMatrix_nonneg {N : ℕ} {ρ : ℝ} (hρ : 0 ≤ ρ) (i j : Fin N) : 0 ≤
    spectraMatrix N ρ i j := by
  rw [spectraMatrix_apply]; have hpi : 0 ≤ Real.pi := Real.pi_pos.le; positivity
theorem spectraMatrix_diag (N : ℕ) (ρ : ℝ) (i : Fin N) :
    spectraMatrix N ρ i i = 1 / (ρ * Real.sqrt (2 * Real.pi)) := by simp [spectraMatrix_apply]
theorem spectraMatrix_le_diag {N : ℕ} {ρ : ℝ} (hρ : 0 < ρ) (i j : Fin N) :
    spectraMatrix N ρ i j ≤ spectraMatrix N ρ i i := by
  rw [spectraMatrix_apply, spectraMatrix_diag]
  have hpi : 0 < Real.pi := Real.pi_pos
  have hc : 0 < 1 / (ρ * Real.sqrt (2 * Real.pi)) := by positivity
  have hexp : Real.exp (-((((i : ℕ) : ℝ) - ((j : ℕ) : ℝ)) ^ 2) / (2 * ρ ^ 2)) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)
  simpa only [mul_one] using mul_le_mul_of_nonneg_left hexp hc.le

/-- Standard dimension `64` of the 1D *Spectra* Gaussian blur benchmark. -/
def spectraDim : ℕ := 64
theorem spectraDim_def : spectraDim = 64 := by rfl
/-- Standard blur width `ρ = 2` of the 1D *Spectra* Gaussian blur benchmark. -/
def spectraSigma : ℝ := 2
theorem spectraSigma_def : spectraSigma = 2 := by rfl
theorem spectraDefault_isSymm : (spectraMatrix spectraDim spectraSigma).IsSymm :=
  spectraMatrix_isSymm spectraDim spectraSigma
theorem spectraDefault_pos (i j : Fin spectraDim) :
    0 < spectraMatrix spectraDim spectraSigma i j := by
  rw [spectraSigma_def]; exact spectraMatrix_pos (by norm_num) i j

/-- Relative percentage noise level `μ = 100 * (‖e‖ / ‖b_true‖)` (`b = b_true + e`, line 544). -/
noncomputable def relativeNoiseLevel {n : ℕ} (e b_true : EuclideanSpace ℝ (Fin n)) : ℝ :=
  100 * (‖e‖ / ‖b_true‖)
theorem relativeNoiseLevel_def {n : ℕ} (e b_true : EuclideanSpace ℝ (Fin n)) :
    relativeNoiseLevel e b_true = 100 * (‖e‖ / ‖b_true‖) := by rfl
theorem relativeNoiseLevel_nonneg {n : ℕ} (e b_true : EuclideanSpace ℝ (Fin n)) :
    0 ≤ relativeNoiseLevel e b_true := by
  rw [relativeNoiseLevel_def]; positivity

/-- When `b_true ≠ 0`, `relativeNoiseLevel e b_true = μ ↔ ‖e‖ = (μ / 100) * ‖b_true‖`. -/
theorem relativeNoiseLevel_eq_iff {n : ℕ} {e b_true : EuclideanSpace ℝ (Fin n)}
    (hb : b_true ≠ 0) (μ : ℝ) : relativeNoiseLevel e b_true = μ ↔ ‖e‖ = (μ / 100) * ‖b_true‖ := by
  have hnb : ‖b_true‖ ≠ 0 := norm_ne_zero_iff.mpr hb
  rw [relativeNoiseLevel_def]
  exact ⟨fun h ↦ by field_simp [hnb] at h ⊢; linarith, fun h ↦ by rw [h]; field_simp [hnb]⟩

/-- `1%` relative noise level characterization (`μ = 1 ↔ ‖e‖ = (1 / 100) * ‖b_true‖`). -/
theorem relativeNoiseLevel_eq_one_iff {n : ℕ} {e b_true : EuclideanSpace ℝ (Fin n)}
    (hb : b_true ≠ 0) : relativeNoiseLevel e b_true = 1 ↔ ‖e‖ = (1 / 100 : ℝ) * ‖b_true‖ :=
  relativeNoiseLevel_eq_iff hb 1

/-- For `b = b_true + e` with `b_true ≠ 0` and `relativeNoiseLevel e b_true = μ`,
`‖b - b_true‖ = (μ / 100) * ‖b_true‖`. -/
theorem norm_sub_eq_of_relativeNoiseLevel {n : ℕ} {b b_true e : EuclideanSpace ℝ (Fin n)}
    (hb_eq : b = b_true + e) (hb : b_true ≠ 0) {μ : ℝ} (hμ : relativeNoiseLevel e b_true = μ) :
    ‖b - b_true‖ = (μ / 100) * ‖b_true‖ := by
  rw [hb_eq, add_sub_cancel_left]; exact (relativeNoiseLevel_eq_iff hb μ).mp hμ

end SpectraMatrix

/-! ### 5. Gauss Kronecker SVD and Defocus Kronecker sums -/

section KroneckerSVDAndSum

/-- **Gauss Kronecker SVD factorization** (Section 5.3, line 608):
`(U_r * S_r * V_rᵀ) ⊗ₖ (U_c * S_c * V_cᵀ) = (U_r ⊗ₖ U_c) * (S_r ⊗ₖ S_c) * (V_r ⊗ₖ V_c)ᵀ`. -/
theorem kronecker_svd_mul {R m₁ r₁ s₁ n₁ m₂ r₂ s₂ n₂ : Type*} [CommSemiring R]
    [Fintype r₁] [Fintype s₁] [Fintype r₂] [Fintype s₂]
    (U_r : Matrix m₁ r₁ R) (S_r : Matrix r₁ s₁ R) (V_r : Matrix n₁ s₁ R)
    (U_c : Matrix m₂ r₂ R) (S_c : Matrix r₂ s₂ R) (V_c : Matrix n₂ s₂ R) :
    (U_r * S_r * V_rᵀ) ⊗ₖ (U_c * S_c * V_cᵀ) = (U_r ⊗ₖ U_c) * (S_r ⊗ₖ S_c) * (V_r ⊗ₖ V_c)ᵀ := by
  rw [Matrix.mul_kronecker_mul, Matrix.mul_kronecker_mul, Matrix.transpose_kronecker]

theorem isOrthonormalCols_kronecker {m₁ n₁ m₂ n₂ R : Type*}
    [Fintype m₁] [Fintype m₂] [DecidableEq n₁] [DecidableEq n₂] [CommSemiring R]
    {U_r : Matrix m₁ n₁ R} {U_c : Matrix m₂ n₂ R}
    (h_r : U_r.IsOrthonormalCols) (h_c : U_c.IsOrthonormalCols)
      : (U_r ⊗ₖ U_c).IsOrthonormalCols := by
  rw [Matrix.isOrthonormalCols_iff, Matrix.transpose_kronecker, ← Matrix.mul_kronecker_mul,
    Matrix.isOrthonormalCols_iff.mp h_r, Matrix.isOrthonormalCols_iff.mp h_c,
    Matrix.one_kronecker_one]

theorem mem_orthogonalGroup_kronecker {m₁ m₂ : Type*}
    [Fintype m₁] [DecidableEq m₁] [Fintype m₂] [DecidableEq m₂]
    {U_r : Matrix m₁ m₁ ℝ} {U_c : Matrix m₂ m₂ ℝ}
    (h_r : U_r ∈ Matrix.orthogonalGroup m₁ ℝ) (h_c : U_c ∈ Matrix.orthogonalGroup m₂ ℝ) :
    U_r ⊗ₖ U_c ∈ Matrix.orthogonalGroup (m₁ × m₂) ℝ := by
  rw [Matrix.mem_orthogonalGroup_iff, Matrix.transpose_kronecker, ← Matrix.mul_kronecker_mul,
    (Matrix.mem_orthogonalGroup_iff _ _).mp h_r, (Matrix.mem_orthogonalGroup_iff _ _).mp h_c,
    Matrix.one_kronecker_one]

theorem kronecker_compactSVD_eval {m₁ n₁ r₁ m₂ n₂ r₂ : ℕ}
    (D_r : Matrix.CompactSVD m₁ n₁ r₁) (D_c : Matrix.CompactSVD m₂ n₂ r₂) :
    D_r.eval ⊗ₖ D_c.eval = (D_r.U ⊗ₖ D_c.U) *
      Matrix.diagonal (fun p : Fin r₁ × Fin r₂ ↦ D_r.s p.1 * D_c.s p.2) * (D_r.V ⊗ₖ D_c.V)ᵀ := by
  rw [Matrix.CompactSVD.eval_def, Matrix.CompactSVD.eval_def, kronecker_svd_mul,
    Matrix.diagonal_kronecker_diagonal]

theorem isOrthonormalCols_reindex {m n m' n' R : Type*}
    [Fintype m] [Fintype m'] [DecidableEq n] [DecidableEq n'] [Semiring R]
    (e₁ : m ≃ m') (e₂ : n ≃ n') {Q : Matrix m n R} (hQ : Q.IsOrthonormalCols) :
    (Matrix.reindex e₁ e₂ Q).IsOrthonormalCols := by
  rw [Matrix.isOrthonormalCols_iff] at hQ ⊢
  rw [Matrix.reindex_apply, Matrix.transpose_submatrix,
    Matrix.submatrix_mul_equiv Qᵀ Q e₂.symm e₁.symm e₂.symm, hQ, Matrix.submatrix_one_equiv]

/-- Reindexed `Fin (r₁ * r₂)` compact SVD constructor for `D_r ⊗ₖ D_c` via `finProdFinEquiv`. -/
def kroneckerCompactSVD {m₁ n₁ r₁ m₂ n₂ r₂ : ℕ}
    (D_r : Matrix.CompactSVD m₁ n₁ r₁) (D_c : Matrix.CompactSVD m₂ n₂ r₂) :
    Matrix.CompactSVD (m₁ * m₂) (n₁ * n₂) (r₁ * r₂) where
  U := Matrix.reindex finProdFinEquiv finProdFinEquiv (D_r.U ⊗ₖ D_c.U)
  s := fun k ↦ D_r.s (finProdFinEquiv.symm k).1 * D_c.s (finProdFinEquiv.symm k).2
  V := Matrix.reindex finProdFinEquiv finProdFinEquiv (D_r.V ⊗ₖ D_c.V)

theorem kroneckerCompactSVD_def {m₁ n₁ r₁ m₂ n₂ r₂ : ℕ}
    (D_r : Matrix.CompactSVD m₁ n₁ r₁) (D_c : Matrix.CompactSVD m₂ n₂ r₂) :
    kroneckerCompactSVD D_r D_c =
      ⟨Matrix.reindex finProdFinEquiv finProdFinEquiv (D_r.U ⊗ₖ D_c.U),
        fun k ↦ D_r.s (finProdFinEquiv.symm k).1 * D_c.s (finProdFinEquiv.symm k).2,
        Matrix.reindex finProdFinEquiv finProdFinEquiv (D_r.V ⊗ₖ D_c.V)⟩ := by rfl
@[simp, grind =] theorem kroneckerCompactSVD_U {m₁ n₁ r₁ m₂ n₂ r₂ : ℕ}
    (D_r : Matrix.CompactSVD m₁ n₁ r₁) (D_c : Matrix.CompactSVD m₂ n₂ r₂) :
    (kroneckerCompactSVD D_r D_c).U =
      Matrix.reindex finProdFinEquiv finProdFinEquiv (D_r.U ⊗ₖ D_c.U) := by rfl
@[simp, grind =] theorem kroneckerCompactSVD_s {m₁ n₁ r₁ m₂ n₂ r₂ : ℕ}
    (D_r : Matrix.CompactSVD m₁ n₁ r₁) (D_c : Matrix.CompactSVD m₂ n₂ r₂) :
    (kroneckerCompactSVD D_r D_c).s =
      fun k ↦ D_r.s (finProdFinEquiv.symm k).1 * D_c.s (finProdFinEquiv.symm k).2 := by rfl
@[simp, grind =] theorem kroneckerCompactSVD_V {m₁ n₁ r₁ m₂ n₂ r₂ : ℕ}
    (D_r : Matrix.CompactSVD m₁ n₁ r₁) (D_c : Matrix.CompactSVD m₂ n₂ r₂) :
    (kroneckerCompactSVD D_r D_c).V =
      Matrix.reindex finProdFinEquiv finProdFinEquiv (D_r.V ⊗ₖ D_c.V) := by rfl

@[simp, grind =] theorem kroneckerCompactSVD_eval {m₁ n₁ r₁ m₂ n₂ r₂ : ℕ}
    (D_r : Matrix.CompactSVD m₁ n₁ r₁) (D_c : Matrix.CompactSVD m₂ n₂ r₂) :
    (kroneckerCompactSVD D_r D_c).eval =
      Matrix.reindex finProdFinEquiv finProdFinEquiv (D_r.eval ⊗ₖ D_c.eval) := by
  rw [Matrix.CompactSVD.eval_def, kroneckerCompactSVD_U, kroneckerCompactSVD_s,
    kroneckerCompactSVD_V, kronecker_compactSVD_eval]
  have hdiag : Matrix.diagonal (fun k : Fin (r₁ * r₂) ↦
        D_r.s (finProdFinEquiv.symm k).1 * D_c.s (finProdFinEquiv.symm k).2) =
      (Matrix.diagonal (fun p : Fin r₁ × Fin r₂ ↦ D_r.s p.1 * D_c.s p.2)).submatrix
        finProdFinEquiv.symm finProdFinEquiv.symm := by
    simpa only [Function.comp_def] using (Matrix.submatrix_diagonal_equiv
      (fun p : Fin r₁ × Fin r₂ ↦ D_r.s p.1 * D_c.s p.2) finProdFinEquiv.symm).symm
  rw [Matrix.reindex_apply, Matrix.reindex_apply, Matrix.reindex_apply, hdiag,
    Matrix.transpose_submatrix, Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv]

/-- Validity of `kroneckerCompactSVD D_r D_c` for the reindexed Kronecker product `A_r ⊗ₖ A_c`. -/
theorem isCompactSVD_kroneckerCompactSVD {m₁ n₁ r₁ m₂ n₂ r₂ : ℕ}
    {D_r : Matrix.CompactSVD m₁ n₁ r₁} {D_c : Matrix.CompactSVD m₂ n₂ r₂}
    {A_r : Matrix (Fin m₁) (Fin n₁) ℝ} {A_c : Matrix (Fin m₂) (Fin n₂) ℝ}
    (h_r : D_r.IsCompactSVD A_r) (h_c : D_c.IsCompactSVD A_c) :
    (kroneckerCompactSVD D_r D_c).IsCompactSVD
      (Matrix.reindex finProdFinEquiv finProdFinEquiv (A_r ⊗ₖ A_c)) := by
  rw [Matrix.CompactSVD.isCompactSVD_def]
  rcases h_r with ⟨hUr, hVr, hsr, hAr⟩; rcases h_c with ⟨hUc, hVc, hsc, hAc⟩
  refine ⟨?_, ?_, fun k ↦ by rw [kroneckerCompactSVD_s]; exact mul_nonneg (hsr _) (hsc _),
    by rw [kroneckerCompactSVD_eval, hAr, hAc]⟩
  · rw [kroneckerCompactSVD_U]
    exact isOrthonormalCols_reindex _ _ (isOrthonormalCols_kronecker hUr hUc)
  · rw [kroneckerCompactSVD_V]
    exact isOrthonormalCols_reindex _ _ (isOrthonormalCols_kronecker hVr hVc)

/-- *Defocus* `K`-term Kronecker-product approximation `A_K = ∑_{k=1}^K A_r^{(k)} ⊗ A_c^{(k)}`
(Section 5.3, line 613). -/
def defocusKroneckerApprox {R m₁ n₁ m₂ n₂ : Type*} [AddCommMonoid R] [Mul R]
    (K : ℕ) (A_r : Fin K → Matrix m₁ n₁ R) (A_c : Fin K → Matrix m₂ n₂ R) :
    Matrix (m₁ × m₂) (n₁ × n₂) R := ∑ k : Fin K, A_r k ⊗ₖ A_c k

theorem defocusKroneckerApprox_def {R m₁ n₁ m₂ n₂ : Type*} [AddCommMonoid R] [Mul R]
    (K : ℕ) (A_r : Fin K → Matrix m₁ n₁ R) (A_c : Fin K → Matrix m₂ n₂ R) :
    defocusKroneckerApprox K A_r A_c = ∑ k : Fin K, A_r k ⊗ₖ A_c k := by rfl

/-- **Defocus Kronecker-sum matrix-vector action**:
`(∑ k, A_r k ⊗ₖ A_c k) *ᵥ X.vec = (∑ k, A_c k * X * (A_r k)ᵀ).vec`. -/
theorem sum_kronecker_mulVec_vec {R m₁ n₁ m₂ n₂ : Type*} {K : ℕ} [CommSemiring R] [Fintype n₁]
    [Fintype n₂] (A_r : Fin K → Matrix m₁ n₁ R) (A_c : Fin K → Matrix m₂ n₂ R)
    (X : Matrix n₂ n₁ R) :
    (∑ k : Fin K, A_r k ⊗ₖ A_c k) *ᵥ X.vec = (∑ k : Fin K, A_c k * X * (A_r k)ᵀ).vec := by
  rw [Matrix.sum_mulVec, Matrix.vec_sum]
  exact Finset.sum_congr rfl fun k _ ↦ Matrix.kronecker_mulVec_vec (A_c k) X (A_r k)

theorem defocusKroneckerApprox_mulVec_vec {R m₁ n₁ m₂ n₂ : Type*} {K : ℕ} [CommSemiring R]
    [Fintype n₁] [Fintype n₂] (A_r : Fin K → Matrix m₁ n₁ R) (A_c : Fin K → Matrix m₂ n₂ R)
    (X : Matrix n₂ n₁ R) :
    defocusKroneckerApprox K A_r A_c *ᵥ X.vec = (∑ k : Fin K, A_c k * X * (A_r k)ᵀ).vec :=
  sum_kronecker_mulVec_vec A_r A_c X

theorem transpose_sum_kronecker_mulVec_vec {R m₁ n₁ m₂ n₂ : Type*} {K : ℕ} [CommSemiring R]
    [Fintype m₁] [Fintype m₂] (A_r : Fin K → Matrix m₁ n₁ R) (A_c : Fin K → Matrix m₂ n₂ R)
    (Y : Matrix m₂ m₁ R) :
    (∑ k : Fin K, A_r k ⊗ₖ A_c k)ᵀ *ᵥ Y.vec = (∑ k : Fin K, (A_c k)ᵀ * Y * A_r k).vec := by
  rw [Matrix.transpose_sum, Matrix.sum_mulVec, Matrix.vec_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Matrix.transpose_kronecker, Matrix.kronecker_mulVec_vec, Matrix.transpose_transpose]

theorem transpose_defocusKroneckerApprox_mulVec_vec {R m₁ n₁ m₂ n₂ : Type*} {K : ℕ}
    [CommSemiring R] [Fintype m₁] [Fintype m₂] (A_r : Fin K → Matrix m₁ n₁ R)
    (A_c : Fin K → Matrix m₂ n₂ R) (Y : Matrix m₂ m₁ R) :
    (defocusKroneckerApprox K A_r A_c)ᵀ *ᵥ Y.vec = (∑ k : Fin K, (A_c k)ᵀ * Y * A_r k).vec :=
  transpose_sum_kronecker_mulVec_vec A_r A_c Y

/-- `K = 2` bridge to `Matrix.kroneckerSum`:
`defocusKroneckerApprox 2 ![A, 1] ![1, B] = Matrix.kroneckerSum A B`. -/
theorem defocusKroneckerApprox_two_eq_kroneckerSum {m n R : Type*} [Semiring R] [DecidableEq m]
    [DecidableEq n] (A : Matrix m m R) (B : Matrix n n R) :
    defocusKroneckerApprox 2 ![A, 1] ![1, B] = Matrix.kroneckerSum A B := by
  rw [defocusKroneckerApprox_def, Fin.sum_univ_two, Matrix.kroneckerSum_def]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]

/-- Sylvester vectorization identity `Matrix.kroneckerSum A B *ᵥ X.vec = (X * Aᵀ + B * X).vec`. -/
theorem kroneckerSum_mulVec_vec {m n R : Type*} [CommSemiring R] [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (A : Matrix m m R) (B : Matrix n n R) (X : Matrix n m R) :
    Matrix.kroneckerSum A B *ᵥ X.vec = (X * Aᵀ + B * X).vec := by
  rw [← defocusKroneckerApprox_two_eq_kroneckerSum, defocusKroneckerApprox_mulVec_vec,
    Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    Matrix.one_mul, Matrix.transpose_one, Matrix.mul_one]

theorem vecLinearEquiv_sum_mul_transpose {R m₁ n₁ m₂ n₂ : Type*} {K : ℕ} [CommSemiring R]
    [Fintype n₁] [Fintype n₂] (A_r : Fin K → Matrix m₁ n₁ R) (A_c : Fin K → Matrix m₂ n₂ R)
    (X : Matrix n₂ n₁ R) :
    Matrix.vecLinearEquiv R m₂ m₁ (∑ k : Fin K, A_c k * X * (A_r k)ᵀ) =
      (∑ k : Fin K, A_r k ⊗ₖ A_c k) *ᵥ Matrix.vecLinearEquiv R n₂ n₁ X := by
  rw [Matrix.coe_vecLinearEquiv, Matrix.coe_vecLinearEquiv, sum_kronecker_mulVec_vec]

/-- Entrywise forward rounding error bound for evaluating `A_c * X * A_rᵀ` via two sequential
`FloatingPoint.flMatMul` products (`(1 + u)^(n₁ + n₂) - 1`). -/
theorem entryAbs_mul_mul_transpose_sub_flMatMul_le {m₁ m₂ n₁ n₂ : ℕ}
    (A_r : Matrix (Fin m₁) (Fin n₁) ℝ) (A_c : Matrix (Fin m₂) (Fin n₂) ℝ)
    (X : Matrix (Fin n₂) (Fin n₁) ℝ)
    (δ₁ η₁ : Fin m₂ → Fin n₁ → Fin n₂ → ℝ) (δ₂ η₂ : Fin m₂ → Fin m₁ → Fin n₁ → ℝ)
    {u : ℝ} (hu : 0 ≤ u) (hδ₁ : ∀ i j k, |δ₁ i j k| ≤ u) (hη₁ : ∀ i j k, |η₁ i j k| ≤ u)
    (hδ₂ : ∀ i j k, |δ₂ i j k| ≤ u) (hη₂ : ∀ i j k, |η₂ i j k| ≤ u) (i : Fin m₂) (j : Fin m₁) :
    Matrix.entryAbs (A_c * X * A_rᵀ -
        FloatingPoint.flMatMul (FloatingPoint.flMatMul A_c X δ₁ η₁) A_rᵀ δ₂ η₂) i j ≤
      (((1 + u) ^ (n₁ + n₂) - 1) •
        (Matrix.entryAbs A_c * Matrix.entryAbs X * Matrix.entryAbs A_rᵀ)) i j := by
  set M₁ := FloatingPoint.flMatMul A_c X δ₁ η₁
  set M₂ := FloatingPoint.flMatMul M₁ A_rᵀ δ₂ η₂
  have htri : Matrix.entryAbs (A_c * X * A_rᵀ - M₂) i j ≤
      Matrix.entryAbs ((A_c * X - M₁) * A_rᵀ) i j + Matrix.entryAbs (M₁ * A_rᵀ - M₂) i j := by
    rw [show A_c * X * A_rᵀ - M₂ = (A_c * X - M₁) * A_rᵀ + (M₁ * A_rᵀ - M₂) by
      rw [Matrix.sub_mul]; abel]
    exact Matrix.entryAbs_add_le _ _ i j
  have hCXR_nn : ∀ c : ℝ, 0 ≤ c → ∀ r k,
      0 ≤ (c • (Matrix.entryAbs A_c * Matrix.entryAbs X)) r k := fun c hc r k ↦ by
    simp only [Matrix.smul_apply]; rw [Matrix.mul_apply]
    exact mul_nonneg hc (Finset.sum_nonneg fun _ _ ↦
      mul_nonneg (Matrix.entryAbs_nonneg _ _ _) (Matrix.entryAbs_nonneg _ _ _))
  set P : ℝ := (Matrix.entryAbs A_c * Matrix.entryAbs X * Matrix.entryAbs A_rᵀ) i j
  have hterm1 : Matrix.entryAbs ((A_c * X - M₁) * A_rᵀ) i j ≤ ((1 + u) ^ n₂ - 1) * P := by
    refine le_trans (Matrix.entryAbs_mul_le _ _ i j) ?_
    simpa only [P, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul] using
      Matrix.mul_le_mul_of_entry_nonneg
        (FloatingPoint.entryAbs_mul_sub_flMatMul_le_mul A_c X δ₁ η₁ hu hδ₁ hη₁)
        (fun _ _ ↦ le_rfl) (Matrix.entryAbs_nonneg A_rᵀ)
        (hCXR_nn _ (sub_nonneg.mpr (one_le_pow₀ (by linarith)))) i j
  have hterm2 : Matrix.entryAbs (M₁ * A_rᵀ - M₂) i j ≤ (((1 + u) ^ n₁ - 1) * (1 + u) ^ n₂) * P := by
    have hpow1 : 0 ≤ (1 + u) ^ n₁ - 1 := sub_nonneg.mpr (one_le_pow₀ (by linarith))
    have hM₂ := FloatingPoint.entryAbs_mul_sub_flMatMul_le_mul M₁ A_rᵀ δ₂ η₂ hu hδ₂ hη₂ i j
    have hmul := Matrix.mul_le_mul_of_entry_nonneg
      (FloatingPoint.entryAbs_flMatMul_le A_c X δ₁ η₁ hu hδ₁ hη₁) (fun _ _ ↦ le_rfl)
      (Matrix.entryAbs_nonneg A_rᵀ) (hCXR_nn _ (pow_nonneg (by linarith) n₂)) i j
    simp only [Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul] at hM₂ hmul
    calc Matrix.entryAbs (M₁ * A_rᵀ - M₂) i j
        ≤ ((1 + u) ^ n₁ - 1) * (Matrix.entryAbs M₁ * Matrix.entryAbs A_rᵀ) i j := hM₂
      _ ≤ ((1 + u) ^ n₁ - 1) * ((1 + u) ^ n₂ * P) := mul_le_mul_of_nonneg_left hmul hpow1
      _ = _ := by ring
  simp only [Matrix.smul_apply, smul_eq_mul]
  have halg : ((1 + u) ^ n₂ - 1) * P + ((1 + u) ^ n₁ - 1) * (1 + u) ^ n₂ * P =
      ((1 + u) ^ (n₁ + n₂) - 1) * P := by rw [pow_add]; ring
  change _ ≤ ((1 + u) ^ (n₁ + n₂) - 1) * P; linarith

/-- Concrete nontrivial compact SVD witness on `Fin 4` built by Kronecker-squaring
`Matrix.givensFinTwo` with distinct singular values `2` and `1`. -/
theorem exists_isCompactSVD_kroneckerCompactSVD_fin_four :
    ∃ D : Matrix.CompactSVD 4 4 4,
      D.IsCompactSVD (Matrix.reindex finProdFinEquiv finProdFinEquiv
        ((Matrix.givensFinTwo * Matrix.diagonal ![2, 1] * Matrix.givensFinTwoᵀ) ⊗ₖ
          (Matrix.givensFinTwo * Matrix.diagonal ![2, 1] * Matrix.givensFinTwoᵀ))) := by
  let D₀ : Matrix.CompactSVD 2 2 2 := ⟨Matrix.givensFinTwo, ![2, 1], Matrix.givensFinTwo⟩
  have hD₀ : D₀.IsCompactSVD (Matrix.givensFinTwo * Matrix.diagonal ![2, 1] *
      Matrix.givensFinTwoᵀ) :=
    ⟨Matrix.isOrthonormalCols_givensFinTwo, Matrix.isOrthonormalCols_givensFinTwo,
      fun i ↦ by fin_cases i <;> simp [D₀], rfl⟩
  exact ⟨kroneckerCompactSVD D₀ D₀, isCompactSVD_kroneckerCompactSVD hD₀ hD₀⟩

end KroneckerSVDAndSum

/-! ### 6. Relative Reconstructive Error (RRE) -/

section RelativeReconstructiveError

/-- Relative reconstructive error `RRE(x_hat) = ‖x_hat - x‖ / ‖x‖` (Section 5.3, line 667). -/
noncomputable def relReconstError {n : ℕ} (x_hat x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ‖x_hat - x‖ / ‖x‖
theorem relReconstError_def {n : ℕ} (x_hat x : EuclideanSpace ℝ (Fin n)) :
    relReconstError x_hat x = ‖x_hat - x‖ / ‖x‖ := by rfl
theorem relReconstError_nonneg {n : ℕ} (x_hat x : EuclideanSpace ℝ (Fin n)) :
    0 ≤ relReconstError x_hat x := by
  rw [relReconstError_def]; exact div_nonneg (norm_nonneg _) (norm_nonneg _)
@[simp, grind =] theorem relReconstError_self {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    relReconstError x x = 0 := by simp [relReconstError_def]
theorem relReconstError_eq_zero_iff {n : ℕ} {x_hat x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) :
    relReconstError x_hat x = 0 ↔ x_hat = x := by
  have hnx : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  rw [relReconstError_def, div_eq_zero_iff, norm_eq_zero, sub_eq_zero]
  exact ⟨fun h ↦ h.resolve_right hnx, fun h ↦ Or.inl h⟩

private lemma inner_toLp_mulVec_eq {n p : ℕ} (V_p : Matrix (Fin n) (Fin p) ℝ)
    (w : EuclideanSpace ℝ (Fin p)) (u : EuclideanSpace ℝ (Fin n)) :
    ⟪WithLp.toLp 2 (V_p *ᵥ w.ofLp), u⟫_ℝ = ⟪w, WithLp.toLp 2 (V_pᵀ *ᵥ u.ofLp)⟫_ℝ := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
  simp only [star_trivial, dotProduct, Matrix.mulVec, Matrix.transpose_apply,
    Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring

/-- **Pythagorean projection decomposition of RRE**: for `V_pᵀ * V_p = 1` and `x ≠ 0`,
`RRE(V_p y, x) ^ 2` splits orthogonally into subspace and orthogonal-complement error terms. -/
theorem relReconstError_sq_proj {n p : ℕ} (V_p : Matrix (Fin n) (Fin p) ℝ)
    (y : EuclideanSpace ℝ (Fin p)) (x : EuclideanSpace ℝ (Fin n))
    (hV : V_pᵀ * V_p = 1) (hx : x ≠ 0) :
    relReconstError (WithLp.toLp 2 (V_p *ᵥ y.ofLp)) x ^ 2 =
      (‖y - WithLp.toLp 2 (V_pᵀ *ᵥ x.ofLp)‖ ^ 2 +
        ‖x - WithLp.toLp 2 (V_p *ᵥ (V_pᵀ *ᵥ x.ofLp))‖ ^ 2) / ‖x‖ ^ 2 := by
  have hnx2 : ‖x‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hx)
  set z : EuclideanSpace ℝ (Fin p) := WithLp.toLp 2 (V_pᵀ *ᵥ x.ofLp)
  set px : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (V_p *ᵥ z.ofLp)
  set xhat : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (V_p *ᵥ y.ofLp)
  have hdiff_in : xhat - px = WithLp.toLp 2 (V_p *ᵥ (y - z).ofLp) := by
    apply WithLp.ofLp_injective 2
    change V_p *ᵥ y.ofLp - V_p *ᵥ z.ofLp = V_p *ᵥ (y.ofLp - z.ofLp); rw [Matrix.mulVec_sub]
  have hinner_zero : ⟪xhat - px, px - x⟫_ℝ = 0 := by
    rw [hdiff_in, inner_toLp_mulVec_eq]
    have horth : V_pᵀ *ᵥ (px - x).ofLp = 0 := by
      change V_pᵀ *ᵥ (V_p *ᵥ (V_pᵀ *ᵥ x.ofLp) - x.ofLp) = 0
      rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec, hV, Matrix.one_mulVec, sub_self]
    rw [horth]; exact inner_zero_right _
  have hpyth : ‖xhat - x‖ ^ 2 = ‖xhat - px‖ ^ 2 + ‖px - x‖ ^ 2 := by
    rw [show xhat - x = (xhat - px) + (px - x) by abel]
    simpa only [sq] using norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ hinner_zero
  have hisom : ‖WithLp.toLp 2 (V_p *ᵥ (y - z).ofLp)‖ ^ 2 = ‖y - z‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, inner_toLp_mulVec_eq]
    have hVtV : V_pᵀ *ᵥ (WithLp.toLp 2 (V_p *ᵥ (y - z).ofLp)).ofLp = (y - z).ofLp := by
      change V_pᵀ *ᵥ (V_p *ᵥ (y - z).ofLp) = (y - z).ofLp
      rw [Matrix.mulVec_mulVec, hV, Matrix.one_mulVec]
    rw [hVtV]
  rw [relReconstError_def, div_pow, div_eq_div_iff hnx2 hnx2, hpyth, hdiff_in, hisom,
    norm_sub_rev px x]

/-- Lower bound on RRE from the orthogonal projection residual onto `range(V_p)`. -/
theorem relReconstError_proj_ge {n p : ℕ} (V_p : Matrix (Fin n) (Fin p) ℝ)
    (y : EuclideanSpace ℝ (Fin p)) (x : EuclideanSpace ℝ (Fin n))
    (hV : V_pᵀ * V_p = 1) (hx : x ≠ 0) :
    ‖x - WithLp.toLp 2 (V_p *ᵥ (V_pᵀ *ᵥ x.ofLp))‖ / ‖x‖ ≤
      relReconstError (WithLp.toLp 2 (V_p *ᵥ y.ofLp)) x := by
  have hle : (‖x - WithLp.toLp 2 (V_p *ᵥ (V_pᵀ *ᵥ x.ofLp))‖ / ‖x‖) ^ 2 ≤
      relReconstError (WithLp.toLp 2 (V_p *ᵥ y.ofLp)) x ^ 2 := by
    rw [relReconstError_sq_proj V_p y x hV hx, div_pow]
    exact div_le_div_of_nonneg_right (le_add_of_nonneg_left (sq_nonneg _)) (sq_nonneg _)
  exact (sq_le_sq₀ (div_nonneg (norm_nonneg _) (norm_nonneg _))
    (relReconstError_nonneg _ _)).mp hle

end RelativeReconstructiveError

end Papers.arxiv_2512_00669
