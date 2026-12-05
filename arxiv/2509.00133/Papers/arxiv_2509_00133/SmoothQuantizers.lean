module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dongwon Kim, Dongseok Lee, "Latent-Space
   Mean-Field Theory for Deep BitNet-like Training: Constrained Gradient Flows with Smooth
   Quantization and STE Limits", arXiv:2509.00133, https://arxiv.org/abs/2509.00133. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2509_00133.ConstraintGeometry

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Smooth Quantization Surrogates and Smoothed BitLinear Layer Primitives

This module formalizes Section 2.2 (Definitions 2.1–2.2) and the quantizer regularity and
Lipschitz estimates used in Section 3 of Dongwon Kim and Dongseok Lee, *Latent-Space Mean-Field
Theory for Deep BitNet-like Training: Constrained Gradient Flows with Smooth Quantization and STE
Limits* (`arXiv:2509.00133v1`).

## Main declarations

* `smoothSign`, `smoothSignDeriv`, `smoothAbs`, `smoothAbsDeriv`, `logisticSigmoid`,
  `smoothClip`: smooth sign `tanh(z / ε)`, smooth absolute value `√(z² + ε²)`, logistic sigmoid,
  and smooth clipping `a + (b - a) σ((x - a) / ε)` together with derivatives, `C^∞` regularity,
  and sharp Lipschitz constants.
* `not_lipschitzWith_one_smoothClip_bitnet_witness`: explicit binary BitNet witness showing that
  `smoothClip ε (-Q_b + δ) (Q_b - δ)` is not uniformly `1`-Lipschitz in `ε ∈ (0, 1]`.
* `quantRange`, `smoothedQuantWeight`, `smoothL1Scale`, `absmaxScale`, `smoothActQuant`:
  quantization range `Q_b = 2^(b - 1)`, smoothed quantized weight matrix `W̃_ε = sgn_ε(P(W))`,
  smooth `L¹` scale `β_ε(W)`, smooth absmax scale `γ_ε(x) = max(ε, ‖x‖_∞)`, and smooth
  activation quantizer `Quant_ε^(b)` with global `L²` norm and Lipschitz bounds.

## Source correspondence

* Section 2.2 (Definitions 2.1–2.2, lines 244–272) and Section 3 quantizer estimates
  (lines 393–427, 463–467): `smoothSign`, `smoothAbs`, `smoothClip`, `smoothedQuantWeight`,
  `smoothL1Scale`, `absmaxScale`, `quantRange`, `smoothActQuant`, and their norm/Lipschitz bounds.

## Formalization Notes

* **Statement discrepancy in Definition 2.1 (`main.tex` line 251) and Lemma 3.1 proof
  (`main.tex` line 403) (`arXiv:2509.00133v1`)**: The source states that
  `clip_ε(x; a, b) = a + (b - a) σ((x - a) / ε)` is `1`-Lipschitz uniformly in `ε ∈ (0, 1]`.
  Since `σ'(0) = 1 / 4`, the derivative at `x = a` equals `(b - a) / (4 ε)`
  (`deriv_smoothClip_at_left`), so `smoothClip ε a b` is globally `(|b - a| / (4 ε))`-Lipschitz
  (`lipschitzWith_smoothClip`) and is `1`-Lipschitz if and only if `|b - a| ≤ 4 ε`
  (`lipschitzWith_one_smoothClip_iff`). Whenever `4 ε < |b - a|` — in particular for binary
  BitNet parameters `ε = 1 / 8 ∈ (0, 1]`, `b = 1` (`Q_1 = 1`), and `δ = 1 / 2 ∈ (0, 1)`
  (`not_lipschitzWith_one_smoothClip_bitnet_witness`) — `smoothClip ε a b` is not `1`-Lipschitz.
  For fixed `ε > 0`, `smoothActQuant ε b δ` remains globally Lipschitz on
  `EuclideanSpace ℝ (Fin m)` with explicit `ε`-dependent constant (`norm_smoothActQuant_sub_le`).
-/

@[expose] public section

noncomputable section

open scoped Matrix.Norms.Frobenius NNReal

namespace Papers.arxiv_2509_00133

private lemma cast_mul_pos (n m : ℕ) [NeZero n] [NeZero m] : 0 < (n * m : ℝ) :=
  mul_pos (Nat.cast_pos.mpr (NeZero.pos n)) (Nat.cast_pos.mpr (NeZero.pos m))

/-! ### Smooth sign, absolute value, logistic sigmoid, and smooth clipping (Definition 2.1) -/

/-- Smooth sign surrogate `sgn_ε(z) = tanh(z / ε)`. -/
def smoothSign (ε z : ℝ) : ℝ := Real.tanh (z / ε)

theorem smoothSign_def (ε z : ℝ) : smoothSign ε z = Real.tanh (z / ε) := rfl

/-- Derivative `sgn_ε'(z) = ε⁻¹ sech²(z / ε)` of the smooth sign surrogate. -/
def smoothSignDeriv (ε z : ℝ) : ℝ := ε⁻¹ * (Real.cosh (z / ε))⁻¹ ^ 2

theorem smoothSignDeriv_def (ε z : ℝ) : smoothSignDeriv ε z = ε⁻¹ * (Real.cosh (z / ε))⁻¹ ^ 2 :=
  rfl

@[simp] theorem smoothSign_zero (ε : ℝ) : smoothSign ε 0 = 0 := by simp [smoothSign]

@[simp] theorem smoothSign_neg (ε z : ℝ) : smoothSign ε (-z) = -smoothSign ε z := by
  simp [smoothSign, neg_div]

@[simp] theorem smoothSignDeriv_neg (ε z : ℝ) : smoothSignDeriv ε (-z) = smoothSignDeriv ε z := by
  simp [smoothSignDeriv, neg_div]

theorem smoothSignDeriv_nonneg {ε : ℝ} (hε : 0 ≤ ε) (z : ℝ) : 0 ≤ smoothSignDeriv ε z :=
  mul_nonneg (inv_nonneg.mpr hε) (sq_nonneg _)

theorem smoothSignDeriv_pos {ε : ℝ} (hε : 0 < ε) (z : ℝ) : 0 < smoothSignDeriv ε z :=
  mul_pos (inv_pos.mpr hε) (pow_pos (inv_pos.mpr (Real.cosh_pos _)) 2)

/-- Derivative of `Real.tanh` at `u : ℝ`. -/
theorem hasDerivAt_real_tanh (u : ℝ) : HasDerivAt Real.tanh ((Real.cosh u)⁻¹ ^ 2) u := by
  have h := (Real.hasDerivAt_sinh u).div (Real.hasDerivAt_cosh u) (Real.cosh_pos u).ne'
  have hfun : Real.sinh / Real.cosh = Real.tanh :=
    funext fun x ↦ (Real.tanh_eq_sinh_div_cosh x).symm
  rw [hfun] at h
  refine h.congr_deriv ?_
  have hsq := Real.cosh_sq_sub_sinh_sq u
  field_simp [(Real.cosh_pos u).ne']; linarith

/-- `Real.tanh` is smooth (`C^n` for any `n : WithTop ℕ∞`). -/
theorem contDiff_real_tanh {n : WithTop ℕ∞} : ContDiff ℝ n Real.tanh := by
  have hfun : Real.tanh = fun x ↦ Real.sinh x / Real.cosh x := funext Real.tanh_eq_sinh_div_cosh
  rw [hfun]; exact Real.contDiff_sinh.div Real.contDiff_cosh fun x ↦ (Real.cosh_pos x).ne'

/-- Derivative of `smoothSign ε`. -/
theorem hasDerivAt_smoothSign (ε z : ℝ) : HasDerivAt (smoothSign ε) (smoothSignDeriv ε z) z :=
  ((hasDerivAt_real_tanh (z / ε)).comp z ((hasDerivAt_id z).div_const ε)).congr_deriv
    (by rw [smoothSignDeriv, one_div, mul_comm])

theorem deriv_smoothSign (ε z : ℝ) : deriv (smoothSign ε) z = smoothSignDeriv ε z :=
  (hasDerivAt_smoothSign ε z).deriv

/-- `smoothSign ε` is `C^∞` on `ℝ`. -/
theorem contDiff_smoothSign (ε : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (smoothSign ε) :=
  contDiff_real_tanh.comp (contDiff_id.div_const ε)

/-- `smoothSignDeriv ε` is `C^∞` on `ℝ`. -/
theorem contDiff_smoothSignDeriv (ε : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (smoothSignDeriv ε) :=
  contDiff_const.mul
    (((Real.contDiff_cosh.comp (contDiff_id.div_const ε)).inv
      fun z ↦ (Real.cosh_pos (z / ε)).ne').pow 2)

/-- Strict bound `|sgn_ε(z)| < 1`. -/
theorem abs_smoothSign_lt_one (ε z : ℝ) : |smoothSign ε z| < 1 := Real.abs_tanh_lt_one (z / ε)

/-- Uniform bound `|sgn_ε(z)| ≤ 1`. -/
theorem abs_smoothSign_le_one (ε z : ℝ) : |smoothSign ε z| ≤ 1 := (abs_smoothSign_lt_one ε z).le

/-- Uniform derivative bound `|sgn_ε'(z)| ≤ ε⁻¹` for `0 < ε`. -/
theorem abs_smoothSignDeriv_le {ε : ℝ} (hε : 0 < ε) (z : ℝ) :
    |smoothSignDeriv ε z| ≤ ε⁻¹ := by
  rw [abs_of_pos (smoothSignDeriv_pos hε z), smoothSignDeriv]
  exact mul_le_of_le_one_right (inv_nonneg.mpr hε.le)
    (pow_le_one₀ (inv_nonneg.mpr (Real.cosh_pos _).le)
      (inv_le_one_of_one_le₀ (Real.one_le_cosh (z / ε))))

/-- `smoothSign ε` is globally `ε⁻¹`-Lipschitz for `0 < ε`. -/
theorem lipschitzWith_smoothSign {ε : ℝ} (hε : 0 < ε) :
    LipschitzWith (Real.toNNReal ε⁻¹) (smoothSign ε) := by
  refine lipschitzWith_of_nnNorm_deriv_le (fun z ↦ (hasDerivAt_smoothSign ε z).differentiableAt)
    fun z ↦ ?_
  rw [← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs, deriv_smoothSign ε z,
    Real.coe_toNNReal _ (inv_nonneg.mpr hε.le)]
  exact abs_smoothSignDeriv_le hε z

/-- Smooth absolute value surrogate `|z|_ε = √(z² + ε²)`. -/
def smoothAbs (ε z : ℝ) : ℝ := √(z ^ 2 + ε ^ 2)

theorem smoothAbs_def (ε z : ℝ) : smoothAbs ε z = √(z ^ 2 + ε ^ 2) := rfl

/-- Derivative `z / √(z² + ε²)` of the smooth absolute value surrogate. -/
def smoothAbsDeriv (ε z : ℝ) : ℝ := z / √(z ^ 2 + ε ^ 2)

theorem smoothAbsDeriv_def (ε z : ℝ) : smoothAbsDeriv ε z = z / √(z ^ 2 + ε ^ 2) := rfl

theorem smoothAbs_nonneg (ε z : ℝ) : 0 ≤ smoothAbs ε z := Real.sqrt_nonneg _

/-- Lower bound `|z| ≤ |z|_ε`. -/
theorem abs_le_smoothAbs (ε z : ℝ) : |z| ≤ smoothAbs ε z := by
  rw [← Real.sqrt_sq_eq_abs, smoothAbs]
  exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg ε))

/-- Upper bound `|z|_ε ≤ |z| + |ε|`. -/
theorem smoothAbs_le_abs_add_abs (ε z : ℝ) : smoothAbs ε z ≤ |z| + |ε| := by
  rw [← sq_le_sq₀ (smoothAbs_nonneg ε z) (add_nonneg (abs_nonneg z) (abs_nonneg ε)), smoothAbs,
    Real.sq_sqrt (by positivity)]
  nlinarith [abs_nonneg z, abs_nonneg ε, sq_abs z, sq_abs ε]

/-- For `ε ≠ 0`, `smoothAbs ε` has derivative `smoothAbsDeriv ε z` at every `z`. -/
theorem hasDerivAt_smoothAbs {ε : ℝ} (hε : ε ≠ 0) (z : ℝ) :
    HasDerivAt (smoothAbs ε) (smoothAbsDeriv ε z) z := by
  have hpos : 0 < z ^ 2 + ε ^ 2 := add_pos_of_nonneg_of_pos (sq_nonneg z) (sq_pos_of_ne_zero hε)
  have hinner : HasDerivAt (fun x : ℝ ↦ x ^ 2 + ε ^ 2) (2 * z) z := by
    simpa using ((hasDerivAt_pow 2 z).add_const (ε ^ 2))
  refine ((Real.hasDerivAt_sqrt hpos.ne').comp (h₂ := Real.sqrt) z hinner).congr_deriv ?_
  rw [smoothAbsDeriv]; field_simp [(Real.sqrt_pos_of_pos hpos).ne']

/-- For `ε ≠ 0`, `smoothAbs ε` is `C^∞` on `ℝ`. -/
theorem contDiff_smoothAbs {ε : ℝ} (hε : ε ≠ 0) : ContDiff ℝ (⊤ : ℕ∞) (smoothAbs ε) :=
  ContDiff.sqrt ((contDiff_id.pow 2).add contDiff_const) fun z ↦
    (add_pos_of_nonneg_of_pos (sq_nonneg z) (sq_pos_of_ne_zero hε)).ne'

/-- Uniform bound `|smoothAbsDeriv ε z| ≤ 1` for all `ε, z : ℝ`. -/
theorem abs_smoothAbsDeriv_le_one (ε z : ℝ) : |smoothAbsDeriv ε z| ≤ 1 := by
  by_cases hz : √(z ^ 2 + ε ^ 2) = 0
  · simp [smoothAbsDeriv, hz]
  · have hpos : 0 < √(z ^ 2 + ε ^ 2) := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hz)
    rw [smoothAbsDeriv, abs_div, abs_of_pos hpos, div_le_one hpos]
    exact abs_le_smoothAbs ε z

/-- `smoothAbs ε` is globally `1`-Lipschitz for every `ε : ℝ`. -/
theorem lipschitzWith_smoothAbs (ε : ℝ) : LipschitzWith 1 (smoothAbs ε) := by
  by_cases hε : ε = 0
  · subst hε
    have heq : smoothAbs 0 = abs := funext fun z ↦ by simp [smoothAbs, Real.sqrt_sq_eq_abs]
    rw [heq]
    exact LipschitzWith.of_dist_le_mul fun x y ↦ by
      simpa only [NNReal.coe_one, one_mul, Real.dist_eq] using abs_abs_sub_abs_le_abs_sub x y
  · refine lipschitzWith_of_nnNorm_deriv_le
      (fun z ↦ (hasDerivAt_smoothAbs hε z).differentiableAt) fun z ↦ ?_
    rw [← NNReal.coe_le_coe, coe_nnNorm, NNReal.coe_one, Real.norm_eq_abs,
      (hasDerivAt_smoothAbs hε z).deriv]
    exact abs_smoothAbsDeriv_le_one ε z

/-- Standard logistic sigmoid `σ(u) = (1 + exp(-u))⁻¹`. -/
def logisticSigmoid (u : ℝ) : ℝ := (1 + Real.exp (-u))⁻¹

theorem logisticSigmoid_def (u : ℝ) : logisticSigmoid u = (1 + Real.exp (-u))⁻¹ := rfl

@[simp] theorem logisticSigmoid_zero : logisticSigmoid 0 = 1 / 2 := by norm_num [logisticSigmoid]

theorem logisticSigmoid_pos (u : ℝ) : 0 < logisticSigmoid u := inv_pos.mpr (by positivity)

theorem logisticSigmoid_lt_one (u : ℝ) : logisticSigmoid u < 1 :=
  inv_lt_one_of_one_lt₀ (lt_add_of_pos_right 1 (Real.exp_pos (-u)))

/-- Derivative identity `σ'(u) = σ(u) (1 - σ(u))` for the logistic sigmoid. -/
theorem hasDerivAt_logisticSigmoid (u : ℝ) :
    HasDerivAt logisticSigmoid (logisticSigmoid u * (1 - logisticSigmoid u)) u := by
  have hden : 0 < 1 + Real.exp (-u) := by positivity
  have hinner : HasDerivAt (fun x : ℝ ↦ 1 + Real.exp (-x)) (-Real.exp (-u)) u := by
    simpa using ((hasDerivAt_id u).neg.exp).const_add 1
  refine (hinner.inv hden.ne').congr_deriv ?_
  rw [logisticSigmoid]; field_simp [hden.ne']; ring

/-- `logisticSigmoid` is `C^∞` on `ℝ`. -/
theorem contDiff_logisticSigmoid : ContDiff ℝ (⊤ : ℕ∞) logisticSigmoid :=
  (contDiff_const.add contDiff_id.neg.exp).inv fun u ↦
    (by positivity : 0 < 1 + Real.exp (-u)).ne'

/-- Sharp bound `σ(u) (1 - σ(u)) ≤ 1 / 4`, attained at `u = 0`. -/
theorem deriv_logisticSigmoid_le_quarter (u : ℝ) :
    logisticSigmoid u * (1 - logisticSigmoid u) ≤ 1 / 4 := by
  nlinarith [sq_nonneg (logisticSigmoid u - 1 / 2)]

/-- Smooth clipping surrogate `clip_ε(x; a, b) = a + (b - a) σ((x - a) / ε)`. -/
def smoothClip (ε a b x : ℝ) : ℝ := a + (b - a) * logisticSigmoid ((x - a) / ε)

theorem smoothClip_def (ε a b x : ℝ) :
    smoothClip ε a b x = a + (b - a) * logisticSigmoid ((x - a) / ε) := rfl

/-- `smoothClip ε a b` is `C^∞` on `ℝ`. -/
theorem contDiff_smoothClip (ε a b : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (smoothClip ε a b) :=
  contDiff_const.add <| contDiff_const.mul <|
    contDiff_logisticSigmoid.comp ((contDiff_id.sub contDiff_const).div_const ε)

/-- Derivative of `smoothClip ε a b`. -/
theorem hasDerivAt_smoothClip (ε a b x : ℝ) :
    HasDerivAt (smoothClip ε a b)
      (((b - a) / ε) *
        (logisticSigmoid ((x - a) / ε) * (1 - logisticSigmoid ((x - a) / ε)))) x := by
  have hd : HasDerivAt (fun y : ℝ ↦ (y - a) / ε) (1 / ε) x := by
    simpa using ((hasDerivAt_id x).sub_const a).div_const ε
  have h := HasDerivAt.comp (h₂ := logisticSigmoid) x (hasDerivAt_logisticSigmoid ((x - a) / ε)) hd
  exact ((h.const_mul (b - a)).const_add a).congr_deriv (by ring)

/-- At the left endpoint `x = a`, `deriv (smoothClip ε a b) a = (b - a) / (4 * ε)` for `0 < ε`. -/
theorem deriv_smoothClip_at_left {ε : ℝ} (hε : 0 < ε) (a b : ℝ) :
    deriv (smoothClip ε a b) a = (b - a) / (4 * ε) := by
  rw [(hasDerivAt_smoothClip ε a b a).deriv]
  simp only [sub_self, zero_div, logisticSigmoid_zero]; field_simp [hε.ne']; ring

/-- Sharp global derivative bound `|deriv (smoothClip ε a b) x| ≤ |b - a| / (4 * ε)` for `0 < ε`. -/
theorem abs_deriv_smoothClip_le {ε : ℝ} (hε : 0 < ε) (a b x : ℝ) :
    |deriv (smoothClip ε a b) x| ≤ |b - a| / (4 * ε) := by
  rw [(hasDerivAt_smoothClip ε a b x).deriv, abs_mul, abs_div, abs_of_pos hε,
    abs_of_nonneg (mul_nonneg (logisticSigmoid_pos _).le
      (sub_nonneg.mpr (logisticSigmoid_lt_one _).le))]
  exact (mul_le_mul_of_nonneg_left (deriv_logisticSigmoid_le_quarter _)
    (div_nonneg (abs_nonneg _) hε.le)).trans (le_of_eq (by ring))

/-- When `a ≤ b`, `smoothClip ε a b` maps `ℝ` into `[a, b]`. -/
theorem smoothClip_mem_Icc {a b : ℝ} (hab : a ≤ b) (ε x : ℝ) :
    smoothClip ε a b x ∈ Set.Icc a b := by
  have hba : 0 ≤ b - a := sub_nonneg.mpr hab
  have hpos : 0 ≤ logisticSigmoid ((x - a) / ε) := (logisticSigmoid_pos _).le
  have hle : logisticSigmoid ((x - a) / ε) ≤ 1 := (logisticSigmoid_lt_one _).le
  exact ⟨by simp only [smoothClip]; nlinarith, by simp only [smoothClip]; nlinarith⟩

/-- Sharp global Lipschitz constant `|b - a| / (4 * ε)` for `smoothClip ε a b` when `0 < ε`. -/
theorem lipschitzWith_smoothClip {ε : ℝ} (hε : 0 < ε) (a b : ℝ) :
    LipschitzWith (Real.toNNReal (|b - a| / (4 * ε))) (smoothClip ε a b) := by
  refine lipschitzWith_of_nnNorm_deriv_le
    (fun x ↦ (hasDerivAt_smoothClip ε a b x).differentiableAt) fun x ↦ ?_
  rw [← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs,
    Real.coe_toNNReal _ (div_nonneg (abs_nonneg _) (by positivity))]
  exact abs_deriv_smoothClip_le hε a b x

/-- Exact criterion: for `0 < ε`, `smoothClip ε a b` is `1`-Lipschitz iff `|b - a| ≤ 4 * ε`. -/
theorem lipschitzWith_one_smoothClip_iff {ε : ℝ} (hε : 0 < ε) (a b : ℝ) :
    LipschitzWith 1 (smoothClip ε a b) ↔ |b - a| ≤ 4 * ε := by
  constructor
  · intro hLip
    have hd : ‖deriv (smoothClip ε a b) a‖ ≤ (1 : ℝ≥0) := norm_deriv_le_of_lipschitz hLip
    rwa [deriv_smoothClip_at_left hε a b, Real.norm_eq_abs, abs_div,
      abs_of_pos (by positivity : 0 < 4 * ε), NNReal.coe_one,
      div_le_one (by positivity : 0 < 4 * ε)] at hd
  · intro hab
    exact (lipschitzWith_smoothClip hε a b).weaken
      (Real.toNNReal_le_one.mpr ((div_le_one (by positivity : 0 < 4 * ε)).mpr hab))

/-- Whenever `4 * ε < |b - a|` (`0 < ε`), `smoothClip ε a b` is not `1`-Lipschitz. -/
theorem not_lipschitzWith_one_smoothClip_of_gt {ε : ℝ} (hε : 0 < ε) {a b : ℝ}
    (hab : 4 * ε < |b - a|) : ¬ LipschitzWith 1 (smoothClip ε a b) := by
  rw [lipschitzWith_one_smoothClip_iff hε a b]; linarith

/-! ### Smoothed BitLinear layer quantizers (Definition 2.2) -/

/-- Quantization integer range `Q_b = 2^(b - 1)` for `b`-bit activations. -/
def quantRange (b : ℕ) : ℝ := (2 : ℝ) ^ (b - 1)

theorem quantRange_def (b : ℕ) : quantRange b = (2 : ℝ) ^ (b - 1) := rfl

@[simp] theorem quantRange_one : quantRange 1 = 1 := by norm_num [quantRange]

theorem quantRange_pos (b : ℕ) : 0 < quantRange b := pow_pos two_pos (b - 1)

theorem one_le_quantRange (b : ℕ) : 1 ≤ quantRange b := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)

/-- Concrete binary BitNet parameter witness (`ε = 1 / 8 ∈ (0, 1]`, `b = 1`, `δ = 1 / 2 ∈ (0, 1)`)
showing that `smoothClip ε (-Q_b + δ) (Q_b - δ)` is not `1`-Lipschitz. -/
theorem not_lipschitzWith_one_smoothClip_bitnet_witness :
    (1 / 8 : ℝ) ∈ Set.Ioc 0 1 ∧ (1 / 2 : ℝ) ∈ Set.Ioo 0 1 ∧
      ¬ LipschitzWith 1
        (smoothClip (1 / 8) (-quantRange 1 + 1 / 2) (quantRange 1 - 1 / 2)) :=
  ⟨by norm_num, by norm_num, not_lipschitzWith_one_smoothClip_of_gt (by norm_num) (by norm_num)⟩

/-- Smoothed quantized weight matrix `W̃_ε = sgn_ε(P(W))` in `[-1, 1]^{n × m}`. -/
def smoothedQuantWeight {n m : ℕ} (ε : ℝ) (W : Matrix (Fin n) (Fin m) ℝ) :
    Matrix (Fin n) (Fin m) ℝ := Matrix.of fun i j ↦ smoothSign ε (zeroMeanProj n m W i j)

theorem smoothedQuantWeight_def {n m : ℕ} (ε : ℝ) (W : Matrix (Fin n) (Fin m) ℝ) :
    smoothedQuantWeight ε W = Matrix.of fun i j ↦ smoothSign ε (zeroMeanProj n m W i j) := rfl

@[simp, grind =]
theorem smoothedQuantWeight_apply {n m : ℕ} (ε : ℝ) (W : Matrix (Fin n) (Fin m) ℝ) (i : Fin n)
    (j : Fin m) : smoothedQuantWeight ε W i j = smoothSign ε (zeroMeanProj n m W i j) := rfl

/-- Every entry of `smoothedQuantWeight ε W` lies in `[-1, 1]`. -/
theorem abs_smoothedQuantWeight_apply_le_one {n m : ℕ} (ε : ℝ) (W : Matrix (Fin n) (Fin m) ℝ)
    (i : Fin n) (j : Fin m) : |smoothedQuantWeight ε W i j| ≤ 1 :=
  abs_smoothSign_le_one ε (zeroMeanProj n m W i j)

/-- Frobenius norm bound `‖W̃_ε‖_F ≤ √(n m)`. -/
theorem norm_smoothedQuantWeight_le {n m : ℕ} (ε : ℝ) (W : Matrix (Fin n) (Fin m) ℝ) :
    ‖smoothedQuantWeight ε W‖ ≤ √(n * m : ℝ) := by
  simpa only [mul_one] using
    matrix_norm_le_of_abs_le zero_le_one (abs_smoothedQuantWeight_apply_le_one ε W)

/-- Frobenius Lipschitz bound `‖W̃_ε(W) - W̃_ε(W')‖_F ≤ ε⁻¹ ‖W - W'‖_F` for `0 < ε`. -/
theorem norm_smoothedQuantWeight_sub_le {n m : ℕ} [NeZero n] [NeZero m] {ε : ℝ} (hε : 0 < ε)
    (W W' : Matrix (Fin n) (Fin m) ℝ) :
    ‖smoothedQuantWeight ε W - smoothedQuantWeight ε W'‖ ≤ ε⁻¹ * ‖W - W'‖ := by
  have hLip := lipschitzWith_smoothSign hε
  have hpw : ∀ i j, |smoothedQuantWeight ε W i j - smoothedQuantWeight ε W' i j| ≤
      ε⁻¹ * |zeroMeanProj n m (W - W') i j| := fun i j ↦ by
    have hd := hLip.dist_le_mul (zeroMeanProj n m W i j) (zeroMeanProj n m W' i j)
    rwa [Real.coe_toNNReal _ (inv_nonneg.mpr hε.le), Real.dist_eq, Real.dist_eq,
      ← Matrix.sub_apply, ← map_sub] at hd
  have hsq : ‖smoothedQuantWeight ε W - smoothedQuantWeight ε W'‖ ^ 2 ≤
      (ε⁻¹ * ‖zeroMeanProj n m (W - W')‖) ^ 2 := by
    rw [frobenius_norm_sq, mul_pow, frobenius_norm_sq, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [Matrix.sub_apply, ← sq_abs (smoothedQuantWeight ε W i j - _),
      ← sq_abs (zeroMeanProj _ _ _ _ _), ← mul_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (hpw i j) 2
  exact ((sq_le_sq₀ (norm_nonneg _)
      (mul_nonneg (inv_nonneg.mpr hε.le) (norm_nonneg _))).mp hsq).trans
    (mul_le_mul_of_nonneg_left (norm_zeroMeanProj_le (W - W')) (inv_nonneg.mpr hε.le))

/-- Smooth `L¹` weight scale `β_ε(W) = (n m)⁻¹ ∑_{i, j} |P(W)_{i, j}|_ε`. -/
def smoothL1Scale {n m : ℕ} (ε : ℝ) (W : Matrix (Fin n) (Fin m) ℝ) : ℝ :=
  (n * m : ℝ)⁻¹ * ∑ i, ∑ j, smoothAbs ε (zeroMeanProj n m W i j)

theorem smoothL1Scale_def {n m : ℕ} (ε : ℝ) (W : Matrix (Fin n) (Fin m) ℝ) :
    smoothL1Scale ε W = (n * m : ℝ)⁻¹ * ∑ i, ∑ j, smoothAbs ε (zeroMeanProj n m W i j) := rfl

theorem smoothL1Scale_nonneg {n m : ℕ} (ε : ℝ) (W : Matrix (Fin n) (Fin m) ℝ) :
    0 ≤ smoothL1Scale ε W :=
  mul_nonneg (by positivity)
    (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ smoothAbs_nonneg ε _)

/-- Uniform upper bound `β_ε(W) ≤ √((2 M_★)² + ε²)` on the compact box `‖W‖_∞ ≤ M_★`. -/
theorem smoothL1Scale_le_of_maxEntryNorm_le {n m : ℕ} [NeZero n] [NeZero m] (ε : ℝ)
    {W : Matrix (Fin n) (Fin m) ℝ} {Mstar : ℝ} (hW : maxEntryNorm W ≤ Mstar) :
    smoothL1Scale ε W ≤ √((2 * Mstar) ^ 2 + ε ^ 2) := by
  have hnm := cast_mul_pos n m
  rw [smoothL1Scale, inv_mul_le_iff₀ hnm]
  calc
    ∑ i : Fin n, ∑ j : Fin m, smoothAbs ε (zeroMeanProj n m W i j)
      ≤ ∑ _i : Fin n, ∑ _j : Fin m, √((2 * Mstar) ^ 2 + ε ^ 2) := by
        refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ Real.sqrt_le_sqrt ?_
        have hij : |zeroMeanProj n m W i j| ≤ 2 * Mstar :=
          (abs_apply_le_maxEntryNorm _ i j).trans
            ((maxEntryNorm_zeroMeanProj_le W).trans (mul_le_mul_of_nonneg_left hW zero_le_two))
        refine add_le_add_left ?_ (ε ^ 2)
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hij 2
    _ = (n * m : ℝ) * √((2 * Mstar) ^ 2 + ε ^ 2) := by simp [mul_assoc]

/-- Frobenius Lipschitz bound `|β_ε(W) - β_ε(W')| ≤ (√(n m))⁻¹ ‖W - W'‖_F`. -/
theorem abs_smoothL1Scale_sub_le {n m : ℕ} [NeZero n] [NeZero m] (ε : ℝ)
    (W W' : Matrix (Fin n) (Fin m) ℝ) :
    |smoothL1Scale ε W - smoothL1Scale ε W'| ≤ (√(n * m : ℝ))⁻¹ * ‖W - W'‖ := by
  have hnm := cast_mul_pos n m
  have hLip := lipschitzWith_smoothAbs ε
  rw [smoothL1Scale, smoothL1Scale, ← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr hnm)]
  simp_rw [← Finset.sum_sub_distrib]
  let D : Matrix (Fin n) (Fin m) ℝ := Matrix.of fun i j ↦ |zeroMeanProj n m (W - W') i j|
  have hD : ‖D‖ = ‖zeroMeanProj n m (W - W')‖ := by
    rw [frobenius_norm_eq_sqrt, frobenius_norm_eq_sqrt]; simp [D, sq_abs]
  have hsum : |∑ i : Fin n, ∑ j : Fin m,
        (smoothAbs ε (zeroMeanProj n m W i j) - smoothAbs ε (zeroMeanProj n m W' i j))|
      ≤ √(n * m : ℝ) * ‖zeroMeanProj n m (W - W')‖ := by
    calc
      |∑ i : Fin n, ∑ j : Fin m,
          (smoothAbs ε (zeroMeanProj n m W i j) - smoothAbs ε (zeroMeanProj n m W' i j))|
        ≤ ∑ i : Fin n, ∑ j : Fin m,
            |smoothAbs ε (zeroMeanProj n m W i j) - smoothAbs ε (zeroMeanProj n m W' i j)| :=
          (Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum fun i _ ↦ Finset.abs_sum_le_sum_abs _ _)
      _ ≤ ∑ i : Fin n, ∑ j : Fin m, |zeroMeanProj n m (W - W') i j| :=
          Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ by
            have hd := hLip.dist_le_mul (zeroMeanProj n m W i j) (zeroMeanProj n m W' i j)
            simpa only [NNReal.coe_one, one_mul, Real.dist_eq, ← Matrix.sub_apply,
              ← map_sub] using hd
      _ = frobeniusInner (onesMatrix n m) D := by simp [D, frobeniusInner_def]
      _ ≤ √(n * m : ℝ) * ‖zeroMeanProj n m (W - W')‖ :=
          (le_abs_self _).trans ((abs_frobeniusInner_le_mul_norm _ D).trans_eq
            (by rw [norm_onesMatrix, hD]))
  have hinv : (n * m : ℝ)⁻¹ * √(n * m : ℝ) = (√(n * m : ℝ))⁻¹ := by
    field_simp [(Real.sqrt_pos_of_pos hnm).ne', hnm.ne']
    rw [Real.sq_sqrt hnm.le, div_self hnm.ne']
  exact ((mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hnm.le)).trans_eq
    (by rw [← mul_assoc, hinv])).trans
    (mul_le_mul_of_nonneg_left (norm_zeroMeanProj_le (W - W'))
      (inv_nonneg.mpr (Real.sqrt_nonneg _)))

/-- Smooth absmax activation scale `γ_ε(x) = max(ε, ‖x‖_∞)`. -/
def absmaxScale {m : ℕ} (ε : ℝ) (x : EuclideanSpace ℝ (Fin m)) : ℝ := max ε (vecMaxNorm x)

theorem absmaxScale_def {m : ℕ} (ε : ℝ) (x : EuclideanSpace ℝ (Fin m)) :
    absmaxScale ε x = max ε (vecMaxNorm x) := rfl

@[simp, grind =]
theorem absmaxScale_apply {m : ℕ} (ε : ℝ) (x : EuclideanSpace ℝ (Fin m)) :
    absmaxScale ε x = max ε (vecMaxNorm x) := rfl

theorem absmaxScale_pos {m : ℕ} {ε : ℝ} (hε : 0 < ε) (x : EuclideanSpace ℝ (Fin m)) :
    0 < absmaxScale ε x := hε.trans_le (le_max_left _ _)

/-- Non-expansiveness `|γ_ε(x) - γ_ε(y)| ≤ ‖x - y‖_∞` of the absmax scale. -/
theorem abs_absmaxScale_sub_le_vecMaxNorm {m : ℕ} (ε : ℝ) (x y : EuclideanSpace ℝ (Fin m)) :
    |absmaxScale ε x - absmaxScale ε y| ≤ vecMaxNorm (x - y) := by
  have hmax : |max ε (vecMaxNorm x) - max ε (vecMaxNorm y)| ≤ |vecMaxNorm x - vecMaxNorm y| := by
    cases le_total ε (vecMaxNorm x) <;> cases le_total ε (vecMaxNorm y) <;>
      simp only [max_eq_left, max_eq_right, *] <;> grind
  exact hmax.trans (abs_norm_sub_norm_le x.ofLp y.ofLp)

/-- Smooth `b`-bit activation quantizer
`Quant_ε^(b)(x)_j = clip_ε((x_j / γ_ε(x)) Q_b; -Q_b + δ, Q_b - δ)`. -/
def smoothActQuant {m : ℕ} (ε : ℝ) (b : ℕ) (δ : ℝ) (x : EuclideanSpace ℝ (Fin m)) :
    EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 fun j ↦
    smoothClip ε (-quantRange b + δ) (quantRange b - δ)
      ((x j / absmaxScale ε x) * quantRange b)

theorem smoothActQuant_def {m : ℕ} (ε : ℝ) (b : ℕ) (δ : ℝ) (x : EuclideanSpace ℝ (Fin m)) :
    smoothActQuant ε b δ x =
      WithLp.toLp 2 fun j ↦
        smoothClip ε (-quantRange b + δ) (quantRange b - δ)
          ((x j / absmaxScale ε x) * quantRange b) := rfl

@[simp, grind =]
theorem smoothActQuant_apply {m : ℕ} (ε : ℝ) (b : ℕ) (δ : ℝ) (x : EuclideanSpace ℝ (Fin m))
    (j : Fin m) :
    smoothActQuant ε b δ x j =
      smoothClip ε (-quantRange b + δ) (quantRange b - δ)
        ((x j / absmaxScale ε x) * quantRange b) := rfl

/-- For `δ ∈ (0, 1)`, every coordinate of `smoothActQuant ε b δ x` is bounded by `quantRange b`. -/
theorem abs_smoothActQuant_apply_le {m : ℕ} (ε : ℝ) (b : ℕ) {δ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) 1)
    (x : EuclideanSpace ℝ (Fin m)) (j : Fin m) :
    |smoothActQuant ε b δ x j| ≤ quantRange b := by
  have hab : -quantRange b + δ ≤ quantRange b - δ := by linarith [one_le_quantRange b, hδ.2]
  have hmem := smoothClip_mem_Icc hab ε ((x j / absmaxScale ε x) * quantRange b)
  rw [smoothActQuant_apply, abs_le]
  exact ⟨by linarith [hmem.1, hδ.1], by linarith [hmem.2, hδ.1]⟩

/-- Euclidean `L²` norm bound `‖Quant_ε^(b)(x)‖_2 ≤ √m Q_b` for `δ ∈ (0, 1)`. -/
theorem norm_smoothActQuant_le {m : ℕ} (ε : ℝ) (b : ℕ) {δ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) 1)
    (x : EuclideanSpace ℝ (Fin m)) :
    ‖smoothActQuant ε b δ x‖ ≤ √(m : ℝ) * quantRange b :=
  vec_norm_le_of_abs_le (quantRange_pos b).le (abs_smoothActQuant_apply_le ε b hδ x)

private lemma norm_inv_absmaxScale_smul_sub_le {m : ℕ} {ε : ℝ} (hε : 0 < ε)
    (x y : EuclideanSpace ℝ (Fin m)) :
    ‖(absmaxScale ε x)⁻¹ • x - (absmaxScale ε y)⁻¹ • y‖ ≤ ((1 + √(m : ℝ)) / ε) * ‖x - y‖ := by
  have hx := absmaxScale_pos hε x
  have hy := absmaxScale_pos hε y
  let u := (absmaxScale ε x)⁻¹ • (x - y)
  let v := ((absmaxScale ε y - absmaxScale ε x) / (absmaxScale ε x * absmaxScale ε y)) • y
  have hdecomp : (absmaxScale ε x)⁻¹ • x - (absmaxScale ε y)⁻¹ • y = u + v := by
    ext j; simp only [u, v, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    field_simp [hx.ne', hy.ne']; ring
  have hy_norm : ‖y‖ / absmaxScale ε y ≤ √(m : ℝ) :=
    (div_le_iff₀ hy).mpr <| (norm_le_sqrt_mul_vecMaxNorm y).trans <|
      mul_le_mul_of_nonneg_left (le_max_right _ _) (Real.sqrt_nonneg _)
  have hterm1 : ‖u‖ ≤ ε⁻¹ * ‖x - y‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hx)]
    exact mul_le_mul_of_nonneg_right (inv_anti₀ hε (le_max_left _ _)) (norm_nonneg _)
  have hterm2 : ‖v‖ ≤ (√(m : ℝ) / ε) * ‖x - y‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos (mul_pos hx hy)]
    have hdx : |absmaxScale ε x - absmaxScale ε y| / absmaxScale ε x ≤ ‖x - y‖ / ε :=
      (div_le_div_of_nonneg_right
        ((abs_absmaxScale_sub_le_vecMaxNorm ε x y).trans (vecMaxNorm_sub_le_norm x y)) hx.le).trans
        (div_le_div_of_nonneg_left (norm_nonneg _) hε (le_max_left _ _))
    calc
      |absmaxScale ε y - absmaxScale ε x| / (absmaxScale ε x * absmaxScale ε y) * ‖y‖
        = (|absmaxScale ε x - absmaxScale ε y| / absmaxScale ε x) * (‖y‖ / absmaxScale ε y) := by
          rw [abs_sub_comm]; ring
      _ ≤ (‖x - y‖ / ε) * √(m : ℝ) :=
          mul_le_mul hdx hy_norm (div_nonneg (norm_nonneg _) hy.le)
            (div_nonneg (norm_nonneg _) hε.le)
      _ = (√(m : ℝ) / ε) * ‖x - y‖ := by ring
  have hring : ε⁻¹ * ‖x - y‖ + (√(m : ℝ) / ε) * ‖x - y‖ = ((1 + √(m : ℝ)) / ε) * ‖x - y‖ := by
    ring
  rw [hdecomp]; linarith [norm_add_le u v]

/-- Global Euclidean `L²` Lipschitz bound for `smoothActQuant ε b δ` when `0 < ε`. -/
theorem norm_smoothActQuant_sub_le {m : ℕ} {ε : ℝ} (hε : 0 < ε) (b : ℕ) (δ : ℝ)
    (x y : EuclideanSpace ℝ (Fin m)) :
    ‖smoothActQuant ε b δ x - smoothActQuant ε b δ y‖ ≤
      (|quantRange b - δ| * quantRange b * (1 + √(m : ℝ)) / (2 * ε ^ 2)) * ‖x - y‖ := by
  let a := -quantRange b + δ
  let b' := quantRange b - δ
  let L := (|quantRange b - δ| / (2 * ε)) * quantRange b
  have hba : |b' - a| / (4 * ε) = |quantRange b - δ| / (2 * ε) := by
    have hdiff : b' - a = 2 * (quantRange b - δ) := by dsimp [a, b']; ring
    rw [hdiff, abs_mul, abs_of_pos two_pos]; ring
  have hLip := lipschitzWith_smoothClip hε a b'
  have hL0 : 0 ≤ L := mul_nonneg (div_nonneg (abs_nonneg _) (by positivity)) (quantRange_pos b).le
  have hcoord : ∀ j : Fin m, |smoothActQuant ε b δ x j - smoothActQuant ε b δ y j| ≤
      L * |((absmaxScale ε x)⁻¹ • x - (absmaxScale ε y)⁻¹ • y) j| := fun j ↦ by
    have hd := hLip.dist_le_mul ((x j / absmaxScale ε x) * quantRange b)
      ((y j / absmaxScale ε y) * quantRange b)
    rw [Real.coe_toNNReal _ (div_nonneg (abs_nonneg _) (by positivity)), hba, Real.dist_eq,
      Real.dist_eq] at hd
    have hsub : (x j / absmaxScale ε x) * quantRange b - (y j / absmaxScale ε y) * quantRange b =
        quantRange b * ((absmaxScale ε x)⁻¹ • x - (absmaxScale ε y)⁻¹ • y) j := by
      simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, div_eq_inv_mul]; ring
    rw [smoothActQuant_apply, smoothActQuant_apply]
    refine hd.trans (le_of_eq ?_)
    rw [hsub, abs_mul, abs_of_pos (quantRange_pos b)]; dsimp [L]; ring
  have hsq : ‖smoothActQuant ε b δ x - smoothActQuant ε b δ y‖ ^ 2 ≤
      (L * ‖(absmaxScale ε x)⁻¹ • x - (absmaxScale ε y)⁻¹ • y‖) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, mul_pow, EuclideanSpace.real_norm_sq_eq, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [PiLp.sub_apply, ← sq_abs (smoothActQuant ε b δ x j - _),
      ← sq_abs (((absmaxScale ε x)⁻¹ • x - _) j), ← mul_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (hcoord j) 2
  have h1 := (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hL0 (norm_nonneg _))).mp hsq
  refine (h1.trans (mul_le_mul_of_nonneg_left
    (norm_inv_absmaxScale_smul_sub_le hε x y) hL0)).trans_eq ?_
  dsimp [L]; ring

/-- Bundled `LipschitzWith` corollary for `smoothActQuant ε b δ` on `EuclideanSpace ℝ (Fin m)`. -/
theorem lipschitzWith_smoothActQuant (m : ℕ) {ε : ℝ} (hε : 0 < ε) (b : ℕ) (δ : ℝ) :
    LipschitzWith
      (Real.toNNReal (|quantRange b - δ| * quantRange b * (1 + √(m : ℝ)) / (2 * ε ^ 2)))
      (smoothActQuant (m := m) ε b δ) := by
  have hK : 0 ≤ |quantRange b - δ| * quantRange b * (1 + √(m : ℝ)) / (2 * ε ^ 2) :=
    div_nonneg (mul_nonneg (mul_nonneg (abs_nonneg _) (quantRange_pos b).le) (by positivity))
      (by positivity)
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [Real.coe_toNNReal _ hK, dist_eq_norm, dist_eq_norm]
  exact norm_smoothActQuant_sub_le hε b δ x y

end Papers.arxiv_2509_00133
