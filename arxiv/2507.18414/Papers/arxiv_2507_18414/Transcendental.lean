module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohd Vaseem, "Real non-attractive fixed
   point conjecture for complex harmonic functions", arXiv:2507.18414 (v1),
   https://arxiv.org/abs/2507.18414. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_18414.Defs

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Transcendental Harmonic Mapping $f(z) = e^z + \overline{z^2}$

This module formalizes Section 2 (*Problems: Transcendental Harmonic Functions*,
$f(z) = e^z + \overline{z^2}$) of Mohd. Vaseem, *Real non-attractive fixed point conjecture for
complex harmonic functions* (`arXiv:2507.18414v1`), contrasting the absence of real fixed points of
$e^x$ on $\mathbb{R}$ with the existence of both non-induced and induced complex finite
$\mathfrak{h}$-fixed points (including an induced $\mathfrak{h}$-fixed pair with both multiplier
real parts strictly exceeding $1$), under standard Lean axioms.

## Main declarations

- **Transcendental harmonic mapping $f(z) = e^z + \overline{z^2}$**:
  `Papers.arxiv_2507_18414.expSqHarmonicMap`,
  `Papers.arxiv_2507_18414.harmonicOnNhd_expSqHarmonicMap_univ`.
- **Non-induced complex finite $\mathfrak{h}$-fixed points**:
  `Papers.arxiv_2507_18414.isFiniteHFixedPair_exp_sq_zero_omega`,
  `Papers.arxiv_2507_18414.isFiniteHFixedPt_exp_sq_conj_omega`,
  `Papers.arxiv_2507_18414.exists_isFiniteHFixedPt_exp_sq`,
  `Papers.arxiv_2507_18414.re_hMultiplier_exp_sq_zero_omega`.
- **Induced complex finite $\mathfrak{h}$-fixed points vs. real-line non-existence**:
  `Papers.arxiv_2507_18414.exists_isFixedPt_exp_and_one_lt_re`,
  `Papers.arxiv_2507_18414.exists_isInducedHFixedPair_exp_sq_and_one_lt_re`,
  `Papers.arxiv_2507_18414.exists_isInducedHFixedPt_exp_sq`,
  `Papers.arxiv_2507_18414.real_exp_ne_self`,
  `Papers.arxiv_2507_18414.not_exists_real_isInducedHFixedPair_exp_sq`.

## Source correspondence

Corresponds to `RNFP.tex` (`arXiv:2507.18414v1`, Section 2):

- Section 2, Transcendental Harmonic Functions problem (`RNFP.tex`, lines 369–374):
  `expSqHarmonicMap`, `harmonicOnNhd_expSqHarmonicMap_univ`,
  `isFiniteHFixedPair_exp_sq_zero_omega`, `isFiniteHFixedPt_exp_sq_conj_omega`,
  `exists_isFiniteHFixedPt_exp_sq`, `re_hMultiplier_exp_sq_zero_omega`,
  `exists_isFixedPt_exp_and_one_lt_re`, `exists_isInducedHFixedPair_exp_sq_and_one_lt_re`,
  `exists_isInducedHFixedPt_exp_sq`, `real_exp_ne_self`,
  `not_exists_real_isInducedHFixedPair_exp_sq`.

## Formalization Notes

- **Section 2 (`RNFP.tex`, line 372, `arXiv:2507.18414v1`)**:
  The remark states *"For $f(z) = e^z + \overline{z^2}$, no finite h-fixed points exist."* While
  $e^x \neq x$ on $\mathbb{R}$ (`real_exp_ne_self`, `not_exists_real_isInducedHFixedPair_exp_sq`),
  over $\mathbb{C}$ both non-induced finite $\mathfrak{h}$-fixed points
  (`isFiniteHFixedPt_exp_sq_conj_omega`) and complex induced $\mathfrak{h}$-fixed points with
  multiplier real parts strictly exceeding `1` (`exists_isInducedHFixedPair_exp_sq_and_one_lt_re`)
  exist; see `README.md#formalization-notes` (Item 5).
-/

public section

namespace Papers.arxiv_2507_18414

open Complex Dynamics
open scoped ComplexConjugate

/-! ### 1. Planar Harmonicity of $f(z) = e^z + \overline{z^2}$ -/

/-- Transcendental harmonic mapping $f(z) = e^z + \overline{z^2}$ on `ℂ`. -/
noncomputable def expSqHarmonicMap (z : ℂ) : ℂ :=
  harmonicDecomp Complex.exp (fun w : ℂ ↦ w ^ 2) z
/-- Function-level unfolding of `expSqHarmonicMap`. -/
lemma expSqHarmonicMap_def :
    expSqHarmonicMap = harmonicDecomp Complex.exp (fun w : ℂ ↦ w ^ 2) := by
  rfl
/-- Pointwise evaluation of `expSqHarmonicMap`. -/
@[simp, grind =] lemma expSqHarmonicMap_apply (z : ℂ) :
    expSqHarmonicMap z = Complex.exp z + conj (z ^ 2) := by
  simp [expSqHarmonicMap_def]

/-- `expSqHarmonicMap` is harmonic on the entire complex plane `Set.univ`. -/
theorem harmonicOnNhd_expSqHarmonicMap_univ :
    InnerProductSpace.HarmonicOnNhd expSqHarmonicMap Set.univ := by
  rw [expSqHarmonicMap_def]
  exact harmonicOnNhd_harmonicDecomp analyticOnNhd_cexp (analyticOnNhd_id.pow 2)

/-! ### 2. Complex Finite & Induced $\mathfrak{h}$-Fixed Points vs. Real-Line Non-Existence -/

section TranscendentalHarmonic

/-- Explicit non-induced finite $\mathfrak{h}$-fixed pair `(0, (1 + i √3) / 2)` for
$f(z) = e^z + \overline{z^2}$. -/
theorem isFiniteHFixedPair_exp_sq_zero_omega :
    IsFiniteHFixedPair Complex.exp (fun w : ℂ ↦ w ^ 2)
      0 ((1 + Complex.I * ↑(Real.sqrt 3)) / 2) := by
  rw [isFiniteHFixedPair_iff, zero_add, Complex.exp_zero]
  set s : ℂ := ↑(Real.sqrt 3)
  have hs2 : s ^ 2 = 3 := by
    simp only [s, ← Complex.ofReal_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    norm_num
  have hsq : ((1 + Complex.I * s) / 2) ^ 2 = (1 + Complex.I * s) / 2 - 1 := by
    calc ((1 + Complex.I * s) / 2) ^ 2
        = (1 + 2 * Complex.I * s + Complex.I ^ 2 * s ^ 2) / 4 := by ring
      _ = (1 + 2 * Complex.I * s + (-1) * 3) / 4 := by rw [Complex.I_sq, hs2]
      _ = (1 + Complex.I * s) / 2 - 1 := by ring
  rw [hsq, map_sub, map_one]
  ring

/-- Explicit finite $\mathfrak{h}$-fixed point $\zeta = (1 - i \sqrt{3}) / 2$ of
$f(z) = e^z + \overline{z^2}$. -/
theorem isFiniteHFixedPt_exp_sq_conj_omega :
    IsFiniteHFixedPt Complex.exp (fun w : ℂ ↦ w ^ 2)
      ((1 - Complex.I * ↑(Real.sqrt 3)) / 2) := by
  rw [isFiniteHFixedPt_iff]
  refine ⟨0, (1 + Complex.I * ↑(Real.sqrt 3)) / 2, ?_, isFiniteHFixedPair_exp_sq_zero_omega⟩
  simp only [zero_add, map_div₀, map_add, map_one, map_mul, Complex.conj_I, Complex.conj_ofReal,
    map_ofNat]
  ring

/-- Existence of a finite $\mathfrak{h}$-fixed point for $f(z) = e^z + \overline{z^2}$. -/
theorem exists_isFiniteHFixedPt_exp_sq :
    ∃ ζ : ℂ, IsFiniteHFixedPt Complex.exp (fun w : ℂ ↦ w ^ 2) ζ :=
  ⟨_, isFiniteHFixedPt_exp_sq_conj_omega⟩

/-- Both multipliers of `(Complex.exp, fun w ↦ w ^ 2)` at `(0, (1 + i √3) / 2)` have real part
equal to `1`. -/
theorem re_hMultiplier_exp_sq_zero_omega :
    (hMultiplierLeft Complex.exp 0).re = 1 ∧
      (hMultiplierRight (fun w : ℂ ↦ w ^ 2) ((1 + Complex.I * ↑(Real.sqrt 3)) / 2)).re = 1 := by
  have hl : hMultiplierLeft Complex.exp 0 = 1 := by
    simpa using hMultiplierLeft_of_hasDerivAt (Complex.hasDerivAt_exp 0)
  have hr : hMultiplierRight (fun w : ℂ ↦ w ^ 2) ((1 + Complex.I * ↑(Real.sqrt 3)) / 2) =
      1 + Complex.I * ↑(Real.sqrt 3) := by
    have hd := hMultiplierRight_of_hasDerivAt
      (hasDerivAt_pow 2 ((1 + Complex.I * ↑(Real.sqrt 3)) / 2))
    rw [hd]; ring
  rw [hl, hr]
  simp

private lemma sin_pos_on_ivt_interval {y : ℝ}
    (hy : y ∈ Set.Icc (13 * Real.pi / 6) (5 * Real.pi / 2)) : 0 < Real.sin y := by
  have ht_pos : 0 < y - 2 * Real.pi := by linarith [hy.1, Real.pi_pos]
  have ht_lt : y - 2 * Real.pi < Real.pi := by linarith [hy.2, Real.pi_pos]
  have heq : y = (y - 2 * Real.pi) + 2 * Real.pi := by ring
  rw [heq, Real.sin_add_two_pi]
  exact Real.sin_pos_of_pos_of_lt_pi ht_pos ht_lt

private lemma exp_one_lt_four : Real.exp 1 < 4 := by
  have hhalf : (1 / 2 : ℝ) < Real.exp (-1 / 2) := by
    have h := Real.add_one_lt_exp (show (-1 / 2 : ℝ) ≠ 0 by norm_num)
    linarith
  have hexp_half : Real.exp (1 / 2) < 2 := by
    have hmul := mul_lt_mul_of_pos_right hhalf (Real.exp_pos (1 / 2))
    rw [← Real.exp_add] at hmul
    norm_num at hmul
    linarith
  have h1 : Real.exp 1 = Real.exp (1 / 2) * Real.exp (1 / 2) := by
    rw [← Real.exp_add]; norm_num
  rw [h1]
  nlinarith [Real.exp_pos (1 / 2)]

/-- The complex exponential `Complex.exp` admits a complex fixed point `μ` with `1 < μ.re`. -/
theorem exists_isFixedPt_exp_and_one_lt_re :
    ∃ μ : ℂ, Function.IsFixedPt Complex.exp μ ∧ 1 < μ.re := by
  let a : ℝ := 13 * Real.pi / 6
  let b : ℝ := 5 * Real.pi / 2
  let φ : ℝ → ℝ := fun y ↦ y * (Real.cos y / Real.sin y) - Real.log (y / Real.sin y)
  have hab : a ≤ b := by dsimp [a, b]; linarith [Real.pi_pos]
  have hy_pos : ∀ y ∈ Set.Icc a b, 0 < y := fun y hy ↦ by
    dsimp [a] at hy; linarith [hy.1, Real.pi_pos]
  have hdiv_pos : ∀ y ∈ Set.Icc a b, 0 < y / Real.sin y := fun y hy ↦
    div_pos (hy_pos y hy) (sin_pos_on_ivt_interval hy)
  have hcont : ContinuousOn φ (Set.Icc a b) := by
    have hsin_ne : ∀ y ∈ Set.Icc a b, Real.sin y ≠ 0 := fun y hy ↦
      (sin_pos_on_ivt_interval hy).ne'
    have hquot : ContinuousOn (fun y ↦ y / Real.sin y) (Set.Icc a b) :=
      continuousOn_id.div Real.continuous_sin.continuousOn hsin_ne
    exact (continuousOn_id.mul
      (Real.continuous_cos.continuousOn.div Real.continuous_sin.continuousOn hsin_ne)).sub
      (hquot.log fun y hy ↦ (hdiv_pos y hy).ne')
  have hφb : φ b < 0 := by
    have hb_eq : b = Real.pi / 2 + 2 * Real.pi := by dsimp [b]; ring
    have hsin_b : Real.sin b = 1 := by rw [hb_eq, Real.sin_add_two_pi, Real.sin_pi_div_two]
    have hcos_b : Real.cos b = 0 := by rw [hb_eq, Real.cos_add_two_pi, Real.cos_pi_div_two]
    have hb_gt : 1 < b := by dsimp [b]; linarith [Real.pi_gt_three]
    dsimp [φ]
    rw [hsin_b, hcos_b, zero_div, mul_zero, div_one, zero_sub, neg_lt_zero]
    exact Real.log_pos hb_gt
  have hφa : 0 < φ a := by
    have ha_eq : a = Real.pi / 6 + 2 * Real.pi := by dsimp [a]; ring
    have hsin_a : Real.sin a = 1 / 2 := by rw [ha_eq, Real.sin_add_two_pi, Real.sin_pi_div_six]
    have hcos_a : Real.cos a = Real.sqrt 3 / 2 := by
      rw [ha_eq, Real.cos_add_two_pi, Real.cos_pi_div_six]
    have hsqrt : (3 / 2 : ℝ) < Real.sqrt 3 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3 / 2)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    have hterm1 : 5 < a * (Real.cos a / Real.sin a) := by
      rw [hcos_a, hsin_a]
      have hdiv_eq : Real.sqrt 3 / 2 / (1 / 2 : ℝ) = Real.sqrt 3 := by ring
      rw [hdiv_eq]
      dsimp [a]
      nlinarith [Real.pi_gt_three, hsqrt]
    have hexp5 : (32 : ℝ) < Real.exp 5 := by
      have h2 : (2 : ℝ) < Real.exp 1 := by
        simpa [one_add_one_eq_two] using Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)
      have hpow : (2 : ℝ) ^ 5 < Real.exp 1 ^ 5 := pow_lt_pow_left₀ h2 (by norm_num) (by decide)
      have hexp_pow : Real.exp 1 ^ 5 = Real.exp 5 := by
        rw [← Real.exp_nat_mul]; norm_num
      norm_num at hpow
      linarith [hexp_pow]
    have hterm2 : Real.log (a / Real.sin a) < 5 := by
      rw [hsin_a]
      have ha_div : a / (1 / 2 : ℝ) = 13 * Real.pi / 3 := by dsimp [a]; ring
      rw [ha_div, Real.log_lt_iff_lt_exp (by positivity)]
      linarith [Real.pi_lt_four, hexp5]
    dsimp [φ]
    linarith
  obtain ⟨y, hy, hφy⟩ := intermediate_value_Icc' hab hcont ⟨hφb.le, hφa.le⟩
  let x : ℝ := Real.log (y / Real.sin y)
  have hexp_x : Real.exp x = y / Real.sin y := Real.exp_log (hdiv_pos y hy)
  have hsin_ne : Real.sin y ≠ 0 := (sin_pos_on_ivt_interval hy).ne'
  have hx_sin : Real.exp x * Real.sin y = y := by rw [hexp_x, div_mul_cancel₀ _ hsin_ne]
  have hx_cos : Real.exp x * Real.cos y = x := by
    have h0 : y * (Real.cos y / Real.sin y) = x := sub_eq_zero.mp hφy
    calc Real.exp x * Real.cos y = y * (Real.cos y / Real.sin y) := by rw [hexp_x]; ring
      _ = x := h0
  have hx_gt : 1 < x := by
    dsimp [x]
    rw [Real.lt_log_iff_exp_lt (hdiv_pos y hy)]
    have hy_gt : 4 < y := by dsimp [a] at hy; linarith [hy.1, Real.pi_gt_three]
    have hy_le : y ≤ y / Real.sin y := by
      rw [le_div_iff₀ (sin_pos_on_ivt_interval hy)]
      nlinarith [hy_pos y hy, Real.sin_le_one y]
    linarith [exp_one_lt_four]
  refine ⟨(x : ℂ) + (y : ℂ) * Complex.I, ?_, by simpa using hx_gt⟩
  rw [Function.IsFixedPt, Complex.exp_add_mul_I]
  apply Complex.ext
  · simp [← Complex.ofReal_exp, ← Complex.ofReal_cos, ← Complex.ofReal_sin, hx_cos]
  · simp [← Complex.ofReal_exp, ← Complex.ofReal_cos, ← Complex.ofReal_sin, hx_sin]

/-- For $f(z) = e^z + \overline{z^2}$, there exists a complex induced $\mathfrak{h}$-fixed pair
`(μ, ω)` whose multipliers satisfy `1 < Re(∂_z h(μ))` and `1 < Re(∂_z g(ω))`. -/
theorem exists_isInducedHFixedPair_exp_sq_and_one_lt_re :
    ∃ μ ω : ℂ,
      IsInducedHFixedPair Complex.exp (fun w : ℂ ↦ w ^ 2) μ ω ∧
        1 < (hMultiplierLeft Complex.exp μ).re ∧
        1 < (hMultiplierRight (fun w : ℂ ↦ w ^ 2) ω).re := by
  obtain ⟨μ, hμ, hre⟩ := exists_isFixedPt_exp_and_one_lt_re
  refine ⟨μ, 1, isInducedHFixedPair_iff.mpr ⟨hμ, by simp [Function.IsFixedPt]⟩, ?_, ?_⟩
  · rw [hMultiplierLeft_of_hasDerivAt (Complex.hasDerivAt_exp μ), hμ.eq]
    exact hre
  · rw [hMultiplierRight_of_hasDerivAt (hasDerivAt_pow 2 (1 : ℂ))]
    norm_num

/-- Existence of an induced $\mathfrak{h}$-fixed point for $f(z) = e^z + \overline{z^2}$ over
`ℂ`. -/
theorem exists_isInducedHFixedPt_exp_sq :
    ∃ ζ : ℂ, IsInducedHFixedPt Complex.exp (fun w : ℂ ↦ w ^ 2) ζ := by
  obtain ⟨μ, ω, hp, _, _⟩ := exists_isInducedHFixedPair_exp_sq_and_one_lt_re
  exact ⟨μ + conj ω, hp.isInducedHFixedPt⟩

/-- No real number is a fixed point of the real exponential function: `Real.exp x ≠ x` for all
`x : ℝ`. -/
theorem real_exp_ne_self (x : ℝ) : Real.exp x ≠ x := by
  rcases eq_or_ne x 0 with rfl | hx
  · norm_num
  · exact (lt_trans (lt_add_one x) (Real.add_one_lt_exp hx)).ne'

/-- No pair of real numbers `(x, y)` forms an induced $\mathfrak{h}$-fixed pair for
$f(z) = e^z + \overline{z^2}$. -/
theorem not_exists_real_isInducedHFixedPair_exp_sq :
    ¬ ∃ x y : ℝ, IsInducedHFixedPair Complex.exp (fun w : ℂ ↦ w ^ 2) (x : ℂ) (y : ℂ) := by
  rintro ⟨x, _, hp⟩
  have hx := hp.isFixedPt_left
  rw [Function.IsFixedPt, ← Complex.ofReal_exp] at hx
  exact real_exp_ne_self x (Complex.ofReal_inj.mp hx)

end TranscendentalHarmonic

end Papers.arxiv_2507_18414
end
