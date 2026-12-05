module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Frank Garvan, Avi Mukhopadhyay,
   "Transformation of Third Order Mock Theta Functions and New $q$-Series Identities",
   arXiv:2510.21157, https://arxiv.org/abs/2510.21157. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_21157.PeriodIntegrals
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-!
# Watson's Mordell Integrals: Definitions, Rational Exponential Forms, and Holomorphicity

Definitions of Watson's Mordell integrals $j_1, j_2, j_3$ from Section 1 (Lemma 1.1 /
`lem:watsontrans`, lines 150–155) of Frank Garvan and Avi Mukhopadhyay, *Transformation of
third order mock theta functions and new $q$-series identities* (`arXiv:2510.21157`), together
with their pole-free rational exponential representations and holomorphicity on the upper
half-plane $\mathbb{H}$.

## Main declarations

* `Papers.arxiv_2510_21157.watsonJ1`, `Papers.arxiv_2510_21157.watsonJ2`,
  `Papers.arxiv_2510_21157.watsonJ3`: Watson's Mordell integrals.
* `Papers.arxiv_2510_21157.sin_ratio_two_three_eq`,
  `Papers.arxiv_2510_21157.cos_ratio_one_three_eq`,
  `Papers.arxiv_2510_21157.sin_ratio_one_three_eq`: rational exponential identities for the
  trigonometric kernels on the upper half-plane.
* `Papers.arxiv_2510_21157.differentiableOn_watsonJ1`,
  `Papers.arxiv_2510_21157.differentiableOn_watsonJ2`,
  `Papers.arxiv_2510_21157.differentiableOn_watsonJ3`: holomorphicity on $\mathbb{H}$.

## Source correspondence

Auxiliary definitions and holomorphicity infrastructure for Section 1 (lines 150–155) of
`MockThetaWWatson.tex` (`arXiv:2510.21157`).

## Formalization Notes

None.
-/

public section

open Complex MeasureTheory Filter Topology
open scoped Real

namespace Papers.arxiv_2510_21157

/-! ### 1. Definitions of Watson's Mordell Integrals -/

/-- Watson's Mordell integral
$j_1(\tau) = \int_0^\infty e^{3\pi i \tau x^2} \frac{\sin(2\pi \tau x)}{\sin(3\pi \tau x)}\,dx$.
-/
noncomputable def watsonJ1 (τ : ℂ) : ℂ :=
  ∫ x in Set.Ioi (0 : ℝ),
    Complex.exp (3 * π * I * τ * (x : ℂ) ^ 2) *
      (Complex.sin (2 * π * τ * (x : ℂ)) / Complex.sin (3 * π * τ * (x : ℂ)))

lemma watsonJ1_def (τ : ℂ) :
    watsonJ1 τ = ∫ x in Set.Ioi (0 : ℝ),
      Complex.exp (3 * π * I * τ * (x : ℂ) ^ 2) *
        (Complex.sin (2 * π * τ * (x : ℂ)) / Complex.sin (3 * π * τ * (x : ℂ))) := by rfl

/-- Watson's Mordell integral
$j_2(\tau) = \int_0^\infty e^{3\pi i \tau x^2} \frac{\cos(\pi \tau x)}{\cos(3\pi \tau x)}\,dx$.
-/
noncomputable def watsonJ2 (τ : ℂ) : ℂ :=
  ∫ x in Set.Ioi (0 : ℝ),
    Complex.exp (3 * π * I * τ * (x : ℂ) ^ 2) *
      (Complex.cos (π * τ * (x : ℂ)) / Complex.cos (3 * π * τ * (x : ℂ)))

lemma watsonJ2_def (τ : ℂ) :
    watsonJ2 τ = ∫ x in Set.Ioi (0 : ℝ),
      Complex.exp (3 * π * I * τ * (x : ℂ) ^ 2) *
        (Complex.cos (π * τ * (x : ℂ)) / Complex.cos (3 * π * τ * (x : ℂ))) := by rfl

/-- Watson's Mordell integral
$j_3(\tau) = \int_0^\infty e^{3\pi i \tau x^2} \frac{\sin(\pi \tau x)}{\sin(3\pi \tau x)}\,dx$.
-/
noncomputable def watsonJ3 (τ : ℂ) : ℂ :=
  ∫ x in Set.Ioi (0 : ℝ),
    Complex.exp (3 * π * I * τ * (x : ℂ) ^ 2) *
      (Complex.sin (π * τ * (x : ℂ)) / Complex.sin (3 * π * τ * (x : ℂ)))

lemma watsonJ3_def (τ : ℂ) :
    watsonJ3 τ = ∫ x in Set.Ioi (0 : ℝ),
      Complex.exp (3 * π * I * τ * (x : ℂ) ^ 2) *
        (Complex.sin (π * τ * (x : ℂ)) / Complex.sin (3 * π * τ * (x : ℂ))) := by rfl

/-! ### 2. Rational Exponential Identities for the Trigonometric Kernels -/

private lemma norm_exp_I_mul_lt_one {w : ℂ} (hw : 0 < w.im) : ‖Complex.exp (I * w)‖ < 1 := by
  rw [Complex.norm_exp, show (I * w).re = -w.im by simp [mul_re]]
  exact Real.exp_lt_one_iff.mpr (by linarith)

private lemma sin_nat_mul_eq (n : ℕ) (w : ℂ) :
    Complex.sin ((n : ℂ) * w) =
      (Complex.exp (I * w) ^ n - (Complex.exp (I * w))⁻¹ ^ n) / (2 * I) := by
  rw [Complex.sin]
  have h1 : (-(↑n * w) * I) = -((n : ℕ) * (I * w)) := by ring
  have h2 : (↑n * w) * I = (n : ℕ) * (I * w) := by ring
  rw [h1, h2, Complex.exp_neg, Complex.exp_nat_mul, inv_pow,
    eq_div_iff (mul_ne_zero two_ne_zero I_ne_zero)]
  linear_combination (-(Complex.exp (I * w) ^ n) + (Complex.exp (I * w))⁻¹ ^ n) * I_sq

private lemma cos_nat_mul_eq (n : ℕ) (w : ℂ) :
    Complex.cos ((n : ℂ) * w) =
      (Complex.exp (I * w) ^ n + (Complex.exp (I * w))⁻¹ ^ n) / 2 := by
  rw [Complex.cos]
  have h1 : (-(↑n * w) * I) = -((n : ℕ) * (I * w)) := by ring
  have h2 : (↑n * w) * I = (n : ℕ) * (I * w) := by ring
  rw [h1, h2, Complex.exp_neg, Complex.exp_nat_mul, inv_pow]

/-- Rational exponential identity for $\sin(2w) / \sin(3w)$ on the upper half-plane. -/
lemma sin_ratio_two_three_eq {w : ℂ} (hw : 0 < w.im) :
    Complex.sin (2 * w) / Complex.sin (3 * w) =
      Complex.exp (I * w) * (1 + Complex.exp (2 * I * w)) /
        (1 + Complex.exp (2 * I * w) + Complex.exp (4 * I * w)) := by
  set z := Complex.exp (I * w)
  have hz0 : z ≠ 0 := Complex.exp_ne_zero _
  have hz1 : ‖z‖ < 1 := norm_exp_I_mul_lt_one hw
  have hz6 : z ^ 6 ≠ 1 := fun h ↦ by
    have := congrArg norm h
    rw [norm_pow, norm_one] at this
    linarith [pow_lt_one₀ (norm_nonneg z) hz1 (by norm_num : (6 : ℕ) ≠ 0)]
  have hden : 1 + z ^ 2 + z ^ 4 ≠ 0 := fun h ↦ hz6 (by linear_combination (z ^ 2 - 1) * h)
  have h2 : Complex.exp (2 * I * w) = z ^ 2 := by
    rw [show 2 * I * w = (2 : ℕ) * (I * w) by push_cast; ring, Complex.exp_nat_mul]
  have h4 : Complex.exp (4 * I * w) = z ^ 4 := by
    rw [show 4 * I * w = (4 : ℕ) * (I * w) by push_cast; ring, Complex.exp_nat_mul]
  have hs2 : Complex.sin (2 * w) = (z ^ 2 - z⁻¹ ^ 2) / (2 * I) := by
    simpa [z] using sin_nat_mul_eq 2 w
  have hs3 : Complex.sin (3 * w) = (z ^ 3 - z⁻¹ ^ 3) / (2 * I) := by
    simpa [z] using sin_nat_mul_eq 3 w
  have hnum_ne : z ^ 3 - z⁻¹ ^ 3 ≠ 0 := fun h ↦ hz6 (by
    have : z ^ 3 * (z ^ 3 - z⁻¹ ^ 3) = 0 := by rw [h, mul_zero]
    have hmul : z ^ 3 * z⁻¹ ^ 3 = 1 := by rw [← mul_pow, mul_inv_cancel₀ hz0, one_pow]
    linear_combination this + hmul)
  have h2I : (2 * I : ℂ) ≠ 0 := mul_ne_zero two_ne_zero I_ne_zero
  rw [h2, h4, hs2, hs3]
  field_simp [h2I, hnum_ne, hden, hz0]; ring

/-- Rational exponential identity for $\cos(w) / \cos(3w)$ on the upper half-plane. -/
lemma cos_ratio_one_three_eq {w : ℂ} (hw : 0 < w.im) :
    Complex.cos w / Complex.cos (3 * w) =
      Complex.exp (2 * I * w) /
        (1 - Complex.exp (2 * I * w) + Complex.exp (4 * I * w)) := by
  set z := Complex.exp (I * w)
  have hz0 : z ≠ 0 := Complex.exp_ne_zero _
  have hz1 : ‖z‖ < 1 := norm_exp_I_mul_lt_one hw
  have hz6 : z ^ 6 ≠ -1 := fun h ↦ by
    have := congrArg norm h
    rw [norm_pow, norm_neg, norm_one] at this
    linarith [pow_lt_one₀ (norm_nonneg z) hz1 (by norm_num : (6 : ℕ) ≠ 0)]
  have hden : 1 - z ^ 2 + z ^ 4 ≠ 0 := fun h ↦ hz6 (by linear_combination (z ^ 2 + 1) * h)
  have h2 : Complex.exp (2 * I * w) = z ^ 2 := by
    rw [show 2 * I * w = (2 : ℕ) * (I * w) by push_cast; ring, Complex.exp_nat_mul]
  have h4 : Complex.exp (4 * I * w) = z ^ 4 := by
    rw [show 4 * I * w = (4 : ℕ) * (I * w) by push_cast; ring, Complex.exp_nat_mul]
  have hc1 : Complex.cos w = (z + z⁻¹) / 2 := by
    simpa [z] using cos_nat_mul_eq 1 w
  have hc3 : Complex.cos (3 * w) = (z ^ 3 + z⁻¹ ^ 3) / 2 := by
    simpa [z] using cos_nat_mul_eq 3 w
  have hnum_ne : z ^ 3 + z⁻¹ ^ 3 ≠ 0 := fun h ↦ hz6 (by
    have : z ^ 3 * (z ^ 3 + z⁻¹ ^ 3) = 0 := by rw [h, mul_zero]
    have hmul : z ^ 3 * z⁻¹ ^ 3 = 1 := by rw [← mul_pow, mul_inv_cancel₀ hz0, one_pow]
    linear_combination this - hmul)
  rw [h2, h4, hc1, hc3]
  have hdiv : (z + z⁻¹) / 2 / ((z ^ 3 + z⁻¹ ^ 3) / 2) = (z + z⁻¹) / (z ^ 3 + z⁻¹ ^ 3) := by
    field_simp [hnum_ne]
  rw [hdiv, div_eq_div_iff hnum_ne hden]
  have hmul : z ^ 3 * z⁻¹ ^ 3 = 1 := by rw [← mul_pow, mul_inv_cancel₀ hz0, one_pow]
  have hmul1 : z * z⁻¹ = 1 := mul_inv_cancel₀ hz0
  calc (z + z⁻¹) * (1 - z ^ 2 + z ^ 4)
      = z ^ 5 + z⁻¹ := by linear_combination (z ^ 3 - z) * hmul1
    _ = z ^ 2 * (z ^ 3 + z⁻¹ ^ 3) := by
        have hinv : z ^ 2 * z⁻¹ ^ 3 = z⁻¹ := by
          calc z ^ 2 * z⁻¹ ^ 3 = (z * z⁻¹) ^ 2 * z⁻¹ := by ring
            _ = z⁻¹ := by rw [hmul1, one_pow, one_mul]
        linear_combination -hinv

/-- Rational exponential identity for $\sin(w) / \sin(3w)$ on the upper half-plane. -/
lemma sin_ratio_one_three_eq {w : ℂ} (hw : 0 < w.im) :
    Complex.sin w / Complex.sin (3 * w) =
      Complex.exp (2 * I * w) /
        (1 + Complex.exp (2 * I * w) + Complex.exp (4 * I * w)) := by
  set z := Complex.exp (I * w)
  have hz0 : z ≠ 0 := Complex.exp_ne_zero _
  have hz1 : ‖z‖ < 1 := norm_exp_I_mul_lt_one hw
  have hz6 : z ^ 6 ≠ 1 := fun h ↦ by
    have := congrArg norm h
    rw [norm_pow, norm_one] at this
    linarith [pow_lt_one₀ (norm_nonneg z) hz1 (by norm_num : (6 : ℕ) ≠ 0)]
  have hden : 1 + z ^ 2 + z ^ 4 ≠ 0 := fun h ↦ hz6 (by linear_combination (z ^ 2 - 1) * h)
  have h2 : Complex.exp (2 * I * w) = z ^ 2 := by
    rw [show 2 * I * w = (2 : ℕ) * (I * w) by push_cast; ring, Complex.exp_nat_mul]
  have h4 : Complex.exp (4 * I * w) = z ^ 4 := by
    rw [show 4 * I * w = (4 : ℕ) * (I * w) by push_cast; ring, Complex.exp_nat_mul]
  have hs1 : Complex.sin w = (z - z⁻¹) / (2 * I) := by
    simpa [z] using sin_nat_mul_eq 1 w
  have hs3 : Complex.sin (3 * w) = (z ^ 3 - z⁻¹ ^ 3) / (2 * I) := by
    simpa [z] using sin_nat_mul_eq 3 w
  have hnum_ne : z ^ 3 - z⁻¹ ^ 3 ≠ 0 := fun h ↦ hz6 (by
    have : z ^ 3 * (z ^ 3 - z⁻¹ ^ 3) = 0 := by rw [h, mul_zero]
    have hmul : z ^ 3 * z⁻¹ ^ 3 = 1 := by rw [← mul_pow, mul_inv_cancel₀ hz0, one_pow]
    linear_combination this + hmul)
  have h2I : (2 * I : ℂ) ≠ 0 := mul_ne_zero two_ne_zero I_ne_zero
  rw [h2, h4, hs1, hs3]
  field_simp [h2I, hnum_ne, hden, hz0]; ring

/-! ### 3. Uniform Denominator Bounds and Holomorphicity of $j_1, j_2, j_3$ -/

private lemma norm_exp_sub_one_le_of_re_nonpos {w : ℂ} (hw : w.re ≤ 0) :
    ‖Complex.exp w - 1‖ ≤ ‖w‖ := by
  have hftc : (∫ t in (0 : ℝ)..1, w * Complex.exp ((t : ℂ) * w)) = Complex.exp w - 1 := by
    have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun s : ℝ ↦ Complex.exp ((s : ℂ) * w)) (w * Complex.exp ((t : ℂ) * w)) t := by
      intro t _
      have h1 : HasDerivAt (fun s : ℝ ↦ (s : ℂ) * w) w t := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).mul_const w
      have h2 : HasDerivAt (fun s : ℝ ↦ Complex.exp ((s : ℂ) * w))
          (Complex.exp ((t : ℂ) * w) * w) t :=
        HasDerivAt.cexp h1
      simpa [mul_comm] using h2
    have hcont : Continuous (fun s : ℝ ↦ w * Complex.exp ((s : ℂ) * w)) := by fun_prop
    simpa using intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (hcont.intervalIntegrable (0 : ℝ) 1)
  rw [← hftc]
  calc ‖∫ t in (0 : ℝ)..1, w * Complex.exp ((t : ℂ) * w)‖
      ≤ ‖w‖ * |1 - 0| := intervalIntegral.norm_integral_le_of_norm_le_const fun t ht ↦ by
        rw [Set.uIoc_of_le zero_le_one] at ht
        rw [norm_mul, Complex.norm_exp, show ((t : ℂ) * w).re = t * w.re by simp [mul_re]]
        have hexp : Real.exp (t * w.re) ≤ 1 :=
          Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos ht.1.le hw)
        nlinarith [norm_nonneg w]
    _ = ‖w‖ := by norm_num

private lemma mordell_denom_lower_bound {r R : ℝ} (hr : 0 < r) (hR : 0 < R) (s : ℂ)
    (hs : s = 1 ∨ s = -1) :
    ∃ c : ℝ, 0 < c ∧ ∀ (τ : ℂ), r < τ.im → ‖τ‖ ≤ R → ∀ (x : ℝ), 0 ≤ x →
      c ≤ ‖1 + s * Complex.exp (2 * π * I * τ * (x : ℂ)) +
            Complex.exp (4 * π * I * τ * (x : ℂ))‖ := by
  set δ : ℝ := 1 / (12 * π * R)
  have hδ : 0 < δ := by positivity
  set ρ : ℝ := Real.exp (-2 * π * r * δ)
  have hρ_lt : ρ < 1 := Real.exp_lt_one_iff.mpr (by
    have : 0 < 2 * π * r * δ := by positivity
    linarith)
  set c : ℝ := min (1 / 2) ((1 - ρ) ^ 2)
  have hc : 0 < c := lt_min (by norm_num) (sq_pos_of_pos (by linarith))
  refine ⟨c, hc, fun τ hτim hτR x hx ↦ ?_⟩
  have hτim_pos : 0 < τ.im := hr.trans hτim
  set u := Complex.exp (2 * π * I * τ * (x : ℂ))
  have hu2 : Complex.exp (4 * π * I * τ * (x : ℂ)) = u ^ 2 := by
    rw [show 4 * π * I * τ * (x : ℂ) = (2 : ℕ) * (2 * π * I * τ * (x : ℂ)) by push_cast; ring,
      Complex.exp_nat_mul]
  rw [hu2]
  have hre : (2 * π * I * τ * (x : ℂ)).re = -2 * π * τ.im * x := by
    simp [mul_re, ofReal_re, ofReal_im]
  have hre_nonpos : -2 * π * τ.im * x ≤ 0 := by
    have : 0 ≤ 2 * π * τ.im * x := by positivity
    linarith
  have hu_norm : ‖u‖ = Real.exp (-2 * π * τ.im * x) := by rw [Complex.norm_exp, hre]
  have hu_le1 : ‖u‖ ≤ 1 := by rw [hu_norm]; exact Real.exp_le_one_iff.mpr hre_nonpos
  rcases le_or_gt x δ with hle | hgt
  · have hw : ‖u - 1‖ ≤ 1 / 6 := by
      have h1 := norm_exp_sub_one_le_of_re_nonpos (w := 2 * π * I * τ * (x : ℂ))
        (by rw [hre]; exact hre_nonpos)
      refine h1.trans ?_
      rw [norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
        Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one, Complex.norm_real,
        Real.norm_of_nonneg hx]
      have hprod : 2 * π * ‖τ‖ * x ≤ 2 * π * R * δ := by gcongr
      refine hprod.trans_eq ?_
      dsimp only [δ]; field_simp [Real.pi_ne_zero, hR.ne']; ring
    have hu2_sub : ‖u ^ 2 - 1‖ ≤ 1 / 3 := by
      rw [show u ^ 2 - 1 = (u - 1) * (u + 1) by ring, norm_mul]
      have hadd : ‖u + 1‖ ≤ 2 := (norm_add_le u 1).trans (by rw [norm_one]; linarith)
      nlinarith [norm_nonneg (u - 1)]
    have htri : ‖1 + s * u + u ^ 2‖ ≥ 1 / 2 := by
      rcases hs with rfl | rfl
      · rw [show 1 + 1 * u + u ^ 2 = (3 : ℂ) + ((u - 1) + (u ^ 2 - 1)) by ring]
        have h1 := norm_sub_norm_le (3 : ℂ) (-((u - 1) + (u ^ 2 - 1)))
        rw [sub_neg_eq_add, norm_neg, Complex.norm_ofNat] at h1
        have h2 := norm_add_le (u - 1) (u ^ 2 - 1)
        linarith
      · rw [show 1 + (-1) * u + u ^ 2 = (1 : ℂ) + ((u ^ 2 - 1) - (u - 1)) by ring]
        have h1 := norm_sub_norm_le (1 : ℂ) (-((u ^ 2 - 1) - (u - 1)))
        rw [sub_neg_eq_add, norm_neg, norm_one] at h1
        have h2 := norm_sub_le (u ^ 2 - 1) (u - 1)
        linarith
    exact (min_le_left _ _).trans htri
  · have hu_le_ρ : ‖u‖ ≤ ρ := by
      rw [hu_norm]
      have hprod : 2 * π * r * δ ≤ 2 * π * τ.im * x := by gcongr
      exact Real.exp_le_exp.mpr (by linarith)
    set ω : ℂ := Complex.exp (2 * π * I / 3)
    have hω_norm : ‖ω‖ = 1 := by
      rw [Complex.norm_exp, show (2 * π * I / 3 : ℂ).re = 0 by simp [div_ofNat_re, mul_re],
        Real.exp_zero]
    have hω_sq_norm : ‖ω ^ 2‖ = 1 := by rw [norm_pow, hω_norm, one_pow]
    have hω_cube : ω ^ 3 = 1 := by
      rw [← Complex.exp_nat_mul, show (3 : ℕ) * (2 * π * I / 3) = 2 * π * I by push_cast; ring,
        Complex.exp_two_pi_mul_I]
    have hω_ne : ω ≠ 1 := fun h ↦ by
      have him := congrArg Complex.im h
      dsimp only [ω] at him
      rw [show 2 * π * I / 3 = ((2 * π / 3 : ℝ) : ℂ) * I by push_cast; ring,
        Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin] at him
      simp only [add_im, ofReal_im, mul_im, I_re, I_im, mul_zero, mul_one, add_zero, zero_add,
        one_im, ofReal_re] at him
      have hsin : 0 < Real.sin (2 * π / 3) :=
        Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
      linarith
    have hω_sum : 1 + ω + ω ^ 2 = 0 :=
      (mul_eq_zero.mp (by linear_combination hω_cube : (ω - 1) * (1 + ω + ω ^ 2) = 0)).resolve_left
        (sub_ne_zero.mpr hω_ne)
    have hge : (1 - ρ) ^ 2 ≤ ‖1 + s * u + u ^ 2‖ := by
      rcases hs with rfl | rfl
      · rw [show 1 + 1 * u + u ^ 2 = (u - ω) * (u - ω ^ 2) by
              linear_combination u * hω_sum - hω_cube, norm_mul]
        have h1 : 1 - ρ ≤ ‖u - ω‖ := by
          have := norm_sub_norm_le ω u; rw [norm_sub_rev, hω_norm] at this; linarith
        have h2 : 1 - ρ ≤ ‖u - ω ^ 2‖ := by
          have := norm_sub_norm_le (ω ^ 2) u; rw [norm_sub_rev, hω_sq_norm] at this; linarith
        nlinarith [show 0 ≤ 1 - ρ by linarith]
      · rw [show 1 + (-1) * u + u ^ 2 = (u + ω) * (u + ω ^ 2) by
              linear_combination -u * hω_sum - hω_cube, norm_mul]
        have h1 : 1 - ρ ≤ ‖u + ω‖ := by
          have := norm_sub_norm_le ω (-u)
          rw [sub_neg_eq_add, add_comm, hω_norm, norm_neg] at this; linarith
        have h2 : 1 - ρ ≤ ‖u + ω ^ 2‖ := by
          have := norm_sub_norm_le (ω ^ 2) (-u)
          rw [sub_neg_eq_add, add_comm, hω_sq_norm, norm_neg] at this; linarith
        nlinarith [show 0 ≤ 1 - ρ by linarith]
    exact (min_le_right _ _).trans hge

/-- Integrability of $x^k e^{-c x^2}$ on $(0, \infty)$ for $c > 0$. -/
lemma integrableOn_poly_mul_exp_neg_sq {c : ℝ} (hc : 0 < c) (k : ℕ) :
    IntegrableOn (fun x : ℝ ↦ x ^ k * Real.exp (-c * x ^ 2)) (Set.Ioi (0 : ℝ)) := by
  have hk : (-1 : ℝ) < (k : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) k]
  have h := integrable_rpow_mul_exp_neg_mul_sq hc hk
  refine (h.integrableOn (s := Set.Ioi 0)).congr_fun (fun x _ ↦ ?_) measurableSet_Ioi
  dsimp only
  rw [Real.rpow_natCast]

private lemma differentiableOn_mordell_rational (a₁ a₂ a₃ s : ℂ) (hs : s = 1 ∨ s = -1) :
    DifferentiableOn ℂ
      (fun τ : ℂ ↦ ∫ x in Set.Ioi (0 : ℝ),
        Complex.exp (3 * π * I * τ * (x : ℂ) ^ 2) *
          ((a₁ * Complex.exp (π * I * τ * (x : ℂ)) +
            a₂ * Complex.exp (2 * π * I * τ * (x : ℂ)) +
            a₃ * Complex.exp (3 * π * I * τ * (x : ℂ))) /
          (1 + s * Complex.exp (2 * π * I * τ * (x : ℂ)) +
            Complex.exp (4 * π * I * τ * (x : ℂ)))))
      {τ : ℂ | 0 < τ.im} := by
  intro τ₀ hτ₀
  have hτ₀_im : 0 < τ₀.im := hτ₀
  set r : ℝ := τ₀.im / 2
  have hr : 0 < r := half_pos hτ₀_im
  set R : ℝ := ‖τ₀‖ + r
  have hR : 0 < R := by linarith [norm_nonneg τ₀]
  obtain ⟨c, hc, hden_bd⟩ := mordell_denom_lower_bound hr hR s hs
  have hball_im : ∀ τ ∈ Metric.ball τ₀ r, r < τ.im := fun τ hτ ↦ by
    have h1 : |τ.im - τ₀.im| ≤ ‖τ - τ₀‖ := by
      rw [← Complex.sub_im]; exact Complex.abs_im_le_norm (τ - τ₀)
    have h2 : ‖τ - τ₀‖ < r := by simpa [Metric.mem_ball, dist_eq_norm] using hτ
    have h3 : -(τ.im - τ₀.im) < r := by linarith [(abs_lt.mp (h1.trans_lt h2)).1]
    have h2r : τ₀.im = 2 * r := by dsimp only [r]; ring
    linarith
  have hball_norm : ∀ τ ∈ Metric.ball τ₀ r, ‖τ‖ ≤ R := fun τ hτ ↦ by
    have h2 : ‖τ - τ₀‖ < r := by simpa [Metric.mem_ball, dist_eq_norm] using hτ
    linarith [norm_sub_norm_le τ τ₀]
  let N : ℂ → ℝ → ℂ := fun τ x ↦
    a₁ * Complex.exp (π * I * τ * (x : ℂ)) +
      a₂ * Complex.exp (2 * π * I * τ * (x : ℂ)) +
      a₃ * Complex.exp (3 * π * I * τ * (x : ℂ))
  let D : ℂ → ℝ → ℂ := fun τ x ↦
    1 + s * Complex.exp (2 * π * I * τ * (x : ℂ)) +
      Complex.exp (4 * π * I * τ * (x : ℂ))
  let F : ℂ → ℝ → ℂ := fun τ x ↦
    Complex.exp (3 * π * I * τ * (x : ℂ) ^ 2) * (N τ x / D τ x)
  let N' : ℂ → ℝ → ℂ := fun τ x ↦
    a₁ * (π * I * (x : ℂ) * Complex.exp (π * I * τ * (x : ℂ))) +
      a₂ * (2 * π * I * (x : ℂ) * Complex.exp (2 * π * I * τ * (x : ℂ))) +
      a₃ * (3 * π * I * (x : ℂ) * Complex.exp (3 * π * I * τ * (x : ℂ)))
  let D' : ℂ → ℝ → ℂ := fun τ x ↦
    s * (2 * π * I * (x : ℂ) * Complex.exp (2 * π * I * τ * (x : ℂ))) +
      4 * π * I * (x : ℂ) * Complex.exp (4 * π * I * τ * (x : ℂ))
  let F' : ℂ → ℝ → ℂ := fun τ x ↦
    (3 * π * I * (x : ℂ) ^ 2 * Complex.exp (3 * π * I * τ * (x : ℂ) ^ 2)) * (N τ x / D τ x) +
      Complex.exp (3 * π * I * τ * (x : ℂ) ^ 2) *
        ((N' τ x * D τ x - N τ x * D' τ x) / D τ x ^ 2)
  have hD_ne : ∀ τ ∈ Metric.ball τ₀ r, ∀ x : ℝ, 0 ≤ x → D τ x ≠ 0 := fun τ hτ x hx h ↦ by
    have hle : c ≤ ‖D τ x‖ := hden_bd τ (hball_im τ hτ) (hball_norm τ hτ) x hx
    rw [h, norm_zero] at hle; linarith
  have hexp_le1 : ∀ {k : ℝ}, 0 ≤ k → ∀ τ ∈ Metric.ball τ₀ r, ∀ x : ℝ, 0 ≤ x →
      ‖Complex.exp ((k : ℂ) * π * I * τ * (x : ℂ))‖ ≤ 1 := fun {k} hk τ hτ x hx ↦ by
    have hre : ((k : ℂ) * π * I * τ * (x : ℂ)).re = -k * π * τ.im * x := by
      simp [mul_re, ofReal_re, ofReal_im]
    rw [Complex.norm_exp, hre]
    have hpos : 0 ≤ k * π * τ.im * x := by
      have : 0 < τ.im := hr.trans (hball_im τ hτ)
      positivity
    exact Real.exp_le_one_iff.mpr (by linarith)
  have hgauss_le : ∀ τ ∈ Metric.ball τ₀ r, ∀ x : ℝ,
      ‖Complex.exp (3 * π * I * τ * (x : ℂ) ^ 2)‖ ≤ Real.exp (-3 * π * r * x ^ 2) :=
    fun τ hτ x ↦ by
      have hre : (3 * π * I * τ * (x : ℂ) ^ 2).re = -3 * π * τ.im * x ^ 2 := by
        simp [mul_re, sq, ofReal_re, ofReal_im]
      rw [Complex.norm_exp, hre]
      have hprod : 3 * π * r * x ^ 2 ≤ 3 * π * τ.im * x ^ 2 := by
        have hlt := hball_im τ hτ
        gcongr
      exact Real.exp_le_exp.mpr (by linarith)
  have hs_norm : ‖s‖ = 1 := by rcases hs with rfl | rfl <;> simp
  set M_N : ℝ := ‖a₁‖ + ‖a₂‖ + ‖a₃‖
  have hN_bd : ∀ τ ∈ Metric.ball τ₀ r, ∀ x : ℝ, 0 ≤ x → ‖N τ x‖ ≤ M_N := fun τ hτ x hx ↦ by
    have h1 := hexp_le1 (k := 1) (by norm_num) τ hτ x hx
    have h2 := hexp_le1 (k := 2) (by norm_num) τ hτ x hx
    have h3 := hexp_le1 (k := 3) (by norm_num) τ hτ x hx
    simp only [ofReal_one, one_mul, ofReal_ofNat] at h1 h2 h3
    have ht1 := norm_add_le (a₁ * Complex.exp (π * I * τ * (x : ℂ)) +
      a₂ * Complex.exp (2 * π * I * τ * (x : ℂ))) (a₃ * Complex.exp (3 * π * I * τ * (x : ℂ)))
    have ht2 := norm_add_le (a₁ * Complex.exp (π * I * τ * (x : ℂ)))
      (a₂ * Complex.exp (2 * π * I * τ * (x : ℂ)))
    simp only [norm_mul] at ht1 ht2
    have hb1 : ‖a₁‖ * ‖Complex.exp (π * I * τ * (x : ℂ))‖ ≤ ‖a₁‖ :=
      mul_le_of_le_one_right (norm_nonneg _) h1
    have hb2 : ‖a₂‖ * ‖Complex.exp (2 * π * I * τ * (x : ℂ))‖ ≤ ‖a₂‖ :=
      mul_le_of_le_one_right (norm_nonneg _) h2
    have hb3 : ‖a₃‖ * ‖Complex.exp (3 * π * I * τ * (x : ℂ))‖ ≤ ‖a₃‖ :=
      mul_le_of_le_one_right (norm_nonneg _) h3
    change ‖a₁ * Complex.exp (π * I * τ * (x : ℂ)) +
      a₂ * Complex.exp (2 * π * I * τ * (x : ℂ)) +
      a₃ * Complex.exp (3 * π * I * τ * (x : ℂ))‖ ≤ M_N
    dsimp only [M_N]; linarith
  have hD_up : ∀ τ ∈ Metric.ball τ₀ r, ∀ x : ℝ, 0 ≤ x → ‖D τ x‖ ≤ 3 := fun τ hτ x hx ↦ by
    have h2 := hexp_le1 (k := 2) (by norm_num) τ hτ x hx
    have h4 := hexp_le1 (k := 4) (by norm_num) τ hτ x hx
    simp only [ofReal_ofNat] at h2 h4
    have ht1 := norm_add_le (1 + s * Complex.exp (2 * π * I * τ * (x : ℂ)))
      (Complex.exp (4 * π * I * τ * (x : ℂ)))
    have ht2 := norm_add_le (1 : ℂ) (s * Complex.exp (2 * π * I * τ * (x : ℂ)))
    rw [norm_one, norm_mul, hs_norm, one_mul] at ht2
    change ‖1 + s * Complex.exp (2 * π * I * τ * (x : ℂ)) +
      Complex.exp (4 * π * I * τ * (x : ℂ))‖ ≤ 3
    linarith
  have hN'_bd : ∀ τ ∈ Metric.ball τ₀ r, ∀ x : ℝ, 0 ≤ x →
      ‖N' τ x‖ ≤ (3 * π * M_N) * x := fun τ hτ x hx ↦ by
    have h1 := hexp_le1 (k := 1) (by norm_num) τ hτ x hx
    have h2 := hexp_le1 (k := 2) (by norm_num) τ hτ x hx
    have h3 := hexp_le1 (k := 3) (by norm_num) τ hτ x hx
    simp only [ofReal_one, one_mul, ofReal_ofNat] at h1 h2 h3
    have hpi : ‖(π : ℂ)‖ = π := by rw [Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
    have hx_n : ‖(x : ℂ)‖ = x := by rw [Complex.norm_real, Real.norm_of_nonneg hx]
    have ht1 := norm_add_le
      (a₁ * (π * I * (x : ℂ) * Complex.exp (π * I * τ * (x : ℂ))) +
        a₂ * (2 * π * I * (x : ℂ) * Complex.exp (2 * π * I * τ * (x : ℂ))))
      (a₃ * (3 * π * I * (x : ℂ) * Complex.exp (3 * π * I * τ * (x : ℂ))))
    have ht2 := norm_add_le
      (a₁ * (π * I * (x : ℂ) * Complex.exp (π * I * τ * (x : ℂ))))
      (a₂ * (2 * π * I * (x : ℂ) * Complex.exp (2 * π * I * τ * (x : ℂ))))
    simp only [norm_mul, Complex.norm_ofNat, Complex.norm_I, mul_one, hpi, hx_n] at ht1 ht2
    have hb1 : ‖a₁‖ * (π * x * ‖Complex.exp (π * I * τ * (x : ℂ))‖) ≤ ‖a₁‖ * (π * x) :=
      mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (by positivity) h1) (norm_nonneg _)
    have hb2 : ‖a₂‖ * (2 * π * x * ‖Complex.exp (2 * π * I * τ * (x : ℂ))‖) ≤
        ‖a₂‖ * (2 * π * x) :=
      mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (by positivity) h2) (norm_nonneg _)
    have hb3 : ‖a₃‖ * (3 * π * x * ‖Complex.exp (3 * π * I * τ * (x : ℂ))‖) ≤
        ‖a₃‖ * (3 * π * x) :=
      mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (by positivity) h3) (norm_nonneg _)
    change ‖a₁ * (π * I * (x : ℂ) * Complex.exp (π * I * τ * (x : ℂ))) +
      a₂ * (2 * π * I * (x : ℂ) * Complex.exp (2 * π * I * τ * (x : ℂ))) +
      a₃ * (3 * π * I * (x : ℂ) * Complex.exp (3 * π * I * τ * (x : ℂ)))‖ ≤ (3 * π * M_N) * x
    dsimp only [M_N]
    have hnn : 0 ≤ π * x := by positivity
    nlinarith [norm_nonneg a₁, norm_nonneg a₂, norm_nonneg a₃]
  have hD'_bd : ∀ τ ∈ Metric.ball τ₀ r, ∀ x : ℝ, 0 ≤ x → ‖D' τ x‖ ≤ (6 * π) * x :=
    fun τ hτ x hx ↦ by
      have h2 := hexp_le1 (k := 2) (by norm_num) τ hτ x hx
      have h4 := hexp_le1 (k := 4) (by norm_num) τ hτ x hx
      simp only [ofReal_ofNat] at h2 h4
      have hpi : ‖(π : ℂ)‖ = π := by rw [Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
      have hx_n : ‖(x : ℂ)‖ = x := by rw [Complex.norm_real, Real.norm_of_nonneg hx]
      have ht := norm_add_le
        (s * (2 * π * I * (x : ℂ) * Complex.exp (2 * π * I * τ * (x : ℂ))))
        (4 * π * I * (x : ℂ) * Complex.exp (4 * π * I * τ * (x : ℂ)))
      simp only [norm_mul, hs_norm, Complex.norm_ofNat, Complex.norm_I, mul_one, one_mul,
        hpi, hx_n] at ht
      have hb2 : 2 * π * x * ‖Complex.exp (2 * π * I * τ * (x : ℂ))‖ ≤ 2 * π * x :=
        mul_le_of_le_one_right (by positivity) h2
      have hb4 : 4 * π * x * ‖Complex.exp (4 * π * I * τ * (x : ℂ))‖ ≤ 4 * π * x :=
        mul_le_of_le_one_right (by positivity) h4
      change ‖s * (2 * π * I * (x : ℂ) * Complex.exp (2 * π * I * τ * (x : ℂ))) +
        4 * π * I * (x : ℂ) * Complex.exp (4 * π * I * τ * (x : ℂ))‖ ≤ (6 * π) * x
      linarith
  have hF_meas : ∀ᶠ τ in 𝓝 τ₀, AEStronglyMeasurable (F τ) (volume.restrict (Set.Ioi (0 : ℝ))) := by
    filter_upwards [Metric.ball_mem_nhds τ₀ hr] with τ hτ
    have hcont : ContinuousOn (F τ) (Set.Ioi (0 : ℝ)) := fun x hx ↦
      ((Continuous.continuousAt (by fun_prop)).mul
        ((Continuous.continuousAt (by fun_prop)).div
          (Continuous.continuousAt (by fun_prop)) (hD_ne τ hτ x hx.le))).continuousWithinAt
    exact hcont.aestronglyMeasurable measurableSet_Ioi
  have hF_int : IntegrableOn (F τ₀) (Set.Ioi (0 : ℝ)) := by
    have hdom : IntegrableOn (fun x : ℝ ↦ (M_N / c) * Real.exp (-3 * π * r * x ^ 2))
        (Set.Ioi (0 : ℝ)) := by
      have h0 := (integrableOn_poly_mul_exp_neg_sq (c := 3 * π * r) (by positivity) 0).const_mul
        (M_N / c)
      refine h0.congr (Filter.Eventually.of_forall fun x ↦ ?_)
      simp only [pow_zero, one_mul]; ring_nf
    refine hdom.mono' hF_meas.self_of_nhds ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hτ₀_ball : τ₀ ∈ Metric.ball τ₀ r := Metric.mem_ball_self hr
    have hdl : c ≤ ‖D τ₀ x‖ := hden_bd τ₀ (hball_im τ₀ hτ₀_ball) (hball_norm τ₀ hτ₀_ball) x hx.le
    rw [show F τ₀ x = Complex.exp (3 * π * I * τ₀ * (x : ℂ) ^ 2) * (N τ₀ x / D τ₀ x) by rfl,
      norm_mul, norm_div]
    calc ‖Complex.exp (3 * π * I * τ₀ * (x : ℂ) ^ 2)‖ * (‖N τ₀ x‖ / ‖D τ₀ x‖)
        ≤ Real.exp (-3 * π * r * x ^ 2) * (M_N / c) := by
          gcongr
          · exact hgauss_le τ₀ hτ₀_ball x
          · exact hN_bd τ₀ hτ₀_ball x hx.le
      _ = (M_N / c) * Real.exp (-3 * π * r * x ^ 2) := mul_comm _ _
  have hF'_meas : AEStronglyMeasurable (F' τ₀) (volume.restrict (Set.Ioi (0 : ℝ))) := by
    have hcont : ContinuousOn (F' τ₀) (Set.Ioi (0 : ℝ)) := fun x hx ↦ by
      have hne : D τ₀ x ≠ 0 := hD_ne τ₀ (Metric.mem_ball_self hr) x hx.le
      exact (((Continuous.continuousAt (by fun_prop)).mul
        ((Continuous.continuousAt (by fun_prop)).div
          (Continuous.continuousAt (by fun_prop)) hne)).add
        ((Continuous.continuousAt (by fun_prop)).mul
          ((Continuous.continuousAt (by fun_prop)).div
            (Continuous.continuousAt (by fun_prop)) (pow_ne_zero 2 hne)))).continuousWithinAt
    exact hcont.aestronglyMeasurable measurableSet_Ioi
  let C₁ : ℝ := 3 * π * M_N / c
  let C₂ : ℝ := (9 * π * M_N + 6 * π * M_N) / c ^ 2
  let bound : ℝ → ℝ := fun x ↦ (C₁ * x ^ 2 + C₂ * x) * Real.exp (-3 * π * r * x ^ 2)
  have hbound_int : IntegrableOn bound (Set.Ioi (0 : ℝ)) := by
    have h1 := (integrableOn_poly_mul_exp_neg_sq (c := 3 * π * r) (by positivity) 2).const_mul C₁
    have h2 := (integrableOn_poly_mul_exp_neg_sq (c := 3 * π * r) (by positivity) 1).const_mul C₂
    refine (h1.add h2).congr (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only [bound, Pi.add_apply]; ring_nf
  have hF'_bd : ∀ᵐ x ∂(volume.restrict (Set.Ioi (0 : ℝ))), ∀ τ ∈ Metric.ball τ₀ r,
      ‖F' τ x‖ ≤ bound x := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx τ hτ
    have hx0 : 0 ≤ x := hx.le
    have hdl : c ≤ ‖D τ x‖ := hden_bd τ (hball_im τ hτ) (hball_norm τ hτ) x hx0
    have hpi : ‖(π : ℂ)‖ = π := by rw [Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
    have hx_n : ‖(x : ℂ)‖ = x := by rw [Complex.norm_real, Real.norm_of_nonneg hx0]
    have ht1 : ‖(3 * π * I * (x : ℂ) ^ 2 * Complex.exp (3 * π * I * τ * (x : ℂ) ^ 2)) *
        (N τ x / D τ x)‖ ≤ C₁ * x ^ 2 * Real.exp (-3 * π * r * x ^ 2) := by
      rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_mul, norm_pow, norm_div,
        Complex.norm_ofNat, Complex.norm_I, mul_one, hpi, hx_n]
      have hg := hgauss_le τ hτ x
      have hq : ‖N τ x‖ / ‖D τ x‖ ≤ M_N / c :=
        div_le_div₀ (by positivity) (hN_bd τ hτ x hx0) hc hdl
      have hmul : 3 * π * x ^ 2 * ‖Complex.exp (3 * π * I * τ * (x : ℂ) ^ 2)‖ *
          (‖N τ x‖ / ‖D τ x‖) ≤
          3 * π * x ^ 2 * Real.exp (-3 * π * r * x ^ 2) * (M_N / c) := by gcongr
      exact hmul.trans_eq (by dsimp only [C₁]; ring)
    have ht2 : ‖Complex.exp (3 * π * I * τ * (x : ℂ) ^ 2) *
        ((N' τ x * D τ x - N τ x * D' τ x) / D τ x ^ 2)‖ ≤
        C₂ * x * Real.exp (-3 * π * r * x ^ 2) := by
      rw [norm_mul, norm_div, norm_pow]
      have hnum : ‖N' τ x * D τ x - N τ x * D' τ x‖ ≤ (9 * π * M_N + 6 * π * M_N) * x := by
        calc ‖N' τ x * D τ x - N τ x * D' τ x‖
            ≤ ‖N' τ x‖ * ‖D τ x‖ + ‖N τ x‖ * ‖D' τ x‖ := by
              simpa only [norm_mul] using norm_sub_le (N' τ x * D τ x) (N τ x * D' τ x)
          _ ≤ (3 * π * M_N * x) * 3 + M_N * (6 * π * x) := by
              gcongr
              · exact hN'_bd τ hτ x hx0
              · exact hD_up τ hτ x hx0
              · exact hN_bd τ hτ x hx0
              · exact hD'_bd τ hτ x hx0
          _ = (9 * π * M_N + 6 * π * M_N) * x := by ring
      have hq : ‖N' τ x * D τ x - N τ x * D' τ x‖ / ‖D τ x‖ ^ 2 ≤
          ((9 * π * M_N + 6 * π * M_N) * x) / c ^ 2 :=
        div_le_div₀ (by positivity) hnum (sq_pos_of_pos hc) (pow_le_pow_left₀ hc.le hdl 2)
      have hmul : ‖Complex.exp (3 * π * I * τ * (x : ℂ) ^ 2)‖ *
          (‖N' τ x * D τ x - N τ x * D' τ x‖ / ‖D τ x‖ ^ 2) ≤
          Real.exp (-3 * π * r * x ^ 2) * (((9 * π * M_N + 6 * π * M_N) * x) / c ^ 2) := by
        gcongr; exact hgauss_le τ hτ x
      exact hmul.trans_eq (by dsimp only [C₂]; ring)
    exact (norm_add_le _ _).trans (by dsimp only [bound]; linarith)
  have hdiff_pt : ∀ᵐ x ∂(volume.restrict (Set.Ioi (0 : ℝ))), ∀ τ ∈ Metric.ball τ₀ r,
      HasDerivAt (fun z ↦ F z x) (F' τ x) τ := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx τ hτ
    have hd_exp : ∀ (a : ℂ), HasDerivAt (fun z : ℂ ↦ Complex.exp (a * z))
        (a * Complex.exp (a * τ)) τ := fun a ↦ by
      have hlin : HasDerivAt (fun z : ℂ ↦ a * z) a τ := by
        simpa using (hasDerivAt_id τ).const_mul a
      simpa [mul_comm] using HasDerivAt.cexp hlin
    have hd_g : HasDerivAt (fun z : ℂ ↦ Complex.exp (3 * π * I * z * (x : ℂ) ^ 2))
        (3 * π * I * (x : ℂ) ^ 2 * Complex.exp (3 * π * I * τ * (x : ℂ) ^ 2)) τ := by
      have hre_g : (fun z : ℂ ↦ Complex.exp (3 * π * I * z * (x : ℂ) ^ 2)) =
          fun z ↦ Complex.exp ((3 * π * I * (x : ℂ) ^ 2) * z) := by ext z; congr 1; ring
      rw [hre_g]
      refine (hd_exp (3 * π * I * (x : ℂ) ^ 2)).congr_deriv ?_
      congr 2; ring
    have hd_k : ∀ (k : ℂ), HasDerivAt (fun z : ℂ ↦ Complex.exp (k * π * I * z * (x : ℂ)))
        (k * π * I * (x : ℂ) * Complex.exp (k * π * I * τ * (x : ℂ))) τ := fun k ↦ by
      have hre_k : (fun z : ℂ ↦ Complex.exp (k * π * I * z * (x : ℂ))) =
          fun z ↦ Complex.exp ((k * π * I * (x : ℂ)) * z) := by ext z; congr 1; ring
      rw [hre_k]
      refine (hd_exp (k * π * I * (x : ℂ))).congr_deriv ?_
      congr 2; ring
    have hd1 : HasDerivAt (fun z : ℂ ↦ Complex.exp (π * I * z * (x : ℂ)))
        (π * I * (x : ℂ) * Complex.exp (π * I * τ * (x : ℂ))) τ := by simpa using hd_k 1
    have hdN : HasDerivAt (fun z ↦ N z x) (N' τ x) τ :=
      ((hd1.const_mul a₁).add ((hd_k 2).const_mul a₂)).add ((hd_k 3).const_mul a₃)
    have hdD : HasDerivAt (fun z ↦ D z x) (D' τ x) τ :=
      (((hd_k 2).const_mul s).const_add (1 : ℂ)).add (hd_k 4)
    exact hd_g.mul (hdN.div hdD (hD_ne τ hτ x hx.le))
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds τ₀ hr)
    hF_meas hF_int hF'_meas hF'_bd hbound_int hdiff_pt).2.differentiableAt.differentiableWithinAt

/-- Holomorphicity of Watson's Mordell integral $j_1(\tau)$ on the upper half-plane. -/
lemma differentiableOn_watsonJ1 : DifferentiableOn ℂ watsonJ1 {τ : ℂ | 0 < τ.im} := by
  have h := differentiableOn_mordell_rational 1 0 1 1 (Or.inl rfl)
  refine h.congr fun τ hτ ↦ ?_
  rw [watsonJ1_def]
  refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
  have hw : 0 < (π * τ * (x : ℂ)).im := by
    have : (π * τ * (x : ℂ)).im = π * τ.im * x := by simp [mul_im]
    rw [this]; exact mul_pos (mul_pos Real.pi_pos hτ) hx
  have hrat := sin_ratio_two_three_eq hw
  rw [show 2 * (π * τ * (x : ℂ)) = 2 * π * τ * (x : ℂ) by ring,
    show 3 * (π * τ * (x : ℂ)) = 3 * π * τ * (x : ℂ) by ring] at hrat
  rw [hrat]; congr 1
  have h1 : I * (π * τ * (x : ℂ)) = π * I * τ * (x : ℂ) := by ring
  have h2 : 2 * I * (π * τ * (x : ℂ)) = 2 * π * I * τ * (x : ℂ) := by ring
  have h4 : 4 * I * (π * τ * (x : ℂ)) = 4 * π * I * τ * (x : ℂ) := by ring
  have h3 : Complex.exp (π * I * τ * (x : ℂ)) * Complex.exp (2 * π * I * τ * (x : ℂ)) =
      Complex.exp (3 * π * I * τ * (x : ℂ)) := by rw [← Complex.exp_add]; congr 1; ring
  rw [h1, h2, h4]; simp only [one_mul, zero_mul, add_zero]; rw [mul_add, mul_one, h3]

/-- Holomorphicity of Watson's Mordell integral $j_2(\tau)$ on the upper half-plane. -/
lemma differentiableOn_watsonJ2 : DifferentiableOn ℂ watsonJ2 {τ : ℂ | 0 < τ.im} := by
  have h := differentiableOn_mordell_rational 0 1 0 (-1) (Or.inr rfl)
  refine h.congr fun τ hτ ↦ ?_
  rw [watsonJ2_def]
  refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
  have hw : 0 < (π * τ * (x : ℂ)).im := by
    have : (π * τ * (x : ℂ)).im = π * τ.im * x := by simp [mul_im]
    rw [this]; exact mul_pos (mul_pos Real.pi_pos hτ) hx
  have hrat := cos_ratio_one_three_eq hw
  rw [show 3 * (π * τ * (x : ℂ)) = 3 * π * τ * (x : ℂ) by ring] at hrat
  rw [hrat]; congr 1
  rw [show 2 * I * (π * τ * (x : ℂ)) = 2 * π * I * τ * (x : ℂ) by ring,
    show 4 * I * (π * τ * (x : ℂ)) = 4 * π * I * τ * (x : ℂ) by ring]; ring

/-- Holomorphicity of Watson's Mordell integral $j_3(\tau)$ on the upper half-plane. -/
lemma differentiableOn_watsonJ3 : DifferentiableOn ℂ watsonJ3 {τ : ℂ | 0 < τ.im} := by
  have h := differentiableOn_mordell_rational 0 1 0 1 (Or.inl rfl)
  refine h.congr fun τ hτ ↦ ?_
  rw [watsonJ3_def]
  refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
  have hw : 0 < (π * τ * (x : ℂ)).im := by
    have : (π * τ * (x : ℂ)).im = π * τ.im * x := by simp [mul_im]
    rw [this]; exact mul_pos (mul_pos Real.pi_pos hτ) hx
  have hrat := sin_ratio_one_three_eq hw
  rw [show 3 * (π * τ * (x : ℂ)) = 3 * π * τ * (x : ℂ) by ring] at hrat
  rw [hrat]; congr 1
  rw [show 2 * I * (π * τ * (x : ℂ)) = 2 * π * I * τ * (x : ℂ) by ring,
    show 4 * I * (π * τ * (x : ℂ)) = 4 * π * I * τ * (x : ℂ) by ring]; ring

end Papers.arxiv_2510_21157
