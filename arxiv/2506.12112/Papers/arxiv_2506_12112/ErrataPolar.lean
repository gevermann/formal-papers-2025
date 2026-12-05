module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Reinhard Hansen, Chen Tong, "A
   Unifying Integral Representation of the Gamma Function and Its Reciprocal", arXiv:2506.12112,
   https://arxiv.org/abs/2506.12112. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_12112.Contour
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.CircleMap
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Formal Modulus Counterexample for the Polar $BC$-Arc Discrepancy

This module proves that omitting the factor of $2$ in the imaginary part
$\mathrm{Im}((R e^{i\theta})^2) = 2 R^2 \cos\theta \sin\theta$ along the circular arc $BC$
changes not only the complex value of `pieceBC` (`erratum_pieceBC_polar_missing_two` in
`Papers.arxiv_2506_12112.Errata`), but also its modulus $\|I_{BC}(y)\|$, via an explicit
counterexample at $\sigma = 3$, $T = 1 / 20$, and $y = -1$ (satisfying $\sigma > 0$, $T > 0$, and
$\mathrm{Re}(y) \le 0$).

## Main declarations

* `Papers.arxiv_2506_12112.erratum_pieceBC_polar_missing_two_norm`: proof that
  $\|I_{BC}(-1)\| \ne \|\int_\Theta^{\pi / 2} \cdots\,\mathrm{d}\theta\|$ when $2$ is omitted from
  $i(2 R^2 \cos\theta \sin\theta)$ at $\sigma = 3$ and $T = 1 / 20$.

## Source correspondence

* `RecipGamma.tex`:
  - Line 311 polar arc display for $|I_{BC}(y)|$: `erratum_pieceBC_polar_missing_two_norm`.

## Formalization Notes

* Line 311 of `RecipGamma.tex` (`arXiv:2506.12112`) writes
  $R^2 \cos(2\theta) + i(R^2 \cos\theta \sin\theta)$ instead of
  $R^2 \cos(2\theta) + i(2 R^2 \cos\theta \sin\theta)$ inside the modulus $|I_{BC}(y)|$.
-/

public section

namespace Papers.arxiv_2506_12112

open Complex Filter MeasureTheory Set
open scoped Real

private noncomputable def missingTwoR : ℝ := Real.sqrt (3 ^ 2 + (1 / 20 : ℝ) ^ 2)

private noncomputable def missingTwoTheta : ℝ := Real.arccos (3 / missingTwoR)

private lemma missingTwoR_pos : 0 < missingTwoR := Real.sqrt_pos.mpr (by norm_num)

private lemma missingTwoR_sq : missingTwoR ^ 2 = 3601 / 400 := by
  dsimp only [missingTwoR]
  rw [Real.sq_sqrt (by norm_num)]
  norm_num

private lemma missingTwoTheta_nonneg : 0 ≤ missingTwoTheta := Real.arccos_nonneg _

private lemma missingTwoTheta_lt : missingTwoTheta < 1 / 25 := by
  have hpi : |(1 / 25 : ℝ)| ≤ Real.pi := by
    rw [abs_of_nonneg (by norm_num)]
    linarith [Real.pi_gt_three]
  have hcos_le : Real.cos (1 / 25 : ℝ) ≤ 1 - 2 / Real.pi ^ 2 * (1 / 25 : ℝ) ^ 2 :=
    Real.cos_le_one_sub_mul_cos_sq hpi
  have hpi4 : Real.pi ^ 2 < 16 := by
    have h1 := Real.pi_lt_four
    have h2 := Real.pi_pos
    nlinarith
  have hcos_lt_rat : Real.cos (1 / 25 : ℝ) < 4999 / 5000 := by
    have hdiv : (2 : ℝ) / 16 < 2 / Real.pi ^ 2 := by gcongr
    nlinarith
  have hsq_lt : (4999 / 5000 : ℝ) ^ 2 < (3 / missingTwoR) ^ 2 := by
    rw [div_pow, div_pow, missingTwoR_sq]
    norm_num
  have hcos_lt : Real.cos (1 / 25 : ℝ) < 3 / missingTwoR := by
    have h3pos : 0 < 3 / missingTwoR := div_pos (by norm_num) missingTwoR_pos
    have hcos_nonneg : 0 ≤ Real.cos (1 / 25 : ℝ) :=
      Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], by linarith [Real.pi_gt_three]⟩
    nlinarith [sq_nonneg (3 / missingTwoR - 4999 / 5000)]
  have hle_pi : (1 / 25 : ℝ) ≤ Real.pi := by linarith [Real.pi_gt_three]
  rw [← Real.arccos_cos (by norm_num : (0 : ℝ) ≤ 1 / 25) hle_pi]
  refine Real.arccos_lt_arccos (Real.neg_one_le_cos _) hcos_lt ?_
  have hdiv_sq : (3 / missingTwoR) ^ 2 ≤ 1 := by
    rw [div_pow, missingTwoR_sq]
    norm_num
  nlinarith [div_pos (by norm_num : (0 : ℝ) < 3) missingTwoR_pos]

private lemma pieceBC_neg_one_norm_le :
    ‖pieceBC 3 (1 / 20) (-1)‖ ≤ (505 / 1000 : ℝ) * Real.exp 9 := by
  let R : ℝ := missingTwoR
  let Θ : ℝ := missingTwoTheta
  let F : ℝ → ℂ := fun θ ↦ (1 / 2 : ℂ) * Complex.exp (circleMap 0 R θ ^ 2)
  let f : ℝ → ℂ := fun θ ↦
    Complex.I * circleMap 0 R θ *
      (circleMap 0 R θ ^ (-(-1 : ℂ)) * Complex.exp (circleMap 0 R θ ^ 2))
  have hF_deriv : ∀ θ ∈ Set.uIcc Θ (Real.pi / 2), HasDerivAt F (f θ) θ := by
    intro θ _
    have hlin : HasDerivAt (fun t : ℝ ↦ (t : ℂ) * Complex.I) Complex.I θ := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := θ)).mul_const Complex.I
    have hcm : HasDerivAt (fun t : ℝ ↦ circleMap 0 R t) (Complex.I * circleMap 0 R θ) θ := by
      have h := hlin.cexp.const_mul (R : ℂ)
      refine (h.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ ?_)).congr_deriv ?_
      · simp [circleMap_zero, Complex.exp_mul_I]
      · simp only [circleMap_zero, Complex.exp_mul_I]
        ring
    have hpow := (hcm.pow 2).cexp.const_mul (1 / 2 : ℂ)
    refine hpow.congr_deriv ?_
    dsimp only [f, Pi.pow_apply]
    rw [neg_neg, Complex.cpow_one, Nat.cast_ofNat]
    norm_num
    ring
  have hf_cont : Continuous f := by
    have hfun : f = fun θ : ℝ ↦
        Complex.I * ((R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
          (((R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
            Complex.exp (((R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ^ 2)) := by
      ext θ
      simp [f, circleMap_zero]
    rw [hfun]
    have hcircle : Continuous fun θ : ℝ ↦ (R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) :=
      continuous_const.mul (Complex.continuous_ofReal.mul continuous_const).cexp
    exact (continuous_const.mul hcircle).mul (hcircle.mul (hcircle.pow 2).cexp)
  have hint : pieceBC 3 (1 / 20) (-1) = F (Real.pi / 2) - F Θ := by
    rw [pieceBC_def]
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv
      (hf_cont.intervalIntegrable _ _)
  have hpi2 : circleMap 0 R (Real.pi / 2) = (R : ℂ) * Complex.I := by
    rw [circleMap_zero]
    simp [Complex.exp_mul_I]
  have hnorm_pi2 : ‖Complex.exp (circleMap 0 R (Real.pi / 2) ^ 2)‖ ≤ 1 := by
    rw [hpi2, mul_pow, Complex.I_sq, mul_neg_one, Complex.norm_exp]
    have hre : (-((R : ℂ) ^ 2)).re = -(R ^ 2) := by
      rw [← Complex.ofReal_pow, Complex.neg_re, Complex.ofReal_re]
    rw [hre, Real.exp_le_one_iff]
    exact neg_nonpos.mpr (sq_nonneg R)
  have hΘ_cos : Real.cos Θ = 3 / R := by
    have hpos : 0 ≤ 3 / R := div_nonneg (by norm_num) missingTwoR_pos.le
    refine Real.cos_arccos (by linarith) ?_
    have hsq : (3 / R) ^ 2 ≤ 1 := by
      rw [div_pow, show R ^ 2 = 3601 / 400 from missingTwoR_sq]
      norm_num
    nlinarith
  have hΘ_sin : Real.sin Θ = (1 / 20 : ℝ) / R := by
    dsimp only [Θ, missingTwoTheta]
    rw [Real.sin_arccos, div_pow, show R ^ 2 = 3601 / 400 from missingTwoR_sq]
    have h1 : 1 - (3 : ℝ) ^ 2 / (3601 / 400) = ((1 / 20 : ℝ) / R) ^ 2 := by
      rw [div_pow, show R ^ 2 = 3601 / 400 from missingTwoR_sq]
      norm_num
    rw [h1, Real.sqrt_sq (div_nonneg (by norm_num) missingTwoR_pos.le)]
  have hΘ_cm : circleMap 0 R Θ = (3 : ℂ) + ((1 / 20 : ℝ) : ℂ) * Complex.I := by
    rw [circleMap_zero, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      hΘ_cos, hΘ_sin]
    have hR_ne : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr missingTwoR_pos.ne'
    push_cast
    field_simp [hR_ne]
  have hnorm_Θ : ‖Complex.exp (circleMap 0 R Θ ^ 2)‖ ≤ Real.exp 9 := by
    rw [hΘ_cm, Complex.norm_exp, Real.exp_le_exp]
    have hre : (((3 : ℂ) + ((1 / 20 : ℝ) : ℂ) * Complex.I) ^ 2).re = 9 - 1 / 400 := by
      simp [sq, Complex.mul_re]
      norm_num
    rw [hre]
    norm_num
  have hexp9_ge : (512 : ℝ) ≤ Real.exp 9 := by
    have h1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have h2 : (2 : ℝ) ^ 9 ≤ Real.exp 1 ^ 9 := pow_le_pow_left₀ (by norm_num) h1 9
    rw [← Real.exp_nat_mul] at h2
    norm_num at h2
    exact h2
  rw [hint, ← mul_sub]
  calc
    ‖(1 / 2 : ℂ) * (Complex.exp (circleMap 0 R (Real.pi / 2) ^ 2) -
        Complex.exp (circleMap 0 R Θ ^ 2))‖
        = (1 / 2 : ℝ) * ‖Complex.exp (circleMap 0 R (Real.pi / 2) ^ 2) -
            Complex.exp (circleMap 0 R Θ ^ 2)‖ := by
          rw [norm_mul, show ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) by norm_num]
    _ ≤ (1 / 2 : ℝ) * (‖Complex.exp (circleMap 0 R (Real.pi / 2) ^ 2)‖ +
          ‖Complex.exp (circleMap 0 R Θ ^ 2)‖) := by
          gcongr
          exact norm_sub_le _ _
    _ ≤ (1 / 2 : ℝ) * (1 + Real.exp 9) := by gcongr
    _ ≤ (1 / 2 : ℝ) * ((10 / 1000 : ℝ) * Real.exp 9 + Real.exp 9) := by
          gcongr
          linarith
    _ = (505 / 1000 : ℝ) * Real.exp 9 := by ring

private noncomputable def missingTwoIntegrand (θ : ℝ) : ℂ :=
  (missingTwoR : ℂ) ^ (-(-1 : ℂ)) * Complex.exp (-Complex.I * θ * (-1 : ℂ)) *
    Complex.exp
      (((missingTwoR ^ 2 * Real.cos (2 * θ) : ℝ) : ℂ) +
        Complex.I * ((missingTwoR ^ 2 * Real.cos θ * Real.sin θ : ℝ) : ℂ)) *
    (Complex.I * (missingTwoR : ℂ) * Complex.exp (Complex.I * θ))

private noncomputable def missingTwoH (θ : ℝ) : ℝ :=
  missingTwoR ^ 2 * Real.exp (missingTwoR ^ 2 * Real.cos (2 * θ)) *
    Real.sin (2 * θ + missingTwoR ^ 2 * Real.cos θ * Real.sin θ)

private lemma missingTwoIntegrand_eq (θ : ℝ) :
    missingTwoIntegrand θ =
      ((missingTwoR ^ 2 * Real.exp (missingTwoR ^ 2 * Real.cos (2 * θ)) : ℝ) : ℂ) *
        (Complex.I * Complex.exp
          (((2 * θ + missingTwoR ^ 2 * Real.cos θ * Real.sin θ : ℝ) : ℂ) * Complex.I)) := by
  dsimp only [missingTwoIntegrand]
  have hiy : -Complex.I * (θ : ℂ) * (-1 : ℂ) = Complex.I * (θ : ℂ) := by ring
  rw [neg_neg, Complex.cpow_one, hiy, Complex.exp_add, ← Complex.ofReal_exp]
  have hexp :
      Complex.exp (Complex.I * (θ : ℂ)) *
          Complex.exp (Complex.I * ((missingTwoR ^ 2 * Real.cos θ * Real.sin θ : ℝ) : ℂ)) *
          Complex.exp (Complex.I * (θ : ℂ)) =
        Complex.exp
          (((2 * θ + missingTwoR ^ 2 * Real.cos θ * Real.sin θ : ℝ) : ℂ) * Complex.I) := by
    rw [← Complex.exp_add, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  calc
    (missingTwoR : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) *
          (((Real.exp (missingTwoR ^ 2 * Real.cos (2 * θ)) : ℝ) : ℂ) *
            Complex.exp (Complex.I * ((missingTwoR ^ 2 * Real.cos θ * Real.sin θ : ℝ) : ℂ))) *
          (Complex.I * (missingTwoR : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))
        = ((missingTwoR : ℂ) ^ 2 * (Real.exp (missingTwoR ^ 2 * Real.cos (2 * θ)) : ℂ)) *
            (Complex.I * (Complex.exp (Complex.I * (θ : ℂ)) *
              Complex.exp (Complex.I * ((missingTwoR ^ 2 * Real.cos θ * Real.sin θ : ℝ) : ℂ)) *
              Complex.exp (Complex.I * (θ : ℂ)))) := by ring
    _ = ((missingTwoR ^ 2 * Real.exp (missingTwoR ^ 2 * Real.cos (2 * θ)) : ℝ) : ℂ) *
          (Complex.I * Complex.exp
            (((2 * θ + missingTwoR ^ 2 * Real.cos θ * Real.sin θ : ℝ) : ℂ) * Complex.I)) := by
        rw [hexp, Complex.ofReal_mul, Complex.ofReal_pow]

private lemma neg_missingTwoIntegrand_re (θ : ℝ) :
    -(missingTwoIntegrand θ).re = missingTwoH θ := by
  rw [missingTwoIntegrand_eq θ, Complex.exp_mul_I]
  simp only [missingTwoH, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.cos_ofReal_re,
    Complex.cos_ofReal_im, Complex.sin_ofReal_re, Complex.sin_ofReal_im]
  ring

private lemma continuous_missingTwoIntegrand : Continuous missingTwoIntegrand := by
  have hfun : missingTwoIntegrand = fun θ ↦
      ((missingTwoR ^ 2 * Real.exp (missingTwoR ^ 2 * Real.cos (2 * θ)) : ℝ) : ℂ) *
        (Complex.I * Complex.exp
          (((2 * θ + missingTwoR ^ 2 * Real.cos θ * Real.sin θ : ℝ) : ℂ) * Complex.I)) :=
    funext missingTwoIntegrand_eq
  rw [hfun]
  fun_prop

private lemma continuous_missingTwoH : Continuous missingTwoH := by
  unfold missingTwoH
  fun_prop

private lemma missingTwo_cos_le_quartic {x : ℝ} (hx : 0 ≤ x) :
    Real.cos x ≤ 1 - x ^ 2 / 2 + x ^ 4 / 24 := by
  let f : ℝ → ℝ := fun t ↦ 1 - t ^ 2 / 2 + t ^ 4 / 24 - Real.cos t
  have hderiv : ∀ t ∈ Set.Ici (0 : ℝ), HasDerivAt f (Real.sin t - (t - t ^ 3 / 6)) t := by
    intro t _
    have h1 := ((hasDerivAt_const t 1).sub ((hasDerivAt_pow 2 t).div_const 2)).add
      ((hasDerivAt_pow 4 t).div_const 24)
    have h2 := h1.sub (Real.hasDerivAt_cos t)
    refine h2.congr_deriv ?_
    ring
  have hmono : MonotoneOn f (Set.Ici 0) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
    · exact (by fun_prop : Continuous f).continuousOn
    · intro t ht
      exact (hderiv t (interior_subset ht)).hasDerivWithinAt
    · intro t ht
      rw [interior_Ici] at ht
      exact sub_nonneg.mpr (Real.sin_ge_sub_cube ht.le)
  have h0 : f 0 ≤ f x := hmono (by simp) hx hx
  change 1 - (0 : ℝ) ^ 2 / 2 + (0 : ℝ) ^ 4 / 24 - Real.cos 0 ≤
      1 - x ^ 2 / 2 + x ^ 4 / 24 - Real.cos x at h0
  norm_num at h0
  linarith

private lemma missingTwo_one_add_div_pow_le_exp {x : ℝ} {n : ℕ} (hn : n ≠ 0)
    (hx : 0 ≤ 1 + x / n) : (1 + x / n) ^ n ≤ Real.exp x := by
  have h1 : 1 + x / n ≤ Real.exp (x / n) := by linarith [Real.add_one_le_exp (x / n)]
  have h2 := pow_le_pow_left₀ hx h1 n
  rw [← Real.exp_nat_mul] at h2
  have hmul : (n : ℝ) * (x / n) = x := mul_div_cancel₀ x (Nat.cast_ne_zero.mpr hn)
  rwa [hmul] at h2

private lemma missingTwo_exp_neg_ge_of_le {u : ℝ} {n : ℕ} (hn : n ≠ 0) (hu : u ≤ n) :
    (1 - u / n) ^ n ≤ Real.exp (-u) := by
  have hx : 0 ≤ 1 + (-u) / n := by
    rw [neg_div, ← sub_eq_add_neg, sub_nonneg]
    exact (div_le_one (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn))).mpr hu
  have h := missingTwo_one_add_div_pow_le_exp (x := -u) hn hx
  rwa [neg_div, ← sub_eq_add_neg] at h

private lemma missingTwo_exp_neg_le_inv {u : ℝ} {n : ℕ} (hn : n ≠ 0) (hu : 0 ≤ u) :
    Real.exp (-u) ≤ ((1 + u / n) ^ n)⁻¹ := by
  have hx : 0 ≤ 1 + u / n := by positivity
  have h := missingTwo_one_add_div_pow_le_exp (x := u) hn hx
  have hpos : 0 < (1 + u / n) ^ n := pow_pos (by positivity) n
  rw [Real.exp_neg]
  exact inv_anti₀ hpos h

private lemma missingTwo_sin_arg_bounds {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 7 / 25) :
    0 ≤ 2 * θ + missingTwoR ^ 2 * Real.cos θ * Real.sin θ ∧
      2 * θ + missingTwoR ^ 2 * Real.cos θ * Real.sin θ ≤ 30807 / 10000 := by
  have hθ2 : 2 * θ ≤ 14 / 25 := by linarith
  have hsin_nonneg : 0 ≤ Real.sin (2 * θ) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [Real.pi_gt_three])
  have hsin_le : Real.sin (2 * θ) ≤ 2 * θ := Real.sin_le (by linarith)
  have hcs : Real.cos θ * Real.sin θ = Real.sin (2 * θ) / 2 := by
    rw [Real.sin_two_mul]
    ring
  rw [mul_assoc, hcs, ← mul_div_assoc, missingTwoR_sq]
  constructor
  · positivity
  · nlinarith

private lemma missingTwo_int1_nonneg :
    0 ≤ ∫ θ in missingTwoTheta..(1 / 25 : ℝ), missingTwoH θ := by
  refine intervalIntegral.integral_nonneg missingTwoTheta_lt.le fun θ hθ ↦ ?_
  have hθ0 : 0 ≤ θ := missingTwoTheta_nonneg.trans hθ.1
  have hθ1 : θ ≤ 7 / 25 := hθ.2.trans (by norm_num)
  obtain ⟨hlo, hhi⟩ := missingTwo_sin_arg_bounds hθ0 hθ1
  have hpi : (30807 / 10000 : ℝ) ≤ Real.pi := by linarith [Real.pi_gt_d2]
  have hsin : 0 ≤ Real.sin (2 * θ + missingTwoR ^ 2 * Real.cos θ * Real.sin θ) :=
    Real.sin_nonneg_of_nonneg_of_le_pi hlo (hhi.trans hpi)
  dsimp only [missingTwoH]
  exact mul_nonneg (mul_nonneg (sq_nonneg _) (Real.exp_pos _).le) hsin

private def missingTwoSinLower (x : ℚ) : ℚ :=
  if x ≤ 157 / 100 then x - x ^ 3 / 6
  else if 158 / 100 ≤ x then (31415 / 10000 - x) - (31415 / 10000 - x) ^ 3 / 6
  else 0

private lemma missingTwoSinLower_le_sin {x : ℚ} (hx0 : 0 ≤ x) (hx1 : x ≤ 31415 / 10000) :
    (missingTwoSinLower x : ℝ) ≤ Real.sin (x : ℝ) := by
  have hx0R : (0 : ℝ) ≤ (x : ℝ) := Rat.cast_nonneg.mpr hx0
  have hx1R : (x : ℝ) ≤ 31415 / 10000 := by
    have hq := Rat.cast_le (K := ℝ) |>.mpr hx1
    push_cast at hq
    exact hq
  dsimp only [missingTwoSinLower]
  split_ifs with h1 h2
  · push_cast
    exact Real.sin_ge_sub_cube hx0R
  · push_cast
    have h2R : (158 / 100 : ℝ) ≤ (x : ℝ) := by
      have hq := Rat.cast_le (K := ℝ) |>.mpr h2
      push_cast at hq
      exact hq
    have hsub0 : 0 ≤ (31415 / 10000 : ℝ) - (x : ℝ) := by linarith
    have hsub_le : (31415 / 10000 : ℝ) - (x : ℝ) ≤ Real.pi - (x : ℝ) := by
      linarith [Real.pi_gt_d4]
    have hpi_sub : Real.pi - (x : ℝ) ≤ Real.pi / 2 := by
      linarith [Real.pi_lt_d4]
    have hsin1 := Real.sin_ge_sub_cube hsub0
    have hsin2 := Real.sin_le_sin_of_le_of_le_pi_div_two
      (by linarith [Real.pi_pos]) hpi_sub hsub_le
    rw [Real.sin_pi_sub] at hsin2
    linarith
  · push_cast
    exact Real.sin_nonneg_of_nonneg_of_le_pi hx0R (by linarith [Real.pi_gt_d4])

private lemma min_missingTwoSinLower_le_sin {a b : ℚ} (ha0 : 0 ≤ a) (hab : a ≤ b)
    (hb1 : b ≤ 31415 / 10000) {β : ℝ} (hlo : (a : ℝ) ≤ β) (hhi : β ≤ (b : ℝ)) :
    min (missingTwoSinLower a : ℝ) (missingTwoSinLower b : ℝ) ≤ Real.sin β := by
  have ha1 : a ≤ 31415 / 10000 := hab.trans hb1
  have hb0 : 0 ≤ b := ha0.trans hab
  have ha_sin := missingTwoSinLower_le_sin ha0 ha1
  have hb_sin := missingTwoSinLower_le_sin hb0 hb1
  have ha0R : (0 : ℝ) ≤ (a : ℝ) := Rat.cast_nonneg.mpr ha0
  have hb1R : (b : ℝ) ≤ 31415 / 10000 := by
    have hq := Rat.cast_le (K := ℝ) |>.mpr hb1
    push_cast at hq
    exact hq
  rcases le_total β (Real.pi / 2) with hmid | hmid
  · have hmono : Real.sin (a : ℝ) ≤ Real.sin β :=
      Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) hmid hlo
    exact (min_le_left _ _).trans (ha_sin.trans hmono)
  · have hb_le_pi : (b : ℝ) ≤ Real.pi := by linarith [Real.pi_gt_d4]
    have hmono : Real.sin (Real.pi - (b : ℝ)) ≤ Real.sin (Real.pi - β) :=
      Real.sin_le_sin_of_le_of_le_pi_div_two
        (by linarith [Real.pi_pos]) (by linarith) (by linarith)
    rw [Real.sin_pi_sub, Real.sin_pi_sub] at hmono
    exact (min_le_right _ _).trans (hb_sin.trans hmono)

private def missingTwoT (k : ℕ) : ℚ := 1 / 25 + (k : ℚ) * (3 / 100)

private def missingTwoUQ (k : Fin 8) : ℚ :=
  9 - (3601 / 400 : ℚ) * (1 - (2 * missingTwoT (k.val + 1)) ^ 2 / 2)

private def missingTwoAloQ (k : Fin 8) : ℚ :=
  2 * missingTwoT k.val +
    (3601 / 800 : ℚ) * (2 * missingTwoT k.val - (2 * missingTwoT k.val) ^ 3 / 6)

private def missingTwoAhiQ (k : Fin 8) : ℚ :=
  (4401 / 400 : ℚ) * missingTwoT (k.val + 1)

private def missingTwoQQ (k : Fin 8) : ℚ :=
  (3601 / 400 : ℚ) * (1 - missingTwoUQ k / 8) ^ 8 *
    min (missingTwoSinLower (missingTwoAloQ k)) (missingTwoSinLower (missingTwoAhiQ k)) *
    (3 / 100)

private lemma missingTwo_q_bounds (k : Fin 8) :
    0 ≤ missingTwoUQ k ∧ missingTwoUQ k ≤ 8 ∧
      0 ≤ missingTwoAloQ k ∧ missingTwoAloQ k ≤ missingTwoAhiQ k ∧
      missingTwoAhiQ k ≤ 31415 / 10000 ∧
      0 ≤ min (missingTwoSinLower (missingTwoAloQ k)) (missingTwoSinLower (missingTwoAhiQ k)) := by
  fin_cases k <;>
    norm_num [missingTwoUQ, missingTwoAloQ, missingTwoAhiQ, missingTwoT, missingTwoSinLower]

private lemma missingTwo_q_sum : (811 / 1000 : ℚ) ≤ ∑ k : Fin 8, missingTwoQQ k := by
  rw [Fin.sum_univ_eight]
  norm_num [missingTwoQQ, missingTwoUQ, missingTwoAloQ, missingTwoAhiQ, missingTwoT,
    missingTwoSinLower]

private lemma missingTwo_sub_bound (k : Fin 8) :
    (missingTwoQQ k : ℝ) * Real.exp 9 ≤
      ∫ θ in (missingTwoT k.val : ℝ)..(missingTwoT (k.val + 1) : ℝ), missingTwoH θ := by
  obtain ⟨_, hu8, hal0, halo, hahi, hsmin0⟩ := missingTwo_q_bounds k
  have ht_le : (missingTwoT k.val : ℝ) ≤ (missingTwoT (k.val + 1) : ℝ) := by
    have : missingTwoT k.val ≤ missingTwoT (k.val + 1) := by
      dsimp only [missingTwoT]
      push_cast
      linarith
    exact Rat.cast_le.mpr this
  have ht_diff : (missingTwoT (k.val + 1) : ℝ) - (missingTwoT k.val : ℝ) = 3 / 100 := by
    have hq : missingTwoT (k.val + 1) - missingTwoT k.val = 3 / 100 := by
      dsimp only [missingTwoT]
      push_cast
      ring
    have hr := congr_arg (Rat.cast (K := ℝ)) hq
    push_cast at hr
    exact hr
  have ht0_nonneg : (0 : ℝ) ≤ (missingTwoT k.val : ℝ) := by
    have : (0 : ℚ) ≤ missingTwoT k.val := by
      dsimp only [missingTwoT]
      positivity
    exact Rat.cast_nonneg.mpr this
  have ht1_le : (missingTwoT (k.val + 1) : ℝ) ≤ 7 / 25 := by
    have hlt : k.val + 1 ≤ 8 := Nat.succ_le_of_lt k.isLt
    have hk : (missingTwoT (k.val + 1) : ℚ) ≤ 7 / 25 := by
      dsimp only [missingTwoT]
      have hcast : ((k.val + 1 : ℕ) : ℚ) ≤ 8 := by exact_mod_cast hlt
      linarith
    have hr := Rat.cast_le (K := ℝ) |>.mpr hk
    push_cast at hr
    exact hr
  let c : ℝ :=
    (3601 / 400 : ℝ) * (1 - (missingTwoUQ k : ℝ) / 8) ^ 8 *
      min (missingTwoSinLower (missingTwoAloQ k) : ℝ)
        (missingTwoSinLower (missingTwoAhiQ k) : ℝ) *
      Real.exp 9
  have hpoint : ∀ θ ∈ Set.Icc (missingTwoT k.val : ℝ) (missingTwoT (k.val + 1) : ℝ),
      c ≤ missingTwoH θ := by
    intro θ hθ
    have hθ0 : 0 ≤ θ := ht0_nonneg.trans hθ.1
    have hθ1 : θ ≤ (missingTwoT (k.val + 1) : ℝ) := hθ.2
    have h2t1_le_pi : 2 * (missingTwoT (k.val + 1) : ℝ) ≤ Real.pi := by
      linarith [ht1_le, Real.pi_gt_three]
    have hcos_mono : Real.cos (2 * (missingTwoT (k.val + 1) : ℝ)) ≤ Real.cos (2 * θ) :=
      Real.cos_le_cos_of_nonneg_of_le_pi (by linarith) h2t1_le_pi (by linarith)
    have hcos_quad : 1 - (2 * (missingTwoT (k.val + 1) : ℝ)) ^ 2 / 2 ≤ Real.cos (2 * θ) :=
      Real.one_sub_sq_div_two_le_cos.trans hcos_mono
    have h9_sub_le : 9 - missingTwoR ^ 2 * Real.cos (2 * θ) ≤ (missingTwoUQ k : ℝ) := by
      rw [missingTwoR_sq]
      have huQ : (missingTwoUQ k : ℝ) =
          9 - (3601 / 400 : ℝ) * (1 - (2 * (missingTwoT (k.val + 1) : ℝ)) ^ 2 / 2) := by
        dsimp only [missingTwoUQ]
        push_cast
        ring
      rw [huQ]
      nlinarith
    have hexp_ge : (1 - (missingTwoUQ k : ℝ) / 8) ^ 8 * Real.exp 9 ≤
        Real.exp (missingTwoR ^ 2 * Real.cos (2 * θ)) := by
      have hu8R : (missingTwoUQ k : ℝ) ≤ 8 := by
        have hr := Rat.cast_le (K := ℝ) |>.mpr hu8
        push_cast at hr
        exact hr
      have h_exp_neg : (1 - (missingTwoUQ k : ℝ) / 8) ^ 8 ≤ Real.exp (-(missingTwoUQ k : ℝ)) :=
        missingTwo_exp_neg_ge_of_le (by norm_num) hu8R
      have h_exp_le : Real.exp (-(missingTwoUQ k : ℝ)) ≤
          Real.exp (missingTwoR ^ 2 * Real.cos (2 * θ) - 9) :=
        Real.exp_le_exp.mpr (by linarith)
      have hmul := mul_le_mul_of_nonneg_right (h_exp_neg.trans h_exp_le) (Real.exp_pos 9).le
      rwa [← Real.exp_add, sub_add_cancel] at hmul
    have hsin_mono : Real.sin (2 * (missingTwoT k.val : ℝ)) ≤ Real.sin (2 * θ) :=
      Real.sin_le_sin_of_le_of_le_pi_div_two
        (by linarith [Real.pi_pos]) (by linarith [hθ1, ht1_le, Real.pi_gt_three])
        (by linarith [hθ.1])
    have hsin_alo : 2 * (missingTwoT k.val : ℝ) - (2 * (missingTwoT k.val : ℝ)) ^ 3 / 6 ≤
        Real.sin (2 * θ) :=
      (Real.sin_ge_sub_cube (by linarith)).trans hsin_mono
    have hsin_ahi : Real.sin (2 * θ) ≤ 2 * (missingTwoT (k.val + 1) : ℝ) :=
      (Real.sin_le (by linarith)).trans (by linarith [hθ1])
    have hcs : Real.cos θ * Real.sin θ = Real.sin (2 * θ) / 2 := by
      rw [Real.sin_two_mul]
      ring
    have hbeta_lo :
        (missingTwoAloQ k : ℝ) ≤ 2 * θ + missingTwoR ^ 2 * Real.cos θ * Real.sin θ := by
      have halQ : (missingTwoAloQ k : ℝ) =
          2 * (missingTwoT k.val : ℝ) +
            (3601 / 800 : ℝ) *
              (2 * (missingTwoT k.val : ℝ) - (2 * (missingTwoT k.val : ℝ)) ^ 3 / 6) := by
        dsimp only [missingTwoAloQ]
        push_cast
        ring
      rw [halQ, mul_assoc, hcs, ← mul_div_assoc, missingTwoR_sq]
      nlinarith [hθ.1]
    have hbeta_hi :
        2 * θ + missingTwoR ^ 2 * Real.cos θ * Real.sin θ ≤ (missingTwoAhiQ k : ℝ) := by
      have hahQ : (missingTwoAhiQ k : ℝ) =
          2 * (missingTwoT (k.val + 1) : ℝ) +
            (3601 / 800 : ℝ) * (2 * (missingTwoT (k.val + 1) : ℝ)) := by
        dsimp only [missingTwoAhiQ]
        push_cast
        ring
      rw [hahQ, mul_assoc, hcs, ← mul_div_assoc, missingTwoR_sq]
      nlinarith [hθ.2]
    have hsin_ge := min_missingTwoSinLower_le_sin hal0 halo hahi hbeta_lo hbeta_hi
    have hsmin_nonneg :
        0 ≤ min (missingTwoSinLower (missingTwoAloQ k) : ℝ)
          (missingTwoSinLower (missingTwoAhiQ k) : ℝ) := by
      have hr := Rat.cast_nonneg (K := ℝ) |>.mpr hsmin0
      rwa [Rat.cast_min] at hr
    dsimp only [c, missingTwoH]
    have hmul1 :
        (3601 / 400 : ℝ) * ((1 - (missingTwoUQ k : ℝ) / 8) ^ 8 * Real.exp 9) ≤
          missingTwoR ^ 2 * Real.exp (missingTwoR ^ 2 * Real.cos (2 * θ)) := by
      rw [missingTwoR_sq]
      exact mul_le_mul_of_nonneg_left (by rwa [missingTwoR_sq] at hexp_ge) (by norm_num)
    have hmul2 :
        (3601 / 400 : ℝ) * ((1 - (missingTwoUQ k : ℝ) / 8) ^ 8 * Real.exp 9) *
            min (missingTwoSinLower (missingTwoAloQ k) : ℝ)
              (missingTwoSinLower (missingTwoAhiQ k) : ℝ) ≤
          missingTwoR ^ 2 * Real.exp (missingTwoR ^ 2 * Real.cos (2 * θ)) *
            Real.sin (2 * θ + missingTwoR ^ 2 * Real.cos θ * Real.sin θ) :=
      mul_le_mul hmul1 hsin_ge hsmin_nonneg (mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)
    linarith [show (3601 / 400 : ℝ) * (1 - (missingTwoUQ k : ℝ) / 8) ^ 8 *
          min (missingTwoSinLower (missingTwoAloQ k) : ℝ)
            (missingTwoSinLower (missingTwoAhiQ k) : ℝ) *
          Real.exp 9 =
        (3601 / 400 : ℝ) * ((1 - (missingTwoUQ k : ℝ) / 8) ^ 8 * Real.exp 9) *
          min (missingTwoSinLower (missingTwoAloQ k) : ℝ)
            (missingTwoSinLower (missingTwoAhiQ k) : ℝ) by ring]
  have hint_mono :
      ∫ _θ in (missingTwoT k.val : ℝ)..(missingTwoT (k.val + 1) : ℝ), c ≤
        ∫ θ in (missingTwoT k.val : ℝ)..(missingTwoT (k.val + 1) : ℝ), missingTwoH θ :=
    intervalIntegral.integral_mono_on ht_le (intervalIntegrable_const (μ := volume))
      (continuous_missingTwoH.intervalIntegrable _ _) hpoint
  have hconst :
      ∫ _θ in (missingTwoT k.val : ℝ)..(missingTwoT (k.val + 1) : ℝ), c =
        (missingTwoQQ k : ℝ) * Real.exp 9 := by
    rw [intervalIntegral.integral_const, ht_diff, smul_eq_mul]
    dsimp only [missingTwoQQ, c]
    push_cast
    ring
  rwa [hconst] at hint_mono

private lemma missingTwo_int2_ge :
    (811 / 1000 : ℝ) * Real.exp 9 ≤ ∫ θ in (1 / 25 : ℝ)..(7 / 25 : ℝ), missingTwoH θ := by
  have hsum_int :
      (∑ k : Fin 8,
          ∫ θ in (missingTwoT k.val : ℝ)..(missingTwoT (k.val + 1) : ℝ), missingTwoH θ) =
        ∫ θ in (1 / 25 : ℝ)..(7 / 25 : ℝ), missingTwoH θ := by
    have hsplit := intervalIntegral.sum_integral_adjacent_intervals
      (f := missingTwoH) (μ := volume) (a := fun i : ℕ ↦ (missingTwoT i : ℝ)) (n := 8)
      (fun k _ ↦ continuous_missingTwoH.intervalIntegrable _ _)
    have h0 : (missingTwoT 0 : ℝ) = 1 / 25 := by
      dsimp only [missingTwoT]
      norm_num
    have h8 : (missingTwoT 8 : ℝ) = 7 / 25 := by
      dsimp only [missingTwoT]
      norm_num
    rw [h0, h8] at hsplit
    rw [← hsplit, ← Fin.sum_univ_eq_sum_range (fun i : ℕ ↦
      ∫ θ in (missingTwoT i : ℝ)..(missingTwoT (i + 1) : ℝ), missingTwoH θ)]
  have hsum_q :
      (811 / 1000 : ℝ) * Real.exp 9 ≤
        ∑ k : Fin 8, (missingTwoQQ k : ℝ) * Real.exp 9 := by
    rw [← Finset.sum_mul]
    refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos 9).le
    have hq : ((811 / 1000 : ℚ) : ℝ) ≤ ((∑ k : Fin 8, missingTwoQQ k : ℚ) : ℝ) :=
      Rat.cast_le.mpr missingTwo_q_sum
    push_cast at hq
    exact hq
  calc
    (811 / 1000 : ℝ) * Real.exp 9
        ≤ ∑ k : Fin 8, (missingTwoQQ k : ℝ) * Real.exp 9 := hsum_q
    _ ≤ ∑ k : Fin 8,
          ∫ θ in (missingTwoT k.val : ℝ)..(missingTwoT (k.val + 1) : ℝ), missingTwoH θ :=
        Finset.sum_le_sum fun k _ ↦ missingTwo_sub_bound k
    _ = ∫ θ in (1 / 25 : ℝ)..(7 / 25 : ℝ), missingTwoH θ := hsum_int

private lemma missingTwo_int3_ge :
    -(281 / 1000 : ℝ) * Real.exp 9 ≤ ∫ θ in (7 / 25 : ℝ)..(1 : ℝ), missingTwoH θ := by
  let G : ℝ → ℝ := fun θ ↦ Real.exp (missingTwoR ^ 2 * Real.cos (2 * θ))
  let dG : ℝ → ℝ := fun θ ↦ -2 * missingTwoR ^ 2 * Real.sin (2 * θ) * G θ
  have hdG : ∀ θ ∈ Set.uIcc (7 / 25 : ℝ) 1, HasDerivAt G (dG θ) θ := by
    intro θ _
    have h1 : HasDerivAt (fun t : ℝ ↦ 2 * t) 2 θ := by
      simpa using (hasDerivAt_id θ).const_mul (2 : ℝ)
    have h2 := ((Real.hasDerivAt_cos (2 * θ)).comp θ h1).const_mul (missingTwoR ^ 2)
    have h3 := h2.exp
    refine h3.congr_deriv ?_
    dsimp only [Function.comp_def, G, dG]
    ring
  have hdG_cont : Continuous dG := by
    dsimp only [dG, G]
    fun_prop
  have hint_deriv : ∫ θ in (7 / 25 : ℝ)..(1 : ℝ), dG θ = G 1 - G (7 / 25) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt hdG (hdG_cont.intervalIntegrable _ _)
  have hpoint : ∀ θ ∈ Set.Icc (7 / 25 : ℝ) 1, dG θ ≤ missingTwoH θ := by
    intro θ hθ
    have hsin14 : (1 / 2 : ℝ) ≤ Real.sin (14 / 25) := by
      have h := Real.sin_ge_sub_cube (by norm_num : (0 : ℝ) ≤ 14 / 25)
      linarith
    have hsin_ge : (1 / 2 : ℝ) ≤ Real.sin (2 * θ) := by
      rcases le_total (2 * θ) (Real.pi / 2) with hle | hge
      · have hmono : Real.sin (14 / 25) ≤ Real.sin (2 * θ) :=
          Real.sin_le_sin_of_le_of_le_pi_div_two
            (by linarith [Real.pi_pos]) hle (by linarith [hθ.1])
        exact hsin14.trans hmono
      · have hmono : Real.sin (14 / 25) ≤ Real.sin (Real.pi - 2 * θ) :=
          Real.sin_le_sin_of_le_of_le_pi_div_two
            (by linarith [Real.pi_pos]) (by linarith) (by linarith [Real.pi_gt_three, hθ.2])
        rw [Real.sin_pi_sub] at hmono
        exact hsin14.trans hmono
    have hsin_neg_ge : (-1 : ℝ) ≤ Real.sin (2 * θ + missingTwoR ^ 2 * Real.cos θ * Real.sin θ) :=
      Real.neg_one_le_sin _
    have hG_pos : 0 ≤ G θ := (Real.exp_pos _).le
    have hR2G : 0 ≤ missingTwoR ^ 2 * G θ := mul_nonneg (sq_nonneg _) hG_pos
    have h1 : -2 * missingTwoR ^ 2 * Real.sin (2 * θ) * G θ ≤ -(missingTwoR ^ 2 * G θ) := by
      nlinarith
    have h2 : -(missingTwoR ^ 2 * G θ) ≤
        missingTwoR ^ 2 * G θ * Real.sin (2 * θ + missingTwoR ^ 2 * Real.cos θ * Real.sin θ) := by
      nlinarith
    dsimp only [dG, missingTwoH, G] at h1 h2 ⊢
    linarith
  have hint_le : G 1 - G (7 / 25) ≤ ∫ θ in (7 / 25 : ℝ)..(1 : ℝ), missingTwoH θ := by
    rw [← hint_deriv]
    exact intervalIntegral.integral_mono_on (by norm_num) (hdG_cont.intervalIntegrable _ _)
      (continuous_missingTwoH.intervalIntegrable _ _) hpoint
  have hcos14 : Real.cos (14 / 25 : ℝ) ≤ 1 - (14 / 25 : ℝ) ^ 2 / 2 + (14 / 25 : ℝ) ^ 4 / 24 :=
    missingTwo_cos_le_quartic (by norm_num)
  have hu3_le : (136 / 100 : ℝ) ≤ 9 - missingTwoR ^ 2 * Real.cos (14 / 25 : ℝ) := by
    rw [missingTwoR_sq]
    nlinarith
  have hexp14 : G (7 / 25) ≤ (281 / 1000 : ℝ) * Real.exp 9 := by
    have h1 :
        Real.exp (missingTwoR ^ 2 * Real.cos (14 / 25 : ℝ) - 9) ≤
          Real.exp (-(136 / 100 : ℝ)) :=
      Real.exp_le_exp.mpr (by linarith)
    have h2 : Real.exp (-(136 / 100 : ℝ)) ≤ ((1 + (136 / 100 : ℝ) / 16) ^ 16)⁻¹ :=
      missingTwo_exp_neg_le_inv (by norm_num) (by norm_num)
    have hpow4 : (69 / 50 : ℝ) ≤ (1 + (136 / 100 : ℝ) / 16) ^ 4 := by norm_num
    have hpow16 : (36 / 10 : ℝ) ≤ (1 + (136 / 100 : ℝ) / 16) ^ 16 := by
      have h16 : (1 + (136 / 100 : ℝ) / 16) ^ 16 = ((1 + (136 / 100 : ℝ) / 16) ^ 4) ^ 4 := by
        rw [← pow_mul]
      have hp4 : (69 / 50 : ℝ) ^ 4 ≤ ((1 + (136 / 100 : ℝ) / 16) ^ 4) ^ 4 :=
        pow_le_pow_left₀ (by norm_num) hpow4 4
      have hc : (36 / 10 : ℝ) ≤ (69 / 50 : ℝ) ^ 4 := by norm_num
      linarith
    have h3 : ((1 + (136 / 100 : ℝ) / 16) ^ 16)⁻¹ ≤ 281 / 1000 := by
      have hinv := inv_anti₀ (by norm_num : (0 : ℝ) < 36 / 10) hpow16
      linarith
    have hmul := mul_le_mul_of_nonneg_right (h1.trans (h2.trans h3)) (Real.exp_pos 9).le
    rw [← Real.exp_add, sub_add_cancel] at hmul
    dsimp only [G]
    rwa [show (2 : ℝ) * (7 / 25) = 14 / 25 by norm_num]
  have h1 : -(281 / 1000 : ℝ) * Real.exp 9 ≤ -G (7 / 25) := by linarith [hexp14]
  have h2 : -G (7 / 25) ≤ G 1 - G (7 / 25) :=
    le_sub_iff_add_le.mpr (by rw [neg_add_cancel]; exact (Real.exp_pos _).le)
  exact h1.trans (h2.trans hint_le)

private lemma missingTwo_int4_ge :
    -(3 / 1000 : ℝ) * Real.exp 9 ≤ ∫ θ in (1 : ℝ)..(Real.pi / 2), missingTwoH θ := by
  have hpi_ge : (1 : ℝ) ≤ Real.pi / 2 := by linarith [Real.pi_gt_three]
  have hcos2 : Real.cos 2 ≤ (-1 / 3 : ℝ) := by
    have h := missingTwo_cos_le_quartic (by norm_num : (0 : ℝ) ≤ 2)
    linarith
  have hpoint :
      ∀ θ ∈ Set.Icc (1 : ℝ) (Real.pi / 2), -(10 : ℝ) * Real.exp (-3) ≤ missingTwoH θ := by
    intro θ hθ
    have hcos_mono : Real.cos (2 * θ) ≤ Real.cos 2 :=
      Real.cos_le_cos_of_nonneg_of_le_pi (by norm_num) (by linarith [hθ.2]) (by linarith [hθ.1])
    have hexp_le : Real.exp (missingTwoR ^ 2 * Real.cos (2 * θ)) ≤ Real.exp (-3) := by
      refine Real.exp_le_exp.mpr ?_
      rw [missingTwoR_sq]
      nlinarith [hcos_mono.trans hcos2]
    have hsin_ge : (-1 : ℝ) ≤ Real.sin (2 * θ + missingTwoR ^ 2 * Real.cos θ * Real.sin θ) :=
      Real.neg_one_le_sin _
    have hR2_le : missingTwoR ^ 2 ≤ 10 := by
      rw [missingTwoR_sq]
      norm_num
    have h1 :
        -(missingTwoR ^ 2 * Real.exp (missingTwoR ^ 2 * Real.cos (2 * θ))) ≤ missingTwoH θ := by
      dsimp only [missingTwoH]
      have hpos : 0 ≤ missingTwoR ^ 2 * Real.exp (missingTwoR ^ 2 * Real.cos (2 * θ)) :=
        mul_nonneg (sq_nonneg _) (Real.exp_pos _).le
      nlinarith
    have h2 : -(10 : ℝ) * Real.exp (-3) ≤
        -(missingTwoR ^ 2 * Real.exp (missingTwoR ^ 2 * Real.cos (2 * θ))) := by
      have hmul : missingTwoR ^ 2 * Real.exp (missingTwoR ^ 2 * Real.cos (2 * θ)) ≤
          10 * Real.exp (-3) :=
        mul_le_mul hR2_le hexp_le (Real.exp_pos _).le (by norm_num)
      linarith
    exact h2.trans h1
  have hint_mono :
      ∫ _θ in (1 : ℝ)..(Real.pi / 2), -(10 : ℝ) * Real.exp (-3) ≤
        ∫ θ in (1 : ℝ)..(Real.pi / 2), missingTwoH θ :=
    intervalIntegral.integral_mono_on hpi_ge (intervalIntegrable_const (μ := volume))
      (continuous_missingTwoH.intervalIntegrable _ _) hpoint
  have hconst :
      ∫ _θ in (1 : ℝ)..(Real.pi / 2), -(10 : ℝ) * Real.exp (-3) =
        (Real.pi / 2 - 1) * (-(10 : ℝ) * Real.exp (-3)) := by
    rw [intervalIntegral.integral_const, smul_eq_mul]
  have hlen : Real.pi / 2 - 1 ≤ 1 := by linarith [Real.pi_lt_four]
  have hbound : -(10 : ℝ) * Real.exp (-3) ≤
      (Real.pi / 2 - 1) * (-(10 : ℝ) * Real.exp (-3)) := by
    have hnonneg : 0 ≤ (10 : ℝ) * Real.exp (-3) := by positivity
    nlinarith
  have hexp12 : (4096 : ℝ) ≤ Real.exp 12 := by
    have h1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have h2 : (2 : ℝ) ^ 12 ≤ Real.exp 1 ^ 12 := pow_le_pow_left₀ (by norm_num) h1 12
    rw [← Real.exp_nat_mul] at h2
    norm_num at h2
    exact h2
  have hexp_neg3 : (10 : ℝ) * Real.exp (-3) ≤ (3 / 1000 : ℝ) * Real.exp 9 := by
    have h_exp12_inv : Real.exp (-12) ≤ (4096 : ℝ)⁻¹ := by
      rw [Real.exp_neg]
      exact inv_anti₀ (by norm_num) hexp12
    have hmul : (10 : ℝ) * Real.exp (-12) ≤ 10 / 4096 := by
      calc
        (10 : ℝ) * Real.exp (-12) ≤ 10 * (4096 : ℝ)⁻¹ := by gcongr
        _ = 10 / 4096 := by ring
    have hrat : (10 / 4096 : ℝ) ≤ 3 / 1000 := by norm_num
    have hmul2 := mul_le_mul_of_nonneg_right (hmul.trans hrat) (Real.exp_pos 9).le
    have heq : (10 : ℝ) * Real.exp (-12) * Real.exp 9 = 10 * Real.exp (-3) := by
      rw [mul_assoc, ← Real.exp_add]
      norm_num
    linarith
  calc
    -(3 / 1000 : ℝ) * Real.exp 9 ≤ -(10 : ℝ) * Real.exp (-3) := by linarith
    _ ≤ (Real.pi / 2 - 1) * (-(10 : ℝ) * Real.exp (-3)) := hbound
    _ = ∫ _θ in (1 : ℝ)..(Real.pi / 2), -(10 : ℝ) * Real.exp (-3) := hconst.symm
    _ ≤ ∫ θ in (1 : ℝ)..(Real.pi / 2), missingTwoH θ := hint_mono

/-- Counterexample at $\sigma = 3$, $T = 1/20$, $y = -1$ (satisfying $\sigma > 0$, $T > 0$, and
$\mathrm{Re}(y) \le 0$) showing that even the modulus $\|I_{BC}(y)\|$ strictly differs from the
modulus of the polar integral omitting the factor $2$ in $i(2 R^2 \cos\theta \sin\theta)$. -/
theorem erratum_pieceBC_polar_missing_two_norm :
    let σ : ℝ := 3
    let T : ℝ := 1 / 20
    let y : ℂ := -1
    let R : ℝ := Real.sqrt (σ ^ 2 + T ^ 2)
    let Θ : ℝ := Real.arccos (σ / R)
    ‖pieceBC σ T y‖ ≠
      ‖∫ θ in Θ..(Real.pi / 2),
        (R : ℂ) ^ (-y) * Complex.exp (-Complex.I * θ * y) *
          Complex.exp
            (((R ^ 2 * Real.cos (2 * θ) : ℝ) : ℂ) +
              Complex.I * ((R ^ 2 * Real.cos θ * Real.sin θ : ℝ) : ℂ)) *
          (Complex.I * (R : ℂ) * Complex.exp (Complex.I * θ))‖ := by
  intro σ T y R Θ
  have hR_eq : R = missingTwoR := rfl
  have hΘ_eq : Θ = missingTwoTheta := rfl
  rw [hR_eq, hΘ_eq]
  change ‖pieceBC 3 (1 / 20) (-1)‖ ≠
    ‖∫ θ in missingTwoTheta..(Real.pi / 2), missingTwoIntegrand θ‖
  have h12 :
      (∫ θ in missingTwoTheta..(1 / 25 : ℝ), missingTwoH θ) +
          (∫ θ in (1 / 25 : ℝ)..(7 / 25 : ℝ), missingTwoH θ) =
        ∫ θ in missingTwoTheta..(7 / 25 : ℝ), missingTwoH θ :=
    intervalIntegral.integral_add_adjacent_intervals
      (continuous_missingTwoH.intervalIntegrable _ _)
      (continuous_missingTwoH.intervalIntegrable _ _)
  have h123 :
      (∫ θ in missingTwoTheta..(7 / 25 : ℝ), missingTwoH θ) +
          (∫ θ in (7 / 25 : ℝ)..(1 : ℝ), missingTwoH θ) =
        ∫ θ in missingTwoTheta..(1 : ℝ), missingTwoH θ :=
    intervalIntegral.integral_add_adjacent_intervals
      (continuous_missingTwoH.intervalIntegrable _ _)
      (continuous_missingTwoH.intervalIntegrable _ _)
  have h1234 :
      (∫ θ in missingTwoTheta..(1 : ℝ), missingTwoH θ) +
          (∫ θ in (1 : ℝ)..(Real.pi / 2), missingTwoH θ) =
        ∫ θ in missingTwoTheta..(Real.pi / 2), missingTwoH θ :=
    intervalIntegral.integral_add_adjacent_intervals
      (continuous_missingTwoH.intervalIntegrable _ _)
      (continuous_missingTwoH.intervalIntegrable _ _)
  have hH_ge :
      (527 / 1000 : ℝ) * Real.exp 9 ≤
        ∫ θ in missingTwoTheta..(Real.pi / 2), missingTwoH θ := by
    have h1 := missingTwo_int1_nonneg
    have h2 := missingTwo_int2_ge
    have h3 := missingTwo_int3_ge
    have h4 := missingTwo_int4_ge
    linarith
  have hre_int :
      (∫ θ in missingTwoTheta..(Real.pi / 2), (missingTwoIntegrand θ).re) =
        (∫ θ in missingTwoTheta..(Real.pi / 2), missingTwoIntegrand θ).re :=
    intervalIntegral.intervalIntegral_re (f := missingTwoIntegrand)
      (continuous_missingTwoIntegrand.intervalIntegrable _ _)
  change (∫ θ in missingTwoTheta..(Real.pi / 2), (missingTwoIntegrand θ).re) =
    (∫ θ in missingTwoTheta..(Real.pi / 2), missingTwoIntegrand θ).re at hre_int
  have hneg_eq :
      ∫ θ in missingTwoTheta..(Real.pi / 2), missingTwoH θ =
        -(∫ θ in missingTwoTheta..(Real.pi / 2), missingTwoIntegrand θ).re := by
    rw [← hre_int, ← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    exact (neg_missingTwoIntegrand_re θ).symm
  have hnorm_ge :
      (527 / 1000 : ℝ) * Real.exp 9 ≤
        ‖∫ θ in missingTwoTheta..(Real.pi / 2), missingTwoIntegrand θ‖ := by
    have hre_le :
        -(∫ θ in missingTwoTheta..(Real.pi / 2), missingTwoIntegrand θ).re ≤
          ‖∫ θ in missingTwoTheta..(Real.pi / 2), missingTwoIntegrand θ‖ :=
      (neg_le_abs _).trans (Complex.abs_re_le_norm _)
    rw [← hneg_eq] at hre_le
    exact hH_ge.trans hre_le
  have hnorm_le := pieceBC_neg_one_norm_le
  have hexp_pos : 0 < Real.exp 9 := Real.exp_pos 9
  intro heq
  rw [heq] at hnorm_le
  linarith

end Papers.arxiv_2506_12112
