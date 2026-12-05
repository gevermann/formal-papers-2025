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

public import Papers.arxiv_2510_21157.ZwegersTheta
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.SqrtDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import TauCeti.Analysis.Complex.Sqrt

/-!
# Analytical Infrastructure for Period Integrals and Modular $S$-Transformations

Auxiliary definitions and analytical lemmas supporting Section 1 of Frank Garvan and Avi
Mukhopadhyay, *Transformation of third order mock theta functions and new $q$-series identities*
(`arXiv:2510.21157`):

- Modular $S$-transformations of the weight-$3/2$ unary theta functions $g_0, g_1, g_2$.
- Holomorphic period integral $\int_0^{i\infty} \frac{g(z)}{\sqrt{-i(z+\tau)}}\,dz$ and Zwegers'
  period integral vector $R(\tau)$.
- Holomorphicity, exponential decay, Cauchy–Riemann defect of Eichler integrals, and the unified
  $S$-transformation identity for Eichler integrals on the upper half-plane.

## Main declarations

* `Papers.arxiv_2510_21157.g0_neg_inv`, `Papers.arxiv_2510_21157.g1_neg_inv`,
  `Papers.arxiv_2510_21157.g2_neg_inv`.
* `Papers.arxiv_2510_21157.periodIntegralZero`, `Papers.arxiv_2510_21157.periodRVec`.
* `Papers.arxiv_2510_21157.eichlerIntegral_S_pair`: unified modular $S$-transformation of
  Eichler integrals via Cauchy–Riemann holomorphicity and the Identity Theorem.

## Source correspondence

Auxiliary analytical infrastructure for Section 1 (Zwegers' period-integral formula and
Lemma 1.2, lines 160–195) of `MockThetaWWatson.tex`
(`arXiv:2510.21157`).

## Formalization Notes

None.
-/

public section

open Complex MeasureTheory Filter Topology
open scoped Real

namespace Papers.arxiv_2510_21157

/-! ### 1. Principal Square-Root Helpers and Modular $S$-Transformations of $g_0, g_1, g_2$ -/

/-- Principal square root of a nonnegative real number. -/
lemma csqrt_ofReal_nonneg {x : ℝ} (hx : 0 ≤ x) :
    Complex.sqrt (x : ℂ) = (Real.sqrt x : ℂ) := by
  have hsq : ((Real.sqrt x : ℂ)) ^ 2 = (x : ℂ) := by
    rw [← ofReal_pow, Real.sq_sqrt hx]
  rcases mul_eq_zero.mp (by linear_combination Complex.sq_sqrt (x : ℂ) - hsq :
      (Complex.sqrt (x : ℂ) - (Real.sqrt x : ℂ)) *
        (Complex.sqrt (x : ℂ) + (Real.sqrt x : ℂ)) = 0) with h | h
  · exact sub_eq_zero.mp h
  · have hre : (Complex.sqrt (x : ℂ)).re + Real.sqrt x = 0 := by
      have := congrArg Complex.re h
      simpa using this
    have h1 := Complex.sqrt_re_nonneg (x : ℂ)
    have h2 := Real.sqrt_nonneg x
    have hsq0 : Real.sqrt x = 0 := by linarith
    have hx0 : x = 0 := by
      have := congrArg (· ^ 2) hsq0
      simpa [Real.sq_sqrt hx] using this
    subst hx0; simp [Complex.sqrt]

/-- Agreement of `Complex.sqrt w` with `w ^ (1 / 2)` for $\mathrm{Re}(w) > 0$. -/
lemma csqrt_eq_cpow_half {w : ℂ} (hw : 0 < w.re) :
    Complex.sqrt w = w ^ ((1 : ℂ) / 2) := by
  have hw0 : w ≠ 0 := fun h ↦ by simp [h] at hw
  have hsq : (w ^ ((1 : ℂ) / 2)) ^ 2 = w := by
    rw [sq, ← Complex.cpow_add _ _ hw0, show (1 : ℂ) / 2 + 1 / 2 = 1 by norm_num,
      Complex.cpow_one]
  rcases mul_eq_zero.mp (by linear_combination Complex.sq_sqrt w - hsq :
      (Complex.sqrt w - w ^ ((1 : ℂ) / 2)) * (Complex.sqrt w + w ^ ((1 : ℂ) / 2)) = 0) with h | h
  · exact sub_eq_zero.mp h
  · exfalso
    have h1 : 0 < (Complex.sqrt w).re :=
      (Complex.sqrt_re_pos_iff w).mpr (Complex.mem_slitPlane_iff.mpr (Or.inl hw))
    have h2 : 0 < (w ^ ((1 : ℂ) / 2)).re := by
      rw [show ((1 : ℂ) / 2) = (((1 / 2 : ℝ) : ℂ)) by push_cast; rfl,
        Complex.cpow_ofReal_re]
      have hne_pi : w.arg ≠ π := by
        rw [Ne, Complex.arg_eq_pi_iff, not_and_or, not_lt]; exact Or.inl hw.le
      have harg_lt : w.arg < π := lt_of_le_of_ne (Complex.arg_le_pi w) hne_pi
      have harg_gt := Complex.neg_pi_lt_arg w
      have hcos : 0 < Real.cos (w.arg * (1 / 2)) :=
        Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
      exact mul_pos (Real.rpow_pos_of_pos (norm_pos_iff.mpr hw0) _) hcos
    have hsum : (Complex.sqrt w).re + (w ^ ((1 : ℂ) / 2)).re = 0 := by
      have := congrArg Complex.re h
      simpa using this
    linarith

/-- Relation $w^{3/2} = w \sqrt{w}$ in the right half-plane $\mathrm{Re}(w) > 0$. -/
lemma cpow_three_halves_eq_mul_csqrt {w : ℂ} (hw : 0 < w.re) :
    w ^ ((3 : ℂ) / 2) = w * Complex.sqrt w := by
  have hw0 : w ≠ 0 := fun h ↦ by simp [h] at hw
  rw [show (3 : ℂ) / 2 = 1 + 1 / 2 by norm_num, Complex.cpow_add _ _ hw0, Complex.cpow_one,
    csqrt_eq_cpow_half hw]

private lemma csqrt_star {w : ℂ} (hw : 0 < w.re) :
    Complex.sqrt (star w) = star (Complex.sqrt w) := by
  have hsq : (star (Complex.sqrt w)) ^ 2 = star w := by
    rw [← star_pow, Complex.sq_sqrt]
  rcases mul_eq_zero.mp (by linear_combination Complex.sq_sqrt (star w) - hsq :
      (Complex.sqrt (star w) - star (Complex.sqrt w)) *
        (Complex.sqrt (star w) + star (Complex.sqrt w)) = 0) with h | h
  · exact sub_eq_zero.mp h
  · exfalso
    have h1 : 0 < (Complex.sqrt (star w)).re :=
      (Complex.sqrt_re_pos_iff (star w)).mpr
        (Complex.mem_slitPlane_iff.mpr (Or.inl (by simpa using hw)))
    have h2 : 0 < (star (Complex.sqrt w)).re := by
      simpa using (Complex.sqrt_re_pos_iff w).mpr (Complex.mem_slitPlane_iff.mpr (Or.inl hw))
    have hsum : (Complex.sqrt (star w)).re + (star (Complex.sqrt w)).re = 0 := by
      have := congrArg Complex.re h
      simpa using this
    linarith

private lemma norm_csqrt (w : ℂ) : ‖Complex.sqrt w‖ = Real.sqrt ‖w‖ := by
  have h1 : ‖Complex.sqrt w‖ ^ 2 = ‖w‖ := by rw [← norm_pow, Complex.sq_sqrt]
  rw [← Real.sqrt_sq (norm_nonneg (Complex.sqrt w)), h1]

private lemma real_sqrt_re_le_norm_csqrt {w : ℂ} :
    Real.sqrt w.re ≤ ‖Complex.sqrt w‖ := by
  rw [norm_csqrt]
  exact Real.sqrt_le_sqrt (Complex.re_le_norm w)

private lemma cpow_three_halves_div_three {z : ℂ} (hz : 0 < z.im) :
    (-I * (z / 3)) ^ ((3 : ℂ) / 2) =
      (1 / (3 * (Real.sqrt 3 : ℂ))) * (-I * z) ^ ((3 : ℂ) / 2) := by
  have hre : 0 < (-I * z).re := by simpa [mul_comm] using hz
  have hne : -I * z ≠ 0 := fun h ↦ by simp [h] at hre
  have h13 : (0 : ℝ) < 1 / 3 := by norm_num
  have h13c : ((1 / 3 : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr h13.ne'
  have hrew : -I * (z / 3) = (((1 / 3 : ℝ) : ℂ)) * (-I * z) := by push_cast; ring
  have hmul : (((1 / 3 : ℝ) : ℂ) * (-I * z)) ^ ((3 : ℂ) / 2) =
      (((1 / 3 : ℝ) : ℂ)) ^ ((3 : ℂ) / 2) * (-I * z) ^ ((3 : ℂ) / 2) := by
    rw [Complex.cpow_def_of_ne_zero (mul_ne_zero h13c hne),
      Complex.cpow_def_of_ne_zero h13c, Complex.cpow_def_of_ne_zero hne,
      ← Complex.exp_add, ← add_mul, Complex.log_ofReal_mul h13 hne, Complex.ofReal_log h13.le]
  have h3pow : (((1 / 3 : ℝ) : ℂ)) ^ ((3 : ℂ) / 2) = 1 / (3 * (Real.sqrt 3 : ℂ)) := by
    rw [show ((3 : ℂ) / 2) = (((3 / 2 : ℝ) : ℂ)) by push_cast; rfl,
      ← Complex.ofReal_cpow h13.le]
    have hreal : (1 / 3 : ℝ) ^ (3 / 2 : ℝ) = 1 / (3 * Real.sqrt 3) := by
      rw [one_div, Real.inv_rpow (by norm_num : (0 : ℝ) ≤ 3),
        show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num,
        Real.rpow_add (by norm_num : (0 : ℝ) < 3), Real.rpow_one, ← Real.sqrt_eq_rpow,
        one_div]
    rw [hreal]; push_cast; rfl
  rw [hrew, hmul, h3pow]

/-- Modular $S$-transformation $g_0(-1/z) = -(-i z)^{3/2} g_1(z)$ for $z \in \mathbb{H}$. -/
theorem g0_neg_inv {z : ℂ} (hz : 0 < z.im) :
    g0 (-1 / z) = -((-I * z) ^ ((3 : ℂ) / 2)) * g1 z := by
  have hz3 : 0 < (z / 3).im := by rw [div_ofNat_im]; positivity
  have h3z : 3 * (-1 / z) = -1 / (z / 3) := by field_simp
  rw [g0_eq_unaryTheta, h3z,
    show (1 / 3 : ℂ) = ((1 / 3 : ℝ) : ℂ) by push_cast; rfl,
    show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl,
    unaryTheta_neg_inv_tau (1 / 3) (1 / 2) hz3]
  have hshift : unaryTheta (1 / 2) (2 / 3) (z / 3) =
      -unaryTheta (1 / 2) (-((1 / 3 : ℝ) : ℂ)) (z / 3) := by
    have h := unaryTheta_add_one_right (1 / 2) (-((1 / 3 : ℝ) : ℂ)) (z / 3)
    rw [show -((1 / 3 : ℝ) : ℂ) + 1 = 2 / 3 by push_cast; ring,
      show 2 * π * I * (1 / 2) = π * I by ring, Complex.exp_pi_mul_I] at h
    simpa using h
  have hval : unaryTheta (1 / 2) (-((1 / 3 : ℝ) : ℂ)) (z / 3) =
      I * 3 * Real.sqrt 3 * g1 z := by
    have h1 := unaryTheta_half_two_thirds_div_three hz
    rw [hshift] at h1
    linear_combination -h1
  push_cast at hval ⊢
  rw [hval, cpow_three_halves_div_three hz]
  have hexp : Complex.exp (-π * I / 3) * Complex.exp (2 * π * I * (1 / 3) * (1 / 2)) = 1 := by
    rw [← Complex.exp_add, show -π * I / 3 + 2 * π * I * (1 / 3) * (1 / 2) = 0 by ring,
      Complex.exp_zero]
  have hsq3 : (3 * (Real.sqrt 3 : ℂ)) ≠ 0 :=
    mul_ne_zero (by norm_num) (ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (by norm_num)))
  calc Complex.exp (-π * I / 3) *
        (I * Complex.exp (2 * π * I * (1 / 3) * (1 / 2)) *
          (1 / (3 * (Real.sqrt 3 : ℂ)) * (-I * z) ^ ((3 : ℂ) / 2)) *
          (I * 3 * (Real.sqrt 3 : ℂ) * g1 z))
      = (Complex.exp (-π * I / 3) * Complex.exp (2 * π * I * (1 / 3) * (1 / 2))) *
          I ^ 2 * ((3 * (Real.sqrt 3 : ℂ)) / (3 * (Real.sqrt 3 : ℂ))) *
          ((-I * z) ^ ((3 : ℂ) / 2) * g1 z) := by ring
    _ = -((-I * z) ^ ((3 : ℂ) / 2)) * g1 z := by
        rw [hexp, I_sq, div_self hsq3]; ring

/-- Modular $S$-transformation $g_1(-1/z) = -(-i z)^{3/2} g_0(z)$ for $z \in \mathbb{H}$. -/
theorem g1_neg_inv {z : ℂ} (hz : 0 < z.im) :
    g1 (-1 / z) = -((-I * z) ^ ((3 : ℂ) / 2)) * g0 z := by
  have hz3 : 0 < (z / 3).im := by rw [div_ofNat_im]; positivity
  have h3z : 3 * (-1 / z) = -1 / (z / 3) := by field_simp
  rw [g1_eq_unaryTheta, h3z,
    show (1 / 6 : ℂ) = ((1 / 6 : ℝ) : ℂ) by push_cast; rfl,
    show (0 : ℂ) = ((0 : ℝ) : ℂ) by norm_num,
    unaryTheta_neg_inv_tau (1 / 6) 0 hz3]
  have hneg : unaryTheta 0 (-((1 / 6 : ℝ) : ℂ)) (z / 3) =
      -unaryTheta 0 (1 / 6) (z / 3) := by
    have h := unaryTheta_neg (0 : ℂ) (1 / 6 : ℂ) (z / 3)
    push_cast; simpa using h
  push_cast at hneg ⊢
  rw [hneg, unaryTheta_zero_one_sixth_div_three hz, cpow_three_halves_div_three hz]
  have hsq3 : (3 * (Real.sqrt 3 : ℂ)) ≠ 0 :=
    mul_ne_zero (by norm_num) (ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (by norm_num)))
  simp only [mul_zero, Complex.exp_zero, mul_one]
  calc -(I * (1 / (3 * (Real.sqrt 3 : ℂ)) * (-I * z) ^ ((3 : ℂ) / 2)) *
        -(I * 3 * (Real.sqrt 3 : ℂ) * g0 z))
      = I ^ 2 * ((3 * (Real.sqrt 3 : ℂ)) / (3 * (Real.sqrt 3 : ℂ))) *
          ((-I * z) ^ ((3 : ℂ) / 2) * g0 z) := by ring
    _ = -((-I * z) ^ ((3 : ℂ) / 2)) * g0 z := by rw [I_sq, div_self hsq3]; ring

/-- Modular $S$-transformation $g_2(-1/z) = (-i z)^{3/2} g_2(z)$ for $z \in \mathbb{H}$. -/
theorem g2_neg_inv {z : ℂ} (hz : 0 < z.im) :
    g2 (-1 / z) = ((-I * z) ^ ((3 : ℂ) / 2)) * g2 z := by
  have hz3 : 0 < (z / 3).im := by rw [div_ofNat_im]; positivity
  have h3z : 3 * (-1 / z) = -1 / (z / 3) := by field_simp
  rw [g2_eq_unaryTheta, h3z,
    show (1 / 3 : ℂ) = ((1 / 3 : ℝ) : ℂ) by push_cast; rfl,
    show (0 : ℂ) = ((0 : ℝ) : ℂ) by norm_num,
    unaryTheta_neg_inv_tau (1 / 3) 0 hz3]
  have hshift : unaryTheta 0 (-((1 / 3 : ℝ) : ℂ)) (z / 3) =
      unaryTheta 0 (2 / 3) (z / 3) := by
    have h := unaryTheta_add_one_right (0 : ℂ) (-((1 / 3 : ℝ) : ℂ)) (z / 3)
    rw [show -((1 / 3 : ℝ) : ℂ) + 1 = 2 / 3 by push_cast; ring] at h
    simpa using h.symm
  push_cast at hshift ⊢
  rw [hshift, unaryTheta_zero_two_thirds_div_three hz, cpow_three_halves_div_three hz]
  have hsq3 : (3 * (Real.sqrt 3 : ℂ)) ≠ 0 :=
    mul_ne_zero (by norm_num) (ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (by norm_num)))
  simp only [mul_zero, Complex.exp_zero, mul_one]
  calc I * (1 / (3 * (Real.sqrt 3 : ℂ)) * (-I * z) ^ ((3 : ℂ) / 2)) *
        (-I * 3 * (Real.sqrt 3 : ℂ) * g2 z)
      = -(I ^ 2) * ((3 * (Real.sqrt 3 : ℂ)) / (3 * (Real.sqrt 3 : ℂ))) *
          ((-I * z) ^ ((3 : ℂ) / 2) * g2 z) := by ring
    _ = ((-I * z) ^ ((3 : ℂ) / 2)) * g2 z := by rw [I_sq, div_self hsq3]; ring

/-! ### 2. Period Integrals $R(\tau)$ -/

/-- Holomorphic period integral $\int_0^{i\infty} \frac{g(z)}{\sqrt{-i(z + \tau)}}\,dz =
i \int_0^\infty \frac{g(i t)}{\sqrt{-i(i t + \tau)}}\,dt$ along the positive imaginary axis. -/
noncomputable def periodIntegralZero (g : ℂ → ℂ) (τ : ℂ) : ℂ :=
  I * ∫ t in Set.Ioi (0 : ℝ), g (I * (t : ℂ)) / Complex.sqrt (-I * (I * (t : ℂ) + τ))

lemma periodIntegralZero_def (g : ℂ → ℂ) (τ : ℂ) :
    periodIntegralZero g τ =
      I * ∫ t in Set.Ioi (0 : ℝ), g (I * (t : ℂ)) / Complex.sqrt (-I * (I * (t : ℂ) + τ)) := by
  rfl

/-- Zwegers' period integral vector
$R(\tau) = -2 i \sqrt{3} \int_0^{i\infty} \frac{(g_0(z), g_1(z), g_2(z))^T}{\sqrt{-i(z+\tau)}}
\,dz$. -/
noncomputable def periodRVec (τ : ℂ) : Fin 3 → ℂ :=
  (-2 * I * (Real.sqrt 3 : ℂ)) •
    ![periodIntegralZero g0 τ, periodIntegralZero g1 τ, periodIntegralZero g2 τ]

lemma periodRVec_def (τ : ℂ) :
    periodRVec τ =
      (-2 * I * (Real.sqrt 3 : ℂ)) •
        ![periodIntegralZero g0 τ, periodIntegralZero g1 τ, periodIntegralZero g2 τ] := by rfl

@[simp] lemma periodRVec_zero (τ : ℂ) :
    periodRVec τ 0 = (-2 * I * (Real.sqrt 3 : ℂ)) * periodIntegralZero g0 τ := by rfl

@[simp] lemma periodRVec_one (τ : ℂ) :
    periodRVec τ 1 = (-2 * I * (Real.sqrt 3 : ℂ)) * periodIntegralZero g1 τ := by rfl

@[simp] lemma periodRVec_two (τ : ℂ) :
    periodRVec τ 2 = (-2 * I * (Real.sqrt 3 : ℂ)) * periodIntegralZero g2 τ := by rfl

/-! ### 3. Holomorphicity and Exponential Decay of $g_0, g_1, g_2$ -/

private lemma summable_abs_cube_mul_exp_neg_sq {c : ℝ} (hc : 0 < c) (α : ℝ) :
    Summable fun m : ℤ ↦ |(m : ℝ) + α| ^ 3 * Real.exp (-c * ((m : ℝ) + α) ^ 2) := by
  have hc3 : 0 < c / 3 := by positivity
  refine ((summable_exp_neg_mul_int_add_sq (half_pos hc) α).mul_left
    ((1 / Real.sqrt (c / 3)) ^ 3)).of_nonneg_of_le (fun _ ↦ by positivity) fun m ↦ ?_
  have h1 := abs_add_le_inv_sqrt_mul_exp hc3 ((m : ℝ) + α)
  have h3 : |(m : ℝ) + α| ^ 3 ≤
      ((1 / Real.sqrt (c / 3)) * Real.exp (((c / 3) / 2) * ((m : ℝ) + α) ^ 2)) ^ 3 :=
    pow_le_pow_left₀ (abs_nonneg _) h1 3
  calc |(m : ℝ) + α| ^ 3 * Real.exp (-c * ((m : ℝ) + α) ^ 2)
      ≤ ((1 / Real.sqrt (c / 3)) * Real.exp (((c / 3) / 2) * ((m : ℝ) + α) ^ 2)) ^ 3 *
          Real.exp (-c * ((m : ℝ) + α) ^ 2) := by gcongr
    _ = (1 / Real.sqrt (c / 3)) ^ 3 *
          (Real.exp (3 * (((c / 3) / 2) * ((m : ℝ) + α) ^ 2)) *
            Real.exp (-c * ((m : ℝ) + α) ^ 2)) := by
        rw [mul_pow, ← Real.exp_nat_mul]; push_cast; ring
    _ = (1 / Real.sqrt (c / 3)) ^ 3 * Real.exp (-(c / 2) * ((m : ℝ) + α) ^ 2) := by
        rw [← Real.exp_add]; congr 2; ring

private lemma hasDerivAt_unaryTheta (a b : ℝ) {z : ℂ} (hz : 0 < z.im) :
    HasDerivAt (unaryTheta a b)
      (∑' n : ℤ, π * I * ((n : ℂ) + a) ^ 3 *
        Complex.exp (π * I * ((n : ℂ) + a) ^ 2 * z + 2 * π * I * ((n : ℂ) + a) * b)) z := by
  let r : ℝ := z.im / 2
  have hr : 0 < r := half_pos hz
  let f : ℤ → ℂ → ℂ := fun n w ↦
    ((n : ℂ) + a) * Complex.exp (π * I * ((n : ℂ) + a) ^ 2 * w + 2 * π * I * ((n : ℂ) + a) * b)
  let f' : ℤ → ℂ → ℂ := fun n w ↦
    π * I * ((n : ℂ) + a) ^ 3 *
      Complex.exp (π * I * ((n : ℂ) + a) ^ 2 * w + 2 * π * I * ((n : ℂ) + a) * b)
  have hf_deriv : ∀ n : ℤ, ∀ w ∈ Metric.ball z r, HasDerivAt (f n) (f' n w) w := by
    intro n w _
    dsimp only [f, f']
    have hlin : HasDerivAt
        (fun u : ℂ ↦ π * I * ((n : ℂ) + a) ^ 2 * u + 2 * π * I * ((n : ℂ) + a) * b)
        (π * I * ((n : ℂ) + a) ^ 2) w := by
      simpa using ((hasDerivAt_id w).const_mul (π * I * ((n : ℂ) + a) ^ 2)).add_const
        (2 * π * I * ((n : ℂ) + a) * b)
    refine (hlin.cexp.const_mul ((n : ℂ) + a)).congr_deriv ?_
    ring
  have hf'_bd : ∀ n : ℤ, ∀ w ∈ Metric.ball z r,
      ‖f' n w‖ ≤ π * |(n : ℝ) + a| ^ 3 * Real.exp (-π * r * ((n : ℝ) + a) ^ 2) := by
    intro n w hw
    have hw_im : r ≤ w.im := by
      have hdist : |w.im - z.im| < r := by
        calc |w.im - z.im| = |(w - z).im| := by simp
          _ ≤ ‖w - z‖ := Complex.abs_im_le_norm _
          _ < r := by simpa [dist_eq_norm] using Metric.mem_ball.mp hw
      dsimp only [r] at hdist ⊢
      linarith [(abs_lt.mp hdist).1]
    dsimp only [f']
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le,
      Complex.norm_I, mul_one, norm_pow, ← ofReal_intCast, ← ofReal_add, Complex.norm_real,
      Real.norm_eq_abs, Complex.norm_exp]
    have hre : (π * I * (((n : ℝ) + a : ℝ) : ℂ) ^ 2 * w +
        2 * π * I * (((n : ℝ) + a : ℝ) : ℂ) * b).re =
        -π * w.im * ((n : ℝ) + a) ^ 2 := by
      simp only [add_re, mul_re, mul_im, ofReal_re, ofReal_im, I_re, I_im, re_ofNat, im_ofNat,
        sq]
      ring
    rw [hre]
    have hexp : Real.exp (-π * w.im * ((n : ℝ) + a) ^ 2) ≤
        Real.exp (-π * r * ((n : ℝ) + a) ^ 2) :=
      Real.exp_le_exp.mpr (by
        have h1 : 0 ≤ π * ((n : ℝ) + a) ^ 2 := mul_nonneg Real.pi_pos.le (sq_nonneg _)
        nlinarith)
    gcongr
  have hu_sum : Summable fun n : ℤ ↦
      π * |(n : ℝ) + a| ^ 3 * Real.exp (-π * r * ((n : ℝ) + a) ^ 2) := by
    simpa [mul_assoc] using
      (summable_abs_cube_mul_exp_neg_sq (mul_pos Real.pi_pos hr) a).mul_left π
  have htsum := hasDerivAt_tsum_of_isPreconnected hu_sum Metric.isOpen_ball
    (convex_ball z r).isPreconnected hf_deriv hf'_bd (Metric.mem_ball_self hr)
    (summable_unaryTheta_term a b hz) (Metric.mem_ball_self hr)
  have hfn : (fun w : ℂ ↦ ∑' n : ℤ, f n w) = unaryTheta a b :=
    funext fun w ↦ (unaryTheta_def a b w).symm
  rwa [hfn] at htsum

private lemma differentiableOn_unaryTheta (a b : ℝ) :
    DifferentiableOn ℂ (unaryTheta a b) {z : ℂ | 0 < z.im} :=
  fun _ hz ↦ (hasDerivAt_unaryTheta a b hz).differentiableAt.differentiableWithinAt

private lemma norm_unaryTheta_and_deriv_decay (a b : ℝ) {c : ℝ} (hc : 0 < c)
    (ha : ∀ n : ℤ, c ≤ |(n : ℝ) + a|) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ z : ℂ, δ ≤ z.im →
      ‖unaryTheta a b z‖ ≤ C * Real.exp (-(π / 2) * c ^ 2 * z.im) ∧
      ‖deriv (unaryTheta a b) z‖ ≤ C * Real.exp (-(π / 2) * c ^ 2 * z.im) := by
  let κ : ℝ := (π / 2) * δ
  have hκ : 0 < κ := by positivity
  have hS₁ : Summable fun n : ℤ ↦ |(n : ℝ) + a| * Real.exp (-κ * ((n : ℝ) + a) ^ 2) :=
    summable_abs_mul_exp_neg_mul_int_add_sq hκ a
  have hS₂ : Summable fun n : ℤ ↦
      π * |(n : ℝ) + a| ^ 3 * Real.exp (-κ * ((n : ℝ) + a) ^ 2) := by
    simpa [mul_assoc] using (summable_abs_cube_mul_exp_neg_sq hκ a).mul_left π
  generalize hS₁_def :
      (∑' n : ℤ, |(n : ℝ) + a| * Real.exp (-κ * ((n : ℝ) + a) ^ 2)) = S₁
  generalize hS₂_def :
      (∑' n : ℤ, π * |(n : ℝ) + a| ^ 3 * Real.exp (-κ * ((n : ℝ) + a) ^ 2)) = S₂
  have hS₁_nn : 0 ≤ S₁ := by rw [← hS₁_def]; exact tsum_nonneg fun _ ↦ by positivity
  have hC_pos : 0 < max S₁ S₂ + 1 := by linarith [le_max_left S₁ S₂]
  refine ⟨max S₁ S₂ + 1, hC_pos, fun z hz ↦ ?_⟩
  have hz0 : 0 < z.im := hδ.trans_le hz
  have hexp_split : ∀ n : ℤ,
      Real.exp (-π * z.im * ((n : ℝ) + a) ^ 2) ≤
        Real.exp (-κ * ((n : ℝ) + a) ^ 2) * Real.exp (-(π / 2) * c ^ 2 * z.im) := by
    intro n
    rw [← Real.exp_add, Real.exp_le_exp]
    have hna : c ^ 2 ≤ ((n : ℝ) + a) ^ 2 := by
      have := pow_le_pow_left₀ hc.le (ha n) 2
      rwa [sq_abs] at this
    dsimp only [κ]
    have h1 : (π / 2) * δ * ((n : ℝ) + a) ^ 2 ≤ (π / 2) * z.im * ((n : ℝ) + a) ^ 2 := by gcongr
    have h2 : (π / 2) * c ^ 2 * z.im ≤ (π / 2) * ((n : ℝ) + a) ^ 2 * z.im := by gcongr
    linarith
  constructor
  · rw [unaryTheta_def]
    have hbd : ‖∑' n : ℤ, ((n : ℂ) + a) *
        Complex.exp (π * I * ((n : ℂ) + a) ^ 2 * z + 2 * π * I * ((n : ℂ) + a) * b)‖ ≤
        ∑' n : ℤ, (|(n : ℝ) + a| * Real.exp (-κ * ((n : ℝ) + a) ^ 2)) *
          Real.exp (-(π / 2) * c ^ 2 * z.im) := by
      refine (norm_tsum_le_tsum_norm (summable_unaryTheta_term a b hz0).norm).trans ?_
      refine Summable.tsum_le_tsum (fun n ↦ ?_) (summable_unaryTheta_term a b hz0).norm
        (hS₁.mul_right _)
      rw [norm_mul, Complex.norm_exp, ← ofReal_intCast, ← ofReal_add, Complex.norm_real,
        Real.norm_eq_abs]
      have hre : (π * I * (((n : ℝ) + a : ℝ) : ℂ) ^ 2 * z +
          2 * π * I * (((n : ℝ) + a : ℝ) : ℂ) * b).re = -π * z.im * ((n : ℝ) + a) ^ 2 := by
        simp only [add_re, mul_re, mul_im, ofReal_re, ofReal_im, I_re, I_im, re_ofNat, im_ofNat,
          sq]; ring
      rw [hre]
      exact (mul_le_mul_of_nonneg_left (hexp_split n) (abs_nonneg _)).trans_eq
        (mul_assoc _ _ _).symm
    rw [tsum_mul_right, hS₁_def] at hbd
    refine hbd.trans ?_
    have : S₁ ≤ max S₁ S₂ + 1 := by linarith [le_max_left S₁ S₂]
    gcongr
  · rw [(hasDerivAt_unaryTheta a b hz0).deriv]
    have hsum_d : Summable fun n : ℤ ↦
        π * I * ((n : ℂ) + a) ^ 3 *
          Complex.exp (π * I * ((n : ℂ) + a) ^ 2 * z + 2 * π * I * ((n : ℂ) + a) * b) := by
      refine ((summable_abs_cube_mul_exp_neg_sq (mul_pos Real.pi_pos hz0) a).mul_left π
        ).of_norm_bounded fun n ↦ ?_
      rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le,
        Complex.norm_I, mul_one, norm_pow, ← ofReal_intCast, ← ofReal_add, Complex.norm_real,
        Real.norm_eq_abs, Complex.norm_exp]
      have hre : (π * I * (((n : ℝ) + a : ℝ) : ℂ) ^ 2 * z +
          2 * π * I * (((n : ℝ) + a : ℝ) : ℂ) * b).re = -π * z.im * ((n : ℝ) + a) ^ 2 := by
        simp only [add_re, mul_re, mul_im, ofReal_re, ofReal_im, I_re, I_im, re_ofNat, im_ofNat,
          sq]; ring
      rw [hre]; ring_nf; exact le_rfl
    have hbd : ‖∑' n : ℤ, π * I * ((n : ℂ) + a) ^ 3 *
        Complex.exp (π * I * ((n : ℂ) + a) ^ 2 * z + 2 * π * I * ((n : ℂ) + a) * b)‖ ≤
        ∑' n : ℤ, (π * |(n : ℝ) + a| ^ 3 * Real.exp (-κ * ((n : ℝ) + a) ^ 2)) *
          Real.exp (-(π / 2) * c ^ 2 * z.im) := by
      refine (norm_tsum_le_tsum_norm hsum_d.norm).trans ?_
      refine Summable.tsum_le_tsum (fun n ↦ ?_) hsum_d.norm (hS₂.mul_right _)
      rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le,
        Complex.norm_I, mul_one, norm_pow, ← ofReal_intCast, ← ofReal_add, Complex.norm_real,
        Real.norm_eq_abs, Complex.norm_exp]
      have hre : (π * I * (((n : ℝ) + a : ℝ) : ℂ) ^ 2 * z +
          2 * π * I * (((n : ℝ) + a : ℝ) : ℂ) * b).re = -π * z.im * ((n : ℝ) + a) ^ 2 := by
        simp only [add_re, mul_re, mul_im, ofReal_re, ofReal_im, I_re, I_im, re_ofNat, im_ofNat,
          sq]; ring
      rw [hre, mul_assoc (π * |(n : ℝ) + a| ^ 3)]
      exact mul_le_mul_of_nonneg_left (hexp_split n) (by positivity)
    rw [tsum_mul_right, hS₂_def] at hbd
    refine hbd.trans ?_
    have : S₂ ≤ max S₁ S₂ + 1 := by linarith [le_max_right S₁ S₂]
    gcongr

private lemma dist_int_add_third (n : ℤ) : (1 / 3 : ℝ) ≤ |(n : ℝ) + 1 / 3| := by
  rcases le_or_gt 0 n with hn | hn
  · have hn0 : (0 : ℝ) ≤ n := by exact_mod_cast hn
    rw [abs_of_nonneg (by linarith)]; linarith
  · have hn1 : (n : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hn
    rw [abs_of_nonpos (by linarith)]; linarith

private lemma dist_int_add_sixth (n : ℤ) : (1 / 6 : ℝ) ≤ |(n : ℝ) + 1 / 6| := by
  rcases le_or_gt 0 n with hn | hn
  · have hn0 : (0 : ℝ) ≤ n := by exact_mod_cast hn
    rw [abs_of_nonneg (by linarith)]; linarith
  · have hn1 : (n : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hn
    rw [abs_of_nonpos (by linarith)]; linarith

/-- Holomorphicity of $g_0$ on the upper half-plane. -/
lemma differentiableOn_g0 : DifferentiableOn ℂ g0 {z : ℂ | 0 < z.im} := by
  have heq : g0 = fun z ↦
      Complex.exp (-π * I / 3) * unaryTheta ((1 / 3 : ℝ) : ℂ) ((1 / 2 : ℝ) : ℂ) (3 * z) :=
    funext fun z ↦ by push_cast; exact g0_eq_unaryTheta z
  rw [heq]
  refine (differentiableOn_const _).mul ?_
  have hd : DifferentiableOn ℂ (fun z : ℂ ↦ 3 * z) {z : ℂ | 0 < z.im} :=
    differentiableOn_id.const_mul 3
  exact (differentiableOn_unaryTheta (1 / 3) (1 / 2)).comp hd fun z hz ↦ by
    have hz_im : 0 < z.im := hz
    change 0 < (3 * z).im
    simp only [mul_im, re_ofNat, im_ofNat, zero_mul, add_zero]
    linarith

/-- Holomorphicity of $g_1$ on the upper half-plane. -/
lemma differentiableOn_g1 : DifferentiableOn ℂ g1 {z : ℂ | 0 < z.im} := by
  have heq : g1 = fun z ↦ -unaryTheta ((1 / 6 : ℝ) : ℂ) ((0 : ℝ) : ℂ) (3 * z) :=
    funext fun z ↦ by push_cast; exact g1_eq_unaryTheta z
  rw [heq]
  have hd : DifferentiableOn ℂ (fun z : ℂ ↦ 3 * z) {z : ℂ | 0 < z.im} :=
    differentiableOn_id.const_mul 3
  exact ((differentiableOn_unaryTheta (1 / 6) 0).comp hd fun z hz ↦ by
    have hz_im : 0 < z.im := hz
    change 0 < (3 * z).im
    simp only [mul_im, re_ofNat, im_ofNat, zero_mul, add_zero]
    linarith).neg

/-- Holomorphicity of $g_2$ on the upper half-plane. -/
lemma differentiableOn_g2 : DifferentiableOn ℂ g2 {z : ℂ | 0 < z.im} := by
  have heq : g2 = fun z ↦ unaryTheta ((1 / 3 : ℝ) : ℂ) ((0 : ℝ) : ℂ) (3 * z) :=
    funext fun z ↦ by push_cast; exact g2_eq_unaryTheta z
  rw [heq]
  have hd : DifferentiableOn ℂ (fun z : ℂ ↦ 3 * z) {z : ℂ | 0 < z.im} :=
    differentiableOn_id.const_mul 3
  exact (differentiableOn_unaryTheta (1 / 3) 0).comp hd fun z hz ↦ by
    have hz_im : 0 < z.im := hz
    change 0 < (3 * z).im
    simp only [mul_im, re_ofNat, im_ofNat, zero_mul, add_zero]
    linarith

private lemma g_decay_of_unaryTheta {g : ℂ → ℂ} {γ : ℂ} (a b : ℝ) {c : ℝ}
    (hg : ∀ z, g z = γ * unaryTheta (a : ℂ) (b : ℂ) (3 * z))
    (hc : 0 < c) (ha : ∀ n : ℤ, c ≤ |(n : ℝ) + a|) :
    ∀ {δ : ℝ}, 0 < δ → ∃ C : ℝ, 0 < C ∧ ∀ z : ℂ, δ ≤ z.im →
      ‖g z‖ ≤ C * Real.exp (-(3 * π / 2) * c ^ 2 * z.im) ∧
      ‖deriv g z‖ ≤ C * Real.exp (-(3 * π / 2) * c ^ 2 * z.im) := by
  intro δ hδ
  obtain ⟨C₀, hC₀, hbd⟩ := norm_unaryTheta_and_deriv_decay a b hc ha (by positivity : 0 < 3 * δ)
  refine ⟨(‖γ‖ + 1) * 3 * C₀, by positivity, fun z hz ↦ ?_⟩
  have h3z : 3 * δ ≤ (3 * z).im := by simp; linarith
  have h3z0 : 0 < (3 * z).im := by linarith
  have hpair := hbd (3 * z) h3z
  have hexp_eq : Real.exp (-(π / 2) * c ^ 2 * (3 * z).im) =
      Real.exp (-(3 * π / 2) * c ^ 2 * z.im) := by
    congr 1; simp; ring
  rw [hexp_eq] at hpair
  constructor
  · rw [hg z, norm_mul]
    calc ‖γ‖ * ‖unaryTheta a b (3 * z)‖
        ≤ ‖γ‖ * (C₀ * Real.exp (-(3 * π / 2) * c ^ 2 * z.im)) := by gcongr; exact hpair.1
      _ ≤ (‖γ‖ + 1) * 3 * C₀ * Real.exp (-(3 * π / 2) * c ^ 2 * z.im) := by
          have : ‖γ‖ * C₀ ≤ (‖γ‖ + 1) * 3 * C₀ := by nlinarith [norm_nonneg γ]
          nlinarith [Real.exp_pos (-(3 * π / 2) * c ^ 2 * z.im)]
  · have hderiv : deriv g z = γ * (deriv (unaryTheta a b) (3 * z) * 3) := by
      have hg_fn : g = fun w ↦ γ * unaryTheta a b (3 * w) := funext hg
      rw [hg_fn]
      have hd1 : HasDerivAt (fun w : ℂ ↦ 3 * w) 3 z := by
        simpa using (hasDerivAt_id z).const_mul (3 : ℂ)
      have hd2 : HasDerivAt (unaryTheta a b) (deriv (unaryTheta a b) (3 * z)) (3 * z) :=
        ((differentiableOn_unaryTheta a b).differentiableAt
          ((isOpen_lt continuous_const Complex.continuous_im).mem_nhds h3z0)).hasDerivAt
      exact ((hd2.comp z hd1).const_mul γ).deriv
    rw [hderiv, norm_mul, norm_mul, Complex.norm_ofNat]
    calc ‖γ‖ * (‖deriv (unaryTheta a b) (3 * z)‖ * 3)
        ≤ ‖γ‖ * (C₀ * Real.exp (-(3 * π / 2) * c ^ 2 * z.im) * 3) := by gcongr; exact hpair.2
      _ ≤ (‖γ‖ + 1) * 3 * C₀ * Real.exp (-(3 * π / 2) * c ^ 2 * z.im) := by
          have : ‖γ‖ * C₀ * 3 ≤ (‖γ‖ + 1) * 3 * C₀ := by nlinarith [norm_nonneg γ]
          nlinarith [Real.exp_pos (-(3 * π / 2) * c ^ 2 * z.im)]

/-- Exponential decay of $g_0$ and $g_0'$ on half-planes $\mathrm{Im}(z) \ge \delta > 0$. -/
lemma g0_decay {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ z : ℂ, δ ≤ z.im →
      ‖g0 z‖ ≤ C * Real.exp (-(π / 24) * z.im) ∧
      ‖deriv g0 z‖ ≤ C * Real.exp (-(π / 24) * z.im) := by
  obtain ⟨C, hC, hbd⟩ := g_decay_of_unaryTheta (γ := Complex.exp (-π * I / 3)) (1 / 3) (1 / 2)
    (fun z ↦ by push_cast; exact g0_eq_unaryTheta z) (by norm_num : (0 : ℝ) < 1 / 3)
    dist_int_add_third hδ
  refine ⟨C, hC, fun z hz ↦ ?_⟩
  have hle : Real.exp (-(3 * π / 2) * (1 / 3 : ℝ) ^ 2 * z.im) ≤ Real.exp (-(π / 24) * z.im) := by
    rw [Real.exp_le_exp]; nlinarith [Real.pi_pos]
  exact ⟨(hbd z hz).1.trans (by gcongr), (hbd z hz).2.trans (by gcongr)⟩

/-- Exponential decay of $g_1$ and $g_1'$ on half-planes $\mathrm{Im}(z) \ge \delta > 0$. -/
lemma g1_decay {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ z : ℂ, δ ≤ z.im →
      ‖g1 z‖ ≤ C * Real.exp (-(π / 24) * z.im) ∧
      ‖deriv g1 z‖ ≤ C * Real.exp (-(π / 24) * z.im) := by
  obtain ⟨C, hC, hbd⟩ := g_decay_of_unaryTheta (γ := -1) (1 / 6) 0
    (fun z ↦ by push_cast; simpa using g1_eq_unaryTheta z) (by norm_num : (0 : ℝ) < 1 / 6)
    dist_int_add_sixth hδ
  refine ⟨C, hC, fun z hz ↦ ?_⟩
  have hle : Real.exp (-(3 * π / 2) * (1 / 6 : ℝ) ^ 2 * z.im) ≤ Real.exp (-(π / 24) * z.im) := by
    rw [Real.exp_le_exp]; nlinarith [Real.pi_pos]
  exact ⟨(hbd z hz).1.trans (by gcongr), (hbd z hz).2.trans (by gcongr)⟩

/-- Exponential decay of $g_2$ and $g_2'$ on half-planes $\mathrm{Im}(z) \ge \delta > 0$. -/
lemma g2_decay {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ z : ℂ, δ ≤ z.im →
      ‖g2 z‖ ≤ C * Real.exp (-(π / 24) * z.im) ∧
      ‖deriv g2 z‖ ≤ C * Real.exp (-(π / 24) * z.im) := by
  obtain ⟨C, hC, hbd⟩ := g_decay_of_unaryTheta (γ := 1) (1 / 3) 0
    (fun z ↦ by push_cast; simpa using g2_eq_unaryTheta z) (by norm_num : (0 : ℝ) < 1 / 3)
    dist_int_add_third hδ
  refine ⟨C, hC, fun z hz ↦ ?_⟩
  have hle : Real.exp (-(3 * π / 2) * (1 / 3 : ℝ) ^ 2 * z.im) ≤ Real.exp (-(π / 24) * z.im) := by
    rw [Real.exp_le_exp]; nlinarith [Real.pi_pos]
  exact ⟨(hbd z hz).1.trans (by gcongr), (hbd z hz).2.trans (by gcongr)⟩

/-! ### 4. Cauchy–Riemann Defect of Eichler Integrals and Unified $S$-Transformation -/

private noncomputable def mulCLM (c : ℂ) : ℂ →L[ℝ] ℂ :=
  ContinuousLinearMap.restrictScalars ℝ (ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) c)

private lemma mulCLM_apply (c w : ℂ) : mulCLM c w = w * c := rfl

private lemma hasDerivAt_of_hasFDerivAt_real {f : ℂ → ℂ} {L : ℂ →L[ℝ] ℂ} {z : ℂ}
    (hf : HasFDerivAt f L z) (hCR : L I = I * L 1) : HasDerivAt f (L 1) z := by
  rw [hasDerivAt_iff_hasFDerivAt]
  have hL : L = mulCLM (L 1) := by
    ext w
    have hw : w = w.re • (1 : ℂ) + w.im • I := by simp [Complex.real_smul, Complex.re_add_im]
    calc L w = L (w.re • (1 : ℂ) + w.im • I) := congrArg L hw
      _ = w.re • L 1 + w.im • L I := by rw [map_add, map_smul, map_smul]
      _ = (↑w.re + ↑w.im * I) * L 1 := by rw [hCR]; simp only [Complex.real_smul]; ring
      _ = w * L 1 := by rw [Complex.re_add_im]
      _ = mulCLM (L 1) w := rfl
  have hF_real : HasFDerivAt f (mulCLM (L 1)) z := hL ▸ hf
  rw [HasFDerivAt, hasFDerivAtFilter_iff_isLittleO] at hF_real ⊢
  exact hF_real

private lemma hasFDerivAt_real_of_hasDerivAt {f : ℂ → ℂ} {f' z : ℂ} (hf : HasDerivAt f f' z) :
    HasFDerivAt f (mulCLM f') z := by
  rw [hasDerivAt_iff_hasFDerivAt, HasFDerivAt, hasFDerivAtFilter_iff_isLittleO] at hf
  rw [HasFDerivAt, hasFDerivAtFilter_iff_isLittleO]
  exact hf

private lemma crDefect_comp_mul {L : ℂ →L[ℝ] ℂ} (α : ℂ) :
    (L.comp (mulCLM α)) I - I * (L.comp (mulCLM α)) 1 = star α * (L I - I * L 1) := by
  have hLα : L α = α.re • L 1 + α.im • L I := by
    conv_lhs => rw [show α = α.re • (1 : ℂ) + α.im • I by simp [Complex.real_smul, re_add_im]]
    rw [map_add, map_smul, map_smul]
  have hLIα : L (I * α) = (-α.im) • L 1 + α.re • L I := by
    have hIα : I * α = (-α.im) • (1 : ℂ) + α.re • I := by
      calc I * α = I * (α.re + α.im * I) := by rw [Complex.re_add_im]
        _ = -(α.im : ℂ) + (α.re : ℂ) * I := by ring_nf; rw [I_sq]; ring
        _ = (-α.im) • (1 : ℂ) + α.re • I := by simp [Complex.real_smul]
    rw [hIα, map_add, map_smul, map_smul]
  have hconj : star α = (α.re : ℂ) - (α.im : ℂ) * I := by apply Complex.ext <;> simp
  change L (I * α) - I * L (1 * α) = star α * (L I - I * L 1)
  rw [one_mul, hLIα, hLα, hconj]
  simp only [Complex.real_smul, ofReal_neg]
  linear_combination (-(α.im : ℂ) * L 1) * I_sq

private lemma re_neg_I_mul_I_mul_add (t : ℝ) (τ : ℂ) :
    (-I * (I * (t : ℂ) + τ)).re = t + τ.im := by
  simp [mul_add]

private lemma integrableOn_eichler_tail {g : ℂ → ℂ} {α : ℝ} (hα : 0 < α)
    (hg_diff : DifferentiableOn ℂ g {z : ℂ | 0 < z.im})
    (hg_dec : ∀ {δ : ℝ}, 0 < δ → ∃ C : ℝ, 0 < C ∧ ∀ z : ℂ, δ ≤ z.im →
      ‖g z‖ ≤ C * Real.exp (-α * z.im) ∧ ‖deriv g z‖ ≤ C * Real.exp (-α * z.im))
    {τ : ℂ} {a : ℝ} (ha0 : 0 < a) (ha : τ.im < a) :
    IntegrableOn (fun v : ℝ ↦ g (-τ + I * (v : ℂ)) / (Real.sqrt v : ℂ)) (Set.Ioi a) := by
  have hδ : 0 < a - τ.im := sub_pos.mpr ha
  obtain ⟨C, hC, hbd⟩ := hg_dec hδ
  have hmeas : AEStronglyMeasurable
      (fun v : ℝ ↦ g (-τ + I * (v : ℂ)) / (Real.sqrt v : ℂ)) (volume.restrict (Set.Ioi a)) := by
    refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
    refine ContinuousOn.div ?_ (Complex.continuous_ofReal.comp Real.continuous_sqrt).continuousOn ?_
    · exact hg_diff.continuousOn.comp
        (continuous_const.add (continuous_const.mul Complex.continuous_ofReal)).continuousOn
        fun v hv ↦ by
          change 0 < (-τ + I * (v : ℂ)).im
          simp only [add_im, neg_im, mul_im, I_re, I_im, ofReal_re, ofReal_im, mul_zero, one_mul,
            zero_add]
          linarith [Set.mem_Ioi.mp hv]
    · intro v hv
      exact ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (ha0.trans (Set.mem_Ioi.mp hv))).ne'
  refine ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hα) a).const_mul
    (C * Real.exp (α * τ.im) / Real.sqrt a)).mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
  have hv' : a < v := hv
  have him : a - τ.im ≤ (-τ + I * (v : ℂ)).im := by
    simp only [add_im, neg_im, mul_im, I_re, I_im, ofReal_re, ofReal_im, mul_zero, one_mul,
      zero_add]
    linarith
  have hgb := (hbd (-τ + I * (v : ℂ)) him).1
  simp only [add_im, neg_im, mul_im, I_re, I_im, ofReal_re, ofReal_im, mul_zero, one_mul,
    zero_add] at hgb
  rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg v)]
  have hsq : Real.sqrt a ≤ Real.sqrt v := Real.sqrt_le_sqrt hv'.le
  have hexp : Real.exp (-α * (-τ.im + v)) = Real.exp (α * τ.im) * Real.exp (-α * v) := by
    rw [← Real.exp_add]; congr 1; ring
  calc ‖g (-τ + I * (v : ℂ))‖ / Real.sqrt v
      ≤ (C * Real.exp (-α * (-τ.im + v))) / Real.sqrt a :=
        div_le_div₀ (by positivity) hgb (Real.sqrt_pos.mpr ha0) hsq
    _ = C * Real.exp (α * τ.im) / Real.sqrt a * Real.exp (-α * v) := by rw [hexp]; ring

private lemma setIntegral_Ioi_eq_sub_intervalIntegral {f : ℝ → ℂ} {a b : ℝ}
    (hf : IntegrableOn f (Set.Ioi (min a b))) :
    (∫ v in Set.Ioi b, f v) = (∫ v in Set.Ioi a, f v) - ∫ v in a..b, f v := by
  rcases le_total a b with hab | hba
  · have hmin : min a b = a := min_eq_left hab
    rw [hmin] at hf
    have hunion : Set.Ioc a b ∪ Set.Ioi b = Set.Ioi a := Set.Ioc_union_Ioi_eq_Ioi hab
    have hdisj : Disjoint (Set.Ioc a b) (Set.Ioi b) := Set.Ioc_disjoint_Ioi_same
    have h1 : IntegrableOn f (Set.Ioc a b) := hf.mono_set Set.Ioc_subset_Ioi_self
    have h2 : IntegrableOn f (Set.Ioi b) := hf.mono_set (Set.Ioi_subset_Ioi hab)
    have hsplit : ∫ v in Set.Ioi a, f v = (∫ v in Set.Ioc a b, f v) + ∫ v in Set.Ioi b, f v := by
      rw [← hunion, MeasureTheory.setIntegral_union hdisj measurableSet_Ioi h1 h2]
    rw [intervalIntegral.integral_of_le hab, hsplit]; ring
  · have hmin : min a b = b := min_eq_right hba
    rw [hmin] at hf
    have hunion : Set.Ioc b a ∪ Set.Ioi a = Set.Ioi b := Set.Ioc_union_Ioi_eq_Ioi hba
    have hdisj : Disjoint (Set.Ioc b a) (Set.Ioi a) := Set.Ioc_disjoint_Ioi_same
    have h1 : IntegrableOn f (Set.Ioc b a) := hf.mono_set Set.Ioc_subset_Ioi_self
    have h2 : IntegrableOn f (Set.Ioi a) := hf.mono_set (Set.Ioi_subset_Ioi hba)
    have hsplit : ∫ v in Set.Ioi b, f v = (∫ v in Set.Ioc b a, f v) + ∫ v in Set.Ioi a, f v := by
      rw [← hunion, MeasureTheory.setIntegral_union hdisj measurableSet_Ioi h1 h2]
    rw [intervalIntegral.integral_symm, intervalIntegral.integral_of_le hba, hsplit]; ring

private lemma hasFDerivAt_eichlerIntegral {g : ℂ → ℂ} {α : ℝ} (hα : 0 < α)
    (hg_diff : DifferentiableOn ℂ g {z : ℂ | 0 < z.im})
    (hg_dec : ∀ {δ : ℝ}, 0 < δ → ∃ C : ℝ, 0 < C ∧ ∀ z : ℂ, δ ≤ z.im →
      ‖g z‖ ≤ C * Real.exp (-α * z.im) ∧ ‖deriv g z‖ ≤ C * Real.exp (-α * z.im))
    {τ₀ : ℂ} (hτ₀ : 0 < τ₀.im) :
    ∃ L : ℂ →L[ℝ] ℂ, HasFDerivAt (eichlerIntegral g) L τ₀ ∧
      L I - I * L 1 = -2 * I * g (-star τ₀) / (Real.sqrt (2 * τ₀.im) : ℂ) := by
  let a : ℝ := 2 * τ₀.im
  let r : ℝ := τ₀.im / 4
  have ha0 : 0 < a := by positivity
  have hr : 0 < r := by positivity
  let F : ℂ → ℝ → ℂ := fun τ v ↦ g (-τ + I * (v : ℂ)) / (Real.sqrt v : ℂ)
  have hmem : ∀ τ ∈ Metric.ball τ₀ r, τ.im < 5 * τ₀.im / 4 ∧ 3 * τ₀.im / 4 < τ.im := by
    intro τ hτ
    have hd : |τ.im - τ₀.im| < τ₀.im / 4 := by
      calc |τ.im - τ₀.im| = |(τ - τ₀).im| := by simp
        _ ≤ ‖τ - τ₀‖ := Complex.abs_im_le_norm _
        _ < r := by simpa [dist_eq_norm] using Metric.mem_ball.mp hτ
    exact ⟨by linarith [(abs_lt.mp hd).2], by linarith [(abs_lt.mp hd).1]⟩
  -- Part 1: fixed-domain integral `τ ↦ ∫ v in Ioi a, F τ v` is complex-differentiable at `τ₀`
  have h1_diff : DifferentiableAt ℂ (fun τ ↦ ∫ v in Set.Ioi a, F τ v) τ₀ := by
    have hδ : 0 < τ₀.im / 2 := by positivity
    obtain ⟨C, hC, hbd⟩ := hg_dec hδ
    let F' : ℂ → ℝ → ℂ := fun τ v ↦ -(deriv g (-τ + I * (v : ℂ))) / (Real.sqrt v : ℂ)
    have hF_meas : ∀ᶠ τ in 𝓝 τ₀, AEStronglyMeasurable (F τ) (volume.restrict (Set.Ioi a)) := by
      filter_upwards [Metric.ball_mem_nhds τ₀ hr] with τ hτ
      exact (integrableOn_eichler_tail hα hg_diff hg_dec ha0 (by linarith [(hmem τ hτ).1])).1
    have hF_int : IntegrableOn (F τ₀) (Set.Ioi a) :=
      integrableOn_eichler_tail hα hg_diff hg_dec ha0 (by linarith)
    have hF'_meas : AEStronglyMeasurable (F' τ₀) (volume.restrict (Set.Ioi a)) := by
      refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
      have hderiv_cont : ContinuousOn (deriv g) {z : ℂ | 0 < z.im} :=
        (hg_diff.deriv (isOpen_lt continuous_const Complex.continuous_im)).continuousOn
      refine ContinuousOn.div ?_ (Complex.continuous_ofReal.comp Real.continuous_sqrt).continuousOn
        ?_
      · refine (hderiv_cont.comp
          (show Continuous fun v : ℝ ↦ -τ₀ + I * (v : ℂ) by fun_prop).continuousOn
          fun v hv ↦ ?_).neg
        change 0 < (-τ₀ + I * (v : ℂ)).im
        simp only [add_im, neg_im, mul_im, I_re, I_im, ofReal_re, ofReal_im, mul_zero, one_mul,
          zero_add]
        linarith [Set.mem_Ioi.mp hv]
      · intro v hv
        exact ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (ha0.trans (Set.mem_Ioi.mp hv))).ne'
    let bound : ℝ → ℝ := fun v ↦
      (C * Real.exp (α * (5 * τ₀.im / 4)) / Real.sqrt a) * Real.exp (-α * v)
    have hbound_int : IntegrableOn bound (Set.Ioi a) :=
      (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hα) a).const_mul _
    have hF'_bd : ∀ᵐ v ∂(volume.restrict (Set.Ioi a)), ∀ τ ∈ Metric.ball τ₀ r,
        ‖F' τ v‖ ≤ bound v := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv τ hτ
      have hv' : a < v := hv
      have hτ_ub := (hmem τ hτ).1
      have him : τ₀.im / 2 ≤ (-τ + I * (v : ℂ)).im := by
        simp only [add_im, neg_im, mul_im, I_re, I_im, ofReal_re, ofReal_im, mul_zero, one_mul,
          zero_add]; linarith
      have hdb := (hbd (-τ + I * (v : ℂ)) him).2
      simp only [add_im, neg_im, mul_im, I_re, I_im, ofReal_re, ofReal_im, mul_zero, one_mul,
        zero_add] at hdb
      dsimp only [F', bound]
      rw [norm_div, norm_neg, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg v)]
      have hsq : Real.sqrt a ≤ Real.sqrt v := Real.sqrt_le_sqrt hv'.le
      have hexp : Real.exp (-α * (-τ.im + v)) ≤
          Real.exp (α * (5 * τ₀.im / 4)) * Real.exp (-α * v) := by
        rw [← Real.exp_add, Real.exp_le_exp]; nlinarith
      calc ‖deriv g (-τ + I * (v : ℂ))‖ / Real.sqrt v
          ≤ (C * Real.exp (-α * (-τ.im + v))) / Real.sqrt a :=
            div_le_div₀ (by positivity) hdb (Real.sqrt_pos.mpr ha0) hsq
        _ ≤ (C * (Real.exp (α * (5 * τ₀.im / 4)) * Real.exp (-α * v))) / Real.sqrt a := by gcongr
        _ = C * Real.exp (α * (5 * τ₀.im / 4)) / Real.sqrt a * Real.exp (-α * v) := by ring
    have hderiv_pt : ∀ᵐ v ∂(volume.restrict (Set.Ioi a)), ∀ τ ∈ Metric.ball τ₀ r,
        HasDerivAt (fun w ↦ F w v) (F' τ v) τ := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv τ hτ
      have hv' : a < v := hv
      have hτ_ub := (hmem τ hτ).1
      have him : 0 < (-τ + I * (v : ℂ)).im := by
        simp only [add_im, neg_im, mul_im, I_re, I_im, ofReal_re, ofReal_im, mul_zero, one_mul,
          zero_add]; linarith
      have hdg : HasDerivAt g (deriv g (-τ + I * (v : ℂ))) (-τ + I * (v : ℂ)) :=
        (hg_diff.differentiableAt
          ((isOpen_lt continuous_const Complex.continuous_im).mem_nhds him)).hasDerivAt
      have harg : HasDerivAt (fun w : ℂ ↦ -w + I * (v : ℂ)) (-1) τ :=
        (hasDerivAt_id τ).neg.add_const _
      refine ((hdg.comp τ harg).div_const (Real.sqrt v : ℂ)).congr_deriv ?_
      dsimp only [F']; ring
    exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds τ₀ hr)
      hF_meas hF_int hF'_meas hF'_bd hbound_int hderiv_pt).2.differentiableAt
  -- Part 2: variable-endpoint integral `τ ↦ ∫ v in a..(2 * τ.im), F τ v`
  let L₂ : ℂ →L[ℝ] ℂ := Complex.imCLM.smulRight (2 * F τ₀ a)
  have h2_fderiv : HasFDerivAt (fun τ ↦ ∫ v in a..(2 * τ.im), F τ v) L₂ τ₀ := by
    rw [hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
    intro ε hε
    have hcont : ContinuousAt (fun p : ℂ × ℝ ↦ F p.1 p.2) (τ₀, a) := by
      have him0 : 0 < (-τ₀ + I * (a : ℂ)).im := by
        simp only [a, add_im, neg_im, mul_im, I_re, I_im, ofReal_re, ofReal_im, mul_zero, one_mul,
          zero_add]; linarith
      have harg_cont : ContinuousAt (fun p : ℂ × ℝ ↦ -p.1 + I * (p.2 : ℂ)) (τ₀, a) :=
        (continuous_fst.neg.add (continuous_const.mul
          (Complex.continuous_ofReal.comp continuous_snd))).continuousAt
      have hg_cont : ContinuousAt g (-τ₀ + I * (a : ℂ)) :=
        (hg_diff.continuousOn.continuousAt
          ((isOpen_lt continuous_const Complex.continuous_im).mem_nhds him0))
      have hnum : ContinuousAt (fun p : ℂ × ℝ ↦ g (-p.1 + I * (p.2 : ℂ))) (τ₀, a) :=
        ContinuousAt.comp (g := g) hg_cont harg_cont
      have hden : ContinuousAt (fun p : ℂ × ℝ ↦ (Real.sqrt p.2 : ℂ)) (τ₀, a) :=
        (Complex.continuous_ofReal.comp (Real.continuous_sqrt.comp continuous_snd)).continuousAt
      exact hnum.div hden (ofReal_ne_zero.mpr (Real.sqrt_pos.mpr ha0).ne')
    rw [Metric.continuousAt_iff] at hcont
    obtain ⟨δ₁, hδ₁, hclose⟩ := hcont (ε / 2) (half_pos hε)
    let δ : ℝ := min (δ₁ / 2) r
    have hδ : 0 < δ := lt_min (half_pos hδ₁) hr
    filter_upwards [Metric.ball_mem_nhds τ₀ hδ] with τ hτ
    have hτ_dist : ‖τ - τ₀‖ < δ := by simpa [dist_eq_norm] using Metric.mem_ball.mp hτ
    have hL₂_eq : L₂ (τ - τ₀) = ∫ _ in a..(2 * τ.im), F τ₀ a := by
      rw [intervalIntegral.integral_const]
      dsimp only [L₂, a]
      simp only [ContinuousLinearMap.smulRight_apply, Complex.imCLM_apply, sub_im,
        Complex.real_smul]
      push_cast; ring
    have hzero : (∫ v in a..(2 * τ₀.im), F τ₀ v) = 0 := intervalIntegral.integral_same
    rw [hzero, sub_zero, hL₂_eq]
    have hτ_int : IntervalIntegrable (F τ) volume a (2 * τ.im) := by
      refine ContinuousOn.intervalIntegrable ?_
      have hτ_im : τ.im < 5 * τ₀.im / 4 ∧ 3 * τ₀.im / 4 < τ.im :=
        hmem τ (Metric.mem_ball.mpr (by
          rw [dist_eq_norm]; exact hτ_dist.trans_le (min_le_right _ _)))
      refine ContinuousOn.div ?_
        (Complex.continuous_ofReal.comp Real.continuous_sqrt).continuousOn ?_
      · refine hg_diff.continuousOn.comp
          (show Continuous fun v : ℝ ↦ -τ + I * (v : ℂ) by fun_prop).continuousOn
          fun v hv ↦ ?_
        have hv_lo : min a (2 * τ.im) ≤ v := (Set.mem_uIcc.mp hv).elim
          (fun h ↦ (min_le_left _ _).trans h.1) (fun h ↦ (min_le_right _ _).trans h.1)
        have hmin_gt : 3 * τ₀.im / 2 < min a (2 * τ.im) := by
          simp only [a, lt_min_iff]; constructor <;> linarith
        change 0 < (-τ + I * (v : ℂ)).im
        simp only [add_im, neg_im, mul_im, I_re, I_im, ofReal_re, ofReal_im, mul_zero, one_mul,
          zero_add]; linarith
      · intro v hv
        have hv_lo : min a (2 * τ.im) ≤ v := (Set.mem_uIcc.mp hv).elim
          (fun h ↦ (min_le_left _ _).trans h.1) (fun h ↦ (min_le_right _ _).trans h.1)
        have hmin_pos : 0 < min a (2 * τ.im) := by
          simp only [a, lt_min_iff]; constructor <;> linarith
        exact ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (hmin_pos.trans_le hv_lo)).ne'
    rw [← intervalIntegral.integral_sub hτ_int intervalIntegrable_const]
    have hpt : ∀ v ∈ Set.uIoc a (2 * τ.im), ‖F τ v - F τ₀ a‖ ≤ ε / 2 := by
      intro v hv
      have hv_uIcc : v ∈ Set.uIcc a (2 * τ.im) := Set.uIoc_subset_uIcc hv
      have hdv : |v - a| ≤ |2 * τ.im - a| := by
        rcases Set.mem_uIcc.mp hv_uIcc with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith
        · rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith
      have hdv_lt : |v - a| < δ₁ := by
        calc |v - a| ≤ |2 * τ.im - a| := hdv
          _ = 2 * |(τ - τ₀).im| := by
              rw [show 2 * τ.im - a = 2 * (τ - τ₀).im by dsimp only [a]; simp; ring, abs_mul,
                abs_of_pos two_pos]
          _ ≤ 2 * ‖τ - τ₀‖ := by gcongr; exact Complex.abs_im_le_norm _
          _ < 2 * (δ₁ / 2) := by
              have := hτ_dist.trans_le (min_le_left _ _); linarith
          _ = δ₁ := by ring
      have hpair_dist : dist (τ, v) (τ₀, a) < δ₁ := by
        rw [Prod.dist_eq, max_lt_iff]
        exact ⟨by rw [dist_eq_norm]; exact hτ_dist.trans_le ((min_le_left _ _).trans (by linarith)),
          by simpa [Real.dist_eq] using hdv_lt⟩
      simpa [dist_eq_norm] using (hclose hpair_dist).le
    calc ‖∫ v in a..(2 * τ.im), (F τ v - F τ₀ a)‖
        ≤ (ε / 2) * |2 * τ.im - a| :=
          intervalIntegral.norm_integral_le_of_norm_le_const hpt
      _ = (ε / 2) * (2 * |(τ - τ₀).im|) := by
          rw [show 2 * τ.im - a = 2 * (τ - τ₀).im by dsimp only [a]; simp; ring, abs_mul,
            abs_of_pos two_pos]
      _ ≤ (ε / 2) * (2 * ‖τ - τ₀‖) := by gcongr; exact Complex.abs_im_le_norm _
      _ = ε * ‖τ - τ₀‖ := by ring
  -- Combine Part 1 and Part 2
  have hloc : eichlerIntegral g =ᶠ[𝓝 τ₀]
      fun τ ↦ I * (∫ v in Set.Ioi a, F τ v) - I * (∫ v in a..(2 * τ.im), F τ v) := by
    filter_upwards [Metric.ball_mem_nhds τ₀ hr] with τ hτ
    have hτ_im := hmem τ hτ
    have hmin_pos : 0 < min a (2 * τ.im) := by
      simp only [a, lt_min_iff]; constructor <;> linarith
    have hmin_gt : τ.im < min a (2 * τ.im) := by
      simp only [a, lt_min_iff]; constructor <;> linarith
    rw [eichlerIntegral_def,
      setIntegral_Ioi_eq_sub_intervalIntegral
        (integrableOn_eichler_tail hα hg_diff hg_dec hmin_pos hmin_gt)]
    ring
  have hc₁ : HasDerivAt (fun τ ↦ ∫ v in Set.Ioi a, F τ v)
      (deriv (fun τ ↦ ∫ v in Set.Ioi a, F τ v) τ₀) τ₀ := h1_diff.hasDerivAt
  set c₁ : ℂ := deriv (fun τ ↦ ∫ v in Set.Ioi a, F τ v) τ₀
  have hf1 : HasFDerivAt (fun τ ↦ I * ∫ v in Set.Ioi a, F τ v) (mulCLM (I * c₁)) τ₀ :=
    hasFDerivAt_real_of_hasDerivAt (hc₁.const_mul I)
  have hf2 : HasFDerivAt (fun τ ↦ I * ∫ v in a..(2 * τ.im), F τ v)
      ((mulCLM I).comp L₂) τ₀ := by
    have h := (mulCLM I).hasFDerivAt.comp τ₀ h2_fderiv
    have hfn : (⇑(mulCLM I) ∘ fun τ ↦ ∫ v in a..(2 * τ.im), F τ v) =
        fun τ ↦ I * ∫ v in a..(2 * τ.im), F τ v :=
      funext fun τ ↦ by simp [Function.comp, mulCLM_apply, mul_comm]
    rwa [hfn] at h
  have hsub := (hf1.sub hf2).congr_of_eventuallyEq hloc
  refine ⟨mulCLM (I * c₁) - (mulCLM I).comp L₂, hsub, ?_⟩
  have hstar : -τ₀ + I * (a : ℂ) = -star τ₀ := by
    apply Complex.ext <;> simp [a]; ring
  change (I * (I * c₁) - (L₂ I) * I) - I * (1 * (I * c₁) - (L₂ 1) * I) = _
  dsimp only [L₂]
  simp only [ContinuousLinearMap.smulRight_apply, Complex.imCLM_apply, I_im, one_im,
    one_smul, zero_smul, zero_mul, sub_zero]
  dsimp only [F]; rw [hstar]
  ring

private lemma phase_cancel_S {τ : ℂ} (hτ : 0 < τ.im) :
    (1 / Complex.sqrt (-I * τ)) * star (1 / τ ^ 2) *
      ((-I * (-star τ)) ^ ((3 : ℂ) / 2)) * (Real.sqrt (2 * τ.im) : ℂ) /
      (Real.sqrt (2 * (-1 / τ).im) : ℂ) = -1 := by
  have hτ0 : τ ≠ 0 := fun h ↦ by simp [h] at hτ
  have hstar0 : star τ ≠ 0 := star_ne_zero.mpr hτ0
  have hw_re : 0 < (-I * τ).re := by simpa [mul_comm] using hτ
  have hw0 : -I * τ ≠ 0 := fun h ↦ by simp [h] at hw_re
  have hsq_ne : Complex.sqrt (-I * τ) ≠ 0 := fun h ↦ by
    have := Complex.sq_sqrt (-I * τ); rw [h, zero_pow two_ne_zero] at this; exact hw0 this.symm
  have hstar_w : -I * (-star τ) = star (-I * τ) := by
    simp [star_mul, mul_comm]
  have hstar_w_re : 0 < (star (-I * τ)).re := by simpa using hw_re
  have hpow : (-I * (-star τ)) ^ ((3 : ℂ) / 2) =
      (I * star τ) * star (Complex.sqrt (-I * τ)) := by
    rw [hstar_w, cpow_three_halves_eq_mul_csqrt hstar_w_re, csqrt_star hw_re]
    congr 1; simp [star_mul, mul_comm]
  have him_inv : (-1 / τ).im = τ.im / ‖τ‖ ^ 2 := by
    rw [show (-1 : ℂ) / τ = -(τ⁻¹) by ring, neg_im, Complex.inv_im, neg_div, neg_neg,
      Complex.normSq_eq_norm_sq]
  have hsq_ratio : (Real.sqrt (2 * τ.im) : ℂ) / (Real.sqrt (2 * (-1 / τ).im) : ℂ) = (‖τ‖ : ℂ) := by
    have hnorm_pos : 0 < ‖τ‖ := norm_pos_iff.mpr hτ0
    have hsq_eq : Real.sqrt (2 * (-1 / τ).im) = Real.sqrt (2 * τ.im) / ‖τ‖ := by
      rw [him_inv, mul_div_assoc', Real.sqrt_div (by positivity), Real.sqrt_sq hnorm_pos.le]
    rw [hsq_eq, ofReal_div]
    have hsq_ne' : (Real.sqrt (2 * τ.im) : ℂ) ≠ 0 :=
      ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by positivity)).ne'
    field_simp [hsq_ne', ofReal_ne_zero.mpr hnorm_pos.ne']
  have hnorm_sq : (‖τ‖ : ℂ) = Complex.sqrt (-I * τ) * star (Complex.sqrt (-I * τ)) := by
    have h1 : Complex.sqrt (-I * τ) * star (Complex.sqrt (-I * τ)) =
        ((‖Complex.sqrt (-I * τ)‖ ^ 2 : ℝ) : ℂ) := by
      rw [mul_comm, Complex.star_def, Complex.conj_mul', ofReal_pow]
    rw [h1, ← norm_pow, Complex.sq_sqrt, norm_mul, norm_neg, Complex.norm_I, one_mul]
  have hstar_sq : star (Complex.sqrt (-I * τ)) ^ 2 = I * star τ := by
    rw [← star_pow, Complex.sq_sqrt]; simp [star_mul, mul_comm]
  rw [mul_div_assoc, hsq_ratio, hpow, hnorm_sq]
  have hst : star (1 / τ ^ 2) = 1 / (star τ) ^ 2 := by simp
  rw [hst]
  calc (1 / Complex.sqrt (-I * τ)) * (1 / (star τ) ^ 2) *
        ((I * star τ) * star (Complex.sqrt (-I * τ))) *
        (Complex.sqrt (-I * τ) * star (Complex.sqrt (-I * τ)))
      = (Complex.sqrt (-I * τ) / Complex.sqrt (-I * τ)) *
          (I * star (Complex.sqrt (-I * τ)) ^ 2 * star τ / (star τ) ^ 2) := by ring
    _ = 1 * (I * (I * star τ) * star τ / (star τ) ^ 2) := by
        rw [div_self hsq_ne, hstar_sq]
    _ = I ^ 2 * ((star τ) ^ 2 / (star τ) ^ 2) := by ring
    _ = -1 := by rw [I_sq, div_self (pow_ne_zero 2 hstar0)]; ring

/-- Exponential decay of $g_1(i t)$ on the entire positive imaginary ray $t \in (0, \infty)$
deduced from modular $S$-invariance and exponential decay at $i\infty$. -/
lemma decay_along_imag_axis {g₁ g₂ : ℂ → ℂ} {ε : ℂ} {α : ℝ} (hα : 0 < α)
    (hS : ∀ {z : ℂ}, 0 < z.im → g₁ (-1 / z) = ε * (-I * z) ^ ((3 : ℂ) / 2) * g₂ z)
    (hg₁_dec : ∀ {δ : ℝ}, 0 < δ → ∃ C : ℝ, 0 < C ∧ ∀ z : ℂ, δ ≤ z.im →
      ‖g₁ z‖ ≤ C * Real.exp (-α * z.im) ∧ ‖deriv g₁ z‖ ≤ C * Real.exp (-α * z.im))
    (hg₂_dec : ∀ {δ : ℝ}, 0 < δ → ∃ C : ℝ, 0 < C ∧ ∀ z : ℂ, δ ≤ z.im →
      ‖g₂ z‖ ≤ C * Real.exp (-α * z.im) ∧ ‖deriv g₂ z‖ ≤ C * Real.exp (-α * z.im)) :
    ∃ M : ℝ, 0 < M ∧ ∀ t : ℝ, 0 < t → ‖g₁ (I * (t : ℂ))‖ ≤ M * Real.exp (-α * t) := by
  obtain ⟨C₁, hC₁, hbd₁⟩ := hg₁_dec one_pos
  obtain ⟨C₂, hC₂, hbd₂⟩ := hg₂_dec one_pos
  let M₀ : ℝ := ‖ε‖ * C₂ * (2 / α ^ 2) * Real.exp α
  refine ⟨max C₁ M₀ + 1, by linarith [le_max_left C₁ M₀], fun t ht ↦ ?_⟩
  rcases le_or_gt 1 t with ht1 | ht1
  · have him : 1 ≤ (I * (t : ℂ)).im := by simp [ht1]
    have h := (hbd₁ (I * (t : ℂ)) him).1
    simp only [mul_im, I_re, I_im, ofReal_re, ofReal_im, mul_zero, one_mul, zero_add] at h
    refine h.trans ?_
    have : C₁ ≤ max C₁ M₀ + 1 := by linarith [le_max_left C₁ M₀]
    gcongr
  · have hinv_pos : 0 < (I * ((1 / t : ℝ) : ℂ)).im := by simp [ht]
    have hinv_ge : 1 ≤ (I * ((1 / t : ℝ) : ℂ)).im := by
      simp only [mul_im, I_re, I_im, ofReal_re, ofReal_im, mul_zero, one_mul, zero_add]
      exact one_le_one_div ht ht1.le
    have hIt : I * (t : ℂ) = -1 / (I * ((1 / t : ℝ) : ℂ)) := by
      have ht0 : (t : ℂ) ≠ 0 := ofReal_ne_zero.mpr ht.ne'
      push_cast; field_simp [ht0, I_ne_zero]; simp [I_sq]
    rw [hIt, hS hinv_pos, norm_mul, norm_mul]
    have hpow_norm : ‖(-I * (I * ((1 / t : ℝ) : ℂ))) ^ ((3 : ℂ) / 2)‖ = (1 / t) ^ (3 / 2 : ℝ) := by
      have harg : -I * (I * ((1 / t : ℝ) : ℂ)) = ((1 / t : ℝ) : ℂ) := by
        linear_combination -(((1 / t : ℝ) : ℂ)) * I_sq
      rw [harg, show ((3 : ℂ) / 2) = (((3 / 2 : ℝ) : ℂ)) by push_cast; rfl,
        ← Complex.ofReal_cpow (by positivity : (0 : ℝ) ≤ 1 / t), Complex.norm_real,
        Real.norm_of_nonneg (by positivity)]
    have h2 : ‖g₂ (I * ((1 / t : ℝ) : ℂ))‖ ≤ C₂ * Real.exp (-α * (1 / t)) := by
      simpa using (hbd₂ (I * ((1 / t : ℝ) : ℂ)) hinv_ge).1
    have hpoly : (1 / t) ^ (3 / 2 : ℝ) * Real.exp (-α * (1 / t)) ≤ 2 / α ^ 2 := by
      have hu : 1 ≤ 1 / t := one_le_one_div ht ht1.le
      have hpow_le : (1 / t) ^ (3 / 2 : ℝ) ≤ (1 / t) ^ (2 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hu (by norm_num)
      have hexp_ge : (α * (1 / t)) ^ 2 / 2 ≤ Real.exp (α * (1 / t)) := by
        have hsum := Real.sum_le_exp_of_nonneg (by positivity : 0 ≤ α * (1 / t)) 3
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at hsum
        rw [one_div] at hsum ⊢
        have hpos : 0 ≤ α * t⁻¹ := by positivity
        norm_num at hsum; linarith
      have hexp_le : Real.exp (-α * (1 / t)) ≤ 2 / (α * (1 / t)) ^ 2 := by
        rw [show -α * (1 / t) = -(α * (1 / t)) by ring, Real.exp_neg,
          inv_eq_one_div, div_le_div_iff₀ (Real.exp_pos _) (by positivity)]
        linarith
      calc (1 / t) ^ (3 / 2 : ℝ) * Real.exp (-α * (1 / t))
          ≤ (1 / t) ^ (2 : ℝ) * (2 / (α * (1 / t)) ^ 2) := by gcongr
        _ = 2 / α ^ 2 := by
            rw [Real.rpow_two]; field_simp [hα.ne', ht.ne']
    have hexp_t : 1 ≤ Real.exp α * Real.exp (-α * t) := by
      rw [← Real.exp_add, Real.one_le_exp_iff]; nlinarith
    calc ‖ε‖ * ‖(-I * (I * ((1 / t : ℝ) : ℂ))) ^ ((3 : ℂ) / 2)‖ * ‖g₂ (I * ((1 / t : ℝ) : ℂ))‖
        ≤ ‖ε‖ * ((1 / t) ^ (3 / 2 : ℝ)) * (C₂ * Real.exp (-α * (1 / t))) := by
          rw [hpow_norm]; gcongr
      _ = ‖ε‖ * C₂ * ((1 / t) ^ (3 / 2 : ℝ) * Real.exp (-α * (1 / t))) := by ring
      _ ≤ ‖ε‖ * C₂ * (2 / α ^ 2) := by gcongr
      _ ≤ (‖ε‖ * C₂ * (2 / α ^ 2)) * (Real.exp α * Real.exp (-α * t)) :=
          le_mul_of_one_le_right (by positivity) hexp_t
      _ = M₀ * Real.exp (-α * t) := by dsimp only [M₀]; ring
      _ ≤ (max C₁ M₀ + 1) * Real.exp (-α * t) := by
          have : M₀ ≤ max C₁ M₀ + 1 := by linarith [le_max_right C₁ M₀]
          gcongr

private lemma integrableOn_periodIntegralZero {g : ℂ → ℂ} {α : ℝ} (hα : 0 < α)
    (hg_diff : DifferentiableOn ℂ g {z : ℂ | 0 < z.im})
    (hg_ray : ∃ M : ℝ, 0 < M ∧ ∀ t : ℝ, 0 < t → ‖g (I * (t : ℂ))‖ ≤ M * Real.exp (-α * t))
    {τ : ℂ} (hτ : 0 < τ.im) :
    IntegrableOn (fun t : ℝ ↦ g (I * (t : ℂ)) / Complex.sqrt (-I * (I * (t : ℂ) + τ)))
      (Set.Ioi (0 : ℝ)) := by
  obtain ⟨M, hM, hray⟩ := hg_ray
  have hmeas : AEStronglyMeasurable
      (fun t : ℝ ↦ g (I * (t : ℂ)) / Complex.sqrt (-I * (I * (t : ℂ) + τ)))
      (volume.restrict (Set.Ioi (0 : ℝ))) := by
    refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
    refine ContinuousOn.div ?_ ?_ ?_
    · exact hg_diff.continuousOn.comp
        (continuous_const.mul Complex.continuous_ofReal).continuousOn
        fun t ht ↦ by simp [Set.mem_Ioi.mp ht]
    · intro t ht
      have hre : 0 < (-I * (I * (t : ℂ) + τ)).re := by
        rw [re_neg_I_mul_I_mul_add]; linarith [Set.mem_Ioi.mp ht]
      have hcs : ContinuousAt Complex.sqrt (-I * (I * (t : ℂ) + τ)) :=
        (Complex.hasDerivAt_sqrt (Complex.mem_slitPlane_iff.mpr (Or.inl hre))).continuousAt
      have harg : ContinuousAt (fun s : ℝ ↦ -I * (I * (s : ℂ) + τ)) t :=
        (by fun_prop : Continuous fun s : ℝ ↦ -I * (I * (s : ℂ) + τ)).continuousAt
      exact (ContinuousAt.comp (g := Complex.sqrt) (f := fun s : ℝ ↦ -I * (I * (s : ℂ) + τ))
        hcs harg).continuousWithinAt
    · intro t ht hsq0
      have hre : 0 < (-I * (I * (t : ℂ) + τ)).re := by
        rw [re_neg_I_mul_I_mul_add]; linarith [Set.mem_Ioi.mp ht]
      have hsq := Complex.sq_sqrt (-I * (I * (t : ℂ) + τ))
      rw [hsq0, zero_pow two_ne_zero] at hsq
      simp [← hsq] at hre
  refine ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hα) 0).const_mul
    (M / Real.sqrt τ.im)).mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht' : 0 < t := ht
  have hre_ge : τ.im ≤ (-I * (I * (t : ℂ) + τ)).re := by
    rw [re_neg_I_mul_I_mul_add]; linarith
  have hden_ge : Real.sqrt τ.im ≤ ‖Complex.sqrt (-I * (I * (t : ℂ) + τ))‖ :=
    (Real.sqrt_le_sqrt hre_ge).trans real_sqrt_re_le_norm_csqrt
  rw [norm_div]
  calc ‖g (I * (t : ℂ))‖ / ‖Complex.sqrt (-I * (I * (t : ℂ) + τ))‖
      ≤ (M * Real.exp (-α * t)) / Real.sqrt τ.im :=
        div_le_div₀ (by positivity) (hray t ht') (Real.sqrt_pos.mpr hτ) hden_ge
    _ = M / Real.sqrt τ.im * Real.exp (-α * t) := by ring

/-- Holomorphicity of $\tau \mapsto \int_0^{i\infty} \frac{g(z)}{\sqrt{-i(z+\tau)}}\,dz$ on the
upper half-plane. -/
lemma differentiableOn_periodIntegralZero {g : ℂ → ℂ} {α : ℝ} (hα : 0 < α)
    (hg_diff : DifferentiableOn ℂ g {z : ℂ | 0 < z.im})
    (hg_ray : ∃ M : ℝ, 0 < M ∧ ∀ t : ℝ, 0 < t → ‖g (I * (t : ℂ))‖ ≤ M * Real.exp (-α * t)) :
    DifferentiableOn ℂ (periodIntegralZero g) {τ : ℂ | 0 < τ.im} := by
  obtain ⟨M, hM, hray⟩ := hg_ray
  intro τ₀ hτ₀
  have hτ₀_im : 0 < τ₀.im := hτ₀
  refine DifferentiableAt.differentiableWithinAt ?_
  have hfn : periodIntegralZero g = fun τ ↦
      I * ∫ t in Set.Ioi (0 : ℝ), g (I * (t : ℂ)) / Complex.sqrt (-I * (I * (t : ℂ) + τ)) :=
    funext (periodIntegralZero_def g)
  rw [hfn]
  refine (differentiableAt_const I).mul ?_
  let r : ℝ := τ₀.im / 2
  have hr : 0 < r := half_pos hτ₀_im
  let F : ℂ → ℝ → ℂ := fun τ t ↦ g (I * (t : ℂ)) / Complex.sqrt (-I * (I * (t : ℂ) + τ))
  let F' : ℂ → ℝ → ℂ := fun τ t ↦
    I * g (I * (t : ℂ)) / (2 * (-I * (I * (t : ℂ) + τ)) * Complex.sqrt (-I * (I * (t : ℂ) + τ)))
  have hmem_im : ∀ τ ∈ Metric.ball τ₀ r, r < τ.im := by
    intro τ hτ
    have hd : |τ.im - τ₀.im| < τ₀.im / 2 := by
      calc |τ.im - τ₀.im| = |(τ - τ₀).im| := by simp
        _ ≤ ‖τ - τ₀‖ := Complex.abs_im_le_norm _
        _ < r := by simpa [dist_eq_norm] using Metric.mem_ball.mp hτ
    dsimp only [r]; linarith [(abs_lt.mp hd).1]
  have hF_meas : ∀ᶠ τ in 𝓝 τ₀, AEStronglyMeasurable (F τ) (volume.restrict (Set.Ioi (0 : ℝ))) := by
    filter_upwards [Metric.ball_mem_nhds τ₀ hr] with τ hτ
    exact (integrableOn_periodIntegralZero hα hg_diff ⟨M, hM, hray⟩
      (hr.trans (hmem_im τ hτ))).1
  have hF_int : IntegrableOn (F τ₀) (Set.Ioi (0 : ℝ)) :=
    integrableOn_periodIntegralZero hα hg_diff ⟨M, hM, hray⟩ hτ₀_im
  have hF'_meas : AEStronglyMeasurable (F' τ₀) (volume.restrict (Set.Ioi (0 : ℝ))) := by
    refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
    refine ContinuousOn.div ?_ ?_ ?_
    · exact continuousOn_const.mul (hg_diff.continuousOn.comp
        (continuous_const.mul Complex.continuous_ofReal).continuousOn
        fun t ht ↦ by simp [Set.mem_Ioi.mp ht])
    · refine (continuousOn_const.mul (by fun_prop)).mul ?_
      intro t ht
      have hre : 0 < (-I * (I * (t : ℂ) + τ₀)).re := by
        rw [re_neg_I_mul_I_mul_add]; linarith [Set.mem_Ioi.mp ht]
      have hcs : ContinuousAt Complex.sqrt (-I * (I * (t : ℂ) + τ₀)) :=
        (Complex.hasDerivAt_sqrt (Complex.mem_slitPlane_iff.mpr (Or.inl hre))).continuousAt
      have harg : ContinuousAt (fun s : ℝ ↦ -I * (I * (s : ℂ) + τ₀)) t :=
        (by fun_prop : Continuous fun s : ℝ ↦ -I * (I * (s : ℂ) + τ₀)).continuousAt
      exact (ContinuousAt.comp (g := Complex.sqrt) (f := fun s : ℝ ↦ -I * (I * (s : ℂ) + τ₀))
        hcs harg).continuousWithinAt
    · intro t ht hden
      have hre : 0 < (-I * (I * (t : ℂ) + τ₀)).re := by
        rw [re_neg_I_mul_I_mul_add]; linarith [Set.mem_Ioi.mp ht]
      have hw0 : -I * (I * (t : ℂ) + τ₀) ≠ 0 := fun h ↦ by simp [h] at hre
      have hsq0 : Complex.sqrt (-I * (I * (t : ℂ) + τ₀)) ≠ 0 := fun h ↦ by
        have := Complex.sq_sqrt (-I * (I * (t : ℂ) + τ₀))
        rw [h, zero_pow two_ne_zero] at this; exact hw0 this.symm
      exact mul_ne_zero (mul_ne_zero two_ne_zero hw0) hsq0 hden
  let bound : ℝ → ℝ := fun t ↦ (M / (2 * r * Real.sqrt r)) * Real.exp (-α * t)
  have hbound_int : IntegrableOn bound (Set.Ioi (0 : ℝ)) :=
    (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hα) 0).const_mul _
  have hF'_bd : ∀ᵐ t ∂(volume.restrict (Set.Ioi (0 : ℝ))), ∀ τ ∈ Metric.ball τ₀ r,
      ‖F' τ t‖ ≤ bound t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht τ hτ
    have ht' : 0 < t := ht
    have hτr := hmem_im τ hτ
    have hre : r ≤ (-I * (I * (t : ℂ) + τ)).re := by
      rw [re_neg_I_mul_I_mul_add]; linarith
    have hw_norm : r ≤ ‖-I * (I * (t : ℂ) + τ)‖ := hre.trans (Complex.re_le_norm _)
    have hsq_norm : Real.sqrt r ≤ ‖Complex.sqrt (-I * (I * (t : ℂ) + τ))‖ :=
      (Real.sqrt_le_sqrt hre).trans real_sqrt_re_le_norm_csqrt
    dsimp only [F', bound]
    rw [norm_div, norm_mul, Complex.norm_I, one_mul, norm_mul, norm_mul, Complex.norm_ofNat]
    have hden : 2 * r * Real.sqrt r ≤
        2 * ‖-I * (I * (t : ℂ) + τ)‖ * ‖Complex.sqrt (-I * (I * (t : ℂ) + τ))‖ := by gcongr
    calc ‖g (I * (t : ℂ))‖ /
          (2 * ‖-I * (I * (t : ℂ) + τ)‖ * ‖Complex.sqrt (-I * (I * (t : ℂ) + τ))‖)
        ≤ (M * Real.exp (-α * t)) / (2 * r * Real.sqrt r) :=
          div_le_div₀ (by positivity) (hray t ht') (by positivity) hden
      _ = M / (2 * r * Real.sqrt r) * Real.exp (-α * t) := by ring
  have hderiv_pt : ∀ᵐ t ∂(volume.restrict (Set.Ioi (0 : ℝ))), ∀ τ ∈ Metric.ball τ₀ r,
      HasDerivAt (fun w ↦ F w t) (F' τ t) τ := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht τ hτ
    have ht' : 0 < t := ht
    have hτr := hmem_im τ hτ
    set w := -I * (I * (t : ℂ) + τ)
    have hre : 0 < w.re := by rw [re_neg_I_mul_I_mul_add]; linarith
    have hw0 : w ≠ 0 := fun h ↦ by simp [h] at hre
    have hsq0 : Complex.sqrt w ≠ 0 := fun h ↦ by
      have := Complex.sq_sqrt w; rw [h, zero_pow two_ne_zero] at this; exact hw0 this.symm
    have harg : HasDerivAt (fun z : ℂ ↦ -I * (I * (t : ℂ) + z)) (-I) τ := by
      simpa using ((hasDerivAt_id τ).const_add (I * (t : ℂ))).const_mul (-I)
    have hsq_at : HasDerivAt Complex.sqrt (w ^ (-1 / 2 : ℂ) / 2) w :=
      Complex.hasDerivAt_sqrt (Complex.mem_slitPlane_iff.mpr (Or.inl hre))
    have hsq_d : HasDerivAt (fun z : ℂ ↦ Complex.sqrt (-I * (I * (t : ℂ) + z)))
        ((w ^ (-1 / 2 : ℂ) / 2) * (-I)) τ := by
      simpa only [Function.comp_def] using HasDerivAt.comp τ hsq_at harg
    have hinv_d : HasDerivAt (fun z : ℂ ↦ g (I * (t : ℂ)) / Complex.sqrt (-I * (I * (t : ℂ) + z)))
        ((0 * Complex.sqrt w - g (I * (t : ℂ)) * ((w ^ (-1 / 2 : ℂ) / 2) * (-I))) /
          Complex.sqrt w ^ 2) τ :=
      (hasDerivAt_const τ (g (I * (t : ℂ)))).div hsq_d hsq0
    refine hinv_d.congr_deriv ?_
    have hcpow : w ^ (-1 / 2 : ℂ) = (Complex.sqrt w)⁻¹ := by
      rw [show (-1 / 2 : ℂ) = -((1 : ℂ) / 2) by ring, Complex.cpow_neg, ← csqrt_eq_cpow_half hre]
    dsimp only [F']
    have hsq2 : Complex.sqrt w ^ 2 = w := Complex.sq_sqrt w
    rw [hcpow, hsq2]
    change (0 * Complex.sqrt w - g (I * (t : ℂ)) * ((Complex.sqrt w)⁻¹ / 2 * -I)) / w =
      I * g (I * (t : ℂ)) / (2 * w * Complex.sqrt w)
    field_simp [hw0, hsq0]; ring
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds τ₀ hr)
    hF_meas hF_int hF'_meas hF'_bd hbound_int hderiv_pt).2.differentiableAt

private lemma eichlerIntegral_imag_axis (g : ℂ → ℂ) {y : ℝ} (_hy : 0 < y) :
    eichlerIntegral g (I * (y : ℂ)) =
      I * ∫ t in Set.Ioi y, g (I * (t : ℂ)) / (Real.sqrt (t + y) : ℂ) := by
  rw [eichlerIntegral_def]
  have him : (I * (y : ℂ)).im = y := by simp
  rw [him]
  have himg : (fun t : ℝ ↦ t + y) '' Set.Ioi y = Set.Ioi (2 * y) := by
    ext v; simp only [Set.mem_image, Set.mem_Ioi]
    exact ⟨by rintro ⟨t, ht, rfl⟩; linarith, fun hv ↦ ⟨v - y, by linarith, by ring⟩⟩
  rw [← himg, MeasureTheory.integral_image_eq_integral_abs_deriv_smul (f' := fun _ ↦ 1)
    measurableSet_Ioi
    (fun t _ ↦ ((hasDerivAt_id' t).add_const y).hasDerivWithinAt)
    (fun _ _ _ _ h ↦ add_right_cancel h)]
  congr 1
  refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
  simp only [abs_one, one_smul]
  congr 2; push_cast; ring

/-- Specialization of `periodIntegralZero` along the positive imaginary axis $\tau = i y$. -/
lemma periodIntegralZero_imag_axis (g : ℂ → ℂ) {y : ℝ} (hy : 0 < y) :
    periodIntegralZero g (I * (y : ℂ)) =
      I * ∫ t in Set.Ioi (0 : ℝ), g (I * (t : ℂ)) / (Real.sqrt (t + y) : ℂ) := by
  rw [periodIntegralZero_def]
  congr 1
  refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
  have ht0 : 0 < t := ht
  have harg : -I * (I * (t : ℂ) + I * (y : ℂ)) = ((t + y : ℝ) : ℂ) := by
    push_cast; linear_combination -((t : ℂ) + (y : ℂ)) * I_sq
  rw [harg, csqrt_ofReal_nonneg (by linarith)]

/-- Unified modular $S$-transformation for a dual pair $(g_1, g_2)$ of weight-$3/2$ holomorphic
functions on $\mathbb{H}$ with exponential decay at $i\infty$. -/
theorem eichlerIntegral_S_pair {g₁ g₂ : ℂ → ℂ} {ε : ℂ} {α : ℝ} (hα : 0 < α)
    (hg₁_diff : DifferentiableOn ℂ g₁ {z : ℂ | 0 < z.im})
    (hg₂_diff : DifferentiableOn ℂ g₂ {z : ℂ | 0 < z.im})
    (hS : ∀ {z : ℂ}, 0 < z.im → g₁ (-1 / z) = ε * (-I * z) ^ ((3 : ℂ) / 2) * g₂ z)
    (hS' : ∀ {z : ℂ}, 0 < z.im → g₂ (-1 / z) = ε * (-I * z) ^ ((3 : ℂ) / 2) * g₁ z)
    (hg₁_dec : ∀ {δ : ℝ}, 0 < δ → ∃ C : ℝ, 0 < C ∧ ∀ z : ℂ, δ ≤ z.im →
      ‖g₁ z‖ ≤ C * Real.exp (-α * z.im) ∧ ‖deriv g₁ z‖ ≤ C * Real.exp (-α * z.im))
    (hg₂_dec : ∀ {δ : ℝ}, 0 < δ → ∃ C : ℝ, 0 < C ∧ ∀ z : ℂ, δ ≤ z.im →
      ‖g₂ z‖ ≤ C * Real.exp (-α * z.im) ∧ ‖deriv g₂ z‖ ≤ C * Real.exp (-α * z.im))
    {τ : ℂ} (hτ : 0 < τ.im) :
    (1 / Complex.sqrt (-I * τ)) * eichlerIntegral g₁ (-1 / τ) + ε * eichlerIntegral g₂ τ =
      ε * periodIntegralZero g₂ τ := by
  let U : Set ℂ := {z : ℂ | 0 < z.im}
  have hU_open : IsOpen U := isOpen_lt continuous_const Complex.continuous_im
  have hU_conn : IsPreconnected U := by
    refine Convex.isPreconnected ?_
    intro x hx y hy a b ha hb hab
    have hx' : 0 < x.im := hx
    have hy' : 0 < y.im := hy
    change 0 < (a • x + b • y).im
    simp only [add_im, Complex.real_smul, mul_im, ofReal_re, ofReal_im, zero_mul, add_zero]
    rcases ha.eq_or_lt with rfl | ha'
    · have hb1 : b = 1 := by linarith
      subst hb1; simpa using hy'
    · nlinarith
  let D : ℂ → ℂ := fun z ↦
    (1 / Complex.sqrt (-I * z)) * eichlerIntegral g₁ (-1 / z) + ε * eichlerIntegral g₂ z
  let R : ℂ → ℂ := fun z ↦ ε * periodIntegralZero g₂ z
  have hg₂_ray := decay_along_imag_axis hα hS' hg₂_dec hg₁_dec
  -- Step 1: D is holomorphic on U
  have hD_diff : DifferentiableOn ℂ D U := by
    intro z hz
    have hz_im : 0 < z.im := hz
    have hz0 : z ≠ 0 := fun h ↦ by simp [h] at hz_im
    have hinv_im : 0 < (-1 / z).im := im_neg_one_div_pos hz_im
    obtain ⟨L₁, hL₁, hCR₁⟩ := hasFDerivAt_eichlerIntegral hα hg₁_diff hg₁_dec hinv_im
    obtain ⟨L₂, hL₂, hCR₂⟩ := hasFDerivAt_eichlerIntegral hα hg₂_diff hg₂_dec hz_im
    have hφ : HasDerivAt (fun w : ℂ ↦ -1 / w) (1 / z ^ 2) z := by
      have h := (hasDerivAt_const z (-1 : ℂ)).div (hasDerivAt_id' z) hz0
      refine h.congr_deriv ?_; ring
    have hw_re : 0 < (-I * z).re := by simpa [mul_comm] using hz_im
    have hsq_ne : Complex.sqrt (-I * z) ≠ 0 := fun h ↦ by
      have := Complex.sq_sqrt (-I * z)
      rw [h, zero_pow two_ne_zero] at this; simp [← this] at hw_re
    have hc_diff : DifferentiableAt ℂ (fun w : ℂ ↦ 1 / Complex.sqrt (-I * w)) z := by
      have hd1 : HasDerivAt (fun w : ℂ ↦ -I * w) (-I) z := by
        simpa using (hasDerivAt_id z).const_mul (-I)
      have hsq_at : HasDerivAt Complex.sqrt ((-I * z) ^ (-1 / 2 : ℂ) / 2) (-I * z) :=
        Complex.hasDerivAt_sqrt (Complex.mem_slitPlane_iff.mpr (Or.inl hw_re))
      have hd2 : HasDerivAt (fun w : ℂ ↦ Complex.sqrt (-I * w)) _ z := hsq_at.comp z hd1
      exact ((hasDerivAt_const z (1 : ℂ)).div hd2 hsq_ne).differentiableAt
    have hc' : HasDerivAt (fun w : ℂ ↦ 1 / Complex.sqrt (-I * w))
        (deriv (fun w : ℂ ↦ 1 / Complex.sqrt (-I * w)) z) z := hc_diff.hasDerivAt
    set c' : ℂ := deriv (fun w : ℂ ↦ 1 / Complex.sqrt (-I * w)) z
    have hcomp : HasFDerivAt (fun w ↦ eichlerIntegral g₁ (-1 / w))
        (L₁.comp (mulCLM (1 / z ^ 2))) z :=
      hL₁.comp z (hasFDerivAt_real_of_hasDerivAt hφ)
    have hprod : HasFDerivAt (fun w ↦ (1 / Complex.sqrt (-I * w)) * eichlerIntegral g₁ (-1 / w))
        ((mulCLM (1 / Complex.sqrt (-I * z))).comp (L₁.comp (mulCLM (1 / z ^ 2))) +
          mulCLM (c' * eichlerIntegral g₁ (-1 / z))) z := by
      have h := (hasFDerivAt_real_of_hasDerivAt hc').mul hcomp
      refine h.congr_fderiv ?_
      ext v
      simp only [add_apply, ContinuousLinearMap.comp_apply, smul_apply, mulCLM_apply, smul_eq_mul]
      ring
    have hterm2 : HasFDerivAt (fun w ↦ ε * eichlerIntegral g₂ w) ((mulCLM ε).comp L₂) z := by
      have h := (mulCLM ε).hasFDerivAt.comp z hL₂
      have hfn : (⇑(mulCLM ε) ∘ eichlerIntegral g₂) = fun w ↦ ε * eichlerIntegral g₂ w :=
        funext fun w ↦ by simp [Function.comp, mulCLM_apply, mul_comm]
      rwa [hfn] at h
    have hD_fd : HasFDerivAt D
        (((mulCLM (1 / Complex.sqrt (-I * z))).comp (L₁.comp (mulCLM (1 / z ^ 2))) +
            mulCLM (c' * eichlerIntegral g₁ (-1 / z))) +
          (mulCLM ε).comp L₂) z :=
      hprod.add hterm2
    refine (hasDerivAt_of_hasFDerivAt_real hD_fd ?_).differentiableAt.differentiableWithinAt
    set M := ((mulCLM (1 / Complex.sqrt (-I * z))).comp (L₁.comp (mulCLM (1 / z ^ 2))) +
        mulCLM (c' * eichlerIntegral g₁ (-1 / z))) + (mulCLM ε).comp L₂
    suffices hzero : M I - I * M 1 = 0 by exact sub_eq_zero.mp hzero
    have hM_def : M I - I * M 1 =
        (1 / Complex.sqrt (-I * z)) *
          ((L₁.comp (mulCLM (1 / z ^ 2))) I - I * (L₁.comp (mulCLM (1 / z ^ 2))) 1) +
        ε * (L₂ I - I * L₂ 1) := by
      dsimp only [M]
      simp only [add_apply, ContinuousLinearMap.comp_apply, mulCLM_apply]
      ring
    rw [hM_def, crDefect_comp_mul, hCR₁, hCR₂]
    have hstar_im : 0 < (-star z).im := by simp [hz_im]
    have hstar_inv : -star (-1 / z) = -1 / (-star z) := by simp [div_eq_mul_inv]
    rw [hstar_inv, hS hstar_im]
    have hpc := phase_cancel_S hz_im
    have hsq1_ne : (Real.sqrt (2 * (-1 / z).im) : ℂ) ≠ 0 :=
      ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by positivity)).ne'
    have hsq2_ne : (Real.sqrt (2 * z.im) : ℂ) ≠ 0 :=
      ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by positivity)).ne'
    calc (1 / Complex.sqrt (-I * z)) *
          (star (1 / z ^ 2) *
            (-2 * I * (ε * (-I * -star z) ^ ((3 : ℂ) / 2) * g₂ (-star z)) /
              (Real.sqrt (2 * (-1 / z).im) : ℂ))) +
          ε * (-2 * I * g₂ (-star z) / (Real.sqrt (2 * z.im) : ℂ))
        = ((1 / Complex.sqrt (-I * z)) * star (1 / z ^ 2) *
              ((-I * (-star z)) ^ ((3 : ℂ) / 2)) * (Real.sqrt (2 * z.im) : ℂ) /
              (Real.sqrt (2 * (-1 / z).im) : ℂ) + 1) *
            (ε * (-2 * I * g₂ (-star z) / (Real.sqrt (2 * z.im) : ℂ))) := by
          field_simp [hsq1_ne, hsq2_ne]; ring
      _ = 0 := by rw [hpc]; ring
  -- Step 2: R is holomorphic on U
  have hR_diff : DifferentiableOn ℂ R U :=
    (differentiableOn_const ε).mul (differentiableOn_periodIntegralZero hα hg₂_diff hg₂_ray)
  -- Step 3: D (I * y) = R (I * y) for all y > 0
  have himag : ∀ y : ℝ, 0 < y → D (I * (y : ℂ)) = R (I * (y : ℂ)) := by
    intro y hy
    dsimp only [D, R]
    have hIy_im : 0 < (I * (y : ℂ)).im := by simp [hy]
    have hneg_inv : -1 / (I * (y : ℂ)) = I * ((1 / y : ℝ) : ℂ) := by
      have hy0 : (y : ℂ) ≠ 0 := ofReal_ne_zero.mpr hy.ne'
      push_cast; field_simp [hy0, I_ne_zero]; simp [I_sq]
    have hsqy : Complex.sqrt (-I * (I * (y : ℂ))) = (Real.sqrt y : ℂ) := by
      rw [show -I * (I * (y : ℂ)) = (y : ℂ) by linear_combination -(y : ℂ) * I_sq,
        csqrt_ofReal_nonneg hy.le]
    rw [hneg_inv, hsqy, eichlerIntegral_imag_axis g₁ (div_pos one_pos hy),
      eichlerIntegral_imag_axis g₂ hy, periodIntegralZero_imag_axis g₂ hy]
    have himg : (fun t : ℝ ↦ 1 / t) '' Set.Ioo (0 : ℝ) y = Set.Ioi (1 / y) := by
      ext s; simp only [Set.mem_image, Set.mem_Ioo, Set.mem_Ioi]
      constructor
      · rintro ⟨t, ⟨ht0, hty⟩, rfl⟩
        exact one_div_lt_one_div_of_lt ht0 hty
      · intro hs
        have hs0 : 0 < s := (div_pos one_pos hy).trans hs
        refine ⟨1 / s, ⟨div_pos one_pos hs0, ?_⟩, one_div_one_div s⟩
        rw [div_lt_iff₀ hs0, mul_comm, ← div_lt_iff₀ hy]; exact hs
    have hsub : (∫ s in Set.Ioi (1 / y), g₁ (I * (s : ℂ)) / (Real.sqrt (s + 1 / y) : ℂ)) =
        ∫ t in Set.Ioo (0 : ℝ) y,
          (Real.sqrt y : ℂ) * (ε * (g₂ (I * (t : ℂ)) / (Real.sqrt (t + y) : ℂ))) := by
      rw [← himg, MeasureTheory.integral_image_eq_integral_abs_deriv_smul
        (f' := fun t : ℝ ↦ -(1 / t ^ 2)) measurableSet_Ioo
        (fun t ht ↦ by
          have ht0 : t ≠ 0 := (Set.mem_Ioo.mp ht).1.ne'
          have h := (hasDerivAt_inv ht0).hasDerivWithinAt (s := Set.Ioo 0 y)
          simpa [one_div] using h)
        (fun t₁ _ t₂ _ h ↦ by simpa [one_div] using h)]
      refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
      have ht0 : 0 < t := ht.1
      have hIt : I * ((1 / t : ℝ) : ℂ) = -1 / (I * (t : ℂ)) := by
        have ht0c : (t : ℂ) ≠ 0 := ofReal_ne_zero.mpr ht0.ne'
        push_cast; field_simp [ht0c, I_ne_zero]; simp [I_sq]
      have hIt_im : 0 < (I * (t : ℂ)).im := by simp [ht0]
      have hpow : (-I * (I * (t : ℂ))) ^ ((3 : ℂ) / 2) = ((t * Real.sqrt t : ℝ) : ℂ) := by
        have harg : -I * (I * (t : ℂ)) = (t : ℂ) := by linear_combination -(t : ℂ) * I_sq
        rw [harg, cpow_three_halves_eq_mul_csqrt (by simpa using ht0),
          csqrt_ofReal_nonneg ht0.le]; push_cast; rfl
      have hsqrt_id : Real.sqrt (1 / t + 1 / y) =
          Real.sqrt (t + y) / (Real.sqrt t * Real.sqrt y) := by
        rw [show 1 / t + 1 / y = (t + y) / (t * y) by field_simp; ring,
          Real.sqrt_div (by positivity), Real.sqrt_mul ht0.le]
      rw [abs_neg, abs_of_pos (by positivity : 0 < 1 / t ^ 2), Complex.real_smul,
        hIt, hS hIt_im, hpow, hsqrt_id]
      have ht_ne : (t : ℂ) ≠ 0 := ofReal_ne_zero.mpr ht0.ne'
      have hsqt_ne : (Real.sqrt t : ℂ) ≠ 0 := ofReal_ne_zero.mpr (Real.sqrt_pos.mpr ht0).ne'
      have hsqy_ne : (Real.sqrt y : ℂ) ≠ 0 := ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hy).ne'
      have hsqty_ne : (Real.sqrt (t + y) : ℂ) ≠ 0 :=
        ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by positivity)).ne'
      have ht_sq : (Real.sqrt t : ℂ) ^ 2 = (t : ℂ) := by
        rw [← ofReal_pow, Real.sq_sqrt ht0.le]
      push_cast
      have hstep : (1 / (t : ℂ) ^ 2) *
          (ε * ((t : ℂ) * (Real.sqrt t : ℂ)) * g₂ (I * (t : ℂ)) /
            ((Real.sqrt (t + y) : ℂ) / ((Real.sqrt t : ℂ) * (Real.sqrt y : ℂ)))) =
          (Real.sqrt t : ℂ) ^ 2 / (t : ℂ) *
            ((Real.sqrt y : ℂ) * (ε * (g₂ (I * (t : ℂ)) / (Real.sqrt (t + y) : ℂ)))) := by
        field_simp [ht_ne, hsqt_ne, hsqy_ne, hsqty_ne]
      rw [hstep, ht_sq, div_self ht_ne, one_mul]
    rw [hsub, MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul]
    have hsqy_ne : (Real.sqrt y : ℂ) ≠ 0 := ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hy).ne'
    have hsplit : (∫ t in Set.Ioi (0 : ℝ), g₂ (I * (t : ℂ)) / (Real.sqrt (t + y) : ℂ)) =
        (∫ t in Set.Ioo (0 : ℝ) y, g₂ (I * (t : ℂ)) / (Real.sqrt (t + y) : ℂ)) +
          ∫ t in Set.Ioi y, g₂ (I * (t : ℂ)) / (Real.sqrt (t + y) : ℂ) := by
      have hint_all : IntegrableOn
          (fun t : ℝ ↦ g₂ (I * (t : ℂ)) / (Real.sqrt (t + y) : ℂ)) (Set.Ioi (0 : ℝ)) := by
        have h := integrableOn_periodIntegralZero hα hg₂_diff hg₂_ray hIy_im
        refine h.congr_fun (fun t ht ↦ ?_) measurableSet_Ioi
        dsimp only
        have harg : -I * (I * (t : ℂ) + I * (y : ℂ)) = ((t + y : ℝ) : ℂ) := by
          push_cast; linear_combination -((t : ℂ) + (y : ℂ)) * I_sq
        rw [harg, csqrt_ofReal_nonneg (by linarith [Set.mem_Ioi.mp ht])]
      rw [← Set.Ioc_union_Ioi_eq_Ioi hy.le,
        MeasureTheory.setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
          (hint_all.mono_set Set.Ioc_subset_Ioi_self)
          (hint_all.mono_set (Set.Ioi_subset_Ioi hy.le)),
        MeasureTheory.integral_Ioc_eq_integral_Ioo]
    rw [hsplit]
    field_simp [hsqy_ne]
  -- Step 4: Identity Theorem on U
  have hfreq : ∃ᶠ z in 𝓝[≠] I, D z = R z := by
    rw [Filter.frequently_iff]
    intro s hs
    rw [mem_nhdsWithin] at hs
    obtain ⟨t, ht_open, hI_mem, hsub⟩ := hs
    obtain ⟨r, hr_pos, hr_ball⟩ := Metric.isOpen_iff.mp ht_open I hI_mem
    let y : ℝ := 1 + r / 2
    have hy : 0 < y := by positivity
    have hIy_ne : I * (y : ℂ) ≠ I := by
      intro h
      have := congrArg Complex.im h
      simp only [y, mul_im, I_re, I_im, ofReal_re, ofReal_im, mul_zero, one_mul, zero_add] at this
      linarith
    have hIy_ball : I * (y : ℂ) ∈ Metric.ball I r := by
      rw [Metric.mem_ball, dist_eq_norm,
        show I * (y : ℂ) - I = I * (((r / 2 : ℝ) : ℂ)) by dsimp only [y]; push_cast; ring,
        norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
        Real.norm_of_nonneg (half_pos hr_pos).le]
      linarith
    exact ⟨I * (y : ℂ), hsub ⟨hr_ball hIy_ball, hIy_ne⟩, himag y hy⟩
  exact (hD_diff.analyticOnNhd hU_open).eqOn_of_preconnected_of_frequently_eq
    (hR_diff.analyticOnNhd hU_open) hU_conn (by simp [U] : I ∈ U) hfreq hτ

end Papers.arxiv_2510_21157
