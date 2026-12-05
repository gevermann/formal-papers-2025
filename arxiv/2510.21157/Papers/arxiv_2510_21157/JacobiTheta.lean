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

public import Papers.arxiv_2510_21157.Defs
import PaperLib.Analysis.QCalculus.QGauss
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.Analysis.Complex.Sqrt
import TauCeti.Topology.Algebra.InfiniteSum.NatInt

/-!
# Jacobi Theta Series and Zwegers' Rescaled Complex Error Function

Formalization of the analytic properties of Zwegers' Jacobi theta series $\vartheta(z; \tau)$,
Zwegers' rescaled complex error function $E(z)$, and the incomplete gamma complement $\beta(x)$
from Section 2 (`subsec:appell`) and Sections 3–4 of Frank Garvan and Avi Mukhopadhyay,
*Transformation of third order mock theta functions and new $q$-series identities*
(`arXiv:2510.21157`):

- Exponential, nome, principal square-root, and Gaussian decay helpers.
- Jacobi triple product representation, nonvanishing away from $\mathbb{Z}\tau + \mathbb{Z}$,
  quasi-periodicity under $z \mapsto z + 1$ and $z \mapsto z + \tau$, oddness in $z$, modular
  $S$-transformation, and $z = 1/3$ specializations of $\vartheta(z; \tau)$.
- Nonnegativity and exponential upper bound for $\beta(x) = \int_x^\infty u^{-1/2} e^{-\pi u}\,du$,
  together with oddness $E(-z) = -E(z)$ and real-axis representation
  $E(x) = \mathrm{sgn}(x)(1 - \beta(x^2))$ of Zwegers' rescaled error function.

## Main declarations

* `Papers.arxiv_2510_21157.jacobiThetaZwegers_eq_mul_qTheta`,
  `Papers.arxiv_2510_21157.jacobiThetaZwegers_ne_zero`,
  `Papers.arxiv_2510_21157.jacobiThetaZwegers_add_one`,
  `Papers.arxiv_2510_21157.jacobiThetaZwegers_add_tau`,
  `Papers.arxiv_2510_21157.jacobiThetaZwegers_neg`,
  `Papers.arxiv_2510_21157.jacobiThetaZwegers_neg_one_div`,
  `Papers.arxiv_2510_21157.jacobiThetaZwegers_one_third`,
  `Papers.arxiv_2510_21157.jacobiThetaZwegers_one_third_two_mul`.
* `Papers.arxiv_2510_21157.zwegersBeta_nonneg`,
  `Papers.arxiv_2510_21157.zwegersBeta_le_exp_neg_pi_mul`,
  `Papers.arxiv_2510_21157.zwegersErf_neg`, `Papers.arxiv_2510_21157.zwegersErf_real`.

## Source correspondence

Corresponds to Section 2 (`subsec:appell`) and the Jacobi theta specializations in Sections 3–4
of `MockThetaWWatson.tex` (`arXiv:2510.21157`).

## Formalization Notes

None.
-/

public section

open Complex MeasureTheory Filter Asymptotics
open scoped Real ModularForm

namespace Papers.arxiv_2510_21157

/-! ### 1. Exponential, Nome, Square-Root, and Gaussian Helpers -/

/-- The nome $q = e^{2\pi i \tau}$ satisfies $\lVert q \rVert < 1$ when
$\mathrm{Im}(\tau) > 0$. -/
lemma norm_exp_two_pi_I_lt_one {τ : ℂ} (hτ : 0 < τ.im) :
    ‖Complex.exp (2 * π * I * τ)‖ < 1 := by
  rw [Complex.norm_exp, Real.exp_lt_one_iff,
    show (2 * π * I * τ).re = -2 * π * τ.im by simp [mul_assoc]]
  nlinarith [Real.pi_pos]

/-- The upper half-plane is preserved under $\tau \mapsto -1/\tau$. -/
lemma im_neg_one_div_pos {τ : ℂ} (hτ : 0 < τ.im) : 0 < (-1 / τ).im := by
  rw [show (-1 : ℂ) / τ = -(τ⁻¹) by ring, neg_im, Complex.inv_im, neg_div, neg_neg]
  exact div_pos hτ (Complex.normSq_pos.mpr fun h ↦ by simp [h] at hτ)

/-- Periodicity $e^{2\pi i n} = 1$ for $n \in \mathbb{Z}$. -/
private lemma exp_int_mul_two_pi_I (n : ℤ) : Complex.exp ((n : ℂ) * (2 * π * I)) = 1 := by
  rw [Complex.exp_int_mul, Complex.exp_two_pi_mul_I, one_zpow]

/-- Half-periodicity $e^{\pi i n} = (-1)^n$ for $n \in \mathbb{Z}$. -/
private lemma exp_int_mul_pi_I (n : ℤ) : Complex.exp ((n : ℂ) * (π * I)) = (-1 : ℂ) ^ n := by
  rw [Complex.exp_int_mul, Complex.exp_pi_mul_I]

/-- Quarter-turn evaluation $e^{\pi i / 2} = i$. -/
private lemma exp_pi_I_div_two : Complex.exp (π * I / 2) = I := by
  rw [show π * I / 2 = ((π / 2 : ℝ) : ℂ) * I by push_cast; ring, Complex.exp_mul_I]; simp

/-- Infinite product expansion $E(q) = \prod_{n=0}^{\infty} (1 - q^{n+1})$ for
$\lVert q \rVert < 1$. -/
lemma eulerProd_eq_tprod {q : ℂ} (hq : ‖q‖ < 1) :
    eulerProd q = ∏' n : ℕ, (1 - q ^ (n + 1)) := by
  rw [eulerProd_def, TauCeti.qPochhammerInf_def,
    tprod_eq_zero_mul' (f := fun n : ℕ ↦ 1 - q ^ (n + 1))
      ((TauCeti.multipliable_one_sub_pow_mul hq q).congr fun n ↦ by ring)]
  simp only [zero_add, pow_one]
  congr 1

/-- Relation $E(e^{2\pi i \tau}) = e^{-\pi i \tau / 12} \eta(\tau)$ on the upper half-plane. -/
lemma eulerProd_exp_eq_eta {τ : ℂ} (hτ : 0 < τ.im) :
    eulerProd (Complex.exp (2 * π * I * τ)) = Complex.exp (-2 * π * I * τ / 24) * η τ := by
  rw [eulerProd_eq_tprod (norm_exp_two_pi_I_lt_one hτ), TauCeti.ModularForm.eta_eq_exp_mul_tprod,
    ← mul_assoc, ← Complex.exp_add, show -2 * π * I * τ / 24 + 2 * π * I * τ / 24 = 0 by ring,
    Complex.exp_zero, one_mul]

/-- Branch identity $(\sqrt{i})^{-1} \sqrt{\tau} = \sqrt{-i \tau}$ for
$\mathrm{Im}(\tau) > 0$. -/
lemma csqrt_I_inv_mul_csqrt {τ : ℂ} (hτ : 0 < τ.im) :
    (Complex.sqrt I)⁻¹ * Complex.sqrt τ = Complex.sqrt (-I * τ) := by
  set x := (Complex.sqrt I)⁻¹ * Complex.sqrt τ
  set y := Complex.sqrt (-I * τ)
  have hx2 : x ^ 2 = -I * τ := by simp only [x, mul_pow, inv_pow, Complex.sq_sqrt, inv_I]
  rcases mul_eq_zero.mp (by linear_combination hx2 - Complex.sq_sqrt (-I * τ) :
    (x - y) * (x + y) = 0) with h | h
  · exact sub_eq_zero.mp h
  · exfalso
    have hy_re : 0 < y.re := (Complex.sqrt_re_pos_iff (-I * τ)).mpr
      (Complex.mem_slitPlane_iff.mpr (Or.inl (by simpa [mul_comm] using hτ)))
    have hsq2 : ((Real.sqrt 2 : ℂ)) ^ 2 = 2 := by
      rw [← ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
    set w : ℂ := (1 + I) / Real.sqrt 2
    have hw_sq : w ^ 2 = I := by
      dsimp only [w]; rw [div_pow, hsq2]; linear_combination (1 / 2 : ℂ) * I_sq
    have hI_eq : Complex.sqrt I = w := by
      rcases mul_eq_zero.mp (by linear_combination Complex.sq_sqrt I - hw_sq :
        (Complex.sqrt I - w) * (Complex.sqrt I + w) = 0) with h1 | h1
      · exact sub_eq_zero.mp h1
      · exfalso
        have hre : (Complex.sqrt I + w).re = 0 := by rw [h1, zero_re]
        have hw_re : 0 < w.re := by
          dsimp only [w]
          rw [div_ofReal_re, add_re, one_re, I_re, add_zero]
          exact div_pos zero_lt_one (Real.sqrt_pos.mpr (by norm_num))
        linarith [Complex.sqrt_re_nonneg I, show (Complex.sqrt I + w).re =
          (Complex.sqrt I).re + w.re from rfl]
    have hw_inv : w⁻¹ = (1 - I) / Real.sqrt 2 := inv_eq_of_mul_eq_one_right (by
      dsimp only [w]; rw [div_mul_div_comm, ← sq, hsq2]; linear_combination -(1 / 2 : ℂ) * I_sq)
    have hτ_ne : Complex.sqrt τ ≠ 0 := fun hsq0 ↦ by
      have hsq : Complex.sqrt τ ^ 2 = 0 := by rw [hsq0]; ring
      rw [Complex.sq_sqrt] at hsq; simp [hsq] at hτ
    have hτ_pos : 0 < (Complex.sqrt τ).re + (Complex.sqrt τ).im := by
      by_contra hle
      have h1 := Complex.sqrt_re_nonneg τ; have h2 := Complex.sqrt_im_nonneg hτ.le
      exact hτ_ne (Complex.ext (by linarith [zero_re]) (by linarith [zero_im]))
    have hx_re : 0 < x.re := by
      have hx_eq : x.re = ((Complex.sqrt τ).re + (Complex.sqrt τ).im) / Real.sqrt 2 := by
        simp only [x, hI_eq, hw_inv, div_ofReal_re, div_ofReal_im, sub_re, sub_im, one_re,
          one_im, I_re, I_im, mul_re]; ring
      rw [hx_eq]; exact div_pos hτ_pos (Real.sqrt_pos.mpr (by norm_num))
    have hsum_re : (x + y).re = 0 := by rw [h, zero_re]
    simp only [add_re] at hsum_re; linarith

/-- Sixth-root difference $e^{-\pi i / 3} - e^{\pi i / 3} = -i \sqrt{3}$. -/
lemma exp_pi_I_div_three_sub_neg :
    Complex.exp (-π * I / 3) - Complex.exp (π * I / 3) = -I * Real.sqrt 3 := by
  rw [show -π * I / 3 = ((-(π / 3) : ℝ) : ℂ) * I by push_cast; ring,
    show π * I / 3 = ((π / 3 : ℝ) : ℂ) * I by push_cast; ring,
    Complex.exp_mul_I, Complex.exp_mul_I, ← ofReal_cos, ← ofReal_cos, ← ofReal_sin,
    ← ofReal_sin, Real.cos_neg, Real.sin_neg, Real.sin_pi_div_three]
  push_cast; ring

/-- Sixth-root sum $e^{\pi i / 3} + e^{2\pi i / 3} = i \sqrt{3}$. -/
lemma exp_pi_I_div_three_add_two_thirds :
    Complex.exp (π * I / 3) + Complex.exp (2 * π * I / 3) = I * Real.sqrt 3 := by
  rw [show π * I / 3 = ((π / 3 : ℝ) : ℂ) * I by push_cast; ring,
    show 2 * π * I / 3 = ((π - π / 3 : ℝ) : ℂ) * I by push_cast; ring,
    Complex.exp_mul_I, Complex.exp_mul_I, ← ofReal_cos, ← ofReal_cos, ← ofReal_sin,
    ← ofReal_sin, Real.cos_pi_sub, Real.sin_pi_sub, Real.sin_pi_div_three]
  push_cast; ring

/-- Summability over $\mathbb{Z}$ of shifted Gaussian weights $e^{-c (m + \alpha)^2}$ for
$c > 0$. -/
lemma summable_exp_neg_mul_int_add_sq {c : ℝ} (hc : 0 < c) (α : ℝ) :
    Summable fun m : ℤ ↦ Real.exp (-c * ((m : ℝ) + α) ^ 2) := by
  have hgeo : Summable fun n : ℕ ↦ Real.exp (c * (|α| + 1) ^ 2) * (Real.exp (-c)) ^ n :=
    (summable_geometric_of_lt_one (Real.exp_pos _).le
      (Real.exp_lt_one_iff.mpr (by linarith))).mul_left _
  have hub : ∀ u : ℝ, |u| ≤ u ^ 2 + 1 := fun u ↦ by nlinarith [sq_nonneg (|u| - 1), sq_abs u]
  rw [summable_int_iff_summable_nat_and_neg]
  refine ⟨hgeo.of_nonneg_of_le (fun _ ↦ (Real.exp_pos _).le) fun n ↦ ?_,
    hgeo.of_nonneg_of_le (fun _ ↦ (Real.exp_pos _).le) fun n ↦ ?_⟩
  · rw [← Real.exp_nat_mul, ← Real.exp_add, Real.exp_le_exp, Int.cast_natCast]
    have h1 := hub ((n : ℝ) + α)
    have h2 : (n : ℝ) ≤ |(n : ℝ) + α| + |α| := by
      linarith [le_abs_self ((n : ℝ) + α), neg_le_abs α]
    have hsq : (n : ℝ) ≤ ((n : ℝ) + α) ^ 2 + (|α| + 1) ^ 2 := by
      linarith [sq_nonneg |α|, abs_nonneg α]
    have hmul : c * (n : ℝ) ≤ c * (((n : ℝ) + α) ^ 2 + (|α| + 1) ^ 2) :=
      mul_le_mul_of_nonneg_left hsq hc.le
    linarith
  · rw [← Real.exp_nat_mul, ← Real.exp_add, Real.exp_le_exp, Int.cast_neg, Int.cast_natCast]
    have h1 := hub (-(n : ℝ) + α)
    have h2 : (n : ℝ) ≤ |-(n : ℝ) + α| + |α| := by
      linarith [neg_le_abs (-(n : ℝ) + α), le_abs_self α]
    have hsq : (n : ℝ) ≤ (-(n : ℝ) + α) ^ 2 + (|α| + 1) ^ 2 := by
      linarith [sq_nonneg |α|, abs_nonneg α]
    have hmul : c * (n : ℝ) ≤ c * ((-(n : ℝ) + α) ^ 2 + (|α| + 1) ^ 2) :=
      mul_le_mul_of_nonneg_left hsq hc.le
    linarith

/-- Elementary bound $|u| \le r^{-1/2} e^{r u^2 / 2}$ for $r > 0$ and $u \in \mathbb{R}$. -/
lemma abs_add_le_inv_sqrt_mul_exp {r : ℝ} (hr : 0 < r) (u : ℝ) :
    |u| ≤ (1 / Real.sqrt r) * Real.exp ((r / 2) * u ^ 2) := by
  have hsq := Real.add_one_le_exp ((r / 2) * u ^ 2)
  have h2 : (|u| * Real.sqrt r) ^ 2 = 2 * ((r / 2) * u ^ 2) := by
    rw [mul_pow, sq_abs, Real.sq_sqrt hr.le]; ring
  rw [one_div_mul_eq_div, le_div_iff₀ (Real.sqrt_pos.mpr hr)]
  nlinarith [sq_nonneg (|u| * Real.sqrt r - 1)]

/-- Summability over $\mathbb{Z}$ of $|m + \alpha| e^{-c (m + \alpha)^2}$ for $c > 0$. -/
lemma summable_abs_mul_exp_neg_mul_int_add_sq {c : ℝ} (hc : 0 < c) (α : ℝ) :
    Summable fun m : ℤ ↦ |(m : ℝ) + α| * Real.exp (-c * ((m : ℝ) + α) ^ 2) := by
  refine ((summable_exp_neg_mul_int_add_sq (half_pos hc) α).mul_left
    (1 / Real.sqrt c)).of_nonneg_of_le (fun _ ↦ by positivity) fun m ↦ ?_
  calc |(m : ℝ) + α| * Real.exp (-c * ((m : ℝ) + α) ^ 2)
      ≤ ((1 / Real.sqrt c) * Real.exp ((c / 2) * ((m : ℝ) + α) ^ 2)) *
          Real.exp (-c * ((m : ℝ) + α) ^ 2) := by
        gcongr; exact abs_add_le_inv_sqrt_mul_exp hc _
    _ = (1 / Real.sqrt c) * Real.exp (-(c / 2) * ((m : ℝ) + α) ^ 2) := by
        rw [mul_assoc, ← Real.exp_add]; congr 2; ring

/-- Pointwise Gaussian domination of $(x + a) e^{-B x^2 + C x + D}$ for
$\mathrm{Re}(B) > 0$. -/
lemma norm_linear_mul_cexp_quadratic_le (a : ℝ) {B : ℂ} (hB : 0 < B.re) (C D : ℂ) (x : ℝ) :
    ‖((x : ℂ) + a) * Complex.exp (-B * (x : ℂ) ^ 2 + C * (x : ℂ) + D)‖ ≤
      ((1 / Real.sqrt B.re) * Real.exp (D.re + (B.re / 2) * a ^ 2)) *
        ‖Complex.exp (-(B / 2) * (x : ℂ) ^ 2 + (C + B * a) * (x : ℂ))‖ := by
  have hre : (-B * (x : ℂ) ^ 2 + C * (x : ℂ) + D).re + (B.re / 2) * (x + a) ^ 2 =
      (-(B / 2) * (x : ℂ) ^ 2 + (C + B * a) * (x : ℂ)).re + (D.re + (B.re / 2) * a ^ 2) := by
    simp [sq]; ring
  have hexp_eq : Real.exp ((-(B / 2) * (x : ℂ) ^ 2 + (C + B * a) * (x : ℂ)).re +
      (D.re + (B.re / 2) * a ^ 2)) =
      Real.exp (D.re + (B.re / 2) * a ^ 2) *
        Real.exp (-(B / 2) * (x : ℂ) ^ 2 + (C + B * a) * (x : ℂ)).re := by
    rw [Real.exp_add, mul_comm]
  rw [norm_mul, Complex.norm_exp, ← ofReal_add, Complex.norm_real, Real.norm_eq_abs,
    Complex.norm_exp]
  calc |x + a| * Real.exp (-B * (x : ℂ) ^ 2 + C * (x : ℂ) + D).re
      ≤ ((1 / Real.sqrt B.re) * Real.exp ((B.re / 2) * (x + a) ^ 2)) *
          Real.exp (-B * (x : ℂ) ^ 2 + C * (x : ℂ) + D).re := by
        gcongr; exact abs_add_le_inv_sqrt_mul_exp hB (x + a)
    _ = (1 / Real.sqrt B.re) *
          Real.exp ((-B * (x : ℂ) ^ 2 + C * (x : ℂ) + D).re + (B.re / 2) * (x + a) ^ 2) := by
        rw [mul_assoc, ← Real.exp_add, add_comm ((B.re / 2) * (x + a) ^ 2)]
    _ = ((1 / Real.sqrt B.re) * Real.exp (D.re + (B.re / 2) * a ^ 2)) *
          Real.exp (-(B / 2) * (x : ℂ) ^ 2 + (C + B * a) * (x : ℂ)).re := by
        rw [hre, hexp_eq, mul_assoc]
  exact le_rfl

/-- Lebesgue integrability on $\mathbb{R}$ of $x \mapsto (x + a) e^{-B x^2 + C x + D}$ for
$\mathrm{Re}(B) > 0$. -/
lemma integrable_linear_mul_cexp_quadratic (a : ℝ) {B : ℂ} (hB : 0 < B.re) (C D : ℂ) :
    Integrable (fun x : ℝ ↦ ((x : ℂ) + a) * Complex.exp (-B * (x : ℂ) ^ 2 + C * (x : ℂ) + D)) := by
  have hB2 : 0 < (B / 2).re := by simp [hB]
  refine ((integrable_cexp_quadratic hB2 (C + B * a) 0).norm.const_mul
    ((1 / Real.sqrt B.re) * Real.exp (D.re + (B.re / 2) * a ^ 2))).mono' (by fun_prop)
    (ae_of_all _ fun x ↦ ?_)
  simpa only [add_zero] using norm_linear_mul_cexp_quadratic_le a hB C D x

/-- Rapid cocompact decay $(x + a) e^{-B x^2 + C x + D} = O(|x|^{-2})$ for
$\mathrm{Re}(B) > 0$. -/
lemma isBigO_linear_mul_cexp_quadratic (a : ℝ) {B : ℂ} (hB : 0 < B.re) (C D : ℂ) :
    (fun x : ℝ ↦ ((x : ℂ) + a) * Complex.exp (-B * (x : ℂ) ^ 2 + C * (x : ℂ) + D))
      =O[cocompact ℝ] (fun x : ℝ ↦ |x| ^ (-2 : ℝ)) :=
  (IsBigO.of_bound ((1 / Real.sqrt B.re) * Real.exp (D.re + (B.re / 2) * a ^ 2))
    (Eventually.of_forall fun x ↦ norm_linear_mul_cexp_quadratic_le a hB C D x)).trans_isLittleO
    (cexp_neg_quadratic_isLittleO_abs_rpow_cocompact
      (show (-(B / 2)).re < 0 by simp [hB]) (C + B * a) (-2)) |>.isBigO

/-! ### 2. Jacobi's Theta Series $\vartheta(z; \tau)$ -/

/-- Jacobi triple product representation of Zwegers' theta series $\vartheta(z; \tau)$ for
$\tau \in \mathbb{H}$. -/
theorem jacobiThetaZwegers_eq_mul_qTheta (z : ℂ) {τ : ℂ} (hτ : 0 < τ.im) :
    jacobiThetaZwegers z τ =
      -I * Complex.exp (π * I * τ / 4 - π * I * z) *
        eulerProd (Complex.exp (2 * π * I * τ)) *
        TauCeti.qTheta (Complex.exp (2 * π * I * τ)) (Complex.exp (2 * π * I * z)) := by
  set q := Complex.exp (2 * π * I * τ)
  set ζ := Complex.exp (2 * π * I * z)
  have hq : ‖q‖ < 1 := norm_exp_two_pi_I_lt_one hτ
  have hζ : ζ ≠ 0 := Complex.exp_ne_zero _
  have hjtp : TauCeti.qPochhammerInf q q * TauCeti.qPochhammerInf ζ q *
      TauCeti.qPochhammerInf (q / ζ) q =
      ∑' n : ℤ, (-1 : ℂ) ^ n * q ^ (n * (n - 1) / 2) * ζ ^ n :=
    (QCalculus.tsum_jacobi_triple_product hq hζ).symm
  rw [eulerProd_def, TauCeti.qTheta_eq_qPochhammerInf_mul hq ζ, ← div_eq_mul_inv,
    mul_assoc (-I * Complex.exp (π * I * τ / 4 - π * I * z)),
    ← mul_assoc (TauCeti.qPochhammerInf q q),
    hjtp, ← (Equiv.addRight (1 : ℤ)).tsum_eq, ← tsum_mul_left, jacobiThetaZwegers_def]
  refine tsum_congr fun n ↦ ?_
  simp only [Equiv.coe_addRight]
  obtain ⟨k, hk⟩ := (Int.even_mul_succ_self n).two_dvd
  have hdiv : ((n + 1) * (n + 1 - 1)) / 2 = k := by
    have : (n + 1) * (n + 1 - 1) = 2 * k := by linear_combination hk
    omega
  have hpow_q : q ^ (((n + 1 : ℤ) * ((n + 1 : ℤ) - 1)) / 2) =
      Complex.exp (((n * (n + 1) : ℤ) : ℂ) * (π * I * τ)) := by
    rw [hdiv, ← Complex.exp_int_mul, hk]; congr 1; push_cast; ring
  have hpow_ζ : ζ ^ (n + 1 : ℤ) = Complex.exp (((n + 1 : ℤ) : ℂ) * (2 * π * I * z)) := by
    rw [← Complex.exp_int_mul]
  have hsign : (-1 : ℂ) ^ (n + 1 : ℤ) = -Complex.exp ((n : ℂ) * (π * I)) := by
    rw [zpow_add₀ (by norm_num), zpow_one, exp_int_mul_pi_I]; ring
  have hI : I = Complex.exp (π * I / 2) := exp_pi_I_div_two.symm
  rw [hpow_q, hpow_ζ, hsign,
    show -I * Complex.exp (π * I * τ / 4 - π * I * z) *
        (-Complex.exp ((n : ℂ) * (π * I)) *
          Complex.exp (((n * (n + 1) : ℤ) : ℂ) * (π * I * τ)) *
          Complex.exp (((n + 1 : ℤ) : ℂ) * (2 * π * I * z))) =
      Complex.exp (π * I / 2) * (Complex.exp (π * I * τ / 4 - π * I * z) *
        Complex.exp ((n : ℂ) * (π * I)) *
        Complex.exp (((n * (n + 1) : ℤ) : ℂ) * (π * I * τ)) *
        Complex.exp (((n + 1 : ℤ) : ℂ) * (2 * π * I * z))) by rw [← hI]; ring,
    ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
  congr 1; push_cast; ring

/-- Nonvanishing of $\vartheta(z; \tau)$ for $\tau \in \mathbb{H}$ and
$z \notin \mathbb{Z}\tau + \mathbb{Z}$. -/
theorem jacobiThetaZwegers_ne_zero {z τ : ℂ} (hτ : 0 < τ.im)
    (hz : ∀ m n : ℤ, z ≠ m * τ + n) : jacobiThetaZwegers z τ ≠ 0 := by
  rw [jacobiThetaZwegers_eq_mul_qTheta z hτ]
  have hq := norm_exp_two_pi_I_lt_one hτ
  have heul : eulerProd (Complex.exp (2 * π * I * τ)) ≠ 0 := by
    rw [eulerProd_def]; exact TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hq
  refine mul_ne_zero (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr I_ne_zero)
    (Complex.exp_ne_zero _)) heul) (TauCeti.qTheta_ne_zero hq fun m hm ↦ ?_)
  rw [← Complex.exp_int_mul] at hm
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp hm
  have h2pi : (2 : ℂ) * π * I ≠ 0 := by simp [Real.pi_ne_zero, I_ne_zero]
  refine hz m n (mul_left_cancel₀ h2pi ?_)
  linear_combination hn

/-- Quasi-periodicity of $\vartheta(z; \tau)$ under $z \mapsto z + 1$. -/
theorem jacobiThetaZwegers_add_one (z τ : ℂ) :
    jacobiThetaZwegers (z + 1) τ = -jacobiThetaZwegers z τ := by
  rw [jacobiThetaZwegers_def, jacobiThetaZwegers_def, ← tsum_neg]
  refine tsum_congr fun n ↦ ?_
  have hexp : π * I * ((n : ℂ) + 1 / 2) ^ 2 * τ +
      2 * π * I * ((n : ℂ) + 1 / 2) * (z + 1 + 1 / 2) =
      (π * I * ((n : ℂ) + 1 / 2) ^ 2 * τ + 2 * π * I * ((n : ℂ) + 1 / 2) * (z + 1 / 2)) +
        (n : ℂ) * (2 * π * I) + π * I := by ring
  rw [hexp, Complex.exp_add, Complex.exp_add, exp_int_mul_two_pi_I, Complex.exp_pi_mul_I]; ring

/-- Quasi-periodicity of $\vartheta(z; \tau)$ under $z \mapsto z + \tau$. -/
theorem jacobiThetaZwegers_add_tau (z τ : ℂ) :
    jacobiThetaZwegers (z + τ) τ =
      -Complex.exp (-π * I * τ - 2 * π * I * z) * jacobiThetaZwegers z τ := by
  rw [jacobiThetaZwegers_def, jacobiThetaZwegers_def, ← (Equiv.addRight (-1 : ℤ)).tsum_eq,
    ← tsum_mul_left]
  refine tsum_congr fun n ↦ ?_
  simp only [Equiv.coe_addRight]
  have hexp : (-π * I * τ - 2 * π * I * z) +
      (π * I * ((n : ℂ) + 1 / 2) ^ 2 * τ +
        2 * π * I * ((n : ℂ) + 1 / 2) * (z + 1 / 2)) =
      (π * I * (((n + -1 : ℤ) : ℂ) + 1 / 2) ^ 2 * τ +
        2 * π * I * (((n + -1 : ℤ) : ℂ) + 1 / 2) * (z + τ + 1 / 2)) + π * I := by push_cast; ring
  rw [neg_mul, ← Complex.exp_add (-π * I * τ - 2 * π * I * z), hexp,
    Complex.exp_add _ (π * I), Complex.exp_add, Complex.exp_pi_mul_I]; ring

/-- Oddness of $\vartheta(z; \tau)$ in $z$: $\vartheta(-z; \tau) = -\vartheta(z; \tau)$. -/
theorem jacobiThetaZwegers_neg (z τ : ℂ) :
    jacobiThetaZwegers (-z) τ = -jacobiThetaZwegers z τ := by
  rw [jacobiThetaZwegers_def, jacobiThetaZwegers_def, ← tsum_neg,
    ← ((Equiv.neg ℤ).trans (Equiv.addRight (-1 : ℤ))).tsum_eq]
  refine tsum_congr fun n ↦ ?_
  simp only [Equiv.trans_apply, Equiv.neg_apply, Equiv.coe_addRight]
  have hexp : π * I * (((-n + -1 : ℤ) : ℂ) + 1 / 2) ^ 2 * τ +
      2 * π * I * (((-n + -1 : ℤ) : ℂ) + 1 / 2) * (-z + 1 / 2) =
      (π * I * ((n : ℂ) + 1 / 2) ^ 2 * τ +
        2 * π * I * ((n : ℂ) + 1 / 2) * (z + 1 / 2)) + ((-n : ℤ) : ℂ) * (2 * π * I) - π * I := by
    push_cast; ring
  rw [hexp, sub_eq_add_neg, Complex.exp_add, Complex.exp_add, exp_int_mul_two_pi_I,
    Complex.exp_neg_pi_mul_I]; ring

/-- Modular $S$-transformation $\vartheta(z/\tau; -1/\tau) =
-i \sqrt{-i\tau} e^{\pi i z^2/\tau} \vartheta(z; \tau)$ for $\tau \in \mathbb{H}$. -/
theorem jacobiThetaZwegers_neg_one_div (z : ℂ) {τ : ℂ} (hτ : 0 < τ.im) :
    jacobiThetaZwegers (z / τ) (-1 / τ) =
      -I * Complex.sqrt (-I * τ) * Complex.exp (π * I * z ^ 2 / τ) * jacobiThetaZwegers z τ := by
  have hτ₀ : τ ≠ 0 := fun h ↦ by simp [h] at hτ
  have hinv := im_neg_one_div_pos hτ
  have heta := _root_.ModularForm.eta_comp_eq_csqrt_I_inv hτ
  dsimp only [Function.comp_apply] at heta
  rw [jacobiThetaZwegers_eq_mul_qTheta (z / τ) hinv, jacobiThetaZwegers_eq_mul_qTheta z hτ,
    eulerProd_exp_eq_eta hinv, eulerProd_exp_eq_eta hτ, heta, TauCeti.qTheta_exp_neg_one_div hτ z]
  have hexp : (π * I * (-1 / τ) / 4 - π * I * (z / τ)) + (-2 * π * I * (-1 / τ) / 24) +
      π * I * ((z ^ 2 + z + 1 / 6) / τ + τ / 6 - z) =
      (π * I * z ^ 2 / τ) + (π * I * τ / 4 - π * I * z) + (-2 * π * I * τ / 24) := by
    field_simp; ring
  calc -I * Complex.exp (π * I * (-1 / τ) / 4 - π * I * (z / τ)) *
        (Complex.exp (-2 * π * I * (-1 / τ) / 24) *
          ((Complex.sqrt I)⁻¹ * (Complex.sqrt τ * η τ))) *
        (-I * Complex.exp (π * I * ((z ^ 2 + z + 1 / 6) / τ + τ / 6 - z)) *
          TauCeti.qTheta (Complex.exp (2 * π * I * τ)) (Complex.exp (2 * π * I * z)))
      = (-I * -I) * ((Complex.sqrt I)⁻¹ * Complex.sqrt τ) *
          (Complex.exp (π * I * (-1 / τ) / 4 - π * I * (z / τ)) *
            Complex.exp (-2 * π * I * (-1 / τ) / 24) *
            Complex.exp (π * I * ((z ^ 2 + z + 1 / 6) / τ + τ / 6 - z))) *
          η τ *
            TauCeti.qTheta (Complex.exp (2 * π * I * τ)) (Complex.exp (2 * π * I * z)) := by ring
    _ = (-I * -I) * Complex.sqrt (-I * τ) *
          (Complex.exp (π * I * z ^ 2 / τ) * Complex.exp (π * I * τ / 4 - π * I * z) *
            Complex.exp (-2 * π * I * τ / 24)) *
          η τ *
            TauCeti.qTheta (Complex.exp (2 * π * I * τ)) (Complex.exp (2 * π * I * z)) := by
        rw [csqrt_I_inv_mul_csqrt hτ, ← Complex.exp_add, ← Complex.exp_add, hexp,
          Complex.exp_add, Complex.exp_add]
    _ = _ := by ring

/-- Specialization $\vartheta(1/3; \tau) = -\sqrt{3} e^{\pi i \tau / 4} E(e^{6\pi i \tau})$ for
$\tau \in \mathbb{H}$. -/
theorem jacobiThetaZwegers_one_third {τ : ℂ} (hτ : 0 < τ.im) :
    jacobiThetaZwegers (1 / 3) τ =
      -Real.sqrt 3 * Complex.exp (π * I * τ / 4) * eulerProd (Complex.exp (6 * π * I * τ)) := by
  have hω_ne : Complex.exp (2 * π * I * (1 / 3 : ℂ)) ≠ 1 := fun h1 ↦ by
    have hre := congrArg Complex.re h1
    rw [show 2 * π * I * (1 / 3 : ℂ) = ((2 * π / 3 : ℝ) : ℂ) * I by push_cast; ring,
      Complex.exp_mul_I, ← ofReal_cos, ← ofReal_sin] at hre
    simp only [add_re, mul_re, I_re, mul_zero, I_im, mul_one, one_re, ofReal_re, ofReal_im] at hre
    rw [show (2 * π / 3 : ℝ) = π - π / 3 by ring, Real.cos_pi_sub, Real.cos_pi_div_three] at hre
    linarith
  set q := Complex.exp (2 * π * I * τ)
  set ω := Complex.exp (2 * π * I * (1 / 3 : ℂ))
  have hq : ‖q‖ < 1 := norm_exp_two_pi_I_lt_one hτ
  have hq3 : ‖q ^ 3‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  have hω3 : ω ^ 3 = 1 := by
    rw [← Complex.exp_nat_mul]; push_cast
    rw [show (3 : ℂ) * (2 * π * I * (1 / 3 : ℂ)) = 2 * π * I by ring, Complex.exp_two_pi_mul_I]
  have hω : ω ^ 2 + ω + 1 = 0 :=
    (mul_eq_zero.mp (by linear_combination hω3 : (ω - 1) * (ω ^ 2 + ω + 1) = 0)).resolve_left
      (sub_ne_zero.mpr hω_ne)
  have hprod := TauCeti.qTheta_mul_tprod_of_sq_add_add_one_eq_zero hq hω
  rw [← eulerProd_eq_tprod hq, ← eulerProd_eq_tprod hq3, mul_comm (TauCeti.qTheta q ω)] at hprod
  rw [jacobiThetaZwegers_eq_mul_qTheta (1 / 3) hτ]
  change -I * Complex.exp (π * I * τ / 4 - π * I * (1 / 3 : ℂ)) *
    eulerProd q * TauCeti.qTheta q ω = _
  rw [mul_assoc (-I * Complex.exp _), hprod, ← mul_assoc,
    show q ^ 3 = Complex.exp (6 * π * I * τ) by
      rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring]
  congr 1
  have hconst : -I * Complex.exp (π * I * τ / 4 - π * I * (1 / 3 : ℂ)) * (1 - ω) =
      Complex.exp (π * I * τ / 4) *
        (-I * (Complex.exp (-π * I / 3) - Complex.exp (π * I / 3))) := by
    have hexp1 : Complex.exp (π * I * τ / 4 - π * I * (1 / 3 : ℂ)) =
        Complex.exp (π * I * τ / 4) * Complex.exp (-π * I / 3) := by
      rw [← Complex.exp_add]; congr 1; ring
    have hexp2 : Complex.exp (-π * I / 3) * ω = Complex.exp (π * I / 3) := by
      dsimp only [ω]; rw [← Complex.exp_add]; congr 1; ring
    rw [hexp1, mul_sub, mul_one]
    linear_combination (I * Complex.exp (π * I * τ / 4)) * hexp2
  rw [hconst, exp_pi_I_div_three_sub_neg]; ring_nf; simp [mul_comm]

/-- Specialization $\vartheta(1/3; 2\tau) = -\sqrt{3} e^{\pi i \tau / 2} E(e^{12\pi i \tau})$ for
$\tau \in \mathbb{H}$. -/
theorem jacobiThetaZwegers_one_third_two_mul {τ : ℂ} (hτ : 0 < τ.im) :
    jacobiThetaZwegers (1 / 3) (2 * τ) =
      -Real.sqrt 3 * Complex.exp (π * I * τ / 2) * eulerProd (Complex.exp (12 * π * I * τ)) := by
  rw [jacobiThetaZwegers_one_third (by simp [hτ] : 0 < (2 * τ).im)]
  congr 2 <;> · congr 1; ring

/-! ### 3. Zwegers' Rescaled Error Function $E(z)$ and Incomplete Gamma $\beta(x)$ -/

/-- Oddness of Zwegers' rescaled error function $E(-z) = -E(z)$. -/
theorem zwegersErf_neg (z : ℂ) : zwegersErf (-z) = -zwegersErf z := by
  rw [zwegersErf_def, zwegersErf_def, ← tsum_neg]
  refine tsum_congr fun n ↦ ?_
  rw [neg_pow z, Odd.neg_one_pow ⟨n, rfl⟩]; ring

/-- Nonnegativity $\beta(x) \ge 0$ of the incomplete gamma integral for $x \ge 0$. -/
lemma zwegersBeta_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ zwegersBeta x := by
  rw [zwegersBeta_def]
  exact setIntegral_nonneg measurableSet_Ioi fun _ hu ↦ by have := hx.trans_lt hu; positivity

private lemma zwegersBeta_sq_eq_two_mul_integral {x : ℝ} (hx : 0 ≤ x) :
    zwegersBeta (x ^ 2) = 2 * ∫ t in Set.Ioi x, Real.exp (-π * t ^ 2) := by
  rw [zwegersBeta_def]
  have himg : (fun t : ℝ ↦ t ^ 2) '' Set.Ioi x = Set.Ioi (x ^ 2) := by
    ext u; simp only [Set.mem_image, Set.mem_Ioi]
    refine ⟨by rintro ⟨t, ht, rfl⟩; exact sq_lt_sq.mpr (by
      rw [abs_of_nonneg hx, abs_of_pos (hx.trans_lt ht)]; exact ht),
      fun hu ↦ ⟨Real.sqrt u, by rw [← Real.sqrt_sq hx]; exact Real.sqrt_lt_sqrt (sq_nonneg x) hu,
        Real.sq_sqrt ((sq_nonneg x).trans hu.le)⟩⟩
  rw [← himg, MeasureTheory.integral_image_eq_integral_abs_deriv_smul (f' := fun t ↦ 2 * t)
    measurableSet_Ioi (fun t _ ↦ ((hasDerivAt_pow 2 t).congr_deriv (by simp)).hasDerivWithinAt)
    (fun a ha b hb hab ↦ by have := hx.trans_lt ha; have := hx.trans_lt hb; nlinarith),
    ← MeasureTheory.integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
  have ht0 : 0 < t := hx.trans_lt ht
  simp only [smul_eq_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos ht0]
  rw [← Real.rpow_two, ← Real.rpow_mul ht0.le, show (2 : ℝ) * -(1 / 2 : ℝ) = -1 by norm_num,
    Real.rpow_neg_one]
  field_simp

private lemma zwegersBeta_zero : zwegersBeta 0 = 1 := by
  have h0 := zwegersBeta_sq_eq_two_mul_integral le_rfl
  rw [sq, zero_mul] at h0
  rw [h0, integral_gaussian_Ioi π, div_self Real.pi_ne_zero, Real.sqrt_one]
  norm_num

/-- Exponential tail bound $\beta(w) \le e^{-\pi w}$ for $w \ge 0$. -/
lemma zwegersBeta_le_exp_neg_pi_mul {w : ℝ} (hw : 0 ≤ w) :
    zwegersBeta w ≤ Real.exp (-π * w) := by
  rcases hw.eq_or_lt with rfl | hw'
  · simp [zwegersBeta_zero]
  · rw [zwegersBeta_def]
    have himg : (fun t : ℝ ↦ t + w) '' Set.Ioi 0 = Set.Ioi w := by
      ext u; simp only [Set.mem_image, Set.mem_Ioi]
      exact ⟨by rintro ⟨t, _, rfl⟩; linarith, fun hu ↦ ⟨u - w, by linarith, sub_add_cancel u w⟩⟩
    rw [← himg, MeasureTheory.integral_image_eq_integral_abs_deriv_smul (f' := fun _ ↦ 1)
      measurableSet_Ioi (fun t _ ↦ ((hasDerivAt_id' t).add_const w).hasDerivWithinAt)
      (fun _ _ _ _ h ↦ add_right_cancel h)]
    have hrew : (∫ t in Set.Ioi (0 : ℝ), |(1 : ℝ)| •
        ((t + w) ^ (-(1 / 2 : ℝ)) * Real.exp (-π * (t + w)))) =
        Real.exp (-π * w) *
          ∫ t in Set.Ioi (0 : ℝ), (t + w) ^ (-(1 / 2 : ℝ)) * Real.exp (-π * t) := by
      rw [← MeasureTheory.integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
      simp only [abs_one, one_smul]
      rw [show -π * (t + w) = -π * w + -π * t by ring, Real.exp_add]; ring
    rw [hrew]
    have hcont : ContinuousOn (fun t : ℝ ↦ (t + w) ^ (-(1 / 2 : ℝ))) (Set.Ioi 0) :=
      fun t (ht : 0 < t) ↦
        (ContinuousAt.rpow_const (continuousAt_id.add continuousAt_const)
          (Or.inl (by dsimp only [Pi.add_apply, id_eq]; linarith))).continuousWithinAt
    have hint1 : IntegrableOn (fun t : ℝ ↦ (t + w) ^ (-(1 / 2 : ℝ)) * Real.exp (-π * t))
        (Set.Ioi 0) :=
      ((integrableOn_exp_mul_Ioi (by linarith [Real.pi_pos] : -π < 0) 0).const_mul
        (w ^ (-(1 / 2 : ℝ)))).mono'
        (AEStronglyMeasurable.mul (hcont.aestronglyMeasurable measurableSet_Ioi)
          (by fun_prop))
        (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
            have ht0 : 0 < t := ht
            rw [Real.norm_of_nonneg (by positivity)]
            exact mul_le_mul_of_nonneg_right
              (Real.rpow_le_rpow_of_nonpos hw' (by linarith) (by norm_num))
              (Real.exp_pos _).le)
    have hint2 : IntegrableOn (fun t : ℝ ↦ t ^ (-(1 / 2 : ℝ)) * Real.exp (-π * t)) (Set.Ioi 0) := by
      by_contra hnot
      have h0 := zwegersBeta_zero
      rw [zwegersBeta_def, MeasureTheory.integral_undef hnot] at h0; norm_num at h0
    have hmono : (∫ t in Set.Ioi (0 : ℝ), (t + w) ^ (-(1 / 2 : ℝ)) * Real.exp (-π * t)) ≤
        ∫ t in Set.Ioi (0 : ℝ), t ^ (-(1 / 2 : ℝ)) * Real.exp (-π * t) :=
      setIntegral_mono_on hint1 hint2 measurableSet_Ioi fun t ht ↦
        mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow_of_nonpos ht (by linarith) (by norm_num))
          (Real.exp_pos _).le
    rw [← zwegersBeta_def, zwegersBeta_zero] at hmono; nlinarith [Real.exp_pos (-π * w)]

private lemma two_mul_intervalIntegral_exp_eq_tsum (x : ℝ) :
    2 * (∫ t in (0 : ℝ)..x, Real.exp (-π * t ^ 2)) =
      ∑' n : ℕ, (-π) ^ n * x ^ (2 * n + 1) / ((n.factorial : ℝ) * ((n : ℝ) + 1 / 2)) := by
  let F : ℕ → ℝ → ℝ := fun n t ↦ ((-π) ^ n / (n.factorial : ℝ)) * t ^ (2 * n)
  let M : ℝ := max |x| 1
  have hM : 0 ≤ M := le_trans (abs_nonneg x) (le_max_left _ _)
  have hsum_int : HasSum (fun n : ℕ ↦ ∫ t in (0 : ℝ)..x, F n t)
      (∫ t in (0 : ℝ)..x, Real.exp (-π * t ^ 2)) := by
    refine intervalIntegral.hasSum_integral_of_dominated_convergence
      (fun n _ ↦ (π * M ^ 2) ^ n / (n.factorial : ℝ))
      (fun n ↦ (by fun_prop : Continuous (F n)).aestronglyMeasurable)
      (fun n ↦ ae_of_all _ fun t ht ↦ ?_)
      (ae_of_all _ fun _ _ ↦ Real.summable_pow_div_factorial (π * M ^ 2))
      intervalIntegrable_const (ae_of_all _ fun t _ ↦ ?_)
    · have ht_abs : |t| ≤ M := by
        rcases Set.mem_uIcc.mp (Set.uIoc_subset_uIcc ht) with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact (abs_le.mpr ⟨by linarith [abs_nonneg x], h2.trans (le_abs_self x)⟩).trans
            (le_max_left _ _)
        · exact (abs_le.mpr ⟨(neg_abs_le x).trans h1, h2.trans (abs_nonneg x)⟩).trans
            (le_max_left _ _)
      dsimp only [F]
      rw [Real.norm_eq_abs, abs_mul, abs_div, abs_pow, abs_neg, abs_of_pos Real.pi_pos,
        Nat.abs_cast, abs_pow, pow_mul, mul_pow, div_mul_eq_mul_div]
      gcongr
    · rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div (𝔸 := ℝ)]
      exact (Real.summable_pow_div_factorial (-π * t ^ 2)).hasSum.congr_fun fun n ↦ by
        dsimp only [F]; rw [mul_pow, ← pow_mul]; ring
  rw [← hsum_int.tsum_eq, ← tsum_mul_left]
  refine tsum_congr fun n ↦ ?_
  dsimp only [F]
  rw [intervalIntegral.integral_const_mul, integral_pow, zero_pow (Nat.succ_ne_zero _), sub_zero]
  push_cast; field_simp

/-- Real-axis incomplete gamma representation $E(x) = \mathrm{sgn}(x)(1 - \beta(x^2))$ for
$x \in \mathbb{R}$. -/
theorem zwegersErf_real (x : ℝ) :
    zwegersErf x =
      (if 0 < x then (1 : ℂ) else if x < 0 then -1 else 0) * (1 - zwegersBeta (x ^ 2)) := by
  have hnonneg : ∀ y : ℝ, 0 ≤ y → zwegersErf y = (1 - zwegersBeta (y ^ 2) : ℝ) := by
    intro y hy; rw [zwegersErf_def]
    have hint_all := (integrable_exp_neg_mul_sq Real.pi_pos).integrableOn (s := Set.Ioi 0)
    have hadd := setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
      (hint_all.mono_set Set.Ioc_subset_Ioi_self) (hint_all.mono_set (Set.Ioi_subset_Ioi hy))
    rw [Set.Ioc_union_Ioi_eq_Ioi hy, ← intervalIntegral.integral_of_le hy] at hadd
    have h0 := zwegersBeta_sq_eq_two_mul_integral le_rfl
    rw [sq, zero_mul, zwegersBeta_zero] at h0
    have hreal : ∑' n : ℕ, (-π) ^ n * y ^ (2 * n + 1) / ((n.factorial : ℝ) * ((n : ℝ) + 1 / 2)) =
        1 - zwegersBeta (y ^ 2) := by
      rw [zwegersBeta_sq_eq_two_mul_integral hy, ← two_mul_intervalIntegral_exp_eq_tsum y]; linarith
    rw [← hreal, ofReal_tsum]; exact tsum_congr fun n ↦ by push_cast; rfl
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · simp only [not_lt.mpr hx.le, hx, ↓reduceIte]
    have hneg := zwegersErf_neg (-x); rw [neg_neg] at hneg
    have hpos := hnonneg (-x) (by linarith); rw [ofReal_neg, neg_sq] at hpos
    push_cast at hpos ⊢; linear_combination hneg - hpos
  · simp [zwegersErf_def]
  · simp only [hx, ↓reduceIte, one_mul]; exact mod_cast hnonneg x hx.le

end Papers.arxiv_2510_21157
