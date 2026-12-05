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

public import Papers.arxiv_2510_21157.JacobiTheta
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.Topology.Algebra.InfiniteSum.NatInt

/-!
# Zwegers' Correction $R(u; \tau)$, Unary Theta Series, and Eichler Integrals

Formalization of Section 2 (`propo:Rellprops`, `propo:gabprops`, `thm:gabints`, `lem:Rext`) and the
unary-theta specializations from Sections 3–4 of Frank Garvan and Avi Mukhopadhyay,
*Transformation of third order mock theta functions and new $q$-series identities*
(`arXiv:2510.21157`):

- Elliptic transformation laws of Zwegers' non-holomorphic correction $R(u; \tau)$
  (Proposition 2.1).
- Summability, elliptic transformation laws, and modular $S$-transformation of the weight-$3/2$
  unary theta functions $g_{a,b}(\tau)$ via Poisson summation (Proposition 2.3), together with
  specializations to $g_0, g_1, g_2$ at $3z$ and $z/3$.
- Non-holomorphic Eichler period integral representation of $R(a\tau - b; \tau)$ for
  $a \in (-1/2, 1/2)$ (Theorem 2.4) and its boundary extension at $a = -1/2$ (Lemma 2.5).

## Main declarations

* `Papers.arxiv_2510_21157.zwegersR_add_one`, `Papers.arxiv_2510_21157.zwegersR_add_tau`,
  `Papers.arxiv_2510_21157.zwegersR_neg`.
* `Papers.arxiv_2510_21157.summable_unaryTheta_term`,
  `Papers.arxiv_2510_21157.unaryTheta_add_one_left`,
  `Papers.arxiv_2510_21157.unaryTheta_add_one_right`,
  `Papers.arxiv_2510_21157.unaryTheta_neg`,
  `Papers.arxiv_2510_21157.unaryTheta_add_one_tau`,
  `Papers.arxiv_2510_21157.unaryTheta_neg_inv_tau`.
* `Papers.arxiv_2510_21157.g0_eq_unaryTheta`, `Papers.arxiv_2510_21157.g1_eq_unaryTheta`,
  `Papers.arxiv_2510_21157.g2_eq_unaryTheta`,
  `Papers.arxiv_2510_21157.unaryTheta_zero_two_thirds_div_three`,
  `Papers.arxiv_2510_21157.unaryTheta_zero_one_sixth_div_three`,
  `Papers.arxiv_2510_21157.unaryTheta_half_two_thirds_div_three`.
* `Papers.arxiv_2510_21157.eichlerIntegral_comp_three_mul`,
  `Papers.arxiv_2510_21157.eichlerIntegral_comp_div_three`,
  `Papers.arxiv_2510_21157.eichlerIntegral_unaryTheta_half_add`,
  `Papers.arxiv_2510_21157.zwegersR_neg_half_div_two_sub`.

## Source correspondence

Corresponds to Section 2 (`propo:Rellprops`, `propo:gabprops`, `thm:gabints`, `lem:Rext`) and
the unary-theta specializations in Sections 3–4 of
`MockThetaWWatson.tex` (`arXiv:2510.21157`).

## Formalization Notes

Theorem 2.4 (`thm:gabints`, line 408) prints $\sqrt{i(z+\tau)}$ instead of $\sqrt{-i(z+\tau)}$
in the denominator. `eichlerIntegral_unaryTheta_half_add` proves the repaired identity with
$\sqrt{-i(z+\tau)}$, and `gabints_sqrt_i_unrepaired_false` in `MainTheorem.lean` refutes the
printed denominator at $\tau = i$, $a = 0$, $b = -1/4$.
-/

public section

open Complex MeasureTheory Filter Asymptotics
open scoped Real FourierTransform

namespace Papers.arxiv_2510_21157

/-! ### 1. Elliptic Transformation Properties of $R(u; \tau)$ (Proposition 2.1) -/

private lemma exp_int_mul_two_pi_I (n : ℤ) : Complex.exp ((n : ℂ) * (2 * π * I)) = 1 := by
  rw [Complex.exp_int_mul, Complex.exp_two_pi_mul_I, one_zpow]

private lemma exp_int_mul_pi_I (n : ℤ) : Complex.exp ((n : ℂ) * (π * I)) = (-1 : ℂ) ^ n := by
  rw [Complex.exp_int_mul, Complex.exp_pi_mul_I]

private lemma exp_pi_I_div_two : Complex.exp (π * I / 2) = I := by
  rw [show π * I / 2 = ((π / 2 : ℝ) : ℂ) * I by push_cast; ring, Complex.exp_mul_I]; simp

private noncomputable def sgnZero (x : ℝ) : ℂ :=
  if 0 < x then 1 else if x < 0 then -1 else 0

private lemma if_nonneg_eq_sgnZero {n : ℤ} (hn : n ≠ 0) :
    (if 0 ≤ n then (1 : ℂ) else -1) = sgnZero (n : ℝ) := by
  dsimp only [sgnZero]
  rcases lt_or_gt_of_ne hn with h | h
  · have h' : (n : ℝ) < 0 := Int.cast_lt_zero.mpr h
    simp [not_le.mpr h, not_lt.mpr h'.le, h']
  · simp [h.le, Int.cast_pos.mpr h]

private noncomputable def zwegersRTerm (u τ : ℂ) (m : ℤ) : ℂ :=
  (((if 0 ≤ m then (1 : ℂ) else -1) -
      zwegersErf (((m : ℝ) + 1 / 2 + u.im / τ.im) * Real.sqrt (2 * τ.im))) *
    (-1 : ℂ) ^ m *
    Complex.exp (-π * I * ((m : ℂ) + 1 / 2) ^ 2 * τ - 2 * π * I * ((m : ℂ) + 1 / 2) * u))

private lemma zwegersR_eq_tsum (u τ : ℂ) : zwegersR u τ = ∑' m : ℤ, zwegersRTerm u τ m := by
  rw [zwegersR_def]
  simp only [zwegersRTerm, ofReal_div]

private lemma neg_one_zpow_neg (m : ℤ) : (-1 : ℂ) ^ (-m) = (-1 : ℂ) ^ m := by
  rw [zpow_neg, ← inv_zpow, inv_neg, inv_one]

private lemma summable_zwegersR_term (u : ℂ) {τ : ℂ} (hτ : 0 < τ.im) :
    Summable (zwegersRTerm u τ) := by
  let y : ℝ := τ.im
  let a : ℝ := u.im / y
  have hy2 : 0 < Real.sqrt (2 * y) := Real.sqrt_pos.mpr (by positivity)
  refine ((summable_exp_neg_mul_int_add_sq (mul_pos Real.pi_pos hτ) (1 / 2 + a)).mul_left
    ((2 * Real.exp (2 * π * (|a| + 1) ^ 2 * y) + 1) * Real.exp (-π * a ^ 2 * y))).of_norm_bounded
    fun m ↦ ?_
  dsimp only [zwegersRTerm]
  let r : ℝ := (m : ℝ) + 1 / 2 + a
  let x : ℝ := r * Real.sqrt (2 * y)
  have hx_sq : x ^ 2 = 2 * r ^ 2 * y := by
    dsimp only [x]; rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
  have hbeta : ‖(zwegersBeta (x ^ 2) : ℂ)‖ ≤ Real.exp (-2 * π * r ^ 2 * y) := by
    rw [Complex.norm_real, Real.norm_of_nonneg (zwegersBeta_nonneg (sq_nonneg x))]
    refine (zwegersBeta_le_exp_neg_pi_mul (sq_nonneg x)).trans_eq ?_
    rw [hx_sq]; ring_nf
  have hsgn_bd : ‖sgnZero x‖ ≤ 1 := by dsimp only [sgnZero]; split_ifs <;> norm_num
  have hcoeff : ‖(if 0 ≤ m then (1 : ℂ) else -1) - zwegersErf x‖ ≤
      (2 * Real.exp (2 * π * (|a| + 1) ^ 2 * y) + 1) * Real.exp (-2 * π * r ^ 2 * y) := by
    rw [zwegersErf_real]
    by_cases hbig : |a| + 1 < |r|
    · have hsgn_eq : (if 0 ≤ m then (1 : ℂ) else -1) = sgnZero x := by
        change (if 0 ≤ m then (1 : ℂ) else -1) = if 0 < x then 1 else if x < 0 then -1 else 0
        rcases lt_or_ge m 0 with hm | hm
        · have hm1 : (m : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hm
          have hr_neg : r < 0 := by
            by_contra hge
            push Not at hge
            rw [abs_of_nonneg hge] at hbig
            dsimp only [r] at hbig
            linarith [le_abs_self a]
          have hx_neg : x < 0 := mul_neg_of_neg_of_pos hr_neg hy2
          rw [ite_eq_right (not_le.mpr hm), ite_eq_right (not_lt.mpr hx_neg.le), ite_eq_left hx_neg]
        · have hm0 : (0 : ℝ) ≤ m := by exact_mod_cast hm
          have hr_pos : 0 < r := by
            by_contra hle
            push Not at hle
            rw [abs_of_nonpos hle] at hbig
            dsimp only [r] at hbig
            linarith [neg_le_abs a]
          rw [ite_eq_left hm, ite_eq_left (mul_pos hr_pos hy2)]
      change ‖(if 0 ≤ m then (1 : ℂ) else -1) - sgnZero x * (1 - zwegersBeta (x ^ 2))‖ ≤ _
      rw [hsgn_eq, show sgnZero x - sgnZero x * (1 - zwegersBeta (x ^ 2)) =
        sgnZero x * zwegersBeta (x ^ 2) by ring, norm_mul]
      calc ‖sgnZero x‖ * ‖(zwegersBeta (x ^ 2) : ℂ)‖
          ≤ 1 * Real.exp (-2 * π * r ^ 2 * y) := by gcongr
        _ ≤ (2 * Real.exp (2 * π * (|a| + 1) ^ 2 * y) + 1) * Real.exp (-2 * π * r ^ 2 * y) := by
          have : 1 ≤ 2 * Real.exp (2 * π * (|a| + 1) ^ 2 * y) + 1 := by
            linarith [Real.exp_pos (2 * π * (|a| + 1) ^ 2 * y)]
          gcongr
    · push Not at hbig
      change ‖(if 0 ≤ m then (1 : ℂ) else -1) - sgnZero x * (1 - zwegersBeta (x ^ 2))‖ ≤ _
      rw [show (if 0 ≤ m then (1 : ℂ) else -1) - sgnZero x * (1 - zwegersBeta (x ^ 2)) =
        ((if 0 ≤ m then (1 : ℂ) else -1) - sgnZero x) + sgnZero x * zwegersBeta (x ^ 2) by ring]
      have hdiff_bd : ‖(if 0 ≤ m then (1 : ℂ) else -1) - sgnZero x‖ ≤ 2 := by
        have : ‖(if 0 ≤ m then (1 : ℂ) else -1)‖ ≤ 1 := by split_ifs <;> norm_num
        exact (norm_sub_le _ _).trans (by linarith)
      have hexp1 : (1 : ℝ) ≤
          Real.exp (2 * π * (|a| + 1) ^ 2 * y) * Real.exp (-2 * π * r ^ 2 * y) := by
        rw [← Real.exp_add, Real.one_le_exp_iff]
        have hr2 : r ^ 2 ≤ (|a| + 1) ^ 2 := by
          rw [← sq_abs r]; exact pow_le_pow_left₀ (abs_nonneg r) hbig 2
        have hpiy : 0 < π * y := mul_pos Real.pi_pos hτ
        nlinarith
      calc ‖((if 0 ≤ m then (1 : ℂ) else -1) - sgnZero x) + sgnZero x * zwegersBeta (x ^ 2)‖
          ≤ ‖(if 0 ≤ m then (1 : ℂ) else -1) - sgnZero x‖ * 1 +
              ‖sgnZero x‖ * ‖(zwegersBeta (x ^ 2) : ℂ)‖ := by
            rw [mul_one, ← norm_mul]; exact norm_add_le _ _
        _ ≤ 2 * (Real.exp (2 * π * (|a| + 1) ^ 2 * y) * Real.exp (-2 * π * r ^ 2 * y)) +
              1 * Real.exp (-2 * π * r ^ 2 * y) := by gcongr
        _ = _ := by ring
  have hexp_norm :
      ‖Complex.exp (-π * I * ((m : ℂ) + 1 / 2) ^ 2 * τ - 2 * π * I * ((m : ℂ) + 1 / 2) * u)‖ =
        Real.exp (π * ((m : ℝ) + 1 / 2) ^ 2 * y + 2 * π * ((m : ℝ) + 1 / 2) * (a * y)) := by
    rw [Complex.norm_exp,
      show -π * I * ((m : ℂ) + 1 / 2) ^ 2 * τ - 2 * π * I * ((m : ℂ) + 1 / 2) * u =
        -π * I * (((m : ℝ) + 1 / 2 : ℝ) : ℂ) ^ 2 * τ -
          2 * π * I * (((m : ℝ) + 1 / 2 : ℝ) : ℂ) * u by push_cast; ring]
    have huim : u.im = a * y := (div_mul_cancel₀ u.im hτ.ne').symm
    simp only [sub_re, mul_re, neg_re, mul_im, neg_im, ofReal_re, ofReal_im,
      re_ofNat, im_ofNat, I_re, I_im, sq]
    rw [huim]
    dsimp only [y]
    ring
  rw [norm_mul, norm_mul, norm_zpow, norm_neg, norm_one, one_zpow, mul_one, hexp_norm]
  dsimp only [r, x, y, a] at hcoeff ⊢
  push_cast at hcoeff
  calc ‖(if 0 ≤ m then (1 : ℂ) else -1) -
          zwegersErf (((m : ℂ) + 1 / 2 + (u.im : ℂ) / (τ.im : ℂ)) * Real.sqrt (2 * τ.im))‖ *
        Real.exp (π * ((m : ℝ) + 1 / 2) ^ 2 * τ.im +
          2 * π * ((m : ℝ) + 1 / 2) * (u.im / τ.im * τ.im))
      ≤ ((2 * Real.exp (2 * π * (|u.im / τ.im| + 1) ^ 2 * τ.im) + 1) *
            Real.exp (-2 * π * ((m : ℝ) + 1 / 2 + u.im / τ.im) ^ 2 * τ.im)) *
          Real.exp (π * ((m : ℝ) + 1 / 2) ^ 2 * τ.im +
            2 * π * ((m : ℝ) + 1 / 2) * (u.im / τ.im * τ.im)) := by
        exact mul_le_mul_of_nonneg_right hcoeff (Real.exp_pos _).le
    _ = (2 * Real.exp (2 * π * (|u.im / τ.im| + 1) ^ 2 * τ.im) + 1) *
          (Real.exp (-2 * π * ((m : ℝ) + 1 / 2 + u.im / τ.im) ^ 2 * τ.im) *
            Real.exp (π * ((m : ℝ) + 1 / 2) ^ 2 * τ.im +
              2 * π * ((m : ℝ) + 1 / 2) * (u.im / τ.im * τ.im))) := by ring
    _ = ((2 * Real.exp (2 * π * (|u.im / τ.im| + 1) ^ 2 * τ.im) + 1) *
            Real.exp (-π * (u.im / τ.im) ^ 2 * τ.im)) *
          Real.exp (-(π * τ.im) * ((m : ℝ) + (1 / 2 + u.im / τ.im)) ^ 2) := by
        rw [← Real.exp_add, mul_assoc (2 * Real.exp _ + 1), ← Real.exp_add]
        congr 2
        ring

/-- Proposition 2.1(a): $R(u + 1; \tau) = -R(u; \tau)$ for $\tau \in \mathbb{H}$. -/
theorem zwegersR_add_one (u : ℂ) {τ : ℂ} (_hτ : 0 < τ.im) :
    zwegersR (u + 1) τ = -zwegersR u τ := by
  rw [zwegersR_eq_tsum, zwegersR_eq_tsum, ← tsum_neg]
  refine tsum_congr fun m ↦ ?_
  dsimp only [zwegersRTerm]
  have hexp : -π * I * ((m : ℂ) + 1 / 2) ^ 2 * τ - 2 * π * I * ((m : ℂ) + 1 / 2) * (u + 1) =
      (-π * I * ((m : ℂ) + 1 / 2) ^ 2 * τ - 2 * π * I * ((m : ℂ) + 1 / 2) * u) -
        (m : ℂ) * (2 * π * I) - π * I := by ring
  rw [show (u + 1).im = u.im by simp, hexp, sub_eq_add_neg _ (π * I),
    sub_eq_add_neg _ ((m : ℂ) * _), Complex.exp_add, Complex.exp_add, Complex.exp_neg,
    exp_int_mul_two_pi_I, Complex.exp_neg_pi_mul_I]; ring

/-- Proposition 2.1(c): $R(-u; \tau) = R(u; \tau)$ for $\tau \in \mathbb{H}$. -/
theorem zwegersR_neg (u : ℂ) {τ : ℂ} (_hτ : 0 < τ.im) :
    zwegersR (-u) τ = zwegersR u τ := by
  rw [zwegersR_eq_tsum, zwegersR_eq_tsum,
    ← ((Equiv.neg ℤ).trans (Equiv.addRight (-1 : ℤ))).tsum_eq]
  refine tsum_congr fun m ↦ ?_
  simp only [zwegersRTerm, Equiv.trans_apply, Equiv.neg_apply, Equiv.coe_addRight]
  have hsgn : (if 0 ≤ (-m + -1 : ℤ) then (1 : ℂ) else -1) = -(if 0 ≤ m then (1 : ℂ) else -1) := by
    rcases le_or_gt 0 m with hm | hm
    · simp [hm, show ¬(0 ≤ -m + -1) by omega]
    · simp [not_le.mpr hm, show (0 : ℤ) ≤ -m + -1 by omega]
  have harg : ((((-m + -1 : ℤ) : ℝ) + 1 / 2 + (-u).im / τ.im) * Real.sqrt (2 * τ.im) : ℂ) =
      -((((m : ℝ) + 1 / 2 + u.im / τ.im) * Real.sqrt (2 * τ.im) : ℝ) : ℂ) := by
    rw [neg_im]; push_cast; ring
  have hpow : (-1 : ℂ) ^ (-m + -1 : ℤ) = -((-1 : ℂ) ^ m) := by
    rw [zpow_add₀ (by norm_num), zpow_neg_one, neg_one_zpow_neg]; ring
  have hexp : -π * I * (((-m + -1 : ℤ) : ℂ) + 1 / 2) ^ 2 * τ -
      2 * π * I * (((-m + -1 : ℤ) : ℂ) + 1 / 2) * (-u) =
      -π * I * ((m : ℂ) + 1 / 2) ^ 2 * τ - 2 * π * I * ((m : ℂ) + 1 / 2) * u := by push_cast; ring
  push_cast at harg hexp ⊢
  rw [hsgn, harg, zwegersErf_neg, hpow, hexp]
  ring

/-- Proposition 2.1(b): $R(u; \tau) + e^{-2\pi i u - \pi i \tau} R(u + \tau; \tau) =
2 e^{-\pi i u - \pi i \tau / 4}$ for $\tau \in \mathbb{H}$. -/
theorem zwegersR_add_tau (u : ℂ) {τ : ℂ} (hτ : 0 < τ.im) :
    zwegersR u τ + Complex.exp (-2 * π * I * u - π * I * τ) * zwegersR (u + τ) τ =
      2 * Complex.exp (-π * I * u - π * I * τ / 4) := by
  rw [zwegersR_eq_tsum u τ, zwegersR_eq_tsum (u + τ) τ]
  have hshift : ∑' m : ℤ, zwegersRTerm (u + τ) τ m =
      ∑' m : ℤ, zwegersRTerm (u + τ) τ (m + -1) := by
    simpa [Equiv.coe_addRight] using
      ((Equiv.addRight (-1 : ℤ)).tsum_eq (zwegersRTerm (u + τ) τ)).symm
  have hsum2 : Summable fun m : ℤ ↦
      Complex.exp (-2 * π * I * u - π * I * τ) * zwegersRTerm (u + τ) τ (m + -1) :=
    ((summable_zwegersR_term (u + τ) hτ).comp_injective (add_left_injective (-1 : ℤ))).mul_left _
  rw [hshift, ← tsum_mul_left, ← (summable_zwegersR_term u hτ).tsum_add hsum2]
  have hterm : ∀ m : ℤ,
      zwegersRTerm u τ m + Complex.exp (-2 * π * I * u - π * I * τ) *
        zwegersRTerm (u + τ) τ (m + -1) =
      ((if 0 ≤ m then (1 : ℂ) else -1) - (if 0 ≤ m + -1 then (1 : ℂ) else -1)) *
        (-1 : ℂ) ^ m *
        Complex.exp (-π * I * ((m : ℂ) + 1 / 2) ^ 2 * τ - 2 * π * I * ((m : ℂ) + 1 / 2) * u) := by
    intro m; dsimp only [zwegersRTerm]
    have him : (u + τ).im / τ.im = u.im / τ.im + 1 := by rw [add_im, add_div, div_self hτ.ne']
    have harg : (((m + -1 : ℤ) : ℝ) + 1 / 2 + (u + τ).im / τ.im) * Real.sqrt (2 * τ.im) =
        ((m : ℝ) + 1 / 2 + u.im / τ.im) * Real.sqrt (2 * τ.im) := by rw [him]; push_cast; ring
    have hargc : (((m : ℂ) + -1 + 1 / 2 + ((u + τ).im : ℂ) / (τ.im : ℂ)) * Real.sqrt (2 * τ.im)) =
        (((m : ℂ) + 1 / 2 + (u.im : ℂ) / (τ.im : ℂ)) * Real.sqrt (2 * τ.im)) := by
      simpa using congrArg ((↑) : ℝ → ℂ) harg
    have hpow : (-1 : ℂ) ^ (m + -1 : ℤ) = -((-1 : ℂ) ^ m) := by
      rw [zpow_add₀ (by norm_num), zpow_neg_one]; ring
    have hexp : (-2 * π * I * u - π * I * τ) +
        (-π * I * (((m + -1 : ℤ) : ℂ) + 1 / 2) ^ 2 * τ -
          2 * π * I * (((m + -1 : ℤ) : ℂ) + 1 / 2) * (u + τ)) =
        -π * I * ((m : ℂ) + 1 / 2) ^ 2 * τ - 2 * π * I * ((m : ℂ) + 1 / 2) * u := by
      push_cast; ring
    push_cast at hexp ⊢
    have hexp_mul : Complex.exp (-2 * π * I * u - π * I * τ) *
        Complex.exp (-π * I * ((m : ℂ) + -1 + 1 / 2) ^ 2 * τ -
          2 * π * I * ((m : ℂ) + -1 + 1 / 2) * (u + τ)) =
        Complex.exp (-π * I * ((m : ℂ) + 1 / 2) ^ 2 * τ - 2 * π * I * ((m : ℂ) + 1 / 2) * u) := by
      rw [← Complex.exp_add, hexp]
    rw [hargc, hpow]
    linear_combination -(((if 0 ≤ m + -1 then (1 : ℂ) else -1) -
      zwegersErf (((m : ℂ) + 1 / 2 + (u.im : ℂ) / (τ.im : ℂ)) * Real.sqrt (2 * τ.im))) *
      (-1 : ℂ) ^ m * hexp_mul)
  simp_rw [hterm]
  rw [tsum_eq_single (0 : ℤ)]
  · norm_num; congr 1; ring
  · intro m hm
    rcases lt_or_gt_of_ne hm with h | h
    · simp [not_le.mpr h, show ¬(0 ≤ m + -1) by omega]
    · simp [h.le, show (0 : ℤ) ≤ m + -1 by omega]

/-! ### 2. Weight-$3/2$ Unary Theta Functions $g_{a,b}(\tau)$ (Proposition 2.3) -/

private noncomputable def unaryThetaTerm (a b τ : ℂ) (n : ℤ) : ℂ :=
  ((n : ℂ) + a) *
    Complex.exp (π * I * ((n : ℂ) + a) ^ 2 * τ + 2 * π * I * ((n : ℂ) + a) * b)

/-- Summability over $\mathbb{Z}$ of the defining series of $g_{a, b}(\tau)$ for real
characteristics $a, b \in \mathbb{R}$ and $\tau \in \mathbb{H}$. -/
lemma summable_unaryTheta_term (a b : ℝ) {τ : ℂ} (hτ : 0 < τ.im) :
    Summable fun n : ℤ ↦
      ((n : ℂ) + a) *
        Complex.exp (π * I * ((n : ℂ) + a) ^ 2 * τ + 2 * π * I * ((n : ℂ) + a) * b) := by
  refine (summable_abs_mul_exp_neg_mul_int_add_sq (mul_pos Real.pi_pos hτ) a).of_norm_bounded
    fun n ↦ ?_
  rw [norm_mul, Complex.norm_exp, ← ofReal_intCast, ← ofReal_add, Complex.norm_real,
    Real.norm_eq_abs]
  simp only [add_re, mul_re, mul_im, ofReal_re, ofReal_im, re_ofNat, im_ofNat,
    I_re, I_im, sq]; ring_nf; exact le_rfl

/-- Proposition 2.3(i): $g_{a+1, b}(\tau) = g_{a, b}(\tau)$. -/
theorem unaryTheta_add_one_left (a b τ : ℂ) :
    unaryTheta (a + 1) b τ = unaryTheta a b τ := by
  rw [unaryTheta_def, unaryTheta_def, ← (Equiv.addRight (-1 : ℤ)).tsum_eq]
  refine tsum_congr fun n ↦ ?_
  simp only [Equiv.coe_addRight]
  rw [show (((n + -1 : ℤ) : ℂ) + (a + 1)) = (n : ℂ) + a by push_cast; ring]

/-- Proposition 2.3(ii): $g_{a, b+1}(\tau) = e^{2\pi i a} g_{a, b}(\tau)$. -/
theorem unaryTheta_add_one_right (a b τ : ℂ) :
    unaryTheta a (b + 1) τ = Complex.exp (2 * π * I * a) * unaryTheta a b τ := by
  rw [unaryTheta_def, unaryTheta_def, ← tsum_mul_left]
  refine tsum_congr fun n ↦ ?_
  have hexp : π * I * ((n : ℂ) + a) ^ 2 * τ + 2 * π * I * ((n : ℂ) + a) * (b + 1) =
      (2 * π * I * a) +
        (π * I * ((n : ℂ) + a) ^ 2 * τ + 2 * π * I * ((n : ℂ) + a) * b) +
        (n : ℂ) * (2 * π * I) := by ring
  rw [hexp, Complex.exp_add, Complex.exp_add, exp_int_mul_two_pi_I]; ring

/-- Proposition 2.3(iii): $g_{-a, -b}(\tau) = -g_{a, b}(\tau)$. -/
theorem unaryTheta_neg (a b τ : ℂ) :
    unaryTheta (-a) (-b) τ = -unaryTheta a b τ := by
  rw [unaryTheta_def, unaryTheta_def, ← tsum_neg, ← (Equiv.neg ℤ).tsum_eq]
  refine tsum_congr fun n ↦ ?_
  simp only [Equiv.neg_apply]
  rw [show (((-n : ℤ) : ℂ) + -a) = -((n : ℂ) + a) by push_cast; ring]; ring_nf

/-- Proposition 2.3(iv): $g_{a, b}(\tau + 1) = e^{-\pi i a (a + 1)} g_{a, a + b + 1/2}(\tau)$. -/
theorem unaryTheta_add_one_tau (a b τ : ℂ) :
    unaryTheta a b (τ + 1) =
      Complex.exp (-π * I * a * (a + 1)) * unaryTheta a (a + b + 1 / 2) τ := by
  rw [unaryTheta_def, unaryTheta_def, ← tsum_mul_left]
  refine tsum_congr fun n ↦ ?_
  obtain ⟨k, hk⟩ := (Int.even_mul_pred_self n).two_dvd
  have hexp : π * I * ((n : ℂ) + a) ^ 2 * (τ + 1) + 2 * π * I * ((n : ℂ) + a) * b =
      (-π * I * a * (a + 1)) +
        (π * I * ((n : ℂ) + a) ^ 2 * τ + 2 * π * I * ((n : ℂ) + a) * (a + b + 1 / 2)) +
        (k : ℂ) * (2 * π * I) := by
    have hk' : (n : ℂ) * ((n : ℂ) - 1) = 2 * (k : ℂ) := by exact_mod_cast hk
    linear_combination π * I * hk'
  rw [hexp, Complex.exp_add, Complex.exp_add, exp_int_mul_two_pi_I]; ring

private lemma fourier_unaryTheta_integrand (a b : ℝ) {τ : ℂ} (hτ : 0 < τ.im) (t : ℝ) :
    (𝓕 fun x : ℝ ↦ ((x : ℂ) + a) *
        Complex.exp (π * I * ((x : ℂ) + a) ^ 2 * τ + 2 * π * I * ((x : ℂ) + a) * b)) t =
      -I * Complex.exp (2 * π * I * a * b) * (-I * τ) ^ (-(3 : ℂ) / 2) *
        (((t : ℂ) - b) *
          Complex.exp (π * I * ((t : ℂ) - b) ^ 2 * (-1 / τ) + 2 * π * I * ((t : ℂ) - b) * a)) := by
  have hτ₀ : τ ≠ 0 := fun h ↦ by simp [h] at hτ
  let A : ℂ := -I * τ
  have hA_re : 0 < A.re := by simpa [A, mul_comm] using hτ
  have hA_ne : A ≠ 0 := fun h ↦ by simp [h] at hA_re
  have hπA_re : 0 < (π * A).re := by rw [re_ofReal_mul]; exact mul_pos Real.pi_pos hA_re
  let g : ℝ → ℂ := fun x ↦
    Complex.exp (π * I * ((x : ℂ) + a) ^ 2 * τ + 2 * π * I * ((x : ℂ) + a) * (b - t))
  have hg_eq : ∀ x : ℝ, g x = Complex.exp (-(π * A) * (x : ℂ) ^ 2 +
      (-2 * π * A * a + 2 * π * I * (b - t)) * (x : ℂ) +
      (-π * A * (a : ℂ) ^ 2 + 2 * π * I * a * (b - t))) := fun x ↦ by
    dsimp only [g, A]; congr 1; ring_nf
  have hg_fn : g = _ := funext hg_eq
  have hg_int : Integrable g := by rw [hg_fn]; exact integrable_cexp_quadratic hπA_re _ _
  have hxg_int : Integrable (fun x : ℝ ↦ ((x : ℂ) + a) * g x) := by
    rw [hg_fn]; exact integrable_linear_mul_cexp_quadratic a hπA_re _ _
  have hd : ∀ x : ℝ,
      HasDerivAt g ((2 * π * I * τ * ((x : ℂ) + a) + 2 * π * I * (b - t)) * g x) x := fun x ↦ by
    have hlin : HasDerivAt (fun y : ℝ ↦ (y : ℂ) + a) 1 x :=
      (Complex.ofRealCLM.hasDerivAt).add_const (a : ℂ)
    have hd1 : HasDerivAt (fun y : ℝ ↦ π * I * ((y : ℂ) + a) ^ 2 * τ)
        (2 * π * I * τ * ((x : ℂ) + a)) x := by
      convert ((hlin.pow 2).const_mul (π * I)).mul_const τ using 1
      simp only [Nat.cast_ofNat, mul_one]; ring
    have hd2 : HasDerivAt (fun y : ℝ ↦ 2 * π * I * ((y : ℂ) + a) * (b - t))
        (2 * π * I * (b - t)) x := by
      convert (hlin.const_mul (2 * π * I)).mul_const (b - t) using 1
      simp only [mul_one]
    have hd12 : HasDerivAt (fun y : ℝ ↦ π * I * ((y : ℂ) + a) ^ 2 * τ +
        2 * π * I * ((y : ℂ) + a) * (b - t))
        (2 * π * I * τ * ((x : ℂ) + a) + 2 * π * I * (b - t)) x := hd1.add hd2
    simpa only [g, mul_comm (g x)] using hd12.cexp
  have hibp := integral_eq_zero_of_hasDerivAt_of_integrable hd
    ((hxg_int.const_mul (2 * π * I * τ)).add (hg_int.const_mul (2 * π * I * (b - t))) |>.congr
      (ae_of_all _ fun x ↦ by dsimp only [Pi.add_apply]; ring)) hg_int
  have hadd_int : (∫ x : ℝ, (2 * π * I * τ) * (((x : ℂ) + a) * g x) +
      (2 * π * I * (b - t)) * g x) = 0 := by
    simpa only [add_mul, mul_assoc] using hibp
  rw [integral_add (hxg_int.const_mul _) (hg_int.const_mul _),
    integral_const_mul, integral_const_mul] at hadd_int
  have hg_val : ∫ x : ℝ, g x =
      A ^ (-(1 : ℂ) / 2) *
        Complex.exp (π * I * ((t : ℂ) - b) ^ 2 * (-1 / τ)) := by
    rw [hg_fn, integral_cexp_quadratic (show (-(π * A)).re < 0 by simpa using hπA_re)]
    have hpi : (π / - -(π * A)) ^ (1 / 2 : ℂ) = A ^ (-(1 : ℂ) / 2) := by
      rw [neg_neg, ← div_div, div_self (ofReal_ne_zero.mpr Real.pi_ne_zero), one_div,
        Complex.inv_cpow, ← Complex.cpow_neg]
      · congr 1; ring
      · rw [Ne, Complex.arg_eq_pi_iff, not_and_or, not_lt]; exact Or.inl hA_re.le
    rw [hpi]; congr 2; dsimp only [A]
    have h2π : (2 : ℂ) * π ≠ 0 := by simp [Real.pi_ne_zero]
    field_simp; ring_nf
  have hxg_val : ∫ x : ℝ, ((x : ℂ) + a) * g x =
      ((t : ℂ) - b) / τ * A ^ (-(1 : ℂ) / 2) *
        Complex.exp (π * I * ((t : ℂ) - b) ^ 2 * (-1 / τ)) := by
    have hsolve : ∫ x : ℝ, ((x : ℂ) + a) * g x =
        -((2 * π * I * (b - t)) / (2 * π * I * τ)) * ∫ x : ℝ, g x := by
      have hne : (2 : ℂ) * π * I * τ ≠ 0 := by simp [Real.pi_ne_zero, I_ne_zero, hτ₀]
      apply mul_left_cancel₀ hne
      rw [← mul_assoc, mul_neg, mul_div_cancel₀ _ hne]
      linear_combination hadd_int
    rw [hsolve, hg_val]; field_simp; ring
  rw [Real.fourier_real_eq_integral_exp_smul]
  have hrew : (fun x : ℝ ↦ Complex.exp (↑(-2 * π * x * t) * I) • (((x : ℂ) + a) *
      Complex.exp (π * I * ((x : ℂ) + a) ^ 2 * τ + 2 * π * I * ((x : ℂ) + a) * b))) =
      fun x : ℝ ↦ Complex.exp (2 * π * I * a * t) * (((x : ℂ) + a) * g x) := by
    ext x; rw [smul_eq_mul]; dsimp only [g]
    have hexp : (↑(-2 * π * x * t) : ℂ) * I +
        (π * I * ((x : ℂ) + a) ^ 2 * τ + 2 * π * I * ((x : ℂ) + a) * b) =
        (2 * π * I * a * t) +
          (π * I * ((x : ℂ) + a) ^ 2 * τ + 2 * π * I * ((x : ℂ) + a) * (b - t)) := by
      push_cast; ring
    rw [mul_left_comm (Complex.exp _), ← mul_assoc (Complex.exp _), ← Complex.exp_add, hexp,
      Complex.exp_add]; ring
  rw [hrew, integral_const_mul, hxg_val]
  have hpow_split : A ^ (-(3 : ℂ) / 2) = A⁻¹ * A ^ (-(1 : ℂ) / 2) := by
    rw [show (-(3 : ℂ) / 2) = -1 + (-(1 : ℂ) / 2) by ring,
      Complex.cpow_add _ _ hA_ne, Complex.cpow_neg_one]
  have hI_tau : -I * A⁻¹ = 1 / τ := by dsimp only [A]; field_simp
  have hexp_t : Complex.exp (2 * π * I * a * t) *
      Complex.exp (π * I * ((t : ℂ) - b) ^ 2 * (-1 / τ)) =
      Complex.exp (2 * π * I * a * b) *
        Complex.exp (π * I * ((t : ℂ) - b) ^ 2 * (-1 / τ) + 2 * π * I * ((t : ℂ) - b) * a) := by
    rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; ring
  dsimp only [A] at hpow_split hI_tau ⊢
  calc Complex.exp (2 * π * I * a * t) *
        (((t : ℂ) - b) / τ * (-I * τ) ^ (-(1 : ℂ) / 2) *
          Complex.exp (π * I * ((t : ℂ) - b) ^ 2 * (-1 / τ)))
      = ((1 / τ) * (-I * τ) ^ (-(1 : ℂ) / 2)) * ((t : ℂ) - b) *
          (Complex.exp (2 * π * I * a * t) *
            Complex.exp (π * I * ((t : ℂ) - b) ^ 2 * (-1 / τ))) := by ring
    _ = ((-I * (-I * τ)⁻¹) * (-I * τ) ^ (-(1 : ℂ) / 2)) * ((t : ℂ) - b) *
          (Complex.exp (2 * π * I * a * b) *
            Complex.exp
              (π * I * ((t : ℂ) - b) ^ 2 * (-1 / τ) + 2 * π * I * ((t : ℂ) - b) * a)) := by
        rw [hI_tau, hexp_t]
    _ = _ := by rw [hpow_split]; ring

private lemma unaryTheta_neg_inv_tau_aux (a b : ℝ) {τ : ℂ} (hτ : 0 < τ.im) :
    unaryTheta a b τ =
      -I * Complex.exp (2 * π * I * a * b) * (-I * τ) ^ (-(3 : ℂ) / 2) *
        unaryTheta (-b) a (-1 / τ) := by
  let f : ℝ → ℂ := fun x ↦
    ((x : ℂ) + a) * Complex.exp (π * I * ((x : ℂ) + a) ^ 2 * τ + 2 * π * I * ((x : ℂ) + a) * b)
  let A : ℂ := -I * τ
  have hπA_re : 0 < (π * A).re := by
    rw [re_ofReal_mul]; exact mul_pos Real.pi_pos (by simpa [A, mul_comm] using hτ)
  have hf_bd : f =O[cocompact ℝ] (fun x : ℝ ↦ |x| ^ (-2 : ℝ)) := by
    have hf_eq : f = fun x : ℝ ↦ ((x : ℂ) + a) *
        Complex.exp (-(π * A) * (x : ℂ) ^ 2 + (2 * π * I * b - 2 * π * A * a) * (x : ℂ) +
          (-π * A * (a : ℂ) ^ 2 + 2 * π * I * a * b)) := funext fun x ↦ by
      dsimp only [f, A]; congr 1; ring_nf
    rw [hf_eq]; exact isBigO_linear_mul_cexp_quadratic a hπA_re _ _
  let B : ℂ := -I * (-1 / τ)
  have hπB_re : 0 < (π * B).re := by
    rw [re_ofReal_mul]
    exact mul_pos Real.pi_pos (by simpa [B, mul_comm] using im_neg_one_div_pos hτ)
  have hFf_bd : (𝓕 f) =O[cocompact ℝ] (fun t : ℝ ↦ |t| ^ (-2 : ℝ)) := by
    have hFf_eq : 𝓕 f = fun t : ℝ ↦
        (-I * Complex.exp (2 * π * I * a * b) * (-I * τ) ^ (-(3 : ℂ) / 2)) *
          (((t : ℂ) + ((-b : ℝ) : ℂ)) *
            Complex.exp (-(π * B) * (t : ℂ) ^ 2 + (2 * π * I * a - 2 * π * B * (-b)) * (t : ℂ) +
              (-π * B * ((-b : ℝ) : ℂ) ^ 2 + 2 * π * I * (-b) * a))) := by
      ext t; rw [fourier_unaryTheta_integrand a b hτ t]
      refine congrArg ((-I * Complex.exp (2 * π * I * a * b) * (-I * τ) ^ (-(3 : ℂ) / 2)) * ·) ?_
      refine congrArg₂ (· * ·) (by push_cast; ring) (congrArg Complex.exp ?_)
      dsimp only [B]; push_cast; ring_nf
    rw [hFf_eq]; exact (isBigO_linear_mul_cexp_quadratic (-b) hπB_re _ _).const_mul_left _
  have hpois := Real.tsum_eq_tsum_fourier_of_rpow_decay (by fun_prop) one_lt_two hf_bd hFf_bd 0
  simp only [zero_add, ofReal_zero, fourier_coe_apply, mul_zero, zero_div, Complex.exp_zero,
    mul_one] at hpois
  rw [unaryTheta_def, unaryTheta_def, ← tsum_mul_left]
  change ∑' n : ℤ, f n = _
  rw [hpois]; refine tsum_congr fun n ↦ ?_
  rw [fourier_unaryTheta_integrand a b hτ n]; push_cast; ring_nf

/-- Proposition 2.3(v): modular $S$-transformation
$g_{a, b}(-1/\tau) = i e^{2\pi i a b} (-i\tau)^{3/2} g_{b, -a}(\tau)$ for $a, b \in \mathbb{R}$
and $\tau \in \mathbb{H}$. -/
theorem unaryTheta_neg_inv_tau (a b : ℝ) {τ : ℂ} (hτ : 0 < τ.im) :
    unaryTheta a b (-1 / τ) =
      I * Complex.exp (2 * π * I * a * b) * (-I * τ) ^ ((3 : ℂ) / 2) *
        unaryTheta b (-a) τ := by
  have hτ₀ : τ ≠ 0 := fun h ↦ by simp [h] at hτ
  have h := unaryTheta_neg_inv_tau_aux a b (im_neg_one_div_pos hτ)
  have hflip : unaryTheta (-↑b) (↑a) τ = -unaryTheta (↑b) (-↑a) τ := by
    have := unaryTheta_neg (↑b) (-↑a) τ
    simpa using this
  rw [show -1 / (-1 / τ) = τ by field_simp, hflip] at h
  have hinv_eq : -I * (-1 / τ) = (-I * τ)⁻¹ := by
    rw [mul_inv, inv_neg, inv_I, neg_neg]; ring
  have hpow : (-I * (-1 / τ)) ^ (-(3 : ℂ) / 2) = (-I * τ) ^ ((3 : ℂ) / 2) := by
    rw [hinv_eq, Complex.inv_cpow, ← Complex.cpow_neg]
    · congr 1; ring
    · rw [Ne, Complex.arg_eq_pi_iff, not_and_or, not_lt]
      exact Or.inl (by simpa [mul_comm] using hτ.le)
  rw [h, hpow]; ring

/-- Expressing $g_2(z)$ in terms of $g_{1/3, 0}(3z)$. -/
theorem g2_eq_unaryTheta (z : ℂ) : g2 z = unaryTheta (1 / 3) 0 (3 * z) := by
  rw [g2_def, unaryTheta_def]; exact tsum_congr fun n ↦ by congr 1; ring_nf

/-- Expressing $g_1(z)$ in terms of $g_{1/6, 0}(3z)$. -/
theorem g1_eq_unaryTheta (z : ℂ) : g1 z = -unaryTheta (1 / 6) 0 (3 * z) := by
  rw [g1_def, unaryTheta_def]; congr 1; exact tsum_congr fun n ↦ by congr 1; ring_nf

/-- Expressing $g_0(z)$ in terms of $g_{1/3, 1/2}(3z)$. -/
theorem g0_eq_unaryTheta (z : ℂ) :
    g0 z = Complex.exp (-π * I / 3) * unaryTheta (1 / 3) (1 / 2) (3 * z) := by
  rw [g0_def, unaryTheta_def, ← tsum_mul_left]
  refine tsum_congr fun n ↦ ?_
  have hexp : (-π * I / 3) +
      (π * I * ((n : ℂ) + 1 / 3) ^ 2 * (3 * z) + 2 * π * I * ((n : ℂ) + 1 / 3) * (1 / 2)) =
      (3 * π * I * ((n : ℂ) + 1 / 3) ^ 2 * z) + (n : ℂ) * (π * I) := by ring
  rw [mul_left_comm, ← Complex.exp_add, hexp, Complex.exp_add, exp_int_mul_pi_I]; ring

private lemma tsum_eq_zero_of_odd {f : ℤ → ℂ} (hf : ∀ q : ℤ, f (-q) = -f q) :
    ∑' q : ℤ, f q = 0 := by
  have hneg : ∑' q : ℤ, f (-q) = -∑' q : ℤ, f q := by rw [← tsum_neg]; exact tsum_congr hf
  have heq := (Equiv.neg ℤ).tsum_eq f; simp only [Equiv.neg_apply] at heq; rw [heq] at hneg
  exact CharZero.eq_neg_self_iff.mp hneg

private lemma tsum_eq_zero_of_shift_neg {f : ℤ → ℂ} (hf : ∀ q : ℤ, f (-q + -1) = -f q) :
    ∑' q : ℤ, f q = 0 := by
  have hneg : ∑' q : ℤ, f (-q + -1) = -∑' q : ℤ, f q := by rw [← tsum_neg]; exact tsum_congr hf
  have heq := ((Equiv.neg ℤ).trans (Equiv.addRight (-1 : ℤ))).tsum_eq f
  simp only [Equiv.trans_apply, Equiv.neg_apply, Equiv.coe_addRight] at heq; rw [heq] at hneg
  exact CharZero.eq_neg_self_iff.mp hneg

private lemma unaryTheta_div_three_split (a b : ℝ) {z : ℂ} (hz : 0 < z.im) :
    unaryTheta a b (z / 3) =
      (∑' q : ℤ, unaryThetaTerm a b (z / 3) (q * 3 + 0)) +
        (∑' q : ℤ, unaryThetaTerm a b (z / 3) (q * 3 + 1)) +
        (∑' q : ℤ, unaryThetaTerm a b (z / 3) (q * 3 + 2)) := by
  have hsum := summable_unaryTheta_term a b (by simp [hz] : 0 < (z / 3).im)
  rw [unaryTheta_def, TauCeti.tsum_int_eq_sum_fin_tsum hsum 3, Fin.sum_univ_three]
  dsimp only [unaryThetaTerm]
  simp

/-- Identity $g_{0, 2/3}(z/3) = -i 3 \sqrt{3} g_2(z)$ for $z \in \mathbb{H}$. -/
theorem unaryTheta_zero_two_thirds_div_three {z : ℂ} (hz : 0 < z.im) :
    unaryTheta 0 (2 / 3) (z / 3) = -I * 3 * Real.sqrt 3 * g2 z := by
  have hsplit := unaryTheta_div_three_split 0 (2 / 3) hz; push_cast at hsplit; rw [hsplit]
  have hr0 : (∑' q : ℤ, unaryThetaTerm 0 (2 / 3) (z / 3) (q * 3 + 0)) = 0 :=
    tsum_eq_zero_of_odd fun q ↦ by
      dsimp only [unaryThetaTerm]
      have hexp : π * I * (((-q * 3 + 0 : ℤ) : ℂ) + 0) ^ 2 * (z / 3) +
          2 * π * I * (((-q * 3 + 0 : ℤ) : ℂ) + 0) * (2 / 3) =
          (π * I * (((q * 3 + 0 : ℤ) : ℂ) + 0) ^ 2 * (z / 3) +
            2 * π * I * (((q * 3 + 0 : ℤ) : ℂ) + 0) * (2 / 3)) +
            ((-4 * q : ℤ) : ℂ) * (2 * π * I) := by push_cast; ring
      rw [hexp, Complex.exp_add, exp_int_mul_two_pi_I]; push_cast; ring
  have hr1 : (∑' q : ℤ, unaryThetaTerm 0 (2 / 3) (z / 3) (q * 3 + 1)) =
      3 * Complex.exp (-2 * π * I / 3) * g2 z := by
    rw [g2_def, ← tsum_mul_left]; refine tsum_congr fun q ↦ ?_; dsimp only [unaryThetaTerm]
    have hexp : π * I * (((q * 3 + 1 : ℤ) : ℂ) + 0) ^ 2 * (z / 3) +
        2 * π * I * (((q * 3 + 1 : ℤ) : ℂ) + 0) * (2 / 3) =
        (-2 * π * I / 3) + (3 * π * I * ((q : ℂ) + 1 / 3) ^ 2 * z) +
          ((2 * q + 1 : ℤ) : ℂ) * (2 * π * I) := by push_cast; ring
    rw [hexp, Complex.exp_add, Complex.exp_add, exp_int_mul_two_pi_I]; push_cast; ring
  have hr2 : (∑' q : ℤ, unaryThetaTerm 0 (2 / 3) (z / 3) (q * 3 + 2)) =
      -3 * Complex.exp (2 * π * I / 3) * g2 z := by
    rw [g2_def, ← ((Equiv.neg ℤ).trans (Equiv.addRight (-1 : ℤ))).tsum_eq, ← tsum_mul_left]
    refine tsum_congr fun q ↦ ?_
    simp only [unaryThetaTerm, Equiv.trans_apply, Equiv.neg_apply, Equiv.coe_addRight]
    have hexp : π * I * ((((-q + -1) * 3 + 2 : ℤ) : ℂ) + 0) ^ 2 * (z / 3) +
        2 * π * I * ((((-q + -1) * 3 + 2 : ℤ) : ℂ) + 0) * (2 / 3) =
        (2 * π * I / 3) + (3 * π * I * ((q : ℂ) + 1 / 3) ^ 2 * z) +
          ((-2 * q - 1 : ℤ) : ℂ) * (2 * π * I) := by push_cast; ring
    rw [hexp, Complex.exp_add, Complex.exp_add, exp_int_mul_two_pi_I]; push_cast; ring
  have hdiff : Complex.exp (-2 * π * I / 3) - Complex.exp (2 * π * I / 3) = -I * Real.sqrt 3 := by
    rw [show -2 * π * I / 3 = ((-(2 * π / 3) : ℝ) : ℂ) * I by push_cast; ring,
      show 2 * π * I / 3 = ((2 * π / 3 : ℝ) : ℂ) * I by push_cast; ring,
      Complex.exp_mul_I, Complex.exp_mul_I, ← ofReal_cos, ← ofReal_cos, ← ofReal_sin,
      ← ofReal_sin, Real.cos_neg, Real.sin_neg, show (2 * π / 3 : ℝ) = π - π / 3 by ring,
      Real.sin_pi_sub, Real.sin_pi_div_three]; push_cast; ring
  rw [hr0, hr1, hr2]
  calc 0 + 3 * Complex.exp (-2 * π * I / 3) * g2 z + -3 * Complex.exp (2 * π * I / 3) * g2 z
      = 3 * (Complex.exp (-2 * π * I / 3) - Complex.exp (2 * π * I / 3)) * g2 z := by ring
    _ = _ := by rw [hdiff]; ring

/-- Identity $g_{0, 1/6}(z/3) = i 3 \sqrt{3} g_0(z)$ for $z \in \mathbb{H}$. -/
theorem unaryTheta_zero_one_sixth_div_three {z : ℂ} (hz : 0 < z.im) :
    unaryTheta 0 (1 / 6) (z / 3) = I * 3 * Real.sqrt 3 * g0 z := by
  have hsplit := unaryTheta_div_three_split 0 (1 / 6) hz; push_cast at hsplit; rw [hsplit]
  have hr0 : (∑' q : ℤ, unaryThetaTerm 0 (1 / 6) (z / 3) (q * 3 + 0)) = 0 :=
    tsum_eq_zero_of_odd fun q ↦ by
      dsimp only [unaryThetaTerm]
      have hexp : π * I * (((-q * 3 + 0 : ℤ) : ℂ) + 0) ^ 2 * (z / 3) +
          2 * π * I * (((-q * 3 + 0 : ℤ) : ℂ) + 0) * (1 / 6) =
          (π * I * (((q * 3 + 0 : ℤ) : ℂ) + 0) ^ 2 * (z / 3) +
            2 * π * I * (((q * 3 + 0 : ℤ) : ℂ) + 0) * (1 / 6)) +
            ((-q : ℤ) : ℂ) * (2 * π * I) := by push_cast; ring
      rw [hexp, Complex.exp_add, exp_int_mul_two_pi_I]; push_cast; ring
  have hr1 : (∑' q : ℤ, unaryThetaTerm 0 (1 / 6) (z / 3) (q * 3 + 1)) =
      3 * Complex.exp (π * I / 3) * g0 z := by
    rw [g0_def, ← tsum_mul_left]; refine tsum_congr fun q ↦ ?_; dsimp only [unaryThetaTerm]
    have hexp : π * I * (((q * 3 + 1 : ℤ) : ℂ) + 0) ^ 2 * (z / 3) +
        2 * π * I * (((q * 3 + 1 : ℤ) : ℂ) + 0) * (1 / 6) =
        (π * I / 3) + (3 * π * I * ((q : ℂ) + 1 / 3) ^ 2 * z) + (q : ℂ) * (π * I) := by
      push_cast; ring
    rw [hexp, Complex.exp_add, Complex.exp_add, exp_int_mul_pi_I]; push_cast; ring
  have hr2 : (∑' q : ℤ, unaryThetaTerm 0 (1 / 6) (z / 3) (q * 3 + 2)) =
      3 * Complex.exp (2 * π * I / 3) * g0 z := by
    rw [g0_def, ← ((Equiv.neg ℤ).trans (Equiv.addRight (-1 : ℤ))).tsum_eq, ← tsum_mul_left]
    refine tsum_congr fun q ↦ ?_
    simp only [unaryThetaTerm, Equiv.trans_apply, Equiv.neg_apply, Equiv.coe_addRight]
    have hexp : π * I * ((((-q + -1) * 3 + 2 : ℤ) : ℂ) + 0) ^ 2 * (z / 3) +
        2 * π * I * ((((-q + -1) * 3 + 2 : ℤ) : ℂ) + 0) * (1 / 6) =
        (2 * π * I / 3) + (3 * π * I * ((q : ℂ) + 1 / 3) ^ 2 * z) +
          ((-q - 1 : ℤ) : ℂ) * (π * I) := by push_cast; ring
    have hpow : (-1 : ℂ) ^ (-q - 1 : ℤ) = -((-1 : ℂ) ^ q) := by
      rw [sub_eq_add_neg, zpow_add₀ (by norm_num), zpow_neg_one, neg_one_zpow_neg]; ring
    rw [hexp, Complex.exp_add, Complex.exp_add, exp_int_mul_pi_I, hpow]; push_cast; ring
  rw [hr0, hr1, hr2]
  calc 0 + 3 * Complex.exp (π * I / 3) * g0 z + 3 * Complex.exp (2 * π * I / 3) * g0 z
      = 3 * (Complex.exp (π * I / 3) + Complex.exp (2 * π * I / 3)) * g0 z := by ring
    _ = _ := by rw [exp_pi_I_div_three_add_two_thirds]; ring

/-- Identity $g_{1/2, 2/3}(z/3) = -i 3 \sqrt{3} g_1(z)$ for $z \in \mathbb{H}$. -/
theorem unaryTheta_half_two_thirds_div_three {z : ℂ} (hz : 0 < z.im) :
    unaryTheta (1 / 2) (2 / 3) (z / 3) = -I * 3 * Real.sqrt 3 * g1 z := by
  have hsplit := unaryTheta_div_three_split (1 / 2) (2 / 3) hz; push_cast at hsplit; rw [hsplit]
  have hr0 : (∑' q : ℤ, unaryThetaTerm (1 / 2) (2 / 3) (z / 3) (q * 3 + 0)) =
      -3 * Complex.exp (2 * π * I / 3) * g1 z := by
    rw [g1_def, show -3 * Complex.exp (2 * π * I / 3) * (-∑' n : ℤ,
        ((n : ℂ) + 1 / 6) * Complex.exp (3 * π * I * ((n : ℂ) + 1 / 6) ^ 2 * z)) =
      (3 * Complex.exp (2 * π * I / 3)) * ∑' n : ℤ,
        ((n : ℂ) + 1 / 6) * Complex.exp (3 * π * I * ((n : ℂ) + 1 / 6) ^ 2 * z) by ring,
      ← tsum_mul_left]
    refine tsum_congr fun q ↦ ?_
    dsimp only [unaryThetaTerm]
    have hexp : π * I * (((q * 3 + 0 : ℤ) : ℂ) + 1 / 2) ^ 2 * (z / 3) +
        2 * π * I * (((q * 3 + 0 : ℤ) : ℂ) + 1 / 2) * (2 / 3) =
        (2 * π * I / 3) + (3 * π * I * ((q : ℂ) + 1 / 6) ^ 2 * z) +
          ((2 * q : ℤ) : ℂ) * (2 * π * I) := by push_cast; ring
    rw [hexp, Complex.exp_add, Complex.exp_add, exp_int_mul_two_pi_I]; push_cast; ring
  have hr1 : (∑' q : ℤ, unaryThetaTerm (1 / 2) (2 / 3) (z / 3) (q * 3 + 1)) = 0 :=
    tsum_eq_zero_of_shift_neg fun q ↦ by
      dsimp only [unaryThetaTerm]
      have hexp : π * I * ((((-q + -1) * 3 + 1 : ℤ) : ℂ) + 1 / 2) ^ 2 * (z / 3) +
          2 * π * I * ((((-q + -1) * 3 + 1 : ℤ) : ℂ) + 1 / 2) * (2 / 3) =
          (π * I * (((q * 3 + 1 : ℤ) : ℂ) + 1 / 2) ^ 2 * (z / 3) +
            2 * π * I * (((q * 3 + 1 : ℤ) : ℂ) + 1 / 2) * (2 / 3)) +
            ((-4 * q - 2 : ℤ) : ℂ) * (2 * π * I) := by push_cast; ring
      rw [hexp, Complex.exp_add, exp_int_mul_two_pi_I]; push_cast; ring
  have hr2 : (∑' q : ℤ, unaryThetaTerm (1 / 2) (2 / 3) (z / 3) (q * 3 + 2)) =
      3 * Complex.exp (-2 * π * I / 3) * g1 z := by
    rw [g1_def, mul_neg, ← tsum_mul_left, ← tsum_neg,
      ← ((Equiv.neg ℤ).trans (Equiv.addRight (-1 : ℤ))).tsum_eq]
    refine tsum_congr fun q ↦ ?_
    simp only [unaryThetaTerm, Equiv.trans_apply, Equiv.neg_apply, Equiv.coe_addRight]
    have hexp : π * I * ((((-q + -1) * 3 + 2 : ℤ) : ℂ) + 1 / 2) ^ 2 * (z / 3) +
        2 * π * I * ((((-q + -1) * 3 + 2 : ℤ) : ℂ) + 1 / 2) * (2 / 3) =
        (-2 * π * I / 3) + (3 * π * I * ((q : ℂ) + 1 / 6) ^ 2 * z) +
          ((-2 * q : ℤ) : ℂ) * (2 * π * I) := by push_cast; ring
    rw [hexp, Complex.exp_add, Complex.exp_add, exp_int_mul_two_pi_I]; push_cast; ring
  have hdiff : Complex.exp (-2 * π * I / 3) - Complex.exp (2 * π * I / 3) = -I * Real.sqrt 3 := by
    rw [show -2 * π * I / 3 = ((-(2 * π / 3) : ℝ) : ℂ) * I by push_cast; ring,
      show 2 * π * I / 3 = ((2 * π / 3 : ℝ) : ℂ) * I by push_cast; ring,
      Complex.exp_mul_I, Complex.exp_mul_I, ← ofReal_cos, ← ofReal_cos, ← ofReal_sin,
      ← ofReal_sin, Real.cos_neg, Real.sin_neg, show (2 * π / 3 : ℝ) = π - π / 3 by ring,
      Real.sin_pi_sub, Real.sin_pi_div_three]; push_cast; ring
  rw [hr0, hr1, hr2]
  calc -3 * Complex.exp (2 * π * I / 3) * g1 z + 0 + 3 * Complex.exp (-2 * π * I / 3) * g1 z
      = 3 * (Complex.exp (-2 * π * I / 3) - Complex.exp (2 * π * I / 3)) * g1 z := by ring
    _ = _ := by rw [hdiff]; ring

/-! ### 3. Eichler Period Integrals (Theorem 2.4 and Lemma 2.5) -/

/-- Scaling of the Eichler period integral under $z \mapsto 3z$. -/
theorem eichlerIntegral_comp_three_mul (g : ℂ → ℂ) {τ : ℂ} (hτ : 0 < τ.im) :
    eichlerIntegral (fun z ↦ g (3 * z)) τ =
      (1 / (Real.sqrt 3 : ℂ)) * eichlerIntegral g (3 * τ) := by
  rw [eichlerIntegral_def, eichlerIntegral_def]
  have himg : (fun v : ℝ ↦ 3 * v) '' Set.Ioi (2 * τ.im) = Set.Ioi (2 * (3 * τ).im) := by
    ext w; simp only [Set.mem_image, Set.mem_Ioi, mul_im, re_ofNat, im_ofNat, zero_mul, add_zero]
    exact ⟨by rintro ⟨v, hv, rfl⟩; linarith, fun hw ↦ ⟨w / 3, by linarith, by ring⟩⟩
  rw [← himg, MeasureTheory.integral_image_eq_integral_abs_deriv_smul (f' := fun _ ↦ 3)
    measurableSet_Ioi
    (fun v _ ↦ (((hasDerivAt_id' v).const_mul 3).congr_deriv (mul_one 3)).hasDerivWithinAt)
    (fun _ _ _ _ h ↦ mul_left_cancel₀ three_ne_zero h),
    mul_left_comm (1 / (Real.sqrt 3 : ℂ)) I]
  congr 1
  rw [← MeasureTheory.integral_const_mul]
  refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi
    fun (v : ℝ) (hv : v ∈ Set.Ioi (2 * τ.im)) ↦ ?_
  have hv0 : 0 < v := (by linarith : 0 < 2 * τ.im).trans hv
  simp only [abs_of_pos (by norm_num : (0 : ℝ) < 3), real_smul, ofReal_ofNat]
  rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 3) v, ofReal_mul]
  have h3 : (3 : ℂ) = (Real.sqrt 3 : ℂ) * (Real.sqrt 3 : ℂ) := by
    rw [← ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
  have hsq3 : (Real.sqrt 3 : ℂ) ≠ 0 := ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (by norm_num))
  push_cast; rw [show -(3 * τ) + I * ((3 : ℂ) * (v : ℂ)) = 3 * (-τ + I * (v : ℂ)) by ring]
  calc g (3 * (-τ + I * (v : ℂ))) / (Real.sqrt v : ℂ)
      = 1 / (Real.sqrt 3 : ℂ) * (((Real.sqrt 3 : ℂ) * (Real.sqrt 3 : ℂ)) *
          (g (3 * (-τ + I * (v : ℂ))) / ((Real.sqrt 3 : ℂ) * (Real.sqrt v : ℂ)))) := by field_simp
    _ = _ := by rw [← h3]

/-- Scaling of the Eichler period integral under $z \mapsto z/3$. -/
theorem eichlerIntegral_comp_div_three (g : ℂ → ℂ) {τ : ℂ} (hτ : 0 < τ.im) :
    eichlerIntegral (fun z ↦ g (z / 3)) τ =
      (Real.sqrt 3 : ℂ) * eichlerIntegral g (τ / 3) := by
  have hτ3 : 0 < (τ / 3).im := by rw [div_ofNat_im]; positivity
  have h := eichlerIntegral_comp_three_mul (fun z ↦ g (z / 3)) hτ3
  rw [show (fun z : ℂ ↦ g (3 * z / 3)) = g from funext fun z ↦ by congr 1; field_simp,
    show 3 * (τ / 3) = τ by field_simp] at h
  have hsq3 : (Real.sqrt 3 : ℂ) ≠ 0 := ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (by norm_num))
  rw [h, ← mul_assoc, mul_one_div_cancel hsq3, one_mul]

private lemma mul_integral_exp_div_sqrt_eq (r : ℝ) {y : ℝ} (hy : 0 < y) :
    (r : ℂ) * (∫ v in Set.Ioi (2 * y), (Real.exp (-π * r ^ 2 * v) / Real.sqrt v : ℝ)) =
      sgnZero r - zwegersErf (r * Real.sqrt (2 * y)) := by
  have hpos : ∀ s : ℝ, 0 < s →
      (s : ℂ) * (∫ v in Set.Ioi (2 * y), (Real.exp (-π * s ^ 2 * v) / Real.sqrt v : ℝ)) =
        1 - zwegersErf (s * Real.sqrt (2 * y)) := by
    intro s hs
    have himg : (fun v : ℝ ↦ s ^ 2 * v) '' Set.Ioi (2 * y) = Set.Ioi (2 * s ^ 2 * y) := by
      ext w; simp only [Set.mem_image, Set.mem_Ioi]
      exact ⟨by rintro ⟨v, hv, rfl⟩; nlinarith [sq_pos_of_pos hs],
        fun hw ↦ ⟨w / s ^ 2, by rw [lt_div_iff₀ (sq_pos_of_pos hs)]; linarith,
          mul_div_cancel₀ w (sq_pos_of_pos hs).ne'⟩⟩
    have hsub : (∫ w in Set.Ioi (2 * s ^ 2 * y), w ^ (-(1 / 2 : ℝ)) * Real.exp (-π * w)) =
        ∫ v in Set.Ioi (2 * y), |(s ^ 2 : ℝ)| •
          ((s ^ 2 * v) ^ (-(1 / 2 : ℝ)) * Real.exp (-π * (s ^ 2 * v))) := by
      rw [← himg, MeasureTheory.integral_image_eq_integral_abs_deriv_smul (f' := fun _ ↦ s ^ 2)
        measurableSet_Ioi
        (fun v _ ↦ ((hasDerivAt_id' v).const_mul (s ^ 2)).congr_deriv (by simp) |>.hasDerivWithinAt)
        (fun _ _ _ _ h ↦ mul_left_cancel₀ (sq_pos_of_pos hs).ne' h)]
    have hreal_int : s * (∫ v in Set.Ioi (2 * y), Real.exp (-π * s ^ 2 * v) / Real.sqrt v) =
        zwegersBeta ((s * Real.sqrt (2 * y)) ^ 2) := by
      rw [show (s * Real.sqrt (2 * y)) ^ 2 = 2 * s ^ 2 * y by
        rw [mul_pow, Real.sq_sqrt (by positivity)]; ring, zwegersBeta_def, hsub,
        ← MeasureTheory.integral_const_mul]
      refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun v hv ↦ ?_
      have hv0 : 0 < v := (by positivity : 0 < 2 * y).trans hv
      simp only [abs_of_pos (sq_pos_of_pos hs), smul_eq_mul]
      rw [Real.sqrt_eq_rpow, div_eq_mul_inv, ← Real.rpow_neg hv0.le,
        Real.mul_rpow (sq_nonneg s) hv0.le, ← Real.rpow_two, ← Real.rpow_mul hs.le,
        show (2 : ℝ) * -(1 / 2 : ℝ) = -1 by norm_num, Real.rpow_neg_one]
      field_simp; norm_cast
    have herf := zwegersErf_real (s * Real.sqrt (2 * y))
    have hpos_mul : 0 < s * Real.sqrt (2 * y) := mul_pos hs (Real.sqrt_pos.mpr (by positivity))
    simp only [hpos_mul, ↓reduceIte, one_mul] at herf
    rw [← ofReal_mul, hreal_int, ← ofReal_mul, herf]; ring
  rcases lt_trichotomy r 0 with hr | rfl | hr
  · have hneg := hpos (-r) (by linarith)
    rw [ofReal_neg, neg_sq, show (-↑r : ℂ) * ↑(Real.sqrt (2 * y)) =
      -(↑r * ↑(Real.sqrt (2 * y))) by ring, zwegersErf_neg] at hneg
    have hsgn : sgnZero r = -1 := by dsimp only [sgnZero]; simp [not_lt.mpr hr.le, hr]
    rw [hsgn]; linear_combination -hneg
  · simp [sgnZero, zwegersErf_def]
  · have hsgn : sgnZero r = 1 := by dsimp only [sgnZero]; simp [hr]
    rw [hsgn]; exact hpos r hr

private lemma eichlerIntegral_unaryTheta (α β : ℝ) {τ : ℂ} (hτ : 0 < τ.im) :
    eichlerIntegral (unaryTheta α β) τ =
      I * ∑' n : ℤ,
        (sgnZero ((n : ℝ) + α) - zwegersErf (((n : ℝ) + α) * Real.sqrt (2 * τ.im))) *
          Complex.exp (-π * I * ((n : ℂ) + α) ^ 2 * τ + 2 * π * I * ((n : ℂ) + α) * β) := by
  rw [eichlerIntegral_def]; congr 1
  let y : ℝ := τ.im
  let F : ℤ → ℝ → ℂ := fun n v ↦
    ((n : ℂ) + α) *
      Complex.exp (-π * I * ((n : ℂ) + α) ^ 2 * τ + 2 * π * I * ((n : ℂ) + α) * β) *
      (Real.exp (-π * ((n : ℝ) + α) ^ 2 * v) / Real.sqrt v : ℝ)
  have hintegrand : ∀ v : ℝ,
      unaryTheta α β (-τ + I * (v : ℂ)) / (Real.sqrt v : ℂ) = ∑' n : ℤ, F n v := fun v ↦ by
    rw [unaryTheta_def, ← tsum_div_const]; refine tsum_congr fun n ↦ ?_; dsimp only [F]; push_cast
    rw [show π * I * ((n : ℂ) + α) ^ 2 * (-τ + I * v) + 2 * π * I * ((n : ℂ) + α) * β =
      (-π * I * ((n : ℂ) + α) ^ 2 * τ + 2 * π * I * ((n : ℂ) + α) * β) +
        (-π * ((n : ℂ) + α) ^ 2 * v) by ring_nf; simp [I_sq]; ring, Complex.exp_add]
    ring
  have hF_meas : ∀ n : ℤ,
      AEStronglyMeasurable (F n) (volume.restrict (Set.Ioi (2 * y))) := fun n ↦ by
    refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
    refine continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn ?_)
    exact ContinuousOn.div (by fun_prop) (by fun_prop) fun v hv ↦
      (Real.sqrt_pos.mpr ((by positivity : 0 < 2 * y).trans hv)).ne'
  have hF_int : ∀ n : ℤ, IntegrableOn (F n) (Set.Ioi (2 * y)) := by
    intro n
    rcases eq_or_ne ((n : ℝ) + α) 0 with hzero | hne
    · have : F n = fun _ ↦ 0 := funext fun _ ↦ by dsimp only [F]; norm_cast; simp [hzero]
      rw [this]; exact integrableOn_zero
    · have hc : -π * ((n : ℝ) + α) ^ 2 < 0 := by
        have := sq_pos_of_ne_zero hne; nlinarith [Real.pi_pos]
      refine ((integrableOn_exp_mul_Ioi hc (2 * y)).const_mul
        (‖((n : ℂ) + α) *
            Complex.exp (-π * I * ((n : ℂ) + α) ^ 2 * τ + 2 * π * I * ((n : ℂ) + α) * β)‖ *
          (1 / Real.sqrt (2 * y)))).mono' (hF_meas n) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
      have hv' : 2 * y < v := hv
      dsimp only [F]; rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      have hsq : 1 / Real.sqrt v ≤ 1 / Real.sqrt (2 * y) :=
        one_div_le_one_div_of_le (Real.sqrt_pos.mpr (by positivity)) (Real.sqrt_le_sqrt hv'.le)
      calc ‖((n : ℂ) + α) *
              Complex.exp (-π * I * ((n : ℂ) + α) ^ 2 * τ + 2 * π * I * ((n : ℂ) + α) * β)‖ *
            (Real.exp (-π * ((n : ℝ) + α) ^ 2 * v) / Real.sqrt v)
          = ‖((n : ℂ) + α) *
              Complex.exp (-π * I * ((n : ℂ) + α) ^ 2 * τ + 2 * π * I * ((n : ℂ) + α) * β)‖ *
            (1 / Real.sqrt v) * Real.exp (-π * ((n : ℝ) + α) ^ 2 * v) := by ring
        _ ≤ _ := by gcongr
  have hF_sum : Summable fun n : ℤ ↦ ∫ v in Set.Ioi (2 * y), ‖F n v‖ := by
    let B : ℤ → ℝ := fun n ↦
      if |(n : ℝ) + α| < 1 then ∫ v in Set.Ioi (2 * y), ‖F n v‖
      else (1 / (π * Real.sqrt (2 * y))) * Real.exp (-π * y * ((n : ℝ) + α) ^ 2)
    have hfin : {n : ℤ | |(n : ℝ) + α| < 1}.Finite :=
      (Set.finite_Icc (⌈-α - 1⌉ : ℤ) (⌊-α + 1⌋ : ℤ)).subset fun n hn ↦ by
        change |(n : ℝ) + α| < 1 at hn; rw [abs_lt] at hn; rw [Set.mem_Icc]
        exact ⟨Int.ceil_le.mpr (by linarith), Int.le_floor.mpr (by linarith)⟩
    have hB_sum : Summable B := by
      refine ((summable_exp_neg_mul_int_add_sq (mul_pos Real.pi_pos hτ) α).mul_left
        (1 / (π * Real.sqrt (2 * y)))).congr_cofinite ?_
      rw [Filter.EventuallyEq, Filter.eventually_cofinite]
      exact hfin.subset fun n hn ↦ by
        simp only [y, B, Set.mem_ofPred_eq] at hn ⊢
        by_contra hge; exact hn (by simp [hge])
    refine hB_sum.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) fun n ↦ ?_
    dsimp only [B]; split_ifs with hlt
    · exact le_rfl
    · push Not at hlt
      have hne : (n : ℝ) + α ≠ 0 := by
        intro hzero
        rw [hzero, abs_zero] at hlt
        linarith
      have hc : -π * ((n : ℝ) + α) ^ 2 < 0 := by
        have := sq_pos_of_ne_zero hne; nlinarith [Real.pi_pos]
      have hconst : ‖((n : ℂ) + α) *
          Complex.exp (-π * I * ((n : ℂ) + α) ^ 2 * τ + 2 * π * I * ((n : ℂ) + α) * β)‖ =
          |(n : ℝ) + α| * Real.exp (π * y * ((n : ℝ) + α) ^ 2) := by
        rw [norm_mul, Complex.norm_exp, ← ofReal_intCast, ← ofReal_add, Complex.norm_real,
          Real.norm_eq_abs]
        congr 2
        simp only [y, add_re, neg_re, neg_im, mul_re, mul_im, ofReal_re, ofReal_im, re_ofNat,
          im_ofNat, I_re, I_im, sq]
        ring
      have hm : (∫ v in Set.Ioi (2 * y), ‖F n v‖) ≤
          ∫ v in Set.Ioi (2 * y),
            (|(n : ℝ) + α| * Real.exp (π * y * ((n : ℝ) + α) ^ 2) * (1 / Real.sqrt (2 * y))) *
              Real.exp (-π * ((n : ℝ) + α) ^ 2 * v) := by
        refine MeasureTheory.setIntegral_mono_on (hF_int n).norm
          ((integrableOn_exp_mul_Ioi hc (2 * y)).const_mul
            (|(n : ℝ) + α| * Real.exp (π * y * ((n : ℝ) + α) ^ 2) * (1 / Real.sqrt (2 * y))))
          measurableSet_Ioi fun v hv ↦ ?_
        have hv' : 2 * y < v := hv
        dsimp only [F]
        rw [norm_mul, hconst, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
        have hsq : 1 / Real.sqrt v ≤ 1 / Real.sqrt (2 * y) :=
          one_div_le_one_div_of_le (Real.sqrt_pos.mpr (by positivity)) (Real.sqrt_le_sqrt hv'.le)
        calc |(n : ℝ) + α| * Real.exp (π * y * ((n : ℝ) + α) ^ 2) *
              (Real.exp (-π * ((n : ℝ) + α) ^ 2 * v) / Real.sqrt v)
            = |(n : ℝ) + α| * Real.exp (π * y * ((n : ℝ) + α) ^ 2) * (1 / Real.sqrt v) *
                Real.exp (-π * ((n : ℝ) + α) ^ 2 * v) := by ring
          _ ≤ _ := by gcongr
      refine hm.trans ?_
      rw [MeasureTheory.integral_const_mul, integral_exp_mul_Ioi hc (2 * y)]
      have hsq_eq : ((n : ℝ) + α) ^ 2 = |(n : ℝ) + α| ^ 2 := (sq_abs _).symm
      have habs_pos : 0 < |(n : ℝ) + α| := by linarith
      have hexp_mul : Real.exp (π * y * |(n : ℝ) + α| ^ 2) *
          Real.exp (-π * |(n : ℝ) + α| ^ 2 * (2 * y)) =
          Real.exp (-π * y * |(n : ℝ) + α| ^ 2) := by
        rw [← Real.exp_add]; congr 1; ring
      calc (|(n : ℝ) + α| * Real.exp (π * y * ((n : ℝ) + α) ^ 2) * (1 / Real.sqrt (2 * y))) *
            (-Real.exp (-π * ((n : ℝ) + α) ^ 2 * (2 * y)) / (-π * ((n : ℝ) + α) ^ 2))
          = (1 / |(n : ℝ) + α|) * (1 / (π * Real.sqrt (2 * y))) *
              (Real.exp (π * y * |(n : ℝ) + α| ^ 2) *
                Real.exp (-π * |(n : ℝ) + α| ^ 2 * (2 * y))) := by
            rw [hsq_eq]; field_simp
        _ = (1 / |(n : ℝ) + α|) *
              ((1 / (π * Real.sqrt (2 * y))) * Real.exp (-π * y * ((n : ℝ) + α) ^ 2)) := by
            rw [hexp_mul, ← hsq_eq]; ring
        _ ≤ 1 * ((1 / (π * Real.sqrt (2 * y))) * Real.exp (-π * y * ((n : ℝ) + α) ^ 2)) := by
            gcongr; exact div_le_one_of_le₀ hlt habs_pos.le
        _ = _ := one_mul _
  simp_rw [hintegrand]
  rw [← (hasSum_integral_of_summable_integral_norm hF_int hF_sum).tsum_eq]
  refine tsum_congr fun n ↦ ?_
  dsimp only [F]
  rcases eq_or_ne ((n : ℝ) + α) 0 with hzero | hne
  · have hzeroc : ((n : ℂ) + α) = 0 := by exact_mod_cast hzero
    simp [hzero, hzeroc, sgnZero, zwegersErf_def, tsum_zero]
  · have h_aesm : AEStronglyMeasurable
        (fun v : ℝ ↦ Real.exp (-π * ((n : ℝ) + α) ^ 2 * v) / Real.sqrt v)
        (volume.restrict (Set.Ioi (2 * y))) := by
      refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
      exact ContinuousOn.div (by fun_prop) (by fun_prop) fun v hv ↦
        (Real.sqrt_pos.mpr ((by positivity : 0 < 2 * y).trans hv)).ne'
    have hint_real : IntegrableOn
        (fun v : ℝ ↦ Real.exp (-π * ((n : ℝ) + α) ^ 2 * v) / Real.sqrt v) (Set.Ioi (2 * y)) := by
      have hc : -π * ((n : ℝ) + α) ^ 2 < 0 := by
        have := sq_pos_of_ne_zero hne; nlinarith [Real.pi_pos]
      refine ((integrableOn_exp_mul_Ioi hc (2 * y)).const_mul (1 / Real.sqrt (2 * y))).mono'
        h_aesm ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
      have hv' : 2 * y < v := hv
      rw [Real.norm_of_nonneg (by positivity), div_eq_inv_mul]
      have hsq : (Real.sqrt v)⁻¹ ≤ 1 / Real.sqrt (2 * y) := by
        rw [one_div]; exact inv_anti₀ (Real.sqrt_pos.mpr (by positivity)) (Real.sqrt_le_sqrt hv'.le)
      exact mul_le_mul_of_nonneg_right hsq (Real.exp_pos _).le
    have hcomm := Complex.ofRealCLM.integral_comp_comm hint_real
    simp only [Complex.ofRealCLM_apply] at hcomm
    rw [MeasureTheory.integral_const_mul, hcomm,
      show ((n : ℂ) + α) = (((n : ℝ) + α : ℝ) : ℂ) by push_cast; ring,
      mul_comm (((n : ℝ) + α : ℝ) : ℂ) (Complex.exp _), mul_assoc (Complex.exp _),
      mul_integral_exp_div_sqrt_eq ((n : ℝ) + α) hτ, mul_comm (Complex.exp _)]
    push_cast; rfl

/-- Theorem 2.4 (`thm:gabints`): Eichler integral of $g_{a+1/2, b+1/2}$ for $a \in (-1/2, 1/2)$,
$b \in \mathbb{R}$, and $\tau \in \mathbb{H}$. -/
theorem eichlerIntegral_unaryTheta_half_add {a : ℝ} (ha₁ : -1 / 2 < a) (ha₂ : a < 1 / 2)
    (b : ℝ) {τ : ℂ} (hτ : 0 < τ.im) :
    eichlerIntegral (unaryTheta (a + 1 / 2) (b + 1 / 2)) τ =
      -Complex.exp (-π * I * a ^ 2 * τ + 2 * π * I * a * (b + 1 / 2)) *
        zwegersR (a * τ - b) τ := by
  have hcast1 : ((a + 1 / 2 : ℝ) : ℂ) = (a : ℂ) + 1 / 2 := by push_cast; ring
  have hcast2 : ((b + 1 / 2 : ℝ) : ℂ) = (b : ℂ) + 1 / 2 := by push_cast; ring
  rw [← hcast1, ← hcast2, eichlerIntegral_unaryTheta (a + 1 / 2) (b + 1 / 2) hτ,
    zwegersR_eq_tsum]
  simp_rw [← tsum_mul_left]
  refine tsum_congr fun n ↦ ?_
  dsimp only [zwegersRTerm]
  have hsgn : sgnZero ((n : ℝ) + (a + 1 / 2)) = if 0 ≤ n then (1 : ℂ) else -1 := by
    dsimp only [sgnZero]
    rcases lt_or_ge n 0 with hn | hn
    · have hn1 : (n : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hn
      have hlt : (n : ℝ) + (a + 1 / 2) < 0 := by linarith
      rw [ite_eq_right (not_lt.mpr hlt.le), ite_eq_left hlt, ite_eq_right (not_le.mpr hn)]
    · have hn0 : (0 : ℝ) ≤ n := by exact_mod_cast hn
      have hgt : 0 < (n : ℝ) + (a + 1 / 2) := by linarith
      rw [ite_eq_left hgt, ite_eq_left hn]
  have him : ((a : ℂ) * τ - (b : ℂ)).im / τ.im = a := by
    simp only [sub_im, mul_im, ofReal_re, ofReal_im, zero_mul, add_zero, sub_zero]
    exact mul_div_cancel_right₀ a hτ.ne'
  simp only [ofReal_intCast]
  rw [hsgn, ← ofReal_div, him, hcast1, hcast2, ← add_assoc (n : ℂ) (a : ℂ) (1 / 2)]
  have hexp : (-π * I * ((n : ℂ) + (a : ℂ) + 1 / 2) ^ 2 * τ +
        2 * π * I * ((n : ℂ) + (a : ℂ) + 1 / 2) * ((b : ℂ) + 1 / 2)) =
      (-π * I * (a : ℂ) ^ 2 * τ + 2 * π * I * (a : ℂ) * ((b : ℂ) + 1 / 2)) +
        (-π * I * ((n : ℂ) + 1 / 2) ^ 2 * τ -
          2 * π * I * ((n : ℂ) + 1 / 2) * ((a : ℂ) * τ - (b : ℂ))) +
        (n : ℂ) * (π * I) + π * I / 2 := by ring
  rw [hexp, Complex.exp_add, Complex.exp_add, Complex.exp_add,
    exp_int_mul_pi_I, exp_pi_I_div_two,
    show (n : ℂ) + (a : ℂ) + 1 / 2 = (n : ℂ) + 1 / 2 + (a : ℂ) by ring]
  ring_nf; simp only [I_sq]; ring

/-- Lemma 2.5 (`lem:Rext`): boundary extension at $a = -1/2$ expressing
$R(-\tau/2 - b; \tau)$ via the Eichler integral of $g_{0, b+1/2}$ for $b \in \mathbb{R}$ and
$\tau \in \mathbb{H}$. -/
theorem zwegersR_neg_half_div_two_sub (b : ℝ) {τ : ℂ} (hτ : 0 < τ.im) :
    zwegersR (-τ / 2 - b) τ =
      Complex.exp (π * I * τ / 4 + π * I * b) -
        Complex.exp (π * I * τ / 4 + π * I * (b + 1 / 2)) *
          eichlerIntegral (unaryTheta 0 (b + 1 / 2)) τ := by
  have hcast : ((b + 1 / 2 : ℝ) : ℂ) = (b : ℂ) + 1 / 2 := by push_cast; ring
  rw [← ofReal_zero, ← hcast, eichlerIntegral_unaryTheta 0 (b + 1 / 2) hτ]
  have him : (-τ / 2 - (b : ℂ)).im / τ.im = -(1 / 2 : ℝ) := by
    simp only [sub_im, neg_div, neg_im, div_ofNat_im, ofReal_im, sub_zero]; field_simp [hτ.ne']
  let S : ℤ → ℂ := fun n ↦
    (sgnZero (n : ℝ) - zwegersErf ((n : ℝ) * Real.sqrt (2 * τ.im))) * (-1 : ℂ) ^ n *
      Complex.exp (-π * I * ((n : ℂ) + 1 / 2) ^ 2 * τ -
        2 * π * I * ((n : ℂ) + 1 / 2) * (-τ / 2 - b))
  have hterm_eq : ∀ n : ℤ,
      zwegersRTerm (-τ / 2 - b) τ n =
        (if n = 0 then Complex.exp (π * I * τ / 4 + π * I * b) else 0) + S n := by
    intro n; dsimp only [S, zwegersRTerm]; rw [← ofReal_div, him]; push_cast
    have hzero : ((n : ℂ) + 1 / 2 + -(1 / 2 : ℂ)) = (n : ℂ) := by ring
    rw [hzero]
    by_cases hn : n = 0
    · subst hn; dsimp only [sgnZero]
      simp only [↓reduceIte, Int.cast_zero, lt_irrefl, zero_sub, le_refl, zpow_zero, mul_one,
        zero_add]
      ring_nf
    · simp [hn, if_nonneg_eq_sgnZero hn]
  have hzero_sum :
      Summable fun n : ℤ ↦ if n = 0 then Complex.exp (π * I * τ / 4 + π * I * b) else 0 :=
    summable_of_ne_finset_zero (s := {0}) fun n hn ↦ by
      rw [Finset.mem_singleton] at hn; simp [hn]
  have hS_sum : Summable S :=
    ((summable_zwegersR_term (-τ / 2 - b) hτ).add hzero_sum.neg).congr
      fun n ↦ by simp only [hterm_eq n]; by_cases hn : n = 0 <;> simp [hn]
  have hzero_eq : (∑' n : ℤ, if n = 0 then Complex.exp (π * I * τ / 4 + π * I * b) else 0) =
      Complex.exp (π * I * τ / 4 + π * I * b) :=
    tsum_eq_single (0 : ℤ) (fun _ hn ↦ ite_eq_right hn)
  have hsplit : zwegersR (-τ / 2 - b) τ =
      Complex.exp (π * I * τ / 4 + π * I * b) + ∑' n : ℤ, S n := by
    rw [zwegersR_eq_tsum, ← hzero_eq, ← hzero_sum.tsum_add hS_sum]
    exact tsum_congr hterm_eq
  rw [hsplit, sub_eq_add_neg]; congr 1
  rw [← neg_mul, ← mul_assoc, mul_comm (-Complex.exp _) I, mul_assoc I]
  simp_rw [← tsum_mul_left]
  refine tsum_congr fun n ↦ ?_; dsimp only [S]
  simp only [add_zero, ofReal_zero]
  have hexp : (π * I * τ / 4 + π * I * ((b + 1 / 2 : ℝ) : ℂ)) +
      (-π * I * (n : ℂ) ^ 2 * τ + 2 * π * I * (n : ℂ) * ((b + 1 / 2 : ℝ) : ℂ)) =
      (-π * I * ((n : ℂ) + 1 / 2) ^ 2 * τ -
        2 * π * I * ((n : ℂ) + 1 / 2) * (-τ / 2 - b)) +
        (n : ℂ) * (π * I) + π * I / 2 := by push_cast; ring
  have hexp_eq :
      Complex.exp (π * I * τ / 4 + π * I * ((b + 1 / 2 : ℝ) : ℂ)) *
        Complex.exp (-π * I * (n : ℂ) ^ 2 * τ + 2 * π * I * (n : ℂ) * ((b + 1 / 2 : ℝ) : ℂ)) =
      Complex.exp (-π * I * ((n : ℂ) + 1 / 2) ^ 2 * τ -
        2 * π * I * ((n : ℂ) + 1 / 2) * (-τ / 2 - b)) * ((-1 : ℂ) ^ n * I) := by
    rw [← Complex.exp_add, hexp, Complex.exp_add, Complex.exp_add,
      exp_int_mul_pi_I, exp_pi_I_div_two]; ring
  calc (sgnZero (n : ℝ) - zwegersErf ((n : ℝ) * Real.sqrt (2 * τ.im))) * (-1 : ℂ) ^ n *
        Complex.exp (-π * I * ((n : ℂ) + 1 / 2) ^ 2 * τ -
          2 * π * I * ((n : ℂ) + 1 / 2) * (-τ / 2 - b))
      = -I * (sgnZero (n : ℝ) - zwegersErf ((n : ℝ) * Real.sqrt (2 * τ.im))) *
          (Complex.exp (-π * I * ((n : ℂ) + 1 / 2) ^ 2 * τ -
            2 * π * I * ((n : ℂ) + 1 / 2) * (-τ / 2 - b)) * ((-1 : ℂ) ^ n * I)) := by
        ring_nf; simp [I_sq]; ring
    _ = -I * (sgnZero (n : ℝ) - zwegersErf ((n : ℝ) * Real.sqrt (2 * τ.im))) *
          (Complex.exp (π * I * τ / 4 + π * I * ((b + 1 / 2 : ℝ) : ℂ)) *
            Complex.exp (-π * I * (n : ℂ) ^ 2 * τ +
              2 * π * I * (n : ℂ) * ((b + 1 / 2 : ℝ) : ℂ))) := by rw [hexp_eq]
    _ = _ := by ring

end Papers.arxiv_2510_21157
