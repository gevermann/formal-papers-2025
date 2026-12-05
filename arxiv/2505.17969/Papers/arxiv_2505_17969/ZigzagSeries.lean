module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lorenzo Poggioni, Didier Clamond, Yves
   D'Angelo, "A new class of finite difference methods: The zigzag schemes", arXiv:2505.17969
   (v1), https://arxiv.org/abs/2505.17969v1. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2505_17969.ZigzagSigma

import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Wallis
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Complex and Real Power Series Identities for Zigzag $\sigma$-Factors

Formalization of the Wallis square-root decay asymptotic in Section 4.1 (`zigzag.tex`, line 471)
and the power series expansions in Section 4.2 (`zigzag.tex`, Equations (30)–(31)) of Lorenzo
Poggioni, Didier Clamond, and Yves D'Angelo, *"A new class of finite difference methods: The
zigzag schemes"*, `arXiv:2505.17969v1` (2025), under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main declarations

* `Papers.arxiv_2505_17969.tendsto_centralBinom_mul_sqrt`,
  `Papers.arxiv_2505_17969.tendsto_abs_zigzagCoeffInf_even_mul_sqrt`,
  `Papers.arxiv_2505_17969.tendsto_abs_zigzagCoeffInf_odd_mul_sqrt`: Wallis square-root decay
  asymptotics $|Z_\infty^{2\ell}| \sqrt{\pi \ell} \to 1$ and
  $|Z_\infty^{2\ell + 1}| \sqrt{\pi \ell} \to 1$ as $\ell \to \infty$.
* `Papers.arxiv_2505_17969.tsum_zigzagArsinhTermC_eq_of_closedBall`,
  `Papers.arxiv_2505_17969.tsum_zigzagLogHalfTermC_eq_of_closedBall`: complex power series
  identities for $\log(w + (1 + w^2)^{1/2})$ and $\log((1 + (1 + w^2)^{1/2}) / 2)$ across the
  entire closed unit disk $\|w\| \le 1$.
* `Papers.arxiv_2505_17969.hasSum_zigzagArsinhTerm`,
  `Papers.arxiv_2505_17969.hasSum_zigzagArsinhTerm_log`,
  `Papers.arxiv_2505_17969.hasSum_zigzagLogHalfTerm`: real power series expansions for
  $\mathrm{arcsinh}(X)$ and $\log((1 + \sqrt{1 + X^2}) / 2)$ on $|X| \le 1$.

## Source correspondence

`zigzag.tex` (`arXiv:2505.17969v1`):
* Section 4.1 (`\label{ZZ}`, following Equation (26) `\eqref{vanishingZZcoeffsEq}`, line 471):
  `tendsto_centralBinom_mul_sqrt`, `tendsto_abs_zigzagCoeffInf_even_mul_sqrt`,
  `tendsto_abs_zigzagCoeffInf_odd_mul_sqrt`.
* Section 4.2 (Equation (30), lines 508–509): `zigzagArsinhTermC`,
  `tsum_zigzagArsinhTermC_eq_of_closedBall`, `hasSum_zigzagArsinhTerm`,
  `hasSum_zigzagArsinhTerm_log`.
* Section 4.2 (Equation (31), lines 510–511): `zigzagLogHalfTermC`,
  `tsum_zigzagLogHalfTermC_eq_of_closedBall`, `hasSum_zigzagLogHalfTerm`.

## Formalization Notes

* Equation (30) factorial denominator typo documented in `ZigzagSigma.lean`; repaired series
  proved here.
-/

@[expose] public section

open Filter Finset
open scoped Topology

namespace Papers.arxiv_2505_17969

/-! ### Central Binomial Coefficients and Majorant Bounds -/

/-- Normalized alternating central binomial coefficient
`(-1)^m (2m)! / (4^m (m!)^2) = \binom{-1/2}{m}` in `\mathbb{C}`. -/
noncomputable def centralBinomC (m : ℕ) : ℂ :=
  (-1 : ℂ) ^ m * (Nat.factorial (2 * m) : ℂ) /
    ((4 : ℂ) ^ m * ((Nat.factorial m : ℂ) ^ 2))

/-- Definitional unfolding of `centralBinomC`. -/
theorem centralBinomC_def (m : ℕ) :
    centralBinomC m =
      (-1 : ℂ) ^ m * (Nat.factorial (2 * m) : ℂ) /
        ((4 : ℂ) ^ m * ((Nat.factorial m : ℂ) ^ 2)) := rfl

private noncomputable def centralBinomR (m : ℕ) : ℝ :=
  (-1 : ℝ) ^ m * (Nat.factorial (2 * m) : ℝ) /
    ((4 : ℝ) ^ m * ((Nat.factorial m : ℝ) ^ 2))

private lemma centralBinomC_eq_ofReal (m : ℕ) :
    centralBinomC m = (centralBinomR m : ℂ) := by
  simp [centralBinomC, centralBinomR]

private lemma ring_choose_neg_half_eq (m : ℕ) :
    Ring.choose (-1 / 2 : ℂ) m = centralBinomC m := by
  induction m with
  | zero =>
    simp [centralBinomC]
  | succ m ih =>
    have hpoch := Ring.descPochhammer_eq_factorial_smul_choose (-1 / 2 : ℂ) (m + 1)
    rw [descPochhammer_succ_right, mul_comm, Polynomial.smeval_mul, Polynomial.smeval_sub,
      Polynomial.smeval_X, Polynomial.smeval_natCast, Ring.descPochhammer_eq_factorial_smul_choose,
      ih] at hpoch
    simp only [nsmul_eq_mul] at hpoch
    have hfac1_ne : (Nat.factorial (m + 1) : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    apply mul_left_cancel₀ hfac1_ne
    rw [← hpoch, centralBinomC, centralBinomC]
    have hfac2 : (Nat.factorial (2 * (m + 1)) : ℂ) =
        (2 * (m : ℂ) + 2) * (2 * (m : ℂ) + 1) * (Nat.factorial (2 * m) : ℂ) := by
      rw [show 2 * (m + 1) = (2 * m + 1) + 1 by omega, Nat.factorial_succ, Nat.factorial_succ]
      push_cast; ring
    have hfac1 : (Nat.factorial (m + 1) : ℂ) = ((m : ℂ) + 1) * (Nat.factorial m : ℂ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    have hpow4 : (4 : ℂ) ^ (m + 1) = 4 * (4 : ℂ) ^ m := pow_succ' 4 m
    have hp1 : ((4 : ℂ) ^ m * ((Nat.factorial m : ℂ) ^ 2)) ≠ 0 := by
      refine mul_ne_zero (pow_ne_zero m (by norm_num)) (pow_ne_zero 2 ?_)
      exact Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hp2 : ((m : ℂ) + 1) ≠ 0 := by
      exact_mod_cast (Nat.succ_ne_zero m)
    rw [hfac2, hfac1, hpow4, pow_succ']
    field_simp [hp1, hp2]
    ring

private lemma centralBinomR_sq_mul_le_one (m : ℕ) :
    (centralBinomR m) ^ 2 * ((m : ℝ) + 1) ≤ 1 := by
  induction m with
  | zero =>
    simp [centralBinomR]
  | succ m ih =>
    have hstep :
        centralBinomR (m + 1) =
          centralBinomR m * (-(2 * (m : ℝ) + 1) / (2 * (m : ℝ) + 2)) := by
      simp only [centralBinomR]
      have hfac2 : (Nat.factorial (2 * (m + 1)) : ℝ) =
          (2 * (m : ℝ) + 2) * (2 * (m : ℝ) + 1) * (Nat.factorial (2 * m) : ℝ) := by
        rw [show 2 * (m + 1) = (2 * m + 1) + 1 by omega, Nat.factorial_succ, Nat.factorial_succ]
        push_cast; ring
      have hfac1 : (Nat.factorial (m + 1) : ℝ) = ((m : ℝ) + 1) * (Nat.factorial m : ℝ) := by
        rw [Nat.factorial_succ]; push_cast; ring
      have hpow4 : (4 : ℝ) ^ (m + 1) = 4 * (4 : ℝ) ^ m := pow_succ' 4 m
      have hp1 : ((4 : ℝ) ^ m * ((Nat.factorial m : ℝ) ^ 2)) ≠ 0 := by positivity
      have hp2 : ((m : ℝ) + 1) ≠ 0 := by positivity
      rw [hfac2, hfac1, hpow4, pow_succ']
      field_simp [hp1, hp2]
      ring
    rw [hstep]
    have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    have hden_pos : 0 < (2 * (m : ℝ) + 2) ^ 2 * ((m : ℝ) + 1) := by positivity
    have hmul :
        (centralBinomR m * (-(2 * (m : ℝ) + 1) / (2 * (m : ℝ) + 2))) ^ 2 *
          (((m + 1 : ℕ) : ℝ) + 1) =
        ((centralBinomR m) ^ 2 * ((m : ℝ) + 1)) *
          ((2 * (m : ℝ) + 1) ^ 2 * ((m : ℝ) + 2) / ((2 * (m : ℝ) + 2) ^ 2 * ((m : ℝ) + 1))) := by
      push_cast
      have hp1 : (2 * (m : ℝ) + 2) ≠ 0 := by positivity
      have hp2 : ((m : ℝ) + 1) ≠ 0 := by positivity
      field_simp [hp1, hp2]
      ring
    rw [hmul]
    have hfac_le :
        (2 * (m : ℝ) + 1) ^ 2 * ((m : ℝ) + 2) / ((2 * (m : ℝ) + 2) ^ 2 * ((m : ℝ) + 1)) ≤ 1 := by
      rw [div_le_one hden_pos]
      nlinarith
    have hfac_nonneg :
        0 ≤ (2 * (m : ℝ) + 1) ^ 2 * ((m : ℝ) + 2) / ((2 * (m : ℝ) + 2) ^ 2 * ((m : ℝ) + 1)) := by
      positivity
    calc
      ((centralBinomR m) ^ 2 * ((m : ℝ) + 1)) *
          ((2 * (m : ℝ) + 1) ^ 2 * ((m : ℝ) + 2) / ((2 * (m : ℝ) + 2) ^ 2 * ((m : ℝ) + 1))) ≤
        1 * ((2 * (m : ℝ) + 1) ^ 2 * ((m : ℝ) + 2) / ((2 * (m : ℝ) + 2) ^ 2 * ((m : ℝ) + 1))) :=
        mul_le_mul_of_nonneg_right ih hfac_nonneg
      _ ≤ 1 := by linarith

private lemma norm_centralBinomC_le_inv_sqrt (m : ℕ) :
    ‖centralBinomC m‖ ≤ 1 / Real.sqrt ((m : ℝ) + 1) := by
  rw [centralBinomC_eq_ofReal, Complex.norm_real, Real.norm_eq_abs]
  have hm_pos : 0 < (m : ℝ) + 1 := by positivity
  have hsq : |centralBinomR m| ^ 2 ≤ (1 / Real.sqrt ((m : ℝ) + 1)) ^ 2 := by
    rw [sq_abs, div_pow, one_pow, Real.sq_sqrt hm_pos.le, le_div_iff₀ hm_pos]
    exact centralBinomR_sq_mul_le_one m
  nlinarith [abs_nonneg (centralBinomR m), Real.sqrt_nonneg ((m : ℝ) + 1),
    one_div_nonneg.mpr (Real.sqrt_nonneg ((m : ℝ) + 1))]

private lemma norm_centralBinomC_le_one (m : ℕ) : ‖centralBinomC m‖ ≤ 1 := by
  refine (norm_centralBinomC_le_inv_sqrt m).trans ?_
  have hm : (1 : ℝ) ≤ (m : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) m]
  have hsqrt : 1 ≤ Real.sqrt ((m : ℝ) + 1) := by simp
  exact div_le_one_of_le₀ hsqrt (by positivity)

/-- Summability of `‖centralBinomC m‖ / (m + 1)`, providing the `O(m^{-3/2})` majorant on the
closed unit disk. -/
lemma summable_centralBinomC_div :
    Summable (fun m : ℕ ↦ ‖centralBinomC m‖ / ((m : ℝ) + 1)) := by
  have hsum_rpow : Summable (fun n : ℕ ↦ ((n : ℝ) ^ (-(3 / 2 : ℝ)))) := by
    simpa [Real.rpow_neg (Nat.cast_nonneg _)] using
      (Real.summable_nat_rpow_inv (p := 3 / 2)).mpr (by norm_num)
  have hshift : Summable (fun m : ℕ ↦ (((m + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)))) :=
    (summable_nat_add_iff 1).mpr hsum_rpow
  refine Summable.of_nonneg_of_le (fun m ↦ by positivity) (fun m ↦ ?_) hshift
  have hm_pos : 0 < (m : ℝ) + 1 := by positivity
  have h1 := norm_centralBinomC_le_inv_sqrt m
  have h2 : ‖centralBinomC m‖ / ((m : ℝ) + 1) ≤
      (1 / Real.sqrt ((m : ℝ) + 1)) / ((m : ℝ) + 1) :=
    div_le_div_of_nonneg_right h1 hm_pos.le
  refine h2.trans_eq ?_
  rw [Nat.cast_add, Nat.cast_one, Real.sqrt_eq_rpow,
    show -(3 / 2 : ℝ) = -(1 / 2 : ℝ) + (-1 : ℝ) by norm_num,
    Real.rpow_add hm_pos, Real.rpow_neg hm_pos.le, Real.rpow_neg_one, one_div, div_eq_mul_inv]

/-- Wallis asymptotic for the normalized central binomial ratio:
`((2l)! / (4^l (l!)^2)) \sqrt{\pi l} \to 1` as `l \to \infty`. -/
theorem tendsto_centralBinom_mul_sqrt :
    Tendsto (fun l : ℕ ↦
      ((Nat.factorial (2 * l) : ℝ) / ((4 : ℝ) ^ l * ((Nat.factorial l : ℝ) ^ 2))) *
        Real.sqrt (Real.pi * (l : ℝ)))
      atTop (𝓝 1) := by
  have hratio :
      Tendsto (fun l : ℕ ↦ Real.pi * (l : ℝ) / (2 * (l : ℝ) + 1))
        atTop (𝓝 (Real.pi / 2)) := by
    have hinv : Tendsto (fun l : ℕ ↦ (1 : ℝ) / (l : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop (R := ℝ))
    have hden : Tendsto (fun l : ℕ ↦ (2 : ℝ) + (1 : ℝ) / (l : ℝ)) atTop (𝓝 2) := by
      simpa using (tendsto_const_nhds (x := (2 : ℝ))).add hinv
    have hquot :
        Tendsto (fun l : ℕ ↦ Real.pi / ((2 : ℝ) + (1 : ℝ) / (l : ℝ)))
          atTop (𝓝 (Real.pi / 2)) :=
      tendsto_const_nhds.div hden two_ne_zero
    refine hquot.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with l hl
    have hl0 : (l : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hd1 : (2 : ℝ) * (l : ℝ) + 1 ≠ 0 := by positivity
    have hd2 : (2 : ℝ) + (1 : ℝ) / (l : ℝ) ≠ 0 := by positivity
    field_simp [hl0, hd1, hd2]
  have hsq :
      Tendsto (fun l : ℕ ↦
        (((Nat.factorial (2 * l) : ℝ) / ((4 : ℝ) ^ l * ((Nat.factorial l : ℝ) ^ 2))) *
          Real.sqrt (Real.pi * (l : ℝ))) ^ 2)
        atTop (𝓝 1) := by
    have hpi2_ne : Real.pi / 2 ≠ 0 := div_ne_zero Real.pi_ne_zero two_ne_zero
    have hdiv := hratio.div Real.Wallis.tendsto_W_nhds_pi_div_two hpi2_ne
    rw [div_self hpi2_ne] at hdiv
    refine hdiv.congr' ?_
    filter_upwards with l
    simp only [Pi.div_apply]
    have hpil_nonneg : 0 ≤ Real.pi * (l : ℝ) := mul_nonneg Real.pi_pos.le (Nat.cast_nonneg l)
    rw [mul_pow, Real.sq_sqrt hpil_nonneg, Real.Wallis.W_eq_factorial_ratio]
    have hpow2 : (2 : ℝ) ^ (4 * l) = ((4 : ℝ) ^ l) ^ 2 := by
      rw [pow_mul, show (2 : ℝ) ^ 4 = 4 ^ 2 by norm_num, pow_right_comm]
    have hfac4 : ((Nat.factorial l : ℝ) ^ 4) = (((Nat.factorial l : ℝ) ^ 2) ^ 2) := by ring
    rw [hpow2, hfac4]
    have hp1 : (4 : ℝ) ^ l ≠ 0 := by positivity
    have hp2 : (Nat.factorial l : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero l)
    have hp3 : (Nat.factorial (2 * l) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (2 * l))
    have hp4 : (2 : ℝ) * (l : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hp1, hp2, hp3, hp4]
  have hsqrt := (Real.continuous_sqrt.tendsto 1).comp hsq
  rw [Real.sqrt_one] at hsqrt
  refine hsqrt.congr fun l ↦ ?_
  dsimp only [Function.comp_def]
  exact Real.sqrt_sq (by positivity)

/-- Square-root decay asymptotic of the even-index infinite-order zigzag weights:
`|Z_\infty^{2l}| \sqrt{\pi l} \to 1` as `l \to \infty`. -/
theorem tendsto_abs_zigzagCoeffInf_even_mul_sqrt :
    Tendsto (fun l : ℕ ↦ |zigzagCoeffInf (2 * l)| * Real.sqrt (Real.pi * (l : ℝ)))
      atTop (𝓝 1) := by
  refine tendsto_centralBinom_mul_sqrt.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with l hl
  congr 1
  simp only [zigzagCoeffInf_def, show 2 * l ≠ 0 by omega, show 2 * l ≠ 1 by omega, ↓reduceIte,
    show 2 * l / 2 = l by omega, show (2 * l) % 2 = 0 by omega, add_zero]
  rw [abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
    abs_of_nonneg (Nat.cast_nonneg _), abs_of_pos (by positivity)]

/-- Square-root decay asymptotic of the odd-index infinite-order zigzag weights:
`|Z_\infty^{2l + 1}| \sqrt{\pi l} \to 1` as `l \to \infty`. -/
theorem tendsto_abs_zigzagCoeffInf_odd_mul_sqrt :
    Tendsto (fun l : ℕ ↦ |zigzagCoeffInf (2 * l + 1)| * Real.sqrt (Real.pi * (l : ℝ)))
      atTop (𝓝 1) := by
  refine tendsto_abs_zigzagCoeffInf_even_mul_sqrt.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with l hl
  rw [zigzagCoeffInf_odd_eq_neg_even hl, abs_neg]

/-! ### Complex & Real Power Series on the Closed Unit Disk -/

/-- Complex `l`-th term (`l ≥ 1`, `0` at `l = 0`) of the `\mathrm{arcsinh}` power series. -/
noncomputable def zigzagArsinhTermC (l : ℕ) (w : ℂ) : ℂ :=
  if l = 0 then 0
  else centralBinomC (l - 1) * (w ^ (2 * l - 1) / ((2 * l - 1 : ℕ) : ℂ))

/-- Definitional unfolding of `zigzagArsinhTermC`. -/
theorem zigzagArsinhTermC_def (l : ℕ) (w : ℂ) :
    zigzagArsinhTermC l w =
      if l = 0 then 0
      else centralBinomC (l - 1) * (w ^ (2 * l - 1) / ((2 * l - 1 : ℕ) : ℂ)) := rfl

/-- Complex `l`-th term (`l ≥ 1`, `0` at `l = 0`) of the `\log((1 + \sqrt{1 + w^2}) / 2)` power
series. -/
noncomputable def zigzagLogHalfTermC (l : ℕ) (w : ℂ) : ℂ :=
  if l = 0 then 0
  else -centralBinomC l * (w ^ (2 * l) / ((2 * l : ℕ) : ℂ))

/-- Definitional unfolding of `zigzagLogHalfTermC`. -/
theorem zigzagLogHalfTermC_def (l : ℕ) (w : ℂ) :
    zigzagLogHalfTermC l w =
      if l = 0 then 0
      else -centralBinomC l * (w ^ (2 * l) / ((2 * l : ℕ) : ℂ)) := rfl

private lemma zigzagArsinhTermC_ofReal (l : ℕ) (X : ℝ) :
    zigzagArsinhTermC l (X : ℂ) = (zigzagArsinhTerm l X : ℂ) := by
  by_cases hl : l = 0
  · simp [zigzagArsinhTermC, zigzagArsinhTerm, hl]
  · simp only [zigzagArsinhTermC, zigzagArsinhTerm, centralBinomC, hl, ↓reduceIte]
    have hpow4 : (4 : ℂ) ^ l = 4 * (4 : ℂ) ^ (l - 1) := by
      have : l = (l - 1) + 1 := by omega
      conv_lhs => rw [this, pow_succ']
    have hpow1 : (-1 : ℂ) ^ (l + 1) = (-1 : ℂ) ^ (l - 1) := by
      have : l + 1 = (l - 1) + 2 := by omega
      rw [this, pow_add, neg_one_sq, mul_one]
    have h2l : 2 * l - 2 = 2 * (l - 1) := by omega
    push_cast
    rw [hpow4, hpow1, h2l]
    ring

private lemma zigzagLogHalfTermC_ofReal (l : ℕ) (X : ℝ) :
    zigzagLogHalfTermC l (X : ℂ) = (zigzagLogHalfTerm l X : ℂ) := by
  by_cases hl : l = 0
  · simp [zigzagLogHalfTermC, zigzagLogHalfTerm, hl]
  · simp only [zigzagLogHalfTermC, zigzagLogHalfTerm, centralBinomC, hl, ↓reduceIte, pow_succ']
    push_cast
    ring

/-- Majorant bound on `‖zigzagArsinhTermC l w‖` for `‖w‖ ≤ 1`. -/
lemma norm_zigzagArsinhTermC_le {w : ℂ} (hw : ‖w‖ ≤ 1) (l : ℕ) :
    ‖zigzagArsinhTermC l w‖ ≤
      if l = 0 then 0 else ‖centralBinomC (l - 1)‖ / (((l - 1 : ℕ) : ℝ) + 1) := by
  by_cases hl : l = 0
  · simp [zigzagArsinhTermC, hl]
  · simp only [zigzagArsinhTermC, hl, ↓reduceIte, norm_mul, norm_div, norm_pow,
      Complex.norm_natCast]
    have hpow : ‖w‖ ^ (2 * l - 1) ≤ 1 := pow_le_one₀ (norm_nonneg w) hw
    have hden_ge : (((l - 1 : ℕ) : ℝ) + 1) ≤ ((2 * l - 1 : ℕ) : ℝ) := by
      have : l - 1 + 1 ≤ 2 * l - 1 := by omega
      exact_mod_cast this
    have hden_pos : (0 : ℝ) < ((l - 1 : ℕ) : ℝ) + 1 := by positivity
    calc
      ‖centralBinomC (l - 1)‖ * (‖w‖ ^ (2 * l - 1) / ((2 * l - 1 : ℕ) : ℝ)) ≤
        ‖centralBinomC (l - 1)‖ * (1 / ((2 * l - 1 : ℕ) : ℝ)) := by
          gcongr
      _ = ‖centralBinomC (l - 1)‖ / ((2 * l - 1 : ℕ) : ℝ) := by ring
      _ ≤ ‖centralBinomC (l - 1)‖ / (((l - 1 : ℕ) : ℝ) + 1) :=
          div_le_div_of_nonneg_left (norm_nonneg _) hden_pos hden_ge

/-- Majorant bound on `‖zigzagLogHalfTermC l w‖` for `‖w‖ ≤ 1`. -/
lemma norm_zigzagLogHalfTermC_le {w : ℂ} (hw : ‖w‖ ≤ 1) (l : ℕ) :
    ‖zigzagLogHalfTermC l w‖ ≤
      if l = 0 then 0 else ‖centralBinomC l‖ / ((l : ℝ) + 1) := by
  by_cases hl : l = 0
  · simp [zigzagLogHalfTermC, hl]
  · simp only [zigzagLogHalfTermC, hl, ↓reduceIte, norm_mul, norm_neg, norm_div, norm_pow,
      Complex.norm_natCast]
    have hpow : ‖w‖ ^ (2 * l) ≤ 1 := pow_le_one₀ (norm_nonneg w) hw
    have hden_ge : (l : ℝ) + 1 ≤ ((2 * l : ℕ) : ℝ) := by
      have : l + 1 ≤ 2 * l := by omega
      exact_mod_cast this
    have hden_pos : (0 : ℝ) < (l : ℝ) + 1 := by positivity
    calc
      ‖centralBinomC l‖ * (‖w‖ ^ (2 * l) / ((2 * l : ℕ) : ℝ)) ≤
        ‖centralBinomC l‖ * (1 / ((2 * l : ℕ) : ℝ)) := by
          gcongr
      _ = ‖centralBinomC l‖ / ((2 * l : ℕ) : ℝ) := by ring
      _ ≤ ‖centralBinomC l‖ / ((l : ℝ) + 1) :=
          div_le_div_of_nonneg_left (norm_nonneg _) hden_pos hden_ge

private lemma summable_zigzagArsinh_majorant :
    Summable (fun l : ℕ ↦
      if l = 0 then (0 : ℝ) else ‖centralBinomC (l - 1)‖ / (((l - 1 : ℕ) : ℝ) + 1)) := by
  rw [← summable_nat_add_iff 1]
  simpa using summable_centralBinomC_div

private lemma summable_zigzagLogHalf_majorant :
    Summable (fun l : ℕ ↦ if l = 0 then (0 : ℝ) else ‖centralBinomC l‖ / ((l : ℝ) + 1)) := by
  rw [← summable_nat_add_iff 1]
  simpa using (summable_nat_add_iff 1).mpr summable_centralBinomC_div

/-- Summability of `zigzagArsinhTermC l w` on the closed unit disk `‖w‖ ≤ 1`. -/
lemma summable_zigzagArsinhTermC {w : ℂ} (hw : ‖w‖ ≤ 1) :
    Summable (fun l ↦ zigzagArsinhTermC l w) :=
  Summable.of_norm_bounded summable_zigzagArsinh_majorant (norm_zigzagArsinhTermC_le hw)

/-- Summability of `zigzagLogHalfTermC l w` on the closed unit disk `‖w‖ ≤ 1`. -/
lemma summable_zigzagLogHalfTermC {w : ℂ} (hw : ‖w‖ ≤ 1) :
    Summable (fun l ↦ zigzagLogHalfTermC l w) :=
  Summable.of_norm_bounded summable_zigzagLogHalf_majorant (norm_zigzagLogHalfTermC_le hw)

private lemma hasSum_one_add_sq_cpow_neg_half {w : ℂ} (hw : ‖w‖ < 1) :
    HasSum (fun m : ℕ ↦ centralBinomC m * w ^ (2 * m)) ((1 + w ^ 2) ^ (-(1 : ℂ) / 2)) := by
  have hw2 : w ^ 2 ∈ Metric.eball (0 : ℂ) 1 := by
    rw [Metric.mem_eball, edist_zero_right, ← ofReal_norm, ← ENNReal.ofReal_one,
      ENNReal.ofReal_lt_ofReal_iff zero_lt_one, norm_pow]
    exact pow_lt_one₀ (norm_nonneg w) hw (by norm_num)
  have hps := Complex.one_add_cpow_hasFPowerSeriesOnBall_zero (a := -(1 : ℂ) / 2)
  have hsum := hps.hasSum hw2
  simp only [zero_add, binomialSeries_apply, List.ofFn_const, List.prod_replicate,
    smul_eq_mul, ring_choose_neg_half_eq, ← pow_mul] at hsum
  exact hsum

private lemma tsum_shift_zero {f : ℕ → ℂ} (hf : Summable f) :
    (∑' l : ℕ, if l = 0 then (0 : ℂ) else f (l - 1)) = ∑' m : ℕ, f m := by
  have hs0 : Summable (fun l : ℕ ↦ if l = 0 then (0 : ℂ) else f (l - 1)) := by
    refine (summable_nat_add_iff 1).mp ?_
    simpa using hf
  have hsp := hs0.sum_add_tsum_nat_add 1
  simp only [Finset.sum_range_one, ↓reduceIte, zero_add, Nat.add_eq_zero_iff, one_ne_zero,
    and_false, Nat.add_sub_cancel] at hsp
  exact hsp.symm

private lemma hasDerivAt_zigzagArsinhTermC (l : ℕ) (w : ℂ) :
    HasDerivAt (fun z ↦ zigzagArsinhTermC l z)
      (if l = 0 then 0 else centralBinomC (l - 1) * w ^ (2 * (l - 1))) w := by
  by_cases hl : l = 0
  · simp [zigzagArsinhTermC, hl, hasDerivAt_const]
  · simp only [zigzagArsinhTermC, hl, ↓reduceIte]
    have hpow := hasDerivAt_pow (2 * l - 1) w
    have hdiv := hpow.div_const (((2 * l - 1 : ℕ) : ℂ))
    have hmul := hdiv.const_mul (centralBinomC (l - 1))
    refine hmul.congr_deriv ?_
    have hne : ((2 * l - 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hexp : 2 * l - 1 - 1 = 2 * (l - 1) := by omega
    rw [hexp]
    field_simp [hne]

private lemma hasDerivAt_zigzagLogHalfTermC (l : ℕ) (w : ℂ) :
    HasDerivAt (fun z ↦ zigzagLogHalfTermC l z)
      (if l = 0 then 0 else -centralBinomC l * w ^ (2 * l - 1)) w := by
  by_cases hl : l = 0
  · simp [zigzagLogHalfTermC, hl, hasDerivAt_const]
  · simp only [zigzagLogHalfTermC, hl, ↓reduceIte]
    have hpow := hasDerivAt_pow (2 * l) w
    have hdiv := hpow.div_const (((2 * l : ℕ) : ℂ))
    have hmul := hdiv.const_mul (-centralBinomC l)
    refine hmul.congr_deriv ?_
    have hne : ((2 * l : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp [hne]

private lemma hasDerivAt_tsum_zigzagArsinhTermC {w : ℂ} (hw : ‖w‖ < 1) :
    HasDerivAt (fun z ↦ ∑' l, zigzagArsinhTermC l z) ((1 + w ^ 2) ^ (-(1 : ℂ) / 2)) w := by
  obtain ⟨r, hwr, hr1⟩ := exists_between hw
  have hr_pos : 0 < r := lt_of_le_of_lt (norm_nonneg w) hwr
  have hu : Summable (fun l : ℕ ↦ if l = 0 then (0 : ℝ) else r ^ (2 * (l - 1))) := by
    rw [← summable_nat_add_iff 1]
    have hgeom : Summable (fun m : ℕ ↦ (r ^ 2) ^ m) :=
      summable_geometric_of_lt_one (sq_nonneg r) (by nlinarith)
    simpa [pow_mul] using hgeom
  have hd := hasDerivAt_tsum_of_isPreconnected hu Metric.isOpen_ball
    (convex_ball (0 : ℂ) r).isPreconnected
    (fun l z _ ↦ hasDerivAt_zigzagArsinhTermC l z)
    (fun l z hz ↦ by
      by_cases hl : l = 0
      · simp [hl]
      · simp only [hl, ↓reduceIte, norm_mul, norm_pow]
        have hz_le : ‖z‖ ≤ r := by
          simpa [dist_zero_right] using (Metric.mem_ball.mp hz).le
        calc
          ‖centralBinomC (l - 1)‖ * ‖z‖ ^ (2 * (l - 1)) ≤
            1 * r ^ (2 * (l - 1)) :=
              mul_le_mul (norm_centralBinomC_le_one _)
                (pow_le_pow_left₀ (norm_nonneg z) hz_le _)
                (pow_nonneg (norm_nonneg z) _) zero_le_one
          _ = r ^ (2 * (l - 1)) := one_mul _)
    (Metric.mem_ball_self hr_pos)
    (summable_zigzagArsinhTermC (by simp))
    (by simpa [dist_zero_right] using hwr)
  have htsum_eq :
      (∑' l : ℕ, if l = 0 then (0 : ℂ) else centralBinomC (l - 1) * w ^ (2 * (l - 1))) =
        (1 + w ^ 2) ^ (-(1 : ℂ) / 2) := by
    rw [tsum_shift_zero (hasSum_one_add_sq_cpow_neg_half hw).summable,
      (hasSum_one_add_sq_cpow_neg_half hw).tsum_eq]
  rwa [htsum_eq] at hd

private lemma hasDerivAt_tsum_zigzagLogHalfTermC {w : ℂ} (hw : ‖w‖ < 1) :
    HasDerivAt (fun z ↦ ∑' l, zigzagLogHalfTermC l z)
      (∑' m : ℕ, -centralBinomC (m + 1) * w ^ (2 * m + 1)) w := by
  obtain ⟨r, hwr, hr1⟩ := exists_between hw
  have hr_pos : 0 < r := lt_of_le_of_lt (norm_nonneg w) hwr
  have hu : Summable (fun l : ℕ ↦ if l = 0 then (0 : ℝ) else r ^ (2 * l - 1)) := by
    rw [← summable_nat_add_iff 1]
    have hgeom : Summable (fun m : ℕ ↦ r * (r ^ 2) ^ m) :=
      (summable_geometric_of_lt_one (sq_nonneg r) (by nlinarith)).mul_left r
    refine hgeom.congr fun m ↦ ?_
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
      show 2 * (m + 1) - 1 = 2 * m + 1 by omega, pow_succ', pow_mul]
  have hd := hasDerivAt_tsum_of_isPreconnected hu Metric.isOpen_ball
    (convex_ball (0 : ℂ) r).isPreconnected
    (fun l z _ ↦ hasDerivAt_zigzagLogHalfTermC l z)
    (fun l z hz ↦ by
      by_cases hl : l = 0
      · simp [hl]
      · simp only [hl, ↓reduceIte, norm_mul, norm_neg, norm_pow]
        have hz_le : ‖z‖ ≤ r := by
          simpa [dist_zero_right] using (Metric.mem_ball.mp hz).le
        calc
          ‖centralBinomC l‖ * ‖z‖ ^ (2 * l - 1) ≤
            1 * r ^ (2 * l - 1) :=
              mul_le_mul (norm_centralBinomC_le_one _)
                (pow_le_pow_left₀ (norm_nonneg z) hz_le _)
                (pow_nonneg (norm_nonneg z) _) zero_le_one
          _ = r ^ (2 * l - 1) := one_mul _)
    (Metric.mem_ball_self hr_pos)
    (summable_zigzagLogHalfTermC (by simp))
    (by simpa [dist_zero_right] using hwr)
  have htsum_eq :
      (∑' l : ℕ, if l = 0 then (0 : ℂ) else -centralBinomC l * w ^ (2 * l - 1)) =
        ∑' m : ℕ, -centralBinomC (m + 1) * w ^ (2 * m + 1) := by
    have hsumm :
        Summable (fun l : ℕ ↦
          if l = 0 then (0 : ℂ) else -centralBinomC l * w ^ (2 * l - 1)) := by
      refine Summable.of_norm_bounded hu fun l ↦ ?_
      by_cases hl : l = 0
      · simp [hl]
      · simp only [hl, ↓reduceIte, norm_mul, norm_neg, norm_pow]
        calc
          ‖centralBinomC l‖ * ‖w‖ ^ (2 * l - 1) ≤ 1 * r ^ (2 * l - 1) :=
            mul_le_mul (norm_centralBinomC_le_one _)
              (pow_le_pow_left₀ (norm_nonneg w) hwr.le _) (pow_nonneg (norm_nonneg w) _) zero_le_one
          _ = r ^ (2 * l - 1) := one_mul _
    have hsp := hsumm.sum_add_tsum_nat_add 1
    simp only [Finset.sum_range_one, ↓reduceIte, zero_add, Nat.add_eq_zero_iff, one_ne_zero,
      and_false] at hsp
    simp only [show ∀ m : ℕ, 2 * (m + 1) - 1 = 2 * m + 1 by intro m; omega] at hsp
    exact hsp.symm
  rwa [htsum_eq] at hd

private lemma one_add_sq_mem_slitPlane_of_norm_lt_one {w : ℂ} (hw : ‖w‖ < 1) :
    1 + w ^ 2 ∈ Complex.slitPlane := by
  apply Complex.mem_slitPlane_of_norm_lt_one
  rw [norm_pow]
  exact pow_lt_one₀ (norm_nonneg w) hw (by norm_num)

/-- Positivity of the real part of the principal square root `u^{1/2}` when `u.re > 0`. -/
lemma cpow_half_re_pos_of_re_pos {u : ℂ} (hu : 0 < u.re) :
    0 < (u ^ ((1 : ℂ) / 2)).re := by
  have hu0 : u ≠ 0 := by intro h; simp [h] at hu
  rw [Complex.cpow_def_of_ne_zero hu0, Complex.exp_re]
  have harg : |u.arg| < Real.pi / 2 := Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hu)
  have him : (Complex.log u * ((1 : ℂ) / 2)).im = u.arg / 2 := by
    simp [Complex.mul_im, Complex.log_im]; ring
  rw [him]
  refine mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo ?_)
  constructor <;> linarith [abs_lt.mp harg]

/-- Positivity of the real part of the principal square root `u^{1/2}` when
`u ∈ Complex.slitPlane`. -/
lemma cpow_half_re_pos_of_mem_slitPlane {u : ℂ} (hu : u ∈ Complex.slitPlane) :
    0 < (u ^ ((1 : ℂ) / 2)).re := by
  have hu0 : u ≠ 0 := Complex.slitPlane_ne_zero hu
  rw [Complex.cpow_def_of_ne_zero hu0, Complex.exp_re]
  have harg_lo : -Real.pi < u.arg := Complex.neg_pi_lt_arg u
  have harg_hi : u.arg < Real.pi :=
    Complex.arg_lt_pi_iff.mpr ((Complex.mem_slitPlane_iff.mp hu).imp_left le_of_lt)
  have him : (Complex.log u * ((1 : ℂ) / 2)).im = u.arg / 2 := by
    simp [Complex.mul_im, Complex.log_im]; ring
  rw [him]
  refine mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo ?_)
  constructor <;> linarith

private lemma cpow_half_sq_eq (u : ℂ) :
    (u ^ ((1 : ℂ) / 2)) ^ 2 = u := by
  rw [← Complex.cpow_nat_mul]
  norm_num

private lemma cpow_half_mul_cpow_neg_half {u : ℂ} (hu : u ≠ 0) :
    u ^ ((1 : ℂ) / 2) * u ^ (-(1 : ℂ) / 2) = 1 := by
  rw [← Complex.cpow_add _ _ hu]
  norm_num

private lemma re_one_add_sq_pos_of_norm_le_one {z : ℂ} (hz : ‖z‖ ≤ 1) (hne : 1 + z ^ 2 ≠ 0) :
    0 < (1 + z ^ 2).re := by
  by_contra hle
  rw [not_lt, Complex.add_re, Complex.one_re] at hle
  set v : ℂ := z ^ 2
  have hv_norm : ‖v‖ ≤ 1 := by
    simpa [v, norm_pow] using pow_le_one₀ (norm_nonneg z) hz (n := 2)
  have hv_sq : v.re * v.re + v.im * v.im ≤ 1 := by
    have hns : Complex.normSq v ≤ 1 := by
      rw [Complex.normSq_eq_norm_sq]
      exact pow_le_one₀ (norm_nonneg v) hv_norm
    rwa [Complex.normSq_apply] at hns
  have hv_re : 1 + v.re = 0 := by nlinarith [sq_nonneg (1 + v.re), sq_nonneg v.im]
  have hv_im : v.im = 0 := by nlinarith [sq_nonneg (1 + v.re), sq_nonneg v.im]
  apply hne
  apply Complex.ext
  · simpa [v] using hv_re
  · simpa [v] using hv_im

private lemma continuousOn_one_add_sq_cpow_half :
    ContinuousOn (fun z : ℂ ↦ (1 + z ^ 2) ^ ((1 : ℂ) / 2)) (Metric.closedBall 0 1) := by
  intro z₀ hz₀
  have hz₀_le : ‖z₀‖ ≤ 1 := by simpa [dist_zero_right] using hz₀
  refine ContinuousAt.continuousWithinAt ?_
  by_cases h0 : 1 + z₀ ^ 2 = 0
  · rw [ContinuousAt, h0, Complex.zero_cpow (by norm_num), tendsto_zero_iff_norm_tendsto_zero]
    have hnorm : ∀ z : ℂ, ‖(1 + z ^ 2) ^ ((1 : ℂ) / 2)‖ = Real.sqrt ‖1 + z ^ 2‖ := by
      intro z
      rw [← Real.sqrt_sq (norm_nonneg _), ← norm_pow, cpow_half_sq_eq]
    simp_rw [hnorm]
    have hcont : Continuous (fun z : ℂ ↦ Real.sqrt ‖1 + z ^ 2‖) := by fun_prop
    have ht := hcont.tendsto z₀
    rwa [h0, norm_zero, Real.sqrt_zero] at ht
  · have hre : 0 < (1 + z₀ ^ 2).re := re_one_add_sq_pos_of_norm_le_one hz₀_le h0
    have hslit : 1 + z₀ ^ 2 ∈ Complex.slitPlane := Complex.mem_slitPlane_iff.mpr (Or.inl hre)
    have hinner : ContinuousAt (fun z : ℂ ↦ 1 + z ^ 2) z₀ :=
      (continuous_const.add (continuous_pow 2)).continuousAt
    exact hinner.cpow continuousAt_const hslit

private lemma add_cpow_half_mem_slitPlane (w : ℂ) :
    w + (1 + w ^ 2) ^ ((1 : ℂ) / 2) ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  by_cases him : (w + (1 + w ^ 2) ^ ((1 : ℂ) / 2)).im = 0
  · left
    by_contra hle
    rw [not_lt] at hle
    set r : ℝ := -(w + (1 + w ^ 2) ^ ((1 : ℂ) / 2)).re
    have heq_neg_r : w + (1 + w ^ 2) ^ ((1 : ℂ) / 2) = (-r : ℂ) := by
      apply Complex.ext
      · simp [r]
      · simpa using him
    have hs_eq : (1 + w ^ 2) ^ ((1 : ℂ) / 2) = (-r : ℂ) - w := by
      linear_combination heq_neg_r
    have hsq : 1 + w ^ 2 = ((-r : ℂ) - w) ^ 2 := by
      rw [← hs_eq, cpow_half_sq_eq]
    have hlin : (1 : ℂ) = (r : ℂ) ^ 2 + 2 * (r : ℂ) * w := by
      linear_combination hsq
    have hr_ne : r ≠ 0 := by
      intro hr0'
      rw [hr0'] at hlin
      norm_num at hlin
    have hw_real : w.im = 0 := by
      have him_eq := congrArg Complex.im hlin
      simp only [Complex.one_im, Complex.add_im, Complex.ofReal_im, Complex.mul_im,
        Complex.ofReal_re, Complex.im_ofNat, sq, zero_mul, add_zero, mul_zero, zero_add]
        at him_eq
      rcases mul_eq_zero.mp him_eq.symm with h1 | hw_im
      · exact False.elim (hr_ne (by simpa using h1))
      · exact hw_im
    have hs_real_val : ((1 + w ^ 2) ^ ((1 : ℂ) / 2)).re = Real.sqrt (1 + w.re ^ 2) := by
      have hu_eq : 1 + w ^ 2 = ((1 + w.re ^ 2 : ℝ) : ℂ) := by
        apply Complex.ext <;> simp [sq, hw_real]
      rw [hu_eq, show ((1 : ℂ) / 2) = ((1 / 2 : ℝ) : ℂ) by norm_num,
        ← Complex.ofReal_cpow (by positivity), Complex.ofReal_re, Real.sqrt_eq_rpow]
    have hsqrt_gt : |w.re| < Real.sqrt (1 + w.re ^ 2) := by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_lt_sqrt (sq_nonneg _) (by linarith)
    have hpos_sum : 0 < (w + (1 + w ^ 2) ^ ((1 : ℂ) / 2)).re := by
      rw [Complex.add_re, hs_real_val]
      linarith [abs_lt.mp hsqrt_gt]
    linarith
  · exact Or.inr him

private lemma one_add_cpow_half_div_two_mem_slitPlane_of_closedBall {w : ℂ} (hw : ‖w‖ ≤ 1) :
    (1 + (1 + w ^ 2) ^ ((1 : ℂ) / 2)) / 2 ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  left
  by_cases h0 : 1 + w ^ 2 = 0
  · rw [h0, Complex.zero_cpow (by norm_num)]
    norm_num
  · have hre := cpow_half_re_pos_of_re_pos (re_one_add_sq_pos_of_norm_le_one hw h0)
    simp only [Complex.div_ofNat_re, Complex.add_re, Complex.one_re]
    linarith

private lemma tsum_zigzagArsinhTermC_eq_on_ball {w : ℂ} (hw : ‖w‖ < 1) :
    (∑' l, zigzagArsinhTermC l w) = Complex.log (w + (1 + w ^ 2) ^ ((1 : ℂ) / 2)) := by
  let f : ℂ → ℂ := fun z ↦ ∑' l, zigzagArsinhTermC l z
  let g : ℂ → ℂ := fun z ↦ Complex.log (z + (1 + z ^ 2) ^ ((1 : ℂ) / 2))
  have hf_deriv : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      HasDerivAt f ((1 + z ^ 2) ^ (-(1 : ℂ) / 2)) z := fun z hz ↦
    hasDerivAt_tsum_zigzagArsinhTermC (by simpa [dist_zero_right] using hz)
  have hg_deriv : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      HasDerivAt g ((1 + z ^ 2) ^ (-(1 : ℂ) / 2)) z := by
    intro z hz
    have hz1 : ‖z‖ < 1 := by simpa [dist_zero_right] using hz
    have hu_slit := one_add_sq_mem_slitPlane_of_norm_lt_one hz1
    have hu0 : 1 + z ^ 2 ≠ 0 := Complex.slitPlane_ne_zero hu_slit
    have hlog_slit := add_cpow_half_mem_slitPlane z
    have hinner : HasDerivAt (fun x : ℂ ↦ 1 + x ^ 2) (2 * z) z := by
      simpa using (hasDerivAt_pow 2 z).const_add 1
    have hcpow := hinner.cpow_const (c := (1 : ℂ) / 2) hu_slit
    have hsum_d := (hasDerivAt_id z).add hcpow
    refine (hsum_d.clog hlog_slit).congr_deriv ?_
    simp only [Pi.add_apply, id_eq]
    have hexp_eq : ((1 : ℂ) / 2) - 1 = -(1 : ℂ) / 2 := by norm_num
    rw [hexp_eq]
    have hden_ne : z + (1 + z ^ 2) ^ ((1 : ℂ) / 2) ≠ 0 := Complex.slitPlane_ne_zero hlog_slit
    have hprod_eq :
        (z + (1 + z ^ 2) ^ ((1 : ℂ) / 2)) * (1 + z ^ 2) ^ (-(1 : ℂ) / 2) =
          1 + ((1 : ℂ) / 2) * (1 + z ^ 2) ^ (-(1 : ℂ) / 2) * (2 * z) := by
      rw [add_mul, cpow_half_mul_cpow_neg_half hu0]
      ring
    rw [← hprod_eq]
    field_simp [hden_ne]
  have hf0 : f 0 = 0 := by
    have hterm : ∀ l : ℕ, zigzagArsinhTermC l 0 = 0 := by
      intro l
      by_cases hl : l = 0
      · simp [zigzagArsinhTermC, hl]
      · simp [zigzagArsinhTermC, hl, zero_pow (by omega : 2 * l - 1 ≠ 0)]
    simp [f, hterm]
  have hg0 : g 0 = 0 := by simp [g]
  have heqOn := (convex_ball (0 : ℂ) 1).eqOn_of_fderivWithin_eq
    (fun z hz ↦ (hf_deriv z hz).differentiableAt.differentiableWithinAt)
    (fun z hz ↦ (hg_deriv z hz).differentiableAt.differentiableWithinAt)
    Metric.isOpen_ball.uniqueDiffOn
    (fun z hz ↦ by
      rw [fderivWithin_of_isOpen Metric.isOpen_ball hz,
        fderivWithin_of_isOpen Metric.isOpen_ball hz,
        (hf_deriv z hz).hasFDerivAt.fderiv, (hg_deriv z hz).hasFDerivAt.fderiv])
    (Metric.mem_ball_self zero_lt_one)
    (hf0.trans hg0.symm)
  exact heqOn (by simpa [dist_zero_right] using hw)

private lemma tsum_zigzagLogHalfTermC_eq_on_ball {w : ℂ} (hw : ‖w‖ < 1) :
    (∑' l, zigzagLogHalfTermC l w) = Complex.log ((1 + (1 + w ^ 2) ^ ((1 : ℂ) / 2)) / 2) := by
  let f : ℂ → ℂ := fun z ↦ ∑' l, zigzagLogHalfTermC l z
  let g : ℂ → ℂ := fun z ↦ Complex.log ((1 + (1 + z ^ 2) ^ ((1 : ℂ) / 2)) / 2)
  let d : ℂ → ℂ := fun z ↦ ∑' m : ℕ, -centralBinomC (m + 1) * z ^ (2 * m + 1)
  have hf_deriv : ∀ z ∈ Metric.ball (0 : ℂ) 1, HasDerivAt f (d z) z := fun z hz ↦
    hasDerivAt_tsum_zigzagLogHalfTermC (by simpa [dist_zero_right] using hz)
  have hg_deriv : ∀ z ∈ Metric.ball (0 : ℂ) 1, HasDerivAt g (d z) z := by
    intro z hz
    have hz1 : ‖z‖ < 1 := by simpa [dist_zero_right] using hz
    have hu_slit := one_add_sq_mem_slitPlane_of_norm_lt_one hz1
    have hu0 : 1 + z ^ 2 ≠ 0 := Complex.slitPlane_ne_zero hu_slit
    have hlog_slit := one_add_cpow_half_div_two_mem_slitPlane_of_closedBall hz1.le
    have hinner : HasDerivAt (fun x : ℂ ↦ 1 + x ^ 2) (2 * z) z := by
      simpa using (hasDerivAt_pow 2 z).const_add 1
    have hcpow := hinner.cpow_const (c := (1 : ℂ) / 2) hu_slit
    have hdiv2 := (hcpow.const_add (1 : ℂ)).div_const (2 : ℂ)
    refine (hdiv2.clog hlog_slit).congr_deriv ?_
    have hsplit : (1 + z ^ 2) ^ (-(1 : ℂ) / 2) =
        1 + ∑' m : ℕ, centralBinomC (m + 1) * z ^ (2 * (m + 1)) := by
      have hsp := (hasSum_one_add_sq_cpow_neg_half hz1).summable.sum_add_tsum_nat_add 1
      simp only [Finset.sum_range_one] at hsp
      have hc0 : centralBinomC 0 * z ^ (2 * 0) = 1 := by simp [centralBinomC]
      rw [hc0] at hsp
      rw [← (hasSum_one_add_sq_cpow_neg_half hz1).tsum_eq, ← hsp]
    have hneg_tsum : d z = -(∑' m : ℕ, centralBinomC (m + 1) * z ^ (2 * m + 1)) := by
      dsimp [d]
      rw [← tsum_neg]
      congr 1; ext m; ring
    by_cases hz0 : z = 0
    · subst hz0
      simp [d]
    · have hmul_z :
          z * (∑' m : ℕ, centralBinomC (m + 1) * z ^ (2 * m + 1)) =
            ∑' m : ℕ, centralBinomC (m + 1) * z ^ (2 * (m + 1)) := by
        rw [← tsum_mul_left]
        congr 1; ext m
        rw [show 2 * (m + 1) = (2 * m + 1) + 1 by omega, pow_succ']
        ring
      have hd_mul : z * d z = 1 - (1 + z ^ 2) ^ (-(1 : ℂ) / 2) := by
        rw [hneg_tsum, mul_neg, hmul_z, hsplit]
        ring
      have hexp_eq : ((1 : ℂ) / 2) - 1 = -(1 : ℂ) / 2 := by norm_num
      rw [hexp_eq]
      have hden_ne : (1 + (1 + z ^ 2) ^ ((1 : ℂ) / 2)) / 2 ≠ 0 :=
        Complex.slitPlane_ne_zero hlog_slit
      have hden2_ne : 1 + (1 + z ^ 2) ^ ((1 : ℂ) / 2) ≠ 0 := by
        intro h0; apply hden_ne; rw [h0, zero_div]
      apply mul_left_cancel₀ hz0
      rw [hd_mul]
      field_simp [hden_ne, hden2_ne]
      have hsq := cpow_half_sq_eq (1 + z ^ 2)
      have hinv := cpow_half_mul_cpow_neg_half hu0
      have hneg_eq : -((1 : ℂ) / 2) = -(1 : ℂ) / 2 := by ring
      rw [hneg_eq]
      set s : ℂ := (1 + z ^ 2) ^ ((1 : ℂ) / 2)
      set t : ℂ := (1 + z ^ 2) ^ (-(1 : ℂ) / 2)
      calc
        z ^ 2 * t = ((1 + z ^ 2) - 1) * t := by ring
        _ = (s ^ 2 - 1) * t := by rw [hsq]
        _ = s * (s * t) - t := by ring
        _ = s - t := by rw [hinv]; ring
        _ = (1 + s) * (1 - t) + (s * t - 1) := by ring
        _ = (1 + s) * (1 - t) := by rw [hinv]; ring
  have hf0 : f 0 = 0 := by
    have hterm : ∀ l : ℕ, zigzagLogHalfTermC l 0 = 0 := by
      intro l
      by_cases hl : l = 0
      · simp [zigzagLogHalfTermC, hl]
      · simp [zigzagLogHalfTermC, hl, zero_pow (by omega : 2 * l ≠ 0)]
    simp [f, hterm]
  have hg0 : g 0 = 0 := by simp [g]
  have heqOn := (convex_ball (0 : ℂ) 1).eqOn_of_fderivWithin_eq
    (fun z hz ↦ (hf_deriv z hz).differentiableAt.differentiableWithinAt)
    (fun z hz ↦ (hg_deriv z hz).differentiableAt.differentiableWithinAt)
    Metric.isOpen_ball.uniqueDiffOn
    (fun z hz ↦ by
      rw [fderivWithin_of_isOpen Metric.isOpen_ball hz,
        fderivWithin_of_isOpen Metric.isOpen_ball hz,
        (hf_deriv z hz).hasFDerivAt.fderiv, (hg_deriv z hz).hasFDerivAt.fderiv])
    (Metric.mem_ball_self zero_lt_one)
    (hf0.trans hg0.symm)
  exact heqOn (by simpa [dist_zero_right] using hw)

private lemma continuousOn_tsum_zigzagArsinhTermC :
    ContinuousOn (fun z : ℂ ↦ ∑' l, zigzagArsinhTermC l z) (Metric.closedBall 0 1) := by
  refine continuousOn_tsum (fun l ↦ ?_) summable_zigzagArsinh_majorant
    (fun l z hz ↦ norm_zigzagArsinhTermC_le (by simpa [dist_zero_right] using hz) l)
  by_cases hl : l = 0
  · subst hl
    have h0 : zigzagArsinhTermC 0 = fun _ ↦ 0 := funext fun _ ↦ rfl
    rw [h0]
    exact continuousOn_const
  · unfold zigzagArsinhTermC
    simp only [hl, ↓reduceIte]
    fun_prop

private lemma continuousOn_tsum_zigzagLogHalfTermC :
    ContinuousOn (fun z : ℂ ↦ ∑' l, zigzagLogHalfTermC l z) (Metric.closedBall 0 1) := by
  refine continuousOn_tsum (fun l ↦ ?_) summable_zigzagLogHalf_majorant
    (fun l z hz ↦ norm_zigzagLogHalfTermC_le (by simpa [dist_zero_right] using hz) l)
  by_cases hl : l = 0
  · subst hl
    have h0 : zigzagLogHalfTermC 0 = fun _ ↦ 0 := funext fun _ ↦ rfl
    rw [h0]
    exact continuousOn_const
  · unfold zigzagLogHalfTermC
    simp only [hl, ↓reduceIte]
    fun_prop

/-- Closed-unit-disk identity for the complex `\mathrm{arcsinh}` power series: for all `w : ℂ`
with `‖w‖ ≤ 1`, `\sum_{\ell=1}^\infty` of `zigzagArsinhTermC l w` equals
`\log(w + (1 + w^2)^{1/2})`. -/
theorem tsum_zigzagArsinhTermC_eq_of_closedBall {w : ℂ} (hw : ‖w‖ ≤ 1) :
    (∑' l, zigzagArsinhTermC l w) = Complex.log (w + (1 + w ^ 2) ^ ((1 : ℂ) / 2)) := by
  have hclosure : Metric.closedBall (0 : ℂ) 1 ⊆ closure (Metric.ball (0 : ℂ) 1) := by
    rw [closure_ball (0 : ℂ) one_ne_zero]
  have hg_cont :
      ContinuousOn (fun z : ℂ ↦ Complex.log (z + (1 + z ^ 2) ^ ((1 : ℂ) / 2)))
        (Metric.closedBall (0 : ℂ) 1) :=
    ContinuousOn.clog (continuousOn_id.add continuousOn_one_add_sq_cpow_half)
      (fun z _ ↦ add_cpow_half_mem_slitPlane z)
  have hball : Set.EqOn (fun z ↦ ∑' l, zigzagArsinhTermC l z)
      (fun z ↦ Complex.log (z + (1 + z ^ 2) ^ ((1 : ℂ) / 2))) (Metric.ball (0 : ℂ) 1) :=
    fun z hz ↦ tsum_zigzagArsinhTermC_eq_on_ball (by simpa [dist_zero_right] using hz)
  exact (hball.of_subset_closure continuousOn_tsum_zigzagArsinhTermC hg_cont
    Metric.ball_subset_closedBall hclosure) (by simpa [dist_zero_right] using hw)

/-- Closed-unit-disk identity for the complex `\log((1 + (1 + w^2)^{1/2}) / 2)` power series:
for all `w : ℂ` with `‖w‖ ≤ 1`, `\sum_{\ell=1}^\infty` of `zigzagLogHalfTermC l w` equals
`\log((1 + (1 + w^2)^{1/2}) / 2)`. -/
theorem tsum_zigzagLogHalfTermC_eq_of_closedBall {w : ℂ} (hw : ‖w‖ ≤ 1) :
    (∑' l, zigzagLogHalfTermC l w) = Complex.log ((1 + (1 + w ^ 2) ^ ((1 : ℂ) / 2)) / 2) := by
  have hclosure : Metric.closedBall (0 : ℂ) 1 ⊆ closure (Metric.ball (0 : ℂ) 1) := by
    rw [closure_ball (0 : ℂ) one_ne_zero]
  have hg_cont :
      ContinuousOn (fun z : ℂ ↦ Complex.log ((1 + (1 + z ^ 2) ^ ((1 : ℂ) / 2)) / 2))
        (Metric.closedBall (0 : ℂ) 1) :=
    ContinuousOn.clog ((continuousOn_const.add continuousOn_one_add_sq_cpow_half).div_const 2)
      (fun z hz ↦ one_add_cpow_half_div_two_mem_slitPlane_of_closedBall
        (by simpa [dist_zero_right] using hz))
  have hball : Set.EqOn (fun z ↦ ∑' l, zigzagLogHalfTermC l z)
      (fun z ↦ Complex.log ((1 + (1 + z ^ 2) ^ ((1 : ℂ) / 2)) / 2)) (Metric.ball (0 : ℂ) 1) :=
    fun z hz ↦ tsum_zigzagLogHalfTermC_eq_on_ball (by simpa [dist_zero_right] using hz)
  exact (hball.of_subset_closure continuousOn_tsum_zigzagLogHalfTermC hg_cont
    Metric.ball_subset_closedBall hclosure) (by simpa [dist_zero_right] using hw)

/-- Power series expansion of `\mathrm{arcsinh}(X)` for `|X| ≤ 1`:
`\sum_{\ell=1}^\infty \frac{4 (-1)^{\ell+1} (2\ell - 2)!}{4^\ell ((\ell - 1)!)^2}`
`\frac{X^{2\ell - 1}}{2\ell - 1} = \mathrm{arcsinh}(X)`. -/
theorem hasSum_zigzagArsinhTerm {X : ℝ} (hX : |X| ≤ 1) :
    HasSum (fun l ↦ zigzagArsinhTerm l X) (Real.arsinh X) := by
  have hw : ‖(X : ℂ)‖ ≤ 1 := by simpa using hX
  have hs_pos : 0 < 1 + X ^ 2 := by positivity
  have hsqrt_eq : (1 + (X : ℂ) ^ 2) ^ ((1 : ℂ) / 2) = (Real.sqrt (1 + X ^ 2) : ℂ) := by
    have h1 : 1 + (X : ℂ) ^ 2 = ((1 + X ^ 2 : ℝ) : ℂ) := by push_cast; rfl
    rw [h1, show ((1 : ℂ) / 2) = ((1 / 2 : ℝ) : ℂ) by norm_num,
      ← Complex.ofReal_cpow hs_pos.le, Real.sqrt_eq_rpow]
  have harg_pos : 0 < X + Real.sqrt (1 + X ^ 2) := by
    have hlt : |X| < Real.sqrt (1 + X ^ 2) := by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_lt_sqrt (sq_nonneg _) (by linarith)
    linarith [abs_lt.mp hlt]
  have hc := tsum_zigzagArsinhTermC_eq_of_closedBall hw
  rw [hsqrt_eq, ← Complex.ofReal_add, ← Complex.ofReal_log harg_pos.le] at hc
  have hsumm_c := summable_zigzagArsinhTermC hw
  have hsumm_r : Summable (fun l ↦ zigzagArsinhTerm l X) := by
    have hre := Complex.reCLM.summable hsumm_c
    simpa [zigzagArsinhTermC_ofReal] using hre
  have htsum_r : (∑' l, zigzagArsinhTerm l X) = Real.arsinh X := by
    have hre := congrArg Complex.re hc
    have htsum_re : (∑' l, zigzagArsinhTermC l (X : ℂ)).re = ∑' l, zigzagArsinhTerm l X := by
      rw [← Complex.reCLM_apply, Complex.reCLM.map_tsum hsumm_c]
      simp [zigzagArsinhTermC_ofReal]
    rw [htsum_re, Complex.ofReal_re] at hre
    exact hre
  rw [← htsum_r]
  exact hsumm_r.hasSum

/-- Logarithmic form of the `\mathrm{arcsinh}(X)` series for `|X| ≤ 1`:
`HasSum (fun l ↦ zigzagArsinhTerm l X) (Real.log (X + Real.sqrt (1 + X ^ 2)))`. -/
theorem hasSum_zigzagArsinhTerm_log {X : ℝ} (hX : |X| ≤ 1) :
    HasSum (fun l ↦ zigzagArsinhTerm l X) (Real.log (X + Real.sqrt (1 + X ^ 2))) :=
  hasSum_zigzagArsinhTerm hX

/-- Power series expansion of `\log((1 + \sqrt{1 + X^2}) / 2)` for `|X| ≤ 1`:
`\sum_{\ell=1}^\infty \frac{(-1)^{\ell+1} (2\ell)!}{4^\ell (\ell!)^2} \frac{X^{2\ell}}{2\ell}`
`= \log\left(\frac{1 + \sqrt{1 + X^2}}{2}\right)`. -/
theorem hasSum_zigzagLogHalfTerm {X : ℝ} (hX : |X| ≤ 1) :
    HasSum (fun l ↦ zigzagLogHalfTerm l X) (Real.log ((1 + Real.sqrt (1 + X ^ 2)) / 2)) := by
  have hw : ‖(X : ℂ)‖ ≤ 1 := by simpa using hX
  have hs_pos : 0 < 1 + X ^ 2 := by positivity
  have hsqrt_eq : (1 + (X : ℂ) ^ 2) ^ ((1 : ℂ) / 2) = (Real.sqrt (1 + X ^ 2) : ℂ) := by
    have h1 : 1 + (X : ℂ) ^ 2 = ((1 + X ^ 2 : ℝ) : ℂ) := by push_cast; rfl
    rw [h1, show ((1 : ℂ) / 2) = ((1 / 2 : ℝ) : ℂ) by norm_num,
      ← Complex.ofReal_cpow hs_pos.le, Real.sqrt_eq_rpow]
  have harg_pos : 0 < (1 + Real.sqrt (1 + X ^ 2)) / 2 := by positivity
  have hc := tsum_zigzagLogHalfTermC_eq_of_closedBall hw
  rw [hsqrt_eq, ← Complex.ofReal_one, ← Complex.ofReal_add, ← Complex.ofReal_ofNat,
    ← Complex.ofReal_div, ← Complex.ofReal_log harg_pos.le] at hc
  have hsumm_c := summable_zigzagLogHalfTermC hw
  have hsumm_r : Summable (fun l ↦ zigzagLogHalfTerm l X) := by
    have hre := Complex.reCLM.summable hsumm_c
    simpa [zigzagLogHalfTermC_ofReal] using hre
  have htsum_r :
      (∑' l, zigzagLogHalfTerm l X) = Real.log ((1 + Real.sqrt (1 + X ^ 2)) / 2) := by
    have hre := congrArg Complex.re hc
    have htsum_re : (∑' l, zigzagLogHalfTermC l (X : ℂ)).re = ∑' l, zigzagLogHalfTerm l X := by
      rw [← Complex.reCLM_apply, Complex.reCLM.map_tsum hsumm_c]
      simp [zigzagLogHalfTermC_ofReal]
    rw [htsum_re, Complex.ofReal_re] at hre
    exact hre
  rw [← htsum_r]
  exact hsumm_r.hasSum

end Papers.arxiv_2505_17969
