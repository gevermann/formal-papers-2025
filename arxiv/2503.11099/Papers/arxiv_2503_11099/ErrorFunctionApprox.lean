module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arnab Bhattacharyya, Weiming Feng, Piyush
   Srivastava, "Approximating the Total Variation Distance between Gaussians", arXiv:2503.11099
   (v1), https://arxiv.org/abs/2503.11099v1. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Data.EReal.Operations
public import Papers.arxiv_2503_11099.Preliminaries
public import Papers.arxiv_2503_11099.RationalBitApprox

import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Data.EReal.Inv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import TauCeti.Probability.Distributions.Gaussian.Cdf

/-!
# Error Function and Gaussian Interval Approximation

Additive approximation algorithms for the Gauss error function `TauCeti.Real.erf` and univariate
Gaussian interval probabilities in both the Real-RAM model and the rational `RatRAMProg`
bit-complexity model, together with endpoint perturbation bounds for univariate Gaussian interval
integrals, formalizing Section 2 (`prop:gau`) and Appendix A (`sec:prop-error-funct`, `prop:err`,
and Section A.1) of `arXiv:2503.11099v1` (*Approximating the Total Variation Distance between
Gaussians* by Arnab Bhattacharyya, Weiming Feng, and Piyush Srivastava). Re-exports
`Papers.arxiv_2503_11099.RationalBitApprox` (`ratBitLen`, `RatRAMProg`, `approxPiRatProg`,
`approxInvSqrtPiProg`, `erfRatSeriesProg`).

## Main declarations

* `pow_div_exp_le_factorial`, `hasSum_erf_series`, `erfc_le_two_div_sqrt_pi_mul_exp_neg_sq`,
  `erfSeriesPartialSum`, `approxErfProg`, `prop_err_realRAM`: deterministic `RealRAMProg ℝ`
  algorithm computing `TauCeti.Real.erf x` within additive error `ε` in `O(log^2(1 / ε))`
  arithmetic operations (`approxErfProg_isDeterministic`, `approxErfProg_nonneg`,
  `abs_approxErfProg_sub_erf_le`, `approxErfProg_arithCost_le`).
* `approxErfRatAuxProg`, `approxErfRatProg`, `approxErfRat`, `approxErfRat_nonneg`,
  `abs_approxErfRat_sub_erf_le`, `approxErfRatProg_arithCost_le`, `ratBitLen_approxErfRat_le`,
  `prop_err_rat`: `RatRAMProg`-backed rational algorithm approximating `TauCeti.Real.erf q` within
  additive error `ε` using `O(log^2(1 / ε))` rational operations and peak intermediate-operand and
  output bit-length `\tilde{O}(ratBitLen q · log^2(1 / ε))` (building on `approxPiRatProg`,
  `approxInvSqrtPiAuxProg`, `erfRatSeriesProg`, and partial-sum bit-length bounds from
  `RationalBitApprox`).
* `erfEReal`, `gaussianIntervalProb`, `approxGaussianIntervalProg`, `prop_gau_realRAM`:
  extended-real `erf`, Gaussian interval probability formula, and deterministic `O(log^2(1 / ε))`
  Real-RAM algorithm (`approxGaussianIntervalProg_isDeterministic`,
  `approxGaussianIntervalProg_nonneg`, `abs_approxGaussianIntervalProg_sub_le`,
  `approxGaussianIntervalProg_arithCost_le`).
* `gaussianPDFReal_le_inv_sqrt`, `abs_intervalIntegral_gaussianPDFReal_sub_le`,
  `abs_gaussianReal_Icc_sub_le`, `abs_stdGaussianReal_Icc_sub_le`: uniform density bound and
  endpoint sensitivity `≤ δ * √(2 / (π * v))` under root perturbations `|c - c'| ≤ δ`,
  `|d - d'| ≤ δ`.

## Source correspondence

* Section 2 (`prop:gau`, lines 380–401) & Appendix A (`Proof of prop:gau`, lines 1317–1331):
  `erfEReal`, `gaussianIntervalProb`, `gaussianIntervalProb_coe_eq_gaussianReal_Icc`,
  `gaussianIntervalProb_eq_gaussianReal_preimage_Icc`, `approxGaussianIntervalProg`,
  `prop_gau_realRAM`.
* Appendix A (`sec:prop-error-funct`, `prop:err`, lines 1252–1315): `hasSum_erf_series`,
  `erfc_le_two_div_sqrt_pi_mul_exp_neg_sq`, `approxErfProg`, `prop_err_realRAM`,
  `approxErfRatProg`, `approxErfRat`, `approxErfRatProg_arithCost_le`,
  `ratBitLen_approxErfRat_le`, `prop_err_rat` (re-exporting `ratBitLen`, `approxPiRat`,
  `approxInvSqrtPi`, `erfRatSeriesTerm`, `ratBitLen_erfRatSeriesTerm_le`, and `RatRAMProg` bounds
  from `RationalBitApprox`).
* Appendix A.1 (lines 1333–1355): `gaussianPDFReal_le_inv_sqrt`,
  `abs_intervalIntegral_gaussianPDFReal_sub_le`, `abs_gaussianReal_Icc_sub_le`,
  `abs_stdGaussianReal_Icc_sub_le`.

## References

* Arnab Bhattacharyya, Weiming Feng, and Piyush Srivastava,
  "Approximating the Total Variation Distance between Gaussians", `arXiv:2503.11099v1` (2025).
-/

public section

noncomputable section

open scoped ENNReal NNReal Real
open MeasureTheory ProbabilityTheory Real Set

namespace Papers.arxiv_2503_11099

/-! ### 1. Error Function Approximation Algorithm (`prop:err`) -/

section ErrorFunctionApprox

private lemma arithCost_op1 {α : Type*} (op : UnaryOp) (x : ℝ) (k : ℝ → RealRAMProg α) :
    (RealRAMProg.op1 op x k).arithCost = 1 + (k (evalUnaryOp op x)).arithCost := rfl
private lemma arithCost_op2 {α : Type*} (op : BinaryOp) (x y : ℝ) (k : ℝ → RealRAMProg α) :
    (RealRAMProg.op2 op x y k).arithCost = 1 + (k (evalBinaryOp op x y)).arithCost := rfl
private lemma runDet_op1 {α : Type*} (op : UnaryOp) (x : ℝ) (k : ℝ → RealRAMProg α) :
    (RealRAMProg.op1 op x k).runDet = (k (evalUnaryOp op x)).runDet := rfl
private lemma runDet_op2 {α : Type*} (op : BinaryOp) (x y : ℝ) (k : ℝ → RealRAMProg α) :
    (RealRAMProg.op2 op x y k).runDet = (k (evalBinaryOp op x y)).runDet := rfl
private lemma isDeterministic_op1 {α : Type*} (op : UnaryOp) (x : ℝ) (k : ℝ → RealRAMProg α) :
    (RealRAMProg.op1 op x k).IsDeterministic = (k (evalUnaryOp op x)).IsDeterministic := rfl
private lemma isDeterministic_op2 {α : Type*} (op : BinaryOp) (x y : ℝ) (k : ℝ → RealRAMProg α) :
    (RealRAMProg.op2 op x y k).IsDeterministic = (k (evalBinaryOp op x y)).IsDeterministic := rfl
private lemma evalUnaryOp_neg (x : ℝ) : evalUnaryOp .neg x = -x := rfl
private lemma evalUnaryOp_sqrt (x : ℝ) : evalUnaryOp .sqrt x = √x := rfl
private lemma evalUnaryOp_log (x : ℝ) : evalUnaryOp .log x = Real.log x := rfl
private lemma evalUnaryOp_ceil (x : ℝ) : evalUnaryOp .ceil x = (Int.ceil x : ℝ) := rfl
private lemma evalBinaryOp_add (x y : ℝ) : evalBinaryOp .add x y = x + y := rfl
private lemma evalBinaryOp_sub (x y : ℝ) : evalBinaryOp .sub x y = x - y := rfl
private lemma evalBinaryOp_mul (x y : ℝ) : evalBinaryOp .mul x y = x * y := rfl
private lemma evalBinaryOp_div (x y : ℝ) : evalBinaryOp .div x y = x / y := rfl
private lemma evalBinaryOp_lt (x y : ℝ) : evalBinaryOp .lt x y = if x < y then 1 else 0 := rfl
private lemma evalBinaryOp_max (x y : ℝ) : evalBinaryOp .max x y = max x y := rfl
private lemma evalBinaryOp_min (x y : ℝ) : evalBinaryOp .min x y = min x y := rfl

private lemma abs_max_zero_sub_le_of_nonneg {y target : ℝ} (ht : 0 ≤ target) :
    |max 0 y - target| ≤ |y - target| := by
  rcases le_or_gt 0 y with hy | hy
  · rw [max_eq_right hy]
  · rw [max_eq_left hy.le, zero_sub, abs_neg, abs_of_nonneg ht, abs_of_neg (by linarith)]; linarith

private lemma int_ceil_toNat_eq_nat_ceil (r : ℝ) : (Int.ceil r).toNat = Nat.ceil r := by
  apply le_antisymm
  · rw [Int.toNat_le, Int.ceil_le]; exact_mod_cast Nat.le_ceil r
  · rcases le_or_gt r 0 with hr | hr
    · rw [Nat.ceil_eq_zero.mpr hr]; exact Nat.zero_le _
    · rw [Nat.ceil_le]
      rw [show ((Int.ceil r).toNat : ℝ) = (Int.ceil r : ℝ) by
        exact_mod_cast Int.toNat_of_nonneg (Int.ceil_nonneg hr.le)]
      exact Int.le_ceil r

/-- Lower bound `(n / e) ^ n ≤ n!` from the single `n`-th term of `exp n`. -/
theorem pow_div_exp_le_factorial (n : ℕ) :
    ((n : ℝ) / Real.exp 1) ^ n ≤ (n.factorial : ℝ) := by
  have hexp_pos : 0 < (Real.exp 1) ^ n := by positivity
  have hfac_pos : (0 : ℝ) < (n.factorial : ℝ) := Nat.cast_pos.mpr n.factorial_pos
  rw [div_pow, div_le_iff₀ hexp_pos]
  have h := Real.pow_div_factorial_le_exp (n : ℝ) (Nat.cast_nonneg n) n
  rw [div_le_iff₀ hfac_pos, show (n : ℝ) = (n : ℝ) * 1 by ring, Real.exp_nat_mul] at h
  simpa [mul_one, mul_comm] using h

/-- Maclaurin power-series representation of `TauCeti.Real.erf`:
`erf x = (2 / √π) * ∑' n, (-1) ^ n * x ^ (2 * n + 1) / ((2 * n + 1) * n!)`. -/
theorem hasSum_erf_series (x : ℝ) :
    HasSum (fun n : ℕ ↦
        (2 / √Real.pi) * ((-1 : ℝ) ^ n * x ^ (2 * n + 1) / ((2 * n + 1 : ℝ) * (n.factorial : ℝ))))
      (TauCeti.Real.erf x) := by
  let g : ℕ → ℝ → ℝ := fun n w ↦
    (-1 : ℝ) ^ n * w ^ (2 * n + 1) / ((2 * n + 1 : ℝ) * (n.factorial : ℝ))
  have hg_summable : ∀ w : ℝ, Summable fun n ↦ g n w := fun w ↦ by
    have hdom : Summable fun n : ℕ ↦ |w| * ((w ^ 2) ^ n / (n.factorial : ℝ)) :=
      (Real.summable_pow_div_factorial (w ^ 2)).mul_left |w|
    refine Summable.of_norm (hdom.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun n ↦ ?_)
    dsimp only [g]
    have h2n1 : (1 : ℝ) ≤ 2 * (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have hden_pos : (0 : ℝ) < (2 * (n : ℝ) + 1) * (n.factorial : ℝ) :=
      mul_pos (by linarith) (Nat.cast_pos.mpr n.factorial_pos)
    rw [Real.norm_eq_abs, abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_pow, pow_succ', pow_mul, sq_abs, abs_of_pos hden_pos]
    exact (div_le_div_of_nonneg_left (by positivity) (by positivity)
      (mul_le_mul_of_nonneg_right h2n1 (Nat.cast_nonneg _))).trans_eq
      (by rw [one_mul, mul_div_assoc])
  let F : ℝ → ℝ := fun w ↦ (2 / √Real.pi) * ∑' n, g n w
  have hF_deriv : ∀ w : ℝ, HasDerivAt F (2 / √Real.pi * Real.exp (-w ^ 2)) w := fun w ↦ by
    set R : ℝ := |w| + 1
    have hR : 0 < R := by positivity
    let g' : ℕ → ℝ → ℝ := fun n u ↦ (-u ^ 2) ^ n / (n.factorial : ℝ)
    have hg_deriv : ∀ (n : ℕ) (u : ℝ), u ∈ Metric.ball (0 : ℝ) R →
        HasDerivAt (g n) (g' n u) u := fun n u _ ↦ by
      dsimp only [g, g']
      refine (((hasDerivAt_pow (2 * n + 1) u).const_mul ((-1 : ℝ) ^ n)).div_const
        ((2 * (n : ℝ) + 1) * (n.factorial : ℝ))).congr_deriv ?_
      have hfac : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
      have h2n1 : (2 * (n : ℝ) + 1) ≠ 0 := by linarith [Nat.cast_nonneg (α := ℝ) n]
      rw [show (-u ^ 2) ^ n = (-1 : ℝ) ^ n * u ^ (2 * n) by
          rw [show -u ^ 2 = (-1 : ℝ) * u ^ 2 by ring, mul_pow, ← pow_mul],
        show 2 * n + 1 - 1 = 2 * n from rfl]
      push_cast; field_simp [hfac, h2n1]
    have hg'_bound : ∀ (n : ℕ) (u : ℝ), u ∈ Metric.ball (0 : ℝ) R →
        ‖g' n u‖ ≤ (R ^ 2) ^ n / (n.factorial : ℝ) := fun n u hu ↦ by
      have hu_lt : |u| < R := by simpa [Metric.mem_ball, dist_zero_right] using hu
      have hu_sq : |u| ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ (abs_nonneg u) hu_lt.le 2
      dsimp only [g']
      rw [Real.norm_eq_abs, abs_div, abs_pow, abs_neg, abs_pow,
        abs_of_pos (a := (n.factorial : ℝ)) (Nat.cast_pos.mpr n.factorial_pos)]
      gcongr
    have htsum := hasDerivAt_tsum_of_isPreconnected (Real.summable_pow_div_factorial (R ^ 2))
      Metric.isOpen_ball (convex_ball (0 : ℝ) R).isPreconnected hg_deriv hg'_bound
      (Metric.mem_ball_self hR) (hg_summable 0)
      (by simp [Metric.mem_ball, dist_zero_right, R] : w ∈ Metric.ball (0 : ℝ) R)
    rw [show (∑' n : ℕ, g' n w) = Real.exp (-w ^ 2) by
      rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]] at htsum
    exact htsum.const_mul (2 / √Real.pi)
  have hdiff_zero : ∀ w : ℝ, HasDerivAt (fun u ↦ F u - TauCeti.Real.erf u) 0 w := fun w ↦ by
    simpa using (hF_deriv w).fun_sub (TauCeti.Real.hasDerivAt_erf w)
  have hconst := is_const_of_deriv_eq_zero
    (fun w ↦ (hdiff_zero w).differentiableAt) (fun w ↦ (hdiff_zero w).deriv) x 0
  have hF0 : F 0 = 0 := by dsimp only [F, g]; rw [tsum_eq_single 0] <;> simp
  rw [hF0, TauCeti.Real.erf_zero, sub_zero] at hconst
  rw [← sub_eq_zero.mp hconst]
  exact (hg_summable x).hasSum.mul_left (2 / √Real.pi)

/-- Gaussian tail bound `erfc u ≤ (2 / (√π * u)) * exp (-u ^ 2)` for `u > 0`. -/
theorem erfc_le_two_div_sqrt_pi_mul_exp_neg_sq {u : ℝ} (hu : 0 < u) :
    TauCeti.Real.erfc u ≤ 2 / (√Real.pi * u) * Real.exp (-u ^ 2) := by
  let G : ℝ → ℝ := fun s ↦ TauCeti.Real.erfc s - 2 / (√Real.pi * u) * Real.exp (-(u * s))
  have hG_deriv : ∀ s : ℝ, HasDerivAt G
      ((2 / √Real.pi) * (Real.exp (-(u * s)) - Real.exp (-s ^ 2))) s := fun s ↦ by
    have h2 : HasDerivAt (fun t : ℝ ↦ -(u * t)) (-u) s := by
      simpa using ((hasDerivAt_id s).const_mul u).fun_neg
    refine ((TauCeti.Real.hasDerivAt_erfc s).fun_sub
      (h2.exp.const_mul (2 / (√Real.pi * u)))).congr_deriv ?_
    field_simp [(Real.sqrt_pos.mpr Real.pi_pos).ne', hu.ne']; ring
  have hG_diff : Differentiable ℝ G := fun s ↦ (hG_deriv s).differentiableAt
  have hmono : MonotoneOn G (Ici u) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici u) hG_diff.continuous.continuousOn
      hG_diff.differentiableOn fun s hs ↦ ?_
    rw [interior_Ici, mem_Ioi] at hs; rw [(hG_deriv s).deriv]
    exact mul_nonneg (by positivity) (sub_nonneg.mpr (Real.exp_le_exp.mpr (by nlinarith)))
  have htend : Filter.Tendsto G Filter.atTop (nhds 0) := by
    have hlin : Filter.Tendsto (fun s : ℝ ↦ -(u * s)) Filter.atTop Filter.atBot :=
      Filter.tendsto_neg_atTop_atBot.comp (Filter.Tendsto.const_mul_atTop hu Filter.tendsto_id)
    simpa using TauCeti.Real.tendsto_erfc_atTop.sub
      ((Real.tendsto_exp_atBot.comp hlin).const_mul (2 / (√Real.pi * u)))
  have hGu_le : G u ≤ 0 := ge_of_tendsto htend
    (Filter.eventually_atTop.mpr ⟨u, fun s hs ↦ hmono (le_rfl : u ∈ Ici u) hs hs⟩)
  dsimp only [G] at hGu_le; rw [show -(u * u) = -u ^ 2 by ring] at hGu_le; linarith

private lemma log_inv_gt_nine {ε' : ℝ} (hε'0 : 0 < ε') (hε'1 : ε' ≤ 1 / 10000) :
    9 < Real.log (1 / ε') := by
  have hexp9 : Real.exp 9 < 10000 := by
    have he : Real.exp 1 < 68 / 25 := by linarith [Real.exp_one_lt_d9]
    rw [show Real.exp 9 = (Real.exp 1) ^ 9 by simp]
    exact (pow_lt_pow_left₀ he (Real.exp_pos 1).le (by decide)).trans (by norm_num)
  have h10000 : (10000 : ℝ) ≤ 1 / ε' := by
    have h := one_div_le_one_div_of_le hε'0 hε'1; norm_num at h; rwa [one_div]
  simpa using Real.log_lt_log (Real.exp_pos 9) (hexp9.trans_le h10000)

private lemma ceil_log_min_le (ε : ℝ) :
    Nat.ceil (Real.log (1 / min ε (1 / 10000))) ≤ 14 * (Nat.ceil (Real.log (1 / ε)) + 1) := by
  rcases le_or_gt ε (1 / 10000) with hle | hgt
  · rw [min_eq_left hle]; omega
  · rw [min_eq_right hgt.le, show (1 : ℝ) / (1 / 10000) = 10000 by norm_num]
    have hlog14 : Real.log 10000 ≤ 14 := by
      rw [Real.log_le_iff_le_exp (by norm_num)]
      have he2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      exact (by norm_num : (10000 : ℝ) ≤ 2 ^ 14).trans
        ((pow_le_pow_left₀ (by norm_num) he2 14).trans_eq (by simp))
    have hceil14 : Nat.ceil (Real.log 10000) ≤ 14 := Nat.ceil_le.mpr (by exact_mod_cast hlog14)
    omega

private lemma one_le_ceil_log_inv {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) :
    1 ≤ Nat.ceil (Real.log (1 / ε)) := by
  have h : (2 : ℝ) ≤ 1 / ε := by
    have h' := one_div_le_one_div_of_le hε0 hε1; norm_num at h'; rwa [one_div]
  exact Nat.ceil_pos.mpr (Real.log_pos (by linarith))

private lemma erfc_tail_le_eps_of_gt_log {ε' x : ℝ} (hε'0 : 0 < ε') (hε'1 : ε' ≤ 1 / 10000)
    (hx : Real.log (1 / ε') < x) : |1 - TauCeti.Real.erf x| ≤ ε' := by
  set t₀ : ℝ := Real.log (1 / ε')
  have ht₀_gt9 : 9 < t₀ := log_inv_gt_nine hε'0 hε'1
  rw [abs_of_pos (sub_pos.mpr (TauCeti.Real.erf_lt_one x)), ← TauCeti.Real.erfc_def]
  have hpref : 2 / (√Real.pi * t₀) ≤ 1 := by
    have hpi : 1 < √Real.pi := by
      rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one (by linarith [Real.pi_gt_three])
    rw [div_le_one (by positivity)]; nlinarith
  have hexp_le : Real.exp (-t₀ ^ 2) ≤ ε' :=
    (Real.exp_le_exp.mpr (by nlinarith : -t₀ ^ 2 ≤ -t₀)).trans_eq
      (by rw [Real.exp_neg, Real.exp_log (by positivity), one_div, inv_inv])
  exact ((TauCeti.Real.strictAnti_erfc hx).le.trans
    (erfc_le_two_div_sqrt_pi_mul_exp_neg_sq (by linarith))).trans
    ((mul_le_mul hpref hexp_le (Real.exp_pos _).le zero_le_one).trans_eq (one_mul ε'))

/-- Partial sum `∑_{n=0}^N (-1)^n x^(2n+1) / ((2n+1) n!)` of the unnormalized `erf` series. -/
def erfSeriesPartialSum (N : ℕ) (x : ℝ) : ℝ :=
  ∑ n ∈ Finset.range (N + 1),
    (-1 : ℝ) ^ n * x ^ (2 * n + 1) / ((2 * n + 1 : ℝ) * (n.factorial : ℝ))

lemma erfSeriesPartialSum_def (N : ℕ) (x : ℝ) :
    erfSeriesPartialSum N x = ∑ n ∈ Finset.range (N + 1),
      (-1 : ℝ) ^ n * x ^ (2 * n + 1) / ((2 * n + 1 : ℝ) * (n.factorial : ℝ)) := by rfl

private lemma abs_erfSeries_trunc_sub_erf_le {ε' x : ℝ} (hε'0 : 0 < ε') (hε'1 : ε' ≤ 1 / 10000)
    (hx0 : 0 < x) (hx_le : x ≤ (Nat.ceil (Real.log (1 / ε')) : ℝ)) :
    |(2 / √Real.pi) * erfSeriesPartialSum (10 * (Nat.ceil (Real.log (1 / ε'))) ^ 2) x -
      TauCeti.Real.erf x| ≤ ε' / 8 := by
  set t₀ : ℝ := Real.log (1 / ε')
  set L' : ℕ := Nat.ceil t₀
  set N : ℕ := 10 * L' ^ 2
  have ht₀_gt9 : 9 < t₀ := log_inv_gt_nine hε'0 hε'1
  have ht₀_le_L : t₀ ≤ (L' : ℝ) := Nat.le_ceil t₀
  have hL_lt : (L' : ℝ) < t₀ + 1 := Nat.ceil_lt_add_one (by linarith)
  have hL_ge10 : 10 ≤ L' := by
    have : 9 < (L' : ℝ) := ht₀_gt9.trans_le ht₀_le_L
    exact_mod_cast (Int.lt_iff_add_one_le.mp (by exact_mod_cast this : (9 : ℤ) < (L' : ℤ)))
  have hN_pos : 0 < N := by dsimp only [N]; nlinarith
  let term : ℕ → ℝ := fun n ↦
    (2 / √Real.pi) * ((-1 : ℝ) ^ n * x ^ (2 * n + 1) / ((2 * (n : ℝ) + 1) * (n.factorial : ℝ)))
  rw [erfSeriesPartialSum_def, Finset.mul_sum]
  have htail_hasSum : HasSum (fun k ↦ term (k + (N + 1)))
      (TauCeti.Real.erf x - ∑ n ∈ Finset.range (N + 1), term n) :=
    (hasSum_nat_add_iff (N + 1)).mpr (by simpa [sub_add_cancel] using hasSum_erf_series x)
  set r : ℝ := (Real.exp 1)⁻¹
  have hr_nonneg : 0 ≤ r := by positivity
  have hr_lt : r < 2 / 5 := by
    dsimp only [r]; rw [inv_lt_iff_one_lt_mul₀ (Real.exp_pos 1)]; linarith [Real.exp_one_gt_d9]
  have h_e2_lt10 : (Real.exp 1) ^ 2 ≤ 10 := by
    have he : Real.exp 1 < 68 / 25 := by linarith [Real.exp_one_lt_d9]
    have hsq := pow_lt_pow_left₀ he (Real.exp_pos 1).le (by decide : 2 ≠ 0)
    linarith [show (68 / 25 : ℝ) ^ 2 < 10 by norm_num]
  have hgeom : HasSum (fun k : ℕ ↦ ((2 / √Real.pi) * x * r ^ (N + 1)) * r ^ k)
      (((2 / √Real.pi) * x * r ^ (N + 1)) * (1 - r)⁻¹) :=
    (hasSum_geometric_of_lt_one hr_nonneg (by linarith)).mul_left _
  have hterm_le : ∀ k : ℕ, ‖term (k + (N + 1))‖ ≤ ((2 / √Real.pi) * x * r ^ (N + 1)) * r ^ k :=
      fun k ↦ by
    set m : ℕ := k + (N + 1)
    have hm_ge_N : N ≤ m := by dsimp only [m]; omega
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (lt_of_lt_of_le hN_pos hm_ge_N)
    have h2m1_ge1 : (1 : ℝ) ≤ 2 * (m : ℝ) + 1 := by linarith
    have hfac_ge : ((m : ℝ) / Real.exp 1) ^ m ≤ (m.factorial : ℝ) := pow_div_exp_le_factorial m
    have hratio_le : x ^ 2 * Real.exp 1 / (m : ℝ) ≤ r := by
      have hx2_le : x ^ 2 ≤ (L' : ℝ) ^ 2 := pow_le_pow_left₀ hx0.le hx_le 2
      have hN_le_m : (10 : ℝ) * (L' : ℝ) ^ 2 ≤ (m : ℝ) := by
        simpa [N] using (show (N : ℝ) ≤ (m : ℝ) by exact_mod_cast hm_ge_N)
      have hL2_pos : (0 : ℝ) < (L' : ℝ) ^ 2 := by
        have : (0 : ℝ) < (L' : ℝ) := by exact_mod_cast (by omega : 0 < L')
        positivity
      refine (div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_right hx2_le (Real.exp_pos 1).le)
        (by positivity) hN_le_m).trans ?_
      rw [show (L' : ℝ) ^ 2 * Real.exp 1 / ((10 : ℝ) * (L' : ℝ) ^ 2) = Real.exp 1 / 10 by
        field_simp [hL2_pos.ne']]
      dsimp only [r]
      rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 10), inv_mul_eq_div, le_div_iff₀ (Real.exp_pos 1)]
      simpa [sq] using h_e2_lt10
    dsimp only [term]
    have hden_pos : (0 : ℝ) < (2 * (m : ℝ) + 1) * (m.factorial : ℝ) :=
      mul_pos (by linarith) (Nat.cast_pos.mpr m.factorial_pos)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 / √Real.pi),
      abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_pos (pow_pos hx0 _), abs_of_pos hden_pos]
    have hmain : x ^ (2 * m + 1) / ((2 * (m : ℝ) + 1) * (m.factorial : ℝ)) ≤ x * r ^ m :=
      (div_le_div_of_nonneg_left (by positivity) (by positivity)
        (mul_le_mul h2m1_ge1 hfac_ge (by positivity) (by linarith))).trans
        ((by
          rw [one_mul, pow_succ', pow_mul, mul_div_assoc]; congr 1
          rw [← div_pow]; congr 1; field_simp [(Real.exp_pos 1).ne', hm_pos.ne'] :
          x ^ (2 * m + 1) / (1 * (((m : ℝ) / Real.exp 1) ^ m)) =
            x * (x ^ 2 * Real.exp 1 / (m : ℝ)) ^ m).le.trans
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hratio_le m) hx0.le))
    exact (mul_le_mul_of_nonneg_left hmain (by positivity)).trans_eq
      (by dsimp only [m]; rw [add_comm k (N + 1), pow_add]; ring)
  have hnorm_sum : Summable (fun k ↦ ‖term (k + (N + 1))‖) :=
    hgeom.summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_le
  rw [abs_sub_comm, ← Real.norm_eq_abs, ← htail_hasSum.tsum_eq]
  have h_bound1 : ‖∑' k, term (k + (N + 1))‖ ≤
      ((2 / √Real.pi) * x * r ^ (N + 1)) * (1 - r)⁻¹ :=
    (norm_tsum_le_tsum_norm hnorm_sum).trans
      ((hnorm_sum.tsum_le_tsum hterm_le hgeom.summable).trans_eq hgeom.tsum_eq)
  have hconst_le3 : (2 / √Real.pi) * (1 - r)⁻¹ ≤ 3 := by
    have hsqrt_gt : (3 / 2 : ℝ) < √Real.pi := by
      have h94 : (3 / 2 : ℝ) ^ 2 < Real.pi := by linarith [Real.pi_gt_three]
      simpa [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3 / 2)] using Real.sqrt_lt_sqrt (by norm_num) h94
    have h1 : 2 / √Real.pi ≤ 4 / 3 := by rw [div_le_iff₀ (by linarith)]; linarith
    have h2 : (1 - r)⁻¹ ≤ 5 / 3 := by rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
    exact (mul_le_mul h1 h2 (inv_nonneg.mpr (by linarith)) (by norm_num)).trans (by norm_num)
  have hN1_ge : 2 * t₀ + 10 ≤ ((N + 1 : ℕ) : ℝ) := by
    rw [show ((N + 1 : ℕ) : ℝ) = 10 * (L' : ℝ) ^ 2 + 1 by dsimp only [N]; push_cast; ring]
    nlinarith
  have hx_mul_exp : x * r ^ (N + 1) ≤ 2 * Real.exp (-10) * ε' := by
    rw [show r ^ (N + 1) = Real.exp (-(((N + 1 : ℕ) : ℝ))) by
      dsimp only [r]; rw [inv_pow, ← Real.exp_nat_mul, mul_one, Real.exp_neg]]
    have hexp_le : Real.exp (-(((N + 1 : ℕ) : ℝ))) ≤
        Real.exp (-t₀) * Real.exp (-10) * Real.exp (-t₀) := by
      rw [← Real.exp_add, ← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
    have ht_exp_le1 : t₀ * Real.exp (-t₀) ≤ 1 := by
      rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos t₀)]
      linarith [Real.add_one_le_exp t₀]
    have hexp_t0 : Real.exp (-t₀) = ε' := by
      rw [Real.exp_neg, Real.exp_log (by positivity), one_div, inv_inv]
    exact (mul_le_mul (by linarith : x ≤ 2 * t₀) hexp_le (Real.exp_pos _).le (by linarith)).trans
      ((by rw [hexp_t0]; ring :
        (2 * t₀) * (Real.exp (-t₀) * Real.exp (-10) * Real.exp (-t₀)) =
          2 * (t₀ * Real.exp (-t₀)) * Real.exp (-10) * ε').le.trans
        ((by gcongr : 2 * (t₀ * Real.exp (-t₀)) * Real.exp (-10) * ε' ≤
          2 * 1 * Real.exp (-10) * ε').trans_eq (by ring)))
  have hexp_neg10 : Real.exp (-10) ≤ 1 / 1024 := by
    rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos 10) (by norm_num)]
    have he2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    exact (by norm_num : ((1 / 1024 : ℝ))⁻¹ = (2 : ℝ) ^ 10).le.trans
      ((pow_le_pow_left₀ (by norm_num) he2 10).trans_eq (by simp))
  have h1 : ‖∑' k, term (k + (N + 1))‖ ≤ ((2 / √Real.pi) * (1 - r)⁻¹) * (x * r ^ (N + 1)) := by
    linarith [show ((2 / √Real.pi) * x * r ^ (N + 1)) * (1 - r)⁻¹ =
      ((2 / √Real.pi) * (1 - r)⁻¹) * (x * r ^ (N + 1)) by ring]
  have h2 : ((2 / √Real.pi) * (1 - r)⁻¹) * (x * r ^ (N + 1)) ≤ 3 * (2 * Real.exp (-10) * ε') :=
    mul_le_mul hconst_le3 hx_mul_exp (by positivity) (by norm_num)
  have h3 : 3 * (2 * Real.exp (-10) * ε') ≤ 3 * (2 * (1 / 1024) * ε') := by gcongr
  linarith

private lemma diagSizes_bind_nil {α β : Type*} {p : RealRAMProg α} (hd : p.IsDeterministic)
    (hp : p.diagSizes = []) {f : α → RealRAMProg β} (hf : ∀ a, (f a).diagSizes = []) :
    (p.bind f).diagSizes = [] := by
  induction p with
  | pure a => exact hf a
  | op1 op x k ih => exact ih (evalUnaryOp op x) hd hp
  | op2 op x y k ih => exact ih (evalBinaryOp op x y) hd hp
  | diag A hA k => exact False.elim (List.cons_ne_nil _ _ hp)
  | bernoulli _ _ _ => exact False.elim hd

/-- Auxiliary Real-RAM loop accumulating the unnormalized `erf` Taylor partial sum. -/
private def erfSeriesLoop (negX2 : ℝ) : ℕ → ℕ → ℝ → ℝ → RealRAMProg ℝ
  | 0, n, acc, term =>
      .op2 .div term (2 * (n : ℝ) + 1) fun s ↦ .op2 .add acc s fun acc' ↦ .pure acc'
  | rem + 1, n, acc, term =>
      .op2 .div term (2 * (n : ℝ) + 1) fun s ↦ .op2 .add acc s fun acc' ↦
        .op2 .mul term negX2 fun t1 ↦ .op2 .div t1 ((n : ℝ) + 1) fun term' ↦
          erfSeriesLoop negX2 rem (n + 1) acc' term'

private lemma diagSizes_op1 {α : Type*} (op : UnaryOp) (x : ℝ) (k : ℝ → RealRAMProg α) :
    (RealRAMProg.op1 op x k).diagSizes = (k (evalUnaryOp op x)).diagSizes := rfl
private lemma diagSizes_op2 {α : Type*} (op : BinaryOp) (x y : ℝ) (k : ℝ → RealRAMProg α) :
    (RealRAMProg.op2 op x y k).diagSizes = (k (evalBinaryOp op x y)).diagSizes := rfl

private lemma erfSeriesLoop_isDeterministic (negX2 : ℝ) :
    ∀ (rem n : ℕ) (acc term : ℝ), (erfSeriesLoop negX2 rem n acc term).IsDeterministic
  | 0, _, _, _ => by
      simp only [erfSeriesLoop, isDeterministic_op2, RealRAMProg.isDeterministic_pure]
  | rem + 1, n, _, _ => erfSeriesLoop_isDeterministic negX2 rem (n + 1) _ _

private lemma erfSeriesLoop_arithCost (negX2 : ℝ) :
    ∀ (rem n : ℕ) (acc term : ℝ), (erfSeriesLoop negX2 rem n acc term).arithCost = 4 * rem + 2
  | 0, _, _, _ => by simp [erfSeriesLoop, arithCost_op2]
  | rem + 1, n, _, _ => by
      simp only [erfSeriesLoop, arithCost_op2, erfSeriesLoop_arithCost negX2 rem (n + 1)]; omega

private lemma erfSeriesLoop_diagSizes (negX2 : ℝ) :
    ∀ (rem n : ℕ) (acc term : ℝ), (erfSeriesLoop negX2 rem n acc term).diagSizes = []
  | 0, _, _, _ => rfl
  | rem + 1, n, _, _ => erfSeriesLoop_diagSizes negX2 rem (n + 1) _ _

private lemma erfSeriesLoop_runDet (x : ℝ) :
    ∀ (rem n : ℕ) (acc : ℝ),
      (erfSeriesLoop (-(x * x)) rem n acc
          ((-1 : ℝ) ^ n * x ^ (2 * n + 1) / (n.factorial : ℝ))).runDet =
        acc + ∑ j ∈ Finset.range (rem + 1),
          (-1 : ℝ) ^ (n + j) * x ^ (2 * (n + j) + 1) /
            ((2 * ((n + j : ℕ) : ℝ) + 1) * ((n + j).factorial : ℝ))
  | 0, n, acc => by
      dsimp only [erfSeriesLoop, runDet_op2, RealRAMProg.runDet_pure, evalBinaryOp_div,
        evalBinaryOp_add]
      rw [Nat.zero_add, Finset.sum_range_one, add_zero, div_div, mul_comm (n.factorial : ℝ)]
  | rem + 1, n, acc => by
      dsimp only [erfSeriesLoop, runDet_op2, evalBinaryOp_div, evalBinaryOp_add, evalBinaryOp_mul]
      have hterm' : ((-1 : ℝ) ^ n * x ^ (2 * n + 1) / (n.factorial : ℝ) * -(x * x)) /
          ((n : ℝ) + 1) = (-1 : ℝ) ^ (n + 1) * x ^ (2 * (n + 1) + 1) / ((n + 1).factorial : ℝ) := by
        rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
        have hfac : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
        have hn1 : ((n : ℝ) + 1) ≠ 0 := by linarith [Nat.cast_nonneg (α := ℝ) n]
        rw [show 2 * (n + 1) + 1 = (2 * n + 1) + 2 by omega, pow_add, pow_add]
        field_simp [hfac, hn1]; ring
      rw [hterm', erfSeriesLoop_runDet x rem (n + 1)]
      conv_rhs => rw [Finset.sum_range_succ']
      simp only [add_zero]; rw [div_div, mul_comm (n.factorial : ℝ)]
      have hsum_eq : (∑ k ∈ Finset.range (rem + 1), (-1 : ℝ) ^ (n + 1 + k) *
          x ^ (2 * (n + 1 + k) + 1) / ((2 * ((n + 1 + k : ℕ) : ℝ) + 1) *
            ((n + 1 + k).factorial : ℝ))) = ∑ k ∈ Finset.range (rem + 1),
          (-1 : ℝ) ^ (n + (k + 1)) * x ^ (2 * (n + (k + 1)) + 1) /
            ((2 * ((n + (k + 1) : ℕ) : ℝ) + 1) * ((n + (k + 1)).factorial : ℝ)) :=
        Finset.sum_congr rfl fun k _ ↦ by rw [show n + 1 + k = n + (k + 1) by omega]
      rw [hsum_eq]; ring

/-- Explicit deterministic `RealRAMProg ℝ` algorithm approximating `TauCeti.Real.erf x` (`x > 0`)
within additive error `ε` (`0 < ε ≤ 1 / 2`) in `O(log^2(1 / ε))` arithmetic operations
(`prop:err`). -/
def approxErfProg (ε x : ℝ) : RealRAMProg ℝ :=
  .op2 .min ε (1 / 10000) fun ε' ↦ .op2 .div 1 ε' fun invEps ↦
    .op1 .log invEps fun logInvEps ↦ .op2 .lt logInvEps x fun cmp ↦
      if cmp = 1 then .pure 1
      else
        .op1 .ceil logInvEps fun cReal ↦
          let N : ℕ := 10 * (Int.floor cReal).toNat ^ 2
          .op2 .mul x x fun x2 ↦ .op1 .neg x2 fun negX2 ↦
            (erfSeriesLoop negX2 N 0 0 x).bind fun S ↦
              .op1 .sqrt Real.pi fun sqrtPi ↦ .op2 .div 2 sqrtPi fun twoDivSqrtPi ↦
                .op2 .mul twoDivSqrtPi S fun rawY ↦ .op2 .max 0 rawY fun y ↦ .pure y

/-- `approxErfProg ε x` is deterministic (`IsDeterministic`) for all `ε, x : ℝ`. -/
theorem approxErfProg_isDeterministic (ε x : ℝ) : (approxErfProg ε x).IsDeterministic := by
  dsimp only [approxErfProg]; simp only [isDeterministic_op1, isDeterministic_op2]; split_ifs
  · exact RealRAMProg.isDeterministic_pure 1
  · simp only [isDeterministic_op1, isDeterministic_op2]
    exact RealRAMProg.isDeterministic_bind (erfSeriesLoop_isDeterministic _ _ _ _ _) fun _ ↦
      by simp only [isDeterministic_op1, isDeterministic_op2, RealRAMProg.isDeterministic_pure]

/-- `approxErfProg ε x` performs zero symmetric matrix diagonalizations. -/
theorem approxErfProg_diagSizes (ε x : ℝ) : (approxErfProg ε x).diagSizes = [] := by
  dsimp only [approxErfProg]; simp only [diagSizes_op1, diagSizes_op2]; split_ifs
  · rfl
  · simp only [diagSizes_op1, diagSizes_op2]
    exact diagSizes_bind_nil (erfSeriesLoop_isDeterministic _ _ _ _ _)
      (erfSeriesLoop_diagSizes _ _ _ _ _) fun _ ↦ rfl

/-- Explicit closed-form evaluation of `(approxErfProg ε x).runDet`, matching `prop:err`. -/
theorem approxErfProg_runDet_eq (ε x : ℝ) :
    (approxErfProg ε x).runDet =
      let ε' := min ε (1 / 10000)
      if Real.log (1 / ε') < x then 1
      else max 0 ((2 / √Real.pi) *
        erfSeriesPartialSum (10 * (Nat.ceil (Real.log (1 / ε'))) ^ 2) x) := by
  dsimp only [approxErfProg, runDet_op1, runDet_op2, evalBinaryOp_min, evalBinaryOp_div,
    evalUnaryOp_log, evalBinaryOp_lt]
  set ε' : ℝ := min ε (1 / 10000)
  by_cases hlt : Real.log (1 / ε') < x
  · simp only [hlt, ↓reduceIte, RealRAMProg.runDet_pure]
  · simp only [hlt, ↓reduceIte, zero_ne_one, runDet_op1, runDet_op2, evalUnaryOp_ceil,
      evalBinaryOp_mul, evalUnaryOp_neg]
    rw [Int.floor_intCast, int_ceil_toNat_eq_nat_ceil,
      RealRAMProg.runDet_bind (erfSeriesLoop_isDeterministic _ _ _ _ _)]
    have hloop := erfSeriesLoop_runDet x (10 * (Nat.ceil (Real.log (1 / ε'))) ^ 2) 0 0
    simp only [pow_zero, mul_zero, zero_add, pow_one, one_mul, Nat.factorial_zero, Nat.cast_one,
      div_one] at hloop
    rw [hloop]; simp only [runDet_op1, runDet_op2, evalUnaryOp_sqrt, evalBinaryOp_div,
      evalBinaryOp_mul, evalBinaryOp_max, RealRAMProg.runDet_pure, erfSeriesPartialSum_def]

/-- `(approxErfProg ε x).runDet` is always nonnegative (`0 ≤ y`). -/
theorem approxErfProg_nonneg (ε x : ℝ) : 0 ≤ (approxErfProg ε x).runDet := by
  rw [approxErfProg_runDet_eq]; dsimp only; split_ifs <;> [norm_num; exact le_max_left 0 _]

/-- **Accuracy of `approxErfProg` (`prop:err`)**. -/
theorem abs_approxErfProg_sub_erf_le {ε x : ℝ} (hε0 : 0 < ε) (hx : 0 < x) :
    |(approxErfProg ε x).runDet - TauCeti.Real.erf x| ≤ ε := by
  rw [approxErfProg_runDet_eq]; dsimp only
  set ε' : ℝ := min ε (1 / 10000)
  have hε'0 : 0 < ε' := lt_min hε0 (by norm_num)
  have hε'1 : ε' ≤ 1 / 10000 := min_le_right _ _
  have hε'_le : ε' ≤ ε := min_le_left _ _
  split_ifs with hlt
  · exact (erfc_tail_le_eps_of_gt_log hε'0 hε'1 hlt).trans hε'_le
  · push Not at hlt
    have herr := abs_erfSeries_trunc_sub_erf_le hε'0 hε'1 hx (hlt.trans (Nat.le_ceil _))
    have hclamp := abs_max_zero_sub_le_of_nonneg
      (y := (2 / √Real.pi) * erfSeriesPartialSum (10 * (Nat.ceil (Real.log (1 / ε'))) ^ 2) x)
      (TauCeti.Real.erf_nonneg hx.le)
    linarith

/-- **Operation-count bound for `approxErfProg` (`prop:err`)**. -/
theorem approxErfProg_arithCost_le (ε x : ℝ) :
    (approxErfProg ε x).arithCost ≤ 8000 * (Nat.ceil (Real.log (1 / ε)) + 1) ^ 2 := by
  set L : ℕ := Nat.ceil (Real.log (1 / ε))
  have hL1_pos : 1 ≤ (L + 1) ^ 2 := Nat.one_le_pow 2 (L + 1) (Nat.succ_pos L)
  dsimp only [approxErfProg, arithCost_op1, arithCost_op2, evalBinaryOp_min, evalBinaryOp_div,
    evalUnaryOp_log, evalBinaryOp_lt]
  set ε' : ℝ := min ε (1 / 10000)
  by_cases hlt : Real.log (1 / ε') < x
  · simp only [hlt, ↓reduceIte, RealRAMProg.arithCost_pure]; omega
  · simp only [hlt, ↓reduceIte, zero_ne_one, arithCost_op1, arithCost_op2, evalUnaryOp_ceil,
      evalBinaryOp_mul, evalUnaryOp_neg]
    rw [Int.floor_intCast, int_ceil_toNat_eq_nat_ceil]
    set L' : ℕ := Nat.ceil (Real.log (1 / ε'))
    have hbind := RealRAMProg.arithCost_bind_const (erfSeriesLoop (-(x * x)) (10 * L' ^ 2) 0 0 x)
      (fun S ↦ .op1 .sqrt Real.pi fun sqrtPi ↦ .op2 .div 2 sqrtPi fun twoDivSqrtPi ↦
        .op2 .mul twoDivSqrtPi S fun rawY ↦ .op2 .max 0 rawY fun y ↦ .pure y) 4
      (fun _ ↦ by simp [arithCost_op1, arithCost_op2])
    rw [erfSeriesLoop_arithCost] at hbind
    have hL' : L' ≤ 14 * (L + 1) := ceil_log_min_le ε
    have hL'_sq : L' ^ 2 ≤ 196 * (L + 1) ^ 2 := by nlinarith
    omega

/-- **Complete Real-RAM specification of `approxErfProg` (`prop:err`)**. -/
theorem prop_err_realRAM {ε x : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) (hx : 0 < x) :
    (approxErfProg ε x).IsDeterministic ∧ 0 ≤ (approxErfProg ε x).runDet ∧
      |(approxErfProg ε x).runDet - TauCeti.Real.erf x| ≤ ε ∧
      (approxErfProg ε x).arithCost ≤ 32000 * (Nat.ceil (Real.log (1 / ε))) ^ 2 := by
  refine ⟨approxErfProg_isDeterministic ε x, approxErfProg_nonneg ε x,
    abs_approxErfProg_sub_erf_le hε0 hx, ?_⟩
  have hcost := approxErfProg_arithCost_le ε x
  have hL1 : 1 ≤ Nat.ceil (Real.log (1 / ε)) := one_le_ceil_log_inv hε0 hε1; nlinarith

/-- Structured `RatRAMProg` core of the rational `erf` approximation algorithm at log-precision
`L'`, branching on `L' < q` and otherwise evaluating `max 0 (2 * approxInvSqrtPiAux (2 * L' + 6)
* ∑ n ∈ Finset.range (10 * L' ^ 2 + 1), erfRatSeriesTerm q n)` via `RatRAMProg`. -/
def approxErfRatAuxProg (L' : ℕ) (q : ℚ) : RatRAMProg ℚ :=
  .op2 .lt (L' : ℚ) q fun cmp ↦
    if cmp = 1 then .pure 1
    else
      (approxInvSqrtPiAuxProg (2 * L' + 6)).bind fun rPi ↦
        (erfRatSeriesProg (10 * L' ^ 2) q).bind fun S ↦
          .op2 .mul 2 rPi fun twoRPi ↦
            .op2 .mul twoRPi S fun raw ↦
              .op2 .max 0 raw fun y ↦ .pure y

/-- Structured `RatRAMProg` approximating `TauCeti.Real.erf q` within additive error `ε`. -/
def approxErfRatProg (ε : ℝ) (q : ℚ) : RatRAMProg ℚ :=
  approxErfRatAuxProg (Nat.ceil (Real.log (1 / min ε (1 / 10000)))) q

/-- Rational approximation algorithm `approxErfRat ε q` for `TauCeti.Real.erf q` (`prop:err`). -/
def approxErfRat (ε : ℝ) (q : ℚ) : ℚ := (approxErfRatProg ε q).run

lemma approxErfRat_def (ε : ℝ) (q : ℚ) :
    approxErfRat ε q = (approxErfRatProg ε q).run := by rfl

private lemma approxErfRatAuxProg_run (L' : ℕ) (q : ℚ) :
    (approxErfRatAuxProg L' q).run =
      if (L' : ℚ) < q then 1
      else max 0 (2 * approxInvSqrtPiAux (2 * L' + 6) *
        ∑ n ∈ Finset.range (10 * L' ^ 2 + 1), erfRatSeriesTerm q n) := by
  dsimp only [approxErfRatAuxProg]
  rw [RatRAMProg.run_op2, evalRatBinaryOp_lt]
  by_cases hlt : (L' : ℚ) < q
  · simp [hlt]
  · simp only [hlt, ↓reduceIte, zero_ne_one, RatRAMProg.run_bind, approxInvSqrtPiAux_def,
      erfRatSeriesProg_run, RatRAMProg.run_op2, RatRAMProg.run_pure, evalRatBinaryOp_mul,
      evalRatBinaryOp_max]

/-- `approxErfRat ε q` is always nonnegative (`0 ≤ y`). -/
theorem approxErfRat_nonneg (ε : ℝ) (q : ℚ) : 0 ≤ approxErfRat ε q := by
  rw [approxErfRat_def, approxErfRatProg, approxErfRatAuxProg_run]; split_ifs
  · norm_num
  · exact le_max_left 0 _

/-- **Accuracy of `approxErfRat` (`prop:err`, rational model)**. -/
theorem abs_approxErfRat_sub_erf_le {ε : ℝ} {q : ℚ} (hε0 : 0 < ε) (hq : 0 < q) :
    |((approxErfRat ε q : ℚ) : ℝ) - TauCeti.Real.erf (q : ℝ)| ≤ ε := by
  rw [approxErfRat_def, approxErfRatProg, approxErfRatAuxProg_run]
  set ε' : ℝ := min ε (1 / 10000)
  have hε'0 : 0 < ε' := lt_min hε0 (by norm_num)
  have hε'1 : ε' ≤ 1 / 10000 := min_le_right _ _
  have hε'_le : ε' ≤ ε := min_le_left _ _
  set L' : ℕ := Nat.ceil (Real.log (1 / ε'))
  split_ifs with hgt
  · simpa using (erfc_tail_le_eps_of_gt_log hε'0 hε'1
      ((Nat.le_ceil _).trans_lt (by exact_mod_cast hgt))).trans hε'_le
  · push Not at hgt
    have hq_real : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
    have hq_le_L : (q : ℝ) ≤ (L' : ℝ) := by exact_mod_cast hgt
    set N : ℕ := 10 * L' ^ 2
    set rPi : ℚ := approxInvSqrtPiAux (2 * L' + 6)
    set S : ℚ := ∑ n ∈ Finset.range (N + 1), erfRatSeriesTerm q n
    have hS_cast : ((S : ℚ) : ℝ) = erfSeriesPartialSum N (q : ℝ) := by
      dsimp only [S]; rw [erfSeriesPartialSum_def]
      simp only [erfRatSeriesTerm_def, Rat.cast_sum, Rat.cast_div, Rat.cast_mul, Rat.cast_pow,
        Rat.cast_neg, Rat.cast_one, Rat.cast_add, Rat.cast_ofNat, Rat.cast_natCast]
    have h_trunc : |(2 / √Real.pi) * ((S : ℚ) : ℝ) - TauCeti.Real.erf (q : ℝ)| ≤ ε' / 8 := by
      rw [hS_cast]; exact abs_erfSeries_trunc_sub_erf_le hε'0 hε'1 hq_real hq_le_L
    have h_two_div_sqrt_gt1 : 1 < 2 / √Real.pi := by
      have hlt4 := Real.sqrt_lt_sqrt Real.pi_pos.le Real.pi_lt_four
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)] at hlt4
      rwa [one_lt_div (Real.sqrt_pos.mpr Real.pi_pos)]
    have hS_abs_le2 : |((S : ℚ) : ℝ)| ≤ 2 := by
      have herf_le1 : |TauCeti.Real.erf (q : ℝ)| ≤ 1 := (TauCeti.Real.abs_erf_lt_one _).le
      have hprod_le : |(2 / √Real.pi) * ((S : ℚ) : ℝ)| ≤ 2 := by
        have htri := abs_add_le ((2 / √Real.pi) * ((S : ℚ) : ℝ) - TauCeti.Real.erf (q : ℝ))
          (TauCeti.Real.erf (q : ℝ))
        rw [sub_add_cancel] at htri; linarith
      rw [abs_mul, abs_of_pos (by linarith)] at hprod_le
      nlinarith [abs_nonneg ((S : ℚ) : ℝ)]
    have hpow_le_eps : (1 / 2 : ℝ) ^ (2 * L' + 1) ≤ ε' := half_pow_two_mul_ceil_log_le hε'0
    have hrPi_err : |((rPi : ℚ) : ℝ) - 1 / √Real.pi| ≤ ε' / 32 := by
      have h1 := abs_approxInvSqrtPiAux_sub_le (2 * L' + 6)
      have h2 : (1 / 2 : ℝ) ^ (2 * L' + 6) = (1 / 32 : ℝ) * (1 / 2 : ℝ) ^ (2 * L' + 1) := by
        rw [show 2 * L' + 6 = (2 * L' + 1) + 5 by omega, pow_add]; ring
      linarith
    have h_pi_prop : |((2 * rPi * S : ℚ) : ℝ) - (2 / √Real.pi) * ((S : ℚ) : ℝ)| ≤ ε' / 8 := by
      rw [show ((2 * rPi * S : ℚ) : ℝ) - (2 / √Real.pi) * ((S : ℚ) : ℝ) =
        2 * (((rPi : ℚ) : ℝ) - 1 / √Real.pi) * ((S : ℚ) : ℝ) by push_cast; ring,
        abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      exact (by gcongr : 2 * |((rPi : ℚ) : ℝ) - 1 / √Real.pi| * |((S : ℚ) : ℝ)| ≤
        2 * (ε' / 32) * 2).trans_eq (by ring)
    rw [show ((max 0 (2 * rPi * S) : ℚ) : ℝ) = max 0 (((2 * rPi * S : ℚ) : ℝ)) by simp]
    have hclamp := abs_max_zero_sub_le_of_nonneg (y := ((2 * rPi * S : ℚ) : ℝ))
      (TauCeti.Real.erf_nonneg hq_real.le)
    have htri := abs_add_le (((2 * rPi * S : ℚ) : ℝ) - (2 / √Real.pi) * ((S : ℚ) : ℝ))
      ((2 / √Real.pi) * ((S : ℚ) : ℝ) - TauCeti.Real.erf (q : ℝ))
    rw [sub_add_sub_cancel] at htri; linarith

/-- **Rational operation-count bound for `approxErfRatProg` (`prop:err`)**. -/
theorem approxErfRatProg_arithCost_le (ε : ℝ) (q : ℚ) :
    (approxErfRatProg ε q).arithCost ≤ 13000 * (Nat.ceil (Real.log (1 / ε)) + 1) ^ 2 := by
  set L : ℕ := Nat.ceil (Real.log (1 / ε))
  have hL1_pos : 1 ≤ (L + 1) ^ 2 := Nat.one_le_pow 2 (L + 1) (Nat.succ_pos L)
  rw [approxErfRatProg]
  set L' : ℕ := Nat.ceil (Real.log (1 / min ε (1 / 10000)))
  dsimp only [approxErfRatAuxProg]
  rw [RatRAMProg.arithCost_op2, evalRatBinaryOp_lt]
  by_cases hgt : (L' : ℚ) < q
  · simp only [hgt, ↓reduceIte, RatRAMProg.arithCost_pure]; omega
  · simp only [hgt, ↓reduceIte, zero_ne_one]
    have hinv := approxInvSqrtPiAuxProg_arithCost_le (2 * L' + 6)
    have hser := erfRatSeriesProg_arithCost (10 * L' ^ 2) q
    have htail : ∀ (rPi S : ℚ),
        (RatRAMProg.op2 .mul 2 rPi fun twoRPi ↦
          RatRAMProg.op2 .mul twoRPi S fun raw ↦
            RatRAMProg.op2 .max 0 raw fun y ↦ RatRAMProg.pure y).arithCost = 3 :=
      fun _ _ ↦ rfl
    have hbind2 : ∀ rPi : ℚ,
        ((erfRatSeriesProg (10 * L' ^ 2) q).bind fun S ↦
          RatRAMProg.op2 .mul 2 rPi fun twoRPi ↦
            RatRAMProg.op2 .mul twoRPi S fun raw ↦
              RatRAMProg.op2 .max 0 raw fun y ↦ RatRAMProg.pure y).arithCost =
          60 * L' ^ 2 + 7 := fun rPi ↦ by
      rw [RatRAMProg.arithCost_bind, hser, htail]; omega
    have hbind1 := RatRAMProg.arithCost_bind_le (approxInvSqrtPiAuxProg (2 * L' + 6))
      (fun rPi ↦ (erfRatSeriesProg (10 * L' ^ 2) q).bind fun S ↦
        RatRAMProg.op2 .mul 2 rPi fun twoRPi ↦
          RatRAMProg.op2 .mul twoRPi S fun raw ↦
            RatRAMProg.op2 .max 0 raw fun y ↦ RatRAMProg.pure y)
      (C := 60 * L' ^ 2 + 7) (le_of_eq (hbind2 _))
    have hL' : L' ≤ 14 * (L + 1) := ceil_log_min_le ε
    have hL'_sq : L' ^ 2 ≤ 196 * (L + 1) ^ 2 := by nlinarith only [hL']
    have hL'_lin : L' ≤ 14 * (L + 1) ^ 2 := hL'.trans (by nlinarith only [hL1_pos])
    omega

private lemma ratBitLen_max_le (x y : ℚ) :
    ratBitLen (max x y) ≤ max (ratBitLen x) (ratBitLen y) := by
  rcases le_total x y with h | h
  · rw [max_eq_right h]; exact le_max_right _ _
  · rw [max_eq_left h]; exact le_max_left _ _

private lemma approxErfRat_log_bounds {L L' : ℕ} (hL' : L' ≤ 14 * (L + 1)) :
    ratBitLen (L' : ℚ) ≤ Nat.log2 (L + 2) + 7 ∧
      Nat.log2 (2 * L' + 13) + 2 ≤ 4 * (Nat.log2 (L + 2) + 2) ∧
      Nat.log2 (10 * L' ^ 2 + 2) + 2 ≤ 6 * (Nat.log2 (L + 2) + 2) := by
  set m : ℕ := Nat.log2 (L + 2)
  have hm1 : 1 ≤ m := (by decide : 1 ≤ Nat.log2 2).trans (nat_log2_mono (by omega))
  have hL2_lt : L + 2 ≤ 2 ^ (m + 1) := (lt_two_pow_log2_succ (L + 2)).le
  have hL'1 : ratBitLen (L' : ℚ) ≤ m + 7 := by
    have hpow : L' ≤ 2 ^ (m + 5) := by
      rw [show m + 5 = 4 + (m + 1) by omega, pow_add]
      have : L' ≤ 16 * (L + 2) := by omega
      exact this.trans (Nat.mul_le_mul_left 16 hL2_lt)
    exact (ratBitLen_natCast_le L').trans (by have := nat_log2_le_of_le_two_pow hpow; omega)
  have hL'2 : Nat.log2 (2 * L' + 13) + 2 ≤ 4 * (m + 2) := by
    have hpow : 2 * L' + 13 ≤ 2 ^ (m + 7) := by
      rw [show m + 7 = 6 + (m + 1) by omega, pow_add]
      have : 2 * L' + 13 ≤ 64 * (L + 2) := by omega
      exact this.trans (Nat.mul_le_mul_left 64 hL2_lt)
    have := nat_log2_le_of_le_two_pow hpow; omega
  have hL'3 : Nat.log2 (10 * L' ^ 2 + 2) + 2 ≤ 6 * (m + 2) := by
    have hsq : L' ^ 2 ≤ 196 * (L + 2) ^ 2 := by nlinarith only [hL']
    have hL2_sq : (L + 2) ^ 2 ≤ 2 ^ (2 * m + 2) :=
      (Nat.pow_le_pow_left hL2_lt 2).trans_eq (by rw [← pow_mul]; congr 1; ring)
    have hpow : 10 * L' ^ 2 + 2 ≤ 2 ^ (2 * m + 13) := by
      rw [show 2 * m + 13 = 11 + (2 * m + 2) by omega, pow_add]
      have h12 : 1 ≤ (L + 2) ^ 2 := Nat.one_le_pow 2 (L + 2) (by omega)
      have : 10 * L' ^ 2 + 2 ≤ 2048 * (L + 2) ^ 2 := by nlinarith only [hsq, h12]
      exact this.trans (Nat.mul_le_mul_left 2048 hL2_sq)
    have := nat_log2_le_of_le_two_pow hpow; omega
  exact ⟨hL'1, hL'2, hL'3⟩

private lemma approxErfRatAuxProg_bitLen_le (L L' : ℕ) (q : ℚ) (hL' : L' ≤ 14 * (L + 1)) :
    (approxErfRatAuxProg L' q).maxOperandBitLen ≤
        80000 * ratBitLen q * (L + 1) ^ 2 * (Nat.log2 (L + 2) + 2) ∧
      ratBitLen (approxErfRatAuxProg L' q).run ≤
        80000 * ratBitLen q * (L + 1) ^ 2 * (Nat.log2 (L + 2) + 2) := by
  set Lq : ℕ := ratBitLen q
  set K : ℕ := Nat.log2 (L + 2) + 2
  set B : ℕ := 80000 * Lq * (L + 1) ^ 2 * K
  have hLq2 : 2 ≤ Lq := two_le_ratBitLen q
  have hK3 : 3 ≤ K := by
    have := (by decide : 1 ≤ Nat.log2 2).trans (nat_log2_mono (by omega : 2 ≤ L + 2))
    dsimp only [K]; omega
  have hL1_pos : 1 ≤ (L + 1) ^ 2 := Nat.one_le_pow 2 (L + 1) (Nat.succ_pos L)
  have hL1_le : L + 1 ≤ (L + 1) ^ 2 := Nat.le_self_pow (by decide) (L + 1)
  have hprod_ge1 : 1 ≤ Lq * (L + 1) ^ 2 := Nat.mul_pos (by omega) hL1_pos
  have hprodK_ge1 : 1 ≤ Lq * (L + 1) ^ 2 * K := Nat.mul_pos hprod_ge1 (by omega)
  have h_scale : ∀ a c : ℕ, a ≤ c * (Lq * (L + 1) ^ 2 * K) → c ≤ 80000 → a ≤ B :=
    fun a c ha hc ↦ ha.trans ((Nat.mul_le_mul_right _ hc).trans_eq (by dsimp only [B]; ring))
  have h_const_B : ∀ c : ℕ, c ≤ 80000 → c ≤ B := fun c hc ↦
    h_scale c c (Nat.le_mul_of_pos_right c hprodK_ge1) hc
  have h_lin_le : L + 1 ≤ Lq * (L + 1) ^ 2 * K :=
    hL1_le.trans ((Nat.le_mul_of_pos_left _ (by omega)).trans
      (Nat.le_mul_of_pos_right _ (by omega)))
  have h_lin_B : ∀ c : ℕ, c ≤ 80000 → c * (L + 1) ≤ B := fun c hc ↦
    h_scale (c * (L + 1)) c (Nat.mul_le_mul_left c h_lin_le) hc
  have h_linK_B : ∀ c : ℕ, c ≤ 80000 → c * (L + 1) * K ≤ B := fun c hc ↦ by
    refine h_scale (c * (L + 1) * K) c ?_ hc
    calc c * (L + 1) * K ≤ c * (L + 1) ^ 2 * K :=
          Nat.mul_le_mul_right K (Nat.mul_le_mul_left c hL1_le)
      _ ≤ c * (Lq * (L + 1) ^ 2) * K :=
          Nat.mul_le_mul_right K (Nat.mul_le_mul_left c (Nat.le_mul_of_pos_left _ (by omega)))
      _ = c * (Lq * (L + 1) ^ 2 * K) := by ring
  have h_K_B : ∀ c : ℕ, c ≤ 80000 → c * K ≤ B := fun c hc ↦
    h_scale (c * K) c ((Nat.mul_le_mul_right K (Nat.le_mul_of_pos_right c hprod_ge1)).trans_eq
      (by ring)) hc
  have h_full_B : ∀ c : ℕ, c ≤ 80000 → c * Lq * (L + 1) ^ 2 * K ≤ B := fun c hc ↦
    h_scale (c * Lq * (L + 1) ^ 2 * K) c (le_of_eq (by ring)) hc
  obtain ⟨hL'_len, hlog_inv, hlog_ser⟩ := approxErfRat_log_bounds hL'
  have hL'_B : ratBitLen (L' : ℚ) ≤ B :=
    (hL'_len.trans (by dsimp only [K]; omega : Nat.log2 (L + 2) + 7 ≤ 3 * K)).trans
      (h_K_B 3 (by decide))
  have hq_B : ratBitLen q ≤ B :=
    h_scale Lq 1 (by
      calc Lq ≤ Lq * ((L + 1) ^ 2 * K) :=
        Nat.le_mul_of_pos_right Lq (Nat.mul_pos hL1_pos (by omega))
        _ = 1 * (Lq * (L + 1) ^ 2 * K) := by ring) (by decide)
  have h1_B : ratBitLen (1 : ℚ) ≤ B := by rw [ratBitLen_one]; exact h_const_B 2 (by decide)
  have h0_B : ratBitLen (0 : ℚ) ≤ B := by rw [ratBitLen_zero]; exact h_const_B 2 (by decide)
  have h2_len : ratBitLen (2 : ℚ) ≤ 3 := by
    have h2n : ratBitLen (2 : ℚ) ≤ Nat.log2 2 + 2 := by simpa using ratBitLen_natCast_le 2
    have h2l : Nat.log2 2 ≤ 1 := nat_log2_le_of_le_two_pow (by decide : 2 ≤ 2 ^ 1)
    omega
  have h2_B : ratBitLen (2 : ℚ) ≤ B := h2_len.trans (h_const_B 3 (by decide))
  have hcmp_B : ratBitLen (if (L' : ℚ) < q then (1 : ℚ) else 0) ≤ B := by
    split_ifs <;> [exact h1_B; exact h0_B]
  dsimp only [approxErfRatAuxProg]
  by_cases hgt : (L' : ℚ) < q
  · constructor
    · rw [RatRAMProg.maxOperandBitLen_op2, evalRatBinaryOp_lt]
      simp only [hgt, ↓reduceIte, RatRAMProg.maxOperandBitLen_pure, max_le_iff, and_assoc]
      exact ⟨hL'_B, hq_B, by simpa [hgt] using hcmp_B, Nat.zero_le _⟩
    · rw [RatRAMProg.run_op2, evalRatBinaryOp_lt]
      simpa [hgt] using h1_B
  · have hinv_B : (approxInvSqrtPiAuxProg (2 * L' + 6)).maxOperandBitLen ≤ B := by
      have h1 := approxInvSqrtPiAuxProg_maxOperandBitLen_le (2 * L' + 6)
      have h2 : 2 * L' + 6 + 6 ≤ 40 * (L + 1) := by omega
      have h3 : 44 * (2 * L' + 6 + 6) * (Nat.log2 (2 * L' + 6 + 7) + 2) ≤
          44 * (40 * (L + 1)) * (4 * K) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left 44 h2) (by simpa [Nat.add_assoc] using hlog_inv)
      have h4 : 44 * (40 * (L + 1)) * (4 * K) = 7040 * (L + 1) * K := by ring
      exact h1.trans ((h3.trans_eq h4).trans (h_linK_B 7040 (by decide)))
    have hrPi_len : ratBitLen (approxInvSqrtPiAux (2 * L' + 6)) ≤ 74 * (L + 1) := by
      have := ratBitLen_approxInvSqrtPiAux_le (2 * L' + 6); omega
    have htwoRPi_len : ratBitLen (2 * approxInvSqrtPiAux (2 * L' + 6)) ≤ 77 * (L + 1) :=
      (ratBitLen_mul_le 2 _).trans (by omega)
    have hN1 : 10 * L' ^ 2 + 1 ≤ 1961 * (L + 1) ^ 2 := by nlinarith only [hL', hL1_pos]
    have hser_B : (erfRatSeriesProg (10 * L' ^ 2) q).maxOperandBitLen ≤ B := by
      have h1 := erfRatSeriesProg_maxOperandBitLen_le (10 * L' ^ 2) q
      have h2 : 6 * Lq * (10 * L' ^ 2 + 1) * (Nat.log2 (10 * L' ^ 2 + 2) + 2) ≤
          6 * Lq * (1961 * (L + 1) ^ 2) * (6 * K) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left (6 * Lq) hN1) hlog_ser
      have h3 : 6 * Lq * (1961 * (L + 1) ^ 2) * (6 * K) = 70596 * Lq * (L + 1) ^ 2 * K := by ring
      exact h1.trans ((h2.trans_eq h3).trans (h_full_B 70596 (by decide)))
    set S : ℚ := ∑ n ∈ Finset.range (10 * L' ^ 2 + 1), erfRatSeriesTerm q n
    have hS_len : ratBitLen S ≤ 58830 * Lq * (L + 1) ^ 2 * K := by
      have h1 := ratBitLen_erfRatSeriesPartialSum_le q (m := 10 * L' ^ 2 + 1) (N := 10 * L' ^ 2)
        le_rfl
      have h2 : 5 * Lq * (10 * L' ^ 2 + 1) * (Nat.log2 (10 * L' ^ 2 + 2) + 2) ≤
          5 * Lq * (1961 * (L + 1) ^ 2) * (6 * K) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left (5 * Lq) hN1) hlog_ser
      exact h1.trans (h2.trans_eq (by ring))
    have hrPi_B : ratBitLen (approxInvSqrtPiAux (2 * L' + 6)) ≤ B :=
      hrPi_len.trans (h_lin_B 74 (by decide))
    have htwoRPi_B : ratBitLen (2 * approxInvSqrtPiAux (2 * L' + 6)) ≤ B :=
      htwoRPi_len.trans (h_lin_B 77 (by decide))
    have hS_B : ratBitLen S ≤ B := hS_len.trans (h_full_B 58830 (by decide))
    have hraw_B : ratBitLen (2 * approxInvSqrtPiAux (2 * L' + 6) * S) ≤ B := by
      have hmul := ratBitLen_mul_le (2 * approxInvSqrtPiAux (2 * L' + 6)) S
      have h77 : 77 * (L + 1) ≤ 77 * Lq * (L + 1) ^ 2 * K := by
        calc 77 * (L + 1) ≤ 77 * (Lq * (L + 1) ^ 2 * K) := Nat.mul_le_mul_left 77 h_lin_le
          _ = 77 * Lq * (L + 1) ^ 2 * K := by ring
      have hsum : ratBitLen (2 * approxInvSqrtPiAux (2 * L' + 6) * S) ≤
          58907 * Lq * (L + 1) ^ 2 * K := by
        calc ratBitLen (2 * approxInvSqrtPiAux (2 * L' + 6) * S)
            ≤ ratBitLen (2 * approxInvSqrtPiAux (2 * L' + 6)) + ratBitLen S := hmul
          _ ≤ 77 * (L + 1) + 58830 * Lq * (L + 1) ^ 2 * K := Nat.add_le_add htwoRPi_len hS_len
          _ ≤ 77 * Lq * (L + 1) ^ 2 * K + 58830 * Lq * (L + 1) ^ 2 * K :=
            Nat.add_le_add_right h77 _
          _ = 58907 * Lq * (L + 1) ^ 2 * K := by ring
      exact hsum.trans (h_full_B 58907 (by decide))
    have hout_B : ratBitLen (max 0 (2 * approxInvSqrtPiAux (2 * L' + 6) * S)) ≤ B :=
      (ratBitLen_max_le _ _).trans (max_le h0_B hraw_B)
    constructor
    · rw [RatRAMProg.maxOperandBitLen_op2, evalRatBinaryOp_lt]
      simp only [hgt, ↓reduceIte, zero_ne_one, max_le_iff, and_assoc]
      refine ⟨hL'_B, hq_B, by simpa [hgt] using hcmp_B, ?_⟩
      refine RatRAMProg.maxOperandBitLen_bind_le _ _ hinv_B ?_
      rw [← approxInvSqrtPiAux_def]
      refine RatRAMProg.maxOperandBitLen_bind_le _ _ hser_B ?_
      rw [erfRatSeriesProg_run]
      simp only [RatRAMProg.maxOperandBitLen_op2, RatRAMProg.maxOperandBitLen_pure,
        evalRatBinaryOp_mul, evalRatBinaryOp_max, max_le_iff, and_assoc]
      exact ⟨h2_B, hrPi_B, htwoRPi_B, htwoRPi_B, hS_B, hraw_B, h0_B, hraw_B, hout_B, Nat.zero_le _⟩
    · rw [RatRAMProg.run_op2, evalRatBinaryOp_lt]
      simp only [hgt, ↓reduceIte, zero_ne_one, RatRAMProg.run_bind, ← approxInvSqrtPiAux_def,
        erfRatSeriesProg_run, RatRAMProg.run_op2, RatRAMProg.run_pure, evalRatBinaryOp_mul,
        evalRatBinaryOp_max]
      exact hout_B

/-- **Intermediate-operand and output bit-length bounds for `approxErfRatProg` (`prop:err`)**. -/
theorem ratBitLen_approxErfRat_le (ε : ℝ) (q : ℚ) :
    (approxErfRatProg ε q).maxOperandBitLen ≤
        80000 * ratBitLen q * (Nat.ceil (Real.log (1 / ε)) + 1) ^ 2 *
          (Nat.log2 (Nat.ceil (Real.log (1 / ε)) + 2) + 2) ∧
      ratBitLen (approxErfRat ε q) ≤
        80000 * ratBitLen q * (Nat.ceil (Real.log (1 / ε)) + 1) ^ 2 *
          (Nat.log2 (Nat.ceil (Real.log (1 / ε)) + 2) + 2) := by
  rw [approxErfRat_def, approxErfRatProg]
  exact approxErfRatAuxProg_bitLen_le (Nat.ceil (Real.log (1 / ε)))
    (Nat.ceil (Real.log (1 / min ε (1 / 10000)))) q (ceil_log_min_le ε)

/-- **Complete rational bit-complexity specification of `approxErfRat` (`prop:err`)**. -/
theorem prop_err_rat {ε : ℝ} {q : ℚ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) (hq : 0 < q) :
    0 ≤ approxErfRat ε q ∧
      |((approxErfRat ε q : ℚ) : ℝ) - TauCeti.Real.erf (q : ℝ)| ≤ ε ∧
      (approxErfRatProg ε q).arithCost ≤ 52000 * (Nat.ceil (Real.log (1 / ε))) ^ 2 ∧
      (approxErfRatProg ε q).maxOperandBitLen ≤
        320000 * ratBitLen q * (Nat.ceil (Real.log (1 / ε))) ^ 2 *
          (Nat.log2 (Nat.ceil (Real.log (1 / ε)) + 2) + 2) ∧
      ratBitLen (approxErfRat ε q) ≤
        320000 * ratBitLen q * (Nat.ceil (Real.log (1 / ε))) ^ 2 *
          (Nat.log2 (Nat.ceil (Real.log (1 / ε)) + 2) + 2) := by
  have hL1 : 1 ≤ Nat.ceil (Real.log (1 / ε)) := one_le_ceil_log_inv hε0 hε1
  have hsq : (Nat.ceil (Real.log (1 / ε)) + 1) ^ 2 ≤ 4 * (Nat.ceil (Real.log (1 / ε))) ^ 2 := by
    nlinarith
  have hcost := approxErfRatProg_arithCost_le ε q
  obtain ⟨hmax, hout⟩ := ratBitLen_approxErfRat_le ε q
  have hK : 80000 * ratBitLen q * (Nat.ceil (Real.log (1 / ε)) + 1) ^ 2 *
      (Nat.log2 (Nat.ceil (Real.log (1 / ε)) + 2) + 2) ≤
      320000 * ratBitLen q * (Nat.ceil (Real.log (1 / ε))) ^ 2 *
        (Nat.log2 (Nat.ceil (Real.log (1 / ε)) + 2) + 2) := by
    have hmul := Nat.mul_le_mul_right (Nat.log2 (Nat.ceil (Real.log (1 / ε)) + 2) + 2)
      (Nat.mul_le_mul_left (80000 * ratBitLen q) hsq)
    exact hmul.trans_eq (by ring)
  exact ⟨approxErfRat_nonneg ε q, abs_approxErfRat_sub_erf_le hε0 hq,
    hcost.trans (by nlinarith), hmax.trans hK, hout.trans hK⟩

end ErrorFunctionApprox

/-! ### 2. Gaussian Interval Probability Approximation (`prop:gau`) -/

section GaussianIntervalApprox

/-- Extension of `TauCeti.Real.erf` to the extended real line `EReal = [-∞, +∞]`, sending
`⊥ ↦ -1`, `⊤ ↦ 1`, and `(x : ℝ) ↦ TauCeti.Real.erf x`. -/
def erfEReal : EReal → ℝ | ⊥ => -1 | ⊤ => 1 | (x : ℝ) => TauCeti.Real.erf x

@[simp] lemma erfEReal_bot : erfEReal ⊥ = -1 := by rfl
@[simp] lemma erfEReal_top : erfEReal ⊤ = 1 := by rfl
@[simp] lemma erfEReal_coe (x : ℝ) : erfEReal (x : EReal) = TauCeti.Real.erf x := by rfl

lemma neg_one_le_erfEReal (x : EReal) : -1 ≤ erfEReal x := by
  induction x using EReal.rec with
  | bot => simp | coe r => simp [(TauCeti.Real.neg_one_lt_erf r).le] | top => norm_num

lemma erfEReal_le_one (x : EReal) : erfEReal x ≤ 1 := by
  induction x using EReal.rec with
  | bot => norm_num | coe r => simp [TauCeti.Real.erf_le_one r] | top => simp

lemma monotone_erfEReal : Monotone erfEReal := by
  intro x y hxy
  induction x using EReal.rec with
  | bot => exact neg_one_le_erfEReal y
  | coe rx =>
      induction y using EReal.rec with
      | bot => exact absurd hxy (by simp)
      | coe ry =>
          simp only [erfEReal_coe]
          exact TauCeti.Real.strictMono_erf.monotone (EReal.coe_le_coe_iff.mp hxy)
      | top => simp [TauCeti.Real.erf_le_one rx]
  | top => rw [top_le_iff.mp hxy]

/-- Extended-real univariate Gaussian interval probability
`(erfEReal ((b - μ) / √(2 * v)) - erfEReal ((a - μ) / √(2 * v))) / 2` over `[a, b] ⊆ [-∞, +∞]`. -/
def gaussianIntervalProb (μ : ℝ) (v : ℝ≥0) (a b : EReal) : ℝ :=
  (erfEReal ((b - (μ : EReal)) / (√(2 * (v : ℝ)) : EReal)) -
    erfEReal ((a - (μ : EReal)) / (√(2 * (v : ℝ)) : EReal))) / 2

lemma gaussianIntervalProb_def (μ : ℝ) (v : ℝ≥0) (a b : EReal) :
    gaussianIntervalProb μ v a b =
      (erfEReal ((b - (μ : EReal)) / (√(2 * (v : ℝ)) : EReal)) -
        erfEReal ((a - (μ : EReal)) / (√(2 * (v : ℝ)) : EReal))) / 2 := by rfl

private lemma erfEReal_bot_sub_div_sqrt (μ : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    erfEReal (((⊥ : EReal) - (μ : EReal)) / (√(2 * (v : ℝ)) : EReal)) = -1 := by
  have hv_pos : (0 : ℝ) < (v : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
  have hs_pos : (0 : EReal) < (√(2 * (v : ℝ)) : EReal) := by
    exact_mod_cast Real.sqrt_pos.mpr (by positivity)
  rw [EReal.bot_sub, EReal.bot_div_of_pos_ne_top hs_pos (EReal.coe_ne_top _), erfEReal_bot]

private lemma erfEReal_top_sub_div_sqrt (μ : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    erfEReal (((⊤ : EReal) - (μ : EReal)) / (√(2 * (v : ℝ)) : EReal)) = 1 := by
  have hv_pos : (0 : ℝ) < (v : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
  have hs_pos : (0 : EReal) < (√(2 * (v : ℝ)) : EReal) := by
    exact_mod_cast Real.sqrt_pos.mpr (by positivity)
  rw [EReal.top_sub_coe, EReal.top_div_of_pos_ne_top hs_pos (EReal.coe_ne_top _), erfEReal_top]

private lemma erfEReal_coe_sub_div_sqrt (μ : ℝ) (v : ℝ≥0) (r : ℝ) :
    erfEReal (((r : EReal) - (μ : EReal)) / (√(2 * (v : ℝ)) : EReal)) =
      TauCeti.Real.erf ((r - μ) / √(2 * (v : ℝ))) := by
  rw [← EReal.coe_sub, ← EReal.coe_div, erfEReal_coe]

/-- On finite endpoints `a ≤ b` (`a, b : ℝ`) with `v ≠ 0`, `gaussianIntervalProb` agrees with
`(gaussianReal μ v).real (Set.Icc a b)`. -/
theorem gaussianIntervalProb_coe_eq_gaussianReal_Icc (μ : ℝ) {v : ℝ≥0} (hv : v ≠ 0)
    {a b : ℝ} (hab : a ≤ b) :
    gaussianIntervalProb μ v (a : EReal) (b : EReal) = (gaussianReal μ v).real (Set.Icc a b) := by
  rw [gaussianIntervalProb_def, erfEReal_coe_sub_div_sqrt, erfEReal_coe_sub_div_sqrt,
    gaussianReal_Icc_eq_erf μ hv hab]

/-- On all extended-real endpoints `a ≤ b` (`a, b : EReal`) with `v ≠ 0`, `gaussianIntervalProb`
equals `(gaussianReal μ v).real (Real.toEReal ⁻¹' Set.Icc a b)`. -/
theorem gaussianIntervalProb_eq_gaussianReal_preimage_Icc (μ : ℝ) {v : ℝ≥0} (hv : v ≠ 0)
    {a b : EReal} (hab : a ≤ b) :
    gaussianIntervalProb μ v a b =
      (gaussianReal μ v).real (Real.toEReal ⁻¹' Set.Icc a b) := by
  rw [gaussianIntervalProb_def]
  induction a using EReal.rec with
  | bot =>
      rw [erfEReal_bot_sub_div_sqrt μ hv]
      induction b using EReal.rec with
      | bot =>
          rw [erfEReal_bot_sub_div_sqrt μ hv, show Real.toEReal ⁻¹' Set.Icc (⊥ : EReal) ⊥ = ∅
            by ext x; simp, measureReal_empty]; ring
      | coe r =>
          rw [erfEReal_coe_sub_div_sqrt,
            show Real.toEReal ⁻¹' Set.Icc (⊥ : EReal) (r : EReal) = Set.Iic r by ext x; simp,
            Measure.real, gaussianReal_apply_eq_integral μ hv (Set.Iic r),
            ENNReal.toReal_ofReal (integral_nonneg fun t ↦ gaussianPDFReal_nonneg μ v t),
            TauCeti.Probability.integral_Iic_gaussianPDFReal μ hv r]; ring
      | top =>
          rw [erfEReal_top_sub_div_sqrt μ hv, show Real.toEReal ⁻¹' Set.Icc (⊥ : EReal) ⊤ =
            Set.univ by ext x; simp, probReal_univ]; ring
  | coe l =>
      rw [erfEReal_coe_sub_div_sqrt]
      induction b using EReal.rec with
      | bot => exact absurd hab (by simp)
      | coe r =>
          rw [erfEReal_coe_sub_div_sqrt,
            show Real.toEReal ⁻¹' Set.Icc (l : EReal) (r : EReal) = Set.Icc l r by ext x; simp,
            gaussianReal_Icc_eq_erf μ hv (EReal.coe_le_coe_iff.mp hab)]
      | top =>
          rw [erfEReal_top_sub_div_sqrt μ hv]
          have hpre : Real.toEReal ⁻¹' Set.Icc (l : EReal) ⊤ = Set.Ici l := by ext x; simp
          have hsing : (gaussianReal μ v).real (Set.Icc l l) = 0 := by
            rw [gaussianReal_Icc_eq_erf μ hv le_rfl, sub_self, zero_div]
          have hunion : Set.Ici l = Set.Icc l l ∪ Set.Ioi l := by
            ext x; simp only [mem_Ici, mem_union, mem_Icc, mem_Ioi]
            exact ⟨fun h ↦ h.eq_or_lt.imp (fun h' ↦ ⟨h'.le, h'.ge⟩) id,
              fun h ↦ h.elim And.left le_of_lt⟩
          have hdisj : Disjoint (Set.Icc l l) (Set.Ioi l) :=
            Set.disjoint_left.mpr fun x hx1 hx2 ↦ lt_irrefl x (hx1.2.trans_lt hx2)
          rw [hpre, hunion, measureReal_union hdisj measurableSet_Ioi, hsing, zero_add,
            TauCeti.Probability.measureReal_Ioi_gaussianReal μ hv l, TauCeti.Real.erfc_def]
  | top =>
      induction b using EReal.rec with
      | bot | coe _ => exact absurd hab (by simp)
      | top =>
          rw [erfEReal_top_sub_div_sqrt μ hv, show Real.toEReal ⁻¹' Set.Icc (⊤ : EReal) ⊤ = ∅
            by ext x; simp, measureReal_empty]; ring

lemma gaussianIntervalProb_nonneg (μ : ℝ) {v : ℝ≥0} (hv : v ≠ 0) {a b : EReal} (hab : a ≤ b) :
    0 ≤ gaussianIntervalProb μ v a b := by
  rw [gaussianIntervalProb_eq_gaussianReal_preimage_Icc μ hv hab]; exact measureReal_nonneg

private def approxScaledErfCoe (μ σ2 r ε : ℝ) : RealRAMProg ℝ :=
  .op2 .mul 2 σ2 fun twoSigma2 ↦ .op1 .sqrt twoSigma2 fun denom ↦
    .op2 .sub r μ fun num ↦ .op2 .div num denom fun z ↦ .op2 .lt 0 z fun isPos ↦
      if isPos = 1 then approxErfProg ε z else .op2 .lt z 0 fun isNeg ↦
        if isNeg = 1 then .op1 .neg z fun negZ ↦
          (approxErfProg ε negZ).bind fun yPos ↦ .op1 .neg yPos fun yNeg ↦ .pure yNeg
        else .pure 0

/-- Auxiliary Real-RAM routine approximating `erfEReal ((e - μ) / √(2 * σ2))` within `ε`. -/
private def approxScaledErfProg (μ σ2 : ℝ) : EReal → ℝ → RealRAMProg ℝ
  | ⊥, _ => .pure (-1)
  | ⊤, _ => .pure 1
  | (r : ℝ), ε => approxScaledErfCoe μ σ2 r ε

private lemma approxScaledErfProg_bot (μ σ2 ε : ℝ) :
    approxScaledErfProg μ σ2 ⊥ ε = .pure (-1) := rfl
private lemma approxScaledErfProg_top (μ σ2 ε : ℝ) :
    approxScaledErfProg μ σ2 ⊤ ε = .pure 1 := rfl
private lemma approxScaledErfProg_coe (μ σ2 r ε : ℝ) :
    approxScaledErfProg μ σ2 (r : EReal) ε = approxScaledErfCoe μ σ2 r ε := rfl

private lemma approxScaledErfProg_isDeterministic (μ σ2 : ℝ) (e : EReal) (ε : ℝ) :
    (approxScaledErfProg μ σ2 e ε).IsDeterministic := by
  induction e using EReal.rec with
  | bot => rw [approxScaledErfProg_bot]; exact RealRAMProg.isDeterministic_pure (-1)
  | top => rw [approxScaledErfProg_top]; exact RealRAMProg.isDeterministic_pure 1
  | coe r =>
      rw [approxScaledErfProg_coe]
      dsimp only [approxScaledErfCoe, isDeterministic_op1, isDeterministic_op2]; split_ifs
      · exact approxErfProg_isDeterministic _ _
      · dsimp only [isDeterministic_op2]; split_ifs
        · dsimp only [isDeterministic_op1]
          exact RealRAMProg.isDeterministic_bind (approxErfProg_isDeterministic _ _) fun _ ↦
            by simp only [isDeterministic_op1, RealRAMProg.isDeterministic_pure]
        · exact RealRAMProg.isDeterministic_pure 0

private lemma approxScaledErfProg_diagSizes (μ σ2 : ℝ) (e : EReal) (ε : ℝ) :
    (approxScaledErfProg μ σ2 e ε).diagSizes = [] := by
  induction e using EReal.rec with
  | bot | top => rfl
  | coe r =>
      rw [approxScaledErfProg_coe]; dsimp only [approxScaledErfCoe]
      simp only [diagSizes_op1, diagSizes_op2]; split_ifs
      · exact approxErfProg_diagSizes _ _
      · simp only [diagSizes_op2]; split_ifs
        · exact diagSizes_bind_nil (approxErfProg_isDeterministic _ _)
            (approxErfProg_diagSizes _ _) fun _ ↦ rfl
        · rfl

private lemma approxScaledErfProg_arithCost_le (μ σ2 : ℝ) (e : EReal) (ε : ℝ) :
    (approxScaledErfProg μ σ2 e ε).arithCost ≤
      8000 * (Nat.ceil (Real.log (1 / ε)) + 1) ^ 2 + 8 := by
  induction e using EReal.rec with
  | bot => rw [approxScaledErfProg_bot]; simp
  | top => rw [approxScaledErfProg_top]; simp
  | coe r =>
      rw [approxScaledErfProg_coe]
      dsimp only [approxScaledErfCoe, arithCost_op1, arithCost_op2]; split_ifs
      · have h := approxErfProg_arithCost_le ε (evalBinaryOp .div (evalBinaryOp .sub r μ)
          (evalUnaryOp .sqrt (evalBinaryOp .mul 2 σ2)))
        omega
      · dsimp only [arithCost_op2]; split_ifs
        · dsimp only [arithCost_op1]
          have hbind := RealRAMProg.arithCost_bind_const (approxErfProg ε (evalUnaryOp .neg
              (evalBinaryOp .div (evalBinaryOp .sub r μ)
                (evalUnaryOp .sqrt (evalBinaryOp .mul 2 σ2)))))
            (fun yPos ↦ .op1 .neg yPos fun yNeg ↦ .pure yNeg) 1 (fun _ ↦ by simp [arithCost_op1])
          have herf := approxErfProg_arithCost_le ε (evalUnaryOp .neg (evalBinaryOp .div
            (evalBinaryOp .sub r μ) (evalUnaryOp .sqrt (evalBinaryOp .mul 2 σ2))))
          omega
        · dsimp only [RealRAMProg.arithCost_pure]; omega

private lemma abs_approxScaledErfProg_sub_le (μ : ℝ) {v : ℝ≥0} (hv : v ≠ 0) (e : EReal)
    {ε : ℝ} (hε0 : 0 < ε) :
    |(approxScaledErfProg μ (v : ℝ) e ε).runDet -
      erfEReal ((e - (μ : EReal)) / (√(2 * (v : ℝ)) : EReal))| ≤ ε := by
  induction e using EReal.rec with
  | bot =>
      rw [approxScaledErfProg_bot, erfEReal_bot_sub_div_sqrt μ hv, RealRAMProg.runDet_pure,
        sub_self, abs_zero]; exact hε0.le
  | top =>
      rw [approxScaledErfProg_top, erfEReal_top_sub_div_sqrt μ hv, RealRAMProg.runDet_pure,
        sub_self, abs_zero]; exact hε0.le
  | coe r =>
      rw [approxScaledErfProg_coe, erfEReal_coe_sub_div_sqrt]
      dsimp only [approxScaledErfCoe, runDet_op1, runDet_op2, evalBinaryOp_mul, evalUnaryOp_sqrt,
        evalBinaryOp_sub, evalBinaryOp_div, evalBinaryOp_lt]
      set z : ℝ := (r - μ) / √(2 * (v : ℝ))
      by_cases hz_pos : 0 < z
      · simp only [hz_pos, ↓reduceIte]; exact abs_approxErfProg_sub_erf_le hε0 hz_pos
      · simp only [hz_pos, ↓reduceIte, zero_ne_one, runDet_op2, evalBinaryOp_lt]
        by_cases hz_neg : z < 0
        · simp only [hz_neg, ↓reduceIte, runDet_op1, evalUnaryOp_neg]
          rw [RealRAMProg.runDet_bind (approxErfProg_isDeterministic _ _)]
          simp only [runDet_op1, evalUnaryOp_neg, RealRAMProg.runDet_pure]
          have herr := abs_approxErfProg_sub_erf_le hε0 (neg_pos.mpr hz_neg)
          rwa [show -((approxErfProg ε (-z)).runDet) - TauCeti.Real.erf z =
            -((approxErfProg ε (-z)).runDet - TauCeti.Real.erf (-z)) by
            rw [TauCeti.Real.erf_neg]; ring, abs_neg]
        · simp only [hz_neg, ↓reduceIte, zero_ne_one, RealRAMProg.runDet_pure]
          rw [le_antisymm (not_lt.mp hz_pos) (not_lt.mp hz_neg), TauCeti.Real.erf_zero,
            sub_self, abs_zero]; exact hε0.le

/-- Explicit deterministic `RealRAMProg ℝ` algorithm computing the univariate Gaussian interval
probability over `[a, b] ⊆ [-∞, +∞]` within additive error `ε` in `O(log^2(1 / ε))` operations
(`prop:gau`). -/
def approxGaussianIntervalProg (μ σ2 : ℝ) (a b : EReal) (ε : ℝ) : RealRAMProg ℝ :=
  (approxScaledErfProg μ σ2 a ε).bind fun ya ↦
    (approxScaledErfProg μ σ2 b ε).bind fun yb ↦
      .op2 .sub yb ya fun diff ↦ .op2 .div diff 2 fun raw ↦ .op2 .max 0 raw fun y ↦ .pure y

/-- `approxGaussianIntervalProg` is deterministic (`IsDeterministic`). -/
theorem approxGaussianIntervalProg_isDeterministic (μ σ2 : ℝ) (a b : EReal) (ε : ℝ) :
    (approxGaussianIntervalProg μ σ2 a b ε).IsDeterministic :=
  RealRAMProg.isDeterministic_bind (approxScaledErfProg_isDeterministic μ σ2 a ε) fun _ ↦
    RealRAMProg.isDeterministic_bind (approxScaledErfProg_isDeterministic μ σ2 b ε) fun _ ↦
      by simp only [isDeterministic_op2, RealRAMProg.isDeterministic_pure]

/-- `approxGaussianIntervalProg μ σ2 a b ε` performs zero symmetric matrix diagonalizations. -/
theorem approxGaussianIntervalProg_diagSizes (μ σ2 : ℝ) (a b : EReal) (ε : ℝ) :
    (approxGaussianIntervalProg μ σ2 a b ε).diagSizes = [] :=
  diagSizes_bind_nil (approxScaledErfProg_isDeterministic _ _ _ _)
    (approxScaledErfProg_diagSizes _ _ _ _) fun _ ↦
      diagSizes_bind_nil (approxScaledErfProg_isDeterministic _ _ _ _)
        (approxScaledErfProg_diagSizes _ _ _ _) fun _ ↦ rfl

/-- `(approxGaussianIntervalProg μ σ2 a b ε).runDet` is always nonnegative (`0 ≤ y`). -/
theorem approxGaussianIntervalProg_nonneg (μ σ2 : ℝ) (a b : EReal) (ε : ℝ) :
    0 ≤ (approxGaussianIntervalProg μ σ2 a b ε).runDet := by
  dsimp only [approxGaussianIntervalProg]
  rw [RealRAMProg.runDet_bind (approxScaledErfProg_isDeterministic μ σ2 a ε),
    RealRAMProg.runDet_bind (approxScaledErfProg_isDeterministic μ σ2 b ε)]
  simp only [runDet_op2, evalBinaryOp_sub, evalBinaryOp_div, evalBinaryOp_max,
    RealRAMProg.runDet_pure]
  exact le_max_left 0 _

/-- **Accuracy of `approxGaussianIntervalProg` (`prop:gau`)**. -/
theorem abs_approxGaussianIntervalProg_sub_le (μ : ℝ) {σ2 : ℝ} (hσ2 : 0 < σ2)
    {a b : EReal} (hab : a ≤ b) {ε : ℝ} (hε0 : 0 < ε) :
    |(approxGaussianIntervalProg μ σ2 a b ε).runDet -
      gaussianIntervalProb μ ⟨σ2, hσ2.le⟩ a b| ≤ ε := by
  let v : ℝ≥0 := ⟨σ2, hσ2.le⟩
  have hv_ne : v ≠ 0 := NNReal.coe_ne_zero.mp hσ2.ne'
  change |(approxGaussianIntervalProg μ (v : ℝ) a b ε).runDet - gaussianIntervalProb μ v a b| ≤ ε
  dsimp only [approxGaussianIntervalProg]
  rw [RealRAMProg.runDet_bind (approxScaledErfProg_isDeterministic μ (v : ℝ) a ε),
    RealRAMProg.runDet_bind (approxScaledErfProg_isDeterministic μ (v : ℝ) b ε),
    runDet_op2, runDet_op2, runDet_op2, RealRAMProg.runDet_pure, evalBinaryOp_sub,
    evalBinaryOp_div, evalBinaryOp_max]
  refine (abs_max_zero_sub_le_of_nonneg (gaussianIntervalProb_nonneg μ hv_ne hab)).trans ?_
  rw [gaussianIntervalProb_def]
  have ha_err := abs_approxScaledErfProg_sub_le μ hv_ne a hε0
  have hb_err := abs_approxScaledErfProg_sub_le μ hv_ne b hε0
  set Ea : ℝ := erfEReal ((a - (μ : EReal)) / (√(2 * (v : ℝ)) : EReal))
  set Eb : ℝ := erfEReal ((b - (μ : EReal)) / (√(2 * (v : ℝ)) : EReal))
  rw [show ((approxScaledErfProg μ (v : ℝ) b ε).runDet -
      (approxScaledErfProg μ (v : ℝ) a ε).runDet) / 2 - (Eb - Ea) / 2 =
      (((approxScaledErfProg μ (v : ℝ) b ε).runDet - Eb) -
        ((approxScaledErfProg μ (v : ℝ) a ε).runDet - Ea)) / 2 by ring,
    abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have htri := abs_sub ((approxScaledErfProg μ (v : ℝ) b ε).runDet - Eb)
    ((approxScaledErfProg μ (v : ℝ) a ε).runDet - Ea)
  linarith

/-- **Operation-count bound for `approxGaussianIntervalProg` (`prop:gau`)**. -/
theorem approxGaussianIntervalProg_arithCost_le (μ σ2 : ℝ) (a b : EReal) (ε : ℝ) :
    (approxGaussianIntervalProg μ σ2 a b ε).arithCost ≤
      16020 * (Nat.ceil (Real.log (1 / ε)) + 1) ^ 2 := by
  have hL1_pos : 1 ≤ (Nat.ceil (Real.log (1 / ε)) + 1) ^ 2 := Nat.one_le_pow 2 _ (Nat.succ_pos _)
  dsimp only [approxGaussianIntervalProg]
  have hb_cost : ∀ ya : ℝ, ((approxScaledErfProg μ σ2 b ε).bind fun yb ↦ .op2 .sub yb ya
      fun diff ↦ .op2 .div diff 2 fun raw ↦ .op2 .max 0 raw fun y ↦ .pure y).arithCost ≤
      8000 * (Nat.ceil (Real.log (1 / ε)) + 1) ^ 2 + 11 := fun ya ↦ by
    have h1 := RealRAMProg.arithCost_bind_const (approxScaledErfProg μ σ2 b ε)
      (fun yb ↦ .op2 .sub yb ya fun diff ↦ .op2 .div diff 2 fun raw ↦
        .op2 .max 0 raw fun y ↦ .pure y) 3 (fun _ ↦ by simp [arithCost_op2])
    have h2 := approxScaledErfProg_arithCost_le μ σ2 b ε; omega
  have ha_cost := RealRAMProg.arithCost_bind_const (approxScaledErfProg μ σ2 a ε) _
    (8000 * (Nat.ceil (Real.log (1 / ε)) + 1) ^ 2 + 11) hb_cost
  have ha_base := approxScaledErfProg_arithCost_le μ σ2 a ε; omega

/-- **Complete Real-RAM specification of `approxGaussianIntervalProg` (`prop:gau`)**. -/
theorem prop_gau_realRAM (μ : ℝ) {σ2 : ℝ} (hσ2 : 0 < σ2) {a b : EReal} (hab : a ≤ b)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) :
    (approxGaussianIntervalProg μ σ2 a b ε).IsDeterministic ∧
      0 ≤ (approxGaussianIntervalProg μ σ2 a b ε).runDet ∧
      |(approxGaussianIntervalProg μ σ2 a b ε).runDet -
        gaussianIntervalProb μ ⟨σ2, hσ2.le⟩ a b| ≤ ε ∧
      (approxGaussianIntervalProg μ σ2 a b ε).arithCost ≤
        64080 * (Nat.ceil (Real.log (1 / ε))) ^ 2 := by
  refine ⟨approxGaussianIntervalProg_isDeterministic μ σ2 a b ε,
    approxGaussianIntervalProg_nonneg μ σ2 a b ε,
    abs_approxGaussianIntervalProg_sub_le μ hσ2 hab hε0, ?_⟩
  have hcost := approxGaussianIntervalProg_arithCost_le μ σ2 a b ε
  have hL1 : 1 ≤ Nat.ceil (Real.log (1 / ε)) := one_le_ceil_log_inv hε0 hε1; nlinarith

end GaussianIntervalApprox

/-! ### 3. Endpoint Sensitivity of Gaussian Interval Probabilities (Section A.1) -/

section EndpointSensitivity

/-- Uniform supremum bound `|gaussianPDFReal μ v x| ≤ 1 / √(2 * π * v)` for `v > 0`. -/
theorem gaussianPDFReal_le_inv_sqrt (μ : ℝ) {v : ℝ≥0} (hv : 0 < v) (x : ℝ) :
    |gaussianPDFReal μ v x| ≤ 1 / √(2 * Real.pi * (v : ℝ)) := by
  rw [abs_of_nonneg (gaussianPDFReal_nonneg μ v x), gaussianPDFReal_def, one_div]
  have hv_pos : (0 : ℝ) < (v : ℝ) := NNReal.coe_pos.mpr hv
  have hexp_le1 : Real.exp (-(x - μ) ^ 2 / (2 * (v : ℝ))) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)
  exact (mul_le_mul_of_nonneg_left hexp_le1 (by positivity)).trans_eq (mul_one _)

private lemma two_div_sqrt_two_pi_mul_eq {v : ℝ≥0} (hv : 0 < v) :
    2 * (1 / √(2 * Real.pi * (v : ℝ))) = √(2 / (Real.pi * (v : ℝ))) := by
  have hv_pos : (0 : ℝ) < (v : ℝ) := NNReal.coe_pos.mpr hv
  have hpi_v_pos : 0 < Real.pi * (v : ℝ) := mul_pos Real.pi_pos hv_pos
  rw [← Real.sqrt_sq (by positivity : 0 ≤ 2 * (1 / √(2 * Real.pi * (v : ℝ))))]
  congr 1; rw [mul_pow, div_pow, one_pow, Real.sq_sqrt (by positivity)]; field_simp [hpi_v_pos.ne']

/-- Signed interval-integral perturbation bound under `|c - c'| ≤ δ`, `|d - d'| ≤ δ`. -/
theorem abs_intervalIntegral_gaussianPDFReal_sub_le (μ : ℝ) {v : ℝ≥0} (hv : 0 < v)
    {c d c' d' δ : ℝ} (hc : |c - c'| ≤ δ) (hd : |d - d'| ≤ δ) :
    |(∫ x in c'..d', gaussianPDFReal μ v x) - (∫ x in c..d, gaussianPDFReal μ v x)| ≤
      δ * √(2 / (Real.pi * (v : ℝ))) := by
  have hcont : Continuous (gaussianPDFReal μ v) := by rw [gaussianPDFReal_def]; fun_prop
  let G : ℝ → ℝ := fun u ↦ ∫ t in (0 : ℝ)..u, gaussianPDFReal μ v t
  have hG_sub : ∀ a b : ℝ, (∫ t in a..b, gaussianPDFReal μ v t) = G b - G a := fun a b ↦ by
    dsimp only [G]
    linarith [intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable (μ := volume) 0 a) (hcont.intervalIntegrable (μ := volume) a b)]
  set M : ℝ := 1 / √(2 * Real.pi * (v : ℝ))
  have hM_nonneg : 0 ≤ M := by positivity
  have hG_lip : ∀ a b : ℝ, |G b - G a| ≤ M * |b - a| := fun a b ↦ by
    rw [← hG_sub a b, ← Real.norm_eq_abs]
    exact intervalIntegral.norm_integral_le_of_norm_le_const fun x _ ↦
      (Real.norm_eq_abs _).symm ▸ gaussianPDFReal_le_inv_sqrt μ hv x
  rw [hG_sub c' d', hG_sub c d,
    show (G d' - G c') - (G d - G c) = (G d' - G d) - (G c' - G c) by ring]
  have hd_lip : |G d' - G d| ≤ M * δ :=
    (hG_lip d d').trans (by rw [abs_sub_comm]; exact mul_le_mul_of_nonneg_left hd hM_nonneg)
  have hc_lip : |G c' - G c| ≤ M * δ :=
    (hG_lip c c').trans (by rw [abs_sub_comm]; exact mul_le_mul_of_nonneg_left hc hM_nonneg)
  exact (abs_sub _ _).trans ((add_le_add hd_lip hc_lip).trans_eq
    (by rw [show M * δ + M * δ = δ * (2 * M) by ring, two_div_sqrt_two_pi_mul_eq hv]))

/-- **Approximate quadratic endpoint sensitivity (Section A.1)**:
For `c ≤ d`, `|c - c'| ≤ δ`, `|d - d'| ≤ δ`, and `0 < v`, perturbing `[c, d]` to `[c', d']`
changes `(gaussianReal μ v).real (Set.Icc · ·)` by at most `δ * √(2 / (π * v))`. -/
theorem abs_gaussianReal_Icc_sub_le (μ : ℝ) {v : ℝ≥0} (hv : 0 < v)
    {c d c' d' δ : ℝ} (hcd : c ≤ d) (hc : |c - c'| ≤ δ) (hd : |d - d'| ≤ δ) :
    |(gaussianReal μ v).real (Set.Icc c' d') - (gaussianReal μ v).real (Set.Icc c d)| ≤
      δ * √(2 / (Real.pi * (v : ℝ))) := by
  have h_eq : ∀ {a b : ℝ}, a ≤ b → (gaussianReal μ v).real (Set.Icc a b) =
      ∫ x in a..b, gaussianPDFReal μ v x := fun hab ↦ by
    rw [gaussianReal_Icc_eq_erf μ hv.ne' hab, TauCeti.Probability.intervalIntegral_gaussianPDFReal]
  rcases le_or_gt c' d' with hc'd' | hd'c'
  · rw [h_eq hc'd', h_eq hcd]; exact abs_intervalIntegral_gaussianPDFReal_sub_le μ hv hc hd
  · rw [Set.Icc_eq_empty (not_le.mpr hd'c'), measureReal_empty, zero_sub, abs_neg,
      abs_of_nonneg measureReal_nonneg, h_eq hcd]
    set M : ℝ := 1 / √(2 * Real.pi * (v : ℝ))
    have hbound : ‖∫ x in c..d, gaussianPDFReal μ v x‖ ≤ M * |d - c| :=
      intervalIntegral.norm_integral_le_of_norm_le_const fun x _ ↦
        (Real.norm_eq_abs _).symm ▸ gaussianPDFReal_le_inv_sqrt μ hv x
    have hdc_le : |d - c| ≤ 2 * δ := by
      rw [abs_of_nonneg (sub_nonneg.mpr hcd)]; linarith [(abs_le.mp hc).1, (abs_le.mp hd).2]
    exact (le_abs_self _).trans (hbound.trans ((mul_le_mul_of_nonneg_left hdc_le
      (by positivity)).trans_eq (by rw [show M * (2 * δ) = δ * (2 * M) by ring,
        two_div_sqrt_two_pi_mul_eq hv])))

/-- Standard-normal (`N(0, 1)`) specialization of `abs_gaussianReal_Icc_sub_le`. -/
theorem abs_stdGaussianReal_Icc_sub_le {c d c' d' δ : ℝ} (hcd : c ≤ d)
    (hc : |c - c'| ≤ δ) (hd : |d - d'| ≤ δ) :
    |(gaussianReal 0 1).real (Set.Icc c' d') - (gaussianReal 0 1).real (Set.Icc c d)| ≤
      δ * √(2 / Real.pi) := by simpa using abs_gaussianReal_Icc_sub_le 0 zero_lt_one hcd hc hd

end EndpointSensitivity

end Papers.arxiv_2503_11099
