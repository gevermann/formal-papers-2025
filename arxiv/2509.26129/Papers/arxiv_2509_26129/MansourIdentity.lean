module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ljuben Mutafchiev, "A note on the
   distribution of the sum of lengths of the initial longest increasing sequences in cycles of
   random permutations", arXiv:2509.26129, https://arxiv.org/abs/2509.26129. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_26129.CycleWeightEGF
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import PaperLib.Combinatorics.Analytic.CompositionalEgf
import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Analytic.OfScalars

/-!
# Mansour's Identity and Algebraic Singularity Analyticity

Analytic exponential generating function identity for the sum of initial longest increasing
sequence lengths across cycles of random permutations (`mansourRHS`), the entire series `seriesH`,
and the algebraic singularity conditions at $x = 1$ for real parameters $y$ near $1$.

## Main declarations

- `seriesH`, `summable_seriesH_term`, `seriesHReal`, `summable_seriesHReal_term`,
  `differentiable_seriesH`, `mul_deriv_seriesH`
- `singInt`, `singInt_eq_seriesH_sub`, `singExp`, `singAnalyticFactor`,
  `exists_bounds_singAnalyticFactor`, `mansourRHS`
- `sum_pmf_eq_expectation_pow_sumCycleIlis`, `mansour_identity_hasSum`,
  `mansour_expectation_egf_hasSum`

## Source correspondence

Section 2 of `IIS_rand_perm.tex` (`arXiv:2509.26129v1`, lines
197–316): Lemma 1, PMF decomposition, conditions (i)–(iii), `\label{h}`.

## Formalization Notes

None.
-/

public section

open scoped Nat PowerSeries ENNReal NNReal MeasureTheory

namespace Papers.arxiv_2509_26129

/-- The entire alternating harmonic-exponential series
$h(y) = \sum_{k=0}^\infty \frac{(-1)^k y^{k+1}}{(k+1)(k+1)!}$. -/
noncomputable def seriesH (y : ℂ) : ℂ :=
  ∑' k : ℕ, (-1 : ℂ) ^ k * y ^ (k + 1) / (((k + 1 : ℕ) : ℂ) * ((k + 1)! : ℂ))
theorem seriesH_def (y : ℂ) :
    seriesH y = ∑' k : ℕ, (-1 : ℂ) ^ k * y ^ (k + 1) / (((k + 1 : ℕ) : ℂ) * ((k + 1)! : ℂ)) := by
  rfl
@[simp] theorem seriesH_zero : seriesH 0 = 0 := by rw [seriesH_def]; simp

private theorem summable_pow_succ_div_factorial (r : ℝ) :
    Summable fun k : ℕ ↦ r ^ (k + 1) / ((k + 1)! : ℝ) :=
  (Real.summable_pow_div_factorial r).comp_injective Nat.succ_injective

private theorem norm_seriesH_term_le (y : ℂ) (k : ℕ) :
    ‖(-1 : ℂ) ^ k * y ^ (k + 1) / (((k + 1 : ℕ) : ℂ) * ((k + 1)! : ℂ))‖ ≤
      ‖y‖ ^ (k + 1) / ((k + 1)! : ℝ) := by
  rw [norm_div, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_pow, norm_mul,
    Complex.norm_natCast, Complex.norm_natCast]
  have hfac : (0 : ℝ) < ((k + 1)! : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos (k + 1))
  exact div_le_div_of_nonneg_left (pow_nonneg (norm_nonneg y) _) hfac
    (le_mul_of_one_le_left hfac.le (by exact_mod_cast Nat.succ_pos k))

/-- Absolute summability of the defining series for `seriesH y` across all `y : ℂ`. -/
theorem summable_seriesH_term (y : ℂ) :
    Summable fun k : ℕ ↦ (-1 : ℂ) ^ k * y ^ (k + 1) / (((k + 1 : ℕ) : ℂ) * ((k + 1)! : ℂ)) :=
  Summable.of_norm_bounded (summable_pow_succ_div_factorial ‖y‖) (norm_seriesH_term_le y)

/-- Convergence of the `1`-indexed partial sums to `seriesH y`. -/
theorem tendsto_sum_Ico_seriesH (y : ℂ) :
    Filter.Tendsto
      (fun N : ℕ ↦ ∑ j ∈ Finset.Ico 1 (N + 1), (-1 : ℂ) ^ (j - 1) * y ^ j / ((j : ℂ) * (j ! : ℂ)))
      Filter.atTop (nhds (seriesH y)) := by
  rw [seriesH_def]
  refine (summable_seriesH_term y).hasSum.tendsto_sum_nat.congr fun N ↦ ?_
  rw [Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [Nat.add_comm 1 k, Nat.add_sub_cancel]

/-- Real-valued counterpart of `seriesH` for real arguments `y : ℝ`. -/
noncomputable def seriesHReal (y : ℝ) : ℝ :=
  ∑' k : ℕ, (-1 : ℝ) ^ k * y ^ (k + 1) / (((k + 1 : ℕ) : ℝ) * ((k + 1)! : ℝ))
theorem seriesHReal_def (y : ℝ) :
    seriesHReal y =
      ∑' k : ℕ, (-1 : ℝ) ^ k * y ^ (k + 1) / (((k + 1 : ℕ) : ℝ) * ((k + 1)! : ℝ)) := by rfl
/-- Absolute summability of the defining series for `seriesHReal y`. -/
theorem summable_seriesHReal_term (y : ℝ) :
    Summable fun k : ℕ ↦ (-1 : ℝ) ^ k * y ^ (k + 1) / (((k + 1 : ℕ) : ℝ) * ((k + 1)! : ℝ)) :=
  Summable.of_norm_bounded (summable_pow_succ_div_factorial |y|) fun k ↦ by
    simpa only [Complex.norm_real, Real.norm_eq_abs, ← Complex.ofReal_neg, ← Complex.ofReal_one,
      ← Complex.ofReal_pow, ← Complex.ofReal_natCast, ← Complex.ofReal_mul,
      ← Complex.ofReal_div] using norm_seriesH_term_le (y : ℂ) k
/-- Compatibility of `seriesH` and `seriesHReal` under real-to-complex coercion. -/
theorem seriesH_ofReal (y : ℝ) : seriesH (y : ℂ) = (seriesHReal y : ℂ) := by
  rw [seriesH_def, seriesHReal_def, Complex.ofReal_tsum]; exact tsum_congr fun _ ↦ by push_cast; rfl

/-- Exponential norm bound `‖seriesH w‖ ≤ exp ‖w‖` for all `w : ℂ`. -/
theorem norm_seriesH_le (w : ℂ) : ‖seriesH w‖ ≤ Real.exp ‖w‖ := by
  rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
  have hsplit := (Real.summable_pow_div_factorial ‖w‖).tsum_eq_zero_add
  simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one] at hsplit
  have h1 : ‖seriesH w‖ ≤ ∑' k : ℕ, ‖w‖ ^ (k + 1) / ((k + 1)! : ℝ) := by
    rw [seriesH_def]
    exact (norm_tsum_le_tsum_norm (summable_seriesH_term w).norm).trans
      ((summable_seriesH_term w).norm.tsum_le_tsum (norm_seriesH_term_le w)
        (summable_pow_succ_div_factorial ‖w‖))
  linarith

/-- Exponential bound `|seriesHReal y| ≤ exp |y|` for all `y : ℝ`. -/
theorem abs_seriesHReal_le (y : ℝ) : |seriesHReal y| ≤ Real.exp |y| := by
  simpa [seriesH_ofReal] using norm_seriesH_le (y : ℂ)

private noncomputable def seriesHCoeff : ℕ → ℂ
  | 0 => 0
  | k + 1 => (-1 : ℂ) ^ k / (((k + 1 : ℕ) : ℂ) * ((k + 1)! : ℂ))

private theorem hasFPowerSeriesOnBall_seriesH :
    HasFPowerSeriesOnBall seriesH (FormalMultilinearSeries.ofScalars ℂ seriesHCoeff) 0 ⊤ where
  r_le := (FormalMultilinearSeries.radius_eq_top_of_summable_norm _ fun r ↦ by
    rw [← summable_nat_add_iff 1]
    refine Summable.of_norm_bounded (summable_pow_succ_div_factorial (r : ℝ)) fun k ↦ ?_
    simpa [FormalMultilinearSeries.ofScalars_norm, seriesHCoeff, div_eq_mul_inv, mul_assoc,
      mul_comm, mul_left_comm] using norm_seriesH_term_le (r : ℝ) k).ge
  r_pos := ENNReal.zero_lt_top
  hasSum := fun {y} _ ↦ by
    rw [zero_add, seriesH_def, ← hasSum_nat_add_iff' 1]
    simp only [Finset.sum_range_one, FormalMultilinearSeries.ofScalars_apply_eq, seriesHCoeff,
      smul_eq_mul, zero_mul, sub_zero]
    exact (summable_seriesH_term y).hasSum.congr_fun fun _ ↦ by ring

/-- Complex differentiability of `seriesH` on the entire complex plane. -/
theorem differentiable_seriesH : Differentiable ℂ seriesH := fun w ↦
  (hasFPowerSeriesOnBall_seriesH.analyticOnNhd w (by simp)).differentiableAt

/-- Term-by-term differentiation identity $w h'(w) = 1 - e^{-w}$ on $\mathbb{C}$. -/
theorem mul_deriv_seriesH (w : ℂ) : w * deriv seriesH w = 1 - Complex.exp (-w) := by
  have hd := hasFPowerSeriesOnBall_seriesH.iteratedDeriv_eq_tsum_descFactorial_mul_pow
    (y := w) (by simp) 1
  rw [iteratedDeriv_one] at hd; rw [hd, ← tsum_mul_left]
  have hs_exp := (hasSum_nat_add_iff' 1).mpr (NormedSpace.expSeries_div_hasSum_exp (-w))
  simp only [Finset.sum_range_one, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one,
    ← Complex.exp_eq_exp_ℂ] at hs_exp
  refine HasSum.tsum_eq ?_; rw [← hasSum_nat_add_iff' 1]
  simp only [Finset.sum_range_one, Nat.descFactorial_eq_zero_iff_lt.mpr Nat.one_pos,
    Nat.cast_zero, zero_mul, mul_zero, sub_zero]
  refine (hs_exp.neg.congr_fun fun m ↦ ?_).trans_eq (by ring)
  have hm_ne : ((m + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
  rw [Nat.descFactorial_one, Nat.add_sub_cancel, seriesHCoeff, pow_succ (-w) m,
    show (-w : ℂ) = (-1 : ℂ) * w by ring, mul_pow]
  field_simp

/-- The exponential integral $\int_0^1 \frac{e^{-y(1-x)u} - e^{-yu}}{u}\,du$ in Mansour's EGF. -/
noncomputable def singInt (x y : ℂ) : ℂ :=
  ∫ u in (0 : ℝ)..1, (Complex.exp (-y * (1 - x) * (u : ℂ)) - Complex.exp (-y * (u : ℂ))) / (u : ℂ)
theorem singInt_def (x y : ℂ) :
    singInt x y = ∫ u in (0 : ℝ)..1,
      (Complex.exp (-y * (1 - x) * (u : ℂ)) - Complex.exp (-y * (u : ℂ))) / (u : ℂ) := by rfl

private theorem eq_one_sub_exp_div_of_ne_zero (w : ℂ) {u : ℝ} (hu : u ≠ 0) :
    deriv seriesH (w * (u : ℂ)) * w = (1 - Complex.exp (-w * (u : ℂ))) / (u : ℂ) := by
  rw [eq_div_iff (Complex.ofReal_ne_zero.mpr hu)]
  linear_combination (norm := ring_nf) mul_deriv_seriesH (w * (u : ℂ))

private theorem continuous_deriv_seriesH_mul (w : ℂ) :
    Continuous fun u : ℝ ↦ deriv seriesH (w * (u : ℂ)) * w :=
  (differentiable_seriesH.deriv.continuous.comp
    (continuous_const.mul Complex.continuous_ofReal)).mul continuous_const

private theorem intervalIntegrable_one_sub_exp_div (w : ℂ) :
    IntervalIntegrable (fun u : ℝ ↦ (1 - Complex.exp (-w * (u : ℂ))) / (u : ℂ))
      MeasureTheory.volume 0 1 :=
  ((continuous_deriv_seriesH_mul w).intervalIntegrable 0 1).congr_uIoo fun _ hu ↦
    eq_one_sub_exp_div_of_ne_zero w ((Set.uIoo_of_le (zero_le_one : (0 : ℝ) ≤ 1) ▸ hu).1.ne')

private theorem integral_one_sub_exp_div_eq_seriesH (w : ℂ) :
    (∫ u in (0 : ℝ)..1, (1 - Complex.exp (-w * (u : ℂ))) / (u : ℂ)) = seriesH w := by
  have hae : ∀ᵐ u : ℝ ∂MeasureTheory.volume, u ≠ 0 := by
    rw [Filter.eventually_iff, MeasureTheory.mem_ae_iff,
      show {u : ℝ | u ≠ 0}ᶜ = {0} by ext; simp, MeasureTheory.measure_singleton]
  have hder : ∀ u ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun t : ℝ ↦ seriesH (w * (t : ℂ))) (deriv seriesH (w * (u : ℂ)) * w) u :=
    fun u _ ↦ by
      have hg : HasDerivAt (fun z : ℂ ↦ seriesH (w * z))
          (deriv seriesH (w * (u : ℂ)) * w) (u : ℂ) :=
        differentiable_seriesH.differentiableAt.hasDerivAt.comp (u : ℂ)
          (by simpa using (hasDerivAt_id (u : ℂ)).const_mul w)
      have hcomp := hg.scomp u (by simpa using (hasDerivAt_id u).ofReal_comp)
      rwa [one_smul] at hcomp
  rw [intervalIntegral.integral_congr_ae
      (by filter_upwards [hae] with u hu _ using (eq_one_sub_exp_div_of_ne_zero w hu).symm),
    intervalIntegral.integral_eq_sub_of_hasDerivAt hder
      ((continuous_deriv_seriesH_mul w).intervalIntegrable 0 1)]; simp

private theorem singInt_integrand_eq_sub (x y : ℂ) :
    (fun u : ℝ ↦ (Complex.exp (-y * (1 - x) * (u : ℂ)) - Complex.exp (-y * (u : ℂ))) / (u : ℂ)) =
      fun u : ℝ ↦ (1 - Complex.exp (-y * (u : ℂ))) / (u : ℂ) -
        (1 - Complex.exp (-(y * (1 - x)) * (u : ℂ))) / (u : ℂ) := by
  ext u; rw [← sub_div]; congr 1; ring_nf

/-- Interval integrability of the defining integrand of `singInt x y` on `[0, 1]`. -/
theorem intervalIntegrable_singInt_integrand (x y : ℂ) :
    IntervalIntegrable
      (fun u : ℝ ↦ (Complex.exp (-y * (1 - x) * (u : ℂ)) - Complex.exp (-y * (u : ℂ))) / (u : ℂ))
      MeasureTheory.volume 0 1 :=
  singInt_integrand_eq_sub x y ▸ (intervalIntegrable_one_sub_exp_div y).sub
    (intervalIntegrable_one_sub_exp_div (y * (1 - x)))

/-- Exact evaluation of `singInt x y` in terms of `seriesH`. -/
theorem singInt_eq_seriesH_sub (x y : ℂ) : singInt x y = seriesH y - seriesH (y * (1 - x)) := by
  rw [singInt_def, singInt_integrand_eq_sub,
    intervalIntegral.integral_sub (intervalIntegrable_one_sub_exp_div y)
      (intervalIntegrable_one_sub_exp_div (y * (1 - x))),
    integral_one_sub_exp_div_eq_seriesH, integral_one_sub_exp_div_eq_seriesH]
@[simp] theorem singInt_zero_left (y : ℂ) : singInt 0 y = 0 := by simp [singInt_eq_seriesH_sub]
@[simp] theorem singInt_one_left (y : ℂ) : singInt 1 y = seriesH y := by
  simp [singInt_eq_seriesH_sub]

/-- Power series expansion of `singInt x y - seriesH y` in powers of `x - 1`. -/
theorem hasSum_singInt_sub_seriesH_around_one (x y : ℂ) :
    HasSum (fun k : ℕ ↦ y ^ (k + 1) / (((k + 1 : ℕ) : ℂ) * ((k + 1)! : ℂ)) * (x - 1) ^ (k + 1))
      (singInt x y - seriesH y) := by
  rw [singInt_eq_seriesH_sub, sub_sub_cancel_left]
  refine (summable_seriesH_term (y * (1 - x))).hasSum.neg.congr_fun fun k ↦ ?_
  have hsign : (-1 : ℂ) ^ k * (-1 : ℂ) ^ (k + 1) = -1 := by
    rw [pow_succ (-1 : ℂ) k, ← mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul]
  rw [mul_pow, show (1 - x : ℂ) = (-1 : ℂ) * (x - 1) by ring, mul_pow]
  linear_combination (norm := ring)
    (y ^ (k + 1) * (x - 1) ^ (k + 1) / (((k + 1 : ℕ) : ℂ) * ((k + 1)! : ℂ))) * hsign

/-- Complex differentiability of `x ↦ singInt x y` on the entire complex plane. -/
theorem differentiable_singInt_left (y : ℂ) : Differentiable ℂ (fun x ↦ singInt x y) := by
  rw [funext fun x ↦ singInt_eq_seriesH_sub x y]
  exact (differentiable_const _).sub (differentiable_seriesH.comp
    ((differentiable_const y).mul ((differentiable_const 1).sub differentiable_id)))

/-- Differential identity $(1 - x) \partial_x \mathrm{singInt}(x, y) = 1 - e^{-y(1-x)}$. -/
theorem one_sub_mul_deriv_singInt_left (x y : ℂ) :
    (1 - x) * deriv (fun z ↦ singInt z y) x = 1 - Complex.exp (-y * (1 - x)) := by
  have hsub : HasDerivAt (fun z : ℂ ↦ seriesH y - seriesH (y * (1 - z)))
      (0 - deriv seriesH (y * (1 - x)) * (-y)) x :=
    (hasDerivAt_const x (seriesH y)).sub (differentiable_seriesH.differentiableAt.hasDerivAt.comp x
      (by simpa using ((hasDerivAt_const x (1 : ℂ)).sub (hasDerivAt_id x)).const_mul y))
  rw [funext fun z ↦ singInt_eq_seriesH_sub z y, hsub.deriv]
  linear_combination (norm := ring_nf) mul_deriv_seriesH (y * (1 - x))

/-- The algebraic singularity exponent $\alpha(y) = (1 - y)e^y - 1$. -/
noncomputable def singExp (y : ℂ) : ℂ := (1 - y) * Complex.exp y - 1
theorem singExp_def (y : ℂ) : singExp y = (1 - y) * Complex.exp y - 1 := by rfl

/-- The entire nonvanishing analytic factor
$g(x, y) = \exp\bigl((1 - y)e^y \mathrm{singInt}(x, y)\bigr)$. -/
noncomputable def singAnalyticFactor (x y : ℂ) : ℂ :=
  Complex.exp ((1 - y) * Complex.exp y * singInt x y)
theorem singAnalyticFactor_def (x y : ℂ) :
    singAnalyticFactor x y = Complex.exp ((1 - y) * Complex.exp y * singInt x y) := by rfl
@[simp] theorem singAnalyticFactor_zero_left (y : ℂ) : singAnalyticFactor 0 y = 1 := by
  rw [singAnalyticFactor_def, singInt_zero_left, mul_zero, Complex.exp_zero]
/-- Evaluation $g(1, y) = \exp\bigl((1 - y)e^y h(y)\bigr)$ at the singularity $x = 1$. -/
theorem singAnalyticFactor_one_left (y : ℂ) :
    singAnalyticFactor 1 y = Complex.exp ((1 - y) * Complex.exp y * seriesH y) := by
  rw [singAnalyticFactor_def, singInt_one_left]

/-- Upper bound $\alpha(y) < e^{\delta - 1} - 1 < 0$ for $y \in (1 - \delta, 1 + \delta)$
and $0 < \delta < e^{-2}$. -/
theorem singExp_ofReal_lt {δ y : ℝ} (hδ0 : 0 < δ) (hδ : δ < Real.exp (-2))
    (hy : y ∈ Set.Ioo (1 - δ) (1 + δ)) :
    (1 - y) * Real.exp y - 1 < Real.exp (δ - 1) - 1 ∧ Real.exp (δ - 1) - 1 < 0 := by
  have hδ1 : δ < 1 := hδ.trans (Real.exp_lt_one_iff.mpr (by norm_num))
  have hm1 : Real.exp (-1) < Real.exp (δ - 1) := Real.exp_lt_exp.mpr (by linarith)
  refine ⟨?_, by linarith [Real.exp_lt_one_iff.mpr (by linarith : δ - 1 < 0)]⟩
  rcases le_or_gt 1 y with hy1 | hy1
  · linarith [mul_nonpos_of_nonpos_of_nonneg (by linarith : 1 - y ≤ 0) (Real.exp_pos y).le,
      Real.exp_pos (-1)]
  · have h1 := mul_lt_mul'' (by linarith [hy.1] : 1 - y < δ) (Real.exp_lt_exp.mpr hy1)
      (by linarith) (Real.exp_pos y).le
    have h2 : δ * Real.exp 1 < Real.exp (-1) :=
      (mul_lt_mul_of_pos_right hδ (Real.exp_pos 1)).trans_eq (by rw [← Real.exp_add]; norm_num)
    linarith

/-- Non-integrality condition $\alpha(y) \notin \mathbb{N}$ for $y \in (1 - \delta, 1 + \delta)$
and $0 < \delta < e^{-2}$. -/
theorem singExp_ofReal_ne_natCast {δ y : ℝ} (hδ0 : 0 < δ) (hδ : δ < Real.exp (-2))
    (hy : y ∈ Set.Ioo (1 - δ) (1 + δ)) (k : ℕ) : singExp (y : ℂ) ≠ (k : ℂ) := by
  intro heq; have hre := congrArg Complex.re heq
  rw [show (singExp (y : ℂ)).re = (1 - y) * Real.exp y - 1 by
    rw [singExp_def, ← Complex.ofReal_exp]; norm_cast, Complex.natCast_re] at hre
  linarith [singExp_ofReal_lt hδ0 hδ hy, Nat.cast_nonneg (α := ℝ) k]

private theorem abs_sub_one_mul_exp_le_half {δ y : ℝ} (hδ0 : 0 < δ) (hδ : δ < Real.exp (-2))
    (hy : y ∈ Set.Ioo (1 - δ) (1 + δ)) : |(y - 1) * Real.exp y| ≤ 1 / 2 := by
  have he2 := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 2) 3
  have he45 := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 4 / 5) 3
  norm_num [Finset.sum_range_succ] at he2 he45
  have hem2 : Real.exp (-2) ≤ 1 / 5 := by
    rw [Real.exp_neg, one_div]; exact inv_anti₀ (by norm_num) he2
  have hem45 : Real.exp (-(4 / 5)) ≤ 1 / 2 := by
    rw [Real.exp_neg, one_div]; exact inv_anti₀ (by norm_num) (by linarith)
  rw [abs_mul, abs_of_pos (Real.exp_pos y)]
  exact (mul_le_mul (abs_le.mpr ⟨by linarith [hy.1], by linarith [hy.2]⟩) le_rfl
    (Real.exp_pos y).le hδ0.le).trans ((mul_le_mul_of_nonneg_right hδ.le (Real.exp_pos y).le).trans
      ((Real.exp_add (-2) y).symm ▸ (Real.exp_le_exp.mpr (by linarith [hy.2])).trans hem45))

/-- Enclosure $1 + (y - 1)e^y \in [1/2, 3/2]$ for $y \in (1 - \delta, 1 + \delta)$,
$0 < \delta < e^{-2}$. -/
theorem one_add_sub_one_mul_exp_mem_Icc {δ y : ℝ} (hδ0 : 0 < δ) (hδ : δ < Real.exp (-2))
    (hy : y ∈ Set.Ioo (1 - δ) (1 + δ)) : 1 + (y - 1) * Real.exp y ∈ Set.Icc (1 / 2) (3 / 2) := by
  have habs := abs_le.mp (abs_sub_one_mul_exp_le_half hδ0 hδ hy); exact ⟨by linarith, by linarith⟩

/-- Entire complex differentiability of `x ↦ singAnalyticFactor x y`. -/
theorem differentiable_singAnalyticFactor_left (y : ℂ) :
    Differentiable ℂ (fun x ↦ singAnalyticFactor x y) :=
  Complex.differentiable_exp.comp ((differentiable_const _).mul (differentiable_singInt_left y))
/-- Analyticity of `x ↦ singAnalyticFactor x y` at $x = 1$. -/
theorem analyticAt_singAnalyticFactor_one (y : ℂ) :
    AnalyticAt ℂ (fun x ↦ singAnalyticFactor x y) 1 :=
  (differentiable_singAnalyticFactor_left y).analyticAt 1
/-- Nonvanishing of `singAnalyticFactor x y` across all $x, y \in \mathbb{C}$. -/
theorem singAnalyticFactor_ne_zero (x y : ℂ) : singAnalyticFactor x y ≠ 0 := Complex.exp_ne_zero _

/-- Uniform positive lower bound at $x = 1$ and upper bound on `Metric.ball 0 2` for
`‖singAnalyticFactor · (y : ℂ)‖` across $y \in (1 - \delta, 1 + \delta)$, $0 < \delta < e^{-2}$. -/
theorem exists_bounds_singAnalyticFactor :
    ∃ M_G > 0, ∃ m_G > 0, ∀ {δ y : ℝ}, 0 < δ → δ < Real.exp (-2) →
      y ∈ Set.Ioo (1 - δ) (1 + δ) →
      m_G ≤ ‖singAnalyticFactor 1 (y : ℂ)‖ ∧
        ∀ z ∈ Metric.ball (0 : ℂ) 2, ‖singAnalyticFactor z (y : ℂ)‖ ≤ M_G := by
  let B : ℝ := Real.exp 2 + Real.exp 6
  refine ⟨Real.exp B, Real.exp_pos B, Real.exp (-B), Real.exp_pos (-B),
    fun {δ y} hδ0 hδ hy ↦ ?_⟩
  have hδ1 : δ < 1 := hδ.trans (Real.exp_lt_one_iff.mpr (by norm_num))
  have hy_norm : ‖(y : ℂ)‖ ≤ 2 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_le]; exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
  have hfac_norm : ‖(1 - (y : ℂ)) * Complex.exp (y : ℂ)‖ ≤ 1 := by
    have hhalf := abs_sub_one_mul_exp_le_half hδ0 hδ hy
    rw [show (1 - (y : ℂ)) * Complex.exp (y : ℂ) = (-((y - 1) * Real.exp y) : ℝ) by push_cast; ring,
      Complex.norm_real, Real.norm_eq_abs, abs_neg]; linarith
  have hbound : ∀ z ∈ Metric.ball (0 : ℂ) 2,
      ‖(1 - (y : ℂ)) * Complex.exp (y : ℂ) * singInt z (y : ℂ)‖ ≤ B := fun z hz ↦ by
    have h1z : ‖1 - z‖ ≤ 3 :=
      (norm_sub_le 1 z).trans (by rw [norm_one]; linarith [show ‖z‖ < 2 by simpa using hz])
    have hy1z : ‖(y : ℂ) * (1 - z)‖ ≤ 6 := by
      rw [norm_mul]; exact (mul_le_mul hy_norm h1z (norm_nonneg _) (by norm_num)).trans_eq (by ring)
    rw [norm_mul, singInt_eq_seriesH_sub]
    exact (mul_le_mul hfac_norm ((norm_sub_le _ _).trans
      ((add_le_add (norm_seriesH_le _) (norm_seriesH_le _)).trans
        (add_le_add (Real.exp_le_exp.mpr hy_norm) (Real.exp_le_exp.mpr hy1z))))
      (norm_nonneg _) (by norm_num)).trans_eq (one_mul B)
  refine ⟨?_, fun z hz ↦ ?_⟩ <;> rw [singAnalyticFactor_def, Complex.norm_exp, Real.exp_le_exp]
  · exact (neg_le_neg (hbound 1 (by simp))).trans (neg_le_of_abs_le (Complex.abs_re_le_norm _))
  · exact (Complex.re_le_norm _).trans (hbound z hz)

/-- Closed-form right-hand side of Mansour's exponential generating function identity. -/
noncomputable def mansourRHS (x y : ℂ) : ℂ :=
  1 / (1 - x) ^ (1 - (1 - y) * Complex.exp y) * singAnalyticFactor x y
theorem mansourRHS_def (x y : ℂ) :
    mansourRHS x y = 1 / (1 - x) ^ (1 - (1 - y) * Complex.exp y) * singAnalyticFactor x y := by rfl

private theorem one_sub_mem_slitPlane_of_mem_ball {x : ℂ} (hx : x ∈ Metric.ball (0 : ℂ) 1) :
    1 - x ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]; left; rw [Complex.sub_re, Complex.one_re]
  linarith [Complex.re_le_norm x, show ‖x‖ < 1 by simpa using hx]

/-- Algebraic-singularity factorization `(1 - x) ^ (-(1 + (y - 1)e^y)) * singAnalyticFactor x y`
on the open unit disc `Metric.ball 0 1`. -/
theorem mansourRHS_eq_cpow_neg_one_add {x : ℂ} (hx : x ∈ Metric.ball (0 : ℂ) 1) (y : ℝ) :
    mansourRHS x (y : ℂ) =
      (1 - x) ^ (-((1 + (y - 1) * Real.exp y : ℝ) : ℂ)) * singAnalyticFactor x (y : ℂ) := by
  have h1x : 1 - x ≠ 0 := Complex.slitPlane_ne_zero (one_sub_mem_slitPlane_of_mem_ball hx)
  rw [mansourRHS_def, Complex.cpow_def_of_ne_zero h1x, Complex.cpow_def_of_ne_zero h1x, one_div,
    ← Complex.exp_neg]; congr 2; push_cast; ring

/-- Decomposition of $\sum_{j=1}^n \mathbb{P}(s_n = j) y^j$ as $\mathbb{E}[y^{s_n}]$ ($n \ge 1$). -/
theorem sum_pmf_eq_expectation_pow_sumCycleIlis {n : ℕ} (hn : 1 ≤ n) (y : ℝ) :
    ∑ j ∈ Finset.Icc 1 n,
        (@Equiv.Perm.uniformMeasure (Fin n) ⊤).real {σ | sumCycleIlis σ = j} * y ^ j =
      ∫ σ, y ^ sumCycleIlis σ ∂(@Equiv.Perm.uniformMeasure (Fin n) ⊤) := by
  classical
  rw [integral_uniformMeasure_top_real, ← Finset.sum_fiberwise_of_maps_to
    (g := sumCycleIlis) (t := Finset.Icc 1 n) (fun σ _ ↦ Finset.mem_Icc.mpr
      ⟨one_le_sumCycleIlis hn σ, sumCycleIlis_le σ⟩), Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [uniformMeasure_top_real_eq, div_mul_eq_mul_div]; congr 1
  rw [Finset.sum_congr rfl fun σ hσ ↦ by rw [(Finset.mem_filter.mp hσ).2], Finset.sum_const,
    nsmul_eq_mul]
  exact congrArg (· * y ^ j)
    (congrArg (fun s : Finset (Equiv.Perm (Fin n)) ↦ (s.card : ℝ)) (by ext σ; simp))

private theorem hasDerivAt_mansourRHS_on_ball {x : ℂ} (hx : x ∈ Metric.ball (0 : ℂ) 1) (y : ℂ) :
    HasDerivAt (fun z ↦ mansourRHS z y)
      (mansourRHS x y * ((1 - (1 - y) * Complex.exp y) * (1 - x)⁻¹ +
        (1 - y) * Complex.exp y * deriv (fun z ↦ singInt z y) x)) x := by
  let L (z : ℂ) : ℂ :=
    -(Complex.log (1 - z) * (1 - (1 - y) * Complex.exp y)) + (1 - y) * Complex.exp y * singInt z y
  have heq : ∀ {z : ℂ}, z ∈ Metric.ball (0 : ℂ) 1 → mansourRHS z y = Complex.exp (L z) :=
    fun hz ↦ by
      have h1z := Complex.slitPlane_ne_zero (one_sub_mem_slitPlane_of_mem_ball hz)
      rw [mansourRHS_def, singAnalyticFactor_def, Complex.cpow_def_of_ne_zero h1z,
        one_div, ← Complex.exp_neg, ← Complex.exp_add]
  have hsub1 : HasDerivAt (fun z : ℂ ↦ 1 - z) (-1) x := by
    have h0 := (hasDerivAt_const x (1 : ℂ)).sub (hasDerivAt_id x); rwa [zero_sub] at h0
  have hlog := (Complex.hasDerivAt_log (one_sub_mem_slitPlane_of_mem_ball hx)).comp x hsub1
  have hL : HasDerivAt L ((1 - (1 - y) * Complex.exp y) * (1 - x)⁻¹ +
      (1 - y) * Complex.exp y * deriv (fun z ↦ singInt z y) x) x :=
    (((hlog.mul_const (1 - (1 - y) * Complex.exp y)).neg).add
      ((differentiable_singInt_left y).differentiableAt.hasDerivAt.const_mul
        ((1 - y) * Complex.exp y))).congr_deriv (by ring)
  exact (heq hx ▸ (Complex.hasDerivAt_exp (L x)).comp x hL).congr_of_eventuallyEq
    (by filter_upwards [Metric.isOpen_ball.mem_nhds hx] with z hz using heq hz)

private theorem one_sub_mul_deriv_mansourRHS {x : ℂ} (hx : x ∈ Metric.ball (0 : ℂ) 1) (y : ℂ) :
    (1 - x) * deriv (fun z ↦ mansourRHS z y) x =
      (1 - (1 - y) * Complex.exp (y * x)) * mansourRHS x y := by
  have h1x : 1 - x ≠ 0 := Complex.slitPlane_ne_zero (one_sub_mem_slitPlane_of_mem_ball hx)
  rw [(hasDerivAt_mansourRHS_on_ball hx y).deriv]
  calc (1 - x) * (mansourRHS x y * ((1 - (1 - y) * Complex.exp y) * (1 - x)⁻¹ +
        (1 - y) * Complex.exp y * deriv (fun z ↦ singInt z y) x))
      = mansourRHS x y * ((1 - (1 - y) * Complex.exp y) * ((1 - x) * (1 - x)⁻¹) +
          (1 - y) * Complex.exp y * ((1 - x) * deriv (fun z ↦ singInt z y) x)) := by ring
    _ = (1 - (1 - y) * (Complex.exp y * Complex.exp (-y * (1 - x)))) * mansourRHS x y := by
        rw [mul_inv_cancel₀ h1x, one_sub_mul_deriv_singInt_left]; ring
    _ = (1 - (1 - y) * Complex.exp (y * x)) * mansourRHS x y := by
        rw [← Complex.exp_add]; congr 3; ring

private theorem iteratedDeriv_one_sub_mul_deriv_zero {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) 1)) (m : ℕ) :
    iteratedDeriv m (fun z ↦ (1 - z) * deriv f z) 0 =
      iteratedDeriv (m + 1) f 0 - (m : ℂ) * iteratedDeriv m f 0 := by
  have hcd_df : ContDiffAt ℂ m (deriv f) 0 :=
    ((hf.deriv Metric.isOpen_ball).contDiffOn Metric.isOpen_ball).contDiffAt
      (Metric.isOpen_ball.mem_nhds (by simp))
  have hcd_lin : ContDiffAt ℂ m (fun z : ℂ ↦ 1 - z) 0 := (contDiff_const.sub contDiff_id).contDiffAt
  have hlin : ∀ r : ℕ, iteratedDeriv r (fun z : ℂ ↦ 1 - z) 0 =
      if r = 0 then 1 else if r = 1 then -1 else 0 := by
    rintro (_ | _ | r)
    · simp
    · simp [iteratedDeriv_one]
    · rw [iteratedDeriv_succ', show deriv (fun z : ℂ ↦ 1 - z) = fun _ ↦ -1 by ext; simp,
        iteratedDeriv_const]; simp
  change iteratedDeriv m ((fun z : ℂ ↦ 1 - z) * deriv f) 0 = _
  rw [iteratedDeriv_mul hcd_lin hcd_df]
  cases m with
  | zero => simp [hlin, iteratedDeriv_succ']
  | succ k =>
    rw [Finset.sum_range_succ', Finset.sum_range_succ',
      Finset.sum_eq_zero fun i _ ↦ by simp [hlin]]
    simp only [zero_add, hlin, ↓reduceIte, Nat.succ_ne_zero, Nat.choose_zero_right,
      Nat.choose_one_right, Nat.sub_zero, Nat.add_sub_cancel, ← iteratedDeriv_succ']
    push_cast; ring

/-- Equality of Taylor coefficients at $x = 0$: the $n$-th Taylor coefficient of `mansourRHS · y`
equals `fVal n y / n!`. -/
theorem iteratedDeriv_mansourRHS_zero_div_factorial (n : ℕ) (y : ℂ) :
    iteratedDeriv n (fun x ↦ mansourRHS x y) 0 / (n ! : ℂ) = fVal n y / (n ! : ℂ) := by
  let f : ℂ → ℂ := fun x ↦ mansourRHS x y
  let h : ℂ → ℂ := fun x ↦ 1 - (1 - y) * Complex.exp (y * x)
  let a := fun m ↦ iteratedDeriv m f 0; let b := fun m ↦ iteratedDeriv m h 0
  have hf_diff : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) 1) := fun x hx ↦
    (hasDerivAt_mansourRHS_on_ball hx y).differentiableAt.differentiableWithinAt
  have hh_diff : Differentiable ℂ h := (differentiable_const 1).sub ((differentiable_const _).mul
    (Complex.differentiable_exp.comp ((differentiable_const y).mul differentiable_id)))
  have hdh : ∀ r : ℕ, iteratedDeriv r h =
      fun x ↦ (if r = 0 then (1 : ℂ) else 0) - (1 - y) * y ^ r * Complex.exp (y * x) := fun r ↦ by
    induction r with
    | zero => ext x; simp [h]
    | succ r ih =>
      ext x; rw [iteratedDeriv_succ, ih]
      have hd : HasDerivAt
          (fun z : ℂ ↦ (if r = 0 then (1 : ℂ) else 0) - (1 - y) * y ^ r * Complex.exp (y * z))
          (0 - (1 - y) * y ^ r * (Complex.exp (y * x) * y)) x :=
        (hasDerivAt_const x _).sub (((Complex.hasDerivAt_exp (y * x)).comp x
          (by simpa using (hasDerivAt_id x).const_mul y)).const_mul ((1 - y) * y ^ r))
      rw [hd.deriv]; simp [pow_succ]; ring
  have hP : PowerSeries.egf b =
      1 - PowerSeries.C (1 - y) * (PowerSeries.exp ℂ).subst (PowerSeries.C y * PowerSeries.X) := by
    ext k
    rw [show PowerSeries.C y * PowerSeries.X = y • (PowerSeries.X : ℂ⟦X⟧) by ext; simp,
      ← PowerSeries.rescale_eq_subst, PowerSeries.coeff_egf, map_sub, PowerSeries.coeff_one,
      PowerSeries.coeff_C_mul, PowerSeries.coeff_rescale, PowerSeries.coeff_exp]
    simp only [eq_ratCast, Rat.cast_div, Rat.cast_one, Rat.cast_natCast, one_div_mul_eq_div, b, hdh]
    cases k with | zero => simp | succ m => simp; ring
  have hF1_ode : (1 - PowerSeries.X) * d⁄dX (PowerSeries.egf a) =
      PowerSeries.egf b * PowerSeries.egf a + 0 := by
    have hegf_sub : ∀ u v : ℕ → ℂ, PowerSeries.egf u - PowerSeries.egf v =
        PowerSeries.egf (u - v) := fun _ _ ↦ by ext m; simp [PowerSeries.coeff_egf, mul_sub]
    rw [add_zero, sub_mul, one_mul, PowerSeries.X_mul_derivative_egf, PowerSeries.derivative_egf,
      hegf_sub, PowerSeries.egf_mul]
    congr 1; ext m
    have hcd_f : ContDiffAt ℂ m f 0 :=
      (hf_diff.contDiffOn Metric.isOpen_ball).contDiffAt (Metric.isOpen_ball.mem_nhds (by simp))
    rw [Pi.sub_apply, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      ← iteratedDeriv_one_sub_mul_deriv_zero hf_diff m,
      ← iteratedDeriv_mul hh_diff.contDiff.contDiffAt hcd_f]
    exact Filter.EventuallyEq.iteratedDeriv_eq m
      (by filter_upwards [Metric.isOpen_ball.mem_nhds (by simp : (0 : ℂ) ∈ Metric.ball 0 1)]
        with z hz using one_sub_mul_deriv_mansourRHS hz y)
  have hF2_ode : (1 - PowerSeries.X) * d⁄dX (PowerSeries.egf (fun m ↦ fVal m y)) =
      PowerSeries.egf b * PowerSeries.egf (fun m ↦ fVal m y) + 0 := by
    rw [add_zero, hP, egf_fVal_eq_exp_subst y]
    have hA : PowerSeries.HasSubst (PowerSeries.egf (cycleWeight y)) := .of_constantCoeff_zero'
      (by simp [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_egf])
    rw [PowerSeries.derivative_subst hA, PowerSeries.derivative_exp, ← mul_assoc, mul_right_comm,
      one_sub_X_mul_derivative_egf_cycleWeight y]
  rw [show iteratedDeriv n (fun x ↦ mansourRHS x y) 0 = fVal n y from
    congrFun (PowerSeries.egf_injective (PowerSeries.eq_of_mul_derivative_eq_linear (by simp)
      (by simp [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_egf, a, f,
        mansourRHS_def]) hF1_ode hF2_ode)) n]

/-- **Mansour's identity**: on the open unit disc $|x| < 1$, the exponential generating series
$\sum_{n \ge 0} \frac{f_n(y)}{n!} x^n$ converges to `mansourRHS x y`. -/
theorem mansour_identity_hasSum {x : ℂ} (hx : x ∈ Metric.ball (0 : ℂ) 1) (y : ℂ) :
    HasSum (fun n : ℕ ↦ (fVal n y / (n ! : ℂ)) * x ^ n) (mansourRHS x y) := by
  let f := fun z ↦ mansourRHS z y; let R : ℝ≥0 := ⟨(‖x‖ + 1) / 2, by positivity⟩
  have hx1 : ‖x‖ < 1 := by simpa using hx
  have hR1 : (R : ℝ) < 1 := by change (‖x‖ + 1) / 2 < 1; linarith
  have hd : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) 1) := fun z hz ↦
    (hasDerivAt_mansourRHS_on_ball hz y).differentiableAt.differentiableWithinAt
  have hfp := (hd.mono (Metric.closedBall_subset_ball hR1)).hasFPowerSeriesOnBall
    (Subtype.mk_lt_mk.mpr (by positivity))
  have hxR : x ∈ Metric.eball (0 : ℂ) R := by
    rw [Metric.eball_coe, Metric.mem_ball, dist_zero_right]; change ‖x‖ < (‖x‖ + 1) / 2; linarith
  have hs := hfp.hasSum hxR; rw [zero_add] at hs
  refine hs.congr_fun fun n ↦ ?_
  have hfac := hfp.factorial_smul 1 n
  rw [← iteratedDeriv_eq_iteratedFDeriv, nsmul_eq_mul] at hfac
  have h1 : cauchyPowerSeries f 0 R n (fun _ ↦ 1) = fVal n y / (n ! : ℂ) := by
    rw [← iteratedDeriv_mansourRHS_zero_div_factorial,
      eq_div_iff (Nat.cast_ne_zero.mpr n.factorial_ne_zero), mul_comm, hfac]
  have hsm := (cauchyPowerSeries f 0 R n).map_smul_univ (fun _ ↦ x) (fun _ ↦ 1)
  simp only [smul_eq_mul, mul_one, Finset.prod_const, Finset.card_univ, Fintype.card_fin, h1] at hsm
  exact (hsm.trans (mul_comm _ _)).symm

/-- Exponential generating series identity $\sum_{n \ge 0} \mathbb{E}[y^{s_n}] x^n =
\mathrm{mansourRHS}(x, y)$ on the open unit disc $|x| < 1$ for real $y$. -/
theorem mansour_expectation_egf_hasSum {x : ℂ} (hx : x ∈ Metric.ball (0 : ℂ) 1) (y : ℝ) :
    HasSum (fun n : ℕ ↦
      ((∫ σ, y ^ sumCycleIlis σ ∂(@Equiv.Perm.uniformMeasure (Fin n) ⊤) : ℝ) : ℂ) * x ^ n)
      (mansourRHS x (y : ℂ)) :=
  (mansour_identity_hasSum hx (y : ℂ)).congr_fun fun n ↦ by
    rw [fVal_ofReal_div_factorial_eq_expectation]

/-- Coefficient extraction formula $[x^n]\,\mathrm{mansourRHS}(x, y) = \mathbb{E}[y^{s_n}]$ for
real $y$. -/
theorem iteratedDeriv_mansourRHS_zero_div_factorial_eq_expectation (n : ℕ) (y : ℝ) :
    iteratedDeriv n (fun x ↦ mansourRHS x (y : ℂ)) 0 / (n ! : ℂ) =
      ((∫ σ, y ^ sumCycleIlis σ ∂(@Equiv.Perm.uniformMeasure (Fin n) ⊤) : ℝ) : ℂ) := by
  rw [iteratedDeriv_mansourRHS_zero_div_factorial, fVal_ofReal_div_factorial_eq_expectation]

end Papers.arxiv_2509_26129
