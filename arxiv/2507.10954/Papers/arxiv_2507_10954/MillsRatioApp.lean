module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhen-Hang Yang, "Extension of a complete
   monotonicity theorem with applications", arXiv:2507.10954, https://arxiv.org/abs/2507.10954v1.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.GaussianTail.MillsRatio
public import Papers.arxiv_2507_10954.ExtensionTheorem
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic
import TauCeti.MeasureTheory.Integral.RpowLaplace

/-!
# Application to the Mills Ratio

This module formalizes Section 4.4 of Zhen-Hang Yang, *Extension of a complete monotonicity
theorem with applications* (`arXiv:2507.10954v1`), applying the majorized Laplace-moment
extension theorem to the Gaussian Mills ratio `ProbabilityTheory.millsRatio` (from
`PaperLib.Probability.GaussianTail.MillsRatio`) and its continuous-order generalization
`R_p(x)`:

1. **Mills ratio of order `p`**: `millsRatioOrder` (`R_p(x) = ∫₀^∞ t^p e^{-t^2/2} e^{-xt} dt`),
   integrability for `p > -1` and all `x : ℝ`, strict positivity `millsRatioOrder_pos`, complete
   monotonicity `millsRatioOrder_cm_Ioi`, upper domination `millsRatioOrder_lt_gamma_div_rpow`,
   exact bridge `millsRatioOrder_zero_eq_millsRatio` (`R_0(x) = R(x)`), and iterated derivative
   formula `neg_one_pow_iteratedDeriv_millsRatio` (`(-1)^m R^{(m)}(x) = R_m(x)`), together with
   `not_neg_one_pow_sub_one_iteratedDeriv_millsRatio` refuting the `(-1)^{p-1}` sign typo.
2. **Convergent power series and all-order Poincaré asymptotic expansion**: half-Gaussian moment
   `integral_rpow_mul_exp_neg_sq_div_two`, convergent power series
   `hasSum_millsRatioOrder_powerSeries`, `millsRatioOrder_eq_tsum_powerSeries`, and integer-order
   specialization `hasSum_millsRatioOrder_nat_powerSeries`, plus the explicit all-order remainder
   bound `abs_millsRatioOrder_sub_asymptoticSum_le`, Poincaré `=O[atTop]` and `=o[atTop]`
   asymptotics (`millsRatioOrder_sub_asymptoticSum_isBigO`,
   `millsRatioOrder_sub_asymptoticSum_isLittleO`), and leading limit
   `tendsto_rpow_mul_millsRatioOrder_atTop` (`x^{p+1} R_p(x) → Γ(p + 1)`).
3. **Kernel logarithmic concavity, complete monotonicity, and product-ratio bounds**:
   `strictLogConcaveOnIoi_rpow_mul_exp_neg_sq_div_two`, iff characterization
   `logConcaveOnIoi_rpow_mul_exp_neg_sq_div_two_iff`, global failure of log-convexity
   `not_logConvexOnIoi_rpow_mul_exp_neg_sq_div_two`, complete monotonicity equivalences and
   sufficient conditions (`prop_millsRatioOrder_cm_lower`, `prop_millsRatioOrder_cm_upper`),
   sharp double inequality `prop_millsRatioOrder_ratio_bounds`, and Baricz's Turán-type bounds
   `millsRatioOrder_baricz_bounds`.
4. **Parameter log-convexity, Yang–Tian bounds, and resolution of the half-Gamma conjecture**:
   `strictLogConvexOnSet_millsRatioOrder`, `strictLogConcaveOnSet_millsRatioOrder_div_gamma`,
   unconditional proof of `strictLogConvexOnSet_millsRatioOrder_div_gamma_half`
   (`p ↦ R_p(x) / Γ(p/2 + 1/2)` is strictly log-convex on `(-1, ∞)` for `x > 0`), and
   `millsRatioOrder_yang_tian_bounds`.

## Main declarations

* `Papers.arxiv_2507_10954.millsRatioOrder`,
  `Papers.arxiv_2507_10954.millsRatioOrder_zero_eq_millsRatio`,
  `Papers.arxiv_2507_10954.neg_one_pow_iteratedDeriv_millsRatio`,
  `Papers.arxiv_2507_10954.not_neg_one_pow_sub_one_iteratedDeriv_millsRatio`
* `Papers.arxiv_2507_10954.hasSum_millsRatioOrder_powerSeries`,
  `Papers.arxiv_2507_10954.millsRatioOrder_eq_tsum_powerSeries`,
  `Papers.arxiv_2507_10954.millsRatioAsymptoticSum`,
  `Papers.arxiv_2507_10954.abs_millsRatioOrder_sub_asymptoticSum_le`,
  `Papers.arxiv_2507_10954.millsRatioOrder_sub_asymptoticSum_isBigO`,
  `Papers.arxiv_2507_10954.millsRatioOrder_sub_asymptoticSum_isLittleO`,
  `Papers.arxiv_2507_10954.tendsto_rpow_mul_millsRatioOrder_atTop`
* `Papers.arxiv_2507_10954.prop_millsRatioOrder_cm_lower`,
  `Papers.arxiv_2507_10954.prop_millsRatioOrder_cm_upper`,
  `Papers.arxiv_2507_10954.prop_millsRatioOrder_ratio_bounds`,
  `Papers.arxiv_2507_10954.millsRatioOrder_baricz_bounds`
* `Papers.arxiv_2507_10954.strictLogConvexOnSet_millsRatioOrder`,
  `Papers.arxiv_2507_10954.strictLogConcaveOnSet_millsRatioOrder_div_gamma`,
  `Papers.arxiv_2507_10954.strictLogConvexOnSet_millsRatioOrder_div_gamma_half`,
  `Papers.arxiv_2507_10954.millsRatioOrder_yang_tian_bounds`

## Source correspondence

Read against `An_extension_of_the_complete_monotonicity_theorem.tex`
(`arXiv:2507.10954v1`):

* Section 4.4, Eq. `(\ref{Rp})` and surrounding properties (lines 1273–1310):
  `millsRatioOrder`, `integrableOn_rpow_mul_exp_neg_sq_div_two_mul_exp`,
  `millsRatioOrder_zero_eq_millsRatio`, `neg_one_pow_iteratedDeriv_millsRatio`,
  `millsRatioOrder_lt_gamma_div_rpow`.
* Section 4.4, Lemma 3 and Remark 8 (lines 1315–1379):
  `integral_rpow_mul_exp_neg_sq_div_two`, `hasSum_millsRatioOrder_powerSeries`,
  `millsRatioOrder_eq_tsum_powerSeries`, `hasSum_millsRatioOrder_nat_powerSeries`,
  `abs_millsRatioOrder_sub_asymptoticSum_le`, `millsRatioOrder_sub_asymptoticSum_isBigO`,
  `millsRatioOrder_sub_asymptoticSum_isLittleO`, `tendsto_rpow_mul_millsRatioOrder_atTop`.
* Section 4.4, Proposition `\label{P-Rp-cm}`, Eq. `(\ref{pRpj/Rqj<>})`, and Remark 9
  (lines 1381–1460): `strictLogConcaveOnIoi_rpow_mul_exp_neg_sq_div_two`,
  `logConcaveOnIoi_rpow_mul_exp_neg_sq_div_two_iff`,
  `not_logConvexOnIoi_rpow_mul_exp_neg_sq_div_two`, `prop_millsRatioOrder_cm_lower`,
  `prop_millsRatioOrder_cm_upper`, `prop_millsRatioOrder_ratio_bounds`,
  `millsRatioOrder_baricz_bounds`.
* Section 4.4, Corollary 7 and Remark 10, Eq. `(\ref{Y-I1})` (lines 1465–1486):
  `strictLogConvexOnSet_millsRatioOrder`, `strictLogConcaveOnSet_millsRatioOrder_div_gamma`,
  `strictLogConvexOnSet_millsRatioOrder_div_gamma_half`, `millsRatioOrder_yang_tian_bounds`.

## Formalization notes

In `arXiv:2507.10954v1` Section 4.4 (line 1294), the displayed differentiation relation writes
`(-1)^{p - 1} R^{(p)}(x) = R_p(x)` for `p ∈ ℕ_0` instead of `(-1)^p R^{(p)}(x) = R_p(x)` (which
Section 4.4 Remark 8 line 1373 later states correctly as `R_n(x) = (-1)^n R^{(n)}(x)`). At
`p = 1`, `x = 1`, `(-1)^{1 - 1} R'(1) = R(1) - 1 < 0 < R_1(1)`
(`not_neg_one_pow_sub_one_iteratedDeriv_millsRatio`). See `Papers/arxiv_2507_10954/README.md`
(`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2507_10954

open MeasureTheory ProbabilityTheory Set Filter Asymptotics
open scoped Topology

/-! ### Section 1: Mills ratio of order `p` and iterated derivatives -/

/-- Mills ratio of continuous order `p`, defined as the half-Gaussian Laplace moment
`R_p(x) = ∫₀^∞ t^p e^{-t^2 / 2} e^{-xt} dt`. -/
noncomputable def millsRatioOrder (p x : ℝ) : ℝ :=
  laplaceMoment (fun t ↦ Real.exp (-t ^ 2 / 2)) p x

/-- Unfolding lemma for `millsRatioOrder`. -/
theorem millsRatioOrder_def (p x : ℝ) :
    millsRatioOrder p x = laplaceMoment (fun t ↦ Real.exp (-t ^ 2 / 2)) p x := by
  rw [millsRatioOrder]

/-- Integrability of `t ↦ t ^ p * exp (-t^2 / 2) * exp (-(x * t))` on `(0, ∞)` for `p > -1`
and all `x : ℝ`. -/
theorem integrableOn_rpow_mul_exp_neg_sq_div_two_mul_exp {p : ℝ} (hp : -1 < p) (x : ℝ) :
    IntegrableOn (fun t : ℝ ↦ t ^ p * Real.exp (-t ^ 2 / 2) * Real.exp (-(x * t))) (Ioi 0) := by
  have hdom : IntegrableOn
      (fun t : ℝ ↦ Real.exp ((x - 1) ^ 2 / 2) * (t ^ ((p + 1) - 1) * Real.exp (-(1 * t))))
      (Ioi 0) :=
    (TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi (a := p + 1) (r := 1)
      (by linarith) zero_lt_one).const_mul _
  have hcont : ContinuousOn
      (fun t : ℝ ↦ t ^ p * Real.exp (-t ^ 2 / 2) * Real.exp (-(x * t))) (Ioi 0) :=
    ((ContinuousOn.rpow_const continuousOn_id fun _ (ht : 0 < _) ↦ Or.inl ht.ne').mul
      (by fun_prop)).mul (by fun_prop)
  refine hdom.mono' (hcont.aestronglyMeasurable measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
  have hnn : 0 ≤ t ^ p * Real.exp (-t ^ 2 / 2) * Real.exp (-(x * t)) :=
    mul_nonneg (mul_nonneg (Real.rpow_nonneg ht.le p) (Real.exp_pos _).le) (Real.exp_pos _).le
  rw [Real.norm_eq_abs, abs_of_nonneg hnn, add_sub_cancel_right]
  have hexp_le : Real.exp (-t ^ 2 / 2) * Real.exp (-(x * t)) ≤
      Real.exp ((x - 1) ^ 2 / 2) * Real.exp (-(1 * t)) := by
    rw [← Real.exp_add, ← Real.exp_add]
    exact Real.exp_le_exp.mpr (by nlinarith [sq_nonneg (t + (x - 1))])
  calc t ^ p * Real.exp (-t ^ 2 / 2) * Real.exp (-(x * t))
      = t ^ p * (Real.exp (-t ^ 2 / 2) * Real.exp (-(x * t))) := by ring
    _ ≤ t ^ p * (Real.exp ((x - 1) ^ 2 / 2) * Real.exp (-(1 * t))) :=
        mul_le_mul_of_nonneg_left hexp_le (Real.rpow_nonneg ht.le p)
    _ = Real.exp ((x - 1) ^ 2 / 2) * (t ^ p * Real.exp (-(1 * t))) := by ring

/-- Strict positivity of `millsRatioOrder p x` for `p > -1` and all `x : ℝ`. -/
theorem millsRatioOrder_pos {p : ℝ} (hp : -1 < p) (x : ℝ) :
    0 < millsRatioOrder p x := by
  rw [millsRatioOrder_def, laplaceMoment_def]
  refine integral_mul_exp_pos_of_nonneg_ae_pos ?_ ?_
    (integrableOn_rpow_mul_exp_neg_sq_div_two_mul_exp hp x)
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
    exact mul_nonneg (Real.rpow_nonneg ht.le p) (Real.exp_pos _).le
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
    exact mul_pos (Real.rpow_pos_of_pos ht p) (Real.exp_pos _)

/-- Complete monotonicity of `x ↦ millsRatioOrder p x` on `(0, ∞)` for `p > -1`. -/
theorem millsRatioOrder_cm_Ioi {p : ℝ} (hp : -1 < p) :
    TauCeti.IsCompletelyMonotoneOnIoi (millsRatioOrder p) := by
  have hmeas : AEStronglyMeasurable (fun t : ℝ ↦ Real.exp (-t ^ 2 / 2))
      (volume.restrict (Ioi 0)) := (by fun_prop : Continuous _).aestronglyMeasurable
  exact (isCompletelyMonotoneOnIoi_laplaceMoment hmeas
    (fun _ _ ↦ (Real.exp_pos _).le)
    (fun x _ ↦ integrableOn_rpow_mul_exp_neg_sq_div_two_mul_exp hp x)).congr
    fun x _ ↦ (millsRatioOrder_def p x).symm

/-- Elementary Gamma upper bound `millsRatioOrder p x < Γ(p + 1) / x ^ (p + 1)` for `p > -1`
and `x > 0`. -/
theorem millsRatioOrder_lt_gamma_div_rpow {p : ℝ} (hp : -1 < p) {x : ℝ} (hx : 0 < x) :
    millsRatioOrder p x < Real.Gamma (p + 1) / x ^ (p + 1) := by
  have hint1 := integrableOn_rpow_mul_exp_neg_sq_div_two_mul_exp hp x
  have hint2 : IntegrableOn (fun t : ℝ ↦ t ^ p * Real.exp (-(x * t))) (Ioi 0) := by
    simpa only [add_sub_cancel_right] using
      TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi (a := p + 1) (by linarith) hx
  have hdiff_pos :
      0 < ∫ t in Ioi (0 : ℝ),
        (t ^ p * (1 - Real.exp (-t ^ 2 / 2))) * Real.exp (-(x * t)) := by
    refine integral_mul_exp_pos_of_pos (fun t ht ↦ ?_) hx ?_
    · have hexp_lt : Real.exp (-t ^ 2 / 2) < 1 :=
        Real.exp_lt_one_iff.mpr (by nlinarith [sq_pos_of_pos ht])
      exact mul_pos (Real.rpow_pos_of_pos ht p) (sub_pos.mpr hexp_lt)
    · exact (hint2.sub hint1).congr_fun
        (fun t _ ↦ by simp only [Pi.sub_apply]; ring) measurableSet_Ioi
  have hdiff_eq :
      (∫ t in Ioi (0 : ℝ), (t ^ p * (1 - Real.exp (-t ^ 2 / 2))) * Real.exp (-(x * t))) =
      (∫ t in Ioi (0 : ℝ), t ^ p * Real.exp (-(x * t))) - millsRatioOrder p x := by
    rw [millsRatioOrder_def, laplaceMoment_def, ← integral_sub hint2 hint1]
    exact setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by ring
  have hgamma : (∫ t in Ioi (0 : ℝ), t ^ p * Real.exp (-(x * t))) =
      Real.Gamma (p + 1) / x ^ (p + 1) := by
    have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := p + 1) (r := x) (by linarith) hx
    rw [add_sub_cancel_right, one_div, Real.inv_rpow hx.le] at h
    rw [h, inv_mul_eq_div]
  linarith

/-- At order `p = 0`, `millsRatioOrder 0 x` coincides with the canonical Gaussian Mills ratio
`ProbabilityTheory.millsRatio x` for all `x : ℝ`. -/
@[simp]
theorem millsRatioOrder_zero_eq_millsRatio (x : ℝ) :
    millsRatioOrder 0 x = ProbabilityTheory.millsRatio x := by
  rw [ProbabilityTheory.millsRatio_eq_exp_mul_integral, millsRatioOrder_def, laplaceMoment_def]
  have hpre : (fun t : ℝ ↦ t + x) ⁻¹' Ioi x = Ioi (0 : ℝ) := by
    ext t
    simp
  have hshift :
      (∫ u in Ioi x, Real.exp (-u ^ 2 / 2)) =
      ∫ t in Ioi (0 : ℝ), Real.exp (-(t + x) ^ 2 / 2) := by
    rw [← (measurePreserving_add_right volume x).setIntegral_preimage_emb
      (MeasurableEquiv.addRight x).measurableEmbedding (fun u ↦ Real.exp (-u ^ 2 / 2)) (Ioi x),
      hpre]
  rw [hshift, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
  rw [Real.rpow_zero, one_mul, ← Real.exp_add, ← Real.exp_add]
  congr 1
  ring

/-- Iterated differentiation formula for the Gaussian Mills ratio: for `m : ℕ` and `x > 0`,
`(-1) ^ m * iteratedDeriv m ProbabilityTheory.millsRatio x = millsRatioOrder m x`. -/
theorem neg_one_pow_iteratedDeriv_millsRatio (m : ℕ) {x : ℝ} (hx : 0 < x) :
    (-1 : ℝ) ^ m * iteratedDeriv m ProbabilityTheory.millsRatio x = millsRatioOrder m x := by
  have heq : ProbabilityTheory.millsRatio = laplaceMoment (fun t ↦ Real.exp (-t ^ 2 / 2)) 0 :=
    funext fun y ↦ (millsRatioOrder_zero_eq_millsRatio y).symm.trans (millsRatioOrder_def 0 y)
  have hint0 : ∀ y > 0,
      IntegrableOn (fun t : ℝ ↦ Real.exp (-t ^ 2 / 2) * Real.exp (-(y * t))) (Ioi 0) := by
    intro y _
    refine (integrableOn_rpow_mul_exp_neg_sq_div_two_mul_exp (p := 0) (by norm_num) y).congr_fun
      (fun t _ ↦ by dsimp only; rw [Real.rpow_zero, one_mul]) measurableSet_Ioi
  rw [heq, neg_one_pow_iteratedDeriv_laplaceMoment (fun _ _ ↦ (Real.exp_pos _).le) hint0 m hx,
    ← millsRatioOrder_def]

/-- Counterexample to the `(-1)^{p - 1}` sign convention for the iterated derivative of
`millsRatio`: at `p = 1`, `x = 1`, `(-1) ^ (1 - 1) * deriv millsRatio 1 < 0 < millsRatioOrder 1 1`,
and in fact `(-1 : ℝ) ^ ((m : ℤ) - 1) * iteratedDeriv m millsRatio x ≠ millsRatioOrder m x` for
every `m : ℕ` and `x > 0`. -/
theorem not_neg_one_pow_sub_one_iteratedDeriv_millsRatio :
    ((-1 : ℝ) ^ (1 - 1 : ℕ) * deriv ProbabilityTheory.millsRatio 1 ≠ millsRatioOrder 1 1) ∧
      ∀ (m : ℕ) {x : ℝ}, 0 < x →
        (-1 : ℝ) ^ ((m : ℤ) - 1) * iteratedDeriv m ProbabilityTheory.millsRatio x ≠
          millsRatioOrder m x := by
  refine ⟨?_, fun m {x} hx ↦ ?_⟩
  · have hd : (-1 : ℝ) ^ (1 - 1 : ℕ) * deriv ProbabilityTheory.millsRatio 1 < 0 := by
      rw [Nat.sub_self, pow_zero, one_mul, ProbabilityTheory.deriv_millsRatio]
      linarith [ProbabilityTheory.mul_millsRatio_lt_one 1]
    have hp : 0 < millsRatioOrder 1 1 := millsRatioOrder_pos (by norm_num) 1
    linarith
  · have hpos : 0 < millsRatioOrder m x :=
      millsRatioOrder_pos (by linarith [Nat.cast_nonneg (α := ℝ) m]) x
    have hcorrect := neg_one_pow_iteratedDeriv_millsRatio m hx
    have hzpow : (-1 : ℝ) ^ ((m : ℤ) - 1) = -((-1 : ℝ) ^ m) := by
      rw [zpow_sub₀ (by norm_num : (-1 : ℝ) ≠ 0), zpow_natCast, zpow_one]
      ring
    rw [hzpow, neg_mul, hcorrect]
    linarith

/-! ### Section 2: Power series representation and Poincaré asymptotic expansion -/

/-- Exact half-Gaussian moment on `(0, ∞)`: for `q > -1`,
`∫ t in Ioi 0, t ^ q * exp (-t^2 / 2) = 2 ^ ((q - 1) / 2) * Γ((q + 1) / 2)`. -/
theorem integral_rpow_mul_exp_neg_sq_div_two {q : ℝ} (hq : -1 < q) :
    (∫ t in Ioi (0 : ℝ), t ^ q * Real.exp (-t ^ 2 / 2)) =
      2 ^ ((q - 1) / 2) * Real.Gamma ((q + 1) / 2) := by
  have h := integral_rpow_mul_exp_neg_mul_rpow (p := 2) (q := q) (b := 1 / 2)
    zero_lt_two hq (by norm_num)
  have hcongr : (∫ t in Ioi (0 : ℝ), t ^ q * Real.exp (-t ^ 2 / 2)) =
      ∫ t in Ioi (0 : ℝ), t ^ q * Real.exp (-(1 / 2 : ℝ) * t ^ (2 : ℝ)) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    rw [Real.rpow_two]
    congr 2
    ring
  rw [hcongr, h]
  have h2 : (1 / 2 : ℝ) ^ (-(q + 1) / 2) * (1 / 2 : ℝ) = (2 : ℝ) ^ ((q - 1) / 2) := by
    rw [one_div, Real.inv_rpow zero_le_two, ← Real.rpow_neg zero_le_two,
      show (2 : ℝ)⁻¹ = (2 : ℝ) ^ (-1 : ℝ) by norm_num,
      ← Real.rpow_add zero_lt_two]
    congr 1
    ring
  rw [h2]

/-- Convergent power series representation of `millsRatioOrder p x` for `p > -1` and all `x : ℝ`.
-/
theorem hasSum_millsRatioOrder_powerSeries {p : ℝ} (hp : -1 < p) (x : ℝ) :
    HasSum
      (fun k : ℕ ↦
        (-1 : ℝ) ^ k * 2 ^ (((k : ℝ) + p - 1) / 2) / (k.factorial : ℝ) *
          Real.Gamma (((k : ℝ) + p + 1) / 2) * x ^ k)
      (millsRatioOrder p x) := by
  let F : ℕ → ℝ → ℝ := fun k t ↦
    t ^ p * Real.exp (-t ^ 2 / 2) * ((-(x * t)) ^ k / (k.factorial : ℝ))
  let bound : ℕ → ℝ → ℝ := fun k t ↦
    t ^ p * Real.exp (-t ^ 2 / 2) * ((|x| * t) ^ k / (k.factorial : ℝ))
  have hdom_sum : ∀ t > 0,
      HasSum (fun k ↦ bound k t) (t ^ p * Real.exp (-t ^ 2 / 2) * Real.exp (|x| * t)) := by
    intro t _
    have hexp : HasSum (fun k : ℕ ↦ (|x| * t) ^ k / (k.factorial : ℝ)) (Real.exp (|x| * t)) := by
      rw [Real.exp_eq_exp_ℝ]
      exact NormedSpace.expSeries_div_hasSum_exp (|x| * t)
    exact hexp.mul_left (t ^ p * Real.exp (-t ^ 2 / 2))
  have hsum_int : HasSum (fun k : ℕ ↦ ∫ t in Ioi (0 : ℝ), F k t) (millsRatioOrder p x) := by
    rw [millsRatioOrder_def, laplaceMoment_def]
    refine MeasureTheory.hasSum_integral_of_dominated_convergence bound ?_ ?_ ?_ ?_ ?_
    · intro k
      refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
      exact ((ContinuousOn.rpow_const continuousOn_id fun _ (ht : 0 < _) ↦ Or.inl ht.ne').mul
        (by fun_prop)).mul (by fun_prop)
    · intro k
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
      dsimp only [F, bound]
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (Real.rpow_nonneg ht.le p),
        abs_of_pos (Real.exp_pos _), abs_div, abs_pow, abs_neg, abs_mul, abs_of_pos ht,
        abs_of_pos (a := (k.factorial : ℝ)) (Nat.cast_pos.mpr k.factorial_pos)]
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
      exact (hdom_sum t ht).summable
    · refine (integrableOn_rpow_mul_exp_neg_sq_div_two_mul_exp hp (-|x|)).congr_fun
        (fun t (ht : 0 < t) ↦ ?_) measurableSet_Ioi
      dsimp only
      rw [(hdom_sum t ht).tsum_eq]
      congr 2
      ring
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _
      have hexp : HasSum (fun k : ℕ ↦ (-(x * t)) ^ k / (k.factorial : ℝ))
          (Real.exp (-(x * t))) := by
        rw [Real.exp_eq_exp_ℝ]
        exact NormedSpace.expSeries_div_hasSum_exp (-(x * t))
      exact hexp.mul_left (t ^ p * Real.exp (-t ^ 2 / 2))
  refine hsum_int.congr_fun fun k ↦ ?_
  have hFk : (∫ t in Ioi (0 : ℝ), F k t) =
      ((-1 : ℝ) ^ k / (k.factorial : ℝ) * x ^ k) *
        ∫ t in Ioi (0 : ℝ), t ^ ((k : ℝ) + p) * Real.exp (-t ^ 2 / 2) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
    dsimp only [F]
    have htk : t ^ p * t ^ k = t ^ ((k : ℝ) + p) := by
      rw [← Real.rpow_natCast, ← Real.rpow_add ht, add_comm]
    have hpow : (-(x * t)) ^ k = (-1 : ℝ) ^ k * x ^ k * t ^ k := by
      calc (-(x * t)) ^ k = (-1 * x * t) ^ k := by ring
        _ = (-1 : ℝ) ^ k * x ^ k * t ^ k := by rw [mul_pow, mul_pow]
    rw [hpow]
    calc t ^ p * Real.exp (-t ^ 2 / 2) * ((-1 : ℝ) ^ k * x ^ k * t ^ k / (k.factorial : ℝ))
        = ((-1 : ℝ) ^ k / (k.factorial : ℝ) * x ^ k) *
            ((t ^ p * t ^ k) * Real.exp (-t ^ 2 / 2)) := by ring
      _ = ((-1 : ℝ) ^ k / (k.factorial : ℝ) * x ^ k) *
            (t ^ ((k : ℝ) + p) * Real.exp (-t ^ 2 / 2)) := by rw [htk]
  rw [hFk, integral_rpow_mul_exp_neg_sq_div_two (by linarith [Nat.cast_nonneg (α := ℝ) k])]
  ring

/-- `tsum` form of the power series representation of `millsRatioOrder p x` for `p > -1`. -/
theorem millsRatioOrder_eq_tsum_powerSeries {p : ℝ} (hp : -1 < p) (x : ℝ) :
    millsRatioOrder p x =
      ∑' k : ℕ, (-1 : ℝ) ^ k * 2 ^ (((k : ℝ) + p - 1) / 2) / (k.factorial : ℝ) *
        Real.Gamma (((k : ℝ) + p + 1) / 2) * x ^ k :=
  (hasSum_millsRatioOrder_powerSeries hp x).tsum_eq.symm

/-- Integer-order power series specialization for `(-1)^n * R^{(n)}(x) = R_n(x)` on `(0, ∞)`. -/
theorem hasSum_millsRatioOrder_nat_powerSeries (n : ℕ) {x : ℝ} (hx : 0 < x) :
    HasSum
      (fun k : ℕ ↦
        (-1 : ℝ) ^ k * 2 ^ (((k : ℝ) + n - 1) / 2) / (k.factorial : ℝ) *
          Real.Gamma (((k : ℝ) + n + 1) / 2) * x ^ k)
      ((-1 : ℝ) ^ n * iteratedDeriv n ProbabilityTheory.millsRatio x) := by
  rw [neg_one_pow_iteratedDeriv_millsRatio n hx]
  exact hasSum_millsRatioOrder_powerSeries (by linarith [Nat.cast_nonneg (α := ℝ) n]) x

private noncomputable def expNegRem (N : ℕ) (u : ℝ) : ℝ :=
  Real.exp (-u) - ∑ k ∈ Finset.range N, (-1 : ℝ) ^ k * u ^ k / (k.factorial : ℝ)

private lemma expNegRem_succ_zero (N : ℕ) : expNegRem (N + 1) 0 = 0 := by
  simp only [expNegRem, neg_zero, Real.exp_zero]
  rw [Finset.sum_range_succ']
  simp

private lemma hasDerivAt_expNegRem_succ (N : ℕ) (v : ℝ) :
    HasDerivAt (expNegRem (N + 1)) (-expNegRem N v) v := by
  have hexp : HasDerivAt (fun u : ℝ ↦ Real.exp (-u)) (-Real.exp (-v)) v :=
    (((hasDerivAt_id v).neg).exp).congr_deriv (by simp)
  have hsum_eq :
      (fun u : ℝ ↦ ∑ k ∈ Finset.range (N + 1), (-1 : ℝ) ^ k * u ^ k / (k.factorial : ℝ)) =
      (fun u : ℝ ↦
        (∑ k ∈ Finset.range N,
          (-1 : ℝ) ^ (k + 1) * u ^ (k + 1) / ((k + 1).factorial : ℝ)) + 1) := by
    ext u
    rw [Finset.sum_range_succ']
    simp
  have hterm : ∀ k ∈ Finset.range N,
      HasDerivAt (fun u : ℝ ↦ (-1 : ℝ) ^ (k + 1) * u ^ (k + 1) / ((k + 1).factorial : ℝ))
        (-((-1 : ℝ) ^ k * v ^ k / (k.factorial : ℝ))) v := by
    intro k _
    have hp : HasDerivAt (fun u : ℝ ↦ u ^ (k + 1)) (((k + 1 : ℕ) : ℝ) * v ^ k) v := by
      simpa using hasDerivAt_pow (k + 1) v
    refine ((hp.const_mul ((-1 : ℝ) ^ (k + 1))).div_const
      ((k + 1).factorial : ℝ)).congr_deriv ?_
    have hfac : ((k + 1).factorial : ℝ) = ((k + 1 : ℕ) : ℝ) * (k.factorial : ℝ) := by
      rw [Nat.factorial_succ]; push_cast; rfl
    have hk1 : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hkf : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
    rw [hfac, pow_succ (-1 : ℝ)]
    field_simp [hk1, hkf]
  have hsum_d : HasDerivAt
      (fun u : ℝ ↦ ∑ k ∈ Finset.range (N + 1), (-1 : ℝ) ^ k * u ^ k / (k.factorial : ℝ))
      (∑ k ∈ Finset.range N, -((-1 : ℝ) ^ k * v ^ k / (k.factorial : ℝ))) v := by
    rw [hsum_eq]
    exact (HasDerivAt.fun_sum hterm).add_const (1 : ℝ)
  refine (hexp.sub hsum_d).congr_deriv ?_
  simp only [expNegRem, Finset.sum_neg_distrib]
  ring

private lemma abs_expNegRem_le (N : ℕ) {u : ℝ} (hu : 0 ≤ u) :
    |expNegRem N u| ≤ u ^ N / (N.factorial : ℝ) := by
  induction N generalizing u with
  | zero =>
    simp only [expNegRem, Finset.range_zero, Finset.sum_empty, sub_zero, pow_zero,
      Nat.factorial_zero, Nat.cast_one, div_one, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_one_iff.mpr (by linarith)
  | succ m ih =>
    have hcont : Continuous (fun v : ℝ ↦ -expNegRem m v) := by
      simp only [expNegRem]
      fun_prop
    have hftc : ∫ v in (0 : ℝ)..u, (-expNegRem m v) = expNegRem (m + 1) u - expNegRem (m + 1) 0 :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun v _ ↦ hasDerivAt_expNegRem_succ m v) (hcont.intervalIntegrable 0 u)
    rw [expNegRem_succ_zero, sub_zero] at hftc
    have hbound : ‖∫ v in (0 : ℝ)..u, (-expNegRem m v)‖ ≤
        ∫ v in (0 : ℝ)..u, v ^ m / (m.factorial : ℝ) := by
      refine intervalIntegral.norm_integral_le_of_norm_le hu ?_
        ((by fun_prop : Continuous (fun v : ℝ ↦ v ^ m / (m.factorial : ℝ))).intervalIntegrable 0 u)
      refine Eventually.of_forall fun v hv ↦ ?_
      rw [Real.norm_eq_abs, abs_neg]
      exact ih hv.1.le
    have hint_pow : (∫ v in (0 : ℝ)..u, v ^ m / (m.factorial : ℝ)) =
        u ^ (m + 1) / ((m + 1).factorial : ℝ) := by
      simp only [div_eq_mul_inv, intervalIntegral.integral_mul_const, integral_pow,
        zero_pow (Nat.succ_ne_zero m), sub_zero]
      have hm1 : (1 : ℝ) + m ≠ 0 := by positivity
      have hmf : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
      rw [Nat.factorial_succ]
      push_cast
      field_simp [hm1, hmf]
    rw [← hftc, ← Real.norm_eq_abs, ← hint_pow]
    exact hbound

/-- Partial sum of the Poincaré asymptotic series for `millsRatioOrder p x` truncated at `N`
terms: `∑ k < N, (-1)^k * Γ(2k + p + 1) / (2^k * k! * x^{2k + p + 1})`. -/
noncomputable def millsRatioAsymptoticSum (p : ℝ) (N : ℕ) (x : ℝ) : ℝ :=
  ∑ k ∈ Finset.range N,
    (-1 : ℝ) ^ k * Real.Gamma (2 * (k : ℝ) + p + 1) /
      (2 ^ k * (k.factorial : ℝ) * x ^ (2 * (k : ℝ) + p + 1))

/-- Unfolding lemma for `millsRatioAsymptoticSum`. -/
theorem millsRatioAsymptoticSum_def (p : ℝ) (N : ℕ) (x : ℝ) :
    millsRatioAsymptoticSum p N x =
      ∑ k ∈ Finset.range N,
        (-1 : ℝ) ^ k * Real.Gamma (2 * (k : ℝ) + p + 1) /
          (2 ^ k * (k.factorial : ℝ) * x ^ (2 * (k : ℝ) + p + 1)) := by
  rw [millsRatioAsymptoticSum]

private lemma integral_even_moment_laplace {p : ℝ} (hp : -1 < p) (k : ℕ) {x : ℝ} (hx : 0 < x) :
    IntegrableOn
        (fun t : ℝ ↦ ((t ^ 2 / 2) ^ k / (k.factorial : ℝ)) * t ^ p * Real.exp (-(x * t)))
        (Ioi 0) ∧
      (∫ t in Ioi (0 : ℝ),
        ((t ^ 2 / 2) ^ k / (k.factorial : ℝ)) * t ^ p * Real.exp (-(x * t))) =
      Real.Gamma (2 * (k : ℝ) + p + 1) /
        (2 ^ k * (k.factorial : ℝ) * x ^ (2 * (k : ℝ) + p + 1)) := by
  set a : ℝ := 2 * (k : ℝ) + p + 1
  have ha : 0 < a := by dsimp [a]; linarith [Nat.cast_nonneg (α := ℝ) k]
  have hbase_int := TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi ha hx
  have hbase_val := Real.integral_rpow_mul_exp_neg_mul_Ioi ha hx
  have hrew : ∀ t ∈ Ioi (0 : ℝ),
      ((t ^ 2 / 2) ^ k / (k.factorial : ℝ)) * t ^ p * Real.exp (-(x * t)) =
      (2 ^ k * (k.factorial : ℝ))⁻¹ * (t ^ (a - 1) * Real.exp (-(x * t))) := by
    intro t (ht : 0 < t)
    have hpow : (t ^ 2) ^ k * t ^ p = t ^ (a - 1) := by
      rw [← pow_mul, ← Real.rpow_natCast, ← Real.rpow_add ht]
      congr 1
      dsimp [a]
      push_cast
      ring
    rw [div_pow, div_div, div_mul_eq_mul_div, hpow]
    ring
  have hint : IntegrableOn
      (fun t : ℝ ↦ ((t ^ 2 / 2) ^ k / (k.factorial : ℝ)) * t ^ p * Real.exp (-(x * t)))
      (Ioi 0) := by
    have hc : IntegrableOn
        (fun t : ℝ ↦ (2 ^ k * (k.factorial : ℝ))⁻¹ * (t ^ (a - 1) * Real.exp (-(x * t))))
        (Ioi 0) := hbase_int.const_mul _
    exact hc.congr_fun (fun t ht ↦ (hrew t ht).symm) measurableSet_Ioi
  refine ⟨hint, ?_⟩
  rw [setIntegral_congr_fun measurableSet_Ioi hrew, integral_const_mul, hbase_val,
    one_div, Real.inv_rpow hx.le]
  dsimp [a]
  ring

/-- Explicit all-order remainder bound for the Poincaré asymptotic expansion of `millsRatioOrder`:
for `p > -1`, `N : ℕ`, and `x > 0`, the truncation error after `N` terms is bounded by the
magnitude of the first omitted term `Γ(2N + p + 1) / (2^N * N! * x^{2N + p + 1})`. -/
theorem abs_millsRatioOrder_sub_asymptoticSum_le {p : ℝ} (hp : -1 < p) (N : ℕ)
    {x : ℝ} (hx : 0 < x) :
    |millsRatioOrder p x - millsRatioAsymptoticSum p N x| ≤
      Real.Gamma (2 * (N : ℝ) + p + 1) /
        (2 ^ N * (N.factorial : ℝ) * x ^ (2 * (N : ℝ) + p + 1)) := by
  have hterm := fun k ↦ integral_even_moment_laplace hp k hx
  let termFn : ℕ → ℝ → ℝ := fun k t ↦
    (-1 : ℝ) ^ k * (((t ^ 2 / 2) ^ k / (k.factorial : ℝ)) * t ^ p * Real.exp (-(x * t)))
  have hsum : IntegrableOn (fun t : ℝ ↦ ∑ k ∈ Finset.range N, termFn k t) (Ioi 0) ∧
      (∫ t in Ioi (0 : ℝ), ∑ k ∈ Finset.range N, termFn k t) =
        millsRatioAsymptoticSum p N x := by
    induction N with
    | zero =>
      simp [millsRatioAsymptoticSum_def]
    | succ m ih =>
      have hm_int : IntegrableOn (termFn m) (Ioi 0) :=
        (hterm m).1.const_mul ((-1 : ℝ) ^ m)
      have hfn :
          (fun t : ℝ ↦ ∑ k ∈ Finset.range (m + 1), termFn k t) =
          fun t : ℝ ↦ (∑ k ∈ Finset.range m, termFn k t) + termFn m t :=
        funext fun _ ↦ Finset.sum_range_succ _ m
      refine ⟨hfn ▸ ih.1.add hm_int, ?_⟩
      rw [hfn, integral_add ih.1 hm_int, ih.2]
      dsimp only [termFn]
      rw [integral_const_mul, (hterm m).2, millsRatioAsymptoticSum_def,
        millsRatioAsymptoticSum_def, Finset.sum_range_succ, mul_div_assoc]
  have hdiff_eq :
      millsRatioOrder p x - millsRatioAsymptoticSum p N x =
      ∫ t in Ioi (0 : ℝ), expNegRem N (t ^ 2 / 2) * (t ^ p * Real.exp (-(x * t))) := by
    rw [millsRatioOrder_def, laplaceMoment_def, ← hsum.2,
      ← integral_sub (integrableOn_rpow_mul_exp_neg_sq_div_two_mul_exp hp x) hsum.1]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    simp only [expNegRem, sub_mul, Finset.sum_mul, termFn]
    congr 1
    · rw [show -(t ^ 2 / 2) = -t ^ 2 / 2 by ring]
      ring
    · refine Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hdiff_eq, ← Real.norm_eq_abs, ← (hterm N).2]
  refine MeasureTheory.norm_integral_le_of_norm_le (hterm N).1 ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
  have hpos : 0 ≤ t ^ p * Real.exp (-(x * t)) :=
    mul_nonneg (Real.rpow_nonneg ht.le p) (Real.exp_pos _).le
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hpos, mul_assoc]
  exact mul_le_mul_of_nonneg_right (abs_expNegRem_le N (by positivity)) hpos

/-- All-order `=O[atTop]` Poincaré asymptotic remainder bound for `millsRatioOrder p`. -/
theorem millsRatioOrder_sub_asymptoticSum_isBigO {p : ℝ} (hp : -1 < p) (N : ℕ) :
    (fun x ↦ millsRatioOrder p x - millsRatioAsymptoticSum p N x) =O[atTop]
      (fun x ↦ x ^ (-(2 * (N : ℝ) + p + 1))) := by
  refine IsBigO.of_bound
    (Real.Gamma (2 * (N : ℝ) + p + 1) / (2 ^ N * (N.factorial : ℝ))) ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hx _),
    Real.rpow_neg hx.le]
  refine (abs_millsRatioOrder_sub_asymptoticSum_le hp N hx).trans_eq ?_
  ring

/-- All-order `=o[atTop]` Poincaré asymptotic expansion of `millsRatioOrder p`: for every `N ≥ 1`,
the remainder after `N` terms is `o(x^{-(2(N-1) + p + 1)})` as `x → ∞`. -/
theorem millsRatioOrder_sub_asymptoticSum_isLittleO {p : ℝ} (hp : -1 < p) {N : ℕ} (hN : 1 ≤ N) :
    (fun x ↦ millsRatioOrder p x - millsRatioAsymptoticSum p N x) =o[atTop]
      (fun x ↦ x ^ (-(2 * ((N - 1 : ℕ) : ℝ) + p + 1))) := by
  refine (millsRatioOrder_sub_asymptoticSum_isBigO hp N).trans_isLittleO ?_
  rw [isLittleO_iff_tendsto' (by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx h0
    exact absurd h0 (Real.rpow_pos_of_pos hx _).ne')]
  have hinv : Tendsto (fun x : ℝ ↦ (x ^ 2)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_pow_atTop (by norm_num : 2 ≠ 0))
  refine hinv.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  rw [← Real.rpow_sub hx, ← Real.rpow_natCast, ← Real.rpow_neg hx.le]
  congr 1
  have hcast : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by rw [Nat.cast_sub hN, Nat.cast_one]
  rw [hcast]
  ring

/-- Leading large-`x` asymptotic limit `x ^ (p + 1) * millsRatioOrder p x → Γ(p + 1)` as
`x → ∞` for `p > -1`. -/
theorem tendsto_rpow_mul_millsRatioOrder_atTop {p : ℝ} (hp : -1 < p) :
    Tendsto (fun x : ℝ ↦ x ^ (p + 1) * millsRatioOrder p x) atTop (𝓝 (Real.Gamma (p + 1))) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hinv : Tendsto (fun x : ℝ ↦ (x ^ 2)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_pow_atTop (by norm_num : 2 ≠ 0))
  have hmaj : Tendsto (fun x : ℝ ↦ Real.Gamma (p + 3) / 2 * (x ^ 2)⁻¹) atTop (𝓝 0) := by
    simpa using tendsto_const_nhds.mul hinv
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hmaj
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  have h1 := abs_millsRatioOrder_sub_asymptoticSum_le hp 1 hx
  rw [millsRatioAsymptoticSum_def, Finset.range_one, Finset.sum_singleton] at h1
  simp only [pow_zero, Nat.cast_zero, mul_zero, zero_add, Nat.factorial_zero, Nat.cast_one,
    one_mul, pow_one, Nat.factorial_one] at h1
  have hxp_pos : 0 < x ^ (p + 1) := Real.rpow_pos_of_pos hx (p + 1)
  have hm := mul_le_mul_of_nonneg_left h1 hxp_pos.le
  have hlhs : x ^ (p + 1) * |millsRatioOrder p x - Real.Gamma (p + 1) / x ^ (p + 1)| =
      ‖x ^ (p + 1) * millsRatioOrder p x - Real.Gamma (p + 1)‖ := by
    calc x ^ (p + 1) * |millsRatioOrder p x - Real.Gamma (p + 1) / x ^ (p + 1)|
        = |x ^ (p + 1)| * |millsRatioOrder p x - Real.Gamma (p + 1) / x ^ (p + 1)| := by
            rw [abs_of_pos hxp_pos]
      _ = |x ^ (p + 1) * (millsRatioOrder p x - Real.Gamma (p + 1) / x ^ (p + 1))| :=
            (abs_mul _ _).symm
      _ = ‖x ^ (p + 1) * millsRatioOrder p x - Real.Gamma (p + 1)‖ := by
            rw [Real.norm_eq_abs, mul_sub, mul_div_cancel₀ _ hxp_pos.ne']
  have hrhs : x ^ (p + 1) * (Real.Gamma (2 * 1 + p + 1) / (2 * 1 * x ^ (2 * 1 + p + 1))) =
      Real.Gamma (p + 3) / 2 * (x ^ 2)⁻¹ := by
    have hsplit : x ^ (2 * (1 : ℝ) + p + 1) = x ^ (p + 1) * x ^ 2 := by
      rw [← Real.rpow_natCast x 2, ← Real.rpow_add hx]
      congr 1
      norm_num
      ring
    rw [hsplit, show (2 : ℝ) * 1 + p + 1 = p + 3 by ring]
    field_simp [hxp_pos.ne', (pow_pos hx 2).ne']
  linarith

/-! ### Section 3: Kernel log-concavity, complete monotonicity, and product-ratio bounds -/

/-- For `0 ≤ theta`, the half-Gaussian power kernel `t ↦ t ^ theta * exp (-t^2 / 2)` is strictly
log-concave on `(0, ∞)`. -/
theorem strictLogConcaveOnIoi_rpow_mul_exp_neg_sq_div_two {theta : ℝ} (htheta : 0 ≤ theta) :
    StrictLogConcaveOnIoi (fun t ↦ t ^ theta * Real.exp (-t ^ 2 / 2)) := by
  have hpos : ∀ t > 0, 0 < t ^ theta * Real.exp (-t ^ 2 / 2) :=
    fun t ht ↦ mul_pos (Real.rpow_pos_of_pos ht theta) (Real.exp_pos _)
  have hc : ContinuousOn (Real.log ∘ fun t : ℝ ↦ t ^ theta * Real.exp (-t ^ 2 / 2)) (Ioi 0) :=
    ContinuousOn.log
      ((ContinuousOn.rpow_const continuousOn_id fun _ (ht : 0 < _) ↦ Or.inl ht.ne').mul
        (by fun_prop))
      fun t ht ↦ (hpos t ht).ne'
  refine strictLogConcaveOnIoi_of_deriv2_neg hpos hc fun t ht ↦ ?_
  have hd1 :
      deriv (Real.log ∘ fun u : ℝ ↦ u ^ theta * Real.exp (-u ^ 2 / 2)) =ᶠ[𝓝 t]
      (fun u : ℝ ↦ theta * u⁻¹ - u) := by
    filter_upwards [isOpen_Ioi.mem_nhds ht] with u (hu : 0 < u)
    have hev : (Real.log ∘ fun v : ℝ ↦ v ^ theta * Real.exp (-v ^ 2 / 2)) =ᶠ[𝓝 u]
        (fun v : ℝ ↦ theta * Real.log v - v ^ 2 / 2) := by
      filter_upwards [isOpen_Ioi.mem_nhds hu] with v (hv : 0 < v)
      simp only [Function.comp_apply]
      rw [Real.log_mul (Real.rpow_pos_of_pos hv theta).ne' (Real.exp_pos _).ne',
        Real.log_rpow hv, Real.log_exp]
      ring
    have hdu : HasDerivAt (fun v : ℝ ↦ theta * Real.log v - v ^ 2 / 2)
        (theta * u⁻¹ - u) u := by
      have hsq : HasDerivAt (fun v : ℝ ↦ v ^ 2 / 2) u u :=
        (((hasDerivAt_pow 2 u).div_const 2)).congr_deriv (by ring)
      exact ((Real.hasDerivAt_log hu.ne').const_mul theta |>.sub hsq)
    rw [hev.deriv_eq, hdu.deriv]
  have hdt : HasDerivAt (fun u : ℝ ↦ theta * u⁻¹ - u) (-theta / t ^ 2 - 1) t :=
    (((hasDerivAt_inv ht.ne').const_mul theta).sub (hasDerivAt_id t)).congr_deriv (by ring)
  rw [Function.iterate_succ_apply', Function.iterate_one, hd1.deriv_eq, hdt.deriv]
  have hnonpos : -theta / t ^ 2 ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg t)
  linarith

private lemma log_halfGaussian_midpoint_diff (theta : ℝ) {t : ℝ} (ht : 0 < t) :
    Real.log ((2 * t) ^ theta * Real.exp (-(2 * t) ^ 2 / 2)) -
      (Real.log (t ^ theta * Real.exp (-t ^ 2 / 2)) +
        Real.log ((3 * t) ^ theta * Real.exp (-(3 * t) ^ 2 / 2))) / 2 =
      (theta / 2) * Real.log (4 / 3) + t ^ 2 / 2 := by
  have hlog : ∀ c > 0,
      Real.log ((c * t) ^ theta * Real.exp (-(c * t) ^ 2 / 2)) =
      theta * Real.log c + theta * Real.log t - c ^ 2 * t ^ 2 / 2 := by
    intro c hc
    have hct : 0 < c * t := mul_pos hc ht
    rw [Real.log_mul (Real.rpow_pos_of_pos hct theta).ne' (Real.exp_pos _).ne',
      Real.log_rpow hct, Real.log_mul hc.ne' ht.ne', Real.log_exp]
    ring
  have h1 := hlog 1 zero_lt_one
  simp only [one_mul, Real.log_one, mul_zero, zero_add, one_pow] at h1
  rw [hlog 2 zero_lt_two, h1, hlog 3 (by norm_num)]
  have hl43 : Real.log (4 / 3 : ℝ) = 2 * Real.log 2 - Real.log 3 := by
    rw [Real.log_div (by norm_num) (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
      Real.log_pow, Nat.cast_two]
  rw [hl43]
  ring

/-- `t ↦ t ^ theta * exp (-t^2 / 2)` is log-concave on `(0, ∞)` if and only if `0 ≤ theta`. -/
theorem logConcaveOnIoi_rpow_mul_exp_neg_sq_div_two_iff (theta : ℝ) :
    Convex.LogConcaveOn (Set.Ioi 0) (fun t ↦ t ^ theta * Real.exp (-t ^ 2 / 2)) ↔ 0 ≤ theta := by
  refine ⟨fun hlc ↦ ?_, fun htheta ↦
    (strictLogConcaveOnIoi_rpow_mul_exp_neg_sq_div_two htheta).logConcaveOn⟩
  by_contra hlt
  push Not at hlt
  have hl43 : 0 < Real.log (4 / 3 : ℝ) := Real.log_pos (by norm_num)
  set t : ℝ := Real.sqrt (-theta * Real.log (4 / 3) / 2)
  have ht : 0 < t := Real.sqrt_pos.mpr (by nlinarith)
  have ht_sq : t ^ 2 = -theta * Real.log (4 / 3) / 2 :=
    Real.sq_sqrt (by nlinarith)
  have hconc := hlc.concaveOn_log.2 ht (by positivity : (0 : ℝ) < 3 * t)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [smul_eq_mul] at hconc
  rw [show (1 / 2 : ℝ) * t + 1 / 2 * (3 * t) = 2 * t by ring] at hconc
  have hdiff := log_halfGaussian_midpoint_diff theta ht
  nlinarith

/-- For every real `theta : ℝ`, `t ↦ t ^ theta * exp (-t^2 / 2)` fails to be log-convex on
`(0, ∞)` (log-convexity holds only in the limit `theta → -∞`). -/
theorem not_logConvexOnIoi_rpow_mul_exp_neg_sq_div_two (theta : ℝ) :
    ¬ Convex.LogConvexOn (Set.Ioi 0) (fun t ↦ t ^ theta * Real.exp (-t ^ 2 / 2)) := by
  intro hconv
  have hl43 : 0 < Real.log (4 / 3 : ℝ) := Real.log_pos (by norm_num)
  set t : ℝ := Real.sqrt (|theta| * Real.log (4 / 3) + 1)
  have ht : 0 < t := Real.sqrt_pos.mpr (by positivity)
  have ht_sq : t ^ 2 = |theta| * Real.log (4 / 3) + 1 := Real.sq_sqrt (by positivity)
  have hc := (hconv.convexOn_log (fun u _ ↦
    mul_pos (Real.rpow_pos_of_pos ‹0 < u› theta) (Real.exp_pos _))).2
    ht (by positivity : (0 : ℝ) < 3 * t)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [smul_eq_mul] at hc
  rw [show (1 / 2 : ℝ) * t + 1 / 2 * (3 * t) = 2 * t by ring] at hc
  have hdiff := log_halfGaussian_midpoint_diff theta ht
  have habs : -|theta| ≤ theta := neg_abs_le theta
  nlinarith

/-- Sharpness limit as `x → ∞` for majorized products of `millsRatioOrder`:
`∏ j, R_{p j}(x) / R_{q j}(x) → ∏ j, Γ(p j + 1) / Γ(q j + 1)` whenever `p j, q j > -1` and
`∑ j, p j = ∑ j, q j`. -/
theorem tendsto_prod_millsRatioOrder_div_atTop {n : ℕ} {p q : Fin n → ℝ}
    (hp : ∀ j, -1 < p j) (hq : ∀ j, -1 < q j) (hsum : ∑ j, p j = ∑ j, q j) :
    Tendsto
      (fun x : ℝ ↦ ∏ j, millsRatioOrder (p j) x / millsRatioOrder (q j) x)
      atTop (𝓝 (∏ j, Real.Gamma (p j + 1) / Real.Gamma (q j + 1))) := by
  let g : ℝ → ℝ := fun x ↦
    ∏ j, (x ^ (p j + 1) * millsRatioOrder (p j) x) /
      (x ^ (q j + 1) * millsRatioOrder (q j) x)
  have hg : Tendsto g atTop (𝓝 (∏ j, Real.Gamma (p j + 1) / Real.Gamma (q j + 1))) :=
    tendsto_finsetProd Finset.univ fun j _ ↦
      (tendsto_rpow_mul_millsRatioOrder_atTop (hp j)).div
        (tendsto_rpow_mul_millsRatioOrder_atTop (hq j))
        (Real.Gamma_pos_of_pos (by linarith [hq j])).ne'
  refine hg.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  dsimp only [g]
  have hrpow_eq : (∏ j, x ^ (p j + 1)) = ∏ j, x ^ (q j + 1) := by
    rw [← Real.rpow_sum_of_pos hx, ← Real.rpow_sum_of_pos hx]
    congr 1
    simp [Finset.sum_add_distrib, hsum]
  have hrpow_ne : (∏ j, x ^ (q j + 1)) ≠ 0 :=
    (Finset.prod_pos fun j _ ↦ Real.rpow_pos_of_pos hx _).ne'
  simp only [Finset.prod_div_distrib, Finset.prod_mul_distrib, hrpow_eq]
  rw [mul_div_mul_left _ _ hrpow_ne]

/-- **Complete monotonicity characterization for `millsRatioOrder` products (sharp lower bound)**:
for `n ≥ 2` and `p, q ∈ (-1, ∞)^n` with `StrictAntitoneMajorized p q`,
`x ↦ (∏ j, R_{p j}(x)) - lam * (∏ j, R_{q j}(x))` is completely monotone on `(0, ∞)` if and only
if `lam ≤ ∏ j, Γ(p j + 1) / Γ(q j + 1)`. -/
theorem prop_millsRatioOrder_cm_lower {n : ℕ} (hn : 2 ≤ n) {p q : Fin n → ℝ}
    (hp : ∀ j, -1 < p j) (hq : ∀ j, -1 < q j) (hpq : StrictAntitoneMajorized p q) (lam : ℝ) :
    TauCeti.IsCompletelyMonotoneOnIoi
      (fun x ↦ (∏ j, millsRatioOrder (p j) x) - lam * ∏ j, millsRatioOrder (q j) x) ↔
      lam ≤ ∏ j, Real.Gamma (p j + 1) / Real.Gamma (q j + 1) := by
  have htheta : (0 : ℝ) < 1 + min (p ⟨n - 1, by omega⟩) (q ⟨n - 1, by omega⟩) := by
    have hmin : -1 < min (p ⟨n - 1, by omega⟩) (q ⟨n - 1, by omega⟩) := lt_min (hp _) (hq _)
    linarith
  have hlam0 : lambdaTheta p q 0 = ∏ j, Real.Gamma (p j + 1) / Real.Gamma (q j + 1) := by
    rw [lambdaTheta_def]
    exact Finset.prod_congr rfl fun j _ ↦ by simp only [sub_zero]
  refine ⟨fun hcm ↦ ?_, fun hle ↦ ?_⟩
  · have hlim := tendsto_prod_millsRatioOrder_div_atTop hp hq hpq.1.2.2.2
    refine ge_of_tendsto hlim ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    have hnn := hcm.nonneg hx
    have hq_pos : 0 < ∏ j, millsRatioOrder (q j) x :=
      Finset.prod_pos fun j _ ↦ millsRatioOrder_pos (hq j) x
    rw [Finset.prod_div_distrib, le_div_iff₀ hq_pos]
    linarith
  · have hcm0 := (theorem1_strictLogConcave_pos (f := fun t ↦ Real.exp (-t ^ 2 / 2))
      (fun _ _ ↦ Real.exp_pos _) (convex_Ioi (-1))
      (fun _ hr x _ ↦ integrableOn_rpow_mul_exp_neg_sq_div_two_mul_exp hr x)
      hn hp hq hpq htheta
      (strictLogConcaveOnIoi_rpow_mul_exp_neg_sq_div_two le_rfl)).1
    have hprod_cm : TauCeti.IsCompletelyMonotoneOnIoi (fun x ↦ ∏ j, millsRatioOrder (q j) x) :=
      TauCeti.IsCompletelyMonotoneOnIoi.prod fun j _ ↦ millsRatioOrder_cm_Ioi (hq j)
    refine (hcm0.add (hprod_cm.smul (sub_nonneg.mpr hle))).congr fun x _ ↦ ?_
    dsimp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [mathcalD_def, hlam0]
    simp only [← millsRatioOrder_def]
    ring

/-- **Complete monotonicity for `millsRatioOrder` products (`1 ≤ lam` upper regime)**:
for `n ≥ 2` and `p, q ∈ (-1, ∞)^n` with `StrictAntitoneMajorized p q`, if `1 ≤ lam`, then
`x ↦ -((∏ j, R_{p j}(x)) - lam * (∏ j, R_{q j}(x)))` is completely monotone on `(0, ∞)`. -/
theorem prop_millsRatioOrder_cm_upper {n : ℕ} (hn : 2 ≤ n) {p q : Fin n → ℝ}
    (hp : ∀ j, -1 < p j) (hq : ∀ j, -1 < q j) (hpq : StrictAntitoneMajorized p q)
    {lam : ℝ} (hlam : 1 ≤ lam) :
    TauCeti.IsCompletelyMonotoneOnIoi
      (fun x ↦ -((∏ j, millsRatioOrder (p j) x) - lam * ∏ j, millsRatioOrder (q j) x)) := by
  have hcm1 := (remark_T1_one_neg (f := fun t ↦ Real.exp (-t ^ 2 / 2))
    (fun _ _ ↦ Real.exp_pos _) (convex_Ioi (-1))
    (fun _ hr x _ ↦ integrableOn_rpow_mul_exp_neg_sq_div_two_mul_exp hr x)
    hn hp hq hpq).1
  have hprod_cm : TauCeti.IsCompletelyMonotoneOnIoi (fun x ↦ ∏ j, millsRatioOrder (q j) x) :=
    TauCeti.IsCompletelyMonotoneOnIoi.prod fun j _ ↦ millsRatioOrder_cm_Ioi (hq j)
  refine (hcm1.add (hprod_cm.smul (sub_nonneg.mpr hlam))).congr fun x _ ↦ ?_
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mathcalD_def, ← millsRatioOrder_def]
  ring

/-- **Sharp double inequality for majorized `millsRatioOrder` products**:
for `n ≥ 2`, `p, q ∈ (-1, ∞)^n` with `StrictAntitoneMajorized p q`, and `x > 0`,
`(∏ j, Γ(p j + 1) / Γ(q j + 1)) < (∏ j, R_{p j}(x)) / (∏ j, R_{q j}(x)) < 1`. -/
theorem prop_millsRatioOrder_ratio_bounds {n : ℕ} (hn : 2 ≤ n) {p q : Fin n → ℝ}
    (hp : ∀ j, -1 < p j) (hq : ∀ j, -1 < q j) (hpq : StrictAntitoneMajorized p q)
    {x : ℝ} (hx : 0 < x) :
    (∏ j, Real.Gamma (p j + 1) / Real.Gamma (q j + 1)) <
        (∏ j, millsRatioOrder (p j) x) / (∏ j, millsRatioOrder (q j) x) ∧
      (∏ j, millsRatioOrder (p j) x) / (∏ j, millsRatioOrder (q j) x) < 1 := by
  have htheta : (0 : ℝ) < 1 + min (p ⟨n - 1, by omega⟩) (q ⟨n - 1, by omega⟩) := by
    have hmin : -1 < min (p ⟨n - 1, by omega⟩) (q ⟨n - 1, by omega⟩) := lt_min (hp _) (hq _)
    linarith
  have hpos0 := (theorem1_strictLogConcave_pos (f := fun t ↦ Real.exp (-t ^ 2 / 2))
    (fun _ _ ↦ Real.exp_pos _) (convex_Ioi (-1))
    (fun _ hr y _ ↦ integrableOn_rpow_mul_exp_neg_sq_div_two_mul_exp hr y)
    hn hp hq hpq htheta
    (strictLogConcaveOnIoi_rpow_mul_exp_neg_sq_div_two le_rfl)).2 x hx
  have hneg1 := (remark_T1_one_neg (f := fun t ↦ Real.exp (-t ^ 2 / 2))
    (fun _ _ ↦ Real.exp_pos _) (convex_Ioi (-1))
    (fun _ hr y _ ↦ integrableOn_rpow_mul_exp_neg_sq_div_two_mul_exp hr y)
    hn hp hq hpq).2 x hx
  have hq_pos : 0 < ∏ j, millsRatioOrder (q j) x :=
    Finset.prod_pos fun j _ ↦ millsRatioOrder_pos (hq j) x
  have hlam0 : lambdaTheta p q 0 = ∏ j, Real.Gamma (p j + 1) / Real.Gamma (q j + 1) := by
    rw [lambdaTheta_def]
    exact Finset.prod_congr rfl fun _ _ ↦ by simp only [sub_zero]
  rw [mathcalD_def, hlam0] at hpos0
  rw [mathcalD_def, one_mul] at hneg1
  simp only [← millsRatioOrder_def] at hpos0 hneg1
  exact ⟨(lt_div_iff₀ hq_pos).mpr (by linarith), (div_lt_one hq_pos).mpr (by linarith)⟩

/-- **Baricz's Turán-type double inequality for integer-order Mills ratios**:
for `1 ≤ n` and `x > 0`,
`n / (n + 1) < R_n(x)^2 / (R_{n+1}(x) * R_{n-1}(x)) < 1`. -/
theorem millsRatioOrder_baricz_bounds {n : ℕ} (hn : 1 ≤ n) {x : ℝ} (hx : 0 < x) :
    (n : ℝ) / (n + 1 : ℝ) <
        millsRatioOrder n x ^ 2 /
          (millsRatioOrder (n + 1 : ℝ) x * millsRatioOrder ((n - 1 : ℕ) : ℝ) x) ∧
      millsRatioOrder n x ^ 2 /
          (millsRatioOrder (n + 1 : ℝ) x * millsRatioOrder ((n - 1 : ℕ) : ℝ) x) < 1 := by
  set pv : Fin 2 → ℝ := ![(n : ℝ), (n : ℝ)]
  set qv : Fin 2 → ℝ := ![(n : ℝ) + 1, ((n - 1 : ℕ) : ℝ)]
  have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by rw [Nat.cast_sub hn, Nat.cast_one]
  have hpv : ∀ j, -1 < pv j := by
    intro j
    fin_cases j
    · simp only [pv, Fin.zero_eta, Matrix.cons_val_zero]; linarith [Nat.cast_nonneg (α := ℝ) n]
    · simp only [pv, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      linarith [Nat.cast_nonneg (α := ℝ) n]
  have hqv : ∀ j, -1 < qv j := by
    intro j
    fin_cases j
    · simp only [qv, Fin.zero_eta, Matrix.cons_val_zero]; linarith [Nat.cast_nonneg (α := ℝ) n]
    · simp only [qv, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      linarith [Nat.cast_nonneg (α := ℝ) (n - 1)]
  have hpq : StrictAntitoneMajorized pv qv := by
    refine ⟨antitoneMajorized_fin2_iff.mpr ?_, fun h ↦ ?_⟩
    · simp only [pv, qv, Matrix.cons_val_zero, Matrix.cons_val_one, hcast]
      exact ⟨by linarith, le_rfl, by linarith, by ring⟩
    · have h0 := congr_fun h 0
      simp only [pv, qv, Matrix.cons_val_zero] at h0
      linarith
  obtain ⟨hl, hu⟩ := prop_millsRatioOrder_ratio_bounds le_rfl hpv hqv hpq hx
  simp only [Fin.prod_univ_two, pv, qv, Matrix.cons_val_zero, Matrix.cons_val_one, ← sq] at hl hu
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by linarith
  have hg_pos : 0 < Real.Gamma (n : ℝ) := Real.Gamma_pos_of_pos hn_pos
  have hgamma_eq :
      Real.Gamma ((n : ℝ) + 1) / Real.Gamma ((n : ℝ) + 1 + 1) *
        (Real.Gamma ((n : ℝ) + 1) / Real.Gamma (((n - 1 : ℕ) : ℝ) + 1)) =
      (n : ℝ) / ((n : ℝ) + 1) := by
    rw [hcast, show (n : ℝ) - 1 + 1 = (n : ℝ) by ring,
      Real.Gamma_add_one hn1_pos.ne', Real.Gamma_add_one hn_pos.ne']
    field_simp [hn_pos.ne', hn1_pos.ne', hg_pos.ne']
  rw [hgamma_eq] at hl
  exact ⟨hl, hu⟩

/-! ### Section 4: Parameter log-convexity, Yang–Tian bounds, and half-Gamma conjecture -/

/-- Continuity of `p ↦ millsRatioOrder p x` on `(-1, ∞)` for fixed `x : ℝ`. -/
theorem continuousOn_millsRatioOrder (x : ℝ) :
    ContinuousOn (fun p : ℝ ↦ millsRatioOrder p x) (Ioi (-1)) := by
  intro p₀ (hp₀ : -1 < p₀)
  refine ContinuousAt.continuousWithinAt ?_
  set δ : ℝ := (p₀ + 1) / 2
  have hδ : 0 < δ := by dsimp [δ]; linarith
  set r₀ : ℝ := p₀ - δ
  set r₁ : ℝ := p₀ + δ
  have hr₀ : -1 < r₀ := by dsimp [r₀, δ]; linarith
  have hr₁ : -1 < r₁ := by dsimp [r₁, δ]; linarith
  let bound : ℝ → ℝ := fun t ↦
    t ^ r₀ * Real.exp (-t ^ 2 / 2) * Real.exp (-(x * t)) +
      t ^ r₁ * Real.exp (-t ^ 2 / 2) * Real.exp (-(x * t))
  have hbound_int : IntegrableOn bound (Ioi 0) :=
    (integrableOn_rpow_mul_exp_neg_sq_div_two_mul_exp hr₀ x).add
      (integrableOn_rpow_mul_exp_neg_sq_div_two_mul_exp hr₁ x)
  have hEq : (fun p : ℝ ↦ millsRatioOrder p x) =
      fun p : ℝ ↦ ∫ t in Ioi (0 : ℝ), t ^ p * Real.exp (-t ^ 2 / 2) * Real.exp (-(x * t)) :=
    funext fun p ↦ (millsRatioOrder_def p x).trans (laplaceMoment_def _ p x)
  rw [hEq]
  refine MeasureTheory.continuousAt_of_dominated (bound := bound) ?_ ?_ hbound_int ?_
  · refine Eventually.of_forall fun p ↦ ?_
    refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
    exact ((ContinuousOn.rpow_const continuousOn_id fun _ (ht : 0 < _) ↦ Or.inl ht.ne').mul
      (by fun_prop)).mul (by fun_prop)
  · filter_upwards [Ioo_mem_nhds (show r₀ < p₀ by dsimp [r₀]; linarith)
      (show p₀ < r₁ by dsimp [r₁]; linarith)] with p hp
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
    have hexp_nn : 0 ≤ Real.exp (-t ^ 2 / 2) * Real.exp (-(x * t)) :=
      mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le
    have hnn : 0 ≤ t ^ p * Real.exp (-t ^ 2 / 2) * Real.exp (-(x * t)) :=
      mul_nonneg (mul_nonneg (Real.rpow_nonneg ht.le p) (Real.exp_pos _).le) (Real.exp_pos _).le
    rw [Real.norm_eq_abs, abs_of_nonneg hnn]
    dsimp only [bound]
    have hr0_nn : 0 ≤ t ^ r₀ * Real.exp (-t ^ 2 / 2) * Real.exp (-(x * t)) :=
      mul_nonneg (mul_nonneg (Real.rpow_nonneg ht.le r₀) (Real.exp_pos _).le) (Real.exp_pos _).le
    have hr1_nn : 0 ≤ t ^ r₁ * Real.exp (-t ^ 2 / 2) * Real.exp (-(x * t)) :=
      mul_nonneg (mul_nonneg (Real.rpow_nonneg ht.le r₁) (Real.exp_pos _).le) (Real.exp_pos _).le
    rcases le_or_gt t 1 with ht1 | ht1
    · have hm := mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow_of_exponent_ge ht ht1 hp.1.le) hexp_nn
      linarith
    · have hm := mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow_of_exponent_le ht1.le hp.2.le) hexp_nn
      linarith
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
    exact (((Real.continuous_const_rpow ht.ne').mul continuous_const).mul
      continuous_const).continuousAt

private lemma strictAntitoneMajorized_midpoint_pair {p₁ p₂ : ℝ} (hne : p₁ ≠ p₂) :
    StrictAntitoneMajorized ![(p₁ + p₂) / 2, (p₁ + p₂) / 2] ![max p₁ p₂, min p₁ p₂] := by
  refine ⟨antitoneMajorized_fin2_iff.mpr ?_, fun h ↦ ?_⟩
  · simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · rw [max_eq_right hlt.le, min_eq_left hlt.le]
      exact ⟨by linarith, le_rfl, by linarith, by ring⟩
    · rw [max_eq_left hgt.le, min_eq_right hgt.le]
      exact ⟨by linarith, le_rfl, by linarith, by ring⟩
  · have h0 := congr_fun h 0
    simp only [Matrix.cons_val_zero] at h0
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · rw [max_eq_right hlt.le] at h0; linarith
    · rw [max_eq_left hgt.le] at h0; linarith

private lemma prod_max_min_pair (g : ℝ → ℝ) (p₁ p₂ : ℝ) :
    (∏ j : Fin 2, g (![max p₁ p₂, min p₁ p₂] j)) = g p₁ * g p₂ := by
  rw [Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  rcases le_total p₁ p₂ with hle | hle
  · rw [max_eq_right hle, min_eq_left hle, mul_comm]
  · rw [max_eq_left hle, min_eq_right hle]

/-- For fixed `x > 0`, `p ↦ millsRatioOrder p x` is strictly log-convex on `(-1, ∞)`. -/
theorem strictLogConvexOnSet_millsRatioOrder {x : ℝ} (hx : 0 < x) :
    StrictLogConvexOnSet (Ioi (-1)) (fun p ↦ millsRatioOrder p x) := by
  refine strictLogConvexOnSet_of_midpoint (convex_Ioi (-1))
    (fun p (hp : -1 < p) ↦ millsRatioOrder_pos hp x)
    (continuousOn_millsRatioOrder x)
    fun p₁ (hp₁ : -1 < p₁) p₂ (hp₂ : -1 < p₂) hne ↦ ?_
  set pv : Fin 2 → ℝ := ![(p₁ + p₂) / 2, (p₁ + p₂) / 2]
  set qv : Fin 2 → ℝ := ![max p₁ p₂, min p₁ p₂]
  have hm : -1 < (p₁ + p₂) / 2 := by linarith
  have hpv : ∀ j, -1 < pv j := fun j ↦ by fin_cases j <;> exact hm
  have hqv : ∀ j, -1 < qv j := fun j ↦ by fin_cases j <;> simp [qv, hp₁, hp₂]
  have hu := (prop_millsRatioOrder_ratio_bounds le_rfl hpv hqv
    (strictAntitoneMajorized_midpoint_pair hne) hx).2
  have hq_pos : 0 < ∏ j, millsRatioOrder (qv j) x :=
    Finset.prod_pos fun j _ ↦ millsRatioOrder_pos (hqv j) x
  rw [div_lt_one hq_pos, prod_max_min_pair (fun r ↦ millsRatioOrder r x) p₁ p₂,
    Fin.prod_univ_two] at hu
  simpa [pv, sq] using hu

/-- For fixed `x > 0`, `p ↦ millsRatioOrder p x / Γ(p + 1)` is strictly log-concave on `(-1, ∞)`.
-/
theorem strictLogConcaveOnSet_millsRatioOrder_div_gamma {x : ℝ} (hx : 0 < x) :
    StrictLogConcaveOnSet (Ioi (-1)) (fun p ↦ millsRatioOrder p x / Real.Gamma (p + 1)) := by
  set g : ℝ → ℝ := fun p ↦ millsRatioOrder p x / Real.Gamma (p + 1)
  have hg_pos : ∀ p ∈ Ioi (-1 : ℝ), 0 < g p := fun p (hp : -1 < p) ↦
    div_pos (millsRatioOrder_pos hp x) (Real.Gamma_pos_of_pos (by linarith))
  have hg_cont : ContinuousOn g (Ioi (-1)) := by
    have hinv : Continuous (fun p : ℝ ↦ (Real.Gamma (p + 1))⁻¹) :=
      Real.continuous_inv_Gamma.comp (continuous_id.add continuous_const)
    exact ((continuousOn_millsRatioOrder x).mul hinv.continuousOn).congr fun p _ ↦ by
      simp [g, div_eq_mul_inv]
  refine strictLogConcaveOnSet_of_midpoint (convex_Ioi (-1)) hg_pos hg_cont
    fun p₁ (hp₁ : -1 < p₁) p₂ (hp₂ : -1 < p₂) hne ↦ ?_
  set pv : Fin 2 → ℝ := ![(p₁ + p₂) / 2, (p₁ + p₂) / 2]
  set qv : Fin 2 → ℝ := ![max p₁ p₂, min p₁ p₂]
  have hm : -1 < (p₁ + p₂) / 2 := by linarith
  have hpv : ∀ j, -1 < pv j := fun j ↦ by fin_cases j <;> exact hm
  have hqv : ∀ j, -1 < qv j := fun j ↦ by fin_cases j <;> simp [qv, hp₁, hp₂]
  have hl := (prop_millsRatioOrder_ratio_bounds le_rfl hpv hqv
    (strictAntitoneMajorized_midpoint_pair hne) hx).1
  have hq_pos : 0 < ∏ j, millsRatioOrder (qv j) x :=
    Finset.prod_pos fun j _ ↦ millsRatioOrder_pos (hqv j) x
  rw [lt_div_iff₀ hq_pos] at hl
  have hgp_pos : 0 < ∏ j, Real.Gamma (pv j + 1) :=
    Finset.prod_pos fun j _ ↦ Real.Gamma_pos_of_pos (by linarith [hpv j])
  have hl' := mul_lt_mul_of_pos_right hl (inv_pos.mpr hgp_pos)
  have hlhs :
      (∏ j, Real.Gamma (pv j + 1) / Real.Gamma (qv j + 1)) *
        (∏ j, millsRatioOrder (qv j) x) * (∏ j, Real.Gamma (pv j + 1))⁻¹ =
      ∏ j, g (qv j) := by
    dsimp only [g]
    rw [← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    have hpj : Real.Gamma (pv j + 1) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith [hpv j])).ne'
    field_simp [hpj]
  have hrhs :
      (∏ j, millsRatioOrder (pv j) x) * (∏ j, Real.Gamma (pv j + 1))⁻¹ = ∏ j, g (pv j) := by
    dsimp only [g]
    rw [← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun _ _ ↦ (div_eq_mul_inv _ _).symm
  rw [hlhs, hrhs, prod_max_min_pair g p₁ p₂, Fin.prod_univ_two] at hl'
  simpa [pv, sq] using hl'

private lemma millsRatioOrder_eq_half_laplaceMoment_sqrt (p x : ℝ) :
    millsRatioOrder p x =
      (1 / 2 : ℝ) *
        laplaceMoment (fun u ↦ Real.exp (-x * Real.sqrt u)) ((p - 1) / 2) (1 / 2) := by
  let G : ℝ → ℝ := fun u ↦
    (1 / 2 : ℝ) * (u ^ ((p - 1) / 2) * Real.exp (-x * Real.sqrt u) * Real.exp (-(1 / 2 * u)))
  have hsub := MeasureTheory.integral_comp_rpow_Ioi_of_pos (g := G) (p := 2) zero_lt_two
  have hcongr :
      (∫ t in Ioi (0 : ℝ), (2 * t ^ ((2 : ℝ) - 1)) • G (t ^ (2 : ℝ))) =
      millsRatioOrder p x := by
    rw [millsRatioOrder_def, laplaceMoment_def]
    refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
    dsimp only [G, smul_eq_mul]
    have hsq : t ^ (2 : ℝ) = t ^ 2 := Real.rpow_two t
    have hrpow : t ^ ((2 : ℝ) - 1) * (t ^ (2 : ℝ)) ^ ((p - 1) / 2) = t ^ p := by
      rw [← Real.rpow_mul ht.le, ← Real.rpow_add ht]
      congr 1
      ring
    have hsqrt : Real.sqrt (t ^ (2 : ℝ)) = t := by
      rw [hsq, Real.sqrt_sq ht.le]
    rw [hsqrt, show -(1 / 2 * t ^ (2 : ℝ)) = -t ^ 2 / 2 by rw [hsq]; ring,
      show -x * t = -(x * t) by ring]
    calc 2 * t ^ ((2 : ℝ) - 1) *
          (1 / 2 * ((t ^ (2 : ℝ)) ^ ((p - 1) / 2) * Real.exp (-(x * t)) * Real.exp (-t ^ 2 / 2)))
        = (t ^ ((2 : ℝ) - 1) * (t ^ (2 : ℝ)) ^ ((p - 1) / 2)) *
            Real.exp (-t ^ 2 / 2) * Real.exp (-(x * t)) := by ring
      _ = t ^ p * Real.exp (-t ^ 2 / 2) * Real.exp (-(x * t)) := by rw [hrpow]
  rw [← hcongr, hsub, laplaceMoment_def, ← integral_const_mul]

private lemma integrableOn_rpow_mul_exp_neg_mul_sqrt {q x y : ℝ} (hq : -1 < q)
    (hx : 0 < x) (hy : 0 < y) :
    IntegrableOn
      (fun u : ℝ ↦ u ^ q * Real.exp (-x * Real.sqrt u) * Real.exp (-(y * u))) (Ioi 0) := by
  have hdom := TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi (a := q + 1) (r := y)
    (by linarith) hy
  have hcont : ContinuousOn
      (fun u : ℝ ↦ u ^ q * Real.exp (-x * Real.sqrt u) * Real.exp (-(y * u))) (Ioi 0) :=
    ((ContinuousOn.rpow_const continuousOn_id fun _ (hu : 0 < _) ↦ Or.inl hu.ne').mul
      (by fun_prop)).mul (by fun_prop)
  refine hdom.mono' (hcont.aestronglyMeasurable measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 0 < u)
  have hnn : 0 ≤ u ^ q * Real.exp (-x * Real.sqrt u) * Real.exp (-(y * u)) :=
    mul_nonneg (mul_nonneg (Real.rpow_nonneg hu.le q) (Real.exp_pos _).le) (Real.exp_pos _).le
  rw [Real.norm_eq_abs, abs_of_nonneg hnn, add_sub_cancel_right]
  have hexp_le : Real.exp (-x * Real.sqrt u) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith [Real.sqrt_nonneg u])
  calc u ^ q * Real.exp (-x * Real.sqrt u) * Real.exp (-(y * u))
      ≤ u ^ q * 1 * Real.exp (-(y * u)) := by gcongr
    _ = u ^ q * Real.exp (-(y * u)) := by ring

private lemma strictLogConvexOnIoi_exp_neg_mul_sqrt {x : ℝ} (hx : 0 < x) :
    StrictLogConvexOnIoi (fun u ↦ u ^ (0 : ℝ) * Real.exp (-x * Real.sqrt u)) := by
  have hpos : ∀ u > 0, 0 < u ^ (0 : ℝ) * Real.exp (-x * Real.sqrt u) :=
    fun u _ ↦ by rw [Real.rpow_zero, one_mul]; exact Real.exp_pos _
  have hc : ContinuousOn
      (Real.log ∘ fun u : ℝ ↦ u ^ (0 : ℝ) * Real.exp (-x * Real.sqrt u)) (Ioi 0) :=
    ContinuousOn.log (by fun_prop) fun u hu ↦ (hpos u hu).ne'
  refine strictLogConvexOnIoi_of_deriv2_pos hpos hc fun u hu ↦ ?_
  have hd1 :
      deriv (Real.log ∘ fun v : ℝ ↦ v ^ (0 : ℝ) * Real.exp (-x * Real.sqrt v)) =ᶠ[𝓝 u]
      (fun v : ℝ ↦ (-x / 2) * v ^ (-1 / 2 : ℝ)) := by
    filter_upwards [isOpen_Ioi.mem_nhds hu] with v (hv : 0 < v)
    have hev : (Real.log ∘ fun w : ℝ ↦ w ^ (0 : ℝ) * Real.exp (-x * Real.sqrt w)) =ᶠ[𝓝 v]
        (fun w : ℝ ↦ -x * w ^ (1 / 2 : ℝ)) := by
      filter_upwards [isOpen_Ioi.mem_nhds hv] with w _
      simp only [Function.comp_apply, Real.rpow_zero, one_mul, Real.log_exp, Real.sqrt_eq_rpow]
    have hdv : HasDerivAt (fun w : ℝ ↦ -x * w ^ (1 / 2 : ℝ))
        ((-x / 2) * v ^ (-1 / 2 : ℝ)) v :=
      ((Real.hasDerivAt_rpow_const (p := 1 / 2) (Or.inl hv.ne')).const_mul (-x)).congr_deriv
        (by norm_num; ring)
    rw [hev.deriv_eq, hdv.deriv]
  have hdu : HasDerivAt (fun v : ℝ ↦ (-x / 2) * v ^ (-1 / 2 : ℝ))
      ((x / 4) * u ^ (-3 / 2 : ℝ)) u :=
    ((Real.hasDerivAt_rpow_const (p := -1 / 2) (Or.inl hu.ne')).const_mul (-x / 2)).congr_deriv
      (by norm_num; ring)
  rw [Function.iterate_succ_apply', Function.iterate_one, hd1.deriv_eq, hdu.deriv]
  exact mul_pos (by linarith) (Real.rpow_pos_of_pos hu _)

/-- **Resolution of the half-Gamma log-convexity conjecture**:
for fixed `x > 0`, `p ↦ millsRatioOrder p x / Γ(p / 2 + 1 / 2)` is strictly log-convex on
`(-1, ∞)`. -/
theorem strictLogConvexOnSet_millsRatioOrder_div_gamma_half {x : ℝ} (hx : 0 < x) :
    StrictLogConvexOnSet (Ioi (-1))
      (fun p ↦ millsRatioOrder p x / Real.Gamma (p / 2 + 1 / 2)) := by
  set g : ℝ → ℝ := fun p ↦ millsRatioOrder p x / Real.Gamma (p / 2 + 1 / 2)
  have hg_pos : ∀ p ∈ Ioi (-1 : ℝ), 0 < g p := fun p (hp : -1 < p) ↦
    div_pos (millsRatioOrder_pos hp x) (Real.Gamma_pos_of_pos (by linarith))
  have hg_cont : ContinuousOn g (Ioi (-1)) := by
    have hinv : Continuous (fun p : ℝ ↦ (Real.Gamma (p / 2 + 1 / 2))⁻¹) :=
      Real.continuous_inv_Gamma.comp (by fun_prop)
    exact ((continuousOn_millsRatioOrder x).mul hinv.continuousOn).congr fun p _ ↦ by
      simp [g, div_eq_mul_inv]
  refine strictLogConvexOnSet_of_midpoint (convex_Ioi (-1)) hg_pos hg_cont
    fun p₁ (hp₁ : -1 < p₁) p₂ (hp₂ : -1 < p₂) hne ↦ ?_
  set q₁ : ℝ := (p₁ - 1) / 2
  set q₂ : ℝ := (p₂ - 1) / 2
  have hq₁ : -1 < q₁ := by dsimp [q₁]; linarith
  have hq₂ : -1 < q₂ := by dsimp [q₂]; linarith
  have hq_ne : q₁ ≠ q₂ := fun h ↦ hne (by dsimp [q₁, q₂] at h; linarith)
  set pv : Fin 2 → ℝ := ![(q₁ + q₂) / 2, (q₁ + q₂) / 2]
  set qv : Fin 2 → ℝ := ![max q₁ q₂, min q₁ q₂]
  have hmq : -1 < (q₁ + q₂) / 2 := by linarith
  have hpv : ∀ j, -1 < pv j := fun j ↦ by fin_cases j <;> exact hmq
  have hqv : ∀ j, -1 < qv j := fun j ↦ by fin_cases j <;> simp [qv, hq₁, hq₂]
  have htheta : (0 : ℝ) < 1 + min (pv ⟨1, by omega⟩) (qv ⟨1, by omega⟩) := by
    have hmin : -1 < min (pv ⟨1, by omega⟩) (qv ⟨1, by omega⟩) := lt_min (hpv _) (hqv _)
    linarith
  let k : ℝ → ℝ := fun u ↦ Real.exp (-x * Real.sqrt u)
  have hneg := (theorem1_strictLogConvex_neg (f := k)
    (fun _ _ ↦ Real.exp_pos _) (convex_Ioi (-1))
    (fun _ hr _ hy ↦ integrableOn_rpow_mul_exp_neg_mul_sqrt hr hx hy)
    le_rfl hpv hqv (strictAntitoneMajorized_midpoint_pair hq_ne) htheta
    (strictLogConvexOnIoi_exp_neg_mul_sqrt hx)).2 (1 / 2) (by norm_num)
  rw [mathcalD_def, lambdaTheta_def] at hneg
  have hmom_eq : ∀ r : ℝ,
      laplaceMoment k r (1 / 2) = 2 * millsRatioOrder (2 * r + 1) x := by
    intro r
    have h := millsRatioOrder_eq_half_laplaceMoment_sqrt (2 * r + 1) x
    rw [show (2 * r + 1 - 1) / 2 = r by ring] at h
    linarith
  have hgp_pos : 0 < ∏ j, Real.Gamma (pv j - 0 + 1) :=
    Finset.prod_pos fun j _ ↦ Real.Gamma_pos_of_pos (by linarith [hpv j])
  have hmul := mul_lt_mul_of_pos_left hneg
    (mul_pos (by norm_num : (0 : ℝ) < 1 / 4) (inv_pos.mpr hgp_pos))
  rw [mul_zero] at hmul
  have hterm_eq :
      (1 / 4 * (∏ j, Real.Gamma (pv j - 0 + 1))⁻¹) *
        ((∏ j, laplaceMoment k (pv j) (1 / 2)) -
          (∏ j, Real.Gamma (pv j - 0 + 1) / Real.Gamma (qv j - 0 + 1)) *
            (∏ j, laplaceMoment k (qv j) (1 / 2))) =
      g ((p₁ + p₂) / 2) ^ 2 - g p₁ * g p₂ := by
    simp only [hmom_eq, Fin.prod_univ_two, pv, qv, Matrix.cons_val_zero, Matrix.cons_val_one,
      sub_zero]
    have hm_arg : 2 * ((q₁ + q₂) / 2) + 1 = (p₁ + p₂) / 2 := by dsimp [q₁, q₂]; ring
    have hm_gam : (q₁ + q₂) / 2 + 1 = ((p₁ + p₂) / 2) / 2 + 1 / 2 := by dsimp [q₁, q₂]; ring
    have hpair :
        (Real.Gamma (max q₁ q₂ + 1))⁻¹ * (Real.Gamma (min q₁ q₂ + 1))⁻¹ *
          (2 * millsRatioOrder (2 * max q₁ q₂ + 1) x *
            (2 * millsRatioOrder (2 * min q₁ q₂ + 1) x)) =
        4 * (g p₁ * g p₂) := by
      rcases le_total q₁ q₂ with hle | hle
      · rw [max_eq_right hle, min_eq_left hle]
        dsimp only [g, q₁, q₂]
        rw [show 2 * ((p₂ - 1) / 2) + 1 = p₂ by ring,
          show 2 * ((p₁ - 1) / 2) + 1 = p₁ by ring,
          show (p₂ - 1) / 2 + 1 = p₂ / 2 + 1 / 2 by ring,
          show (p₁ - 1) / 2 + 1 = p₁ / 2 + 1 / 2 by ring]
        ring
      · rw [max_eq_left hle, min_eq_right hle]
        dsimp only [g, q₁, q₂]
        rw [show 2 * ((p₁ - 1) / 2) + 1 = p₁ by ring,
          show 2 * ((p₂ - 1) / 2) + 1 = p₂ by ring,
          show (p₁ - 1) / 2 + 1 = p₁ / 2 + 1 / 2 by ring,
          show (p₂ - 1) / 2 + 1 = p₂ / 2 + 1 / 2 by ring]
        ring
    have hgm_ne : Real.Gamma (((p₁ + p₂) / 2) / 2 + 1 / 2) ≠ 0 :=
      (Real.Gamma_pos_of_pos (by linarith)).ne'
    rw [hm_arg, hm_gam]
    have hprod_rhs :
        (Real.Gamma (((p₁ + p₂) / 2) / 2 + 1 / 2) / Real.Gamma (max q₁ q₂ + 1) *
          (Real.Gamma (((p₁ + p₂) / 2) / 2 + 1 / 2) / Real.Gamma (min q₁ q₂ + 1))) *
          (2 * millsRatioOrder (2 * max q₁ q₂ + 1) x *
            (2 * millsRatioOrder (2 * min q₁ q₂ + 1) x)) =
        Real.Gamma (((p₁ + p₂) / 2) / 2 + 1 / 2) ^ 2 *
          ((Real.Gamma (max q₁ q₂ + 1))⁻¹ * (Real.Gamma (min q₁ q₂ + 1))⁻¹ *
            (2 * millsRatioOrder (2 * max q₁ q₂ + 1) x *
              (2 * millsRatioOrder (2 * min q₁ q₂ + 1) x))) := by
      ring
    rw [hprod_rhs, hpair, ← sq (Real.Gamma (((p₁ + p₂) / 2) / 2 + 1 / 2))]
    have hg_mid : g ((p₁ + p₂) / 2) ^ 2 =
        millsRatioOrder ((p₁ + p₂) / 2) x ^ 2 *
          (Real.Gamma (((p₁ + p₂) / 2) / 2 + 1 / 2) ^ 2)⁻¹ := by
      dsimp only [g]
      rw [div_pow, div_eq_mul_inv]
    rw [hg_mid]
    calc (1 / 4 * (Real.Gamma (((p₁ + p₂) / 2) / 2 + 1 / 2) ^ 2)⁻¹) *
            (2 * millsRatioOrder ((p₁ + p₂) / 2) x * (2 * millsRatioOrder ((p₁ + p₂) / 2) x) -
              Real.Gamma (((p₁ + p₂) / 2) / 2 + 1 / 2) ^ 2 * (4 * (g p₁ * g p₂)))
        = millsRatioOrder ((p₁ + p₂) / 2) x ^ 2 *
            (Real.Gamma (((p₁ + p₂) / 2) / 2 + 1 / 2) ^ 2)⁻¹ -
          ((Real.Gamma (((p₁ + p₂) / 2) / 2 + 1 / 2) ^ 2)⁻¹ *
            Real.Gamma (((p₁ + p₂) / 2) / 2 + 1 / 2) ^ 2) * (g p₁ * g p₂) := by ring
      _ = millsRatioOrder ((p₁ + p₂) / 2) x ^ 2 *
            (Real.Gamma (((p₁ + p₂) / 2) / 2 + 1 / 2) ^ 2)⁻¹ - g p₁ * g p₂ := by
          rw [inv_mul_cancel₀ (pow_ne_zero 2 hgm_ne), one_mul]
  linarith

/-- **Yang–Tian double inequality for integer-order Mills ratios**:
for `1 ≤ n` and `x > 0`,
`Γ(n/2) * Γ(n/2 + 1) / Γ(n/2 + 1/2)^2 < R_{n-1}(x) * R_{n+1}(x) / R_n(x)^2 < (n + 1) / n`. -/
theorem millsRatioOrder_yang_tian_bounds {n : ℕ} (hn : 1 ≤ n) {x : ℝ} (hx : 0 < x) :
    Real.Gamma ((n : ℝ) / 2) * Real.Gamma ((n : ℝ) / 2 + 1) /
        Real.Gamma ((n : ℝ) / 2 + 1 / 2) ^ 2 <
      millsRatioOrder ((n - 1 : ℕ) : ℝ) x * millsRatioOrder ((n : ℝ) + 1) x /
        millsRatioOrder n x ^ 2 ∧
      millsRatioOrder ((n - 1 : ℕ) : ℝ) x * millsRatioOrder ((n : ℝ) + 1) x /
        millsRatioOrder n x ^ 2 < ((n : ℝ) + 1) / n := by
  have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by rw [Nat.cast_sub hn, Nat.cast_one]
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hRn_pos : 0 < millsRatioOrder n x := millsRatioOrder_pos (by linarith) x
  have hRn1_pos : 0 < millsRatioOrder ((n : ℝ) + 1) x := millsRatioOrder_pos (by linarith) x
  have hRnm1_pos : 0 < millsRatioOrder ((n - 1 : ℕ) : ℝ) x :=
    millsRatioOrder_pos (by linarith [Nat.cast_nonneg (α := ℝ) (n - 1)]) x
  refine ⟨?_, ?_⟩
  · have hconv := strictLogConvexOnSet_millsRatioOrder_div_gamma_half hx
    let p₁ : ℝ := ((n - 1 : ℕ) : ℝ)
    let p₂ : ℝ := (n : ℝ) + 1
    have hp₁ : p₁ ∈ Ioi (-1 : ℝ) := by
      dsimp only [p₁]; rw [mem_Ioi, hcast]; linarith
    have hp₂ : p₂ ∈ Ioi (-1 : ℝ) := by
      dsimp only [p₂]; rw [mem_Ioi]; linarith
    have hp_ne : p₁ ≠ p₂ := by dsimp only [p₁, p₂]; rw [hcast]; linarith
    have hlog := hconv.2.2 hp₁ hp₂ hp_ne (by norm_num : (0 : ℝ) < 1 / 2)
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
    simp only [smul_eq_mul] at hlog
    have hmid : (1 / 2 : ℝ) * p₁ + 1 / 2 * p₂ = (n : ℝ) := by
      dsimp only [p₁, p₂]; rw [hcast]; ring
    rw [hmid] at hlog
    have hg1_pos : 0 < Real.Gamma ((n : ℝ) / 2) := Real.Gamma_pos_of_pos (by positivity)
    have hg2_pos : 0 < Real.Gamma ((n : ℝ) / 2 + 1) := Real.Gamma_pos_of_pos (by positivity)
    have hgm_pos : 0 < Real.Gamma ((n : ℝ) / 2 + 1 / 2) :=
      Real.Gamma_pos_of_pos (by positivity)
    have hp1_gam : p₁ / 2 + 1 / 2 = (n : ℝ) / 2 := by dsimp only [p₁]; rw [hcast]; ring
    have hp2_gam : p₂ / 2 + 1 / 2 = (n : ℝ) / 2 + 1 := by dsimp only [p₂]; ring
    rw [hp1_gam, hp2_gam] at hlog
    have h2log :
        Real.log ((millsRatioOrder n x / Real.Gamma ((n : ℝ) / 2 + 1 / 2)) ^ 2) <
        Real.log ((millsRatioOrder p₁ x / Real.Gamma ((n : ℝ) / 2)) *
          (millsRatioOrder p₂ x / Real.Gamma ((n : ℝ) / 2 + 1))) := by
      rw [Real.log_pow, Nat.cast_two,
        Real.log_mul (div_pos hRnm1_pos hg1_pos).ne' (div_pos hRn1_pos hg2_pos).ne']
      linarith
    have hsq_lt := (Real.log_lt_log_iff (sq_pos_of_pos (div_pos hRn_pos hgm_pos))
      (mul_pos (div_pos hRnm1_pos hg1_pos) (div_pos hRn1_pos hg2_pos))).mp h2log
    rw [div_pow, div_mul_div_comm, div_lt_div_iff₀ (sq_pos_of_pos hgm_pos)
      (mul_pos hg1_pos hg2_pos)] at hsq_lt
    rw [div_lt_div_iff₀ (sq_pos_of_pos hgm_pos) (sq_pos_of_pos hRn_pos)]
    nlinarith
  · have hbar := (millsRatioOrder_baricz_bounds hn hx).1
    have hinv := (inv_lt_inv₀
      (div_pos (sq_pos_of_pos hRn_pos) (mul_pos hRn1_pos hRnm1_pos))
      (div_pos hn_pos (by linarith))).mpr hbar
    simpa only [inv_div, mul_comm (millsRatioOrder ((n : ℝ) + 1) x)] using hinv

end Papers.arxiv_2507_10954
