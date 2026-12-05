module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marios Andreou, Nan Chen, "Bridging
   Prediction and Attribution: Identifying Forward and Backward Causal Influence Ranges Using
   Assimilative Causal Inference", arXiv:2510.21889 (v1), https://arxiv.org/abs/2510.21889v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_2510_21889.BackwardCIRApprox

import PaperLib.InformationTheory.KullbackLeibler.Gaussian
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Formalization Notes: Backward CIR Theorem 1 and Appendix H Smoother Variance

Genuine-carrier counterexamples and sharp characterizations for two backward and steady-state
source statements in `arXiv:2510.21889v1` (`main.tex`), under
standard Lean axioms:

1. **Theorem 1 & Eq. (21) (`main.tex:445-456`)**: The unit-variance Gaussian posterior family
   `bwdCounterexampleP` is continuous in `t` for every `T'` and jointly weakly continuous on
   `ℝ × (-∞, 1)`, has a Borel-measurable limit `completeBackwardCirMetric` on `[0, 1]`, and
   attains exact equality `approxObjBackwardCirLen = objBackwardCirLen = 1 / 3`, yet
   `completeBackwardCirMetric` fails `MonotoneOn`, fails `LowerSemicontinuousOn`, and satisfies
   `maxBackwardCir bwdCounterexampleP 1 = 3 ≠ 2 = completeBackwardCirMetric bwdCounterexampleP 1 1`
   (refuting `\label{eq:max_backward_CIR_monotonicity}`, Eq. (21)).
2. **Appendix H (`main.tex:1063-1066`, `main.tex:1089`)**: Line 1066 prints $(\lambda^y)^2$ instead
   of $\lambda^y$ in the steady-state smoother variance $R_{\mathrm{s}}^\infty$; coincidence with
   the Sylvester solution holds if and only if `lamY = 0 ∨ lamY = 1` (and fails for linearly
   stochastically stable systems with `lamY < 0`, e.g. `(1, -1, 1, 1)`).

## Main declarations

* `Papers.arxiv_2510_21889.bwdMean`, `Papers.arxiv_2510_21889.bwdCounterexampleP`:
  continuous-in-`t` Gaussian posterior family.
* `Papers.arxiv_2510_21889.tendsto_backwardCirMetric_bwdCounterexampleP`,
  `Papers.arxiv_2510_21889.completeBackwardCirMetric_bwdCounterexampleP`: limiting backward CIR
  profile.
* `Papers.arxiv_2510_21889.backwardCir_thm1_counterexample`: counterexample refuting the
  Theorem 1 converse and Eq. (21).
* `Papers.arxiv_2510_21889.steadyFilterVar`,
  `Papers.arxiv_2510_21889.steadySmootherDecayRate`,
  `Papers.arxiv_2510_21889.paperEqSmootherVar`,
  `Papers.arxiv_2510_21889.trueEqSmootherVar`: steady-state filter/smoother variance terms.
* `Papers.arxiv_2510_21889.paperEqSmootherVar_eq_trueEqSmootherVar_iff`,
  `Papers.arxiv_2510_21889.paperEqSmootherVar_ne_trueEqSmootherVar_one_two_one_one`,
  `Papers.arxiv_2510_21889.paperEqSmootherVar_ne_trueEqSmootherVar_stable`: sharp coincidence
  characterization and counterexamples.

## Source correspondence

* `main.tex` (`arXiv:2510.21889v1`):
  - Section 2.3.5, Theorem 1, Eq. (20), and Eq. (21)
    (`\label{eq:max_backward_CIR_monotonicity}`, `main.tex:445-456`).
  - Appendix H (`main.tex:1063-1066`, `main.tex:1089`).

## Formalization notes

* Documents and formally verifies both discrepancies above (`thm:obj_backward_CIR_approx` /
  Eq. (21) converse failure under Borel measurability and `t`-continuity, and the $(\lambda^y)^2$
  vs. $\lambda^y$ discrepancy in Appendix H); see `Papers/arxiv_2510_21889/README.md`
  (`## Formalization Notes`, Sections 2–3).
-/

public section

open Filter InformationTheory MeasureTheory ProbabilityTheory Set Topology

namespace Papers.arxiv_2510_21889

section Helpers
open intervalIntegral

private lemma intervalIntegral_const_of_eqOn_Ioo {a b c : ℝ} (hab : a ≤ b) {f : ℝ → ℝ}
    (hf : ∀ x ∈ Ioo a b, f x = c) : ∫ x in a..b, f x = (b - a) * c := by
  rw [integral_of_le hab, ← setIntegral_congr_set Ioo_ae_eq_Ioc,
    setIntegral_congr_fun measurableSet_Ioo hf, setIntegral_const, Real.volume_real_Ioo,
    max_eq_left (sub_nonneg.mpr hab), smul_eq_mul]

private lemma intervalIntegrable_of_eqOn_Ioo {a b c : ℝ} (hab : a ≤ b) {f : ℝ → ℝ}
    (hf : ∀ x ∈ Ioo a b, f x = c) : IntervalIntegrable f volume a b :=
  (intervalIntegrable_iff_integrableOn_Ioo_of_le hab).mpr <| (integrableOn_const
    (hs := measure_Ioo_lt_top.ne)).congr_fun (fun x hx ↦ (hf x hx).symm) measurableSet_Ioo

private lemma intervalIntegral_step3 {a b c d v₁ v₂ v₃ : ℝ} (hab : a ≤ b) (hbc : b ≤ c)
    (hcd : c ≤ d) {f : ℝ → ℝ} (h1 : ∀ x ∈ Ioo a b, f x = v₁) (h2 : ∀ x ∈ Ioo b c, f x = v₂)
    (h3 : ∀ x ∈ Ioo c d, f x = v₃) :
    ∫ x in a..d, f x = (b - a) * v₁ + (c - b) * v₂ + (d - c) * v₃ := by
  have i1 := intervalIntegrable_of_eqOn_Ioo hab h1
  have i2 := intervalIntegrable_of_eqOn_Ioo hbc h2
  rw [← integral_add_adjacent_intervals (i1.trans i2) (intervalIntegrable_of_eqOn_Ioo hcd h3),
    ← integral_add_adjacent_intervals i1 i2, intervalIntegral_const_of_eqOn_Ioo hab h1,
    intervalIntegral_const_of_eqOn_Ioo hbc h2, intervalIntegral_const_of_eqOn_Ioo hcd h3]

end Helpers

/-! ### 1. Continuous-in-`t` Gaussian Counterexample to Theorem 1 and Eq. (21) -/

section BackwardErratum

/-- Weak continuity of `m ↦ (gaussianReal m 1).toProbabilityMeasure` on `ProbabilityMeasure ℝ`. -/
theorem continuous_gaussianReal_toProbabilityMeasure :
    Continuous (fun m : ℝ ↦ (gaussianReal m 1).toProbabilityMeasure) := by
  refine ProbabilityMeasure.continuous_iff_forall_continuous_integral.mpr fun f ↦
    continuous_iff_continuousAt.mpr fun _ ↦ ?_
  simp_rw [fun m : ℝ ↦ show ∫ x, f x ∂((gaussianReal m 1).toProbabilityMeasure : Measure ℝ) =
      ∫ x, f (x + m) ∂(gaussianReal 0 1) by
    rw [Measure.coe_toProbabilityMeasure]; nth_rw 1 [← zero_add m]
    rw [← gaussianReal_map_add_const m, integral_map (by fun_prop) (by fun_prop)]]
  exact tendsto_integral_filter_of_dominated_convergence (fun _ ↦ ‖f‖)
    (Eventually.of_forall fun _ ↦ by fun_prop) (Eventually.of_forall fun m ↦ ae_of_all _ fun x ↦
      by simpa [Real.norm_eq_abs] using f.norm_coe_le_norm (x + m)) (integrable_const ‖f‖)
    (ae_of_all _ fun _ ↦ (by fun_prop : Continuous fun m ↦ f (_ + m)).continuousAt)

/-- Mean function for `bwdCounterexampleP` violating `MonotoneOn` and the endpoint maximum. -/
noncomputable def bwdMean (t T' : ℝ) : ℝ :=
  √6 * min 1 (8 * t) * max 0 (1 - |t - 1 / 4| / √(1 - T')) +
    2 * min 1 (max 0 ((t - 1 / 2) / (1 - T')))

/-- Definitional unfolding of `bwdMean`. -/
theorem bwdMean_def (t T' : ℝ) :
    bwdMean t T' = √6 * min 1 (8 * t) * max 0 (1 - |t - 1 / 4| / √(1 - T')) +
      2 * min 1 (max 0 ((t - 1 / 2) / (1 - T'))) := (rfl)

/-- Unit-variance Gaussian posterior family `N(bwdMean t T', 1)` for `T' < 1` and `N(0, 1)` for
`1 ≤ T'`. -/
noncomputable def bwdCounterexampleP (t T' : ℝ) : ProbabilityMeasure ℝ :=
  (gaussianReal (if T' < 1 then bwdMean t T' else 0) 1).toProbabilityMeasure

/-- Definitional unfolding of `bwdCounterexampleP`. -/
theorem bwdCounterexampleP_def (t T' : ℝ) : bwdCounterexampleP t T' =
    (gaussianReal (if T' < 1 then bwdMean t T' else 0) 1).toProbabilityMeasure := (rfl)

/-- Weak continuity of `t ↦ bwdCounterexampleP t T'` on `ℝ` for every `T' : ℝ`. -/
theorem continuous_bwdCounterexampleP_left (T' : ℝ) :
    Continuous (fun t ↦ bwdCounterexampleP t T') := by
  by_cases hT' : T' < 1
  · exact (continuous_gaussianReal_toProbabilityMeasure.comp
      (by simp_rw [bwdMean_def]; fun_prop : Continuous fun t ↦ bwdMean t T')).congr
      fun t ↦ by simp [bwdCounterexampleP_def, hT']
  · exact (continuous_const (y := (gaussianReal 0 1).toProbabilityMeasure)).congr
      fun t ↦ by simp [bwdCounterexampleP_def, hT']

/-- Joint weak continuity of `(t, T') ↦ bwdCounterexampleP t T'` on `ℝ × (-∞, 1)`. -/
theorem continuousOn_bwdCounterexampleP :
    ContinuousOn (fun p : ℝ × ℝ ↦ bwdCounterexampleP p.1 p.2) (univ ×ˢ Iio 1) := by
  have hmean : ContinuousOn (fun p : ℝ × ℝ ↦ bwdMean p.1 p.2) (univ ×ˢ Iio 1) := fun p hp ↦ by
    have hpos : 0 < 1 - p.2 := sub_pos.mpr hp.2
    have hsq : √(1 - p.2) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'; have hne : 1 - p.2 ≠ 0 := hpos.ne'
    refine ContinuousAt.continuousWithinAt ?_
    simp_rw [bwdMean_def]; fun_prop (disch := assumption)
  exact (continuous_gaussianReal_toProbabilityMeasure.comp_continuousOn hmean).congr fun p hp ↦ by
    rw [Function.comp_apply, bwdCounterexampleP_def, ite_eq_left (mem_Iio.mp hp.2)]

private lemma backwardCirMetric_bwdCounterexampleP_lt {T' τ : ℝ} (hT' : T' < 1) :
    backwardCirMetric bwdCounterexampleP 1 T' τ = (bwdMean (τ * T') T') ^ 2 / 2 := by
  have hkl (t : ℝ) : cirMetric bwdCounterexampleP 1 t T' = (bwdMean t T') ^ 2 / 2 := by
    have h1 : bwdCounterexampleP t 1 = (gaussianReal 0 1).toProbabilityMeasure :=
      Subtype.ext (by simp [bwdCounterexampleP_def])
    have h2 : bwdCounterexampleP t T' = (gaussianReal (bwdMean t T') 1).toProbabilityMeasure :=
      Subtype.ext (by simp [bwdCounterexampleP_def, hT'])
    rw [cirMetric_def, aciMetric_def, aciDivergence_def, h1, h2, Measure.coe_toProbabilityMeasure,
      Measure.coe_toProbabilityMeasure, toReal_klDiv_gaussianReal_same_var 0 _ one_ne_zero]
    norm_num
  have h0 : bwdMean 0 T' = 0 := by
    rw [bwdMean_def, mul_zero, min_eq_right zero_le_one, mul_zero, zero_mul, zero_add, max_eq_left
      (div_nonpos_of_nonpos_of_nonneg (by norm_num) (sub_pos.mpr hT').le),
      min_eq_right zero_le_one, mul_zero]
  rw [backwardCirMetric_def, hkl (τ * T'), hkl 0, h0]
  simp [abs_of_nonneg (by positivity : 0 ≤ (bwdMean (τ * T') T') ^ 2 / 2)]

/-- Convergence of `backwardCirMetric bwdCounterexampleP 1 T' τ` as `T' → 1⁻` for `τ ∈ [0, 1]`. -/
theorem tendsto_backwardCirMetric_bwdCounterexampleP {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) :
    Tendsto (fun T' ↦ backwardCirMetric bwdCounterexampleP 1 T' τ) (𝓝[<] (1 : ℝ))
      (𝓝 (if τ = 1 / 4 then 3 else if τ ≤ 1 / 2 then 0 else 2)) := by
  by_cases hq : τ = 1 / 4
  · subst hq; simp only [↓reduceIte]
    have ht : Tendsto (fun T' : ℝ ↦ (√6 * (1 - √(1 - T') / 4)) ^ 2 / 2)
        (𝓝[<] (1 : ℝ)) (𝓝 ((√6 * (1 - √(1 - 1) / 4)) ^ 2 / 2)) :=
      ((by fun_prop : Continuous fun T' : ℝ ↦ (√6 * (1 - √(1 - T') / 4)) ^ 2 / 2).continuousAt
        (x := 1)).tendsto.mono_left nhdsWithin_le_nhds
    rw [show (√6 * (1 - √(1 - 1) / 4)) ^ 2 / 2 = 3 by
      simp only [sub_self, Real.sqrt_zero, zero_div, sub_zero, mul_one,
        Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 6)]; norm_num] at ht
    refine ht.congr' (EventuallyEq.symm ?_)
    filter_upwards [Ioo_mem_nhdsLT (by norm_num : (1 / 2 : ℝ) < 1)] with T' hT'
    have hpos : 0 < 1 - T' := sub_pos.mpr hT'.2
    have hdiv : |1 / 4 * T' - 1 / 4| / √(1 - T') = √(1 - T') / 4 := by
      rw [show 1 / 4 * T' - 1 / 4 = -((1 - T') / 4) by ring, abs_neg,
        abs_of_pos (by positivity : 0 < (1 - T') / 4)]
      nth_rw 1 [← Real.mul_self_sqrt hpos.le]; field_simp [(Real.sqrt_pos.mpr hpos).ne']
    have hsq1 : √(1 - T') ≤ 1 := Real.sqrt_le_one.mpr (by linarith [hT'.1, hT'.2])
    rw [backwardCirMetric_bwdCounterexampleP_lt hT'.2, bwdMean_def,
      min_eq_left (by linarith [hT'.1]), hdiv, max_eq_right (by linarith),
      max_eq_left (div_nonpos_of_nonpos_of_nonneg (by linarith [hT'.2]) hpos.le),
      min_eq_right zero_le_one, mul_one, mul_zero, add_zero]
  · set δ := |τ - 1 / 4|; have hδ : 0 < δ := abs_pos.mpr (sub_ne_zero.mpr hq)
    set a₀ := max (1 / 2) (max (1 - δ / 2) (1 - (δ / 2) ^ 2))
    have ha₀ : a₀ < 1 :=
      max_lt (by norm_num) (max_lt (by linarith) (by nlinarith [sq_pos_of_pos hδ]))
    have hfirst (T' : ℝ) (hT' : T' ∈ Ioo a₀ 1) :
        max 0 (1 - |τ * T' - 1 / 4| / √(1 - T')) = 0 := by
      have h1T' : 0 < 1 - T' := sub_pos.mpr hT'.2
      have hsq_lt : √(1 - T') < δ / 2 := (Real.sqrt_lt' (by positivity)).mpr
        (by linarith [hT'.1.trans_le' (le_max_of_le_right (le_max_right _ _))])
      have hdiff : |τ - τ * T'| ≤ 1 - T' := by
        rw [show τ - τ * T' = τ * (1 - T') by ring, abs_mul, abs_of_nonneg hτ.1, abs_of_pos h1T']
        nlinarith [hτ.2]
      have hnum : δ / 2 ≤ |τ * T' - 1 / 4| := by
        linarith [hT'.1.trans_le' (le_max_of_le_right (le_max_left _ _)), show δ ≤ |τ - τ * T'| +
          |τ * T' - 1 / 4| by
          simpa [δ, sub_eq_add_neg, add_assoc] using abs_sub_le τ (τ * T') (1 / 4)]
      exact max_eq_left
        (by linarith [(one_le_div (Real.sqrt_pos.mpr h1T')).mpr (hsq_lt.le.trans hnum)])
    by_cases hhalf : τ ≤ 1 / 2
    · simp only [hq, ↓reduceIte, hhalf]; refine tendsto_const_nhds.congr' (EventuallyEq.symm ?_)
      filter_upwards [Ioo_mem_nhdsLT ha₀] with T' hT'
      rw [backwardCirMetric_bwdCounterexampleP_lt hT'.2, bwdMean_def, hfirst T' hT', max_eq_left
        (div_nonpos_of_nonpos_of_nonneg (by nlinarith [hτ.1, hhalf, hT'.1, hT'.2])
          (sub_pos.mpr hT'.2).le)]
      norm_num
    · simp only [hq, ↓reduceIte, hhalf]; have hτ_gt : 1 / 2 < τ := lt_of_not_ge hhalf
      set b₀ := max a₀ ((3 / 2) / (τ + 1))
      have hb₀ : b₀ < 1 := max_lt ha₀ ((div_lt_one (by linarith)).mpr (by linarith))
      refine tendsto_const_nhds.congr' (EventuallyEq.symm ?_)
      filter_upwards [Ioo_mem_nhdsLT hb₀] with T' hT'
      have hge1 : 1 ≤ (τ * T' - 1 / 2) / (1 - T') := (one_le_div (sub_pos.mpr hT'.2)).mpr <| by
        linarith [(div_lt_iff₀ (by positivity : (0 : ℝ) < τ + 1)).mp
          ((le_max_right _ _).trans_lt hT'.1)]
      rw [backwardCirMetric_bwdCounterexampleP_lt hT'.2, bwdMean_def,
        hfirst T' ⟨(le_max_left _ _).trans_lt hT'.1, hT'.2⟩,
        max_eq_right (zero_le_one.trans hge1), min_eq_left hge1]; norm_num

/-- Explicit formula for `completeBackwardCirMetric bwdCounterexampleP 1 τ` on `[0, 1]`. -/
theorem completeBackwardCirMetric_bwdCounterexampleP {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) :
    completeBackwardCirMetric bwdCounterexampleP 1 τ =
      if τ = 1 / 4 then 3 else if τ ≤ 1 / 2 then 0 else 2 :=
  completeBackwardCirMetric_eq_of_tendsto (tendsto_backwardCirMetric_bwdCounterexampleP hτ)

/-- `bwdCounterexampleP` is a unit-variance Gaussian family, continuous in `t` for every `T'`
and jointly weakly continuous on `ℝ × (-∞, 1)`, whose `completeBackwardCirMetric` exists as a
limit at every `τ ∈ [0, 1]`, is Borel measurable on `[0, 1]`, and satisfies `0 < maxBackwardCir`
and `approxObjBackwardCirLen = objBackwardCirLen`, yet violates `MonotoneOn`, fails
`LowerSemicontinuousOn`, and differs at `τ = 1` from `maxBackwardCir`. -/
theorem backwardCir_thm1_counterexample :
    (∀ T', Continuous (fun t ↦ bwdCounterexampleP t T')) ∧
    ContinuousOn (fun p : ℝ × ℝ ↦ bwdCounterexampleP p.1 p.2) (univ ×ˢ Iio 1) ∧
    (∀ τ ∈ Icc (0 : ℝ) 1, ∃ L,
      Tendsto (fun T' ↦ backwardCirMetric bwdCounterexampleP 1 T' τ) (𝓝[<] 1) (𝓝 L)) ∧
    Measurable (fun τ : Icc (0 : ℝ) 1 ↦ completeBackwardCirMetric bwdCounterexampleP 1 τ) ∧
    0 < maxBackwardCir bwdCounterexampleP 1 ∧
    approxObjBackwardCirLen bwdCounterexampleP 1 = objBackwardCirLen bwdCounterexampleP 1 ∧
    ¬ MonotoneOn (completeBackwardCirMetric bwdCounterexampleP 1) (Icc (0 : ℝ) 1) ∧
    ¬ LowerSemicontinuousOn (completeBackwardCirMetric bwdCounterexampleP 1) (Icc (0 : ℝ) 1) ∧
    maxBackwardCir bwdCounterexampleP 1 ≠ completeBackwardCirMetric bwdCounterexampleP 1 1 := by
  have hlim : ∀ τ ∈ Icc (0 : ℝ) 1, ∃ L,
      Tendsto (fun T' ↦ backwardCirMetric bwdCounterexampleP 1 T' τ) (𝓝[<] 1) (𝓝 L) :=
    fun τ hτ ↦ ⟨_, tendsto_backwardCirMetric_bwdCounterexampleP hτ⟩
  have hmeas := measurableOn_completeBackwardCirMetric (T := 1) one_pos
    (continuous_bwdCounterexampleP_left 1).continuousOn
    (fun T' _ ↦ (continuous_bwdCounterexampleP_left T').continuousOn) hlim
  have hpt := @completeBackwardCirMetric_bwdCounterexampleP
  have hmax : maxBackwardCir bwdCounterexampleP 1 = 3 := by
    have hmem4 : (3 : ℝ) ∈ completeBackwardCirMetric bwdCounterexampleP 1 '' Icc 0 1 :=
      ⟨1 / 4, ⟨by norm_num, by norm_num⟩, by rw [hpt ⟨by norm_num, by norm_num⟩]; norm_num⟩
    have hbdd : ∀ y ∈ completeBackwardCirMetric bwdCounterexampleP 1 '' Icc 0 1, y ≤ 3 := by
      rintro _ ⟨τ, hτ, rfl⟩; rw [hpt hτ]; split_ifs <;> norm_num
    rw [maxBackwardCir_def]; exact le_antisymm (csSup_le ⟨3, hmem4⟩ hbdd) (le_csSup ⟨3, hbdd⟩ hmem4)
  have hsubj1 : ∀ ε ∈ Ioo (0 : ℝ) 2, subjBackwardCirLen bwdCounterexampleP 1 ε = 1 / 2 := by
    intro ε hε; rw [subjBackwardCirLen_def, ite_eq_right (not_lt.mpr hε.1.le), one_mul]
    have hmem : (1 / 2 : ℝ) ∈
        {τ ∈ Icc (0 : ℝ) 1 | completeBackwardCirMetric bwdCounterexampleP 1 τ ≤ ε} :=
      ⟨⟨by norm_num, by norm_num⟩, by rw [hpt ⟨by norm_num, by norm_num⟩]; norm_num; exact hε.1.le⟩
    rw [le_antisymm (csSup_le ⟨1 / 2, hmem⟩ fun τ ⟨hτ, hle⟩ ↦ by
        rw [hpt hτ] at hle; split_ifs at hle with _ h2 <;> [linarith; exact h2; linarith [hε.2]])
      (le_csSup ⟨1, fun _ h ↦ h.1.2⟩ hmem)]; norm_num
  have hsubj2 : ∀ ε ∈ Ioo (2 : ℝ) 3, subjBackwardCirLen bwdCounterexampleP 1 ε = 0 := by
    intro ε hε; rw [subjBackwardCirLen_def, ite_eq_right (not_lt.mpr (by linarith [hε.1])), one_mul]
    have hmem1 : (1 : ℝ) ∈
        {τ ∈ Icc (0 : ℝ) 1 | completeBackwardCirMetric bwdCounterexampleP 1 τ ≤ ε} :=
      ⟨⟨zero_le_one, le_rfl⟩, by rw [hpt ⟨zero_le_one, le_rfl⟩]; norm_num; exact hε.1.le⟩
    rw [le_antisymm (csSup_le ⟨1, hmem1⟩ fun _ h ↦ h.1.2)
      (le_csSup ⟨1, fun _ h ↦ h.1.2⟩ hmem1)]; norm_num
  have hobj : objBackwardCirLen bwdCounterexampleP 1 = 1 / 3 := by
    have hanti := subjBackwardCirLen_antitoneOn bwdCounterexampleP zero_le_one
    have hi1 : IntervalIntegrable (subjBackwardCirLen bwdCounterexampleP 1) volume 0 2 :=
      (hanti.mono (by rw [uIcc_of_le (by norm_num)]; exact fun _ h ↦ h.1)).intervalIntegrable
    have hi2 : IntervalIntegrable (subjBackwardCirLen bwdCounterexampleP 1) volume 2 3 :=
      (hanti.mono (by rw [uIcc_of_le (by norm_num)]; exact fun _ h ↦
        (by linarith [h.1] : (0 : ℝ) ≤ _))).intervalIntegrable
    rw [objBackwardCirLen_def, hmax, ← intervalIntegral.integral_add_adjacent_intervals hi1 hi2,
      intervalIntegral_const_of_eqOn_Ioo (by norm_num) hsubj1,
      intervalIntegral_const_of_eqOn_Ioo (by norm_num) hsubj2]; norm_num
  have happrox : approxObjBackwardCirLen bwdCounterexampleP 1 = 1 / 3 := by
    rw [approxObjBackwardCirLen_def, hmax, div_eq_mul_inv, one_mul, intervalIntegral_step3
      (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num : (1 / 4 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) ≤ 1)
      (fun τ h ↦ by rw [hpt ⟨h.1.le, by linarith [h.2]⟩, ite_eq_right h.2.ne,
        ite_eq_left (by linarith [h.2])])
      (fun τ h ↦ by rw [hpt ⟨by linarith [h.1], by linarith [h.2]⟩, ite_eq_right h.1.ne',
        ite_eq_left h.2.le])
      (fun τ h ↦ by rw [hpt ⟨by linarith [h.1], h.2.le⟩, ite_eq_right (by linarith [h.1]),
        ite_eq_right (not_le.mpr h.1)])]; norm_num
  have hnot_mono :
      ¬ MonotoneOn (completeBackwardCirMetric bwdCounterexampleP 1) (Icc (0 : ℝ) 1) := fun hm ↦ by
    have hle := hm ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
      (by norm_num : (1 / 4 : ℝ) ≤ 1 / 2)
    rw [hpt ⟨by norm_num, by norm_num⟩, hpt ⟨by norm_num, by norm_num⟩] at hle; norm_num at hle
  have hnot_lsc :
      ¬ LowerSemicontinuousOn (completeBackwardCirMetric bwdCounterexampleP 1) (Icc (0 : ℝ) 1) := by
    intro hlsc
    obtain ⟨r, hr0, hr⟩ := Metric.mem_nhdsWithin_iff.mp <| hlsc (1 / 4) ⟨by norm_num, by norm_num⟩
      (1 / 2) (by dsimp; rw [hpt ⟨by norm_num, by norm_num⟩]; norm_num)
    set m := min (r / 2) (1 / 8); set τ := 1 / 4 + m
    have hτ_ball : τ ∈ Metric.ball (1 / 4 : ℝ) r ∩ Icc (0 : ℝ) 1 :=
      ⟨by rw [Metric.mem_ball, Real.dist_eq, show τ - 1 / 4 = m by ring,
          abs_of_pos (lt_min (half_pos hr0) (by norm_num))]
          exact (min_le_left _ _).trans_lt (half_lt_self hr0),
       ⟨by dsimp [τ]; linarith [lt_min (half_pos hr0) (by norm_num : (0 : ℝ) < 1 / 8)],
        by dsimp [τ]; linarith [min_le_right (r / 2) (1 / 8)]⟩⟩
    have hgt : 1 / 2 < completeBackwardCirMetric bwdCounterexampleP 1 τ := hr hτ_ball
    have hne4 : τ ≠ 1 / 4 := by
      dsimp [τ]; linarith [lt_min (half_pos hr0) (by norm_num : (0 : ℝ) < 1 / 8)]
    rw [hpt hτ_ball.2, ite_eq_right hne4,
      ite_eq_left (by dsimp [τ]; linarith [min_le_right (r / 2) (1 / 8)])] at hgt; linarith
  have hneq1 : maxBackwardCir bwdCounterexampleP 1 ≠
      completeBackwardCirMetric bwdCounterexampleP 1 1 := by
    rw [hmax, hpt ⟨zero_le_one, le_rfl⟩]; norm_num
  exact ⟨continuous_bwdCounterexampleP_left, continuousOn_bwdCounterexampleP, hlim, hmeas,
    hmax ▸ (by norm_num), happrox.trans hobj.symm, hnot_mono, hnot_lsc, hneq1⟩

end BackwardErratum

/-! ### 2. Steady-State Smoother Variance Discrepancy (Appendix H) -/

section AppendixHErratum

/-- Equilibrium filter variance $R_{\mathrm{f}}^\infty$ solving the steady-state algebraic
Riccati equation. -/
noncomputable def steadyFilterVar (lamX lamY sigX sigY : ℝ) : ℝ :=
  (lamY * sigX ^ 2 + sigX * √((lamY * sigX) ^ 2 + (lamX * sigY) ^ 2)) / lamX ^ 2

/-- Definitional unfolding of `steadyFilterVar`. -/
theorem steadyFilterVar_def (lamX lamY sigX sigY : ℝ) : steadyFilterVar lamX lamY sigX sigY =
    (lamY * sigX ^ 2 + sigX * √((lamY * sigX) ^ 2 + (lamX * sigY) ^ 2)) / lamX ^ 2 := (rfl)

/-- Equilibrium smoother decay rate
$G^{y,\infty} = \lambda^y + (\sigma^y)^2 / R_{\mathrm{f}}^\infty$. -/
noncomputable def steadySmootherDecayRate (lamX lamY sigX sigY : ℝ) : ℝ :=
  lamY + sigY ^ 2 / steadyFilterVar lamX lamY sigX sigY

/-- Definitional unfolding of `steadySmootherDecayRate`. -/
theorem steadySmootherDecayRate_def (lamX lamY sigX sigY : ℝ) :
    steadySmootherDecayRate lamX lamY sigX sigY =
      lamY + sigY ^ 2 / steadyFilterVar lamX lamY sigX sigY := (rfl)

/-- Steady-state smoother variance formula with $(\lambda^y)^2$ in place of $\lambda^y$. -/
noncomputable def paperEqSmootherVar (lamX lamY sigX sigY : ℝ) : ℝ :=
  sigY ^ 2 / (2 * (lamY ^ 2 + sigY ^ 2 / steadyFilterVar lamX lamY sigX sigY))

/-- Definitional unfolding of `paperEqSmootherVar`. -/
theorem paperEqSmootherVar_def (lamX lamY sigX sigY : ℝ) :
    paperEqSmootherVar lamX lamY sigX sigY =
      sigY ^ 2 / (2 * (lamY ^ 2 + sigY ^ 2 / steadyFilterVar lamX lamY sigX sigY)) := (rfl)

/-- True steady-state smoother variance $R_{\mathrm{s}}^\infty = (\sigma^y)^2 / (2 G^{y,\infty})$
solving the steady-state algebraic symmetric Sylvester equation. -/
noncomputable def trueEqSmootherVar (lamX lamY sigX sigY : ℝ) : ℝ :=
  sigY ^ 2 / (2 * steadySmootherDecayRate lamX lamY sigX sigY)

/-- Definitional unfolding of `trueEqSmootherVar`. -/
theorem trueEqSmootherVar_def (lamX lamY sigX sigY : ℝ) : trueEqSmootherVar lamX lamY sigX sigY =
    sigY ^ 2 / (2 * steadySmootherDecayRate lamX lamY sigX sigY) := (rfl)

/-- Strict positivity of `steadyFilterVar` whenever `lamX ≠ 0`, `0 < sigX`, and `0 < sigY`. -/
theorem steadyFilterVar_pos {lamX lamY sigX sigY : ℝ} (hlamX : lamX ≠ 0) (hsigX : 0 < sigX)
    (hsigY : 0 < sigY) : 0 < steadyFilterVar lamX lamY sigX sigY := by
  rw [steadyFilterVar_def]; refine div_pos ?_ (sq_pos_of_ne_zero hlamX)
  have hsq : |lamY * sigX| < √((lamY * sigX) ^ 2 + (lamX * sigY) ^ 2) :=
    Real.sqrt_sq_eq_abs _ ▸ Real.sqrt_lt_sqrt (sq_nonneg _)
      (lt_add_of_pos_right _ (sq_pos_of_ne_zero (mul_ne_zero hlamX hsigY.ne')))
  nlinarith [show -(lamY * sigX ^ 2) ≤ sigX * |lamY * sigX| by
    rw [abs_mul, abs_of_pos hsigX]; nlinarith [neg_abs_le lamY]]

/-- Steady-state algebraic Riccati identity for `steadyFilterVar`. -/
theorem steadyFilterVar_riccati {lamX lamY sigX sigY : ℝ} (hlamX : lamX ≠ 0) :
    lamX ^ 2 * (steadyFilterVar lamX lamY sigX sigY) ^ 2 -
        2 * lamY * sigX ^ 2 * steadyFilterVar lamX lamY sigX sigY - (sigX * sigY) ^ 2 = 0 := by
  rw [steadyFilterVar_def]; field_simp [hlamX]; ring_nf
  rw [Real.sq_sqrt (by positivity)]; ring

/-- Closed form for `steadySmootherDecayRate` from the steady-state Riccati identity. -/
theorem steadySmootherDecayRate_eq {lamX lamY sigX sigY : ℝ} (hlamX : lamX ≠ 0) (hsigX : 0 < sigX)
    (hsigY : 0 < sigY) : steadySmootherDecayRate lamX lamY sigX sigY =
      √((lamY * sigX) ^ 2 + (lamX * sigY) ^ 2) / sigX := by
  have hrf := steadyFilterVar_pos (lamY := lamY) hlamX hsigX hsigY
  have hsig : sigY ^ 2 / steadyFilterVar lamX lamY sigX sigY =
      lamX ^ 2 * steadyFilterVar lamX lamY sigX sigY / sigX ^ 2 - 2 * lamY := by
    field_simp [hrf.ne', hsigX.ne']; linarith [steadyFilterVar_riccati (lamY := lamY)
      (sigX := sigX) (sigY := sigY) hlamX]
  rw [steadySmootherDecayRate_def, hsig, steadyFilterVar_def]; field_simp [hlamX, hsigX.ne']; ring

/-- `trueEqSmootherVar` solves the steady-state algebraic symmetric Sylvester equation. -/
theorem trueEqSmootherVar_sylvester {lamX lamY sigX sigY : ℝ} (hlamX : lamX ≠ 0)
    (hsigX : 0 < sigX) (hsigY : 0 < sigY) :
    2 * (lamY + sigY ^ 2 / steadyFilterVar lamX lamY sigX sigY) *
        trueEqSmootherVar lamX lamY sigX sigY = sigY ^ 2 := by
  have hr : 0 < steadySmootherDecayRate lamX lamY sigX sigY := by
    rw [steadySmootherDecayRate_eq hlamX hsigX hsigY]; positivity
  rw [trueEqSmootherVar_def, ← steadySmootherDecayRate_def]; field_simp [hr.ne']

/-- Exact coincidence characterization: `paperEqSmootherVar = trueEqSmootherVar ↔ lamY = 0 ∨
lamY = 1` for `lamX ≠ 0`, `0 < sigX`, `0 < sigY`. -/
theorem paperEqSmootherVar_eq_trueEqSmootherVar_iff {lamX lamY sigX sigY : ℝ}
    (hlamX : lamX ≠ 0) (hsigX : 0 < sigX) (hsigY : 0 < sigY) :
    paperEqSmootherVar lamX lamY sigX sigY = trueEqSmootherVar lamX lamY sigX sigY ↔
      lamY = 0 ∨ lamY = 1 := by
  have hrf := steadyFilterVar_pos (lamY := lamY) hlamX hsigX hsigY
  have hdp : 0 < 2 * (lamY ^ 2 + sigY ^ 2 / steadyFilterVar lamX lamY sigX sigY) := by positivity
  have hdt : 0 < 2 * steadySmootherDecayRate lamX lamY sigX sigY := by
    rw [steadySmootherDecayRate_eq hlamX hsigX hsigY]; positivity
  rw [paperEqSmootherVar_def, trueEqSmootherVar_def, div_eq_div_iff hdp.ne' hdt.ne',
    steadySmootherDecayRate_def]
  refine ⟨fun heq ↦ ?_, fun h ↦ by rcases h with rfl | rfl <;> ring⟩
  have hden := mul_left_cancel₀ (pow_ne_zero 2 hsigY.ne') (by linear_combination heq :
    sigY ^ 2 * (2 * (lamY + sigY ^ 2 / steadyFilterVar lamX lamY sigX sigY)) =
      sigY ^ 2 * (2 * (lamY ^ 2 + sigY ^ 2 / steadyFilterVar lamX lamY sigX sigY)))
  exact (mul_eq_zero.mp (by linarith : lamY * (lamY - 1) = 0)).imp id sub_eq_zero.mp

/-- Concrete counterexample at `(1, 2, 1, 1)` where `paperEqSmootherVar` differs from
`trueEqSmootherVar` and fails the steady-state Sylvester equation. -/
theorem paperEqSmootherVar_ne_trueEqSmootherVar_one_two_one_one :
    paperEqSmootherVar 1 2 1 1 ≠ trueEqSmootherVar 1 2 1 1 ∧
      2 * (2 + 1 / steadyFilterVar 1 2 1 1) * paperEqSmootherVar 1 2 1 1 ≠ 1 := by
  have hrf := steadyFilterVar_pos (lamY := 2) one_ne_zero one_pos one_pos
  have hdp : 0 < 2 * ((2 : ℝ) ^ 2 + 1 ^ 2 / steadyFilterVar 1 2 1 1) := by positivity
  refine ⟨fun heq ↦ absurd ((paperEqSmootherVar_eq_trueEqSmootherVar_iff
    one_ne_zero one_pos one_pos).mp heq) (by norm_num), fun heq ↦ ?_⟩
  rw [paperEqSmootherVar_def, mul_div_assoc', div_eq_iff hdp.ne', one_mul] at heq; linarith

/-- Linearly stochastically stable counterexample at `(1, -1, 1, 1)` (`lamY = -1 < 0`) where
`paperEqSmootherVar` fails the steady-state algebraic symmetric Sylvester equation
(`-1 + 1 / R_f^∞ > 0` by Riccati). -/
theorem paperEqSmootherVar_ne_trueEqSmootherVar_stable :
    (-1 : ℝ) < 0 ∧
      paperEqSmootherVar 1 (-1) 1 1 ≠ trueEqSmootherVar 1 (-1) 1 1 ∧
      2 * (-1 + 1 / steadyFilterVar 1 (-1) 1 1) * paperEqSmootherVar 1 (-1) 1 1 ≠ 1 := by
  have hrf := steadyFilterVar_pos (lamY := -1) one_ne_zero one_pos one_pos
  have hdp : 0 < 2 * ((-1 : ℝ) ^ 2 + 1 ^ 2 / steadyFilterVar 1 (-1) 1 1) := by positivity
  refine ⟨by norm_num, fun heq ↦ absurd ((paperEqSmootherVar_eq_trueEqSmootherVar_iff
    one_ne_zero one_pos one_pos).mp heq) (by norm_num), fun heq ↦ ?_⟩
  rw [paperEqSmootherVar_def, mul_div_assoc', div_eq_iff hdp.ne', one_mul] at heq; linarith

end AppendixHErratum

end Papers.arxiv_2510_21889
