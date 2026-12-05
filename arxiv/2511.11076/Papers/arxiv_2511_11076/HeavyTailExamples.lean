module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrey Pilipenko, Vadym Tkachenko,
   "Explosion and implosion of birth-and-death continuous-time random walks", arXiv:2511.11076,
   https://arxiv.org/abs/2511.11076. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_11076.MarkovAndFiniteMeanExamples

/-!
# Regularly Varying and $\alpha$-Stable Waiting-Time Criteria (Sections 4.3–4.4)

Formalization of Sections 4.3 and 4.4 of Pilipenko and Tkachenko (`arXiv:2511.11076`), together
with concrete non-vacuous birth-and-death CTRW examples:

1. **Regularly varying tails (`\label{reg var tails}`)**: Karamata Abelian tail asymptotics
   $1 - \mathsf{E}\mathrm{e}^{-\tau_i^\pm} \sim \Gamma(1 - \alpha^\pm)(1 - F^\pm(a_i^\pm))$ for
   $\alpha^\pm \in (0, 1)$ and explosion/implosion criteria
   (`\eqref{eqn: reg.varying waiting times exp. condition}`, `\eqref{eqn: reg var imp. cond.}`).
2. **Positive $\alpha$-stable waiting times (`Stable waiting times`)**: small-scale defect
   equivalence $\Phi_i = 1 - \exp(-c a_i^{-\alpha}) \sim c a_i^{-\alpha}$ and general and
   homogeneous power-law criteria (`\eqref{eqn: heavy tailed waiting times exp. condition}`–
   `\eqref{eqn: heavy tailed waiting times imp. condition homog. case}`), plus the $\alpha = 1$
   correspondence remark (`stable_criteria_rpow_one`).
3. **Concrete non-vacuous examples**: explicit explosive ($p_i = 3/4, a_i = 2^i$) and implosive
   ($p_i = 1/4, a_i = 2^i$) birth-and-death CTRWs.

## Main declarations

* `one_sub_laplace_rescaled_regVar`, `explosionSeries_regVar_iff`,
  `implosionSeries_regVar_iff`.
* `jumpLaplaceDefect_stable_eq`, `jumpLaplaceDefect_stable_isEquivalent`,
  `explosionSeries_stable_iff`, `implosionSeries_stable_iff`,
  `explosionSeries_stable_homog_iff`, `implosionSeries_stable_homog_iff`,
  `stable_criteria_rpow_one`.
* `exampleRatesExplosive`, `exampleRatesImplosive`, `exampleRatesGeom`,
  `explosionSeriesConv_exampleRatesExplosive`, `implosionSeriesConv_exampleRatesImplosive`.

## Source correspondence

`Pilipenko-Tkachenko-arXiv.tex` (Sections 4.3–4.4, lines 290–337):
* `\eqref{eqn: reg.varying waiting times exp. condition}`: `explosionSeries_regVar_iff`.
* `\eqref{eqn: reg var imp. cond.}`: `implosionSeries_regVar_iff`.
* `\eqref{eqn: heavy tailed waiting times exp. condition}`–
  `\eqref{eqn: heavy tailed waiting times imp. condition homog. case}`:
  `explosionSeries_stable_iff`, `implosionSeries_stable_iff`,
  `explosionSeries_stable_homog_iff`, `implosionSeries_stable_homog_iff`,
  `stable_criteria_rpow_one`.

-/

public section

open MeasureTheory ProbabilityTheory TauCeti.Probability Set Filter
open scoped ENNReal Topology Asymptotics

namespace Papers.arxiv_2511_11076

/-! ### 1. Section 4.3: Waiting Times with Regularly Varying Tails (`\label{reg var tails}`) -/

private lemma ae_pos_of_measure_Ioi_zero_eq_one {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hpos : μ (Ioi 0) = 1) : ∀ᵐ x ∂μ, 0 < x := by
  rw [ae_iff, show {x : ℝ | ¬ 0 < x} = (Ioi (0 : ℝ))ᶜ by ext x; simp,
    prob_compl_eq_one_sub₀ measurableSet_Ioi.nullMeasurableSet, hpos]
  norm_num

private lemma eventually_bounds_of_isEquivalent_pos {u v : ℕ → ℝ}
    (huv : u ~[atTop] v) (hv : ∀ᶠ i in atTop, 0 < v i) :
    ∀ᶠ i in atTop, (1 / 2) * v i ≤ u i ∧ u i ≤ (3 / 2) * v i := by
  have hlim : Tendsto (fun i : ℕ ↦ u i / v i) atTop (𝓝 1) := by
    have h0 := (huv.isLittleO.tendsto_div_nhds_zero).add_const 1
    rw [zero_add] at h0
    refine h0.congr' ?_
    filter_upwards [hv] with i hvi
    dsimp only [Pi.sub_apply]
    rw [sub_div, div_self hvi.ne', sub_add_cancel]
  have hmem : ∀ᶠ i in atTop, u i / v i ∈ Ioo ((1 : ℝ) / 2) (3 / 2) :=
    hlim.eventually (Ioo_mem_nhds (by norm_num) (by norm_num))
  filter_upwards [hv, hmem] with i hvi h
  exact ⟨(lt_div_iff₀ hvi).mp h.1 |>.le, (div_lt_iff₀ hvi).mp h.2 |>.le⟩

/-- Karamata Abelian tail asymptotic for rescaled waiting times (Section 4.3):
$1 - \mathsf{E}\mathrm{e}^{-\tau_i^+} \sim \Gamma(1 - \alpha^+)\,\mu_0^+(a_i^+, \infty)$ as
$i \to \infty$. -/
theorem one_sub_laplace_rescaled_regVar
    {μ₀ : Measure ℝ} [IsProbabilityMeasure μ₀] (hμ₀ : μ₀ (Ioi 0) = 1)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hreg : Asymptotics.IsRegularlyVarying (fun x : ℝ ↦ μ₀.real (Ioi x)) (-α))
    {a : ℕ → ℝ} (ha : ∀ i : ℕ, 0 < a i) (ha_lim : Tendsto a atTop atTop) :
    (fun i : ℕ ↦ 1 - ∫ x : ℝ, Real.exp (-x) ∂(μ₀.map (fun x ↦ x / a i))) ~[atTop]
      (fun i : ℕ ↦ Real.Gamma (1 - α) * μ₀.real (Ioi (a i))) := by
  have hnn : ∀ᵐ x ∂μ₀, 0 ≤ x := (ae_pos_of_measure_Ioi_zero_eq_one hμ₀).mono fun _ h ↦ h.le
  refine (hreg.isEquivalent_one_sub_integral_exp_neg_inv_mul measurable_id
    hnn hα0 hα1 ha_lim).congr' (Eventually.of_forall fun i ↦ ?_) EventuallyEq.rfl
  dsimp only [Pi.sub_apply, id_eq]
  rw [integral_exp_neg_map_div μ₀ (ha i).ne']
  rfl

private lemma jumpLaplaceDefect_regVar_eventually_bounds
    {p : ℕ → ℝ} (hp : BirthDeathRatesValid p)
    {μ₀Plus μ₀Minus : Measure ℝ} [IsProbabilityMeasure μ₀Plus] [IsProbabilityMeasure μ₀Minus]
    (hμ₀Plus : μ₀Plus (Ioi 0) = 1) (hμ₀Minus : μ₀Minus (Ioi 0) = 1)
    {αPlus αMinus : ℝ} (hαPlus0 : 0 < αPlus) (hαPlus1 : αPlus < 1)
    (hαMinus0 : 0 < αMinus) (hαMinus1 : αMinus < 1)
    (hregPlus : Asymptotics.IsRegularlyVarying (fun x : ℝ ↦ μ₀Plus.real (Ioi x)) (-αPlus))
    (hregMinus : Asymptotics.IsRegularlyVarying (fun x : ℝ ↦ μ₀Minus.real (Ioi x)) (-αMinus))
    {aPlus aMinus : ℕ → ℝ} (haPlus : ∀ i : ℕ, 0 < aPlus i) (haMinus : ∀ i : ℕ, 0 < aMinus i)
    (haPlus_lim : Tendsto aPlus atTop atTop) (haMinus_lim : Tendsto aMinus atTop atTop) :
    ∃ c₁ > 0, ∃ c₂ > 0, ∀ᶠ i in atTop,
      c₁ * (p i * μ₀Plus.real (Ioi (aPlus i)) + (1 - p i) * μ₀Minus.real (Ioi (aMinus i))) ≤
        jumpLaplaceDefect p (fun i ↦ μ₀Plus.map (fun x ↦ x / aPlus i))
          (fun i ↦ μ₀Minus.map (fun x ↦ x / aMinus i)) i ∧
      jumpLaplaceDefect p (fun i ↦ μ₀Plus.map (fun x ↦ x / aPlus i))
        (fun i ↦ μ₀Minus.map (fun x ↦ x / aMinus i)) i ≤
        c₂ * (p i * μ₀Plus.real (Ioi (aPlus i)) + (1 - p i) * μ₀Minus.real (Ioi (aMinus i))) := by
  have hΓPlus : 0 < Real.Gamma (1 - αPlus) := Real.Gamma_pos_of_pos (by linarith)
  have hΓMinus : 0 < Real.Gamma (1 - αMinus) := Real.Gamma_pos_of_pos (by linarith)
  have hbPlus := eventually_bounds_of_isEquivalent_pos
    (one_sub_laplace_rescaled_regVar hμ₀Plus hαPlus0 hαPlus1 hregPlus haPlus haPlus_lim)
    ((haPlus_lim.eventually hregPlus.eventually_pos).mono fun _ h ↦ mul_pos hΓPlus h)
  have hbMinus := eventually_bounds_of_isEquivalent_pos
    (one_sub_laplace_rescaled_regVar hμ₀Minus hαMinus0 hαMinus1 hregMinus haMinus haMinus_lim)
    ((haMinus_lim.eventually hregMinus.eventually_pos).mono fun _ h ↦ mul_pos hΓMinus h)
  refine ⟨(1 / 2) * min (Real.Gamma (1 - αPlus)) (Real.Gamma (1 - αMinus)), by positivity,
    (3 / 2) * max (Real.Gamma (1 - αPlus)) (Real.Gamma (1 - αMinus)), by positivity, ?_⟩
  filter_upwards [hbPlus, hbMinus] with i ⟨hlo1, hhi1⟩ ⟨hlo2, hhi2⟩
  have ⟨hp_nn, hq_nn⟩ : 0 ≤ p i ∧ 0 ≤ 1 - p i := by
    rcases eq_or_ne i 0 with rfl | hi
    · rw [hp.1]; norm_num
    · obtain ⟨hp0, hp1⟩ := hp.2 i (Nat.one_le_iff_ne_zero.mpr hi)
      exact ⟨hp0.le, (sub_pos.mpr hp1).le⟩
  rw [jumpLaplaceDefect_eq_convex]
  have hmin1 := min_le_left (Real.Gamma (1 - αPlus)) (Real.Gamma (1 - αMinus))
  have hmin2 := min_le_right (Real.Gamma (1 - αPlus)) (Real.Gamma (1 - αMinus))
  have hmax1 := le_max_left (Real.Gamma (1 - αPlus)) (Real.Gamma (1 - αMinus))
  have hmax2 := le_max_right (Real.Gamma (1 - αPlus)) (Real.Gamma (1 - αMinus))
  have ht1 : 0 ≤ p i * μ₀Plus.real (Ioi (aPlus i)) := mul_nonneg hp_nn measureReal_nonneg
  have ht2 : 0 ≤ (1 - p i) * μ₀Minus.real (Ioi (aMinus i)) := mul_nonneg hq_nn measureReal_nonneg
  refine ⟨?_, ?_⟩
  · calc (1 / 2) * min (Real.Gamma (1 - αPlus)) (Real.Gamma (1 - αMinus)) *
          (p i * μ₀Plus.real (Ioi (aPlus i)) + (1 - p i) * μ₀Minus.real (Ioi (aMinus i)))
        ≤ p i * ((1 / 2) * (Real.Gamma (1 - αPlus) * μ₀Plus.real (Ioi (aPlus i)))) +
          (1 - p i) * ((1 / 2) * (Real.Gamma (1 - αMinus) * μ₀Minus.real (Ioi (aMinus i)))) := by
            nlinarith
      _ ≤ p i * (1 - ∫ x, Real.exp (-x) ∂(μ₀Plus.map (fun x ↦ x / aPlus i))) +
          (1 - p i) * (1 - ∫ x, Real.exp (-x) ∂(μ₀Minus.map (fun x ↦ x / aMinus i))) := by
            gcongr
  · calc p i * (1 - ∫ x, Real.exp (-x) ∂(μ₀Plus.map (fun x ↦ x / aPlus i))) +
          (1 - p i) * (1 - ∫ x, Real.exp (-x) ∂(μ₀Minus.map (fun x ↦ x / aMinus i)))
        ≤ p i * ((3 / 2) * (Real.Gamma (1 - αPlus) * μ₀Plus.real (Ioi (aPlus i)))) +
          (1 - p i) * ((3 / 2) * (Real.Gamma (1 - αMinus) * μ₀Minus.real (Ioi (aMinus i)))) := by
            gcongr
      _ ≤ (3 / 2) * max (Real.Gamma (1 - αPlus)) (Real.Gamma (1 - αMinus)) *
          (p i * μ₀Plus.real (Ioi (aPlus i)) + (1 - p i) * μ₀Minus.real (Ioi (aMinus i))) := by
            nlinarith

private lemma regVar_tail_mix_nonneg {p : ℕ → ℝ} (hp : BirthDeathRatesValid p)
    (μ₀Plus μ₀Minus : Measure ℝ) (aPlus aMinus : ℕ → ℝ) (i : ℕ) :
    0 ≤ p i * μ₀Plus.real (Ioi (aPlus i)) + (1 - p i) * μ₀Minus.real (Ioi (aMinus i)) := by
  rcases eq_or_ne i 0 with rfl | hi
  · rw [hp.1]; simp [measureReal_nonneg]
  · obtain ⟨hp0, hp1⟩ := hp.2 i (Nat.one_le_iff_ne_zero.mpr hi)
    have hq0 : 0 ≤ 1 - p i := (sub_pos.mpr hp1).le
    positivity [measureReal_nonneg (μ := μ₀Plus) (s := Ioi (aPlus i)),
      measureReal_nonneg (μ := μ₀Minus) (s := Ioi (aMinus i))]

/-- Explosion criterion for waiting times with regularly varying tails
(`\eqref{eqn: reg.varying waiting times exp. condition}`). -/
theorem explosionSeries_regVar_iff
    {p : ℕ → ℝ} (hp : BirthDeathRatesValid p)
    {μ₀Plus μ₀Minus : Measure ℝ} [IsProbabilityMeasure μ₀Plus] [IsProbabilityMeasure μ₀Minus]
    (hμ₀Plus : μ₀Plus (Ioi 0) = 1) (hμ₀Minus : μ₀Minus (Ioi 0) = 1)
    {αPlus αMinus : ℝ} (hαPlus0 : 0 < αPlus) (hαPlus1 : αPlus < 1)
    (hαMinus0 : 0 < αMinus) (hαMinus1 : αMinus < 1)
    (hregPlus : Asymptotics.IsRegularlyVarying (fun x : ℝ ↦ μ₀Plus.real (Ioi x)) (-αPlus))
    (hregMinus : Asymptotics.IsRegularlyVarying (fun x : ℝ ↦ μ₀Minus.real (Ioi x)) (-αMinus))
    {aPlus aMinus : ℕ → ℝ} (haPlus : ∀ i : ℕ, 0 < aPlus i) (haMinus : ∀ i : ℕ, 0 < aMinus i)
    (haPlus_lim : Tendsto aPlus atTop atTop) (haMinus_lim : Tendsto aMinus atTop atTop) :
    ExplosionSeriesConv p (fun i ↦ μ₀Plus.map (fun x ↦ x / aPlus i))
        (fun i ↦ μ₀Minus.map (fun x ↦ x / aMinus i)) ↔
      (∀ i : ℕ, Summable (fun k : ℕ ↦
        (∏ m ∈ Finset.Icc (i + 1) (i + k), (1 - p m)) /
          (∏ m ∈ Finset.Icc i (i + k), p m))) ∧
      Summable (fun i : ℕ ↦
        (p i * μ₀Plus.real (Ioi (aPlus i)) + (1 - p i) * μ₀Minus.real (Ioi (aMinus i))) *
          ∑' k : ℕ, (∏ m ∈ Finset.Icc (i + 1) (i + k), (1 - p m)) /
            (∏ m ∈ Finset.Icc i (i + k), p m)) := by
  obtain ⟨c₁, hc₁, _, _, hbnds⟩ := jumpLaplaceDefect_regVar_eventually_bounds hp hμ₀Plus hμ₀Minus
    hαPlus0 hαPlus1 hαMinus0 hαMinus1 hregPlus hregMinus haPlus haMinus haPlus_lim haMinus_lim
  exact explosionSeries_iff_of_defect_bounds hp
    (waitingLawsValid_rescaled hμ₀Plus hμ₀Minus haPlus haMinus)
    (regVar_tail_mix_nonneg hp μ₀Plus μ₀Minus aPlus aMinus) hc₁ hbnds

/-- Implosion criterion for waiting times with regularly varying tails
(`\eqref{eqn: reg var imp. cond.}`). -/
theorem implosionSeries_regVar_iff
    {p : ℕ → ℝ} (hp : BirthDeathRatesValid p)
    {μ₀Plus μ₀Minus : Measure ℝ} [IsProbabilityMeasure μ₀Plus] [IsProbabilityMeasure μ₀Minus]
    (hμ₀Plus : μ₀Plus (Ioi 0) = 1) (hμ₀Minus : μ₀Minus (Ioi 0) = 1)
    {αPlus αMinus : ℝ} (hαPlus0 : 0 < αPlus) (hαPlus1 : αPlus < 1)
    (hαMinus0 : 0 < αMinus) (hαMinus1 : αMinus < 1)
    (hregPlus : Asymptotics.IsRegularlyVarying (fun x : ℝ ↦ μ₀Plus.real (Ioi x)) (-αPlus))
    (hregMinus : Asymptotics.IsRegularlyVarying (fun x : ℝ ↦ μ₀Minus.real (Ioi x)) (-αMinus))
    {aPlus aMinus : ℕ → ℝ} (haPlus : ∀ i : ℕ, 0 < aPlus i) (haMinus : ∀ i : ℕ, 0 < aMinus i)
    (haPlus_lim : Tendsto aPlus atTop atTop) (haMinus_lim : Tendsto aMinus atTop atTop) :
    ImplosionSeriesConv p (fun i ↦ μ₀Plus.map (fun x ↦ x / aPlus i))
        (fun i ↦ μ₀Minus.map (fun x ↦ x / aMinus i)) ↔
      Summable (fun i : ℕ ↦
        (p (i + 1) * μ₀Plus.real (Ioi (aPlus (i + 1))) +
          (1 - p (i + 1)) * μ₀Minus.real (Ioi (aMinus (i + 1)))) *
          ∑ k ∈ Finset.range (i + 1),
            (∏ m ∈ Finset.Icc (k + 1) i, p m) /
              (∏ m ∈ Finset.Icc (k + 1) (i + 1), (1 - p m))) ∧
      ¬ Summable (scaleStep p) := by
  obtain ⟨c₁, hc₁, _, _, hbnds⟩ := jumpLaplaceDefect_regVar_eventually_bounds hp hμ₀Plus hμ₀Minus
    hαPlus0 hαPlus1 hαMinus0 hαMinus1 hregPlus hregMinus haPlus haMinus haPlus_lim haMinus_lim
  exact implosionSeries_iff_of_defect_bounds hp
    (waitingLawsValid_rescaled hμ₀Plus hμ₀Minus haPlus haMinus)
    (regVar_tail_mix_nonneg hp μ₀Plus μ₀Minus aPlus aMinus) hc₁ hbnds

/-! ### 2. Section 4.4: Stable Waiting Times (`Stable waiting times`) -/

/-- Exact Laplace transform defect for rescaled positive $\alpha$-stable waiting times:
$\Phi_i = 1 - \exp(-c a_i^{-\alpha})$. -/
theorem jumpLaplaceDefect_stable_eq
    (p : ℕ → ℝ) {μ₀ : Measure ℝ} {α c : ℝ}
    (hlaplace : ∀ s : ℝ, 0 < s → ∫ x : ℝ, Real.exp (-s * x) ∂μ₀ = Real.exp (-c * s ^ α))
    {a : ℕ → ℝ} (ha : ∀ i : ℕ, 0 < a i) (i : ℕ) :
    jumpLaplaceDefect p (fun i ↦ μ₀.map (fun x ↦ x / a i))
        (fun i ↦ μ₀.map (fun x ↦ x / a i)) i =
      1 - Real.exp (-c * (a i)⁻¹ ^ α) := by
  rw [jumpLaplaceDefect_eq_convex, integral_exp_neg_map_div μ₀ (ha i).ne',
    hlaplace (a i)⁻¹ (inv_pos.mpr (ha i))]
  ring

/-- Small-scale asymptotic equivalence for rescaled positive $\alpha$-stable waiting times
(Section 4.4, line 315): $\Phi_i \sim c a_i^{-\alpha}$ as $a_i \to \infty$. -/
theorem jumpLaplaceDefect_stable_isEquivalent
    (p : ℕ → ℝ) {μ₀ : Measure ℝ} {α c : ℝ} (hα0 : 0 < α) (hc : 0 < c)
    (hlaplace : ∀ s : ℝ, 0 < s → ∫ x : ℝ, Real.exp (-s * x) ∂μ₀ = Real.exp (-c * s ^ α))
    {a : ℕ → ℝ} (ha : ∀ i : ℕ, 0 < a i) (ha_lim : Tendsto a atTop atTop) :
    jumpLaplaceDefect p (fun i ↦ μ₀.map (fun x ↦ x / a i))
        (fun i ↦ μ₀.map (fun x ↦ x / a i)) ~[atTop]
      (fun i : ℕ ↦ c * (a i)⁻¹ ^ α) := by
  have hd : HasDerivAt (fun u : ℝ ↦ Real.exp (-c * u)) (-c) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).const_mul (-c)).exp
  have hsl : Tendsto (fun u : ℝ ↦ (1 - Real.exp (-c * u)) / (c * u)) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    have h0 := hd.tendsto_slope_zero.neg.div_const c
    rw [neg_neg, div_self hc.ne'] at h0
    refine (h0.congr fun u ↦ ?_).mono_left (nhdsWithin_mono _ fun _ hu ↦ ne_of_gt hu)
    simp only [zero_add, mul_zero, Real.exp_zero, smul_eq_mul]
    rw [div_eq_inv_mul, div_eq_inv_mul]; ring
  have hrpow_lim : Tendsto (fun i : ℕ ↦ (a i)⁻¹ ^ α) atTop (𝓝[>] (0 : ℝ)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, Eventually.of_forall fun i ↦ Real.rpow_pos_of_pos (inv_pos.mpr (ha i)) α⟩
    have hlim0 : Tendsto (fun i : ℕ ↦ (a i)⁻¹ ^ α) atTop (𝓝 ((0 : ℝ) ^ α)) :=
      (Real.continuous_rpow_const hα0.le).continuousAt.tendsto.comp
        ((tendsto_inv_atTop_nhdsGT_zero.comp ha_lim).mono_right nhdsWithin_le_nhds)
    rwa [Real.zero_rpow hα0.ne'] at hlim0
  refine Asymptotics.isEquivalent_of_tendsto_one ((hsl.comp hrpow_lim).congr fun i ↦ ?_)
  dsimp only [Function.comp_apply, Pi.div_apply]
  rw [jumpLaplaceDefect_stable_eq p hlaplace ha i]

private lemma summable_stable_defect_mul_iff
    {α c : ℝ} (hc : 0 < c) {a b : ℕ → ℝ} (ha : ∀ i : ℕ, 0 < a i) (hb_ge : ∀ i : ℕ, 1 ≤ b i) :
    Summable (fun i : ℕ ↦ (1 - Real.exp (-c * (a i)⁻¹ ^ α)) * b i) ↔
      Summable (fun i : ℕ ↦ (1 / (a i) ^ α) * b i) := by
  have hb_nn : ∀ i : ℕ, 0 ≤ b i := fun i ↦ zero_le_one.trans (hb_ge i)
  have hrpow_pos : ∀ i : ℕ, 0 < (a i)⁻¹ ^ α := fun i ↦
    Real.rpow_pos_of_pos (inv_pos.mpr (ha i)) α
  have hrpow_eq : ∀ i : ℕ, (a i)⁻¹ ^ α = 1 / (a i) ^ α := fun i ↦ by
    rw [Real.inv_rpow (ha i).le, inv_eq_one_div]
  have hterm_nn : ∀ i : ℕ, 0 ≤ 1 - Real.exp (-c * (a i)⁻¹ ^ α) := fun i ↦ by
    linarith [Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc.le) (hrpow_pos i).le)]
  constructor
  · intro hsum
    have hlim : Tendsto (fun i : ℕ ↦ 1 - Real.exp (-c * (a i)⁻¹ ^ α)) atTop (𝓝 0) :=
      squeeze_zero hterm_nn (fun i ↦ le_mul_of_one_le_right (hterm_nn i) (hb_ge i))
        hsum.tendsto_atTop_zero
    have hev : ∀ᶠ i in atTop, c * (a i)⁻¹ ^ α ≤ 1 := by
      filter_upwards [hlim.eventually (gt_mem_nhds (sub_pos.mpr (Real.exp_lt_one_iff.mpr
        (by norm_num : (-1 : ℝ) < 0))))] with i hi
      linarith [Real.exp_lt_exp.mp (show Real.exp (-1) < Real.exp (-c * (a i)⁻¹ ^ α) by linarith)]
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hev
    have h1 : Summable (fun d : ℕ ↦ (1 - Real.exp (-c * (a (d + N))⁻¹ ^ α)) * b (d + N)) :=
      (summable_nat_add_iff N (f := fun i ↦ (1 - Real.exp (-c * (a i)⁻¹ ^ α)) * b i)).mpr hsum
    rw [← summable_nat_add_iff N (f := fun i ↦ (1 / (a i) ^ α) * b i)]
    refine Summable.of_nonneg_of_le (fun d ↦ mul_nonneg (div_nonneg zero_le_one
        (Real.rpow_nonneg (ha _).le α)) (hb_nn _)) (fun d ↦ ?_) (h1.mul_left (2 / c))
    set x := c * (a (d + N))⁻¹ ^ α
    have hx0 : 0 ≤ x := mul_nonneg hc.le (hrpow_pos _).le
    have hx1 : x ≤ 1 := hN (d + N) (Nat.le_add_left N d)
    have hexp1 : (x + 1) * Real.exp (-x) ≤ 1 := by
      calc (x + 1) * Real.exp (-x) ≤ Real.exp x * Real.exp (-x) :=
            mul_le_mul_of_nonneg_right (Real.add_one_le_exp x) (Real.exp_pos (-x)).le
        _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have h2x : x ≤ 2 * (1 - Real.exp (-x)) := by nlinarith
    have hneg : -(c * (a (d + N))⁻¹ ^ α) = -c * (a (d + N))⁻¹ ^ α := (neg_mul _ _).symm
    dsimp only [x] at h2x; rw [hneg] at h2x; rw [← hrpow_eq]
    calc (a (d + N))⁻¹ ^ α * b (d + N)
        = (2 / c) * ((1 / 2) * (c * (a (d + N))⁻¹ ^ α) * b (d + N)) := by
            field_simp [hc.ne']
      _ ≤ (2 / c) * ((1 - Real.exp (-c * (a (d + N))⁻¹ ^ α)) * b (d + N)) := by
            gcongr
            · exact hb_nn _
            · linarith
  · intro hsum
    refine Summable.of_nonneg_of_le (fun i ↦ mul_nonneg (hterm_nn i) (hb_nn i)) (fun i ↦ ?_)
      (hsum.mul_left c)
    rw [← hrpow_eq]
    calc (1 - Real.exp (-c * (a i)⁻¹ ^ α)) * b i
        ≤ (c * (a i)⁻¹ ^ α) * b i := mul_le_mul_of_nonneg_right
            (by linarith [Real.add_one_le_exp (-c * (a i)⁻¹ ^ α)]) (hb_nn i)
      _ = c * ((a i)⁻¹ ^ α * b i) := by ring

/-- Explosion criterion for positive $\alpha$-stable waiting times
(`\eqref{eqn: heavy tailed waiting times exp. condition}`). -/
theorem explosionSeries_stable_iff
    {p a : ℕ → ℝ} (hp : BirthDeathRatesValid p) (ha : ∀ i : ℕ, 0 < a i)
    {μ₀ : Measure ℝ} [IsProbabilityMeasure μ₀] (hμ₀ : μ₀ (Ioi 0) = 1)
    {α c : ℝ} (hc : 0 < c)
    (hlaplace : ∀ s : ℝ, 0 < s → ∫ x : ℝ, Real.exp (-s * x) ∂μ₀ = Real.exp (-c * s ^ α)) :
    ExplosionSeriesConv p (fun i ↦ μ₀.map (fun x ↦ x / a i))
        (fun i ↦ μ₀.map (fun x ↦ x / a i)) ↔
      (∀ i : ℕ, Summable (fun k : ℕ ↦
        (∏ m ∈ Finset.Icc (i + 1) (i + k), (1 - p m)) /
          (∏ m ∈ Finset.Icc i (i + k), p m))) ∧
      Summable (fun i : ℕ ↦ (1 / (a i) ^ α) *
        ∑' k : ℕ, (∏ m ∈ Finset.Icc (i + 1) (i + k), (1 - p m)) /
          (∏ m ∈ Finset.Icc i (i + k), p m)) := by
  rw [(explosionSeries_eq_tsum_defect hp (waitingLawsValid_rescaled hμ₀ hμ₀ ha ha)).1]
  simp only [jumpLaplaceDefect_stable_eq p hlaplace ha]
  exact and_congr_right fun hinner ↦ summable_stable_defect_mul_iff hc ha fun i ↦
    (one_le_explosion_inner_zero hp i).trans
      ((hinner i).le_tsum 0 fun k _ ↦ explosion_inner_nonneg hp i k)

/-- Implosion criterion for positive $\alpha$-stable waiting times
(`\eqref{eqn: heavy tailed waiting times imp. condition}`). -/
theorem implosionSeries_stable_iff
    {p a : ℕ → ℝ} (hp : BirthDeathRatesValid p) (ha : ∀ i : ℕ, 0 < a i)
    {μ₀ : Measure ℝ} [IsProbabilityMeasure μ₀] (hμ₀ : μ₀ (Ioi 0) = 1)
    {α c : ℝ} (hc : 0 < c)
    (hlaplace : ∀ s : ℝ, 0 < s → ∫ x : ℝ, Real.exp (-s * x) ∂μ₀ = Real.exp (-c * s ^ α)) :
    ImplosionSeriesConv p (fun i ↦ μ₀.map (fun x ↦ x / a i))
        (fun i ↦ μ₀.map (fun x ↦ x / a i)) ↔
      Summable (fun i : ℕ ↦ (1 / (a (i + 1)) ^ α) *
        ∑ k ∈ Finset.range (i + 1),
          (∏ m ∈ Finset.Icc (k + 1) i, p m) /
            (∏ m ∈ Finset.Icc (k + 1) (i + 1), (1 - p m))) ∧
      ¬ Summable (scaleStep p) := by
  rw [(implosionSeries_eq_tsum_defect hp (waitingLawsValid_rescaled hμ₀ hμ₀ ha ha)).1]
  simp only [jumpLaplaceDefect_stable_eq p hlaplace ha]
  exact and_congr_left fun _ ↦
    summable_stable_defect_mul_iff hc (fun i ↦ ha (i + 1)) (one_le_implosion_inner_sum hp)

/-- Homogeneous explosion criterion for positive $\alpha$-stable waiting times
(`\eqref{eqn: heavy tailed waiting times exp. condition homog. case}`). -/
theorem explosionSeries_stable_homog_iff
    {p a : ℕ → ℝ} (hp : BirthDeathRatesValid p) (ha : ∀ i : ℕ, 0 < a i)
    {μ₀ : Measure ℝ} [IsProbabilityMeasure μ₀] (hμ₀ : μ₀ (Ioi 0) = 1)
    {α c : ℝ} (hc : 0 < c)
    (hlaplace : ∀ s : ℝ, 0 < s → ∫ x : ℝ, Real.exp (-s * x) ∂μ₀ = Real.exp (-c * s ^ α))
    {p₀ : ℝ} (hp₀0 : 0 < p₀) (hp₀1 : p₀ < 1) (hhom : ∀ i : ℕ, 1 ≤ i → p i = p₀) :
    ExplosionSeriesConv p (fun i ↦ μ₀.map (fun x ↦ x / a i))
        (fun i ↦ μ₀.map (fun x ↦ x / a i)) ↔
      Summable (fun i : ℕ ↦ 1 / (a i) ^ α) ∧ 1 - p₀ < p₀ := by
  rw [explosionSeries_stable_iff hp ha hμ₀ hc hlaplace,
    homog_explosion_criterion_iff hp hp₀0 hp₀1 hhom]

/-- Homogeneous implosion criteria for positive $\alpha$-stable waiting times
(`\eqref{eqn: heavy tailed waiting times imp. condition homog. case}`). -/
theorem implosionSeries_stable_homog_iff
    {p a : ℕ → ℝ} (hp : BirthDeathRatesValid p) (ha : ∀ i : ℕ, 0 < a i)
    {μ₀ : Measure ℝ} [IsProbabilityMeasure μ₀] (hμ₀ : μ₀ (Ioi 0) = 1)
    {α c : ℝ} (hc : 0 < c)
    (hlaplace : ∀ s : ℝ, 0 < s → ∫ x : ℝ, Real.exp (-s * x) ∂μ₀ = Real.exp (-c * s ^ α))
    {p₀ : ℝ} (hp₀0 : 0 < p₀) (hp₀1 : p₀ < 1) (hhom : ∀ i : ℕ, 1 ≤ i → p i = p₀) :
    ImplosionSeriesConv p (fun i ↦ μ₀.map (fun x ↦ x / a i))
        (fun i ↦ μ₀.map (fun x ↦ x / a i)) ↔
      (Summable (fun i : ℕ ↦ 1 / (a i) ^ α) ∧ p₀ < 1 - p₀) ∨
        (Summable (fun i : ℕ ↦ (i : ℝ) / (a i) ^ α) ∧ p₀ = 1 - p₀) := by
  rw [implosionSeries_stable_iff hp ha hμ₀ hc hlaplace,
    homog_implosion_criterion_iff
      (fun i ↦ div_nonneg zero_le_one (Real.rpow_nonneg (ha i).le α)) hp₀0 hp₀1 hhom]
  simp only [mul_one_div, summable_nat_add_iff 1 (f := fun i : ℕ ↦ 1 / (a i) ^ α),
    summable_nat_add_iff 1 (f := fun i : ℕ ↦ (i : ℝ) / (a i) ^ α)]

/-- Remark at the end of Section 4.4 (line 335): at $\alpha = 1$, the power-law weights
$1 / a_i^\alpha$ and $i / a_i^\alpha$ coincide with the Markov weights $1 / a_i$ and $i / a_i$. -/
theorem stable_criteria_rpow_one (a : ℕ → ℝ) (i : ℕ) :
    1 / (a i) ^ (1 : ℝ) = 1 / a i ∧ (i : ℝ) / (a i) ^ (1 : ℝ) = (i : ℝ) / a i := by
  simp [Real.rpow_one]

/-! ### 3. Non-Vacuous Intended-Domain Concrete Examples -/

/-- Homogeneous right-biased transition probabilities ($p_0 = 1$, $p_i = 3/4$ for $i \ge 1$). -/
noncomputable def exampleRatesExplosive (i : ℕ) : ℝ := if i = 0 then 1 else 3 / 4

/-- Homogeneous left-biased transition probabilities ($p_0 = 1$, $p_i = 1/4$ for $i \ge 1$). -/
noncomputable def exampleRatesImplosive (i : ℕ) : ℝ := if i = 0 then 1 else 1 / 4

/-- Geometric jump-rate sequence $a_i = 2^i > 0$. -/
noncomputable def exampleRatesGeom (i : ℕ) : ℝ := (2 : ℝ) ^ i

lemma birthDeathRatesValid_exampleRatesExplosive : BirthDeathRatesValid exampleRatesExplosive :=
  ⟨by simp [exampleRatesExplosive], fun i hi ↦ by
    simp only [exampleRatesExplosive, show i ≠ 0 by omega, ↓reduceIte]; norm_num⟩

lemma birthDeathRatesValid_exampleRatesImplosive : BirthDeathRatesValid exampleRatesImplosive :=
  ⟨by simp [exampleRatesImplosive], fun i hi ↦ by
    simp only [exampleRatesImplosive, show i ≠ 0 by omega, ↓reduceIte]; norm_num⟩

lemma waitingLawsValid_exampleRatesGeom :
    WaitingLawsValid (fun i ↦ expMeasure (exampleRatesGeom i))
      (fun i ↦ expMeasure (exampleRatesGeom i)) :=
  waitingLawsValid_expMeasure fun i ↦ by unfold exampleRatesGeom; positivity

private lemma summable_one_div_exampleRatesGeom :
    Summable (fun i : ℕ ↦ 1 / exampleRatesGeom i) := by
  rw [show (fun i : ℕ ↦ 1 / exampleRatesGeom i) = fun i : ℕ ↦ ((1 : ℝ) / 2) ^ i by
    ext i; unfold exampleRatesGeom; rw [one_div, ← inv_pow]; norm_num]
  exact summable_geometric_of_lt_one (by norm_num) (by norm_num)

/-- Concrete explosive Markov birth-and-death CTRW ($p_i = 3/4$, $a_i = 2^i$). -/
theorem explosionSeriesConv_exampleRatesExplosive :
    ExplosionSeriesConv exampleRatesExplosive
      (fun i ↦ expMeasure (exampleRatesGeom i)) (fun i ↦ expMeasure (exampleRatesGeom i)) :=
  (explosionSeries_expMeasure_homog_iff birthDeathRatesValid_exampleRatesExplosive
    (fun i ↦ by unfold exampleRatesGeom; positivity) (p₀ := 3 / 4) (by norm_num) (by norm_num)
    (fun i hi ↦ by simp [exampleRatesExplosive, show i ≠ 0 by omega])).mpr
    ⟨summable_one_div_exampleRatesGeom, by norm_num⟩

/-- The explosive Markov example ($p_i = 3/4$, $a_i = 2^i$) does not implode. -/
theorem not_implosionSeriesConv_exampleRatesExplosive :
    ¬ ImplosionSeriesConv exampleRatesExplosive
      (fun i ↦ expMeasure (exampleRatesGeom i)) (fun i ↦ expMeasure (exampleRatesGeom i)) := by
  rw [implosionSeries_expMeasure_homog_iff birthDeathRatesValid_exampleRatesExplosive
    (fun i ↦ by unfold exampleRatesGeom; positivity) (p₀ := 3 / 4) (by norm_num) (by norm_num)
    (fun i hi ↦ by simp [exampleRatesExplosive, show i ≠ 0 by omega])]; norm_num

/-- Concrete implosive Markov birth-and-death CTRW ($p_i = 1/4$, $a_i = 2^i$). -/
theorem implosionSeriesConv_exampleRatesImplosive :
    ImplosionSeriesConv exampleRatesImplosive
      (fun i ↦ expMeasure (exampleRatesGeom i)) (fun i ↦ expMeasure (exampleRatesGeom i)) :=
  (implosionSeries_expMeasure_homog_iff birthDeathRatesValid_exampleRatesImplosive
    (fun i ↦ by unfold exampleRatesGeom; positivity) (p₀ := 1 / 4) (by norm_num) (by norm_num)
    (fun i hi ↦ by simp [exampleRatesImplosive, show i ≠ 0 by omega])).mpr
    (Or.inl ⟨(summable_nat_add_iff 1).mpr summable_one_div_exampleRatesGeom, by norm_num⟩)

/-- The implosive Markov example ($p_i = 1/4$, $a_i = 2^i$) does not explode. -/
theorem not_explosionSeriesConv_exampleRatesImplosive :
    ¬ ExplosionSeriesConv exampleRatesImplosive
      (fun i ↦ expMeasure (exampleRatesGeom i)) (fun i ↦ expMeasure (exampleRatesGeom i)) := by
  rw [explosionSeries_expMeasure_homog_iff birthDeathRatesValid_exampleRatesImplosive
    (fun i ↦ by unfold exampleRatesGeom; positivity) (p₀ := 1 / 4) (by norm_num) (by norm_num)
    (fun i hi ↦ by simp [exampleRatesImplosive, show i ≠ 0 by omega])]; norm_num

end Papers.arxiv_2511_11076
