module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yan Dolinsky, "Exponential hedging for the
   Ornstein–Uhlenbeck process in the presence of linear price impact", arXiv:2509.25472,
   https://arxiv.org/abs/2509.25472, DOI: https://doi.org/10.1017/jpr.2026.10124. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.StochasticCalculus.Girsanov
public import Papers.arxiv_2509_25472.MarketModel
public import TauCeti.InformationTheory.KullbackLeibler.ChangeOfReference

import PaperLib.Probability.StochasticCalculus.ItoFormula.ItoProcess
import PaperLib.Probability.StochasticCalculus.MartingaleRepresentation
import PaperLib.Probability.StochasticCalculus.StochasticExpSDE
import TauCeti.InformationTheory.KullbackLeibler.Tilted
import TauCeti.Probability.BrownianMotion.RunningMaximum
import TauCeti.Probability.Distributions.Gaussian.ChiSquared
import TauCeti.Probability.Independence.CondExp

/-!
# Hitsuda–Girsanov Reference Measure, Log-Density, and Supremum Exponential Bounds

This module proves the measure-change and Gaussian supremum moment foundations from Section 2 of
`arXiv:2509.25472`:

1. Subinterval Novikov integrability for the Ornstein–Uhlenbeck drift on intervals of length
   $< 2$, and the time-sliced global Novikov martingale property of
   $\mathcal{E}(-H \bullet W)_{t \wedge T}$.
2. The equivalent Hitsuda–Girsanov reference probability measure $\hat{\mathbb{P}}$
   (`refMeasure`), the $\hat{\mathbb{P}}$-Brownian motion $\hat{B}_t$ (`ouRefBrownian`)
   coinciding with $B_t = S_t - S_0$ on $[0, T]$, and the stochastic-integral and pathwise Itô
   representations of $X = \log(\mathrm{d}P/\mathrm{d}\hat{P})$ (`ouLogDensity` and
   `ouLogDensityPathwise`), together with Radon–Nikodym recovery and log-likelihood chain rules.
3. Path-supremum Gaussian exponential square-integrability (`integrable_exp_mul_pathSupSq_of_lt`,
   `exists_integrable_exp_mul_sup_sq_brownian`, `exists_integrable_exp_mul_sup_sq_ouStockPrice`)
   and a canonical `[Nontrivial]` Wiener-space instantiation.

## Source correspondence

* Section 2, lines 270–325 and `\eqref{1}` of `arxiv.tex`.
-/

@[expose] public section

noncomputable section

open Filter Finset InformationTheory MeasureTheory ProbabilityTheory Real Set
  TauCeti TauCeti.Probability
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2509_25472

section HitsudaGirsanovAndBounds

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- Mean-reversion drift $H_t(\omega) = \mu - S_t(\omega) = \mu - S_0 - B_t(\omega)$ of the
normalized Ornstein–Uhlenbeck risky asset (`dB_t = dW_t + H_t dt`). -/
def ouDrift (μ S₀ : ℝ) (W : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  μ - ouStockPrice μ S₀ W t ω

/-- Function-level unfolding lemma for `ouDrift`. -/
theorem ouDrift_def (μ S₀ : ℝ) (W : ℝ≥0 → Ω → ℝ) :
    ouDrift μ S₀ W = fun t ω ↦ μ - ouStockPrice μ S₀ W t ω := rfl

/-- Pointwise evaluation formula for `ouDrift`. -/
@[simp, grind =]
theorem ouDrift_apply (μ S₀ : ℝ) (W : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    ouDrift μ S₀ W t ω = μ - ouStockPrice μ S₀ W t ω := rfl

/-- Expression of `ouDrift` in terms of the centered increment process $B_t = S_t - S_0$:
`ouDrift μ S₀ W t ω = μ - S₀ - ouCenteredPrice μ S₀ W t ω`. -/
theorem ouDrift_eq_sub_ouCenteredPrice (μ S₀ : ℝ) (W : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    ouDrift μ S₀ W t ω = μ - S₀ - ouCenteredPrice μ S₀ W t ω := by
  rw [ouDrift_apply, ouCenteredPrice_apply]; ring

/-- When `W` has everywhere continuous sample paths, `ouDrift μ S₀ W` belongs to
`LocallyBrownianIntegrable ℱ P`. -/
theorem locallyBrownianIntegrable_ouDrift {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {W : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hWc : ∀ ω, Continuous fun t : ℝ≥0 ↦ W t ω) (μ S₀ : ℝ) :
    LocallyBrownianIntegrable ℱ P (ouDrift μ S₀ W) := by
  have hadp : StronglyAdapted ℱ (ouDrift μ S₀ W) := fun t ↦
    stronglyMeasurable_const.sub
      (stronglyAdapted_ouStockPrice μ S₀ (fun s ↦ (hW.adapted s).stronglyMeasurable) hWc t)
  have hcont : ∀ ω, Continuous fun t : ℝ≥0 ↦ ouDrift μ S₀ W t ω := fun ω ↦
    continuous_const.sub (continuous_ouStockPrice μ S₀ (hWc ω))
  have hpred : IsStronglyPredictable ℱ (ouDrift μ S₀ W) :=
    hadp.isStronglyPredictable_of_continuous hcont
  refine ⟨hpred, .of_forall fun ω T ↦ ?_⟩
  rw [NNReal.comap_volume_restrict_Ioc, ← nnvolume_def]
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Icc (0 : ℝ≥0) T) (hcont ω).continuousOn
  have : IsFiniteMeasure (nnvolume.restrict (Ioc 0 T)) :=
    ⟨by rw [Measure.restrict_apply_univ, nnvolume_Ioc]; exact ENNReal.coe_lt_top⟩
  exact MemLp.of_bound ((hcont ω).measurable.aestronglyMeasurable) C
    ((ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦ hC s ⟨bot_le, hs.2⟩)

/-- Subinterval Novikov integrability for the Ornstein–Uhlenbeck drift: on any interval
$(a, b]$ of length $b - a < 2$, $\exp\bigl(\frac{1}{2}\int_{(a, b]} H_s^2\,\mathrm{d}s\bigr)$
is $P$-integrable. -/
theorem novikov_ouDrift_subinterval {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {W : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hWc : ∀ ω, Continuous fun t : ℝ≥0 ↦ W t ω) (μ S₀ : ℝ)
    {a b : ℝ≥0} (hab : (b : ℝ) - (a : ℝ) < 2) :
    Integrable (fun ω ↦ Real.exp ((1 / 2) *
      ∫ s in Ioc a b, (ouDrift μ S₀ W s ω) ^ 2 ∂nnvolume)) P := by
  have : IsProbabilityMeasure P := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hB : IsBrownianReal W P := ⟨hW.toIsPreBrownianReal, .of_forall hWc⟩
  have hH_loc := locallyBrownianIntegrable_ouDrift hW hWc μ S₀
  rcases le_or_gt b a with hba | hab_pos
  · have hempty : Ioc a b = ∅ := Ioc_eq_empty (not_lt.mpr hba)
    simp [hempty]
  · let Δ : ℝ := (b : ℝ) - (a : ℝ)
    have hΔ_pos : 0 < Δ := sub_pos.mpr (NNReal.coe_lt_coe.mpr hab_pos)
    have hc_lt : Δ / 2 < 1 := by dsimp [Δ]; linarith
    have hc_nn : 0 ≤ Δ / 2 := by positivity
    have hba_ne : (b - a : ℝ≥0) ≠ 0 := (tsub_pos_of_lt hab_pos).ne'
    have hinv_ne : (((b - a : ℝ≥0) : ℝ≥0∞))⁻¹ ≠ ∞ :=
      ENNReal.inv_ne_top.mpr (ENNReal.coe_ne_zero.mpr hba_ne)
    let ν : Measure ℝ≥0 := ((b - a : ℝ≥0) : ℝ≥0∞)⁻¹ • (nnvolume.restrict (Ioc a b))
    have hba_coe : ((b - a : ℝ≥0) : ℝ) = Δ := NNReal.coe_sub hab_pos.le
    have hν_prob : IsProbabilityMeasure ν := by
      refine ⟨?_⟩
      dsimp [ν]
      rw [smul_apply, Measure.restrict_apply_univ, nnvolume_Ioc, smul_eq_mul,
        ENNReal.inv_mul_cancel (ENNReal.coe_ne_zero.mpr hba_ne) ENNReal.coe_ne_top]
    have hjensen (ω : Ω) :
        Real.exp ((1 / 2) * ∫ s in Ioc a b, (ouDrift μ S₀ W s ω) ^ 2 ∂nnvolume) ≤
          ∫ s, Real.exp ((Δ / 2) * (ouDrift μ S₀ W s ω) ^ 2) ∂ν := by
      have hcont_s : Continuous (fun s : ℝ≥0 ↦ ouDrift μ S₀ W s ω) :=
        continuous_const.sub (continuous_ouStockPrice μ S₀ (hWc ω))
      have hint_f : Integrable (fun s : ℝ≥0 ↦ (Δ / 2) * (ouDrift μ S₀ W s ω) ^ 2) ν := by
        obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc a b)
          ((continuous_const.mul (hcont_s.pow 2)).continuousOn)
        exact (IntegrableOn.of_bound (by rw [nnvolume_Ioc]; exact ENNReal.coe_lt_top)
          ((continuous_const.mul (hcont_s.pow 2)).aestronglyMeasurable) C
          ((ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦
            hC s ⟨hs.1.le, hs.2⟩)).smul_measure hinv_ne
      have hint_ef : Integrable (fun s : ℝ≥0 ↦
          Real.exp ((Δ / 2) * (ouDrift μ S₀ W s ω) ^ 2)) ν := by
        obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc a b)
          ((Real.continuous_exp.comp (continuous_const.mul (hcont_s.pow 2))).continuousOn)
        exact (IntegrableOn.of_bound (by rw [nnvolume_Ioc]; exact ENNReal.coe_lt_top)
          ((Real.continuous_exp.comp
            (continuous_const.mul (hcont_s.pow 2))).aestronglyMeasurable) C
          ((ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦
            hC s ⟨hs.1.le, hs.2⟩)).smul_measure hinv_ne
      have hmean : ∫ s, (Δ / 2) * (ouDrift μ S₀ W s ω) ^ 2 ∂ν =
          (1 / 2) * ∫ s in Ioc a b, (ouDrift μ S₀ W s ω) ^ 2 ∂nnvolume := by
        dsimp [ν]
        rw [integral_smul_measure, integral_const_mul, ENNReal.toReal_inv,
          ENNReal.coe_toReal, hba_coe, smul_eq_mul, ← mul_assoc]
        congr 1
        field_simp [hΔ_pos.ne']
      rw [← hmean]
      exact convexOn_exp.map_integral_le continuous_exp.continuousOn isClosed_univ
        (by simp) hint_f hint_ef
    have hm_le (s : ℝ≥0) : |μ - ornsteinUhlenbeckMean 1 μ s S₀| ≤ |S₀ - μ| := by
      rw [ornsteinUhlenbeckMean_apply, show μ - (μ + Real.exp (-1 * (s : ℝ)) * (S₀ - μ)) =
        -Real.exp (-(s : ℝ)) * (S₀ - μ) by simp [neg_mul], abs_mul, abs_neg,
        abs_of_pos (Real.exp_pos _)]
      exact mul_le_of_le_one_left (abs_nonneg _)
        (Real.exp_le_one_iff.mpr (by linarith [s.coe_nonneg]))
    let ε : ℝ := (1 - Δ / 2) / (2 * (Δ / 2) + 1)
    have hε_pos : 0 < ε := div_pos (by linarith) (by linarith)
    let α_max : ℝ := (Δ / 2) * (1 + ε) * (1 / 2)
    have h2α_lt : 2 * α_max < 1 := by
      dsimp [α_max, ε]
      have hpos : 0 < 2 * (Δ / 2) + 1 := by linarith
      rw [show 1 + (1 - Δ / 2) / (2 * (Δ / 2) + 1) = (Δ / 2 + 2) / (2 * (Δ / 2) + 1) by
        field_simp; ring]
      have : 2 * ((Δ / 2) * ((Δ / 2 + 2) / (2 * (Δ / 2) + 1)) * (1 / 2)) =
          ((Δ / 2) * (Δ / 2 + 2)) / (2 * (Δ / 2) + 1) := by ring
      rw [this, div_lt_one hpos]
      nlinarith
    have h2α_nn : 0 ≤ 2 * α_max := by dsimp [α_max]; positivity
    have hpoint_bound (s : ℝ≥0) :
        ∫⁻ ω, ENNReal.ofReal (Real.exp ((Δ / 2) * (ouDrift μ S₀ W s ω) ^ 2)) ∂P ≤
          ENNReal.ofReal (Real.exp ((Δ / 2) * (1 + 1 / ε) * (S₀ - μ) ^ 2) *
            (1 - 2 * α_max) ^ (-1 / 2 : ℝ)) := by
      have hlaw : HasLaw (ouStockPrice μ S₀ W s)
          (gaussianReal (ornsteinUhlenbeckMean 1 μ s S₀) (ornsteinUhlenbeckVar 1 1 s)) P :=
        hB.hasLaw_ornsteinUhlenbeckPathwise one_pos μ 1 S₀ s
      let ms : ℝ := μ - ornsteinUhlenbeckMean 1 μ s S₀
      let vs : ℝ≥0 := ornsteinUhlenbeckVar 1 1 s
      have hvs_le : (vs : ℝ) ≤ 1 / 2 := by
        dsimp [vs]; rw [coe_ornsteinUhlenbeckVar one_pos s.coe_nonneg 1]
        have hexp : 0 ≤ Real.exp (-2 * 1 * (s : ℝ)) := (Real.exp_pos _).le
        have hpos : 0 ≤ Real.exp (-2 * 1 * (s : ℝ)) / 2 := by positivity
        have h1 : 1 ^ 2 / (2 * 1) * (1 - Real.exp (-2 * 1 * (s : ℝ))) =
            1 / 2 - Real.exp (-2 * 1 * (s : ℝ)) / 2 := by ring
        rw [h1]; linarith
      have hms_sq : ms ^ 2 ≤ (S₀ - μ) ^ 2 := by
        have h1 := hm_le s
        rw [← sq_abs ms, ← sq_abs (S₀ - μ)]
        exact pow_le_pow_left₀ (abs_nonneg _) h1 2
      have h1_ge : (1 : ℝ) ≤ (1 - 2 * α_max) ^ (-1 / 2 : ℝ) := by
        rw [show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by norm_num, Real.rpow_neg (by linarith)]
        refine one_le_inv₀ (Real.rpow_pos_of_pos (by linarith) _) |>.mpr ?_
        exact Real.rpow_le_one (by linarith) (by linarith) (by positivity)
      rcases eq_or_ne vs 0 with hvs0 | hvs_ne
      · have hdirac : HasLaw (ouStockPrice μ S₀ W s)
            (Measure.dirac (ornsteinUhlenbeckMean 1 μ s S₀)) P := by
          simpa [vs, hvs0, gaussianReal_zero_var] using hlaw
        have hae : ∀ᵐ ω ∂P, ouDrift μ S₀ W s ω = ms :=
          hdirac.ae_eq_of_dirac.mono fun ω hω ↦ by rw [ouDrift_apply, hω]
        have hae_ofReal :
            (fun ω ↦ ENNReal.ofReal (Real.exp ((Δ / 2) * (ouDrift μ S₀ W s ω) ^ 2))) =ᵐ[P]
            fun _ ↦ ENNReal.ofReal (Real.exp ((Δ / 2) * ms ^ 2)) :=
          hae.mono fun ω hω ↦ by simp only [hω]
        rw [lintegral_congr_ae hae_ofReal, lintegral_const, measure_univ, mul_one]
        refine ENNReal.ofReal_le_ofReal ?_
        calc Real.exp ((Δ / 2) * ms ^ 2)
            ≤ Real.exp ((Δ / 2) * (1 + 1 / ε) * (S₀ - μ) ^ 2) := by
              refine Real.exp_le_exp.mpr ?_
              have h1e : 1 ≤ 1 + 1 / ε := by linarith [one_div_pos.mpr hε_pos]
              have hmul : ms ^ 2 ≤ (1 + 1 / ε) * (S₀ - μ) ^ 2 :=
                hms_sq.trans (le_mul_of_one_le_left (sq_nonneg _) h1e)
              simpa [mul_assoc] using mul_le_mul_of_nonneg_left hmul hc_nn
          _ ≤ Real.exp ((Δ / 2) * (1 + 1 / ε) * (S₀ - μ) ^ 2) *
                (1 - 2 * α_max) ^ (-1 / 2 : ℝ) :=
              le_mul_of_one_le_right (Real.exp_pos _).le h1_ge
      · have hvs_pos : 0 < (vs : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hvs_ne)
        have hstd_law : HasLaw (fun ω ↦ (ouDrift μ S₀ W s ω - ms) / Real.sqrt (vs : ℝ))
            (gaussianReal 0 1) P := by
          have hneg : HasLaw (fun x : ℝ ↦ (μ - x - ms) / Real.sqrt (vs : ℝ))
              (gaussianReal 0 1) (gaussianReal (ornsteinUhlenbeckMean 1 μ s S₀) vs) := by
            refine ⟨by fun_prop, ?_⟩
            have heq : (fun x : ℝ ↦ (μ - x - ms) / Real.sqrt (vs : ℝ)) =
                fun x ↦ (μ - ms) * (Real.sqrt (vs : ℝ))⁻¹ +
                  (-(Real.sqrt (vs : ℝ))⁻¹) * x := by ext x; ring
            rw [heq, gaussianReal_map_const_add_const_mul]
            congr 1
            · dsimp [ms]; ring
            · apply NNReal.coe_injective
              rw [NNReal.coe_mul, NNReal.coe_mk, NNReal.coe_one, neg_sq, inv_pow,
                Real.sq_sqrt hvs_pos.le, inv_mul_cancel₀ hvs_pos.ne']
          simpa [Function.comp_def, ouDrift_apply] using hneg.comp hlaw
        have hdom_s (ω : Ω) : Real.exp ((Δ / 2) * (ouDrift μ S₀ W s ω) ^ 2) ≤
            Real.exp ((Δ / 2) * (1 + 1 / ε) * (S₀ - μ) ^ 2) *
              Real.exp (α_max * ((ouDrift μ S₀ W s ω - ms) / Real.sqrt (vs : ℝ)) ^ 2) := by
          let z := (ouDrift μ S₀ W s ω - ms) / Real.sqrt (vs : ℝ)
          have hz : ouDrift μ S₀ W s ω = Real.sqrt (vs : ℝ) * z + ms := by
            dsimp [z]; rw [mul_div_cancel₀ _ (Real.sqrt_pos.mpr hvs_pos).ne', sub_add_cancel]
          have hyoung : (Real.sqrt (vs : ℝ) * z + ms) ^ 2 ≤
              (1 + ε) * ((1 / 2) * z ^ 2) + (1 + 1 / ε) * (S₀ - μ) ^ 2 := by
            have h0 : 0 ≤ (Real.sqrt ε * (Real.sqrt (vs : ℝ) * z) - ms / Real.sqrt ε) ^ 2 :=
              sq_nonneg _
            have hs1 : Real.sqrt ε ^ 2 = ε := Real.sq_sqrt hε_pos.le
            have hs2 : Real.sqrt (vs : ℝ) ^ 2 = (vs : ℝ) := Real.sq_sqrt hvs_pos.le
            have hs3 : Real.sqrt ε * (ms / Real.sqrt ε) = ms :=
              mul_div_cancel₀ _ (Real.sqrt_pos.mpr hε_pos).ne'
            have hs4 : (ms / Real.sqrt ε) ^ 2 = ms ^ 2 / ε := by rw [div_pow, hs1]
            have hcross : (Real.sqrt ε * (Real.sqrt (vs : ℝ) * z) - ms / Real.sqrt ε) ^ 2 =
                ε * ((vs : ℝ) * z ^ 2) - 2 * (Real.sqrt (vs : ℝ) * z * ms) + ms ^ 2 / ε := by
              calc (Real.sqrt ε * (Real.sqrt (vs : ℝ) * z) - ms / Real.sqrt ε) ^ 2
                  = (Real.sqrt ε) ^ 2 * ((Real.sqrt (vs : ℝ)) ^ 2 * z ^ 2) -
                      2 * (Real.sqrt (vs : ℝ) * z * (Real.sqrt ε * (ms / Real.sqrt ε))) +
                      (ms / Real.sqrt ε) ^ 2 := by ring
                _ = ε * ((vs : ℝ) * z ^ 2) - 2 * (Real.sqrt (vs : ℝ) * z * ms) +
                      ms ^ 2 / ε := by rw [hs1, hs2, hs3, hs4]
            have h2ab : 2 * (Real.sqrt (vs : ℝ) * z * ms) ≤
                ε * ((vs : ℝ) * z ^ 2) + ms ^ 2 / ε := by linarith
            have hvz : (vs : ℝ) * z ^ 2 ≤ (1 / 2) * z ^ 2 :=
              mul_le_mul_of_nonneg_right hvs_le (sq_nonneg z)
            have heps_mul : (1 + ε) * ((vs : ℝ) * z ^ 2) ≤ (1 + ε) * ((1 / 2) * z ^ 2) :=
              mul_le_mul_of_nonneg_left hvz (by positivity)
            have hmdiv : ms ^ 2 / ε ≤ (S₀ - μ) ^ 2 / ε :=
              div_le_div_of_nonneg_right hms_sq hε_pos.le
            have hexp : (Real.sqrt (vs : ℝ) * z + ms) ^ 2 =
                (Real.sqrt (vs : ℝ)) ^ 2 * z ^ 2 + 2 * (Real.sqrt (vs : ℝ) * z * ms) + ms ^ 2 := by
              ring
            have hm_bnd : (1 + 1 / ε) * ms ^ 2 ≤ (1 + 1 / ε) * (S₀ - μ) ^ 2 :=
              mul_le_mul_of_nonneg_left hms_sq (by positivity)
            have hid : (1 + ε) * ((vs : ℝ) * z ^ 2) + (1 + 1 / ε) * ms ^ 2 =
                (vs : ℝ) * z ^ 2 + (ε * ((vs : ℝ) * z ^ 2) + ms ^ 2 / ε) + ms ^ 2 := by
              field_simp [hε_pos.ne']; ring
            rw [hexp, hs2]
            linarith
          rw [← Real.exp_add]
          refine Real.exp_le_exp.mpr ?_
          change _ ≤ (Δ / 2) * (1 + 1 / ε) * (S₀ - μ) ^ 2 + α_max * z ^ 2
          rw [hz]
          calc (Δ / 2) * (Real.sqrt (vs : ℝ) * z + ms) ^ 2
              ≤ (Δ / 2) * ((1 + ε) * ((1 / 2) * z ^ 2) + (1 + 1 / ε) * (S₀ - μ) ^ 2) :=
                mul_le_mul_of_nonneg_left hyoung hc_nn
            _ = (Δ / 2) * (1 + 1 / ε) * (S₀ - μ) ^ 2 + α_max * z ^ 2 := by dsimp [α_max]; ring
        have hint_Z : Integrable (fun ω ↦ Real.exp (α_max *
            ((ouDrift μ S₀ W s ω - ms) / Real.sqrt (vs : ℝ)) ^ 2)) P := by
          have hmem : (1 : ℝ) ∈
              integrableExpSet (fun x : ℝ ↦ α_max * x ^ 2) (gaussianReal 0 1) := by
            rw [TauCeti.Probability.mem_integrableExpSet_mul_sq_gaussianReal_iff]; linarith
          simp only [integrableExpSet, Set.mem_ofPred_eq, one_mul] at hmem
          rw [← hstd_law.map_eq] at hmem
          exact (integrable_map_measure (by fun_prop) hstd_law.aemeasurable).mp hmem
        have hmgf_Z : ∫ ω, Real.exp (α_max *
            ((ouDrift μ S₀ W s ω - ms) / Real.sqrt (vs : ℝ)) ^ 2) ∂P =
            (1 - 2 * α_max) ^ (-1 / 2 : ℝ) := by
          have h1 := TauCeti.Probability.mgf_mul_sq_gaussianReal (w := α_max) (t := 1)
            (by linarith)
          simp only [mgf, one_mul] at h1
          rw [mul_one] at h1
          rw [← h1, ← hstd_law.map_eq, integral_map hstd_law.aemeasurable (by fun_prop)]
        calc ∫⁻ ω, ENNReal.ofReal (Real.exp ((Δ / 2) * (ouDrift μ S₀ W s ω) ^ 2)) ∂P
            ≤ ∫⁻ ω, ENNReal.ofReal (Real.exp ((Δ / 2) * (1 + 1 / ε) * (S₀ - μ) ^ 2) *
                Real.exp (α_max * ((ouDrift μ S₀ W s ω - ms) / Real.sqrt (vs : ℝ)) ^ 2)) ∂P :=
              lintegral_mono fun ω ↦ ENNReal.ofReal_le_ofReal (hdom_s ω)
          _ = ENNReal.ofReal (∫ ω, Real.exp ((Δ / 2) * (1 + 1 / ε) * (S₀ - μ) ^ 2) *
                Real.exp (α_max * ((ouDrift μ S₀ W s ω - ms) / Real.sqrt (vs : ℝ)) ^ 2) ∂P) :=
              (ofReal_integral_eq_lintegral_ofReal (hint_Z.const_mul _)
                (.of_forall fun _ ↦ mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)).symm
          _ = ENNReal.ofReal (Real.exp ((Δ / 2) * (1 + 1 / ε) * (S₀ - μ) ^ 2) *
                (1 - 2 * α_max) ^ (-1 / 2 : ℝ)) := by
              rw [integral_const_mul, hmgf_Z]
    have hprod_meas : Measurable (fun p : ℝ≥0 × Ω ↦
        ENNReal.ofReal (Real.exp ((Δ / 2) * (ouDrift μ S₀ W p.1 p.2) ^ 2))) :=
      ENNReal.measurable_ofReal.comp <| Real.continuous_exp.measurable.comp <|
        measurable_const.mul
          ((hH_loc.isStronglyPredictable.mono ℱ.predictable_le_prod).measurable.pow_const 2)
    have htarget_meas : AEStronglyMeasurable (fun ω ↦ Real.exp ((1 / 2) *
        ∫ s in Ioc a b, (ouDrift μ S₀ W s ω) ^ 2 ∂nnvolume)) P := by
      let g : Ω → ℝ := fun ω ↦ itoQuadVar (ouDrift μ S₀ W) b ω - itoQuadVar (ouDrift μ S₀ W) a ω
      have hdiff : (fun ω ↦ ∫ s in Ioc a b, (ouDrift μ S₀ W s ω) ^ 2 ∂nnvolume) = g := by
        ext ω; dsimp [g]
        rw [itoQuadVar_apply, itoQuadVar_apply]
        have hcont_ω : Continuous (fun s : ℝ≥0 ↦ (ouDrift μ S₀ W s ω) ^ 2) :=
          (continuous_const.sub (continuous_ouStockPrice μ S₀ (hWc ω))).pow 2
        have hint_b : IntegrableOn (fun s : ℝ≥0 ↦ (ouDrift μ S₀ W s ω) ^ 2) (Ioc 0 b) nnvolume := by
          obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc 0 b)
            hcont_ω.continuousOn
          exact IntegrableOn.of_bound (by rw [nnvolume_Ioc]; exact ENNReal.coe_lt_top)
            hcont_ω.aestronglyMeasurable C
            ((ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦ hC s ⟨bot_le, hs.2⟩)
        have h0a : (0 : ℝ≥0) ≤ a := bot_le
        have hun : Ioc 0 a ∪ Ioc a b = Ioc 0 b := Ioc_union_Ioc_eq_Ioc h0a hab_pos.le
        rw [← hun, setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
          (hint_b.mono_set (Ioc_subset_Ioc_right hab_pos.le))
          (hint_b.mono_set (Ioc_subset_Ioc_left h0a))]
        exact (add_sub_cancel_left _ _).symm
      have hsm_g : StronglyMeasurable g := by
        have hqb := ((isStronglyPredictable_itoQuadVar hH_loc.isStronglyPredictable).stronglyAdapted
          b).mono (ℱ.le b)
        have hqa := ((isStronglyPredictable_itoQuadVar hH_loc.isStronglyPredictable).stronglyAdapted
          a).mono (ℱ.le a)
        exact hqb.sub hqa
      have hrew : (fun ω ↦ Real.exp ((1 / 2) *
          ∫ s in Ioc a b, (ouDrift μ S₀ W s ω) ^ 2 ∂nnvolume)) =
          fun ω ↦ Real.exp ((1 / 2) * g ω) := by
        ext ω; rw [congrFun hdiff ω]
      rw [hrew]
      exact (Real.continuous_exp.comp_stronglyMeasurable (hsm_g.const_mul _)).aestronglyMeasurable
    refine ⟨htarget_meas, hasFiniteIntegral_iff_ofReal (.of_forall fun _ ↦ (Real.exp_pos _).le)
      |>.mpr ?_⟩
    calc ∫⁻ ω, ENNReal.ofReal (Real.exp ((1 / 2) *
          ∫ s in Ioc a b, (ouDrift μ S₀ W s ω) ^ 2 ∂nnvolume)) ∂P
        ≤ ∫⁻ ω, (∫⁻ s, ENNReal.ofReal (Real.exp ((Δ / 2) *
            (ouDrift μ S₀ W s ω) ^ 2)) ∂ν) ∂P := by
          refine lintegral_mono fun ω ↦ (ENNReal.ofReal_le_ofReal (hjensen ω)).trans_eq ?_
          have hcont_s : Continuous (fun s : ℝ≥0 ↦
              Real.exp ((Δ / 2) * (ouDrift μ S₀ W s ω) ^ 2)) :=
            Real.continuous_exp.comp
              (continuous_const.mul ((continuous_const.sub
                (continuous_ouStockPrice μ S₀ (hWc ω))).pow 2))
          obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc a b)
            hcont_s.continuousOn
          have hint_s : Integrable (fun s : ℝ≥0 ↦
              Real.exp ((Δ / 2) * (ouDrift μ S₀ W s ω) ^ 2)) ν :=
            (IntegrableOn.of_bound (by rw [nnvolume_Ioc]; exact ENNReal.coe_lt_top)
              hcont_s.aestronglyMeasurable C
              ((ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦
                hC s ⟨hs.1.le, hs.2⟩)).smul_measure hinv_ne
          exact ofReal_integral_eq_lintegral_ofReal hint_s (.of_forall fun _ ↦ (Real.exp_pos _).le)
      _ = ∫⁻ s, (∫⁻ ω, ENNReal.ofReal (Real.exp ((Δ / 2) *
            (ouDrift μ S₀ W s ω) ^ 2)) ∂P) ∂ν :=
          (lintegral_lintegral_swap hprod_meas.aemeasurable).symm
      _ ≤ ∫⁻ _, ENNReal.ofReal (Real.exp ((Δ / 2) * (1 + 1 / ε) * (S₀ - μ) ^ 2) *
            (1 - 2 * α_max) ^ (-1 / 2 : ℝ)) ∂ν :=
          lintegral_mono hpoint_bound
      _ < ∞ := by rw [lintegral_const, measure_univ, mul_one]; exact ENNReal.ofReal_lt_top

/-- Time-sliced Novikov theorem for the Ornstein–Uhlenbeck Girsanov density: for every finite
horizon $T \ge 0$, the stopped Doléans–Dade stochastic exponential
$t \mapsto \mathcal{E}(-H \bullet W)_{t \wedge T}$ is a true $(\mathcal{F}_t, P)$-martingale. -/
theorem martingale_stochasticExp_neg_ouDrift_min {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {W : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hWc : ∀ ω, Continuous fun t : ℝ≥0 ↦ W t ω) (μ S₀ : ℝ) (T : ℝ≥0) :
    Martingale (fun t ↦ hW.stochasticExp (-ouDrift μ S₀ W) (min t T)) ℱ P := by
  have : IsProbabilityMeasure P := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hc : ∀ᵐ ω ∂P, Continuous fun t ↦ W t ω := .of_forall hWc
  have hH : LocallyBrownianIntegrable ℱ P (-ouDrift μ S₀ W) :=
    (locallyBrownianIntegrable_ouDrift hW hWc μ S₀).neg
  rw [hW.martingale_stochasticExp_min_iff_integral_eq_one hc hH T]
  obtain ⟨N, hN⟩ := exists_nat_gt (T : ℝ)
  let τ : ℕ → ℝ≥0 := fun k ↦ (k : ℝ≥0) * T / (N + 1 : ℝ≥0)
  have hN_pos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  have hN_nn : (0 : ℝ≥0) < N + 1 := by positivity
  have hτ_zero : τ 0 = 0 := by simp [τ]
  have hτ_last : τ (N + 1) = T := by
    dsimp [τ]; push_cast; exact mul_div_cancel_left₀ T hN_nn.ne'
  have hτ_mono : Monotone τ := fun i j hij ↦ by
    dsimp [τ]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hij) zero_le) hN_nn.le
  have hstep_lt (k : ℕ) : (τ (k + 1) : ℝ) - (τ k : ℝ) < 2 := by
    have hdiff : (τ (k + 1) : ℝ) - (τ k : ℝ) = (T : ℝ) / ((N : ℝ) + 1) := by
      dsimp [τ]; push_cast; ring
    rw [hdiff, div_lt_iff₀ hN_pos]
    linarith [T.coe_nonneg]
  have hind : ∀ k ≤ N + 1, ∫ ω, hW.stochasticExp (-ouDrift μ S₀ W) (τ k) ω ∂P = 1 := by
    intro k hk
    induction k with
    | zero =>
      rw [hτ_zero, integral_congr_ae (hW.stochasticExp_zero_time_ae_eq hc hH)]
      simp
    | succ k ih =>
      have hk_le : τ k ≤ τ (k + 1) := hτ_mono (Nat.le_succ k)
      let Hk : ℝ≥0 → Ω → ℝ := fun (s : ℝ≥0) ω ↦
        if s ≤ τ k then (-ouDrift μ S₀ W) s ω else 0
      let Dk : ℝ≥0 → Ω → ℝ := fun (s : ℝ≥0) ω ↦
        if s ∈ Ioc (τ k) (τ (k + 1)) then (-ouDrift μ S₀ W) s ω else 0
      have hHk_loc : LocallyBrownianIntegrable ℱ P Hk := by
        simpa only [WithTop.coe_le_coe] using hH.ite_le (isStoppingTime_const ℱ (τ k))
      have hH_cut : LocallyBrownianIntegrable ℱ P
          (fun (s : ℝ≥0) ω ↦ if s ≤ τ (k + 1) then (-ouDrift μ S₀ W) s ω else 0) := by
        simpa only [WithTop.coe_le_coe] using hH.ite_le (isStoppingTime_const ℱ (τ (k + 1)))
      have hDk_eq : Dk = (fun (s : ℝ≥0) ω ↦ if s ≤ τ (k + 1) then
          (-ouDrift μ S₀ W) s ω else 0) - Hk := by
        ext s ω; change Dk s ω = _ - Hk s ω
        dsimp [Dk, Hk]
        by_cases h1 : s ≤ τ k
        · have h2 : s ≤ τ (k + 1) := h1.trans hk_le
          have hnot : s ∉ Set.Ioc (τ k) (τ (k + 1)) := fun h ↦ h.1.not_ge h1
          rw [ite_eq_left h1, ite_eq_left h2, ite_eq_right hnot, sub_self]
        · have hlt : τ k < s := lt_of_not_ge h1
          by_cases h2 : s ≤ τ (k + 1)
          · rw [ite_eq_left ⟨hlt, h2⟩, ite_eq_left h2, ite_eq_right h1, sub_zero]
          · have hnot : s ∉ Set.Ioc (τ k) (τ (k + 1)) := fun h ↦ h2 h.2
            rw [ite_eq_right hnot, ite_eq_right h2, ite_eq_right h1, sub_self]
      have hDk_loc : LocallyBrownianIntegrable ℱ P Dk := hDk_eq ▸ hH_cut.sub hHk_loc
      have hsum_eq : Hk + Dk = fun (s : ℝ≥0) ω ↦
          if s ≤ τ (k + 1) then (-ouDrift μ S₀ W) s ω else 0 := by
        rw [hDk_eq]; ext s ω; simp
      have hcov_zero (ω : Ω) : itoCovariation Hk Dk (τ (k + 1)) ω = 0 := by
        rw [itoCovariation_apply]
        refine setIntegral_eq_zero_of_forall_eq_zero fun s _ ↦ ?_
        change Hk s ω * Dk s ω = 0
        dsimp [Hk, Dk]
        by_cases hs : s ≤ τ k
        · have hnot : s ∉ Set.Ioc (τ k) (τ (k + 1)) := fun h ↦ h.1.not_ge hs
          rw [ite_eq_right hnot, mul_zero]
        · rw [ite_eq_right hs, zero_mul]
      have hDk_nov : Integrable (fun ω ↦ Real.exp ((1 / 2) * itoQuadVar Dk (τ (k + 1)) ω)) P := by
        have hqv_eq (ω : Ω) : itoQuadVar Dk (τ (k + 1)) ω =
            ∫ s in Ioc (τ k) (τ (k + 1)), (ouDrift μ S₀ W s ω) ^ 2 ∂nnvolume := by
          have h0k : (0 : ℝ≥0) ≤ τ k := bot_le
          have hun : Ioc 0 (τ k) ∪ Ioc (τ k) (τ (k + 1)) = Ioc 0 (τ (k + 1)) :=
            Ioc_union_Ioc_eq_Ioc h0k hk_le
          have hcont_s : Continuous (fun s : ℝ≥0 ↦ (ouDrift μ S₀ W s ω) ^ 2) :=
            (continuous_const.sub (continuous_ouStockPrice μ S₀ (hWc ω))).pow 2
          obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc 0 (τ (k + 1)))
            hcont_s.continuousOn
          have hint_full : IntegrableOn (fun s ↦ (ouDrift μ S₀ W s ω) ^ 2)
              (Ioc 0 (τ (k + 1))) nnvolume :=
            IntegrableOn.of_bound (by rw [nnvolume_Ioc]; exact ENNReal.coe_lt_top)
              hcont_s.aestronglyMeasurable C
              ((ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦ hC s ⟨bot_le, hs.2⟩)
          have h1 : IntegrableOn (fun s ↦ (Dk s ω) ^ 2) (Ioc 0 (τ k)) nnvolume :=
            (integrableOn_zero (μ := nnvolume)).congr_fun (fun s hs ↦ by
              dsimp [Dk]
              rw [ite_eq_right (fun h : s ∈ Ioc (τ k) (τ (k + 1)) ↦ hs.2.not_gt h.1), sq,
                mul_zero]) measurableSet_Ioc
          have h2 : IntegrableOn (fun s ↦ (Dk s ω) ^ 2) (Ioc (τ k) (τ (k + 1))) nnvolume :=
            (hint_full.mono_set (Ioc_subset_Ioc_left h0k)).congr_fun (fun s hs ↦ by
              dsimp [Dk]; rw [ite_eq_left hs]; ring) measurableSet_Ioc
          rw [itoQuadVar_apply, ← hun,
            setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc h1 h2]
          have hz : ∫ s in Ioc 0 (τ k), (Dk s ω) ^ 2 ∂nnvolume = 0 :=
            setIntegral_eq_zero_of_forall_eq_zero fun s hs ↦ by
              dsimp [Dk]
              rw [ite_eq_right (fun h : s ∈ Ioc (τ k) (τ (k + 1)) ↦ hs.2.not_gt h.1), sq, mul_zero]
          have heq2 : ∫ s in Ioc (τ k) (τ (k + 1)), (Dk s ω) ^ 2 ∂nnvolume =
              ∫ s in Ioc (τ k) (τ (k + 1)), (ouDrift μ S₀ W s ω) ^ 2 ∂nnvolume :=
            setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ by
              dsimp [Dk]; rw [ite_eq_left hs]; ring
          rw [hz, zero_add, heq2]
        simp_rw [hqv_eq]
        exact novikov_ouDrift_subinterval hW hWc μ S₀ (hstep_lt k)
      have hDk_mart := hW.martingale_stochasticExp_min_of_novikov hc hDk_loc hDk_nov
      have hDk_zero : hW.stochasticExp Dk (τ k) =ᵐ[P] 1 := by
        have hI0 : hW.localItoIntegral Dk (τ k) =ᵐ[P] 0 := by
          filter_upwards [hW.localItoIntegral_eq_zero_on_event_ae hc hDk_loc (τ k)] with ω hω
          exact hω fun s hs ↦ by
            dsimp [Dk]; exact ite_eq_right fun h ↦ hs.2.not_gt h.1
        have hQ0 (ω : Ω) : itoQuadVar Dk (τ k) ω = 0 := by
          rw [itoQuadVar_apply]
          refine setIntegral_eq_zero_of_forall_eq_zero fun s hs ↦ ?_
          dsimp [Dk]; rw [ite_eq_right fun h ↦ hs.2.not_gt h.1, sq, mul_zero]
        filter_upwards [hI0] with ω hω
        rw [hW.stochasticExp_apply, hω, hQ0 ω]; simp
      have hDk_ce : P[hW.stochasticExp Dk (τ (k + 1)) | ℱ (τ k)] =ᵐ[P] 1 := by
        have hm := hDk_mart.condExp_ae_eq hk_le
        simp only [min_self, min_eq_left hk_le] at hm
        exact hm.trans hDk_zero
      have hprod_ae : hW.stochasticExp (-ouDrift μ S₀ W) (τ (k + 1)) =ᵐ[P]
          fun ω ↦ hW.stochasticExp (-ouDrift μ S₀ W) (τ k) ω *
            hW.stochasticExp Dk (τ (k + 1)) ω := by
        filter_upwards [(hW.stochasticExp_mul_indist hc hHk_loc hDk_loc).ae_eq_eval (τ (k + 1)),
          (hW.stoppedProcess_stochasticExp_indist hc hH
            (isStoppingTime_const ℱ (τ k))).ae_eq_eval (τ (k + 1)),
          (hW.stoppedProcess_stochasticExp_indist hc hH
            (isStoppingTime_const ℱ (τ (k + 1)))).ae_eq_eval (τ (k + 1))] with ω hmul hs_k hs_k1
        simp only [WithTop.coe_le_coe] at hs_k hs_k1
        have hk1_eq : stoppedProcess (hW.stochasticExp (-ouDrift μ S₀ W))
            (fun _ ↦ (τ (k + 1) : WithTop ℝ≥0)) (τ (k + 1)) ω =
            hW.stochasticExp (-ouDrift μ S₀ W) (τ (k + 1)) ω :=
          stoppedProcess_eq_of_le le_rfl
        have hk_eq : stoppedProcess (hW.stochasticExp (-ouDrift μ S₀ W))
            (fun _ ↦ (τ k : WithTop ℝ≥0)) (τ (k + 1)) ω =
            hW.stochasticExp (-ouDrift μ S₀ W) (τ k) ω :=
          stoppedProcess_eq_of_ge (WithTop.coe_le_coe.mpr hk_le)
        rw [← hk1_eq, hs_k1, ← hsum_eq, ← mul_one (hW.stochasticExp (Hk + Dk) (τ (k + 1)) ω),
          ← Real.exp_zero, ← hcov_zero ω, ← hmul, ← hs_k, hk_eq]
      have hZk_int : Integrable (hW.stochasticExp (-ouDrift μ S₀ W) (τ k)) P :=
        (hW.supermartingale_stochasticExp hc hH).integrable (τ k)
      have hZk1_int : Integrable (hW.stochasticExp (-ouDrift μ S₀ W) (τ (k + 1))) P :=
        (hW.supermartingale_stochasticExp hc hH).integrable (τ (k + 1))
      have hprod_int : Integrable (fun ω ↦ hW.stochasticExp (-ouDrift μ S₀ W) (τ k) ω *
          hW.stochasticExp Dk (τ (k + 1)) ω) P := hZk1_int.congr hprod_ae
      have hDk1_int : Integrable (hW.stochasticExp Dk (τ (k + 1))) P := by
        simpa only [min_self] using hDk_mart.integrable (τ (k + 1))
      have hZk_sm : StronglyMeasurable[ℱ (τ k)] (hW.stochasticExp (-ouDrift μ S₀ W) (τ k)) :=
        hW.stronglyAdapted_stochasticExp hH.isStronglyPredictable (τ k)
      have hpull := condExp_mul_of_stronglyMeasurable_left hZk_sm hprod_int hDk1_int
      rw [integral_congr_ae hprod_ae, ← integral_condExp (ℱ.le (τ k))]
      have hce_eq : P[fun ω ↦ hW.stochasticExp (-ouDrift μ S₀ W) (τ k) ω *
          hW.stochasticExp Dk (τ (k + 1)) ω | ℱ (τ k)] =ᵐ[P]
          hW.stochasticExp (-ouDrift μ S₀ W) (τ k) := by
        filter_upwards [hpull, hDk_ce] with ω hp h1
        have hp' : P[fun ω' ↦ hW.stochasticExp (-ouDrift μ S₀ W) (τ k) ω' *
            hW.stochasticExp Dk (τ (k + 1)) ω' | ℱ (τ k)] ω =
            hW.stochasticExp (-ouDrift μ S₀ W) (τ k) ω *
              P[hW.stochasticExp Dk (τ (k + 1)) | ℱ (τ k)] ω := hp
        rw [hp', h1, Pi.one_apply, mul_one]
      rw [integral_congr_ae hce_eq]
      exact ih (Nat.le_of_succ_le hk)
  simpa only [hτ_last] using hind (N + 1) le_rfl

/-- Hitsuda–Girsanov reference probability measure $\hat{\mathbb{P}}$ on $(\Omega, \mathcal{F})$
defined by $\mathrm{d}\hat{\mathbb{P}} = \mathcal{E}((-H) \bullet W)_T\,\mathrm{d}\mathbb{P}$,
under which the centered Ornstein–Uhlenbeck process $B_t = S_t - S_0$ becomes a Brownian motion on
$[0, T]$. -/
def refMeasure {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredPreBrownianReal ℱ W P) (μ S₀ : ℝ) (T : ℝ≥0) : Measure Ω :=
  girsanovMeasure P (hW.stochasticExp (-ouDrift μ S₀ W)) T

/-- Function-level unfolding lemma for `refMeasure`. -/
theorem refMeasure_def {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredPreBrownianReal ℱ W P) (μ S₀ : ℝ) (T : ℝ≥0) :
    refMeasure hW μ S₀ T = girsanovMeasure P (hW.stochasticExp (-ouDrift μ S₀ W)) T := rfl

/-- Evaluation of `refMeasure` on measurable sets. -/
@[simp, grind =]
theorem refMeasure_apply {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredPreBrownianReal ℱ W P) (μ S₀ : ℝ) (T : ℝ≥0)
    {A : Set Ω} (hA : MeasurableSet A) :
    refMeasure hW μ S₀ T A =
      ∫⁻ ω in A, ENNReal.ofReal (hW.stochasticExp (-ouDrift μ S₀ W) T ω) ∂P :=
  girsanovMeasure_apply P _ T hA

/-- The Hitsuda–Girsanov reference measure $\hat{\mathbb{P}}$ is a probability measure. -/
theorem isProbabilityMeasure_refMeasure {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {W : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hWc : ∀ ω, Continuous fun t : ℝ≥0 ↦ W t ω) (μ S₀ : ℝ) (T : ℝ≥0) :
    IsProbabilityMeasure (refMeasure hW μ S₀ T) :=
  (hW.isFilteredPreBrownianReal_girsanovDrift (.of_forall hWc)
    (locallyBrownianIntegrable_ouDrift hW hWc μ S₀).neg
    (martingale_stochasticExp_neg_ouDrift_min hW hWc μ S₀ T)).1

/-- $\hat{\mathbb{P}}$ is absolutely continuous with respect to $P$. -/
theorem refMeasure_absolutelyContinuous {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {W : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P) (μ S₀ : ℝ) (T : ℝ≥0) :
    refMeasure hW μ S₀ T ≪ P :=
  girsanovMeasure_absolutelyContinuous P _ T

/-- $P$ is absolutely continuous with respect to $\hat{\mathbb{P}}$
(hence $\hat{\mathbb{P}} \sim P$). -/
theorem absolutelyContinuous_refMeasure {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {W : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hWc : ∀ ω, Continuous fun t : ℝ≥0 ↦ W t ω) (μ S₀ : ℝ) (T : ℝ≥0) :
    P ≪ refMeasure hW μ S₀ T :=
  (hW.isFilteredPreBrownianReal_girsanovDrift (.of_forall hWc)
    (locallyBrownianIntegrable_ouDrift hW hWc μ S₀).neg
    (martingale_stochasticExp_neg_ouDrift_min hW hWc μ S₀ T)).2.2.1

/-- Horizon-compensated centered Ornstein–Uhlenbeck process
$\hat{B}_t = W_t + \int_0^{t \wedge T} H_s\,\mathrm{d}s$, which coincides with $B_t = S_t - S_0$ on
$[0, T]$ (up to $W_0 = 0$) and is a global $(\mathcal{F}_t, \hat{\mathbb{P}})$-Brownian motion. -/
def ouRefBrownian (μ S₀ : ℝ) (W : ℝ≥0 → Ω → ℝ) (T t : ℝ≥0) (ω : Ω) : ℝ :=
  girsanovDrift W (-ouDrift μ S₀ W) T t ω

/-- Function-level unfolding lemma for `ouRefBrownian`. -/
theorem ouRefBrownian_def (μ S₀ : ℝ) (W : ℝ≥0 → Ω → ℝ) (T : ℝ≥0) :
    ouRefBrownian μ S₀ W T = girsanovDrift W (-ouDrift μ S₀ W) T := rfl

/-- Pointwise evaluation formula for `ouRefBrownian`. -/
@[simp, grind =]
theorem ouRefBrownian_apply (μ S₀ : ℝ) (W : ℝ≥0 → Ω → ℝ) (T t : ℝ≥0) (ω : Ω) :
    ouRefBrownian μ S₀ W T t ω = girsanovDrift W (-ouDrift μ S₀ W) T t ω := rfl

/-- Pathwise coincidence on $[0, T]$: for $t \le T$ and any continuous path of $W$,
`ouRefBrownian μ S₀ W T t ω = ouCenteredPrice μ S₀ W t ω + W 0 ω`. -/
theorem ouRefBrownian_eq_ouCenteredPrice_add_zero (μ S₀ : ℝ) {W : ℝ≥0 → Ω → ℝ} {ω : Ω}
    (hWc : Continuous fun s : ℝ≥0 ↦ W s ω) {t T : ℝ≥0} (htT : t ≤ T) :
    ouRefBrownian μ S₀ W T t ω = ouCenteredPrice μ S₀ W t ω + W 0 ω := by
  have hB := ouCenteredPrice_eq_integral μ S₀ hWc t
  have hint : (∫ s in Ioc 0 (min t T), (-ouDrift μ S₀ W) s ω ∂nnvolume) =
      -(∫ s in Ioc 0 t, (μ - S₀ - ouCenteredPrice μ S₀ W s ω) ∂nnvolume) := by
    rw [min_eq_left htT, show (fun s : ℝ≥0 ↦ (-ouDrift μ S₀ W) s ω) =
        fun s ↦ -(ouDrift μ S₀ W s ω) from rfl, integral_neg]
    congr 1
    exact setIntegral_congr_fun measurableSet_Ioc fun s _ ↦
      ouDrift_eq_sub_ouCenteredPrice μ S₀ W s ω
  rw [ouRefBrownian_apply, girsanovDrift_apply, hint]
  linarith

/-- On $[0, T]$, `ouRefBrownian` coincides almost surely (under both $P$ and $\hat{\mathbb{P}}$)
with `ouCenteredPrice μ S₀ W`. -/
theorem ouRefBrownian_ae_eq_ouCenteredPrice_of_le {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {W : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hWc : ∀ ω, Continuous fun t : ℝ≥0 ↦ W t ω) (μ S₀ : ℝ) {t T : ℝ≥0} (htT : t ≤ T) :
    ouRefBrownian μ S₀ W T t =ᵐ[P] ouCenteredPrice μ S₀ W t ∧
      ouRefBrownian μ S₀ W T t =ᵐ[refMeasure hW μ S₀ T] ouCenteredPrice μ S₀ W t := by
  have hae_P : ouRefBrownian μ S₀ W T t =ᵐ[P] ouCenteredPrice μ S₀ W t :=
    hW.eval_zero_ae_eq_zero.mono fun ω h0 ↦ by
      rw [ouRefBrownian_eq_ouCenteredPrice_add_zero μ S₀ (hWc ω) htT, h0, add_zero]
  exact ⟨hae_P, (refMeasure_absolutelyContinuous hW μ S₀ T).ae_eq hae_P⟩

/-- Under $\hat{\mathbb{P}} = \mathrm{refMeasure}\;hW\;\mu\;S_0\;T$, `ouRefBrownian μ S₀ W T` is
a continuous filtered Brownian motion (`IsFilteredPreBrownianReal` and `IsBrownianReal`). -/
theorem isFilteredPreBrownianReal_ouRefBrownian {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {W : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hWc : ∀ ω, Continuous fun t : ℝ≥0 ↦ W t ω) (μ S₀ : ℝ) (T : ℝ≥0) :
    IsFilteredPreBrownianReal ℱ (ouRefBrownian μ S₀ W T) (refMeasure hW μ S₀ T) ∧
      IsBrownianReal (ouRefBrownian μ S₀ W T) (refMeasure hW μ S₀ T) := by
  have hmart := martingale_stochasticExp_neg_ouDrift_min hW hWc μ S₀ T
  have hH := (locallyBrownianIntegrable_ouDrift hW hWc μ S₀).neg
  exact ⟨(hW.isFilteredPreBrownianReal_girsanovDrift (.of_forall hWc) hH hmart).2.2.2,
    hW.isBrownianReal_girsanovDrift (.of_forall hWc) hH hmart⟩

/-- When $W_0(\omega) = 0$ for all $\omega$, `ouRefBrownian μ S₀ W T` agrees everywhere on
$[0, T]$ with the centered Ornstein–Uhlenbeck process `ouCenteredPrice μ S₀ W`. -/
theorem ouRefBrownian_eq_ouCenteredPrice_of_zero_init (μ S₀ : ℝ) {W : ℝ≥0 → Ω → ℝ}
    (hWc : ∀ ω, Continuous fun s : ℝ≥0 ↦ W s ω) (hW0 : ∀ ω, W 0 ω = 0)
    {t T : ℝ≥0} (htT : t ≤ T) (ω : Ω) :
    ouRefBrownian μ S₀ W T t ω = ouCenteredPrice μ S₀ W t ω := by
  rw [ouRefBrownian_eq_ouCenteredPrice_add_zero μ S₀ (hWc ω) htT, hW0 ω, add_zero]

/-- Pathwise algebraic Itô-formula representation of the log-density
$X = \log(\mathrm{d}P/\mathrm{d}\hat{P})$:
$X(\omega) = \frac{T}{2} + (\mu - S_0) B_T(\omega) - \frac{1}{2} B_T(\omega)^2
- \frac{1}{2} \int_{(0, T]} (\mu - S_0 - B_t(\omega))^2\,\mathrm{d}t$. -/
def ouLogDensityPathwise (μ S₀ : ℝ) (B : ℝ≥0 → Ω → ℝ) (T : ℝ≥0) (ω : Ω) : ℝ :=
  (T : ℝ) / 2 + (μ - S₀) * B T ω - (B T ω) ^ 2 / 2 -
    (1 / 2 : ℝ) * ∫ t in Ioc 0 T, (μ - S₀ - B t ω) ^ 2 ∂nnvolume

/-- Function-level unfolding lemma for `ouLogDensityPathwise`. -/
theorem ouLogDensityPathwise_def (μ S₀ : ℝ) (B : ℝ≥0 → Ω → ℝ) (T : ℝ≥0) :
    ouLogDensityPathwise μ S₀ B T = fun ω ↦
      (T : ℝ) / 2 + (μ - S₀) * B T ω - (B T ω) ^ 2 / 2 -
        (1 / 2 : ℝ) * ∫ t in Ioc 0 T, (μ - S₀ - B t ω) ^ 2 ∂nnvolume := rfl

/-- Pointwise evaluation formula for `ouLogDensityPathwise`. -/
@[simp, grind =]
theorem ouLogDensityPathwise_apply (μ S₀ : ℝ) (B : ℝ≥0 → Ω → ℝ) (T : ℝ≥0) (ω : Ω) :
    ouLogDensityPathwise μ S₀ B T ω =
      (T : ℝ) / 2 + (μ - S₀) * B T ω - (B T ω) ^ 2 / 2 -
        (1 / 2 : ℝ) * ∫ t in Ioc 0 T, (μ - S₀ - B t ω) ^ 2 ∂nnvolume := rfl

/-- Stochastic-integral representation of the log-density $X = \log(\mathrm{d}P/\mathrm{d}\hat{P})$
driven by the $\hat{\mathbb{P}}$-Brownian motion $\hat{B}$:
$X = \int_0^T (\mu - S_0 - \hat{B}_t)\,\mathrm{d}\hat{B}_t
- \frac{1}{2}\int_{(0, T]} (\mu - S_0 - \hat{B}_t)^2\,\mathrm{d}t$. -/
def ouLogDensity {ℱ : Filtration ℝ≥0 mΩ} {Q : Measure Ω} {B : ℝ≥0 → Ω → ℝ}
    (hB : IsFilteredPreBrownianReal ℱ B Q) (μ S₀ : ℝ) (T : ℝ≥0) (ω : Ω) : ℝ :=
  hB.localItoIntegral (fun t ω' ↦ μ - S₀ - B t ω') T ω -
    (1 / 2 : ℝ) * ∫ t in Ioc 0 T, (μ - S₀ - B t ω) ^ 2 ∂nnvolume

/-- Function-level unfolding lemma for `ouLogDensity`. -/
theorem ouLogDensity_def {ℱ : Filtration ℝ≥0 mΩ} {Q : Measure Ω} {B : ℝ≥0 → Ω → ℝ}
    (hB : IsFilteredPreBrownianReal ℱ B Q) (μ S₀ : ℝ) (T : ℝ≥0) :
    ouLogDensity hB μ S₀ T = fun ω ↦
      hB.localItoIntegral (fun t ω' ↦ μ - S₀ - B t ω') T ω -
        (1 / 2 : ℝ) * ∫ t in Ioc 0 T, (μ - S₀ - B t ω) ^ 2 ∂nnvolume := rfl

/-- Pointwise evaluation formula for `ouLogDensity`. -/
@[simp, grind =]
theorem ouLogDensity_apply {ℱ : Filtration ℝ≥0 mΩ} {Q : Measure Ω} {B : ℝ≥0 → Ω → ℝ}
    (hB : IsFilteredPreBrownianReal ℱ B Q) (μ S₀ : ℝ) (T : ℝ≥0) (ω : Ω) :
    ouLogDensity hB μ S₀ T ω =
      hB.localItoIntegral (fun t ω' ↦ μ - S₀ - B t ω') T ω -
        (1 / 2 : ℝ) * ∫ t in Ioc 0 T, (μ - S₀ - B t ω) ^ 2 ∂nnvolume := rfl

/-- Coincidence almost surely under $Q$ of the stochastic-integral log-density `ouLogDensity` and
the pathwise Itô-formula expression `ouLogDensityPathwise` for any everywhere-continuous filtered
Brownian motion $B$ under $Q$. -/
theorem ouLogDensity_ae_eq_pathwise {ℱ : Filtration ℝ≥0 mΩ} {Q : Measure Ω}
    {B : ℝ≥0 → Ω → ℝ} (hB : IsFilteredPreBrownianReal ℱ B Q)
    (hBc : ∀ ω, Continuous fun t : ℝ≥0 ↦ B t ω) (μ S₀ : ℝ) (T : ℝ≥0) :
    ouLogDensity hB μ S₀ T =ᵐ[Q] ouLogDensityPathwise μ S₀ B T := by
  have : IsProbabilityMeasure Q := (hB.hasLaw_eval 0).isProbabilityMeasure
  have hc : ∀ᵐ ω ∂Q, Continuous fun t ↦ B t ω := .of_forall hBc
  have hB_adp : StronglyAdapted ℱ B := fun t ↦ (hB.adapted t).stronglyMeasurable
  have hBp : IsStronglyPredictable ℱ B := hB_adp.isStronglyPredictable_of_continuous hBc
  have hB_self : LocallyBrownianIntegrable ℱ Q B :=
    ⟨hBp, .of_forall fun ω S ↦ by
      rw [NNReal.comap_volume_restrict_Ioc, ← nnvolume_def]
      obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
        (s := Icc (0 : ℝ≥0) S) ((hBc ω).pow 2).continuousOn
      have : IsFiniteMeasure (nnvolume.restrict (Ioc 0 S)) :=
        ⟨by rw [Measure.restrict_apply_univ, nnvolume_Ioc]; exact ENNReal.coe_lt_top⟩
      exact MemLp.of_bound ((hBc ω).measurable.aestronglyMeasurable) (Real.sqrt (max C 0))
        ((ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦ by
          have hs_le : (B s ω) ^ 2 ≤ max C 0 := by
            have h0 := hC s ⟨bot_le, hs.2⟩
            rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)] at h0
            exact h0.trans (le_max_left C 0)
          rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
          exact Real.sqrt_le_sqrt hs_le)⟩
  have hconst_loc : LocallyBrownianIntegrable ℱ Q (fun _ _ ↦ μ - S₀) :=
    (locallyBrownianIntegrable_const_iff (P := Q)).mpr stronglyMeasurable_const
  have hsub_eq : (fun (t : ℝ≥0) ω ↦ μ - S₀ - B t ω) = (fun _ _ ↦ μ - S₀) - B := rfl
  filter_upwards [(hB.localItoIntegral_sub_indist hc hconst_loc hB_self).ae_eq_eval T,
    (hB.localItoIntegral_const_indist hc (ξ := fun _ ↦ μ - S₀)
      stronglyMeasurable_const).ae_eq_eval T,
    (hB.localItoIntegral_self_indist hc hBp).ae_eq_eval T,
    hB.eval_zero_ae_eq_zero] with ω hsub hconst hself h0
  rw [ouLogDensity_apply, ouLogDensityPathwise_apply, hsub_eq, hsub, Pi.sub_apply, Pi.sub_apply,
    hconst, hself, h0, sub_zero]
  ring

private lemma localItoIntegral_neg_ouDrift_ae_eq_pathwise {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {W : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hWc : ∀ ω, Continuous fun t : ℝ≥0 ↦ W t ω) (μ S₀ : ℝ) (T : ℝ≥0) :
    hW.localItoIntegral (-ouDrift μ S₀ W) T =ᵐ[P] fun ω ↦
      -(T : ℝ) / 2 - (μ - S₀) * ouCenteredPrice μ S₀ W T ω +
        (ouCenteredPrice μ S₀ W T ω) ^ 2 / 2 +
        ∫ t in Ioc 0 T, (ouDrift μ S₀ W t ω) ^ 2 ∂nnvolume := by
  have : IsProbabilityMeasure P := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hc : ∀ᵐ ω ∂P, Continuous fun t ↦ W t ω := .of_forall hWc
  have hW_adp : StronglyAdapted ℱ W := fun t ↦ (hW.adapted t).stronglyMeasurable
  have hWp : IsStronglyPredictable ℱ W := hW_adp.isStronglyPredictable_of_continuous hWc
  let B : ℝ≥0 → Ω → ℝ := fun t ω ↦ (W t ω - W 0 ω) + ∫ s in Ioc 0 t, ouDrift μ S₀ W s ω ∂nnvolume
  have hB_eq (t : ℝ≥0) (ω : Ω) : B t ω = ouCenteredPrice μ S₀ W t ω := by
    change W t ω - W 0 ω + ∫ s in Ioc 0 t, ouDrift μ S₀ W s ω ∂nnvolume =
      ouCenteredPrice μ S₀ W t ω
    have hB0 := ouCenteredPrice_eq_integral μ S₀ (hWc ω) t
    have hint : (∫ s in Ioc 0 t, ouDrift μ S₀ W s ω ∂nnvolume) =
        ∫ s in Ioc 0 t, (μ - S₀ - ouCenteredPrice μ S₀ W s ω) ∂nnvolume :=
      setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ ouDrift_eq_sub_ouCenteredPrice μ S₀ W s ω
    rw [hint, ← hB0]
  have hH_loc := locallyBrownianIntegrable_ouDrift hW hWc μ S₀
  have hW_ito : IsItoProcess ℱ W P (fun t ω ↦ W t ω - W 0 ω) 0 1 := by
    have h1 := IsItoProcess.of_brownian hW hc hWp
    have h2 := IsItoProcess.const hW hc (ξ := fun ω ↦ -W 0 ω)
      (hW.adapted 0).stronglyMeasurable.neg
    have hsum := h1.add h2
    have hX : W + (fun _ ω ↦ -W 0 ω) = fun t ω ↦ W t ω - W 0 ω := by
      ext t ω; simp [sub_eq_add_neg]
    have hμ0 : (0 : ℝ≥0 → Ω → ℝ) + 0 = 0 := by ext t ω; simp
    have hσ1 : (1 : ℝ≥0 → Ω → ℝ) + 0 = 1 := by ext t ω; simp
    rwa [hX, hμ0, hσ1] at hsum
  have hD_ito : IsItoProcess ℱ W P (fun t ω ↦ ∫ s in Ioc 0 t, ouDrift μ S₀ W s ω ∂nnvolume)
      (ouDrift μ S₀ W) 0 := by
    have h1_loc : LocallyBrownianIntegrable ℱ P (1 : ℝ≥0 → Ω → ℝ) :=
      (locallyBrownianIntegrable_const_iff (P := P)).mpr stronglyMeasurable_const
    have hcov_eq : (fun (t : ℝ≥0) ω ↦ ∫ s in Ioc 0 t, ouDrift μ S₀ W s ω ∂nnvolume) =
        itoCovariation (ouDrift μ S₀ W) 1 := by ext t ω; simp [itoCovariation_apply]
    refine ⟨hW, hc, hcov_eq ▸ isStronglyPredictable_itoCovariation hH_loc.isStronglyPredictable
        h1_loc.isStronglyPredictable, ?_,
      hH_loc.isStronglyPredictable, hH_loc.ae_integrableOn,
      (locallyBrownianIntegrable_const_iff (P := P)).mpr stronglyMeasurable_const, ?_⟩
    · simpa only [← hcov_eq] using ae_continuous_itoCovariation hH_loc h1_loc
    · filter_upwards [hW.localItoIntegral_zero_indist hc] with ω h0 t
      simp [h0 t]
  have hB_ito : IsItoProcess ℱ W P (ouCenteredPrice μ S₀ W) (ouDrift μ S₀ W) 1 := by
    have hsum := hW_ito.add hD_ito
    have hX : ((fun t ω ↦ W t ω - W 0 ω) +
        fun t ω ↦ ∫ s in Ioc 0 t, ouDrift μ S₀ W s ω ∂nnvolume) = ouCenteredPrice μ S₀ W := by
      ext t ω; exact hB_eq t ω
    have hμ : (0 : ℝ≥0 → Ω → ℝ) + ouDrift μ S₀ W = ouDrift μ S₀ W := by ext t ω; simp
    have hσ : (1 : ℝ≥0 → Ω → ℝ) + 0 = 1 := by ext t ω; simp
    rwa [hX, hμ, hσ] at hsum
  let F : ℝ → ℝ := fun x ↦ ((μ - S₀) - x) ^ 2 / 2
  have hF_smooth : ContDiff ℝ 2 F := by dsimp [F]; fun_prop
  have hd1 (x : ℝ) : deriv F x = -(μ - S₀ - x) := by
    have h : HasDerivAt F (((2 : ℝ) * ((μ - S₀) - x) ^ 1 * (0 - 1)) / 2) x := by
      dsimp [F]
      exact (((hasDerivAt_const x (μ - S₀)).sub (hasDerivAt_id x)).pow 2).div_const 2
    rw [h.deriv]; ring
  have hd2 (x : ℝ) : deriv (deriv F) x = 1 := by
    have heq : deriv F = fun y ↦ -(μ - S₀ - y) := funext hd1
    have h : HasDerivAt (fun y ↦ -(μ - S₀ - y)) (-(0 - 1)) x :=
      ((hasDerivAt_const x (μ - S₀)).sub (hasDerivAt_id x)).neg
    rw [heq, h.deriv]; ring
  have hito := (hB_ito.comp_contDiff hF_smooth).eq_indist
  have hdiff_congr : hW.localItoIntegral
      (fun s ω ↦ deriv F (ouCenteredPrice μ S₀ W s ω) * (1 : ℝ≥0 → Ω → ℝ) s ω) T =ᵐ[P]
      hW.localItoIntegral (-ouDrift μ S₀ W) T := by
    have heq : (fun (s : ℝ≥0) ω ↦ deriv F (ouCenteredPrice μ S₀ W s ω) * (1 : ℝ≥0 → Ω → ℝ) s ω) =
        -ouDrift μ S₀ W := by
      ext s ω; rw [Pi.one_apply, Pi.one_apply, mul_one, hd1, Pi.neg_apply, Pi.neg_apply,
        ouDrift_eq_sub_ouCenteredPrice]
    rw [heq]
  filter_upwards [hito, hdiff_congr] with ω hFω_all hIω
  have hFω := hFω_all T
  rw [ouCenteredPrice_zero] at hFω
  have hdr_eq : (∫ s in Ioc 0 T,
      (deriv F (ouCenteredPrice μ S₀ W s ω) * ouDrift μ S₀ W s ω +
        1 / 2 * deriv (deriv F) (ouCenteredPrice μ S₀ W s ω) *
          ((1 : ℝ≥0 → Ω → ℝ) s ω) ^ 2) ∂nnvolume) =
      -(∫ s in Ioc 0 T, (ouDrift μ S₀ W s ω) ^ 2 ∂nnvolume) + (T : ℝ) / 2 := by
    have h1 : (fun s : ℝ≥0 ↦ deriv F (ouCenteredPrice μ S₀ W s ω) * ouDrift μ S₀ W s ω +
        1 / 2 * deriv (deriv F) (ouCenteredPrice μ S₀ W s ω) * ((1 : ℝ≥0 → Ω → ℝ) s ω) ^ 2) =
        fun s ↦ -(ouDrift μ S₀ W s ω) ^ 2 + (1 / 2 : ℝ) := by
      ext s; rw [hd1, hd2, Pi.one_apply, Pi.one_apply, ← ouDrift_eq_sub_ouCenteredPrice]; ring
    have hcont_sq : Continuous (fun s : ℝ≥0 ↦ (ouDrift μ S₀ W s ω) ^ 2) :=
      (continuous_const.sub (continuous_ouStockPrice μ S₀ (hWc ω))).pow 2
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc 0 T)
      hcont_sq.continuousOn
    have hint_sq : IntegrableOn (fun s ↦ (ouDrift μ S₀ W s ω) ^ 2) (Ioc 0 T) nnvolume :=
      IntegrableOn.of_bound (by rw [nnvolume_Ioc]; exact ENNReal.coe_lt_top)
        hcont_sq.aestronglyMeasurable C
        ((ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦ hC s ⟨bot_le, hs.2⟩)
    have hint_neg : IntegrableOn (fun s ↦ -(ouDrift μ S₀ W s ω) ^ 2) (Ioc 0 T) nnvolume :=
      hint_sq.neg
    rw [h1, integral_add hint_neg
      (integrableOn_const (by rw [nnvolume_Ioc]; exact ENNReal.coe_ne_top)),
      integral_neg, setIntegral_const, smul_eq_mul, Measure.real_def, nnvolume_Ioc,
      tsub_zero, ENNReal.coe_toReal]
    ring
  rw [hdr_eq, hIω] at hFω
  have hF_eq : F (ouCenteredPrice μ S₀ W T ω) =
      ((μ - S₀) - ouCenteredPrice μ S₀ W T ω) ^ 2 / 2 := rfl
  have hF0_eq : F 0 = ((μ - S₀) - 0) ^ 2 / 2 := rfl
  rw [hF_eq, hF0_eq] at hFω
  linarith

/-- Pointwise evaluation of the Girsanov stochastic exponential $\mathcal{E}((-H) \bullet W)_T$:
almost surely under $P$, $\mathcal{E}((-H) \bullet W)_T = \exp(-X)$, where $X$ is
`ouLogDensityPathwise μ S₀ (ouCenteredPrice μ S₀ W) T`. -/
theorem stochasticExp_neg_ouDrift_ae_eq_exp_neg_pathwise {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {W : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hWc : ∀ ω, Continuous fun t : ℝ≥0 ↦ W t ω) (μ S₀ : ℝ) (T : ℝ≥0) :
    hW.stochasticExp (-ouDrift μ S₀ W) T =ᵐ[P]
      fun ω ↦ Real.exp (-ouLogDensityPathwise μ S₀ (ouCenteredPrice μ S₀ W) T ω) := by
  filter_upwards [localItoIntegral_neg_ouDrift_ae_eq_pathwise hW hWc μ S₀ T] with ω hI
  rw [hW.stochasticExp_apply, hI, itoQuadVar_apply, ouLogDensityPathwise_apply]
  have hsq : (∫ s in Ioc 0 T, ((-ouDrift μ S₀ W) s ω) ^ 2 ∂nnvolume) =
      ∫ s in Ioc 0 T, (μ - S₀ - ouCenteredPrice μ S₀ W s ω) ^ 2 ∂nnvolume :=
    setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ by
      rw [Pi.neg_apply, Pi.neg_apply, neg_sq, ouDrift_eq_sub_ouCenteredPrice]
  have hsq2 : (∫ t in Ioc 0 T, (ouDrift μ S₀ W t ω) ^ 2 ∂nnvolume) =
      ∫ s in Ioc 0 T, (μ - S₀ - ouCenteredPrice μ S₀ W s ω) ^ 2 ∂nnvolume :=
    setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ by rw [ouDrift_eq_sub_ouCenteredPrice]
  rw [hsq, hsq2]
  congr 1; ring

private lemma measurable_ouLogDensityPathwise (μ S₀ : ℝ) {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {W : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hWc : ∀ ω, Continuous fun t : ℝ≥0 ↦ W t ω) (T : ℝ≥0) :
    Measurable[ℱ T] (ouLogDensityPathwise μ S₀ (ouCenteredPrice μ S₀ W) T) := by
  have hB_adp : StronglyAdapted ℱ (ouCenteredPrice μ S₀ W) :=
    stronglyAdapted_ouCenteredPrice μ S₀ (fun t ↦ (hW.adapted t).stronglyMeasurable) hWc
  have hH_loc := locallyBrownianIntegrable_ouDrift hW hWc μ S₀
  have hqv_eq : (fun ω ↦ ∫ t in Ioc 0 T,
      (μ - S₀ - ouCenteredPrice μ S₀ W t ω) ^ 2 ∂nnvolume) =
      itoQuadVar (ouDrift μ S₀ W) T := by
    ext ω; rw [itoQuadVar_apply]
    exact setIntegral_congr_fun measurableSet_Ioc fun t _ ↦ by
      rw [ouDrift_eq_sub_ouCenteredPrice]
  have hqv_meas : Measurable[ℱ T] (itoQuadVar (ouDrift μ S₀ W) T) :=
    ((isStronglyPredictable_itoQuadVar hH_loc.isStronglyPredictable).stronglyAdapted T).measurable
  have hBT_meas : Measurable[ℱ T] (ouCenteredPrice μ S₀ W T) := (hB_adp T).measurable
  have hfun : ouLogDensityPathwise μ S₀ (ouCenteredPrice μ S₀ W) T = fun ω ↦
      (T : ℝ) / 2 + (μ - S₀) * ouCenteredPrice μ S₀ W T ω -
        (ouCenteredPrice μ S₀ W T ω) ^ 2 / 2 -
        (1 / 2 : ℝ) * itoQuadVar (ouDrift μ S₀ W) T ω := by
    ext ω; rw [ouLogDensityPathwise_apply, ← hqv_eq]
  rw [hfun]
  exact (((measurable_const.add (measurable_const.mul hBT_meas)).sub
    ((hBT_meas.pow_const 2).div_const 2)).sub (measurable_const.mul hqv_meas))

/-- Exact Radon–Nikodym recovery of $P$ from $\hat{\mathbb{P}}$: tilting `refMeasure hW μ S₀ T`
by the density $\exp(X)$ reproduces $P$ identically (`dP/d\hat{P} = \exp(X)`). -/
theorem withDensity_exp_ouLogDensityPathwise_eq {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {W : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hWc : ∀ ω, Continuous fun t : ℝ≥0 ↦ W t ω) (μ S₀ : ℝ) (T : ℝ≥0) :
    (refMeasure hW μ S₀ T).withDensity
        (fun ω ↦ ENNReal.ofReal
          (Real.exp (ouLogDensityPathwise μ S₀ (ouCenteredPrice μ S₀ W) T ω))) = P := by
  have hX_meas : Measurable (ouLogDensityPathwise μ S₀ (ouCenteredPrice μ S₀ W) T) :=
    (measurable_ouLogDensityPathwise (P := P) μ S₀ hW hWc T).mono (ℱ.le T) le_rfl
  have hZ_meas : Measurable (hW.stochasticExp (-ouDrift μ S₀ W) T) :=
    ((hW.stronglyAdapted_stochasticExp
      (locallyBrownianIntegrable_ouDrift hW hWc μ S₀).neg.isStronglyPredictable T).mono
      (ℱ.le T)).measurable
  let g : Ω → ℝ≥0∞ := fun ω ↦
    ENNReal.ofReal (Real.exp (ouLogDensityPathwise μ S₀ (ouCenteredPrice μ S₀ W) T ω))
  have hg_meas : Measurable g := (Real.continuous_exp.measurable.comp hX_meas).ennreal_ofReal
  rw [refMeasure_def, girsanovMeasure_def,
    ← MeasureTheory.withDensity_mul P hZ_meas.ennreal_ofReal hg_meas]
  have hae :
      (fun x ↦ ENNReal.ofReal (hW.stochasticExp (-ouDrift μ S₀ W) T x)) * g =ᵐ[P] 1 := by
    filter_upwards [stochasticExp_neg_ouDrift_ae_eq_exp_neg_pathwise hW hWc μ S₀ T] with ω hω
    dsimp only [g]
    rw [Pi.mul_apply, hω, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, neg_add_cancel,
      Real.exp_zero, ENNReal.ofReal_one, Pi.one_apply]
  rw [withDensity_congr_ae hae, withDensity_one]

/-- Exact log-likelihood ratio identity under both $P$ and $\hat{\mathbb{P}}$:
$\log\frac{\mathrm{d}P}{\mathrm{d}\hat{P}} = X$ almost everywhere. -/
theorem llr_refMeasure_ae_eq_ouLogDensityPathwise {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {W : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hWc : ∀ ω, Continuous fun t : ℝ≥0 ↦ W t ω) (μ S₀ : ℝ) (T : ℝ≥0) :
    llr P (refMeasure hW μ S₀ T) =ᵐ[refMeasure hW μ S₀ T]
        ouLogDensityPathwise μ S₀ (ouCenteredPrice μ S₀ W) T ∧
      llr P (refMeasure hW μ S₀ T) =ᵐ[P]
        ouLogDensityPathwise μ S₀ (ouCenteredPrice μ S₀ W) T := by
  have : IsProbabilityMeasure (refMeasure hW μ S₀ T) :=
    isProbabilityMeasure_refMeasure hW hWc μ S₀ T
  have hX_meas : Measurable (ouLogDensityPathwise μ S₀ (ouCenteredPrice μ S₀ W) T) :=
    (measurable_ouLogDensityPathwise (P := P) μ S₀ hW hWc T).mono (ℱ.le T) le_rfl
  have hll_ref : llr P (refMeasure hW μ S₀ T) =ᵐ[refMeasure hW μ S₀ T]
      ouLogDensityPathwise μ S₀ (ouCenteredPrice μ S₀ W) T := by
    have hll := TauCeti.llr_withDensity_exp (R := refMeasure hW μ S₀ T) hX_meas.aemeasurable
    rwa [withDensity_exp_ouLogDensityPathwise_eq hW hWc μ S₀ T] at hll
  exact ⟨hll_ref, (absolutelyContinuous_refMeasure hW hWc μ S₀ T).ae_eq hll_ref⟩

/-- Chain-rule log-likelihood identity for any probability measure $Q \ll P$:
$\log\frac{\mathrm{d}Q}{\mathrm{d}\hat{P}} - X = \log\frac{\mathrm{d}Q}{\mathrm{d}P}$ $Q$-almost
everywhere, providing the exact Radon–Nikodym bridge for dual relative-entropy representations. -/
theorem llr_sub_ouLogDensityPathwise_ae_eq {ℱ : Filtration ℝ≥0 mΩ} {P Q : Measure Ω}
    [IsProbabilityMeasure Q] {W : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hWc : ∀ ω, Continuous fun t : ℝ≥0 ↦ W t ω) (μ S₀ : ℝ) (T : ℝ≥0) (hQP : Q ≪ P) :
    (fun ω ↦ llr Q (refMeasure hW μ S₀ T) ω -
        ouLogDensityPathwise μ S₀ (ouCenteredPrice μ S₀ W) T ω) =ᵐ[Q]
      llr Q P := by
  have : IsProbabilityMeasure P := (hW.hasLaw_eval 0).isProbabilityMeasure
  have : IsProbabilityMeasure (refMeasure hW μ S₀ T) :=
    isProbabilityMeasure_refMeasure hW hWc μ S₀ T
  have hQ_ref : Q ≪ refMeasure hW μ S₀ T :=
    hQP.trans (absolutelyContinuous_refMeasure hW hWc μ S₀ T)
  have hchain := TauCeti.llr_add_llr hQP hQ_ref
  have hX_Q : llr P (refMeasure hW μ S₀ T) =ᵐ[Q]
      ouLogDensityPathwise μ S₀ (ouCenteredPrice μ S₀ W) T :=
    hQP.ae_eq (llr_refMeasure_ae_eq_ouLogDensityPathwise hW hWc μ S₀ T).2
  filter_upwards [hchain, hX_Q] with ω hc hx
  rw [Pi.add_apply, hx] at hc
  linarith

/-- Running supremum $\sup_{t \in [0, T]} |Y_t(\omega)|^2$ of a continuous-path process $Y$ on
$[0, T]$. -/
def pathSupSq (Y : ℝ≥0 → Ω → ℝ) (T : ℝ≥0) (ω : Ω) : ℝ :=
  sSup ((fun t : ℝ≥0 ↦ (Y t ω) ^ 2) '' Icc 0 T)

/-- Function-level unfolding lemma for `pathSupSq`. -/
theorem pathSupSq_def (Y : ℝ≥0 → Ω → ℝ) (T : ℝ≥0) :
    pathSupSq Y T = fun ω ↦ sSup ((fun t : ℝ≥0 ↦ (Y t ω) ^ 2) '' Icc 0 T) := rfl

/-- Pointwise evaluation formula for `pathSupSq`. -/
@[simp, grind =]
theorem pathSupSq_apply (Y : ℝ≥0 → Ω → ℝ) (T : ℝ≥0) (ω : Ω) :
    pathSupSq Y T ω = sSup ((fun t : ℝ≥0 ↦ (Y t ω) ^ 2) '' Icc 0 T) := rfl

/-- For every continuous path $t \mapsto Y_t(\omega)$ and every $t \in [0, T]$,
$(Y_t(\omega))^2 \le \mathrm{pathSupSq}\;Y\;T\;\omega$. -/
theorem sq_le_pathSupSq {Y : ℝ≥0 → Ω → ℝ} {T t : ℝ≥0} (ht : t ≤ T) {ω : Ω}
    (hYc : Continuous fun s : ℝ≥0 ↦ Y s ω) :
    (Y t ω) ^ 2 ≤ pathSupSq Y T ω :=
  le_csSup (isCompact_Icc.image (hYc.pow 2)).bddAbove ⟨t, ⟨bot_le, ht⟩, rfl⟩

/-- Nonnegativity of `pathSupSq` along continuous trajectories. -/
theorem pathSupSq_nonneg {Y : ℝ≥0 → Ω → ℝ} (T : ℝ≥0) {ω : Ω}
    (hYc : Continuous fun s : ℝ≥0 ↦ Y s ω) :
    0 ≤ pathSupSq Y T ω :=
  (sq_nonneg (Y 0 ω)).trans (sq_le_pathSupSq bot_le hYc)

private lemma aemeasurable_pathSupSq {Y : ℝ≥0 → Ω → ℝ} {μ : Measure Ω}
    (hY_meas : ∀ t, AEMeasurable (Y t) μ) (T : ℝ≥0)
    (hYc : ∀ᵐ ω ∂μ, Continuous fun t : ℝ≥0 ↦ Y t ω) :
    AEMeasurable (pathSupSq Y T) μ := by
  have hrc : ∀ᵐ ω ∂μ, ∀ t < T, ContinuousWithinAt (fun u ↦ (Y u ω) ^ 2) (Ioi t) t :=
    hYc.mono fun ω hω t _ ↦ (hω.pow 2).continuousWithinAt
  have hae_enn := MeasureTheory.aemeasurable_iSup_le_ofReal
    (X := fun t ω ↦ (Y t ω) ^ 2) (fun t ↦ (hY_meas t).pow_const 2) (T := T) hrc
  refine hae_enn.ennreal_toReal.congr ?_
  filter_upwards [hYc] with ω hω
  obtain ⟨t_max, ht_mem, ht_max⟩ := isCompact_Icc.exists_isMaxOn
    (nonempty_Icc.mpr (bot_le : (0 : ℝ≥0) ≤ T)) ((hω.pow 2).continuousOn)
  have hsup_eq : pathSupSq Y T ω = (Y t_max ω) ^ 2 := by
    rw [pathSupSq_apply]
    refine le_antisymm (csSup_le ⟨(Y 0 ω) ^ 2, ⟨0, ⟨le_rfl, bot_le⟩, rfl⟩⟩ ?_)
      (le_csSup (isCompact_Icc.image (hω.pow 2)).bddAbove ⟨t_max, ht_mem, rfl⟩)
    rintro _ ⟨t, ht, rfl⟩; exact ht_max ht
  have hiSup_eq : (⨆ t ≤ T, ENNReal.ofReal ((Y t ω) ^ 2)) =
      ENNReal.ofReal ((Y t_max ω) ^ 2) := by
    refine le_antisymm
      (iSup₂_le fun t ht ↦ ENNReal.ofReal_le_ofReal (ht_max ⟨bot_le, ht⟩))
      (le_iSup₂_of_le t_max ht_mem.2 le_rfl)
  rw [hiSup_eq, hsup_eq, ENNReal.toReal_ofReal (sq_nonneg _)]

/-- Path-supremum Gaussian exponential square-integrability for Brownian motion (Doob maximal /
Fernique bound): for any continuous Brownian motion $B$ under $Q$, any horizon $T \ge 0$, and any
$\varepsilon \ge 0$ with $8 \varepsilon (T + 1) < 1$,
$\exp\bigl(\varepsilon \sup_{0 \le t \le T} B_t^2\bigr)$ is $Q$-integrable. -/
theorem integrable_exp_mul_pathSupSq_of_lt {Q : Measure Ω} {B : ℝ≥0 → Ω → ℝ}
    (hB : IsBrownianReal B Q) (T : ℝ≥0) {ε : ℝ} (hε0 : 0 ≤ ε)
    (hεT : 8 * ε * ((T : ℝ) + 1) < 1) :
    Integrable (fun ω ↦ Real.exp (ε * pathSupSq B T ω)) Q := by
  have : IsProbabilityMeasure Q := (hB.hasLaw_eval 0).isProbabilityMeasure
  let p : ℝ := 4 * ε
  have hp0 : 0 ≤ p := by dsimp [p]; positivity
  have h2pT_lt : 2 * p * (T : ℝ) < 1 := by
    dsimp [p]; nlinarith [hε0, T.coe_nonneg]
  let B' : ℝ≥0 → Ω → ℝ := fun t ↦ (hB.aemeasurable t).mk (B t)
  have hB'_sm (t : ℝ≥0) : StronglyMeasurable (B' t) :=
    (hB.aemeasurable t).measurable_mk.stronglyMeasurable
  have hB'_ae (t : ℝ≥0) : B t =ᵐ[Q] B' t := (hB.aemeasurable t).ae_eq_mk
  have hB'_pre : IsPreBrownianReal B' Q := hB.toIsPreBrownianReal.congr hB'_ae
  let 𝒢 : Filtration ℝ≥0 mΩ := Filtration.natural B' hB'_sm
  have hB'_filt : IsFilteredPreBrownianReal 𝒢 B' Q :=
    hB'_pre.isFilteredPreBrownianReal_natural hB'_sm
  let M : ℝ≥0 → Ω → ℝ := fun t ω ↦ Real.exp (p * (B' t ω) ^ 2)
  have hM_adp : StronglyAdapted 𝒢 M := fun t ↦
    Real.continuous_exp.comp_stronglyMeasurable
      (((Filtration.stronglyAdapted_natural hB'_sm t).pow 2).const_mul p)
  have hM_int {t : ℝ≥0} (ht : t ≤ T) : Integrable (M t) Q := by
    rcases eq_or_ne t 0 with rfl | ht_ne
    · have h0 : M 0 =ᵐ[Q] fun _ ↦ (1 : ℝ) :=
        hB'_pre.eval_zero_ae_eq_zero.mono fun ω hω ↦ by simp [M, hω]
      exact (integrable_const 1).congr h0.symm
    · have ht_pos : 0 < (t : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr ht_ne)
      have hstd : HasLaw (fun ω ↦ B' t ω / Real.sqrt (t : ℝ)) (gaussianReal 0 1) Q := by
        have hlaw := hB'_pre.hasLaw_eval t
        have hm : HasLaw (fun x : ℝ ↦ (Real.sqrt (t : ℝ))⁻¹ * x) (gaussianReal 0 1)
            (gaussianReal 0 t) := by
          refine ⟨by fun_prop, ?_⟩
          rw [gaussianReal_map_const_mul, mul_zero]
          congr 1; apply NNReal.coe_injective
          rw [NNReal.coe_mul, NNReal.coe_one, NNReal.coe_mk,
            inv_pow, Real.sq_sqrt ht_pos.le, inv_mul_cancel₀ ht_pos.ne']
        simpa [Function.comp_def, div_eq_inv_mul] using hm.comp hlaw
      let w : ℝ := p * (t : ℝ)
      have h2w_lt : 2 * 1 * w < 1 := by
        dsimp [w]; nlinarith [NNReal.coe_le_coe.mpr ht, hp0]
      have hmem : (1 : ℝ) ∈ integrableExpSet (fun x : ℝ ↦ w * x ^ 2) (gaussianReal 0 1) := by
        rw [TauCeti.Probability.mem_integrableExpSet_mul_sq_gaussianReal_iff]; exact h2w_lt
      simp only [integrableExpSet, Set.mem_ofPred_eq, one_mul] at hmem
      rw [← hstd.map_eq] at hmem
      have hintZ := (integrable_map_measure (by fun_prop) hstd.aemeasurable).mp hmem
      exact hintZ.congr (.of_forall fun ω ↦ by
        dsimp [M, w]; congr 1
        rw [div_pow, Real.sq_sqrt ht_pos.le]
        field_simp [ht_pos.ne'])
  let N : ℝ≥0 → Ω → ℝ := fun t ω ↦ M (min t T) ω
  let ℋ : Filtration ℝ≥0 mΩ :=
    ⟨fun t ↦ 𝒢 (min t T), fun _ _ hst ↦ 𝒢.mono (min_le_min_right T hst), fun t ↦ 𝒢.le _⟩
  have hN_sub : Submartingale N ℋ Q := by
    refine ⟨fun t ↦ hM_adp (min t T), fun s t hst ↦ ?_, fun t ↦ hM_int (min_le_right t T)⟩
    let u := min s T
    let v := min t T
    have huv : u ≤ v := min_le_min_right T hst
    change M u ≤ᵐ[Q] Q[M v | 𝒢 u]
    rcases eq_or_lt_of_le huv with heq | hlt
    · rw [heq]
      exact (EventuallyEq.of_eq (condExp_of_stronglyMeasurable (𝒢.le v) (hM_adp v)
        (hM_int (min_le_right t T)))).symm.le
    · let Δ : ℝ≥0 := v - u
      have hΔ_pos : 0 < (Δ : ℝ) := by
        dsimp [Δ]; rw [NNReal.coe_sub huv]; exact sub_pos.mpr (NNReal.coe_lt_coe.mpr hlt)
      let f : ℝ × ℝ → ℝ := fun (x, y) ↦ Real.exp (p * (x + y) ^ 2)
      have hf_cont : Continuous f := by unfold f; fun_prop
      have hcomp_eq : (fun ω ↦ f (B' u ω, (B' v - B' u) ω)) = M v := by
        ext ω; dsimp [f, M, Pi.sub_apply]; rw [add_sub_cancel]
      have hY_meas : Measurable (B' v - B' u) := (hB'_sm v).measurable.sub (hB'_sm u).measurable
      have hc1 := condExp_comp_prodMk_ae_eq_integral_of_indep (𝒢.le u)
        (Filtration.stronglyAdapted_natural hB'_sm u).measurable hY_meas
        (hB'_filt.indep_sub huv) hf_cont.stronglyMeasurable
        (hcomp_eq ▸ hM_int (min_le_right t T))
      rw [hcomp_eq] at hc1
      refine Filter.EventuallyLE.trans (.of_forall fun ω ↦ ?_) hc1.symm.le
      rw [(hB'_filt.hasLaw_sub_of_le huv).map_eq]
      let x := B' u ω
      have hpush : gaussianReal 0 Δ =
          (gaussianReal 0 1).map (fun z : ℝ ↦ Real.sqrt (Δ : ℝ) * z) := by
        rw [gaussianReal_map_const_mul, mul_zero, mul_one]
        congr 1; apply NNReal.coe_injective
        rw [NNReal.coe_mk, Real.sq_sqrt hΔ_pos.le]
      have hshift_law : (gaussianReal 0 1).map (fun z : ℝ ↦ z + x / Real.sqrt (Δ : ℝ)) =
          gaussianReal (x / Real.sqrt (Δ : ℝ)) 1 := by
        simpa using gaussianReal_map_add_const (μ := 0) (v := 1) (x / Real.sqrt (Δ : ℝ))
      let u_param : ℝ := p * (Δ : ℝ)
      have hu_lt : u_param < 2⁻¹ := by
        dsimp [u_param, Δ]
        rw [NNReal.coe_sub huv]
        have hvT : (v : ℝ) ≤ (T : ℝ) := NNReal.coe_le_coe.mpr (min_le_right t T)
        nlinarith [u.coe_nonneg]
      have hrew_f (z : ℝ) :
          f (x, Real.sqrt (Δ : ℝ) * z) =
            Real.exp (u_param * (z + x / Real.sqrt (Δ : ℝ)) ^ 2) := by
        dsimp [f, u_param]; congr 1
        have hsq : Real.sqrt (Δ : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hΔ_pos).ne'
        have hsq2 : Real.sqrt (Δ : ℝ) ^ 2 = (Δ : ℝ) := Real.sq_sqrt hΔ_pos.le
        have hlin : x + Real.sqrt (Δ : ℝ) * z =
            Real.sqrt (Δ : ℝ) * (z + x / Real.sqrt (Δ : ℝ)) := by
          field_simp [hsq]; ring
        rw [hlin, mul_pow, hsq2]; ring
      rw [hpush, integral_map (by fun_prop) (by unfold f; fun_prop)]
      have hint_eq : (∫ a : ℝ, (fun y ↦ f (x, y)) ((fun z ↦ Real.sqrt (Δ : ℝ) * z) a)
          ∂gaussianReal 0 1) =
          ∫ z : ℝ, Real.exp (u_param * (z + x / Real.sqrt (Δ : ℝ)) ^ 2) ∂gaussianReal 0 1 :=
        integral_congr_ae (.of_forall fun z ↦ hrew_f z)
      rw [hint_eq]
      have hmgf1 := TauCeti.Probability.mgf_sq_gaussianReal_one (x / Real.sqrt (Δ : ℝ)) hu_lt
      have hint_rew : (∫ z : ℝ, Real.exp (u_param * (z + x / Real.sqrt (Δ : ℝ)) ^ 2)
          ∂gaussianReal 0 1) =
          mgf (fun w : ℝ ↦ w ^ 2) (gaussianReal (x / Real.sqrt (Δ : ℝ)) 1) u_param := by
        rw [← hshift_law, mgf, integral_map (by fun_prop) (by fun_prop)]
      rw [hint_rew, hmgf1]
      have h1_2u_pos : 0 < 1 - 2 * u_param := by linarith
      have hu_nn : 0 ≤ u_param := by dsimp [u_param]; positivity
      have hfactor_ge_one : 1 ≤ (1 - 2 * u_param) ^ (-1 / 2 : ℝ) := by
        rw [show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by norm_num, Real.rpow_neg h1_2u_pos.le]
        exact (one_le_inv₀ (Real.rpow_pos_of_pos h1_2u_pos _)).mpr
          (Real.rpow_le_one h1_2u_pos.le (by linarith) (by positivity))
      have hexp_ge : p * x ^ 2 ≤
          (x / Real.sqrt (Δ : ℝ)) ^ 2 * u_param / (1 - 2 * u_param) := by
        rw [div_pow, Real.sq_sqrt hΔ_pos.le]
        have hnum : x ^ 2 / (Δ : ℝ) * u_param = p * x ^ 2 := by
          dsimp [u_param]; field_simp [hΔ_pos.ne']
        rw [hnum, le_div_iff₀ h1_2u_pos]
        have hpx : 0 ≤ p * x ^ 2 := mul_nonneg hp0 (sq_nonneg x)
        nlinarith [hpx, hu_nn]
      calc M u ω
          = 1 * Real.exp (p * x ^ 2) := (one_mul _).symm
        _ ≤ (1 - 2 * u_param) ^ (-1 / 2 : ℝ) *
              Real.exp ((x / Real.sqrt (Δ : ℝ)) ^ 2 * u_param / (1 - 2 * u_param)) :=
            mul_le_mul hfactor_ge_one (Real.exp_le_exp.mpr hexp_ge) (Real.exp_pos _).le
              (by linarith)
  obtain ⟨S, hSc, hST, hS⟩ :=
    TopologicalSpace.exists_countable_subset_Iic_exists_mem_lt (α := ℝ) T
  let S' : Set ℝ≥0 := insert T S
  have hS'_cnt : S'.Countable := hSc.insert T
  have hS'_le : ∀ t ∈ S', t ≤ T := by
    rintro t (rfl | ht)
    · exact le_rfl
    · exact hST ht
  have hae_agree : ∀ᵐ ω ∂Q, ∀ t ∈ S', B t ω = B' t ω :=
    (ae_ball_iff hS'_cnt).mpr fun t _ ↦ hB'_ae t
  have hlevel : ∀ k : ℕ, (2 : ℝ≥0∞) ^ (k + 1) *
      Q {ω | 2 ^ k < ⨆ t : S', ENNReal.ofReal (Real.sqrt (N t.1 ω))} ≤
      2 * 2⁻¹ ^ k * ENNReal.ofReal (∫ ω, N T ω ∂Q) := by
    intro k
    have := hS'_cnt.to_subtype
    have hsqrt : (2 : ℝ≥0∞) ^ k = ENNReal.ofReal (Real.sqrt ((4 ^ k : ℝ≥0) : ℝ)) := by
      have : Real.sqrt ((4 ^ k : ℝ≥0) : ℝ) = 2 ^ k := by
        rw [Real.sqrt_eq_iff_mul_self_eq_of_pos (by positivity), ← mul_pow]; norm_num
      rw [this, ENNReal.ofReal_pow zero_le_two, ENNReal.ofReal_ofNat]
    have hset : {ω | 2 ^ k < ⨆ t : S', ENNReal.ofReal (Real.sqrt (N t.1 ω))} =
        {ω | ∃ t ∈ S', ((4 ^ k : ℝ≥0) : ℝ) < N t ω} := by
      ext ω
      simp only [mem_ofPred_eq, lt_iSup_iff, Subtype.exists, exists_prop, hsqrt,
        ENNReal.ofReal_lt_ofReal_iff_of_nonneg (Real.sqrt_nonneg _),
        Real.sqrt_lt_sqrt_iff (NNReal.coe_nonneg _)]
    have hmax := (hN_sub.mul_measure_exists_mem_lt_le_setIntegral_of_countable
      (fun _ _ ↦ (Real.exp_pos _).le) (4 ^ k) hS'_cnt hS'_le).trans
      (ENNReal.ofReal_le_ofReal
        (setIntegral_le_integral (hN_sub.integrable T) (.of_forall fun _ ↦ (Real.exp_pos _).le)))
    rw [← hset] at hmax
    have hinv : (2 : ℝ≥0∞)⁻¹ ^ k * 2 ^ k = 1 := by
      rw [← mul_pow, ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top, one_pow]
    have h4 : ((4 ^ k : ℝ≥0) : ℝ≥0∞) = 2 ^ k * 2 ^ k := by
      push_cast; rw [← mul_pow]; norm_num
    have hpow : (2 : ℝ≥0∞) ^ (k + 1) = 2 * 2⁻¹ ^ k * ((4 ^ k : ℝ≥0) : ℝ≥0∞) :=
      calc (2 : ℝ≥0∞) ^ (k + 1) = 2 * (2⁻¹ ^ k * 2 ^ k) * 2 ^ k := by rw [hinv]; ring
        _ = 2 * 2⁻¹ ^ k * ((4 ^ k : ℝ≥0) : ℝ≥0∞) := by rw [h4]; ring
    rw [hpow, mul_assoc]
    gcongr
  let Y_sup : Ω → ℝ≥0∞ := fun ω ↦ ⨆ t : S', ENNReal.ofReal (Real.sqrt (N t.1 ω))
  let B_set : ℕ → Set Ω := fun k ↦ toMeasurable Q {ω | 2 ^ k < Y_sup ω}
  have hlint_lt : ∫⁻ ω, Y_sup ω ∂Q < ∞ := by
    calc ∫⁻ ω, Y_sup ω ∂Q
        ≤ ∫⁻ ω, 1 + ∑' k : ℕ, (B_set k).indicator (fun _ ↦ (2 : ℝ≥0∞) ^ (k + 1)) ω ∂Q := by
          refine lintegral_mono fun ω ↦ (ENNReal.le_one_add_tsum_pow_indicator (Y_sup ω)).trans ?_
          gcongr with k
          split_ifs with h
          · rw [indicator_of_mem (subset_toMeasurable Q _ h)]
          · exact bot_le
      _ = Q univ + ∑' k : ℕ, 2 ^ (k + 1) * Q {ω | 2 ^ k < Y_sup ω} := by
          rw [lintegral_add_left measurable_const, lintegral_const, one_mul,
            lintegral_tsum fun k ↦ (measurable_const.indicator
              (measurableSet_toMeasurable _ _)).aemeasurable]
          simp_rw [lintegral_indicator_const (measurableSet_toMeasurable _ _),
            measure_toMeasurable]
      _ ≤ Q univ + ∑' k : ℕ, 2 * 2⁻¹ ^ k * ENNReal.ofReal (∫ ω, N T ω ∂Q) :=
          add_le_add le_rfl (tsum_le_tsum hlevel)
      _ = Q univ + 4 * ENNReal.ofReal (∫ ω, N T ω ∂Q) := by
          rw [ENNReal.tsum_mul_right, ENNReal.tsum_mul_left, ENNReal.tsum_geometric,
            ENNReal.one_sub_inv_two, inv_inv]
          norm_num
      _ < ∞ := ENNReal.add_lt_top.mpr ⟨measure_lt_top Q univ,
          ENNReal.mul_lt_top ENNReal.ofNat_lt_top ENNReal.ofReal_lt_top⟩
  have hae_dom : ∀ᵐ ω ∂Q, ENNReal.ofReal (Real.exp (ε * pathSupSq B T ω)) ≤ Y_sup ω := by
    filter_upwards [hB.cont, hae_agree] with ω hcω hagr
    obtain ⟨t_max, ht_mem, ht_max⟩ := isCompact_Icc.exists_isMaxOn
      (nonempty_Icc.mpr (bot_le : (0 : ℝ≥0) ≤ T)) ((hcω.pow 2).continuousOn)
    have hsup_eq : pathSupSq B T ω = (B t_max ω) ^ 2 := by
      rw [pathSupSq_apply]
      refine le_antisymm (csSup_le ⟨(B 0 ω) ^ 2, ⟨0, ⟨le_rfl, bot_le⟩, rfl⟩⟩ ?_)
        (le_csSup (isCompact_Icc.image (hcω.pow 2)).bddAbove ⟨t_max, ht_mem, rfl⟩)
      rintro _ ⟨t, ht, rfl⟩; exact ht_max ht
    rw [hsup_eq]
    have hle_2ε : ENNReal.ofReal (Real.exp (ε * (B t_max ω) ^ 2)) ≤
        ENNReal.ofReal (Real.exp (2 * ε * (B t_max ω) ^ 2)) :=
      ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by nlinarith [sq_nonneg (B t_max ω)]))
    refine hle_2ε.trans (le_of_forall_lt fun a ha ↦ ?_)
    have hatop : a ≠ ∞ := ha.ne_top
    rw [← ENNReal.ofReal_toReal hatop, ENNReal.ofReal_lt_ofReal_iff'] at ha
    let g_cont : ℝ≥0 → ℝ := fun u ↦ Real.exp (2 * ε * (B u ω) ^ 2)
    have hg_rc : ∀ t < T, ContinuousWithinAt g_cont (Ioi t) t := fun t _ ↦
      (Real.continuous_exp.comp (continuous_const.mul (hcω.pow 2))).continuousWithinAt
    rcases eq_or_lt_of_le ht_mem.2 with rfl | ht_lt
    · have hT_mem : t_max ∈ S' := Set.mem_insert t_max S
      have hsqN : Real.sqrt (N t_max ω) = g_cont t_max := by
        dsimp [N, M, p, g_cont]
        rw [min_self, ← hagr t_max hT_mem, ← Real.exp_half]
        congr 1; ring
      refine lt_of_lt_of_le ?_ (le_iSup (fun t : S' ↦ ENNReal.ofReal (Real.sqrt (N t.1 ω)))
        ⟨t_max, hT_mem⟩)
      rw [hsqN, ← ENNReal.ofReal_toReal hatop,
        ENNReal.ofReal_lt_ofReal_iff_of_nonneg ENNReal.toReal_nonneg]
      exact ha.1
    · obtain ⟨s, hs, has⟩ := hS hg_rc ht_mem.2 ha.1
      have hs_mem : s ∈ S' := Set.mem_insert_of_mem T hs
      have hsT : s ≤ T := hST hs
      have hsqN : Real.sqrt (N s ω) = g_cont s := by
        dsimp [N, M, p, g_cont]
        rw [min_eq_left hsT, ← hagr s hs_mem, ← Real.exp_half]
        congr 1; ring
      refine lt_of_lt_of_le ?_ (le_iSup (fun t : S' ↦ ENNReal.ofReal (Real.sqrt (N t.1 ω)))
        ⟨s, hs_mem⟩)
      rw [hsqN, ← ENNReal.ofReal_toReal hatop,
        ENNReal.ofReal_lt_ofReal_iff_of_nonneg ENNReal.toReal_nonneg]
      exact has
  have haesm_exp : AEStronglyMeasurable (fun ω ↦ Real.exp (ε * pathSupSq B T ω)) Q :=
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).measurable.comp_aemeasurable
      (aemeasurable_pathSupSq hB.aemeasurable T hB.cont)).aestronglyMeasurable
  exact ⟨haesm_exp, hasFiniteIntegral_iff_ofReal (.of_forall fun _ ↦ (Real.exp_pos _).le) |>.mpr
    ((lintegral_mono_ae hae_dom).trans_lt hlint_lt)⟩

/-- Existence of a positive exponential-square moment for the running supremum of any continuous
Brownian motion on $[0, T]$: $\exists \varepsilon > 0,\;\mathbb{E}_Q\bigl[\exp(\varepsilon
\sup_{0 \le t \le T} B_t^2)\bigr] < \infty$. -/
theorem exists_integrable_exp_mul_sup_sq_brownian {Q : Measure Ω} {B : ℝ≥0 → Ω → ℝ}
    (hB : IsBrownianReal B Q) (T : ℝ≥0) :
    ∃ ε : ℝ, 0 < ε ∧ Integrable (fun ω ↦ Real.exp (ε * pathSupSq B T ω)) Q := by
  refine ⟨(16 * ((T : ℝ) + 1))⁻¹, by positivity,
    integrable_exp_mul_pathSupSq_of_lt hB T (by positivity) ?_⟩
  have hpos : 0 < (T : ℝ) + 1 := by positivity
  have : 8 * (16 * ((T : ℝ) + 1))⁻¹ * ((T : ℝ) + 1) = 1 / 2 := by
    field_simp [hpos.ne']; ring
  linarith

/-- Existence of a positive exponential-square moment for the running supremum of the
Ornstein–Uhlenbeck risky asset $S_t$ and centered increment $B_t = S_t - S_0$ on $[0, T]$ under
both $P$ and $\hat{\mathbb{P}}$. -/
theorem exists_integrable_exp_mul_sup_sq_ouStockPrice {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {W : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hWc : ∀ ω, Continuous fun t : ℝ≥0 ↦ W t ω) (μ S₀ : ℝ) (T : ℝ≥0) :
    (∃ ε : ℝ, 0 < ε ∧
      Integrable (fun ω ↦ Real.exp (ε * pathSupSq (ouCenteredPrice μ S₀ W) T ω))
        (refMeasure hW μ S₀ T)) ∧
    (∃ ε : ℝ, 0 < ε ∧
      Integrable (fun ω ↦ Real.exp (ε * pathSupSq (ouStockPrice μ S₀ W) T ω)) P) := by
  have : IsProbabilityMeasure P := (hW.hasLaw_eval 0).isProbabilityMeasure
  have : IsProbabilityMeasure (refMeasure hW μ S₀ T) :=
    isProbabilityMeasure_refMeasure hW hWc μ S₀ T
  constructor
  · obtain ⟨_, hB_ref⟩ := isFilteredPreBrownianReal_ouRefBrownian hW hWc μ S₀ T
    obtain ⟨ε, hε, hint_ref⟩ := exists_integrable_exp_mul_sup_sq_brownian hB_ref T
    refine ⟨ε, hε, hint_ref.congr ?_⟩
    have h0_Q : ∀ᵐ ω ∂refMeasure hW μ S₀ T, W 0 ω = 0 :=
      (refMeasure_absolutelyContinuous hW μ S₀ T) hW.eval_zero_ae_eq_zero
    filter_upwards [h0_Q] with ω h0
    congr 2
    rw [pathSupSq_apply, pathSupSq_apply]
    congr 1; ext y; simp only [mem_image]
    refine ⟨fun ⟨t, ht, hy⟩ ↦ ⟨t, ht, ?_⟩, fun ⟨t, ht, hy⟩ ↦ ⟨t, ht, ?_⟩⟩
    · rw [ouRefBrownian_eq_ouCenteredPrice_add_zero μ S₀ (hWc ω) ht.2, h0, add_zero] at hy
      exact hy
    · rw [ouRefBrownian_eq_ouCenteredPrice_add_zero μ S₀ (hWc ω) ht.2, h0, add_zero]
      exact hy
  · have hW_bm : IsBrownianReal W P := ⟨hW.toIsPreBrownianReal, .of_forall hWc⟩
    let C₁ : ℝ := |μ| + |S₀ - μ|
    let C₂ : ℝ := 1 + (T : ℝ)
    have hS_sup_le : ∀ᵐ ω ∂P, pathSupSq (ouStockPrice μ S₀ W) T ω ≤
        2 * C₁ ^ 2 + 2 * C₂ ^ 2 * pathSupSq W T ω := by
      filter_upwards [hW.eval_zero_ae_eq_zero] with ω hW0
      rw [pathSupSq_apply]
      refine csSup_le ⟨(ouStockPrice μ S₀ W 0 ω) ^ 2, ⟨0, ⟨le_rfl, bot_le⟩, rfl⟩⟩ ?_
      rintro _ ⟨t, ht, rfl⟩
      let M_W : ℝ := Real.sqrt (pathSupSq W T ω)
      have hMW_nn : 0 ≤ M_W := Real.sqrt_nonneg _
      have hMW_sq : M_W ^ 2 = pathSupSq W T ω := Real.sq_sqrt (pathSupSq_nonneg T (hWc ω))
      have hW_le (u : ℝ≥0) (hu : u ≤ T) : |W u ω| ≤ M_W := by
        rw [← Real.sqrt_sq_eq_abs]
        exact Real.sqrt_le_sqrt (sq_le_pathSupSq hu (hWc ω))
      have hint_abs : |∫ s in (0 : ℝ)..(t : ℝ),
          Real.exp (-1 * ((t : ℝ) - s)) * (W s.toNNReal ω - W 0 ω)| ≤ (T : ℝ) * M_W := by
        rw [intervalIntegral.integral_of_le t.coe_nonneg]
        have hcont_int : Continuous (fun s : ℝ ↦
            Real.exp (-1 * ((t : ℝ) - s)) * (W s.toNNReal ω - W 0 ω)) := by
          have hw : Continuous (fun u : ℝ≥0 ↦ W u ω) := hWc ω
          fun_prop
        have hnorm_le := norm_setIntegral_le_of_norm_le_const
          (f := fun s : ℝ ↦ Real.exp (-1 * ((t : ℝ) - s)) * (W s.toNNReal ω - W 0 ω))
          (s := Ioc (0 : ℝ) (t : ℝ)) (C := M_W)
          (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top)
          (fun s hs ↦ by
            rw [Real.norm_eq_abs, hW0, sub_zero, abs_mul, abs_of_pos (Real.exp_pos _)]
            have hexp1 : Real.exp (-1 * ((t : ℝ) - s)) ≤ 1 :=
              Real.exp_le_one_iff.mpr (by linarith [hs.2])
            have hsT : s.toNNReal ≤ T := by
              rw [← NNReal.coe_le_coe, Real.coe_toNNReal s hs.1.le]
              exact hs.2.trans (NNReal.coe_le_coe.mpr ht.2)
            exact mul_le_of_le_one_left (abs_nonneg _) hexp1 |>.trans (hW_le s.toNNReal hsT))
        rw [Real.norm_eq_abs, Measure.real_def, Real.volume_Ioc, sub_zero,
          ENNReal.toReal_ofReal t.coe_nonneg] at hnorm_le
        exact hnorm_le.trans
          ((mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr ht.2) hMW_nn).trans_eq
            (mul_comm _ _))
      have hpt : |ouStockPrice μ S₀ W t ω| ≤ C₁ + C₂ * M_W := by
        rw [ouStockPrice_apply, ornsteinUhlenbeckPathwise_apply, hW0, sub_zero]
        have hexp_le : |Real.exp (-1 * (t : ℝ)) * (S₀ - μ)| ≤ |S₀ - μ| := by
          rw [abs_mul, abs_of_pos (Real.exp_pos _)]
          exact mul_le_of_le_one_left (abs_nonneg _)
            (Real.exp_le_one_iff.mpr (by linarith [t.coe_nonneg]))
        have hWt_le : |1 * W t ω| ≤ M_W := by simpa using hW_le t ht.2
        have hconv_le : |1 * 1 * ∫ s in (0 : ℝ)..(t : ℝ),
            Real.exp (-1 * ((t : ℝ) - s)) * (W s.toNNReal ω - 0)| ≤ (T : ℝ) * M_W := by
          simpa [hW0] using hint_abs
        have htri1 := abs_sub (μ + Real.exp (-1 * (t : ℝ)) * (S₀ - μ) + 1 * W t ω)
          (1 * 1 * ∫ s in (0 : ℝ)..(t : ℝ),
            Real.exp (-1 * ((t : ℝ) - s)) * (W s.toNNReal ω - 0))
        have htri2 := abs_add_le (μ + Real.exp (-1 * (t : ℝ)) * (S₀ - μ)) (1 * W t ω)
        have htri3 := abs_add_le μ (Real.exp (-1 * (t : ℝ)) * (S₀ - μ))
        dsimp [C₁, C₂]
        linarith
      have hsq_le : (ouStockPrice μ S₀ W t ω) ^ 2 ≤ (C₁ + C₂ * M_W) ^ 2 := by
        rw [← sq_abs (ouStockPrice μ S₀ W t ω)]
        exact pow_le_pow_left₀ (abs_nonneg _) hpt 2
      have h2ab : (C₁ + C₂ * M_W) ^ 2 ≤ 2 * C₁ ^ 2 + 2 * (C₂ * M_W) ^ 2 := by
        nlinarith [sq_nonneg (C₁ - C₂ * M_W)]
      calc (ouStockPrice μ S₀ W t ω) ^ 2
          ≤ 2 * C₁ ^ 2 + 2 * (C₂ * M_W) ^ 2 := hsq_le.trans h2ab
        _ = 2 * C₁ ^ 2 + 2 * C₂ ^ 2 * pathSupSq W T ω := by rw [mul_pow, hMW_sq, mul_assoc]
    obtain ⟨εW, hεW_pos, hint_W⟩ := exists_integrable_exp_mul_sup_sq_brownian hW_bm T
    let ε : ℝ := εW / (2 * C₂ ^ 2)
    have hC₂_pos : 0 < C₂ := by dsimp [C₂]; positivity
    have hε_pos : 0 < ε := div_pos hεW_pos (by positivity)
    have haesm_S : AEStronglyMeasurable
        (fun ω ↦ Real.exp (ε * pathSupSq (ouStockPrice μ S₀ W) T ω)) P := by
      have hadp := stronglyAdapted_ouStockPrice μ S₀
        (fun t ↦ (hW.adapted t).stronglyMeasurable) hWc
      exact ((Real.continuous_exp.comp
        (continuous_const.mul continuous_id)).measurable.comp_aemeasurable
        (aemeasurable_pathSupSq (fun t ↦ ((hadp t).mono (ℱ.le t)).aemeasurable) T
          (.of_forall fun ω ↦ continuous_ouStockPrice μ S₀ (hWc ω)))).aestronglyMeasurable
    refine ⟨ε, hε_pos, (hint_W.const_mul (Real.exp (2 * ε * C₁ ^ 2))).mono' haesm_S ?_⟩
    filter_upwards [hS_sup_le] with ω hle
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), ← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have h1 : ε * (2 * C₂ ^ 2) = εW := div_mul_cancel₀ εW (by positivity)
    calc ε * pathSupSq (ouStockPrice μ S₀ W) T ω
        ≤ ε * (2 * C₁ ^ 2 + 2 * C₂ ^ 2 * pathSupSq W T ω) :=
          mul_le_mul_of_nonneg_left hle hε_pos.le
      _ = 2 * ε * C₁ ^ 2 + (ε * (2 * C₂ ^ 2)) * pathSupSq W T ω := by ring
      _ = 2 * ε * C₁ ^ 2 + εW * pathSupSq W T ω := by rw [h1]

end HitsudaGirsanovAndBounds

/-! ### 4. Canonical nontrivial Wiener-space witness for the Ornstein–Uhlenbeck market model -/

section WienerSpaceWitness

/-- Canonical `[Nontrivial]` Wiener-space instantiation of the Ornstein–Uhlenbeck market model with
linear price impact: on `(ℕ → C(unitInterval, ℝ), stdWienerInfinitePi)` driven by
`gluedWienerProcess`, the OU stock price solves the pathwise Langevin equation, admissible
strategies satisfy the self-financing wealth identity, the Hitsuda–Girsanov reference measure
$\hat{\mathbb{P}}$ is an equivalent probability measure under which `ouRefBrownian` is a continuous
filtered Brownian motion agreeing with $S - S_0$ on $[0, T]$, $\log(\mathrm{d}P/\mathrm{d}\hat{P})$
matches `ouLogDensityPathwise`, and $\sup_{0 \le t \le T} S_t^2$ has a finite positive exponential
moment. -/
theorem exists_gluedWiener_marketModel_witness (μ S₀ : ℝ) (T : ℝ≥0) :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : @Measure Ω mΩ)
      (_ : @IsProbabilityMeasure Ω mΩ P) (ℱ : Filtration ℝ≥0 mΩ)
      (W : ℝ≥0 → Ω → ℝ) (hW : IsFilteredPreBrownianReal ℱ W P),
      Nontrivial Ω ∧
      (∀ ω, Continuous fun t : ℝ≥0 ↦ W t ω) ∧
      (∀ ω, W 0 ω = 0) ∧
      IsAdmissibleStrategy ℱ P T (ouStockPrice μ S₀ W) ∧
      IsProbabilityMeasure (refMeasure hW μ S₀ T) ∧
      refMeasure hW μ S₀ T ≪ P ∧ P ≪ refMeasure hW μ S₀ T ∧
      IsFilteredPreBrownianReal ℱ (ouRefBrownian μ S₀ W T) (refMeasure hW μ S₀ T) ∧
      IsBrownianReal (ouRefBrownian μ S₀ W T) (refMeasure hW μ S₀ T) ∧
      (∀ t ≤ T, ∀ ω, ouRefBrownian μ S₀ W T t ω = ouCenteredPrice μ S₀ W t ω) ∧
      (llr P (refMeasure hW μ S₀ T) =ᵐ[P]
        ouLogDensityPathwise μ S₀ (ouCenteredPrice μ S₀ W) T) ∧
      (∃ ε : ℝ, 0 < ε ∧
        Integrable (fun ω ↦ Real.exp (ε * pathSupSq (ouStockPrice μ S₀ W) T ω)) P) := by
  let Ω := ℕ → C(unitInterval, ℝ)
  let P : Measure Ω := stdWienerInfinitePi
  let W : ℝ≥0 → Ω → ℝ := gluedWienerProcess
  have hm : ∀ t, StronglyMeasurable (W t) :=
    fun t ↦ (measurable_gluedWienerProcess t).stronglyMeasurable
  let ℱ : Filtration ℝ≥0 inferInstance := Filtration.natural W hm
  have hW : IsFilteredPreBrownianReal ℱ W P :=
    isPreBrownianReal_gluedWienerProcess.isFilteredPreBrownianReal_natural hm
  have hWc : ∀ ω, Continuous fun t : ℝ≥0 ↦ W t ω := continuous_gluedWienerProcess
  have hW0 : ∀ ω, W 0 ω = 0 := gluedWienerProcess_zero
  have hadm : IsAdmissibleStrategy ℱ P T (ouStockPrice μ S₀ W) :=
    isAdmissibleStrategy_of_continuous P T
      (stronglyAdapted_ouStockPrice μ S₀ (Filtration.stronglyAdapted_natural hm) hWc)
      (fun ω ↦ continuous_ouStockPrice μ S₀ (hWc ω))
  obtain ⟨hfilt_ref, hbm_ref⟩ := isFilteredPreBrownianReal_ouRefBrownian hW hWc μ S₀ T
  exact ⟨Ω, inferInstance, P, inferInstance, ℱ, W, hW, inferInstance, hWc, hW0, hadm,
    isProbabilityMeasure_refMeasure hW hWc μ S₀ T,
    refMeasure_absolutelyContinuous hW μ S₀ T,
    absolutelyContinuous_refMeasure hW hWc μ S₀ T,
    hfilt_ref, hbm_ref,
    fun t ht ω ↦ ouRefBrownian_eq_ouCenteredPrice_of_zero_init μ S₀ hWc hW0 ht ω,
    (llr_refMeasure_ae_eq_ouLogDensityPathwise hW hWc μ S₀ T).2,
    (exists_integrable_exp_mul_sup_sq_ouStockPrice hW hWc μ S₀ T).2⟩

end WienerSpaceWitness

end Papers.arxiv_2509_25472

end
