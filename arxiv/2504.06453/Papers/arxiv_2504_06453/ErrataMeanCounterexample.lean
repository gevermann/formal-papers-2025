module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Nino G. Tinio, Mokhtar Z. Alaya, Salim
   Bouzebda, "Bounds in Wasserstein Distance for Locally Stationary Functional Time Series",
   arXiv:2504.06453 (v1), https://arxiv.org/abs/2504.06453. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2504_06453.ErrataCounterexamples
public import Papers.arxiv_2504_06453.ErrataVolumetricMean

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Moments.Variance

/-!
# Heavy-Tailed Conditional-Mean Convergence Rate Counterexample

This module constructs an explicit i.i.d. `L¹` additive regression model under standard Lean axioms
showing failure of the `O(1 / (√T * h_T * φ(h_T)) + h_T)` convergence rate for the Nadaraya–Watson
conditional mean estimator `nwMean` in both `L¹` expectation and probability when responses are
only `L¹`-integrable without bounded support.

## Main declarations

* `e7MeanSingleMeasure`, `e7MeanRowMeasure`, `instIsProbabilityMeasureE7MeanRowMeasure`,
  `clampUnit`, `e7RespFn`, `e7MeanCovariate`, `e7MeanResponse`, `e7MeanStar`, `e7MeanNoise`,
  `e7MeanCondKernel`, `instIsMarkovKernelE7MeanCondKernel`, `e7MeanBandwidth`,
  `isAdditiveRegression_e7Mean`, `isLocallyStationaryArray_e7Mean`, `isSmallBallProcess_e7Mean`,
  `isRegularBandwidth_e7MeanBandwidth`, `exists_isBlockingSeq_e7Mean`, `isLipschitzCondLaw_e7Mean`,
  `isArithmeticBetaMixing_e7Mean`, `isArithmeticBetaMixing_e7MeanNoise`,
  `condKernelMean_e7MeanCondKernel_zero`, `tMid`, `eventually_tMid_mem_interiorTimeInterval`,
  `e7_good_event_prob_and_lower`, `not_eventually_expected_abs_nwMean_sub_le_rate_e7Mean`,
  `not_isUniformBigOInProbability_nwMean_sub_e7Mean`.

## Source correspondence

Corresponds to statement discrepancies documented in `README.md#formalization-notes` for
`wasslsfts.tex` (`arXiv:2504.06453v1`):
* Proposition 1 (`\label{prop: |mhat-m| leq W1}`, lines 422–428) and Appendix B.4 (lines 917–933).

## Formalization notes

Demonstrates that under an i.i.d. `L¹` additive regression model `(X_a, U_a) ~ Uniform([0, 1]²)`,
`Y_a = U_a ^ (-2 / 3) * 1_{0 < U_a < X_a} + 1_{U_a ≥ X_a}` with bandwidth
`h_T = (T + 2) ^ (-1 / 6)` (satisfying Assumptions 1–7, `HasVolumetricSmallBall`, and `1`-Lipschitz
conditional CDF `IsLipschitzCondLaw` without bounded response support), `|nwMean - condKernelMean|`
decays no faster than `Ω(T ^ (-1 / 18))`, directly refuting the `O(T ^ (-1 / 6))` rate of
Proposition 1 in both expectation and probability.
-/

public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2504_06453

/-- Single-observation joint law `unitIntervalMeasure.prod unitIntervalMeasure` on `ℝ × ℝ`. -/
def e7MeanSingleMeasure : Measure (ℝ × ℝ) :=
  unitIntervalMeasure.prod unitIntervalMeasure

/-- Row probability measure consisting of `T` i.i.d. copies of `e7MeanSingleMeasure`. -/
def e7MeanRowMeasure (T : ℕ) : Measure (Fin T → ℝ × ℝ) :=
  Measure.pi fun _ : Fin T ↦ e7MeanSingleMeasure

/-- Every row measure `e7MeanRowMeasure T` is a probability measure. -/
instance instIsProbabilityMeasureE7MeanRowMeasure (T : ℕ) :
    IsProbabilityMeasure (e7MeanRowMeasure T) := by
  have : IsProbabilityMeasure e7MeanSingleMeasure := by unfold e7MeanSingleMeasure; infer_instance
  unfold e7MeanRowMeasure; infer_instance

/-- Projection `max 0 (min 1 x)` clamping real inputs into `[0, 1]`. -/
def clampUnit (x : ℝ) : ℝ := max 0 (min 1 x)

/-- Heavy-tailed `L¹` response map `u ^ (-2 / 3)` on `0 < u < clampUnit x` and `1` elsewhere. -/
def e7RespFn (x u : ℝ) : ℝ :=
  if 0 < u ∧ u < clampUnit x then u ^ (-(2 / 3 : ℝ)) else 1

/-- I.i.d. Uniform`[0, 1]` covariate array `X_{T,a}(ω) = (ω a).1`. -/
def e7MeanCovariate (T : ℕ) (a : Fin T) (ω : Fin T → ℝ × ℝ) : ℝ := (ω a).1

/-- Heavy-tailed `L¹` response array `Y_{T,a}(ω) = e7RespFn (ω a).1 (ω a).2`. -/
def e7MeanResponse (T : ℕ) (a : Fin T) (ω : Fin T → ℝ × ℝ) : ℝ :=
  e7RespFn (ω a).1 (ω a).2

/-- True conditional mean function `1 + 3 * (clampUnit x) ^ (1 / 3) - clampUnit x`. -/
def e7MeanStar (_u : ℝ) (x : ℝ) : ℝ :=
  1 + 3 * (clampUnit x) ^ (1 / 3 : ℝ) - clampUnit x

/-- Centered additive regression innovation `Y_{T,a} - m^\star((a + 1) / T, X_{T,a})`. -/
def e7MeanNoise (T : ℕ) (a : Fin T) (ω : Fin T → ℝ × ℝ) : ℝ :=
  e7MeanResponse T a ω - e7MeanStar (rescaledTime T a) (e7MeanCovariate T a ω)

private lemma continuous_clampUnit : Continuous clampUnit := by unfold clampUnit; fun_prop

private lemma clampUnit_mem_Icc (x : ℝ) : clampUnit x ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

private lemma measurable_e7RespFn_uncurry : Measurable (Function.uncurry e7RespFn) := by
  have hs : MeasurableSet {p : ℝ × ℝ | 0 < p.2 ∧ p.2 < clampUnit p.1} :=
    (measurableSet_lt measurable_const measurable_snd).inter
      (measurableSet_lt measurable_snd (continuous_clampUnit.measurable.comp measurable_fst))
  exact Measurable.ite hs (measurable_snd.pow_const _) measurable_const

private lemma measurable_e7RespFn (x : ℝ) : Measurable (e7RespFn x) :=
  measurable_e7RespFn_uncurry.comp measurable_prodMk_left

/-- Regular conditional distribution Markov kernel of `e7MeanResponse` given `e7MeanCovariate`. -/
def e7MeanCondKernel (T : ℕ) (_a : Fin T) : Kernel ℝ ℝ where
  toFun x := Measure.map (fun v : ℝ ↦ e7RespFn x v) unitIntervalMeasure
  measurable' := by
    refine Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_
    have heq : (fun x : ℝ ↦ (Measure.map (fun v : ℝ ↦ e7RespFn x v) unitIntervalMeasure) s) =
        fun x : ℝ ↦ unitIntervalMeasure (Prod.mk x ⁻¹' (Function.uncurry e7RespFn ⁻¹' s)) := by
      ext x; exact Measure.map_apply (measurable_e7RespFn x) hs
    rw [heq]; exact measurable_measure_prodMk_left (measurable_e7RespFn_uncurry hs)

/-- `e7MeanCondKernel T a` is a Markov kernel for all `T : ℕ` and `a : Fin T`. -/
instance instIsMarkovKernelE7MeanCondKernel (T : ℕ) (a : Fin T) :
    IsMarkovKernel (e7MeanCondKernel T a) :=
  ⟨fun x ↦ (Measure.isProbabilityMeasure_map_iff (μ := unitIntervalMeasure)
    (measurable_e7RespFn x).aemeasurable).mpr inferInstance⟩

/-- Polynomial bandwidth schedule `h(T) = (T + 2) ^ (-1 / 6)`. -/
def e7MeanBandwidth (T : ℕ) : ℝ := ((T : ℝ) + 2) ^ (-(1 / 6 : ℝ))

private lemma one_le_e7RespFn (x v : ℝ) : 1 ≤ e7RespFn x v := by
  dsimp [e7RespFn]; split_ifs with hv
  · exact Real.one_le_rpow_of_pos_of_le_one_of_nonpos hv.1
      (hv.2.le.trans (clampUnit_mem_Icc x).2) (by norm_num)
  · exact le_rfl

private lemma integrable_and_integral_e7RespFn (u x : ℝ) :
    Integrable (e7RespFn x) unitIntervalMeasure ∧
      ∫ v, e7RespFn x v ∂unitIntervalMeasure = e7MeanStar u x := by
  set c : ℝ := clampUnit x
  have hc0 : 0 ≤ c := (clampUnit_mem_Icc x).1; have hc1 : c ≤ 1 := (clampUnit_mem_Icc x).2
  rcases eq_or_lt_of_le hc0 with hc_eq | hc_pos
  · have hfn : e7RespFn x = fun _ ↦ (1 : ℝ) := by
      ext v; simp only [e7RespFn, show clampUnit x = 0 from hc_eq.symm]
      split_ifs with hv <;> [linarith [hv.1, hv.2]; rfl]
    refine ⟨hfn ▸ integrable_const 1, ?_⟩
    rw [hfn, integral_const, probReal_univ, smul_eq_mul, one_mul, e7MeanStar,
      show clampUnit x = 0 from hc_eq.symm, Real.zero_rpow (by norm_num)]; ring
  · have hsub : Set.Ioo (0 : ℝ) c ⊆ Set.Icc 0 1 := fun v hv ↦ ⟨hv.1.le, hv.2.le.trans hc1⟩
    have hrest : unitIntervalMeasure.restrict (Set.Ioo 0 c) = volume.restrict (Set.Ioo 0 c) := by
      rw [Measure.restrict_restrict measurableSet_Ioo, Set.inter_eq_left.mpr hsub]
    have hrpow_on : IntegrableOn (fun v : ℝ ↦ v ^ (-(2 / 3 : ℝ))) (Set.Ioo 0 c)
        unitIntervalMeasure := by
      rw [IntegrableOn, hrest, ← IntegrableOn]
      exact (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := c)
        (by norm_num : (-1 : ℝ) < -(2 / 3))).1.congr_set_ae Ioo_ae_eq_Ioc
    have h1_on : IntegrableOn (fun _ : ℝ ↦ (1 : ℝ)) (Set.Ioo 0 c) unitIntervalMeasure :=
      integrableOn_const (measure_ne_top _ _)
    have hdecomp : e7RespFn x =
        ((fun _ : ℝ ↦ (1 : ℝ)) +
          (Set.Ioo 0 c).indicator (fun z : ℝ ↦ z ^ (-(2 / 3 : ℝ)))) -
          (Set.Ioo 0 c).indicator (fun _ ↦ (1 : ℝ)) := by
      ext v; dsimp [e7RespFn, c]
      by_cases hv : v ∈ Set.Ioo 0 c
      · have hcond : 0 < v ∧ v < clampUnit x := hv
        simp [hcond]
      · have hcond : ¬ (0 < v ∧ v < clampUnit x) := hv
        simp [hcond]
    have hint : Integrable (e7RespFn x) unitIntervalMeasure := by
      rw [hdecomp]
      exact ((integrable_const 1).add (hrpow_on.integrable_indicator measurableSet_Ioo)).sub
        (h1_on.integrable_indicator measurableSet_Ioo)
    refine ⟨hint, ?_⟩
    rw [hdecomp]
    simp only [Pi.sub_apply]
    rw [integral_sub ((integrable_const 1).add
        (hrpow_on.integrable_indicator measurableSet_Ioo))
        (h1_on.integrable_indicator measurableSet_Ioo)]
    simp only [Pi.add_apply]
    rw [integral_add (integrable_const 1) (hrpow_on.integrable_indicator measurableSet_Ioo),
      integral_const, probReal_univ, smul_eq_mul, one_mul,
      integral_indicator measurableSet_Ioo, integral_indicator measurableSet_Ioo, hrest,
      ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hc_pos.le,
      integral_rpow (Or.inl (by norm_num)),
      show (-(2 / 3 : ℝ)) + 1 = 1 / 3 by norm_num, Real.zero_rpow (by norm_num), sub_zero,
      setIntegral_const, smul_eq_mul, mul_one, Measure.real, Real.volume_Ioo, sub_zero,
      ENNReal.toReal_ofReal hc_pos.le, e7MeanStar]
    change 1 + c ^ (1 / 3 : ℝ) / (1 / 3 : ℝ) - c = 1 + 3 * c ^ (1 / 3 : ℝ) - c; ring

private lemma integrable_e7RespFn_prod :
    Integrable (Function.uncurry e7RespFn) e7MeanSingleMeasure := by
  refine ⟨measurable_e7RespFn_uncurry.aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral, e7MeanSingleMeasure,
    lintegral_prod _ measurable_e7RespFn_uncurry.eNorm.aemeasurable]
  have hslice : ∀ x : ℝ, (∫⁻ v, ‖e7RespFn x v‖ₑ ∂unitIntervalMeasure) ≤ ENNReal.ofReal 4 := by
    intro x
    have hnn : ∀ v, 0 ≤ e7RespFn x v := fun v ↦ zero_le_one.trans (one_le_e7RespFn x v)
    have hl : (∫⁻ v, ‖e7RespFn x v‖ₑ ∂unitIntervalMeasure) =
        ENNReal.ofReal (∫ v, e7RespFn x v ∂unitIntervalMeasure) := by
      rw [ofReal_integral_eq_lintegral_ofReal (integrable_and_integral_e7RespFn 0 x).1
        (Eventually.of_forall hnn)]
      exact lintegral_congr fun v ↦ Real.eNorm_of_nonneg (hnn v)
    rw [hl, (integrable_and_integral_e7RespFn 0 x).2, e7MeanStar]
    have hc := clampUnit_mem_Icc x
    have hrpow : (clampUnit x) ^ (1 / 3 : ℝ) ≤ 1 :=
      Real.rpow_le_one hc.1 hc.2 (by norm_num)
    exact ENNReal.ofReal_le_ofReal (by linarith [hc.1, hc.2, hrpow])
  refine lt_of_le_of_lt (lintegral_mono hslice) ?_
  simp

private lemma map_e7MeanCovariate (T : ℕ) (a : Fin T) :
    Measure.map (e7MeanCovariate T a) (e7MeanRowMeasure T) = unitIntervalMeasure := by
  have : IsProbabilityMeasure e7MeanSingleMeasure := by unfold e7MeanSingleMeasure; infer_instance
  change Measure.map (Prod.fst ∘ Function.eval a)
    (Measure.pi fun _ : Fin T ↦ e7MeanSingleMeasure) = _
  rw [← Measure.map_map measurable_fst (measurable_pi_apply a),
    (measurePreserving_eval (fun _ : Fin T ↦ e7MeanSingleMeasure) a).map_eq]
  simp [e7MeanSingleMeasure, Measure.map_fst_prod]

/-- `(e7MeanCovariate T, e7MeanResponse T, e7MeanNoise T)` satisfies `IsAdditiveRegression` with
conditional mean `e7MeanStar`. -/
theorem isAdditiveRegression_e7Mean (T : ℕ) :
    IsAdditiveRegression (e7MeanCovariate T) (e7MeanResponse T) (e7MeanNoise T) e7MeanStar
      (e7MeanRowMeasure T) where
  measurable_X a := measurable_fst.comp (measurable_pi_apply a)
  measurable_mStar_comp _ := by
    unfold e7MeanStar
    exact (measurable_const.add ((continuous_clampUnit.measurable.pow_const _).const_mul 3)).sub
      continuous_clampUnit.measurable
  integrable_Y a := by
    have : IsProbabilityMeasure e7MeanSingleMeasure := by unfold e7MeanSingleMeasure; infer_instance
    exact ((measurePreserving_eval (fun _ : Fin T ↦ e7MeanSingleMeasure) a).integrable_comp
      measurable_e7RespFn_uncurry.aestronglyMeasurable).mpr integrable_e7RespFn_prod
  integrable_ε a := by
    have : IsProbabilityMeasure e7MeanSingleMeasure := by unfold e7MeanSingleMeasure; infer_instance
    have hY : Integrable (e7MeanResponse T a) (e7MeanRowMeasure T) :=
      ((measurePreserving_eval (fun _ : Fin T ↦ e7MeanSingleMeasure) a).integrable_comp
        measurable_e7RespFn_uncurry.aestronglyMeasurable).mpr integrable_e7RespFn_prod
    have hm : Integrable (fun ω ↦ e7MeanStar (rescaledTime T a) (e7MeanCovariate T a ω))
        (e7MeanRowMeasure T) := by
      refine (MemLp.of_bound ?_ 4 (Eventually.of_forall fun ω ↦ ?_)).integrable le_rfl
      · exact (((measurable_const.add
          ((continuous_clampUnit.measurable.pow_const _).const_mul 3)).sub
          continuous_clampUnit.measurable).comp
          (measurable_fst.comp (measurable_pi_apply a))).aestronglyMeasurable
      · have hc := clampUnit_mem_Icc (e7MeanCovariate T a ω)
        have hr := Real.rpow_le_one hc.1 hc.2 (by norm_num : (0 : ℝ) ≤ 1 / 3)
        have hnn := Real.rpow_nonneg hc.1 (1 / 3 : ℝ)
        rw [Real.norm_eq_abs, abs_le]; dsimp [e7MeanStar]
        exact ⟨by linarith [hc.1, hc.2, hr, hnn], by linarith [hc.1, hc.2, hr, hnn]⟩
    exact hY.sub hm
  eq_add _ := Eventually.of_forall fun _ ↦ by simp [e7MeanNoise]
  condExp_ε_eq_zero t := by
    have : IsProbabilityMeasure e7MeanSingleMeasure := by unfold e7MeanSingleMeasure; infer_instance
    have hmX : Measurable (e7MeanCovariate T t) := measurable_fst.comp (measurable_pi_apply t)
    have hmp := measurePreserving_eval (fun _ : Fin T ↦ e7MeanSingleMeasure) t
    have hY_int : Integrable (e7MeanResponse T t) (e7MeanRowMeasure T) :=
      (hmp.integrable_comp measurable_e7RespFn_uncurry.aestronglyMeasurable).mpr
        integrable_e7RespFn_prod
    have hm_meas : Measurable (fun x : ℝ ↦ e7MeanStar (rescaledTime T t) x) :=
      (measurable_const.add ((continuous_clampUnit.measurable.pow_const _).const_mul 3)).sub
        continuous_clampUnit.measurable
    have hm_int : Integrable (fun ω ↦ e7MeanStar (rescaledTime T t) (e7MeanCovariate T t ω))
        (e7MeanRowMeasure T) := by
      refine (MemLp.of_bound (hm_meas.comp hmX).aestronglyMeasurable 4
        (Eventually.of_forall fun ω ↦ ?_)).integrable le_rfl
      have hc := clampUnit_mem_Icc (e7MeanCovariate T t ω)
      have hr := Real.rpow_le_one hc.1 hc.2 (by norm_num : (0 : ℝ) ≤ 1 / 3)
      have hnn := Real.rpow_nonneg hc.1 (1 / 3 : ℝ)
      rw [Real.norm_eq_abs, abs_le]; dsimp [e7MeanStar]
      exact ⟨by linarith [hc.1, hc.2, hr, hnn], by linarith [hc.1, hc.2, hr, hnn]⟩
    symm
    refine ae_eq_condExp_of_forall_setIntegral_eq hmX.comap_le (hY_int.sub hm_int)
      (fun _ _ _ ↦ integrableOn_zero) (fun s hs _ ↦ ?_) stronglyMeasurable_zero.aestronglyMeasurable
    rcases hs with ⟨A, hA, rfl⟩
    simp only [Pi.zero_apply, integral_zero]
    rw [show e7MeanNoise T t = (fun ω ↦ e7MeanResponse T t ω -
        e7MeanStar (rescaledTime T t) (e7MeanCovariate T t ω)) from rfl,
      integral_sub hY_int.integrableOn hm_int.integrableOn]
    have hLHS : (∫ ω in e7MeanCovariate T t ⁻¹' A, e7MeanResponse T t ω ∂(e7MeanRowMeasure T)) =
        ∫ x, A.indicator (1 : ℝ → ℝ) x * e7MeanStar (rescaledTime T t) x ∂unitIntervalMeasure := by
      let g : ℝ × ℝ → ℝ := fun p ↦ A.indicator (1 : ℝ → ℝ) p.1 * e7RespFn p.1 p.2
      have hg_meas : Measurable g :=
        ((measurable_one.indicator hA).comp measurable_fst).mul measurable_e7RespFn_uncurry
      have hg_int : Integrable g e7MeanSingleMeasure := by
        refine integrable_e7RespFn_prod.mono' hg_meas.aestronglyMeasurable
          (Eventually.of_forall fun p ↦ ?_)
        dsimp [g, Function.uncurry]
        by_cases hp : p.1 ∈ A
        · simp [hp, abs_of_pos (zero_lt_one.trans_le (one_le_e7RespFn p.1 p.2))]
        · simp only [Set.indicator_of_notMem hp, zero_mul, abs_zero]
          exact zero_le_one.trans (one_le_e7RespFn p.1 p.2)
      have hind_eq : (e7MeanCovariate T t ⁻¹' A).indicator (e7MeanResponse T t) =
          fun ω ↦ g (ω t) := by
        ext ω
        by_cases hω : (ω t).1 ∈ A
        · have hmem : ω ∈ e7MeanCovariate T t ⁻¹' A := hω
          simp [g, e7MeanResponse, hω, hmem]
        · have hmem : ω ∉ e7MeanCovariate T t ⁻¹' A := hω
          simp [g, hω, hmem]
      rw [← integral_indicator (hmX hA), hind_eq, e7MeanRowMeasure,
        ← integral_map (measurable_pi_apply t).aemeasurable hg_meas.aestronglyMeasurable,
        hmp.map_eq, e7MeanSingleMeasure, MeasureTheory.integral_prod g hg_int]
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      dsimp [g]; rw [integral_const_mul, (integrable_and_integral_e7RespFn _ x).2]
    have hRHS : (∫ ω in e7MeanCovariate T t ⁻¹' A,
          e7MeanStar (rescaledTime T t) (e7MeanCovariate T t ω) ∂(e7MeanRowMeasure T)) =
        ∫ x, A.indicator (1 : ℝ → ℝ) x * e7MeanStar (rescaledTime T t) x ∂unitIntervalMeasure := by
      let h_fn : ℝ → ℝ := fun x ↦ A.indicator (1 : ℝ → ℝ) x * e7MeanStar (rescaledTime T t) x
      have hh_meas : Measurable h_fn := (measurable_one.indicator hA).mul hm_meas
      rw [← integral_indicator (hmX hA), show (e7MeanCovariate T t ⁻¹' A).indicator
          (fun ω ↦ e7MeanStar (rescaledTime T t) (e7MeanCovariate T t ω)) =
          (fun ω ↦ h_fn (e7MeanCovariate T t ω)) by
          ext ω; by_cases hω : e7MeanCovariate T t ω ∈ A <;> simp [h_fn, hω],
        ← integral_map hmX.aemeasurable hh_meas.aestronglyMeasurable, map_e7MeanCovariate T t]
    linarith

/-- `e7MeanCovariate` satisfies `IsLocallyStationaryArray` (`X = Xstat`, `U = 0`, `ρ = 2`,
`C_U = 1`). -/
theorem isLocallyStationaryArray_e7Mean :
    IsLocallyStationaryArray e7MeanCovariate (fun _ ↦ e7MeanCovariate) (fun _ _ _ _ ↦ 0)
      e7MeanRowMeasure 2 1 where
  ρ_pos := zero_lt_two; C_U_pos := zero_lt_one
  measurable_X _ a := measurable_fst.comp (measurable_pi_apply a)
  measurable_Xstat _ _ _ a := measurable_fst.comp (measurable_pi_apply a)
  aemeasurable_U _ _ _ _ := aemeasurable_const
  U_nonneg _ _ _ _ := Eventually.of_forall fun _ ↦ le_rfl
  dist_le _ _ _ _ := Eventually.of_forall fun _ ↦ by simp
  integrable_rpow_U _ _ _ _ := integrable_const _
  integral_rpow_U_lt _ _ _ _ := by simp [Real.zero_rpow (by norm_num : (2 : ℝ) ≠ 0)]
  identDistrib_Xstat _ _ T t s := by rw [map_e7MeanCovariate T t, map_e7MeanCovariate T s]

/-- `e7MeanCovariate` satisfies `IsSmallBallProcess` around `{0}` with linear small-ball function
`id` and `h₀ = 1`. -/
theorem isSmallBallProcess_e7Mean :
    IsSmallBallProcess (fun _ ↦ e7MeanCovariate) e7MeanRowMeasure {0} id (fun _ ↦ 1) 1 1 1 1 1 where
  S_nonempty := Set.singleton_nonempty 0; h₀_pos := zero_lt_one
  C_low_pos := zero_lt_one; C_low_le_C_high := le_rfl
  ψ_min_pos := zero_lt_one; ψ_min_le_ψ_max := le_rfl; ψ_bounds _ _ := ⟨le_rfl, le_rfl⟩
  φ_pos _ hh := hh.1; tendsto_φ_zero := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  smallBall_lower _ _ x hx h hh T t := by
    rw [Set.mem_singleton_iff.mp hx]
    have hmX : Measurable (e7MeanCovariate T t) := measurable_fst.comp (measurable_pi_apply t)
    have hpre : {ω | dist (0 : ℝ) (e7MeanCovariate T t ω) ≤ h} =
        e7MeanCovariate T t ⁻¹' Set.Icc (-h) h := by ext ω; simp [Real.dist_eq, abs_le]
    have hint : Set.Icc (-h) h ∩ Set.Icc 0 1 = Set.Icc 0 h := by
      ext z; simp only [Set.mem_inter_iff, Set.mem_Icc]
      exact ⟨fun ⟨⟨_, h2⟩, ⟨h0, _⟩⟩ ↦ ⟨h0, h2⟩,
        fun ⟨h0, h2⟩ ↦ ⟨⟨by linarith [hh.1], h2⟩, ⟨h0, h2.trans hh.2⟩⟩⟩
    rw [hpre, Measure.real, ← Measure.map_apply hmX measurableSet_Icc, map_e7MeanCovariate T t,
      Measure.restrict_apply measurableSet_Icc, hint, Real.volume_Icc, sub_zero,
      ENNReal.toReal_ofReal hh.1.le]; simp
  smallBall_upper _ _ x hx h hh T t := by
    rw [Set.mem_singleton_iff.mp hx]
    have hmX : Measurable (e7MeanCovariate T t) := measurable_fst.comp (measurable_pi_apply t)
    have hpre : {ω | dist (0 : ℝ) (e7MeanCovariate T t ω) ≤ h} =
        e7MeanCovariate T t ⁻¹' Set.Icc (-h) h := by ext ω; simp [Real.dist_eq, abs_le]
    have hint : Set.Icc (-h) h ∩ Set.Icc 0 1 = Set.Icc 0 h := by
      ext z; simp only [Set.mem_inter_iff, Set.mem_Icc]
      exact ⟨fun ⟨⟨_, h2⟩, ⟨h0, _⟩⟩ ↦ ⟨h0, h2⟩,
        fun ⟨h0, h2⟩ ↦ ⟨⟨by linarith [hh.1], h2⟩, ⟨h0, h2.trans hh.2⟩⟩⟩
    rw [hpre, Measure.real, ← Measure.map_apply hmX measurableSet_Icc, map_e7MeanCovariate T t,
      Measure.restrict_apply measurableSet_Icc, hint, Real.volume_Icc, sub_zero,
      ENNReal.toReal_ofReal hh.1.le]; simp

/-- `e7MeanBandwidth` satisfies `IsRegularBandwidth` for `φ = id`. -/
theorem isRegularBandwidth_e7MeanBandwidth : IsRegularBandwidth e7MeanBandwidth id := by
  have heq : e7MeanBandwidth = e4Bandwidth := funext fun T ↦ (e4Bandwidth_def T).symm
  exact heq ▸ isRegularBandwidth_e4Bandwidth

/-- Existence of a valid Bernstein blocking sequence for `e7MeanBandwidth` and `id`. -/
theorem exists_isBlockingSeq_e7Mean : ∃ q : ℕ → ℕ, IsBlockingSeq e7MeanBandwidth id q :=
  exists_isBlockingSeq_of_isRegularBandwidth isRegularBandwidth_e7MeanBandwidth

private lemma cdf_e7MeanCondKernel (T : ℕ) (a : Fin T) (x y : ℝ) :
    cdf (e7MeanCondKernel T a x) y =
      if y < 1 then 0 else 1 - min (clampUnit x) (y ^ (-(3 / 2 : ℝ))) := by
  have : IsProbabilityMeasure (e7MeanCondKernel T a x) :=
    @IsMarkovKernel.isProbabilityMeasure _ _ _ _ _ inferInstance x
  have hm : Measurable (e7RespFn x) := measurable_e7RespFn x
  by_cases hy : y < 1
  · simp only [hy, ↓reduceIte]
    have hemp : e7RespFn x ⁻¹' Set.Iic y = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun v hv ↦ not_lt_of_ge (one_le_e7RespFn x v)
        (lt_of_le_of_lt hv hy)
    rw [cdf_eq_real, Measure.real]
    change ((Measure.map (e7RespFn x) unitIntervalMeasure) (Set.Iic y)).toReal = 0
    rw [Measure.map_apply hm measurableSet_Iic, hemp, measure_empty, ENNReal.toReal_zero]
  · simp only [hy, ↓reduceIte]; push Not at hy
    have hy_pos : 0 < y := zero_lt_one.trans_le hy
    set q : ℝ := min (clampUnit x) (y ^ (-(3 / 2 : ℝ)))
    have hq0 : 0 ≤ q := le_min (clampUnit_mem_Icc x).1 (Real.rpow_nonneg hy_pos.le _)
    have hq1 : q ≤ 1 := (min_le_left _ _).trans (clampUnit_mem_Icc x).2
    have hcompl : (e7RespFn x ⁻¹' Set.Iic y)ᶜ = Set.Ioo 0 q := by
      ext v; simp only [Set.mem_compl_iff, Set.mem_preimage, Set.mem_Iic, not_le, Set.mem_Ioo, q,
        lt_min_iff]
      constructor
      · intro hv
        dsimp [e7RespFn] at hv
        split_ifs at hv with hc
        · refine ⟨hc.1, hc.2, ?_⟩
          have hr := Real.rpow_lt_rpow_of_neg hy_pos hv (by norm_num : (-(3 / 2 : ℝ)) < 0)
          rwa [← Real.rpow_mul hc.1.le, show (-(2 / 3 : ℝ)) * (-(3 / 2 : ℝ)) = 1 by norm_num,
            Real.rpow_one] at hr
        · linarith
      · rintro ⟨hv0, hvc, hvq⟩
        have hc : 0 < v ∧ v < clampUnit x := ⟨hv0, hvc⟩
        rw [e7RespFn, ite_eq_left_iff.mpr fun h ↦ (h hc).elim]
        have hr := Real.rpow_lt_rpow_of_neg hv0 hvq (by norm_num : (-(2 / 3 : ℝ)) < 0)
        rwa [← Real.rpow_mul hy_pos.le, show (-(3 / 2 : ℝ)) * (-(2 / 3 : ℝ)) = 1 by norm_num,
          Real.rpow_one] at hr
    have hm_le : MeasurableSet (e7RespFn x ⁻¹' Set.Iic y) := hm measurableSet_Iic
    have hcompl_prob := probReal_compl_eq_one_sub (μ := unitIntervalMeasure) hm_le
    have hsub_q : Set.Ioo (0 : ℝ) q ⊆ Set.Icc 0 1 := fun z hz ↦ ⟨hz.1.le, hz.2.le.trans hq1⟩
    have hmeas_compl : unitIntervalMeasure.real (e7RespFn x ⁻¹' Set.Iic y)ᶜ = q := by
      rw [hcompl, Measure.real, Measure.restrict_apply measurableSet_Ioo,
        Set.inter_eq_left.mpr hsub_q, Real.volume_Ioo, sub_zero, ENNReal.toReal_ofReal hq0]
    rw [cdf_eq_real]
    change (Measure.map (e7RespFn x) unitIntervalMeasure).real (Set.Iic y) = 1 - q
    rw [Measure.real, Measure.map_apply hm measurableSet_Iic, ← Measure.real]
    linarith

/-- `(e7MeanCovariate, e7MeanResponse, e7MeanCondKernel)` satisfies `IsLipschitzCondLaw` with
Lipschitz constant `L_F = 1`. -/
theorem isLipschitzCondLaw_e7Mean :
    IsLipschitzCondLaw e7MeanCovariate e7MeanResponse e7MeanRowMeasure e7MeanCondKernel 1 where
  measurable_X _ a := measurable_fst.comp (measurable_pi_apply a)
  measurable_Y _ a := measurable_e7RespFn_uncurry.comp (measurable_pi_apply a)
  isMarkov := instIsMarkovKernelE7MeanCondKernel
  cond_law T a {A B} hA hB := by
    have : IsProbabilityMeasure e7MeanSingleMeasure := by unfold e7MeanSingleMeasure; infer_instance
    have hmp := measurePreserving_eval (fun _ : Fin T ↦ e7MeanSingleMeasure) a
    have hmX : Measurable (e7MeanCovariate T a) := measurable_fst.comp (measurable_pi_apply a)
    let E : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.1 ∈ A ∧ e7RespFn p.1 p.2 ∈ B}
    have hE : MeasurableSet E := (measurable_fst hA).inter (measurable_e7RespFn_uncurry hB)
    have hpre : e7MeanCovariate T a ⁻¹' A ∩ e7MeanResponse T a ⁻¹' B = Function.eval a ⁻¹' E := rfl
    nth_rw 1 [e7MeanRowMeasure]
    rw [hpre, hmp.measure_preimage hE.nullMeasurableSet, e7MeanSingleMeasure,
      Measure.prod_apply hE]
    have hκ_meas : Measurable (fun x : ℝ ↦ e7MeanCondKernel T a x B) :=
      Kernel.measurable_coe (e7MeanCondKernel T a) hB
    rw [← lintegral_indicator (hmX hA), show (e7MeanCovariate T a ⁻¹' A).indicator
        (fun ω ↦ e7MeanCondKernel T a (e7MeanCovariate T a ω) B) =
        (fun ω ↦ (A.indicator fun x ↦ e7MeanCondKernel T a x B) (e7MeanCovariate T a ω)) by
        ext ω; by_cases hω : e7MeanCovariate T a ω ∈ A <;> simp [hω],
      ← lintegral_map (hκ_meas.indicator hA) hmX, map_e7MeanCovariate T a]
    refine lintegral_congr fun x ↦ ?_
    by_cases hx : x ∈ A
    · rw [Set.indicator_of_mem hx]
      change unitIntervalMeasure {v : ℝ | x ∈ A ∧ e7RespFn x v ∈ B} =
        (Measure.map (e7RespFn x) unitIntervalMeasure) B
      rw [Measure.map_apply (measurable_e7RespFn x) hB]
      congr 1; ext v; simp [hx]
    · rw [Set.indicator_of_notMem hx]
      have hemp : Prod.mk x ⁻¹' E = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun v hv ↦ hx hv.1
      rw [hemp, measure_empty]
  L_F_nonneg := zero_le_one
  cdf_lipschitz T a t x x' y := by
    rw [cdf_e7MeanCondKernel, cdf_e7MeanCondKernel, one_mul]
    split_ifs with hy
    · rw [sub_self, abs_zero]; positivity
    · have hmin_lip : ∀ c u v : ℝ, |min u c - min v c| ≤ |u - v| := fun c u v ↦ by
        rcases le_total u c with hu | hu <;> rcases le_total v c with hv | hv
        · simp [min_eq_left hu, min_eq_left hv]
        · rw [min_eq_left hu, min_eq_right hv, abs_of_nonpos (by linarith),
            abs_of_nonpos (by linarith)]; linarith
        · rw [min_eq_right hu, min_eq_left hv, abs_of_nonneg (by linarith),
            abs_of_nonneg (by linarith)]; linarith
        · simp [min_eq_right hu, min_eq_right hv]
      have hmax_lip : ∀ c u v : ℝ, |max c u - max c v| ≤ |u - v| := fun c u v ↦ by
        rcases le_total c u with hu | hu <;> rcases le_total c v with hv | hv
        · simp [max_eq_right hu, max_eq_right hv]
        · rw [max_eq_right hu, max_eq_left hv, abs_of_nonneg (by linarith),
            abs_of_nonneg (by linarith)]; linarith
        · rw [max_eq_left hu, max_eq_right hv, abs_of_nonpos (by linarith),
            abs_of_nonpos (by linarith)]; linarith
        · simp [max_eq_left hu, max_eq_left hv]
      have hclamp : |clampUnit x - clampUnit x'| ≤ |x - x'| := by
        dsimp [clampUnit]
        exact (hmax_lip 0 (min 1 x) (min 1 x')).trans
          (by rw [min_comm 1 x, min_comm 1 x']; exact hmin_lip 1 x x')
      rw [show (1 - min (clampUnit x) (y ^ (-(3 / 2 : ℝ)))) -
            (1 - min (clampUnit x') (y ^ (-(3 / 2 : ℝ)))) =
          -(min (clampUnit x) (y ^ (-(3 / 2 : ℝ))) -
            min (clampUnit x') (y ^ (-(3 / 2 : ℝ)))) by ring, abs_neg]
      exact (hmin_lip _ _ _).trans (hclamp.trans (by
        rw [Real.dist_eq]; linarith [abs_nonneg (rescaledTime T a - rescaledTime T t)]))

/-- The i.i.d. pair array `(e7MeanCovariate, e7MeanResponse)` satisfies `IsArithmeticBetaMixing`. -/
theorem isArithmeticBetaMixing_e7Mean :
    IsArithmeticBetaMixing (fun T a ω ↦ (e7MeanCovariate T a ω, e7MeanResponse T a ω))
      e7MeanRowMeasure 1 3 4 1 := by
  have : IsProbabilityMeasure e7MeanSingleMeasure := by unfold e7MeanSingleMeasure; infer_instance
  let Φ : ℝ × ℝ → ℝ × ℝ := fun p ↦ (p.1, e7RespFn p.1 p.2)
  have hΦ : Measurable Φ := measurable_fst.prodMk measurable_e7RespFn_uncurry
  refine IsArithmeticBetaMixing.of_iIndepFun (fun T a ↦ hΦ.comp (measurable_pi_apply a)) fun T ↦ ?_
  exact iIndepFun_pi (μ := fun _ : Fin T ↦ e7MeanSingleMeasure) (X := fun _ ↦ Φ)
    (fun _ ↦ hΦ.aemeasurable)

/-- The i.i.d. covariate-innovation pair array `(e7MeanCovariate, e7MeanNoise)` satisfies
`IsArithmeticBetaMixing`. -/
theorem isArithmeticBetaMixing_e7MeanNoise :
    IsArithmeticBetaMixing (fun T a ω ↦ (e7MeanCovariate T a ω, e7MeanNoise T a ω))
      e7MeanRowMeasure 1 3 4 1 := by
  let mNeg : ℝ → ℝ → ℝ := fun u x ↦ -e7MeanStar u x
  have hm : ∀ (T : ℕ) (a : Fin T), Measurable fun x : ℝ ↦ mNeg (rescaledTime T a) x :=
    fun T a ↦ ((isAdditiveRegression_e7Mean T).measurable_mStar_comp a).neg
  convert isArithmeticBetaMixing_e7Mean.pair_add_of_pair (mStar := mNeg) hm using 4 with T a ω
  simp [mNeg, e7MeanNoise, sub_eq_add_neg, add_comm]

/-- At `x = 0`, `condKernelMean e7MeanCondKernel T t 0` equals `1`. -/
theorem condKernelMean_e7MeanCondKernel_zero (T : ℕ) (t : Fin T) :
    condKernelMean e7MeanCondKernel T t 0 = 1 := by
  rw [condKernelMean_def]
  change ∫ y, id y ∂(Measure.map (e7RespFn 0) unitIntervalMeasure) = 1
  rw [integral_map (measurable_e7RespFn 0).aemeasurable aestronglyMeasurable_id]
  change ∫ v, e7RespFn 0 v ∂unitIntervalMeasure = 1
  rw [(integrable_and_integral_e7RespFn 0 0).2, e7MeanStar, clampUnit, min_eq_right zero_le_one,
    max_self, Real.zero_rpow (by norm_num)]
  ring

/-- Canonical midpoint time index `⌊(T + 2) / 2⌋ : Fin (T + 2)`. -/
def tMid (T : ℕ) : Fin (T + 2) :=
  ⟨(T + 2) / 2, Nat.div_lt_self (by omega) one_lt_two⟩

/-- Eventually `tMid T` belongs to `interiorTimeInterval 1 (e7MeanBandwidth T)`. -/
theorem eventually_tMid_mem_interiorTimeInterval :
    ∀ᶠ T in atTop,
      rescaledTime (T + 2) (tMid T) ∈ interiorTimeInterval 1 (e7MeanBandwidth (T + 2)) := by
  have hh_zero : Tendsto (fun T : ℕ ↦ e7MeanBandwidth (T + 2)) atTop (𝓝 0) :=
    isRegularBandwidth_e7MeanBandwidth.tendsto_zero.comp (tendsto_add_atTop_nat 2)
  filter_upwards [eventually_ge_atTop 16,
    hh_zero.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))] with T hT16 hh_lt
  rw [mem_interiorTimeInterval_iff, one_mul]
  set N : ℝ := ((T + 2 : ℕ) : ℝ)
  have hN_ge : 18 ≤ N := by dsimp [N]; exact_mod_cast (by omega : 18 ≤ T + 2)
  have hres_lo : 1 / 2 ≤ rescaledTime (T + 2) (tMid T) := by
    rw [rescaledTime_apply, tMid]
    have hnum : T + 2 ≤ 2 * ((T + 2) / 2 + 1) := by omega
    have hnum_r : N ≤ 2 * ((((T + 2) / 2 : ℕ) : ℝ) + 1) := by dsimp [N]; exact_mod_cast hnum
    exact (le_div_iff₀ (by linarith)).mpr (by linarith)
  have hres_hi : rescaledTime (T + 2) (tMid T) ≤ 1 / 2 + 1 / N := by
    rw [rescaledTime_apply, tMid]
    have hdiv : 2 * ((T + 2) / 2) ≤ T + 2 := Nat.mul_div_le _ _
    have hdiv_r : 2 * (((T + 2) / 2 : ℕ) : ℝ) ≤ N := by dsimp [N]; exact_mod_cast hdiv
    have hdiv_le : (((T + 2) / 2 : ℕ) : ℝ) + 1 ≤ N / 2 + 1 := by linarith
    exact (div_le_iff₀ (by linarith)).mpr (by
      have hmul : (1 / 2 + 1 / N) * N = N / 2 + 1 := by
        field_simp [(by linarith : (0 : ℝ) < N).ne']
      linarith)
  have h1N : 1 / N ≤ 1 / 18 := div_le_div_of_nonneg_left zero_le_one (by norm_num) hN_ge
  exact ⟨by linarith [hh_lt], by linarith [hh_lt]⟩

private lemma e7_expected_nwJ_le {T : ℕ} (t : Fin T) (hT1 : 1 ≤ T)
    (hTh : 1 ≤ (T : ℝ) * e7MeanBandwidth T) :
    ∫ ω, nwJ tentTimeKernel linearTypeIIKernel (e7MeanBandwidth T) (e7MeanBandwidth T)
        (fun a ↦ e7MeanCovariate T a ω) (rescaledTime T t) 0 ∂(e7MeanRowMeasure T) ≤ 8 := by
  set h : ℝ := e7MeanBandwidth T
  have hh_pos : 0 < h := Real.rpow_pos_of_pos (by positivity) _
  have hX_meas : ∀ a : Fin T, Measurable (e7MeanCovariate T a) :=
    fun a ↦ measurable_fst.comp (measurable_pi_apply a)
  have hint_term : ∀ a : Fin T, Integrable (fun ω ↦
      scaledKernel tentTimeKernel h (rescaledTime T t - rescaledTime T a) *
        scaledKernel linearTypeIIKernel h (dist 0 (e7MeanCovariate T a ω)))
      (e7MeanRowMeasure T) := fun a ↦
    ((memLp_scaledKernel_typeII isTypeIISpaceKernel_linearTypeIIKernel (hX_meas a) h 0 1).integrable
      le_rfl).const_mul _
  simp_rw [nwJ_def, nwDenomSum_def]
  rw [integral_const_mul, MeasureTheory.integral_finsetSum Finset.univ fun a _ ↦ hint_term a]
  have hker2 : ∀ a : Fin T,
      ∫ ω, scaledKernel linearTypeIIKernel h (dist 0 (e7MeanCovariate T a ω))
        ∂(e7MeanRowMeasure T) ≤ 2 * h := fun a ↦ by
    have hball_m : MeasurableSet {ω : Fin T → ℝ × ℝ | dist (0 : ℝ) (e7MeanCovariate T a ω) ≤ h} :=
      measurableSet_le ((continuous_const.dist continuous_id).measurable.comp (hX_meas a))
        measurable_const
    have hint_lhs : Integrable (fun ω ↦
        scaledKernel linearTypeIIKernel h (dist (0 : ℝ) (e7MeanCovariate T a ω)))
        (e7MeanRowMeasure T) :=
      (memLp_scaledKernel_typeII isTypeIISpaceKernel_linearTypeIIKernel (hX_meas a) h 0
        1).integrable le_rfl
    have hmono : ∫ ω, scaledKernel linearTypeIIKernel h (dist (0 : ℝ) (e7MeanCovariate T a ω))
          ∂(e7MeanRowMeasure T) ≤
        ∫ ω, {ω | dist (0 : ℝ) (e7MeanCovariate T a ω) ≤ h}.indicator (fun _ ↦ (2 : ℝ)) ω
          ∂(e7MeanRowMeasure T) := by
      refine integral_mono hint_lhs ((integrable_const 2).indicator hball_m) fun ω ↦ ?_
      by_cases hω : dist (0 : ℝ) (e7MeanCovariate T a ω) ≤ h
      · rw [Set.indicator_of_mem hω, scaledKernel_apply]
        have hle := isTypeIISpaceKernel_linearTypeIIKernel.le_at_zero
          (dist (0 : ℝ) (e7MeanCovariate T a ω) / h)
        have h0 : linearTypeIIKernel 0 = 2 := by rw [linearTypeIIKernel_apply]; simp
        exact hle.trans_eq h0
      · push Not at hω
        rw [Set.indicator_of_notMem (not_le_of_gt hω), scaledKernel_apply, linearTypeIIKernel_apply,
          ite_eq_right_iff.mpr fun hmem ↦ (not_le_of_gt ((one_lt_div hh_pos).mpr hω) hmem.2).elim]
    have hprob_le :
        (e7MeanRowMeasure T).real {ω | dist (0 : ℝ) (e7MeanCovariate T a ω) ≤ h} ≤ h := by
      have hpre : {ω : Fin T → ℝ × ℝ | dist (0 : ℝ) (e7MeanCovariate T a ω) ≤ h} =
          e7MeanCovariate T a ⁻¹' Set.Icc (-h) h := by ext ω; simp [Real.dist_eq, abs_le]
      rw [hpre, Measure.real, ← Measure.map_apply (hX_meas a) measurableSet_Icc,
        map_e7MeanCovariate T a, Measure.restrict_apply measurableSet_Icc]
      calc (volume (Set.Icc (-h) h ∩ Set.Icc (0 : ℝ) 1)).toReal
          ≤ (volume (Set.Icc (0 : ℝ) h)).toReal :=
            ENNReal.toReal_mono measure_Icc_lt_top.ne (measure_mono fun z hz ↦ ⟨hz.2.1, hz.1.2⟩)
        _ = h := by rw [Real.volume_Icc, sub_zero, ENNReal.toReal_ofReal hh_pos.le]
    calc ∫ ω, scaledKernel linearTypeIIKernel h (dist 0 (e7MeanCovariate T a ω))
          ∂(e7MeanRowMeasure T)
        ≤ _ := hmono
      _ = 2 * (e7MeanRowMeasure T).real {ω | dist (0 : ℝ) (e7MeanCovariate T a ω) ≤ h} := by
          rw [integral_indicator_const _ hball_m, smul_eq_mul, mul_comm]
      _ ≤ 2 * h := by linarith
  have hsum_le : (∑ a : Fin T,
        ∫ ω, scaledKernel tentTimeKernel h (rescaledTime T t - rescaledTime T a) *
          scaledKernel linearTypeIIKernel h (dist 0 (e7MeanCovariate T a ω))
          ∂(e7MeanRowMeasure T)) ≤
      (∑ a : Fin T,
        scaledKernel tentTimeKernel h (rescaledTime T t - rescaledTime T a)) * (2 * h) := by
    rw [Finset.sum_mul]; refine Finset.sum_le_sum fun a _ ↦ ?_; rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (hker2 a) (isSymmetricTimeKernel_tentTimeKernel.nonneg _)
  have hriem : (1 / ((T : ℝ) * h)) *
      ∑ a : Fin T, scaledKernel tentTimeKernel h (rescaledTime T t - rescaledTime T a) ≤ 4 := by
    have hr := timeKernel_riemann_sum_le_const isSymmetricTimeKernel_tentTimeKernel hT1 hh_pos
      (rescaledTime T t)
    linarith [div_le_self zero_le_two hTh]
  calc (1 / ((T : ℝ) * h * h)) *
          ∑ a : Fin T, ∫ ω, scaledKernel tentTimeKernel h (rescaledTime T t - rescaledTime T a) *
            scaledKernel linearTypeIIKernel h (dist 0 (e7MeanCovariate T a ω)) ∂(e7MeanRowMeasure T)
      ≤ (1 / ((T : ℝ) * h * h)) *
          ((∑ a : Fin T, scaledKernel tentTimeKernel h (rescaledTime T t - rescaledTime T a)) *
            (2 * h)) := mul_le_mul_of_nonneg_left hsum_le (by positivity)
    _ = ((1 / ((T : ℝ) * h)) * ∑ a : Fin T,
          scaledKernel tentTimeKernel h (rescaledTime T t - rescaledTime T a)) * 2 := by
        field_simp [hh_pos.ne']
    _ ≤ 4 * 2 := mul_le_mul_of_nonneg_right hriem (by norm_num)
    _ = 8 := by norm_num

/-- With probability at least `1 / 2`, the absolute conditional-mean error at `(t, 0)` exceeds
`(1 / 8192) * h(T + 2) ^ (1 / 3)` whenever `t` is interior, `h ≤ 1 / 4`, and `1024 ≤ (T + 2) h³`. -/
theorem e7_good_event_prob_and_lower {T : ℕ} (t : Fin (T + 2))
    (ht_int : rescaledTime (T + 2) t ∈ interiorTimeInterval 1 (e7MeanBandwidth (T + 2)))
    (hh_le : e7MeanBandwidth (T + 2) ≤ 1 / 4)
    (hNh : 1024 ≤ ((T + 2 : ℕ) : ℝ) * (e7MeanBandwidth (T + 2)) ^ 3) :
    (1 / 2 : ℝ) ≤ (e7MeanRowMeasure (T + 2)).real
      {ω | (1 / 8192 : ℝ) * (e7MeanBandwidth (T + 2)) ^ (1 / 3 : ℝ) ≤
        |nwMean tentTimeKernel linearTypeIIKernel (e7MeanBandwidth (T + 2))
            (fun a ↦ e7MeanCovariate (T + 2) a ω)
            (fun a ↦ e7MeanResponse (T + 2) a ω) (rescaledTime (T + 2) t) 0 -
          condKernelMean e7MeanCondKernel (T + 2) t 0|} := by
  set h : ℝ := e7MeanBandwidth (T + 2)
  have hh_pos : 0 < h := Real.rpow_pos_of_pos (by positivity) _
  have hN_pos : (0 : ℝ) < ((T + 2 : ℕ) : ℝ) := by positivity
  have hTh_ge : 8 ≤ ((T + 2 : ℕ) : ℝ) * h := by
    have hh3 : h ^ 3 ≤ h := by
      calc h ^ 3 = h * h ^ 2 := by ring
        _ ≤ h * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ hh_pos.le (by linarith)) hh_pos.le
        _ = h := mul_one _
    nlinarith
  have hTh1 : 1 ≤ ((T + 2 : ℕ) : ℝ) * h := by linarith
  have hJ_int : Integrable (fun ω ↦ nwJ tentTimeKernel linearTypeIIKernel h h
      (fun a ↦ e7MeanCovariate (T + 2) a ω) (rescaledTime (T + 2) t) 0)
      (e7MeanRowMeasure (T + 2)) :=
    (memLp_nwJ tentTimeKernel isTypeIISpaceKernel_linearTypeIIKernel
      (fun a ↦ measurable_fst.comp (measurable_pi_apply a)) h h (rescaledTime (T + 2) t) 0
      1).integrable le_rfl
  have hJ_nn : ∀ ω, 0 ≤ nwJ tentTimeKernel linearTypeIIKernel h h
      (fun a ↦ e7MeanCovariate (T + 2) a ω) (rescaledTime (T + 2) t) 0 := fun ω ↦ by
    rw [nwJ_def]
    exact mul_nonneg (by positivity) (nwDenomSum_nonneg isSymmetricTimeKernel_tentTimeKernel.nonneg
      isTypeIISpaceKernel_linearTypeIIKernel.nonneg _ _ _ _)
  have hmarkov : (e7MeanRowMeasure (T + 2)).real
      {ω | 64 ≤ nwJ tentTimeKernel linearTypeIIKernel h h
        (fun a ↦ e7MeanCovariate (T + 2) a ω) (rescaledTime (T + 2) t) 0} ≤ 1 / 8 := by
    have hm := mul_meas_ge_le_integral_of_nonneg (Eventually.of_forall hJ_nn) hJ_int 64
    have he := e7_expected_nwJ_le t (by omega) hTh1
    linarith
  let A_T : Finset (Fin (T + 2)) :=
    Finset.univ.filter fun a : Fin (T + 2) ↦
      |rescaledTime (T + 2) t - rescaledTime (T + 2) a| ≤ h / 2
  have hcard : ((T + 2 : ℕ) : ℝ) * h / 2 ≤ (A_T.card : ℝ) :=
    card_active_half_ge hh_pos ht_int hTh_ge
  let G0 : Set (ℝ × ℝ) := Set.Icc (h / 4) (h / 2) ×ˢ Set.Ioc 0 (h / 8)
  have hG0_meas : MeasurableSet G0 := measurableSet_Icc.prod measurableSet_Ioc
  have hG0_prob : e7MeanSingleMeasure.real G0 = h ^ 2 / 32 := by
    have hsub1 : Set.Icc (h / 4) (h / 2) ⊆ Set.Icc 0 1 :=
      fun z hz ↦ ⟨by linarith [hz.1], by linarith [hz.2]⟩
    have hsub2 : Set.Ioc 0 (h / 8) ⊆ Set.Icc 0 1 := fun z hz ↦ ⟨hz.1.le, by linarith [hz.2]⟩
    rw [Measure.real, e7MeanSingleMeasure, Measure.prod_prod, ENNReal.toReal_mul,
      Measure.restrict_apply measurableSet_Icc, Set.inter_eq_left.mpr hsub1, Real.volume_Icc,
      Measure.restrict_apply measurableSet_Ioc, Set.inter_eq_left.mpr hsub2, Real.volume_Ioc,
      ENNReal.toReal_ofReal (by linarith), ENNReal.toReal_ofReal (by linarith)]
    ring
  have : IsProbabilityMeasure e7MeanSingleMeasure := by unfold e7MeanSingleMeasure; infer_instance
  let ind0 : (ℝ × ℝ) → ℝ := G0.indicator (fun _ ↦ 1)
  have hind0_meas : Measurable ind0 := measurable_one.indicator hG0_meas
  have hind0_L2 : MemLp ind0 2 e7MeanSingleMeasure :=
    (MemLp.of_bound hind0_meas.aestronglyMeasurable 1 (Eventually.of_forall fun p ↦ by
      rw [Real.norm_eq_abs]; dsimp [ind0]
      by_cases hp : p ∈ G0 <;> simp [hp])).mono_exponent (le_top : (2 : ℝ≥0∞) ≤ ⊤)
  let S_ind : (Fin (T + 2) → ℝ × ℝ) → ℝ := fun ω ↦ ∑ a ∈ A_T, ind0 (ω a)
  have hind_comp_L2 : ∀ a : Fin (T + 2), MemLp (fun ω : Fin (T + 2) → ℝ × ℝ ↦ ind0 (ω a)) 2
      (e7MeanRowMeasure (T + 2)) := fun a ↦
    hind0_L2.comp_measurePreserving (measurePreserving_eval (fun _ ↦ e7MeanSingleMeasure) a)
  have hmean_ind0 : e7MeanSingleMeasure[ind0] = h ^ 2 / 32 := by
    change ∫ x, G0.indicator (fun _ ↦ (1 : ℝ)) x ∂e7MeanSingleMeasure = h ^ 2 / 32
    rw [integral_indicator_const _ hG0_meas, smul_eq_mul, mul_one]; exact hG0_prob
  have hmean_S : (e7MeanRowMeasure (T + 2))[S_ind] = (A_T.card : ℝ) * (h ^ 2 / 32) := by
    dsimp [S_ind]
    rw [MeasureTheory.integral_finsetSum _ fun a _ ↦ (hind_comp_L2 a).integrable one_le_two]
    calc (∑ a ∈ A_T, (e7MeanRowMeasure (T + 2))[fun ω ↦ ind0 (ω a)])
        = ∑ _a ∈ A_T, e7MeanSingleMeasure[ind0] := Finset.sum_congr rfl fun a _ ↦ by
            have hmp :=
              (measurePreserving_eval (fun _ : Fin (T + 2) ↦ e7MeanSingleMeasure) a).map_eq
            have himg := integral_map (μ := Measure.pi fun _ : Fin (T + 2) ↦ e7MeanSingleMeasure)
              (measurable_pi_apply a).aemeasurable
              (by rw [hmp]; exact hind0_meas.aestronglyMeasurable)
            rw [hmp] at himg
            exact himg.symm
      _ = (A_T.card : ℝ) * (h ^ 2 / 32) := by rw [Finset.sum_const, nsmul_eq_mul, hmean_ind0]
  have hvar_ind0 : Var[ind0; e7MeanSingleMeasure] ≤ h ^ 2 / 32 := by
    have hle := variance_le_sub_mul_sub (μ := e7MeanSingleMeasure) (a := 0) (b := 1)
      (Eventually.of_forall fun p ↦ by dsimp [ind0]; by_cases hp : p ∈ G0 <;> simp [hp])
      hind0_meas.aemeasurable
    have hp_le1 : h ^ 2 / 32 ≤ 1 := by nlinarith
    rw [hmean_ind0] at hle; nlinarith [sq_nonneg h]
  have hvar_S : Var[S_ind; e7MeanRowMeasure (T + 2)] ≤ (A_T.card : ℝ) * (h ^ 2 / 32) := by
    have hpw : Set.Pairwise (A_T : Set (Fin (T + 2))) fun i j ↦
        (fun ω : Fin (T + 2) → ℝ × ℝ ↦ ind0 (ω i)) ⟂ᵢ[e7MeanRowMeasure (T + 2)]
          (fun ω : Fin (T + 2) → ℝ × ℝ ↦ ind0 (ω j)) :=
      fun i _ j _ hij ↦ (iIndepFun_pi (μ := fun _ : Fin (T + 2) ↦ e7MeanSingleMeasure)
        (X := fun _ ↦ ind0) (fun _ ↦ hind0_meas.aemeasurable)).indepFun hij
    have hsum_eq : Var[S_ind; e7MeanRowMeasure (T + 2)] =
        ∑ a ∈ A_T, Var[fun ω : Fin (T + 2) → ℝ × ℝ ↦ ind0 (ω a); e7MeanRowMeasure (T + 2)] := by
      simpa only [Finset.sum_fn] using
        IndepFun.variance_sum (μ := e7MeanRowMeasure (T + 2)) (fun a _ ↦ hind_comp_L2 a) hpw
    rw [hsum_eq]
    calc ∑ a ∈ A_T, Var[fun ω ↦ ind0 (ω a); e7MeanRowMeasure (T + 2)]
        = ∑ _a ∈ A_T, Var[ind0; e7MeanSingleMeasure] := Finset.sum_congr rfl fun a _ ↦
          (measurePreserving_eval (fun _ ↦ e7MeanSingleMeasure) a).variance_fun_comp
            hind0_meas.aemeasurable
      _ ≤ ∑ _a ∈ A_T, (h ^ 2 / 32) := Finset.sum_le_sum fun _ _ ↦ hvar_ind0
      _ = (A_T.card : ℝ) * (h ^ 2 / 32) := by rw [Finset.sum_const, nsmul_eq_mul]
  have hmu_ge : 16 ≤ (A_T.card : ℝ) * (h ^ 2 / 32) := by
    have hNh3 : ((T + 2 : ℕ) : ℝ) * h ^ 3 / 64 ≤ (A_T.card : ℝ) * (h ^ 2 / 32) := by nlinarith
    linarith
  have hcheb_S : (e7MeanRowMeasure (T + 2)).real
      {ω | S_ind ω < (A_T.card : ℝ) * (h ^ 2 / 64)} ≤ 1 / 4 := by
    have hS_L2 : MemLp S_ind 2 (e7MeanRowMeasure (T + 2)) := by
      simpa only [Finset.sum_fn] using memLp_finsetSum' _ fun a _ ↦ hind_comp_L2 a
    have hc_pos : 0 < (A_T.card : ℝ) * (h ^ 2 / 64) := by linarith
    have hsub : {ω | S_ind ω < (A_T.card : ℝ) * (h ^ 2 / 64)} ⊆
        {ω | (A_T.card : ℝ) * (h ^ 2 / 64) ≤ |S_ind ω - (e7MeanRowMeasure (T + 2))[S_ind]|} :=
      fun ω hω ↦ by
        have hdiff : (A_T.card : ℝ) * (h ^ 2 / 64) ≤
            (e7MeanRowMeasure (T + 2))[S_ind] - S_ind ω := by
          change S_ind ω < (A_T.card : ℝ) * (h ^ 2 / 64) at hω
          rw [hmean_S]; linarith
        exact hdiff.trans
          (by simpa only [neg_sub] using neg_le_abs (S_ind ω - (e7MeanRowMeasure (T + 2))[S_ind]))
    have hcheb := ProbabilityTheory.meas_ge_le_variance_div_sq hS_L2 hc_pos
    have hcheb_real : (e7MeanRowMeasure (T + 2)).real
        {ω | (A_T.card : ℝ) * (h ^ 2 / 64) ≤ |S_ind ω - (e7MeanRowMeasure (T + 2))[S_ind]|} ≤
        Var[S_ind; e7MeanRowMeasure (T + 2)] / ((A_T.card : ℝ) * (h ^ 2 / 64)) ^ 2 := by
      have hto := ENNReal.toReal_mono ENNReal.ofReal_ne_top hcheb
      rwa [ENNReal.toReal_ofReal (div_nonneg (variance_nonneg S_ind _) (sq_nonneg _))] at hto
    have hden_pos : 0 < ((A_T.card : ℝ) * (h ^ 2 / 64)) ^ 2 := by positivity
    calc (e7MeanRowMeasure (T + 2)).real {ω | S_ind ω < (A_T.card : ℝ) * (h ^ 2 / 64)}
        ≤ _ := measureReal_mono hsub
      _ ≤ Var[S_ind; e7MeanRowMeasure (T + 2)] / ((A_T.card : ℝ) * (h ^ 2 / 64)) ^ 2 := hcheb_real
      _ ≤ ((A_T.card : ℝ) * (h ^ 2 / 32)) / ((A_T.card : ℝ) * (h ^ 2 / 64)) ^ 2 :=
          div_le_div_of_nonneg_right hvar_S hden_pos.le
      _ = 4 / ((A_T.card : ℝ) * (h ^ 2 / 32)) := by field_simp; ring
      _ ≤ 4 / 16 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hmu_ge
      _ = 1 / 4 := by norm_num
  let E_good : Set (Fin (T + 2) → ℝ × ℝ) :=
    {ω | (A_T.card : ℝ) * (h ^ 2 / 64) ≤ S_ind ω ∧
      nwJ tentTimeKernel linearTypeIIKernel h h
        (fun a ↦ e7MeanCovariate (T + 2) a ω) (rescaledTime (T + 2) t) 0 < 64}
  have hE_good_prob : (1 / 2 : ℝ) ≤ (e7MeanRowMeasure (T + 2)).real E_good := by
    have hunion : (E_good)ᶜ ⊆
        {ω | S_ind ω < (A_T.card : ℝ) * (h ^ 2 / 64)} ∪
          {ω | 64 ≤ nwJ tentTimeKernel linearTypeIIKernel h h
            (fun a ↦ e7MeanCovariate (T + 2) a ω) (rescaledTime (T + 2) t) 0} := by
      intro ω hω; by_cases h1 : S_ind ω < (A_T.card : ℝ) * (h ^ 2 / 64)
      · exact Or.inl h1
      · exact Or.inr (not_lt.mp fun hlt ↦ hω ⟨not_lt.mp h1, hlt⟩)
    have hm1 : Measurable (fun ω ↦ nwJ tentTimeKernel linearTypeIIKernel h h
        (fun a ↦ e7MeanCovariate (T + 2) a ω) (rescaledTime (T + 2) t) 0) := by
      rw [show (fun ω ↦ nwJ tentTimeKernel linearTypeIIKernel h h
          (fun a ↦ e7MeanCovariate (T + 2) a ω) (rescaledTime (T + 2) t) 0) =
          fun ω ↦ (1 / (((T + 2 : ℕ) : ℝ) * h * h)) * ∑ a : Fin (T + 2),
            scaledKernel tentTimeKernel h (rescaledTime (T + 2) t - rescaledTime (T + 2) a) *
              scaledKernel linearTypeIIKernel h (dist 0 (e7MeanCovariate (T + 2) a ω)) from
          funext fun ω ↦ by simp [nwJ_def, nwDenomSum_def]]
      exact measurable_const.mul (Finset.measurable_sum _ fun a _ ↦
        measurable_const.mul (isTypeIISpaceKernel_linearTypeIIKernel.measurable.comp
          (((continuous_const.dist continuous_id).measurable.comp
            (measurable_fst.comp (measurable_pi_apply a))).div_const h)))
    have hm_good : MeasurableSet E_good :=
      (measurableSet_le measurable_const
        (Finset.measurable_sum _ fun a _ ↦ hind0_meas.comp (measurable_pi_apply a))).inter
        (measurableSet_lt hm1 measurable_const)
    have hcomp : (e7MeanRowMeasure (T + 2)).real E_goodᶜ ≤
        (e7MeanRowMeasure (T + 2)).real {ω | S_ind ω < (A_T.card : ℝ) * (h ^ 2 / 64)} +
          (e7MeanRowMeasure (T + 2)).real {ω | 64 ≤ nwJ tentTimeKernel linearTypeIIKernel h h
            (fun a ↦ e7MeanCovariate (T + 2) a ω) (rescaledTime (T + 2) t) 0} :=
      (measureReal_mono hunion).trans (measureReal_union_le _ _)
    rw [probReal_compl_eq_one_sub hm_good] at hcomp; linarith
  have hsub_target : E_good ⊆ {ω | (1 / 8192 : ℝ) * h ^ (1 / 3 : ℝ) ≤
      |nwMean tentTimeKernel linearTypeIIKernel h (fun a ↦ e7MeanCovariate (T + 2) a ω)
          (fun a ↦ e7MeanResponse (T + 2) a ω) (rescaledTime (T + 2) t) 0 -
        condKernelMean e7MeanCondKernel (T + 2) t 0|} := by
    intro ω ⟨hS_ge, hJ_lt⟩
    simp only [Set.mem_ofPred_eq]
    rw [nwMean_eq_nwMeanSum isSymmetricTimeKernel_tentTimeKernel.nonneg
      isTypeIISpaceKernel_linearTypeIIKernel.nonneg, condKernelMean_e7MeanCondKernel_zero]
    have hK_term_nn : ∀ a : Fin (T + 2), 0 ≤
        scaledKernel tentTimeKernel h (rescaledTime (T + 2) t - rescaledTime (T + 2) a) *
          scaledKernel linearTypeIIKernel h (dist 0 (e7MeanCovariate (T + 2) a ω)) := fun a ↦
      mul_nonneg (isSymmetricTimeKernel_tentTimeKernel.nonneg _)
        (isTypeIISpaceKernel_linearTypeIIKernel.nonneg _)
    have hterm_lb : ∀ a ∈ A_T,
        h ^ (-(2 / 3 : ℝ)) * ind0 (ω a) ≤
          scaledKernel tentTimeKernel h (rescaledTime (T + 2) t - rescaledTime (T + 2) a) *
            scaledKernel linearTypeIIKernel h (dist 0 (e7MeanCovariate (T + 2) a ω)) *
              (e7MeanResponse (T + 2) a ω - 1) := by
      intro a ha; by_cases hmem : ω a ∈ G0
      · dsimp only [ind0]; rw [Set.indicator_of_mem hmem, mul_one]
        rcases hmem with ⟨⟨hx_lo, hx_hi⟩, ⟨hu_lo, hu_hi⟩⟩
        have ha_time : |rescaledTime (T + 2) t - rescaledTime (T + 2) a| ≤ h / 2 :=
          (Finset.mem_filter.mp ha).2
        have hK1_ge : 1 / 2 ≤
            scaledKernel tentTimeKernel h (rescaledTime (T + 2) t - rescaledTime (T + 2) a) := by
          rw [scaledKernel_apply, tentTimeKernel_apply, abs_div, abs_of_pos hh_pos]
          exact le_max_of_le_right (by linarith [(div_le_iff₀ hh_pos).mpr (by linarith :
            |rescaledTime (T + 2) t - rescaledTime (T + 2) a| ≤ (1 / 2) * h)])
        have hdist_eq : dist (0 : ℝ) (e7MeanCovariate (T + 2) a ω) = (ω a).1 := by
          rw [Real.dist_eq, zero_sub, abs_neg, e7MeanCovariate, abs_of_nonneg (by linarith)]
        have hK2_ge :
            1 ≤ scaledKernel linearTypeIIKernel h (dist 0 (e7MeanCovariate (T + 2) a ω)) := by
          rw [scaledKernel_apply, linearTypeIIKernel_apply, hdist_eq]
          have hmem_Icc : (ω a).1 / h ∈ Set.Icc (0 : ℝ) 1 :=
            ⟨div_nonneg (by linarith) hh_pos.le, (div_le_iff₀ hh_pos).mpr (by linarith)⟩
          have hdiv_le : (ω a).1 / h ≤ 1 / 2 := (div_le_iff₀ hh_pos).mpr (by linarith)
          simp only [hmem_Icc, ↓reduceIte]; linarith
        have hY_ge : 4 * h ^ (-(2 / 3 : ℝ)) ≤ e7MeanResponse (T + 2) a ω := by
          have hcond : 0 < (ω a).2 ∧ (ω a).2 < clampUnit (ω a).1 := by
            have hclamp : clampUnit (ω a).1 = (ω a).1 := by
              rw [clampUnit, min_eq_right (by linarith), max_eq_right (by linarith)]
            rw [hclamp]; exact ⟨hu_lo, by linarith⟩
          rw [e7MeanResponse, e7RespFn, ite_eq_left_iff.mpr fun h ↦ (h hcond).elim]
          have hle_inv : (h / 8) ^ (-(2 / 3 : ℝ)) ≤ (ω a).2 ^ (-(2 / 3 : ℝ)) :=
            Real.rpow_le_rpow_of_nonpos hu_lo hu_hi (by norm_num)
          have h8_eq : (h / 8) ^ (-(2 / 3 : ℝ)) = 4 * h ^ (-(2 / 3 : ℝ)) := by
            rw [div_eq_mul_inv, Real.mul_rpow hh_pos.le (by positivity),
              show ((8 : ℝ)⁻¹) ^ (-(2 / 3 : ℝ)) = (8 : ℝ) ^ (2 / 3 : ℝ) by
                rw [Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num)]; norm_num,
              show (8 : ℝ) ^ (2 / 3 : ℝ) = 4 by
                rw [show (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) by norm_num, ← Real.rpow_natCast,
                  ← Real.rpow_mul zero_le_two]; norm_num]
            ring
          linarith
        have hpow_ge1 : (1 : ℝ) ≤ h ^ (-(2 / 3 : ℝ)) :=
          Real.one_le_rpow_of_pos_of_le_one_of_nonpos hh_pos (by linarith) (by norm_num)
        have hprod1 : 1 / 2 ≤
            scaledKernel tentTimeKernel h (rescaledTime (T + 2) t - rescaledTime (T + 2) a) *
              scaledKernel linearTypeIIKernel h (dist 0 (e7MeanCovariate (T + 2) a ω)) := by
          nlinarith
        have hprod2 := mul_le_mul hprod1
          (by linarith : 2 * h ^ (-(2 / 3 : ℝ)) ≤ e7MeanResponse (T + 2) a ω - 1)
          (by positivity) (by positivity)
        linarith
      · dsimp only [ind0]; rw [Set.indicator_of_notMem hmem, mul_zero]
        exact mul_nonneg (hK_term_nn a) (sub_nonneg.mpr (one_le_e7RespFn _ _))
    have hnum_ge : ((T + 2 : ℕ) : ℝ) * h ^ (7 / 3 : ℝ) / 128 ≤
        ∑ a : Fin (T + 2),
          scaledKernel tentTimeKernel h (rescaledTime (T + 2) t - rescaledTime (T + 2) a) *
            scaledKernel linearTypeIIKernel h (dist 0 (e7MeanCovariate (T + 2) a ω)) *
              (e7MeanResponse (T + 2) a ω - 1) := by
      have hsub_sum : ∑ a ∈ A_T, (h ^ (-(2 / 3 : ℝ)) * ind0 (ω a)) ≤ ∑ a ∈ A_T,
          scaledKernel tentTimeKernel h (rescaledTime (T + 2) t - rescaledTime (T + 2) a) *
            scaledKernel linearTypeIIKernel h (dist 0 (e7MeanCovariate (T + 2) a ω)) *
              (e7MeanResponse (T + 2) a ω - 1) := Finset.sum_le_sum hterm_lb
      have hsub_full : ∑ a ∈ A_T,
            scaledKernel tentTimeKernel h (rescaledTime (T + 2) t - rescaledTime (T + 2) a) *
              scaledKernel linearTypeIIKernel h (dist 0 (e7MeanCovariate (T + 2) a ω)) *
                (e7MeanResponse (T + 2) a ω - 1) ≤
          ∑ a : Fin (T + 2),
            scaledKernel tentTimeKernel h (rescaledTime (T + 2) t - rescaledTime (T + 2) a) *
              scaledKernel linearTypeIIKernel h (dist 0 (e7MeanCovariate (T + 2) a ω)) *
                (e7MeanResponse (T + 2) a ω - 1) :=
        Finset.sum_le_univ_sum_of_nonneg fun a ↦
          mul_nonneg (hK_term_nn a) (sub_nonneg.mpr (one_le_e7RespFn _ _))
      have hpow_alg : h ^ (-(2 / 3 : ℝ)) * (h ^ 3 / 128) = h ^ (7 / 3 : ℝ) / 128 := by
        rw [show h ^ 3 = h ^ (3 : ℝ) from (Real.rpow_natCast h 3).symm,
          mul_div_assoc', ← Real.rpow_add hh_pos]; norm_num
      calc ((T + 2 : ℕ) : ℝ) * h ^ (7 / 3 : ℝ) / 128
          = ((T + 2 : ℕ) : ℝ) * (h ^ (-(2 / 3 : ℝ)) * (h ^ 3 / 128)) := by rw [hpow_alg]; ring
        _ = h ^ (-(2 / 3 : ℝ)) * (((T + 2 : ℕ) : ℝ) * h / 2 * (h ^ 2 / 64)) := by ring
        _ ≤ h ^ (-(2 / 3 : ℝ)) * ((A_T.card : ℝ) * (h ^ 2 / 64)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcard (by positivity))
              (by positivity)
        _ ≤ h ^ (-(2 / 3 : ℝ)) * S_ind ω := mul_le_mul_of_nonneg_left hS_ge (by positivity)
        _ = ∑ a ∈ A_T, (h ^ (-(2 / 3 : ℝ)) * ind0 (ω a)) := by dsimp [S_ind]; rw [Finset.mul_sum]
        _ ≤ _ := hsub_sum.trans hsub_full
    have hden_pos : 0 < nwDenomSum tentTimeKernel linearTypeIIKernel h
        (fun a ↦ e7MeanCovariate (T + 2) a ω) (rescaledTime (T + 2) t) 0 := by
      by_contra hnp; push Not at hnp
      have h0 : nwDenomSum tentTimeKernel linearTypeIIKernel h (fun a ↦ e7MeanCovariate (T + 2) a ω)
          (rescaledTime (T + 2) t) 0 = 0 :=
        le_antisymm hnp (nwDenomSum_nonneg isSymmetricTimeKernel_tentTimeKernel.nonneg
          isTypeIISpaceKernel_linearTypeIIKernel.nonneg _ _ _ _)
      have hsum0 : ∑ a : Fin (T + 2),
          scaledKernel tentTimeKernel h (rescaledTime (T + 2) t - rescaledTime (T + 2) a) *
            scaledKernel linearTypeIIKernel h (dist 0 (e7MeanCovariate (T + 2) a ω)) = 0 := by
        simpa [nwDenomSum_def] using h0
      have hzero : ∀ a : Fin (T + 2),
          scaledKernel tentTimeKernel h (rescaledTime (T + 2) t - rescaledTime (T + 2) a) *
            scaledKernel linearTypeIIKernel h (dist 0 (e7MeanCovariate (T + 2) a ω)) = 0 :=
        fun a ↦ (Finset.sum_eq_zero_iff_of_nonneg (fun b _ ↦ hK_term_nn b)).mp hsum0 a
          (Finset.mem_univ a)
      have hnum0 : ∑ a : Fin (T + 2),
          scaledKernel tentTimeKernel h (rescaledTime (T + 2) t - rescaledTime (T + 2) a) *
            scaledKernel linearTypeIIKernel h (dist 0 (e7MeanCovariate (T + 2) a ω)) *
              (e7MeanResponse (T + 2) a ω - 1) = 0 :=
        Finset.sum_eq_zero fun a _ ↦ by rw [hzero a, zero_mul]
      have hnum_pos : 0 < ((T + 2 : ℕ) : ℝ) * h ^ (7 / 3 : ℝ) / 128 := by positivity
      linarith
    have hden_le : nwDenomSum tentTimeKernel linearTypeIIKernel h
        (fun a ↦ e7MeanCovariate (T + 2) a ω) (rescaledTime (T + 2) t) 0 ≤
        64 * ((T + 2 : ℕ) : ℝ) * h ^ 2 := by
      have hj : nwDenomSum tentTimeKernel linearTypeIIKernel h
          (fun a ↦ e7MeanCovariate (T + 2) a ω) (rescaledTime (T + 2) t) 0 =
          (((T + 2 : ℕ) : ℝ) * h * h) * nwJ tentTimeKernel linearTypeIIKernel h h
            (fun a ↦ e7MeanCovariate (T + 2) a ω) (rescaledTime (T + 2) t) 0 := by
        rw [nwJ_def]; field_simp [hN_pos.ne', hh_pos.ne']
      rw [hj]; nlinarith
    have hsub_eq : nwMeanSum tentTimeKernel linearTypeIIKernel h
          (fun a ↦ e7MeanCovariate (T + 2) a ω) (fun a ↦ e7MeanResponse (T + 2) a ω)
          (rescaledTime (T + 2) t) 0 - 1 =
        (∑ a : Fin (T + 2),
          scaledKernel tentTimeKernel h (rescaledTime (T + 2) t - rescaledTime (T + 2) a) *
            scaledKernel linearTypeIIKernel h (dist 0 (e7MeanCovariate (T + 2) a ω)) *
              (e7MeanResponse (T + 2) a ω - 1)) /
        nwDenomSum tentTimeKernel linearTypeIIKernel h (fun a ↦ e7MeanCovariate (T + 2) a ω)
          (rescaledTime (T + 2) t) 0 := by
      have h1 : (1 : ℝ) = ∑ a : Fin (T + 2), nwWeight tentTimeKernel linearTypeIIKernel h
          (fun a ↦ e7MeanCovariate (T + 2) a ω) (rescaledTime (T + 2) t) 0 a :=
        (sum_nwWeight_eq_one hden_pos.ne').symm
      conv_lhs => rw [nwMeanSum_def, h1, ← Finset.sum_sub_distrib]
      simp_rw [← mul_sub_one, nwWeight_def, div_mul_eq_mul_div, ← Finset.sum_div]
    have hdiv_ge : (1 / 8192 : ℝ) * h ^ (1 / 3 : ℝ) ≤ nwMeanSum tentTimeKernel linearTypeIIKernel h
        (fun a ↦ e7MeanCovariate (T + 2) a ω) (fun a ↦ e7MeanResponse (T + 2) a ω)
        (rescaledTime (T + 2) t) 0 - 1 := by
      rw [hsub_eq, le_div_iff₀ hden_pos]
      have hfac : (1 / 8192 : ℝ) * h ^ (1 / 3 : ℝ) * (64 * ((T + 2 : ℕ) : ℝ) * h ^ 2) =
          ((T + 2 : ℕ) : ℝ) * h ^ (7 / 3 : ℝ) / 128 := by
        have hp : h ^ (1 / 3 : ℝ) * h ^ 2 = h ^ (7 / 3 : ℝ) := by
          rw [show h ^ 2 = h ^ (2 : ℝ) from (Real.rpow_natCast h 2).symm, ← Real.rpow_add hh_pos]
          norm_num
        calc (1 / 8192 : ℝ) * h ^ (1 / 3 : ℝ) * (64 * ((T + 2 : ℕ) : ℝ) * h ^ 2)
            = ((64 / 8192 : ℝ) * ((T + 2 : ℕ) : ℝ)) * (h ^ (1 / 3 : ℝ) * h ^ 2) := by ring
          _ = ((T + 2 : ℕ) : ℝ) * h ^ (7 / 3 : ℝ) / 128 := by rw [hp]; ring
      calc (1 / 8192 : ℝ) * h ^ (1 / 3 : ℝ) * nwDenomSum tentTimeKernel linearTypeIIKernel h
            (fun a ↦ e7MeanCovariate (T + 2) a ω) (rescaledTime (T + 2) t) 0
          ≤ (1 / 8192 : ℝ) * h ^ (1 / 3 : ℝ) * (64 * ((T + 2 : ℕ) : ℝ) * h ^ 2) :=
            mul_le_mul_of_nonneg_left hden_le (by positivity)
        _ = ((T + 2 : ℕ) : ℝ) * h ^ (7 / 3 : ℝ) / 128 := hfac
        _ ≤ _ := hnum_ge
    exact hdiv_ge.trans (le_abs_self _)
  exact hE_good_prob.trans (measureReal_mono hsub_target)

private lemma e7_nh3_atTop :
    Tendsto (fun T : ℕ ↦ ((T + 2 : ℕ) : ℝ) * (e7MeanBandwidth (T + 2)) ^ 3) atTop atTop := by
  have hbase : Tendsto (fun T : ℕ ↦
      (2 : ℝ) ^ (-(1 / 2 : ℝ)) * ((T + 2 : ℕ) : ℝ) ^ (1 / 2 : ℝ)) atTop atTop :=
    Tendsto.const_mul_atTop (Real.rpow_pos_of_pos zero_lt_two _)
      ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp
        (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 2)))
  refine tendsto_atTop_mono' atTop (Eventually.of_forall fun T ↦ ?_) hbase
  have hN_pos : (0 : ℝ) < ((T + 2 : ℕ) : ℝ) := by positivity
  have hM_pos : (0 : ℝ) < ((T + 4 : ℕ) : ℝ) := by positivity
  have hMN : ((T + 4 : ℕ) : ℝ) ≤ 2 * ((T + 2 : ℕ) : ℝ) := by
    exact_mod_cast (by omega : T + 4 ≤ 2 * (T + 2))
  have hbw : e7MeanBandwidth (T + 2) = ((T + 4 : ℕ) : ℝ) ^ (-(1 / 6 : ℝ)) := by
    dsimp only [e7MeanBandwidth]; congr 1; push_cast; ring
  have hrpow : (2 : ℝ) ^ (-(1 / 2 : ℝ)) * ((T + 2 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) ≤
      ((T + 4 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) := by
    rw [← Real.mul_rpow zero_le_two hN_pos.le]
    exact Real.rpow_le_rpow_of_nonpos hM_pos hMN (by norm_num)
  dsimp only; rw [hbw, ← Real.rpow_natCast, ← Real.rpow_mul hM_pos.le]
  rw [show (-(1 / 6 : ℝ)) * (3 : ℕ) = -(1 / 2 : ℝ) by norm_num]
  calc (2 : ℝ) ^ (-(1 / 2 : ℝ)) * ((T + 2 : ℕ) : ℝ) ^ (1 / 2 : ℝ)
      = ((T + 2 : ℕ) : ℝ) * ((2 : ℝ) ^ (-(1 / 2 : ℝ)) * ((T + 2 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ))) := by
          rw [mul_left_comm]
          nth_rw 2 [← Real.rpow_one ((T + 2 : ℕ) : ℝ)]
          rw [← Real.rpow_add hN_pos]; norm_num
    _ ≤ ((T + 2 : ℕ) : ℝ) * ((T + 4 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) :=
          mul_le_mul_of_nonneg_left hrpow hN_pos.le

private lemma e7_ratio_tendsto_zero (C : ℝ) :
    Tendsto (fun T : ℕ ↦ C * ((e7MeanBandwidth (T + 2)) ^ (2 / 3 : ℝ) +
      1 / (√((T + 2 : ℕ) : ℝ) * (e7MeanBandwidth (T + 2)) ^ (7 / 3 : ℝ)))) atTop (𝓝 0) := by
  have hh_zero : Tendsto (fun T : ℕ ↦ e7MeanBandwidth (T + 2)) atTop (𝓝 0) :=
    isRegularBandwidth_e7MeanBandwidth.tendsto_zero.comp (tendsto_add_atTop_nat 2)
  have h1 : Tendsto (fun T : ℕ ↦ (e7MeanBandwidth (T + 2)) ^ (2 / 3 : ℝ)) atTop (𝓝 0) := by
    have hc := (Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 2 / 3)).tendsto 0
    rw [Real.zero_rpow (by norm_num)] at hc
    exact hc.comp hh_zero
  have h2 : Tendsto (fun T : ℕ ↦
      1 / (√((T + 2 : ℕ) : ℝ) * (e7MeanBandwidth (T + 2)) ^ (7 / 3 : ℝ))) atTop (𝓝 0) := by
    have hden : Tendsto (fun T : ℕ ↦
        √((T + 2 : ℕ) : ℝ) * (e7MeanBandwidth (T + 2)) ^ (7 / 3 : ℝ)) atTop atTop := by
      have hbase : Tendsto (fun T : ℕ ↦
          (2 : ℝ) ^ (-(7 / 18 : ℝ)) * ((T + 2 : ℕ) : ℝ) ^ (1 / 9 : ℝ)) atTop atTop :=
        Tendsto.const_mul_atTop (Real.rpow_pos_of_pos zero_lt_two _)
          ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 9)).comp
            (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 2)))
      refine tendsto_atTop_mono' atTop (Eventually.of_forall fun T ↦ ?_) hbase
      have hN_pos : (0 : ℝ) < ((T + 2 : ℕ) : ℝ) := by positivity
      have hM_pos : (0 : ℝ) < ((T + 4 : ℕ) : ℝ) := by positivity
      have hMN : ((T + 4 : ℕ) : ℝ) ≤ 2 * ((T + 2 : ℕ) : ℝ) := by
        exact_mod_cast (by omega : T + 4 ≤ 2 * (T + 2))
      have hbw : e7MeanBandwidth (T + 2) = ((T + 4 : ℕ) : ℝ) ^ (-(1 / 6 : ℝ)) := by
        dsimp only [e7MeanBandwidth]; congr 1; push_cast; ring
      have hrpow : (2 : ℝ) ^ (-(7 / 18 : ℝ)) * ((T + 2 : ℕ) : ℝ) ^ (-(7 / 18 : ℝ)) ≤
          ((T + 4 : ℕ) : ℝ) ^ (-(7 / 18 : ℝ)) := by
        rw [← Real.mul_rpow zero_le_two hN_pos.le]
        exact Real.rpow_le_rpow_of_nonpos hM_pos hMN (by norm_num)
      dsimp only
      rw [Real.sqrt_eq_rpow, hbw, ← Real.rpow_mul hM_pos.le]
      rw [show (-(1 / 6 : ℝ)) * (7 / 3 : ℝ) = -(7 / 18 : ℝ) by norm_num]
      calc (2 : ℝ) ^ (-(7 / 18 : ℝ)) * ((T + 2 : ℕ) : ℝ) ^ (1 / 9 : ℝ)
          = ((T + 2 : ℕ) : ℝ) ^ (1 / 2 : ℝ) *
              ((2 : ℝ) ^ (-(7 / 18 : ℝ)) * ((T + 2 : ℕ) : ℝ) ^ (-(7 / 18 : ℝ))) := by
              rw [mul_left_comm, ← Real.rpow_add hN_pos]; norm_num
        _ ≤ ((T + 2 : ℕ) : ℝ) ^ (1 / 2 : ℝ) * ((T + 4 : ℕ) : ℝ) ^ (-(7 / 18 : ℝ)) :=
              mul_le_mul_of_nonneg_left hrpow (Real.rpow_nonneg hN_pos.le _)
    exact tendsto_const_nhds.div_atTop hden
  simpa using (h1.add h2).const_mul C

private lemma e7_rate_mul_rpow {N : ℕ} {h C : ℝ} (hh_pos : 0 < h) (_hN_pos : 0 < (N : ℝ)) :
    h ^ (-(1 / 3 : ℝ)) * (C * (1 / (√(N : ℝ) * h * h) + h)) =
      C * (h ^ (2 / 3 : ℝ) + 1 / (√(N : ℝ) * h ^ (7 / 3 : ℝ))) := by
  have ha : h ^ (-(1 / 3 : ℝ)) * h = h ^ (2 / 3 : ℝ) := by
    nth_rw 2 [← Real.rpow_one h]; rw [← Real.rpow_add hh_pos]; norm_num
  have hb : h ^ (-(1 / 3 : ℝ)) * (1 / (√(N : ℝ) * h * h)) =
      1 / (√(N : ℝ) * h ^ (7 / 3 : ℝ)) := by
    rw [show h ^ (-(1 / 3 : ℝ)) = (h ^ (1 / 3 : ℝ))⁻¹ from Real.rpow_neg hh_pos.le _,
      inv_mul_eq_div, div_div]
    have hd : h * h * h ^ (1 / 3 : ℝ) = h ^ (7 / 3 : ℝ) := by
      rw [← sq, show h ^ (2 : ℕ) = h ^ (2 : ℝ) from (Real.rpow_natCast h 2).symm,
        ← Real.rpow_add hh_pos]
      norm_num
    have hc : √(N : ℝ) * h * h * h ^ (1 / 3 : ℝ) = √(N : ℝ) * h ^ (7 / 3 : ℝ) := by
      calc √(N : ℝ) * h * h * h ^ (1 / 3 : ℝ)
          = √(N : ℝ) * (h * h * h ^ (1 / 3 : ℝ)) := by ring
        _ = √(N : ℝ) * h ^ (7 / 3 : ℝ) := by rw [hd]
    rw [hc]
  calc h ^ (-(1 / 3 : ℝ)) * (C * (1 / (√(N : ℝ) * h * h) + h))
      = C * (h ^ (-(1 / 3 : ℝ)) * (1 / (√(N : ℝ) * h * h)) + h ^ (-(1 / 3 : ℝ)) * h) := by ring
    _ = C * (h ^ (2 / 3 : ℝ) + 1 / (√(N : ℝ) * h ^ (7 / 3 : ℝ))) := by rw [ha, hb, add_comm]

/-- Under the heavy-tailed `L¹` regression model `e7MeanCovariate` / `e7MeanResponse` with
`φ = id` and `h(T) = (T + 2) ^ (-1 / 6)`, the expected conditional-mean error at `(tMid T, 0)` is
eventually bounded below by `(1 / 16384) * (T + 2) ^ (-1 / 18)`, strictly exceeding any constant
multiple of `1 / (√T * h(T) * φ(h(T))) + h(T) ~ T ^ (-1 / 6)`. -/
theorem not_eventually_expected_abs_nwMean_sub_le_rate_e7Mean :
    (∀ᶠ T in atTop, (1 / 16384 : ℝ) * (e7MeanBandwidth (T + 2)) ^ (1 / 3 : ℝ) ≤
      ∫ ω, |nwMean tentTimeKernel linearTypeIIKernel (e7MeanBandwidth (T + 2))
          (fun a ↦ e7MeanCovariate (T + 2) a ω) (fun a ↦ e7MeanResponse (T + 2) a ω)
          (rescaledTime (T + 2) (tMid T)) 0 -
        condKernelMean e7MeanCondKernel (T + 2) (tMid T) 0| ∂(e7MeanRowMeasure (T + 2))) ∧
    ¬ ∃ C : ℝ, ∀ᶠ T in atTop, ∀ t : Fin (T + 2),
      rescaledTime (T + 2) t ∈ interiorTimeInterval 1 (e7MeanBandwidth (T + 2)) →
      ∫ ω, |nwMean tentTimeKernel linearTypeIIKernel (e7MeanBandwidth (T + 2))
          (fun a ↦ e7MeanCovariate (T + 2) a ω) (fun a ↦ e7MeanResponse (T + 2) a ω)
          (rescaledTime (T + 2) t) 0 -
        condKernelMean e7MeanCondKernel (T + 2) t 0| ∂(e7MeanRowMeasure (T + 2)) ≤
      C * (1 / (√((T + 2 : ℕ) : ℝ) * e7MeanBandwidth (T + 2) * e7MeanBandwidth (T + 2)) +
        e7MeanBandwidth (T + 2)) := by
  have hh_zero : Tendsto (fun T : ℕ ↦ e7MeanBandwidth (T + 2)) atTop (𝓝 0) :=
    isRegularBandwidth_e7MeanBandwidth.tendsto_zero.comp (tendsto_add_atTop_nat 2)
  have hlb : ∀ᶠ T in atTop, (1 / 16384 : ℝ) * (e7MeanBandwidth (T + 2)) ^ (1 / 3 : ℝ) ≤
      ∫ ω, |nwMean tentTimeKernel linearTypeIIKernel (e7MeanBandwidth (T + 2))
          (fun a ↦ e7MeanCovariate (T + 2) a ω) (fun a ↦ e7MeanResponse (T + 2) a ω)
          (rescaledTime (T + 2) (tMid T)) 0 -
        condKernelMean e7MeanCondKernel (T + 2) (tMid T) 0| ∂(e7MeanRowMeasure (T + 2)) := by
    filter_upwards [eventually_tMid_mem_interiorTimeInterval,
      hh_zero.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4)),
      e7_nh3_atTop.eventually_ge_atTop 1024] with T ht_int hh_le hNh3
    set err : (Fin (T + 2) → ℝ × ℝ) → ℝ := fun ω ↦
      |nwMean tentTimeKernel linearTypeIIKernel (e7MeanBandwidth (T + 2))
          (fun a ↦ e7MeanCovariate (T + 2) a ω) (fun a ↦ e7MeanResponse (T + 2) a ω)
          (rescaledTime (T + 2) (tMid T)) 0 -
        condKernelMean e7MeanCondKernel (T + 2) (tMid T) 0|
    have herr_meas : Measurable err := by
      refine continuous_abs.measurable.comp (Measurable.sub ?_ measurable_const)
      have hnw_eq : (fun ω : Fin (T + 2) → ℝ × ℝ ↦ nwMean tentTimeKernel linearTypeIIKernel
          (e7MeanBandwidth (T + 2)) (fun a ↦ e7MeanCovariate (T + 2) a ω)
          (fun a ↦ e7MeanResponse (T + 2) a ω) (rescaledTime (T + 2) (tMid T)) 0) =
          fun ω ↦ ∑ a : Fin (T + 2), nwWeight tentTimeKernel linearTypeIIKernel
            (e7MeanBandwidth (T + 2)) (fun b ↦ e7MeanCovariate (T + 2) b ω)
            (rescaledTime (T + 2) (tMid T)) 0 a * e7MeanResponse (T + 2) a ω := funext fun ω ↦
        (nwMean_eq_nwMeanSum isSymmetricTimeKernel_tentTimeKernel.nonneg
          isTypeIISpaceKernel_linearTypeIIKernel.nonneg _ _ _ _ _).trans
          (nwMeanSum_def _ _ _ _ _ _ _)
      rw [hnw_eq]
      exact Finset.measurable_sum _ fun a _ ↦
        (measurable_nwWeight tentTimeKernel isTypeIISpaceKernel_linearTypeIIKernel.measurable
          (e7MeanBandwidth (T + 2)) (fun b ↦ measurable_fst.comp (measurable_pi_apply b))
          (rescaledTime (T + 2) (tMid T)) 0 a).mul
          (measurable_e7RespFn_uncurry.comp (measurable_pi_apply a))
    have herr_int : Integrable err (e7MeanRowMeasure (T + 2)) := by
      have hbound : ∀ ω, ‖err ω‖ ≤ ∑ a : Fin (T + 2), |e7MeanResponse (T + 2) a ω| + 1 :=
        fun ω ↦ by
          rw [Real.norm_of_nonneg (abs_nonneg _), condKernelMean_e7MeanCondKernel_zero,
            nwMean_eq_nwMeanSum isSymmetricTimeKernel_tentTimeKernel.nonneg
              isTypeIISpaceKernel_linearTypeIIKernel.nonneg, nwMeanSum_def]
          refine (abs_sub _ _).trans ?_
          rw [abs_one]
          refine add_le_add ?_ le_rfl
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ ↦ ?_)
          rw [abs_mul, abs_of_nonneg (nwWeight_nonneg isSymmetricTimeKernel_tentTimeKernel.nonneg
            isTypeIISpaceKernel_linearTypeIIKernel.nonneg _ _ _ _ a)]
          have hw_le : nwWeight tentTimeKernel linearTypeIIKernel (e7MeanBandwidth (T + 2))
              (fun b ↦ e7MeanCovariate (T + 2) b ω) (rescaledTime (T + 2) (tMid T)) 0 a ≤ 1 := by
            rcases eq_or_lt_of_le (nwDenomSum_nonneg isSymmetricTimeKernel_tentTimeKernel.nonneg
                isTypeIISpaceKernel_linearTypeIIKernel.nonneg (e7MeanBandwidth (T + 2))
                (fun b ↦ e7MeanCovariate (T + 2) b ω) (rescaledTime (T + 2) (tMid T)) 0) with
                h0 | hpos
            · rw [nwWeight_def, ← h0, div_zero]; exact zero_le_one
            · calc nwWeight tentTimeKernel linearTypeIIKernel (e7MeanBandwidth (T + 2))
                    (fun b ↦ e7MeanCovariate (T + 2) b ω) (rescaledTime (T + 2) (tMid T)) 0 a
                  ≤ ∑ b : Fin (T + 2), nwWeight tentTimeKernel linearTypeIIKernel
                      (e7MeanBandwidth (T + 2)) (fun c ↦ e7MeanCovariate (T + 2) c ω)
                      (rescaledTime (T + 2) (tMid T)) 0 b :=
                    Finset.single_le_sum (fun b _ ↦ nwWeight_nonneg
                      isSymmetricTimeKernel_tentTimeKernel.nonneg
                      isTypeIISpaceKernel_linearTypeIIKernel.nonneg _ _ _ _ b) (Finset.mem_univ a)
                _ = 1 := sum_nwWeight_eq_one hpos.ne'
          exact mul_le_of_le_one_left (abs_nonneg _) hw_le
      have hsum_int : Integrable (fun ω ↦ ∑ a : Fin (T + 2), |e7MeanResponse (T + 2) a ω| + 1)
          (e7MeanRowMeasure (T + 2)) :=
        (MeasureTheory.integrable_finsetSum _ fun a _ ↦
          ((isAdditiveRegression_e7Mean (T + 2)).integrable_Y a).abs).add (integrable_const 1)
      exact hsum_int.mono' herr_meas.aestronglyMeasurable (Eventually.of_forall hbound)
    have hprob := e7_good_event_prob_and_lower (tMid T) ht_int hh_le hNh3
    have hmarkov := mul_meas_ge_le_integral_of_nonneg (Eventually.of_forall fun _ ↦ abs_nonneg _)
      herr_int ((1 / 8192 : ℝ) * (e7MeanBandwidth (T + 2)) ^ (1 / 3 : ℝ))
    have hh_pos : 0 < e7MeanBandwidth (T + 2) := Real.rpow_pos_of_pos (by positivity) _
    have hmul : (1 / 8192 : ℝ) * (e7MeanBandwidth (T + 2)) ^ (1 / 3 : ℝ) * (1 / 2) ≤
        ∫ ω, err ω ∂(e7MeanRowMeasure (T + 2)) :=
      (mul_le_mul_of_nonneg_left hprob (by positivity)).trans hmarkov
    linarith
  refine ⟨hlb, ?_⟩
  rintro ⟨C, hC⟩
  obtain ⟨T, ⟨⟨ht_int, hlbT⟩, hCT⟩, hrat_lt⟩ :=
    (eventually_tMid_mem_interiorTimeInterval.and hlb |>.and hC
      |>.and ((e7_ratio_tendsto_zero ((16384 : ℝ) * max C 1)).eventually
        (Iio_mem_nhds one_pos))).exists
  set h : ℝ := e7MeanBandwidth (T + 2)
  have hh_pos : 0 < h := Real.rpow_pos_of_pos (by positivity) _
  have hI := hCT (tMid T) ht_int
  have h1 : (1 / 16384 : ℝ) * h ^ (1 / 3 : ℝ) ≤
      max C 1 * (1 / (√((T + 2 : ℕ) : ℝ) * h * h) + h) :=
    hlbT.trans (hI.trans (mul_le_mul_of_nonneg_right (le_max_left C 1) (by positivity)))
  have hmul := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ (16384 : ℝ) * h ^ (-(1 / 3 : ℝ)))
  have hl : (16384 : ℝ) * h ^ (-(1 / 3 : ℝ)) * ((1 / 16384 : ℝ) * h ^ (1 / 3 : ℝ)) = 1 := by
    rw [show (16384 : ℝ) * h ^ (-(1 / 3 : ℝ)) * ((1 / 16384 : ℝ) * h ^ (1 / 3 : ℝ)) =
        h ^ (-(1 / 3 : ℝ)) * h ^ (1 / 3 : ℝ) by ring, ← Real.rpow_add hh_pos]
    norm_num
  have hr : (16384 : ℝ) * h ^ (-(1 / 3 : ℝ)) *
      (max C 1 * (1 / (√((T + 2 : ℕ) : ℝ) * h * h) + h)) =
      (16384 : ℝ) * max C 1 * (h ^ (2 / 3 : ℝ) + 1 / (√((T + 2 : ℕ) : ℝ) * h ^ (7 / 3 : ℝ))) := by
    rw [mul_assoc, e7_rate_mul_rpow hh_pos (by positivity)]; ring
  linarith

/-- The heavy-tailed `L¹` conditional-mean error also fails `IsUniformBigOInProbability` at the
`1 / (√T * h(T) * φ(h(T))) + h(T)` rate over `InteriorSTParam 1 e7MeanBandwidth {0} T`. -/
theorem not_isUniformBigOInProbability_nwMean_sub_e7Mean :
    ¬ IsUniformBigOInProbability e7MeanRowMeasure
      (fun T (p_st : InteriorSTParam 1 e7MeanBandwidth {0} T) ω ↦
        nwMean tentTimeKernel linearTypeIIKernel (e7MeanBandwidth T)
          (fun a ↦ e7MeanCovariate T a ω) (fun a ↦ e7MeanResponse T a ω)
          (rescaledTime T p_st.1.1) p_st.1.2 -
          condKernelMean e7MeanCondKernel T p_st.1.1 p_st.1.2)
      (fun T ↦ 1 / (√(T : ℝ) * e7MeanBandwidth T * e7MeanBandwidth T) + e7MeanBandwidth T) := by
  intro hbigO
  rw [isUniformBigOInProbability_iff] at hbigO
  obtain ⟨C, hC_pos, hevC⟩ := hbigO (1 / 4) (by norm_num)
  have hh_zero : Tendsto (fun T : ℕ ↦ e7MeanBandwidth (T + 2)) atTop (𝓝 0) :=
    isRegularBandwidth_e7MeanBandwidth.tendsto_zero.comp (tendsto_add_atTop_nat 2)
  have hevC_shift : ∀ᶠ T in atTop, ∀ p_st : InteriorSTParam 1 e7MeanBandwidth {0} (T + 2),
      (e7MeanRowMeasure (T + 2)).real {ω | C * |(1 / (√((T + 2 : ℕ) : ℝ) *
        e7MeanBandwidth (T + 2) * e7MeanBandwidth (T + 2)) + e7MeanBandwidth (T + 2))| <
        |nwMean tentTimeKernel linearTypeIIKernel (e7MeanBandwidth (T + 2))
          (fun a ↦ e7MeanCovariate (T + 2) a ω) (fun a ↦ e7MeanResponse (T + 2) a ω)
          (rescaledTime (T + 2) p_st.1.1) p_st.1.2 -
          condKernelMean e7MeanCondKernel (T + 2) p_st.1.1 p_st.1.2|} < 1 / 4 :=
    (tendsto_add_atTop_nat 2).eventually hevC
  obtain ⟨T, ⟨⟨⟨ht_int, hh_le⟩, hNh3⟩, hrat_lt⟩, htail⟩ :=
    (eventually_tMid_mem_interiorTimeInterval
      |>.and (hh_zero.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4)))
      |>.and (e7_nh3_atTop.eventually_ge_atTop 1024)
      |>.and ((e7_ratio_tendsto_zero ((8192 : ℝ) * C)).eventually (Iio_mem_nhds one_pos))
      |>.and hevC_shift).exists
  set h : ℝ := e7MeanBandwidth (T + 2)
  have hh_pos : 0 < h := Real.rpow_pos_of_pos (by positivity) _
  let p_st : InteriorSTParam 1 e7MeanBandwidth {(0 : ℝ)} (T + 2) := ⟨(tMid T, (0 : ℝ)), ht_int, rfl⟩
  have hprob_lb := e7_good_event_prob_and_lower (tMid T) ht_int hh_le hNh3
  have htail_p := htail p_st
  have hC_lt : C * |1 / (√((T + 2 : ℕ) : ℝ) * h * h) + h| < (1 / 8192 : ℝ) * h ^ (1 / 3 : ℝ) := by
    rw [abs_of_nonneg (by positivity)]
    have hmul := mul_lt_mul_of_pos_left hrat_lt
      (by positivity : 0 < (1 / 8192 : ℝ) * h ^ (1 / 3 : ℝ))
    have hmul_eq : (1 / 8192 : ℝ) * h ^ (1 / 3 : ℝ) *
        (8192 * C * (h ^ (2 / 3 : ℝ) + 1 / (√((T + 2 : ℕ) : ℝ) * h ^ (7 / 3 : ℝ)))) =
        C * (1 / (√((T + 2 : ℕ) : ℝ) * h * h) + h) := by
      have hr := e7_rate_mul_rpow (N := T + 2) (h := h) (C := C) hh_pos (by positivity)
      have hlin := congrArg (fun z : ℝ ↦ h ^ (1 / 3 : ℝ) * z) hr
      have hpow13 : h ^ (1 / 3 : ℝ) * h ^ (-(1 / 3 : ℝ)) = 1 := by
        rw [← Real.rpow_add hh_pos]; norm_num
      calc (1 / 8192 : ℝ) * h ^ (1 / 3 : ℝ) *
            (8192 * C * (h ^ (2 / 3 : ℝ) + 1 / (√((T + 2 : ℕ) : ℝ) * h ^ (7 / 3 : ℝ))))
          = h ^ (1 / 3 : ℝ) * (C * (h ^ (2 / 3 : ℝ) +
              1 / (√((T + 2 : ℕ) : ℝ) * h ^ (7 / 3 : ℝ)))) := by ring
        _ = h ^ (1 / 3 : ℝ) * (h ^ (-(1 / 3 : ℝ)) * (C * (1 / (√((T + 2 : ℕ) : ℝ) * h * h) + h))) :=
            hlin.symm
        _ = (h ^ (1 / 3 : ℝ) * h ^ (-(1 / 3 : ℝ))) *
              (C * (1 / (√((T + 2 : ℕ) : ℝ) * h * h) + h)) := by ring
        _ = C * (1 / (√((T + 2 : ℕ) : ℝ) * h * h) + h) := by rw [hpow13, one_mul]
    linarith
  have hsub : {ω | (1 / 8192 : ℝ) * h ^ (1 / 3 : ℝ) ≤
      |nwMean tentTimeKernel linearTypeIIKernel h (fun a ↦ e7MeanCovariate (T + 2) a ω)
          (fun a ↦ e7MeanResponse (T + 2) a ω) (rescaledTime (T + 2) (tMid T)) 0 -
        condKernelMean e7MeanCondKernel (T + 2) (tMid T) 0|} ⊆
      {ω | C * |1 / (√((T + 2 : ℕ) : ℝ) * h * h) + h| <
        |nwMean tentTimeKernel linearTypeIIKernel h (fun a ↦ e7MeanCovariate (T + 2) a ω)
          (fun a ↦ e7MeanResponse (T + 2) a ω) (rescaledTime (T + 2) p_st.1.1) p_st.1.2 -
          condKernelMean e7MeanCondKernel (T + 2) p_st.1.1 p_st.1.2|} := fun ω hω ↦
    lt_of_lt_of_le hC_lt hω
  have hcontra := hprob_lb.trans (measureReal_mono hsub)
  change (e7MeanRowMeasure (T + 2)).real {ω |
      C * |1 / (√((T + 2 : ℕ) : ℝ) * h * h) + h| <
        |nwMean tentTimeKernel linearTypeIIKernel h (fun a ↦ e7MeanCovariate (T + 2) a ω)
          (fun a ↦ e7MeanResponse (T + 2) a ω) (rescaledTime (T + 2) p_st.1.1) p_st.1.2 -
          condKernelMean e7MeanCondKernel (T + 2) p_st.1.1 p_st.1.2|} < 1 / 4 at htail_p
  linarith

end Papers.arxiv_2504_06453

end
