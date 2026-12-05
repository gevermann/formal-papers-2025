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
public import Mathlib.Probability.Distributions.Pareto

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.OneDimensional
import TauCeti.Probability.Distributions.Pareto.Basic

/-!
# Heavy-Tailed Response and Bandwidth Counterexamples (Discrepancy E5)

This module constructs an explicit i.i.d. regression model with centered Pareto`(1, 10 / 9)`
responses (integrable in `L¹` with mean `0`, non-`L²`) on `[0, 1]²` covariates satisfying all
Assumptions 1–7 of `arXiv:2504.06453v1`, together with a fast-shrinking polynomial bandwidth
witness, under standard Lean axioms.

## Main declarations

* **Heavy-tailed `L¹` response model (E5a)**: `e5ParetoLaw`, `e5SingleMeasure`, `e5RowMeasure`,
  `e5Covariate`, `e5Response`, `e5Noise`, `e5CondKernel`, `e5Bandwidth`, `e5BlockingSeq`,
  `instIsProbabilityMeasureE5RowMeasure`, `isAdditiveRegression_e5`, `isLocallyStationaryArray_e5`,
  `hasVolumetricSmallBall_e5`, `isSmallBallProcess_e5`, `isRegularBandwidth_e5`,
  `isLipschitzCondLaw_e5`, `isArithmeticBetaMixing_e5`, `isBlockingSeq_e5`.
* **Discrepancy E5(a) refutations**: `not_memLp_two_wassersteinDistOne_e5` (refuting Corollary 2
  without response boundedness or finite second moment) and
  `not_eventually_expected_wassersteinDistOne_le_rate_e5` (refuting Theorem 1 and Proposition 2
  without response tail/moment control).
* **Discrepancy E5(b) refutation**: `not_isRegularBandwidth_fast_poly_of_isBigO` (showing that
  `h = O(T ^ (-ξ))` without a matching lower bound violates `IsRegularBandwidth`).

## Source correspondence

Corresponds to Discrepancy E5 documented in `README.md#formalization-notes` for
`wasslsfts.tex` (`arXiv:2504.06453v1`):
* Theorem 1 (`\label{Theorem: convergence of EW1}`, lines 386–392).
* Corollary 2 (`\label{corollary: convergence of the 2nd moment}`, lines 407–414).
* Proposition 2 (`\label{corollary: convergence of EW1 chosen h}`, lines 432–438).

## Formalization notes

Demonstrates that Theorem 1, Corollary 2, and Proposition 2 require response tail/moment control
beyond `Y ∈ L¹` and that Proposition 2 requires a matching bandwidth lower bound `h ≍ T ^ (-ξ)`
rather than solely `h = O(T ^ (-ξ))`.
-/

public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2504_06453

/-- Centered Pareto`(1, 10 / 9)` law (`L¹` integrable, mean `0`, non-`L²` since `10 / 9 ≤ 2`). -/
def e5ParetoLaw : Measure ℝ := Measure.map (fun z : ℝ ↦ z - 10) (paretoMeasure 1 (10 / 9))

/-- Definitional unfolding of `e5ParetoLaw`. -/
theorem e5ParetoLaw_def :
    e5ParetoLaw = Measure.map (fun z : ℝ ↦ z - 10) (paretoMeasure 1 (10 / 9)) := by
  rfl

/-- Single-observation joint law on `([0, 1] × [0, 1]) × ℝ`: independent Uniform`[0, 1]²`
covariate and centered Pareto`(1, 10 / 9)` response. -/
def e5SingleMeasure : Measure ((ℝ × ℝ) × ℝ) :=
  (unitIntervalMeasure.prod unitIntervalMeasure).prod e5ParetoLaw

/-- Row probability measure consisting of `T` i.i.d. copies of `e5SingleMeasure`. -/
def e5RowMeasure (T : ℕ) : Measure (Fin T → (ℝ × ℝ) × ℝ) :=
  Measure.pi fun _ : Fin T ↦ e5SingleMeasure

/-- I.i.d. covariate `X_{T,a} ∈ [0, 1]²` (`sup` metric on `ℝ × ℝ`, small-ball `φ(h) = h²`). -/
def e5Covariate (T : ℕ) (a : Fin T) (ω : Fin T → (ℝ × ℝ) × ℝ) : ℝ × ℝ := (ω a).1

/-- I.i.d. heavy-tailed `L¹` response `Y_{T,a} = ε_{T,a}` with centered Pareto`(1, 10 / 9)` law. -/
def e5Response (T : ℕ) (a : Fin T) (ω : Fin T → (ℝ × ℝ) × ℝ) : ℝ := (ω a).2

/-- Noise `ε_{T,a} = Y_{T,a}` for zero regression mean `mStar = 0`. -/
def e5Noise (T : ℕ) (a : Fin T) (ω : Fin T → (ℝ × ℝ) × ℝ) : ℝ := (ω a).2

/-- Constant conditional law kernel `πStar(· | x) = e5ParetoLaw` independent of `(t, x)`. -/
def e5CondKernel (T : ℕ) (_a : Fin T) : Kernel (ℝ × ℝ) ℝ :=
  Kernel.const (ℝ × ℝ) e5ParetoLaw

/-- Bandwidth `h(T) = (T + 2) ^ (-1 / 8)` (`ξ = 1 / 8 ∈ (0, 1 / 6)` for `τ₀ = 2`). -/
def e5Bandwidth (T : ℕ) : ℝ := ((T : ℝ) + 2) ^ (-(1 / 8 : ℝ))

/-- Blocking sequence `q(T) = ⌊(T + 2) ^ (1 / 16)⌋₊ + 1`. -/
def e5BlockingSeq (T : ℕ) : ℕ := ⌊((T : ℝ) + 2) ^ (1 / 16 : ℝ)⌋₊ + 1

private lemma isProb_pareto109 : IsProbabilityMeasure (paretoMeasure 1 (10 / 9)) :=
  isProbabilityMeasure_paretoMeasure zero_lt_one (by norm_num)

private lemma isProb_e5ParetoLaw : IsProbabilityMeasure e5ParetoLaw := by
  have : IsProbabilityMeasure (paretoMeasure 1 (10 / 9)) := isProb_pareto109
  have hm : Measurable (fun z : ℝ ↦ z - 10) := measurable_id.sub_const 10
  refine ⟨?_⟩
  rw [e5ParetoLaw_def, Measure.map_apply hm MeasurableSet.univ]
  simp

private lemma isProb_e5SingleMeasure : IsProbabilityMeasure e5SingleMeasure := by
  have : IsProbabilityMeasure e5ParetoLaw := isProb_e5ParetoLaw
  unfold e5SingleMeasure; infer_instance

/-- Every row measure `e5RowMeasure T` is a probability measure. -/
instance instIsProbabilityMeasureE5RowMeasure (T : ℕ) :
    IsProbabilityMeasure (e5RowMeasure T) := by
  have : IsProbabilityMeasure e5SingleMeasure := isProb_e5SingleMeasure
  unfold e5RowMeasure; infer_instance

private lemma cdf_e5ParetoLaw (y : ℝ) :
    cdf e5ParetoLaw y = if y < -9 then 0 else 1 - (1 / (y + 10)) ^ (10 / 9 : ℝ) := by
  have : IsProbabilityMeasure (paretoMeasure 1 (10 / 9)) := isProb_pareto109
  have : IsProbabilityMeasure e5ParetoLaw := isProb_e5ParetoLaw
  have hm : Measurable (fun z : ℝ ↦ z - 10) := measurable_id.sub_const 10
  have hpre : (fun z : ℝ ↦ z - 10) ⁻¹' Set.Iic y = Set.Iic (y + 10) := by
    ext z; simp only [Set.mem_preimage, Set.mem_Iic]; constructor <;> intro h <;> linarith
  rw [cdf_eq_real, Measure.real, e5ParetoLaw_def, Measure.map_apply hm measurableSet_Iic, hpre,
    ← Measure.real, ← cdf_eq_real,
    TauCeti.Probability.cdf_paretoMeasure_eq zero_lt_one (by norm_num : (0 : ℝ) < 10 / 9) (y + 10)]
  by_cases hy : y < -9
  · have hy' : y + 10 < 1 := by linarith
    simp [hy, hy']
  · have hy' : ¬ (y + 10 < 1) := by linarith
    simp [hy, hy']

private lemma integral_e5ParetoLaw : Integrable id e5ParetoLaw ∧ ∫ z, z ∂e5ParetoLaw = 0 := by
  have : IsProbabilityMeasure (paretoMeasure 1 (10 / 9)) := isProb_pareto109
  have hm : Measurable (fun z : ℝ ↦ z - 10) := measurable_id.sub_const 10
  have hint_id : Integrable (fun z : ℝ ↦ z) (paretoMeasure 1 (10 / 9)) :=
    (TauCeti.Probability.integrable_id_paretoMeasure_iff zero_lt_one (by norm_num)).mpr
      (by norm_num)
  have hint_sub : Integrable (fun z : ℝ ↦ z - 10) (paretoMeasure 1 (10 / 9)) :=
    hint_id.sub (integrable_const 10)
  refine ⟨?_, ?_⟩
  · rw [e5ParetoLaw_def, integrable_map_measure aestronglyMeasurable_id hm.aemeasurable]
    exact hint_sub
  · change ∫ z, id z ∂e5ParetoLaw = 0
    rw [e5ParetoLaw_def, integral_map hm.aemeasurable aestronglyMeasurable_id]
    change ∫ z, (z - 10) ∂paretoMeasure 1 (10 / 9) = 0
    rw [integral_sub hint_id (integrable_const 10),
      TauCeti.Probability.integral_id_paretoMeasure zero_lt_one (by norm_num : (1 : ℝ) < 10 / 9),
      integral_const, probReal_univ, smul_eq_mul, one_mul]
    norm_num

private lemma map_e5Covariate (T : ℕ) (a : Fin T) :
    Measure.map (e5Covariate T a) (e5RowMeasure T) =
      unitIntervalMeasure.prod unitIntervalMeasure := by
  have : IsProbabilityMeasure e5SingleMeasure := isProb_e5SingleMeasure
  have : IsProbabilityMeasure e5ParetoLaw := isProb_e5ParetoLaw
  change Measure.map (Prod.fst ∘ Function.eval a) (Measure.pi fun _ : Fin T ↦ e5SingleMeasure) = _
  rw [← Measure.map_map measurable_fst (measurable_pi_apply a),
    (measurePreserving_eval (fun _ : Fin T ↦ e5SingleMeasure) a).map_eq]
  simp [e5SingleMeasure, Measure.map_fst_prod]

private lemma map_e5Response (T : ℕ) (a : Fin T) :
    Measure.map (e5Response T a) (e5RowMeasure T) = e5ParetoLaw := by
  have : IsProbabilityMeasure e5SingleMeasure := isProb_e5SingleMeasure
  have : IsProbabilityMeasure e5ParetoLaw := isProb_e5ParetoLaw
  change Measure.map (Prod.snd ∘ Function.eval a) (Measure.pi fun _ : Fin T ↦ e5SingleMeasure) = _
  rw [← Measure.map_map measurable_snd (measurable_pi_apply a),
    (measurePreserving_eval (fun _ : Fin T ↦ e5SingleMeasure) a).map_eq]
  simp [e5SingleMeasure, Measure.map_snd_prod]

/-- `(e5Covariate T, e5Response T, e5Noise T)` satisfies `IsAdditiveRegression` with `mStar = 0`. -/
theorem isAdditiveRegression_e5 (T : ℕ) :
    IsAdditiveRegression (e5Covariate T) (e5Response T) (e5Noise T)
      (fun _ _ ↦ 0) (e5RowMeasure T) := by
  have : IsProbabilityMeasure e5SingleMeasure := isProb_e5SingleMeasure
  have : IsProbabilityMeasure e5ParetoLaw := isProb_e5ParetoLaw
  have hmX : ∀ a : Fin T, Measurable (e5Covariate T a) := fun a ↦
    measurable_fst.comp (measurable_pi_apply a)
  have hmY : ∀ a : Fin T, Measurable (e5Response T a) := fun a ↦
    measurable_snd.comp (measurable_pi_apply a)
  have hintY : ∀ a : Fin T, Integrable (e5Response T a) (e5RowMeasure T) := fun a ↦ by
    have h := integral_e5ParetoLaw.1
    rw [← map_e5Response T a, integrable_map_measure aestronglyMeasurable_id (hmY a).aemeasurable]
      at h
    exact h
  have hzeroY : ∀ a : Fin T, ∫ ω, e5Response T a ω ∂(e5RowMeasure T) = 0 := fun a ↦ by
    have h : ∫ z, id z ∂Measure.map (e5Response T a) (e5RowMeasure T) = 0 := by
      rw [map_e5Response T a]; exact integral_e5ParetoLaw.2
    rwa [integral_map (hmY a).aemeasurable aestronglyMeasurable_id] at h
  have hindep : ∀ a : Fin T, IndepFun (e5Covariate T a) (e5Response T a) (e5RowMeasure T) := by
    intro a
    rw [indepFun_iff_measure_inter_preimage_eq_mul]
    intro A B hA hB
    have hmp := measurePreserving_eval (fun _ : Fin T ↦ e5SingleMeasure) a
    have hpre : e5Covariate T a ⁻¹' A ∩ e5Response T a ⁻¹' B =
        Function.eval a ⁻¹' (A ×ˢ B) := rfl
    have hpreA : e5Covariate T a ⁻¹' A = Function.eval a ⁻¹' (A ×ˢ Set.univ) := by
      ext ω; simp [e5Covariate]
    have hpreB : e5Response T a ⁻¹' B = Function.eval a ⁻¹' (Set.univ ×ˢ B) := by
      ext ω; simp [e5Response]
    rw [e5RowMeasure, hpre, hpreA, hpreB, hmp.measure_preimage (hA.prod hB).nullMeasurableSet,
      hmp.measure_preimage (hA.prod MeasurableSet.univ).nullMeasurableSet,
      hmp.measure_preimage (MeasurableSet.univ.prod hB).nullMeasurableSet]
    simp [e5SingleMeasure, Measure.prod_prod]
  exact IsAdditiveRegression.of_indepFun hmX (fun _ ↦ measurable_const) hintY hmY hintY hzeroY
    hindep (fun _ ↦ Eventually.of_forall fun _ ↦ by simp [e5Response, e5Noise])

/-- `e5Covariate` satisfies `IsLocallyStationaryArray` (`X = Xstat`, `U = 0`, `ρ = 2`,
`C_U = 1`). -/
theorem isLocallyStationaryArray_e5 :
    IsLocallyStationaryArray e5Covariate (fun _ ↦ e5Covariate) (fun _ _ _ _ ↦ 0)
      e5RowMeasure 2 1 where
  ρ_pos := zero_lt_two
  C_U_pos := zero_lt_one
  measurable_X _ a := measurable_fst.comp (measurable_pi_apply a)
  measurable_Xstat _ _ _ a := measurable_fst.comp (measurable_pi_apply a)
  aemeasurable_U _ _ _ _ := aemeasurable_const
  U_nonneg _ _ _ _ := Eventually.of_forall fun _ ↦ le_rfl
  dist_le _ _ _ _ := Eventually.of_forall fun _ ↦ by simp
  integrable_rpow_U _ _ _ _ := integrable_const _
  integral_rpow_U_lt _ _ _ _ := by simp [Real.zero_rpow (by norm_num : (2 : ℝ) ≠ 0)]
  identDistrib_Xstat _ _ T t s := by rw [map_e5Covariate T t, map_e5Covariate T s]

private lemma e5SmallBall_eq {T : ℕ} (t : Fin T) {h : ℝ} (hh : h ∈ Set.Ioc (0 : ℝ) 1) :
    (e5RowMeasure T).real {ω | dist ((0 : ℝ), (0 : ℝ)) (e5Covariate T t ω) ≤ h} = h ^ 2 := by
  have hpre : {ω | dist ((0 : ℝ), (0 : ℝ)) (e5Covariate T t ω) ≤ h} =
      e5Covariate T t ⁻¹' (Set.Icc (-h) h ×ˢ Set.Icc (-h) h) := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_prod, Set.mem_Icc, Prod.dist_eq,
      max_le_iff, Real.dist_eq, zero_sub, abs_neg, abs_le]
  have hmX : Measurable (e5Covariate T t) := measurable_fst.comp (measurable_pi_apply t)
  have h1d : unitIntervalMeasure (Set.Icc (-h) h) = ENNReal.ofReal h := by
    rw [Measure.restrict_apply measurableSet_Icc]
    have hint : Set.Icc (-h) h ∩ Set.Icc 0 1 = Set.Icc 0 h := by
      ext z; simp only [Set.mem_inter_iff, Set.mem_Icc]
      exact ⟨fun ⟨⟨_, hz2⟩, ⟨hz0, _⟩⟩ ↦ ⟨hz0, hz2⟩,
        fun ⟨hz0, hzh⟩ ↦ ⟨⟨by linarith [hh.1], hzh⟩, ⟨hz0, hzh.trans hh.2⟩⟩⟩
    rw [hint, Real.volume_Icc, sub_zero]
  rw [hpre, Measure.real, ← Measure.map_apply hmX (measurableSet_Icc.prod measurableSet_Icc),
    map_e5Covariate T t, Measure.prod_prod, h1d, ← ENNReal.ofReal_mul hh.1.le,
    ENNReal.toReal_ofReal (mul_nonneg hh.1.le hh.1.le), sq]

/-- The quadratic small-ball function `φ(h) = h ^ 2` satisfies `HasVolumetricSmallBall` on `(0, 1]`
with `c_φ = 1 / 3`. -/
theorem hasVolumetricSmallBall_e5 :
    HasVolumetricSmallBall (fun h : ℝ ↦ h ^ 2) 1 (1 / 3) where
  integrableOn_φ_scale _ _ := (Continuous.continuousOn (by fun_prop)).integrableOn_Icc
  c_φ_pos := by norm_num
  integral_φ_ge h _ := by
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
    let F : ℝ → ℝ := fun s ↦ (s ^ 3 / 3) * h ^ 2
    have hF : ∀ s ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt F ((s * h) ^ 2) s := fun s _ ↦
      (((hasDerivAt_pow 3 s).div_const 3).mul_const (h ^ 2)).congr_deriv (by ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF
      (Continuous.intervalIntegrable (by fun_prop) 0 1)]
    simp [F]

/-- `e5Covariate` satisfies `IsSmallBallProcess` on `S = {(0, 0)}` with fractal small-ball function
`φ(h) = h ^ 2` (`τ₀ = 2 > 1`) and `h₀ = 1`. -/
theorem isSmallBallProcess_e5 :
    IsSmallBallProcess (fun _ ↦ e5Covariate) e5RowMeasure {(0, 0)} (fun h : ℝ ↦ h ^ 2)
      (fun _ ↦ 1) 1 1 1 1 1 where
  S_nonempty := Set.singleton_nonempty (0, 0)
  h₀_pos := zero_lt_one
  C_low_pos := zero_lt_one
  C_low_le_C_high := le_rfl
  ψ_min_pos := zero_lt_one
  ψ_min_le_ψ_max := le_rfl
  ψ_bounds _ _ := ⟨le_rfl, le_rfl⟩
  φ_pos _ hh := sq_pos_of_pos hh.1
  tendsto_φ_zero := by
    have hcont : Continuous (fun h : ℝ ↦ h ^ 2) := by fun_prop
    simpa using tendsto_nhdsWithin_of_tendsto_nhds (hcont.tendsto 0)
  smallBall_lower _ _ x hx h hh T t := by
    rw [Set.mem_singleton_iff.mp hx, e5SmallBall_eq t hh]; simp
  smallBall_upper _ _ x hx h hh T t := by
    rw [Set.mem_singleton_iff.mp hx, e5SmallBall_eq t hh]; simp

/-- `e5Bandwidth` satisfies `IsRegularBandwidth` for `φ(h) = h ^ 2` (`√T * h(T)³ ~ T^(1/8) → ∞`). -/
theorem isRegularBandwidth_e5 : IsRegularBandwidth e5Bandwidth (fun h : ℝ ↦ h ^ 2) where
  eventually_pos := Eventually.of_forall fun _ ↦ Real.rpow_pos_of_pos (by positivity) _
  tendsto_zero :=
    (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 8)).comp
      (tendsto_atTop_add_const_right atTop 2 tendsto_natCast_atTop_atTop)
  tendsto_rate_atTop := by
    have hbase : Tendsto (fun T : ℕ ↦ (1 / 2 : ℝ) * ((T : ℝ) + 2) ^ (1 / 8 : ℝ)) atTop atTop :=
      ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 8)).comp
        (tendsto_atTop_add_const_right atTop 2 tendsto_natCast_atTop_atTop)).const_mul_atTop
        (by norm_num : (0 : ℝ) < 1 / 2)
    refine tendsto_atTop_mono' atTop ?_ hbase
    filter_upwards [eventually_ge_atTop 2] with T hT
    set M : ℝ := (T : ℝ) + 2
    have hM_pos : 0 < M := by positivity
    have hsqrt4 : √(4 : ℝ) = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
    have hsqrt_ge : (1 / 2 : ℝ) * M ^ (1 / 2 : ℝ) ≤ √(T : ℝ) := by
      rw [← Real.sqrt_eq_rpow]
      have hT_ge : M / 4 ≤ (T : ℝ) := by
        have : (2 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT
        dsimp [M]; linarith
      calc (1 / 2 : ℝ) * √M = √(M / 4) := by rw [Real.sqrt_div hM_pos.le, hsqrt4]; ring
        _ ≤ √(T : ℝ) := Real.sqrt_le_sqrt hT_ge
    calc (1 / 2 : ℝ) * M ^ (1 / 8 : ℝ)
        = ((1 / 2 : ℝ) * M ^ (1 / 2 : ℝ)) * M ^ (-(1 / 8 : ℝ)) * (M ^ (-(1 / 8 : ℝ))) ^ 2 := by
            rw [sq, mul_assoc, mul_assoc, ← Real.rpow_add hM_pos, ← Real.rpow_add hM_pos,
              ← Real.rpow_add hM_pos]
            norm_num
      _ ≤ √(T : ℝ) * e5Bandwidth T * (e5Bandwidth T) ^ 2 := by
            rw [e5Bandwidth]; gcongr

/-- `(e5Covariate, e5Response, e5CondKernel)` satisfies `IsLipschitzCondLaw` with `L_F = 0`. -/
theorem isLipschitzCondLaw_e5 :
    IsLipschitzCondLaw e5Covariate e5Response e5RowMeasure e5CondKernel 0 where
  measurable_X _ a := measurable_fst.comp (measurable_pi_apply a)
  measurable_Y _ a := measurable_snd.comp (measurable_pi_apply a)
  isMarkov _ _ := by
    have : IsProbabilityMeasure e5ParetoLaw := isProb_e5ParetoLaw
    unfold e5CondKernel; infer_instance
  cond_law T a A B hA hB := by
    have : IsProbabilityMeasure e5SingleMeasure := isProb_e5SingleMeasure
    have : IsProbabilityMeasure e5ParetoLaw := isProb_e5ParetoLaw
    have hmp := measurePreserving_eval (fun _ : Fin T ↦ e5SingleMeasure) a
    have hpre : e5Covariate T a ⁻¹' A ∩ e5Response T a ⁻¹' B = Function.eval a ⁻¹' (A ×ˢ B) := rfl
    have hpreA : e5Covariate T a ⁻¹' A = Function.eval a ⁻¹' (A ×ˢ Set.univ) := by
      ext ω; simp [e5Covariate]
    rw [e5RowMeasure, hpre, hmp.measure_preimage (hA.prod hB).nullMeasurableSet]
    simp only [e5CondKernel, Kernel.const_apply, setLIntegral_const, hpreA]
    rw [hmp.measure_preimage (hA.prod MeasurableSet.univ).nullMeasurableSet]
    simp [e5SingleMeasure, Measure.prod_prod, mul_comm]
  L_F_nonneg := le_rfl
  cdf_lipschitz _ _ _ _ _ _ := by simp [e5CondKernel]

/-- The i.i.d. pair array `(e5Covariate, e5Noise)` satisfies `IsArithmeticBetaMixing`
(`β(k) = 0`). -/
theorem isArithmeticBetaMixing_e5 :
    IsArithmeticBetaMixing (fun T a ω ↦ (e5Covariate T a ω, e5Noise T a ω))
      e5RowMeasure 1 3 4 1 := by
  have : IsProbabilityMeasure e5SingleMeasure := isProb_e5SingleMeasure
  refine IsArithmeticBetaMixing.of_iIndepFun (fun T a ↦ measurable_pi_apply a) fun T ↦ ?_
  simpa [e5Covariate, e5Noise, e5RowMeasure] using
    iIndepFun_pi (μ := fun _ : Fin T ↦ e5SingleMeasure) (X := fun _ ↦ id)
      (fun _ ↦ aemeasurable_id)

/-- `e5BlockingSeq` satisfies `IsBlockingSeq` for `e5Bandwidth` and `φ(h) = h ^ 2`. -/
theorem isBlockingSeq_e5 : IsBlockingSeq e5Bandwidth (fun h : ℝ ↦ h ^ 2) e5BlockingSeq where
  pos _ := Nat.succ_pos _
  tendsto_atTop := by
    have hbase : Tendsto (fun T : ℕ ↦ ((T : ℝ) + 2) ^ (1 / 16 : ℝ)) atTop atTop :=
      (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 16)).comp
        (tendsto_atTop_add_const_right atTop 2 tendsto_natCast_atTop_atTop)
    refine tendsto_atTop_mono (fun T ↦ ?_) hbase
    dsimp [e5BlockingSeq]; push_cast
    exact (Nat.lt_floor_add_one _).le
  tendsto_div_sqrt_zero := by
    have hlim : Tendsto (fun T : ℕ ↦ 4 * ((T : ℝ) + 2) ^ (-(1 / 4 : ℝ))) atTop (𝓝 0) := by
      simpa [mul_zero] using ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp
        (tendsto_atTop_add_const_right atTop 2 tendsto_natCast_atTop_atTop)).const_mul 4
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ by positivity) ?_ hlim
    filter_upwards [eventually_ge_atTop 2] with T hT
    set M : ℝ := (T : ℝ) + 2
    have hM_pos : 0 < M := by positivity
    have hM_ge1 : 1 ≤ M := by dsimp [M]; linarith [Nat.cast_nonneg (α := ℝ) T]
    have hsqrt4 : √(4 : ℝ) = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
    have hT_ge : M / 4 ≤ (T : ℝ) := by
      have : (2 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT
      dsimp [M]; linarith
    have hden_ge : (1 / 2 : ℝ) * M ^ (5 / 16 : ℝ) ≤
        √((T : ℝ) * e5Bandwidth T * (e5Bandwidth T) ^ 2) := by
      have hbw3 : e5Bandwidth T * (e5Bandwidth T) ^ 2 = M ^ (-(3 / 8 : ℝ)) := by
        change M ^ (-(1 / 8 : ℝ)) * (M ^ (-(1 / 8 : ℝ))) ^ 2 = M ^ (-(3 / 8 : ℝ))
        rw [sq, ← Real.rpow_add hM_pos, ← Real.rpow_add hM_pos]; norm_num
      have hinside : (M / 4) * M ^ (-(3 / 8 : ℝ)) ≤
          (T : ℝ) * e5Bandwidth T * (e5Bandwidth T) ^ 2 := by
        rw [mul_assoc, hbw3]; gcongr
      calc (1 / 2 : ℝ) * M ^ (5 / 16 : ℝ)
          = √((M / 4) * M ^ (-(3 / 8 : ℝ))) := by
              rw [Real.sqrt_mul (by positivity), Real.sqrt_div hM_pos.le, hsqrt4,
                Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hM_pos.le,
                div_mul_eq_mul_div, div_mul_eq_mul_div, ← Real.rpow_add hM_pos]
              norm_num
        _ ≤ √((T : ℝ) * e5Bandwidth T * (e5Bandwidth T) ^ 2) := Real.sqrt_le_sqrt hinside
    have hnum_le : (e5BlockingSeq T : ℝ) ≤ 2 * M ^ (1 / 16 : ℝ) := by
      dsimp [e5BlockingSeq]; push_cast
      have h1 : (1 : ℝ) ≤ M ^ (1 / 16 : ℝ) := Real.one_le_rpow hM_ge1 (by norm_num)
      linarith [Nat.floor_le (by positivity : 0 ≤ M ^ (1 / 16 : ℝ))]
    calc (e5BlockingSeq T : ℝ) / √((T : ℝ) * e5Bandwidth T * (e5Bandwidth T) ^ 2)
        ≤ (2 * M ^ (1 / 16 : ℝ)) / ((1 / 2 : ℝ) * M ^ (5 / 16 : ℝ)) :=
          div_le_div₀ (by positivity) hnum_le (by positivity) hden_ge
      _ = 4 * M ^ (-(1 / 4 : ℝ)) := by
          rw [mul_div_mul_comm, show (2 : ℝ) / (1 / 2 : ℝ) = 4 by norm_num,
            div_eq_mul_inv, ← Real.rpow_neg hM_pos.le, ← Real.rpow_add hM_pos]
          norm_num

private lemma integral_Ioi_pareto_tail {M : ℝ} (hM : 1 ≤ M) :
    ∫ y in Set.Ioi (M - 10), (1 - cdf e5ParetoLaw y) = 9 * M ^ (-(1 / 9 : ℝ)) := by
  have hM_pos : 0 < M := zero_lt_one.trans_le hM
  have heq : Set.EqOn (fun y : ℝ ↦ 1 - cdf e5ParetoLaw y)
      (fun y : ℝ ↦ (y + 10) ^ (-(10 / 9 : ℝ))) (Set.Ioi (M - 10)) := fun y hy ↦ by
    dsimp only
    have hy1 : 1 < y + 10 := by linarith [hy.out]
    have hnot : ¬ (y < -9) := by linarith
    rw [cdf_e5ParetoLaw y, ite_eq_right_iff.mpr fun h ↦ (hnot h).elim, sub_sub_cancel, one_div,
      Real.inv_rpow (by linarith), ← Real.rpow_neg (by linarith)]
  rw [setIntegral_congr_fun measurableSet_Ioi heq]
  have hshift := integral_add_right_eq_self (μ := volume)
    (fun z : ℝ ↦ (Set.Ioi M).indicator (fun w : ℝ ↦ w ^ (-(10 / 9 : ℝ))) z) (10 : ℝ)
  have hpre : (fun y : ℝ ↦ (Set.Ioi M).indicator (fun w : ℝ ↦ w ^ (-(10 / 9 : ℝ))) (y + 10)) =
      (Set.Ioi (M - 10)).indicator (fun y : ℝ ↦ (y + 10) ^ (-(10 / 9 : ℝ))) := by
    ext y; simp only [Set.indicator_apply, Set.mem_Ioi]
    by_cases h : M < y + 10
    · have h' : M - 10 < y := by linarith
      simp [h, h']
    · have h' : ¬ (M - 10 < y) := by linarith
      simp [h, h']
  rw [← integral_indicator measurableSet_Ioi, ← hpre, hshift,
    integral_indicator measurableSet_Ioi,
    integral_Ioi_rpow_of_lt (by norm_num : -(10 / 9 : ℝ) < -1) hM_pos]
  norm_num; ring

private lemma integrable_abs_cdf_sub_e5ParetoLaw_of_support_Icc {ν : Measure ℝ}
    [IsProbabilityMeasure ν] {M : ℝ} (hM : 10 ≤ M) (hν : ν (Set.Icc (-M) M) = 1) :
    Integrable (fun y : ℝ ↦ |cdf ν y - cdf e5ParetoLaw y|) volume := by
  have : IsProbabilityMeasure e5ParetoLaw := isProb_e5ParetoLaw
  have hm : AEStronglyMeasurable (fun y : ℝ ↦ |cdf ν y - cdf e5ParetoLaw y|) volume :=
    (((monotone_cdf ν).measurable.sub (monotone_cdf e5ParetoLaw).measurable).norm
      ).aestronglyMeasurable
  have hIoi : IntegrableOn (fun y : ℝ ↦ |cdf ν y - cdf e5ParetoLaw y|) (Set.Ioi M) volume := by
    have h1 : IntegrableOn (fun w : ℝ ↦ w ^ (-(10 / 9 : ℝ))) (Set.Ioi (M + 10)) volume :=
      integrableOn_Ioi_rpow_of_lt (by norm_num) (by linarith)
    have hcomp := (h1.integrable_indicator measurableSet_Ioi).comp_add_right (10 : ℝ)
    have hp : IntegrableOn (fun y : ℝ ↦ (y + 10) ^ (-(10 / 9 : ℝ))) (Set.Ioi M) volume := by
      rw [← integrable_indicator_iff measurableSet_Ioi]
      refine hcomp.congr (Eventually.of_forall fun y ↦ ?_)
      simp only [Set.indicator_apply, Set.mem_Ioi]
      by_cases h : M + 10 < y + 10
      · simp [h, show M < y by linarith]
      · simp [h, show ¬ (M < y) by linarith]
    refine hp.mono' hm.restrict ((ae_restrict_mem measurableSet_Ioi).mono fun y hy ↦ ?_)
    have hnot : ¬ (y < -9) := by linarith [hy.out]
    rw [Real.norm_eq_abs, abs_abs, cdf_eq_one_of_le_of_Icc_eq_one hν hy.out.le,
      cdf_e5ParetoLaw y, ite_eq_right_iff.mpr fun h ↦ (hnot h).elim, sub_sub_cancel, one_div,
      Real.inv_rpow (by linarith [hy.out]), ← Real.rpow_neg (by linarith [hy.out]),
      abs_of_nonneg (Real.rpow_nonneg (by linarith [hy.out]) _)]
  have hIcc : IntegrableOn (fun y : ℝ ↦ |cdf ν y - cdf e5ParetoLaw y|) (Set.Icc (-M) M) volume := by
    refine (integrableOn_const (C := (1 : ℝ)) measure_Icc_lt_top.ne).mono' hm.restrict
      (Eventually.of_forall fun y ↦ ?_)
    rw [Real.norm_eq_abs, abs_abs, abs_le]
    exact ⟨by linarith [cdf_nonneg ν y, cdf_le_one e5ParetoLaw y],
      by linarith [cdf_le_one ν y, cdf_nonneg e5ParetoLaw y]⟩
  have hIio : IntegrableOn (fun y : ℝ ↦ |cdf ν y - cdf e5ParetoLaw y|) (Set.Iio (-M)) volume := by
    refine (integrableOn_zero (s := Set.Iio (-M)) (μ := volume)).congr_fun (fun y hy ↦ ?_)
      measurableSet_Iio
    have hy9 : y < -9 := by linarith [hy.out]
    simp [cdf_eq_zero_of_lt_neg_of_Icc_eq_one hν hy.out, cdf_e5ParetoLaw y, hy9]
  rw [← integrableOn_univ]
  have huniv : (Set.univ : Set ℝ) = Set.Iio (-M) ∪ (Set.Icc (-M) M ∪ Set.Ioi M) := by
    ext y; simp only [Set.mem_univ, Set.mem_union, Set.mem_Iio, Set.mem_Icc, Set.mem_Ioi, true_iff]
    by_cases h1 : y < -M
    · exact Or.inl h1
    · by_cases h2 : y ≤ M
      · exact Or.inr (Or.inl ⟨le_of_not_gt h1, h2⟩)
      · exact Or.inr (Or.inr (lt_of_not_ge h2))
  rw [huniv]
  exact hIio.union (hIcc.union hIoi)

private lemma wassersteinDistOne_le_of_support_Icc_e5 {ν : Measure ℝ} [IsProbabilityMeasure ν]
    {M : ℝ} (hM : 10 ≤ M) (hν : ν (Set.Icc (-M) M) = 1) :
    wassersteinDistOne ν e5ParetoLaw ≤ 2 * M + 9 := by
  have : IsProbabilityMeasure e5ParetoLaw := isProb_e5ParetoLaw
  have hint := integrable_abs_cdf_sub_e5ParetoLaw_of_support_Icc hM hν
  rw [wassersteinDistOne_eq_integral_cdf_sub hint]
  have huniv : (Set.univ : Set ℝ) = Set.Iio (-M) ∪ (Set.Icc (-M) M ∪ Set.Ioi M) := by
    ext y; simp only [Set.mem_univ, Set.mem_union, Set.mem_Iio, Set.mem_Icc, Set.mem_Ioi, true_iff]
    by_cases h1 : y < -M
    · exact Or.inl h1
    · by_cases h2 : y ≤ M
      · exact Or.inr (Or.inl ⟨le_of_not_gt h1, h2⟩)
      · exact Or.inr (Or.inr (lt_of_not_ge h2))
  have hd1 : Disjoint (Set.Iio (-M)) (Set.Icc (-M) M ∪ Set.Ioi M) :=
    Set.disjoint_left.mpr fun y hy1 hy2 ↦ by
      rcases hy2 with h | h
      · linarith [hy1.out, h.1]
      · linarith [hy1.out, h.out]
  have hd2 : Disjoint (Set.Icc (-M) M) (Set.Ioi M) :=
    Set.disjoint_left.mpr fun y hy1 hy2 ↦ not_lt_of_ge hy1.2 hy2.out
  rw [← setIntegral_univ, huniv,
    setIntegral_union hd1 (measurableSet_Icc.union measurableSet_Ioi) hint.integrableOn
      hint.integrableOn,
    setIntegral_union hd2 measurableSet_Ioi hint.integrableOn hint.integrableOn]
  have h0 : ∫ y in Set.Iio (-M), |cdf ν y - cdf e5ParetoLaw y| = 0 :=
    setIntegral_eq_zero_of_forall_eq_zero fun y hy ↦ by
      simp [cdf_eq_zero_of_lt_neg_of_Icc_eq_one hν hy.out, cdf_e5ParetoLaw y,
        show y < -9 by linarith [hy.out]]
  have hmid : ∫ y in Set.Icc (-M) M, |cdf ν y - cdf e5ParetoLaw y| ≤ 2 * M := by
    refine (setIntegral_mono hint.integrableOn
      (integrableOn_const (C := (1 : ℝ)) measure_Icc_lt_top.ne) fun y ↦ abs_le.mpr
      ⟨by linarith [cdf_nonneg ν y, cdf_le_one e5ParetoLaw y],
        by linarith [cdf_le_one ν y, cdf_nonneg e5ParetoLaw y]⟩).trans_eq ?_
    simp only [setIntegral_const, smul_eq_mul, mul_one, Measure.real, Real.volume_Icc]
    rw [show M - -M = 2 * M by ring, ENNReal.toReal_ofReal (by linarith)]
  have htail : ∫ y in Set.Ioi M, |cdf ν y - cdf e5ParetoLaw y| ≤ 9 := by
    have heq : Set.EqOn (fun y : ℝ ↦ |cdf ν y - cdf e5ParetoLaw y|)
        (fun y : ℝ ↦ 1 - cdf e5ParetoLaw y) (Set.Ioi M) := fun y hy ↦ by
      dsimp only
      rw [cdf_eq_one_of_le_of_Icc_eq_one hν hy.out.le,
        abs_of_nonneg (sub_nonneg.mpr (cdf_le_one e5ParetoLaw y))]
    rw [setIntegral_congr_fun measurableSet_Ioi heq,
      show M = (M + 10) - 10 by ring, integral_Ioi_pareto_tail (by linarith)]
    have hpow : (M + 10) ^ (-(1 / 9 : ℝ)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by norm_num)
    linarith
  linarith

private lemma wassersteinDistOne_dirac_ge_sub_ten (z : ℝ) (hz : 10 ≤ z) :
    z - 10 ≤ wassersteinDistOne (Measure.dirac z) e5ParetoLaw := by
  have : IsProbabilityMeasure e5ParetoLaw := isProb_e5ParetoLaw
  have hfin : TauCeti.wassersteinEDist 1 (Measure.dirac z) e5ParetoLaw ≠ ∞ :=
    wassersteinEDist_one_ne_top_of_integrable_cdf_sub
      (integrable_abs_cdf_sub_e5ParetoLaw_of_support_Icc (M := z) hz
        (by simp [Measure.dirac_apply' _ measurableSet_Icc, show -z ≤ z by linarith]))
  have hKR := abs_integral_sub_integral_le_wassersteinDistOne
    (μ := Measure.dirac z) (ν := e5ParetoLaw) (integrable_dirac (by simp))
    integral_e5ParetoLaw.1 hfin
  rw [integral_dirac, integral_e5ParetoLaw.2, sub_zero, abs_of_nonneg (by linarith)] at hKR
  linarith

/-- Under the heavy-tailed centered Pareto`(1, 10 / 9)` model (`Y ∈ L¹`, `Y ∉ L²`), for every
`T : ℕ` and `t : Fin T`, `W₁(π̂_t(· | 0), π^\star_t(· | 0))` does not belong to
`L²(e5RowMeasure T)`. -/
theorem not_memLp_two_wassersteinDistOne_e5 (T : ℕ) (t : Fin T) :
    ¬ MemLp (fun ω ↦ wassersteinDistOne
      (nwCondMeasure tentTimeKernel linearTypeIIKernel (e5Bandwidth T)
        (fun a ↦ e5Covariate T a ω) (fun a ↦ e5Response T a ω) (rescaledTime T t) (0, 0))
      (e5CondKernel T t (0, 0))) 2 (e5RowMeasure T) := by
  have : IsProbabilityMeasure (paretoMeasure 1 (10 / 9)) := isProb_pareto109
  have : IsProbabilityMeasure e5ParetoLaw := isProb_e5ParetoLaw
  have : IsProbabilityMeasure e5SingleMeasure := isProb_e5SingleMeasure
  intro hmem
  set h : ℝ := e5Bandwidth T
  have hh_pos : 0 < h := Real.rpow_pos_of_pos (by positivity) _
  have hh_lt1 : h < 1 := by
    have hgt1 : (1 : ℝ) < (T : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) T]
    exact Real.rpow_lt_one_of_one_lt_of_neg hgt1 (by norm_num)
  let B_in : Set (ℝ × ℝ) := Set.Icc 0 (h / 2) ×ˢ Set.Icc 0 (h / 2)
  let B_out : Set (ℝ × ℝ) := Set.Ioi h ×ˢ Set.Icc 0 1
  have hBin_meas : MeasurableSet B_in := measurableSet_Icc.prod measurableSet_Icc
  have hBout_meas : MeasurableSet B_out := measurableSet_Ioi.prod measurableSet_Icc
  let S_x : Fin T → Set ((ℝ × ℝ) × ℝ) := fun a ↦
    if a = t then B_in ×ˢ Set.univ else B_out ×ˢ Set.univ
  have hSx_pos : 0 < e5RowMeasure T (Set.univ.pi S_x) := by
    rw [e5RowMeasure, Measure.pi_pi, pos_iff_ne_zero]
    refine Finset.prod_ne_zero_iff.mpr fun a _ ↦ ?_
    dsimp [S_x]
    split_ifs
    · rw [e5SingleMeasure, Measure.prod_prod, measure_univ, mul_one, Measure.prod_prod]
      have h1 : 0 < unitIntervalMeasure (Set.Icc 0 (h / 2)) := by
        rw [Measure.restrict_apply measurableSet_Icc,
          Set.inter_eq_left.mpr (Set.Icc_subset_Icc_right (by linarith)), Real.volume_Icc,
          sub_zero]
        exact ENNReal.ofReal_pos.mpr (half_pos hh_pos)
      exact (ENNReal.mul_pos h1.ne' h1.ne').ne'
    · rw [e5SingleMeasure, Measure.prod_prod, measure_univ, mul_one, Measure.prod_prod]
      have h1 : 0 < unitIntervalMeasure (Set.Ioi h) := by
        rw [Measure.restrict_apply measurableSet_Ioi]
        have hint : Set.Ioi h ∩ Set.Icc 0 1 = Set.Ioc h 1 := by
          ext z; simp only [Set.mem_inter_iff, Set.mem_Ioi, Set.mem_Icc, Set.mem_Ioc]
          exact ⟨fun ⟨h1, _, h2⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, hh_pos.le.trans h1.le, h2⟩⟩
        rw [hint, Real.volume_Ioc]
        exact ENNReal.ofReal_pos.mpr (by linarith)
      have h2 : 0 < unitIntervalMeasure (Set.Icc 0 1) := by
        rw [Measure.restrict_apply measurableSet_Icc, Set.inter_self, Real.volume_Icc, sub_zero,
          ENNReal.ofReal_one]
        exact zero_lt_one
      exact (ENNReal.mul_pos h1.ne' h2.ne').ne'
  have hnw_dirac : ∀ ω ∈ Set.univ.pi S_x,
      nwCondMeasure tentTimeKernel linearTypeIIKernel h
        (fun a ↦ e5Covariate T a ω) (fun a ↦ e5Response T a ω) (rescaledTime T t) (0, 0) =
      Measure.dirac (e5Response T t ω) := by
    intro ω hω
    have hωt : (e5Covariate T t ω) ∈ B_in := by
      have := hω t (Set.mem_univ t); simp only [S_x, ↓reduceIte] at this; exact this.1
    have hterm_pos : 0 < scaledKernel tentTimeKernel h (rescaledTime T t - rescaledTime T t) *
        scaledKernel linearTypeIIKernel h (dist ((0 : ℝ), (0 : ℝ)) (e5Covariate T t ω)) := by
      rw [sub_self, scaledKernel_apply, zero_div, tentTimeKernel_apply, abs_zero, sub_zero,
        max_eq_right zero_le_one, one_mul, scaledKernel_apply, linearTypeIIKernel_apply]
      have hd_le : dist ((0 : ℝ), (0 : ℝ)) (e5Covariate T t ω) ≤ h / 2 := by
        rw [Prod.dist_eq, max_le_iff, Real.dist_eq, Real.dist_eq, zero_sub, zero_sub, abs_neg,
          abs_neg, abs_of_nonneg hωt.1.1, abs_of_nonneg hωt.2.1]
        exact ⟨hωt.1.2, hωt.2.2⟩
      have hmem : dist ((0 : ℝ), (0 : ℝ)) (e5Covariate T t ω) / h ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨div_nonneg dist_nonneg hh_pos.le,
          (div_le_iff₀ hh_pos).mpr (hd_le.trans (by linarith))⟩
      simp only [hmem, ↓reduceIte]
      have hlt1 : dist ((0 : ℝ), (0 : ℝ)) (e5Covariate T t ω) / h ≤ 1 / 2 := by
        rw [div_le_iff₀ hh_pos]; linarith
      linarith
    have hother : ∀ a : Fin T, a ≠ t →
        scaledKernel tentTimeKernel h (rescaledTime T t - rescaledTime T a) *
          scaledKernel linearTypeIIKernel h (dist ((0 : ℝ), (0 : ℝ)) (e5Covariate T a ω)) = 0 := by
      intro a ha
      have hωa : (e5Covariate T a ω) ∈ B_out := by
        have := hω a (Set.mem_univ a); simp only [S_x, ha, ↓reduceIte] at this; exact this.1
      have hd_gt : h < dist ((0 : ℝ), (0 : ℝ)) (e5Covariate T a ω) := by
        rw [Prod.dist_eq]
        refine lt_of_lt_of_le ?_ (le_max_left _ _)
        rw [Real.dist_eq, zero_sub, abs_neg, abs_of_nonneg (hh_pos.le.trans hωa.1.out.le)]
        exact hωa.1.out
      have hK0 : scaledKernel linearTypeIIKernel h
          (dist ((0 : ℝ), (0 : ℝ)) (e5Covariate T a ω)) = 0 := by
        rw [scaledKernel_apply]
        exact isTypeIISpaceKernel_linearTypeIIKernel.support_subset _ fun hm ↦
          not_le_of_gt ((one_lt_div hh_pos).mpr hd_gt) hm.2
      rw [hK0, mul_zero]
    have hden_eq : nwDenomSum tentTimeKernel linearTypeIIKernel h
        (fun a ↦ e5Covariate T a ω) (rescaledTime T t) (0, 0) =
        scaledKernel tentTimeKernel h (rescaledTime T t - rescaledTime T t) *
          scaledKernel linearTypeIIKernel h (dist ((0 : ℝ), (0 : ℝ)) (e5Covariate T t ω)) := by
      rw [nwDenomSum_def]
      exact Finset.sum_eq_single t (fun a _ ha ↦ hother a ha)
        (fun hnot ↦ (hnot (Finset.mem_univ t)).elim)
    rw [nwCondMeasure_of_pos isSymmetricTimeKernel_tentTimeKernel.nonneg
      isTypeIISpaceKernel_linearTypeIIKernel.nonneg _ (hden_eq ▸ hterm_pos)]
    have hwt : nwWeight tentTimeKernel linearTypeIIKernel h
        (fun a ↦ e5Covariate T a ω) (rescaledTime T t) (0, 0) t = 1 := by
      rw [nwWeight_def, hden_eq, div_self hterm_pos.ne']
    have hwo : ∀ a : Fin T, a ≠ t → nwWeight tentTimeKernel linearTypeIIKernel h
        (fun a ↦ e5Covariate T a ω) (rescaledTime T t) (0, 0) a = 0 := fun a ha ↦ by
      rw [nwWeight_def, hother a ha, zero_div]
    rw [Finset.sum_eq_single t (fun a _ ha ↦ by rw [hwo a ha, ENNReal.ofReal_zero, zero_smul])
      (fun hnot ↦ (hnot (Finset.mem_univ t)).elim), hwt, ENNReal.ofReal_one, one_smul]
  have hsq_int : Integrable (fun ω ↦ (wassersteinDistOne
      (nwCondMeasure tentTimeKernel linearTypeIIKernel h
        (fun a ↦ e5Covariate T a ω) (fun a ↦ e5Response T a ω) (rescaledTime T t) (0, 0))
      (e5CondKernel T t (0, 0))) ^ 2) (e5RowMeasure T) :=
    (memLp_two_iff_integrable_sq hmem.aestronglyMeasurable).mp hmem
  have hlint_lt_top : (∫⁻ ω, ENNReal.ofReal ((wassersteinDistOne
      (nwCondMeasure tentTimeKernel linearTypeIIKernel h
        (fun a ↦ e5Covariate T a ω) (fun a ↦ e5Response T a ω) (rescaledTime T t) (0, 0))
      (e5CondKernel T t (0, 0))) ^ 2) ∂(e5RowMeasure T)) < ∞ := by
    have hfin := hsq_int.hasFiniteIntegral
    rw [HasFiniteIntegral] at hfin
    refine lt_of_le_of_lt (lintegral_mono fun ω ↦ ?_) hfin
    rw [Real.eNorm_eq_ofReal (sq_nonneg _)]
  let g_tail : ℝ → ℝ≥0∞ := fun z ↦ if 10 ≤ z then ENNReal.ofReal ((z - 10) ^ 2) else 0
  have hg_meas : Measurable g_tail :=
    Measurable.ite measurableSet_Ici
      (ENNReal.measurable_ofReal.comp ((measurable_id.sub_const 10).pow_const 2)) measurable_const
  have hprod_ge : e5RowMeasure T (Set.univ.pi S_x) * (∫⁻ z, g_tail z ∂e5ParetoLaw) ≤
      ∫⁻ ω, ENNReal.ofReal ((wassersteinDistOne
        (nwCondMeasure tentTimeKernel linearTypeIIKernel h
          (fun a ↦ e5Covariate T a ω) (fun a ↦ e5Response T a ω) (rescaledTime T t) (0, 0))
        (e5CondKernel T t (0, 0))) ^ 2) ∂(e5RowMeasure T) := by
    have hset_eq : (∫⁻ ω in Set.univ.pi S_x, g_tail (e5Response T t ω) ∂(e5RowMeasure T)) =
        e5RowMeasure T (Set.univ.pi S_x) * (∫⁻ z, g_tail z ∂e5ParetoLaw) := by
      let S_rest : {i : Fin T // i ≠ t} → Set ((ℝ × ℝ) × ℝ) := fun _ ↦ B_out ×ˢ Set.univ
      have hmp_split := TauCeti.measurePreserving_piSplitAt
        (fun _ : Fin T ↦ e5SingleMeasure) t
      have hpre_split : Set.univ.pi S_x = Equiv.piSplitAt t (fun _ : Fin T ↦ (ℝ × ℝ) × ℝ) ⁻¹'
          ((B_in ×ˢ Set.univ) ×ˢ Set.univ.pi S_rest) := by
        ext ω
        simp only [Set.mem_pi, Set.mem_univ, forall_true_left, Set.mem_preimage, Set.mem_prod,
          Equiv.piSplitAt_apply, S_x, S_rest]
        constructor
        · intro hω
          refine ⟨by simpa using hω t, fun j ↦ by simpa [j.2] using hω j.1⟩
        · rintro ⟨ht, hrest⟩ a
          by_cases hat : a = t
          · subst hat; simpa using ht
          · simpa [hat] using hrest ⟨a, hat⟩
      have hmeas_rest : MeasurableSet (Set.univ.pi S_rest) :=
        MeasurableSet.univ_pi fun _ ↦ hBout_meas.prod MeasurableSet.univ
      have hmeas_split : MeasurableSet ((B_in ×ˢ (Set.univ : Set ℝ)) ×ˢ Set.univ.pi S_rest) :=
        (hBin_meas.prod MeasurableSet.univ).prod hmeas_rest
      have hmeas_Sx : MeasurableSet (Set.univ.pi S_x) :=
        MeasurableSet.univ_pi fun a ↦ by
          dsimp [S_x]; split_ifs <;> [exact hBin_meas.prod MeasurableSet.univ;
            exact hBout_meas.prod MeasurableSet.univ]
      rw [← lintegral_indicator hmeas_Sx]
      let F_split : ((ℝ × ℝ) × ℝ) × (∀ _ : {i : Fin T // i ≠ t}, (ℝ × ℝ) × ℝ) → ℝ≥0∞ :=
        ((B_in ×ˢ (Set.univ : Set ℝ)) ×ˢ Set.univ.pi S_rest).indicator (fun q ↦ g_tail q.1.2)
      have hF_meas : Measurable F_split :=
        (hg_meas.comp (measurable_snd.comp measurable_fst)).indicator hmeas_split
      have hcomp_eq : (Set.univ.pi S_x).indicator (fun ω ↦ g_tail (e5Response T t ω)) =
          fun ω ↦ F_split (Equiv.piSplitAt t (fun _ : Fin T ↦ (ℝ × ℝ) × ℝ) ω) := by
        ext ω
        by_cases hmem_sx : ω ∈ Set.univ.pi S_x
        · have hmem_im : Equiv.piSplitAt t (fun _ : Fin T ↦ (ℝ × ℝ) × ℝ) ω ∈
              (B_in ×ˢ (Set.univ : Set ℝ)) ×ˢ Set.univ.pi S_rest := by
            rwa [hpre_split] at hmem_sx
          rw [Set.indicator_of_mem hmem_sx, show F_split _ = _ from Set.indicator_of_mem hmem_im _]
          rfl
        · have hmem_im : Equiv.piSplitAt t (fun _ : Fin T ↦ (ℝ × ℝ) × ℝ) ω ∉
              (B_in ×ˢ (Set.univ : Set ℝ)) ×ˢ Set.univ.pi S_rest := by
            rwa [hpre_split] at hmem_sx
          rw [Set.indicator_of_notMem hmem_sx,
            show F_split _ = 0 from Set.indicator_of_notMem hmem_im _]
      have hm1 : Measurable (fun a : ((ℝ × ℝ) × ℝ) × ({i : Fin T // i ≠ t} → (ℝ × ℝ) × ℝ) ↦
          g_tail a.1.2) := hg_meas.comp (measurable_snd.comp measurable_fst)
      have hm2 : Measurable (fun q : (ℝ × ℝ) × ℝ ↦ g_tail q.2) := hg_meas.comp measurable_snd
      rw [hcomp_eq, e5RowMeasure, ← lintegral_map hF_meas hmp_split.measurable, hmp_split.map_eq,
        lintegral_indicator hmeas_split, setLIntegral_prod _ hm1.aemeasurable]
      simp only [lintegral_const, Measure.restrict_apply_univ]
      have hSx_eq : (Measure.pi fun _ : Fin T ↦ e5SingleMeasure) (Set.univ.pi S_x) =
          (unitIntervalMeasure.prod unitIntervalMeasure) B_in *
            (Measure.pi fun _ : {i : Fin T // i ≠ t} ↦ e5SingleMeasure) (Set.univ.pi S_rest) := by
        rw [hpre_split, hmp_split.measure_preimage hmeas_split.nullMeasurableSet,
          Measure.prod_prod, e5SingleMeasure, Measure.prod_prod, measure_univ, mul_one]
      rw [hSx_eq, lintegral_mul_const _ hm2, e5SingleMeasure, setLIntegral_prod _ hm2.aemeasurable]
      simp only [Measure.restrict_univ, lintegral_const, Measure.restrict_apply_univ]
      ring
    rw [← hset_eq]
    refine (setLIntegral_le_lintegral (Set.univ.pi S_x) _).trans' ?_
    refine setLIntegral_mono' (MeasurableSet.univ_pi fun a ↦ by
      dsimp [S_x]; split_ifs <;> [exact hBin_meas.prod MeasurableSet.univ;
        exact hBout_meas.prod MeasurableSet.univ]) fun ω hω ↦ ?_
    rw [hnw_dirac ω hω]
    simp only [e5CondKernel, Kernel.const_apply, g_tail]
    split_ifs with hz
    · exact ENNReal.ofReal_le_ofReal (sq_le_sq'
        (by linarith [wassersteinDistOne_nonneg (Measure.dirac (e5Response T t ω)) e5ParetoLaw])
        (wassersteinDistOne_dirac_ge_sub_ten _ hz))
    · exact zero_le
  have hgtail_top : ∫⁻ z, g_tail z ∂e5ParetoLaw = ∞ := by
    by_contra hlt
    have hfin_tail : (∫⁻ z, g_tail z ∂e5ParetoLaw) < ∞ := lt_top_iff_ne_top.mpr hlt
    have hint_sq_p : Integrable (fun x : ℝ ↦ x ^ 2) (paretoMeasure 1 (10 / 9)) := by
      have hm10 : Measurable (fun z : ℝ ↦ z - 10) := measurable_id.sub_const 10
      have hpre_g : (∫⁻ x, g_tail (x - 10) ∂paretoMeasure 1 (10 / 9)) < ∞ := by
        rw [e5ParetoLaw_def, lintegral_map hg_meas hm10] at hfin_tail
        exact hfin_tail
      refine ⟨(measurable_id.pow_const 2).aestronglyMeasurable, ?_⟩
      rw [HasFiniteIntegral]
      have hpareto_ae : ∀ᵐ x ∂paretoMeasure 1 (10 / 9), 1 ≤ x := by
        have hnull : paretoMeasure 1 (10 / 9) (Set.Iio 1) = 0 := by
          rw [TauCeti.Probability.paretoMeasure_eq_withDensity_ofReal,
            withDensity_apply _ measurableSet_Iio]
          refine setLIntegral_eq_zero measurableSet_Iio fun x hx ↦ ?_
          simp [paretoPDFReal, not_le.mpr hx.out]
        rw [ae_iff]
        convert hnull using 2
        ext x; simp [Set.mem_Iio]
      have hmg10 : Measurable (fun a : ℝ ↦ g_tail (a - 10)) := hg_meas.comp hm10
      have hdom_ae : ∀ᵐ x ∂paretoMeasure 1 (10 / 9),
          ‖x ^ 2‖ₑ ≤ ENNReal.ofReal 800 + ENNReal.ofReal 2 * g_tail (x - 10) := by
        refine hpareto_ae.mono fun x hx ↦ ?_
        rw [Real.eNorm_eq_ofReal (sq_nonneg x)]
        by_cases hx20 : 20 ≤ x
        · have hx10 : 10 ≤ x - 10 := by linarith
          simp only [g_tail, hx10, ↓reduceIte]
          rw [← ENNReal.ofReal_mul (by norm_num),
            ← ENNReal.ofReal_add (by norm_num) (by positivity)]
          exact ENNReal.ofReal_le_ofReal (by nlinarith [sq_nonneg (x - 40)])
        · push Not at hx20
          exact le_trans (ENNReal.ofReal_le_ofReal (by nlinarith)) le_self_add
      refine lt_of_le_of_lt (lintegral_mono_ae hdom_ae) ?_
      rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
        lintegral_const_mul _ hmg10]
      exact ENNReal.add_lt_top.mpr ⟨ENNReal.ofReal_lt_top,
        ENNReal.mul_lt_top ENNReal.ofReal_lt_top hpre_g⟩
    exact TauCeti.Probability.not_integrable_sq_paretoMeasure zero_lt_one
      (by norm_num : (0 : ℝ) < 10 / 9) (by norm_num : (10 / 9 : ℝ) ≤ 2) hint_sq_p
  rw [hgtail_top, ENNReal.mul_top hSx_pos.ne'] at hprod_ge
  exact not_lt_of_ge hprod_ge hlint_lt_top

/-- Under the heavy-tailed centered Pareto`(1, 10 / 9)` model with `φ(h) = h ^ 2` and
`h(T) = (T + 2) ^ (-1 / 8)`, the expected `1`-Wasserstein error is bounded below by
`(9 / 2) * (2 * T) ^ (-1 / 10)` eventually, strictly exceeding any constant multiple of
`1 / (√T * h(T) * h(T)²) + h(T) ~ T ^ (-1 / 8)`. -/
theorem not_eventually_expected_wassersteinDistOne_le_rate_e5 :
    (∀ᶠ T in atTop, ∀ t : Fin T,
      (9 / 2 : ℝ) * (2 * (T : ℝ)) ^ (-(1 / 10 : ℝ)) ≤
        ∫ ω, wassersteinDistOne
          (nwCondMeasure tentTimeKernel linearTypeIIKernel (e5Bandwidth T)
            (fun a ↦ e5Covariate T a ω) (fun a ↦ e5Response T a ω) (rescaledTime T t) (0, 0))
          (e5CondKernel T t (0, 0)) ∂(e5RowMeasure T)) ∧
    ¬ ∃ C : ℝ, ∀ᶠ T in atTop, ∀ t : Fin T,
      ∫ ω, wassersteinDistOne
        (nwCondMeasure tentTimeKernel linearTypeIIKernel (e5Bandwidth T)
          (fun a ↦ e5Covariate T a ω) (fun a ↦ e5Response T a ω) (rescaledTime T t) (0, 0))
        (e5CondKernel T t (0, 0)) ∂(e5RowMeasure T) ≤
      C * (1 / (√(T : ℝ) * e5Bandwidth T * (e5Bandwidth T) ^ 2) + e5Bandwidth T) := by
  have : IsProbabilityMeasure (paretoMeasure 1 (10 / 9)) := isProb_pareto109
  have : IsProbabilityMeasure e5ParetoLaw := isProb_e5ParetoLaw
  have : IsProbabilityMeasure e5SingleMeasure := isProb_e5SingleMeasure
  have hlb : ∀ᶠ T in atTop, ∀ t : Fin T,
      (9 / 2 : ℝ) * (2 * (T : ℝ)) ^ (-(1 / 10 : ℝ)) ≤
        ∫ ω, wassersteinDistOne
          (nwCondMeasure tentTimeKernel linearTypeIIKernel (e5Bandwidth T)
            (fun a ↦ e5Covariate T a ω) (fun a ↦ e5Response T a ω) (rescaledTime T t) (0, 0))
          (e5CondKernel T t (0, 0)) ∂(e5RowMeasure T) := by
    filter_upwards [eventually_ge_atTop 10] with T hT10 t
    have hT_pos : (0 : ℝ) < (T : ℝ) := by positivity
    set M : ℝ := (2 * (T : ℝ)) ^ (9 / 10 : ℝ)
    have h2T_ge20 : (20 : ℝ) ≤ 2 * (T : ℝ) := by
      have : (10 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT10
      linarith
    have hM_ge10 : 10 ≤ M := by
      have h10 : (10 : ℝ) ^ (10 / 9 : ℝ) ≤ 2 * (T : ℝ) := by
        have h1 : (10 : ℝ) ^ (10 / 9 : ℝ) ≤ 20 := by
          rw [← Real.rpow_le_rpow_iff (by positivity) (by positivity) (by norm_num : (0 : ℝ) < 9),
            ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 10)]
          norm_num
        linarith
      calc (10 : ℝ) = ((10 : ℝ) ^ (10 / 9 : ℝ)) ^ (9 / 10 : ℝ) := by
            rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 10)]; norm_num
        _ ≤ (2 * (T : ℝ)) ^ (9 / 10 : ℝ) :=
            Real.rpow_le_rpow (by positivity) h10 (by norm_num)
    have hM_ge1 : 1 ≤ M := by linarith
    have hM_pow : M ^ (-(10 / 9 : ℝ)) = 1 / (2 * (T : ℝ)) := by
      dsimp [M]
      rw [← Real.rpow_mul (by positivity), show (9 / 10 : ℝ) * -(10 / 9 : ℝ) = -1 by norm_num,
        Real.rpow_neg_one, one_div]
    have hM_tail : M ^ (-(1 / 9 : ℝ)) = (2 * (T : ℝ)) ^ (-(1 / 10 : ℝ)) := by
      dsimp [M]
      rw [← Real.rpow_mul (by positivity)]; norm_num
    let E : Set (Fin T → (ℝ × ℝ) × ℝ) :=
      Set.univ.pi fun _ : Fin T ↦ Set.univ ×ˢ Set.Iic (M - 10)
    have hE_meas : MeasurableSet E :=
      MeasurableSet.univ_pi fun _ ↦ MeasurableSet.univ.prod measurableSet_Iic
    have hE_prob : (1 / 2 : ℝ) ≤ (e5RowMeasure T).real E := by
      have hcompl_sub : Eᶜ ⊆ ⋃ a : Fin T, e5Response T a ⁻¹' Set.Ioi (M - 10) := by
        intro ω hω
        simp only [E, Set.mem_compl_iff, Set.mem_pi, Set.mem_univ, forall_true_left, Set.mem_prod,
          true_and, Set.mem_Iic, not_forall, not_le] at hω
        rcases hω with ⟨a, ha⟩
        exact Set.mem_iUnion.mpr ⟨a, ha⟩
      have htail_each : ∀ a : Fin T,
          (e5RowMeasure T).real (e5Response T a ⁻¹' Set.Ioi (M - 10)) = 1 / (2 * (T : ℝ)) := by
        intro a
        have hmY : Measurable (e5Response T a) := measurable_snd.comp (measurable_pi_apply a)
        rw [Measure.real, ← Measure.map_apply hmY measurableSet_Ioi, map_e5Response T a,
          ← Set.compl_Iic, prob_compl_eq_one_sub measurableSet_Iic,
          ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top, ENNReal.toReal_one,
          ← Measure.real, ← cdf_eq_real, cdf_e5ParetoLaw (M - 10)]
        have hnot : ¬ (M - 10 < -9) := by linarith
        rw [ite_eq_right_iff.mpr fun h ↦ (hnot h).elim, sub_sub_cancel, sub_add_cancel,
          one_div, Real.inv_rpow (by linarith), ← Real.rpow_neg (by linarith), hM_pow]
      have hcompl_le : (e5RowMeasure T).real Eᶜ ≤ 1 / 2 := by
        calc (e5RowMeasure T).real Eᶜ
            ≤ (e5RowMeasure T).real (⋃ a : Fin T, e5Response T a ⁻¹' Set.Ioi (M - 10)) :=
              measureReal_mono hcompl_sub
          _ ≤ ∑ a : Fin T, (e5RowMeasure T).real (e5Response T a ⁻¹' Set.Ioi (M - 10)) :=
              measureReal_iUnion_fintype_le _
          _ = ∑ _ : Fin T, (1 / (2 * (T : ℝ))) := Finset.sum_congr rfl fun a _ ↦ htail_each a
          _ = (T : ℝ) * (1 / (2 * (T : ℝ))) := by simp
          _ = 1 / 2 := by field_simp
      rw [probReal_compl_eq_one_sub hE_meas] at hcompl_le
      linarith
    let fW : (Fin T → (ℝ × ℝ) × ℝ) → ℝ := fun ω ↦ wassersteinDistOne
      (nwCondMeasure tentTimeKernel linearTypeIIKernel (e5Bandwidth T)
        (fun a ↦ e5Covariate T a ω) (fun a ↦ e5Response T a ω) (rescaledTime T t) (0, 0))
      (e5CondKernel T t (0, 0))
    have hfW_meas : Measurable fW := by
      have hK2 : Measurable linearTypeIIKernel := isTypeIISpaceKernel_linearTypeIIKernel.measurable
      have hden_m : Measurable (fun ω : Fin T → (ℝ × ℝ) × ℝ ↦
          nwDenomSum tentTimeKernel linearTypeIIKernel (e5Bandwidth T)
            (fun a ↦ e5Covariate T a ω) (rescaledTime T t) (0, 0)) := by
        refine Finset.measurable_sum Finset.univ fun a _ ↦ measurable_const.mul ?_
        exact hK2.comp (((continuous_const.dist continuous_id).measurable.comp
          (measurable_fst.comp (measurable_pi_apply a))).div_const _)
      have hjoint : Measurable (fun p : (Fin T → (ℝ × ℝ) × ℝ) × ℝ ↦
          ‖cdf (nwCondMeasure tentTimeKernel linearTypeIIKernel (e5Bandwidth T)
            (fun a ↦ e5Covariate T a p.1) (fun a ↦ e5Response T a p.1)
            (rescaledTime T t) (0, 0)) p.2 - cdf e5ParetoLaw p.2‖ₑ) := by
        have hcdf_eq : (fun p : (Fin T → (ℝ × ℝ) × ℝ) × ℝ ↦
            cdf (nwCondMeasure tentTimeKernel linearTypeIIKernel (e5Bandwidth T)
              (fun a ↦ e5Covariate T a p.1) (fun a ↦ e5Response T a p.1)
              (rescaledTime T t) (0, 0)) p.2) =
            fun p ↦ if 0 < nwDenomSum tentTimeKernel linearTypeIIKernel (e5Bandwidth T)
              (fun a ↦ e5Covariate T a p.1) (rescaledTime T t) (0, 0) then
              nwCdfSum tentTimeKernel linearTypeIIKernel (e5Bandwidth T)
                (fun a ↦ e5Covariate T a p.1) (fun a ↦ e5Response T a p.1)
                (rescaledTime T t) (0, 0) p.2
            else if (0 : ℝ) ≤ p.2 then 1 else 0 := by
          ext ⟨ω, y⟩
          by_cases hpos : 0 < nwDenomSum tentTimeKernel linearTypeIIKernel (e5Bandwidth T)
              (fun a ↦ e5Covariate T a ω) (rescaledTime T t) (0, 0)
          · simp only [hpos, ↓reduceIte]
            exact cdf_nwCondMeasure_eq_nwCdfSum isSymmetricTimeKernel_tentTimeKernel.nonneg
              isTypeIISpaceKernel_linearTypeIIKernel.nonneg _ hpos y
          · simp only [hpos, ↓reduceIte]
            rw [nwCondMeasure_of_nonpos _ _ _ _ _ _ _ (not_lt.mp hpos), cdf_eq_real, Measure.real,
              Measure.dirac_apply' _ measurableSet_Iic]
            by_cases hy0 : (0 : ℝ) ≤ y <;> simp [hy0]
        have hcdf_nw_m : Measurable (fun p : (Fin T → (ℝ × ℝ) × ℝ) × ℝ ↦
            cdf (nwCondMeasure tentTimeKernel linearTypeIIKernel (e5Bandwidth T)
              (fun a ↦ e5Covariate T a p.1) (fun a ↦ e5Response T a p.1)
              (rescaledTime T t) (0, 0)) p.2) := by
          rw [hcdf_eq]
          refine Measurable.ite (measurableSet_lt measurable_const (hden_m.comp measurable_fst)) ?_
            (Measurable.ite (measurableSet_le measurable_const measurable_snd)
              measurable_const measurable_const)
          refine Finset.measurable_sum Finset.univ fun a _ ↦ ?_
          have hwt_m : Measurable (fun p : (Fin T → (ℝ × ℝ) × ℝ) × ℝ ↦
              nwWeight tentTimeKernel linearTypeIIKernel (e5Bandwidth T)
                (fun a ↦ e5Covariate T a p.1) (rescaledTime T t) (0, 0) a) :=
            (measurable_const.mul (hK2.comp (((continuous_const.dist continuous_id).measurable.comp
              (measurable_fst.comp (measurable_pi_apply a))).div_const _)) |>.div hden_m).comp
              measurable_fst
          have hind_m : Measurable (fun p : (Fin T → (ℝ × ℝ) × ℝ) × ℝ ↦
              if e5Response T a p.1 ≤ p.2 then (1 : ℝ) else 0) := by
            have hmYa : Measurable (fun p : (Fin T → (ℝ × ℝ) × ℝ) × ℝ ↦ e5Response T a p.1) := by
              change Measurable (fun p : (Fin T → (ℝ × ℝ) × ℝ) × ℝ ↦ (p.1 a).2)
              exact measurable_snd.comp ((measurable_pi_apply a).comp measurable_fst)
            exact Measurable.ite (measurableSet_le hmYa measurable_snd)
              measurable_const measurable_const
          exact hwt_m.mul hind_m
        have hcdf_p_m : Measurable (fun p : (Fin T → (ℝ × ℝ) × ℝ) × ℝ ↦
            cdf e5ParetoLaw p.2) := (monotone_cdf e5ParetoLaw).measurable.comp measurable_snd
        exact (hcdf_nw_m.sub hcdf_p_m).eNorm
      have hfW_eq : fW = fun ω ↦ (∫⁻ y : ℝ,
          ‖cdf (nwCondMeasure tentTimeKernel linearTypeIIKernel (e5Bandwidth T)
            (fun a ↦ e5Covariate T a ω) (fun a ↦ e5Response T a ω)
            (rescaledTime T t) (0, 0)) y - cdf e5ParetoLaw y‖ₑ).toReal := by
        ext ω
        simp only [fW, e5CondKernel, Kernel.const_apply, wassersteinDistOne_def,
          TauCeti.wassersteinEDist_one_eq_lintegral_enorm_cdf_sub]
      rw [hfW_eq]
      exact ENNReal.measurable_toReal.comp (hjoint.lintegral_prod_right')
    have hfW_int : Integrable fW (e5RowMeasure T) := by
      have hdom_int : Integrable (fun ω : Fin T → (ℝ × ℝ) × ℝ ↦
          2 * (10 + ∑ a : Fin T, |e5Response T a ω|) + 9) (e5RowMeasure T) := by
        have hsum_int : Integrable (fun ω : Fin T → (ℝ × ℝ) × ℝ ↦
            ∑ a : Fin T, |e5Response T a ω|) (e5RowMeasure T) :=
          integrable_finsetSum Finset.univ fun a _ ↦
            ((isAdditiveRegression_e5 T).integrable_Y a).abs
        exact (((integrable_const 10).add hsum_int).const_mul 2).add (integrable_const 9)
      refine hdom_int.mono' hfW_meas.aestronglyMeasurable (Eventually.of_forall fun ω ↦ ?_)
      rw [Real.norm_of_nonneg (wassersteinDistOne_nonneg _ _)]
      let B : ℝ := 10 + ∑ a : Fin T, |e5Response T a ω|
      have hB10 : 10 ≤ B := by
        dsimp [B]; linarith [Finset.sum_nonneg fun a (_ : a ∈ Finset.univ) ↦
          abs_nonneg (e5Response T a ω)]
      have hY_le : ∀ a : Fin T, |e5Response T a ω| ≤ B := fun a ↦
        (Finset.single_le_sum (f := fun b : Fin T ↦ |e5Response T b ω|)
          (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ a)).trans (by dsimp [B]; linarith)
      have hsupp : (nwCondMeasure tentTimeKernel linearTypeIIKernel (e5Bandwidth T)
          (fun a ↦ e5Covariate T a ω) (fun a ↦ e5Response T a ω) (rescaledTime T t) (0, 0))
          (Set.Icc (-B) B) = 1 :=
        nwCondMeasure_Icc_eq_one _ _ _ _ (by linarith) hY_le _ _
      simpa only [fW, e5CondKernel, Kernel.const_apply] using
        wassersteinDistOne_le_of_support_Icc_e5 hB10 hsupp
    have hfW_ge_on_E : ∀ ω ∈ E, 9 * (2 * (T : ℝ)) ^ (-(1 / 10 : ℝ)) ≤ fW ω := by
      intro ω hω
      let νω : Measure ℝ := nwCondMeasure tentTimeKernel linearTypeIIKernel (e5Bandwidth T)
        (fun a ↦ e5Covariate T a ω) (fun a ↦ e5Response T a ω) (rescaledTime T t) (0, 0)
      have hcdf_one : ∀ y ∈ Set.Ioi (M - 10), cdf νω y = 1 := fun y hy ↦ by
        have hY_le : ∀ a : Fin T, e5Response T a ω ≤ y := fun a ↦
          ((hω a (Set.mem_univ a)).2 : e5Response T a ω ≤ M - 10).trans hy.out.le
        have h0_le : (0 : ℝ) ≤ y := (by linarith : (0 : ℝ) ≤ M - 10).trans hy.out.le
        by_cases hpos : 0 < nwDenomSum tentTimeKernel linearTypeIIKernel (e5Bandwidth T)
            (fun a ↦ e5Covariate T a ω) (rescaledTime T t) (0, 0)
        · have hcdf_sum := cdf_nwCondMeasure_eq_nwCdfSum
            isSymmetricTimeKernel_tentTimeKernel.nonneg
            isTypeIISpaceKernel_linearTypeIIKernel.nonneg (fun a ↦ e5Response T a ω) hpos y
          rw [hcdf_sum]
          change (∑ a : Fin T, nwWeight tentTimeKernel linearTypeIIKernel (e5Bandwidth T)
            (fun a ↦ e5Covariate T a ω) (rescaledTime T t) (0, 0) a *
            (if e5Response T a ω ≤ y then (1 : ℝ) else 0)) = 1
          have heq : ∑ a : Fin T, nwWeight tentTimeKernel linearTypeIIKernel (e5Bandwidth T)
                (fun a ↦ e5Covariate T a ω) (rescaledTime T t) (0, 0) a *
                (if e5Response T a ω ≤ y then (1 : ℝ) else 0) =
              ∑ a : Fin T, nwWeight tentTimeKernel linearTypeIIKernel (e5Bandwidth T)
                (fun a ↦ e5Covariate T a ω) (rescaledTime T t) (0, 0) a :=
            Finset.sum_congr rfl fun a _ ↦ by simp [hY_le a]
          rw [heq, sum_nwWeight_eq_one hpos.ne']
        · rw [show νω = Measure.dirac 0 from
              nwCondMeasure_of_nonpos _ _ _ _ _ _ _ (not_lt.mp hpos),
            cdf_eq_real, Measure.real, Measure.dirac_apply' _ measurableSet_Iic]
          simp [h0_le]
      have htail_eq : Set.EqOn (fun y : ℝ ↦ |cdf νω y - cdf e5ParetoLaw y|)
          (fun y : ℝ ↦ 1 - cdf e5ParetoLaw y) (Set.Ioi (M - 10)) := fun y hy ↦ by
        dsimp only
        rw [hcdf_one y hy, abs_of_nonneg (sub_nonneg.mpr (cdf_le_one e5ParetoLaw y))]
      let B : ℝ := 10 + ∑ a : Fin T, |e5Response T a ω|
      have hB10 : 10 ≤ B := by
        dsimp [B]; linarith [Finset.sum_nonneg fun a (_ : a ∈ Finset.univ) ↦
          abs_nonneg (e5Response T a ω)]
      have hY_le : ∀ a : Fin T, |e5Response T a ω| ≤ B := fun a ↦
        (Finset.single_le_sum (f := fun b : Fin T ↦ |e5Response T b ω|)
          (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ a)).trans (by dsimp [B]; linarith)
      have hsupp_νω : νω (Set.Icc (-B) B) = 1 :=
        nwCondMeasure_Icc_eq_one tentTimeKernel linearTypeIIKernel (e5Bandwidth T)
          (fun a ↦ e5Covariate T a ω) (by linarith) hY_le (rescaledTime T t) (0, 0)
      have hint_νω := integrable_abs_cdf_sub_e5ParetoLaw_of_support_Icc hB10 hsupp_νω
      change 9 * (2 * (T : ℝ)) ^ (-(1 / 10 : ℝ)) ≤ wassersteinDistOne νω e5ParetoLaw
      rw [wassersteinDistOne_eq_integral_cdf_sub hint_νω, ← hM_tail,
        ← integral_Ioi_pareto_tail hM_ge1, ← setIntegral_congr_fun measurableSet_Ioi htail_eq]
      exact setIntegral_le_integral hint_νω (Eventually.of_forall fun _ ↦ abs_nonneg _)
    have hset_le : (9 / 2 : ℝ) * (2 * (T : ℝ)) ^ (-(1 / 10 : ℝ)) ≤
        ∫ ω in E, fW ω ∂(e5RowMeasure T) := by
      have hconst_le : ∫ _ in E, (9 * (2 * (T : ℝ)) ^ (-(1 / 10 : ℝ))) ∂(e5RowMeasure T) ≤
          ∫ ω in E, fW ω ∂(e5RowMeasure T) :=
        setIntegral_mono_on (integrableOn_const (measure_ne_top _ _)) hfW_int.integrableOn
          hE_meas hfW_ge_on_E
      rw [setIntegral_const, smul_eq_mul] at hconst_le
      have hmul : (9 / 2 : ℝ) * (2 * (T : ℝ)) ^ (-(1 / 10 : ℝ)) ≤
          (e5RowMeasure T).real E * (9 * (2 * (T : ℝ)) ^ (-(1 / 10 : ℝ))) := by
        nlinarith [Real.rpow_pos_of_pos (by positivity : (0 : ℝ) < 2 * (T : ℝ)) (-(1 / 10 : ℝ))]
      exact hmul.trans hconst_le
    exact hset_le.trans (setIntegral_le_integral hfW_int
      (Eventually.of_forall fun _ ↦ wassersteinDistOne_nonneg _ _))
  refine ⟨hlb, ?_⟩
  rintro ⟨C, hC⟩
  have hdiv : Tendsto (fun T : ℕ ↦ ((T + 1 : ℕ) : ℝ) ^ (1 / 40 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 40)).comp
      (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
  let B : ℝ := 4 * max C 1 + 1
  obtain ⟨T, ⟨⟨⟨hT10, hlbT⟩, hCT⟩, hdivT⟩⟩ :=
    ((eventually_ge_atTop 10).and ((tendsto_add_atTop_nat 1).eventually hlb)
      |>.and ((tendsto_add_atTop_nat 1).eventually hC)
      |>.and (hdiv.eventually_gt_atTop B)).exists
  set N : ℕ := T + 1
  have hN_ge10 : (10 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 10 ≤ N)
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  let t0 : Fin N := ⟨0, Nat.succ_pos T⟩
  have h1 := hlbT t0
  have h2 := hCT t0
  have hrate_le : 1 / (√(N : ℝ) * e5Bandwidth N * (e5Bandwidth N) ^ 2) + e5Bandwidth N ≤
      3 * (N : ℝ) ^ (-(1 / 8 : ℝ)) := by
    set M : ℝ := (N : ℝ) + 2
    have hM_pos : 0 < M := by positivity
    have hM_geN : (N : ℝ) ≤ M := by dsimp [M]; linarith
    have hM_le2N : M ≤ 2 * (N : ℝ) := by dsimp [M]; linarith
    have hbw_le : e5Bandwidth N ≤ (N : ℝ) ^ (-(1 / 8 : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos hN_pos hM_geN (by norm_num)
    have hden_ge : (1 / 2 : ℝ) * (N : ℝ) ^ (1 / 8 : ℝ) ≤
        √(N : ℝ) * e5Bandwidth N * (e5Bandwidth N) ^ 2 := by
      have hbw3 : (1 / 2 : ℝ) * (N : ℝ) ^ (-(3 / 8 : ℝ)) ≤
          e5Bandwidth N * (e5Bandwidth N) ^ 2 := by
        have h2pow : (2 : ℝ) ^ (-(3 / 8 : ℝ)) ≥ 1 / 2 := by
          calc (1 / 2 : ℝ) = (2 : ℝ) ^ (-1 : ℝ) := by norm_num
            _ ≤ (2 : ℝ) ^ (-(3 / 8 : ℝ)) :=
                Real.rpow_le_rpow_of_exponent_le one_le_two (by norm_num)
        calc (1 / 2 : ℝ) * (N : ℝ) ^ (-(3 / 8 : ℝ))
            ≤ (2 : ℝ) ^ (-(3 / 8 : ℝ)) * (N : ℝ) ^ (-(3 / 8 : ℝ)) :=
              mul_le_mul_of_nonneg_right h2pow (by positivity)
          _ = (2 * (N : ℝ)) ^ (-(3 / 8 : ℝ)) := (Real.mul_rpow zero_le_two hN_pos.le).symm
          _ ≤ M ^ (-(3 / 8 : ℝ)) := Real.rpow_le_rpow_of_nonpos hM_pos hM_le2N (by norm_num)
          _ = e5Bandwidth N * (e5Bandwidth N) ^ 2 := by
              change M ^ (-(3 / 8 : ℝ)) = M ^ (-(1 / 8 : ℝ)) * (M ^ (-(1 / 8 : ℝ))) ^ 2
              rw [sq, ← Real.rpow_add hM_pos, ← Real.rpow_add hM_pos]; norm_num
      calc (1 / 2 : ℝ) * (N : ℝ) ^ (1 / 8 : ℝ)
          = (N : ℝ) ^ (1 / 2 : ℝ) * ((1 / 2 : ℝ) * (N : ℝ) ^ (-(3 / 8 : ℝ))) := by
              rw [mul_left_comm, ← Real.rpow_add hN_pos]; norm_num
        _ ≤ √(N : ℝ) * (e5Bandwidth N * (e5Bandwidth N) ^ 2) := by
              rw [Real.sqrt_eq_rpow]
              exact mul_le_mul_of_nonneg_left hbw3 (by positivity)
        _ = √(N : ℝ) * e5Bandwidth N * (e5Bandwidth N) ^ 2 := by ring
    have hinv_le : 1 / (√(N : ℝ) * e5Bandwidth N * (e5Bandwidth N) ^ 2) ≤
        2 * (N : ℝ) ^ (-(1 / 8 : ℝ)) := by
      calc 1 / (√(N : ℝ) * e5Bandwidth N * (e5Bandwidth N) ^ 2)
          ≤ 1 / ((1 / 2 : ℝ) * (N : ℝ) ^ (1 / 8 : ℝ)) :=
            div_le_div_of_nonneg_left zero_le_one (by positivity) hden_ge
        _ = 2 * (N : ℝ) ^ (-(1 / 8 : ℝ)) := by
            rw [Real.rpow_neg hN_pos.le]; field_simp
    linarith
  have hlb_simple : 2 * (N : ℝ) ^ (-(1 / 10 : ℝ)) ≤
      (9 / 2 : ℝ) * (2 * (N : ℝ)) ^ (-(1 / 10 : ℝ)) := by
    have h2 : (1 / 2 : ℝ) ≤ (2 : ℝ) ^ (-(1 / 10 : ℝ)) := by
      calc (1 / 2 : ℝ) = (2 : ℝ) ^ (-1 : ℝ) := by norm_num
        _ ≤ (2 : ℝ) ^ (-(1 / 10 : ℝ)) := Real.rpow_le_rpow_of_exponent_le one_le_two (by norm_num)
    rw [Real.mul_rpow zero_le_two hN_pos.le]
    have hpow_pos : 0 < (N : ℝ) ^ (-(1 / 10 : ℝ)) := Real.rpow_pos_of_pos hN_pos _
    nlinarith
  have hub_simple : C * (1 / (√(N : ℝ) * e5Bandwidth N * (e5Bandwidth N) ^ 2) + e5Bandwidth N) ≤
      3 * max C 1 * (N : ℝ) ^ (-(1 / 8 : ℝ)) := by
    have hr_nn : 0 ≤ 1 / (√(N : ℝ) * e5Bandwidth N * (e5Bandwidth N) ^ 2) + e5Bandwidth N := by
      have : 0 < e5Bandwidth N := Real.rpow_pos_of_pos (by positivity) _
      positivity
    calc C * (1 / (√(N : ℝ) * e5Bandwidth N * (e5Bandwidth N) ^ 2) + e5Bandwidth N)
        ≤ max C 1 * (1 / (√(N : ℝ) * e5Bandwidth N * (e5Bandwidth N) ^ 2) + e5Bandwidth N) :=
          mul_le_mul_of_nonneg_right (le_max_left C 1) hr_nn
      _ ≤ max C 1 * (3 * (N : ℝ) ^ (-(1 / 8 : ℝ))) :=
          mul_le_mul_of_nonneg_left hrate_le (by positivity)
      _ = 3 * max C 1 * (N : ℝ) ^ (-(1 / 8 : ℝ)) := by ring
  have hcomb : 2 * (N : ℝ) ^ (-(1 / 10 : ℝ)) ≤ 3 * max C 1 * (N : ℝ) ^ (-(1 / 8 : ℝ)) :=
    hlb_simple.trans (h1.trans (h2.trans hub_simple))
  have hmul_pos := mul_le_mul_of_nonneg_right hcomb (Real.rpow_nonneg hN_pos.le (1 / 8 : ℝ))
  rw [mul_assoc, ← Real.rpow_add hN_pos, mul_assoc, ← Real.rpow_add hN_pos] at hmul_pos
  have hexp1 : -(1 / 10 : ℝ) + 1 / 8 = 1 / 40 := by norm_num
  have hexp2 : -(1 / 8 : ℝ) + 1 / 8 = 0 := by norm_num
  rw [hexp1, hexp2, Real.rpow_zero, mul_one] at hmul_pos
  have : 2 * (N : ℝ) ^ (1 / 40 : ℝ) > 2 * B := by linarith
  dsimp [B] at this
  linarith [le_max_right C 1]

/-- For every `τ₀ > 1` and `ξ < 1 / (2 * (1 + τ₀))`, the faster-shrinking polynomial bandwidth
`h(T) = (T + 2) ^ (-1 / (1 + τ₀))` satisfies `h(T) ≤ (T + 2) ^ (-ξ)` while violating
`IsRegularBandwidth h (fun u ↦ u ^ τ₀)` because `√T * h(T) * h(T)^τ₀` decays to `0`. -/
theorem not_isRegularBandwidth_fast_poly_of_isBigO {τ₀ ξ : ℝ} (hτ₀ : 1 < τ₀)
    (hξ_lt : ξ < 1 / (2 * (1 + τ₀))) :
    let h : ℕ → ℝ := fun T ↦ ((T : ℝ) + 2) ^ (-(1 / (1 + τ₀)))
    (∀ T : ℕ, h T ≤ ((T : ℝ) + 2) ^ (-ξ)) ∧ ¬ IsRegularBandwidth h (fun u : ℝ ↦ u ^ τ₀) := by
  intro h
  have h1τ : 0 < 1 + τ₀ := by linarith
  have hexp_le : -(1 / (1 + τ₀)) ≤ -ξ := by
    have hlt : ξ < 1 / (1 + τ₀) := by
      refine hξ_lt.trans ?_
      exact div_lt_div_of_pos_left zero_lt_one h1τ (by linarith)
    linarith
  refine ⟨fun T ↦ ?_, fun hb ↦ ?_⟩
  · have hge1 : (1 : ℝ) ≤ (T : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) T]
    exact Real.rpow_le_rpow_of_exponent_le hge1 hexp_le
  · have hle : ∀ T : ℕ, √(T : ℝ) * h T * (h T) ^ τ₀ ≤ ((T : ℝ) + 2) ^ (-(1 / 2 : ℝ)) := by
      intro T
      set M : ℝ := (T : ℝ) + 2
      have hM_pos : 0 < M := by positivity
      have hsqrt_le : √(T : ℝ) ≤ M ^ (1 / 2 : ℝ) := by
        rw [← Real.sqrt_eq_rpow]
        exact Real.sqrt_le_sqrt (by dsimp [M]; linarith)
      have hh_pow : h T * (h T) ^ τ₀ = M ^ (-1 : ℝ) := by
        dsimp [h]
        rw [← Real.rpow_mul hM_pos.le, ← Real.rpow_add hM_pos]
        congr 1; field_simp; ring
      calc √(T : ℝ) * h T * (h T) ^ τ₀
          = √(T : ℝ) * (h T * (h T) ^ τ₀) := by ring
        _ = √(T : ℝ) * M ^ (-1 : ℝ) := by rw [hh_pow]
        _ ≤ M ^ (1 / 2 : ℝ) * M ^ (-1 : ℝ) :=
              mul_le_mul_of_nonneg_right hsqrt_le (Real.rpow_nonneg hM_pos.le _)
        _ = M ^ (-(1 / 2 : ℝ)) := by rw [← Real.rpow_add hM_pos]; norm_num
    have hzero : Tendsto (fun T : ℕ ↦ ((T : ℝ) + 2) ^ (-(1 / 2 : ℝ))) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp
        (tendsto_atTop_add_const_right atTop 2 tendsto_natCast_atTop_atTop)
    obtain ⟨T, hlt1, hgt1⟩ := ((hzero.eventually (Iio_mem_nhds zero_lt_one)).and
      (hb.tendsto_rate_atTop.eventually_gt_atTop 1)).exists
    exact not_lt_of_ge ((hle T).trans hlt1.le) hgt1

end Papers.arxiv_2504_06453

end
