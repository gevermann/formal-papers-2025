module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Enrico Biffis, Cristina Di Girolami,
   Salvatore Federico, Fausto Gozzi, "High risk aversion Merton's problem without transversality
   conditions", arXiv:2508.02596, https://arxiv.org/abs/2508.02596. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2508_02596.Model

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Proportional Consumption–Investment Strategies and Transversality Failure

Formalizes constant-proportion feedback strategies `(c_t, π_t) = (c₀ X_t, π₀ X_t)` for the
infinite-horizon Merton problem (`arXiv:2508.02596`, Section 3):
1. Explicit geometric Brownian motion wealth process `proportionalWealth` and verification that it
   solves the controlled wealth SDE `\eqref{eqCSE}` (`proportionalWealth_isWealthProcess`).
2. Admissibility `(c, π) ∈ 𝒜(x)` for all `x ≥ 0`, `c₀ ≥ 0`, `π₀ ∈ ℝ`
   (`proportionalStrategy_isAdmissible`).
3. Closed-form evaluation of the CRRA disutility functional `-J(c₀ X)` (`proportionalDecayRate`,
   `proportionalStrategy_objectiveDisutility_of_neg`,
   `proportionalStrategy_objectiveDisutility_of_nonneg`), used both for the finiteness bound in
   Proposition 3.2 (`\label{VfinitaOm}`) and for evaluating the candidate optimal policy in
   Subsection 3.4.
4. Failure of the classical transversality condition `\eqref{stra}` in the high-risk-aversion
   regime `γ > 1` under the purely consuming proportional policy `c_t = α X_t`, `π_t ≡ 0` with
   `α > ρ / (γ - 1) + r` (Subsection 3.5, `\label{remTrCon}`).

## Main declarations

* `Papers.«arxiv-2508.02596».proportionalWealth`
* `Papers.«arxiv-2508.02596».proportionalWealth_isWealthProcess`
* `Papers.«arxiv-2508.02596».proportionalStrategy_isAdmissible`
* `Papers.«arxiv-2508.02596».proportionalDecayRate`
* `Papers.«arxiv-2508.02596».proportionalStrategy_objectiveDisutility_of_neg`
* `Papers.«arxiv-2508.02596».proportionalStrategy_objectiveDisutility_of_nonneg`
* `Papers.«arxiv-2508.02596».constConsumptionWealth`
* `Papers.«arxiv-2508.02596».constConsumptionWealth_tendsto_atBot`
* `Papers.«arxiv-2508.02596».transversality_fails_high_consumption`
* `Papers.«arxiv-2508.02596».exists_admissible_transversality_fails`

## Source correspondence

* `2025-07-31_FINAL2.tex` (`arXiv:2508.02596`):
  * Subsection 3.2 (`\label{subsec:finiteness}`, Proposition 3.2 `\label{VfinitaOm}`):
    proportional feedback wealth dynamics and closed-form CRRA expectation.
  * Subsection 3.4 (`\label{sub:ver}`, `\eqref{eqCLE}`, `\eqref{solCLE}`): closed-loop GBM
    trajectory and objective value.
  * Subsection 3.5 (`\label{remTrCon}`, `\eqref{stra}`): `constConsumptionWealth`,
    `constConsumptionWealth_tendsto_atBot`, `transversality_fails_high_consumption`, and
    `exists_admissible_transversality_fails`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set TauCeti TauCeti.Probability
open scoped NNReal ENNReal Topology

namespace Papers.arxiv_2508_02596

section PrivateHelpers

private lemma lintegral_nnvolume_exp_mul_of_neg {ν : ℝ} (hν : ν < 0) :
    (∫⁻ t : ℝ≥0, ENNReal.ofReal (Real.exp (ν * (t : ℝ))) ∂nnvolume) =
      ENNReal.ofReal ((-ν)⁻¹) := by
  have hneg : 0 < -ν := neg_pos.mpr hν
  have hderiv : ∀ x ∈ Ici (0 : ℝ), HasDerivAt (fun t : ℝ ↦ ν⁻¹ * Real.exp (ν * t))
      (Real.exp (ν * x)) x := fun x _ ↦ by
    have hd : HasDerivAt (fun t : ℝ ↦ Real.exp (ν * t)) (Real.exp (ν * x) * ν) x := by
      simpa [id_eq] using ((hasDerivAt_id x).const_mul ν).exp
    have hd' := hd.const_mul ν⁻¹
    convert hd' using 1
    field_simp [hν.ne]
  have htend : Tendsto (fun t : ℝ ↦ ν⁻¹ * Real.exp (ν * t)) atTop (𝓝 0) := by
    have h0 : Tendsto (fun t : ℝ ↦ Real.exp (ν * t)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (Filter.Tendsto.const_mul_atTop_of_neg hν tendsto_id)
    simpa using h0.const_mul ν⁻¹
  have hint_Ioi : IntegrableOn (fun x : ℝ ↦ Real.exp (ν * x)) (Ioi 0) volume :=
    integrableOn_Ioi_deriv_of_nonneg' hderiv (fun x _ ↦ (Real.exp_pos _).le) htend
  have hval : (∫ x in Ioi (0 : ℝ), Real.exp (ν * x)) = (-ν)⁻¹ := by
    rw [integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint_Ioi htend]
    simp [inv_neg]
  have hmap : Measure.map ((↑) : ℝ≥0 → ℝ) nnvolume = volume.restrict (Ici (0 : ℝ)) := by
    rw [nnvolume_def, NNReal.isClosedEmbedding_coe.measurableEmbedding.map_comap,
      NNReal.range_coe]
  have hmeas : Measurable (fun x : ℝ ↦ ENNReal.ofReal (Real.exp (ν * x))) :=
    (Real.measurable_exp.comp (measurable_const.mul measurable_id)).ennreal_ofReal
  have hcongr : (∫⁻ x in Ici (0 : ℝ), ENNReal.ofReal (Real.exp (ν * x))) =
      ∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (ν * x)) :=
    setLIntegral_congr Ioi_ae_eq_Ici.symm
  rw [← lintegral_map' hmeas.aemeasurable NNReal.continuous_coe.aemeasurable, hmap, hcongr,
    ← ofReal_integral_eq_lintegral_ofReal hint_Ioi (.of_forall fun _ ↦ (Real.exp_pos _).le), hval]

private lemma lintegral_nnvolume_exp_mul_of_nonneg {ν : ℝ} (hν : 0 ≤ ν) :
    (∫⁻ t : ℝ≥0, ENNReal.ofReal (Real.exp (ν * (t : ℝ))) ∂nnvolume) = ⊤ := by
  have hmap : Measure.map ((↑) : ℝ≥0 → ℝ) nnvolume = volume.restrict (Ici (0 : ℝ)) := by
    rw [nnvolume_def, NNReal.isClosedEmbedding_coe.measurableEmbedding.map_comap,
      NNReal.range_coe]
  have h1 : (∫⁻ _ : ℝ≥0, (1 : ℝ≥0∞) ∂nnvolume) = ⊤ := by
    rw [← lintegral_map' aemeasurable_const NNReal.continuous_coe.aemeasurable, hmap,
      setLIntegral_const, Real.volume_Ici, one_mul]
  have hge : (∫⁻ _ : ℝ≥0, (1 : ℝ≥0∞) ∂nnvolume) ≤
      ∫⁻ t : ℝ≥0, ENNReal.ofReal (Real.exp (ν * (t : ℝ))) ∂nnvolume :=
    lintegral_mono fun t ↦ by
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (Real.one_le_exp (mul_nonneg hν t.coe_nonneg))
  rwa [h1, top_le_iff] at hge

private lemma lintegral_Ioc_exp_mul_lt_top (R : ℝ≥0) (a : ℝ) :
    (∫⁻ t in Ioc 0 R, ENNReal.ofReal (Real.exp (a * (t : ℝ))) ∂nnvolume) < ⊤ := by
  let M : ℝ := Real.exp (|a| * (R : ℝ))
  have hle : (∫⁻ t in Ioc 0 R, ENNReal.ofReal (Real.exp (a * (t : ℝ))) ∂nnvolume) ≤
      ∫⁻ _ in Ioc 0 R, ENNReal.ofReal M ∂nnvolume := by
    refine setLIntegral_mono' measurableSet_Ioc fun t ht ↦ ENNReal.ofReal_le_ofReal ?_
    refine Real.exp_le_exp.mpr ?_
    calc a * (t : ℝ) ≤ |a| * (t : ℝ) :=
          mul_le_mul_of_nonneg_right (le_abs_self a) t.coe_nonneg
      _ ≤ |a| * (R : ℝ) :=
          mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr ht.2) (abs_nonneg a)
  refine hle.trans_lt ?_
  rw [setLIntegral_const, nnvolume_Ioc]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.coe_lt_top

end PrivateHelpers

/-! ### Proportional wealth dynamics and admissibility -/

section Proportional

variable {Ω : Type*}

/-- Wealth process `X_t` induced by the proportional feedback strategy
`(c_t, π_t) = (c₀ X_t, π₀ X_t)` starting from `X_0 = x`:
`X_t = x exp ((r + σ λ π₀ - c₀ - (σ π₀)^2 / 2) t + σ π₀ W_t)`. -/
def proportionalWealth (r σ lam x c₀ π₀ : ℝ) (W : ℝ≥0 → Ω → ℝ) : ℝ≥0 → Ω → ℝ :=
  TauCeti.Probability.geometricBrownianMotion x (r + σ * lam * π₀ - c₀) (σ * π₀) W

/-- Definitional unfolding of `proportionalWealth`. -/
theorem proportionalWealth_def (r σ lam x c₀ π₀ : ℝ) (W : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    proportionalWealth r σ lam x c₀ π₀ W t ω =
      TauCeti.Probability.geometricBrownianMotion x (r + σ * lam * π₀ - c₀) (σ * π₀) W t ω :=
  rfl

/-- Strict positivity of `proportionalWealth` when `0 < x`. -/
theorem proportionalWealth_pos {x : ℝ} (hx : 0 < x) (r σ lam c₀ π₀ : ℝ) (W : ℝ≥0 → Ω → ℝ)
    (t : ℝ≥0) (ω : Ω) :
    0 < proportionalWealth r σ lam x c₀ π₀ W t ω :=
  geometricBrownianMotion_pos hx _ _ W t ω

/-- Nonnegativity of `proportionalWealth` when `0 ≤ x`. -/
theorem proportionalWealth_nonneg {x : ℝ} (hx : 0 ≤ x) (r σ lam c₀ π₀ : ℝ) (W : ℝ≥0 → Ω → ℝ)
    (t : ℝ≥0) (ω : Ω) :
    0 ≤ proportionalWealth r σ lam x c₀ π₀ W t ω := by
  rw [proportionalWealth_def, geometricBrownianMotion_def]
  exact mul_nonneg hx (Real.exp_pos _).le

/-- Factorization of `proportionalWealth` into deterministic growth and an exponential
martingale. -/
theorem proportionalWealth_eq_mul_exponentialMartingale (r σ lam x c₀ π₀ : ℝ)
    (W : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    proportionalWealth r σ lam x c₀ π₀ W t ω =
      x * Real.exp ((r + σ * lam * π₀ - c₀) * (t : ℝ)) *
        TauCeti.Probability.exponentialMartingale (σ * π₀) W t ω :=
  geometricBrownianMotion_eq_mul_exponentialMartingale x _ _ W t ω

/-- `proportionalWealth` solves the controlled wealth SDE `\eqref{eqCSE}` for the proportional
strategy `(c_t, π_t) = (c₀ X_t, π₀ X_t)`. -/
theorem proportionalWealth_isWealthProcess {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hcW : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    (hWp : IsStronglyPredictable ℱ W) (r σ lam x c₀ π₀ : ℝ) :
    IsWealthProcess ℱ W P r σ lam x
      (fun t ω ↦ c₀ * proportionalWealth r σ lam x c₀ π₀ W t ω)
      (fun t ω ↦ π₀ * proportionalWealth r σ lam x c₀ π₀ W t ω)
      (proportionalWealth r σ lam x c₀ π₀ W) := by
  let μX : ℝ := r + σ * lam * π₀ - c₀
  let σX : ℝ := σ * π₀
  let f : ℝ → ℝ := fun u ↦ x * Real.exp (μX * u)
  let f' : ℝ → ℝ := fun u ↦ μX * (x * Real.exp (μX * u))
  have hf_deriv : ∀ u : ℝ, HasDerivAt f (f' u) u := fun u ↦ by
    have hd : HasDerivAt (fun s : ℝ ↦ Real.exp (μX * s)) (Real.exp (μX * u) * μX) u := by
      simpa [id_eq] using ((hasDerivAt_id u).const_mul μX).exp
    simpa [f, f', mul_assoc, mul_left_comm, mul_comm] using hd.const_mul x
  have hf'_cont : Continuous f' :=
    continuous_const.mul (continuous_const.mul (Real.continuous_exp.comp
      (continuous_const.mul continuous_id)))
  have hdet := itoProcess_deterministic hW hcW hf_deriv hf'_cont
  have hexp := itoProcess_exponentialMartingale hW hcW hWp σX
  have hmul := itoProcess_mul hdet hexp
  have hX_eq : (fun (t : ℝ≥0) ω ↦ f (t : ℝ) * exponentialMartingale σX W t ω) =
      proportionalWealth r σ lam x c₀ π₀ W := by
    ext t ω
    exact (proportionalWealth_eq_mul_exponentialMartingale r σ lam x c₀ π₀ W t ω).symm
  have hX_pred : IsStronglyPredictable ℱ (proportionalWealth r σ lam x c₀ π₀ W) :=
    hX_eq ▸ hmul.isStronglyPredictable_X
  have hdiff_eq : (fun (t : ℝ≥0) ω ↦ f (t : ℝ) * (σX * exponentialMartingale σX W t ω) +
      exponentialMartingale σX W t ω * (0 : ℝ≥0 → Ω → ℝ) t ω) =
      fun (t : ℝ≥0) ω ↦ σ * (π₀ * proportionalWealth r σ lam x c₀ π₀ W t ω) := by
    ext t ω
    have hxt := congrFun (congrFun hX_eq t) ω
    dsimp only [f, Pi.zero_apply] at hxt ⊢
    rw [← hxt]
    dsimp only [σX]
    ring
  refine ⟨hW.toIsPreBrownianReal.ae_geometricBrownianMotion_zero x μX σX, ?_⟩
  refine itoProcess_congr_ae hmul hX_pred
    (hX_eq ▸ hmul.ae_continuous_X)
    (((hX_pred.const_mul r).add ((hX_pred.const_mul π₀).const_mul (σ * lam))).sub
      (hX_pred.const_mul c₀))
    (by
      filter_upwards [hmul.ae_integrableOn_drift] with ω hi T
      refine (hi T).congr_fun (fun s _ ↦ ?_) measurableSet_Ioc
      have hxs := congrFun (congrFun hX_eq s) ω
      dsimp only [f, f', Pi.zero_apply] at hxs ⊢
      rw [← hxs]
      dsimp only [μX]
      ring)
    (hdiff_eq ▸ hmul.locallyBrownianIntegrable_diff)
    (.of_forall fun ω t ↦ congrFun (congrFun hX_eq t) ω)
    (.of_forall fun ω t ↦ by
      have hxt := congrFun (congrFun hX_eq t) ω
      dsimp only [f, f', Pi.zero_apply] at hxt ⊢
      rw [← hxt]
      dsimp only [μX]
      ring)
    (.of_forall fun ω t ↦ by
      have hxt := congrFun (congrFun hX_eq t) ω
      dsimp only [f, Pi.zero_apply] at hxt ⊢
      rw [← hxt]
      dsimp only [σX]
      ring)

/-- Every proportional strategy `(c₀ X, π₀ X)` with `0 ≤ x` and `0 ≤ c₀` belongs to `𝒜(x)`. -/
theorem proportionalStrategy_isAdmissible {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hcW : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    (hWp : IsStronglyPredictable ℱ W) (r σ lam : ℝ) {x c₀ : ℝ} (hx : 0 ≤ x) (hc₀ : 0 ≤ c₀)
    (π₀ : ℝ) :
    IsAdmissible ℱ W P r σ lam x
      (fun t ω ↦ c₀ * proportionalWealth r σ lam x c₀ π₀ W t ω)
      (fun t ω ↦ π₀ * proportionalWealth r σ lam x c₀ π₀ W t ω) := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  let X := proportionalWealth r σ lam x c₀ π₀ W
  have hX := proportionalWealth_isWealthProcess hW hcW hWp r σ lam x c₀ π₀
  have hX_meas : Measurable (Function.uncurry X) :=
    (hX.2.isStronglyPredictable_X.mono ℱ.predictable_le_prod).measurable
  let μX : ℝ := r + σ * lam * π₀ - c₀
  let σX : ℝ := σ * π₀
  have hc_int : ∀ R : ℝ≥0,
      Integrable (fun p : ℝ≥0 × Ω ↦ c₀ * X p.1 p.2) ((timeMeasure R).prod P) := by
    intro R
    refine ⟨((measurable_const.mul hX_meas).aestronglyMeasurable), ?_⟩
    rw [hasFiniteIntegral_iff_eNorm, timeMeasure_def, ← nnvolume_def,
      lintegral_prod (fun p : ℝ≥0 × Ω ↦ ‖c₀ * X p.1 p.2‖ₑ)
        (measurable_const.mul hX_meas).eNorm.aemeasurable]
    have hslice (t : ℝ≥0) :
        (∫⁻ ω, ‖c₀ * X t ω‖ₑ ∂P) = ENNReal.ofReal (c₀ * x * Real.exp (μX * (t : ℝ))) := by
      have hnn : ∀ ω, 0 ≤ c₀ * X t ω := fun ω ↦
        mul_nonneg hc₀ (proportionalWealth_nonneg hx r σ lam c₀ π₀ W t ω)
      have hint : Integrable (fun ω ↦ c₀ * X t ω) P :=
        (hW.toIsPreBrownianReal.integrable_geometricBrownianMotion x μX σX t).const_mul c₀
      have henorm : (∫⁻ ω, ‖c₀ * X t ω‖ₑ ∂P) = ∫⁻ ω, ENNReal.ofReal (c₀ * X t ω) ∂P :=
        lintegral_congr fun ω ↦ Real.eNorm_eq_ofReal (hnn ω)
      rw [henorm, ← ofReal_integral_eq_lintegral_ofReal hint (.of_forall hnn), integral_const_mul]
      dsimp only [X, proportionalWealth]
      rw [hW.toIsPreBrownianReal.integral_geometricBrownianMotion x μX σX t, mul_assoc]
    calc (∫⁻ t in Ioc 0 R, ∫⁻ ω, ‖c₀ * X t ω‖ₑ ∂P ∂nnvolume)
        = ∫⁻ t in Ioc 0 R, ENNReal.ofReal (c₀ * x * Real.exp (μX * (t : ℝ))) ∂nnvolume :=
          setLIntegral_congr_fun measurableSet_Ioc fun t _ ↦ hslice t
      _ = ENNReal.ofReal (c₀ * x) *
            ∫⁻ t in Ioc 0 R, ENNReal.ofReal (Real.exp (μX * (t : ℝ))) ∂nnvolume := by
          rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          refine setLIntegral_congr_fun measurableSet_Ioc fun t _ ↦ ?_
          rw [← ENNReal.ofReal_mul (mul_nonneg hc₀ hx)]
      _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top (lintegral_Ioc_exp_mul_lt_top R μX)
  have hπ_loc : IsLocL2Control ℱ P (fun t ω ↦ π₀ * X t ω) := by
    refine ⟨hX.2.isStronglyPredictable_X.const_mul π₀, fun R ↦ ?_⟩
    rw [NNReal.comap_volume_restrict_Ioc, ← nnvolume_def,
      memLp_two_iff_integrable_sq (f := Function.uncurry fun t ω ↦ π₀ * X t ω)
        (measurable_const.mul hX_meas).aestronglyMeasurable]
    refine ⟨((measurable_const.mul hX_meas).pow_const 2).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_eNorm]
    simp only [Function.uncurry_def]
    rw [lintegral_prod (fun p : ℝ≥0 × Ω ↦ ‖(π₀ * X p.1 p.2) ^ 2‖ₑ)
      ((measurable_const.mul hX_meas).pow_const 2).eNorm.aemeasurable]
    have hslice (t : ℝ≥0) :
        (∫⁻ ω, ‖(π₀ * X t ω) ^ 2‖ₑ ∂P) =
          ENNReal.ofReal (π₀ ^ 2 * x ^ 2 *
            Real.exp ((2 * μX + 2 * (2 - 1) * σX ^ 2 / 2) * (t : ℝ))) := by
      have hint0 : Integrable (fun ω ↦ X t ω ^ 2) P := by
        dsimp only [X, proportionalWealth]
        simpa [Real.rpow_two] using
          hW.toIsPreBrownianReal.integrable_rpow_geometricBrownianMotion x μX σX 2 t
      have hint : Integrable (fun ω ↦ π₀ ^ 2 * X t ω ^ 2) P := hint0.const_mul (π₀ ^ 2)
      have henorm : (∫⁻ ω, ‖(π₀ * X t ω) ^ 2‖ₑ ∂P) =
          ∫⁻ ω, ENNReal.ofReal (π₀ ^ 2 * X t ω ^ 2) ∂P := by
        refine lintegral_congr fun ω ↦ ?_
        rw [Real.eNorm_eq_ofReal (sq_nonneg _), mul_pow]
      rw [henorm, ← ofReal_integral_eq_lintegral_ofReal hint
        (.of_forall fun _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _)), integral_const_mul]
      dsimp only [X, proportionalWealth]
      have hmom := hW.toIsPreBrownianReal.integral_rpow_geometricBrownianMotion x μX σX 2 t
      simp only [Real.rpow_two] at hmom
      rw [hmom, ← mul_assoc]
    calc (∫⁻ t in Ioc 0 R, ∫⁻ ω, ‖(π₀ * X t ω) ^ 2‖ₑ ∂P ∂nnvolume)
        = ∫⁻ t in Ioc 0 R, ENNReal.ofReal (π₀ ^ 2 * x ^ 2 *
            Real.exp ((2 * μX + 2 * (2 - 1) * σX ^ 2 / 2) * (t : ℝ))) ∂nnvolume :=
          setLIntegral_congr_fun measurableSet_Ioc fun t _ ↦ hslice t
      _ = ENNReal.ofReal (π₀ ^ 2 * x ^ 2) *
            ∫⁻ t in Ioc 0 R, ENNReal.ofReal
              (Real.exp ((2 * μX + 2 * (2 - 1) * σX ^ 2 / 2) * (t : ℝ))) ∂nnvolume := by
          rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          refine setLIntegral_congr_fun measurableSet_Ioc fun t _ ↦ ?_
          rw [← ENNReal.ofReal_mul (mul_nonneg (sq_nonneg _) (sq_nonneg _))]
      _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top (lintegral_Ioc_exp_mul_lt_top R _)
  refine ⟨⟨hX.2.isStronglyPredictable_X.const_mul c₀,
      fun t ω ↦ mul_nonneg hc₀ (proportionalWealth_nonneg hx r σ lam c₀ π₀ W t ω), hc_int⟩,
    hπ_loc, X, hX,
    .of_forall fun ω t ↦ proportionalWealth_nonneg hx r σ lam c₀ π₀ W t ω⟩

/-! ### Closed-form CRRA disutility of proportional strategies -/

/-- Exponential growth/decay rate
`ν := (1 - γ) (r + σ λ π₀ - c₀ - (γ / 2) σ^2 π₀^2) - ρ`
of `e^{-ρ s} (c₀ X_s)^{1 - γ}` under a proportional strategy `(c₀ X, π₀ X)`. -/
def proportionalDecayRate (r σ lam ρ γ c₀ π₀ : ℝ) : ℝ :=
  (1 - γ) * (r + σ * lam * π₀ - c₀ - γ / 2 * σ ^ 2 * π₀ ^ 2) - ρ

/-- Unfolding lemma for `proportionalDecayRate`. -/
theorem proportionalDecayRate_def (r σ lam ρ γ c₀ π₀ : ℝ) :
    proportionalDecayRate r σ lam ρ γ c₀ π₀ =
      (1 - γ) * (r + σ * lam * π₀ - c₀ - γ / 2 * σ ^ 2 * π₀ ^ 2) - ρ :=
  rfl

private lemma proportionalStrategy_lintegral_eq {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hcW : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    (hWp : IsStronglyPredictable ℱ W)
    (r σ lam ρ : ℝ) {γ x c₀ : ℝ} (hγ : 1 < γ) (hx : 0 < x) (hc₀ : 0 < c₀) (π₀ : ℝ) :
    objectiveDisutility P ρ γ (fun t ω ↦ c₀ * proportionalWealth r σ lam x c₀ π₀ W t ω) =
      ENNReal.ofReal (c₀ ^ (1 - γ) * x ^ (1 - γ) / (γ - 1)) *
        ∫⁻ t : ℝ≥0, ENNReal.ofReal (Real.exp (proportionalDecayRate r σ lam ρ γ c₀ π₀ * (t : ℝ)))
          ∂nnvolume := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hγ1 : 0 < γ - 1 := by linarith
  let X := proportionalWealth r σ lam x c₀ π₀ W
  have hX := proportionalWealth_isWealthProcess hW hcW hWp r σ lam x c₀ π₀
  let μX : ℝ := r + σ * lam * π₀ - c₀
  let σX : ℝ := σ * π₀
  have hmeas_X : Measurable (Function.uncurry X) :=
    (hX.2.isStronglyPredictable_X.mono ℱ.predictable_le_prod).measurable
  have hmeas_int : Measurable (fun p : ℝ≥0 × Ω ↦
      ENNReal.ofReal (Real.exp (-ρ * (p.1 : ℝ))) * crraNegDisutility γ (c₀ * X p.1 p.2)) := by
    have heq : (fun p : ℝ≥0 × Ω ↦
        ENNReal.ofReal (Real.exp (-ρ * (p.1 : ℝ))) * crraNegDisutility γ (c₀ * X p.1 p.2)) =
        fun p ↦ ENNReal.ofReal (Real.exp (-ρ * (p.1 : ℝ)) *
          ((c₀ * X p.1 p.2) ^ (1 - γ) / (γ - 1))) := by
      ext p
      rw [crraNegDisutility_of_pos
            (mul_pos hc₀ (proportionalWealth_pos hx r σ lam c₀ π₀ W p.1 p.2)),
        ← ENNReal.ofReal_mul (Real.exp_pos _).le]
    rw [heq]
    exact (((Real.measurable_exp.comp (measurable_const.mul
      (NNReal.continuous_coe.measurable.comp measurable_fst))).mul
        (((measurable_const.mul hmeas_X).pow_const (1 - γ)).div_const (γ - 1)))).ennreal_ofReal
  rw [objectiveDisutility_def, lintegral_prod _ hmeas_int.aemeasurable,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun t ↦ ?_
  have hslice_eq : (∫⁻ ω, ENNReal.ofReal (Real.exp (-ρ * (t : ℝ))) *
        crraNegDisutility γ (c₀ * X t ω) ∂P) =
      ENNReal.ofReal (Real.exp (-ρ * (t : ℝ)) * (c₀ ^ (1 - γ) / (γ - 1)) *
        ∫ ω, X t ω ^ (1 - γ) ∂P) := by
    have hint : Integrable (fun ω ↦ Real.exp (-ρ * (t : ℝ)) *
        (c₀ ^ (1 - γ) / (γ - 1)) * X t ω ^ (1 - γ)) P :=
      (hW.toIsPreBrownianReal.integrable_rpow_geometricBrownianMotion
        x μX σX (1 - γ) t).const_mul _
    have hlhs : (∫⁻ ω, ENNReal.ofReal (Real.exp (-ρ * (t : ℝ))) *
          crraNegDisutility γ (c₀ * X t ω) ∂P) =
        ∫⁻ ω, ENNReal.ofReal (Real.exp (-ρ * (t : ℝ)) *
          (c₀ ^ (1 - γ) / (γ - 1)) * X t ω ^ (1 - γ)) ∂P := by
      refine lintegral_congr fun ω ↦ ?_
      rw [crraNegDisutility_of_pos (mul_pos hc₀ (proportionalWealth_pos hx r σ lam c₀ π₀ W t ω)),
        ← ENNReal.ofReal_mul (Real.exp_pos _).le]
      congr 1
      rw [Real.mul_rpow hc₀.le (proportionalWealth_nonneg hx.le r σ lam c₀ π₀ W t ω)]
      ring
    rw [hlhs, ← ofReal_integral_eq_lintegral_ofReal hint (.of_forall fun ω ↦
      mul_nonneg
        (mul_nonneg (Real.exp_pos _).le (div_nonneg (Real.rpow_pos_of_pos hc₀ _).le hγ1.le))
        (Real.rpow_pos_of_pos (proportionalWealth_pos hx r σ lam c₀ π₀ W t ω) _).le),
      integral_const_mul]
  rw [hslice_eq]
  dsimp only [X, proportionalWealth]
  rw [hW.toIsPreBrownianReal.integral_rpow_geometricBrownianMotion x μX σX (1 - γ) t,
    ← ENNReal.ofReal_mul (div_nonneg (mul_nonneg (Real.rpow_pos_of_pos hc₀ _).le
      (Real.rpow_pos_of_pos hx _).le) hγ1.le)]
  congr 1
  have hexp_alg : -ρ * (t : ℝ) + ((1 - γ) * μX + (1 - γ) * (1 - γ - 1) * σX ^ 2 / 2) * (t : ℝ) =
      proportionalDecayRate r σ lam ρ γ c₀ π₀ * (t : ℝ) := by
    dsimp only [μX, σX, proportionalDecayRate]
    ring
  calc Real.exp (-ρ * (t : ℝ)) * (c₀ ^ (1 - γ) / (γ - 1)) *
        (x ^ (1 - γ) * Real.exp (((1 - γ) * μX + (1 - γ) * (1 - γ - 1) * σX ^ 2 / 2) * (t : ℝ)))
      = (c₀ ^ (1 - γ) * x ^ (1 - γ) / (γ - 1)) *
          (Real.exp (-ρ * (t : ℝ)) *
            Real.exp (((1 - γ) * μX + (1 - γ) * (1 - γ - 1) * σX ^ 2 / 2) * (t : ℝ))) := by ring
    _ = (c₀ ^ (1 - γ) * x ^ (1 - γ) / (γ - 1)) *
          Real.exp (proportionalDecayRate r σ lam ρ γ c₀ π₀ * (t : ℝ)) := by
        rw [← Real.exp_add, hexp_alg]

/-- When `proportionalDecayRate < 0`, the proportional strategy has finite objective disutility
`-J(c₀ X) = c₀^{1 - γ} x^{1 - γ} / ((γ - 1) (-ν))`. -/
theorem proportionalStrategy_objectiveDisutility_of_neg {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hcW : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    (hWp : IsStronglyPredictable ℱ W)
    (r σ lam ρ : ℝ) {γ x c₀ : ℝ} (hγ : 1 < γ) (hx : 0 < x) (hc₀ : 0 < c₀) (π₀ : ℝ)
    (hν : proportionalDecayRate r σ lam ρ γ c₀ π₀ < 0) :
    objectiveDisutility P ρ γ (fun t ω ↦ c₀ * proportionalWealth r σ lam x c₀ π₀ W t ω) =
      ENNReal.ofReal (c₀ ^ (1 - γ) * x ^ (1 - γ) /
        ((γ - 1) * (-proportionalDecayRate r σ lam ρ γ c₀ π₀))) := by
  have hγ1 : 0 < γ - 1 := by linarith
  have hneg : 0 < -proportionalDecayRate r σ lam ρ γ c₀ π₀ := neg_pos.mpr hν
  rw [proportionalStrategy_lintegral_eq hW hcW hWp r σ lam ρ hγ hx hc₀ π₀,
    lintegral_nnvolume_exp_mul_of_neg hν,
    ← ENNReal.ofReal_mul (div_nonneg (mul_nonneg (Real.rpow_pos_of_pos hc₀ _).le
      (Real.rpow_pos_of_pos hx _).le) hγ1.le)]
  congr 1
  field_simp [hγ1.ne', hneg.ne']

/-- When `0 ≤ proportionalDecayRate`, the proportional strategy has infinite objective disutility
`-J(c₀ X) = +∞`. -/
theorem proportionalStrategy_objectiveDisutility_of_nonneg {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hcW : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    (hWp : IsStronglyPredictable ℱ W)
    (r σ lam ρ : ℝ) {γ x c₀ : ℝ} (hγ : 1 < γ) (hx : 0 < x) (hc₀ : 0 < c₀) (π₀ : ℝ)
    (hν : 0 ≤ proportionalDecayRate r σ lam ρ γ c₀ π₀) :
    objectiveDisutility P ρ γ (fun t ω ↦ c₀ * proportionalWealth r σ lam x c₀ π₀ W t ω) = ⊤ := by
  have hγ1 : 0 < γ - 1 := by linarith
  have hpos : 0 < c₀ ^ (1 - γ) * x ^ (1 - γ) / (γ - 1) := by positivity
  rw [proportionalStrategy_lintegral_eq hW hcW hWp r σ lam ρ hγ hx hc₀ π₀,
    lintegral_nnvolume_exp_mul_of_nonneg hν,
    ENNReal.mul_top (ENNReal.ofReal_pos.mpr hpos).ne']

/-! ### Transversality counterexample for high risk aversion (`\label{remTrCon}`) -/

/-- Deterministic wealth trajectory `X_t = x e^{(r - α) t}` under the purely consuming
proportional strategy `c(x) = α x`, `π(x) ≡ 0` (Subsection 3.5, `\label{remTrCon}`). -/
def constConsumptionWealth (r α x : ℝ) (t : ℝ≥0) : ℝ :=
  x * Real.exp ((r - α) * (t : ℝ))

/-- `proportionalWealth` with zero risky investment `π₀ = 0` coincides with
`constConsumptionWealth`. -/
theorem proportionalWealth_zero_eq (r σ lam x α : ℝ) (W : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    proportionalWealth r σ lam x α 0 W t ω = constConsumptionWealth r α x t := by
  rw [proportionalWealth_def, geometricBrownianMotion_def, constConsumptionWealth]
  simp

/-- Deterministic divergence `e^{-ρ t} (x e^{(r - α) t})^{1 - γ} / (1 - γ) → -∞` as `t → ∞`
for `γ > 1`, `x > 0`, and `α > ρ / (γ - 1) + r` (Subsection 3.5, `\label{remTrCon}`). -/
theorem constConsumptionWealth_tendsto_atBot {r ρ γ α x : ℝ}
    (hγ : 1 < γ) (hx : 0 < x) (hα : ρ / (γ - 1) + r < α) :
    Tendsto (fun t : ℝ≥0 ↦
      Real.exp (-ρ * (t : ℝ)) * ((constConsumptionWealth r α x t) ^ (1 - γ) / (1 - γ)))
      atTop atBot := by
  have hγ1 : 0 < γ - 1 := by linarith
  have h1γ : 1 - γ < 0 := by linarith
  have hrate : 0 < -ρ + (1 - γ) * (r - α) := by
    have h1 := (div_lt_iff₀ hγ1).mp (lt_sub_iff_add_lt.mpr hα)
    linarith
  have hcoeff : x ^ (1 - γ) / (1 - γ) < 0 :=
    div_neg_of_pos_of_neg (Real.rpow_pos_of_pos hx _) h1γ
  have heq : (fun t : ℝ≥0 ↦
      Real.exp (-ρ * (t : ℝ)) * ((constConsumptionWealth r α x t) ^ (1 - γ) / (1 - γ))) =
      fun t : ℝ≥0 ↦ (x ^ (1 - γ) / (1 - γ)) *
        Real.exp ((-ρ + (1 - γ) * (r - α)) * (t : ℝ)) := by
    ext t
    calc Real.exp (-ρ * (t : ℝ)) * ((constConsumptionWealth r α x t) ^ (1 - γ) / (1 - γ))
        = (x ^ (1 - γ) / (1 - γ)) *
            (Real.exp (-ρ * (t : ℝ)) * Real.exp ((r - α) * (t : ℝ) * (1 - γ))) := by
          rw [constConsumptionWealth, Real.mul_rpow hx.le (Real.exp_pos _).le, ← Real.exp_mul]
          ring
      _ = (x ^ (1 - γ) / (1 - γ)) * Real.exp ((-ρ + (1 - γ) * (r - α)) * (t : ℝ)) := by
          rw [← Real.exp_add]
          congr 2
          ring
  rw [heq]
  exact Filter.Tendsto.const_mul_atTop_of_neg hcoeff
    (Real.tendsto_exp_atTop.comp
      (Filter.Tendsto.const_mul_atTop hrate (NNReal.tendsto_coe_atTop.mpr tendsto_id)))

/-- **Failure of the classical transversality condition `\eqref{stra}` for `γ > 1`**
(Subsection 3.5, `\label{remTrCon}`): for any `α ≥ 0` with `α > ρ / (γ - 1) + r` and any
power candidate `v(y) = a y^{1 - γ} / (1 - γ)` (`a > 0`), the purely consuming feedback strategy
`c_t = α X_t`, `π_t ≡ 0` solves `\eqref{eqCSE}`, belongs to `𝒜(x)`, satisfies
`E[e^{-ρ t} v(X_t)] → -∞` as `t → ∞`, and falsifies `0 ≤ limsup_{t → ∞} E[e^{-ρ t} v(X_t)]`
(`\eqref{stra}`). -/
theorem transversality_fails_high_consumption {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hcW : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    (hWp : IsStronglyPredictable ℱ W)
    {r σ lam ρ γ a x α : ℝ} (hγ : 1 < γ) (hx : 0 < x) (ha : 0 < a)
    (hα_nn : 0 ≤ α) (hα : ρ / (γ - 1) + r < α) :
    let X := proportionalWealth r σ lam x α 0 W
    let c := fun t ω ↦ α * X t ω
    IsWealthProcess ℱ W P r σ lam x c 0 X ∧
    IsAdmissible ℱ W P r σ lam x c 0 ∧
    Tendsto (fun t : ℝ≥0 ↦
      ∫ ω, Real.exp (-ρ * (t : ℝ)) * (a * (X t ω) ^ (1 - γ) / (1 - γ)) ∂P) atTop atBot ∧
    ¬ ((0 : EReal) ≤ Filter.limsup (fun t : ℝ≥0 ↦
      ((∫ ω, Real.exp (-ρ * (t : ℝ)) * (a * (X t ω) ^ (1 - γ) / (1 - γ)) ∂P : ℝ) : EReal))
      atTop) := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hπ0 : (fun t ω ↦ (0 : ℝ) * proportionalWealth r σ lam x α 0 W t ω) =
      (0 : ℝ≥0 → Ω → ℝ) := by
    ext t ω
    simp
  have hX := proportionalWealth_isWealthProcess hW hcW hWp r σ lam x α 0
  have hadm := proportionalStrategy_isAdmissible hW hcW hWp r σ lam hx.le hα_nn 0
  rw [hπ0] at hX hadm
  have heval : (fun t : ℝ≥0 ↦
      ∫ ω, Real.exp (-ρ * (t : ℝ)) *
        (a * (proportionalWealth r σ lam x α 0 W t ω) ^ (1 - γ) / (1 - γ)) ∂P) =
      fun t : ℝ≥0 ↦
        a * (Real.exp (-ρ * (t : ℝ)) * ((constConsumptionWealth r α x t) ^ (1 - γ) / (1 - γ))) := by
    ext t
    have hconst : (fun ω : Ω ↦ Real.exp (-ρ * (t : ℝ)) *
        (a * (proportionalWealth r σ lam x α 0 W t ω) ^ (1 - γ) / (1 - γ))) =
        fun _ : Ω ↦ a * (Real.exp (-ρ * (t : ℝ)) *
          ((constConsumptionWealth r α x t) ^ (1 - γ) / (1 - γ))) := by
      ext ω
      rw [proportionalWealth_zero_eq]
      ring
    rw [hconst, integral_const, probReal_univ, one_smul]
  have htend : Tendsto (fun t : ℝ≥0 ↦
      ∫ ω, Real.exp (-ρ * (t : ℝ)) *
        (a * (proportionalWealth r σ lam x α 0 W t ω) ^ (1 - γ) / (1 - γ)) ∂P) atTop atBot := by
    rw [heval]
    exact (constConsumptionWealth_tendsto_atBot hγ hx hα).const_mul_atBot ha
  refine ⟨hX, hadm, htend, ?_⟩
  have h_ev0 : ∀ᶠ t : ℝ≥0 in atTop,
      (∫ ω, Real.exp (-ρ * (t : ℝ)) *
        (a * (proportionalWealth r σ lam x α 0 W t ω) ^ (1 - γ) / (1 - γ)) ∂P) ≤ -1 :=
    htend (Iic_mem_atBot (-1))
  have h_ev : ∀ᶠ t : ℝ≥0 in atTop,
      ((∫ ω, Real.exp (-ρ * (t : ℝ)) *
        (a * (proportionalWealth r σ lam x α 0 W t ω) ^ (1 - γ) / (1 - γ)) ∂P : ℝ) : EReal) ≤
        ((-1 : ℝ) : EReal) :=
    h_ev0.mono fun t ht ↦ EReal.coe_le_coe_iff.mpr ht
  have hlimsup_le : Filter.limsup (fun t : ℝ≥0 ↦
      ((∫ ω, Real.exp (-ρ * (t : ℝ)) *
        (a * (proportionalWealth r σ lam x α 0 W t ω) ^ (1 - γ) / (1 - γ)) ∂P : ℝ) : EReal))
      atTop ≤ ((-1 : ℝ) : EReal) :=
    Filter.limsup_le_of_le (h := h_ev)
  exact not_le_of_gt (hlimsup_le.trans_lt (EReal.coe_lt_coe_iff.mpr (by norm_num)))

/-- Explicit witness of failure of `\eqref{stra}` for any model parameters `p : MertonParams`,
initial wealth `x > 0`, and scaling constant `a > 0`, taking
`α = max 0 (p.ρ / (p.γ - 1) + p.r) + 1`. -/
theorem exists_admissible_transversality_fails {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hcW : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    (hWp : IsStronglyPredictable ℱ W) (p : MertonParams) {x a : ℝ}
    (hx : 0 < x) (ha : 0 < a) :
    ∃ (c π X : ℝ≥0 → Ω → ℝ),
      IsWealthProcess ℱ W P p.r p.σ p.lam x c π X ∧
      IsAdmissible ℱ W P p.r p.σ p.lam x c π ∧
      Tendsto (fun t : ℝ≥0 ↦
        ∫ ω, Real.exp (-p.ρ * (t : ℝ)) * (a * (X t ω) ^ (1 - p.γ) / (1 - p.γ)) ∂P)
        atTop atBot ∧
      ¬ ((0 : EReal) ≤ Filter.limsup (fun t : ℝ≥0 ↦
        ((∫ ω, Real.exp (-p.ρ * (t : ℝ)) *
          (a * (X t ω) ^ (1 - p.γ) / (1 - p.γ)) ∂P : ℝ) : EReal)) atTop) := by
  let α : ℝ := max 0 (p.ρ / (p.γ - 1) + p.r) + 1
  have hα_nn : 0 ≤ α := by positivity
  have hα : p.ρ / (p.γ - 1) + p.r < α := by
    have hmax := le_max_right (0 : ℝ) (p.ρ / (p.γ - 1) + p.r)
    linarith
  exact ⟨_, _, _, transversality_fails_high_consumption hW hcW hWp p.hγ hx ha hα_nn hα⟩

end Proportional

end Papers.arxiv_2508_02596
