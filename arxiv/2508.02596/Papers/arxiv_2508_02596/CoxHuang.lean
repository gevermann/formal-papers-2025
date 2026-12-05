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

public import Papers.arxiv_2508_02596.HJBEquation

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Cox–Huang Value Characterization via the True Martingale Deflator (`arXiv:2508.02596`, §3)

Establishes the exact closed-form value function everywhere on `ℝ` using Lemma 3.1
(`budget_constraint_stoppingTime`) and the pointwise CRRA Legendre–Fenchel inequality
(`consumption_utility_sub_linear_le`), without assuming the Dynamic Programming Principle:
1. `valueDisutility_eq_top_of_nonpos`: for `x ≤ 0`, `valueDisutility ... x = ⊤` (via emptiness of
   `𝒜(x)` for `x < 0` and Lemma 3.1 at `τ ≡ ⊤` for `x = 0`).
2. `optimalValueConstant_le_objectiveDisutility`: for `x > 0` and `(c, π) ∈ 𝒜(x)`,
   `ENNReal.ofReal (optimalValueConstant p * x ^ (1 - p.γ) / (p.γ - 1)) ≤ objectiveDisutility c`.
3. `valueDisutility_eq_ofReal_optimal`: exact disutility evaluation on `(0, ∞)`.

## Main declarations

* `Papers.«arxiv-2508.02596».valueDisutility_eq_top_of_nonpos`
* `Papers.«arxiv-2508.02596».optimalValueConstant_le_objectiveDisutility`
* `Papers.«arxiv-2508.02596».valueDisutility_eq_ofReal_optimal`

## Source correspondence

* `2025-07-31_FINAL2.tex` (`arXiv:2508.02596`, Section 3):
  duality consequence of Lemma 3.1 (`\label{lem:budget-Y}`, `\eqref{eq:budget-Y}`) and the
  feedback candidate in Subsection 3.4 (`\label{sub:ver}`), used to prove `\eqref{DPP}`
  unconditionally under standard Lean axioms.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set TauCeti TauCeti.Probability
open scoped NNReal ENNReal Topology

namespace Papers.arxiv_2508_02596

section PrivateHelpers

private lemma isStoppingTime_top {Ω : Type*} {mΩ : MeasurableSpace Ω} (ℱ : Filtration ℝ≥0 mΩ) :
    IsStoppingTime ℱ (fun _ : Ω ↦ (⊤ : WithTop ℝ≥0)) := by
  intro i
  have heq : {ω : Ω | (⊤ : WithTop ℝ≥0) ≤ (i : WithTop ℝ≥0)} = ∅ :=
    Set.eq_empty_of_forall_notMem fun _ h ↦ (WithTop.coe_lt_top i).not_ge h
  rw [heq]
  exact @MeasurableSet.empty Ω (ℱ i)

private lemma nnvolume_ae_pos : ∀ᵐ s : ℝ≥0 ∂nnvolume, (0 : ℝ≥0) < s := by
  rw [ae_iff]
  have heq : {s : ℝ≥0 | ¬(0 : ℝ≥0) < s} = {(0 : ℝ≥0)} := by
    ext s
    simp [nonpos_iff_eq_zero]
  rw [heq]
  exact measure_singleton (0 : ℝ≥0)

private lemma setLIntegral_Ioi_zero (f : ℝ≥0 → ℝ≥0∞) :
    (∫⁻ s in Ioi (0 : ℝ≥0), f s ∂nnvolume) = ∫⁻ s : ℝ≥0, f s ∂nnvolume := by
  rw [← lintegral_indicator measurableSet_Ioi]
  exact lintegral_congr_ae (nnvolume_ae_pos.mono fun s hs ↦ Set.indicator_of_mem hs f)

private lemma lintegral_nnvolume_exp_mul_of_neg {ν : ℝ} (hν : ν < 0) :
    (∫⁻ t : ℝ≥0, ENNReal.ofReal (Real.exp (ν * (t : ℝ))) ∂nnvolume) =
      ENNReal.ofReal ((-ν)⁻¹) := by
  have hderiv : ∀ x ∈ Ici (0 : ℝ), HasDerivAt (fun t : ℝ ↦ ν⁻¹ * Real.exp (ν * t))
      (Real.exp (ν * x)) x := fun x _ ↦ by
    have hd : HasDerivAt (fun t : ℝ ↦ Real.exp (ν * t)) (Real.exp (ν * x) * ν) x := by
      simpa [id_eq] using ((hasDerivAt_id x).const_mul ν).exp
    convert hd.const_mul ν⁻¹ using 1
    field_simp [hν.ne]
  have htend : Tendsto (fun t : ℝ ↦ ν⁻¹ * Real.exp (ν * t)) atTop (𝓝 0) := by
    have h0 : Tendsto (fun t : ℝ ↦ Real.exp (ν * t)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (Filter.Tendsto.const_mul_atTop_of_neg hν tendsto_id)
    simpa using h0.const_mul ν⁻¹
  have hint_Ioi : IntegrableOn (fun x : ℝ ↦ Real.exp (ν * x)) (Ioi 0) volume :=
    integrableOn_Ioi_deriv_of_nonneg' hderiv (fun _ _ ↦ (Real.exp_pos _).le) htend
  have hval : (∫ x in Ioi (0 : ℝ), Real.exp (ν * x)) = (-ν)⁻¹ := by
    rw [integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint_Ioi htend]
    simp [inv_neg]
  have hmap : Measure.map ((↑) : ℝ≥0 → ℝ) nnvolume = volume.restrict (Ici (0 : ℝ)) := by
    rw [nnvolume_def, NNReal.isClosedEmbedding_coe.measurableEmbedding.map_comap, NNReal.range_coe]
  have hmeas : Measurable (fun x : ℝ ↦ ENNReal.ofReal (Real.exp (ν * x))) :=
    (Real.measurable_exp.comp (measurable_const.mul measurable_id)).ennreal_ofReal
  have hcongr : (∫⁻ x in Ici (0 : ℝ), ENNReal.ofReal (Real.exp (ν * x))) =
      ∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (ν * x)) :=
    setLIntegral_congr Ioi_ae_eq_Ici.symm
  rw [← lintegral_map' hmeas.aemeasurable NNReal.continuous_coe.aemeasurable, hmap, hcongr,
    ← ofReal_integral_eq_lintegral_ofReal hint_Ioi (.of_forall fun _ ↦ (Real.exp_pos _).le), hval]

private lemma crraNegDisutility_add_mul_ge {γ q : ℝ} (hγ : 1 < γ) (hq : 0 < q) (c : ℝ) :
    ENNReal.ofReal (γ / (γ - 1) * q ^ ((γ - 1) / γ)) ≤
      crraNegDisutility γ c + ENNReal.ofReal (c * q) := by
  by_cases hc : c ≤ 0
  · rw [crraNegDisutility_def, ite_eq_left hc, top_add]
    exact le_top
  · push Not at hc
    rw [crraNegDisutility_of_pos hc]
    have hcv := consumption_utility_sub_linear_le hγ hq hc
    have h1γ : 1 - γ ≠ 0 := by linarith
    have hγ1 : 0 < γ - 1 := by linarith
    have hc_eq : -(c ^ (1 - γ) / (1 - γ)) = c ^ (1 - γ) / (γ - 1) := by
      field_simp [h1γ, hγ1.ne']
      ring
    have hq_eq : -(γ / (1 - γ) * q ^ ((γ - 1) / γ)) = γ / (γ - 1) * q ^ ((γ - 1) / γ) := by
      field_simp [h1γ, hγ1.ne']
      ring
    have hreal : γ / (γ - 1) * q ^ ((γ - 1) / γ) ≤ c ^ (1 - γ) / (γ - 1) + c * q := by
      linarith
    exact (ENNReal.ofReal_le_ofReal hreal).trans ENNReal.ofReal_add_le

private lemma martingaleDeflator_eq_gbm {Ω : Type*} (r lam : ℝ) (W : ℝ≥0 → Ω → ℝ)
    (s : ℝ≥0) (ω : Ω) :
    martingaleDeflator r lam W s ω = geometricBrownianMotion 1 (-r) (-lam) W s ω := by
  rw [martingaleDeflator_eq_exp, geometricBrownianMotion_def, one_mul]
  congr 1
  ring

end PrivateHelpers

section CoxHuangTheorems

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- For nonpositive initial wealth `x ≤ 0`, `valueDisutility x = ⊤` (`V(x) = -∞`). -/
theorem valueDisutility_eq_top_of_nonpos {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hWp : IsStronglyPredictable ℱ W)
    (p : MertonParams) {x : ℝ} (hx : x ≤ 0) :
    valueDisutility ℱ W P p.r p.σ p.lam p.ρ p.γ x = ⊤ := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  rcases hx.lt_or_eq with hx_neg | rfl
  · rw [valueDisutility_def]
    refine le_antisymm le_top (le_iInf fun c ↦ le_iInf fun π ↦ le_iInf fun hadm ↦ ?_)
    exfalso
    obtain ⟨_, _, X, hX, hX_nn⟩ := hadm
    have hfalse : ∀ᵐ ω ∂P, False := by
      filter_upwards [hX.1, hX_nn] with ω h0 hnn
      have h0le : 0 ≤ X 0 ω := hnn 0
      linarith
    rw [ae_iff] at hfalse
    simp at hfalse
  · rw [valueDisutility_def]
    refine le_antisymm le_top (le_iInf fun c ↦ le_iInf fun π ↦ le_iInf fun hadm ↦ ?_)
    let Y := martingaleDeflator p.r p.lam W
    have hY_meas : Measurable (Function.uncurry Y) := by
      have heq : Function.uncurry Y = fun q : ℝ≥0 × Ω ↦
          Real.exp (-p.r * (q.1 : ℝ) - p.lam * W q.1 q.2 - (1 / 2) * p.lam ^ 2 * (q.1 : ℝ)) := by
        ext q
        exact martingaleDeflator_eq_exp p.r p.lam W q.1 q.2
      rw [heq]
      have hW_meas : Measurable (Function.uncurry W) :=
        (hWp.mono ℱ.predictable_le_prod).measurable
      exact Real.measurable_exp.comp
        (((measurable_const.mul (NNReal.continuous_coe.measurable.comp measurable_fst)).sub
          (measurable_const.mul hW_meas)).sub
          (measurable_const.mul (NNReal.continuous_coe.measurable.comp measurable_fst)))
    have hc_meas : Measurable (Function.uncurry c) :=
      (hadm.1.1.mono ℱ.predictable_le_prod).measurable
    have hYc_meas : Measurable (fun q : ℝ≥0 × Ω ↦ ENNReal.ofReal (Y q.1 q.2 * c q.1 q.2)) :=
      (hY_meas.mul hc_meas).ennreal_ofReal
    have hbud := budget_constraint_stoppingTime (le_refl 0) hadm (isStoppingTime_top ℱ)
    simp only [ENNReal.ofReal_zero, stoppingHorizonSet_top] at hbud
    have hbud_prod :
        (∫⁻ q : ℝ≥0 × Ω, ENNReal.ofReal (Y q.1 q.2 * c q.1 q.2) ∂(nnvolume.prod P)) = 0 := by
      have hsymm :
          (∫⁻ q : ℝ≥0 × Ω, ENNReal.ofReal (Y q.1 q.2 * c q.1 q.2) ∂(nnvolume.prod P)) =
            ∫⁻ ω, ∫⁻ s in Ioi (0 : ℝ≥0),
              ENNReal.ofReal (Y s ω * c s ω) ∂nnvolume ∂P := by
        rw [lintegral_prod_symm _ hYc_meas.aemeasurable]
        exact lintegral_congr fun ω ↦ (setLIntegral_Ioi_zero _).symm
      rw [hsymm]
      exact le_antisymm hbud bot_le
    have hae_zero : ∀ᵐ q : ℝ≥0 × Ω ∂(nnvolume.prod P),
        ENNReal.ofReal (Y q.1 q.2 * c q.1 q.2) = 0 :=
      (lintegral_eq_zero_iff hYc_meas).mp hbud_prod
    have hae_c_zero : ∀ᵐ q : ℝ≥0 × Ω ∂(nnvolume.prod P), c q.1 q.2 = 0 := by
      filter_upwards [hae_zero] with q hq
      have hle : Y q.1 q.2 * c q.1 q.2 ≤ 0 := ENNReal.ofReal_eq_zero.mp hq
      have hge : 0 ≤ Y q.1 q.2 * c q.1 q.2 :=
        mul_nonneg (martingaleDeflator_pos p.r p.lam W q.1 q.2).le (hadm.1.2.1 q.1 q.2)
      have hprod0 : Y q.1 q.2 * c q.1 q.2 = 0 := le_antisymm hle hge
      exact (mul_eq_zero.mp hprod0).resolve_left
        (martingaleDeflator_pos p.r p.lam W q.1 q.2).ne'
    have hobj_top : objectiveDisutility P p.ρ p.γ c = ⊤ := by
      rw [objectiveDisutility_def]
      have hcongr : (∫⁻ q : ℝ≥0 × Ω,
            ENNReal.ofReal (Real.exp (-p.ρ * (q.1 : ℝ))) *
              crraNegDisutility p.γ (c q.1 q.2) ∂(nnvolume.prod P)) =
          ∫⁻ _ : ℝ≥0 × Ω, (⊤ : ℝ≥0∞) ∂(nnvolume.prod P) := by
        refine lintegral_congr_ae (hae_c_zero.mono fun q hq ↦ ?_)
        dsimp only
        rw [hq, crraNegDisutility_def, ite_eq_left (le_refl (0 : ℝ)),
          ENNReal.mul_top (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne']
      have huniv_top : (nnvolume.prod P) univ = ⊤ := by
        rw [Measure.prod_apply MeasurableSet.univ]
        simp only [preimage_univ]
        have hnn_top : nnvolume univ = ⊤ := by
          simpa using nnvolume_setOf_coe_le ⊤
        rw [lintegral_const, measure_univ, hnn_top, one_mul]
      rw [hcongr, lintegral_const, huniv_top, ENNReal.top_mul (by simp)]
    rw [hobj_top]

/-- **Cox–Huang dual lower bound on disutility**: for `x > 0` and every admissible strategy
`(c, π) ∈ 𝒜(x)`,
`ENNReal.ofReal (optimalValueConstant p * x^{1 - γ} / (γ - 1)) ≤ objectiveDisutility c`. -/
theorem optimalValueConstant_le_objectiveDisutility {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
    {P : Measure Ω} (hW : IsFilteredPreBrownianReal ℱ W P) (hWp : IsStronglyPredictable ℱ W)
    (p : MertonParams) {x : ℝ} (hx : 0 < x) {c π : ℝ≥0 → Ω → ℝ}
    (hadm : IsAdmissible ℱ W P p.r p.σ p.lam x c π) :
    ENNReal.ofReal (optimalValueConstant p * x ^ (1 - p.γ) / (p.γ - 1)) ≤
      objectiveDisutility P p.ρ p.γ c := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hγ0 : 0 < p.γ := by linarith [p.hγ]
  have hγ1 : 0 < p.γ - 1 := by linarith [p.hγ]
  let astar : ℝ := optimalValueConstant p
  have ha_pos : 0 < astar := optimalValueConstant_pos p
  let η : ℝ := astar * x ^ (-p.γ)
  have hη_pos : 0 < η := mul_pos ha_pos (Real.rpow_pos_of_pos hx _)
  let Y := martingaleDeflator p.r p.lam W
  let α : ℝ := (p.γ - 1) / p.γ
  let c₀ : ℝ := optimalConsumptionProp p
  have hc₀_pos : 0 < c₀ := optimalConsumptionProp_pos p
  have hY_meas : Measurable (Function.uncurry Y) := by
    have heq : Function.uncurry Y = fun q : ℝ≥0 × Ω ↦
        Real.exp (-p.r * (q.1 : ℝ) - p.lam * W q.1 q.2 - (1 / 2) * p.lam ^ 2 * (q.1 : ℝ)) := by
      ext q
      exact martingaleDeflator_eq_exp p.r p.lam W q.1 q.2
    rw [heq]
    have hW_meas : Measurable (Function.uncurry W) :=
      (hWp.mono ℱ.predictable_le_prod).measurable
    exact Real.measurable_exp.comp
      (((measurable_const.mul (NNReal.continuous_coe.measurable.comp measurable_fst)).sub
        (measurable_const.mul hW_meas)).sub
        (measurable_const.mul (NNReal.continuous_coe.measurable.comp measurable_fst)))
  have hc_meas : Measurable (Function.uncurry c) :=
    (hadm.1.1.mono ℱ.predictable_le_prod).measurable
  have hD_meas : Measurable (fun q : ℝ≥0 × Ω ↦
      ENNReal.ofReal (Real.exp (-p.ρ * (q.1 : ℝ))) * crraNegDisutility p.γ (c q.1 q.2)) := by
    refine (Real.measurable_exp.comp
      (measurable_const.mul (NNReal.continuous_coe.measurable.comp
        measurable_fst))).ennreal_ofReal.mul ?_
    simp only [crraNegDisutility_def]
    refine Measurable.ite (measurableSet_le hc_meas measurable_const) measurable_const ?_
    exact ((hc_meas.pow_const (1 - p.γ)).div_const (p.γ - 1)).ennreal_ofReal
  have hYc_meas : Measurable (fun q : ℝ≥0 × Ω ↦ ENNReal.ofReal (Y q.1 q.2 * c q.1 q.2)) :=
    (hY_meas.mul hc_meas).ennreal_ofReal
  let L : ℝ≥0 × Ω → ℝ≥0∞ := fun q ↦
    ENNReal.ofReal (p.γ / (p.γ - 1) * η ^ α) *
      ENNReal.ofReal (Real.exp (-p.ρ / p.γ * (q.1 : ℝ)) * (Y q.1 q.2) ^ α)
  have hpt : ∀ q : ℝ≥0 × Ω,
      L q ≤
        ENNReal.ofReal (Real.exp (-p.ρ * (q.1 : ℝ))) * crraNegDisutility p.γ (c q.1 q.2) +
          ENNReal.ofReal (η * (Y q.1 q.2 * c q.1 q.2)) := by
    intro q
    let mult : ℝ := η * Real.exp (p.ρ * (q.1 : ℝ)) * Y q.1 q.2
    have hmult_pos : 0 < mult :=
      mul_pos (mul_pos hη_pos (Real.exp_pos _)) (martingaleDeflator_pos p.r p.lam W q.1 q.2)
    have hcrra := crraNegDisutility_add_mul_ge p.hγ hmult_pos (c q.1 q.2)
    have hmul := mul_le_mul_right hcrra (ENNReal.ofReal (Real.exp (-p.ρ * (q.1 : ℝ))))
    have hexp_pos : 0 < Real.exp (-p.ρ * (q.1 : ℝ)) := Real.exp_pos _
    have hLHS_eq :
        ENNReal.ofReal (Real.exp (-p.ρ * (q.1 : ℝ))) *
            ENNReal.ofReal (p.γ / (p.γ - 1) * mult ^ α) =
          L q := by
      have hmult_pow : mult ^ α =
          η ^ α * Real.exp (p.ρ * (q.1 : ℝ) * α) * (Y q.1 q.2) ^ α := by
        dsimp only [mult]
        rw [Real.mul_rpow (mul_pos hη_pos (Real.exp_pos _)).le
            (martingaleDeflator_pos p.r p.lam W q.1 q.2).le,
          Real.mul_rpow hη_pos.le (Real.exp_pos _).le, ← Real.exp_mul]
      have hexp_alg : Real.exp (-p.ρ * (q.1 : ℝ)) * Real.exp (p.ρ * (q.1 : ℝ) * α) =
          Real.exp (-p.ρ / p.γ * (q.1 : ℝ)) := by
        rw [← Real.exp_add]
        congr 1
        dsimp only [α]
        field_simp [hγ0.ne']
        ring
      rw [← ENNReal.ofReal_mul hexp_pos.le]
      dsimp only [L]
      rw [← ENNReal.ofReal_mul (by positivity), hmult_pow]
      congr 1
      calc Real.exp (-p.ρ * (q.1 : ℝ)) *
            (p.γ / (p.γ - 1) * (η ^ α * Real.exp (p.ρ * (q.1 : ℝ) * α) * (Y q.1 q.2) ^ α))
          = (p.γ / (p.γ - 1) * η ^ α) *
              ((Real.exp (-p.ρ * (q.1 : ℝ)) * Real.exp (p.ρ * (q.1 : ℝ) * α)) *
                (Y q.1 q.2) ^ α) := by ring
        _ = (p.γ / (p.γ - 1) * η ^ α) *
              (Real.exp (-p.ρ / p.γ * (q.1 : ℝ)) * (Y q.1 q.2) ^ α) := by rw [hexp_alg]
    have hRHS_eq :
        ENNReal.ofReal (Real.exp (-p.ρ * (q.1 : ℝ))) *
            (crraNegDisutility p.γ (c q.1 q.2) + ENNReal.ofReal (c q.1 q.2 * mult)) =
          ENNReal.ofReal (Real.exp (-p.ρ * (q.1 : ℝ))) * crraNegDisutility p.γ (c q.1 q.2) +
            ENNReal.ofReal (η * (Y q.1 q.2 * c q.1 q.2)) := by
      rw [mul_add]
      congr 1
      by_cases hc0 : 0 ≤ c q.1 q.2
      · rw [← ENNReal.ofReal_mul hexp_pos.le]
        congr 1
        dsimp only [mult]
        calc Real.exp (-p.ρ * (q.1 : ℝ)) *
              (c q.1 q.2 * (η * Real.exp (p.ρ * (q.1 : ℝ)) * Y q.1 q.2))
            = (Real.exp (-p.ρ * (q.1 : ℝ)) * Real.exp (p.ρ * (q.1 : ℝ))) *
                (η * (Y q.1 q.2 * c q.1 q.2)) := by ring
          _ = η * (Y q.1 q.2 * c q.1 q.2) := by
              rw [← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero, one_mul]
      · push Not at hc0
        have h1 : Real.exp (-p.ρ * (q.1 : ℝ)) * (c q.1 q.2 * mult) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos hexp_pos.le
            (mul_nonpos_of_nonpos_of_nonneg hc0.le hmult_pos.le)
        have h2 : η * (Y q.1 q.2 * c q.1 q.2) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos hη_pos.le
            (mul_nonpos_of_nonneg_of_nonpos (martingaleDeflator_pos p.r p.lam W q.1 q.2).le hc0.le)
        rw [← ENNReal.ofReal_mul hexp_pos.le, ENNReal.ofReal_of_nonpos h1,
          ENNReal.ofReal_of_nonpos h2]
    rw [hLHS_eq, hRHS_eq] at hmul
    exact hmul
  have hint_mono := lintegral_mono (μ := nnvolume.prod P) hpt
  rw [lintegral_add_left hD_meas, ← objectiveDisutility_def] at hint_mono
  have hB_le :
      (∫⁻ q : ℝ≥0 × Ω, ENNReal.ofReal (η * (Y q.1 q.2 * c q.1 q.2)) ∂(nnvolume.prod P)) ≤
        ENNReal.ofReal (astar * x ^ (1 - p.γ)) := by
    have hfac :
        (∫⁻ q : ℝ≥0 × Ω, ENNReal.ofReal (η * (Y q.1 q.2 * c q.1 q.2)) ∂(nnvolume.prod P)) =
          ENNReal.ofReal η *
            ∫⁻ ω, ∫⁻ s in Ioi (0 : ℝ≥0), ENNReal.ofReal (Y s ω * c s ω) ∂nnvolume ∂P := by
      have heq_fn :
          (fun q : ℝ≥0 × Ω ↦ ENNReal.ofReal (η * (Y q.1 q.2 * c q.1 q.2))) =
            fun q ↦ ENNReal.ofReal η * ENNReal.ofReal (Y q.1 q.2 * c q.1 q.2) := by
        ext q
        exact ENNReal.ofReal_mul hη_pos.le
      rw [heq_fn, lintegral_const_mul _ hYc_meas, lintegral_prod_symm _ hYc_meas.aemeasurable]
      congr 1
      exact lintegral_congr fun ω ↦ (setLIntegral_Ioi_zero _).symm
    have hbud := budget_constraint_stoppingTime hx.le hadm (isStoppingTime_top ℱ)
    rw [stoppingHorizonSet_top] at hbud
    calc (∫⁻ q : ℝ≥0 × Ω, ENNReal.ofReal (η * (Y q.1 q.2 * c q.1 q.2)) ∂(nnvolume.prod P))
        = ENNReal.ofReal η *
            ∫⁻ ω, ∫⁻ s in Ioi (0 : ℝ≥0), ENNReal.ofReal (Y s ω * c s ω) ∂nnvolume ∂P := hfac
      _ ≤ ENNReal.ofReal η * ENNReal.ofReal x := mul_le_mul_right hbud (ENNReal.ofReal η)
      _ = ENNReal.ofReal (astar * x ^ (1 - p.γ)) := by
          rw [← ENNReal.ofReal_mul hη_pos.le]
          congr 1
          dsimp only [η]
          conv_lhs => rhs; rw [← Real.rpow_one x]
          rw [mul_assoc, ← Real.rpow_add hx]
          congr 2
          ring
  have hL_eval :
      (∫⁻ q : ℝ≥0 × Ω, L q ∂(nnvolume.prod P)) =
        ENNReal.ofReal (p.γ / (p.γ - 1) * astar * x ^ (1 - p.γ)) := by
    have hK_meas : Measurable (fun q : ℝ≥0 × Ω ↦
        ENNReal.ofReal (Real.exp (-p.ρ / p.γ * (q.1 : ℝ)) * (Y q.1 q.2) ^ α)) :=
      ((Real.measurable_exp.comp
        (measurable_const.mul (NNReal.continuous_coe.measurable.comp measurable_fst))).mul
        (hY_meas.pow_const α)).ennreal_ofReal
    have hL_prod :
        (∫⁻ q : ℝ≥0 × Ω, L q ∂(nnvolume.prod P)) =
          ENNReal.ofReal (p.γ / (p.γ - 1) * η ^ α) *
            ∫⁻ s : ℝ≥0, ∫⁻ ω : Ω,
              ENNReal.ofReal (Real.exp (-p.ρ / p.γ * (s : ℝ)) * (Y s ω) ^ α) ∂P ∂nnvolume := by
      dsimp only [L]
      rw [lintegral_const_mul _ hK_meas, lintegral_prod _ hK_meas.aemeasurable]
    have hslice (s : ℝ≥0) :
        (∫⁻ ω : Ω, ENNReal.ofReal (Real.exp (-p.ρ / p.γ * (s : ℝ)) * (Y s ω) ^ α) ∂P) =
          ENNReal.ofReal (Real.exp (-c₀ * (s : ℝ))) := by
      have hint : Integrable
          (fun ω : Ω ↦ Real.exp (-p.ρ / p.γ * (s : ℝ)) * (Y s ω) ^ α) P := by
        have heq : (fun ω : Ω ↦ Real.exp (-p.ρ / p.γ * (s : ℝ)) * (Y s ω) ^ α) =
            fun ω ↦ Real.exp (-p.ρ / p.γ * (s : ℝ)) *
              (geometricBrownianMotion 1 (-p.r) (-p.lam) W s ω) ^ α := by
          ext ω
          dsimp only [Y]
          rw [martingaleDeflator_eq_gbm]
        rw [heq]
        exact (hW.toIsPreBrownianReal.integrable_rpow_geometricBrownianMotion
          1 (-p.r) (-p.lam) α s).const_mul _
      have hnn : ∀ ω, 0 ≤ Real.exp (-p.ρ / p.γ * (s : ℝ)) * (Y s ω) ^ α := fun ω ↦
        mul_nonneg (Real.exp_pos _).le
          (Real.rpow_pos_of_pos (martingaleDeflator_pos p.r p.lam W s ω) _).le
      rw [← ofReal_integral_eq_lintegral_ofReal hint (.of_forall hnn), integral_const_mul]
      have hint_gbm : (∫ ω, (Y s ω) ^ α ∂P) =
          Real.exp ((α * (-p.r) + α * (α - 1) * (-p.lam) ^ 2 / 2) * (s : ℝ)) := by
        have heq : (fun ω ↦ (Y s ω) ^ α) =
            fun ω ↦ (geometricBrownianMotion 1 (-p.r) (-p.lam) W s ω) ^ α := by
          ext ω
          dsimp only [Y]
          rw [martingaleDeflator_eq_gbm]
        rw [heq, hW.toIsPreBrownianReal.integral_rpow_geometricBrownianMotion
          1 (-p.r) (-p.lam) α s, Real.one_rpow, one_mul]
      rw [hint_gbm, ← Real.exp_add]
      congr 2
      have hexp_alg : -p.ρ / p.γ + (α * (-p.r) + α * (α - 1) * (-p.lam) ^ 2 / 2) = -c₀ := by
        dsimp only [α, c₀]
        rw [optimalConsumptionProp_eq]
        field_simp [hγ0.ne']
        ring
      calc -p.ρ / p.γ * (s : ℝ) + (α * (-p.r) + α * (α - 1) * (-p.lam) ^ 2 / 2) * (s : ℝ)
          = (-p.ρ / p.γ + (α * (-p.r) + α * (α - 1) * (-p.lam) ^ 2 / 2)) * (s : ℝ) := by ring
        _ = -c₀ * (s : ℝ) := by rw [hexp_alg]
    rw [hL_prod, lintegral_congr hslice, lintegral_nnvolume_exp_mul_of_neg (by linarith),
      ← ENNReal.ofReal_mul (by positivity), neg_neg]
    congr 1
    have hc₀_inv : c₀⁻¹ = astar ^ (1 / p.γ) := by
      dsimp only [c₀, astar]
      rw [optimalConsumptionProp_def, ← Real.rpow_neg (optimalValueConstant_pos p).le, neg_neg]
    have hη_pow : η ^ α = astar ^ α * x ^ (1 - p.γ) := by
      dsimp only [η]
      rw [Real.mul_rpow ha_pos.le (Real.rpow_pos_of_pos hx _).le, ← Real.rpow_mul hx.le]
      congr 2
      dsimp only [α]
      field_simp [hγ0.ne']
      ring
    have ha_pow : astar ^ α * astar ^ (1 / p.γ) = astar := by
      rw [← Real.rpow_add ha_pos]
      have hexp : α + 1 / p.γ = 1 := by
        dsimp only [α]
        field_simp [hγ0.ne']
        ring
      rw [hexp, Real.rpow_one]
    calc (p.γ / (p.γ - 1) * η ^ α) * c₀⁻¹
        = (p.γ / (p.γ - 1) * (astar ^ α * x ^ (1 - p.γ))) * astar ^ (1 / p.γ) := by
          rw [hη_pow, hc₀_inv]
      _ = p.γ / (p.γ - 1) * (astar ^ α * astar ^ (1 / p.γ)) * x ^ (1 - p.γ) := by ring
      _ = p.γ / (p.γ - 1) * astar * x ^ (1 - p.γ) := by rw [ha_pow]
  have hsum_eq :
      ENNReal.ofReal (astar * x ^ (1 - p.γ) / (p.γ - 1)) + ENNReal.ofReal (astar * x ^ (1 - p.γ)) =
        ENNReal.ofReal (p.γ / (p.γ - 1) * astar * x ^ (1 - p.γ)) := by
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    field_simp [hγ1.ne']
    ring
  have hcomb :
      ENNReal.ofReal (astar * x ^ (1 - p.γ) / (p.γ - 1)) + ENNReal.ofReal (astar * x ^ (1 - p.γ)) ≤
        objectiveDisutility P p.ρ p.γ c + ENNReal.ofReal (astar * x ^ (1 - p.γ)) := by
    calc ENNReal.ofReal (astar * x ^ (1 - p.γ) / (p.γ - 1)) +
          ENNReal.ofReal (astar * x ^ (1 - p.γ))
        = ∫⁻ q : ℝ≥0 × Ω, L q ∂(nnvolume.prod P) := hsum_eq.trans hL_eval.symm
      _ ≤ objectiveDisutility P p.ρ p.γ c +
            ∫⁻ q : ℝ≥0 × Ω, ENNReal.ofReal (η * (Y q.1 q.2 * c q.1 q.2)) ∂(nnvolume.prod P) :=
          hint_mono
      _ ≤ objectiveDisutility P p.ρ p.γ c + ENNReal.ofReal (astar * x ^ (1 - p.γ)) :=
          add_le_add le_rfl hB_le
  exact (ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).mp hcomb

/-- Exact closed-form value disutility for every `x > 0` via Lemma 3.1 and the proportional
optimal feedback strategy:
`valueDisutility ... x = ENNReal.ofReal (optimalValueConstant p * x^{1 - γ} / (γ - 1))`. -/
theorem valueDisutility_eq_ofReal_optimal {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
    {P : Measure Ω} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hcW : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) (hWp : IsStronglyPredictable ℱ W)
    (p : MertonParams) {x : ℝ} (hx : 0 < x) :
    valueDisutility ℱ W P p.r p.σ p.lam p.ρ p.γ x =
      ENNReal.ofReal (optimalValueConstant p * x ^ (1 - p.γ) / (p.γ - 1)) := by
  have hγ0 : 0 < p.γ := by linarith [p.hγ]
  have hγ1 : 0 < p.γ - 1 := by linarith [p.hγ]
  refine le_antisymm ?_ ?_
  · let c₀ : ℝ := optimalConsumptionProp p
    let π₀ : ℝ := optimalPortfolioProp p
    have hc₀_pos : 0 < c₀ := optimalConsumptionProp_pos p
    have hadm := proportionalStrategy_isAdmissible hW hcW hWp p.r p.σ p.lam hx.le hc₀_pos.le π₀
    have hν_eq : proportionalDecayRate p.r p.σ p.lam p.ρ p.γ c₀ π₀ = -c₀ := by
      dsimp only [c₀, π₀]
      rw [proportionalDecayRate_def, optimalPortfolioProp_def, optimalConsumptionProp_eq]
      field_simp [hγ0.ne', p.hσ.ne']
      ring
    have hν_neg : proportionalDecayRate p.r p.σ p.lam p.ρ p.γ c₀ π₀ < 0 := by
      rw [hν_eq]
      linarith
    have hobj := proportionalStrategy_objectiveDisutility_of_neg
      hW hcW hWp p.r p.σ p.lam p.ρ p.hγ hx hc₀_pos π₀ hν_neg
    rw [hν_eq, neg_neg] at hobj
    have hc_pow : c₀ ^ (1 - p.γ) / c₀ = optimalValueConstant p := by
      conv_lhs =>
        lhs
        rw [show c₀ = optimalValueConstant p ^ (-(1 / p.γ)) from rfl,
          ← Real.rpow_mul (optimalValueConstant_pos p).le]
      conv_lhs =>
        rhs
        rw [show c₀ = optimalValueConstant p ^ (-(1 / p.γ)) from rfl]
      rw [← Real.rpow_sub (optimalValueConstant_pos p)]
      have hexp : -(1 / p.γ) * (1 - p.γ) - -(1 / p.γ) = 1 := by
        field_simp [hγ0.ne']
        ring
      rw [hexp, Real.rpow_one]
    have hobj_eq :
        objectiveDisutility P p.ρ p.γ
            (fun t ω ↦ c₀ * proportionalWealth p.r p.σ p.lam x c₀ π₀ W t ω) =
          ENNReal.ofReal (optimalValueConstant p * x ^ (1 - p.γ) / (p.γ - 1)) := by
      rw [hobj]
      congr 1
      calc c₀ ^ (1 - p.γ) * x ^ (1 - p.γ) / ((p.γ - 1) * c₀)
          = (c₀ ^ (1 - p.γ) / c₀) * x ^ (1 - p.γ) / (p.γ - 1) := by
            field_simp [hγ1.ne', hc₀_pos.ne']
        _ = optimalValueConstant p * x ^ (1 - p.γ) / (p.γ - 1) := by rw [hc_pow]
    rw [← hobj_eq, valueDisutility_def]
    exact iInf₂_le_of_le _ _ (iInf_le _ hadm)
  · rw [valueDisutility_def]
    exact le_iInf fun c ↦ le_iInf fun π ↦ le_iInf fun hadm ↦
      optimalValueConstant_le_objectiveDisutility hW hWp p hx hadm

end CoxHuangTheorems

end Papers.arxiv_2508_02596
