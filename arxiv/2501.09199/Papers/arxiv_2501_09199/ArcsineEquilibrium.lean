module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrei Martinez-Finkelshtein, Evgenii A.
   Rakhmanov, "Weighted equilibrium and the flow of derivatives of polynomials",
   arXiv:2501.09199, https://arxiv.org/abs/2501.09199. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2501_09199.ArcsinePotential
public import Papers.arxiv_2501_09199.EquilibriumUniqueness

import PaperLib.Analysis.Complex.LogarithmicCapacity.Basic
import PaperLib.Analysis.Complex.LogarithmicPotential.MinimumPrinciple
import PaperLib.Analysis.Complex.LogarithmicPotential.SpecialMeasures
import PaperLib.Analysis.Complex.LogarithmicPotential.Subharmonic
import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions

/-!
# Identification of the Arcsine Equilibrium Measure and Equilibrium Constant Identity

Formalization of `Lemma lemma:identifyequil` (`main.tex:240-245`) and `Lemma identityM`
(`\eqref{identityM}`, `\eqref{valueM}`, `main.tex:248-303`) of Martínez-Finkelshtein and Rakhmanov
(2025), *"Weighted equilibrium and the flow of derivatives of polynomials"*, `arXiv:2501.09199`.

## Main declarations

* `Papers.arxiv_2501_09199.hasFiniteLogEnergyOnIcc_muTMeasure`: finite shifted logarithmic energy
  of `muTMeasure t` for `t ∈ [0, 1)`.
* `Papers.arxiv_2501_09199.identifyEquilibrium_muT`: `muTMeasure t` equals
  `weightedEquilibriumMeasure (1 - t) (phiField t)` and `eqConstant (1 - t) (phiField t) =
  valueMExpr t` (`Lemma \ref{lemma:identifyequil}`).
* `Papers.arxiv_2501_09199.eqConstant_eq_intervalDirichletSol_infty_add_log_cap`: formula
  `m_{τ,φ} = u_φ(∞) + τ log(1 / cap(S))` whenever `supp(λ) = [a, b]` (`\eqref{identityM}`).
* `Papers.arxiv_2501_09199.eqConstant_phiField_eq`: closed-form value
  `m_{1-t, φ_t} = log 2 - ((1+t)/2) log(1+t) - ((1-t)/2) log(1-t)` (`\eqref{valueM}`).

## Source correspondence

Formalizes `Lemma \ref{lemma:identifyequil}` (`main.tex:240-245`) and `Lemma \ref{identityM}`
(`main.tex:248-303`) of `main.tex` under standard Lean axioms.

## Formalization Notes

None.
-/

public section

open Bornology Filter InnerProductSpace MeasureTheory Metric ProbabilityTheory Set TauCeti
  Topology
open scoped BigOperators ENNReal NNReal Real

namespace Papers.arxiv_2501_09199

/-! ### Part 1: Finite energy of `muTMeasure t` and `Lemma lemma:identifyequil` -/

/-- For `t ∈ [0, 1)`, `muTMeasure t` has finite shifted logarithmic energy on
`deltaSet = [-1, 1]`. -/
theorem hasFiniteLogEnergyOnIcc_muTMeasure {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    HasFiniteLogEnergyOnIcc (muTMeasure t) := by
  rcases eq_or_lt_of_le ht0 with rfl | htpos
  · rw [muTMeasure_zero]
    have hsupp : equilibriumArcsineMeasure deltaSetᶜ = 0 := by
      rw [deltaSet_def]; exact equilibriumArcsineMeasure_compl_Icc
    rw [hasFiniteLogEnergyOnIcc_iff]
    refine ⟨inferInstance, hsupp, ?_⟩
    rw [← shiftedLogEnergy_def, shiftedLogEnergy_eq_lintegral_lintegral]
    have hpt : ∀ x ∈ deltaSet,
        ∫⁻ y : ℝ, shiftedLogKernel x y ∂equilibriumArcsineMeasure =
          ENNReal.ofReal (2 * Real.log 2) := fun x hx ↦ by
      have heq := extLogPotential_eq_lintegral_shiftedLogKernel hsupp hx
      have hx_icc : x ∈ Set.Icc (-1 : ℝ) 1 := (mem_deltaSet_iff x).1 hx
      rw [extLogPotential_equilibriumArcsineMeasure_eq,
        logPotential_equilibriumArcsineMeasure_of_mem_Icc hx_icc, measure_univ, mul_one,
        EReal.coe_ennreal_ofReal, max_eq_left (Real.log_nonneg (by norm_num))] at heq
      by_cases htop : ∫⁻ y : ℝ, shiftedLogKernel x y ∂equilibriumArcsineMeasure = ⊤
      · rw [htop, EReal.coe_ennreal_top, EReal.top_sub_coe] at heq
        exact absurd heq (EReal.coe_ne_top _)
      · lift ∫⁻ y : ℝ, shiftedLogKernel x y ∂equilibriumArcsineMeasure to ℝ≥0 using htop with a ha
        rw [EReal.coe_nnreal_eq_coe_real, ← EReal.coe_sub, EReal.coe_eq_coe_iff] at heq
        have ha_real : (a : ℝ) = 2 * Real.log 2 := by linarith
        rw [← ha_real, ENNReal.ofReal_coe_nnreal]
    calc ∫⁻ x : ℝ, (∫⁻ y : ℝ, shiftedLogKernel x y ∂equilibriumArcsineMeasure)
            ∂equilibriumArcsineMeasure
        ≤ ∫⁻ _x : ℝ, ENNReal.ofReal (2 * Real.log 2) ∂equilibriumArcsineMeasure := by
          refine lintegral_mono_ae ?_
          filter_upwards [mem_ae_iff.2 hsupp] with x hx
          exact (hpt x hx).le
      _ = ENNReal.ofReal (2 * Real.log 2) * equilibriumArcsineMeasure Set.univ := lintegral_const _
      _ = ENNReal.ofReal (2 * Real.log 2) := by rw [measure_univ, mul_one]
      _ < ⊤ := ENNReal.ofReal_lt_top
  · obtain ⟨_, hc⟩ := muTMeasure_le_smul_uniformMeasure htpos
    exact hasFiniteLogEnergyOnIcc_of_le_smul_uniformMeasure hc

private lemma phiField_lintegral_muTMeasure_lt_top {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    ∫⁻ x in deltaSet, (phiField t x).toENNReal ∂(muTMeasure t) < ⊤ := by
  have : IsFiniteMeasure (muTMeasure t) := (isMassSupported_muTMeasure ht0 ht1).isFiniteMeasure
  rcases eq_or_lt_of_le ht0 with rfl | htpos
  · simp [phiField_zero]
  · let s : ℝ := Real.sqrt (1 - t ^ 2)
    have hs_sq : s ^ 2 = 1 - t ^ 2 := Real.sq_sqrt (by nlinarith)
    have hs_lt : s < 1 := Real.sqrt_lt' one_pos |>.2 (by nlinarith)
    let C : ℝ := (t / 2) * Real.log (1 / t ^ 2)
    calc ∫⁻ x in deltaSet, (phiField t x).toENNReal ∂(muTMeasure t)
        ≤ ∫⁻ _x in deltaSet, ENNReal.ofReal C ∂(muTMeasure t) := by
          refine setLIntegral_mono_ae measurable_const.aemeasurable ?_
          filter_upwards [mem_ae_iff.2 (muTMeasure_compl_Icc_sqrt_eq_zero t)] with x hx _
          have hx_abs : |x| ≤ s := abs_le.2 hx
          have hx_Ioo : x ∈ Set.Ioo (-1 : ℝ) 1 := abs_lt.1 (hx_abs.trans_lt hs_lt)
          have hx_sq : x ^ 2 ≤ s ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg x]
          have h1x_pos : 0 < 1 - x ^ 2 := by nlinarith [hs_sq]
          have ht2_pos : 0 < t ^ 2 := sq_pos_of_pos htpos
          have h1x_ge : t ^ 2 ≤ 1 - x ^ 2 := by linarith [hs_sq]
          have habs : |x ^ 2 - 1| = 1 - x ^ 2 := by rw [abs_sub_comm, abs_of_pos h1x_pos]
          have hlog_le : Real.log (1 / |x ^ 2 - 1|) ≤ Real.log (1 / t ^ 2) := by
            rw [habs, one_div, one_div]
            exact Real.log_le_log (inv_pos.2 h1x_pos) (inv_anti₀ ht2_pos h1x_ge)
          have hle_C : (phiField t x) ≤ (C : EReal) := by
            rw [phiField_of_mem_Ioo hx_Ioo, EReal.coe_le_coe_iff]
            exact mul_le_mul_of_nonneg_left hlog_le (by linarith)
          exact (EReal.toENNReal_le_toENNReal hle_C).trans_eq (by simp)
      _ = ENNReal.ofReal C * muTMeasure t deltaSet := setLIntegral_const _ _
      _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)

/-- **Identification of the weighted equilibrium measure `μ_t`**
(`Lemma \ref{lemma:identifyequil}`): for `t ∈ [0, 1)`, `muTMeasure t` equals
`weightedEquilibriumMeasure (1 - t) (phiField t)` and
`eqConstant (1 - t) (phiField t) = valueMExpr t`. -/
theorem identifyEquilibrium_muT {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    muTMeasure t = weightedEquilibriumMeasure (1 - t) (phiField t) ∧
      eqConstant (1 - t) (phiField t) = valueMExpr t := by
  set τ : ℝ := 1 - t
  have hτ : 0 < τ := sub_pos.2 ht1
  set φ : ℝ → EReal := phiField t
  have hφ : IsContinuousField φ := isContinuousField_phiField ht0
  have hφ_adm : IsAdmissibleField φ := hφ.isAdmissibleField
  set eqm := weightedEquilibriumMeasure τ φ
  have hμ_supp : IsMassSupported τ (muTMeasure t) deltaSet := isMassSupported_muTMeasure ht0 ht1
  have heqm_supp : IsMassSupported τ eqm deltaSet :=
    isMassSupported_weightedEquilibriumMeasure hτ hφ_adm
  have hμ_fin : HasFiniteLogEnergyOnIcc (muTMeasure t) := hasFiniteLogEnergyOnIcc_muTMeasure ht0 ht1
  have heqm_fin : HasFiniteLogEnergyOnIcc eqm :=
    hasFiniteLogEnergyOnIcc_weightedEquilibriumMeasure hτ hφ_adm
  obtain ⟨_, hμ_m, hμ_univ, hμ_compl⟩ := (isMassSupported_iff τ (muTMeasure t) deltaSet).1 hμ_supp
  obtain ⟨_, heqm_m, heqm_univ, heqm_compl⟩ := (isMassSupported_iff τ eqm deltaSet).1 heqm_supp
  have hμ_P : ∫⁻ x in deltaSet, (φ x).toENNReal ∂(muTMeasure t) < ⊤ :=
    phiField_lintegral_muTMeasure_lt_top ht0 ht1
  have hμ_we : weightedEnergy φ (muTMeasure t) < ⊤ :=
    (weightedEnergy_lt_top_iff hφ_adm hμ_compl).2 ⟨hμ_fin, hμ_P⟩
  have heqm_we : weightedEnergy φ eqm < ⊤ :=
    weightedEnergy_weightedEquilibriumMeasure_lt_top hτ hφ_adm
  have heqm_P : ∫⁻ x in deltaSet, (φ x).toENNReal ∂eqm < ⊤ :=
    ((weightedEnergy_lt_top_iff hφ_adm heqm_compl).1 heqm_we).2
  have hvar1 : τ * eqConstant τ φ ≤
      logMutualEnergy eqm (muTMeasure t) + fieldIntegral φ (muTMeasure t) :=
    weightedEquilibrium_le_integral_of_finiteEnergy hτ hφ_adm hμ_supp hμ_fin hμ_we
  obtain ⟨_, _, hμ_en⟩ := (hasFiniteLogEnergyOnIcc_iff (muTMeasure t)).1 hμ_fin
  rw [← shiftedLogEnergy_def] at hμ_en
  have hton_μμ := tonelli_extLogPotential_of_hasFiniteLogEnergy hμ_compl hμ_compl hμ_en
  obtain ⟨hae_φμ, hint_φμ, hfield_μ⟩ := fieldIntegral_eq_integral_rep_of_lt_top hφ_adm hμ_compl hμ_P
  have hae_potμ : ∀ᵐ x : ℝ ∂(muTMeasure t),
      extLogPotential (muTMeasure t) (x : ℂ) < ⊤ ∧ ⊥ < extLogPotential (muTMeasure t) (x : ℂ) := by
    filter_upwards with x
    rw [extLogPotential_muTMeasure ht0 ht1 (x : ℂ)]
    exact ⟨EReal.coe_lt_top _, EReal.bot_lt_coe _⟩
  have hint_potμ : Integrable (fun x : ℝ ↦ (extLogPotential (muTMeasure t) (x : ℂ)).toReal)
      (muTMeasure t) := by
    have hprod := integrable_neg_log_abs_sub_prod_of_shiftedLogEnergy hμ_compl hμ_compl hμ_en
    refine hprod.integral_prod_left.congr ?_
    filter_upwards with x
    rw [extLogPotential_muTMeasure ht0 ht1 (x : ℂ), EReal.toReal_coe, logPotential_def]
    refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
    dsimp only; rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  have hval_eq_sum :
      logEnergy (muTMeasure t) + fieldIntegral φ (muTMeasure t) = τ * valueMExpr t := by
    have hae_sum : ∀ᵐ x : ℝ ∂(muTMeasure t),
        (extLogPotential (muTMeasure t) (x : ℂ)).toReal + (φ x).toReal = valueMExpr t := by
      filter_upwards [mem_ae_iff.2 (muTMeasure_compl_Icc_sqrt_eq_zero t), hae_potμ, hae_φμ]
        with x hx ⟨hlt1, hbot1⟩ ⟨hlt2, hbot2⟩
      have heq := logPotential_muTMeasure_add_phiField_eq ht0 ht1 (abs_le.2 hx)
      change extLogPotential (muTMeasure t) (x : ℂ) + φ x = (valueMExpr t : EReal) at heq
      rw [← EReal.coe_toReal hlt1.ne hbot1.ne', ← EReal.coe_toReal hlt2.ne hbot2.ne',
        ← EReal.coe_add, EReal.coe_eq_coe_iff] at heq
      exact heq
    have hint_eq := integral_congr_ae hae_sum
    rw [integral_add hint_potμ hint_φμ, integral_const, smul_eq_mul,
      hμ_supp.measureReal_univ] at hint_eq
    rw [logEnergy_def, hton_μμ.1, hfield_μ, hint_eq]
  have hen_μeq : shiftedLogEnergy (muTMeasure t) eqm < ⊤ :=
    shiftedLogEnergy_lt_top_of_hasFiniteLogEnergyOnIcc hμ_fin heqm_fin
  have hton_eqμ := tonelli_extLogPotential_of_hasFiniteLogEnergy heqm_compl hμ_compl
    (by rwa [shiftedLogEnergy_symm])
  have hcomm_μeq : logMutualEnergy eqm (muTMeasure t) = logMutualEnergy (muTMeasure t) eqm :=
    logMutualEnergy_comm_of_shiftedLogEnergy heqm_compl hμ_compl (by rwa [shiftedLogEnergy_symm])
  obtain ⟨hae_φeq, hint_φeq, hfield_eq⟩ := fieldIntegral_eq_integral_rep_of_lt_top hφ_adm heqm_compl
    heqm_P
  have hae_pot_eq : ∀ᵐ x : ℝ ∂eqm,
      extLogPotential (muTMeasure t) (x : ℂ) < ⊤ ∧ ⊥ < extLogPotential (muTMeasure t) (x : ℂ) := by
    filter_upwards with x
    rw [extLogPotential_muTMeasure ht0 ht1 (x : ℂ)]
    exact ⟨EReal.coe_lt_top _, EReal.bot_lt_coe _⟩
  have hint_pot_eq : Integrable (fun x : ℝ ↦ (extLogPotential (muTMeasure t) (x : ℂ)).toReal)
      eqm := by
    have hprod := integrable_neg_log_abs_sub_prod_of_shiftedLogEnergy heqm_compl hμ_compl
      (by rwa [shiftedLogEnergy_symm])
    refine hprod.integral_prod_left.congr ?_
    filter_upwards with x
    rw [extLogPotential_muTMeasure ht0 ht1 (x : ℂ), EReal.toReal_coe, logPotential_def]
    refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
    dsimp only; rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  have hvar2 :
      τ * valueMExpr t ≤ logMutualEnergy (muTMeasure t) eqm + fieldIntegral φ eqm := by
    have hae_le : ∀ᵐ x : ℝ ∂eqm,
        valueMExpr t ≤ (extLogPotential (muTMeasure t) (x : ℂ)).toReal + (φ x).toReal := by
      filter_upwards [mem_ae_iff.2 heqm_compl, hae_pot_eq, hae_φeq]
        with x hx ⟨hlt1, hbot1⟩ ⟨hlt2, hbot2⟩
      have hle := valueMExpr_le_logPotential_muTMeasure_add_phiField ht0 ht1 hx
      change (valueMExpr t : EReal) ≤ extLogPotential (muTMeasure t) (x : ℂ) + φ x at hle
      rw [← EReal.coe_toReal hlt1.ne hbot1.ne', ← EReal.coe_toReal hlt2.ne hbot2.ne',
        ← EReal.coe_add, EReal.coe_le_coe_iff] at hle
      exact hle
    have hint_sum : Integrable
        (fun x : ℝ ↦ (extLogPotential (muTMeasure t) (x : ℂ)).toReal + (φ x).toReal) eqm :=
      hint_pot_eq.add hint_φeq
    have hint_le := integral_mono_ae (integrable_const _) hint_sum hae_le
    rw [integral_const, smul_eq_mul, heqm_supp.measureReal_univ,
      integral_add hint_pot_eq hint_φeq, ← hton_eqμ.1, ← hfield_eq, hcomm_μeq] at hint_le
    exact hint_le
  have hm_eq : τ * eqConstant τ φ = logEnergy eqm + fieldIntegral φ eqm := by
    rw [eqConstant_def, ← mul_assoc, mul_inv_cancel₀ hτ.ne', one_mul]
  have hμ_eq : muTMeasure t = eqm := by
    by_contra hne
    have hpos := logEnergy_add_sub_two_mul_pos_of_hasFiniteLogEnergyOnIcc hμ_fin heqm_fin hne
      (hμ_univ.trans heqm_univ.symm)
    linarith
  refine ⟨hμ_eq, ?_⟩
  have hmul_eq : τ * eqConstant τ φ = τ * valueMExpr t := by
    rw [hm_eq, ← hμ_eq, hval_eq_sum]
  exact mul_left_cancel₀ hτ.ne' hmul_eq

/-! ### Part 2: General `eqConstant` identity (`Lemma identityM`) -/

private lemma ext_dirichlet_boundary_tendsto_zero {a b : ℝ} (hab : a < b) {x : ℝ}
    (hx : x ∈ Set.Icc a b) :
    Tendsto (fun z : ℂ ↦ Real.log ‖intervalInvJoukowsky a b z‖)
      (𝓝[(Complex.ofReal '' Set.Icc a b)ᶜ] (x : ℂ)) (𝓝 0) := by
  have hba : 0 < b - a := sub_pos.2 hab
  let aff : ℂ → ℂ := fun z ↦ (2 * z - ((a + b : ℝ) : ℂ)) / ((b - a : ℝ) : ℂ)
  let u₀ : ℝ := (2 * x - (a + b)) / (b - a)
  have hu₀ : u₀ ∈ Set.Icc (-1 : ℝ) 1 :=
    ⟨(le_div_iff₀ hba).2 (by linarith [hx.1]), (div_le_one hba).2 (by linarith [hx.2])⟩
  have haff_x : aff (x : ℂ) = (u₀ : ℂ) := by dsimp [aff, u₀]; push_cast; rfl
  have haff_cont : Continuous aff := ((continuous_id.const_mul 2).sub continuous_const).div_const _
  have haff_tend : Tendsto aff (𝓝[(Complex.ofReal '' Set.Icc a b)ᶜ] (x : ℂ)) (𝓝 (u₀ : ℂ)) :=
    haff_x ▸ (haff_cont.tendsto (x : ℂ)).mono_left nhdsWithin_le_nhds
  have hnorm_rad :
      Tendsto (fun z : ℂ ↦ Complex.joukowskyOuterRadius (aff z))
        (𝓝[(Complex.ofReal '' Set.Icc a b)ᶜ] (x : ℂ)) (𝓝 1) := by
    have hR : Complex.joukowskyOuterRadius (u₀ : ℂ) = 1 := by
      have hsum : (‖(u₀ : ℂ) + 1‖ + ‖(u₀ : ℂ) - 1‖) / 2 = 1 := by
        rw [← Complex.ofReal_one, ← Complex.ofReal_add, ← Complex.ofReal_sub, Complex.norm_real,
          Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_nonneg (by linarith [hu₀.1]), abs_of_nonpos (by linarith [hu₀.2])]
        ring
      rw [Complex.joukowskyOuterRadius_def, hsum]; norm_num
    exact hR ▸ (Complex.continuous_joukowskyOuterRadius.tendsto (u₀ : ℂ)).comp haff_tend
  have hev : (fun z : ℂ ↦ ‖intervalInvJoukowsky a b z‖) =ᶠ[𝓝[(Complex.ofReal '' Set.Icc a b)ᶜ]
      (x : ℂ)] fun z : ℂ ↦ Complex.joukowskyOuterRadius (aff z) := by
    filter_upwards [self_mem_nhdsWithin] with z hz
    have hnot : aff z ∉ Complex.ofReal '' Set.Icc (-1 : ℝ) 1 := by
      rintro ⟨u, hu, heq⟩
      apply hz
      refine ⟨(a + b) / 2 + (b - a) / 2 * u, ⟨by nlinarith [hu.1], by nlinarith [hu.2]⟩, ?_⟩
      have hmul := congrArg (· * ((b - a : ℝ) : ℂ)) heq
      rw [div_mul_cancel₀ _ (Complex.ofReal_ne_zero.2 hba.ne')] at hmul
      push_cast at hmul ⊢; linear_combination hmul / 2
    rw [intervalInvJoukowsky_def]
    exact (Complex.joukowskyOuterRadius_eq_norm_of_one_le
      (Complex.one_lt_norm_invJoukowsky hnot).le
      (by rw [Complex.joukowsky_def]; exact Complex.invJoukowsky_add_inv_div_two hnot)).symm
  have hnorm_tend := hnorm_rad.congr' hev.symm
  simpa [Function.comp_def, Real.log_one] using
    (Real.continuousAt_log one_ne_zero).tendsto.comp hnorm_tend

/-- **General equilibrium constant identity** (`\eqref{identityM}`): when `φ` is continuous on `Δ`
(`IsContinuousField φ`), `τ > 0`, and `supp(λ_{τ,φ}) = [a, b]` is a closed interval,
`m_{τ,φ} = u_φ(∞) + τ log(1 / cap([a, b]))`. -/
theorem eqConstant_eq_intervalDirichletSol_infty_add_log_cap {τ : ℝ} (hτ : 0 < τ)
    {φ : ℝ → EReal} (hφ : IsContinuousField φ) {a b : ℝ}
    (hS : (weightedEquilibriumMeasure τ φ).support = Set.Icc a b) :
    eqConstant τ φ =
      intervalDirichletSol_infty a b (fun x : ℝ ↦ (φ x).toReal) +
        τ * Real.log (1 / Complex.logCapacity (Complex.ofReal '' Set.Icc a b)) := by
  set eqm := weightedEquilibriumMeasure τ φ
  set m := eqConstant τ φ
  have heqm_supp := isMassSupported_weightedEquilibriumMeasure hτ hφ.isAdmissibleField
  have heqm_fin := hasFiniteLogEnergyOnIcc_weightedEquilibriumMeasure hτ hφ.isAdmissibleField
  obtain ⟨_, heqm_m, heqm_univ, heqm_compl⟩ := (isMassSupported_iff τ eqm deltaSet).1 heqm_supp
  obtain ⟨hpot_cont, hpot_eq⟩ := continuous_logPotential_weightedEquilibrium hτ hφ
  obtain ⟨_, hφ_bot, _⟩ := (isContinuousField_iff φ).1 hφ
  have hS_sub : Set.Icc a b ⊆ deltaSet := by
    rw [← hS]; exact heqm_supp.support_subset isClosed_deltaSet
  have hS_ne : eqm.support.Nonempty := by
    by_contra hem
    rw [Set.not_nonempty_iff_eq_empty] at hem
    have h0 : eqm Set.univ = 0 := by
      have hc := Measure.measure_compl_support (μ := eqm)
      rwa [hem, Set.compl_empty] at hc
    rw [heqm_univ] at h0
    exact (ENNReal.ofReal_pos.2 hτ).ne' h0
  have hab_le : a ≤ b := by
    rw [hS] at hS_ne
    obtain ⟨x₀, hx₀⟩ := hS_ne
    exact hx₀.1.trans hx₀.2
  have hab : a < b := by
    by_contra hnot
    have heq_ab : a = b := le_antisymm hab_le (not_lt.1 hnot)
    subst heq_ab
    have hnull_sing : NullSingletonClass eqm :=
      nullSingletonClass_of_hasFiniteLogEnergyOnIcc heqm_fin
    have hcompl : eqm {a}ᶜ = 0 := by
      have hc := Measure.measure_compl_support (μ := eqm)
      rwa [hS, Set.Icc_self] at hc
    have h0 : eqm Set.univ = 0 := by
      have hadd := measure_add_measure_compl (μ := eqm) (measurableSet_singleton a)
      rw [measure_singleton, hcompl, add_zero] at hadd
      exact hadd.symm
    rw [heqm_univ] at h0
    exact (ENNReal.ofReal_pos.2 hτ).ne' h0
  have hba : 0 < b - a := sub_pos.2 hab
  let g : ℝ → ℝ := fun x ↦ (φ x).toReal
  have hg_eq : ∀ x ∈ Set.Icc a b, logPotential eqm (x : ℂ) + g x = m := fun x hx ↦ by
    have hxS : x ∈ eqm.support := by rw [hS]; exact hx
    have hsum := extLogPotential_weightedEquilibrium_add_field_eq_on_support hτ hφ x hxS
    rw [hpot_eq (x : ℂ)] at hsum
    have hbot_φ : φ x ≠ ⊥ := (hφ_bot x (hS_sub hx)).ne'
    have hntop_φ : φ x ≠ ⊤ := fun h ↦ by
      rw [h, EReal.coe_add_top] at hsum; exact EReal.top_ne_coe _ hsum
    dsimp only [g]
    rw [← EReal.coe_toReal hntop_φ hbot_φ, ← EReal.coe_add, EReal.coe_eq_coe_iff] at hsum
    exact hsum
  have hg_cont : ContinuousOn g (Set.Icc a b) := by
    have heq : Set.EqOn g (fun x : ℝ ↦ m - logPotential eqm (x : ℂ)) (Set.Icc a b) :=
      fun x hx ↦ by linarith [hg_eq x hx]
    exact (continuousOn_const.sub (hpot_cont.comp Complex.continuous_ofReal).continuousOn).congr heq
  let Ω : Set ℂ := (Complex.ofReal '' Set.Icc a b)ᶜ
  have hΩ_open : IsOpen Ω := (isCompact_Icc.image Complex.continuous_ofReal).isClosed.isOpen_compl
  have hΩ_cob : Ω ∈ cobounded ℂ :=
    Metric.cobounded_eq_cocompact (α := ℂ) ▸
      (isCompact_Icc.image Complex.continuous_ofReal).compl_mem_cocompact
  let aff : ℂ → ℂ := fun z ↦ (2 * z - ((a + b : ℝ) : ℂ)) / ((b - a : ℝ) : ℂ)
  have haff_maps : MapsTo aff Ω (Complex.ofReal '' Set.Icc (-1 : ℝ) 1)ᶜ := fun z hz hmem ↦ by
    apply hz
    rcases hmem with ⟨u, hu, heq⟩
    refine ⟨(a + b) / 2 + (b - a) / 2 * u, ⟨by nlinarith [hu.1], by nlinarith [hu.2]⟩, ?_⟩
    have hmul := congrArg (· * ((b - a : ℝ) : ℂ)) heq
    rw [div_mul_cancel₀ _ (Complex.ofReal_ne_zero.2 hba.ne')] at hmul
    push_cast at hmul ⊢; linear_combination hmul / 2
  have hw_gt : ∀ z ∈ Ω, 1 < ‖intervalInvJoukowsky a b z‖ := fun z hz ↦ by
    rw [intervalInvJoukowsky_def]
    exact Complex.one_lt_norm_invJoukowsky (haff_maps hz)
  let H : ℂ → ℝ := fun z ↦
    logPotential eqm z + τ * Real.log ‖intervalInvJoukowsky a b z‖ + intervalDirichletSol a b g z
  have hH_harm : HarmonicOnNhd H Ω := by
    have h1 : HarmonicOnNhd (logPotential eqm) Ω := by
      refine (harmonicOnNhd_logPotential_compl isCompact_Icc ?_).mono fun _ hz ↦ hz
      have hc := Measure.measure_compl_support (μ := eqm)
      rwa [hS] at hc
    have h2 : HarmonicOnNhd (fun z : ℂ ↦ τ * Real.log ‖intervalInvJoukowsky a b z‖) Ω := by
      have hdiff : DifferentiableOn ℂ (intervalInvJoukowsky a b) Ω := by
        have haff_d : DifferentiableOn ℂ aff Ω :=
          (((differentiableOn_id.const_mul 2).sub_const _).div_const _)
        exact (Complex.differentiableOn_invJoukowsky.comp haff_d haff_maps).congr
          fun z _ ↦ intervalInvJoukowsky_def a b z
      have hlog : HarmonicOnNhd (fun z : ℂ ↦ Real.log ‖intervalInvJoukowsky a b z‖) Ω :=
        fun z hz ↦ ((hdiff.analyticAt (hΩ_open.mem_nhds hz)).harmonicAt_log_norm
          (norm_pos_iff.1 (zero_lt_one.trans (hw_gt z hz))))
      exact hlog.const_smul (c := τ)
    have h3 : HarmonicOnNhd (intervalDirichletSol a b g) Ω :=
      harmonicOnNhd_intervalDirichletSol hab g hg_cont
    exact (h1.add h2).add h3
  have hH_bdry : ∀ x ∈ Set.Icc a b, Tendsto H (𝓝[Ω] (x : ℂ)) (𝓝 m) := fun x hx ↦ by
    have h1 : Tendsto (logPotential eqm) (𝓝[Ω] (x : ℂ)) (𝓝 (logPotential eqm (x : ℂ))) :=
      (hpot_cont.tendsto (x : ℂ)).mono_left nhdsWithin_le_nhds
    have h2 : Tendsto (fun z : ℂ ↦ τ * Real.log ‖intervalInvJoukowsky a b z‖)
        (𝓝[Ω] (x : ℂ)) (𝓝 0) := by
      simpa using tendsto_const_nhds.mul (ext_dirichlet_boundary_tendsto_zero hab hx)
    have h3 : Tendsto (intervalDirichletSol a b g) (𝓝[Ω] (x : ℂ)) (𝓝 (g x)) :=
      tendsto_intervalDirichletSol_nhdsWithin hab hg_cont hx
    have hm' : logPotential eqm (x : ℂ) + g x = m := hg_eq x hx
    simpa [H, hm'] using (h1.add h2).add h3
  let L : ℝ :=
    intervalDirichletSol_infty a b g +
      τ * Real.log (1 / Complex.logCapacity (Complex.ofReal '' Set.Icc a b))
  have hH_inf : Tendsto H (cobounded ℂ) (𝓝 L) := by
    have hcap_eq : 1 / Complex.logCapacity (Complex.ofReal '' Set.Icc a b) = 4 / (b - a) := by
      rw [Complex.logCapacity_ofReal_Icc hab.le]; field_simp [hba.ne']
    let ν : Measure ℝ := ENNReal.ofReal τ • Measure.dirac (0 : ℝ)
    have : IsFiniteMeasure ν := ⟨by simp [ν]⟩
    have hν_icc : ν (Set.Icc (-1 : ℝ) 1)ᶜ = 0 := by
      simp [ν, Measure.dirac_apply' _ measurableSet_Icc.compl]
    have heqm_icc : eqm (Set.Icc (-1 : ℝ) 1)ᶜ = 0 := by rwa [← deltaSet_def]
    have hmass : ν Set.univ = eqm Set.univ := by simp [ν, heqm_univ]
    have htend_sub : Tendsto (fun z : ℂ ↦ logPotential eqm z - logPotential ν z)
        (cobounded ℂ) (𝓝 0) := by
      simpa [Metric.cobounded_eq_cocompact] using
        PaperLib.MeasureTheory.tendsto_logPotential_sub_cocompact
          isCompact_Icc isCompact_Icc hν_icc heqm_icc hmass
    have hpot_z : Tendsto (fun z : ℂ ↦ logPotential eqm z + τ * Real.log ‖z‖)
        (cobounded ℂ) (𝓝 0) := by
      refine htend_sub.congr' ?_
      filter_upwards [eventually_ne_of_tendsto_norm_atTop tendsto_norm_cobounded_atTop 0]
        with z _
      have hν_val : logPotential ν z = -(τ * Real.log ‖z‖) := by
        rw [logPotential_def, integral_smul_measure, ENNReal.toReal_ofReal hτ.le, smul_eq_mul,
          integral_dirac _ 0]
        simp [mul_neg]
      rw [hν_val]; ring
    have haff_cb : Tendsto aff (cobounded ℂ) (cobounded ℂ) := by
      rw [← tendsto_norm_atTop_iff_cobounded] at *
      have h2 : Tendsto (fun z : ℂ ↦ ‖2 * z - ((a + b : ℝ) : ℂ)‖) (cobounded ℂ) atTop := by
        refine tendsto_atTop_mono (fun z ↦ ?_)
          ((tendsto_norm_cobounded_atTop.const_mul_atTop two_pos).atTop_add
            (tendsto_const_nhds (x := -‖((a + b : ℝ) : ℂ)‖)))
        calc 2 * ‖z‖ + (-‖((a + b : ℝ) : ℂ)‖) = ‖2 * z‖ - ‖((a + b : ℝ) : ℂ)‖ := by simp; ring
          _ ≤ ‖2 * z - ((a + b : ℝ) : ℂ)‖ := norm_sub_norm_le _ _
      refine (h2.atTop_div_const hba).congr fun z ↦ ?_
      dsimp only [aff]
      rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hba]
    have haff_div : Tendsto (fun z : ℂ ↦ aff z / z) (cobounded ℂ)
        (𝓝 (2 / ((b - a : ℝ) : ℂ))) := by
      have h0 : Tendsto (fun z : ℂ ↦ 2 - ((a + b : ℝ) : ℂ) / z) (cobounded ℂ) (𝓝 2) := by
        have hinv : Tendsto (fun z : ℂ ↦ ((a + b : ℝ) : ℂ) / z) (cobounded ℂ) (𝓝 0) := by
          simpa [div_eq_mul_inv] using
            (tendsto_const_nhds (x := ((a + b : ℝ) : ℂ))).mul Filter.tendsto_inv₀_cobounded
        simpa using (tendsto_const_nhds (x := (2 : ℂ))).sub hinv
      refine (h0.div_const ((b - a : ℝ) : ℂ)).congr' ?_
      filter_upwards [eventually_ne_of_tendsto_norm_atTop tendsto_norm_cobounded_atTop 0]
        with z hz
      dsimp only [aff]; field_simp [hz]
    have hw_div : Tendsto (fun z : ℂ ↦ intervalInvJoukowsky a b z / z) (cobounded ℂ)
        (𝓝 ((4 / (b - a) : ℝ) : ℂ)) := by
      have hmul := (Complex.tendsto_invJoukowsky_div_id.comp haff_cb).mul haff_div
      have hlim_eq : (2 : ℂ) * (2 / ((b - a : ℝ) : ℂ)) = ((4 / (b - a) : ℝ) : ℂ) := by
        push_cast; ring
      rw [hlim_eq] at hmul
      refine hmul.congr' ?_
      filter_upwards [eventually_ne_of_tendsto_norm_atTop tendsto_norm_cobounded_atTop 0,
        haff_cb.eventually (eventually_ne_of_tendsto_norm_atTop tendsto_norm_cobounded_atTop 0)]
        with z hz haffz
      rw [intervalInvJoukowsky_def]
      dsimp only [Function.comp_def]
      rw [div_mul_div_cancel₀ haffz]
    have hlog_div : Tendsto (fun z : ℂ ↦ τ * Real.log ‖intervalInvJoukowsky a b z / z‖)
        (cobounded ℂ) (𝓝 (τ * Real.log (4 / (b - a)))) := by
      have hnorm := hw_div.norm
      have h4_pos : (0 : ℝ) < 4 / (b - a) := by positivity
      have hnorm_eq : ‖((4 / (b - a) : ℝ) : ℂ)‖ = 4 / (b - a) := by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos h4_pos]
      rw [hnorm_eq] at hnorm
      exact tendsto_const_nhds.mul ((Real.continuousAt_log h4_pos.ne').tendsto.comp hnorm)
    have hdir := tendsto_intervalDirichletSol_cobounded hab hg_cont
    have hsum := (hpot_z.add hlog_div).add hdir
    have hL_eq : 0 + τ * Real.log (4 / (b - a)) + intervalDirichletSol_infty a b g = L := by
      dsimp only [L]; rw [hcap_eq]; ring
    rw [hL_eq] at hsum
    refine hsum.congr' ?_
    filter_upwards [eventually_ne_of_tendsto_norm_atTop tendsto_norm_cobounded_atTop 0, hΩ_cob]
      with z hz0 hzΩ
    have hw_ne : intervalInvJoukowsky a b z ≠ 0 :=
      norm_pos_iff.1 (zero_lt_one.trans (hw_gt z hzΩ))
    have hfac : ‖intervalInvJoukowsky a b z‖ = ‖intervalInvJoukowsky a b z / z‖ * ‖z‖ := by
      rw [norm_div, div_mul_cancel₀ _ (norm_ne_zero_iff.2 hz0)]
    have hlog_split : Real.log ‖intervalInvJoukowsky a b z‖ =
        Real.log ‖intervalInvJoukowsky a b z / z‖ + Real.log ‖z‖ := by
      rw [hfac, Real.log_mul (norm_ne_zero_iff.2 (div_ne_zero hw_ne hz0))
        (norm_ne_zero_iff.2 hz0)]
    dsimp only [H]
    rw [hlog_split]
    ring
  have hH_bdd : ∃ B : ℝ, ∀ z ∈ Ω, |H z - m| ≤ B := by
    classical
    have hball_mem : H ⁻¹' Metric.ball L 1 ∈ cobounded ℂ :=
      hH_inf (Metric.ball_mem_nhds L zero_lt_one)
    obtain ⟨R₁, -, hR₁⟩ := Filter.hasBasis_cobounded_norm.mem_iff.1 hball_mem
    let Hext : ℂ → ℝ := fun z ↦ if z ∈ Ω then H z else m
    have hHext_cont : Continuous Hext := by
      rw [continuous_iff_continuousAt]
      intro z
      by_cases hz : z ∈ Ω
      · exact ((hH_harm z hz).1.continuousAt.congr (by
          filter_upwards [hΩ_open.mem_nhds hz] with y hy; simp [Hext, hy]))
      · have hz_mem : z ∈ Complex.ofReal '' Set.Icc a b := by
          rwa [Set.mem_compl_iff, not_not] at hz
        rcases hz_mem with ⟨x, hx, rfl⟩
        rw [ContinuousAt, show Hext (x : ℂ) = m by simp [Hext, hz]]
        rw [Metric.tendsto_nhds]
        intro ε hε
        obtain ⟨r, hr, hr_ball⟩ :=
          Metric.mem_nhdsWithin_iff.1 (hH_bdry x hx (Metric.ball_mem_nhds m hε))
        rw [Metric.eventually_nhds_iff]
        refine ⟨r, hr, fun y hy ↦ ?_⟩
        by_cases hyΩ : y ∈ Ω
        · simpa [Hext, hyΩ] using hr_ball ⟨hy, hyΩ⟩
        · simpa [Hext, hyΩ, dist_self] using hε
    obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : ℂ) (max R₁ 0)).exists_bound_of_continuousOn
      hHext_cont.continuousOn
    refine ⟨max (|L| + 1 + |m|) (C + |m|), fun z hzΩ ↦ ?_⟩
    rcases le_or_gt ‖z‖ (max R₁ 0) with hle | hgt
    · have hz_C : |H z| ≤ C := by
        simpa [Hext, hzΩ, Real.norm_eq_abs] using hC z (mem_closedBall_zero_iff.2 hle)
      exact (abs_sub (H z) m).trans (by linarith [le_max_right (|L| + 1 + |m|) (C + |m|)])
    · have hz_R₁ : R₁ ≤ ‖z‖ := (le_max_left R₁ 0).trans hgt.le
      have hL1 : |H z - L| < 1 := by simpa [Real.dist_eq] using hR₁ hz_R₁
      have hHm : |H z - m| ≤ |H z - L| + |L| + |m| := by
        calc |H z - m| = |(H z - L) + (L - m)| := by ring_nf
          _ ≤ |H z - L| + |L - m| := abs_add_le _ _
          _ ≤ |H z - L| + (|L| + |m|) := by linarith [abs_sub L m]
          _ = |H z - L| + |L| + |m| := by ring
      exact hHm.trans (by linarith [le_max_left (|L| + 1 + |m|) (C + |m|)])
  obtain ⟨B, hB⟩ := hH_bdd
  have hlog_inf : Tendsto (fun z : ℂ ↦ Real.log ‖intervalInvJoukowsky a b z‖)
      (cobounded ℂ) atTop := by
    have hw_cb : Tendsto (intervalInvJoukowsky a b) (cobounded ℂ) (cobounded ℂ) := by
      rw [← tendsto_norm_atTop_iff_cobounded] at *
      have haff_cb : Tendsto aff (cobounded ℂ) (cobounded ℂ) := by
        rw [← tendsto_norm_atTop_iff_cobounded] at *
        have h2 : Tendsto (fun z : ℂ ↦ ‖2 * z - ((a + b : ℝ) : ℂ)‖) (cobounded ℂ) atTop := by
          refine tendsto_atTop_mono (fun z ↦ ?_)
            ((tendsto_norm_cobounded_atTop.const_mul_atTop two_pos).atTop_add
              (tendsto_const_nhds (x := -‖((a + b : ℝ) : ℂ)‖)))
          calc 2 * ‖z‖ + (-‖((a + b : ℝ) : ℂ)‖) = ‖2 * z‖ - ‖((a + b : ℝ) : ℂ)‖ := by
                simp; ring
            _ ≤ ‖2 * z - ((a + b : ℝ) : ℂ)‖ := norm_sub_norm_le _ _
        refine (h2.atTop_div_const hba).congr fun z ↦ ?_
        dsimp only [aff]
        rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hba]
      have hnorm : Tendsto (fun z : ℂ ↦ ‖Complex.invJoukowsky (aff z) / aff z‖ * ‖aff z‖)
          (cobounded ℂ) atTop := by
        have hdiv : Tendsto (fun z : ℂ ↦ ‖Complex.invJoukowsky (aff z) / aff z‖) (cobounded ℂ)
            (𝓝 2) := by
          simpa using (Complex.tendsto_invJoukowsky_div_id.comp haff_cb).norm
        exact hdiv.pos_mul_atTop two_pos (tendsto_norm_atTop_iff_cobounded.2 haff_cb)
      refine hnorm.congr' ?_
      filter_upwards [haff_cb.eventually (eventually_ne_of_tendsto_norm_atTop
        tendsto_norm_cobounded_atTop 0)] with z hz
      rw [intervalInvJoukowsky_def, ← norm_mul, div_mul_cancel₀ _ hz]
    exact Real.tendsto_log_atTop.comp (tendsto_norm_atTop_iff_cobounded.2 hw_cb)
  have hH_const : ∀ z₀ ∈ Ω, H z₀ = m := fun z₀ hz₀ ↦ by
    have heps : ∀ ε : ℝ, 0 < ε → |H z₀ - m| ≤ ε * Real.log ‖intervalInvJoukowsky a b z₀‖ := by
      intro ε hε
      have hlog_mem : {z : ℂ | (max B 0 + 1) / ε ≤ Real.log ‖intervalInvJoukowsky a b z‖} ∈
          cobounded ℂ :=
        hlog_inf (eventually_ge_atTop ((max B 0 + 1) / ε))
      obtain ⟨R₀, -, hR₀⟩ := Filter.hasBasis_cobounded_norm.mem_iff.1 hlog_mem
      let R : ℝ := max (max R₀ ‖z₀‖) 2 + 2
      have hR2 : 2 < R := by dsimp [R]; linarith [le_max_right (max R₀ ‖z₀‖) 2]
      let U : Set ℂ := Metric.ball (0 : ℂ) R \ (Complex.ofReal '' Set.Icc a b)
      have hU_open : IsOpen U :=
        isOpen_ball.sdiff (isCompact_Icc.image Complex.continuous_ofReal).isClosed
      have hU_bdd : Bornology.IsBounded U := isBounded_ball.subset Set.sdiff_subset
      have hU_conn : IsPreconnected U := isPreconnected_ball_sdiff_ofReal hR2 hS_sub
      have hz₀_U : z₀ ∈ U := by
        refine ⟨?_, hz₀⟩
        rw [Metric.mem_ball, dist_zero_right]; dsimp [R]
        linarith [le_max_right R₀ ‖z₀‖, le_max_left (max R₀ ‖z₀‖) 2]
      have h0_compl : (0 : Measure ℝ) deltaSetᶜ = 0 := by simp
      have h0_pot : ∀ z : ℂ, extLogPotential (0 : Measure ℝ) z = 0 := fun _ ↦ by
        simp [extLogPotential_def, extLogPotentialℂ_def]
      have hside : ∀ (s : ℝ), s = 1 ∨ s = -1 →
          s * (H z₀ - m) - ε * Real.log ‖intervalInvJoukowsky a b z₀‖ ≤ 0 := fun s hs ↦ by
        let f : ℂ → ℝ := fun z ↦ s * (H z - m) - ε * Real.log ‖intervalInvJoukowsky a b z‖
        have hf_harm : HarmonicOnNhd f U := by
          have hlog : HarmonicOnNhd (fun z : ℂ ↦ Real.log ‖intervalInvJoukowsky a b z‖) U := by
            have hdiff : DifferentiableOn ℂ (intervalInvJoukowsky a b) Ω := by
              have haff_d : DifferentiableOn ℂ aff Ω :=
                (((differentiableOn_id.const_mul 2).sub_const _).div_const _)
              exact (Complex.differentiableOn_invJoukowsky.comp haff_d haff_maps).congr
                fun z _ ↦ intervalInvJoukowsky_def a b z
            exact fun z hz ↦ ((hdiff.analyticAt (hΩ_open.mem_nhds hz.2)).harmonicAt_log_norm
              (norm_pos_iff.1 (zero_lt_one.trans (hw_gt z hz.2))))
          exact (((hH_harm.mono (t := U) fun _ hz ↦ hz.2).sub
            (harmonicOnNhd_const m)).const_smul (c := s)).sub (hlog.const_smul (c := ε))
        have hbd := harmonic_sub_extLogPotential_le_of_frontier_le hU_open hU_bdd hU_conn hf_harm
          h0_compl (C := 0) (fun ξ hξ δ hδ ↦ ?_) z₀ hz₀_U
        · have hbd' : (f z₀ : EReal) ≤ (0 : EReal) := by simpa [h0_pot] using hbd
          exact EReal.coe_le_coe_iff.1 hbd'
        · have hξ_mem : ξ ∈ frontier (Metric.ball (0 : ℂ) R) ∪ (Complex.ofReal '' Set.Icc a b) := by
            have hsub := frontier_inter_subset (Metric.ball (0 : ℂ) R)
              (Complex.ofReal '' Set.Icc a b)ᶜ
            rw [frontier_compl] at hsub
            rcases hsub hξ with ⟨h1, _⟩ | ⟨_, h2⟩
            · exact Or.inl h1
            · exact Or.inr ((isCompact_Icc.image Complex.continuous_ofReal).isClosed.frontier_subset
                h2)
          rcases hξ_mem with hξ_sph | ⟨x, hx, rfl⟩
          · have hξR : ‖ξ‖ = R := by
              simpa [frontier_ball (0 : ℂ) (by linarith : R ≠ 0), mem_sphere_zero_iff_norm]
                using hξ_sph
            refine ⟨Metric.ball ξ 1, ball_mem_nhds ξ zero_lt_one, fun z ⟨hzV, hzU⟩ ↦ ?_⟩
            rw [Metric.mem_ball, dist_eq_norm] at hzV
            have hz_ge : R₀ ≤ ‖z‖ := by
              have h1 : R - 1 < ‖z‖ := by linarith [norm_sub_norm_le ξ z, norm_sub_rev ξ z]
              dsimp [R] at h1
              linarith [le_max_left R₀ ‖z₀‖, le_max_left (max R₀ ‖z₀‖) 2]
            have hlog_ge : (max B 0 + 1) / ε ≤ Real.log ‖intervalInvJoukowsky a b z‖ := hR₀ hz_ge
            have heps_mul : max B 0 + 1 ≤ ε * Real.log ‖intervalInvJoukowsky a b z‖ := by
              rwa [div_le_iff₀ hε, mul_comm] at hlog_ge
            have hs_abs : |s| = 1 := by rcases hs with rfl | rfl <;> simp
            have hBm : s * (H z - m) ≤ B := by
              have h1 : s * (H z - m) ≤ |s * (H z - m)| := le_abs_self _
              rw [abs_mul, hs_abs, one_mul] at h1
              exact h1.trans (hB z hzU.2)
            rw [h0_pot, sub_zero, zero_add, EReal.coe_le_coe_iff]
            dsimp only [f]
            linarith [le_max_left B 0]
          · have h1 : ∀ᶠ z in 𝓝[Ω] (x : ℂ), s * (H z - m) < δ := by
              have hs_tend : Tendsto (fun z : ℂ ↦ s * (H z - m)) (𝓝[Ω] (x : ℂ))
                  (𝓝 (s * (m - m))) :=
                tendsto_const_nhds.mul ((hH_bdry x hx).sub tendsto_const_nhds)
              rw [sub_self, mul_zero] at hs_tend
              exact hs_tend (Iio_mem_nhds hδ)
            obtain ⟨r, hr, hr_sub⟩ := Metric.mem_nhdsWithin_iff.1 h1
            refine ⟨Metric.ball (x : ℂ) r, ball_mem_nhds _ hr, fun z ⟨hzV, hzU⟩ ↦ ?_⟩
            have hz1 : s * (H z - m) < δ := hr_sub ⟨hzV, hzU.2⟩
            have hlog_nn : 0 ≤ ε * Real.log ‖intervalInvJoukowsky a b z‖ :=
              mul_nonneg hε.le (Real.log_nonneg (hw_gt z hzU.2).le)
            rw [h0_pot, sub_zero, zero_add, EReal.coe_le_coe_iff]
            dsimp only [f]
            linarith
      rw [abs_le]
      exact ⟨by linarith [hside (-1) (Or.inr rfl)], by linarith [hside 1 (Or.inl rfl)]⟩
    have hlim : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹ * Real.log ‖intervalInvJoukowsky a b z₀‖)
        atTop (𝓝 0) := by
      have h0 : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right atTop 1
          tendsto_natCast_atTop_atTop)
      simpa using h0.mul tendsto_const_nhds
    have hle0 : |H z₀ - m| ≤ 0 :=
      ge_of_tendsto hlim (Eventually.of_forall fun n : ℕ ↦
        heps (((n : ℝ) + 1)⁻¹) (inv_pos.2 (Nat.cast_add_one_pos n)))
    exact sub_eq_zero.1 (abs_nonpos_iff.1 hle0)
  have hH_ev_m : H =ᶠ[cobounded ℂ] fun _ ↦ m := by
    filter_upwards [hΩ_cob] with z hz
    exact hH_const z hz
  exact (tendsto_nhds_unique (hH_inf.congr' hH_ev_m) tendsto_const_nhds).symm

/-- **Closed-form weighted equilibrium constant** (`\eqref{valueM}`): for `t ∈ [0, 1)`,
`eqConstant (1 - t) (phiField t) = valueMExpr t`. -/
theorem eqConstant_phiField_eq {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    eqConstant (1 - t) (phiField t) = valueMExpr t :=
  (identifyEquilibrium_muT ht0 ht1).2

/-- Specialization of `\eqref{identityM}` to `φ_t`:
`u_{φ_t}(∞) + (1 - t) log(1 / cap([-s, s])) = valueMExpr t`. -/
theorem intervalDirichletSol_infty_phiField_add_log_cap {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    intervalDirichletSol_infty (-Real.sqrt (1 - t ^ 2)) (Real.sqrt (1 - t ^ 2))
        (fun x : ℝ ↦ (phiField t x).toReal) +
      (1 - t) * Real.log (1 / Complex.logCapacity
        (Complex.ofReal '' Set.Icc (-Real.sqrt (1 - t ^ 2)) (Real.sqrt (1 - t ^ 2)))) =
      valueMExpr t := by
  have hident := identifyEquilibrium_muT ht0 ht1
  have hS : (weightedEquilibriumMeasure (1 - t) (phiField t)).support =
      Set.Icc (-Real.sqrt (1 - t ^ 2)) (Real.sqrt (1 - t ^ 2)) := by
    rw [← hident.1]; exact support_muTMeasure ht0 ht1
  have hM := eqConstant_eq_intervalDirichletSol_infty_add_log_cap (sub_pos.2 ht1)
    (isContinuousField_phiField ht0) hS
  rw [← hM, hident.2]

end Papers.arxiv_2501_09199
