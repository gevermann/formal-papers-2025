/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saverio Salzo, "The iterates of FISTA
   converge even under inexact computations and stochastic gradients", arXiv:2511.12665 (v4),
   https://arxiv.org/abs/2511.12665. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.ProximalGradient
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2511_12665.BasicFacts
public import Papers.arxiv_2511_12665.Defs
public import Papers.arxiv_2511_12665.DeterministicFISTA
public import Papers.arxiv_2511_12665.ParametersAndPrep
public import Papers.arxiv_2511_12665.StochasticDefs
public import Papers.arxiv_2511_12665.StochasticKernel
public import Papers.arxiv_2511_12665.StochasticOpial
public import Papers.arxiv_2511_12665.StochasticOracle

import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Probability.Independence.CondExp
import TauCeti.Topology.Algebra.Module.WeakSpace

/-!
# Convergence of Inexact Stochastic FISTA (Theorem 3.13)

This module formalizes the second main theorem of `arXiv:2511.12665v4`, Theorem 3.13
(`\label{thm:composite_fista_general}`, Section 3.3 lines 1289–1604), establishing both the
nonasymptotic expectation rate `\eqref{eq:inexact_rate_general}` and almost-sure weak convergence
of `(x_k)` and `(y_k)` to a measurable `S_*`-valued random vector `xBar` under the summability
conditions `\eqref{eq:fista_iterconv}`:

* `stochEnergy_condExp_and_int`: integrability and conditional-expectation recursion for `E_k`.
* `stochFISTA_rate`: finite-horizon expectation bound `\eqref{eq:inexact_rate_general}` for
  `E[F(x_k) - F_*]`.
* `stochFISTA_converge`: full Theorem 3.13, combining the
  nonasymptotic expectation rate with almost-sure weak convergence `x_k ⇀ xBar` and `y_k ⇀ xBar`
  under `\eqref{eq:fista_iterconv}` (both for `σ > 0` and for the interpolation regime `σ = 0`).

## Source correspondence

Read against `Iterates_of_Inexact_FISTA_v4.tex`
(`arXiv:2511.12665v4`, compiled up to `\end{document}` at line 2139):

* Theorem 3.13 (`\label{thm:composite_fista_general}`, lines 1289–1604):
  `stochEnergy_condExp_and_int`, `stochFISTA_rate`,
  `stochFISTA_converge`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Bornology Filter Finset MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal ProbabilityTheory RealInnerProductSpace

namespace Papers.arxiv_2511_12665

private lemma lowerSemicontinuous_measurable' {H : Type*} [TopologicalSpace H]
    [MeasurableSpace H] [BorelSpace H] {g : H → EReal} (hg : LowerSemicontinuous g) :
    Measurable g :=
  hg.measurable

/-! ### Conditional-expectation recursion for `E_k` -/

section ConditionalRecursion

/-- Integrability and conditional-expectation recursion for the stochastic FISTA energy sequence
`E_k(xStar, ω) = stochEnergyState f g γ t ρ xStar k (x k ω, y k ω)`. -/
lemma stochEnergy_condExp_and_int {H Ω Z : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [TopologicalSpace.SeparableSpace H]
    [MeasurableSpace H] [BorelSpace H] [mΩ : MeasurableSpace Ω] [mZ : MeasurableSpace Z]
    {P : Measure Ω} [IsProbabilityMeasure P] {L : ℝ} {f : H → ℝ} {g : H → EReal}
    (hF : IsCompositeAssump L f g) {ζ : Ω → Z} {uHat : H → Z → H}
    {proxOp : ℝ → ℝ → H → H} {Δ Γ : Set ℝ} {ρ σ τ χ : ℝ}
    (hass : IsStochOracleAssump P f g ζ uHat Δ Γ ρ σ τ χ)
    {γ t δ : ℕ → ℝ} {ζSeq : ℕ → Ω → Z} {x y : ℕ → Ω → H}
    (halg : IsInexactStochFISTA g uHat proxOp Δ Γ γ t δ ρ ζSeq x y)
    (hγ_ub : ∀ k, γ k ≤ 1 / (ρ * L))
    (hζ : ∀ k, Measurable (ζSeq k)) (hind : iIndepFun ζSeq P)
    (hident : ∀ k, IdentDistrib (ζSeq k) ζ P P)
    {xStar : H} (hxStar : xStar ∈ optSet f g) :
    let ℱ := naturalHistFiltration ζSeq hζ
    let E : ℕ → Ω → ℝ := fun k ω ↦ stochEnergyState f g γ t ρ xStar k (x k ω, y k ω)
    let c1 : ℕ → ℝ := fun k ↦ 2 * (6 - 5 / ρ + 2 * τ) * t k * δ k
    let c2 : ℕ → ℝ := fun k ↦ (1 / ρ) * (t k ^ 2 * δ k ^ 2 * (3 - 2 / ρ + 2 * τ) +
      2 * γ k ^ 2 * t k ^ 2 * σ ^ 2 + 2 * γ k * t k ^ 2 * δ k * χ)
    (∀ k, Integrable (E k) P) ∧
      (∀ k, Measurable[ℱ k] (E k)) ∧
      (∀ k, P[E (k + 1) | ℱ k] ≤ᵐ[P] fun ω ↦
        E k ω + c1 k * Real.sqrt (max 0 (P[E (k + 1) | ℱ k] ω)) + c2 k) ∧
      (∀ k, ∫ ω, E (k + 1) ω ∂P ≤
        ∫ ω, E k ω ∂P + c1 k * Real.sqrt (∫ ω, E (k + 1) ω ∂P) + c2 k) := by
  intro ℱ E c1 c2
  have hxy_meas := halg.measurable_xy_naturalHistFiltration hass.base.measurable_uHat hζ
  have hg_m : Measurable g := lowerSemicontinuous_measurable' hF.lsc_g
  have hcomp_m : Measurable (fun w : H ↦ TauCeti.compositeObj f g w - optVal f g) :=
    ((hF.smooth_f.continuous.measurable.add (hg_m.ereal_toReal)).sub measurable_const)
  have hE_meas : ∀ k, Measurable[ℱ k] (E k) := by
    intro k
    have hx_m := (hxy_meas k).1
    have hy_m := (hxy_meas k).2
    have hv_m : Measurable[ℱ k] (fun ω ↦ x k ω + t k • (y k ω - x k ω)) :=
      hx_m.add ((hy_m.sub hx_m).const_smul (t k))
    dsimp [E]
    simp_rw [stochEnergyState_def]
    cases k with
    | zero =>
      have hc0 : Measurable[ℱ 0] (fun _ : Ω ↦ xStar) := @measurable_const H Ω _ (ℱ 0) xStar
      have hsq0 : Measurable[ℱ 0] (fun ω ↦ ‖(x 0 ω + t 0 • (y 0 ω - x 0 ω)) - xStar‖ ^ 2) :=
        (continuous_norm.pow 2).measurable.comp (hv_m.sub hc0)
      simpa only [zero_add] using hsq0
    | succ m =>
      have hcm : Measurable[ℱ (m + 1)] (fun _ : Ω ↦ xStar) :=
        @measurable_const H Ω _ (ℱ (m + 1)) xStar
      have hsq_m : Measurable[ℱ (m + 1)]
          (fun ω ↦ ‖(x (m + 1) ω + t (m + 1) • (y (m + 1) ω - x (m + 1) ω)) - xStar‖ ^ 2) :=
        (continuous_norm.pow 2).measurable.comp (hv_m.sub hcm)
      exact ((hcomp_m.comp hx_m).const_mul (2 * ρ⁻¹ * γ m * t m ^ 2)).add hsq_m
  have hE_nonneg : ∀ k ω, 0 ≤ E k ω := by
    intro k ω
    refine stochEnergyState_nonneg hF halg.pos_gamma halg.one_le_rho xStar k (x k ω, y k ω) ?_
    cases k with
    | zero => exact Or.inl rfl
    | succ m => exact Or.inr (halg.g_x_succ_ne_top hF.proper_g m ω)
  have hstep_ae : ∀ k, ∀ᵐ ω ∂P,
      ∫ z, stochStepEnergy f g uHat proxOp γ t δ ρ xStar k ((x k ω, y k ω), z) ∂(P.map ζ) ≤
        E k ω + c1 k * Real.sqrt (∫ z, stochStepEnergy f g uHat proxOp γ t δ ρ xStar k
          ((x k ω, y k ω), z) ∂(P.map ζ)) + c2 k := by
    intro k
    refine ae_of_all P fun ω ↦ ?_
    have hxy : k = 0 ∨ g (x k ω) ≠ ⊤ := by
      cases k with
      | zero => exact Or.inl rfl
      | succ m => exact Or.inr (halg.g_x_succ_ne_top hF.proper_g m ω)
    exact (stochStepEnergy_integral_le hF hass halg.pos_gamma halg.succ_le_gamma halg.gamma_mem
      hγ_ub halg.weights halg.delta_mem halg.measurable_prox halg.isInexactProx hxStar k
      (x k ω, y k ω) hxy).2.1
  have hE_int : ∀ k, Integrable (E k) P := by
    intro k
    induction k with
    | zero =>
      obtain ⟨x₀, hx₀⟩ := halg.init_eq
      have heq : E 0 = fun _ ↦ ‖x₀ - xStar‖ ^ 2 := by
        ext ω
        dsimp [E]
        rw [stochEnergyState_def, (hx₀ ω).1, (hx₀ ω).2]
        simp
      rw [heq]; exact integrable_const _
    | succ k ih =>
      have hprod := TauCeti.Probability.map_restrict_prodMk_eq_prod_of_indep (ℱ.le k)
        ((hxy_meas k).1.prodMk (hxy_meas k).2) (hζ k)
        (indep_zeta_naturalHistFiltration ζSeq hζ hind k) MeasurableSet.univ
      rw [Measure.restrict_univ, (hident k).map_eq] at hprod
      have hm_step := measurable_stochStepEnergy (t := t) hF hass.base.measurable_uHat
        k (halg.measurable_prox k) ρ xStar
      have hm_E1 : AEStronglyMeasurable (E (k + 1)) P :=
        ((hE_meas (k + 1)).mono (ℱ.le (k + 1)) le_rfl).stronglyMeasurable.aestronglyMeasurable
      refine ⟨hm_E1, ?_⟩
      have heq_lint : ∫⁻ ω, (‖E (k + 1) ω‖₊ : ℝ≥0∞) ∂P =
          ∫⁻ xyz, ENNReal.ofReal (stochStepEnergy f g uHat proxOp γ t δ ρ xStar k xyz)
            ∂((P.map (fun ω ↦ (x k ω, y k ω))).prod (P.map ζ)) := by
        have heq1 : (fun ω ↦ (‖E (k + 1) ω‖₊ : ℝ≥0∞)) =
            fun ω ↦ ENNReal.ofReal (stochStepEnergy f g uHat proxOp γ t δ ρ xStar k
              ((x k ω, y k ω), ζSeq k ω)) := by
          ext ω
          rw [stochStepEnergy_eq_energyState_succ halg xStar k ω,
            ENNReal.ofReal_eq_coe_nnreal (hE_nonneg (k + 1) ω)]
          congr 1
          exact Real.nnNorm_of_nonneg (hE_nonneg (k + 1) ω)
        have hxy_m : Measurable (fun ω ↦ ((x k ω, y k ω), ζSeq k ω)) :=
          (((hxy_meas k).1.mono (ℱ.le k) le_rfl).prodMk
            (((hxy_meas k).2.mono (ℱ.le k) le_rfl))).prodMk (hζ k)
        rw [heq1, ← lintegral_map (f := fun xyz ↦ ENNReal.ofReal
          (stochStepEnergy f g uHat proxOp γ t δ ρ xStar k xyz))
          (ENNReal.measurable_ofReal.comp hm_step) hxy_m, hprod]
      have : IsProbabilityMeasure (P.map ζ) :=
        ⟨by rw [Measure.map_apply hass.base.measurable_zeta MeasurableSet.univ, Set.preimage_univ,
          measure_univ]⟩
      have : SigmaFinite (P.map ζ) := inferInstance
      change ∫⁻ ω, (‖E (k + 1) ω‖₊ : ℝ≥0∞) ∂P < ⊤
      rw [heq_lint, lintegral_prod
        (fun xyz ↦ ENNReal.ofReal (stochStepEnergy f g uHat proxOp γ t δ ρ xStar k xyz))
        (ENNReal.measurable_ofReal.comp hm_step).aemeasurable]
      have hxy_m : Measurable (fun ω ↦ (x k ω, y k ω)) :=
        ((hxy_meas k).1.mono (ℱ.le k) le_rfl).prodMk ((hxy_meas k).2.mono (ℱ.le k) le_rfl)
      rw [lintegral_map (f := fun xy ↦ ∫⁻ z, ENNReal.ofReal
        (stochStepEnergy f g uHat proxOp γ t δ ρ xStar k (xy, z)) ∂(P.map ζ))
        (ENNReal.measurable_ofReal.comp hm_step).lintegral_prod_right' hxy_m]
      have hinner_le : ∀ ω : Ω,
          ∫⁻ z, ENNReal.ofReal (stochStepEnergy f g uHat proxOp γ t δ ρ xStar k
            ((x k ω, y k ω), z)) ∂(P.map ζ) ≤
            ENNReal.ofReal (2 * E k ω + 2 * c1 k ^ 2 + 2 * c2 k) := by
        intro ω
        have hxy : k = 0 ∨ g (x k ω) ≠ ⊤ := by
          cases k with
          | zero => exact Or.inl rfl
          | succ m => exact Or.inr (halg.g_x_succ_ne_top hF.proper_g m ω)
        obtain ⟨hint_z, _, hquad_z⟩ := stochStepEnergy_integral_le hF hass halg.pos_gamma
          halg.succ_le_gamma halg.gamma_mem hγ_ub halg.weights halg.delta_mem
          halg.measurable_prox halg.isInexactProx hxStar k (x k ω, y k ω) hxy
        rw [← ofReal_integral_eq_lintegral_ofReal
          (f := fun z ↦ stochStepEnergy f g uHat proxOp γ t δ ρ xStar k ((x k ω, y k ω), z))
          hint_z (ae_of_all _ fun z ↦ stochStepEnergy_nonneg (uHat := uHat) (t := t)
            hF k (halg.pos_gamma k) halg.one_le_rho
            (halg.isInexactProx k) xStar ((x k ω, y k ω), z))]
        exact ENNReal.ofReal_le_ofReal hquad_z
      have hdom_int : Integrable (fun ω ↦ 2 * E k ω + 2 * c1 k ^ 2 + 2 * c2 k) P :=
        ((ih.const_mul 2).add (integrable_const _)).add (integrable_const _)
      calc ∫⁻ ω, ∫⁻ z, ENNReal.ofReal (stochStepEnergy f g uHat proxOp γ t δ ρ xStar k
              ((x k ω, y k ω), z)) ∂(P.map ζ) ∂P
          ≤ ∫⁻ ω, ENNReal.ofReal (2 * E k ω + 2 * c1 k ^ 2 + 2 * c2 k) ∂P :=
            lintegral_mono hinner_le
        _ = ∫⁻ ω, (‖2 * E k ω + 2 * c1 k ^ 2 + 2 * c2 k‖₊ : ℝ≥0∞) ∂P := by
            refine lintegral_congr fun ω ↦ ?_
            have h0 : 0 ≤ 2 * E k ω + 2 * c1 k ^ 2 + 2 * c2 k := by
              have h2 : 0 ≤ c2 k := by
                dsimp [c2]
                have hρ := halg.one_le_rho
                have h3 : 0 ≤ 3 - 2 / ρ + 2 * τ := by
                  have hdiv : 2 / ρ ≤ 2 := div_le_self (by positivity) hρ
                  linarith [hass.nonneg_tau]
                have htk := halg.weights.nonneg k
                have hγk := (halg.pos_gamma k).le
                have hδk := hass.base.nonneg_of_mem_delta (halg.delta_mem k)
                have hσ := hass.nonneg_sigma
                have hχ := hass.nonneg_chi
                positivity
              linarith [hE_nonneg k ω, sq_nonneg (c1 k)]
            rw [ENNReal.ofReal_eq_coe_nnreal h0]
            congr 1
            exact (Real.nnNorm_of_nonneg h0).symm
        _ < ⊤ := hdom_int.hasFiniteIntegral
  have hcond : ∀ k, P[E (k + 1) | ℱ k] =ᵐ[P] fun ω ↦
      ∫ z, stochStepEnergy f g uHat proxOp γ t δ ρ xStar k ((x k ω, y k ω), z) ∂(P.map ζ) := by
    intro k
    have hm_step := measurable_stochStepEnergy (t := t) hF hass.base.measurable_uHat
      k (halg.measurable_prox k) ρ xStar
    have heq : E (k + 1) = fun ω ↦
        stochStepEnergy f g uHat proxOp γ t δ ρ xStar k ((x k ω, y k ω), ζSeq k ω) :=
      funext fun ω ↦ (stochStepEnergy_eq_energyState_succ halg xStar k ω).symm
    have hint' : Integrable (fun ω ↦
        stochStepEnergy f g uHat proxOp γ t δ ρ xStar k ((x k ω, y k ω), ζSeq k ω)) P := by
      simpa only [← heq] using hE_int (k + 1)
    have hce := TauCeti.Probability.condExp_comp_prodMk_ae_eq_integral_of_indep (ℱ.le k)
      ((hxy_meas k).1.prodMk (hxy_meas k).2) (hζ k)
      (indep_zeta_naturalHistFiltration ζSeq hζ hind k) hm_step.stronglyMeasurable hint'
    rw [← heq, (hident k).map_eq] at hce
    exact hce
  have hcond_rec : ∀ k, P[E (k + 1) | ℱ k] ≤ᵐ[P] fun ω ↦
      E k ω + c1 k * Real.sqrt (max 0 (P[E (k + 1) | ℱ k] ω)) + c2 k := by
    intro k
    filter_upwards [hcond k, hstep_ae k] with ω hce hst
    have hnonneg : 0 ≤ ∫ z, stochStepEnergy f g uHat proxOp γ t δ ρ xStar k
        ((x k ω, y k ω), z) ∂(P.map ζ) :=
      integral_nonneg fun z ↦ stochStepEnergy_nonneg (uHat := uHat) (t := t)
        hF k (halg.pos_gamma k) halg.one_le_rho
        (halg.isInexactProx k) xStar ((x k ω, y k ω), z)
    rw [hce, max_eq_right hnonneg]
    exact hst
  have hscalar_rec : ∀ k, ∫ ω, E (k + 1) ω ∂P ≤
      ∫ ω, E k ω ∂P + c1 k * Real.sqrt (∫ ω, E (k + 1) ω ∂P) + c2 k := by
    intro k
    have hρ_pos : 0 < ρ := zero_lt_one.trans_le hass.one_le_rho
    have hc1_nonneg : 0 ≤ c1 k := by
      have h6 : 0 ≤ 6 - 5 / ρ + 2 * τ := by
        have : 5 / ρ ≤ 5 := (div_le_iff₀ hρ_pos).mpr (by linarith [hass.one_le_rho])
        linarith [hass.nonneg_tau]
      have htk0 := halg.weights.nonneg k
      have hδk0 := hass.base.nonneg_of_mem_delta (halg.delta_mem k)
      have hτ0 := hass.nonneg_tau
      positivity
    let gCond : Ω → ℝ := fun ω ↦
      ∫ z, stochStepEnergy f g uHat proxOp γ t δ ρ xStar k ((x k ω, y k ω), z) ∂(P.map ζ)
    have hgCond_int : Integrable gCond P := integrable_condExp.congr (hcond k)
    have hgCond_nonneg : ∀ ω, 0 ≤ gCond ω := fun ω ↦
      integral_nonneg fun z ↦ stochStepEnergy_nonneg (uHat := uHat) (t := t)
        hF k (halg.pos_gamma k) halg.one_le_rho
        (halg.isInexactProx k) xStar ((x k ω, y k ω), z)
    have hgCond_eq : ∫ ω, gCond ω ∂P = ∫ ω, E (k + 1) ω ∂P := by
      rw [← integral_congr_ae (hcond k), integral_condExp (ℱ.le k)]
    obtain ⟨hsqrt_int, hjensen⟩ := integral_sqrt_le_sqrt_integral hgCond_nonneg hgCond_int
    rw [hgCond_eq] at hjensen
    have h1_int : Integrable (fun ω ↦ E k ω + c1 k * Real.sqrt (gCond ω)) P :=
      (hE_int k).add (hsqrt_int.const_mul (c1 k))
    have hrhs_int : Integrable (fun ω ↦ E k ω + c1 k * Real.sqrt (gCond ω) + c2 k) P :=
      h1_int.add (integrable_const (c2 k))
    have hmono := integral_mono_ae hgCond_int hrhs_int (hstep_ae k)
    rw [hgCond_eq, integral_add h1_int (integrable_const _),
      integral_add (hE_int k) (hsqrt_int.const_mul (c1 k)), integral_const_mul,
      integral_const] at hmono
    simp only [probReal_univ, one_smul] at hmono
    linarith [mul_le_mul_of_nonneg_left hjensen hc1_nonneg]
  exact ⟨hE_int, hE_meas, hcond_rec, hscalar_rec⟩

end ConditionalRecursion

/-! ### Theorem 3.13 -/

section MainStochasticTheorem

variable {H Ω Z : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [TopologicalSpace.SeparableSpace H] [MeasurableSpace H] [BorelSpace H]
  [mΩ : MeasurableSpace Ω] [mZ : MeasurableSpace Z] {P : Measure Ω} [IsProbabilityMeasure P]

/-- Nonasymptotic expectation rate for stochastic inexact FISTA: under `IsCompositeAssump`,
`IsStochOracleAssump`, and `IsInexactStochFISTA` with i.i.d. noise sequence `ζSeq`
(`IdentDistrib (ζSeq k) ζ P P`) and `γ k ≤ 1 / (ρ * L)`, for every `xStar ∈ optSet f g` and
`k ≥ 1`, `E[F(x_k) - F_*] ≤ (ρ / (2 γ_{k-1} t_{k-1}^2)) [‖x_0 - x_*‖ + ∑ c_{1,i} + √(∑ c_{2,i})]^2`.
-/
theorem stochFISTA_rate {L : ℝ} {f : H → ℝ} {g : H → EReal}
    (hF : IsCompositeAssump L f g) {ζ : Ω → Z} {uHat : H → Z → H}
    {proxOp : ℝ → ℝ → H → H} {Δ Γ : Set ℝ} {ρ σ τ χ : ℝ}
    (hass : IsStochOracleAssump P f g ζ uHat Δ Γ ρ σ τ χ)
    {γ t δ : ℕ → ℝ} {ζSeq : ℕ → Ω → Z} {x y : ℕ → Ω → H}
    (halg : IsInexactStochFISTA g uHat proxOp Δ Γ γ t δ ρ ζSeq x y)
    (hγ_ub : ∀ k, γ k ≤ 1 / (ρ * L))
    (hζ : ∀ k, Measurable (ζSeq k)) (hind : iIndepFun ζSeq P)
    (hident : ∀ k, IdentDistrib (ζSeq k) ζ P P) :
    let c1 : ℕ → ℝ := fun k ↦ 2 * (6 - 5 / ρ + 2 * τ) * t k * δ k
    let c2 : ℕ → ℝ := fun k ↦ (1 / ρ) * (t k ^ 2 * δ k ^ 2 * (3 - 2 / ρ + 2 * τ) +
      2 * γ k ^ 2 * t k ^ 2 * σ ^ 2 + 2 * γ k * t k ^ 2 * δ k * χ)
    ∀ xStar ∈ optSet f g, ∀ k : ℕ, 1 ≤ k →
      Integrable (fun ω ↦ TauCeti.compositeObj f g (x k ω) - optVal f g) P ∧
      ∀ ω₀ : Ω, ∫ ω, (TauCeti.compositeObj f g (x k ω) - optVal f g) ∂P ≤
        (ρ / (2 * γ (k - 1) * t (k - 1) ^ 2)) *
          (‖x 0 ω₀ - xStar‖ + ∑ i ∈ range k, c1 i + Real.sqrt (∑ i ∈ range k, c2 i)) ^ 2 := by
  intro c1 c2 xStar hxStar k hk
  obtain ⟨hE_int, _, _, hscalar_rec⟩ :=
    stochEnergy_condExp_and_int hF hass halg hγ_ub hζ hind hident hxStar
  let E : ℕ → Ω → ℝ := fun n ω ↦ stochEnergyState f g γ t ρ xStar n (x n ω, y n ω)
  have hE_nonneg : ∀ n ω, 0 ≤ E n ω := fun n ω ↦ by
    refine stochEnergyState_nonneg hF halg.pos_gamma halg.one_le_rho xStar n (x n ω, y n ω) ?_
    cases n with
    | zero => exact Or.inl rfl
    | succ m => exact Or.inr (halg.g_x_succ_ne_top hF.proper_g m ω)
  have hρ_pos : 0 < ρ := zero_lt_one.trans_le hass.one_le_rho
  have hc1_nonneg : ∀ n, 0 ≤ c1 n := fun n ↦ by
    have h6 : 0 ≤ 6 - 5 / ρ + 2 * τ := by
      have : 5 / ρ ≤ 5 := (div_le_iff₀ hρ_pos).mpr (by linarith [hass.one_le_rho])
      linarith [hass.nonneg_tau]
    have htn0 := halg.weights.nonneg n
    have hδn0 := hass.base.nonneg_of_mem_delta (halg.delta_mem n)
    have hτ0 := hass.nonneg_tau
    positivity
  have hc2_nonneg : ∀ n, 0 ≤ c2 n := fun n ↦ by
    dsimp [c2]
    have h3 : 0 ≤ 3 - 2 / ρ + 2 * τ := by
      have : 2 / ρ ≤ 2 := (div_le_iff₀ hρ_pos).mpr (by linarith [hass.one_le_rho])
      linarith [hass.nonneg_tau]
    have hρ_inv : 0 ≤ 1 / ρ := one_div_nonneg.mpr hρ_pos.le
    have hγn := halg.pos_gamma n
    have htn := halg.weights.nonneg n
    have hδn := hass.base.nonneg_of_mem_delta (halg.delta_mem n)
    have hσ0 := hass.nonneg_sigma
    have hχ0 := hass.nonneg_chi
    positivity
  cases k with
  | zero => exact absurd hk (by decide)
  | succ m =>
    rw [Nat.add_sub_cancel]
    have hbi := recurrence_sqrt_bound (fun n ↦ integral_nonneg (hE_nonneg n)) hc1_nonneg hc2_nonneg
      hscalar_rec m (m + 1) le_rfl
    have hcoef_pos : 0 < 2 * ρ⁻¹ * γ m * t m ^ 2 := by
      have hγm := halg.pos_gamma m
      have htm := halg.weights.pos m
      positivity
    have hr_nonneg : ∀ ω, 0 ≤ TauCeti.compositeObj f g (x (m + 1) ω) - optVal f g := fun ω ↦
      sub_nonneg.mpr (hF.optVal_le_compositeObj (halg.g_x_succ_ne_top hF.proper_g m ω))
    have hr_int : Integrable (fun ω ↦ TauCeti.compositeObj f g (x (m + 1) ω) - optVal f g) P := by
      have hm_r : AEStronglyMeasurable
          (fun ω ↦ TauCeti.compositeObj f g (x (m + 1) ω) - optVal f g) P := by
        have hxy_m := halg.measurable_xy_naturalHistFiltration hass.base.measurable_uHat hζ (m + 1)
        have hg_m : Measurable g := lowerSemicontinuous_measurable' hF.lsc_g
        have hcomp_m : Measurable (fun w : H ↦ TauCeti.compositeObj f g w - optVal f g) :=
          ((hF.smooth_f.continuous.measurable.add (hg_m.ereal_toReal)).sub measurable_const)
        exact (hcomp_m.comp ((hxy_m.1).mono (naturalHistFiltration ζSeq hζ |>.le (m + 1))
          le_rfl)).stronglyMeasurable.aestronglyMeasurable
      refine ((hE_int (m + 1)).div_const (2 * ρ⁻¹ * γ m * t m ^ 2)).mono' hm_r ?_
      filter_upwards with ω
      rw [Real.norm_of_nonneg (hr_nonneg ω), le_div_iff₀' hcoef_pos]
      rw [stochEnergyState_def]
      linarith [sq_nonneg ‖(x (m + 1) ω + t (m + 1) • (y (m + 1) ω - x (m + 1) ω)) - xStar‖]
    refine ⟨hr_int, fun ω₀ ↦ ?_⟩
    obtain ⟨x₀, hx₀⟩ := halg.init_eq
    have hE0_eq : Real.sqrt (∫ ω, E 0 ω ∂P) = ‖x 0 ω₀ - xStar‖ := by
      have heq : (fun ω ↦ E 0 ω) = fun _ ↦ ‖x 0 ω₀ - xStar‖ ^ 2 := by
        ext ω
        dsimp [E]
        rw [stochEnergyState_def, (hx₀ ω).1, (hx₀ ω).2, (hx₀ ω₀).1]
        simp
      rw [heq, integral_const]
      simp [Real.sqrt_sq (norm_nonneg _)]
    have hr_le_E : (2 * ρ⁻¹ * γ m * t m ^ 2) *
        ∫ ω, (TauCeti.compositeObj f g (x (m + 1) ω) - optVal f g) ∂P ≤
        ∫ ω, E (m + 1) ω ∂P := by
      rw [← integral_const_mul]
      refine integral_mono (hr_int.const_mul _) (hE_int (m + 1)) fun ω ↦ ?_
      dsimp [E]
      rw [stochEnergyState_def]
      linarith [sq_nonneg ‖(x (m + 1) ω + t (m + 1) • (y (m + 1) ω - x (m + 1) ω)) - xStar‖]
    rw [hE0_eq] at hbi
    have hdiv := div_le_div_of_nonneg_right (hr_le_E.trans hbi) hcoef_pos.le
    rw [mul_div_cancel_left₀ _ hcoef_pos.ne'] at hdiv
    have hcoef_inv : (2 * ρ⁻¹ * γ m * t m ^ 2)⁻¹ = ρ / (2 * γ m * t m ^ 2) := by
      field_simp [hρ_pos.ne', (halg.pos_gamma m).ne', halg.weights.ne_zero m]
    simpa only [div_eq_inv_mul, hcoef_inv] using hdiv

end MainStochasticTheorem

/-- Almost-sure weak iterate convergence for stochastic inexact FISTA: under `IsCompositeAssump`,
`IsStochOracleAssump`, and `IsInexactStochFISTA` with `γ k ≤ 1 / (ρ * L)`, if `γ_k t_k^2 → +∞`,
`∑ t_k δ_k < +∞`, and either `∑ γ_k^2 t_k^2 < +∞` (when `σ > 0`) or `∑ χ t_k^2 δ_k < +∞`
(when `σ = 0`), then there exists a measurable `optSet f g`-valued random vector `xBar : Ω → H`
such that `x_k ⇀ xBar` and `y_k ⇀ xBar` almost surely. -/
theorem stochFISTA_converge {H Ω Z : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [TopologicalSpace.SeparableSpace H] [MeasurableSpace H] [BorelSpace H]
    [mΩ : MeasurableSpace Ω] [mZ : MeasurableSpace Z] {P : Measure Ω} [IsProbabilityMeasure P]
    {L : ℝ} {f : H → ℝ} {g : H → EReal}
    (hF : IsCompositeAssump L f g) {ζ : Ω → Z} {uHat : H → Z → H}
    {proxOp : ℝ → ℝ → H → H} {Δ Γ : Set ℝ} {ρ σ τ χ : ℝ}
    (hass : IsStochOracleAssump P f g ζ uHat Δ Γ ρ σ τ χ)
    {γ t δ : ℕ → ℝ} {ζSeq : ℕ → Ω → Z} {x y : ℕ → Ω → H}
    (halg : IsInexactStochFISTA g uHat proxOp Δ Γ γ t δ ρ ζSeq x y)
    (hγ_ub : ∀ k, γ k ≤ 1 / (ρ * L))
    (hζ : ∀ k, Measurable (ζSeq k)) (hind : iIndepFun ζSeq P)
    (hident : ∀ k, IdentDistrib (ζSeq k) ζ P P)
    (hgt_top : Tendsto (fun k ↦ γ k * t k ^ 2) atTop atTop)
    (htδ_sum : Summable (fun k ↦ t k * δ k))
    (hnoise_sum : if 0 < σ then Summable (fun k ↦ γ k ^ 2 * t k ^ 2)
      else Summable (fun k ↦ χ * t k ^ 2 * δ k)) :
    ∃ xBar : Ω → H, Measurable xBar ∧ (∀ ω, xBar ω ∈ optSet f g) ∧
      (∀ᵐ ω ∂P, Tendsto (fun k ↦ toWeakSpace ℝ H (x k ω)) atTop
        (𝓝 (toWeakSpace ℝ H (xBar ω)))) ∧
      (∀ᵐ ω ∂P, Tendsto (fun k ↦ toWeakSpace ℝ H (y k ω)) atTop
        (𝓝 (toWeakSpace ℝ H (xBar ω)))) := by
  let ℱ := naturalHistFiltration ζSeq hζ
  let c1 : ℕ → ℝ := fun k ↦ 2 * (6 - 5 / ρ + 2 * τ) * t k * δ k
  let c2 : ℕ → ℝ := fun k ↦ (1 / ρ) * (t k ^ 2 * δ k ^ 2 * (3 - 2 / ρ + 2 * τ) +
    2 * γ k ^ 2 * t k ^ 2 * σ ^ 2 + 2 * γ k * t k ^ 2 * δ k * χ)
  have hρ_pos : 0 < ρ := zero_lt_one.trans_le hass.one_le_rho
  have hc1_nonneg : ∀ k, 0 ≤ c1 k := fun k ↦ by
    have h6 : 0 ≤ 6 - 5 / ρ + 2 * τ := by
      have : 5 / ρ ≤ 5 := (div_le_iff₀ hρ_pos).mpr (by linarith [hass.one_le_rho])
      linarith [hass.nonneg_tau]
    have htk0 := halg.weights.nonneg k
    have hδk0 := hass.base.nonneg_of_mem_delta (halg.delta_mem k)
    have hτ0 := hass.nonneg_tau
    positivity
  have hc2_nonneg : ∀ k, 0 ≤ c2 k := fun k ↦ by
    dsimp [c2]
    have h3 : 0 ≤ 3 - 2 / ρ + 2 * τ := by
      have : 2 / ρ ≤ 2 := (div_le_iff₀ hρ_pos).mpr (by linarith [hass.one_le_rho])
      linarith [hass.nonneg_tau]
    have hρ_inv : 0 ≤ 1 / ρ := one_div_nonneg.mpr hρ_pos.le
    have hγk := halg.pos_gamma k
    have htk := halg.weights.nonneg k
    have hδk := hass.base.nonneg_of_mem_delta (halg.delta_mem k)
    have hσ0 := hass.nonneg_sigma
    have hχ0 := hass.nonneg_chi
    positivity
  have hc1_sum : Summable c1 := by
    have heq : c1 = fun k ↦ (2 * (6 - 5 / ρ + 2 * τ)) * (t k * δ k) := by
      ext k; dsimp [c1]; ring
    rw [heq]; exact htδ_sum.mul_left _
  have htδ_sq_sum : Summable (fun k ↦ t k ^ 2 * δ k ^ 2) := by
    obtain ⟨N, hN⟩ := eventually_atTop.mp
      (htδ_sum.tendsto_atTop_zero.eventually (Iic_mem_nhds (by positivity : (0 : ℝ) < 1)))
    have hsq : Summable (fun k ↦ (t k * δ k) ^ 2) := by
      refine (summable_nat_add_iff N).mp ?_
      refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun k ↦ ?_)
        ((summable_nat_add_iff N).mpr htδ_sum)
      have h0 : 0 ≤ t (k + N) * δ (k + N) :=
        mul_nonneg (halg.weights.nonneg _) (hass.base.nonneg_of_mem_delta (halg.delta_mem _))
      have h1 : t (k + N) * δ (k + N) ≤ 1 := hN (k + N) (Nat.le_add_left _ _)
      nlinarith
    exact hsq.congr fun k ↦ by ring
  have hc2_sum : Summable c2 := by
    have h1 : Summable (fun k ↦ (1 / ρ) * (t k ^ 2 * δ k ^ 2 * (3 - 2 / ρ + 2 * τ))) :=
      (htδ_sq_sum.mul_right _).mul_left _
    by_cases hσ_pos : 0 < σ
    · simp only [hσ_pos, ↓reduceIte] at hnoise_sum
      have h2 : Summable (fun k ↦ (1 / ρ) * (2 * γ k ^ 2 * t k ^ 2 * σ ^ 2)) := by
        have heq : (fun k ↦ (1 / ρ) * (2 * γ k ^ 2 * t k ^ 2 * σ ^ 2)) =
            fun k ↦ ((1 / ρ) * (2 * σ ^ 2)) * (γ k ^ 2 * t k ^ 2) := by ext k; ring
        rw [heq]; exact hnoise_sum.mul_left _
      have h3 : Summable (fun k ↦ (1 / ρ) * (2 * γ k * t k ^ 2 * δ k * χ)) := by
        have hcross : Summable (fun k ↦ γ k * t k ^ 2 * δ k) := by
          refine Summable.of_nonneg_of_le (fun k ↦ by
            have := halg.pos_gamma k; have := halg.weights.nonneg k
            have := hass.base.nonneg_of_mem_delta (halg.delta_mem k); positivity)
            (fun k ↦ ?_) ((hnoise_sum.add htδ_sq_sum).div_const 2)
          have hsq := sq_nonneg (γ k * t k - t k * δ k)
          have hid : γ k * t k ^ 2 * δ k = (γ k * t k) * (t k * δ k) := by ring
          linarith
        have heq : (fun k ↦ (1 / ρ) * (2 * γ k * t k ^ 2 * δ k * χ)) =
            fun k ↦ ((1 / ρ) * (2 * χ)) * (γ k * t k ^ 2 * δ k) := by ext k; ring
        rw [heq]; exact hcross.mul_left _
      have heq : c2 = fun k ↦ (1 / ρ) * (t k ^ 2 * δ k ^ 2 * (3 - 2 / ρ + 2 * τ)) +
          (1 / ρ) * (2 * γ k ^ 2 * t k ^ 2 * σ ^ 2) +
          (1 / ρ) * (2 * γ k * t k ^ 2 * δ k * χ) := by ext k; dsimp [c2]; ring
      rw [heq]; exact (h1.add h2).add h3
    · simp only [hσ_pos, ↓reduceIte] at hnoise_sum
      have hσ0 : σ = 0 := le_antisymm (le_of_not_gt hσ_pos) hass.nonneg_sigma
      have hγ_le0 : ∀ k, γ k ≤ γ 0 := fun k ↦ by
        induction k with
        | zero => exact le_rfl
        | succ m ih => exact (halg.succ_le_gamma m).trans ih
      have h3 : Summable (fun k ↦ (1 / ρ) * (2 * γ k * t k ^ 2 * δ k * χ)) := by
        have hcross : Summable (fun k ↦ γ k * t k ^ 2 * δ k * χ) := by
          refine Summable.of_nonneg_of_le (fun k ↦ by
            have := halg.pos_gamma k; have := halg.weights.nonneg k
            have := hass.base.nonneg_of_mem_delta (halg.delta_mem k)
            have := hass.nonneg_chi; positivity)
            (fun k ↦ ?_) (hnoise_sum.mul_left (γ 0))
          have h0 : 0 ≤ χ * t k ^ 2 * δ k := by
            have := halg.weights.nonneg k
            have := hass.base.nonneg_of_mem_delta (halg.delta_mem k)
            have := hass.nonneg_chi; positivity
          calc γ k * t k ^ 2 * δ k * χ = γ k * (χ * t k ^ 2 * δ k) := by ring
            _ ≤ γ 0 * (χ * t k ^ 2 * δ k) := mul_le_mul_of_nonneg_right (hγ_le0 k) h0
        have heq : (fun k ↦ (1 / ρ) * (2 * γ k * t k ^ 2 * δ k * χ)) =
            fun k ↦ ((1 / ρ) * 2) * (γ k * t k ^ 2 * δ k * χ) := by ext k; ring
        rw [heq]; exact hcross.mul_left _
      have heq : c2 = fun k ↦ (1 / ρ) * (t k ^ 2 * δ k ^ 2 * (3 - 2 / ρ + 2 * τ)) +
          (1 / ρ) * (2 * γ k * t k ^ 2 * δ k * χ) := by ext k; dsimp [c2]; rw [hσ0]; ring
      rw [heq]; exact h1.add h3
  -- Almost-sure convergence of E_k(xStar) for every xStar ∈ optSet f g
  have hE_ae_conv : ∀ xStar ∈ optSet f g, ∀ᵐ ω ∂P,
      ∃ l ≥ 0, Tendsto (fun k ↦ stochEnergyState f g γ t ρ xStar k (x k ω, y k ω)) atTop (𝓝 l) := by
    intro xStar hxStar
    let E : ℕ → Ω → ℝ := fun k ω ↦ stochEnergyState f g γ t ρ xStar k (x k ω, y k ω)
    obtain ⟨hE_int, hE_meas, hcond_rec, hscalar_rec⟩ :=
      stochEnergy_condExp_and_int hF hass halg hγ_ub hζ hind hident hxStar
    have hE_nonneg : ∀ k ω, 0 ≤ E k ω := fun k ω ↦ by
      refine stochEnergyState_nonneg hF halg.pos_gamma halg.one_le_rho xStar k (x k ω, y k ω) ?_
      cases k with
      | zero => exact Or.inl rfl
      | succ m => exact Or.inr (halg.g_x_succ_ne_top hF.proper_g m ω)
    obtain ⟨_, hE_int_conv⟩ := recurrence_sqrt_tendsto
      (fun k ↦ integral_nonneg (hE_nonneg k)) hc1_nonneg hc2_nonneg hc1_sum hc2_sum hscalar_rec
    let eps : ℕ → Ω → ℝ := fun k ω ↦ c1 k * Real.sqrt (max 0 (P[E (k + 1) | ℱ k] ω))
    have heps_meas : ∀ k, Measurable[ℱ k] (eps k) := fun k ↦
      (measurable_const.max stronglyMeasurable_condExp.measurable).sqrt.const_mul (c1 k)
    have heps_nonneg : ∀ k ω, 0 ≤ eps k ω := fun k ω ↦
      mul_nonneg (hc1_nonneg k) (Real.sqrt_nonneg _)
    have heps_sum_ae : ∀ᵐ ω ∂P, Summable (fun k ↦ eps k ω) := by
      have hm_ofReal : ∀ k, Measurable (fun ω ↦ ENNReal.ofReal (eps k ω)) := fun k ↦
        ENNReal.measurable_ofReal.comp ((heps_meas k).mono (ℱ.le k) le_rfl)
      have hterm_le : ∀ k, ∫⁻ ω, ENNReal.ofReal (eps k ω) ∂P ≤
          ENNReal.ofReal (c1 k * Real.sqrt (∫ ω, E (k + 1) ω ∂P)) := by
        intro k
        have hm_max : AEStronglyMeasurable (fun ω ↦ max 0 (P[E (k + 1) | ℱ k] ω)) P :=
          (measurable_const.max
            (stronglyMeasurable_condExp.mono (ℱ.le k)).measurable).aestronglyMeasurable
        have hint_max : Integrable (fun ω ↦ max 0 (P[E (k + 1) | ℱ k] ω)) P := by
          refine (integrable_condExp (μ := P) (m := ℱ k) (f := E (k + 1))).norm.mono' hm_max ?_
          filter_upwards with ω
          rw [Real.norm_of_nonneg (le_max_left _ _)]
          exact max_le (norm_nonneg _) (le_abs_self _)
        obtain ⟨hsqrt_i, hjensen⟩ :=
          integral_sqrt_le_sqrt_integral (fun _ ↦ le_max_left _ _) hint_max
        have heps_i : Integrable (eps k) P := hsqrt_i.const_mul (c1 k)
        rw [← ofReal_integral_eq_lintegral_ofReal heps_i (ae_of_all P (heps_nonneg k))]
        have hmax_eq : (fun ω ↦ max 0 (P[E (k + 1) | ℱ k] ω)) =ᵐ[P] P[E (k + 1) | ℱ k] := by
          have hpos_ae : 0 ≤ᵐ[P] P[E (k + 1) | ℱ k] :=
            condExp_nonneg (ae_of_all P (hE_nonneg (k + 1)))
          filter_upwards [hpos_ae] with ω hω
          exact max_eq_right hω
        have hint_max_eq : ∫ ω, max 0 (P[E (k + 1) | ℱ k] ω) ∂P = ∫ ω, E (k + 1) ω ∂P := by
          rw [integral_congr_ae hmax_eq, integral_condExp (ℱ.le k)]
        rw [hint_max_eq] at hjensen
        have heps_int_le : ∫ ω, eps k ω ∂P ≤ c1 k * Real.sqrt (∫ ω, E (k + 1) ω ∂P) := by
          dsimp [eps]; rw [integral_const_mul]
          exact mul_le_mul_of_nonneg_left hjensen (hc1_nonneg k)
        exact ENNReal.ofReal_le_ofReal heps_int_le
      have hsum_rhs : ∑' k, ENNReal.ofReal (c1 k * Real.sqrt (∫ ω, E (k + 1) ω ∂P)) < ⊤ := by
        obtain ⟨B, hB⟩ := isBounded_iff_forall_norm_le.mp hE_int_conv.2.cauchySeq.isBounded_range
        have hB' : ∀ k, ‖∫ ω, E k ω ∂P‖ ≤ B := fun k ↦ hB _ (mem_range_self k)
        let M : ℝ := max B 0
        have hM0 : 0 ≤ M := le_max_right B 0
        have hle_M : ∀ k, c1 k * Real.sqrt (∫ ω, E (k + 1) ω ∂P) ≤ c1 k * Real.sqrt M := by
          intro k
          have h1 : ∫ ω, E (k + 1) ω ∂P ≤ M :=
            ((le_abs_self _).trans (hB' (k + 1))).trans (le_max_left B 0)
          exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt h1) (hc1_nonneg k)
        have hsum_M : Summable (fun k ↦ c1 k * Real.sqrt M) := hc1_sum.mul_right _
        calc ∑' k, ENNReal.ofReal (c1 k * Real.sqrt (∫ ω, E (k + 1) ω ∂P))
            ≤ ∑' k, ENNReal.ofReal (c1 k * Real.sqrt M) :=
              tsum_le_tsum fun k ↦ ENNReal.ofReal_le_ofReal (hle_M k)
          _ = ENNReal.ofReal (∑' k, c1 k * Real.sqrt M) :=
              (ENNReal.ofReal_tsum_of_nonneg (fun k ↦ mul_nonneg (hc1_nonneg k)
                (Real.sqrt_nonneg _)) hsum_M).symm
          _ < ⊤ := ENNReal.ofReal_lt_top
      have htsum_eq : ∫⁻ ω, ∑' k, ENNReal.ofReal (eps k ω) ∂P =
          ∑' k, ∫⁻ ω, ENNReal.ofReal (eps k ω) ∂P :=
        lintegral_tsum fun k ↦ (hm_ofReal k).aemeasurable
      have hlint_lt : ∫⁻ ω, ∑' k, ENNReal.ofReal (eps k ω) ∂P < ⊤ :=
        htsum_eq ▸ lt_of_le_of_lt (tsum_le_tsum hterm_le) hsum_rhs
      have hae_lt : ∀ᵐ ω ∂P, ∑' k, ENNReal.ofReal (eps k ω) < ⊤ :=
        ae_lt_top (Measurable.tsum hm_ofReal) hlint_lt.ne
      filter_upwards [hae_lt] with ω hω
      refine summable_of_sum_range_le (c := (∑' k, ENNReal.ofReal (eps k ω)).toReal)
        (fun k ↦ heps_nonneg k ω) fun n ↦ ?_
      have hsum_le : ENNReal.ofReal (∑ i ∈ range n, eps i ω) ≤
          ∑' k, ENNReal.ofReal (eps k ω) := by
        rw [ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ heps_nonneg i ω)]
        exact sum_le_tsum (range n)
      exact (ENNReal.ofReal_le_iff_le_toReal hω.ne).mp hsum_le
    obtain ⟨ξInf, hξ0, _, hξ_conv, _⟩ := robbins_siegmund_ae_tendsto
      (χ := fun _ _ ↦ 0)
      hE_meas
      (fun _ ↦ measurable_const)
      (fun k ↦ (heps_meas k).add measurable_const)
      (fun _ ↦ measurable_const)
      hE_nonneg (fun _ _ ↦ le_rfl)
      (fun k ω ↦ add_nonneg (heps_nonneg k ω) (hc2_nonneg k))
      (fun _ _ ↦ le_rfl) hE_int
      (ae_of_all P fun _ ↦ summable_zero)
      (heps_sum_ae.mono fun ω hω ↦ hω.add hc2_sum) fun k ↦ by
        filter_upwards [hcond_rec k] with ω hω
        dsimp [eps]; linarith
    filter_upwards [hξ_conv] with ω hω
    exact ⟨ξInf ω, hξ0 ω, hω⟩
  -- Deduce deterministic pathwise weak convergence on a full-measure event
  obtain ⟨xStar₀, hxStar₀⟩ := hF.nonempty_optSet
  have hF_ae_lim : ∀ᵐ ω ∂P,
      Tendsto (fun k ↦ TauCeti.compositeObj f g (x (k + 1) ω) - optVal f g) atTop (𝓝 0) := by
    filter_upwards [hE_ae_conv xStar₀ hxStar₀] with ω ⟨l, _, hl⟩
    obtain ⟨B, hB⟩ := isBounded_iff_forall_norm_le.mp hl.cauchySeq.isBounded_range
    let M : ℝ := max B 0
    refine squeeze_zero (g := fun k ↦ M / (2 * ρ⁻¹ * γ k * t k ^ 2)) (fun k ↦ sub_nonneg.mpr
      (hF.optVal_le_compositeObj (halg.g_x_succ_ne_top hF.proper_g k ω))) (fun k ↦ ?_) ?_
    · have hk_le : 2 * ρ⁻¹ * γ k * t k ^ 2 *
          (TauCeti.compositeObj f g (x (k + 1) ω) - optVal f g) ≤ M := by
        have h1 : stochEnergyState f g γ t ρ xStar₀ (k + 1) (x (k + 1) ω, y (k + 1) ω) ≤ M :=
          ((le_abs_self _).trans (hB _ (mem_range_self (k + 1)))).trans (le_max_left B 0)
        rw [stochEnergyState_def] at h1
        linarith [sq_nonneg ‖(x (k + 1) ω + t (k + 1) • (y (k + 1) ω - x (k + 1) ω)) - xStar₀‖]
      have hden : 0 < 2 * ρ⁻¹ * γ k * t k ^ 2 := by
        have := halg.pos_gamma k; have := halg.weights.pos k; positivity
      exact (le_div_iff₀' hden).mpr hk_le
    · have hden_top : Tendsto (fun k ↦ 2 * ρ⁻¹ * γ k * t k ^ 2) atTop atTop := by
        have heq : (fun k ↦ 2 * ρ⁻¹ * γ k * t k ^ 2) =
            fun k ↦ (2 * ρ⁻¹) * (γ k * t k ^ 2) := by ext k; ring
        rw [heq]; exact hgt_top.const_mul_atTop (by positivity)
      simpa [div_eq_mul_inv] using (tendsto_const_nhds (x := M)).div_atTop hden_top
  have hcl_ae : ∀ᵐ ω ∂P, Optimization.weakSeqClusterSet (fun k ↦ x k ω) ⊆ optSet f g := by
    filter_upwards [hF_ae_lim] with ω hFω
    rintro xCl ⟨φ, hφ, hlim⟩
    let ψ : ℕ → ℕ := fun n ↦ φ (n + 1) - 1
    have hφ_pos : ∀ n, 1 ≤ φ (n + 1) := fun n ↦
      Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (Nat.zero_le (φ n)) (hφ (Nat.lt_succ_self n)))
    have hψ_succ : ∀ n, ψ n + 1 = φ (n + 1) := fun n ↦ Nat.sub_add_cancel (hφ_pos n)
    have hψ_top : Tendsto ψ atTop atTop :=
      tendsto_atTop_mono (fun n ↦ Nat.le_sub_of_add_le (hφ.id_le (n + 1))) tendsto_id
    have hu_weak : Tendsto (fun n ↦ toWeakSpace ℝ H (x (ψ n + 1) ω)) atTop
        (𝓝 (toWeakSpace ℝ H xCl)) := by
      simp_rw [hψ_succ]; exact hlim.comp (tendsto_add_atTop_nat 1)
    have hu_val : Tendsto (fun n ↦ TauCeti.compositeObj f g (x (ψ n + 1) ω)) atTop
        (𝓝 (optVal f g)) := by
      have heq : (fun n ↦ TauCeti.compositeObj f g (x (ψ n + 1) ω)) =
          fun n ↦ (TauCeti.compositeObj f g (x (ψ n + 1) ω) - optVal f g) + optVal f g := by
        ext n; ring
      rw [heq]; simpa using (hFω.comp hψ_top).add (tendsto_const_nhds (x := optVal f g))
    exact hF.mem_optSet_of_tendsto_toWeakSpace
      (fun n ↦ halg.g_x_succ_ne_top hF.proper_g (ψ n) ω) hu_weak hu_val
  have hv_bdd_ae : ∀ᵐ ω ∂P, ∃ Mv : ℝ, ∀ k, ‖stochV t ρ x y k ω‖ ≤ Mv := by
    filter_upwards [hE_ae_conv xStar₀ hxStar₀] with ω ⟨l, _, hl⟩
    obtain ⟨B, hB⟩ := isBounded_iff_forall_norm_le.mp hl.cauchySeq.isBounded_range
    let M : ℝ := max B 0
    refine ⟨Real.sqrt M + ‖xStar₀‖, fun k ↦ ?_⟩
    have hsq : ‖stochV t ρ x y k ω - xStar₀‖ ^ 2 ≤ M := by
      have h1 : stochEnergyState f g γ t ρ xStar₀ k (x k ω, y k ω) ≤ M :=
        ((le_abs_self _).trans (hB _ (mem_range_self k))).trans (le_max_left B 0)
      rw [stochV_eq_add_smul halg k ω]
      rw [stochEnergyState_def] at h1
      cases k with
      | zero => simpa using h1
      | succ m =>
        have hr : 0 ≤ TauCeti.compositeObj f g (x (m + 1) ω) - optVal f g :=
          sub_nonneg.mpr (hF.optVal_le_compositeObj (halg.g_x_succ_ne_top hF.proper_g m ω))
        have hρ_inv : 0 ≤ ρ⁻¹ := inv_nonneg.mpr hρ_pos.le
        have hγm := halg.pos_gamma m
        have htm := halg.weights.nonneg m
        linarith [show 0 ≤ 2 * ρ⁻¹ * γ m * t m ^ 2 *
          (TauCeti.compositeObj f g (x (m + 1) ω) - optVal f g) by positivity]
    have hnorm := Real.le_sqrt_of_sq_le hsq
    calc ‖stochV t ρ x y k ω‖ = ‖(stochV t ρ x y k ω - xStar₀) + xStar₀‖ := by congr 1; abel
      _ ≤ ‖stochV t ρ x y k ω - xStar₀‖ + ‖xStar₀‖ := norm_add_le _ _
      _ ≤ Real.sqrt M + ‖xStar₀‖ := by linarith
  have hx_bdd_ae : ∀ᵐ ω ∂P, IsBounded (range (fun k ↦ x k ω)) := by
    filter_upwards [hv_bdd_ae] with ω ⟨Mv, hMv⟩
    let Mw : ℝ := (1 + 2 * ρ) * Mv
    have hw_bdd : ∀ k, ‖stochW t x k ω‖ ≤ Mw := fun k ↦ by
      have hw := (stochV_w_relations halg k ω).2.1
      rw [hw]
      calc ‖stochV t ρ x y k ω + ρ • (stochV t ρ x y (k + 1) ω - stochV t ρ x y k ω)‖
          ≤ ‖stochV t ρ x y k ω‖ + ‖ρ • (stochV t ρ x y (k + 1) ω - stochV t ρ x y k ω)‖ :=
            norm_add_le _ _
        _ = ‖stochV t ρ x y k ω‖ + ρ * ‖stochV t ρ x y (k + 1) ω - stochV t ρ x y k ω‖ := by
            rw [norm_smul, Real.norm_of_nonneg hρ_pos.le]
        _ ≤ Mv + ρ * (‖stochV t ρ x y (k + 1) ω‖ + ‖stochV t ρ x y k ω‖) :=
            add_le_add (hMv k) (mul_le_mul_of_nonneg_left (norm_sub_le _ _) hρ_pos.le)
        _ ≤ Mv + ρ * (Mv + Mv) :=
            add_le_add le_rfl (mul_le_mul_of_nonneg_left
              (add_le_add (hMv (k + 1)) (hMv k)) hρ_pos.le)
        _ = Mw := by dsimp [Mw]; ring
    let Mx : ℝ := max ‖x 0 ω‖ Mw
    have hx_le : ∀ k, ‖x k ω‖ ≤ Mx := fun k ↦ by
      induction k with
      | zero => exact le_max_left _ _
      | succ m ih =>
        rw [(stochV_w_relations halg m ω).2.2]
        have h0 : 0 ≤ 1 - (t m)⁻¹ :=
          sub_nonneg.mpr (inv_le_one_of_one_le₀ (halg.weights.one_le m))
        have h1 : 0 ≤ (t m)⁻¹ := inv_nonneg.mpr (halg.weights.nonneg m)
        calc ‖(1 - (t m)⁻¹) • x m ω + (t m)⁻¹ • stochW t x m ω‖
            ≤ ‖(1 - (t m)⁻¹) • x m ω‖ + ‖(t m)⁻¹ • stochW t x m ω‖ := norm_add_le _ _
          _ = (1 - (t m)⁻¹) * ‖x m ω‖ + (t m)⁻¹ * ‖stochW t x m ω‖ := by
              rw [norm_smul, norm_smul, Real.norm_of_nonneg h0, Real.norm_of_nonneg h1]
          _ ≤ (1 - (t m)⁻¹) * Mx + (t m)⁻¹ * Mx := by
              gcongr; exact (hw_bdd m).trans (le_max_right _ _)
          _ = Mx := by ring
    exact isBounded_iff_forall_norm_le.mpr ⟨Mx, by rintro _ ⟨k, rfl⟩; exact hx_le k⟩
  have ht_top : Tendsto t atTop atTop := by
    have hγ_le0 : ∀ k, γ k ≤ γ 0 := fun k ↦ by
      induction k with
      | zero => exact le_rfl
      | succ m ih => exact (halg.succ_le_gamma m).trans ih
    have ht_sq_top : Tendsto (fun k ↦ t k ^ 2) atTop atTop := by
      refine tendsto_atTop_mono (fun k ↦ ?_) (hgt_top.atTop_div_const (halg.pos_gamma 0))
      have h0 : 0 ≤ t k ^ 2 := sq_nonneg _
      have hle : γ k * t k ^ 2 ≤ γ 0 * t k ^ 2 := mul_le_mul_of_nonneg_right (hγ_le0 k) h0
      exact (div_le_iff₀' (halg.pos_gamma 0)).mpr hle
    refine tendsto_atTop.mpr fun B ↦ ?_
    refine (tendsto_atTop.mp ht_sq_top ((max B 0) ^ 2)).mono fun k hk ↦ ?_
    have h0 := halg.weights.nonneg k
    have hm0 := le_max_right B 0
    have hle : max B 0 ≤ t k := by nlinarith
    exact (le_max_left B 0).trans hle
  have hinner_ae : ∀ x₁ ∈ optSet f g, ∀ x₂ ∈ optSet f g, ∀ᵐ ω ∂P,
      ∃ β : ℝ, Tendsto (fun k ↦ ⟪x k ω, x₂ - x₁⟫) atTop (𝓝 β) := by
    intro x₁ hx₁ x₂ hx₂
    filter_upwards [hE_ae_conv x₁ hx₁, hE_ae_conv x₂ hx₂] with ω ⟨l₁, _, hl₁⟩ ⟨l₂, _, hl₂⟩
    have hv_lim : Tendsto (fun k ↦ ⟪stochV t ρ x y k ω, x₂ - x₁⟫) atTop
        (𝓝 ((l₁ - l₂ - (‖x₁‖ ^ 2 - ‖x₂‖ ^ 2)) / 2)) := by
      have hdiff : ∀ k : ℕ, ⟪stochV t ρ x y k ω, x₂ - x₁⟫ =
          ((stochEnergyState f g γ t ρ x₁ k (x k ω, y k ω) -
            stochEnergyState f g γ t ρ x₂ k (x k ω, y k ω)) -
            (‖x₁‖ ^ 2 - ‖x₂‖ ^ 2)) / 2 := by
        intro k
        rw [stochV_eq_add_smul halg k ω]
        have hpol : ‖(x k ω + t k • (y k ω - x k ω)) - x₁‖ ^ 2 -
            ‖(x k ω + t k • (y k ω - x k ω)) - x₂‖ ^ 2 =
            2 * ⟪x k ω + t k • (y k ω - x k ω), x₂ - x₁⟫ + ‖x₁‖ ^ 2 - ‖x₂‖ ^ 2 := by
          rw [norm_sub_sq_real, norm_sub_sq_real, inner_sub_right]; ring
        have hE_eq : stochEnergyState f g γ t ρ x₁ k (x k ω, y k ω) -
            stochEnergyState f g γ t ρ x₂ k (x k ω, y k ω) =
            ‖(x k ω + t k • (y k ω - x k ω)) - x₁‖ ^ 2 -
              ‖(x k ω + t k • (y k ω - x k ω)) - x₂‖ ^ 2 := by
          rw [stochEnergyState_def, stochEnergyState_def]; cases k <;> ring
        rw [hE_eq, hpol]; ring
      simp_rw [hdiff]
      exact ((hl₁.sub hl₂).sub tendsto_const_nhds).div_const 2
    have hw_lim : Tendsto (fun k ↦ ⟪stochW t x k ω, x₂ - x₁⟫) atTop
        (𝓝 ((l₁ - l₂ - (‖x₁‖ ^ 2 - ‖x₂‖ ^ 2)) / 2)) := by
      have heq : (fun k ↦ ⟪stochW t x k ω, x₂ - x₁⟫) =
          fun k ↦ ⟪stochV t ρ x y k ω, x₂ - x₁⟫ +
            ρ * (⟪stochV t ρ x y (k + 1) ω, x₂ - x₁⟫ - ⟪stochV t ρ x y k ω, x₂ - x₁⟫) := by
        ext k
        rw [(stochV_w_relations halg k ω).2.1, inner_add_left, real_inner_smul_left,
          inner_sub_left]
      rw [heq]
      simpa using hv_lim.add (((hv_lim.comp (tendsto_add_atTop_nat 1)).sub hv_lim).const_mul ρ)
    obtain ⟨ν, _, hpos, hdiv⟩ := harmonic_shifted_tendsto_atTop halg.weights ht_top
    refine ⟨(l₁ - l₂ - (‖x₁‖ ^ 2 - ‖x₂‖ ^ 2)) / 2, ?_⟩
    let a : ℕ → ℝ := fun k ↦ ⟪x (k + ν) ω, x₂ - x₁⟫
    let lam : ℕ → ℝ := fun k ↦ t (k + ν) - 1
    have hrec_lim : Tendsto (fun k ↦ a (k + 1) + lam k * (a (k + 1) - a k)) atTop
        (𝓝 ((l₁ - l₂ - (‖x₁‖ ^ 2 - ‖x₂‖ ^ 2)) / 2)) := by
      have hid : (fun k ↦ a (k + 1) + lam k * (a (k + 1) - a k)) =
          fun k ↦ ⟪stochW t x (k + ν) ω, x₂ - x₁⟫ := by
        ext k; dsimp [a, lam]; rw [stochW_def]
        rw [show k + 1 + ν = (k + ν) + 1 by omega, inner_add_left, real_inner_smul_left,
          inner_sub_left]
        ring
      rw [hid]
      exact (hw_lim.comp (tendsto_add_atTop_nat ν)).congr fun k ↦ by
        simp only [Function.comp_apply]
    exact (tendsto_add_atTop_iff_nat ν).mp (tendsto_of_add_mul_sub hpos hdiv hrec_lim)
  have hx_meas : ∀ k, Measurable (x k) := fun k ↦
    ((halg.measurable_xy_naturalHistFiltration hass.base.measurable_uHat hζ k).1).mono
      (ℱ.le k) le_rfl
  obtain ⟨xBar, hxBar_m, hxBar_mem, hx_weak⟩ :=
    stoch_opial_ae_weak_tendsto hF.nonempty_optSet hx_meas hx_bdd_ae
      (fun y₁ hy₁ y₂ hy₂ ↦ hinner_ae y₂ hy₂ y₁ hy₁) hcl_ae
  refine ⟨xBar, hxBar_m, hxBar_mem, hx_weak, ?_⟩
  filter_upwards [hx_weak, hv_bdd_ae, hx_bdd_ae] with ω hxω ⟨Mv, hMv⟩ hxbddω
  obtain ⟨Mx, hMx⟩ := isBounded_iff_forall_norm_le.mp hxbddω
  rw [TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto] at hxω ⊢
  intro φ
  have hinv_zero : Tendsto (fun k ↦ (t k)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp ht_top
  have hdiff_zero : Tendsto (fun k ↦ φ (y k ω) - φ (x k ω)) atTop (𝓝 0) := by
    have heq : (fun k ↦ φ (y k ω) - φ (x k ω)) =
        fun k ↦ (t k)⁻¹ * φ (stochV t ρ x y k ω - x k ω) := by
      ext k
      have hyx : y k ω - x k ω = (t k)⁻¹ • (stochV t ρ x y k ω - x k ω) := by
        rw [stochY_eq_v halg k ω, sub_smul, one_smul, smul_sub]; abel
      rw [← φ.map_sub, hyx, φ.map_smul, smul_eq_mul]
    rw [heq]
    refine squeeze_zero_norm' (a := fun k ↦ (t k)⁻¹ * (‖φ‖ * (Mv + Mx))) ?_ ?_
    · filter_upwards with k
      have htk0 : 0 ≤ (t k)⁻¹ := inv_nonneg.mpr (halg.weights.nonneg k)
      rw [norm_mul, Real.norm_of_nonneg htk0]
      refine mul_le_mul_of_nonneg_left ?_ htk0
      calc ‖φ (stochV t ρ x y k ω - x k ω)‖
          ≤ ‖φ‖ * ‖stochV t ρ x y k ω - x k ω‖ := φ.le_opNorm _
        _ ≤ ‖φ‖ * (‖stochV t ρ x y k ω‖ + ‖x k ω‖) := by gcongr; exact norm_sub_le _ _
        _ ≤ ‖φ‖ * (Mv + Mx) := by
          refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
          linarith [hMv k, hMx _ (mem_range_self k)]
    · simpa using hinv_zero.mul_const (‖φ‖ * (Mv + Mx))
  simpa using (hxω φ).add hdiff_zero

end Papers.arxiv_2511_12665

end
