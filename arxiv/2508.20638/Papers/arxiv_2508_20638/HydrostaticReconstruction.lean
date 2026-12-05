module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ernesto Pimentel-García, Lucas O. Müller, Carlos Parés, "High-order fully well-balanced numerical
methods for one-dimensional blood flow with discontinuous properties, friction and gravity",
arXiv:2508.20638 (v1), https://arxiv.org/abs/2508.20638. Original paper copyright (c) 2025 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode, Section 5).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2508_20638.Model
public import Papers.arxiv_2508_20638.Hyperbolicity
public import Papers.arxiv_2508_20638.SteadyStates
public import PaperLib.NumericalAnalysis.FiniteVolume.RiemannSolver

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Generalized Hydrostatic Reconstruction and Path-Conservative Fluctuations for 1D Blood Flow

Formalization of the path-conservative semi-discrete framework, sonic cross-sectional area and
Bernoulli energy unimodality, conjugate-regime momentum-flux gap, and Generalized Hydrostatic
Reconstruction (GHR) with the Harten–Lax–van Leer (HLL) numerical flux from Section 3
(`\label{General methodology}` and `\label{subsec:WB_methods}`) of Ernesto Pimentel-García,
Lucas O. Müller, and Carlos Parés, *High-order fully well-balanced numerical methods for
one-dimensional blood flow with discontinuous properties, friction and gravity*
(`arXiv:2508.20638v1`), under standard Lean axioms.

## Main declarations

- **Path-conservative fluctuations & semi-discrete reduction**: `IsConsistentFluctuation`,
  `IsSigmaConservativeFluctuation`, `IsWellBalancedFluctuation`,
  `pathIntegral_quasilinearMatrix_uIcc`, `pathIntegral_quasilinearMatrix_eq`,
  `semiDiscrete_cellIntegral_eq`.
- **Sonic area, energy unimodality, & conjugate-regime flux gap**: `strictMonoOn_sonicFluxSq`,
  `tendsto_sonicFluxSq_nhdsGT_zero`, `tendsto_sonicFluxSq_atTop`, `exists_sonicArea`, `sonicArea`,
  `sonicArea_pos`, `isCritical_sonicArea`, `isCritical_iff_eq_sonicArea`,
  `isSubcritical_iff_sonicArea_lt`, `isSupercritical_iff_lt_sonicArea`,
  `strictAntiOn_totalEnergy_Ioc_sonicArea`, `strictMonoOn_totalEnergy_Ici_sonicArea`,
  `strictMonoOn_totalEnergy_Ioi_zero`, `tendsto_totalEnergy_atTop`,
  `tendsto_totalEnergy_nhdsGT_zero_atTop`, `tendsto_totalEnergy_nhdsGT_zero_atBot`,
  `tendsto_abs_totalEnergy_nhdsGT_zero_atTop`, `flux_sub_pos_of_conjugate_energy`,
  `not_exists_unrestricted_wb_sigmaConservative_fluctuation`.
- **Generalized Hydrostatic Reconstruction & HLL numerical flux**: `minIntrinsicEnergy`,
  `ghrIntermSigma`, `exists_ghrStarArea`, `ghrStarArea`, `ghrStarArea_pos`, `ghrStarArea_spec`,
  `ghrStarArea_self`, `ghrStarArea_eq_of_admissibleContactJump`, `ghrStateMinus`, `ghrStatePlus`,
  `bloodFlowHLLSpeedLeft`, `bloodFlowHLLSpeedRight`, `bloodFlowHLLFlux`, `bloodFlowHLLFlux_self`,
  `ghrFluctPlus`, `ghrFluctMinus`, `ghrFluct_isConsistent`, `ghrFluct_isSigmaConservative`,
  `ghrFluct_isWellBalanced`, `ghrFluct_ne_zero_of_literalDcadmJump_vein`.

## Source correspondence

- `arXiv:2508.20638v1`, Section 3 (`\label{General methodology}`): `\label{eq:semi_discrete}`,
  `\label{eq:cons}`, `\label{eq:D}`, `\label{eq:sdmethod}` (Section 1).
- `arXiv:2508.20638v1`, Section 3.1 (`\label{subsec:WB_methods}`): `\label{wbpc}`, `\label{wb1o}`
  (Sections 1–2), `\label{fwbD+}`, `\label{fwbD-}`, `\label{w0-}`, `\label{w0+}`, `\label{eq:hll}`
  (Section 3).
-/

@[expose] public section

namespace Papers.arxiv_2508_20638

open Real Filter Set Matrix

/-! ### 1. Path-Conservative Fluctuations and Semi-Discrete Reduction -/

/-- Diagonal consistency condition `D⁻(W, W) = 0` and `D⁺(W, W) = 0` on physical states `W`. -/
def IsConsistentFluctuation (DMinus DPlus : (Fin 5 → ℝ) → (Fin 5 → ℝ) → Fin 2 → ℝ) : Prop :=
  ∀ W, IsPhysicalState W → DMinus W W = 0 ∧ DPlus W W = 0
theorem isConsistentFluctuation_def
    (DMinus DPlus : (Fin 5 → ℝ) → (Fin 5 → ℝ) → Fin 2 → ℝ) :
    IsConsistentFluctuation DMinus DPlus =
      (∀ W, IsPhysicalState W → DMinus W W = 0 ∧ DPlus W W = 0) := rfl
@[simp, grind =] theorem isConsistentFluctuation_iff
    (DMinus DPlus : (Fin 5 → ℝ) → (Fin 5 → ℝ) → Fin 2 → ℝ) :
    IsConsistentFluctuation DMinus DPlus ↔
      ∀ W, IsPhysicalState W → DMinus W W = 0 ∧ DPlus W W = 0 := Iff.rfl

/-- Conservation condition `D⁻(W_l, W_r) + D⁺(W_l, W_r) = F(W_r) - F(W_l)` across interfaces with
continuous vessel parameters `σ_l = σ_r`. -/
def IsSigmaConservativeFluctuation (m n ρ : ℝ)
    (DMinus DPlus : (Fin 5 → ℝ) → (Fin 5 → ℝ) → Fin 2 → ℝ) : Prop :=
  ∀ Wl Wr, IsPhysicalState Wl → IsPhysicalState Wr → stateSigma Wl = stateSigma Wr →
    DMinus Wl Wr + DPlus Wl Wr = bloodFlowFlux m n ρ Wr - bloodFlowFlux m n ρ Wl
theorem isSigmaConservativeFluctuation_def (m n ρ : ℝ)
    (DMinus DPlus : (Fin 5 → ℝ) → (Fin 5 → ℝ) → Fin 2 → ℝ) :
    IsSigmaConservativeFluctuation m n ρ DMinus DPlus =
      (∀ Wl Wr, IsPhysicalState Wl → IsPhysicalState Wr → stateSigma Wl = stateSigma Wr →
        DMinus Wl Wr + DPlus Wl Wr = bloodFlowFlux m n ρ Wr - bloodFlowFlux m n ρ Wl) := rfl
@[simp, grind =] theorem isSigmaConservativeFluctuation_iff (m n ρ : ℝ)
    (DMinus DPlus : (Fin 5 → ℝ) → (Fin 5 → ℝ) → Fin 2 → ℝ) :
    IsSigmaConservativeFluctuation m n ρ DMinus DPlus ↔
      ∀ Wl Wr, IsPhysicalState Wl → IsPhysicalState Wr → stateSigma Wl = stateSigma Wr →
        DMinus Wl Wr + DPlus Wl Wr = bloodFlowFlux m n ρ Wr - bloodFlowFlux m n ρ Wl := Iff.rfl

/-- Well-balanced condition for path-conservative fluctuations: `D⁻(W_l, W_r) = 0` and
`D⁺(W_l, W_r) = 0` on all physical state pairs linked by an admissible contact discontinuity. -/
def IsWellBalancedFluctuation (m n ρ : ℝ)
    (DMinus DPlus : (Fin 5 → ℝ) → (Fin 5 → ℝ) → Fin 2 → ℝ) : Prop :=
  ∀ Wl Wr, IsPhysicalState Wl → IsPhysicalState Wr → IsAdmissibleContactJump m n ρ Wl Wr →
    DMinus Wl Wr = 0 ∧ DPlus Wl Wr = 0
theorem isWellBalancedFluctuation_def (m n ρ : ℝ)
    (DMinus DPlus : (Fin 5 → ℝ) → (Fin 5 → ℝ) → Fin 2 → ℝ) :
    IsWellBalancedFluctuation m n ρ DMinus DPlus =
      (∀ Wl Wr, IsPhysicalState Wl → IsPhysicalState Wr → IsAdmissibleContactJump m n ρ Wl Wr →
        DMinus Wl Wr = 0 ∧ DPlus Wl Wr = 0) := rfl
@[simp, grind =] theorem isWellBalancedFluctuation_iff (m n ρ : ℝ)
    (DMinus DPlus : (Fin 5 → ℝ) → (Fin 5 → ℝ) → Fin 2 → ℝ) :
    IsWellBalancedFluctuation m n ρ DMinus DPlus ↔
      ∀ Wl Wr, IsPhysicalState Wl → IsPhysicalState Wr → IsAdmissibleContactJump m n ρ Wl Wr →
        DMinus Wl Wr = 0 ∧ DPlus Wl Wr = 0 := Iff.rfl

private lemma continuousOn_tubePotentials {m n : ℝ} {s : Set ℝ} {f : ℝ → ℝ}
    (hm : m ≠ -1) (hf : ContinuousOn f s) (hpos : ∀ x ∈ s, 0 < f x) :
    ContinuousOn (fun x ↦ tubePotentialPhi m n (f x)) s ∧
      ContinuousOn (fun x ↦ tubePotentialTildePhi m n (f x)) s :=
  ⟨fun x hx ↦
    (hasDerivAt_tubePotentialPhi hm (hpos x hx)).continuousAt.comp_continuousWithinAt (hf x hx),
   fun x hx ↦
    (hasDerivAt_tubePotentialTildePhi hm (hpos x hx)).continuousAt.comp_continuousWithinAt
      (hf x hx)⟩

private lemma continuousOn_nonconsMatrix_mulVec {m n ρ : ℝ} {s : Set ℝ}
    {W : ℝ → Fin 5 → ℝ} {σ' : ℝ → Fin 3 → ℝ} (hm : m ≠ -1)
    (hW : ContinuousOn W s) (hσ' : ContinuousOn σ' s)
    (hphys : ∀ x ∈ s, IsPhysicalState (W x)) :
    ContinuousOn (fun x ↦ nonconsMatrix m n ρ (W x) *ᵥ σ' x) s := by
  have hW_i : ∀ i : Fin 5, ContinuousOn (fun x ↦ W x i) s :=
    fun i ↦ (continuous_apply i).comp_continuousOn hW
  have hσ'_j : ∀ j : Fin 3, ContinuousOn (fun x ↦ σ' x j) s :=
    fun j ↦ (continuous_apply j).comp_continuousOn hσ'
  have hdiv : ContinuousOn (fun x ↦ W x 0 / W x 3) s :=
    (hW_i 0).div (hW_i 3) fun x hx ↦ ((isPhysicalState_iff _).mp (hphys x hx)).2.2.ne'
  obtain ⟨hPhi, hTilde⟩ := continuousOn_tubePotentials (n := n) hm hdiv fun x hx ↦
    div_pos ((isPhysicalState_iff _).mp (hphys x hx)).1
      ((isPhysicalState_iff _).mp (hphys x hx)).2.2
  rw [continuousOn_pi, Fin.forall_fin_two]
  refine ⟨?_, ?_⟩
  · have hzero : (fun x ↦ (nonconsMatrix m n ρ (W x) *ᵥ σ' x) 0) = fun _ ↦ 0 := by
      funext x; simp [Matrix.mulVec, dotProduct]
    rw [hzero]; exact continuousOn_const
  · have hone : (fun x ↦ (nonconsMatrix m n ρ (W x) *ᵥ σ' x) 1) =
        fun x ↦ (W x 3 / ρ * tubePotentialPhi m n (W x 0 / W x 3)) * σ' x 0 +
          (-(W x 2 / ρ * tubePotentialTildePhi m n (W x 0 / W x 3))) * σ' x 1 +
          (W x 0 / ρ) * σ' x 2 := by
      funext x; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    rw [hone]
    exact ((((hW_i 3).div_const ρ).mul hPhi).mul (hσ'_j 0)).add
      (((((hW_i 2).div_const ρ).mul hTilde).neg).mul (hσ'_j 1)) |>.add
      (((hW_i 0).div_const ρ).mul (hσ'_j 2))

private lemma continuousOn_fluxDeriv {m n ρ : ℝ} {s : Set ℝ}
    {W W' : ℝ → Fin 5 → ℝ} (hm : m ≠ -1)
    (hW : ContinuousOn W s) (hW' : ContinuousOn W' s)
    (hphys : ∀ x ∈ s, IsPhysicalState (W x)) :
    ContinuousOn (fun x ↦ fluxJacobianU m n ρ (W x) *ᵥ stateU (W' x) +
      fluxJacobianSigma m n ρ (W x) *ᵥ stateSigma (W' x)) s := by
  have hW_i : ∀ i : Fin 5, ContinuousOn (fun x ↦ W x i) s :=
    fun i ↦ (continuous_apply i).comp_continuousOn hW
  have hW'_i : ∀ i : Fin 5, ContinuousOn (fun x ↦ W' x i) s :=
    fun i ↦ (continuous_apply i).comp_continuousOn hW'
  let ratio : ℝ → ℝ := fun x ↦ W x 0 / W x 3
  have ha : ContinuousOn ratio s :=
    (hW_i 0).div (hW_i 3) fun x hx ↦ ((isPhysicalState_iff _).mp (hphys x hx)).2.2.ne'
  have ha_pos : ∀ x ∈ s, 0 < ratio x := fun x hx ↦
    div_pos ((isPhysicalState_iff _).mp (hphys x hx)).1
      ((isPhysicalState_iff _).mp (hphys x hx)).2.2
  have hφ' : ContinuousOn (fun x ↦ tubeLawDeriv m n (ratio x)) s := fun x hx ↦
    (hasDerivAt_tubeLawDeriv (ha_pos x hx)).continuousAt.comp_continuousWithinAt (ha x hx)
  obtain ⟨_, hTilde⟩ := continuousOn_tubePotentials (n := n) hm ha ha_pos
  have hu : ContinuousOn (fun x ↦ W x 1 / W x 0) s :=
    (hW_i 1).div (hW_i 0) fun x hx ↦ ((isPhysicalState_iff _).mp (hphys x hx)).1.ne'
  rw [continuousOn_pi, Fin.forall_fin_two]
  refine ⟨?_, ?_⟩
  · have h0 : (fun x ↦ (fluxJacobianU m n ρ (W x) *ᵥ stateU (W' x) +
        fluxJacobianSigma m n ρ (W x) *ᵥ stateSigma (W' x)) 0) = fun x ↦ W' x 1 := by
      funext x; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    rw [h0]; exact hW'_i 1
  · have h1 : (fun x ↦ (fluxJacobianU m n ρ (W x) *ᵥ stateU (W' x) +
        fluxJacobianSigma m n ρ (W x) *ᵥ stateSigma (W' x)) 1) =
        fun x ↦ (-(W x 1 / W x 0) ^ 2 +
            W x 2 / ρ * ratio x * tubeLawDeriv m n (ratio x)) * W' x 0 +
          (2 * (W x 1 / W x 0)) * W' x 1 +
          ((W x 3 / ρ * tubePotentialTildePhi m n (ratio x)) * W' x 2 +
            (W x 2 / ρ * (tubePotentialTildePhi m n (ratio x) -
              ratio x ^ 2 * tubeLawDeriv m n (ratio x))) * W' x 3) := by
      funext x; simp [ratio, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.sum_univ_three]
    rw [h1]
    have hJ0 := ((hu.pow 2).neg.add ((((hW_i 2).div_const ρ).mul ha).mul hφ')).mul (hW'_i 0)
    have hJ1 := ((continuousOn_const (c := (2 : ℝ))).mul hu).mul (hW'_i 1)
    have hS0 := (((hW_i 3).div_const ρ).mul hTilde).mul (hW'_i 2)
    have hS1 := (((hW_i 2).div_const ρ).mul (hTilde.sub ((ha.pow 2).mul hφ'))).mul (hW'_i 3)
    exact (hJ0.add hJ1).add (hS0.add hS1)

/-- General interval path-integral decomposition of `quasilinearMatrix m n ρ (Ψ s) *ᵥ Ψ' s` on
`a..b`: its conservative block integrates to `F(Ψ b) - F(Ψ a) + ∫ S(Ψ s) Ψ_σ'(s) ds`, while its
parameter block integrates to `0`. -/
theorem pathIntegral_quasilinearMatrix_uIcc {m n ρ a b : ℝ} {Ψ Ψ' : ℝ → Fin 5 → ℝ}
    (hm : m ≠ -1) (hΨ : ∀ s ∈ Set.uIcc a b, HasDerivAt Ψ (Ψ' s) s)
    (hΨ' : ContinuousOn Ψ' (Set.uIcc a b))
    (hphys : ∀ s ∈ Set.uIcc a b, IsPhysicalState (Ψ s)) :
    (∫ s in a..b, stateU (quasilinearMatrix m n ρ (Ψ s) *ᵥ Ψ' s)) =
      bloodFlowFlux m n ρ (Ψ b) - bloodFlowFlux m n ρ (Ψ a) +
        (∫ s in a..b, nonconsMatrix m n ρ (Ψ s) *ᵥ (fun k ↦ Ψ' s (Fin.natAdd 2 k))) ∧
    (∫ s in a..b, stateSigma (quasilinearMatrix m n ρ (Ψ s) *ᵥ Ψ' s)) = 0 := by
  have hΨ_cont : ContinuousOn Ψ (Set.uIcc a b) :=
    fun s hs ↦ (hΨ s hs).continuousAt.continuousWithinAt
  have hblock : ∀ s ∈ Set.uIcc a b,
      quasilinearMatrix m n ρ (Ψ s) *ᵥ Ψ' s =
        extendState (fluxJacobianU m n ρ (Ψ s) *ᵥ stateU (Ψ' s) +
          (nonconsMatrix m n ρ (Ψ s) + fluxJacobianSigma m n ρ (Ψ s)) *ᵥ stateSigma (Ψ' s)) 0 := by
    intro s hs
    have hp := (isPhysicalState_iff _).mp (hphys s hs)
    simpa only [extendState_stateU_stateSigma] using
      quasilinearMatrix_mulVec_extendState (n := n) (ρ := ρ) hm hp.1 hp.2.2
        (stateU (Ψ' s)) (stateSigma (Ψ' s))
  refine ⟨?_, ?_⟩
  · have hcongr : (∫ s in a..b, stateU (quasilinearMatrix m n ρ (Ψ s) *ᵥ Ψ' s)) =
        ∫ s in a..b, ((fluxJacobianU m n ρ (Ψ s) *ᵥ stateU (Ψ' s) +
            fluxJacobianSigma m n ρ (Ψ s) *ᵥ stateSigma (Ψ' s)) +
          nonconsMatrix m n ρ (Ψ s) *ᵥ stateSigma (Ψ' s)) := by
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [hblock s hs, stateU_extendState, Matrix.add_mulVec]; abel
    have hF_deriv : ∀ s ∈ Set.uIcc a b,
        HasDerivAt (fun τ ↦ bloodFlowFlux m n ρ (Ψ τ))
          (fluxJacobianU m n ρ (Ψ s) *ᵥ stateU (Ψ' s) +
            fluxJacobianSigma m n ρ (Ψ s) *ᵥ stateSigma (Ψ' s)) s := by
      intro s hs
      have hp := (isPhysicalState_iff _).mp (hphys s hs)
      have hU : HasDerivAt (fun τ ↦ stateU (Ψ τ)) (stateU (Ψ' s)) s := by
        rw [hasDerivAt_pi]; intro i
        simpa [stateU_def] using (hasDerivAt_pi.mp (hΨ s hs)) (Fin.castAdd 3 i)
      have hσ : HasDerivAt (fun τ ↦ stateSigma (Ψ τ)) (stateSigma (Ψ' s)) s := by
        rw [hasDerivAt_pi]; intro k
        simpa [stateSigma_def] using (hasDerivAt_pi.mp (hΨ s hs)) (Fin.natAdd 2 k)
      simpa only [extendState_stateU_stateSigma] using
        hasDerivAt_bloodFlowFlux_comp (m := m) (n := n) (ρ := ρ) hm hp.1 hp.2.2 hU hσ
    have hintF := (continuousOn_fluxDeriv (n := n) (ρ := ρ) hm hΨ_cont hΨ' hphys).intervalIntegrable
      (μ := MeasureTheory.volume)
    have hσ'_cont : ContinuousOn (fun s ↦ stateSigma (Ψ' s)) (Set.uIcc a b) := by
      rw [continuousOn_pi]; intro k
      simpa [stateSigma_def, Function.comp_def] using
        (continuous_apply (Fin.natAdd 2 k)).comp_continuousOn hΨ'
    have hintS := (continuousOn_nonconsMatrix_mulVec (n := n) (ρ := ρ) hm hΨ_cont hσ'_cont
      hphys).intervalIntegrable (μ := MeasureTheory.volume)
    rw [hcongr, intervalIntegral.integral_add hintF hintS,
      intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv hintF]
    simp only [stateSigma_def]
  · have hcongr : (∫ s in a..b, stateSigma (quasilinearMatrix m n ρ (Ψ s) *ᵥ Ψ' s)) =
        ∫ _ in a..b, (0 : Fin 3 → ℝ) :=
      intervalIntegral.integral_congr fun s hs ↦ by rw [hblock s hs, stateSigma_extendState]
    rw [hcongr, intervalIntegral.integral_zero]

/-- Unit-interval path-integral identity for `quasilinearMatrix` along a `C¹` physical path
`Ψ : ℝ → Fin 5 → ℝ` on `[0, 1]`. -/
theorem pathIntegral_quasilinearMatrix_eq {m n ρ : ℝ} {Ψ Ψ' : ℝ → Fin 5 → ℝ}
    (hm : m ≠ -1) (hΨ : ∀ s ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt Ψ (Ψ' s) s)
    (hΨ' : ContinuousOn Ψ' (Set.uIcc (0 : ℝ) 1))
    (hphys : ∀ s ∈ Set.uIcc (0 : ℝ) 1, IsPhysicalState (Ψ s)) :
    (∫ s in (0 : ℝ)..1, stateU (quasilinearMatrix m n ρ (Ψ s) *ᵥ Ψ' s)) =
      bloodFlowFlux m n ρ (Ψ 1) - bloodFlowFlux m n ρ (Ψ 0) +
        (∫ s in (0 : ℝ)..1, nonconsMatrix m n ρ (Ψ s) *ᵥ (fun k ↦ Ψ' s (Fin.natAdd 2 k))) ∧
    (∫ s in (0 : ℝ)..1, stateSigma (quasilinearMatrix m n ρ (Ψ s) *ᵥ Ψ' s)) = 0 :=
  pathIntegral_quasilinearMatrix_uIcc hm hΨ hΨ' hphys

/-- Equivalence of the cell-interior integrals on `[xL, xR]` between the extended quasilinear
semi-discrete scheme and the reduced conservative-variable semi-discrete scheme. -/
theorem semiDiscrete_cellIntegral_eq {m n ρ γ μ xL xR : ℝ}
    {P P' : ℝ → Fin 2 → ℝ} {σ σ' : ℝ → Fin 3 → ℝ} {g : ℝ → ℝ} (hm : m ≠ -1)
    (hP : ∀ x ∈ Set.uIcc xL xR, HasDerivAt P (P' x) x)
    (hσ : ∀ x ∈ Set.uIcc xL xR, HasDerivAt σ (σ' x) x)
    (hP' : ContinuousOn P' (Set.uIcc xL xR)) (hσ' : ContinuousOn σ' (Set.uIcc xL xR))
    (hphys : ∀ x ∈ Set.uIcc xL xR, IsPhysicalState (extendState (P x) (σ x))) :
    let ℙ := fun x ↦ extendState (P x) (σ x)
    let ℙ' := fun x ↦ extendState (P' x) (σ' x)
    (∫ x in xL..xR, stateU (quasilinearMatrix m n ρ (ℙ x) *ᵥ ℙ' x)) -
        (∫ x in xL..xR, stateU (extendedSource ρ γ μ (g x) (ℙ x))) =
      bloodFlowFlux m n ρ (ℙ xR) - bloodFlowFlux m n ρ (ℙ xL) +
        (∫ x in xL..xR, nonconsMatrix m n ρ (ℙ x) *ᵥ σ' x) -
        (∫ x in xL..xR, bloodFlowSource ρ γ μ (g x) (ℙ x)) ∧
    (∫ x in xL..xR, stateSigma (quasilinearMatrix m n ρ (ℙ x) *ᵥ ℙ' x)) -
        (∫ x in xL..xR, stateSigma (extendedSource ρ γ μ (g x) (ℙ x))) = 0 := by
  intro ℙ ℙ'
  have hℙ : ∀ x ∈ Set.uIcc xL xR, HasDerivAt ℙ (ℙ' x) x := by
    intro x hx; rw [hasDerivAt_pi]; intro i; fin_cases i
    · simpa [ℙ, ℙ'] using (hasDerivAt_pi.mp (hP x hx)) 0
    · simpa [ℙ, ℙ'] using (hasDerivAt_pi.mp (hP x hx)) 1
    · simpa [ℙ, ℙ'] using (hasDerivAt_pi.mp (hσ x hx)) 0
    · simpa [ℙ, ℙ'] using (hasDerivAt_pi.mp (hσ x hx)) 1
    · simpa [ℙ, ℙ'] using (hasDerivAt_pi.mp (hσ x hx)) 2
  have hℙ' : ContinuousOn ℙ' (Set.uIcc xL xR) := by
    rw [continuousOn_pi]; intro i; fin_cases i <;> dsimp only [ℙ']
    · simpa [Function.comp_def] using (continuous_apply 0).comp_continuousOn hP'
    · simpa [Function.comp_def] using (continuous_apply 1).comp_continuousOn hP'
    · simpa [Function.comp_def] using (continuous_apply 0).comp_continuousOn hσ'
    · simpa [Function.comp_def] using (continuous_apply 1).comp_continuousOn hσ'
    · simpa [Function.comp_def] using (continuous_apply 2).comp_continuousOn hσ'
  obtain ⟨hU, hSigma⟩ := pathIntegral_quasilinearMatrix_uIcc (m := m) (n := n) (ρ := ρ)
    hm hℙ hℙ' hphys
  have hσ'_eq : ∀ x, (fun k ↦ ℙ' x (Fin.natAdd 2 k)) = σ' x := fun x ↦ by
    rw [← stateSigma_def, stateSigma_extendState]
  simp_rw [hσ'_eq] at hU
  simp only [stateU_extendedSource, stateSigma_extendedSource, intervalIntegral.integral_zero,
    sub_zero, hU, hSigma, and_self]

/-! ### 2. Sonic Area, Energy Unimodality, and Conjugate-Regime Flux Gap -/

private lemma extendState_five (W : Fin 5 → ℝ) :
    extendState ![W 0, W 1] ![W 2, W 3, W 4] = W := by
  nth_rw 6 [← extendState_stateU_stateSigma W]
  congr 1 <;> (ext i; fin_cases i <;> rfl)

private lemma exists_Ici_eq_of_tendsto_atTop {f : ℝ → ℝ} {a y : ℝ}
    (hf : ContinuousOn f (Set.Ici a)) (ha : f a ≤ y) (htop : Tendsto f atTop atTop) :
    ∃ x ∈ Set.Ici a, f x = y := by
  obtain ⟨b, hyb, hab⟩ := ((tendsto_atTop.mp htop y).and (eventually_ge_atTop a)).exists
  obtain ⟨x, hx, hfx⟩ := intermediate_value_Icc hab (hf.mono Icc_subset_Ici_self) ⟨ha, hyb⟩
  exact ⟨x, hx.1, hfx⟩

private lemma exists_Ioi_eq_of_eventually_le_of_tendsto_atTop {f : ℝ → ℝ} {a y : ℝ}
    (hf : ContinuousOn f (Set.Ioi a)) (hlo : ∀ᶠ x in nhdsWithin a (Set.Ioi a), f x ≤ y)
    (htop : Tendsto f atTop atTop) : ∃ x ∈ Set.Ioi a, f x = y := by
  obtain ⟨x₁, hfx₁, hx₁⟩ := (hlo.and self_mem_nhdsWithin).exists
  obtain ⟨x₂, hfx₂, hx₁₂⟩ := ((tendsto_atTop.mp htop y).and (eventually_ge_atTop x₁)).exists
  have hsub : Set.Icc x₁ x₂ ⊆ Set.Ioi a := fun _ hz ↦ lt_of_lt_of_le hx₁ hz.1
  obtain ⟨x, hx, hfx⟩ := intermediate_value_Icc hx₁₂ (hf.mono hsub) ⟨hfx₁, hfx₂⟩
  exact ⟨x, hsub hx, hfx⟩

private lemma exists_Ioc_eq_of_tendsto_nhdsGT_atTop {f : ℝ → ℝ} {b y : ℝ}
    (hb : 0 < b) (hf : ContinuousOn f (Set.Ioc 0 b)) (hfb : f b ≤ y)
    (htop : Tendsto f (nhdsWithin 0 (Set.Ioi 0)) atTop) : ∃ x ∈ Set.Ioc 0 b, f x = y := by
  obtain ⟨x₁, hfx₁, hx₁⟩ := ((tendsto_atTop.mp htop y).and (Ioo_mem_nhdsGT hb)).exists
  have hsub : Set.Icc x₁ b ⊆ Set.Ioc 0 b := fun _ hz ↦ ⟨lt_of_lt_of_le hx₁.1 hz.1, hz.2⟩
  obtain ⟨x, hx, hfx⟩ := intermediate_value_Icc' hx₁.2.le (hf.mono hsub) ⟨hfb, hfx₁⟩
  exact ⟨x, hsub hx, hfx⟩

private lemma tendsto_div_rpow_nhdsGT_zero {p : ℝ} (hp : 0 < p) (A₀ : ℝ) :
    Tendsto (fun A : ℝ ↦ (A / A₀) ^ p) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  have hc : ContinuousAt (fun A : ℝ ↦ (A / A₀) ^ p) 0 :=
    ((continuousAt_id (x := (0 : ℝ))).div_const A₀).rpow_const (Or.inr hp.le)
  have h0 : ((0 : ℝ) / A₀) ^ p = 0 := by rw [zero_div, Real.zero_rpow hp.ne']
  simpa only [h0] using hc.tendsto.mono_left nhdsWithin_le_nhds

private lemma q_ne_zero_of_isSupercritical {m n ρ : ℝ} {W : Fin 5 → ℝ}
    (hsup : IsSupercritical m n ρ W) : W 1 ≠ 0 := by
  intro hq
  rw [isSupercritical_iff, hq, zero_div, abs_zero, waveSpeed_def] at hsup
  linarith [Real.sqrt_nonneg (W 2 / ρ * (W 0 / W 3) * tubeLawDeriv m n (W 0 / W 3))]

private lemma mul_sq_waveSpeed_sq {m n ρ K A₀ pₑ A q : ℝ}
    (hm : 0 < m) (hn : n ≤ 0) (hρ : 0 < ρ) (hK : 0 < K) (hA₀ : 0 < A₀) (hA : 0 < A) :
    A ^ 2 * waveSpeed m n ρ (extendState ![A, q] ![K, A₀, pₑ]) ^ 2 =
      K * A₀ ^ 2 / ρ * (m * (A / A₀) ^ (m + 2) - n * (A / A₀) ^ (n + 2)) := by
  have hphys : IsPhysicalState (extendState ![A, q] ![K, A₀, pₑ]) :=
    (isPhysicalState_extendState _ _).mpr ⟨hA, hK, hA₀⟩
  have ha : 0 < A / A₀ := div_pos hA hA₀
  have hpow : ∀ p : ℝ, (A / A₀) ^ 2 * ((A / A₀) * (A / A₀) ^ (p - 1)) = (A / A₀) ^ (p + 2) :=
    fun p ↦ by
      calc (A / A₀) ^ 2 * ((A / A₀) * (A / A₀) ^ (p - 1))
          = (A / A₀) ^ (2 : ℝ) * ((A / A₀) ^ (1 : ℝ) * (A / A₀) ^ (p - 1)) := by
              rw [Real.rpow_two, Real.rpow_one]
        _ = (A / A₀) ^ (2 + (1 + (p - 1))) := by rw [← Real.rpow_add ha, ← Real.rpow_add ha]
        _ = (A / A₀) ^ (p + 2) := by ring_nf
  rw [waveSpeed_sq hm hn hρ hphys, tubeLawDeriv_def]
  simp only [extendState_zero, extendState_two, extendState_three, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  calc A ^ 2 * (K / ρ * (A / A₀) * (m * (A / A₀) ^ (m - 1) - n * (A / A₀) ^ (n - 1)))
      = K * A₀ ^ 2 / ρ * (m * ((A / A₀) ^ 2 * ((A / A₀) * (A / A₀) ^ (m - 1))) -
          n * ((A / A₀) ^ 2 * ((A / A₀) * (A / A₀) ^ (n - 1)))) := by field_simp [hA₀.ne', hρ.ne']
    _ = K * A₀ ^ 2 / ρ * (m * (A / A₀) ^ (m + 2) - n * (A / A₀) ^ (n + 2)) := by
        rw [hpow m, hpow n]

/-- Strict monotonicity of the squared critical-flux map
`A ↦ K * A₀ ^ 2 / ρ * (m * (A / A₀) ^ (m + 2) - n * (A / A₀) ^ (n + 2))` on `(0, ∞)`. -/
theorem strictMonoOn_sonicFluxSq {m n ρ K A₀ : ℝ}
    (hm : 0 < m) (hn_lo : -2 < n) (hn_hi : n ≤ 0) (hρ : 0 < ρ) (hK : 0 < K) (hA₀ : 0 < A₀) :
    StrictMonoOn (fun A ↦ K * A₀ ^ 2 / ρ * (m * (A / A₀) ^ (m + 2) - n * (A / A₀) ^ (n + 2)))
      (Set.Ioi 0) := by
  intro x hx y _ hxy
  have hax : 0 < x / A₀ := div_pos hx hA₀
  have haxy : x / A₀ < y / A₀ := div_lt_div_of_pos_right hxy hA₀
  have h1 := mul_lt_mul_of_pos_left (Real.rpow_lt_rpow hax.le haxy (by linarith : 0 < m + 2)) hm
  have h2 := mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow hax.le haxy.le (by linarith : 0 ≤ n + 2)) (by linarith : 0 ≤ -n)
  exact mul_lt_mul_of_pos_left (by linarith) (div_pos (mul_pos hK (sq_pos_of_pos hA₀)) hρ)

/-- Right-hand limit `0` at `0⁺` of the squared critical-flux map. -/
theorem tendsto_sonicFluxSq_nhdsGT_zero {m n : ℝ} (ρ K A₀ : ℝ) (hm : 0 < m) (hn_lo : -2 < n) :
    Tendsto (fun A ↦ K * A₀ ^ 2 / ρ * (m * (A / A₀) ^ (m + 2) - n * (A / A₀) ^ (n + 2)))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  have hm_lim := (tendsto_div_rpow_nhdsGT_zero (by linarith : 0 < m + 2) A₀).const_mul m
  have hn_lim := (tendsto_div_rpow_nhdsGT_zero (by linarith : 0 < n + 2) A₀).const_mul n
  simpa using (hm_lim.sub hn_lim).const_mul (K * A₀ ^ 2 / ρ)

/-- Divergence to `+∞` as `A → +∞` of the squared critical-flux map. -/
theorem tendsto_sonicFluxSq_atTop {m n ρ K A₀ : ℝ}
    (hm : 0 < m) (hn_hi : n ≤ 0) (hρ : 0 < ρ) (hK : 0 < K) (hA₀ : 0 < A₀) :
    Tendsto (fun A ↦ K * A₀ ^ 2 / ρ * (m * (A / A₀) ^ (m + 2) - n * (A / A₀) ^ (n + 2)))
      atTop atTop := by
  have hc : 0 < K * A₀ ^ 2 / ρ * m := mul_pos (div_pos (mul_pos hK (sq_pos_of_pos hA₀)) hρ) hm
  have hpow : Tendsto (fun A : ℝ ↦ (A / A₀) ^ (m + 2)) atTop atTop :=
    (tendsto_rpow_atTop (by linarith : 0 < m + 2)).comp (tendsto_id.atTop_div_const hA₀)
  refine Filter.tendsto_atTop_mono' atTop ?_ (Tendsto.const_mul_atTop hc hpow)
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with A hA
  have hnonneg : 0 ≤ (-n) * (A / A₀) ^ (n + 2) :=
    mul_nonneg (by linarith) (Real.rpow_nonneg (div_pos hA hA₀).le _)
  have hc0 : 0 ≤ K * A₀ ^ 2 / ρ := (div_pos (mul_pos hK (sq_pos_of_pos hA₀)) hρ).le
  nlinarith

/-- Existence of a positive sonic cross-sectional area `A > 0` for `q ≠ 0` under physical
parameter bounds. -/
theorem exists_sonicArea {m n ρ q K A₀ : ℝ}
    (hm : 0 < m) (hn_lo : -2 < n) (hn_hi : n ≤ 0) (hρ : 0 < ρ)
    (hq : q ≠ 0) (hK : 0 < K) (hA₀ : 0 < A₀) :
    ∃ A ∈ Set.Ioi (0 : ℝ),
      K * A₀ ^ 2 / ρ * (m * (A / A₀) ^ (m + 2) - n * (A / A₀) ^ (n + 2)) = q ^ 2 := by
  have hdiv : ContinuousOn (fun A : ℝ ↦ A / A₀) (Set.Ioi 0) := continuousOn_id.div_const A₀
  have hpos : ∀ A ∈ Set.Ioi (0 : ℝ), A / A₀ ≠ 0 := fun A hA ↦ (div_pos hA hA₀).ne'
  have hcont : ContinuousOn
      (fun A ↦ K * A₀ ^ 2 / ρ * (m * (A / A₀) ^ (m + 2) - n * (A / A₀) ^ (n + 2))) (Set.Ioi 0) :=
    continuousOn_const.mul
      ((continuousOn_const.mul (hdiv.rpow_const fun A hA ↦ Or.inl (hpos A hA))).sub
        (continuousOn_const.mul (hdiv.rpow_const fun A hA ↦ Or.inl (hpos A hA))))
  exact exists_Ioi_eq_of_eventually_le_of_tendsto_atTop hcont
    ((tendsto_sonicFluxSq_nhdsGT_zero ρ K A₀ hm hn_lo).eventually_le_const (sq_pos_of_ne_zero hq))
    (tendsto_sonicFluxSq_atTop hm hn_hi hρ hK hA₀)

/-- Critical (sonic) cross-sectional area `A_c` for discharge `q` and vessel parameters `(K, A₀)`:
the unique positive solution `A_c > 0` of `|q / A_c| = c(A_c)` when `q ≠ 0` and
`0 < m`, `-2 < n ≤ 0`, `0 < ρ`, `0 < K`, `0 < A₀`, and `0` otherwise. -/
noncomputable def sonicArea (m n ρ q K A₀ : ℝ) : ℝ :=
  if h : 0 < m ∧ -2 < n ∧ n ≤ 0 ∧ 0 < ρ ∧ q ≠ 0 ∧ 0 < K ∧ 0 < A₀ then
    (exists_sonicArea h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2.1
      h.2.2.2.2.2.2).choose
  else 0
theorem sonicArea_def (m n ρ q K A₀ : ℝ) :
    sonicArea m n ρ q K A₀ =
      if h : 0 < m ∧ -2 < n ∧ n ≤ 0 ∧ 0 < ρ ∧ q ≠ 0 ∧ 0 < K ∧ 0 < A₀ then
        (exists_sonicArea h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2.1
          h.2.2.2.2.2.2).choose
      else 0 := rfl
@[simp, grind =] theorem sonicArea_zero (m n ρ K A₀ : ℝ) : sonicArea m n ρ 0 K A₀ = 0 := by
  simp [sonicArea_def]

/-- `sonicArea` is nonnegative for all real arguments. -/
theorem sonicArea_nonneg (m n ρ q K A₀ : ℝ) : 0 ≤ sonicArea m n ρ q K A₀ := by
  rw [sonicArea_def]; split_ifs with h
  · exact (exists_sonicArea h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1
      h.2.2.2.2.2.1 h.2.2.2.2.2.2).choose_spec.1.le
  · exact le_rfl

/-- Strict positivity of `sonicArea` when `q ≠ 0` and physical parameter bounds hold. -/
theorem sonicArea_pos {m n ρ q K A₀ : ℝ}
    (hm : 0 < m) (hn_lo : -2 < n) (hn_hi : n ≤ 0) (hρ : 0 < ρ)
    (hq : q ≠ 0) (hK : 0 < K) (hA₀ : 0 < A₀) : 0 < sonicArea m n ρ q K A₀ := by
  rw [sonicArea_def, dite_eq_left_of_eq_true (eq_true ⟨hm, hn_lo, hn_hi, hρ, hq, hK, hA₀⟩)]
  exact (exists_sonicArea hm hn_lo hn_hi hρ hq hK hA₀).choose_spec.1

private lemma sonicFluxSq_sonicArea {m n ρ q K A₀ : ℝ}
    (hm : 0 < m) (hn_lo : -2 < n) (hn_hi : n ≤ 0) (hρ : 0 < ρ)
    (hq : q ≠ 0) (hK : 0 < K) (hA₀ : 0 < A₀) :
    K * A₀ ^ 2 / ρ *
      (m * (sonicArea m n ρ q K A₀ / A₀) ^ (m + 2) -
        n * (sonicArea m n ρ q K A₀ / A₀) ^ (n + 2)) = q ^ 2 := by
  rw [sonicArea_def, dite_eq_left_of_eq_true (eq_true ⟨hm, hn_lo, hn_hi, hρ, hq, hK, hA₀⟩)]
  exact (exists_sonicArea hm hn_lo hn_hi hρ hq hK hA₀).choose_spec.2

@[simp, grind =] theorem sonicArea_neg (m n ρ q K A₀ : ℝ) :
    sonicArea m n ρ (-q) K A₀ = sonicArea m n ρ q K A₀ := by
  by_cases h : 0 < m ∧ -2 < n ∧ n ≤ 0 ∧ 0 < ρ ∧ q ≠ 0 ∧ 0 < K ∧ 0 < A₀
  · rcases h with ⟨hm, hn_lo, hn_hi, hρ, hq, hK, hA₀⟩
    have hnq : -q ≠ 0 := neg_ne_zero.mpr hq
    refine (strictMonoOn_sonicFluxSq hm hn_lo hn_hi hρ hK hA₀).injOn
      (sonicArea_pos hm hn_lo hn_hi hρ hnq hK hA₀) (sonicArea_pos hm hn_lo hn_hi hρ hq hK hA₀) ?_
    rw [sonicFluxSq_sonicArea hm hn_lo hn_hi hρ hnq hK hA₀,
      sonicFluxSq_sonicArea hm hn_lo hn_hi hρ hq hK hA₀, neg_sq]
  · have h' : ¬ (0 < m ∧ -2 < n ∧ n ≤ 0 ∧ 0 < ρ ∧ -q ≠ 0 ∧ 0 < K ∧ 0 < A₀) :=
      fun ⟨hm, hn_lo, hn_hi, hρ, hnq, hK, hA₀⟩ ↦
        h ⟨hm, hn_lo, hn_hi, hρ, neg_ne_zero.mp hnq, hK, hA₀⟩
    rw [sonicArea_def, sonicArea_def]; simp only [h, h', ↓reduceDIte]

/-- At `A = sonicArea m n ρ q K A₀` with `q ≠ 0`, the state is critical (`|u| = c`). -/
theorem isCritical_sonicArea {m n ρ q K A₀ : ℝ} (pₑ : ℝ)
    (hm : 0 < m) (hn_lo : -2 < n) (hn_hi : n ≤ 0) (hρ : 0 < ρ)
    (hq : q ≠ 0) (hK : 0 < K) (hA₀ : 0 < A₀) :
    IsCritical m n ρ (extendState ![sonicArea m n ρ q K A₀, q] ![K, A₀, pₑ]) := by
  set Ac := sonicArea m n ρ q K A₀
  have hAc : 0 < Ac := sonicArea_pos hm hn_lo hn_hi hρ hq hK hA₀
  have hphys : IsPhysicalState (extendState ![Ac, q] ![K, A₀, pₑ]) :=
    (isPhysicalState_extendState _ _).mpr ⟨hAc, hK, hA₀⟩
  have hc : 0 < waveSpeed m n ρ (extendState ![Ac, q] ![K, A₀, pₑ]) :=
    waveSpeed_pos hm hn_hi hρ hphys
  have hsq : (q / Ac) ^ 2 = waveSpeed m n ρ (extendState ![Ac, q] ![K, A₀, pₑ]) ^ 2 := by
    apply mul_left_cancel₀ (sq_pos_of_pos hAc).ne'
    rw [show Ac ^ 2 * (q / Ac) ^ 2 = q ^ 2 from by field_simp [hAc.ne'],
      mul_sq_waveSpeed_sq hm hn_hi hρ hK hA₀ hAc,
      sonicFluxSq_sonicArea hm hn_lo hn_hi hρ hq hK hA₀]
  rw [isCritical_iff]
  simp only [extendState_zero, extendState_one, Matrix.cons_val_zero, Matrix.cons_val_one]
  rwa [← abs_of_pos hc, ← sq_eq_sq_iff_abs_eq_abs]

/-- A physical state `W` is subcritical if and only if
`sonicArea m n ρ (W 1) (W 2) (W 3) < W 0`. -/
theorem isSubcritical_iff_sonicArea_lt {m n ρ : ℝ} {W : Fin 5 → ℝ}
    (hm : 0 < m) (hn_lo : -2 < n) (hn_hi : n ≤ 0) (hρ : 0 < ρ) (hphys : IsPhysicalState W) :
    IsSubcritical m n ρ W ↔ sonicArea m n ρ (W 1) (W 2) (W 3) < W 0 := by
  obtain ⟨hA, hK, hA₀⟩ := (isPhysicalState_iff W).mp hphys
  have hc : 0 < waveSpeed m n ρ W := waveSpeed_pos hm hn_hi hρ hphys
  by_cases hq : W 1 = 0
  · rw [isSubcritical_iff, hq, sonicArea_zero, zero_div, abs_zero]
    exact ⟨fun _ ↦ hA, fun _ ↦ hc⟩
  · have hAc := sonicArea_pos hm hn_lo hn_hi hρ hq hK hA₀
    have hmul := mul_sq_waveSpeed_sq (pₑ := W 4) (q := W 1) hm hn_hi hρ hK hA₀ hA
    rw [extendState_five W] at hmul
    rw [isSubcritical_iff, ← abs_of_pos hc, ← sq_lt_sq, ← mul_lt_mul_iff_right₀ (sq_pos_of_pos hA),
      show W 0 ^ 2 * (W 1 / W 0) ^ 2 = W 1 ^ 2 from by field_simp [hA.ne'], hmul,
      ← sonicFluxSq_sonicArea hm hn_lo hn_hi hρ hq hK hA₀]
    exact (strictMonoOn_sonicFluxSq hm hn_lo hn_hi hρ hK hA₀).lt_iff_lt hAc hA

/-- A physical state `W` is supercritical if and only if
`W 0 < sonicArea m n ρ (W 1) (W 2) (W 3)`. -/
theorem isSupercritical_iff_lt_sonicArea {m n ρ : ℝ} {W : Fin 5 → ℝ}
    (hm : 0 < m) (hn_lo : -2 < n) (hn_hi : n ≤ 0) (hρ : 0 < ρ) (hphys : IsPhysicalState W) :
    IsSupercritical m n ρ W ↔ W 0 < sonicArea m n ρ (W 1) (W 2) (W 3) := by
  obtain ⟨hA, hK, hA₀⟩ := (isPhysicalState_iff W).mp hphys
  have hc : 0 < waveSpeed m n ρ W := waveSpeed_pos hm hn_hi hρ hphys
  by_cases hq : W 1 = 0
  · rw [isSupercritical_iff, hq, sonicArea_zero, zero_div, abs_zero]
    exact ⟨fun h ↦ absurd h (not_lt.mpr hc.le), fun h ↦ absurd h (not_lt.mpr hA.le)⟩
  · have hAc := sonicArea_pos hm hn_lo hn_hi hρ hq hK hA₀
    have hmul := mul_sq_waveSpeed_sq (pₑ := W 4) (q := W 1) hm hn_hi hρ hK hA₀ hA
    rw [extendState_five W] at hmul
    rw [isSupercritical_iff, ← abs_of_pos hc, ← sq_lt_sq,
      ← mul_lt_mul_iff_right₀ (sq_pos_of_pos hA), hmul,
      show W 0 ^ 2 * (W 1 / W 0) ^ 2 = W 1 ^ 2 from by field_simp [hA.ne'],
      ← sonicFluxSq_sonicArea hm hn_lo hn_hi hρ hq hK hA₀]
    exact (strictMonoOn_sonicFluxSq hm hn_lo hn_hi hρ hK hA₀).lt_iff_lt hA hAc

/-- A physical state `W` is critical if and only if `W 0 = sonicArea m n ρ (W 1) (W 2) (W 3)`. -/
theorem isCritical_iff_eq_sonicArea {m n ρ : ℝ} {W : Fin 5 → ℝ}
    (hm : 0 < m) (hn_lo : -2 < n) (hn_hi : n ≤ 0) (hρ : 0 < ρ) (hphys : IsPhysicalState W) :
    IsCritical m n ρ W ↔ W 0 = sonicArea m n ρ (W 1) (W 2) (W 3) := by
  have hsub := isSubcritical_iff_sonicArea_lt hm hn_lo hn_hi hρ hphys
  have hsup := isSupercritical_iff_lt_sonicArea hm hn_lo hn_hi hρ hphys
  rw [isSubcritical_iff] at hsub; rw [isSupercritical_iff] at hsup; rw [isCritical_iff]
  exact ⟨fun h ↦ le_antisymm (not_lt.mp (hsub.not.mp (by linarith)))
      (not_lt.mp (hsup.not.mp (by linarith))),
    fun h ↦ le_antisymm (not_lt.mp (hsup.not.mpr (by linarith)))
      (not_lt.mp (hsub.not.mpr (by linarith)))⟩

private lemma totalEnergy_extendState_pair (m n ρ A q K A₀ pₑ : ℝ) :
    totalEnergy m n ρ (extendState ![A, q] ![K, A₀, pₑ]) =
      ρ / 2 * (q / A) ^ 2 + K * tubeLaw m n (A / A₀) + pₑ := by
  rw [totalEnergy_def, extendState_zero, extendState_one, extendState_two, extendState_three,
    extendState_four]
  rfl

private lemma hasDerivAt_totalEnergy_area {m n ρ q K A₀ pₑ A : ℝ} (hA : 0 < A) (hA₀ : 0 < A₀) :
    HasDerivAt (fun x ↦ totalEnergy m n ρ (extendState ![x, q] ![K, A₀, pₑ]))
      ((-ρ * (q / A) ^ 2 + K * (A / A₀) * tubeLawDeriv m n (A / A₀)) / A) A := by
  convert hasDerivAt_totalEnergy_stationary (m := m) (n := n) (ρ := ρ) (q₀ := q)
    (A := fun x ↦ x) (A' := 1) (σ := fun _ ↦ ![K, A₀, pₑ]) (σ' := 0)
    (hasDerivAt_id A) (hasDerivAt_const A ![K, A₀, pₑ]) hA hA₀ using 1
  change _ = ((-ρ * (q / A) ^ 2 + K * (A / A₀) * tubeLawDeriv m n (A / A₀)) * 1 +
      A * tubeLaw m n (A / A₀) * 0 - K * (A / A₀) ^ 2 * tubeLawDeriv m n (A / A₀) * 0 +
      A * 0) / A
  ring

private lemma deriv_totalEnergy_area_eq {m n ρ q K A₀ pₑ A : ℝ}
    (hm : 0 < m) (hn : n ≤ 0) (hρ : 0 < ρ) (hK : 0 < K) (hA₀ : 0 < A₀) (hA : 0 < A) :
    deriv (fun x ↦ totalEnergy m n ρ (extendState ![x, q] ![K, A₀, pₑ])) A =
      ρ * (waveSpeed m n ρ (extendState ![A, q] ![K, A₀, pₑ]) ^ 2 - (q / A) ^ 2) / A := by
  have hphys : IsPhysicalState (extendState ![A, q] ![K, A₀, pₑ]) :=
    (isPhysicalState_extendState _ _).mpr ⟨hA, hK, hA₀⟩
  rw [(hasDerivAt_totalEnergy_area hA hA₀).deriv, waveSpeed_sq hm hn hρ hphys]
  simp only [extendState_zero, extendState_two, extendState_three, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  field_simp [hρ.ne', hA.ne']; ring

private lemma continuousOn_totalEnergy_Ioi {m n ρ q K A₀ pₑ : ℝ} (hA₀ : 0 < A₀) :
    ContinuousOn (fun A ↦ totalEnergy m n ρ (extendState ![A, q] ![K, A₀, pₑ])) (Set.Ioi 0) :=
  fun _ hA ↦ (hasDerivAt_totalEnergy_area hA hA₀).continuousAt.continuousWithinAt

/-- Strict decrease of `A ↦ totalEnergy m n ρ (extendState ![A, q] ![K, A₀, pₑ])` on the
supercritical branch `Set.Ioc 0 (sonicArea m n ρ q K A₀)`. -/
theorem strictAntiOn_totalEnergy_Ioc_sonicArea {m n ρ q K A₀ pₑ : ℝ}
    (hm : 0 < m) (hn_lo : -2 < n) (hn_hi : n ≤ 0) (hρ : 0 < ρ) (hK : 0 < K) (hA₀ : 0 < A₀) :
    StrictAntiOn (fun A ↦ totalEnergy m n ρ (extendState ![A, q] ![K, A₀, pₑ]))
      (Set.Ioc 0 (sonicArea m n ρ q K A₀)) := by
  refine strictAntiOn_of_deriv_neg (convex_Ioc 0 _)
    ((continuousOn_totalEnergy_Ioi hA₀).mono Ioc_subset_Ioi_self) fun A hA ↦ ?_
  rw [interior_Ioc] at hA
  have hphys : IsPhysicalState (extendState ![A, q] ![K, A₀, pₑ]) :=
    (isPhysicalState_extendState _ _).mpr ⟨hA.1, hK, hA₀⟩
  have hsup : IsSupercritical m n ρ (extendState ![A, q] ![K, A₀, pₑ]) := by
    rw [isSupercritical_iff_lt_sonicArea hm hn_lo hn_hi hρ hphys]
    simpa [Matrix.head_cons] using hA.2
  rw [isSupercritical_iff] at hsup
  simp only [extendState_zero, extendState_one, Matrix.cons_val_zero, Matrix.cons_val_one] at hsup
  have hsq_lt : waveSpeed m n ρ (extendState ![A, q] ![K, A₀, pₑ]) ^ 2 < (q / A) ^ 2 := by
    rwa [sq_lt_sq, abs_of_nonneg (waveSpeed_pos hm hn_hi hρ hphys).le]
  rw [deriv_totalEnergy_area_eq hm hn_hi hρ hK hA₀ hA.1]
  exact div_neg_of_neg_of_pos (by nlinarith) hA.1

/-- Strict increase of `A ↦ totalEnergy m n ρ (extendState ![A, q] ![K, A₀, pₑ])` on the
subcritical branch `Set.Ici (sonicArea m n ρ q K A₀)` when `q ≠ 0`. -/
theorem strictMonoOn_totalEnergy_Ici_sonicArea {m n ρ q K A₀ pₑ : ℝ}
    (hm : 0 < m) (hn_lo : -2 < n) (hn_hi : n ≤ 0) (hρ : 0 < ρ)
    (hq : q ≠ 0) (hK : 0 < K) (hA₀ : 0 < A₀) :
    StrictMonoOn (fun A ↦ totalEnergy m n ρ (extendState ![A, q] ![K, A₀, pₑ]))
      (Set.Ici (sonicArea m n ρ q K A₀)) := by
  have hAc := sonicArea_pos hm hn_lo hn_hi hρ hq hK hA₀
  refine strictMonoOn_of_deriv_pos (convex_Ici _)
    ((continuousOn_totalEnergy_Ioi hA₀).mono fun _ hA ↦ lt_of_lt_of_le hAc hA) fun A hA ↦ ?_
  rw [interior_Ici] at hA
  have hA_pos : 0 < A := lt_trans hAc hA
  have hphys : IsPhysicalState (extendState ![A, q] ![K, A₀, pₑ]) :=
    (isPhysicalState_extendState _ _).mpr ⟨hA_pos, hK, hA₀⟩
  have hsub : IsSubcritical m n ρ (extendState ![A, q] ![K, A₀, pₑ]) := by
    rw [isSubcritical_iff_sonicArea_lt hm hn_lo hn_hi hρ hphys]
    simpa [Matrix.head_cons] using hA
  rw [isSubcritical_iff] at hsub
  simp only [extendState_zero, extendState_one, Matrix.cons_val_zero, Matrix.cons_val_one] at hsub
  have hsq_lt : (q / A) ^ 2 < waveSpeed m n ρ (extendState ![A, q] ![K, A₀, pₑ]) ^ 2 := by
    rwa [sq_lt_sq, abs_of_pos (waveSpeed_pos hm hn_hi hρ hphys)]
  rw [deriv_totalEnergy_area_eq hm hn_hi hρ hK hA₀ hA_pos]
  exact div_pos (by nlinarith) hA_pos

/-- Strict increase of `A ↦ totalEnergy m n ρ (extendState ![A, 0] ![K, A₀, pₑ])` on `(0, ∞)` at
zero discharge `q = 0`. -/
theorem strictMonoOn_totalEnergy_Ioi_zero {m n ρ K A₀ pₑ : ℝ}
    (hm : 0 < m) (hn_hi : n ≤ 0) (hK : 0 < K) (hA₀ : 0 < A₀) :
    StrictMonoOn (fun A ↦ totalEnergy m n ρ (extendState ![A, 0] ![K, A₀, pₑ])) (Set.Ioi 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioi 0) (continuousOn_totalEnergy_Ioi hA₀) fun A hA ↦ ?_
  rw [interior_Ioi] at hA
  rw [(hasDerivAt_totalEnergy_area hA hA₀).deriv, zero_div, sq, mul_zero, mul_zero, zero_add]
  exact div_pos (mul_pos (mul_pos hK (div_pos hA hA₀))
    (tubeLawDeriv_pos hm hn_hi (div_pos hA hA₀))) hA

/-- Global minimum of `totalEnergy` at `sonicArea m n ρ q K A₀` on `(0, ∞)` when `q ≠ 0`. -/
theorem totalEnergy_sonicArea_le {m n ρ q K A₀ pₑ A : ℝ}
    (hm : 0 < m) (hn_lo : -2 < n) (hn_hi : n ≤ 0) (hρ : 0 < ρ)
    (hq : q ≠ 0) (hK : 0 < K) (hA₀ : 0 < A₀) (hA : 0 < A) :
    totalEnergy m n ρ (extendState ![sonicArea m n ρ q K A₀, q] ![K, A₀, pₑ]) ≤
      totalEnergy m n ρ (extendState ![A, q] ![K, A₀, pₑ]) := by
  set Ac := sonicArea m n ρ q K A₀
  have hAc := sonicArea_pos hm hn_lo hn_hi hρ hq hK hA₀
  rcases le_or_gt A Ac with hle | hgt
  · exact (strictAntiOn_totalEnergy_Ioc_sonicArea hm hn_lo hn_hi hρ hK hA₀).antitoneOn
      ⟨hA, hle⟩ ⟨hAc, le_rfl⟩ hle
  · exact (strictMonoOn_totalEnergy_Ici_sonicArea hm hn_lo hn_hi hρ hq hK hA₀).monotoneOn
      le_rfl hgt.le hgt.le

/-- Divergence of `totalEnergy` to `+∞` as `A → +∞` for all discharges `q`. -/
theorem tendsto_totalEnergy_atTop {m n ρ q K A₀ pₑ : ℝ}
    (hm : 0 < m) (hn_hi : n ≤ 0) (hρ : 0 < ρ) (hK : 0 < K) (hA₀ : 0 < A₀) :
    Tendsto (fun A ↦ totalEnergy m n ρ (extendState ![A, q] ![K, A₀, pₑ])) atTop atTop := by
  have hm_top : Tendsto (fun A : ℝ ↦ K * (A / A₀) ^ m + (pₑ - K)) atTop atTop :=
    (Tendsto.const_mul_atTop hK ((tendsto_rpow_atTop hm).comp
      (tendsto_id.atTop_div_const hA₀))).atTop_add tendsto_const_nhds
  refine Filter.tendsto_atTop_mono' atTop ?_ hm_top
  filter_upwards [eventually_ge_atTop A₀] with A hA
  have hn_le := Real.rpow_le_one_of_one_le_of_nonpos ((one_le_div hA₀).mpr hA) hn_hi
  have hkin : 0 ≤ ρ / 2 * (q / A) ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
  rw [totalEnergy_extendState_pair, tubeLaw_def]
  nlinarith

/-- Divergence of `totalEnergy` to `+∞` as `A → 0⁺` whenever `q ≠ 0` and `-2 < n ≤ 0`. -/
theorem tendsto_totalEnergy_nhdsGT_zero_atTop {m n ρ q K A₀ pₑ : ℝ}
    (hm : 0 < m) (hn_lo : -2 < n) (hρ : 0 < ρ) (hq : q ≠ 0) (hA₀ : 0 < A₀) :
    Tendsto (fun A ↦ totalEnergy m n ρ (extendState ![A, q] ![K, A₀, pₑ]))
      (nhdsWithin 0 (Set.Ioi 0)) atTop := by
  have hnum_lim : Tendsto (fun A : ℝ ↦ ρ / 2 * (q / A₀) ^ 2 - K * (A / A₀) ^ (n + 2))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (ρ / 2 * (q / A₀) ^ 2)) := by
    simpa using tendsto_const_nhds.sub
      ((tendsto_div_rpow_nhdsGT_zero (by linarith : 0 < n + 2) A₀).const_mul K)
  have hsq_pos : 0 < ρ / 2 * (q / A₀) ^ 2 :=
    mul_pos (half_pos hρ) (sq_pos_of_ne_zero (div_ne_zero hq hA₀.ne'))
  have hinv_top : Tendsto (fun A : ℝ ↦ ((A / A₀) ^ 2)⁻¹) (nhdsWithin 0 (Set.Ioi 0)) atTop := by
    refine tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (by simpa [Real.rpow_two] using tendsto_div_rpow_nhdsGT_zero zero_lt_two A₀) ?_)
    filter_upwards [self_mem_nhdsWithin] with A hA using sq_pos_of_pos (div_pos hA hA₀)
  have hm_lim : Tendsto (fun A : ℝ ↦ K * (A / A₀) ^ m + pₑ)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds pₑ) := by
    simpa using ((tendsto_div_rpow_nhdsGT_zero hm A₀).const_mul K).add tendsto_const_nhds
  refine Tendsto.congr' ?_ ((Tendsto.pos_mul_atTop hsq_pos hnum_lim hinv_top).atTop_add hm_lim)
  filter_upwards [self_mem_nhdsWithin] with A (hA : 0 < A)
  have ha : 0 < A / A₀ := div_pos hA hA₀
  have han : (A / A₀) ^ (n + 2) * ((A / A₀) ^ 2)⁻¹ = (A / A₀) ^ n := by
    have hmul : (A / A₀) ^ n * (A / A₀) ^ 2 = (A / A₀) ^ (n + 2) := by
      rw [← Real.rpow_two, ← Real.rpow_add ha]
    rw [← hmul, mul_assoc, mul_inv_cancel₀ (sq_pos_of_pos ha).ne', mul_one]
  have hq_eq : (q / A₀) ^ 2 * ((A / A₀) ^ 2)⁻¹ = (q / A) ^ 2 := by field_simp [hA.ne', hA₀.ne']
  rw [totalEnergy_extendState_pair, tubeLaw_def]
  calc (ρ / 2 * (q / A₀) ^ 2 - K * (A / A₀) ^ (n + 2)) * ((A / A₀) ^ 2)⁻¹ +
        (K * (A / A₀) ^ m + pₑ)
      = ρ / 2 * ((q / A₀) ^ 2 * ((A / A₀) ^ 2)⁻¹) -
          K * ((A / A₀) ^ (n + 2) * ((A / A₀) ^ 2)⁻¹) + K * (A / A₀) ^ m + pₑ := by ring
    _ = ρ / 2 * (q / A) ^ 2 + K * ((A / A₀) ^ m - (A / A₀) ^ n) + pₑ := by rw [hq_eq, han]; ring

/-- Divergence of `totalEnergy` to `-∞` as `A → 0⁺` at zero discharge `q = 0` when `n < 0`. -/
theorem tendsto_totalEnergy_nhdsGT_zero_atBot {m n ρ K A₀ pₑ : ℝ}
    (hm : 0 < m) (hn : n < 0) (hK : 0 < K) (hA₀ : 0 < A₀) :
    Tendsto (fun A ↦ totalEnergy m n ρ (extendState ![A, 0] ![K, A₀, pₑ]))
      (nhdsWithin 0 (Set.Ioi 0)) atBot := by
  have hdiv : Tendsto (fun A : ℝ ↦ A / A₀) (nhdsWithin 0 (Set.Ioi 0))
      (nhdsWithin 0 (Set.Ioi 0)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · simpa using ((continuousAt_id (x := (0 : ℝ))).tendsto.div_const A₀).mono_left
        nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with A hA using div_pos hA hA₀
  have hn_bot : Tendsto (fun A : ℝ ↦ -(K * (A / A₀) ^ n)) (nhdsWithin 0 (Set.Ioi 0)) atBot :=
    tendsto_neg_atTop_atBot.comp
      (Tendsto.const_mul_atTop hK ((tendsto_rpow_neg_nhdsGT_zero hn).comp hdiv))
  have hm_lim : Tendsto (fun A : ℝ ↦ K * (A / A₀) ^ m + pₑ)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds pₑ) := by
    simpa using ((tendsto_div_rpow_nhdsGT_zero hm A₀).const_mul K).add tendsto_const_nhds
  refine Tendsto.congr' ?_ (hm_lim.add_atBot hn_bot)
  filter_upwards [self_mem_nhdsWithin] with A _
  rw [totalEnergy_extendState_pair, tubeLaw_def]; ring

/-- Unboundedness `|totalEnergy| → +∞` as `A → 0⁺` whenever `q ≠ 0` or `n < 0`. -/
theorem tendsto_abs_totalEnergy_nhdsGT_zero_atTop {m n ρ q K A₀ pₑ : ℝ}
    (hm : 0 < m) (hn_lo : -2 < n) (hρ : 0 < ρ) (hK : 0 < K) (hA₀ : 0 < A₀) (hqn : q ≠ 0 ∨ n < 0) :
    Tendsto (fun A ↦ |totalEnergy m n ρ (extendState ![A, q] ![K, A₀, pₑ])|)
      (nhdsWithin 0 (Set.Ioi 0)) atTop := by
  by_cases hq : q ≠ 0
  · exact tendsto_abs_atTop_atTop.comp (tendsto_totalEnergy_nhdsGT_zero_atTop hm hn_lo hρ hq hA₀)
  · push Not at hq; subst hq
    exact tendsto_abs_atBot_atTop.comp
      (tendsto_totalEnergy_nhdsGT_zero_atBot hm (hqn.resolve_left (not_not.mpr rfl)) hK hA₀)

private lemma tendsto_totalEnergy_nhdsGT_zero_of_zero {m ρ K A₀ pₑ : ℝ} (hm : 0 < m) :
    Tendsto (fun A ↦ totalEnergy m 0 ρ (extendState ![A, 0] ![K, A₀, pₑ]))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (-K + pₑ)) := by
  have hlim : Tendsto (fun A : ℝ ↦ K * ((A / A₀) ^ m - 1) + pₑ)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (-K + pₑ)) := by
    have h0 := (((tendsto_div_rpow_nhdsGT_zero hm A₀).sub
      (tendsto_const_nhds (x := (1 : ℝ)))).const_mul K).add (tendsto_const_nhds (x := pₑ))
    rwa [show K * (0 - 1) + pₑ = -K + pₑ from by ring] at h0
  refine Tendsto.congr' ?_ hlim
  filter_upwards [self_mem_nhdsWithin] with A _
  rw [totalEnergy_extendState_pair, tubeLaw_def, Real.rpow_zero]; ring

private lemma rho_mul_flux_sub_area_mul_energy {m n ρ q K A₀ pₑ A : ℝ}
    (hm : m ≠ -1) (hρ : ρ ≠ 0) (hA : 0 < A) (hA₀ : 0 < A₀) :
    ρ * bloodFlowFlux m n ρ (extendState ![A, q] ![K, A₀, pₑ]) 1 -
        A * totalEnergy m n ρ (extendState ![A, q] ![K, A₀, pₑ]) =
      ρ * q ^ 2 / (2 * A) - K * A₀ * tubePotentialPhi m n (A / A₀) - A * pₑ := by
  have hrel := tubePotentialPhi_add_tildePhi (n := n) hm (div_pos hA hA₀)
  have htilde : tubePotentialTildePhi m n (A / A₀) =
      A / A₀ * tubeLaw m n (A / A₀) - tubePotentialPhi m n (A / A₀) := by linarith
  rw [totalEnergy_extendState_pair, bloodFlowFlux_one]
  simp only [extendState_zero, extendState_one, extendState_two, extendState_three,
    Matrix.cons_val_zero, Matrix.cons_val_one, htilde]
  field_simp [hρ, hA.ne', hA₀.ne']; ring

/-- Strict momentum-flux increase `F_2(W_r) - F_2(W_l) > 0` from any supercritical physical state
`W_l` to its conjugate subcritical physical state `W_r` sharing `σ_l = σ_r`, `q_l = q_r`, and
`Γ(W_l) = Γ(W_r)`. -/
theorem flux_sub_pos_of_conjugate_energy {m n ρ : ℝ} {Wl Wr : Fin 5 → ℝ}
    (hm : 0 < m) (hn_lo : -2 < n) (hn_hi : n ≤ 0) (hρ : 0 < ρ)
    (hpl : IsPhysicalState Wl) (hpr : IsPhysicalState Wr)
    (hσ : stateSigma Wl = stateSigma Wr) (hq : Wl 1 = Wr 1)
    (hE : totalEnergy m n ρ Wl = totalEnergy m n ρ Wr)
    (hsup : IsSupercritical m n ρ Wl) (hsub : IsSubcritical m n ρ Wr) :
    0 < bloodFlowFlux m n ρ Wr 1 - bloodFlowFlux m n ρ Wl 1 := by
  have hm1 : m ≠ -1 := by linarith
  set q := Wl 1; set K := Wl 2; set A₀ := Wl 3; set pₑ := Wl 4; set Γ₀ := totalEnergy m n ρ Wl
  obtain ⟨hAl, hK, hA₀⟩ := (isPhysicalState_iff Wl).mp hpl
  have hAr : 0 < Wr 0 := ((isPhysicalState_iff Wr).mp hpr).1
  have hσK : Wr 2 = K := by simpa [K] using (congrFun hσ 0).symm
  have hσA₀ : Wr 3 = A₀ := by simpa [A₀] using (congrFun hσ 1).symm
  have hσpₑ : Wr 4 = pₑ := by simpa [pₑ] using (congrFun hσ 2).symm
  have hWl_eq : extendState ![Wl 0, q] ![K, A₀, pₑ] = Wl := extendState_five Wl
  have hWr_eq : extendState ![Wr 0, q] ![K, A₀, pₑ] = Wr := by
    rw [hq, ← hσK, ← hσA₀, ← hσpₑ]; exact extendState_five Wr
  have hq_ne : q ≠ 0 := q_ne_zero_of_isSupercritical hsup
  set Ac := sonicArea m n ρ q K A₀
  have hAl_lt_Ac : Wl 0 < Ac := (isSupercritical_iff_lt_sonicArea hm hn_lo hn_hi hρ hpl).mp hsup
  have hAc_lt_Ar : Ac < Wr 0 := by
    simpa [Ac, q, K, A₀, hq, hσK, hσA₀] using
      (isSubcritical_iff_sonicArea_lt hm hn_lo hn_hi hρ hpr).mp hsub
  let H : ℝ → ℝ := fun A ↦
    ρ * q ^ 2 / (2 * A) - K * A₀ * tubePotentialPhi m n (A / A₀) - A * pₑ + A * Γ₀
  have hH_deriv : ∀ A > 0,
      HasDerivAt H (Γ₀ - totalEnergy m n ρ (extendState ![A, q] ![K, A₀, pₑ])) A := by
    intro A hA
    have h1' : HasDerivAt (fun x : ℝ ↦ ρ * q ^ 2 / (2 * x)) (-(ρ / 2 * (q / A) ^ 2)) A := by
      convert (hasDerivAt_inv hA.ne').const_mul (ρ * q ^ 2 / 2) using 1
      · funext x; ring
      · field_simp [hA.ne']
    have hcomp : HasDerivAt (fun x ↦ tubePotentialPhi m n (x / A₀))
        (tubeLaw m n (A / A₀) * (1 / A₀)) A := by
      simpa [Function.comp_def] using
        (hasDerivAt_tubePotentialPhi (n := n) hm1 (div_pos hA hA₀)).comp A
          ((hasDerivAt_id A).div_const A₀)
    have h2 : HasDerivAt (fun x ↦ K * A₀ * tubePotentialPhi m n (x / A₀))
        (K * tubeLaw m n (A / A₀)) A := by
      have hA₀_ne : A₀ ≠ 0 := hA₀.ne'
      convert hcomp.const_mul (K * A₀) using 1; field_simp [hA₀_ne]
    have h3 : HasDerivAt (fun x : ℝ ↦ x * pₑ) pₑ A := by simpa using (hasDerivAt_id A).mul_const pₑ
    have h4 : HasDerivAt (fun x : ℝ ↦ x * Γ₀) Γ₀ A := by simpa using (hasDerivAt_id A).mul_const Γ₀
    convert ((h1'.sub h2).sub h3).add h4 using 1
    rw [totalEnergy_extendState_pair]; ring
  have hH_mono : StrictMonoOn H (Set.Icc (Wl 0) (Wr 0)) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _)
      (fun A hA ↦ (hH_deriv A (lt_of_lt_of_le hAl hA.1)).continuousAt.continuousWithinAt)
      fun A hA ↦ ?_
    rw [interior_Icc] at hA
    have hA_pos : 0 < A := lt_trans hAl hA.1
    rw [(hH_deriv A hA_pos).deriv, sub_pos]
    rcases le_or_gt A Ac with hle | hgt
    · have hlt := strictAntiOn_totalEnergy_Ioc_sonicArea (q := q) (K := K) (A₀ := A₀) (pₑ := pₑ)
        hm hn_lo hn_hi hρ hK hA₀ ⟨hAl, hAl_lt_Ac.le⟩ ⟨hA_pos, hle⟩ hA.1
      dsimp only at hlt; rwa [hWl_eq] at hlt
    · have hlt := strictMonoOn_totalEnergy_Ici_sonicArea (K := K) (A₀ := A₀) (pₑ := pₑ)
        hm hn_lo hn_hi hρ hq_ne hK hA₀ hgt.le hAc_lt_Ar.le hA.2
      dsimp only at hlt; rwa [hWr_eq, ← hE] at hlt
  have hlt := hH_mono ⟨le_rfl, (lt_trans hAl_lt_Ac hAc_lt_Ar).le⟩
    ⟨(lt_trans hAl_lt_Ac hAc_lt_Ar).le, le_rfl⟩ (lt_trans hAl_lt_Ac hAc_lt_Ar)
  have hHl : H (Wl 0) = ρ * bloodFlowFlux m n ρ Wl 1 := by
    have hid := rho_mul_flux_sub_area_mul_energy (n := n) (q := q) (K := K) (A₀ := A₀) (pₑ := pₑ)
      hm1 hρ.ne' hAl hA₀
    rw [hWl_eq] at hid; dsimp only [H, Γ₀]; linarith
  have hHr : H (Wr 0) = ρ * bloodFlowFlux m n ρ Wr 1 := by
    have hid := rho_mul_flux_sub_area_mul_energy (n := n) (q := q) (K := K) (A₀ := A₀) (pₑ := pₑ)
      hm1 hρ.ne' hAr hA₀
    rw [hWr_eq, ← hE] at hid; dsimp only [H, Γ₀]; linarith
  rw [hHl, hHr] at hlt
  exact (mul_pos_iff_of_pos_left hρ).mp (by linarith)

/-- Impossibility of an unrestricted well-balanced `σ`-conservative fluctuation: no pair
`(DMinus, DPlus)` satisfying `IsSigmaConservativeFluctuation m n ρ DMinus DPlus` can vanish on all
opposite-regime physical state pairs `(Wl, Wr)` with `Wl 1 = Wr 1` and
`totalEnergy m n ρ Wl = totalEnergy m n ρ Wr`. -/
theorem not_exists_unrestricted_wb_sigmaConservative_fluctuation {m n ρ : ℝ}
    (hm : 0 < m) (hn_lo : -2 < n) (hn_hi : n ≤ 0) (hρ : 0 < ρ) :
    ¬ ∃ DMinus DPlus : (Fin 5 → ℝ) → (Fin 5 → ℝ) → Fin 2 → ℝ,
      IsSigmaConservativeFluctuation m n ρ DMinus DPlus ∧
      ∀ Wl Wr, IsPhysicalState Wl → IsPhysicalState Wr →
        ¬ IsSameRegime m n ρ Wl Wr → Wl 1 = Wr 1 →
        totalEnergy m n ρ Wl = totalEnergy m n ρ Wr →
        DMinus Wl Wr = 0 ∧ DPlus Wl Wr = 0 := by
  rintro ⟨DMinus, DPlus, hcons, hwb⟩
  have h1 : (1 : ℝ) ≠ 0 := one_ne_zero
  have h01 : (0 : ℝ) < 1 := zero_lt_one
  set Ac := sonicArea m n ρ 1 1 1
  have hAc : 0 < Ac := sonicArea_pos hm hn_lo hn_hi hρ h1 h01 h01
  let Wl : Fin 5 → ℝ := extendState ![Ac / 2, 1] ![1, 1, 0]
  have hpl : IsPhysicalState Wl := (isPhysicalState_extendState _ _).mpr ⟨half_pos hAc, h01, h01⟩
  have hsup : IsSupercritical m n ρ Wl := by
    rw [isSupercritical_iff_lt_sonicArea hm hn_lo hn_hi hρ hpl]
    simpa [Wl, Ac, Matrix.head_cons] using half_lt_self hAc
  have hE_gt : totalEnergy m n ρ (extendState ![Ac, 1] ![1, 1, 0]) < totalEnergy m n ρ Wl :=
    strictAntiOn_totalEnergy_Ioc_sonicArea hm hn_lo hn_hi hρ h01 h01
      ⟨half_pos hAc, (half_lt_self hAc).le⟩ ⟨hAc, le_rfl⟩ (half_lt_self hAc)
  obtain ⟨Ar, hAr_ge, hE_eq⟩ := exists_Ici_eq_of_tendsto_atTop
    ((continuousOn_totalEnergy_Ioi h01).mono fun _ (hx : Ac ≤ _) ↦ lt_of_lt_of_le hAc hx)
    hE_gt.le (tendsto_totalEnergy_atTop hm hn_hi hρ h01 h01)
  have hAr_gt : Ac < Ar := lt_of_le_of_ne hAr_ge fun hEq ↦ hE_gt.ne (hEq ▸ hE_eq)
  let Wr : Fin 5 → ℝ := extendState ![Ar, 1] ![1, 1, 0]
  have hpr : IsPhysicalState Wr :=
    (isPhysicalState_extendState _ _).mpr ⟨lt_trans hAc hAr_gt, h01, h01⟩
  have hsub : IsSubcritical m n ρ Wr := by
    rw [isSubcritical_iff_sonicArea_lt hm hn_lo hn_hi hρ hpr]
    simpa [Wr, Ac, Matrix.head_cons] using hAr_gt
  have hnot_same : ¬ IsSameRegime m n ρ Wl Wr := by
    rw [isSameRegime_iff]
    rintro (⟨h1', _⟩ | ⟨_, h2'⟩ | ⟨h3', _⟩)
    · exact h1'.not_isSupercritical hsup
    · exact hsub.not_isSupercritical h2'
    · exact hsup.not_isCritical h3'
  have hσ : stateSigma Wl = stateSigma Wr := by simp [Wl, Wr]
  have hq : Wl 1 = Wr 1 := by simp [Wl, Wr]
  obtain ⟨hDM, hDP⟩ := hwb Wl Wr hpl hpr hnot_same hq hE_eq.symm
  have hsum := hcons Wl Wr hpl hpr hσ
  rw [hDM, hDP, add_zero] at hsum
  have hgap := flux_sub_pos_of_conjugate_energy hm hn_lo hn_hi hρ hpl hpr hσ hq hE_eq.symm
    hsup hsub
  have hzero1 := congrFun hsum.symm 1
  rw [Pi.sub_apply, Pi.zero_apply] at hzero1; linarith

/-! ### 3. Generalized Hydrostatic Reconstruction (GHR) and HLL Numerical Flux -/

/-- Minimum (or `0` when unbounded below) of the intrinsic Bernoulli energy
`A ↦ (ρ / 2) * (q / A) ^ 2 + K * φ(A / A₀)` on `(0, ∞)`: equal to its global minimum at
`sonicArea m n ρ q K A₀` when `q ≠ 0`, to `-K` when `q = 0` and `n = 0`, and to `0` when `q = 0`
and `n ≠ 0` (where for `n < 0` the intrinsic energy ranges over all of `ℝ`). -/
noncomputable def minIntrinsicEnergy (m n ρ q K A₀ : ℝ) : ℝ :=
  if q ≠ 0 then
    ρ / 2 * (q / sonicArea m n ρ q K A₀) ^ 2 + K * tubeLaw m n (sonicArea m n ρ q K A₀ / A₀)
  else if n = 0 then -K else 0
theorem minIntrinsicEnergy_def (m n ρ q K A₀ : ℝ) :
    minIntrinsicEnergy m n ρ q K A₀ =
      if q ≠ 0 then
        ρ / 2 * (q / sonicArea m n ρ q K A₀) ^ 2 + K * tubeLaw m n (sonicArea m n ρ q K A₀ / A₀)
      else if n = 0 then -K else 0 := rfl
@[simp, grind =] theorem minIntrinsicEnergy_zero_zero (m ρ K A₀ : ℝ) :
    minIntrinsicEnergy m 0 ρ 0 K A₀ = -K := by simp [minIntrinsicEnergy_def]
@[simp, grind =] theorem minIntrinsicEnergy_zero_of_ne_zero {n : ℝ} (hn : n ≠ 0) (m ρ K A₀ : ℝ) :
    minIntrinsicEnergy m n ρ 0 K A₀ = 0 := by simp [minIntrinsicEnergy_def, hn]

/-- Intermediate vessel parameter vector `σ₀ = ![K₀, A₀,₀, pₑ,₀]` for Generalized Hydrostatic
Reconstruction: coincides with `stateSigma Wl` whenever `stateSigma Wl = stateSigma Wr`, and
otherwise averages `(K, A₀)` and selects `pₑ,₀` strictly below the critical solvability barrier of
both states. -/
noncomputable def ghrIntermSigma (m n ρ : ℝ) (Wl Wr : Fin 5 → ℝ) : Fin 3 → ℝ :=
  if stateSigma Wl = stateSigma Wr then stateSigma Wl
  else
    let K₀ := (Wl 2 + Wr 2) / 2
    let A₀₀ := (Wl 3 + Wr 3) / 2
    let pₑ₀ := min ((Wl 4 + Wr 4) / 2)
      (min (totalEnergy m n ρ Wl - minIntrinsicEnergy m n ρ (Wl 1) K₀ A₀₀)
        (totalEnergy m n ρ Wr - minIntrinsicEnergy m n ρ (Wr 1) K₀ A₀₀) - 1)
    ![K₀, A₀₀, pₑ₀]
theorem ghrIntermSigma_def (m n ρ : ℝ) (Wl Wr : Fin 5 → ℝ) :
    ghrIntermSigma m n ρ Wl Wr =
      if stateSigma Wl = stateSigma Wr then stateSigma Wl
      else
        let K₀ := (Wl 2 + Wr 2) / 2
        let A₀₀ := (Wl 3 + Wr 3) / 2
        let pₑ₀ := min ((Wl 4 + Wr 4) / 2)
          (min (totalEnergy m n ρ Wl - minIntrinsicEnergy m n ρ (Wl 1) K₀ A₀₀)
            (totalEnergy m n ρ Wr - minIntrinsicEnergy m n ρ (Wr 1) K₀ A₀₀) - 1)
        ![K₀, A₀₀, pₑ₀] := rfl
@[simp, grind =] theorem ghrIntermSigma_self (m n ρ : ℝ) (W : Fin 5 → ℝ) :
    ghrIntermSigma m n ρ W W = stateSigma W := by simp [ghrIntermSigma_def]

/-- When `stateSigma Wl = stateSigma Wr`, `ghrIntermSigma` returns `stateSigma Wl`. -/
theorem ghrIntermSigma_of_eq (m n ρ : ℝ) {Wl Wr : Fin 5 → ℝ} (hσ : stateSigma Wl = stateSigma Wr) :
    ghrIntermSigma m n ρ Wl Wr = stateSigma Wl := by simp [ghrIntermSigma_def, hσ]

/-- Symmetry of `ghrIntermSigma` under swapping `(Wl, Wr)`. -/
theorem ghrIntermSigma_symm (m n ρ : ℝ) (Wl Wr : Fin 5 → ℝ) :
    ghrIntermSigma m n ρ Wl Wr = ghrIntermSigma m n ρ Wr Wl := by
  by_cases hσ : stateSigma Wl = stateSigma Wr
  · rw [ghrIntermSigma_of_eq m n ρ hσ, ghrIntermSigma_of_eq m n ρ hσ.symm, hσ]
  · have hσ' : stateSigma Wr ≠ stateSigma Wl := Ne.symm hσ
    rw [ghrIntermSigma_def, ghrIntermSigma_def]; simp only [hσ, hσ', ↓reduceIte]
    rw [show (Wl 2 + Wr 2) / 2 = (Wr 2 + Wl 2) / 2 from by ring,
      show (Wl 3 + Wr 3) / 2 = (Wr 3 + Wl 3) / 2 from by ring,
      show (Wl 4 + Wr 4) / 2 = (Wr 4 + Wl 4) / 2 from by ring,
      min_comm (totalEnergy _ _ _ Wl - _)]

/-- Positivity of `K₀` and `A₀,₀` in `ghrIntermSigma` for physical states `(Wl, Wr)`. -/
theorem ghrIntermSigma_pos (m n ρ : ℝ) {Wl Wr : Fin 5 → ℝ}
    (hpl : IsPhysicalState Wl) (hpr : IsPhysicalState Wr) :
    0 < ghrIntermSigma m n ρ Wl Wr 0 ∧ 0 < ghrIntermSigma m n ρ Wl Wr 1 := by
  obtain ⟨_, hKl, hA₀l⟩ := (isPhysicalState_iff Wl).mp hpl
  obtain ⟨_, hKr, hA₀r⟩ := (isPhysicalState_iff Wr).mp hpr
  rw [ghrIntermSigma_def]; split_ifs
  · exact ⟨hKl, hA₀l⟩
  · exact ⟨by dsimp; linarith, by dsimp; linarith⟩

/-- Existence of a positive cross-sectional area root in the prescribed flow-regime branch solving
the GHR Bernoulli energy equation. -/
theorem exists_ghrStarArea {m n ρ q Γ : ℝ} {sup : Bool} {σ₀ : Fin 3 → ℝ}
    (hm : 0 < m) (hn_lo : -2 < n) (hn_hi : n ≤ 0) (hρ : 0 < ρ)
    (hK₀ : 0 < σ₀ 0) (hA₀₀ : 0 < σ₀ 1) (hsup_q : sup = true → q ≠ 0)
    (hq_ne : q ≠ 0 → minIntrinsicEnergy m n ρ q (σ₀ 0) (σ₀ 1) + σ₀ 2 ≤ Γ)
    (hq_zero : q = 0 → n = 0 → -σ₀ 0 + σ₀ 2 < Γ) :
    ∃ A : ℝ,
      (if sup then A ∈ Set.Ioc 0 (sonicArea m n ρ q (σ₀ 0) (σ₀ 1))
       else 0 < A ∧ sonicArea m n ρ q (σ₀ 0) (σ₀ 1) ≤ A) ∧
      totalEnergy m n ρ (extendState ![A, q] σ₀) = Γ := by
  have hσ_eq : ∀ x, extendState ![x, q] σ₀ = extendState ![x, q] ![σ₀ 0, σ₀ 1, σ₀ 2] :=
    fun x ↦ by congr 1; ext i; fin_cases i <;> rfl
  simp_rw [hσ_eq]
  by_cases hq : q ≠ 0
  · set Ac := sonicArea m n ρ q (σ₀ 0) (σ₀ 1)
    have hAc : 0 < Ac := sonicArea_pos hm hn_lo hn_hi hρ hq hK₀ hA₀₀
    have hmin_eq : totalEnergy m n ρ (extendState ![Ac, q] ![σ₀ 0, σ₀ 1, σ₀ 2]) =
        minIntrinsicEnergy m n ρ q (σ₀ 0) (σ₀ 1) + σ₀ 2 := by
      rw [totalEnergy_extendState_pair, minIntrinsicEnergy_def,
        ite_eq_left_iff.mpr (fun hn ↦ absurd hq hn)]
    have hle := hmin_eq.trans_le (hq_ne hq)
    cases sup
    · simp only [Bool.false_eq_true, ↓reduceIte]
      obtain ⟨A, hA_ge, hEq⟩ := exists_Ici_eq_of_tendsto_atTop
        ((continuousOn_totalEnergy_Ioi hA₀₀).mono fun _ (hx : Ac ≤ _) ↦ lt_of_lt_of_le hAc hx)
        hle (tendsto_totalEnergy_atTop hm hn_hi hρ hK₀ hA₀₀)
      exact ⟨A, ⟨lt_of_lt_of_le hAc hA_ge, hA_ge⟩, hEq⟩
    · simp only [↓reduceIte]
      exact exists_Ioc_eq_of_tendsto_nhdsGT_atTop hAc
        ((continuousOn_totalEnergy_Ioi hA₀₀).mono Ioc_subset_Ioi_self)
        hle (tendsto_totalEnergy_nhdsGT_zero_atTop hm hn_lo hρ hq hA₀₀)
  · push Not at hq
    have hsup_f : sup = false := by
      cases sup
      · rfl
      · exact absurd hq (hsup_q rfl)
    subst hq hsup_f
    simp only [Bool.false_eq_true, ↓reduceIte, sonicArea_zero]
    have hlo : ∀ᶠ A in nhdsWithin 0 (Set.Ioi 0),
        totalEnergy m n ρ (extendState ![A, 0] ![σ₀ 0, σ₀ 1, σ₀ 2]) ≤ Γ := by
      by_cases hn0 : n = 0
      · subst hn0
        exact (tendsto_totalEnergy_nhdsGT_zero_of_zero hm).eventually_le_const (hq_zero rfl rfl)
      · exact tendsto_atBot.mp
          (tendsto_totalEnergy_nhdsGT_zero_atBot hm (lt_of_le_of_ne hn_hi hn0) hK₀ hA₀₀) Γ
    obtain ⟨A, hA_pos, hEq⟩ := exists_Ioi_eq_of_eventually_le_of_tendsto_atTop
      (continuousOn_totalEnergy_Ioi hA₀₀) hlo (tendsto_totalEnergy_atTop hm hn_hi hρ hK₀ hA₀₀)
    exact ⟨A, ⟨hA_pos, hA_pos.le⟩, hEq⟩

/-- Reconstructed GHR cross-sectional area `A* > 0` for state `W` and intermediate parameter vector
`σ₀`, selecting the unique positive Bernoulli-energy root in the flow regime of `W` (`0 < A* ≤ A_c`
with `A* < A_c` above minimum if `IsSupercritical m n ρ W`, and `A* ≥ A_c` otherwise). -/
noncomputable def ghrStarArea (m n ρ : ℝ) (W : Fin 5 → ℝ) (σ₀ : Fin 3 → ℝ) : ℝ :=
  if h : 0 < m ∧ -2 < n ∧ n ≤ 0 ∧ 0 < ρ ∧ 0 < σ₀ 0 ∧ 0 < σ₀ 1 ∧
      (decide (waveSpeed m n ρ W < |W 1 / W 0|) = true → W 1 ≠ 0) ∧
      (W 1 ≠ 0 → minIntrinsicEnergy m n ρ (W 1) (σ₀ 0) (σ₀ 1) + σ₀ 2 ≤ totalEnergy m n ρ W) ∧
      (W 1 = 0 → n = 0 → -σ₀ 0 + σ₀ 2 < totalEnergy m n ρ W) then
    (exists_ghrStarArea h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2.1
      h.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2).choose
  else 1
theorem ghrStarArea_def (m n ρ : ℝ) (W : Fin 5 → ℝ) (σ₀ : Fin 3 → ℝ) :
    ghrStarArea m n ρ W σ₀ =
      if h : 0 < m ∧ -2 < n ∧ n ≤ 0 ∧ 0 < ρ ∧ 0 < σ₀ 0 ∧ 0 < σ₀ 1 ∧
          (decide (waveSpeed m n ρ W < |W 1 / W 0|) = true → W 1 ≠ 0) ∧
          (W 1 ≠ 0 → minIntrinsicEnergy m n ρ (W 1) (σ₀ 0) (σ₀ 1) + σ₀ 2 ≤ totalEnergy m n ρ W) ∧
          (W 1 = 0 → n = 0 → -σ₀ 0 + σ₀ 2 < totalEnergy m n ρ W) then
        (exists_ghrStarArea h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2.1
          h.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2).choose
      else 1 := rfl

private lemma ghrStarArea_regime_mem {m n ρ : ℝ} {W : Fin 5 → ℝ} {σ₀ : Fin 3 → ℝ}
    (hm : 0 < m) (hn_lo : -2 < n) (hn_hi : n ≤ 0) (hρ : 0 < ρ)
    (hK₀ : 0 < σ₀ 0) (hA₀₀ : 0 < σ₀ 1)
    (hq_ne : W 1 ≠ 0 →
      minIntrinsicEnergy m n ρ (W 1) (σ₀ 0) (σ₀ 1) + σ₀ 2 ≤ totalEnergy m n ρ W)
    (hq_zero : W 1 = 0 → n = 0 → -σ₀ 0 + σ₀ 2 < totalEnergy m n ρ W) :
    (IsSupercritical m n ρ W →
      ghrStarArea m n ρ W σ₀ ∈ Set.Ioc 0 (sonicArea m n ρ (W 1) (σ₀ 0) (σ₀ 1))) ∧
    (¬ IsSupercritical m n ρ W →
      0 < ghrStarArea m n ρ W σ₀ ∧
        sonicArea m n ρ (W 1) (σ₀ 0) (σ₀ 1) ≤ ghrStarArea m n ρ W σ₀) := by
  have hsup_q : decide (waveSpeed m n ρ W < |W 1 / W 0|) = true → W 1 ≠ 0 :=
    fun hd ↦ q_ne_zero_of_isSupercritical ((isSupercritical_iff m n ρ W).mpr (of_decide_eq_true hd))
  have hmem := (exists_ghrStarArea hm hn_lo hn_hi hρ hK₀ hA₀₀ hsup_q hq_ne hq_zero).choose_spec.1
  rw [ghrStarArea_def,
    dite_eq_left_of_eq_true (eq_true ⟨hm, hn_lo, hn_hi, hρ, hK₀, hA₀₀, hsup_q, hq_ne, hq_zero⟩)]
  refine ⟨fun hsup ↦ ?_, fun hnsup ↦ ?_⟩
  · simpa [decide_eq_true ((isSupercritical_iff m n ρ W).mp hsup)] using hmem
  · simpa [decide_eq_false (fun h ↦ hnsup ((isSupercritical_iff m n ρ W).mpr h))] using hmem

/-- Strict positivity `0 < ghrStarArea m n ρ W σ₀` of the reconstructed GHR cross-sectional area. -/
theorem ghrStarArea_pos (m n ρ : ℝ) (W : Fin 5 → ℝ) (σ₀ : Fin 3 → ℝ) :
    0 < ghrStarArea m n ρ W σ₀ := by
  by_cases h : 0 < m ∧ -2 < n ∧ n ≤ 0 ∧ 0 < ρ ∧ 0 < σ₀ 0 ∧ 0 < σ₀ 1 ∧
      (decide (waveSpeed m n ρ W < |W 1 / W 0|) = true → W 1 ≠ 0) ∧
      (W 1 ≠ 0 → minIntrinsicEnergy m n ρ (W 1) (σ₀ 0) (σ₀ 1) + σ₀ 2 ≤ totalEnergy m n ρ W) ∧
      (W 1 = 0 → n = 0 → -σ₀ 0 + σ₀ 2 < totalEnergy m n ρ W)
  · obtain ⟨h1, h2⟩ := ghrStarArea_regime_mem h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1
      h.2.2.2.2.2.1 h.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2
    by_cases hsup : IsSupercritical m n ρ W
    · exact (h1 hsup).1
    · exact (h2 hsup).1
  · rw [ghrStarArea_def, dite_eq_right_of_eq_false (eq_false h)]
    exact zero_lt_one

/-- Exact Bernoulli energy conservation for `ghrStarArea` whenever `σ₀` satisfies the sharp
non-emptiness condition for the GHR algebraic equation. -/
theorem ghrStarArea_spec {m n ρ : ℝ} {W : Fin 5 → ℝ} {σ₀ : Fin 3 → ℝ}
    (hm : 0 < m) (hn_lo : -2 < n) (hn_hi : n ≤ 0) (hρ : 0 < ρ)
    (hK₀ : 0 < σ₀ 0) (hA₀₀ : 0 < σ₀ 1)
    (hq_ne : W 1 ≠ 0 →
      minIntrinsicEnergy m n ρ (W 1) (σ₀ 0) (σ₀ 1) + σ₀ 2 ≤ totalEnergy m n ρ W)
    (hq_zero : W 1 = 0 → n = 0 → -σ₀ 0 + σ₀ 2 < totalEnergy m n ρ W) :
    totalEnergy m n ρ (extendState ![ghrStarArea m n ρ W σ₀, W 1] σ₀) =
      totalEnergy m n ρ W := by
  have hsup_q : decide (waveSpeed m n ρ W < |W 1 / W 0|) = true → W 1 ≠ 0 :=
    fun hd ↦ q_ne_zero_of_isSupercritical ((isSupercritical_iff m n ρ W).mpr (of_decide_eq_true hd))
  rw [ghrStarArea_def,
    dite_eq_left_of_eq_true (eq_true ⟨hm, hn_lo, hn_hi, hρ, hK₀, hA₀₀, hsup_q, hq_ne, hq_zero⟩)]
  exact (exists_ghrStarArea hm hn_lo hn_hi hρ hK₀ hA₀₀ hsup_q hq_ne hq_zero).choose_spec.2

/-- Strict-barrier corollary of `ghrStarArea_spec`: whenever
`σ₀ 2 < totalEnergy m n ρ W - minIntrinsicEnergy m n ρ (W 1) (σ₀ 0) (σ₀ 1)`, `ghrStarArea` solves
the GHR Bernoulli equation. -/
theorem ghrStarArea_spec_of_lt {m n ρ : ℝ} {W : Fin 5 → ℝ} {σ₀ : Fin 3 → ℝ}
    (hm : 0 < m) (hn_lo : -2 < n) (hn_hi : n ≤ 0) (hρ : 0 < ρ)
    (hK₀ : 0 < σ₀ 0) (hA₀₀ : 0 < σ₀ 1)
    (hpₑ₀ : σ₀ 2 < totalEnergy m n ρ W - minIntrinsicEnergy m n ρ (W 1) (σ₀ 0) (σ₀ 1)) :
    totalEnergy m n ρ (extendState ![ghrStarArea m n ρ W σ₀, W 1] σ₀) = totalEnergy m n ρ W := by
  refine ghrStarArea_spec hm hn_lo hn_hi hρ hK₀ hA₀₀ (fun _ ↦ by linarith) (fun hq0 hn0 ↦ ?_)
  subst hn0; rw [hq0, minIntrinsicEnergy_zero_zero] at hpₑ₀; linarith

/-- Consistency of `ghrStarArea` at `σ₀ = stateSigma W`: for every physical state `W`,
`ghrStarArea m n ρ W (stateSigma W) = W 0`. -/
theorem ghrStarArea_self {m n ρ : ℝ} {W : Fin 5 → ℝ}
    (hm : 0 < m) (hn_lo : -2 < n) (hn_hi : n ≤ 0) (hρ : 0 < ρ) (hphys : IsPhysicalState W) :
    ghrStarArea m n ρ W (stateSigma W) = W 0 := by
  obtain ⟨hA, hK, hA₀⟩ := (isPhysicalState_iff W).mp hphys
  have hσ_eq : ![W 2, W 3, W 4] = stateSigma W := by ext i; fin_cases i <;> rfl
  have hq_ne : W 1 ≠ 0 →
      minIntrinsicEnergy m n ρ (W 1) (W 2) (W 3) + W 4 ≤ totalEnergy m n ρ W := by
    intro hq
    have hle := totalEnergy_sonicArea_le (pₑ := W 4) hm hn_lo hn_hi hρ hq hK hA₀ hA
    rw [totalEnergy_extendState_pair, extendState_five W] at hle
    rw [minIntrinsicEnergy_def, ite_eq_left_iff.mpr (fun hn ↦ absurd hq hn)]
    exact hle
  have hq_zero : W 1 = 0 → n = 0 → -W 2 + W 4 < totalEnergy m n ρ W := by
    intro hq0 hn0; subst hn0
    have hpos : 0 < W 2 * (W 0 / W 3) ^ m := mul_pos hK (Real.rpow_pos_of_pos (div_pos hA hA₀) m)
    rw [totalEnergy_def, hq0, zero_div, sq, mul_zero, mul_zero, zero_add, tubeLaw_def,
      Real.rpow_zero]
    linarith
  have hspec := ghrStarArea_spec (σ₀ := stateSigma W) hm hn_lo hn_hi hρ hK hA₀ hq_ne hq_zero
  have hspec' : totalEnergy m n ρ
      (extendState ![ghrStarArea m n ρ W (stateSigma W), W 1] ![W 2, W 3, W 4]) =
      totalEnergy m n ρ (extendState ![W 0, W 1] ![W 2, W 3, W 4]) := by
    rw [extendState_five W, ← hspec, hσ_eq]
  obtain ⟨hmem_sup, hmem_nsup⟩ :=
    ghrStarArea_regime_mem (σ₀ := stateSigma W) hm hn_lo hn_hi hρ hK hA₀ hq_ne hq_zero
  by_cases hsup : IsSupercritical m n ρ W
  · have hmem := hmem_sup hsup
    simp only [stateSigma_zero, stateSigma_one] at hmem
    have hW0_lt := (isSupercritical_iff_lt_sonicArea hm hn_lo hn_hi hρ hphys).mp hsup
    exact (strictAntiOn_totalEnergy_Ioc_sonicArea (q := W 1) (pₑ := W 4)
      hm hn_lo hn_hi hρ hK hA₀).injOn hmem ⟨hA, hW0_lt.le⟩ hspec'
  · have hmem := hmem_nsup hsup
    simp only [stateSigma_zero, stateSigma_one] at hmem
    by_cases hq : W 1 = 0
    · rw [hq] at hspec'
      exact (strictMonoOn_totalEnergy_Ioi_zero (ρ := ρ) (pₑ := W 4) hm hn_hi hK hA₀).injOn
        hmem.1 hA hspec'
    · have hW0_ge : sonicArea m n ρ (W 1) (W 2) (W 3) ≤ W 0 := by
        rcases flowRegime_trichotomy m n ρ W with hsub | hsup' | hcrit
        · exact ((isSubcritical_iff_sonicArea_lt hm hn_lo hn_hi hρ hphys).mp hsub).le
        · exact absurd hsup' hsup
        · exact ((isCritical_iff_eq_sonicArea hm hn_lo hn_hi hρ hphys).mp hcrit).symm.le
      exact (strictMonoOn_totalEnergy_Ici_sonicArea (pₑ := W 4) hm hn_lo hn_hi hρ hq hK hA₀).injOn
        hmem.2 hW0_ge hspec'

/-- Across any admissible contact discontinuity `(Wl, Wr)`, `ghrStarArea` produces the exact same
reconstructed cross-sectional area for any intermediate parameter vector `σ₀`. -/
theorem ghrStarArea_eq_of_admissibleContactJump {m n ρ : ℝ} {Wl Wr : Fin 5 → ℝ}
    (hadm : IsAdmissibleContactJump m n ρ Wl Wr) (σ₀ : Fin 3 → ℝ) :
    ghrStarArea m n ρ Wl σ₀ = ghrStarArea m n ρ Wr σ₀ := by
  obtain ⟨hq, hE, hsame⟩ := (isAdmissibleContactJump_iff m n ρ Wl Wr).mp hadm
  have hsup_iff : IsSupercritical m n ρ Wl ↔ IsSupercritical m n ρ Wr := by
    rw [isSameRegime_iff] at hsame
    rcases hsame with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨fun h ↦ absurd h h1.not_isSupercritical, fun h ↦ absurd h h2.not_isSupercritical⟩
    · exact ⟨fun _ ↦ h2, fun _ ↦ h1⟩
    · exact ⟨fun h ↦ absurd h1 h.not_isCritical, fun h ↦ absurd h2 h.not_isCritical⟩
  have hdec : decide (waveSpeed m n ρ Wl < |Wl 1 / Wl 0|) =
      decide (waveSpeed m n ρ Wr < |Wr 1 / Wr 0|) := by
    rw [decide_eq_decide, ← isSupercritical_iff, ← isSupercritical_iff]; exact hsup_iff
  let aux : ℝ → ℝ → Bool → ℝ := fun q Γ sup ↦
    if h : 0 < m ∧ -2 < n ∧ n ≤ 0 ∧ 0 < ρ ∧ 0 < σ₀ 0 ∧ 0 < σ₀ 1 ∧
        (sup = true → q ≠ 0) ∧
        (q ≠ 0 → minIntrinsicEnergy m n ρ q (σ₀ 0) (σ₀ 1) + σ₀ 2 ≤ Γ) ∧
        (q = 0 → n = 0 → -σ₀ 0 + σ₀ 2 < Γ) then
      (exists_ghrStarArea h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2.1
        h.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2).choose
    else 1
  change aux (Wl 1) (totalEnergy m n ρ Wl) (decide (waveSpeed m n ρ Wl < |Wl 1 / Wl 0|)) =
    aux (Wr 1) (totalEnergy m n ρ Wr) (decide (waveSpeed m n ρ Wr < |Wr 1 / Wr 0|))
  rw [hdec, hq, hE]

/-- Left GHR interface state `W₀⁻ = ![A⁻, q_l, K₀, A₀,₀, pₑ,₀]`. -/
noncomputable def ghrStateMinus (m n ρ : ℝ) (Wl Wr : Fin 5 → ℝ) : Fin 5 → ℝ :=
  let σ₀ := ghrIntermSigma m n ρ Wl Wr
  extendState ![ghrStarArea m n ρ Wl σ₀, Wl 1] σ₀
theorem ghrStateMinus_def (m n ρ : ℝ) (Wl Wr : Fin 5 → ℝ) :
    ghrStateMinus m n ρ Wl Wr =
      extendState ![ghrStarArea m n ρ Wl (ghrIntermSigma m n ρ Wl Wr), Wl 1]
        (ghrIntermSigma m n ρ Wl Wr) := rfl

/-- Right GHR interface state `W₀⁺ = ![A⁺, q_r, K₀, A₀,₀, pₑ,₀]`. -/
noncomputable def ghrStatePlus (m n ρ : ℝ) (Wl Wr : Fin 5 → ℝ) : Fin 5 → ℝ :=
  let σ₀ := ghrIntermSigma m n ρ Wl Wr
  extendState ![ghrStarArea m n ρ Wr σ₀, Wr 1] σ₀
theorem ghrStatePlus_def (m n ρ : ℝ) (Wl Wr : Fin 5 → ℝ) :
    ghrStatePlus m n ρ Wl Wr =
      extendState ![ghrStarArea m n ρ Wr (ghrIntermSigma m n ρ Wl Wr), Wr 1]
        (ghrIntermSigma m n ρ Wl Wr) := rfl

@[simp, grind =] theorem ghrStateMinus_one (m n ρ : ℝ) (Wl Wr : Fin 5 → ℝ) :
    ghrStateMinus m n ρ Wl Wr 1 = Wl 1 := by simp [ghrStateMinus_def]
@[simp, grind =] theorem ghrStatePlus_one (m n ρ : ℝ) (Wl Wr : Fin 5 → ℝ) :
    ghrStatePlus m n ρ Wl Wr 1 = Wr 1 := by simp [ghrStatePlus_def]
@[simp, grind =] theorem stateSigma_ghrStateMinus (m n ρ : ℝ) (Wl Wr : Fin 5 → ℝ) :
    stateSigma (ghrStateMinus m n ρ Wl Wr) = ghrIntermSigma m n ρ Wl Wr := by
  simp [ghrStateMinus_def]
@[simp, grind =] theorem stateSigma_ghrStatePlus (m n ρ : ℝ) (Wl Wr : Fin 5 → ℝ) :
    stateSigma (ghrStatePlus m n ρ Wl Wr) = ghrIntermSigma m n ρ Wl Wr := by
  simp [ghrStatePlus_def]

/-- Physical admissibility of `ghrStateMinus` for physical interface states `(Wl, Wr)`. -/
theorem isPhysicalState_ghrStateMinus (m n ρ : ℝ) {Wl Wr : Fin 5 → ℝ}
    (hpl : IsPhysicalState Wl) (hpr : IsPhysicalState Wr) :
    IsPhysicalState (ghrStateMinus m n ρ Wl Wr) := by
  obtain ⟨hK₀, hA₀₀⟩ := ghrIntermSigma_pos m n ρ hpl hpr
  rw [ghrStateMinus_def, isPhysicalState_extendState]
  exact ⟨ghrStarArea_pos m n ρ Wl (ghrIntermSigma m n ρ Wl Wr), hK₀, hA₀₀⟩

/-- Physical admissibility of `ghrStatePlus` for physical interface states `(Wl, Wr)`. -/
theorem isPhysicalState_ghrStatePlus (m n ρ : ℝ) {Wl Wr : Fin 5 → ℝ}
    (hpl : IsPhysicalState Wl) (hpr : IsPhysicalState Wr) :
    IsPhysicalState (ghrStatePlus m n ρ Wl Wr) := by
  obtain ⟨hK₀, hA₀₀⟩ := ghrIntermSigma_pos m n ρ hpl hpr
  rw [ghrStatePlus_def, isPhysicalState_extendState]
  exact ⟨ghrStarArea_pos m n ρ Wr (ghrIntermSigma m n ρ Wl Wr), hK₀, hA₀₀⟩

/-- Reduction of `ghrStateMinus` to `Wl` when `stateSigma Wl = stateSigma Wr`. -/
theorem ghrStateMinus_of_stateSigma_eq {m n ρ : ℝ} {Wl Wr : Fin 5 → ℝ}
    (hm : 0 < m) (hn_lo : -2 < n) (hn_hi : n ≤ 0) (hρ : 0 < ρ)
    (hpl : IsPhysicalState Wl) (hσ : stateSigma Wl = stateSigma Wr) :
    ghrStateMinus m n ρ Wl Wr = Wl := by
  rw [ghrStateMinus_def, ghrIntermSigma_of_eq m n ρ hσ, ghrStarArea_self hm hn_lo hn_hi hρ hpl,
    show (![Wl 0, Wl 1] : Fin 2 → ℝ) = stateU Wl from by ext i; fin_cases i <;> rfl,
    extendState_stateU_stateSigma]

/-- Reduction of `ghrStatePlus` to `Wr` when `stateSigma Wl = stateSigma Wr`. -/
theorem ghrStatePlus_of_stateSigma_eq {m n ρ : ℝ} {Wl Wr : Fin 5 → ℝ}
    (hm : 0 < m) (hn_lo : -2 < n) (hn_hi : n ≤ 0) (hρ : 0 < ρ)
    (hpr : IsPhysicalState Wr) (hσ : stateSigma Wl = stateSigma Wr) :
    ghrStatePlus m n ρ Wl Wr = Wr := by
  rw [ghrStatePlus_def, ghrIntermSigma_of_eq m n ρ hσ, hσ, ghrStarArea_self hm hn_lo hn_hi hρ hpr,
    show (![Wr 0, Wr 1] : Fin 2 → ℝ) = stateU Wr from by ext i; fin_cases i <;> rfl,
    extendState_stateU_stateSigma]

private lemma ghrIntermSigma_two_lt {m n ρ : ℝ} {Wl Wr : Fin 5 → ℝ}
    (hσ : stateSigma Wl ≠ stateSigma Wr) :
    ghrIntermSigma m n ρ Wl Wr 2 <
      totalEnergy m n ρ Wl -
        minIntrinsicEnergy m n ρ (Wl 1)
          (ghrIntermSigma m n ρ Wl Wr 0) (ghrIntermSigma m n ρ Wl Wr 1) ∧
    ghrIntermSigma m n ρ Wl Wr 2 <
      totalEnergy m n ρ Wr -
        minIntrinsicEnergy m n ρ (Wr 1)
          (ghrIntermSigma m n ρ Wl Wr 0) (ghrIntermSigma m n ρ Wl Wr 1) := by
  simp only [ghrIntermSigma_def, hσ, ↓reduceIte, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  set bL := totalEnergy m n ρ Wl -
    minIntrinsicEnergy m n ρ (Wl 1) ((Wl 2 + Wr 2) / 2) ((Wl 3 + Wr 3) / 2)
  set bR := totalEnergy m n ρ Wr -
    minIntrinsicEnergy m n ρ (Wr 1) ((Wl 2 + Wr 2) / 2) ((Wl 3 + Wr 3) / 2)
  exact ⟨lt_of_le_of_lt (min_le_right _ _) (by linarith [min_le_left bL bR]),
    lt_of_le_of_lt (min_le_right _ _) (by linarith [min_le_right bL bR])⟩

/-- Bernoulli-energy identity `Γ(W₀⁻) = Γ(W_l)` for the left GHR state. -/
theorem totalEnergy_ghrStateMinus {m n ρ : ℝ} {Wl Wr : Fin 5 → ℝ}
    (hm : 0 < m) (hn_lo : -2 < n) (hn_hi : n ≤ 0) (hρ : 0 < ρ)
    (hpl : IsPhysicalState Wl) (hpr : IsPhysicalState Wr) :
    totalEnergy m n ρ (ghrStateMinus m n ρ Wl Wr) = totalEnergy m n ρ Wl := by
  by_cases hσ : stateSigma Wl = stateSigma Wr
  · rw [ghrStateMinus_of_stateSigma_eq hm hn_lo hn_hi hρ hpl hσ]
  · obtain ⟨hK₀, hA₀₀⟩ := ghrIntermSigma_pos m n ρ hpl hpr
    rw [ghrStateMinus_def]
    exact ghrStarArea_spec_of_lt hm hn_lo hn_hi hρ hK₀ hA₀₀ (ghrIntermSigma_two_lt hσ).1

/-- Bernoulli-energy identity `Γ(W₀⁺) = Γ(W_r)` for the right GHR state. -/
theorem totalEnergy_ghrStatePlus {m n ρ : ℝ} {Wl Wr : Fin 5 → ℝ}
    (hm : 0 < m) (hn_lo : -2 < n) (hn_hi : n ≤ 0) (hρ : 0 < ρ)
    (hpl : IsPhysicalState Wl) (hpr : IsPhysicalState Wr) :
    totalEnergy m n ρ (ghrStatePlus m n ρ Wl Wr) = totalEnergy m n ρ Wr := by
  by_cases hσ : stateSigma Wl = stateSigma Wr
  · rw [ghrStatePlus_of_stateSigma_eq hm hn_lo hn_hi hρ hpr hσ]
  · obtain ⟨hK₀, hA₀₀⟩ := ghrIntermSigma_pos m n ρ hpl hpr
    rw [ghrStatePlus_def]
    exact ghrStarArea_spec_of_lt hm hn_lo hn_hi hρ hK₀ hA₀₀ (ghrIntermSigma_two_lt hσ).2

/-- Equality `W₀⁻ = W₀⁺` of the reconstructed GHR states across any admissible contact jump. -/
theorem ghrStateMinus_eq_ghrStatePlus_of_admissibleContactJump {m n ρ : ℝ} {Wl Wr : Fin 5 → ℝ}
    (hadm : IsAdmissibleContactJump m n ρ Wl Wr) :
    ghrStateMinus m n ρ Wl Wr = ghrStatePlus m n ρ Wl Wr := by
  rw [ghrStateMinus_def, ghrStatePlus_def, ghrStarArea_eq_of_admissibleContactJump hadm,
    ((isAdmissibleContactJump_iff m n ρ Wl Wr).mp hadm).1]

/-- Left HLL wave-speed estimate `S_l = min(λ₁(W_l), λ₅(W_r))` for the 1D blood flow system. -/
noncomputable def bloodFlowHLLSpeedLeft (m n ρ : ℝ) (Wl Wr : Fin 5 → ℝ) : ℝ :=
  min (eigLambda1 m n ρ Wl) (eigLambda5 m n ρ Wr)
theorem bloodFlowHLLSpeedLeft_def (m n ρ : ℝ) (Wl Wr : Fin 5 → ℝ) :
    bloodFlowHLLSpeedLeft m n ρ Wl Wr = min (eigLambda1 m n ρ Wl) (eigLambda5 m n ρ Wr) := rfl

/-- Right HLL wave-speed estimate `S_r = max(λ₁(W_l), λ₅(W_r))` for the 1D blood flow system. -/
noncomputable def bloodFlowHLLSpeedRight (m n ρ : ℝ) (Wl Wr : Fin 5 → ℝ) : ℝ :=
  max (eigLambda1 m n ρ Wl) (eigLambda5 m n ρ Wr)
theorem bloodFlowHLLSpeedRight_def (m n ρ : ℝ) (Wl Wr : Fin 5 → ℝ) :
    bloodFlowHLLSpeedRight m n ρ Wl Wr = max (eigLambda1 m n ρ Wl) (eigLambda5 m n ρ Wr) := rfl

/-- Ordering `S_l ≤ S_r` of the blood-flow HLL bounding speeds. -/
theorem bloodFlowHLLSpeedLeft_le_right (m n ρ : ℝ) (Wl Wr : Fin 5 → ℝ) :
    bloodFlowHLLSpeedLeft m n ρ Wl Wr ≤ bloodFlowHLLSpeedRight m n ρ Wl Wr := min_le_max

/-- Two-wave HLL numerical flux `𝔽(W_l, W_r)` for the 1D blood flow system, delegating to
`NumericalAnalysis.FiniteVolume.hllFlux`. -/
noncomputable def bloodFlowHLLFlux (m n ρ : ℝ) (Wl Wr : Fin 5 → ℝ) : Fin 2 → ℝ :=
  NumericalAnalysis.FiniteVolume.hllFlux
    (bloodFlowHLLSpeedLeft m n ρ Wl Wr) (bloodFlowHLLSpeedRight m n ρ Wl Wr)
    (stateU Wl) (stateU Wr) (bloodFlowFlux m n ρ Wl) (bloodFlowFlux m n ρ Wr)
theorem bloodFlowHLLFlux_def (m n ρ : ℝ) (Wl Wr : Fin 5 → ℝ) :
    bloodFlowHLLFlux m n ρ Wl Wr =
      NumericalAnalysis.FiniteVolume.hllFlux
        (bloodFlowHLLSpeedLeft m n ρ Wl Wr) (bloodFlowHLLSpeedRight m n ρ Wl Wr)
        (stateU Wl) (stateU Wr) (bloodFlowFlux m n ρ Wl) (bloodFlowFlux m n ρ Wr) := rfl

/-- Diagonal consistency `𝔽(W, W) = F(W)` of the blood-flow HLL flux on physical states. -/
theorem bloodFlowHLLFlux_self {m n ρ : ℝ} {W : Fin 5 → ℝ}
    (hm : 0 < m) (hn : n ≤ 0) (hρ : 0 < ρ) (hphys : IsPhysicalState W) :
    bloodFlowHLLFlux m n ρ W W = bloodFlowFlux m n ρ W := by
  have hc : 0 < waveSpeed m n ρ W := waveSpeed_pos hm hn hρ hphys
  have hlt : eigLambda1 m n ρ W < eigLambda5 m n ρ W := by
    rw [eigLambda1_def, eigLambda5_def]; linarith
  have hs : bloodFlowHLLSpeedLeft m n ρ W W < bloodFlowHLLSpeedRight m n ρ W W := by
    rw [bloodFlowHLLSpeedLeft_def, bloodFlowHLLSpeedRight_def,
      min_eq_left hlt.le, max_eq_right hlt.le]; exact hlt
  rw [bloodFlowHLLFlux_def]
  exact NumericalAnalysis.FiniteVolume.hllFlux_self hs (stateU W) (bloodFlowFlux m n ρ W)

/-- Right-going GHR path-conservative fluctuation `D⁺(W_l, W_r) = F(W₀⁺) - 𝔽(W₀⁻, W₀⁺)`. -/
noncomputable def ghrFluctPlus (m n ρ : ℝ) (Wl Wr : Fin 5 → ℝ) : Fin 2 → ℝ :=
  let WMinus := ghrStateMinus m n ρ Wl Wr
  let WPlus := ghrStatePlus m n ρ Wl Wr
  bloodFlowFlux m n ρ WPlus - bloodFlowHLLFlux m n ρ WMinus WPlus
theorem ghrFluctPlus_def (m n ρ : ℝ) (Wl Wr : Fin 5 → ℝ) :
    ghrFluctPlus m n ρ Wl Wr =
      bloodFlowFlux m n ρ (ghrStatePlus m n ρ Wl Wr) -
        bloodFlowHLLFlux m n ρ (ghrStateMinus m n ρ Wl Wr) (ghrStatePlus m n ρ Wl Wr) := rfl

/-- Left-going GHR path-conservative fluctuation `D⁻(W_l, W_r) = 𝔽(W₀⁻, W₀⁺) - F(W₀⁻)`. -/
noncomputable def ghrFluctMinus (m n ρ : ℝ) (Wl Wr : Fin 5 → ℝ) : Fin 2 → ℝ :=
  let WMinus := ghrStateMinus m n ρ Wl Wr
  let WPlus := ghrStatePlus m n ρ Wl Wr
  bloodFlowHLLFlux m n ρ WMinus WPlus - bloodFlowFlux m n ρ WMinus
theorem ghrFluctMinus_def (m n ρ : ℝ) (Wl Wr : Fin 5 → ℝ) :
    ghrFluctMinus m n ρ Wl Wr =
      bloodFlowHLLFlux m n ρ (ghrStateMinus m n ρ Wl Wr) (ghrStatePlus m n ρ Wl Wr) -
        bloodFlowFlux m n ρ (ghrStateMinus m n ρ Wl Wr) := rfl

/-- Telescoping sum `D⁻(W_l, W_r) + D⁺(W_l, W_r) = F(W₀⁺) - F(W₀⁻)` of the GHR fluctuations. -/
theorem ghrFluctMinus_add_ghrFluctPlus (m n ρ : ℝ) (Wl Wr : Fin 5 → ℝ) :
    ghrFluctMinus m n ρ Wl Wr + ghrFluctPlus m n ρ Wl Wr =
      bloodFlowFlux m n ρ (ghrStatePlus m n ρ Wl Wr) -
        bloodFlowFlux m n ρ (ghrStateMinus m n ρ Wl Wr) := by
  rw [ghrFluctMinus_def, ghrFluctPlus_def]; abel

/-- Diagonal consistency of the GHR-HLL path-conservative fluctuations on physical states. -/
theorem ghrFluct_isConsistent {m n ρ : ℝ}
    (hm : 0 < m) (hn_lo : -2 < n) (hn_hi : n ≤ 0) (hρ : 0 < ρ) :
    IsConsistentFluctuation (ghrFluctMinus m n ρ) (ghrFluctPlus m n ρ) := by
  intro W hphys
  rw [ghrFluctMinus_def, ghrFluctPlus_def,
    ghrStateMinus_of_stateSigma_eq hm hn_lo hn_hi hρ hphys rfl,
    ghrStatePlus_of_stateSigma_eq hm hn_lo hn_hi hρ hphys rfl,
    bloodFlowHLLFlux_self hm hn_hi hρ hphys, sub_self]
  exact ⟨rfl, rfl⟩

/-- `σ`-conservation `D⁻(W_l, W_r) + D⁺(W_l, W_r) = F(W_r) - F(W_l)` of the GHR-HLL fluctuations
whenever `stateSigma Wl = stateSigma Wr`. -/
theorem ghrFluct_isSigmaConservative {m n ρ : ℝ}
    (hm : 0 < m) (hn_lo : -2 < n) (hn_hi : n ≤ 0) (hρ : 0 < ρ) :
    IsSigmaConservativeFluctuation m n ρ (ghrFluctMinus m n ρ) (ghrFluctPlus m n ρ) := by
  intro Wl Wr hpl hpr hσ
  rw [ghrFluctMinus_add_ghrFluctPlus,
    ghrStateMinus_of_stateSigma_eq hm hn_lo hn_hi hρ hpl hσ,
    ghrStatePlus_of_stateSigma_eq hm hn_lo hn_hi hρ hpr hσ]

/-- Well-balancedness `D⁻(W_l, W_r) = 0 ∧ D⁺(W_l, W_r) = 0` of the GHR-HLL path-conservative
fluctuations across all admissible contact discontinuities. -/
theorem ghrFluct_isWellBalanced {m n ρ : ℝ} (hm : 0 < m) (hn : n ≤ 0) (hρ : 0 < ρ) :
    IsWellBalancedFluctuation m n ρ (ghrFluctMinus m n ρ) (ghrFluctPlus m n ρ) := by
  intro Wl Wr hpl hpr hadm
  have heq := ghrStateMinus_eq_ghrStatePlus_of_admissibleContactJump hadm
  rw [ghrFluctMinus_def, ghrFluctPlus_def, ← heq,
    bloodFlowHLLFlux_self hm hn hρ (isPhysicalState_ghrStateMinus m n ρ hpl hpr), sub_self]
  exact ⟨rfl, rfl⟩

private lemma strictMonoOn_tubePotentialTildePhi {m n : ℝ} (hm : 0 < m) (hn : n ≤ 0) :
    StrictMonoOn (tubePotentialTildePhi m n) (Set.Ioi 0) := by
  have hm1 : m ≠ -1 := by linarith
  refine strictMonoOn_of_deriv_pos (convex_Ioi 0)
    (fun a ha ↦ (hasDerivAt_tubePotentialTildePhi hm1 ha).continuousAt.continuousWithinAt)
    fun a ha ↦ ?_
  rw [interior_Ioi] at ha; rw [(hasDerivAt_tubePotentialTildePhi hm1 ha).deriv]
  exact mul_pos ha (tubeLawDeriv_pos hm hn ha)

/-- Vein stiffness-jump counterexample (`m = 10`, `n = -3 / 2`, `ρ = 1050`, `K_l = 100`,
`K_r = 98`, `q = 0`): `IsLiteralDcadmJump` holds on physical subcritical states `(Wl, Wr)`, yet the
GHR-HLL fluctuations do not both vanish. -/
theorem ghrFluct_ne_zero_of_literalDcadmJump_vein :
    let Wl : Fin 5 → ℝ := ![2, 0, 100, 1, 0]
    let Wr : Fin 5 → ℝ := ![2, 0, 98, 1, 0]
    IsPhysicalState Wl ∧ IsPhysicalState Wr ∧ IsSameRegime 10 (-3 / 2) 1050 Wl Wr ∧
      IsLiteralDcadmJump 10 (-3 / 2) 1050 Wl Wr ∧
      (ghrFluctMinus 10 (-3 / 2) 1050 Wl Wr ≠ 0 ∨
        ghrFluctPlus 10 (-3 / 2) 1050 Wl Wr ≠ 0) := by
  intro Wl Wr
  obtain ⟨hpl, hpr, hsame, hlit, hE_ne⟩ := literalDcadmJump_vein_counterexample
  refine ⟨hpl, hpr, hsame, hlit, ?_⟩
  by_contra hboth; push Not at hboth; obtain ⟨hM0, hP0⟩ := hboth
  have hsum := ghrFluctMinus_add_ghrFluctPlus 10 (-3 / 2) 1050 Wl Wr
  rw [hM0, hP0, add_zero] at hsum
  have hF1 := congrFun (sub_eq_zero.mp hsum.symm) 1
  set σ₀ := ghrIntermSigma 10 (-3 / 2) 1050 Wl Wr
  set AMinus := ghrStarArea 10 (-3 / 2) 1050 Wl σ₀
  set APlus := ghrStarArea 10 (-3 / 2) 1050 Wr σ₀
  obtain ⟨hK₀, hA₀₀⟩ := ghrIntermSigma_pos 10 (-3 / 2) 1050 hpl hpr
  have hWl1 : Wl 1 = 0 := rfl
  have hWr1 : Wr 1 = 0 := rfl
  rw [ghrStatePlus_def, ghrStateMinus_def, hWl1, hWr1, bloodFlowFlux_one, bloodFlowFlux_one] at hF1
  simp only [extendState_zero, extendState_one, extendState_two, extendState_three,
    Matrix.cons_val_zero, Matrix.cons_val_one, sq, zero_mul, zero_div, zero_add] at hF1
  have hc_ne : σ₀ 0 * σ₀ 1 / 1050 ≠ 0 := (div_pos (mul_pos hK₀ hA₀₀) (by norm_num)).ne'
  have hA_eq : APlus / σ₀ 1 = AMinus / σ₀ 1 :=
    (strictMonoOn_tubePotentialTildePhi (by norm_num) (by norm_num)).injOn
      (div_pos (ghrStarArea_pos 10 (-3 / 2) 1050 Wr σ₀) hA₀₀)
      (div_pos (ghrStarArea_pos 10 (-3 / 2) 1050 Wl σ₀) hA₀₀) (mul_left_cancel₀ hc_ne hF1)
  have hW_eq : ghrStatePlus 10 (-3 / 2) 1050 Wl Wr = ghrStateMinus 10 (-3 / 2) 1050 Wl Wr := by
    rw [ghrStatePlus_def, ghrStateMinus_def, hWl1, hWr1]
    change extendState ![APlus, 0] σ₀ = extendState ![AMinus, 0] σ₀
    rw [(div_left_inj₀ hA₀₀.ne').mp hA_eq]
  have hEM := totalEnergy_ghrStateMinus (m := 10) (n := -3 / 2) (ρ := 1050)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hpl hpr
  have hEP := totalEnergy_ghrStatePlus (m := 10) (n := -3 / 2) (ρ := 1050)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hpl hpr
  rw [hW_eq, hEM] at hEP; exact hE_ne hEP

end Papers.arxiv_2508_20638
