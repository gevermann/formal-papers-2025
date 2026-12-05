module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aron Karakai, Jaap Eising, Andrea
   Martinelli, Florian Dörfler, "Convergence Analysis of Distributed Optimization: A
   Dissipativity Framework", arXiv:2510.27645, https://arxiv.org/abs/2510.27645. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Control.DiscreteLyapunov.Basic
public import Papers.arxiv_2510_27645.Dissipativity
public import Papers.arxiv_2510_27645.LureSystem

import PaperLib.Optimization.FirstOrder.StrongSmooth
import PaperLib.Dynamics.DiscreteStability.LaSalle
import PaperLib.LinearAlgebra.QuadraticForm.CompactComparison
import Mathlib.Algebra.Order.Star.Real
import TauCeti.LinearAlgebra.Matrix.ToQuadraticForm

/-!
# Network Interconnection Theorems and LaSalle Convergence

Formalization of Section III.B of
`main.tex` (`arXiv:2510.27645v2`):
- **Local LTI & Lur'e bridge**: `LtiPlant.localLMI`,
  `LtiPlant.IsQuadIncDissipativeLocal`, `LureAgent.quadForm_step_sub_le_sectorSupply_add_qsr`,
  `LureAgent.quadForm_step_sub_le_qsr`.
- **Encoded state & global LMI (`eq:general-interconnection-lmi`)**:
  `CoupledNetwork.stateDim`, `CoupledNetwork.encodeState`, `CoupledNetwork.encodedStepMap`,
  `CoupledNetwork.globalMetricMatrix`, `globalInterconnectionLMI`,
  `CoupledNetwork.sum_quadForm_stepMap_sub_le`.
- **Static contraction (`thm:general-static-interconnection`)**:
  `general_static_interconnection_expContractiveWith`, `general_static_interconnection`,
  `general_static_interconnection_of_lmi`.
- **Weak interconnection (`prop:general-interconnection-weak`)**:
  `tendsto_zero_of_isDetectable_of_mul_pow_mulVec_eq_zero`,
  `general_interconnection_weak_isNonexpansive`, `general_interconnection_weak`,
  `general_interconnection_weak_of_lmi`, and `N = 2` benchmark `twoAgentInterconnBenchNet`.

Formalization notes: (1) `thm:general-static-interconnection` requires
quadratic storage `IsQuadIncDissipativeLocal` explicitly; (2)
`prop:general-interconnection-weak` proves nonexpansiveness
unconditionally and LaSalle convergence under `∃ xStar, net.IsFixedPoint xStar`.
-/

public section
noncomputable section

namespace Papers.arxiv_2510_27645

open Filter Matrix Set Topology
open scoped Matrix RealInnerProductSpace

/-! ### Section 1: Local LTI Plant Bridge and Closed-Loop Lur'e Supply Reduction -/

namespace LtiPlant
variable {n m p q r : ℕ} (plant : LtiPlant n m p q r)

/-- Identification of `ltiStep` with `LtiPlant.step`. -/
@[simp, grind =] theorem toLtiStep_eq (x : Fin n → ℝ) (u : Fin m → ℝ) (w : Fin r → ℝ) :
    ltiStep plant.A plant.B plant.G x (u, w) = plant.step x u w := by
  rw [ltiStep_apply, plant.step_apply]
/-- Identification of `ltiOut` with `(LtiPlant.outCon, LtiPlant.outOpt)`. -/
@[simp, grind =] theorem toLtiOut_eq (x : Fin n → ℝ) (u : Fin m → ℝ) (w : Fin r → ℝ) :
    ltiOut plant.Ccon plant.Dcon plant.Hcon plant.Copt plant.Dopt plant.Hopt x (u, w) =
      (plant.outCon x u w, plant.outOpt x u w) := by
  rw [ltiOut_apply, plant.outCon_apply, plant.outOpt_apply]

section LocalLMIDef
variable (P : Matrix (Fin n) (Fin n) ℝ) (γ α : ℝ)
  (Sφ : Matrix (Fin q ⊕ Fin r) (Fin q ⊕ Fin r) ℝ) (Q : Matrix (Fin p) (Fin p) ℝ)
  (S : Matrix (Fin p) (Fin m) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
/-- Local dissipation LMI matrix associated to `plant : LtiPlant n m p q r`. -/
def localLMI : Matrix (Fin n ⊕ Fin m ⊕ Fin r) (Fin n ⊕ Fin m ⊕ Fin r) ℝ :=
  localDissipationLMI plant.A plant.B plant.G plant.Ccon plant.Dcon plant.Hcon
    plant.Copt plant.Dopt plant.Hopt P γ α Sφ Q S R
theorem localLMI_def : plant.localLMI P γ α Sφ Q S R = localDissipationLMI plant.A plant.B
    plant.G plant.Ccon plant.Dcon plant.Hcon plant.Copt plant.Dopt plant.Hopt P γ α Sφ Q S R := by
  rfl
@[simp, grind =] theorem localLMI_apply (i j : Fin n ⊕ Fin m ⊕ Fin r) :
    plant.localLMI P γ α Sφ Q S R i j = localDissipationLMI plant.A plant.B plant.G plant.Ccon
      plant.Dcon plant.Hcon plant.Copt plant.Dopt plant.Hopt P γ α Sφ Q S R i j := by rfl
end LocalLMIDef

section DissDef
variable (γ : ℝ) (P : Matrix (Fin n) (Fin n) ℝ) (α : ℝ)
  (Sφ : Matrix (Fin q ⊕ Fin r) (Fin q ⊕ Fin r) ℝ) (Q : Matrix (Fin p) (Fin p) ℝ)
  (S : Matrix (Fin p) (Fin m) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
/-- Quadratic incremental dissipativity of `plant` with `localSupplyRate α Sφ Q S R`. -/
def IsQuadIncDissipativeLocal : Prop :=
  IsQuadIncDissipative (ltiStep plant.A plant.B plant.G)
    (ltiOut plant.Ccon plant.Dcon plant.Hcon plant.Copt plant.Dopt plant.Hopt)
    (fun (y, z) (u, w) ↦ localSupplyRate α Sφ Q S R z w y u) γ P
theorem isQuadIncDissipativeLocal_def : plant.IsQuadIncDissipativeLocal γ P α Sφ Q S R =
    IsQuadIncDissipative (ltiStep plant.A plant.B plant.G)
      (ltiOut plant.Ccon plant.Dcon plant.Hcon plant.Copt plant.Dopt plant.Hopt)
      (fun (y, z) (u, w) ↦ localSupplyRate α Sφ Q S R z w y u) γ P := by rfl
end DissDef

section LocalEquiv
variable {γ α : ℝ} {P : Matrix (Fin n) (Fin n) ℝ}
  {Sφ : Matrix (Fin q ⊕ Fin r) (Fin q ⊕ Fin r) ℝ} {Q : Matrix (Fin p) (Fin p) ℝ}
  {S : Matrix (Fin p) (Fin m) ℝ} {R : Matrix (Fin m) (Fin m) ℝ}

@[simp, grind =] theorem isQuadIncDissipativeLocal_iff :
    plant.IsQuadIncDissipativeLocal γ P α Sφ Q S R ↔
      IsQuadIncDissipative (ltiStep plant.A plant.B plant.G)
        (ltiOut plant.Ccon plant.Dcon plant.Hcon plant.Copt plant.Dopt plant.Hopt)
        (fun (y, z) (u, w) ↦ localSupplyRate α Sφ Q S R z w y u) γ P := by rfl
/-- Unpacked trajectory inequality characterization of `LtiPlant.IsQuadIncDissipativeLocal`. -/
theorem isQuadIncDissipativeLocal_iff_step :
    plant.IsQuadIncDissipativeLocal γ P α Sφ Q S R ↔ P.PosDef ∧ γ ∈ Set.Ioc (0 : ℝ) 1 ∧
      ∀ (x₁ x₂ : Fin n → ℝ) (u₁ u₂ : Fin m → ℝ) (w₁ w₂ : Fin r → ℝ),
        P.toQuadraticForm' (plant.step x₁ u₁ w₁ - plant.step x₂ u₂ w₂) -
            γ * P.toQuadraticForm' (x₁ - x₂) ≤
          localSupplyRate α Sφ Q S R (plant.outOpt x₁ u₁ w₁ - plant.outOpt x₂ u₂ w₂) (w₁ - w₂)
            (plant.outCon x₁ u₁ w₁ - plant.outCon x₂ u₂ w₂) (u₁ - u₂) := by
  rw [isQuadIncDissipativeLocal_iff, isQuadIncDissipative_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦
    ⟨fun h x₁ x₂ u₁ u₂ w₁ w₂ ↦ by
      simpa only [toLtiStep_eq, toLtiOut_eq, Prod.mk_sub_mk] using h x₁ x₂ (u₁, w₁) (u₂, w₂),
     fun h x₁ x₂ ⟨u₁, w₁⟩ ⟨u₂, w₂⟩ ↦ by
      simpa only [toLtiStep_eq, toLtiOut_eq, Prod.mk_sub_mk] using h x₁ x₂ u₁ u₂ w₁ w₂⟩
/-- Sufficiency of `(plant.localLMI ...).PosSemidef` for `IsQuadIncDissipativeLocal`. -/
theorem isQuadIncDissipativeLocal_of_posSemidef_localLMI (hP : P.PosDef)
    (hγ : γ ∈ Set.Ioc (0 : ℝ) 1) (hpsd : (plant.localLMI P γ α Sφ Q S R).PosSemidef) :
    plant.IsQuadIncDissipativeLocal γ P α Sφ Q S R := by
  rw [isQuadIncDissipativeLocal_iff]; rw [localLMI_def] at hpsd
  exact isQuadIncDissipative_of_posSemidef_localDissipationLMI plant.A plant.B plant.G
    plant.Ccon plant.Dcon plant.Hcon plant.Copt plant.Dopt plant.Hopt hP hγ hpsd
/-- Equivalence between `IsQuadIncDissipativeLocal` and `(plant.localLMI ...).PosSemidef`. -/
theorem isQuadIncDissipativeLocal_iff_posSemidef_localLMI (hP : P.PosDef)
    (hγ : γ ∈ Set.Ioc (0 : ℝ) 1) (α : ℝ) (S : Matrix (Fin p) (Fin m) ℝ)
    (hSφ : Sφ.IsSymm) (hQ : Q.IsSymm) (hR : R.IsSymm) :
    plant.IsQuadIncDissipativeLocal γ P α Sφ Q S R ↔
      (plant.localLMI P γ α Sφ Q S R).PosSemidef := by
  rw [isQuadIncDissipativeLocal_iff, localLMI_def]
  exact isQuadIncDissipative_iff_posSemidef_localDissipationLMI plant.A plant.B plant.G
    plant.Ccon plant.Dcon plant.Hcon plant.Copt plant.Dopt plant.Hopt hP hγ α S hSφ hQ hR
end LocalEquiv
end LtiPlant

namespace LureAgent
variable {n m p q r : ℕ} {agent : LureAgent n m p q r} {γ α : ℝ} {P : Matrix (Fin n) (Fin n) ℝ}
  {Sφ : Matrix (Fin q ⊕ Fin r) (Fin q ⊕ Fin r) ℝ} {Q : Matrix (Fin p) (Fin p) ℝ}
  {S : Matrix (Fin p) (Fin m) ℝ} {R : Matrix (Fin m) (Fin m) ℝ}

/-- Local dissipation inequality for a `LureAgent` retaining the `α * sectorSupply` remainder. -/
theorem quadForm_step_sub_le_sectorSupply_add_qsr
    (hdiss : agent.plant.IsQuadIncDissipativeLocal γ P α Sφ Q S R)
    {x₁ x₂ : Fin n → ℝ} {u₁ u₂ : Fin m → ℝ} {y₁ y₂ : Fin p → ℝ} {z₁ z₂ : Fin q → ℝ}
    {w₁ w₂ : Fin r → ℝ} (hy₁ : y₁ = agent.plant.outCon x₁ u₁ w₁)
    (hy₂ : y₂ = agent.plant.outCon x₂ u₂ w₂) (hz₁ : z₁ = agent.plant.outOpt x₁ u₁ w₁)
    (hz₂ : z₂ = agent.plant.outOpt x₂ u₂ w₂) :
    P.toQuadraticForm' (agent.plant.step x₁ u₁ w₁ - agent.plant.step x₂ u₂ w₂) -
        γ * P.toQuadraticForm' (x₁ - x₂) ≤ α * sectorSupply Sφ (z₁ - z₂) (w₁ - w₂) +
      (Sum.elim (y₁ - y₂) (u₁ - u₂)) ⬝ᵥ
        (Matrix.fromBlocks Q S Sᵀ R *ᵥ Sum.elim (y₁ - y₂) (u₁ - u₂)) := by
  have hstep := (LtiPlant.isQuadIncDissipativeLocal_iff_step _).mp hdiss |>.2.2 x₁ x₂ u₁ u₂ w₁ w₂
  rwa [← hy₁, ← hy₂, ← hz₁, ← hz₂, localSupplyRate_apply] at hstep
/-- Closed-loop local Lur'e supply reduction to the `(Q, S, R)` quadratic supply rate. -/
theorem quadForm_step_sub_le_qsr (hsec : HasSectorBound agent.oracle Sφ) (hα : 0 ≤ α)
    (hdiss : agent.plant.IsQuadIncDissipativeLocal γ P α Sφ Q S R)
    {x₁ x₂ : Fin n → ℝ} {u₁ u₂ : Fin m → ℝ} {y₁ y₂ : Fin p → ℝ} {z₁ z₂ : Fin q → ℝ}
    {w₁ w₂ : Fin r → ℝ} (hy₁ : y₁ = agent.plant.outCon x₁ u₁ w₁)
    (hy₂ : y₂ = agent.plant.outCon x₂ u₂ w₂) (hz₁ : z₁ = agent.plant.outOpt x₁ u₁ w₁)
    (hz₂ : z₂ = agent.plant.outOpt x₂ u₂ w₂) (hw₁ : w₁ = agent.oracle z₁)
    (hw₂ : w₂ = agent.oracle z₂) :
    P.toQuadraticForm' (agent.plant.step x₁ u₁ w₁ - agent.plant.step x₂ u₂ w₂) -
        γ * P.toQuadraticForm' (x₁ - x₂) ≤ (Sum.elim (y₁ - y₂) (u₁ - u₂)) ⬝ᵥ
      (Matrix.fromBlocks Q S Sᵀ R *ᵥ Sum.elim (y₁ - y₂) (u₁ - u₂)) := by
  have hrem := quadForm_step_sub_le_sectorSupply_add_qsr hdiss hy₁ hy₂ hz₁ hz₂
  have hφ : α * sectorSupply Sφ (z₁ - z₂) (w₁ - w₂) ≤ 0 := by
    rw [hw₁, hw₂]
    exact mul_nonpos_of_nonneg_of_nonpos hα ((hasSectorBound_iff _ _).mp hsec z₁ z₂)
  linarith
end LureAgent

/-! ### Section 2: Encoded Network State, Global Metric, and Global Interconnection LMI -/

namespace CoupledNetwork
section EncodedDynamics
variable {ι : Type*} [Fintype ι] {n m p q r : ι → ℕ}

/-- Total state dimension `Fintype.card (Σ i, Fin (n i))` of `net`. -/
@[expose] def stateDim (_net : CoupledNetwork ι n m p q r) : ℕ := Fintype.card (Σ i, Fin (n i))
theorem stateDim_def (net : CoupledNetwork ι n m p q r) :
    net.stateDim = Fintype.card (Σ i, Fin (n i)) := by rfl
theorem stateDim_eq_sum (net : CoupledNetwork ι n m p q r) :
    net.stateDim = ∑ i, n i := by simp [stateDim_def]
/-- Canonical index equivalence `(Σ i, Fin (n i)) ≃ Fin net.stateDim`. -/
def stateEquiv (net : CoupledNetwork ι n m p q r) : (Σ i, Fin (n i)) ≃ Fin net.stateDim :=
  Fintype.equivFin (Σ i, Fin (n i))

section WithNet
variable (net : CoupledNetwork ι n m p q r)
theorem stateEquiv_def : net.stateEquiv = Fintype.equivFin (Σ i, Fin (n i)) := by rfl
theorem stateEquiv_apply (s : Σ i, Fin (n i)) :
    net.stateEquiv s = Fintype.equivFin (Σ i, Fin (n i)) s := by rfl

/-- Canonical linear equivalence encoding `(∀ i, Fin (n i) → ℝ)` as `Fin net.stateDim → ℝ`. -/
def encodeState : (∀ i, Fin (n i) → ℝ) ≃ₗ[ℝ] (Fin net.stateDim → ℝ) where
  toFun x k := flattenVec x (net.stateEquiv.symm k)
  invFun z := unflattenVec fun s ↦ z (net.stateEquiv s)
  left_inv x := by ext i a; simp
  right_inv z := by ext k; simp
  map_add' _ _ := by ext k; simp [flattenVec_apply]
  map_smul' _ _ := by ext k; simp [flattenVec_apply]
theorem encodeState_def : ⇑net.encodeState = fun x k ↦ flattenVec x (net.stateEquiv.symm k) := by
  rfl
@[simp, grind =] theorem encodeState_apply (x : ∀ i, Fin (n i) → ℝ) (k : Fin net.stateDim) :
    net.encodeState x k = flattenVec x (net.stateEquiv.symm k) := by rfl
theorem encodeState_symm_def :
    ⇑net.encodeState.symm = fun z ↦ unflattenVec fun s ↦ z (net.stateEquiv s) := by rfl
@[simp, grind =] theorem encodeState_symm_apply (z : Fin net.stateDim → ℝ) (i : ι)
    (a : Fin (n i)) : net.encodeState.symm z i a = z (net.stateEquiv ⟨i, a⟩) := by rfl
/-- Continuity of `net.encodeState`. -/
theorem continuous_encodeState : Continuous net.encodeState := continuous_pi fun k ↦ by
  simpa only [Function.comp_def, encodeState_apply, flattenVec_apply] using
    (continuous_apply (net.stateEquiv.symm k).2).comp (continuous_apply (net.stateEquiv.symm k).1)
/-- Continuity of `net.encodeState.symm`. -/
theorem continuous_encodeState_symm : Continuous net.encodeState.symm :=
  continuous_pi fun i ↦ continuous_pi fun a ↦ by
    simpa only [encodeState_symm_apply] using continuous_apply (net.stateEquiv ⟨i, a⟩)
/-- Filter convergence under `net.encodeState` is equivalent to coordinatewise convergence. -/
theorem tendsto_encodeState_iff {α : Type*} {l : Filter α} {u : α → ∀ i, Fin (n i) → ℝ}
    {x : ∀ i, Fin (n i) → ℝ} :
    Tendsto (fun t ↦ net.encodeState (u t)) l (𝓝 (net.encodeState x)) ↔ Tendsto u l (𝓝 x) :=
  ⟨fun h ↦ by simpa only [Function.comp_def, LinearEquiv.symm_apply_apply] using
      (net.continuous_encodeState_symm.tendsto (net.encodeState x)).comp h,
   fun h ↦ (net.continuous_encodeState.tendsto x).comp h⟩
/-- Closed-loop transition map on the encoded state space `Fin net.stateDim → ℝ`. -/
def encodedStepMap (z : Fin net.stateDim → ℝ) : Fin net.stateDim → ℝ :=
  net.encodeState (net.stepMap (net.encodeState.symm z))
theorem encodedStepMap_def :
    net.encodedStepMap = fun z ↦ net.encodeState (net.stepMap (net.encodeState.symm z)) := by rfl
@[simp, grind =] theorem encodedStepMap_apply (z : Fin net.stateDim → ℝ) :
    net.encodedStepMap z = net.encodeState (net.stepMap (net.encodeState.symm z)) := by rfl
theorem encodedStepMap_encodeState (x : ∀ i, Fin (n i) → ℝ) :
    net.encodedStepMap (net.encodeState x) = net.encodeState (net.stepMap x) := by
  simp [encodedStepMap_apply]
/-- Iterates of `net.encodedStepMap` match encoded closed-loop trajectories `net.traj`. -/
@[simp, grind =] theorem iterate_encodedStepMap_encodeState (x₀ : ∀ i, Fin (n i) → ℝ) (k : ℕ) :
    (net.encodedStepMap^[k]) (net.encodeState x₀) = net.encodeState (net.traj x₀ k) := by
  induction k with
  | zero => simp
  | succ k ih => rw [Function.iterate_succ_apply', ih, encodedStepMap_encodeState, traj_succ]
/-- Fixed points of `net.encodedStepMap` correspond bijectively to `net.IsFixedPoint`. -/
@[grind =] theorem encodedStepMap_encodeState_eq_iff (xStar : ∀ i, Fin (n i) → ℝ) :
    net.encodedStepMap (net.encodeState xStar) = net.encodeState xStar ↔
      net.IsFixedPoint xStar := by
  rw [encodedStepMap_encodeState, net.encodeState.injective.eq_iff, isFixedPoint_iff]
/-- Continuity equivalence between `net.encodedStepMap` and `net.stepMap`. -/
theorem continuous_encodedStepMap_iff : Continuous net.encodedStepMap ↔ Continuous net.stepMap :=
  ⟨fun h ↦ (net.continuous_encodeState_symm.comp (h.comp net.continuous_encodeState)).congr
    fun x ↦ by simp [encodedStepMap_apply],
   fun h ↦ net.continuous_encodeState.comp (h.comp net.continuous_encodeState_symm)⟩
section MetricMatrix
variable [DecidableEq ι] (P : ∀ i, Matrix (Fin (n i)) (Fin (n i)) ℝ)
/-- Block-diagonal global quadratic metric matrix on `Fin net.stateDim`. -/
def globalMetricMatrix : Matrix (Fin net.stateDim) (Fin net.stateDim) ℝ :=
  Matrix.reindex net.stateEquiv net.stateEquiv (Matrix.blockDiagonal' P)
theorem globalMetricMatrix_def : net.globalMetricMatrix P =
    Matrix.reindex net.stateEquiv net.stateEquiv (Matrix.blockDiagonal' P) := by rfl
@[simp, grind =] theorem globalMetricMatrix_apply (k l : Fin net.stateDim) :
    net.globalMetricMatrix P k l =
      Matrix.blockDiagonal' P (net.stateEquiv.symm k) (net.stateEquiv.symm l) := by rfl
/-- Additive decomposition `V(Δx) = ∑ i, V_i(Δx_i)` of
`(net.globalMetricMatrix P).toQuadraticForm'`. -/
@[grind =] theorem quadForm_globalMetricMatrix_encodeState (x : ∀ i, Fin (n i) → ℝ) :
    (net.globalMetricMatrix P).toQuadraticForm' (net.encodeState x) =
      ∑ i, (P i).toQuadraticForm' (x i) := by
  have hmul : ∀ k : Fin net.stateDim, (net.globalMetricMatrix P *ᵥ net.encodeState x) k =
      (Matrix.blockDiagonal' P *ᵥ flattenVec x) (net.stateEquiv.symm k) := fun k ↦ by
    simp only [Matrix.mulVec, dotProduct, globalMetricMatrix_apply, encodeState_apply]
    exact net.stateEquiv.symm.sum_comp
      fun s ↦ Matrix.blockDiagonal' P (net.stateEquiv.symm k) s * flattenVec x s
  have hsum : net.encodeState x ⬝ᵥ (net.globalMetricMatrix P *ᵥ net.encodeState x) =
      flattenVec x ⬝ᵥ (Matrix.blockDiagonal' P *ᵥ flattenVec x) := by
    simp only [dotProduct, hmul, encodeState_apply]
    exact net.stateEquiv.symm.sum_comp
      fun s ↦ flattenVec x s * (Matrix.blockDiagonal' P *ᵥ flattenVec x) s
  rw [Matrix.toQuadraticForm'_apply, hsum]
  simp only [dotProduct, ← Finset.univ_sigma_univ, Finset.sum_sigma,
    blockDiagonal'_mulVec_flattenVec, flattenVec_apply, Matrix.toQuadraticForm'_apply]
theorem quadForm_globalMetricMatrix (z : Fin net.stateDim → ℝ) :
    (net.globalMetricMatrix P).toQuadraticForm' z =
      ∑ i, (P i).toQuadraticForm' (net.encodeState.symm z i) := by
  conv_lhs => rw [← net.encodeState.apply_symm_apply z]
  exact net.quadForm_globalMetricMatrix_encodeState P (net.encodeState.symm z)
end MetricMatrix

/-- Symmetry of `net.globalMetricMatrix P` when every `P i` is symmetric. -/
theorem globalMetricMatrix_isSymm [DecidableEq ι] {P : ∀ i, Matrix (Fin (n i)) (Fin (n i)) ℝ}
    (hP : ∀ i, (P i).IsSymm) : (net.globalMetricMatrix P).IsSymm := by
  ext k l; simp only [Matrix.transpose_apply, globalMetricMatrix_apply]
  have hb : (Matrix.blockDiagonal' P)ᵀ = Matrix.blockDiagonal' P := by
    rw [Matrix.blockDiagonal'_transpose]; congr 1; exact funext fun i ↦ (hP i).eq
  exact congr_fun (congr_fun hb (net.stateEquiv.symm k)) (net.stateEquiv.symm l)
/-- Positive definiteness of `net.globalMetricMatrix P` when every `P i` is positive definite. -/
theorem globalMetricMatrix_posDef [DecidableEq ι] {P : ∀ i, Matrix (Fin (n i)) (Fin (n i)) ℝ}
    (hP : ∀ i, (P i).PosDef) : (net.globalMetricMatrix P).PosDef := by
  have hsymm : (net.globalMetricMatrix P).IsHermitian := Matrix.isHermitian_iff_isSymm.mpr
    (net.globalMetricMatrix_isSymm fun i ↦ Matrix.isHermitian_iff_isSymm.mp (hP i).isHermitian)
  rw [Matrix.posDef_iff_dotProduct_mulVec]; refine ⟨hsymm, fun z hz ↦ ?_⟩
  rw [star_trivial, ← Matrix.toQuadraticForm'_apply, net.quadForm_globalMetricMatrix P z]
  have hne : net.encodeState.symm z ≠ 0 :=
    fun h0 ↦ hz (net.encodeState.symm.injective (by simpa using h0))
  obtain ⟨i₀, hi₀⟩ : ∃ i₀, net.encodeState.symm z i₀ ≠ 0 := by
    by_contra! hall; exact hne (funext hall)
  exact Finset.sum_pos' (fun i _ ↦ (hP i).toQuadraticForm'.nonneg _)
    ⟨i₀, Finset.mem_univ i₀, by
      simpa only [Matrix.toQuadraticForm'_apply, star_trivial] using
        (hP i₀).dotProduct_mulVec_pos hi₀⟩
end WithNet
end EncodedDynamics
end CoupledNetwork

section GlobalInterconnectionLMI
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {n m p q r : ι → ℕ}

private lemma dotProduct_transpose_mul_mul_mulVec' {α β : Type*} [Fintype α] [Fintype β]
    (A : Matrix α β ℝ) (K : Matrix α α ℝ) (v : β → ℝ) :
    v ⬝ᵥ ((Aᵀ * K * A) *ᵥ v) = (A *ᵥ v) ⬝ᵥ (K *ᵥ (A *ᵥ v)) := by
  rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    dotProduct_mulVec, vecMul_transpose]
private lemma flattenVec_dotProduct_blockDiagonal'_mulVec {k l : ι → ℕ}
    (B : ∀ i, Matrix (Fin (k i)) (Fin (l i)) ℝ) (x : ∀ i, Fin (k i) → ℝ)
    (y : ∀ i, Fin (l i) → ℝ) :
    flattenVec x ⬝ᵥ (Matrix.blockDiagonal' B *ᵥ flattenVec y) = ∑ i, x i ⬝ᵥ (B i *ᵥ y i) := by
  rw [dotProduct, ← Finset.univ_sigma_univ, Finset.sum_sigma]
  simp only [blockDiagonal'_mulVec_flattenVec, flattenVec_apply, dotProduct]

section Defs
variable (net : CoupledNetwork ι n m p q r) (Q : ∀ i, Matrix (Fin (p i)) (Fin (p i)) ℝ)
  (S : ∀ i, Matrix (Fin (p i)) (Fin (m i)) ℝ) (R : ∀ i, Matrix (Fin (m i)) (Fin (m i)) ℝ)
/-- Global interconnection LMI matrix `[I; M]ᵀ [diag(Q) diag(S); diag(S)ᵀ diag(R)] [I; M]`. -/
def globalInterconnectionLMI : Matrix (Σ i, Fin (p i)) (Σ i, Fin (p i)) ℝ :=
  (Matrix.fromRows 1 net.M)ᵀ *
    Matrix.fromBlocks (Matrix.blockDiagonal' Q) (Matrix.blockDiagonal' S)
      (Matrix.blockDiagonal' S)ᵀ (Matrix.blockDiagonal' R) * Matrix.fromRows 1 net.M
theorem globalInterconnectionLMI_def : globalInterconnectionLMI net Q S R =
    (Matrix.fromRows 1 net.M)ᵀ *
      Matrix.fromBlocks (Matrix.blockDiagonal' Q) (Matrix.blockDiagonal' S)
        (Matrix.blockDiagonal' S)ᵀ (Matrix.blockDiagonal' R) * Matrix.fromRows 1 net.M := by rfl
@[simp, grind =] theorem globalInterconnectionLMI_apply (s t : Σ i, Fin (p i)) :
    globalInterconnectionLMI net Q S R s t =
      (((Matrix.fromRows 1 net.M)ᵀ *
        Matrix.fromBlocks (Matrix.blockDiagonal' Q) (Matrix.blockDiagonal' S)
          (Matrix.blockDiagonal' S)ᵀ (Matrix.blockDiagonal' R) *
        Matrix.fromRows 1 net.M : Matrix (Σ i, Fin (p i)) (Σ i, Fin (p i)) ℝ) s t) := by rfl
/-- Exact quadratic identity equating summed local `(Q_i, S_i, R_i)` supplies along `Δu = M Δy`
to `globalInterconnectionLMI`. -/
theorem sum_qsr_coupleMulVec_eq_globalInterconnectionLMI (Δy : ∀ i, Fin (p i) → ℝ) :
    (∑ i, (Sum.elim (Δy i) (net.coupleMulVec Δy i)) ⬝ᵥ
        (Matrix.fromBlocks (Q i) (S i) (S i)ᵀ (R i) *ᵥ Sum.elim (Δy i) (net.coupleMulVec Δy i))) =
      flattenVec Δy ⬝ᵥ (globalInterconnectionLMI net Q S R *ᵥ flattenVec Δy) := by
  rw [globalInterconnectionLMI_def, dotProduct_transpose_mul_mul_mulVec', Matrix.fromRows_mulVec,
    Matrix.one_mulVec, ← CoupledNetwork.flattenVec_coupleMulVec, Matrix.fromBlocks_mulVec]
  simp only [Function.comp_def, Sum.elim_inl, Sum.elim_inr]
  rw [sumElim_dotProduct_sumElim, dotProduct_add, dotProduct_add, Matrix.blockDiagonal'_transpose,
    flattenVec_dotProduct_blockDiagonal'_mulVec, flattenVec_dotProduct_blockDiagonal'_mulVec,
    flattenVec_dotProduct_blockDiagonal'_mulVec, flattenVec_dotProduct_blockDiagonal'_mulVec,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.fromBlocks_mulVec]; simp only [Function.comp_def, Sum.elim_inl, Sum.elim_inr]
  rw [sumElim_dotProduct_sumElim, dotProduct_add, dotProduct_add]
end Defs

/-- Symmetry of `globalInterconnectionLMI` when every `Q i` and `R i` is symmetric. -/
theorem globalInterconnectionLMI_isSymm (net : CoupledNetwork ι n m p q r)
    {Q : ∀ i, Matrix (Fin (p i)) (Fin (p i)) ℝ} (S : ∀ i, Matrix (Fin (p i)) (Fin (m i)) ℝ)
    {R : ∀ i, Matrix (Fin (m i)) (Fin (m i)) ℝ}
    (hQ : ∀ i, (Q i).IsSymm) (hR : ∀ i, (R i).IsSymm) :
    (globalInterconnectionLMI net Q S R).IsSymm := by
  have hQdiag : (Matrix.blockDiagonal' Q).IsSymm := by
    rw [Matrix.IsSymm, Matrix.blockDiagonal'_transpose]; congr 1; exact funext fun i ↦ (hQ i).eq
  have hRdiag : (Matrix.blockDiagonal' R).IsSymm := by
    rw [Matrix.IsSymm, Matrix.blockDiagonal'_transpose]; congr 1; exact funext fun i ↦ (hR i).eq
  have hK : (Matrix.fromBlocks (Matrix.blockDiagonal' Q) (Matrix.blockDiagonal' S)
      (Matrix.blockDiagonal' S)ᵀ (Matrix.blockDiagonal' R)).IsSymm := by
    rw [Matrix.IsSymm, Matrix.fromBlocks_transpose, Matrix.transpose_transpose, hQdiag.eq,
      hRdiag.eq]
  rw [globalInterconnectionLMI_def, Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_transpose, Matrix.mul_assoc, hK.eq]
/-- Master closed-loop network dissipation inequality summing local Lur'e storage differences. -/
theorem CoupledNetwork.sum_quadForm_stepMap_sub_le {net : CoupledNetwork ι n m p q r}
    (hwp : net.IsWellPosed) {γ : ℝ} {P : ∀ i, Matrix (Fin (n i)) (Fin (n i)) ℝ} {α : ι → ℝ}
    {Sφ : ∀ i, Matrix (Fin (q i) ⊕ Fin (r i)) (Fin (q i) ⊕ Fin (r i)) ℝ}
    {Q : ∀ i, Matrix (Fin (p i)) (Fin (p i)) ℝ} {S : ∀ i, Matrix (Fin (p i)) (Fin (m i)) ℝ}
    {R : ∀ i, Matrix (Fin (m i)) (Fin (m i)) ℝ}
    (hdiss : ∀ i, (net.agents i).plant.IsQuadIncDissipativeLocal γ (P i) (α i)
      (Sφ i) (Q i) (S i) (R i)) (x₁ x₂ : ∀ i, Fin (n i) → ℝ) :
    (∑ i, (P i).toQuadraticForm' (net.stepMap x₁ i - net.stepMap x₂ i)) -
        γ * ∑ i, (P i).toQuadraticForm' (x₁ i - x₂ i) ≤
      (∑ i, α i * sectorSupply (Sφ i) (net.zMap x₁ i - net.zMap x₂ i)
          (net.wMap x₁ i - net.wMap x₂ i)) +
        flattenVec (net.yMap x₁ - net.yMap x₂) ⬝ᵥ
          (globalInterconnectionLMI net Q S R *ᵥ flattenVec (net.yMap x₁ - net.yMap x₂)) := by
  have hsum := Finset.sum_le_sum fun (i : ι) (_ : i ∈ Finset.univ) ↦ by
    have hu : net.uMap x₁ i - net.uMap x₂ i = net.coupleMulVec (net.yMap x₁ - net.yMap x₂) i := by
      rw [net.couple_stepMap hwp x₁, net.couple_stepMap hwp x₂, ← Pi.sub_apply, coupleMulVec_sub]
    have hq := LureAgent.quadForm_step_sub_le_sectorSupply_add_qsr (hdiss i)
      (net.outCon_stepMap hwp x₁ i) (net.outCon_stepMap hwp x₂ i)
      (net.outOpt_stepMap hwp x₁ i) (net.outOpt_stepMap hwp x₂ i)
    rwa [← net.stepMap_apply x₁ i, ← net.stepMap_apply x₂ i, hu,
      ← Pi.sub_apply (net.yMap x₁) (net.yMap x₂)] at hq
  rwa [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_add_distrib,
    sum_qsr_coupleMulVec_eq_globalInterconnectionLMI net Q S R
      (net.yMap x₁ - net.yMap x₂)] at hsum
end GlobalInterconnectionLMI

/-! ### Section 3: Static Network Exponential Contraction and SDP Verification Pipeline -/

section InterconnectionTheorems
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {n m p q r : ι → ℕ}
  {net : CoupledNetwork ι n m p q r} {γ : ℝ} {P : ∀ i, Matrix (Fin (n i)) (Fin (n i)) ℝ}
  {α : ι → ℝ} {Sφ : ∀ i, Matrix (Fin (q i) ⊕ Fin (r i)) (Fin (q i) ⊕ Fin (r i)) ℝ}
  {Q : ∀ i, Matrix (Fin (p i)) (Fin (p i)) ℝ} {S : ∀ i, Matrix (Fin (p i)) (Fin (m i)) ℝ}
  {R : ∀ i, Matrix (Fin (m i)) (Fin (m i)) ℝ}

private lemma dotProduct_globalInterconnectionLMI_nonpos
    (hglob : (-globalInterconnectionLMI net Q S R).PosSemidef) (v : (Σ i, Fin (p i)) → ℝ) :
    v ⬝ᵥ (globalInterconnectionLMI net Q S R *ᵥ v) ≤ 0 := by
  have hnn : 0 ≤ v ⬝ᵥ ((-globalInterconnectionLMI net Q S R) *ᵥ v) := by
    simpa only [star_trivial] using hglob.dotProduct_mulVec_nonneg v
  rw [Matrix.neg_mulVec, dotProduct_neg] at hnn; linarith
private lemma quadForm_encodedStepMap_sub_le (hwp : net.IsWellPosed) (hα : ∀ i, 0 < α i)
    (hsec : ∀ i, HasSectorBound (net.agents i).oracle (Sφ i))
    (hdiss : ∀ i, (net.agents i).plant.IsQuadIncDissipativeLocal γ (P i) (α i)
      (Sφ i) (Q i) (S i) (R i))
    (hglob : (-globalInterconnectionLMI net Q S R).PosSemidef) (z₁ z₂ : Fin net.stateDim → ℝ) :
    (net.globalMetricMatrix P).toQuadraticForm' (net.encodedStepMap z₁ - net.encodedStepMap z₂) ≤
      γ * (net.globalMetricMatrix P).toQuadraticForm' (z₁ - z₂) := by
  let x₁ := net.encodeState.symm z₁; let x₂ := net.encodeState.symm z₂
  have hmas := net.sum_quadForm_stepMap_sub_le hwp hdiss x₁ x₂
  have hsec_sum : ∑ i, α i * sectorSupply (Sφ i) (net.zMap x₁ i - net.zMap x₂ i)
      (net.wMap x₁ i - net.wMap x₂ i) ≤ 0 := Finset.sum_nonpos fun i _ ↦ by
    rw [net.oracle_stepMap hwp x₁ i, net.oracle_stepMap hwp x₂ i]
    exact mul_nonpos_of_nonneg_of_nonpos (hα i).le
      ((hasSectorBound_iff _ _).mp (hsec i) (net.zMap x₁ i) (net.zMap x₂ i))
  have hglob_le := dotProduct_globalInterconnectionLMI_nonpos hglob
    (flattenVec (net.yMap x₁ - net.yMap x₂))
  have hstep_sub : net.encodedStepMap z₁ - net.encodedStepMap z₂ =
      net.encodeState (net.stepMap x₁ - net.stepMap x₂) := by
    rw [CoupledNetwork.encodedStepMap_apply, CoupledNetwork.encodedStepMap_apply, ← map_sub]
  have hz_sub : z₁ - z₂ = net.encodeState (x₁ - x₂) := by
    change z₁ - z₂ = net.encodeState (net.encodeState.symm z₁ - net.encodeState.symm z₂)
    rw [map_sub, net.encodeState.apply_symm_apply, net.encodeState.apply_symm_apply]
  rw [hstep_sub, hz_sub, net.quadForm_globalMetricMatrix_encodeState,
    net.quadForm_globalMetricMatrix_encodeState]; simp only [Pi.sub_apply]; linarith

/-- Exponential contraction of `net.encodedStepMap` with respect to `net.globalMetricMatrix P`
at rate `γ ∈ (0, 1)`. -/
theorem general_static_interconnection_expContractiveWith (hwp : net.IsWellPosed)
    (hγ : γ ∈ Set.Ioo (0 : ℝ) 1) (hα : ∀ i, 0 < α i)
    (hsec : ∀ i, HasSectorBound (net.agents i).oracle (Sφ i))
    (hdiss : ∀ i, (net.agents i).plant.IsQuadIncDissipativeLocal γ (P i) (α i)
      (Sφ i) (Q i) (S i) (R i)) (hglob : (-globalInterconnectionLMI net Q S R).PosSemidef) :
    IsExpContractiveWith net.encodedStepMap (net.globalMetricMatrix P) γ :=
  (isExpContractiveWith_iff_forall _ _ _).mpr ⟨hγ, net.globalMetricMatrix_posDef
    (fun i ↦ ((LtiPlant.isQuadIncDissipativeLocal_iff_step _).mp (hdiss i)).1),
    quadForm_encodedStepMap_sub_le hwp hα hsec hdiss hglob⟩
/-- Exponential contractivity of `net.encodedStepMap` at rate `γ ∈ (0, 1)`. -/
theorem general_static_interconnection (hwp : net.IsWellPosed) (hγ : γ ∈ Set.Ioo (0 : ℝ) 1)
    (hα : ∀ i, 0 < α i) (hsec : ∀ i, HasSectorBound (net.agents i).oracle (Sφ i))
    (hdiss : ∀ i, (net.agents i).plant.IsQuadIncDissipativeLocal γ (P i) (α i)
      (Sφ i) (Q i) (S i) (R i)) (hglob : (-globalInterconnectionLMI net Q S R).PosSemidef) :
    IsExponentiallyContractive net.encodedStepMap γ :=
  (isExponentiallyContractive_iff _ _).mpr ⟨net.globalMetricMatrix P,
    general_static_interconnection_expContractiveWith hwp hγ hα hsec hdiss hglob⟩
/-- Geometric `γ ^ k` decay of the aggregate quadratic storage distance along trajectories. -/
theorem general_static_interconnection_quadForm_traj_sub_le (hwp : net.IsWellPosed)
    (hγ : γ ∈ Set.Ioo (0 : ℝ) 1) (hα : ∀ i, 0 < α i)
    (hsec : ∀ i, HasSectorBound (net.agents i).oracle (Sφ i))
    (hdiss : ∀ i, (net.agents i).plant.IsQuadIncDissipativeLocal γ (P i) (α i)
      (Sφ i) (Q i) (S i) (R i)) (hglob : (-globalInterconnectionLMI net Q S R).PosSemidef)
    (x₁₀ x₂₀ : ∀ i, Fin (n i) → ℝ) (k : ℕ) :
    ∑ i, (P i).toQuadraticForm' (net.traj x₁₀ k i - net.traj x₂₀ k i) ≤
      γ ^ k * ∑ i, (P i).toQuadraticForm' (x₁₀ i - x₂₀ i) := by
  simpa only [CoupledNetwork.iterate_encodedStepMap_encodeState, ← map_sub,
    CoupledNetwork.quadForm_globalMetricMatrix_encodeState, Pi.sub_apply] using
    quadForm_iterate_sub_le (general_static_interconnection_expContractiveWith hwp hγ hα hsec
      hdiss hglob) k (net.encodeState x₁₀) (net.encodeState x₂₀)
/-- Existence and uniqueness of a closed-loop fixed point under static interconnection. -/
theorem general_static_interconnection_existsUnique_fixedPoint (hwp : net.IsWellPosed)
    (hγ : γ ∈ Set.Ioo (0 : ℝ) 1) (hα : ∀ i, 0 < α i)
    (hsec : ∀ i, HasSectorBound (net.agents i).oracle (Sφ i))
    (hdiss : ∀ i, (net.agents i).plant.IsQuadIncDissipativeLocal γ (P i) (α i)
      (Sφ i) (Q i) (S i) (R i)) (hglob : (-globalInterconnectionLMI net Q S R).PosSemidef) :
    ∃! xStar : ∀ i, Fin (n i) → ℝ, net.IsFixedPoint xStar := by
  obtain ⟨zStar, hzStar, huniq⟩ := existsUnique_fixedPoint_of_isExpContractiveWith
    (general_static_interconnection_expContractiveWith hwp hγ hα hsec hdiss hglob)
  refine ⟨net.encodeState.symm zStar, ?_, fun y hy ↦ net.encodeState.injective ?_⟩
  · dsimp only; rwa [← net.encodedStepMap_encodeState_eq_iff, net.encodeState.apply_symm_apply]
  · rw [net.encodeState.apply_symm_apply]
    exact huniq (net.encodeState y) ((net.encodedStepMap_encodeState_eq_iff y).mpr hy)
/-- Global convergence of `net.traj x₀ k` to any fixed point `xStar` under static contraction. -/
theorem general_static_interconnection_tendsto_of_isFixedPoint (hwp : net.IsWellPosed)
    (hγ : γ ∈ Set.Ioo (0 : ℝ) 1) (hα : ∀ i, 0 < α i)
    (hsec : ∀ i, HasSectorBound (net.agents i).oracle (Sφ i))
    (hdiss : ∀ i, (net.agents i).plant.IsQuadIncDissipativeLocal γ (P i) (α i)
      (Sφ i) (Q i) (S i) (R i)) (hglob : (-globalInterconnectionLMI net Q S R).PosSemidef)
    {xStar : ∀ i, Fin (n i) → ℝ} (hxStar : net.IsFixedPoint xStar) (x₀ : ∀ i, Fin (n i) → ℝ) :
    Tendsto (fun k : ℕ ↦ net.traj x₀ k) atTop (𝓝 xStar) := net.tendsto_encodeState_iff.mp (by
  simpa only [CoupledNetwork.iterate_encodedStepMap_encodeState] using
    tendsto_iterate_of_isExpContractiveWith
      (general_static_interconnection_expContractiveWith hwp hγ hα hsec hdiss hglob)
      ((net.encodedStepMap_encodeState_eq_iff xStar).mpr hxStar) (net.encodeState x₀))
/-- Semidefinite programming verification pipeline for exponential network contraction. -/
theorem general_static_interconnection_of_lmi (hwp : net.IsWellPosed)
    (hγ : γ ∈ Set.Ioo (0 : ℝ) 1) (hP : ∀ i, (P i).PosDef) (hα : ∀ i, 0 < α i)
    (hsec : ∀ i, HasSectorBound (net.agents i).oracle (Sφ i))
    (hlmi : ∀ i, ((net.agents i).plant.localLMI (P i) γ (α i)
      (Sφ i) (Q i) (S i) (R i)).PosSemidef)
    (hglob : (-globalInterconnectionLMI net Q S R).PosSemidef) :
    IsExpContractiveWith net.encodedStepMap (net.globalMetricMatrix P) γ ∧
      IsExponentiallyContractive net.encodedStepMap γ ∧ (∃! xStar, net.IsFixedPoint xStar) ∧
      ∀ x, net.IsFixedPoint x → ∀ x₀, Tendsto (fun k ↦ net.traj x₀ k) atTop (𝓝 x) := by
  have hdiss := fun i ↦ LtiPlant.isQuadIncDissipativeLocal_of_posSemidef_localLMI _
    (hP i) ⟨hγ.1, hγ.2.le⟩ (hlmi i)
  exact ⟨general_static_interconnection_expContractiveWith hwp hγ hα hsec hdiss hglob,
    general_static_interconnection hwp hγ hα hsec hdiss hglob,
    general_static_interconnection_existsUnique_fixedPoint hwp hγ hα hsec hdiss hglob,
    fun _ hx x₀ ↦
      general_static_interconnection_tendsto_of_isFixedPoint hwp hγ hα hsec hdiss hglob hx x₀⟩
/-! ### Section 4: Weak / Sublinear Interconnection, Detectability, and LaSalle Convergence -/

/-- Detectability zero-output lemma: `Matrix.IsDetectable A C` and `∀ k, C *ᵥ ((A ^ k) *ᵥ v) = 0`
imply `(A ^ k) *ᵥ v → 0`. -/
theorem tendsto_zero_of_isDetectable_of_mul_pow_mulVec_eq_zero
    {κ μ : Type*} [Fintype κ] [DecidableEq κ] [Fintype μ]
    {A : Matrix κ κ ℝ} {C : Matrix μ κ ℝ} (hdet : Matrix.IsDetectable A C) {v : κ → ℝ}
    (hout : ∀ k : ℕ, C *ᵥ ((A ^ k) *ᵥ v) = 0) :
    Tendsto (fun k : ℕ ↦ (A ^ k) *ᵥ v) atTop (𝓝 0) := by
  obtain ⟨L, hL⟩ := Matrix.isDetectable_iff.mp hdet
  have hpow : ∀ k : ℕ, ((A - L * C) ^ k) *ᵥ v = (A ^ k) *ᵥ v := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.sub_mulVec, ← Matrix.mulVec_mulVec,
        hout k, Matrix.mulVec_zero, sub_zero, Matrix.mulVec_mulVec, ← pow_succ']
  have hcont : Continuous (fun M : Matrix κ κ ℝ ↦ M *ᵥ v) := by
    refine continuous_pi fun a ↦ ?_; simp only [Matrix.mulVec, dotProduct]; fun_prop
  simpa only [Function.comp_def, hpow, Matrix.zero_mulVec] using
    (hcont.tendsto (0 : Matrix κ κ ℝ)).comp (Matrix.isSchurStable_iff.mp hL)

/-- Unconditional quadratic nonexpansiveness of `net.encodedStepMap` with respect to
`net.globalMetricMatrix P` under the weak interconnection hypotheses. -/
theorem general_interconnection_weak_isNonexpansiveWith (hwp : net.IsWellPosed)
    (hα : ∀ i, 0 < α i) (hsec : ∀ i, HasStrictSectorBound (net.agents i).oracle (Sφ i))
    (hdiss : ∀ i, (net.agents i).plant.IsQuadIncDissipativeLocal 1 (P i) (α i)
      (Sφ i) (Q i) (S i) (R i)) (hglob : (-globalInterconnectionLMI net Q S R).PosDef) :
    IsNonexpansiveWith net.encodedStepMap (net.globalMetricMatrix P) := by
  refine (isNonexpansiveWith_iff_forall _ _).mpr ⟨net.globalMetricMatrix_posDef
    (fun i ↦ ((LtiPlant.isQuadIncDissipativeLocal_iff_step _).mp (hdiss i)).1), fun z₁ z₂ ↦ ?_⟩
  simpa only [one_mul] using quadForm_encodedStepMap_sub_le hwp hα
    (fun i ↦ (hsec i).hasSectorBound) hdiss hglob.posSemidef z₁ z₂
/-- Unconditional nonexpansiveness of `net.encodedStepMap` under weak interconnection. -/
theorem general_interconnection_weak_isNonexpansive (hwp : net.IsWellPosed)
    (hα : ∀ i, 0 < α i) (hsec : ∀ i, HasStrictSectorBound (net.agents i).oracle (Sφ i))
    (hdiss : ∀ i, (net.agents i).plant.IsQuadIncDissipativeLocal 1 (P i) (α i)
      (Sφ i) (Q i) (S i) (R i)) (hglob : (-globalInterconnectionLMI net Q S R).PosDef) :
    IsNonexpansive net.encodedStepMap :=
  (isNonexpansive_iff _).mpr ⟨net.globalMetricMatrix P,
    general_interconnection_weak_isNonexpansiveWith hwp hα hsec hdiss hglob⟩
/-- Continuity of `net.encodedStepMap` and `net.stepMap` under weak interconnection. -/
theorem general_interconnection_weak_continuous (hwp : net.IsWellPosed)
    (hα : ∀ i, 0 < α i) (hsec : ∀ i, HasStrictSectorBound (net.agents i).oracle (Sφ i))
    (hdiss : ∀ i, (net.agents i).plant.IsQuadIncDissipativeLocal 1 (P i) (α i)
      (Sφ i) (Q i) (S i) (R i)) (hglob : (-globalInterconnectionLMI net Q S R).PosDef) :
    Continuous net.encodedStepMap ∧ Continuous net.stepMap :=
  let hc := continuous_of_isNonexpansiveWith
    (general_interconnection_weak_isNonexpansiveWith hwp hα hsec hdiss hglob)
  ⟨hc, net.continuous_encodedStepMap_iff.mp hc⟩
/-- Zero-dissipation signal vanishing: `V(Δx⁺) = V(Δx)` forces `(Δu, Δy, Δz, Δw) = 0`,
`Δx_i⁺ = A_i Δx_i`, and `Copt_i Δx_i = 0`. -/
theorem general_interconnection_weak_signals_eq_of_quadForm_eq (hwp : net.IsWellPosed)
    (hα : ∀ i, 0 < α i) (hsec : ∀ i, HasStrictSectorBound (net.agents i).oracle (Sφ i))
    (hdiss : ∀ i, (net.agents i).plant.IsQuadIncDissipativeLocal 1 (P i) (α i)
      (Sφ i) (Q i) (S i) (R i)) (hglob : (-globalInterconnectionLMI net Q S R).PosDef)
    {x₁ x₂ : ∀ i, Fin (n i) → ℝ}
    (heq : ∑ i, (P i).toQuadraticForm' (net.stepMap x₁ i - net.stepMap x₂ i) =
      ∑ i, (P i).toQuadraticForm' (x₁ i - x₂ i)) :
    net.uMap x₁ = net.uMap x₂ ∧ net.yMap x₁ = net.yMap x₂ ∧
      net.zMap x₁ = net.zMap x₂ ∧ net.wMap x₁ = net.wMap x₂ ∧
      (∀ i, net.stepMap x₁ i - net.stepMap x₂ i = (net.agents i).plant.A *ᵥ (x₁ i - x₂ i)) ∧
      ∀ i, (net.agents i).plant.Copt *ᵥ (x₁ i - x₂ i) = 0 := by
  have hmas := net.sum_quadForm_stepMap_sub_le hwp hdiss x₁ x₂
  rw [heq, one_mul, sub_self] at hmas
  have hterm_le : ∀ i ∈ Finset.univ, α i * sectorSupply (Sφ i) (net.zMap x₁ i - net.zMap x₂ i)
      (net.wMap x₁ i - net.wMap x₂ i) ≤ 0 := fun i _ ↦ by
    rw [net.oracle_stepMap hwp x₁ i, net.oracle_stepMap hwp x₂ i]
    exact mul_nonpos_of_nonneg_of_nonpos (hα i).le
      ((hasSectorBound_iff _ _).mp (hsec i).hasSectorBound (net.zMap x₁ i) (net.zMap x₂ i))
  have hsec_le := Finset.sum_nonpos hterm_le
  set vy := flattenVec (net.yMap x₁ - net.yMap x₂)
  have hglob_le := dotProduct_globalInterconnectionLMI_nonpos hglob.posSemidef vy
  have hglob_zero : vy ⬝ᵥ ((-globalInterconnectionLMI net Q S R) *ᵥ vy) = 0 := by
    rw [Matrix.neg_mulVec, dotProduct_neg]; linarith
  have hvy : vy = 0 := by
    by_contra hne
    exact (show 0 < vy ⬝ᵥ ((-globalInterconnectionLMI net Q S R) *ᵥ vy) by
      simpa only [star_trivial] using hglob.dotProduct_mulVec_pos hne).ne' hglob_zero
  have hy : net.yMap x₁ = net.yMap x₂ := sub_eq_zero.mp (by
    rw [← unflattenVec_flattenVec (net.yMap x₁ - net.yMap x₂), show flattenVec _ = vy from rfl,
      hvy]; rfl)
  have hu : net.uMap x₁ = net.uMap x₂ := by
    rw [net.couple_stepMap hwp x₁, net.couple_stepMap hwp x₂, hy]
  have hall_zero := (Finset.sum_eq_zero_iff_of_nonpos hterm_le).mp (by linarith)
  have hzw : ∀ i, net.zMap x₁ i = net.zMap x₂ i ∧ net.wMap x₁ i = net.wMap x₂ i := fun i ↦ by
    have hsup : sectorSupply (Sφ i) (net.zMap x₁ i - net.zMap x₂ i)
        (net.wMap x₁ i - net.wMap x₂ i) = 0 :=
      (mul_eq_zero.mp (hall_zero i (Finset.mem_univ i))).resolve_left (hα i).ne'
    have hpair : (net.zMap x₁ i - net.zMap x₂ i, net.wMap x₁ i - net.wMap x₂ i) = (0, 0) := by
      by_contra hne; rw [net.oracle_stepMap hwp x₁ i, net.oracle_stepMap hwp x₂ i] at hne hsup
      exact ((hasStrictSectorBound_iff _ _).mp (hsec i)
        (net.zMap x₁ i) (net.zMap x₂ i) hne).ne hsup
    exact ⟨sub_eq_zero.mp (congrArg Prod.fst hpair), sub_eq_zero.mp (congrArg Prod.snd hpair)⟩
  have hz : net.zMap x₁ = net.zMap x₂ := funext fun i ↦ (hzw i).1
  have hw : net.wMap x₁ = net.wMap x₂ := funext fun i ↦ (hzw i).2
  refine ⟨hu, hy, hz, hw, fun i ↦ ?_, fun i ↦ ?_⟩
  · rw [net.stepMap_sub_eq x₁ x₂ i, hu, hw, sub_self, sub_self, LtiPlant.step_apply,
      Matrix.mulVec_zero, Matrix.mulVec_zero, add_zero, add_zero]
  · have hsub := ((net.isClosedLoopSignals_closedLoopSignals hwp x₁).sub_relations
      (net.isClosedLoopSignals_closedLoopSignals hwp x₂)).2.1 i
    rw [hz, hu, hw, sub_self, sub_self, sub_self, LtiPlant.outOpt_apply, Matrix.mulVec_zero,
      Matrix.mulVec_zero, add_zero, add_zero] at hsub; exact hsub.symm
/-- Strict quadratic storage decrease whenever any closed-loop signal `(Δu, Δy, Δz, Δw)` is
nonzero. -/
theorem general_interconnection_weak_quadForm_lt_of_signals_ne (hwp : net.IsWellPosed)
    (hα : ∀ i, 0 < α i) (hsec : ∀ i, HasStrictSectorBound (net.agents i).oracle (Sφ i))
    (hdiss : ∀ i, (net.agents i).plant.IsQuadIncDissipativeLocal 1 (P i) (α i)
      (Sφ i) (Q i) (S i) (R i)) (hglob : (-globalInterconnectionLMI net Q S R).PosDef)
    {x₁ x₂ : ∀ i, Fin (n i) → ℝ} (hne : (net.uMap x₁, net.yMap x₁, net.zMap x₁, net.wMap x₁) ≠
      (net.uMap x₂, net.yMap x₂, net.zMap x₂, net.wMap x₂)) :
    ∑ i, (P i).toQuadraticForm' (net.stepMap x₁ i - net.stepMap x₂ i) <
      ∑ i, (P i).toQuadraticForm' (x₁ i - x₂ i) := by
  have hle : ∑ i, (P i).toQuadraticForm' (net.stepMap x₁ i - net.stepMap x₂ i) ≤
      ∑ i, (P i).toQuadraticForm' (x₁ i - x₂ i) := by
    simpa only [CoupledNetwork.encodedStepMap_encodeState, ← map_sub,
      CoupledNetwork.quadForm_globalMetricMatrix_encodeState, Pi.sub_apply] using
      (isNonexpansiveWith_iff_forall _ _).mp
        (general_interconnection_weak_isNonexpansiveWith hwp hα hsec hdiss hglob) |>.2
        (net.encodeState x₁) (net.encodeState x₂)
  refine hle.lt_of_ne fun heq ↦ hne ?_
  obtain ⟨hu, hy, hz, hw, -, -⟩ :=
    general_interconnection_weak_signals_eq_of_quadForm_eq hwp hα hsec hdiss hglob heq
  rw [hu, hy, hz, hw]

private theorem eq_of_traj_quadForm_const (hwp : net.IsWellPosed)
    (hdet : ∀ i, Matrix.IsDetectable (net.agents i).plant.A (net.agents i).plant.Copt)
    (hα : ∀ i, 0 < α i) (hsec : ∀ i, HasStrictSectorBound (net.agents i).oracle (Sφ i))
    (hdiss : ∀ i, (net.agents i).plant.IsQuadIncDissipativeLocal 1 (P i) (α i)
      (Sφ i) (Q i) (S i) (R i)) (hglob : (-globalInterconnectionLMI net Q S R).PosDef)
    {x₁ x₂ : ∀ i, Fin (n i) → ℝ}
    (hconst : ∀ k : ℕ, ∑ i, (P i).toQuadraticForm' (net.traj x₁ k i - net.traj x₂ k i) =
      ∑ i, (P i).toQuadraticForm' (x₁ i - x₂ i)) : x₁ = x₂ := by
  have hP : ∀ i, (P i).PosDef :=
    fun i ↦ ((LtiPlant.isQuadIncDissipativeLocal_iff_step _).mp (hdiss i)).1
  have hsig (k : ℕ) := general_interconnection_weak_signals_eq_of_quadForm_eq hwp hα hsec hdiss
    hglob (x₁ := net.traj x₁ k) (x₂ := net.traj x₂ k)
    (by simp only [← CoupledNetwork.traj_succ, hconst])
  have hpow : ∀ (k : ℕ) (i : ι),
      net.traj x₁ k i - net.traj x₂ k i = ((net.agents i).plant.A ^ k) *ᵥ (x₁ i - x₂ i) := by
    intro k; induction k with
    | zero => intro i; simp
    | succ k ih =>
      intro i; rw [CoupledNetwork.traj_succ, CoupledNetwork.traj_succ, (hsig k).2.2.2.2.1 i,
        ih i, Matrix.mulVec_mulVec, ← pow_succ']
  have htend_sub : Tendsto (fun k : ℕ ↦ net.traj x₁ k - net.traj x₂ k) atTop (𝓝 0) :=
    tendsto_pi_nhds.mpr fun i ↦ by
      simp only [Pi.sub_apply, Pi.zero_apply, hpow]
      exact tendsto_zero_of_isDetectable_of_mul_pow_mulVec_eq_zero (hdet i)
        (fun k ↦ by rw [← hpow k i]; exact (hsig k).2.2.2.2.2 i)
  have hV_cont : Continuous (fun u : ∀ i, Fin (n i) → ℝ ↦ ∑ i, (P i).toQuadraticForm' (u i)) := by
    rw [show (fun u : ∀ i, Fin (n i) → ℝ ↦ ∑ i, (P i).toQuadraticForm' (u i)) =
      fun u ↦ (net.globalMetricMatrix P).toQuadraticForm' (net.encodeState u) from
        funext fun u ↦ (net.quadForm_globalMetricMatrix_encodeState P u).symm]
    exact (QuadraticForm.continuous (net.globalMetricMatrix P).toQuadraticForm').comp
      net.continuous_encodeState
  have htend_V : Tendsto
      (fun k : ℕ ↦ ∑ i, (P i).toQuadraticForm' (net.traj x₁ k i - net.traj x₂ k i))
      atTop (𝓝 0) := by
    simpa only [Function.comp_def, Pi.sub_apply, Pi.zero_apply, QuadraticMap.map_zero,
      Finset.sum_const_zero] using (hV_cont.tendsto 0).comp htend_sub
  simp only [hconst] at htend_V
  have hall0 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦
    (hP i).toQuadraticForm'.nonneg (x₁ i - x₂ i)).mp (tendsto_const_nhds_iff.mp htend_V)
  ext i a; exact sub_eq_zero.mp (congr_fun
    ((hP i).toQuadraticForm'.anisotropic.eq_zero_iff.mp (hall0 i (Finset.mem_univ i))) a)

/-- Weak / sublinear network interconnection theorem via centered discrete LaSalle invariance. -/
theorem general_interconnection_weak (hwp : net.IsWellPosed)
    (hdet : ∀ i, Matrix.IsDetectable (net.agents i).plant.A (net.agents i).plant.Copt)
    (hα : ∀ i, 0 < α i) (hsec : ∀ i, HasStrictSectorBound (net.agents i).oracle (Sφ i))
    (hdiss : ∀ i, (net.agents i).plant.IsQuadIncDissipativeLocal 1 (P i) (α i)
      (Sφ i) (Q i) (S i) (R i)) (hglob : (-globalInterconnectionLMI net Q S R).PosDef)
    (hxStar : ∃ xStar, net.IsFixedPoint xStar) : IsNonexpansive net.encodedStepMap ∧
      (∀ x₁₀ x₂₀, Tendsto (fun k : ℕ ↦ net.traj x₁₀ k - net.traj x₂₀ k) atTop (𝓝 0)) ∧
      ∃! xStar, net.IsFixedPoint xStar ∧
        ∀ x₀, Tendsto (fun k ↦ net.traj x₀ k) atTop (𝓝 xStar) := by
  have hneWith := general_interconnection_weak_isNonexpansiveWith hwp hα hsec hdiss hglob
  obtain ⟨hPglob, hne_all⟩ := (isNonexpansiveWith_iff_forall _ _).mp hneWith
  have hcontF : Continuous net.encodedStepMap := continuous_of_isNonexpansiveWith hneWith
  obtain ⟨xStar, hfix⟩ := hxStar; let zStar := net.encodeState xStar
  have hzfix : net.encodedStepMap zStar = zStar :=
    (net.encodedStepMap_encodeState_eq_iff xStar).mpr hfix
  have hattr : ∀ x₀, Tendsto (fun k : ℕ ↦ net.traj x₀ k) atTop (𝓝 xStar) := fun x₀ ↦ by
    let z₀ := net.encodeState x₀
    let V : (Fin net.stateDim → ℝ) → ℝ :=
      fun z ↦ (net.globalMetricMatrix P).toQuadraticForm' (z - zStar)
    let K : Set (Fin net.stateDim → ℝ) := {z | V z ≤ V z₀}
    have hV_dec : ∀ z ∈ K, V (net.encodedStepMap z) ≤ V z := fun z _ ↦ by
      simpa only [V, hzfix] using hne_all z zStar
    have hinv_sub : {z ∈ K | ∀ k : ℕ, V ((net.encodedStepMap^[k]) z) = V z} ⊆ {zStar} := by
      rintro z ⟨-, hzV⟩; rw [Set.mem_singleton_iff]; let x := net.encodeState.symm z
      have hconst : ∀ k : ℕ, ∑ i, (P i).toQuadraticForm' (net.traj x k i - net.traj xStar k i) =
          ∑ i, (P i).toQuadraticForm' (x i - xStar i) := fun k ↦ by
        have hk := hzV k; dsimp only [V, zStar] at hk
        rw [(net.encodeState.apply_symm_apply z).symm,
          CoupledNetwork.iterate_encodedStepMap_encodeState] at hk
        rw [net.traj_of_isFixedPoint hfix k]
        simpa only [← map_sub, CoupledNetwork.quadForm_globalMetricMatrix_encodeState,
          Pi.sub_apply] using hk
      calc z = net.encodeState x := (net.encodeState.apply_symm_apply z).symm
        _ = zStar := by rw [eq_of_traj_quadForm_const hwp hdet hα hsec hdiss hglob hconst]
    have hlim_z : Tendsto (fun k : ℕ ↦ (net.encodedStepMap^[k]) z₀) atTop (𝓝 zStar) :=
      Dynamics.discreteLaSalle_tendsto_of_invariantSet_subset_singleton
        (isCompact_toQuadraticForm'_sublevel hPglob zStar (V z₀))
        (fun z hz ↦ (hV_dec z hz).trans hz) hcontF.continuousOn
        ((QuadraticForm.continuous (net.globalMetricMatrix P).toQuadraticForm').comp
          (continuous_id.sub continuous_const)).continuousOn
        hV_dec (le_rfl : V z₀ ≤ V z₀) hinv_sub
    exact net.tendsto_encodeState_iff.mp
      (by simpa only [z₀, zStar, CoupledNetwork.iterate_encodedStepMap_encodeState] using hlim_z)
  refine ⟨(isNonexpansive_iff _).mpr ⟨_, hneWith⟩,
    fun x₁₀ x₂₀ ↦ by simpa only [sub_self] using (hattr x₁₀).sub (hattr x₂₀),
    ⟨xStar, ⟨hfix, hattr⟩, fun y ⟨hyfix, _⟩ ↦ tendsto_nhds_unique
      (by simpa only [net.traj_of_isFixedPoint hyfix] using tendsto_const_nhds) (hattr y)⟩⟩
/-- Semidefinite programming verification pipeline for weak / sublinear network convergence. -/
theorem general_interconnection_weak_of_lmi (hwp : net.IsWellPosed)
    (hdet : ∀ i, Matrix.IsDetectable (net.agents i).plant.A (net.agents i).plant.Copt)
    (hP : ∀ i, (P i).PosDef) (hα : ∀ i, 0 < α i)
    (hsec : ∀ i, HasStrictSectorBound (net.agents i).oracle (Sφ i))
    (hlmi : ∀ i, ((net.agents i).plant.localLMI (P i) 1 (α i)
      (Sφ i) (Q i) (S i) (R i)).PosSemidef)
    (hglob : (-globalInterconnectionLMI net Q S R).PosDef)
    (hxStar : ∃ xStar, net.IsFixedPoint xStar) : IsNonexpansive net.encodedStepMap ∧
      (∀ x₁₀ x₂₀, Tendsto (fun k : ℕ ↦ net.traj x₁₀ k - net.traj x₂₀ k) atTop (𝓝 0)) ∧
      ∃! xStar, net.IsFixedPoint xStar ∧ ∀ x₀, Tendsto (fun k ↦ net.traj x₀ k) atTop (𝓝 xStar) :=
  general_interconnection_weak hwp hdet hα hsec
    (fun i ↦ LtiPlant.isQuadIncDissipativeLocal_of_posSemidef_localLMI _ (hP i)
      ⟨zero_lt_one, le_rfl⟩ (hlmi i)) hglob hxStar
end InterconnectionTheorems
/-! ### Section 5: Concrete Two-Agent Interconnected Exponential Contraction Benchmark -/
section Benchmark
/-- Strongly convex smooth heterogeneous local costs `f₀(x) = (1/2) ‖x‖²` and `f₁(x) = ‖x‖²`
on `EuclideanSpace ℝ (Fin 1)`. -/
def twoAgentBenchCost (i : Fin 2) (x : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  ((if i = 0 then (1 : ℝ) else 2) / 2) * ‖x‖ ^ 2
theorem twoAgentBenchCost_def : twoAgentBenchCost = fun i (x : EuclideanSpace ℝ (Fin 1)) ↦
    ((if i = 0 then (1 : ℝ) else 2) / 2) * ‖x‖ ^ 2 := by rfl
@[simp, grind =] theorem twoAgentBenchCost_apply (i : Fin 2) (x : EuclideanSpace ℝ (Fin 1)) :
    twoAgentBenchCost i x = ((if i = 0 then (1 : ℝ) else 2) / 2) * ‖x‖ ^ 2 := by rfl
/-- Gradient field `g₀(x) = x`, `g₁(x) = 2x` of `twoAgentBenchCost`. -/
def twoAgentBenchGrad (i : Fin 2) (x : EuclideanSpace ℝ (Fin 1)) : EuclideanSpace ℝ (Fin 1) :=
  (if i = 0 then (1 : ℝ) else 2) • x
theorem twoAgentBenchGrad_def : twoAgentBenchGrad = fun i (x : EuclideanSpace ℝ (Fin 1)) ↦
    (if i = 0 then (1 : ℝ) else 2) • x := by rfl
@[simp, grind =] theorem twoAgentBenchGrad_apply (i : Fin 2) (x : EuclideanSpace ℝ (Fin 1)) :
    twoAgentBenchGrad i x = (if i = 0 then (1 : ℝ) else 2) • x := by rfl
/-- Coupled `N = 2` DGD network over `twoAgentLaplacian` with `ρ = 1 / 4` and `η = 1 / 4`. -/
def twoAgentInterconnBenchNet :
    CoupledNetwork (Fin 2) (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1) :=
  dgdHomogNetwork twoAgentLaplacian 1 (1 / 4) (1 / 4)
    (fun i z ↦ WithLp.ofLp (twoAgentBenchGrad i (WithLp.toLp 2 z)))
theorem twoAgentInterconnBenchNet_def :
    twoAgentInterconnBenchNet = dgdHomogNetwork twoAgentLaplacian 1 (1 / 4) (1 / 4)
      (fun i z ↦ WithLp.ofLp (twoAgentBenchGrad i (WithLp.toLp 2 z))) := by rfl
@[simp, grind =] theorem twoAgentInterconnBenchNet_agents (i : Fin 2) :
    twoAgentInterconnBenchNet.agents i = dgdAgent 1 (1 / 4) (1 / 4)
      (fun z ↦ WithLp.ofLp (twoAgentBenchGrad i (WithLp.toLp 2 z))) := by rfl
@[simp, grind =] theorem twoAgentInterconnBenchNet_M :
    twoAgentInterconnBenchNet.M = dgdCouplingMatrix twoAgentLaplacian 1 := by rfl
private theorem twoAgentBenchCost_strongConvex_and_smooth (i : Fin 2) :
    StrongConvexOn Set.univ 1 (twoAgentBenchCost i) ∧
      TauCeti.HasLipschitzGrad 2 (twoAgentBenchCost i) (twoAgentBenchGrad i) := by
  fin_cases i <;> dsimp
  · obtain ⟨hsc, hsm, -⟩ := TauCeti.exists_nontrivial_nesterov_and_gradStep_eq
      (E := EuclideanSpace ℝ (Fin 1)) zero_lt_one
    have hc0 : twoAgentBenchCost 0 = fun x ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2 := by ext x; simp
    have hg0 : twoAgentBenchGrad 0 = fun x ↦ (1 : ℝ) • x := by ext x; simp
    rw [hc0, hg0]; exact ⟨hsc, hsm.mono (by norm_num)⟩
  · obtain ⟨hsc, hsm, -⟩ := TauCeti.exists_nontrivial_nesterov_and_gradStep_eq
      (E := EuclideanSpace ℝ (Fin 1)) (by norm_num : (0 : ℝ) < 2)
    have hc1 : twoAgentBenchCost 1 = fun x ↦ (2 / 2 : ℝ) * ‖x‖ ^ 2 := by ext x; simp
    have hg1 : twoAgentBenchGrad 1 = fun x ↦ (2 : ℝ) • x := by ext x; simp
    rw [hc1, hg1]; refine ⟨⟨convex_univ, fun x hx y hy a b ha hb hab ↦
      (hsc.2 hx hy ha hb hab).trans (sub_le_sub_left
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg _))
          (mul_nonneg ha hb)) _)⟩, hsm⟩
/-- Concrete non-degenerate `N = 2` coupled network benchmark instantiating
`general_static_interconnection_of_lmi` at rate `γ = 3 / 4 ∈ (0, 1)`. -/
theorem twoAgentInterconnBenchNet_expContractive :
    let P : Fin 2 → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 1; let α : Fin 2 → ℝ := fun _ ↦ 1 / 12
    let Sφ : Fin 2 → Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ :=
      fun _ ↦ sectorNesterovMatrix 1 1 2
    let Q : Fin 2 → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 0
    let S : Fin 2 → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ (-1 / 4 : ℝ) • 1
    let R : Fin 2 → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ (3 / 16 : ℝ) • 1
    twoAgentInterconnBenchNet.IsWellPosed ∧ twoAgentInterconnBenchNet.M ≠ 0 ∧
      (∀ i, StrongConvexOn Set.univ 1 (twoAgentBenchCost i) ∧
        TauCeti.HasLipschitzGrad 2 (twoAgentBenchCost i) (twoAgentBenchGrad i)) ∧
      (∀ i, HasSectorBound (twoAgentInterconnBenchNet.agents i).oracle (Sφ i)) ∧
      (∀ i, ((twoAgentInterconnBenchNet.agents i).plant.localLMI (P i) (3 / 4) (α i)
        (Sφ i) (Q i) (S i) (R i)).PosSemidef) ∧
      (-globalInterconnectionLMI twoAgentInterconnBenchNet Q S R).PosSemidef ∧
      IsExpContractiveWith twoAgentInterconnBenchNet.encodedStepMap
        (twoAgentInterconnBenchNet.globalMetricMatrix P) (3 / 4) ∧
      IsExponentiallyContractive twoAgentInterconnBenchNet.encodedStepMap (3 / 4) ∧
      ∃! xStar, twoAgentInterconnBenchNet.IsFixedPoint xStar := by
  intro P α Sφ Q S R
  have hwp : twoAgentInterconnBenchNet.IsWellPosed := by
    rw [twoAgentInterconnBenchNet_def, dgdHomogNetwork_def]
    exact dgdNetwork_isWellPosed twoAgentLaplacian 1 _ _ _
  have hM_ne : twoAgentInterconnBenchNet.M ≠ 0 := fun h0 ↦ by
    have hent := congr_fun (congr_fun h0 ⟨0, 0⟩) ⟨1, 0⟩
    simp [twoAgentInterconnBenchNet_M, dgdCouplingMatrix_apply, twoAgentLaplacian_apply] at hent
  have hcs := twoAgentBenchCost_strongConvex_and_smooth
  have hsec : ∀ i, HasSectorBound (twoAgentInterconnBenchNet.agents i).oracle (Sφ i) := fun i ↦ by
    rw [twoAgentInterconnBenchNet_agents, dgdAgent_oracle]
    exact hasSectorBound_nesterov_of_strongConvexOn_of_hasLipschitzGrad
      zero_lt_one (by norm_num) (hcs i).1 (hcs i).2
  have hQsymm : ∀ i, (Q i).IsSymm := fun _ ↦ by simp [Q]
  have hRsymm : ∀ i, (R i).IsSymm := fun _ ↦ by ext a b; fin_cases a; fin_cases b; rfl
  have hlmi : ∀ i, ((twoAgentInterconnBenchNet.agents i).plant.localLMI (P i) (3 / 4) (α i)
      (Sφ i) (Q i) (S i) (R i)).PosSemidef := fun i ↦ by
    rw [← LtiPlant.isQuadIncDissipativeLocal_iff_posSemidef_localLMI _ Matrix.PosDef.one
      ⟨by norm_num, by norm_num⟩ (α i) (S i) (sectorNesterovMatrix_isSymm 1 1 2)
      (hQsymm i) (hRsymm i), LtiPlant.isQuadIncDissipativeLocal_iff,
      isQuadIncDissipative_iff_forall_dotProduct _ _ _ _ _ _ _ _ _ Matrix.PosDef.one
        ⟨by norm_num, by norm_num⟩]; intro v
    have hv : v = Sum.elim (v ∘ Sum.inl) (Sum.elim (v ∘ Sum.inr ∘ Sum.inl)
        (v ∘ Sum.inr ∘ Sum.inr)) := by ext s; rcases s with s | (s | s) <;> rfl
    rw [hv, dotProduct_localDissipationLMI_mulVec, twoAgentInterconnBenchNet_agents,
      dgdAgent_plant]
    set dx := v (Sum.inl 0); set du := v (Sum.inr (Sum.inl 0)); set dw := v (Sum.inr (Sum.inr 0))
    refine le_of_le_of_eq (b := (1 / 12 : ℝ) * dx ^ 2 +
      (1 / 8 : ℝ) * (du - (1 / 2 : ℝ) * dw) ^ 2 + (7 / 96 : ℝ) * dw ^ 2) (by positivity) ?_
    rw [localSupplyRate_eq]; simp only [sectorSupply_sectorNesterovMatrix]
    simp [Matrix.toQuadraticForm'_apply, ltiStep_apply, ltiOut_apply, dotProduct, mulVec, α, Q, S,
      R]; ring
  have hglob : (-globalInterconnectionLMI twoAgentInterconnBenchNet Q S R).PosSemidef := by
    have hsymm := (Matrix.isHermitian_iff_isSymm.mpr
      (globalInterconnectionLMI_isSymm twoAgentInterconnBenchNet S hQsymm hRsymm)).neg
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]; refine ⟨hsymm, fun v ↦ ?_⟩
    rw [star_trivial, Matrix.neg_mulVec, dotProduct_neg, ← flattenVec_unflattenVec v,
      ← sum_qsr_coupleMulVec_eq_globalInterconnectionLMI]
    set y₀ := v ⟨0, 0⟩; set y₁ := v ⟨1, 0⟩
    refine le_of_le_of_eq (b := (1 / 8 : ℝ) * (y₀ - y₁) ^ 2) (by positivity) ?_
    simp [Fin.sum_univ_two, CoupledNetwork.coupleMulVec_apply, twoAgentInterconnBenchNet_M,
      Matrix.mulVec, dotProduct, Fintype.sum_sigma, dgdCouplingMatrix_apply,
      twoAgentLaplacian_apply, Q, S, R]; ring
  have hmain := general_static_interconnection_of_lmi hwp ⟨by norm_num, by norm_num⟩
    (fun _ ↦ Matrix.PosDef.one) (fun _ ↦ by norm_num) hsec hlmi hglob
  exact ⟨hwp, hM_ne, hcs, hsec, hlmi, hglob, hmain.1, hmain.2.1, hmain.2.2.1⟩
end Benchmark

end Papers.arxiv_2510_27645

end
end
