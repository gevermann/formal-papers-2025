module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Anika Beckers and Niklas Kolbe,
"The Lax--Friedrichs method in one-dimensional hemodynamics", arXiv:2501.16115 (v1),
https://arxiv.org/abs/2501.16115 (DOI: 10.1080/10255842.2025.2532027). Original paper
copyright (c) 2025 Anika Beckers and Niklas Kolbe, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5
of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Papers.arxiv_2501_16115.RelaxationScheme

/-!
# Vascular Network Coupling, Relaxation Consistency, Solver Reduction, and Physiological Benchmarks

Formalization of vascular junction coupling conditions for one-dimensional blood flow in Jin--Xin
relaxation form, algebraic solver reduction for one-to-one vessel interfaces, discrete coupling
error diagnostics and experimental order of convergence, and joint intended-domain verification on
physiological human aorta benchmarks.

## Main declarations

- **One-to-one coupling & consistency**: `IsOneToOneCoupling`, `IsOneToOneRelaxationFluxCoupling`,
  `couplingFlowFluxBracket_eq`, `inv_mul_couplingFlowFluxBracket_eq`,
  `isOneToOneRelaxationFluxCoupling_flowFlux_iff`,
  `isOneToOneRelaxationFluxCoupling_iff_isOneToOneCoupling`, `IsOneToOneVelocityCoupling`,
  `velocityFlux_eq_iff_oneToOneVelocityCoupling_conservation`,
  `isOneToOneVelocityCoupling_velocityFlux_iff_eq`,
  `relaxationNumFlux_fst_eq_of_isOneToOneRelaxationFluxCoupling`,
  `oneToOneCoupling_wellBalanced_identical`, `oneToOneCoupling_wellBalanced_discontinuous_rest`,
  `exists_pos_flow_isOneToOneCoupling`.
- **One-to-two bifurcation coupling & consistency**: `IsOneToTwoCoupling`,
  `IsOneToTwoCouplingPrinted`, `IsOneToTwoRelaxationFluxCoupling`,
  `relaxationNumFlux_fst_eq_add_of_isOneToTwoRelaxationFluxCoupling`,
  `isOneToTwoRelaxationFluxCoupling_flowFlux_iff`,
  `isOneToTwoRelaxationFluxCoupling_iff_isOneToTwoCoupling`,
  `not_isOneToTwoCouplingPrinted_of_asymmetric_rest`,
  `oneToTwoCouplingPrinted_physiological_counterexample`.
- **Solver reduction**: `IsCouplingVAmod`, `IsCouplingVQmod`,
  `isOneToOneRelaxationFluxCoupling_trace_iff_mod`, `couplingElimAreaLeft`,
  `couplingElimAreaLeftPrinted`, `isCouplingVAmod_iff_eq_couplingElimAreaLeft`,
  `couplingElimAreaLeftPrinted_discontinuous_rest_ne`,
  `couplingElimAreaLeftPrinted_aorta_counterexample`, `couplingQuadLHS`,
  `isCouplingVQmod_one_iff_couplingQuadLHS_eq_zero`,
  `isOneToOneRelaxationFluxCoupling_one_trace_iff_quad`, `couplingLinearFlowRoot`,
  `couplingQuadLHS_eq_zero_iff_eq_couplingLinearFlowRoot`, `couplingQuadDiscriminant`,
  `couplingQuadFlowRootPlus`, `couplingQuadFlowRootMinus`,
  `couplingQuadLHS_eq_mul_sq_sub_discriminant`,
  `couplingQuadLHS_eq_zero_iff_eq_couplingQuadFlowRoot`,
  `couplingQuadLHS_ne_zero_of_discriminant_neg`.
- **Coupling errors, EOC & aorta benchmarks**: `couplingErrorFlow`, `couplingErrorPressure`,
  `couplingErrors_eq_zero_iff_isOneToOneCoupling`, `experimentalOrderOfConvergence`,
  `experimentalOrderOfConvergence_pow_two`, `aortaAreaRef`, `aortaWallThickness`,
  `aortaPoissonRatio`, `aortaYoungModulus`, `aortaDensity`, `aortaBeta`, `aortaDx`,
  `aortaViscoelasticGamma`, `aortaViscoelasticGamma_coeff_eq_sixty`,
  `aortaWaveSpeedPlus_subcharacteristic`, `aortaBenchmark_joint_intended_domain`.

## Source correspondence

Formalizes Section 5 (`\label{sec:cpl}`, lines 342--402), Section 6 (`\label{sec:exp}`,
lines 404--534), and Appendix B (`\label{sec:algo}`, lines 567--605) of Beckers and Kolbe,
*The Lax--Friedrichs method in one-dimensional hemodynamics* (`arXiv:2501.16115v1`):
- Section 5.1 (`\label{eq:contQ}`, `\label{eq:contpt}`, `\label{eq:VA}`, `\label{eq:VQ}`):
  `IsOneToOneCoupling`, `IsOneToOneRelaxationFluxCoupling`, `IsOneToOneVelocityCoupling`.
- Section 5.2 (`\label{eq:flowconservation}`, `\label{eq:VA12}`, `\label{eq:VQ121}`,
  `\label{eq:VQ122}`): `IsOneToTwoCoupling`, `IsOneToTwoCouplingPrinted`,
  `IsOneToTwoRelaxationFluxCoupling`.
- Appendix B (`\label{eq:VAmod}`, `\label{eq:VQmod}`, eq. (40), `\label{eq:Q}`): `IsCouplingVAmod`,
  `IsCouplingVQmod`, `couplingElimAreaLeft`, `couplingElimAreaLeftPrinted`, `couplingQuadLHS`,
  `couplingLinearFlowRoot`, `couplingQuadDiscriminant`, `couplingQuadFlowRootPlus`,
  `couplingQuadFlowRootMinus`.
- Section 6 (Footnote 3 line 443, `\label{eq:couplingerrors}` line 513): `couplingErrorFlow`,
  `couplingErrorPressure`, `experimentalOrderOfConvergence`, and `aorta*` benchmark theorems.

-/

@[expose] public section

namespace Papers.arxiv_2501_16115.Hemodynamics

open NumericalAnalysis.FiniteVolume

/-! ### 1. One-to-One Vascular Coupling, Relaxation Consistency, and Well-Balancedness -/

/-- Physical one-to-one vascular coupling imposing continuity of volumetric flow rate and
generalized total pressure (`P_ext = 0`) between vessels `(β1, A01)` and `(β2, A02)`. -/
def IsOneToOneCoupling (α ρ β1 A01 β2 A02 : ℝ) (UR UL : ℝ × ℝ) : Prop :=
  UR.2 = UL.2 ∧ generalizedTotalPressure α ρ 0 β1 A01 UR = generalizedTotalPressure α ρ 0 β2 A02 UL
theorem isOneToOneCoupling_def (α ρ β1 A01 β2 A02 : ℝ) (UR UL : ℝ × ℝ) :
    IsOneToOneCoupling α ρ β1 A01 β2 A02 UR UL ↔ UR.2 = UL.2 ∧
      generalizedTotalPressure α ρ 0 β1 A01 UR = generalizedTotalPressure α ρ 0 β2 A02 UL := Iff.rfl
@[simp, grind =] theorem isOneToOneCoupling_iff (α ρ β1 A01 β2 A02 : ℝ) (UR UL : ℝ × ℝ) :
    IsOneToOneCoupling α ρ β1 A01 β2 A02 UR UL ↔ UR.2 = UL.2 ∧
      generalizedTotalPressure α ρ 0 β1 A01 UR = generalizedTotalPressure α ρ 0 β2 A02 UL := Iff.rfl
/-- Symmetry of `IsOneToOneCoupling` under swapping the coupled vessel parameters and states. -/
theorem IsOneToOneCoupling.symm {α ρ β1 A01 β2 A02 : ℝ} {UR UL : ℝ × ℝ}
    (h : IsOneToOneCoupling α ρ β1 A01 β2 A02 UR UL) :
    IsOneToOneCoupling α ρ β2 A02 β1 A01 UL UR := ⟨h.1.symm, h.2.symm⟩
/-- Reflexivity of `IsOneToOneCoupling` on identical vessel parameters `(β, A₀)` and state `U`. -/
theorem isOneToOneCoupling_self (α ρ β A₀ : ℝ) (U : ℝ × ℝ) :
    IsOneToOneCoupling α ρ β A₀ β A₀ U U := ⟨rfl, rfl⟩
/-- Reference zero-flow states `(A01, 0)` and `(A02, 0)` satisfy `IsOneToOneCoupling`. -/
theorem isOneToOneCoupling_reference_zero (α ρ β1 A01 β2 A02 : ℝ) :
    IsOneToOneCoupling α ρ β1 A01 β2 A02 (A01, 0) (A02, 0) := by
  simp [isOneToOneCoupling_iff, vascularPressure_self]

/-- Jin--Xin relaxation auxiliary flux coupling across a one-to-one vascular interface. -/
def IsOneToOneRelaxationFluxCoupling (α ρ β1 A01 β2 A02 : ℝ) (UR VR UL VL : ℝ × ℝ) : Prop :=
  VR.1 = VL.1 ∧
    UR.1⁻¹ * (VR.2 - (α / 2) * UR.2 ^ 2 / UR.1 + ρ⁻¹ * pressurePrimitive 0 β1 A01 UR.1) =
      UL.1⁻¹ * (VL.2 - (α / 2) * UL.2 ^ 2 / UL.1 + ρ⁻¹ * pressurePrimitive 0 β2 A02 UL.1)
theorem isOneToOneRelaxationFluxCoupling_def (α ρ β1 A01 β2 A02 : ℝ) (UR VR UL VL : ℝ × ℝ) :
    IsOneToOneRelaxationFluxCoupling α ρ β1 A01 β2 A02 UR VR UL VL ↔ VR.1 = VL.1 ∧
      UR.1⁻¹ * (VR.2 - (α / 2) * UR.2 ^ 2 / UR.1 + ρ⁻¹ * pressurePrimitive 0 β1 A01 UR.1) =
        UL.1⁻¹ * (VL.2 - (α / 2) * UL.2 ^ 2 / UL.1 +
          ρ⁻¹ * pressurePrimitive 0 β2 A02 UL.1) := Iff.rfl
@[simp, grind =] theorem isOneToOneRelaxationFluxCoupling_iff (α ρ β1 A01 β2 A02 : ℝ)
    (UR VR UL VL : ℝ × ℝ) :
    IsOneToOneRelaxationFluxCoupling α ρ β1 A01 β2 A02 UR VR UL VL ↔ VR.1 = VL.1 ∧
      UR.1⁻¹ * (VR.2 - (α / 2) * UR.2 ^ 2 / UR.1 + ρ⁻¹ * pressurePrimitive 0 β1 A01 UR.1) =
        UL.1⁻¹ * (VL.2 - (α / 2) * UL.2 ^ 2 / UL.1 +
          ρ⁻¹ * pressurePrimitive 0 β2 A02 UL.1) := Iff.rfl
/-- Symmetry of `IsOneToOneRelaxationFluxCoupling` under swapping the two coupled vessels. -/
theorem IsOneToOneRelaxationFluxCoupling.symm {α ρ β1 A01 β2 A02 : ℝ} {UR VR UL VL : ℝ × ℝ}
    (h : IsOneToOneRelaxationFluxCoupling α ρ β1 A01 β2 A02 UR VR UL VL) :
    IsOneToOneRelaxationFluxCoupling α ρ β2 A02 β1 A01 UL VL UR VR := ⟨h.1.symm, h.2.symm⟩
/-- Reflexivity of `IsOneToOneRelaxationFluxCoupling` on identical parameters and states. -/
theorem isOneToOneRelaxationFluxCoupling_self (α ρ β A₀ : ℝ) (U V : ℝ × ℝ) :
    IsOneToOneRelaxationFluxCoupling α ρ β A₀ β A₀ U V U V := ⟨rfl, rfl⟩
/-- Reference rest states `(A01, 0)`, `(A02, 0)` with zero fluxes satisfy relaxation coupling. -/
theorem isOneToOneRelaxationFluxCoupling_reference_zero (α ρ β1 A01 β2 A02 : ℝ) :
    IsOneToOneRelaxationFluxCoupling α ρ β1 A01 β2 A02 (A01, 0) (0, 0) (A02, 0) (0, 0) := by
  simp [isOneToOneRelaxationFluxCoupling_iff, pressurePrimitive_self]

/-- Equilibrium momentum coupling bracket identity (`ρ ≠ 0`, `U.1 ≠ 0`). -/
theorem couplingFlowFluxBracket_eq {α ρ β A₀ : ℝ} {U : ℝ × ℝ} (hρ : ρ ≠ 0) (hU : U.1 ≠ 0) :
    (flowFlux α ρ 0 β A₀ U).2 - (α / 2) * U.2 ^ 2 / U.1 + ρ⁻¹ * pressurePrimitive 0 β A₀ U.1 =
      U.1 * ρ⁻¹ * generalizedTotalPressure α ρ 0 β A₀ U := by
  rw [flowFlux_snd, generalizedTotalPressure_def]; field_simp; ring
/-- Area-normalized equilibrium momentum coupling bracket identity (`ρ ≠ 0`, `U.1 ≠ 0`). -/
theorem inv_mul_couplingFlowFluxBracket_eq {α ρ β A₀ : ℝ} {U : ℝ × ℝ} (hρ : ρ ≠ 0) (hU : U.1 ≠ 0) :
    U.1⁻¹ * ((flowFlux α ρ 0 β A₀ U).2 - (α / 2) * U.2 ^ 2 / U.1 +
        ρ⁻¹ * pressurePrimitive 0 β A₀ U.1) = ρ⁻¹ * generalizedTotalPressure α ρ 0 β A₀ U := by
  rw [couplingFlowFluxBracket_eq hρ hU]; field_simp

/-- Exact relaxation-limit consistency for one-to-one coupling at local equilibrium `V = flowFlux U`
(`0 < ρ`, `0 < UR.1`, `0 < UL.1`). -/
theorem isOneToOneRelaxationFluxCoupling_flowFlux_iff {α ρ β1 A01 β2 A02 : ℝ}
    {UR UL : ℝ × ℝ} (hρ : 0 < ρ) (hUR : 0 < UR.1) (hUL : 0 < UL.1) :
    IsOneToOneRelaxationFluxCoupling α ρ β1 A01 β2 A02
        UR (flowFlux α ρ 0 β1 A01 UR) UL (flowFlux α ρ 0 β2 A02 UL) ↔
      IsOneToOneCoupling α ρ β1 A01 β2 A02 UR UL := by
  rw [isOneToOneRelaxationFluxCoupling_iff, isOneToOneCoupling_iff, flowFlux_fst, flowFlux_fst,
    inv_mul_couplingFlowFluxBracket_eq hρ.ne' hUR.ne',
    inv_mul_couplingFlowFluxBracket_eq hρ.ne' hUL.ne', mul_right_inj' (inv_ne_zero hρ.ne')]
/-- Exact relaxation-limit consistency for one-to-one coupling with explicit `VR` and `VL`
hypotheses (`0 < ρ`, `0 < UR.1`, `0 < UL.1`). -/
theorem isOneToOneRelaxationFluxCoupling_iff_isOneToOneCoupling {α ρ β1 A01 β2 A02 : ℝ}
    {UR VR UL VL : ℝ × ℝ} (hρ : 0 < ρ) (hUR : 0 < UR.1) (hUL : 0 < UL.1)
    (hVR : VR = flowFlux α ρ 0 β1 A01 UR) (hVL : VL = flowFlux α ρ 0 β2 A02 UL) :
    IsOneToOneRelaxationFluxCoupling α ρ β1 A01 β2 A02 UR VR UL VL ↔
      IsOneToOneCoupling α ρ β1 A01 β2 A02 UR UL := by
  subst hVR hVL; exact isOneToOneRelaxationFluxCoupling_flowFlux_iff hρ hUR hUL

/-- Full one-to-one relaxation coupling system in `(A, u)` velocity variables (`α = 1`). -/
def IsOneToOneVelocityCoupling (ρ β1 A01 β2 A02 : ℝ) (UR VR UL VL : ℝ × ℝ) : Prop :=
  UR.1 * UR.2 = UL.1 * UL.2 ∧
    (ρ / 2) * UR.2 ^ 2 + vascularPressure 0 β1 A01 UR.1 =
      (ρ / 2) * UL.2 ^ 2 + vascularPressure 0 β2 A02 UL.1 ∧ VR.1 = VL.1 ∧ VR.2 = VL.2
theorem isOneToOneVelocityCoupling_def (ρ β1 A01 β2 A02 : ℝ) (UR VR UL VL : ℝ × ℝ) :
    IsOneToOneVelocityCoupling ρ β1 A01 β2 A02 UR VR UL VL ↔ UR.1 * UR.2 = UL.1 * UL.2 ∧
      (ρ / 2) * UR.2 ^ 2 + vascularPressure 0 β1 A01 UR.1 =
        (ρ / 2) * UL.2 ^ 2 + vascularPressure 0 β2 A02 UL.1 ∧ VR.1 = VL.1 ∧ VR.2 = VL.2 := Iff.rfl
@[simp, grind =] theorem isOneToOneVelocityCoupling_iff (ρ β1 A01 β2 A02 : ℝ)
    (UR VR UL VL : ℝ × ℝ) :
    IsOneToOneVelocityCoupling ρ β1 A01 β2 A02 UR VR UL VL ↔ UR.1 * UR.2 = UL.1 * UL.2 ∧
      (ρ / 2) * UR.2 ^ 2 + vascularPressure 0 β1 A01 UR.1 =
        (ρ / 2) * UL.2 ^ 2 + vascularPressure 0 β2 A02 UL.1 ∧ VR.1 = VL.1 ∧ VR.2 = VL.2 := Iff.rfl
/-- Symmetry of `IsOneToOneVelocityCoupling` under swapping the two coupled vessels. -/
theorem IsOneToOneVelocityCoupling.symm {ρ β1 A01 β2 A02 : ℝ} {UR VR UL VL : ℝ × ℝ}
    (h : IsOneToOneVelocityCoupling ρ β1 A01 β2 A02 UR VR UL VL) :
    IsOneToOneVelocityCoupling ρ β2 A02 β1 A01 UL VL UR VR :=
  ⟨h.1.symm, h.2.1.symm, h.2.2.1.symm, h.2.2.2.symm⟩

/-- At velocity-form equilibrium `VR = velocityFlux ρ 0 β1 A01 UR` and
`VL = velocityFlux ρ 0 β2 A02 UL` (`ρ ≠ 0`), `VR = VL` is equivalent to continuity of mass flux
`A u` and total pressure `(ρ / 2) u^2 + p(A)`. -/
theorem velocityFlux_eq_iff_oneToOneVelocityCoupling_conservation {ρ β1 A01 β2 A02 : ℝ}
    {UR VR UL VL : ℝ × ℝ} (hρ : ρ ≠ 0)
    (hVR : VR = velocityFlux ρ 0 β1 A01 UR) (hVL : VL = velocityFlux ρ 0 β2 A02 UL) :
    VR = VL ↔ UR.1 * UR.2 = UL.1 * UL.2 ∧
      (ρ / 2) * UR.2 ^ 2 + vascularPressure 0 β1 A01 UR.1 =
        (ρ / 2) * UL.2 ^ 2 + vascularPressure 0 β2 A02 UL.1 := by
  subst hVR hVL
  rw [Prod.ext_iff, velocityFlux_fst, velocityFlux_fst, velocityFlux_snd, velocityFlux_snd]
  refine and_congr Iff.rfl ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hmul := congrArg (ρ * ·) h; field_simp at hmul; linarith
  · have hdiv := congrArg (· / ρ) h; field_simp at hdiv ⊢; linarith

/-- At velocity-form equilibrium (`ρ ≠ 0`), `IsOneToOneVelocityCoupling` reduces to `VR = VL`. -/
theorem isOneToOneVelocityCoupling_velocityFlux_iff_eq {ρ β1 A01 β2 A02 : ℝ}
    {UR VR UL VL : ℝ × ℝ} (hρ : ρ ≠ 0)
    (hVR : VR = velocityFlux ρ 0 β1 A01 UR) (hVL : VL = velocityFlux ρ 0 β2 A02 UL) :
    IsOneToOneVelocityCoupling ρ β1 A01 β2 A02 UR VR UL VL ↔ VR = VL := by
  rw [isOneToOneVelocityCoupling_iff, ← Prod.ext_iff, ← and_assoc,
    ← velocityFlux_eq_iff_oneToOneVelocityCoupling_conservation hρ hVR hVL, and_self]

/-- Discrete mass-flux conservation across a one-to-one interface under
`IsOneToOneRelaxationFluxCoupling` and both relaxation boundary trace relations. -/
theorem relaxationNumFlux_fst_eq_of_isOneToOneRelaxationFluxCoupling
    {α ρ β1 A01 β2 A02 lam : ℝ} {UN VN UR VR UL VL U1 V1 : ℝ × ℝ}
    (hcpl : IsOneToOneRelaxationFluxCoupling α ρ β1 A01 β2 A02 UR VR UL VL)
    (htraceR : VR - VN = lam • (UN - UR)) (htraceL : VL - V1 = lam • (UL - U1)) :
    (relaxationNumFlux lam UN VN UR VR).1 = (relaxationNumFlux lam UL VL U1 V1).1 := by
  rw [relaxationNumFlux_eq_right_of_sub_eq htraceR,
    relaxationNumFlux_eq_left_of_sub_eq htraceL, hcpl.1]

/-- Transparent-interface well-balancedness on identical vessels `(β, A₀)` when `UN = U1` and
`VN = V1`. -/
theorem oneToOneCoupling_wellBalanced_identical (α ρ β A₀ lam : ℝ)
    {UN VN U1 V1 : ℝ × ℝ} (hU : UN = U1) (hV : VN = V1) :
    IsOneToOneCoupling α ρ β A₀ β A₀ UN UN ∧
      IsOneToOneRelaxationFluxCoupling α ρ β A₀ β A₀ UN VN UN VN ∧
      (VN - VN = lam • (UN - UN) ∧ VN - V1 = lam • (UN - U1)) ∧
      relaxationNumFlux lam UN VN UN VN = VN ∧ relaxationNumFlux lam UN VN U1 V1 = VN := by
  subst hU hV
  exact ⟨isOneToOneCoupling_self α ρ β A₀ UN,
    isOneToOneRelaxationFluxCoupling_self α ρ β A₀ UN VN, ⟨by simp, by simp⟩,
    relaxationNumFlux_self lam UN VN, relaxationNumFlux_self lam UN VN⟩

/-- Discontinuous-vessel rest well-balancedness: for arbitrary `(β1, A01)` and `(β2, A02)` at rest
`UN = (A01, 0)` and `U1 = (A02, 0)`, `UR = (A01, 0)`, `UL = (A02, 0)`, `VR = VL = (0, 0)` satisfies
`IsOneToOneCoupling`, `IsOneToOneRelaxationFluxCoupling`, both trace relations, and zero fluxes. -/
theorem oneToOneCoupling_wellBalanced_discontinuous_rest (α ρ β1 A01 β2 A02 lam : ℝ) :
    let UN : ℝ × ℝ := (A01, 0); let U1 : ℝ × ℝ := (A02, 0); let VR : ℝ × ℝ := (0, 0)
    IsOneToOneCoupling α ρ β1 A01 β2 A02 UN U1 ∧
      IsOneToOneRelaxationFluxCoupling α ρ β1 A01 β2 A02 UN VR U1 VR ∧
      VR - flowFlux α ρ 0 β1 A01 UN = lam • (UN - UN) ∧
      VR - flowFlux α ρ 0 β2 A02 U1 = lam • (U1 - U1) ∧
      relaxationNumFlux lam UN (flowFlux α ρ 0 β1 A01 UN) UN VR = (0, 0) ∧
      relaxationNumFlux lam U1 VR U1 (flowFlux α ρ 0 β2 A02 U1) = (0, 0) := by
  refine ⟨isOneToOneCoupling_reference_zero α ρ β1 A01 β2 A02,
    isOneToOneRelaxationFluxCoupling_reference_zero α ρ β1 A01 β2 A02, ?_, ?_, ?_, ?_⟩ <;>
    simp [flowFlux_reference_zero]

/-- Existence of a strictly positive flowing (`Q > 0`) coupled equilibrium state across any
one-to-one junction with `0 < α`, `0 < ρ`, `0 < A01`, `0 ≤ A02`, and `0 < β2`. -/
theorem exists_pos_flow_isOneToOneCoupling {α ρ : ℝ} (β1 : ℝ) {A01 β2 A02 : ℝ}
    (hα : 0 < α) (hρ : 0 < ρ) (hA01 : 0 < A01) (hA02 : 0 ≤ A02) (hβ2 : 0 < β2) :
    ∃ UR UL : ℝ × ℝ, 0 < UR.1 ∧ 0 < UL.1 ∧ 0 < UR.2 ∧
      IsOneToOneCoupling α ρ β1 A01 β2 A02 UR UL ∧
      IsOneToOneRelaxationFluxCoupling α ρ β1 A01 β2 A02
        UR (flowFlux α ρ 0 β1 A01 UR) UL (flowFlux α ρ 0 β2 A02 UL) := by
  let AR := A01; let AL := A01 + A02 + 1
  have hAL_gt_AR : AR < AL := by dsimp [AR, AL]; linarith
  have hAL_pos : 0 < AL := hA01.trans hAL_gt_AR
  have hp2_pos : 0 < vascularPressure 0 β2 A02 AL := by
    simpa [vascularPressure_self] using
      strictMonoOn_vascularPressure 0 hβ2 A02 hA02 hAL_pos.le (by dsimp [AL]; linarith)
  have hdiff_pos : 0 < 1 / AR ^ 2 - 1 / AL ^ 2 := sub_pos.mpr (one_div_lt_one_div_of_lt
    (sq_pos_of_pos hA01) (pow_lt_pow_left₀ hAL_gt_AR hA01.le two_ne_zero))
  let K := α * (ρ / 2) * (1 / AR ^ 2 - 1 / AL ^ 2); have hK_pos : 0 < K := by positivity
  let Q := √(vascularPressure 0 β2 A02 AL / K)
  have hQ_pos : 0 < Q := Real.sqrt_pos.mpr (div_pos hp2_pos hK_pos)
  have hcpl : IsOneToOneCoupling α ρ β1 A01 β2 A02 (AR, Q) (AL, Q) := by
    rw [isOneToOneCoupling_iff, generalizedTotalPressure_apply, generalizedTotalPressure_apply]
    have hp1 := vascularPressure_self 0 β1 A01; have := hA01.ne'; have := hAL_pos.ne'
    have hcancel : α * (ρ / 2) * (Q / AR) ^ 2 - α * (ρ / 2) * (Q / AL) ^ 2 = K * Q ^ 2 := by
      dsimp [K]; field_simp
    have hKQ : K * Q ^ 2 = vascularPressure 0 β2 A02 AL := by
      rw [Real.sq_sqrt (div_nonneg hp2_pos.le hK_pos.le), mul_div_cancel₀ _ hK_pos.ne']
    exact ⟨rfl, by linarith⟩
  exact ⟨(AR, Q), (AL, Q), hA01, hAL_pos, hQ_pos, hcpl,
    (isOneToOneRelaxationFluxCoupling_flowFlux_iff hρ hA01 hAL_pos).mpr hcpl⟩

/-! ### 2. One-to-Two Bifurcation Coupling, Relaxation Consistency, and Daughter-Vessel Erratum -/

/-- Physical one-to-two vascular bifurcation coupling imposing mass-flow conservation and total
pressure continuity across parent 1 `(β1, A01)` and daughters 2 `(β2, A02)` and 3 `(β3, A03)`. -/
def IsOneToTwoCoupling (α ρ β1 A01 β2 A02 β3 A03 : ℝ) (UR1 UL2 UL3 : ℝ × ℝ) : Prop :=
  UR1.2 = UL2.2 + UL3.2 ∧
    generalizedTotalPressure α ρ 0 β1 A01 UR1 = generalizedTotalPressure α ρ 0 β2 A02 UL2 ∧
    generalizedTotalPressure α ρ 0 β1 A01 UR1 = generalizedTotalPressure α ρ 0 β3 A03 UL3
theorem isOneToTwoCoupling_def (α ρ β1 A01 β2 A02 β3 A03 : ℝ) (UR1 UL2 UL3 : ℝ × ℝ) :
    IsOneToTwoCoupling α ρ β1 A01 β2 A02 β3 A03 UR1 UL2 UL3 ↔ UR1.2 = UL2.2 + UL3.2 ∧
      generalizedTotalPressure α ρ 0 β1 A01 UR1 = generalizedTotalPressure α ρ 0 β2 A02 UL2 ∧
      generalizedTotalPressure α ρ 0 β1 A01 UR1 =
        generalizedTotalPressure α ρ 0 β3 A03 UL3 := Iff.rfl
@[simp, grind =] theorem isOneToTwoCoupling_iff (α ρ β1 A01 β2 A02 β3 A03 : ℝ)
    (UR1 UL2 UL3 : ℝ × ℝ) :
    IsOneToTwoCoupling α ρ β1 A01 β2 A02 β3 A03 UR1 UL2 UL3 ↔ UR1.2 = UL2.2 + UL3.2 ∧
      generalizedTotalPressure α ρ 0 β1 A01 UR1 = generalizedTotalPressure α ρ 0 β2 A02 UL2 ∧
      generalizedTotalPressure α ρ 0 β1 A01 UR1 =
        generalizedTotalPressure α ρ 0 β3 A03 UL3 := Iff.rfl
/-- Symmetry of `IsOneToTwoCoupling` under exchanging the two daughter vessels. -/
theorem IsOneToTwoCoupling.daughter_symm {α ρ β1 A01 β2 A02 β3 A03 : ℝ} {UR1 UL2 UL3 : ℝ × ℝ}
    (h : IsOneToTwoCoupling α ρ β1 A01 β2 A02 β3 A03 UR1 UL2 UL3) :
    IsOneToTwoCoupling α ρ β1 A01 β3 A03 β2 A02 UR1 UL3 UL2 := ⟨by linarith [h.1], h.2.2, h.2.1⟩
/-- Reference zero-flow states `(A01, 0)`, `(A02, 0)`, `(A03, 0)` satisfy `IsOneToTwoCoupling`. -/
theorem isOneToTwoCoupling_reference_zero (α ρ β1 A01 β2 A02 β3 A03 : ℝ) :
    IsOneToTwoCoupling α ρ β1 A01 β2 A02 β3 A03 (A01, 0) (A02, 0) (A03, 0) := by
  simp [isOneToTwoCoupling_iff, vascularPressure_self]

/-- Printed one-to-two bifurcation coupling predicate evaluating daughter vessel 3's pressure with
daughter vessel 2 parameters `(β2, A02)`. -/
def IsOneToTwoCouplingPrinted (α ρ β1 A01 β2 A02 : ℝ) (UR1 UL2 UL3 : ℝ × ℝ) : Prop :=
  UR1.2 = UL2.2 + UL3.2 ∧
    generalizedTotalPressure α ρ 0 β1 A01 UR1 = generalizedTotalPressure α ρ 0 β2 A02 UL2 ∧
    generalizedTotalPressure α ρ 0 β1 A01 UR1 = generalizedTotalPressure α ρ 0 β2 A02 UL3
theorem isOneToTwoCouplingPrinted_def (α ρ β1 A01 β2 A02 : ℝ) (UR1 UL2 UL3 : ℝ × ℝ) :
    IsOneToTwoCouplingPrinted α ρ β1 A01 β2 A02 UR1 UL2 UL3 ↔ UR1.2 = UL2.2 + UL3.2 ∧
      generalizedTotalPressure α ρ 0 β1 A01 UR1 = generalizedTotalPressure α ρ 0 β2 A02 UL2 ∧
      generalizedTotalPressure α ρ 0 β1 A01 UR1 =
        generalizedTotalPressure α ρ 0 β2 A02 UL3 := Iff.rfl
@[simp, grind =] theorem isOneToTwoCouplingPrinted_iff (α ρ β1 A01 β2 A02 : ℝ)
    (UR1 UL2 UL3 : ℝ × ℝ) :
    IsOneToTwoCouplingPrinted α ρ β1 A01 β2 A02 UR1 UL2 UL3 ↔ UR1.2 = UL2.2 + UL3.2 ∧
      generalizedTotalPressure α ρ 0 β1 A01 UR1 = generalizedTotalPressure α ρ 0 β2 A02 UL2 ∧
      generalizedTotalPressure α ρ 0 β1 A01 UR1 =
        generalizedTotalPressure α ρ 0 β2 A02 UL3 := Iff.rfl
/-- `IsOneToTwoCouplingPrinted` coincides with `IsOneToTwoCoupling` with identical daughters. -/
theorem isOneToTwoCouplingPrinted_iff_same_daughter (α ρ β1 A01 β2 A02 : ℝ)
    (UR1 UL2 UL3 : ℝ × ℝ) :
    IsOneToTwoCouplingPrinted α ρ β1 A01 β2 A02 UR1 UL2 UL3 ↔
      IsOneToTwoCoupling α ρ β1 A01 β2 A02 β2 A02 UR1 UL2 UL3 := Iff.rfl

/-- Jin--Xin relaxation auxiliary flux coupling conditions at a one-to-two vascular bifurcation. -/
def IsOneToTwoRelaxationFluxCoupling (α ρ β1 A01 β2 A02 β3 A03 : ℝ)
    (UR1 VR1 UL2 VL2 UL3 VL3 : ℝ × ℝ) : Prop :=
  VR1.1 = VL2.1 + VL3.1 ∧
    (UL2.1 / UR1.1) *
        (VR1.2 - (α / 2) * UR1.2 ^ 2 / UR1.1 + ρ⁻¹ * pressurePrimitive 0 β1 A01 UR1.1) =
      VL2.2 - (α / 2) * UL2.2 ^ 2 / UL2.1 + ρ⁻¹ * pressurePrimitive 0 β2 A02 UL2.1 ∧
    (UL3.1 / UR1.1) *
        (VR1.2 - (α / 2) * UR1.2 ^ 2 / UR1.1 + ρ⁻¹ * pressurePrimitive 0 β1 A01 UR1.1) =
      VL3.2 - (α / 2) * UL3.2 ^ 2 / UL3.1 + ρ⁻¹ * pressurePrimitive 0 β3 A03 UL3.1
theorem isOneToTwoRelaxationFluxCoupling_def (α ρ β1 A01 β2 A02 β3 A03 : ℝ)
    (UR1 VR1 UL2 VL2 UL3 VL3 : ℝ × ℝ) :
    IsOneToTwoRelaxationFluxCoupling α ρ β1 A01 β2 A02 β3 A03 UR1 VR1 UL2 VL2 UL3 VL3 ↔
      VR1.1 = VL2.1 + VL3.1 ∧
        (UL2.1 / UR1.1) *
            (VR1.2 - (α / 2) * UR1.2 ^ 2 / UR1.1 + ρ⁻¹ * pressurePrimitive 0 β1 A01 UR1.1) =
          VL2.2 - (α / 2) * UL2.2 ^ 2 / UL2.1 + ρ⁻¹ * pressurePrimitive 0 β2 A02 UL2.1 ∧
        (UL3.1 / UR1.1) *
            (VR1.2 - (α / 2) * UR1.2 ^ 2 / UR1.1 + ρ⁻¹ * pressurePrimitive 0 β1 A01 UR1.1) =
          VL3.2 - (α / 2) * UL3.2 ^ 2 / UL3.1 + ρ⁻¹ * pressurePrimitive 0 β3 A03 UL3.1 := Iff.rfl
@[simp, grind =] theorem isOneToTwoRelaxationFluxCoupling_iff (α ρ β1 A01 β2 A02 β3 A03 : ℝ)
    (UR1 VR1 UL2 VL2 UL3 VL3 : ℝ × ℝ) :
    IsOneToTwoRelaxationFluxCoupling α ρ β1 A01 β2 A02 β3 A03 UR1 VR1 UL2 VL2 UL3 VL3 ↔
      VR1.1 = VL2.1 + VL3.1 ∧
        (UL2.1 / UR1.1) *
            (VR1.2 - (α / 2) * UR1.2 ^ 2 / UR1.1 + ρ⁻¹ * pressurePrimitive 0 β1 A01 UR1.1) =
          VL2.2 - (α / 2) * UL2.2 ^ 2 / UL2.1 + ρ⁻¹ * pressurePrimitive 0 β2 A02 UL2.1 ∧
        (UL3.1 / UR1.1) *
            (VR1.2 - (α / 2) * UR1.2 ^ 2 / UR1.1 + ρ⁻¹ * pressurePrimitive 0 β1 A01 UR1.1) =
          VL3.2 - (α / 2) * UL3.2 ^ 2 / UL3.1 + ρ⁻¹ * pressurePrimitive 0 β3 A03 UL3.1 := Iff.rfl
/-- Symmetry of `IsOneToTwoRelaxationFluxCoupling` under exchanging the two daughter vessels. -/
theorem IsOneToTwoRelaxationFluxCoupling.daughter_symm {α ρ β1 A01 β2 A02 β3 A03 : ℝ}
    {UR1 VR1 UL2 VL2 UL3 VL3 : ℝ × ℝ}
    (h : IsOneToTwoRelaxationFluxCoupling α ρ β1 A01 β2 A02 β3 A03 UR1 VR1 UL2 VL2 UL3 VL3) :
    IsOneToTwoRelaxationFluxCoupling α ρ β1 A01 β3 A03 β2 A02 UR1 VR1 UL3 VL3 UL2 VL2 :=
  ⟨by linarith [h.1], h.2.2, h.2.1⟩
/-- Reference rest states with zero auxiliary fluxes satisfy `IsOneToTwoRelaxationFluxCoupling`. -/
theorem isOneToTwoRelaxationFluxCoupling_reference_zero (α ρ β1 A01 β2 A02 β3 A03 : ℝ) :
    IsOneToTwoRelaxationFluxCoupling α ρ β1 A01 β2 A02 β3 A03
      (A01, 0) (0, 0) (A02, 0) (0, 0) (A03, 0) (0, 0) := by
  simp [isOneToTwoRelaxationFluxCoupling_iff, pressurePrimitive_self]

/-- Discrete mass-flux conservation at a one-to-two bifurcation node under
`IsOneToTwoRelaxationFluxCoupling` and the three boundary trace relations. -/
theorem relaxationNumFlux_fst_eq_add_of_isOneToTwoRelaxationFluxCoupling
    {α ρ β1 A01 β2 A02 β3 A03 lam : ℝ}
    {UN1 VN1 UR1 VR1 UL2 VL2 U12 V12 UL3 VL3 U13 V13 : ℝ × ℝ}
    (hcpl : IsOneToTwoRelaxationFluxCoupling α ρ β1 A01 β2 A02 β3 A03 UR1 VR1 UL2 VL2 UL3 VL3)
    (htrace1 : VR1 - VN1 = lam • (UN1 - UR1)) (htrace2 : VL2 - V12 = lam • (UL2 - U12))
    (htrace3 : VL3 - V13 = lam • (UL3 - U13)) :
    (relaxationNumFlux lam UN1 VN1 UR1 VR1).1 =
      (relaxationNumFlux lam UL2 VL2 U12 V12).1 + (relaxationNumFlux lam UL3 VL3 U13 V13).1 := by
  rw [relaxationNumFlux_eq_right_of_sub_eq htrace1, relaxationNumFlux_eq_left_of_sub_eq htrace2,
    relaxationNumFlux_eq_left_of_sub_eq htrace3, hcpl.1]

/-- Exact relaxation-limit consistency for one-to-two bifurcation coupling at local equilibrium
`V = flowFlux U` (`0 < ρ`, `0 < UR1.1`, `0 < UL2.1`, `0 < UL3.1`). -/
theorem isOneToTwoRelaxationFluxCoupling_flowFlux_iff {α ρ β1 A01 β2 A02 β3 A03 : ℝ}
    {UR1 UL2 UL3 : ℝ × ℝ} (hρ : 0 < ρ) (hUR1 : 0 < UR1.1) (hUL2 : 0 < UL2.1) (hUL3 : 0 < UL3.1) :
    IsOneToTwoRelaxationFluxCoupling α ρ β1 A01 β2 A02 β3 A03
        UR1 (flowFlux α ρ 0 β1 A01 UR1) UL2 (flowFlux α ρ 0 β2 A02 UL2)
        UL3 (flowFlux α ρ 0 β3 A03 UL3) ↔
      IsOneToTwoCoupling α ρ β1 A01 β2 A02 β3 A03 UR1 UL2 UL3 := by
  rw [isOneToTwoRelaxationFluxCoupling_iff, isOneToTwoCoupling_iff, flowFlux_fst, flowFlux_fst,
    flowFlux_fst, couplingFlowFluxBracket_eq hρ.ne' hUR1.ne',
    couplingFlowFluxBracket_eq hρ.ne' hUL2.ne', couplingFlowFluxBracket_eq hρ.ne' hUL3.ne']
  have hUR1_ne : UR1.1 ≠ 0 := hUR1.ne'
  have hdiv : ∀ x : ℝ, (x / UR1.1) * (UR1.1 * ρ⁻¹ * generalizedTotalPressure α ρ 0 β1 A01 UR1) =
      (x * ρ⁻¹) * generalizedTotalPressure α ρ 0 β1 A01 UR1 := fun _ ↦ by field_simp
  rw [hdiv UL2.1, hdiv UL3.1, mul_right_inj' (mul_ne_zero hUL2.ne' (inv_ne_zero hρ.ne')),
    mul_right_inj' (mul_ne_zero hUL3.ne' (inv_ne_zero hρ.ne'))]
/-- Exact relaxation-limit consistency for one-to-two bifurcation coupling with explicit
equilibrium flux hypotheses `VR1 = flowFlux ...`, `VL2 = flowFlux ...`, `VL3 = flowFlux ...`. -/
theorem isOneToTwoRelaxationFluxCoupling_iff_isOneToTwoCoupling
    {α ρ β1 A01 β2 A02 β3 A03 : ℝ} {UR1 VR1 UL2 VL2 UL3 VL3 : ℝ × ℝ}
    (hρ : 0 < ρ) (hUR1 : 0 < UR1.1) (hUL2 : 0 < UL2.1) (hUL3 : 0 < UL3.1)
    (hVR1 : VR1 = flowFlux α ρ 0 β1 A01 UR1) (hVL2 : VL2 = flowFlux α ρ 0 β2 A02 UL2)
    (hVL3 : VL3 = flowFlux α ρ 0 β3 A03 UL3) :
    IsOneToTwoRelaxationFluxCoupling α ρ β1 A01 β2 A02 β3 A03 UR1 VR1 UL2 VL2 UL3 VL3 ↔
      IsOneToTwoCoupling α ρ β1 A01 β2 A02 β3 A03 UR1 UL2 UL3 := by
  subst hVR1 hVL2 hVL3; exact isOneToTwoRelaxationFluxCoupling_flowFlux_iff hρ hUR1 hUL2 hUL3

/-- On any bifurcation at rest `(A01, 0), (A02, 0), (A03, 0)` with `0 ≤ A02`, `0 ≤ A03`,
`A02 ≠ A03`, and `0 < β2`, both `IsOneToTwoCoupling` and `IsOneToTwoRelaxationFluxCoupling` hold
while `IsOneToTwoCouplingPrinted` fails. -/
theorem not_isOneToTwoCouplingPrinted_of_asymmetric_rest
    (α ρ β1 A01 : ℝ) {β2 A02 : ℝ} (β3 : ℝ) {A03 : ℝ}
    (hβ2 : 0 < β2) (hA02 : 0 ≤ A02) (hA03 : 0 ≤ A03) (hne : A02 ≠ A03) :
    IsOneToTwoCoupling α ρ β1 A01 β2 A02 β3 A03 (A01, 0) (A02, 0) (A03, 0) ∧
      IsOneToTwoRelaxationFluxCoupling α ρ β1 A01 β2 A02 β3 A03
        (A01, 0) (flowFlux α ρ 0 β1 A01 (A01, 0)) (A02, 0) (flowFlux α ρ 0 β2 A02 (A02, 0))
        (A03, 0) (flowFlux α ρ 0 β3 A03 (A03, 0)) ∧
      ¬ IsOneToTwoCouplingPrinted α ρ β1 A01 β2 A02 (A01, 0) (A02, 0) (A03, 0) := by
  refine ⟨isOneToTwoCoupling_reference_zero α ρ β1 A01 β2 A02 β3 A03, ?_, fun hprint ↦ ?_⟩
  · rw [flowFlux_reference_zero, flowFlux_reference_zero, flowFlux_reference_zero]
    exact isOneToTwoRelaxationFluxCoupling_reference_zero α ρ β1 A01 β2 A02 β3 A03
  · have hp := hprint.2.2
    rw [generalizedTotalPressure_zero_flow, generalizedTotalPressure_zero_flow,
      vascularPressure_self, vascularPressure_def, zero_add] at hp
    have hsqrt_eq : √A02 = √A03 :=
      (sub_eq_zero.mp ((mul_eq_zero.mp hp.symm).resolve_left hβ2.ne')).symm
    exact hne (by rw [← Real.sq_sqrt hA02, ← Real.sq_sqrt hA03, hsqrt_eq])

/-- Physiological arterial bifurcation counterexample (`α = 1`, `ρ = 106 / 100`, `A01 = 66 / 10`,
`A02 = 495 / 100`, `A03 = 33 / 10`, `0 < β1, β2, β3`) satisfying all standing positivity and
equilibrium hypotheses, on which `IsOneToTwoRelaxationFluxCoupling` and `IsOneToTwoCoupling` hold
yet `IsOneToTwoCouplingPrinted` fails. -/
theorem oneToTwoCouplingPrinted_physiological_counterexample
    {β1 β2 β3 : ℝ} (hβ1 : 0 < β1) (hβ2 : 0 < β2) (hβ3 : 0 < β3) :
    let α : ℝ := 1; let ρ : ℝ := 106 / 100
    let A01 : ℝ := 66 / 10; let A02 : ℝ := 495 / 100; let A03 : ℝ := 33 / 10
    let UR1 : ℝ × ℝ := (A01, 0); let UL2 : ℝ × ℝ := (A02, 0); let UL3 : ℝ × ℝ := (A03, 0)
    let VR1 := flowFlux α ρ 0 β1 A01 UR1; let VL2 := flowFlux α ρ 0 β2 A02 UL2
    let VL3 := flowFlux α ρ 0 β3 A03 UL3
    0 < ρ ∧ 0 < β1 ∧ 0 < β2 ∧ 0 < β3 ∧ 0 < UR1.1 ∧ 0 < UL2.1 ∧ 0 < UL3.1 ∧ A02 ≠ A03 ∧
      IsOneToTwoRelaxationFluxCoupling α ρ β1 A01 β2 A02 β3 A03 UR1 VR1 UL2 VL2 UL3 VL3 ∧
      IsOneToTwoCoupling α ρ β1 A01 β2 A02 β3 A03 UR1 UL2 UL3 ∧
      ¬ IsOneToTwoCouplingPrinted α ρ β1 A01 β2 A02 UR1 UL2 UL3 := by
  have hm := not_isOneToTwoCouplingPrinted_of_asymmetric_rest 1 (106 / 100) β1 (66 / 10) β3 hβ2
    (A02 := 495 / 100) (A03 := 33 / 10) (by norm_num) (by norm_num) (by norm_num)
  exact ⟨by norm_num, hβ1, hβ2, hβ3, by norm_num, by norm_num, by norm_num, by norm_num,
    hm.2.1, hm.1, hm.2.2⟩

/-! ### 3. Algebraic Reduction of the One-to-One Coupling System and Solver Roots -/

/-- Eliminated first-component relaxation coupling relation under `VR = F_UN1 + λ • (UN1 - UR)` and
`VL = F_U12 + λ • (UL - U12)`. -/
def IsCouplingVAmod (lam : ℝ) (UN1 F_UN1 U12 F_U12 : ℝ × ℝ) (AR AL : ℝ) : Prop :=
  F_UN1.1 + lam * (UN1.1 - AR) = F_U12.1 + lam * (AL - U12.1)
theorem isCouplingVAmod_def (lam : ℝ) (UN1 F_UN1 U12 F_U12 : ℝ × ℝ) (AR AL : ℝ) :
    IsCouplingVAmod lam UN1 F_UN1 U12 F_U12 AR AL ↔
      F_UN1.1 + lam * (UN1.1 - AR) = F_U12.1 + lam * (AL - U12.1) := Iff.rfl
@[simp, grind =] theorem isCouplingVAmod_iff (lam : ℝ) (UN1 F_UN1 U12 F_U12 : ℝ × ℝ) (AR AL : ℝ) :
    IsCouplingVAmod lam UN1 F_UN1 U12 F_U12 AR AL ↔
      F_UN1.1 + lam * (UN1.1 - AR) = F_U12.1 + lam * (AL - U12.1) := Iff.rfl

/-- Eliminated second-component relaxation coupling relation under `VR = F_UN1 + λ • (UN1 - UR)`
and `VL = F_U12 + λ • (UL - U12)`. -/
def IsCouplingVQmod (α ρ β1 A01 β2 A02 lam : ℝ) (UN1 F_UN1 U12 F_U12 UR UL : ℝ × ℝ) : Prop :=
  F_UN1.2 + lam * (UN1.2 - UR.2) =
    (α / 2) * UR.2 ^ 2 / UR.1 - (α / 2) * (UR.1 * UL.2 ^ 2 / UL.1 ^ 2) +
      (UR.1 / UL.1) * (F_U12.2 + lam * (UL.2 - U12.2)) +
      (1 / ρ) * ((UR.1 / UL.1) * pressurePrimitive 0 β2 A02 UL.1 - pressurePrimitive 0 β1 A01 UR.1)
theorem isCouplingVQmod_def (α ρ β1 A01 β2 A02 lam : ℝ) (UN1 F_UN1 U12 F_U12 UR UL : ℝ × ℝ) :
    IsCouplingVQmod α ρ β1 A01 β2 A02 lam UN1 F_UN1 U12 F_U12 UR UL ↔
      F_UN1.2 + lam * (UN1.2 - UR.2) =
        (α / 2) * UR.2 ^ 2 / UR.1 - (α / 2) * (UR.1 * UL.2 ^ 2 / UL.1 ^ 2) +
          (UR.1 / UL.1) * (F_U12.2 + lam * (UL.2 - U12.2)) +
          (1 / ρ) * ((UR.1 / UL.1) * pressurePrimitive 0 β2 A02 UL.1 -
            pressurePrimitive 0 β1 A01 UR.1) := Iff.rfl
@[simp, grind =] theorem isCouplingVQmod_iff (α ρ β1 A01 β2 A02 lam : ℝ)
    (UN1 F_UN1 U12 F_U12 UR UL : ℝ × ℝ) :
    IsCouplingVQmod α ρ β1 A01 β2 A02 lam UN1 F_UN1 U12 F_U12 UR UL ↔
      F_UN1.2 + lam * (UN1.2 - UR.2) =
        (α / 2) * UR.2 ^ 2 / UR.1 - (α / 2) * (UR.1 * UL.2 ^ 2 / UL.1 ^ 2) +
          (UR.1 / UL.1) * (F_U12.2 + lam * (UL.2 - U12.2)) +
          (1 / ρ) * ((UR.1 / UL.1) * pressurePrimitive 0 β2 A02 UL.1 -
            pressurePrimitive 0 β1 A01 UR.1) := Iff.rfl

/-- Exact equivalence between `IsOneToOneRelaxationFluxCoupling` and `IsCouplingVAmod ∧
IsCouplingVQmod` when `0 < UR.1`, `0 < UL.1`, `VR = F_UN1 + λ • (UN1 - UR)`, and
`VL = F_U12 + λ • (UL - U12)`. -/
theorem isOneToOneRelaxationFluxCoupling_trace_iff_mod
    {α ρ β1 A01 β2 A02 lam : ℝ} {UN1 F_UN1 U12 F_U12 UR VR UL VL : ℝ × ℝ}
    (hUR : 0 < UR.1) (hUL : 0 < UL.1)
    (hVR : VR = F_UN1 + lam • (UN1 - UR)) (hVL : VL = F_U12 + lam • (UL - U12)) :
    IsOneToOneRelaxationFluxCoupling α ρ β1 A01 β2 A02 UR VR UL VL ↔
      IsCouplingVAmod lam UN1 F_UN1 U12 F_U12 UR.1 UL.1 ∧
        IsCouplingVQmod α ρ β1 A01 β2 A02 lam UN1 F_UN1 U12 F_U12 UR UL := by
  subst hVR hVL
  rw [isOneToOneRelaxationFluxCoupling_iff, isCouplingVAmod_iff, isCouplingVQmod_iff]
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, Prod.fst_sub,
    Prod.snd_sub, smul_eq_mul]
  have hUR_ne : UR.1 ≠ 0 := hUR.ne'; have hUL_ne : UL.1 ≠ 0 := hUL.ne'
  refine and_congr Iff.rfl ⟨fun h ↦ ?_, fun h ↦ by rw [h]; field_simp; ring⟩
  have hmul := congrArg (UR.1 * ·) h
  rw [← mul_assoc, mul_inv_cancel₀ hUR_ne, one_mul] at hmul
  linarith [hmul, show UR.1 * (UL.1⁻¹ * (F_U12.2 + lam * (UL.2 - U12.2) -
        α / 2 * UL.2 ^ 2 / UL.1 + ρ⁻¹ * pressurePrimitive 0 β2 A02 UL.1)) =
      (α / 2) * UR.2 ^ 2 / UR.1 - (α / 2) * (UR.1 * UL.2 ^ 2 / UL.1 ^ 2) +
        (UR.1 / UL.1) * (F_U12.2 + lam * (UL.2 - U12.2)) +
        (1 / ρ) * ((UR.1 / UL.1) * pressurePrimitive 0 β2 A02 UL.1 -
          pressurePrimitive 0 β1 A01 UR.1) -
        (α / 2 * UR.2 ^ 2 / UR.1 - ρ⁻¹ * pressurePrimitive 0 β1 A01 UR.1) by field_simp; ring]

/-- Affine elimination map expressing `AL(AR)` in terms of `AR`, `UN1`, and `U12`. -/
noncomputable def couplingElimAreaLeft (lam : ℝ) (UN1 F_UN1 U12 F_U12 : ℝ × ℝ) (AR : ℝ) : ℝ :=
  lam⁻¹ * (F_UN1.1 - F_U12.1) + UN1.1 + U12.1 - AR
theorem couplingElimAreaLeft_def (lam : ℝ) (UN1 F_UN1 U12 F_U12 : ℝ × ℝ) (AR : ℝ) :
    couplingElimAreaLeft lam UN1 F_UN1 U12 F_U12 AR =
      lam⁻¹ * (F_UN1.1 - F_U12.1) + UN1.1 + U12.1 - AR := rfl

/-- Printed affine elimination formula for `AL(AR)` using `A1_I` in place of `U12.1`. -/
noncomputable def couplingElimAreaLeftPrinted (lam : ℝ) (UN1 F_UN1 F_U12 : ℝ × ℝ)
    (A1_I AR : ℝ) : ℝ := lam⁻¹ * (F_UN1.1 - F_U12.1) + UN1.1 + A1_I - AR
theorem couplingElimAreaLeftPrinted_def (lam : ℝ) (UN1 F_UN1 F_U12 : ℝ × ℝ) (A1_I AR : ℝ) :
    couplingElimAreaLeftPrinted lam UN1 F_UN1 F_U12 A1_I AR =
      lam⁻¹ * (F_UN1.1 - F_U12.1) + UN1.1 + A1_I - AR := rfl

/-- Exact affine elimination of `AL` from `IsCouplingVAmod` whenever `lam ≠ 0`. -/
theorem isCouplingVAmod_iff_eq_couplingElimAreaLeft {lam : ℝ} (hlam : lam ≠ 0)
    (UN1 F_UN1 U12 F_U12 : ℝ × ℝ) (AR AL : ℝ) :
    IsCouplingVAmod lam UN1 F_UN1 U12 F_U12 AR AL ↔
      AL = couplingElimAreaLeft lam UN1 F_UN1 U12 F_U12 AR := by
  rw [isCouplingVAmod_iff, couplingElimAreaLeft_def]
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h]; field_simp; ring⟩
  have h2 := congrArg (lam⁻¹ * ·)
    (show lam * (AL - U12.1) = F_UN1.1 - F_U12.1 + lam * (UN1.1 - AR) by linarith)
  field_simp at h2 ⊢; linarith

/-- General rest-state counterexample separating `couplingElimAreaLeft` from
`couplingElimAreaLeftPrinted` whenever `A01 ≠ A02` and `lam ≠ 0`. -/
theorem couplingElimAreaLeftPrinted_discontinuous_rest_ne
    (α ρ β1 A01 β2 A02 : ℝ) {lam : ℝ} (hlam : lam ≠ 0) (hne : A01 ≠ A02) :
    let UN1 : ℝ × ℝ := (A01, 0); let U12 : ℝ × ℝ := (A02, 0)
    let F_UN1 := flowFlux α ρ 0 β1 A01 UN1; let F_U12 := flowFlux α ρ 0 β2 A02 U12
    couplingElimAreaLeft lam UN1 F_UN1 U12 F_U12 A01 = A02 ∧
      IsCouplingVAmod lam UN1 F_UN1 U12 F_U12 A01 A02 ∧
      couplingElimAreaLeftPrinted lam UN1 F_UN1 F_U12 A01 A01 = A01 ∧
      couplingElimAreaLeftPrinted lam UN1 F_UN1 F_U12 A01 A01 ≠ A02 ∧
      ¬ IsCouplingVAmod lam UN1 F_UN1 U12 F_U12 A01
        (couplingElimAreaLeftPrinted lam UN1 F_UN1 F_U12 A01 A01) := by
  have hL : couplingElimAreaLeft lam (A01, 0) (flowFlux α ρ 0 β1 A01 (A01, 0))
      (A02, 0) (flowFlux α ρ 0 β2 A02 (A02, 0)) A01 = A02 := by
    rw [couplingElimAreaLeft_def, flowFlux_fst, flowFlux_fst]; ring
  have hP : couplingElimAreaLeftPrinted lam (A01, 0) (flowFlux α ρ 0 β1 A01 (A01, 0))
      (flowFlux α ρ 0 β2 A02 (A02, 0)) A01 A01 = A01 := by
    rw [couplingElimAreaLeftPrinted_def, flowFlux_fst, flowFlux_fst]; ring
  refine ⟨hL, (isCouplingVAmod_iff_eq_couplingElimAreaLeft hlam _ _ _ _ A01 A02).mpr hL.symm,
    hP, by rw [hP]; exact hne, ?_⟩
  rw [hP, isCouplingVAmod_iff_eq_couplingElimAreaLeft hlam, hL]; exact hne
/-- Concrete discontinuous-reference-area aorta counterexample (`A_0 = 6.6`, `A01 = 1.25 * 6.6`,
`A02 = 0.75 * 6.6`, `A1_I = A01`, `0 < lam`). -/
theorem couplingElimAreaLeftPrinted_aorta_counterexample
    (α ρ β1 β2 : ℝ) {lam : ℝ} (hlam : 0 < lam) :
    let A0 : ℝ := 66 / 10; let A01 := (1.25 : ℝ) * A0; let A02 := (0.75 : ℝ) * A0
    let UN1 : ℝ × ℝ := (A01, 0); let U12 : ℝ × ℝ := (A02, 0)
    let F_UN1 := flowFlux α ρ 0 β1 A01 UN1; let F_U12 := flowFlux α ρ 0 β2 A02 U12
    0 < A01 ∧ 0 < A02 ∧ A01 ≠ A02 ∧ couplingElimAreaLeft lam UN1 F_UN1 U12 F_U12 A01 = A02 ∧
      IsCouplingVAmod lam UN1 F_UN1 U12 F_U12 A01 A02 ∧
      couplingElimAreaLeftPrinted lam UN1 F_UN1 F_U12 A01 A01 = A01 ∧
      couplingElimAreaLeftPrinted lam UN1 F_UN1 F_U12 A01 A01 ≠ A02 ∧
      ¬ IsCouplingVAmod lam UN1 F_UN1 U12 F_U12 A01
        (couplingElimAreaLeftPrinted lam UN1 F_UN1 F_U12 A01 A01) := by
  have hne : (1.25 : ℝ) * (66 / 10) ≠ (0.75 : ℝ) * (66 / 10) := by norm_num
  have hc := couplingElimAreaLeftPrinted_discontinuous_rest_ne
    α ρ β1 ((1.25 : ℝ) * (66 / 10)) β2 ((0.75 : ℝ) * (66 / 10)) hlam.ne' hne
  exact ⟨by norm_num, by norm_num, hne, hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2⟩

/-- Left-hand side polynomial in `QR` of the reduced momentum coupling equation (`α = 1`). -/
noncomputable def couplingQuadLHS (ρ β1 A01 β2 A02 lam : ℝ)
    (UN1 F_UN1 U12 F_U12 : ℝ × ℝ) (AR AL QR : ℝ) : ℝ :=
  ((1 / 2) * (1 / AR) - (1 / 2) * (AR / AL ^ 2)) * QR ^ 2 + (lam + (AR / AL) * lam) * QR +
    (AR / AL) * (F_U12.2 - lam * U12.2) +
    (1 / ρ) * ((AR / AL) * pressurePrimitive 0 β2 A02 AL - pressurePrimitive 0 β1 A01 AR) -
    F_UN1.2 - lam * UN1.2
theorem couplingQuadLHS_def (ρ β1 A01 β2 A02 lam : ℝ)
    (UN1 F_UN1 U12 F_U12 : ℝ × ℝ) (AR AL QR : ℝ) :
    couplingQuadLHS ρ β1 A01 β2 A02 lam UN1 F_UN1 U12 F_U12 AR AL QR =
      ((1 / 2) * (1 / AR) - (1 / 2) * (AR / AL ^ 2)) * QR ^ 2 + (lam + (AR / AL) * lam) * QR +
        (AR / AL) * (F_U12.2 - lam * U12.2) +
        (1 / ρ) * ((AR / AL) * pressurePrimitive 0 β2 A02 AL - pressurePrimitive 0 β1 A01 AR) -
        F_UN1.2 - lam * UN1.2 := rfl
/-- When `α = 1` and `QL = QR`, `IsCouplingVQmod` is equivalent to `couplingQuadLHS = 0`. -/
theorem isCouplingVQmod_one_iff_couplingQuadLHS_eq_zero
    (ρ β1 A01 β2 A02 lam : ℝ) (UN1 F_UN1 U12 F_U12 : ℝ × ℝ) (AR AL QR : ℝ) :
    IsCouplingVQmod 1 ρ β1 A01 β2 A02 lam UN1 F_UN1 U12 F_U12 (AR, QR) (AL, QR) ↔
      couplingQuadLHS ρ β1 A01 β2 A02 lam UN1 F_UN1 U12 F_U12 AR AL QR = 0 := by
  rw [isCouplingVQmod_iff, couplingQuadLHS_def]; dsimp only
  constructor <;> intro h <;> linarith [show
    ((1 / 2) * (1 / AR) - (1 / 2) * (AR / AL ^ 2)) * QR ^ 2 + (lam + (AR / AL) * lam) * QR +
      (AR / AL) * (F_U12.2 - lam * U12.2) +
      (1 / ρ) * ((AR / AL) * pressurePrimitive 0 β2 A02 AL - pressurePrimitive 0 β1 A01 AR) -
      F_UN1.2 - lam * UN1.2 =
    ((1 / 2) * QR ^ 2 / AR - (1 / 2) * (AR * QR ^ 2 / AL ^ 2) +
      (AR / AL) * (F_U12.2 + lam * (QR - U12.2)) +
      (1 / ρ) * ((AR / AL) * pressurePrimitive 0 β2 A02 AL - pressurePrimitive 0 β1 A01 AR)) -
      (F_UN1.2 + lam * (UN1.2 - QR)) by ring]
/-- Full trace-eliminated reduction for `α = 1`, `0 < AR`, `0 < AL`, `lam ≠ 0`, and `QL = QR`. -/
theorem isOneToOneRelaxationFluxCoupling_one_trace_iff_quad
    {ρ β1 A01 β2 A02 lam : ℝ} {UN1 F_UN1 U12 F_U12 VR VL : ℝ × ℝ} {AR AL QR : ℝ}
    (hAR : 0 < AR) (hAL : 0 < AL) (hlam : lam ≠ 0)
    (hVR : VR = F_UN1 + lam • (UN1 - (AR, QR))) (hVL : VL = F_U12 + lam • ((AL, QR) - U12)) :
    IsOneToOneRelaxationFluxCoupling 1 ρ β1 A01 β2 A02 (AR, QR) VR (AL, QR) VL ↔
      AL = couplingElimAreaLeft lam UN1 F_UN1 U12 F_U12 AR ∧
        couplingQuadLHS ρ β1 A01 β2 A02 lam UN1 F_UN1 U12 F_U12 AR AL QR = 0 := by
  rw [isOneToOneRelaxationFluxCoupling_trace_iff_mod hAR hAL hVR hVL,
    isCouplingVAmod_iff_eq_couplingElimAreaLeft hlam,
    isCouplingVQmod_one_iff_couplingQuadLHS_eq_zero]

/-- Unique linear flow-rate root `Q_R^1(A_R)` of `couplingQuadLHS` when `AL = AR`. -/
noncomputable def couplingLinearFlowRoot (ρ β1 A01 β2 A02 lam : ℝ)
    (UN1 F_UN1 U12 F_U12 : ℝ × ℝ) (AR AL : ℝ) : ℝ :=
  (1 / (2 * lam)) * (F_UN1.2 + lam * UN1.2 - F_U12.2 + lam * U12.2) -
    (1 / (2 * ρ * lam)) * (pressurePrimitive 0 β2 A02 AL - pressurePrimitive 0 β1 A01 AR)
theorem couplingLinearFlowRoot_def (ρ β1 A01 β2 A02 lam : ℝ)
    (UN1 F_UN1 U12 F_U12 : ℝ × ℝ) (AR AL : ℝ) :
    couplingLinearFlowRoot ρ β1 A01 β2 A02 lam UN1 F_UN1 U12 F_U12 AR AL =
      (1 / (2 * lam)) * (F_UN1.2 + lam * UN1.2 - F_U12.2 + lam * U12.2) -
        (1 / (2 * ρ * lam)) * (pressurePrimitive 0 β2 A02 AL - pressurePrimitive 0 β1 A01 AR) := rfl
/-- Linear solver characterization when `AL = AR` (`0 < AR`, `lam ≠ 0`). -/
theorem couplingQuadLHS_eq_zero_iff_eq_couplingLinearFlowRoot
    {ρ β1 A01 β2 A02 lam : ℝ} (UN1 F_UN1 U12 F_U12 : ℝ × ℝ) {AR AL : ℝ} (QR : ℝ)
    (hAR : 0 < AR) (hlam : lam ≠ 0) (heqAL : AL = AR) :
    couplingQuadLHS ρ β1 A01 β2 A02 lam UN1 F_UN1 U12 F_U12 AR AL QR = 0 ↔
      QR = couplingLinearFlowRoot ρ β1 A01 β2 A02 lam UN1 F_UN1 U12 F_U12 AR AL := by
  rw [heqAL, couplingQuadLHS_def, couplingLinearFlowRoot_def]
  rw [show (1 / 2) * (1 / AR) - (1 / 2) * (AR / AR ^ 2) = 0 by have := hAR.ne'; field_simp; ring,
    zero_mul, zero_add, div_self hAR.ne', one_mul, one_mul, one_mul,
    show (1 / (2 * ρ * lam)) = (1 / (2 * lam)) * (1 / ρ) by simp only [one_div, mul_inv_rev]; ring]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hmul := congrArg ((1 / (2 * lam)) * ·)
      (show (2 * lam) * QR = F_UN1.2 + lam * UN1.2 - F_U12.2 + lam * U12.2 -
        (1 / ρ) * (pressurePrimitive 0 β2 A02 AR - pressurePrimitive 0 β1 A01 AR) by linarith)
    rw [← mul_assoc, one_div_mul_cancel (mul_ne_zero two_ne_zero hlam), one_mul] at hmul; linarith
  · rw [h]
    have hcancel : (lam + lam) * (1 / (2 * lam)) = 1 := by field_simp; ring
    linear_combination ((F_UN1.2 + lam * UN1.2 - F_U12.2 + lam * U12.2) -
      (1 / ρ) * (pressurePrimitive 0 β2 A02 AR - pressurePrimitive 0 β1 A01 AR)) * hcancel

/-- Radicand of the quadratic solver formula for `QR` when `AL ≠ AR`. -/
noncomputable def couplingQuadDiscriminant (ρ β1 A01 β2 A02 lam : ℝ)
    (UN1 F_UN1 U12 F_U12 : ℝ × ℝ) (AR AL : ℝ) : ℝ :=
  lam ^ 2 * AR ^ 2 * AL ^ 2 / (AL - AR) ^ 2 + (2 * AR * AL ^ 2 / (AL ^ 2 - AR ^ 2)) *
    (F_UN1.2 + lam * UN1.2 - (AR / AL) * (F_U12.2 - lam * U12.2) -
      (1 / ρ) * ((AR / AL) * pressurePrimitive 0 β2 A02 AL - pressurePrimitive 0 β1 A01 AR))
theorem couplingQuadDiscriminant_def (ρ β1 A01 β2 A02 lam : ℝ)
    (UN1 F_UN1 U12 F_U12 : ℝ × ℝ) (AR AL : ℝ) :
    couplingQuadDiscriminant ρ β1 A01 β2 A02 lam UN1 F_UN1 U12 F_U12 AR AL =
      lam ^ 2 * AR ^ 2 * AL ^ 2 / (AL - AR) ^ 2 + (2 * AR * AL ^ 2 / (AL ^ 2 - AR ^ 2)) *
        (F_UN1.2 + lam * UN1.2 - (AR / AL) * (F_U12.2 - lam * U12.2) -
          (1 / ρ) * ((AR / AL) * pressurePrimitive 0 β2 A02 AL -
            pressurePrimitive 0 β1 A01 AR)) := rfl

/-- Upper (`+`) quadratic flow-rate root `Q_R^+(A_R)` for `AL ≠ AR`. -/
noncomputable def couplingQuadFlowRootPlus (ρ β1 A01 β2 A02 lam : ℝ)
    (UN1 F_UN1 U12 F_U12 : ℝ × ℝ) (AR AL : ℝ) : ℝ := -(lam * AR * AL / (AL - AR)) +
  √(couplingQuadDiscriminant ρ β1 A01 β2 A02 lam UN1 F_UN1 U12 F_U12 AR AL)
theorem couplingQuadFlowRootPlus_def (ρ β1 A01 β2 A02 lam : ℝ)
    (UN1 F_UN1 U12 F_U12 : ℝ × ℝ) (AR AL : ℝ) :
    couplingQuadFlowRootPlus ρ β1 A01 β2 A02 lam UN1 F_UN1 U12 F_U12 AR AL =
      -(lam * AR * AL / (AL - AR)) +
        √(couplingQuadDiscriminant ρ β1 A01 β2 A02 lam UN1 F_UN1 U12 F_U12 AR AL) := rfl
/-- Lower (`-`) quadratic flow-rate root `Q_R^-(A_R)` for `AL ≠ AR`. -/
noncomputable def couplingQuadFlowRootMinus (ρ β1 A01 β2 A02 lam : ℝ)
    (UN1 F_UN1 U12 F_U12 : ℝ × ℝ) (AR AL : ℝ) : ℝ := -(lam * AR * AL / (AL - AR)) -
  √(couplingQuadDiscriminant ρ β1 A01 β2 A02 lam UN1 F_UN1 U12 F_U12 AR AL)
theorem couplingQuadFlowRootMinus_def (ρ β1 A01 β2 A02 lam : ℝ)
    (UN1 F_UN1 U12 F_U12 : ℝ × ℝ) (AR AL : ℝ) :
    couplingQuadFlowRootMinus ρ β1 A01 β2 A02 lam UN1 F_UN1 U12 F_U12 AR AL =
      -(lam * AR * AL / (AL - AR)) -
        √(couplingQuadDiscriminant ρ β1 A01 β2 A02 lam UN1 F_UN1 U12 F_U12 AR AL) := rfl

private lemma quadLeadCoeff_ne_zero {AR AL : ℝ} (hAR : 0 < AR) (hAL : 0 < AL) (hne : AL ≠ AR) :
    (AL ^ 2 - AR ^ 2) / (2 * AR * AL ^ 2) ≠ 0 ∧ AL ^ 2 - AR ^ 2 ≠ 0 := by
  have hsq : AL ^ 2 - AR ^ 2 ≠ 0 := (show AL ^ 2 - AR ^ 2 = (AL - AR) * (AL + AR) by ring) ▸
    mul_ne_zero (sub_ne_zero.mpr hne) (add_pos hAL hAR).ne'
  exact ⟨div_ne_zero hsq (by positivity), hsq⟩

/-- Completing-the-square factorization of `couplingQuadLHS` for `0 < AR`, `0 < AL`, `AL ≠ AR`. -/
theorem couplingQuadLHS_eq_mul_sq_sub_discriminant
    (ρ β1 A01 β2 A02 lam : ℝ) (UN1 F_UN1 U12 F_U12 : ℝ × ℝ)
    {AR AL : ℝ} (QR : ℝ) (hAR : 0 < AR) (hAL : 0 < AL) (hne : AL ≠ AR) :
    couplingQuadLHS ρ β1 A01 β2 A02 lam UN1 F_UN1 U12 F_U12 AR AL QR =
      ((AL ^ 2 - AR ^ 2) / (2 * AR * AL ^ 2)) * ((QR + lam * AR * AL / (AL - AR)) ^ 2 -
        couplingQuadDiscriminant ρ β1 A01 β2 A02 lam UN1 F_UN1 U12 F_U12 AR AL) := by
  rw [couplingQuadLHS_def, couplingQuadDiscriminant_def]
  have := hAR.ne'; have := hAL.ne'; have := sub_ne_zero.mpr hne
  have := (quadLeadCoeff_ne_zero hAR hAL hne).2; field_simp; ring

/-- Quadratic solver characterization when `AL ≠ AR` (`0 < AR`, `0 < AL`,
`0 ≤ couplingQuadDiscriminant`). -/
theorem couplingQuadLHS_eq_zero_iff_eq_couplingQuadFlowRoot
    (ρ β1 A01 β2 A02 lam : ℝ) (UN1 F_UN1 U12 F_U12 : ℝ × ℝ)
    {AR AL : ℝ} (QR : ℝ) (hAR : 0 < AR) (hAL : 0 < AL) (hne : AL ≠ AR)
    (hD : 0 ≤ couplingQuadDiscriminant ρ β1 A01 β2 A02 lam UN1 F_UN1 U12 F_U12 AR AL) :
    couplingQuadLHS ρ β1 A01 β2 A02 lam UN1 F_UN1 U12 F_U12 AR AL QR = 0 ↔
      QR = couplingQuadFlowRootPlus ρ β1 A01 β2 A02 lam UN1 F_UN1 U12 F_U12 AR AL ∨
        QR = couplingQuadFlowRootMinus ρ β1 A01 β2 A02 lam UN1 F_UN1 U12 F_U12 AR AL := by
  rw [couplingQuadLHS_eq_mul_sq_sub_discriminant ρ β1 A01 β2 A02 lam UN1 F_UN1 U12 F_U12 QR
      hAR hAL hne, mul_eq_zero, or_iff_right (quadLeadCoeff_ne_zero hAR hAL hne).1,
    ← Real.sq_sqrt hD, couplingQuadFlowRootPlus_def, couplingQuadFlowRootMinus_def]
  let p := lam * AR * AL / (AL - AR)
  let s := √(couplingQuadDiscriminant ρ β1 A01 β2 A02 lam UN1 F_UN1 U12 F_U12 AR AL)
  rw [show (QR + p) ^ 2 - s ^ 2 = (QR - (-p + s)) * (QR - (-p - s)) by ring,
    mul_eq_zero, sub_eq_zero, sub_eq_zero]
/-- Sharpness of the discriminant condition: if `couplingQuadDiscriminant < 0` (`0 < AR`, `0 < AL`,
`AL ≠ AR`), `couplingQuadLHS` has no real roots `QR`. -/
theorem couplingQuadLHS_ne_zero_of_discriminant_neg
    (ρ β1 A01 β2 A02 lam : ℝ) (UN1 F_UN1 U12 F_U12 : ℝ × ℝ)
    {AR AL : ℝ} (QR : ℝ) (hAR : 0 < AR) (hAL : 0 < AL) (hne : AL ≠ AR)
    (hD : couplingQuadDiscriminant ρ β1 A01 β2 A02 lam UN1 F_UN1 U12 F_U12 AR AL < 0) :
    couplingQuadLHS ρ β1 A01 β2 A02 lam UN1 F_UN1 U12 F_U12 AR AL QR ≠ 0 := by
  rw [couplingQuadLHS_eq_mul_sq_sub_discriminant ρ β1 A01 β2 A02 lam UN1 F_UN1 U12 F_U12 QR
      hAR hAL hne]
  exact mul_ne_zero (quadLeadCoeff_ne_zero hAR hAL hne).1
    (by linarith [sq_nonneg (QR + lam * AR * AL / (AL - AR))])

/-! ### 4. Coupling Errors, Experimental Order of Convergence, and Aorta Benchmarks -/

/-- Discrete mass-flow coupling error `e_1^c = |Q_N^I - Q_1^{II}|`. -/
def couplingErrorFlow (UN1 U12 : ℝ × ℝ) : ℝ := |UN1.2 - U12.2|
theorem couplingErrorFlow_def (UN1 U12 : ℝ × ℝ) : couplingErrorFlow UN1 U12 = |UN1.2 - U12.2| := rfl
@[simp, grind =] theorem couplingErrorFlow_self (U : ℝ × ℝ) : couplingErrorFlow U U = 0 := by
  simp [couplingErrorFlow_def]
/-- Nonnegativity of `couplingErrorFlow`. -/
theorem couplingErrorFlow_nonneg (UN1 U12 : ℝ × ℝ) : 0 ≤ couplingErrorFlow UN1 U12 :=
  (couplingErrorFlow_def UN1 U12).symm ▸ abs_nonneg _
/-- Symmetry of `couplingErrorFlow` in its two state arguments. -/
theorem couplingErrorFlow_comm (UN1 U12 : ℝ × ℝ) :
    couplingErrorFlow UN1 U12 = couplingErrorFlow U12 UN1 := by
  rw [couplingErrorFlow_def, couplingErrorFlow_def, abs_sub_comm]
@[simp, grind =] theorem couplingErrorFlow_eq_zero_iff (UN1 U12 : ℝ × ℝ) :
    couplingErrorFlow UN1 U12 = 0 ↔ UN1.2 = U12.2 := by
  rw [couplingErrorFlow_def, abs_eq_zero, sub_eq_zero]

/-- Discrete total-pressure coupling error `e_2^c` across a one-to-one vessel interface. -/
noncomputable def couplingErrorPressure (α ρ β1 A01 β2 A02 : ℝ) (UN1 U12 : ℝ × ℝ) : ℝ :=
  |generalizedTotalPressure α ρ 0 β1 A01 UN1 - generalizedTotalPressure α ρ 0 β2 A02 U12|
theorem couplingErrorPressure_def (α ρ β1 A01 β2 A02 : ℝ) (UN1 U12 : ℝ × ℝ) :
    couplingErrorPressure α ρ β1 A01 β2 A02 UN1 U12 =
      |generalizedTotalPressure α ρ 0 β1 A01 UN1 - generalizedTotalPressure α ρ 0 β2 A02 U12| := rfl
@[simp, grind =] theorem couplingErrorPressure_self (α ρ β A₀ : ℝ) (U : ℝ × ℝ) :
    couplingErrorPressure α ρ β A₀ β A₀ U U = 0 := by simp [couplingErrorPressure_def]
/-- Nonnegativity of `couplingErrorPressure`. -/
theorem couplingErrorPressure_nonneg (α ρ β1 A01 β2 A02 : ℝ) (UN1 U12 : ℝ × ℝ) :
    0 ≤ couplingErrorPressure α ρ β1 A01 β2 A02 UN1 U12 :=
  (couplingErrorPressure_def α ρ β1 A01 β2 A02 UN1 U12).symm ▸ abs_nonneg _
/-- Symmetry of `couplingErrorPressure` under swapping the coupled vessel parameters and states. -/
theorem couplingErrorPressure_symm (α ρ β1 A01 β2 A02 : ℝ) (UN1 U12 : ℝ × ℝ) :
    couplingErrorPressure α ρ β1 A01 β2 A02 UN1 U12 =
      couplingErrorPressure α ρ β2 A02 β1 A01 U12 UN1 := by
  rw [couplingErrorPressure_def, couplingErrorPressure_def, abs_sub_comm]
@[simp, grind =] theorem couplingErrorPressure_eq_zero_iff (α ρ β1 A01 β2 A02 : ℝ)
    (UN1 U12 : ℝ × ℝ) :
    couplingErrorPressure α ρ β1 A01 β2 A02 UN1 U12 = 0 ↔
      generalizedTotalPressure α ρ 0 β1 A01 UN1 = generalizedTotalPressure α ρ 0 β2 A02 U12 := by
  rw [couplingErrorPressure_def, abs_eq_zero, sub_eq_zero]

/-- Both discrete coupling errors vanish if and only if `IsOneToOneCoupling` holds. -/
theorem couplingErrors_eq_zero_iff_isOneToOneCoupling (α ρ β1 A01 β2 A02 : ℝ) (UN1 U12 : ℝ × ℝ) :
    (couplingErrorFlow UN1 U12 = 0 ∧ couplingErrorPressure α ρ β1 A01 β2 A02 UN1 U12 = 0) ↔
      IsOneToOneCoupling α ρ β1 A01 β2 A02 UN1 U12 := by
  rw [couplingErrorFlow_eq_zero_iff, couplingErrorPressure_eq_zero_iff, isOneToOneCoupling_iff]

/-- Experimental order of convergence `EOC = log_2(e_1 / e_2)` under dyadic mesh refinement. -/
noncomputable def experimentalOrderOfConvergence (e1 e2 : ℝ) : ℝ := Real.logb 2 (e1 / e2)
theorem experimentalOrderOfConvergence_def (e1 e2 : ℝ) :
    experimentalOrderOfConvergence e1 e2 = Real.logb 2 (e1 / e2) := rfl
@[simp, grind =] theorem experimentalOrderOfConvergence_self (e : ℝ) :
    experimentalOrderOfConvergence e e = 0 := by
  rw [experimentalOrderOfConvergence_def]; rcases eq_or_ne e 0 with rfl | he <;> simp [*]
/-- Telescoping additivity of `experimentalOrderOfConvergence` for `0 < e1`, `0 < e2`, `0 < e3`. -/
theorem experimentalOrderOfConvergence_add {e1 e2 e3 : ℝ}
    (he1 : 0 < e1) (he2 : 0 < e2) (he3 : 0 < e3) :
    experimentalOrderOfConvergence e1 e2 + experimentalOrderOfConvergence e2 e3 =
      experimentalOrderOfConvergence e1 e3 := by
  rw [experimentalOrderOfConvergence_def, experimentalOrderOfConvergence_def,
    experimentalOrderOfConvergence_def,
    ← Real.logb_mul (div_pos he1 he2).ne' (div_pos he2 he3).ne', div_mul_div_cancel₀ he2.ne']

/-- Exact power-law convergence rate recovery `EOC(c (2 h)^p, c h^p) = p` (`0 < c`, `0 < h`). -/
@[simp] theorem experimentalOrderOfConvergence_pow_two {c h : ℝ} (hc : 0 < c) (hh : 0 < h) (p : ℝ) :
    experimentalOrderOfConvergence (c * (2 * h) ^ p) (c * h ^ p) = p := by
  rw [experimentalOrderOfConvergence_def, Real.mul_rpow two_pos.le hh.le]
  have := hc.ne'; have := (Real.rpow_pos_of_pos hh p).ne'
  rw [show c * (2 ^ p * h ^ p) / (c * h ^ p) = 2 ^ p by field_simp,
    Real.logb_rpow two_pos (by norm_num)]

/-- Physiological human aorta reference cross-sectional area `A_0 = 6.6` (`cm^2`). -/
noncomputable def aortaAreaRef : ℝ := 66 / 10
theorem aortaAreaRef_def : aortaAreaRef = 66 / 10 := rfl
/-- Strict positivity of `aortaAreaRef`. -/
theorem aortaAreaRef_pos : 0 < aortaAreaRef := by norm_num [aortaAreaRef_def]
/-- Physiological human aorta wall thickness `h_0 = 0.26` (`cm`). -/
noncomputable def aortaWallThickness : ℝ := 26 / 100
theorem aortaWallThickness_def : aortaWallThickness = 26 / 100 := rfl
/-- Strict positivity of `aortaWallThickness`. -/
theorem aortaWallThickness_pos : 0 < aortaWallThickness := by norm_num [aortaWallThickness_def]
/-- Physiological human aorta Poisson ratio `ν = 0.5`. -/
noncomputable def aortaPoissonRatio : ℝ := 1 / 2
theorem aortaPoissonRatio_def : aortaPoissonRatio = 1 / 2 := rfl
/-- Admissibility bound `|aortaPoissonRatio| < 1` on the aorta Poisson ratio. -/
theorem abs_aortaPoissonRatio_lt_one : |aortaPoissonRatio| < 1 := by
  norm_num [aortaPoissonRatio_def]
/-- Physiological human aorta Young modulus `E = 2.43 × 10^6` (`dyne / cm^2`). -/
def aortaYoungModulus : ℝ := 2430000
theorem aortaYoungModulus_def : aortaYoungModulus = 2430000 := rfl
/-- Strict positivity of `aortaYoungModulus`. -/
theorem aortaYoungModulus_pos : 0 < aortaYoungModulus := by norm_num [aortaYoungModulus_def]
/-- Physiological blood density `ρ = 1.06` (`g / cm^3`). -/
noncomputable def aortaDensity : ℝ := 106 / 100
theorem aortaDensity_def : aortaDensity = 106 / 100 := rfl
/-- Strict positivity of `aortaDensity`. -/
theorem aortaDensity_pos : 0 < aortaDensity := by norm_num [aortaDensity_def]
/-- Physiological human aorta wall stiffness `β` derived from `wallStiffness`. -/
noncomputable def aortaBeta : ℝ :=
  wallStiffness aortaWallThickness aortaYoungModulus aortaPoissonRatio aortaAreaRef
theorem aortaBeta_def : aortaBeta =
    wallStiffness aortaWallThickness aortaYoungModulus aortaPoissonRatio aortaAreaRef := rfl
/-- Strict positivity of `aortaBeta`. -/
theorem aortaBeta_pos : 0 < aortaBeta :=
  aortaBeta_def ▸ wallStiffness_pos aortaWallThickness_pos aortaYoungModulus_pos
    abs_aortaPoissonRatio_lt_one aortaAreaRef_pos
/-- Default uniform spatial mesh size `Δx = 0.5` (`400 cm / 800 cells`). -/
noncomputable def aortaDx : ℝ := 1 / 2
theorem aortaDx_def : aortaDx = 1 / 2 := rfl
/-- Strict positivity of `aortaDx`. -/
theorem aortaDx_pos : 0 < aortaDx := by norm_num [aortaDx_def]
/-- Physiological Voigt--Kelvin viscoelastic wall coefficient `γ = 120 * A_0^{3/2} / √π`. -/
noncomputable def aortaViscoelasticGamma : ℝ := 120 * √aortaAreaRef ^ 3 / √Real.pi
theorem aortaViscoelasticGamma_def :
    aortaViscoelasticGamma = 120 * √aortaAreaRef ^ 3 / √Real.pi := rfl
/-- Strict positivity of `aortaViscoelasticGamma`. -/
theorem aortaViscoelasticGamma_pos : 0 < aortaViscoelasticGamma := by
  rw [aortaViscoelasticGamma_def]
  exact div_pos (mul_pos (by norm_num) (pow_pos (Real.sqrt_pos.mpr aortaAreaRef_pos) 3))
    (Real.sqrt_pos.mpr Real.pi_pos)

/-- Exact normalization `γ * √π / (2 * √A_0 ^ 3) = 60` for `aortaViscoelasticGamma`. -/
theorem aortaViscoelasticGamma_coeff_eq_sixty :
    aortaViscoelasticGamma * √Real.pi / (2 * √aortaAreaRef ^ 3) = 60 := by
  rw [aortaViscoelasticGamma_def]
  have := (Real.sqrt_pos.mpr Real.pi_pos).ne'; have := (Real.sqrt_pos.mpr aortaAreaRef_pos).ne'
  field_simp; norm_num

/-- Minimal subcharacteristic speed characterization at `(aortaAreaRef, 0)`. -/
theorem aortaWaveSpeedPlus_subcharacteristic (lam : ℝ) :
    0 < waveSpeedPlus 1 aortaDensity aortaBeta (aortaAreaRef, 0) ∧
      (IsSubcharacteristicSpeed 1 aortaDensity aortaBeta (aortaAreaRef, 0) lam ↔
        waveSpeedPlus 1 aortaDensity aortaBeta (aortaAreaRef, 0) ≤ lam) := by
  have hD := waveSpeedDiscriminant_pos le_rfl aortaDensity_pos aortaBeta_pos
    (U := (aortaAreaRef, 0)) aortaAreaRef_pos
  have hp_eq : waveSpeedPlus 1 aortaDensity aortaBeta (aortaAreaRef, 0) =
      √(waveSpeedDiscriminant 1 aortaDensity aortaBeta (aortaAreaRef, 0)) := by
    rw [waveSpeedPlus_def]; simp
  have hm_eq : waveSpeedMinus 1 aortaDensity aortaBeta (aortaAreaRef, 0) =
      -√(waveSpeedDiscriminant 1 aortaDensity aortaBeta (aortaAreaRef, 0)) := by
    rw [waveSpeedMinus_def]; simp
  rw [isSubcharacteristicSpeed_iff_bounds, hp_eq, hm_eq]
  exact ⟨Real.sqrt_pos.mpr hD, fun h ↦ h.1, fun h ↦ ⟨h, by linarith⟩⟩

private lemma wallStiffness_lt_of_young_lt {h₀ E₁ E₂ ν A₀ : ℝ}
    (hh : 0 < h₀) (hν : |ν| < 1) (hA₀ : 0 < A₀) (hE : E₁ < E₂) :
    wallStiffness h₀ E₁ ν A₀ < wallStiffness h₀ E₂ ν A₀ := by
  rw [wallStiffness_def, wallStiffness_def]
  have hν_sq : ν ^ 2 < 1 := by nlinarith [abs_lt.mp hν]
  exact div_lt_div_of_pos_right
    (mul_lt_mul_of_pos_left hE (mul_pos (Real.sqrt_pos.mpr Real.pi_pos) hh))
    (mul_pos (by linarith) hA₀)

private lemma wallStiffness_lt_of_area_lt {h₀ E ν A₁ A₂ : ℝ}
    (hh : 0 < h₀) (hE : 0 < E) (hν : |ν| < 1) (hA₁ : 0 < A₁) (hA : A₁ < A₂) :
    wallStiffness h₀ E ν A₂ < wallStiffness h₀ E ν A₁ := by
  rw [wallStiffness_def, wallStiffness_def]
  have hν1 : 0 < 1 - ν ^ 2 := by nlinarith [abs_lt.mp hν]
  exact div_lt_div_of_pos_left (mul_pos (mul_pos (Real.sqrt_pos.mpr Real.pi_pos) hh) hE)
    (mul_pos hν1 hA₁) (mul_lt_mul_of_pos_left hA hν1)

private lemma coupledEquilibrium_pos_flow {α ρ : ℝ} (β1 : ℝ) {A01 β2 A02 : ℝ}
    (hα : 0 < α) (hρ : 0 < ρ) (hA01 : 0 < A01) (hA02 : 0 ≤ A02) (hβ2 : 0 < β2) :
    ∃ UR UL : ℝ × ℝ, 0 < UR.1 ∧ 0 < UL.1 ∧ 0 < UR.2 ∧
      IsOneToOneCoupling α ρ β1 A01 β2 A02 UR UL ∧
      IsOneToOneRelaxationFluxCoupling α ρ β1 A01 β2 A02
        UR (flowFlux α ρ 0 β1 A01 UR) UL (flowFlux α ρ 0 β2 A02 UL) ∧
      couplingErrorFlow UR UL = 0 ∧ couplingErrorPressure α ρ β1 A01 β2 A02 UR UL = 0 := by
  obtain ⟨UR, UL, hUR, hUL, hQ, hcpl, hrel⟩ :=
    exists_pos_flow_isOneToOneCoupling β1 hα hρ hA01 hA02 hβ2
  have herr := (couplingErrors_eq_zero_iff_isOneToOneCoupling α ρ β1 A01 β2 A02 UR UL).mpr hcpl
  exact ⟨UR, UL, hUR, hUL, hQ, hcpl, hrel, herr.1, herr.2⟩

/-- Comprehensive joint intended-domain verification on the physiological human aorta benchmark:
establishes (1) `0 < aortaBeta`, (2) strict hyperbolicity for `α = 1` and `α = 11 / 10` (`ψ = 9`)
at every flow rate `Q`, (3) positivity and minimal subcharacteristic stability of
`lam = waveSpeedPlus 1 aortaDensity aortaBeta (aortaAreaRef, 0)` and CFL stability of
`cflTimeStep ν aortaDx lam` for `ν = 1` and `ν = 1 / 5`, (4) tridiagonality and unique solvability
of `viscoelasticSystemMatrix` with `aortaViscoelasticGamma`, and (5) strict wall-stiffness
positivity, ordering, and non-vacuous positive-flow (`Q > 0`) zero-error coupled equilibria for
both the discontinuous-area (`1.25 A_0` vs `0.75 A_0`) and discontinuous-Young-modulus
(`1.25 E` vs `1.75 E`) coupled aorta benchmarks. -/
theorem aortaBenchmark_joint_intended_domain :
    let lam := waveSpeedPlus 1 aortaDensity aortaBeta (aortaAreaRef, 0)
    let A01 := (1.25 : ℝ) * aortaAreaRef; let A02 := (0.75 : ℝ) * aortaAreaRef
    let βA1 := wallStiffness aortaWallThickness aortaYoungModulus aortaPoissonRatio A01
    let βA2 := wallStiffness aortaWallThickness aortaYoungModulus aortaPoissonRatio A02
    let E1 := (1.25 : ℝ) * aortaYoungModulus; let E2 := (1.75 : ℝ) * aortaYoungModulus
    let βE1 := wallStiffness aortaWallThickness E1 aortaPoissonRatio aortaAreaRef
    let βE2 := wallStiffness aortaWallThickness E2 aortaPoissonRatio aortaAreaRef
    0 < aortaBeta ∧
      (∀ Q : ℝ,
        waveSpeedMinus 1 aortaDensity aortaBeta (aortaAreaRef, Q) <
            waveSpeedPlus 1 aortaDensity aortaBeta (aortaAreaRef, Q) ∧
          waveSpeedMinus (11 / 10) aortaDensity aortaBeta (aortaAreaRef, Q) <
            waveSpeedPlus (11 / 10) aortaDensity aortaBeta (aortaAreaRef, Q)) ∧
      0 < lam ∧ IsSubcharacteristicSpeed 1 aortaDensity aortaBeta (aortaAreaRef, 0) lam ∧
      SatisfiesCFLCondition (cflTimeStep 1 aortaDx lam) aortaDx lam 1 ∧
      SatisfiesCFLCondition (cflTimeStep (1 / 5) aortaDx lam) aortaDx lam (1 / 5) ∧
      0 < aortaViscoelasticGamma ∧
      (∀ (N : ℕ) (ν : ℝ), (ν = 1 ∨ ν = 1 / 5) →
        ∀ (A_n : Fin N → ℝ), (∀ k, 0 < A_n k) → ∀ (rhs : Fin N → ℝ),
          let dt := cflTimeStep ν aortaDx lam
          (viscoelasticSystemMatrix dt aortaDx aortaViscoelasticGamma
              aortaDensity aortaAreaRef A_n).IsTridiagonal ∧
            ∃! QNext : Fin N → ℝ, (viscoelasticSystemMatrix dt aortaDx aortaViscoelasticGamma
              aortaDensity aortaAreaRef A_n).mulVec QNext = rhs) ∧
      (0 < βA1 ∧ 0 < βA2 ∧ βA1 < βA2 ∧
        ∃ UR UL : ℝ × ℝ, 0 < UR.1 ∧ 0 < UL.1 ∧ 0 < UR.2 ∧
          IsOneToOneCoupling 1 aortaDensity βA1 A01 βA2 A02 UR UL ∧
          IsOneToOneRelaxationFluxCoupling 1 aortaDensity βA1 A01 βA2 A02
            UR (flowFlux 1 aortaDensity 0 βA1 A01 UR) UL (flowFlux 1 aortaDensity 0 βA2 A02 UL) ∧
          couplingErrorFlow UR UL = 0 ∧
          couplingErrorPressure 1 aortaDensity βA1 A01 βA2 A02 UR UL = 0) ∧
      (0 < βE1 ∧ 0 < βE2 ∧ βE1 < βE2 ∧
        ∃ UR UL : ℝ × ℝ, 0 < UR.1 ∧ 0 < UL.1 ∧ 0 < UR.2 ∧
          IsOneToOneCoupling 1 aortaDensity βE1 aortaAreaRef βE2 aortaAreaRef UR UL ∧
          IsOneToOneRelaxationFluxCoupling 1 aortaDensity βE1 aortaAreaRef βE2 aortaAreaRef
            UR (flowFlux 1 aortaDensity 0 βE1 aortaAreaRef UR)
            UL (flowFlux 1 aortaDensity 0 βE2 aortaAreaRef UL) ∧
          couplingErrorFlow UR UL = 0 ∧
          couplingErrorPressure 1 aortaDensity βE1 aortaAreaRef βE2 aortaAreaRef UR UL = 0) := by
  have hsub0 := aortaWaveSpeedPlus_subcharacteristic
    (waveSpeedPlus 1 aortaDensity aortaBeta (aortaAreaRef, 0))
  have hlam_pos := hsub0.1; have hlam_sub := hsub0.2.mpr le_rfl
  have hcfl1 := (satisfiesCFLCondition_cflTimeStep_of_isSubcharacteristicSpeed
    hlam_sub one_pos le_rfl aortaDx_pos hlam_pos).1
  have hcfl2 := (satisfiesCFLCondition_cflTimeStep_of_isSubcharacteristicSpeed
    hlam_sub (by norm_num : (0 : ℝ) < 1 / 5) (by norm_num : (1 / 5 : ℝ) ≤ 1)
    aortaDx_pos hlam_pos).1
  have hA01_pos : 0 < (1.25 : ℝ) * aortaAreaRef := by norm_num [aortaAreaRef_def]
  have hA02_pos : 0 < (0.75 : ℝ) * aortaAreaRef := by norm_num [aortaAreaRef_def]
  have hβA1_pos := wallStiffness_pos aortaWallThickness_pos aortaYoungModulus_pos
    abs_aortaPoissonRatio_lt_one hA01_pos
  have hβA2_pos := wallStiffness_pos aortaWallThickness_pos aortaYoungModulus_pos
    abs_aortaPoissonRatio_lt_one hA02_pos
  have hβA_lt := wallStiffness_lt_of_area_lt aortaWallThickness_pos aortaYoungModulus_pos
    abs_aortaPoissonRatio_lt_one hA02_pos
    (by norm_num [aortaAreaRef_def] : (0.75 : ℝ) * aortaAreaRef < (1.25 : ℝ) * aortaAreaRef)
  have hE1_pos : 0 < (1.25 : ℝ) * aortaYoungModulus := by norm_num [aortaYoungModulus_def]
  have hE2_pos : 0 < (1.75 : ℝ) * aortaYoungModulus := by norm_num [aortaYoungModulus_def]
  have hElt : (1.25 : ℝ) * aortaYoungModulus < (1.75 : ℝ) * aortaYoungModulus := by
    norm_num [aortaYoungModulus_def]
  refine ⟨aortaBeta_pos, fun Q ↦ ⟨waveSpeedMinus_lt_waveSpeedPlus le_rfl aortaDensity_pos
      aortaBeta_pos (U := (aortaAreaRef, Q)) aortaAreaRef_pos,
    waveSpeedMinus_lt_waveSpeedPlus (by norm_num) aortaDensity_pos aortaBeta_pos
      (U := (aortaAreaRef, Q)) aortaAreaRef_pos⟩,
    hlam_pos, hlam_sub, hcfl1, hcfl2, aortaViscoelasticGamma_pos, ?_,
    ⟨hβA1_pos, hβA2_pos, hβA_lt, coupledEquilibrium_pos_flow _ one_pos aortaDensity_pos
      hA01_pos hA02_pos.le hβA2_pos⟩,
    ⟨wallStiffness_pos aortaWallThickness_pos hE1_pos abs_aortaPoissonRatio_lt_one aortaAreaRef_pos,
      wallStiffness_pos aortaWallThickness_pos hE2_pos abs_aortaPoissonRatio_lt_one
        aortaAreaRef_pos,
      wallStiffness_lt_of_young_lt aortaWallThickness_pos abs_aortaPoissonRatio_lt_one
        aortaAreaRef_pos hElt,
      coupledEquilibrium_pos_flow _ one_pos aortaDensity_pos aortaAreaRef_pos
        aortaAreaRef_pos.le (wallStiffness_pos aortaWallThickness_pos hE2_pos
          abs_aortaPoissonRatio_lt_one aortaAreaRef_pos)⟩⟩
  intro N ν hν A_n hAn rhs
  have hν_pos : 0 < ν := by rcases hν with rfl | rfl <;> norm_num
  have hdt_pos := cflTimeStep_pos hν_pos aortaDx_pos hlam_pos
  exact ⟨isTridiagonal_viscoelasticSystemMatrix _ _ _ _ _ A_n,
    existsUnique_mulVec_viscoelasticSystemMatrix hdt_pos.le aortaDx_pos
      aortaViscoelasticGamma_pos.le aortaDensity_pos aortaAreaRef_pos (fun k ↦ (hAn k).le) rhs⟩

end Papers.arxiv_2501_16115.Hemodynamics

end
