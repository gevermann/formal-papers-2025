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

public import Papers.arxiv_2501_16115.NetworkCoupling

/-!
# Relaxation Boundary Conditions, Non-Reflecting Invariants, and Second-Order Stencils

Formalization of boundary conditions for the Jin--Xin relaxation and Lax--Friedrichs discretization
of one-dimensional blood flow on bounded vessel segments: relaxation Lax-curve boundary traces and
outgoing characteristic invariance, bounded-grid finite-volume mass balance, flow-form and
velocity-form system left eigenvectors and non-reflecting boundary conditions, prescribed boundary
pressure and velocity solvers (including unconditional existence and uniqueness of the positive
quartic boundary area root), reflecting wall and beating-heart systolic/diastolic inlet conditions,
and second-order three-point non-reflecting boundary discretizations.

## Main declarations

- **Relaxation boundary traces, bounded grid & Neumann BCs**: `IsLeftRelaxationBoundaryTrace`,
  `IsRightRelaxationBoundaryTrace`, `leftBoundaryFlux`, `rightBoundaryFlux`,
  `isLeftRelaxationBoundaryTrace_iff_relaxCharMinus_eq`,
  `isRightRelaxationBoundaryTrace_iff_relaxCharPlus_eq`, `extendBoundedCells`,
  `boundedLimitSchemeStep`, `sum_boundedLimitSchemeStep_flowSource_fst`,
  `isLeftRelaxationBoundaryTrace_neumann`, `isRightRelaxationBoundaryTrace_neumann`,
  `sum_boundedLimitSchemeStep_neumann_eq`.
- **Left eigenvectors & non-reflecting boundary conditions**: `flowLeftEigvecMinus`,
  `flowLeftEigvecPlus`, `vecMul_flowLeftEigvecMinus`, `vecMul_flowLeftEigvecPlus`,
  `linearIndependent_flowLeftEigvec`, `waveSpeed_subsonic_signs`, `IsLeftNonReflectingCont`,
  `IsRightNonReflectingCont`, `IsLeftNonReflectingFluxDiff`, `IsRightNonReflectingFluxDiff`,
  `IsLeftNonReflectingFlow`, `IsRightNonReflectingFlow`,
  `isLeftNonReflectingFluxDiff_iff_isLeftNonReflectingFlow`,
  `isRightNonReflectingFluxDiff_iff_isRightNonReflectingFlow`, `IsLeftNonReflectingFlowPrinted`,
  `IsRightNonReflectingFlowPrinted`, `leftNonReflectingFlowPrinted_aorta_counterexample`,
  `rightNonReflectingFlowPrinted_aorta_counterexample`, `velLeftEigvecMinus`, `velLeftEigvecPlus`,
  `vecMul_velLeftEigvecMinus`, `vecMul_velLeftEigvecPlus`, `IsLeftNonReflectingVelFluxDiff`,
  `IsRightNonReflectingVelFluxDiff`, `IsLeftNonReflectingVel`, `IsRightNonReflectingVel`,
  `isLeftNonReflectingVelFluxDiff_iff_isLeftNonReflectingVel`,
  `isRightNonReflectingVelFluxDiff_iff_isRightNonReflectingVel`, `IsRightNonReflectingVelPrinted`,
  `rightNonReflectingVelPrinted_aorta_counterexample`.
- **Prescribed pressure, prescribed velocity, reflecting wall & beating-heart inlet**:
  `leftPrescribedAreaFlowOne`, `rightPrescribedAreaFlowOne`,
  `existsUnique_leftPrescribedPressure_flowOne`, `existsUnique_rightPrescribedPressure_flowOne`,
  `leftPrescribedAreaVel`, `rightPrescribedAreaVel`, `leftPrescribedAreaQuadLHS`,
  `rightPrescribedAreaQuadLHS`, `isLeftNonReflectingFlow_iff_leftPrescribedAreaQuadLHS_eq_zero`,
  `isRightNonReflectingFlow_iff_rightPrescribedAreaQuadLHS_eq_zero`, `leftPrescribedVelQuartic`,
  `rightPrescribedVelQuartic`, `isLeftNonReflectingVel_iff_leftPrescribedVelQuartic_eq_zero`,
  `isLeftNonReflectingVel_pow_four_iff`,
  `isRightNonReflectingVel_iff_rightPrescribedVelQuartic_eq_zero`,
  `existsUnique_pos_area_isLeftNonReflectingVel`, `existsUnique_pos_area_isRightNonReflectingVel`,
  `isLeftNonReflectingFlow_reflecting_iff`, `isRightNonReflectingFlow_reflecting_iff`,
  `nonReflectingFlow_rest_self`, `pulseInletPressure`, `IsBeatingHeartLeftBoundary`,
  `existsUnique_aorta_beatingHeartLeftBoundary`.
- **Second-order non-reflecting boundary conditions**: `threePointForwardDiff`,
  `threePointBackwardDiff`, `threePointForwardDiff_quadratic_exact`,
  `threePointBackwardDiff_quadratic_exact`, `IsLeftSecondOrderNonReflectingFlux`,
  `IsRightSecondOrderNonReflectingFlux`, `IsLeftSecondOrderNonReflectingFlow`,
  `IsRightSecondOrderNonReflectingFlow`, `isLeftSecondOrderNonReflectingFlux_iff_flow`,
  `isRightSecondOrderNonReflectingFlux_iff_flow`, `IsLeftSecondOrderNonReflectingFlowPrinted`,
  `leftSecondOrderNonReflectingFlowPrinted_aorta_counterexample`.

## Source correspondence

Formalizes Section 4 (`\label{sec:BC}`, lines 281--330), Section 6.1 (lines 443 and 449), and
Appendix A (`\label{sec:boundary2}`, lines 548--563) of Beckers and Kolbe, *The Lax--Friedrichs
method in one-dimensional hemodynamics* (`arXiv:2501.16115v1`):
- Section 4 (`\label{eq:laxcurves}`, `\label{fig:boundarystates}`) and Section 6.1 (line 443):
  `IsLeftRelaxationBoundaryTrace`, `IsRightRelaxationBoundaryTrace`, `leftBoundaryFlux`,
  `rightBoundaryFlux`, `extendBoundedCells`, `boundedLimitSchemeStep`, and Neumann BCs.
- Section 4.1 (`\label{eq:nonreflecting}`, `\label{eq:nonreflectingdifference}`,
  `\label{eq:nonreflectingQ}`, `\label{eq:nonreflectingu}`): `flowLeftEigvecMinus`,
  `flowLeftEigvecPlus`, `IsLeftNonReflectingCont`, `IsRightNonReflectingCont`,
  `IsLeftNonReflectingFluxDiff`, `IsRightNonReflectingFluxDiff`, `IsLeftNonReflectingFlow`,
  `IsRightNonReflectingFlow`, `IsLeftNonReflectingFlowPrinted`, `IsRightNonReflectingFlowPrinted`,
  `velLeftEigvecMinus`, `velLeftEigvecPlus`, `IsLeftNonReflectingVel`, `IsRightNonReflectingVel`,
  `IsRightNonReflectingVelPrinted`.
- Section 4.2 (lines 323--330) and Section 6.1 (line 449): `leftPrescribedAreaFlowOne`,
  `rightPrescribedAreaFlowOne`, `leftPrescribedAreaVel`, `rightPrescribedAreaVel`,
  `leftPrescribedAreaQuadLHS`, `rightPrescribedAreaQuadLHS`, `leftPrescribedVelQuartic`,
  `rightPrescribedVelQuartic`, `existsUnique_pos_area_isLeftNonReflectingVel`,
  `existsUnique_pos_area_isRightNonReflectingVel`, `pulseInletPressure`,
  `IsBeatingHeartLeftBoundary`.
- Appendix A (`\label{sec:boundary2}`, lines 548--563): `threePointForwardDiff`,
  `threePointBackwardDiff`, `IsLeftSecondOrderNonReflectingFlux`,
  `IsRightSecondOrderNonReflectingFlux`, `IsLeftSecondOrderNonReflectingFlow`,
  `IsRightSecondOrderNonReflectingFlow`, `IsLeftSecondOrderNonReflectingFlowPrinted`.

-/

@[expose] public section

namespace Papers.arxiv_2501_16115.Hemodynamics

open scoped Matrix

/-! ### 1. Relaxation Boundary Traces, Bounded-Domain Step, Mass Balance, and Neumann BCs -/

/-- Left-boundary Jin--Xin relaxation trace condition `V_L - V_1 = λ • (U_L - U_1)`. -/
def IsLeftRelaxationBoundaryTrace (lam : ℝ) (UL VL U1 V1 : ℝ × ℝ) : Prop :=
  VL - V1 = lam • (UL - U1)
theorem isLeftRelaxationBoundaryTrace_def (lam : ℝ) (UL VL U1 V1 : ℝ × ℝ) :
    IsLeftRelaxationBoundaryTrace lam UL VL U1 V1 ↔ VL - V1 = lam • (UL - U1) := Iff.rfl
@[simp, grind =] theorem isLeftRelaxationBoundaryTrace_iff (lam : ℝ) (UL VL U1 V1 : ℝ × ℝ) :
    IsLeftRelaxationBoundaryTrace lam UL VL U1 V1 ↔ VL - V1 = lam • (UL - U1) := Iff.rfl

/-- Right-boundary Jin--Xin relaxation trace condition `V_R - V_N = λ • (U_N - U_R)`. -/
def IsRightRelaxationBoundaryTrace (lam : ℝ) (UN VN UR VR : ℝ × ℝ) : Prop :=
  VR - VN = lam • (UN - UR)
theorem isRightRelaxationBoundaryTrace_def (lam : ℝ) (UN VN UR VR : ℝ × ℝ) :
    IsRightRelaxationBoundaryTrace lam UN VN UR VR ↔ VR - VN = lam • (UN - UR) := Iff.rfl
@[simp, grind =] theorem isRightRelaxationBoundaryTrace_iff (lam : ℝ) (UN VN UR VR : ℝ × ℝ) :
    IsRightRelaxationBoundaryTrace lam UN VN UR VR ↔ VR - VN = lam • (UN - UR) := Iff.rfl

/-- Explicit left-boundary auxiliary flux `V_L = V_1 + λ • (U_L - U_1)`. -/
def leftBoundaryFlux (lam : ℝ) (UL U1 V1 : ℝ × ℝ) : ℝ × ℝ := V1 + lam • (UL - U1)
theorem leftBoundaryFlux_def (lam : ℝ) (UL U1 V1 : ℝ × ℝ) :
    leftBoundaryFlux lam UL U1 V1 = V1 + lam • (UL - U1) := rfl
@[simp, grind =] theorem leftBoundaryFlux_fst (lam : ℝ) (UL U1 V1 : ℝ × ℝ) :
    (leftBoundaryFlux lam UL U1 V1).1 = V1.1 + lam * (UL.1 - U1.1) := rfl
@[simp, grind =] theorem leftBoundaryFlux_snd (lam : ℝ) (UL U1 V1 : ℝ × ℝ) :
    (leftBoundaryFlux lam UL U1 V1).2 = V1.2 + lam * (UL.2 - U1.2) := rfl
@[simp, grind =] theorem leftBoundaryFlux_self (lam : ℝ) (U1 V1 : ℝ × ℝ) :
    leftBoundaryFlux lam U1 U1 V1 = V1 := by ext <;> simp [leftBoundaryFlux_def]

/-- Explicit right-boundary auxiliary flux `V_R = V_N + λ • (U_N - U_R)`. -/
def rightBoundaryFlux (lam : ℝ) (UN VN UR : ℝ × ℝ) : ℝ × ℝ := VN + lam • (UN - UR)
theorem rightBoundaryFlux_def (lam : ℝ) (UN VN UR : ℝ × ℝ) :
    rightBoundaryFlux lam UN VN UR = VN + lam • (UN - UR) := rfl
@[simp, grind =] theorem rightBoundaryFlux_fst (lam : ℝ) (UN VN UR : ℝ × ℝ) :
    (rightBoundaryFlux lam UN VN UR).1 = VN.1 + lam * (UN.1 - UR.1) := rfl
@[simp, grind =] theorem rightBoundaryFlux_snd (lam : ℝ) (UN VN UR : ℝ × ℝ) :
    (rightBoundaryFlux lam UN VN UR).2 = VN.2 + lam * (UN.2 - UR.2) := rfl
@[simp, grind =] theorem rightBoundaryFlux_self (lam : ℝ) (UN VN : ℝ × ℝ) :
    rightBoundaryFlux lam UN VN UN = VN := by ext <;> simp [rightBoundaryFlux_def]

/-- `IsLeftRelaxationBoundaryTrace` holds iff `VL = leftBoundaryFlux lam UL U1 V1`. -/
theorem isLeftRelaxationBoundaryTrace_iff_eq_leftBoundaryFlux (lam : ℝ) (UL VL U1 V1 : ℝ × ℝ) :
    IsLeftRelaxationBoundaryTrace lam UL VL U1 V1 ↔ VL = leftBoundaryFlux lam UL U1 V1 := by
  rw [isLeftRelaxationBoundaryTrace_iff, leftBoundaryFlux_def, sub_eq_iff_eq_add', add_comm]

/-- `leftBoundaryFlux` satisfies `IsLeftRelaxationBoundaryTrace`. -/
theorem isLeftRelaxationBoundaryTrace_leftBoundaryFlux (lam : ℝ) (UL U1 V1 : ℝ × ℝ) :
    IsLeftRelaxationBoundaryTrace lam UL (leftBoundaryFlux lam UL U1 V1) U1 V1 :=
  (isLeftRelaxationBoundaryTrace_iff_eq_leftBoundaryFlux lam UL _ U1 V1).mpr rfl

/-- `IsRightRelaxationBoundaryTrace` holds iff `VR = rightBoundaryFlux lam UN VN UR`. -/
theorem isRightRelaxationBoundaryTrace_iff_eq_rightBoundaryFlux (lam : ℝ) (UN VN UR VR : ℝ × ℝ) :
    IsRightRelaxationBoundaryTrace lam UN VN UR VR ↔ VR = rightBoundaryFlux lam UN VN UR := by
  rw [isRightRelaxationBoundaryTrace_iff, rightBoundaryFlux_def, sub_eq_iff_eq_add', add_comm]

/-- `rightBoundaryFlux` satisfies `IsRightRelaxationBoundaryTrace`. -/
theorem isRightRelaxationBoundaryTrace_rightBoundaryFlux (lam : ℝ) (UN VN UR : ℝ × ℝ) :
    IsRightRelaxationBoundaryTrace lam UN VN UR (rightBoundaryFlux lam UN VN UR) :=
  (isRightRelaxationBoundaryTrace_iff_eq_rightBoundaryFlux lam UN VN UR _).mpr rfl

/-- Equivalence between `IsLeftRelaxationBoundaryTrace` and outgoing `relaxCharMinus` invariance. -/
theorem isLeftRelaxationBoundaryTrace_iff_relaxCharMinus_eq (lam : ℝ) (UL VL U1 V1 : ℝ × ℝ) :
    IsLeftRelaxationBoundaryTrace lam UL VL U1 V1 ↔
      relaxCharMinus lam UL VL = relaxCharMinus lam U1 V1 := by
  rw [isLeftRelaxationBoundaryTrace_iff, Prod.ext_iff, Prod.ext_iff,
    relaxCharMinus_fst, relaxCharMinus_fst, relaxCharMinus_snd, relaxCharMinus_snd]
  simp only [Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩

/-- Equivalence between `IsRightRelaxationBoundaryTrace` and outgoing `relaxCharPlus` invariance. -/
theorem isRightRelaxationBoundaryTrace_iff_relaxCharPlus_eq (lam : ℝ) (UN VN UR VR : ℝ × ℝ) :
    IsRightRelaxationBoundaryTrace lam UN VN UR VR ↔
      relaxCharPlus lam UR VR = relaxCharPlus lam UN VN := by
  rw [isRightRelaxationBoundaryTrace_iff, Prod.ext_iff, Prod.ext_iff,
    relaxCharPlus_fst, relaxCharPlus_fst, relaxCharPlus_snd, relaxCharPlus_snd]
  simp only [Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩

/-- Under `IsLeftRelaxationBoundaryTrace`, the interface numerical flux `F_{1/2}` equals `VL`. -/
theorem IsLeftRelaxationBoundaryTrace.relaxationNumFlux_eq {lam : ℝ} {UL VL U1 V1 : ℝ × ℝ}
    (h : IsLeftRelaxationBoundaryTrace lam UL VL U1 V1) : relaxationNumFlux lam UL VL U1 V1 = VL :=
  relaxationNumFlux_eq_left_of_sub_eq h

/-- Under `IsRightRelaxationBoundaryTrace`, the interface numerical flux `F_{N+1/2}` equals `VR`. -/
theorem IsRightRelaxationBoundaryTrace.relaxationNumFlux_eq {lam : ℝ} {UN VN UR VR : ℝ × ℝ}
    (h : IsRightRelaxationBoundaryTrace lam UN VN UR VR) : relaxationNumFlux lam UN VN UR VR = VR :=
  relaxationNumFlux_eq_right_of_sub_eq h

/-- Homogeneous Neumann left-boundary state `(U1, V1)` satisfies `IsLeftRelaxationBoundaryTrace`. -/
theorem isLeftRelaxationBoundaryTrace_neumann (lam : ℝ) (U1 V1 : ℝ × ℝ) :
    IsLeftRelaxationBoundaryTrace lam U1 V1 U1 V1 := by simp [isLeftRelaxationBoundaryTrace_iff]

/-- Homogeneous Neumann right-boundary state `(UN, VN)` satisfies `IsRightRelaxationBoundaryTrace`.
-/
theorem isRightRelaxationBoundaryTrace_neumann (lam : ℝ) (UN VN : ℝ × ℝ) :
    IsRightRelaxationBoundaryTrace lam UN VN UN VN := by simp [isRightRelaxationBoundaryTrace_iff]

/-- Extension of `W : Fin N → ℝ × ℝ` to `ℤ` using ghost states `WL` (`j < 0`) and `WR` (`N ≤ j`). -/
def extendBoundedCells {N : ℕ} (WL WR : ℝ × ℝ) (W : Fin N → ℝ × ℝ) (j : ℤ) : ℝ × ℝ :=
  if j < 0 then WL else if h : j.natAbs < N then W ⟨j.natAbs, h⟩ else WR
theorem extendBoundedCells_def {N : ℕ} (WL WR : ℝ × ℝ) (W : Fin N → ℝ × ℝ) (j : ℤ) :
    extendBoundedCells WL WR W j =
      if j < 0 then WL else if h : j.natAbs < N then W ⟨j.natAbs, h⟩ else WR := rfl
@[simp, grind =] theorem extendBoundedCells_coe {N : ℕ} (WL WR : ℝ × ℝ)
    (W : Fin N → ℝ × ℝ) (i : Fin N) : extendBoundedCells WL WR W i = W i := by
  simp [extendBoundedCells_def, not_lt.mpr (Int.natCast_nonneg i.val)]
@[simp, grind =] theorem extendBoundedCells_of_neg {N : ℕ} (WL WR : ℝ × ℝ)
    (W : Fin N → ℝ × ℝ) {j : ℤ} (hj : j < 0) : extendBoundedCells WL WR W j = WL := by
  simp [extendBoundedCells_def, hj]
@[simp, grind =] theorem extendBoundedCells_of_ge {N : ℕ} (WL WR : ℝ × ℝ)
    (W : Fin N → ℝ × ℝ) {j : ℤ} (hj : (N : ℤ) ≤ j) : extendBoundedCells WL WR W j = WR := by
  have hj0 : ¬ j < 0 := not_lt.mpr ((Int.natCast_nonneg N).trans hj)
  simp [extendBoundedCells_def, hj0, show ¬ j.natAbs < N by omega]

/-- Relaxation-limit finite-volume step on a bounded `N`-cell domain with boundary states
`(UL, VL)` and `(UR, VR)`. -/
noncomputable def boundedLimitSchemeStep {N : ℕ} (dt dx lam : ℝ) (S : ℝ × ℝ → ℝ × ℝ)
    (UL VL UR VR : ℝ × ℝ) (U V : Fin N → ℝ × ℝ) (i : Fin N) : ℝ × ℝ :=
  limitSchemeStep dt dx lam S (extendBoundedCells UL UR U) (extendBoundedCells VL VR V) i
theorem boundedLimitSchemeStep_def {N : ℕ} (dt dx lam : ℝ) (S : ℝ × ℝ → ℝ × ℝ)
    (UL VL UR VR : ℝ × ℝ) (U V : Fin N → ℝ × ℝ) (i : Fin N) :
    boundedLimitSchemeStep dt dx lam S UL VL UR VR U V i =
      limitSchemeStep dt dx lam S (extendBoundedCells UL UR U) (extendBoundedCells VL VR V) i := rfl

private lemma sum_fin_eq_sum_Icc_int {N : ℕ} (f : ℤ → ℝ) :
    (∑ i : Fin N, f i) = ∑ j ∈ Finset.Icc (0 : ℤ) ((N : ℤ) - 1), f j := by
  refine Finset.sum_bij (fun (i : Fin N) _ ↦ (i : ℤ))
    (fun i _ ↦ by rw [Finset.mem_Icc]; omega) (fun _ _ _ _ h ↦ Fin.ext (Int.ofNat.inj h)) ?_
    (fun _ _ ↦ rfl)
  intro j hj; rw [Finset.mem_Icc] at hj
  exact ⟨⟨j.natAbs, by omega⟩, Finset.mem_univ _, by dsimp; omega⟩

/-- Exact discrete mass balance of `boundedLimitSchemeStep` over all `N` cells (`0 < N`). -/
theorem sum_boundedLimitSchemeStep_flowSource_fst {N : ℕ} (hN : 0 < N)
    (dt dx lam : ℝ) (S_v : ℝ → ℝ → ℝ) (UL VL UR VR : ℝ × ℝ) (U V : Fin N → ℝ × ℝ)
    (hL : IsLeftRelaxationBoundaryTrace lam UL VL (U ⟨0, hN⟩) (V ⟨0, hN⟩))
    (hR : IsRightRelaxationBoundaryTrace lam
      (U ⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩) (V ⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩) UR VR) :
    ∑ i : Fin N, (boundedLimitSchemeStep dt dx lam (flowSource S_v) UL VL UR VR U V i).1 =
      (∑ i : Fin N, (U i).1) - (dt / dx) * (VR.1 - VL.1) := by
  let Uext := extendBoundedCells UL UR U; let Vext := extendBoundedCells VL VR V
  have hsum2 : ∑ j ∈ Finset.Icc (0 : ℤ) ((N : ℤ) - 1), (Uext j).1 = ∑ i : Fin N, (U i).1 := by
    rw [← sum_fin_eq_sum_Icc_int (N := N) (fun j ↦ (Uext j).1)]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [Uext]
  simp_rw [boundedLimitSchemeStep_def]
  rw [sum_fin_eq_sum_Icc_int (N := N)
      (fun j ↦ (limitSchemeStep dt dx lam (flowSource S_v) Uext Vext j).1),
    sum_Icc_limitSchemeStep_flowSource_fst dt dx lam S_v Uext Vext (by omega), hsum2]
  let i0 : Fin N := ⟨0, hN⟩; let iLast : Fin N := ⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩
  have hL_coe : (N : ℤ) - 1 = (iLast : ℤ) := by dsimp [iLast]; omega
  dsimp only [Uext, Vext]
  rw [show extendBoundedCells UL UR U ((N : ℤ) - 1) = U iLast by
      rw [hL_coe]; exact extendBoundedCells_coe ..,
    show extendBoundedCells VL VR V ((N : ℤ) - 1) = V iLast by
      rw [hL_coe]; exact extendBoundedCells_coe ..,
    extendBoundedCells_of_ge UL UR U (by omega), extendBoundedCells_of_ge VL VR V (by omega),
    extendBoundedCells_of_neg UL UR U (by omega), extendBoundedCells_of_neg VL VR V (by omega),
    show extendBoundedCells UL UR U 0 = U i0 from extendBoundedCells_coe UL UR U i0,
    show extendBoundedCells VL VR V 0 = V i0 from extendBoundedCells_coe VL VR V i0,
    hR.relaxationNumFlux_eq, hL.relaxationNumFlux_eq]

/-- Exact discrete mass conservation under homogeneous Neumann boundaries with `V_1^A = V_N^A`. -/
theorem sum_boundedLimitSchemeStep_neumann_eq {N : ℕ} (hN : 0 < N)
    (dt dx lam : ℝ) (S_v : ℝ → ℝ → ℝ) (U V : Fin N → ℝ × ℝ)
    (hV : (V ⟨0, hN⟩).1 = (V ⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩).1) :
    ∑ i : Fin N, (boundedLimitSchemeStep dt dx lam (flowSource S_v) (U ⟨0, hN⟩) (V ⟨0, hN⟩)
        (U ⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩) (V ⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩) U V i).1 =
      ∑ i : Fin N, (U i).1 := by
  rw [sum_boundedLimitSchemeStep_flowSource_fst hN dt dx lam S_v _ _ _ _ U V
    (isLeftRelaxationBoundaryTrace_neumann lam _ _)
    (isRightRelaxationBoundaryTrace_neumann lam _ _), hV, sub_self, mul_zero, sub_zero]

/-! ### 2. System Left Eigenvectors and Non-Reflecting Boundary Conditions -/

/-- Left eigenvector `l_1(U) = (-λ_+(U), 1)` for `waveSpeedMinus` of `flowJacobian`. -/
noncomputable def flowLeftEigvecMinus (α ρ β : ℝ) (U : ℝ × ℝ) : Fin 2 → ℝ :=
  ![-waveSpeedPlus α ρ β U, 1]
theorem flowLeftEigvecMinus_def (α ρ β : ℝ) (U : ℝ × ℝ) :
    flowLeftEigvecMinus α ρ β U = ![-waveSpeedPlus α ρ β U, 1] := rfl
@[simp, grind =] theorem flowLeftEigvecMinus_zero (α ρ β : ℝ) (U : ℝ × ℝ) :
    flowLeftEigvecMinus α ρ β U 0 = -waveSpeedPlus α ρ β U := rfl
@[simp, grind =] theorem flowLeftEigvecMinus_one (α ρ β : ℝ) (U : ℝ × ℝ) :
    flowLeftEigvecMinus α ρ β U 1 = 1 := rfl

/-- Left eigenvector `l_2(U) = (-λ_-(U), 1)` for `waveSpeedPlus` of `flowJacobian`. -/
noncomputable def flowLeftEigvecPlus (α ρ β : ℝ) (U : ℝ × ℝ) : Fin 2 → ℝ :=
  ![-waveSpeedMinus α ρ β U, 1]
theorem flowLeftEigvecPlus_def (α ρ β : ℝ) (U : ℝ × ℝ) :
    flowLeftEigvecPlus α ρ β U = ![-waveSpeedMinus α ρ β U, 1] := rfl
@[simp, grind =] theorem flowLeftEigvecPlus_zero (α ρ β : ℝ) (U : ℝ × ℝ) :
    flowLeftEigvecPlus α ρ β U 0 = -waveSpeedMinus α ρ β U := rfl
@[simp, grind =] theorem flowLeftEigvecPlus_one (α ρ β : ℝ) (U : ℝ × ℝ) :
    flowLeftEigvecPlus α ρ β U 1 = 1 := rfl

/-- `flowLeftEigvecMinus` is everywhere nonzero. -/
theorem flowLeftEigvecMinus_ne_zero (α ρ β : ℝ) (U : ℝ × ℝ) : flowLeftEigvecMinus α ρ β U ≠ 0 := by
  intro h; have h1 := congrFun h 1; simp at h1

/-- `flowLeftEigvecPlus` is everywhere nonzero. -/
theorem flowLeftEigvecPlus_ne_zero (α ρ β : ℝ) (U : ℝ × ℝ) : flowLeftEigvecPlus α ρ β U ≠ 0 := by
  intro h; have h1 := congrFun h 1; simp at h1

private lemma waveSpeedMinus_mul_waveSpeedPlus {α ρ β : ℝ} {U : ℝ × ℝ}
    (hD : 0 ≤ waveSpeedDiscriminant α ρ β U) :
    waveSpeedMinus α ρ β U * waveSpeedPlus α ρ β U = α * (U.2 / U.1) ^ 2 - β * √U.1 / (2 * ρ) := by
  rw [waveSpeedMinus_def, waveSpeedPlus_def]
  calc (α * (U.2 / U.1) - √(waveSpeedDiscriminant α ρ β U)) *
        (α * (U.2 / U.1) + √(waveSpeedDiscriminant α ρ β U))
      = (α * (U.2 / U.1)) ^ 2 - √(waveSpeedDiscriminant α ρ β U) ^ 2 := by ring
    _ = α * (U.2 / U.1) ^ 2 - β * √U.1 / (2 * ρ) := by
        rw [Real.sq_sqrt hD, waveSpeedDiscriminant_def]; ring

/-- Left-eigenvector identity `l_1(U)^T DF(U) = λ_-(U) l_1(U)^T` (`0 ≤ waveSpeedDiscriminant`). -/
theorem vecMul_flowLeftEigvecMinus {α ρ β : ℝ} {U : ℝ × ℝ}
    (hD : 0 ≤ waveSpeedDiscriminant α ρ β U) :
    flowLeftEigvecMinus α ρ β U ᵥ* flowJacobian α ρ β U =
      waveSpeedMinus α ρ β U • flowLeftEigvecMinus α ρ β U := by
  ext i; fin_cases i
  · simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_two, Fin.isValue, Fin.zero_eta,
      flowLeftEigvecMinus_zero, flowLeftEigvecMinus_one, flowJacobian_zero_zero,
      flowJacobian_one_zero, Pi.smul_apply, smul_eq_mul]
    linarith [waveSpeedMinus_mul_waveSpeedPlus hD]
  · simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_two, Fin.isValue, Fin.mk_one,
      flowLeftEigvecMinus_zero, flowLeftEigvecMinus_one, flowJacobian_zero_one,
      flowJacobian_one_one, Pi.smul_apply, smul_eq_mul]
    linarith [waveSpeedMinus_add_waveSpeedPlus α ρ β U]

/-- Left-eigenvector identity `l_2(U)^T DF(U) = λ_+(U) l_2(U)^T` (`0 ≤ waveSpeedDiscriminant`). -/
theorem vecMul_flowLeftEigvecPlus {α ρ β : ℝ} {U : ℝ × ℝ}
    (hD : 0 ≤ waveSpeedDiscriminant α ρ β U) :
    flowLeftEigvecPlus α ρ β U ᵥ* flowJacobian α ρ β U =
      waveSpeedPlus α ρ β U • flowLeftEigvecPlus α ρ β U := by
  ext i; fin_cases i
  · simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_two, Fin.isValue, Fin.zero_eta,
      flowLeftEigvecPlus_zero, flowLeftEigvecPlus_one, flowJacobian_zero_zero,
      flowJacobian_one_zero, Pi.smul_apply, smul_eq_mul]
    linarith [waveSpeedMinus_mul_waveSpeedPlus hD]
  · simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_two, Fin.isValue, Fin.mk_one,
      flowLeftEigvecPlus_zero, flowLeftEigvecPlus_one, flowJacobian_zero_one,
      flowJacobian_one_one, Pi.smul_apply, smul_eq_mul]
    linarith [waveSpeedMinus_add_waveSpeedPlus α ρ β U]

/-- Linear independence of `(flowLeftEigvecMinus, flowLeftEigvecPlus)` when `λ_- < λ_+`. -/
theorem linearIndependent_flowLeftEigvec {α ρ β : ℝ} {U : ℝ × ℝ}
    (hlt : waveSpeedMinus α ρ β U < waveSpeedPlus α ρ β U) :
    LinearIndependent ℝ ![flowLeftEigvecMinus α ρ β U, flowLeftEigvecPlus α ρ β U] := by
  refine Fintype.linearIndependent_iff.mpr fun g hg i ↦ ?_
  have h0 := congrFun hg (0 : Fin 2); have h1 := congrFun hg (1 : Fin 2)
  simp only [Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
    Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul, flowLeftEigvecMinus_zero,
    flowLeftEigvecPlus_zero, flowLeftEigvecMinus_one, flowLeftEigvecPlus_one] at h0 h1
  have hg1 : g 1 = -g 0 := by linarith
  rw [hg1] at h0
  have hg0 : g 0 = 0 := (mul_eq_zero.mp (show g 0 *
      (waveSpeedPlus α ρ β U - waveSpeedMinus α ρ β U) = 0 by linarith)).resolve_right
    (sub_pos.mpr hlt).ne'
  fin_cases i <;> simp [hg1, hg0]

/-- Subsonic eigenvalue sign separation `λ_- < 0 < λ_+`. -/
theorem waveSpeed_subsonic_signs {α ρ β : ℝ} {U : ℝ × ℝ}
    (hsub : |α * (U.2 / U.1)| < √(waveSpeedDiscriminant α ρ β U)) :
    waveSpeedMinus α ρ β U < 0 ∧ 0 < waveSpeedPlus α ρ β U := by
  rw [abs_lt] at hsub; rw [waveSpeedMinus_def, waveSpeedPlus_def]; exact ⟨by linarith, by linarith⟩

/-- At rest `U = (A, 0)` with `0 < ρ`, `0 < β`, `0 < A`, `waveSpeedMinus < 0 < waveSpeedPlus`. -/
theorem waveSpeed_signs_zero_flow (α : ℝ) {ρ β A : ℝ} (hρ : 0 < ρ) (hβ : 0 < β) (hA : 0 < A) :
    waveSpeedMinus α ρ β (A, 0) < 0 ∧ 0 < waveSpeedPlus α ρ β (A, 0) := by
  apply waveSpeed_subsonic_signs; rw [waveSpeedDiscriminant_zero_flow]; simp only [zero_div,
    mul_zero, abs_zero]
  exact Real.sqrt_pos.mpr (div_pos (mul_pos hβ (Real.sqrt_pos.mpr hA)) (by positivity))

/-- Continuous PDE left non-reflecting boundary condition `l_1(U_L)^T ∂_x F(U)(a) = 0`. -/
def IsLeftNonReflectingCont (α ρ P_ext β A₀ a : ℝ) (UL : ℝ × ℝ) (U : ℝ → ℝ × ℝ) : Prop :=
  let dF := deriv (fun x ↦ flowFlux α ρ P_ext β A₀ (U x)) a
  dotProduct (flowLeftEigvecMinus α ρ β UL) ![dF.1, dF.2] = 0
theorem isLeftNonReflectingCont_def (α ρ P_ext β A₀ a : ℝ) (UL : ℝ × ℝ) (U : ℝ → ℝ × ℝ) :
    IsLeftNonReflectingCont α ρ P_ext β A₀ a UL U ↔
      let dF := deriv (fun x ↦ flowFlux α ρ P_ext β A₀ (U x)) a
      dotProduct (flowLeftEigvecMinus α ρ β UL) ![dF.1, dF.2] = 0 := Iff.rfl
@[simp, grind =] theorem isLeftNonReflectingCont_iff (α ρ P_ext β A₀ a : ℝ)
    (UL : ℝ × ℝ) (U : ℝ → ℝ × ℝ) : IsLeftNonReflectingCont α ρ P_ext β A₀ a UL U ↔
      let dF := deriv (fun x ↦ flowFlux α ρ P_ext β A₀ (U x)) a
      dotProduct (flowLeftEigvecMinus α ρ β UL) ![dF.1, dF.2] = 0 := Iff.rfl

/-- Continuous PDE right non-reflecting boundary condition `l_2(U_R)^T ∂_x F(U)(b) = 0`. -/
def IsRightNonReflectingCont (α ρ P_ext β A₀ b : ℝ) (UR : ℝ × ℝ) (U : ℝ → ℝ × ℝ) : Prop :=
  let dF := deriv (fun x ↦ flowFlux α ρ P_ext β A₀ (U x)) b
  dotProduct (flowLeftEigvecPlus α ρ β UR) ![dF.1, dF.2] = 0
theorem isRightNonReflectingCont_def (α ρ P_ext β A₀ b : ℝ) (UR : ℝ × ℝ) (U : ℝ → ℝ × ℝ) :
    IsRightNonReflectingCont α ρ P_ext β A₀ b UR U ↔
      let dF := deriv (fun x ↦ flowFlux α ρ P_ext β A₀ (U x)) b
      dotProduct (flowLeftEigvecPlus α ρ β UR) ![dF.1, dF.2] = 0 := Iff.rfl
@[simp, grind =] theorem isRightNonReflectingCont_iff (α ρ P_ext β A₀ b : ℝ)
    (UR : ℝ × ℝ) (U : ℝ → ℝ × ℝ) : IsRightNonReflectingCont α ρ P_ext β A₀ b UR U ↔
      let dF := deriv (fun x ↦ flowFlux α ρ P_ext β A₀ (U x)) b
      dotProduct (flowLeftEigvecPlus α ρ β UR) ![dF.1, dF.2] = 0 := Iff.rfl

/-- Discrete left-boundary flux-difference non-reflecting condition `l_1(U_L)^T (V_1 - V_L) = 0`. -/
def IsLeftNonReflectingFluxDiff (α ρ β : ℝ) (UL VL V1 : ℝ × ℝ) : Prop :=
  dotProduct (flowLeftEigvecMinus α ρ β UL) ![V1.1 - VL.1, V1.2 - VL.2] = 0
theorem isLeftNonReflectingFluxDiff_def (α ρ β : ℝ) (UL VL V1 : ℝ × ℝ) :
    IsLeftNonReflectingFluxDiff α ρ β UL VL V1 ↔
      dotProduct (flowLeftEigvecMinus α ρ β UL) ![V1.1 - VL.1, V1.2 - VL.2] = 0 := Iff.rfl
@[simp, grind =] theorem isLeftNonReflectingFluxDiff_iff (α ρ β : ℝ) (UL VL V1 : ℝ × ℝ) :
    IsLeftNonReflectingFluxDiff α ρ β UL VL V1 ↔
      dotProduct (flowLeftEigvecMinus α ρ β UL) ![V1.1 - VL.1, V1.2 - VL.2] = 0 := Iff.rfl

/-- Discrete right-boundary flux-difference non-reflecting condition `l_2(U_R)^T (V_R - V_N) = 0`.
-/
def IsRightNonReflectingFluxDiff (α ρ β : ℝ) (VN UR VR : ℝ × ℝ) : Prop :=
  dotProduct (flowLeftEigvecPlus α ρ β UR) ![VR.1 - VN.1, VR.2 - VN.2] = 0
theorem isRightNonReflectingFluxDiff_def (α ρ β : ℝ) (VN UR VR : ℝ × ℝ) :
    IsRightNonReflectingFluxDiff α ρ β VN UR VR ↔
      dotProduct (flowLeftEigvecPlus α ρ β UR) ![VR.1 - VN.1, VR.2 - VN.2] = 0 := Iff.rfl
@[simp, grind =] theorem isRightNonReflectingFluxDiff_iff (α ρ β : ℝ) (VN UR VR : ℝ × ℝ) :
    IsRightNonReflectingFluxDiff α ρ β VN UR VR ↔
      dotProduct (flowLeftEigvecPlus α ρ β UR) ![VR.1 - VN.1, VR.2 - VN.2] = 0 := Iff.rfl

/-- Equilibrium specialization `l_1(U_L)^T (F(U_1) - F(U_L)) = 0` of `IsLeftNonReflectingFluxDiff`.
-/
theorem isLeftNonReflectingFluxDiff_flowFlux_iff (α ρ P_ext β A₀ : ℝ) (UL U1 : ℝ × ℝ) :
    IsLeftNonReflectingFluxDiff α ρ β UL
        (flowFlux α ρ P_ext β A₀ UL) (flowFlux α ρ P_ext β A₀ U1) ↔
      dotProduct (flowLeftEigvecMinus α ρ β UL)
        ![(flowFlux α ρ P_ext β A₀ U1).1 - (flowFlux α ρ P_ext β A₀ UL).1,
          (flowFlux α ρ P_ext β A₀ U1).2 - (flowFlux α ρ P_ext β A₀ UL).2] = 0 := Iff.rfl

/-- Equilibrium specialization `l_2(U_R)^T (F(U_R) - F(U_N)) = 0` of `IsRightNonReflectingFluxDiff`.
-/
theorem isRightNonReflectingFluxDiff_flowFlux_iff (α ρ P_ext β A₀ : ℝ) (UN UR : ℝ × ℝ) :
    IsRightNonReflectingFluxDiff α ρ β
        (flowFlux α ρ P_ext β A₀ UN) UR (flowFlux α ρ P_ext β A₀ UR) ↔
      dotProduct (flowLeftEigvecPlus α ρ β UR)
        ![(flowFlux α ρ P_ext β A₀ UR).1 - (flowFlux α ρ P_ext β A₀ UN).1,
          (flowFlux α ρ P_ext β A₀ UR).2 - (flowFlux α ρ P_ext β A₀ UN).2] = 0 := Iff.rfl

/-- Trace-eliminated left non-reflecting condition `Q_1 - Q_L = λ_+(U_L) * (A_1 - A_L)`. -/
def IsLeftNonReflectingFlow (α ρ β : ℝ) (UL U1 : ℝ × ℝ) : Prop :=
  U1.2 - UL.2 = waveSpeedPlus α ρ β UL * (U1.1 - UL.1)
theorem isLeftNonReflectingFlow_def (α ρ β : ℝ) (UL U1 : ℝ × ℝ) :
    IsLeftNonReflectingFlow α ρ β UL U1 ↔
      U1.2 - UL.2 = waveSpeedPlus α ρ β UL * (U1.1 - UL.1) := Iff.rfl
@[simp, grind =] theorem isLeftNonReflectingFlow_iff (α ρ β : ℝ) (UL U1 : ℝ × ℝ) :
    IsLeftNonReflectingFlow α ρ β UL U1 ↔
      U1.2 - UL.2 = waveSpeedPlus α ρ β UL * (U1.1 - UL.1) := Iff.rfl

/-- Trace-eliminated right non-reflecting condition `Q_N - Q_R = λ_-(U_R) * (A_N - A_R)`. -/
def IsRightNonReflectingFlow (α ρ β : ℝ) (UN UR : ℝ × ℝ) : Prop :=
  UN.2 - UR.2 = waveSpeedMinus α ρ β UR * (UN.1 - UR.1)
theorem isRightNonReflectingFlow_def (α ρ β : ℝ) (UN UR : ℝ × ℝ) :
    IsRightNonReflectingFlow α ρ β UN UR ↔
      UN.2 - UR.2 = waveSpeedMinus α ρ β UR * (UN.1 - UR.1) := Iff.rfl
@[simp, grind =] theorem isRightNonReflectingFlow_iff (α ρ β : ℝ) (UN UR : ℝ × ℝ) :
    IsRightNonReflectingFlow α ρ β UN UR ↔
      UN.2 - UR.2 = waveSpeedMinus α ρ β UR * (UN.1 - UR.1) := Iff.rfl

private lemma eigvec_fluxDiff_iff_of_sub_eq {lam : ℝ} (hlam : lam ≠ 0) (s : ℝ)
    {dV dU : ℝ × ℝ} (h : dV = lam • dU) :
    dotProduct ![-s, 1] ![dV.1, dV.2] = 0 ↔ dU.2 = s * dU.1 := by
  rw [h]; simp only [dotProduct, Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero,
    Matrix.cons_val_one, one_mul, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
    show -s * (lam * dU.1) + lam * dU.2 = lam * (dU.2 - s * dU.1) by ring,
    mul_eq_zero, or_iff_right hlam, sub_eq_zero]

/-- Equivalence between `IsLeftNonReflectingFluxDiff` and `IsLeftNonReflectingFlow` (`lam ≠ 0`). -/
theorem isLeftNonReflectingFluxDiff_iff_isLeftNonReflectingFlow
    {α ρ β lam : ℝ} {UL VL U1 V1 : ℝ × ℝ} (hlam : lam ≠ 0)
    (htrace : IsLeftRelaxationBoundaryTrace lam UL VL U1 V1) :
    IsLeftNonReflectingFluxDiff α ρ β UL VL V1 ↔ IsLeftNonReflectingFlow α ρ β UL U1 := by
  have hd : V1 - VL = lam • (U1 - UL) := by
    rw [(isLeftRelaxationBoundaryTrace_iff_eq_leftBoundaryFlux lam UL VL U1 V1).mp htrace,
      leftBoundaryFlux_def]; ext <;> simp <;> ring
  exact eigvec_fluxDiff_iff_of_sub_eq hlam (waveSpeedPlus α ρ β UL) hd

/-- Equivalence between `IsRightNonReflectingFluxDiff` and `IsRightNonReflectingFlow` (`lam ≠ 0`).
-/
theorem isRightNonReflectingFluxDiff_iff_isRightNonReflectingFlow
    {α ρ β lam : ℝ} {UN VN UR VR : ℝ × ℝ} (hlam : lam ≠ 0)
    (htrace : IsRightRelaxationBoundaryTrace lam UN VN UR VR) :
    IsRightNonReflectingFluxDiff α ρ β VN UR VR ↔ IsRightNonReflectingFlow α ρ β UN UR :=
  eigvec_fluxDiff_iff_of_sub_eq hlam (waveSpeedMinus α ρ β UR) htrace

/-- Printed left non-reflecting condition with `β * √A_L / (2 * ρ * A₀)`. -/
def IsLeftNonReflectingFlowPrinted (α ρ β A₀ : ℝ) (UL U1 : ℝ × ℝ) : Prop :=
  U1.2 - UL.2 =
    (α * (UL.2 / UL.1) + √(α * (α - 1) * (UL.2 / UL.1) ^ 2 + β * √UL.1 / (2 * ρ * A₀))) *
      (U1.1 - UL.1)
theorem isLeftNonReflectingFlowPrinted_def (α ρ β A₀ : ℝ) (UL U1 : ℝ × ℝ) :
    IsLeftNonReflectingFlowPrinted α ρ β A₀ UL U1 ↔ U1.2 - UL.2 =
      (α * (UL.2 / UL.1) + √(α * (α - 1) * (UL.2 / UL.1) ^ 2 + β * √UL.1 / (2 * ρ * A₀))) *
        (U1.1 - UL.1) := Iff.rfl
@[simp, grind =] theorem isLeftNonReflectingFlowPrinted_iff (α ρ β A₀ : ℝ) (UL U1 : ℝ × ℝ) :
    IsLeftNonReflectingFlowPrinted α ρ β A₀ UL U1 ↔ U1.2 - UL.2 =
      (α * (UL.2 / UL.1) + √(α * (α - 1) * (UL.2 / UL.1) ^ 2 + β * √UL.1 / (2 * ρ * A₀))) *
        (U1.1 - UL.1) := Iff.rfl

/-- Printed right non-reflecting condition with `β * √A_R / (2 * ρ * A₀)`. -/
def IsRightNonReflectingFlowPrinted (α ρ β A₀ : ℝ) (UN UR : ℝ × ℝ) : Prop :=
  UN.2 - UR.2 =
    (α * (UR.2 / UR.1) - √(α * (α - 1) * (UR.2 / UR.1) ^ 2 + β * √UR.1 / (2 * ρ * A₀))) *
      (UN.1 - UR.1)
theorem isRightNonReflectingFlowPrinted_def (α ρ β A₀ : ℝ) (UN UR : ℝ × ℝ) :
    IsRightNonReflectingFlowPrinted α ρ β A₀ UN UR ↔ UN.2 - UR.2 =
      (α * (UR.2 / UR.1) - √(α * (α - 1) * (UR.2 / UR.1) ^ 2 + β * √UR.1 / (2 * ρ * A₀))) *
        (UN.1 - UR.1) := Iff.rfl
@[simp, grind =] theorem isRightNonReflectingFlowPrinted_iff (α ρ β A₀ : ℝ) (UN UR : ℝ × ℝ) :
    IsRightNonReflectingFlowPrinted α ρ β A₀ UN UR ↔ UN.2 - UR.2 =
      (α * (UR.2 / UR.1) - √(α * (α - 1) * (UR.2 / UR.1) ^ 2 + β * √UR.1 / (2 * ρ * A₀))) *
        (UN.1 - UR.1) := Iff.rfl

/-- When `A₀ = 1`, `IsLeftNonReflectingFlowPrinted` agrees with `IsLeftNonReflectingFlow`. -/
theorem isLeftNonReflectingFlowPrinted_one_iff (α ρ β : ℝ) (UL U1 : ℝ × ℝ) :
    IsLeftNonReflectingFlowPrinted α ρ β 1 UL U1 ↔ IsLeftNonReflectingFlow α ρ β UL U1 := by
  rw [isLeftNonReflectingFlowPrinted_iff, isLeftNonReflectingFlow_iff, waveSpeedPlus_def,
    waveSpeedDiscriminant_def, mul_one]

/-- When `A₀ = 1`, `IsRightNonReflectingFlowPrinted` agrees with `IsRightNonReflectingFlow`. -/
theorem isRightNonReflectingFlowPrinted_one_iff (α ρ β : ℝ) (UN UR : ℝ × ℝ) :
    IsRightNonReflectingFlowPrinted α ρ β 1 UN UR ↔ IsRightNonReflectingFlow α ρ β UN UR := by
  rw [isRightNonReflectingFlowPrinted_iff, isRightNonReflectingFlow_iff, waveSpeedMinus_def,
    waveSpeedDiscriminant_def, mul_one]

private lemma exists_pos_subcharacteristic_pair {α ρ β : ℝ} {Ua : ℝ × ℝ} (Ub : ℝ × ℝ)
    (hw : 0 < waveSpeedPlus α ρ β Ua) :
    ∃ lam : ℝ, 0 < lam ∧ IsSubcharacteristicSpeed α ρ β Ua lam ∧
      IsSubcharacteristicSpeed α ρ β Ub lam := by
  let lam := |waveSpeedMinus α ρ β Ua| + |waveSpeedPlus α ρ β Ua| +
    |waveSpeedMinus α ρ β Ub| + |waveSpeedPlus α ρ β Ub|
  have h1 := abs_nonneg (waveSpeedMinus α ρ β Ua); have h2 := abs_pos.mpr hw.ne'
  have h3 := abs_nonneg (waveSpeedMinus α ρ β Ub); have h4 := abs_nonneg (waveSpeedPlus α ρ β Ub)
  refine ⟨lam, by dsimp [lam]; linarith, ?_, ?_⟩ <;>
    { rw [isSubcharacteristicSpeed_iff]; dsimp [lam]; exact ⟨by linarith, by linarith⟩ }

private lemma sqrt_div_aorta_ne {ρ β A A₀ : ℝ}
    (hρ : 0 < ρ) (hβ : 0 < β) (hA : 0 < A) (hA₀ : 0 < A₀) (hne1 : A₀ ≠ 1) :
    √(β * √A / (2 * ρ * A₀)) ≠ √(β * √A / (2 * ρ)) := by
  intro heq; have hnum : 0 < β * √A := mul_pos hβ (Real.sqrt_pos.mpr hA)
  have hsq := congrArg (· ^ 2) heq
  rw [Real.sq_sqrt (div_nonneg hnum.le (by positivity)),
    Real.sq_sqrt (div_nonneg hnum.le (by positivity))] at hsq
  have := hρ.ne'; have := hA₀.ne'; have := hnum.ne'
  field_simp at hsq; exact hne1 hsq.symm

/-- Physiological human aorta counterexample separating `IsLeftNonReflectingFlowPrinted` from
`IsLeftNonReflectingFluxDiff` and `IsLeftNonReflectingFlow` (`A₀ = aortaAreaRef = 66 / 10`). -/
theorem leftNonReflectingFlowPrinted_aorta_counterexample :
    let UL : ℝ × ℝ := (aortaAreaRef, 0)
    let U1 : ℝ × ℝ := (2 * aortaAreaRef, waveSpeedPlus 1 aortaDensity aortaBeta UL * aortaAreaRef)
    let V1 := flowFlux 1 aortaDensity 0 aortaBeta aortaAreaRef U1
    ∃ lam : ℝ, ∃ VL : ℝ × ℝ, 0 < UL.1 ∧ 0 < U1.1 ∧ U1.1 ≠ UL.1 ∧ 0 < lam ∧
      IsSubcharacteristicSpeed 1 aortaDensity aortaBeta UL lam ∧
      IsSubcharacteristicSpeed 1 aortaDensity aortaBeta U1 lam ∧
      IsLeftRelaxationBoundaryTrace lam UL VL U1 V1 ∧
      IsLeftNonReflectingFluxDiff 1 aortaDensity aortaBeta UL VL V1 ∧
      IsLeftNonReflectingFlow 1 aortaDensity aortaBeta UL U1 ∧
      ¬ IsLeftNonReflectingFlowPrinted 1 aortaDensity aortaBeta aortaAreaRef UL U1 := by
  intro UL U1 V1
  obtain ⟨lam, hlam_pos, hsubL, hsub1⟩ := exists_pos_subcharacteristic_pair U1
    (waveSpeed_signs_zero_flow 1 aortaDensity_pos aortaBeta_pos aortaAreaRef_pos).2
  let VL := leftBoundaryFlux lam UL U1 V1
  have htrace := isLeftRelaxationBoundaryTrace_leftBoundaryFlux lam UL U1 V1
  have hflow : IsLeftNonReflectingFlow 1 aortaDensity aortaBeta UL U1 := by
    rw [isLeftNonReflectingFlow_iff]; dsimp [UL, U1]; ring
  refine ⟨lam, VL, aortaAreaRef_pos, by dsimp [U1]; linarith [aortaAreaRef_pos],
    by dsimp [UL, U1]; linarith [aortaAreaRef_pos], hlam_pos, hsubL, hsub1, htrace,
    (isLeftNonReflectingFluxDiff_iff_isLeftNonReflectingFlow hlam_pos.ne' htrace).mpr hflow,
    hflow, ?_⟩
  rw [isLeftNonReflectingFlowPrinted_iff]; dsimp [UL, U1]
  rw [sub_zero, zero_div, one_mul, sub_self, mul_zero, zero_mul, zero_add, zero_add,
    show 2 * aortaAreaRef - aortaAreaRef = aortaAreaRef by ring,
    mul_eq_mul_right_iff, or_iff_left aortaAreaRef_pos.ne',
    waveSpeedPlus_def, waveSpeedDiscriminant_zero_flow]
  simp only [zero_div, one_mul, zero_add]
  exact fun heq ↦ sqrt_div_aorta_ne aortaDensity_pos aortaBeta_pos aortaAreaRef_pos
    aortaAreaRef_pos (by norm_num [aortaAreaRef_def]) heq.symm

/-- Physiological human aorta counterexample separating `IsRightNonReflectingFlowPrinted` from
`IsRightNonReflectingFluxDiff` and `IsRightNonReflectingFlow` (`A₀ = aortaAreaRef = 66 / 10`). -/
theorem rightNonReflectingFlowPrinted_aorta_counterexample :
    let UR : ℝ × ℝ := (aortaAreaRef, 0)
    let UN : ℝ × ℝ := (2 * aortaAreaRef, waveSpeedMinus 1 aortaDensity aortaBeta UR * aortaAreaRef)
    let VN := flowFlux 1 aortaDensity 0 aortaBeta aortaAreaRef UN
    ∃ lam : ℝ, ∃ VR : ℝ × ℝ, 0 < UR.1 ∧ 0 < UN.1 ∧ UN.1 ≠ UR.1 ∧ 0 < lam ∧
      IsSubcharacteristicSpeed 1 aortaDensity aortaBeta UR lam ∧
      IsSubcharacteristicSpeed 1 aortaDensity aortaBeta UN lam ∧
      IsRightRelaxationBoundaryTrace lam UN VN UR VR ∧
      IsRightNonReflectingFluxDiff 1 aortaDensity aortaBeta VN UR VR ∧
      IsRightNonReflectingFlow 1 aortaDensity aortaBeta UN UR ∧
      ¬ IsRightNonReflectingFlowPrinted 1 aortaDensity aortaBeta aortaAreaRef UN UR := by
  intro UR UN VN
  obtain ⟨lam, hlam_pos, hsubR, hsubN⟩ := exists_pos_subcharacteristic_pair UN
    (waveSpeed_signs_zero_flow 1 aortaDensity_pos aortaBeta_pos aortaAreaRef_pos).2
  let VR := rightBoundaryFlux lam UN VN UR
  have htrace := isRightRelaxationBoundaryTrace_rightBoundaryFlux lam UN VN UR
  have hflow : IsRightNonReflectingFlow 1 aortaDensity aortaBeta UN UR := by
    rw [isRightNonReflectingFlow_iff]; dsimp [UR, UN]; ring
  refine ⟨lam, VR, aortaAreaRef_pos, by dsimp [UN]; linarith [aortaAreaRef_pos],
    by dsimp [UR, UN]; linarith [aortaAreaRef_pos], hlam_pos, hsubR, hsubN, htrace,
    (isRightNonReflectingFluxDiff_iff_isRightNonReflectingFlow hlam_pos.ne' htrace).mpr hflow,
    hflow, ?_⟩
  rw [isRightNonReflectingFlowPrinted_iff]; dsimp [UR, UN]
  rw [sub_zero, zero_div, one_mul, sub_self, mul_zero, zero_mul, zero_add, zero_sub,
    show 2 * aortaAreaRef - aortaAreaRef = aortaAreaRef by ring,
    mul_eq_mul_right_iff, or_iff_left aortaAreaRef_pos.ne',
    waveSpeedMinus_def, waveSpeedDiscriminant_zero_flow]
  simp only [zero_div, one_mul, zero_sub, neg_inj]
  exact fun heq ↦ sqrt_div_aorta_ne aortaDensity_pos aortaBeta_pos aortaAreaRef_pos
    aortaAreaRef_pos (by norm_num [aortaAreaRef_def]) heq.symm

/-- Velocity-form left eigenvector `l_1^u(A, u) = (-A^{-3/4} √(β / (2 ρ)), 1)` (`α = 1`). -/
noncomputable def velLeftEigvecMinus (ρ β : ℝ) (U : ℝ × ℝ) : Fin 2 → ℝ :=
  ![-(U.1 ^ (-3 / 4 : ℝ) * √(β / (2 * ρ))), 1]
theorem velLeftEigvecMinus_def (ρ β : ℝ) (U : ℝ × ℝ) :
    velLeftEigvecMinus ρ β U = ![-(U.1 ^ (-3 / 4 : ℝ) * √(β / (2 * ρ))), 1] := rfl
@[simp, grind =] theorem velLeftEigvecMinus_zero (ρ β : ℝ) (U : ℝ × ℝ) :
    velLeftEigvecMinus ρ β U 0 = -(U.1 ^ (-3 / 4 : ℝ) * √(β / (2 * ρ))) := rfl
@[simp, grind =] theorem velLeftEigvecMinus_one (ρ β : ℝ) (U : ℝ × ℝ) :
    velLeftEigvecMinus ρ β U 1 = 1 := rfl

/-- Velocity-form left eigenvector `l_2^u(A, u) = (A^{-3/4} √(β / (2 ρ)), 1)` (`α = 1`). -/
noncomputable def velLeftEigvecPlus (ρ β : ℝ) (U : ℝ × ℝ) : Fin 2 → ℝ :=
  ![U.1 ^ (-3 / 4 : ℝ) * √(β / (2 * ρ)), 1]
theorem velLeftEigvecPlus_def (ρ β : ℝ) (U : ℝ × ℝ) :
    velLeftEigvecPlus ρ β U = ![U.1 ^ (-3 / 4 : ℝ) * √(β / (2 * ρ)), 1] := rfl
@[simp, grind =] theorem velLeftEigvecPlus_zero (ρ β : ℝ) (U : ℝ × ℝ) :
    velLeftEigvecPlus ρ β U 0 = U.1 ^ (-3 / 4 : ℝ) * √(β / (2 * ρ)) := rfl
@[simp, grind =] theorem velLeftEigvecPlus_one (ρ β : ℝ) (U : ℝ × ℝ) :
    velLeftEigvecPlus ρ β U 1 = 1 := rfl

private lemma rpow_neg_three_quarters_identities {A ρ β : ℝ}
    (hA : 0 < A) (hρ : 0 < ρ) (hβ : 0 ≤ β) :
    A ^ (-3 / 4 : ℝ) * A = A ^ (1 / 4 : ℝ) ∧
      (A ^ (1 / 4 : ℝ) * √(β / (2 * ρ))) * (A ^ (-3 / 4 : ℝ) * √(β / (2 * ρ))) =
        β / (2 * ρ * √A) := by
  refine ⟨by nth_rw 2 [← Real.rpow_one A]; rw [← Real.rpow_add hA]; norm_num, ?_⟩
  have h2 : A ^ (1 / 4 : ℝ) * A ^ (-3 / 4 : ℝ) = (√A)⁻¹ := by
    rw [← Real.rpow_add hA, show (1 / 4 : ℝ) + (-3 / 4) = -(1 / 2) by norm_num,
      Real.rpow_neg hA.le, ← Real.sqrt_eq_rpow]
  calc (A ^ (1 / 4 : ℝ) * √(β / (2 * ρ))) * (A ^ (-3 / 4 : ℝ) * √(β / (2 * ρ)))
      = (A ^ (1 / 4 : ℝ) * A ^ (-3 / 4 : ℝ)) * √(β / (2 * ρ)) ^ 2 := by ring
    _ = β / (2 * ρ * √A) := by rw [h2, Real.sq_sqrt (div_nonneg hβ (by positivity))]; ring

/-- Velocity-form left-eigenvector identity for `velLeftEigvecMinus` (`0 < U.1`, `0 < ρ`, `0 ≤ β`).
-/
theorem vecMul_velLeftEigvecMinus {ρ β : ℝ} {U : ℝ × ℝ}
    (hU : 0 < U.1) (hρ : 0 < ρ) (hβ : 0 ≤ β) :
    velLeftEigvecMinus ρ β U ᵥ* velocityJacobian ρ β U =
      (U.2 - U.1 ^ (1 / 4 : ℝ) * √(β / (2 * ρ))) • velLeftEigvecMinus ρ β U := by
  obtain ⟨h1, h2⟩ := rpow_neg_three_quarters_identities hU hρ hβ
  ext i; fin_cases i
  · simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_two, Fin.isValue, Fin.zero_eta,
      velLeftEigvecMinus_zero, velLeftEigvecMinus_one, velocityJacobian_zero_zero,
      velocityJacobian_one_zero, Pi.smul_apply, smul_eq_mul, one_mul, ← h2]; ring
  · simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_two, Fin.isValue, Fin.mk_one,
      velLeftEigvecMinus_zero, velLeftEigvecMinus_one, velocityJacobian_zero_one,
      velocityJacobian_one_one, Pi.smul_apply, smul_eq_mul, mul_one, one_mul]
    linarith [show (U.1 ^ (-3 / 4 : ℝ) * √(β / (2 * ρ))) * U.1 =
      U.1 ^ (1 / 4 : ℝ) * √(β / (2 * ρ)) by rw [← h1]; ring]

/-- Velocity-form left-eigenvector identity for `velLeftEigvecPlus` (`0 < U.1`, `0 < ρ`, `0 ≤ β`).
-/
theorem vecMul_velLeftEigvecPlus {ρ β : ℝ} {U : ℝ × ℝ}
    (hU : 0 < U.1) (hρ : 0 < ρ) (hβ : 0 ≤ β) :
    velLeftEigvecPlus ρ β U ᵥ* velocityJacobian ρ β U =
      (U.2 + U.1 ^ (1 / 4 : ℝ) * √(β / (2 * ρ))) • velLeftEigvecPlus ρ β U := by
  obtain ⟨h1, h2⟩ := rpow_neg_three_quarters_identities hU hρ hβ
  ext i; fin_cases i
  · simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_two, Fin.isValue, Fin.zero_eta,
      velLeftEigvecPlus_zero, velLeftEigvecPlus_one, velocityJacobian_zero_zero,
      velocityJacobian_one_zero, Pi.smul_apply, smul_eq_mul, one_mul, ← h2]; ring
  · simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_two, Fin.isValue, Fin.mk_one,
      velLeftEigvecPlus_zero, velLeftEigvecPlus_one, velocityJacobian_zero_one,
      velocityJacobian_one_one, Pi.smul_apply, smul_eq_mul, mul_one, one_mul]
    linarith [show U.1 ^ (-3 / 4 : ℝ) * √(β / (2 * ρ)) * U.1 =
      U.1 ^ (1 / 4 : ℝ) * √(β / (2 * ρ)) by rw [← h1]; ring]

/-- Discrete left-boundary velocity-form flux-difference condition `l_1^u(U_L)^T (V_1 - V_L) = 0`.
-/
def IsLeftNonReflectingVelFluxDiff (ρ β : ℝ) (UL VL V1 : ℝ × ℝ) : Prop :=
  dotProduct (velLeftEigvecMinus ρ β UL) ![V1.1 - VL.1, V1.2 - VL.2] = 0
theorem isLeftNonReflectingVelFluxDiff_def (ρ β : ℝ) (UL VL V1 : ℝ × ℝ) :
    IsLeftNonReflectingVelFluxDiff ρ β UL VL V1 ↔
      dotProduct (velLeftEigvecMinus ρ β UL) ![V1.1 - VL.1, V1.2 - VL.2] = 0 := Iff.rfl
@[simp, grind =] theorem isLeftNonReflectingVelFluxDiff_iff (ρ β : ℝ) (UL VL V1 : ℝ × ℝ) :
    IsLeftNonReflectingVelFluxDiff ρ β UL VL V1 ↔
      dotProduct (velLeftEigvecMinus ρ β UL) ![V1.1 - VL.1, V1.2 - VL.2] = 0 := Iff.rfl

/-- Discrete right-boundary velocity-form flux-difference condition `l_2^u(U_R)^T (V_R - V_N) = 0`.
-/
def IsRightNonReflectingVelFluxDiff (ρ β : ℝ) (VN UR VR : ℝ × ℝ) : Prop :=
  dotProduct (velLeftEigvecPlus ρ β UR) ![VR.1 - VN.1, VR.2 - VN.2] = 0
theorem isRightNonReflectingVelFluxDiff_def (ρ β : ℝ) (VN UR VR : ℝ × ℝ) :
    IsRightNonReflectingVelFluxDiff ρ β VN UR VR ↔
      dotProduct (velLeftEigvecPlus ρ β UR) ![VR.1 - VN.1, VR.2 - VN.2] = 0 := Iff.rfl
@[simp, grind =] theorem isRightNonReflectingVelFluxDiff_iff (ρ β : ℝ) (VN UR VR : ℝ × ℝ) :
    IsRightNonReflectingVelFluxDiff ρ β VN UR VR ↔
      dotProduct (velLeftEigvecPlus ρ β UR) ![VR.1 - VN.1, VR.2 - VN.2] = 0 := Iff.rfl

/-- Trace-eliminated left non-reflecting condition in `(A, u)` velocity variables (`α = 1`). -/
def IsLeftNonReflectingVel (ρ β : ℝ) (UL U1 : ℝ × ℝ) : Prop :=
  U1.2 - UL.2 = UL.1 ^ (-3 / 4 : ℝ) * √(β / (2 * ρ)) * (U1.1 - UL.1)
theorem isLeftNonReflectingVel_def (ρ β : ℝ) (UL U1 : ℝ × ℝ) :
    IsLeftNonReflectingVel ρ β UL U1 ↔
      U1.2 - UL.2 = UL.1 ^ (-3 / 4 : ℝ) * √(β / (2 * ρ)) * (U1.1 - UL.1) := Iff.rfl
@[simp, grind =] theorem isLeftNonReflectingVel_iff (ρ β : ℝ) (UL U1 : ℝ × ℝ) :
    IsLeftNonReflectingVel ρ β UL U1 ↔
      U1.2 - UL.2 = UL.1 ^ (-3 / 4 : ℝ) * √(β / (2 * ρ)) * (U1.1 - UL.1) := Iff.rfl

/-- Trace-eliminated right non-reflecting condition in `(A, u)` velocity variables (`α = 1`). -/
def IsRightNonReflectingVel (ρ β : ℝ) (UN UR : ℝ × ℝ) : Prop :=
  UN.2 - UR.2 = -(UR.1 ^ (-3 / 4 : ℝ) * √(β / (2 * ρ))) * (UN.1 - UR.1)
theorem isRightNonReflectingVel_def (ρ β : ℝ) (UN UR : ℝ × ℝ) :
    IsRightNonReflectingVel ρ β UN UR ↔
      UN.2 - UR.2 = -(UR.1 ^ (-3 / 4 : ℝ) * √(β / (2 * ρ))) * (UN.1 - UR.1) := Iff.rfl
@[simp, grind =] theorem isRightNonReflectingVel_iff (ρ β : ℝ) (UN UR : ℝ × ℝ) :
    IsRightNonReflectingVel ρ β UN UR ↔
      UN.2 - UR.2 = -(UR.1 ^ (-3 / 4 : ℝ) * √(β / (2 * ρ))) * (UN.1 - UR.1) := Iff.rfl

/-- Equivalence between `IsLeftNonReflectingVelFluxDiff` and `IsLeftNonReflectingVel` (`lam ≠ 0`).
-/
theorem isLeftNonReflectingVelFluxDiff_iff_isLeftNonReflectingVel
    {ρ β lam : ℝ} {UL VL U1 V1 : ℝ × ℝ} (hlam : lam ≠ 0)
    (htrace : IsLeftRelaxationBoundaryTrace lam UL VL U1 V1) :
    IsLeftNonReflectingVelFluxDiff ρ β UL VL V1 ↔ IsLeftNonReflectingVel ρ β UL U1 := by
  have hd : V1 - VL = lam • (U1 - UL) := by
    rw [(isLeftRelaxationBoundaryTrace_iff_eq_leftBoundaryFlux lam UL VL U1 V1).mp htrace,
      leftBoundaryFlux_def]; ext <;> simp <;> ring
  exact eigvec_fluxDiff_iff_of_sub_eq hlam (UL.1 ^ (-3 / 4 : ℝ) * √(β / (2 * ρ))) hd

/-- Equivalence between `IsRightNonReflectingVelFluxDiff` and `IsRightNonReflectingVel` (`lam ≠ 0`).
-/
theorem isRightNonReflectingVelFluxDiff_iff_isRightNonReflectingVel
    {ρ β lam : ℝ} {UN VN UR VR : ℝ × ℝ} (hlam : lam ≠ 0)
    (htrace : IsRightRelaxationBoundaryTrace lam UN VN UR VR) :
    IsRightNonReflectingVelFluxDiff ρ β VN UR VR ↔ IsRightNonReflectingVel ρ β UN UR := by
  simpa [IsRightNonReflectingVelFluxDiff, velLeftEigvecPlus_def] using
    eigvec_fluxDiff_iff_of_sub_eq hlam (-(UR.1 ^ (-3 / 4 : ℝ) * √(β / (2 * ρ)))) htrace

/-- Printed right non-reflecting velocity condition evaluating `A_L^{-3/4}` instead of `A_R^{-3/4}`.
-/
def IsRightNonReflectingVelPrinted (ρ β AL : ℝ) (UN UR : ℝ × ℝ) : Prop :=
  UN.2 - UR.2 = -(AL ^ (-3 / 4 : ℝ) * √(β / (2 * ρ))) * (UN.1 - UR.1)
theorem isRightNonReflectingVelPrinted_def (ρ β AL : ℝ) (UN UR : ℝ × ℝ) :
    IsRightNonReflectingVelPrinted ρ β AL UN UR ↔
      UN.2 - UR.2 = -(AL ^ (-3 / 4 : ℝ) * √(β / (2 * ρ))) * (UN.1 - UR.1) := Iff.rfl
@[simp, grind =] theorem isRightNonReflectingVelPrinted_iff (ρ β AL : ℝ) (UN UR : ℝ × ℝ) :
    IsRightNonReflectingVelPrinted ρ β AL UN UR ↔
      UN.2 - UR.2 = -(AL ^ (-3 / 4 : ℝ) * √(β / (2 * ρ))) * (UN.1 - UR.1) := Iff.rfl

/-- `IsRightNonReflectingVelPrinted` agrees with `IsRightNonReflectingVel` when `AL = UR.1`. -/
theorem isRightNonReflectingVelPrinted_self_iff (ρ β : ℝ) (UN UR : ℝ × ℝ) :
    IsRightNonReflectingVelPrinted ρ β UR.1 UN UR ↔ IsRightNonReflectingVel ρ β UN UR := Iff.rfl

/-- Physiological human aorta counterexample separating `IsRightNonReflectingVelPrinted` from
`IsRightNonReflectingVelFluxDiff` and `IsRightNonReflectingVel`. -/
theorem rightNonReflectingVelPrinted_aorta_counterexample :
    let AL : ℝ := 2 * aortaAreaRef; let UR : ℝ × ℝ := (aortaAreaRef, 0)
    let UN : ℝ × ℝ := (2 * aortaAreaRef,
      -(aortaAreaRef ^ (-3 / 4 : ℝ) * √(aortaBeta / (2 * aortaDensity))) * aortaAreaRef)
    let VN := velocityFlux aortaDensity 0 aortaBeta aortaAreaRef UN
    ∃ lam : ℝ, ∃ VR : ℝ × ℝ,
      0 < AL ∧ 0 < UR.1 ∧ 0 < UN.1 ∧ AL ≠ UR.1 ∧ UN.1 ≠ UR.1 ∧ 0 < lam ∧
      IsSubcharacteristicSpeed 1 aortaDensity aortaBeta (UR.1, UR.1 * UR.2) lam ∧
      IsSubcharacteristicSpeed 1 aortaDensity aortaBeta (UN.1, UN.1 * UN.2) lam ∧
      IsRightRelaxationBoundaryTrace lam UN VN UR VR ∧
      IsRightNonReflectingVelFluxDiff aortaDensity aortaBeta VN UR VR ∧
      IsRightNonReflectingVel aortaDensity aortaBeta UN UR ∧
      ¬ IsRightNonReflectingVelPrinted aortaDensity aortaBeta AL UN UR := by
  intro AL UR UN VN
  let UfR : ℝ × ℝ := (UR.1, UR.1 * UR.2); let UfN : ℝ × ℝ := (UN.1, UN.1 * UN.2)
  have hw_pos : 0 < waveSpeedPlus 1 aortaDensity aortaBeta UfR := by
    dsimp [UfR, UR]; rw [mul_zero]
    exact (waveSpeed_signs_zero_flow 1 aortaDensity_pos aortaBeta_pos aortaAreaRef_pos).2
  obtain ⟨lam, hlam_pos, hsubR, hsubN⟩ := exists_pos_subcharacteristic_pair UfN hw_pos
  let VR := rightBoundaryFlux lam UN VN UR
  have hAL_pos : 0 < AL := by dsimp [AL]; linarith [aortaAreaRef_pos]
  have hAL_ne : AL ≠ UR.1 := by dsimp [AL, UR]; linarith [aortaAreaRef_pos]
  have htrace := isRightRelaxationBoundaryTrace_rightBoundaryFlux lam UN VN UR
  have hvel : IsRightNonReflectingVel aortaDensity aortaBeta UN UR := by
    rw [isRightNonReflectingVel_iff]; dsimp [UR, UN]; ring
  refine ⟨lam, VR, hAL_pos, aortaAreaRef_pos, by dsimp [UN]; linarith [aortaAreaRef_pos],
    hAL_ne, by dsimp [UN, UR]; linarith [aortaAreaRef_pos], hlam_pos, hsubR, hsubN, htrace,
    (isRightNonReflectingVelFluxDiff_iff_isRightNonReflectingVel hlam_pos.ne' htrace).mpr hvel,
    hvel, ?_⟩
  rw [isRightNonReflectingVelPrinted_iff]; dsimp [AL, UR, UN]
  rw [sub_zero, show 2 * aortaAreaRef - aortaAreaRef = aortaAreaRef by ring]
  intro heq
  have hc_pos : 0 < √(aortaBeta / (2 * aortaDensity)) :=
    Real.sqrt_pos.mpr (div_pos aortaBeta_pos (by linarith [aortaDensity_pos]))
  have hrpow_eq : aortaAreaRef ^ (-3 / 4 : ℝ) = (2 * aortaAreaRef) ^ (-3 / 4 : ℝ) :=
    mul_right_cancel₀ hc_pos.ne' (neg_inj.mp (mul_right_cancel₀ aortaAreaRef_pos.ne' heq))
  have hinv := congrArg (fun x : ℝ ↦ x ^ (-4 / 3 : ℝ)) hrpow_eq
  rw [← Real.rpow_mul aortaAreaRef_pos.le, ← Real.rpow_mul hAL_pos.le,
    show (-3 / 4 : ℝ) * (-4 / 3) = 1 by norm_num, Real.rpow_one, Real.rpow_one] at hinv
  exact hAL_ne hinv.symm

/-! ### 3. Prescribed Pressure, Prescribed Velocity, Reflecting Wall, and Beating-Heart Inlet -/

/-- Closed-form linear solver for left-boundary flow rate `Q_L` given `AL` (`α = 1`). -/
noncomputable def leftPrescribedAreaFlowOne (ρ β AL : ℝ) (U1 : ℝ × ℝ) : ℝ :=
  (AL / U1.1) * (U1.2 - √(β * √AL / (2 * ρ)) * (U1.1 - AL))
theorem leftPrescribedAreaFlowOne_def (ρ β AL : ℝ) (U1 : ℝ × ℝ) :
    leftPrescribedAreaFlowOne ρ β AL U1 =
      (AL / U1.1) * (U1.2 - √(β * √AL / (2 * ρ)) * (U1.1 - AL)) := rfl

/-- Closed-form linear solver for right-boundary flow rate `Q_R` given `AR` (`α = 1`). -/
noncomputable def rightPrescribedAreaFlowOne (ρ β : ℝ) (UN : ℝ × ℝ) (AR : ℝ) : ℝ :=
  (AR / UN.1) * (UN.2 + √(β * √AR / (2 * ρ)) * (UN.1 - AR))
theorem rightPrescribedAreaFlowOne_def (ρ β : ℝ) (UN : ℝ × ℝ) (AR : ℝ) :
    rightPrescribedAreaFlowOne ρ β UN AR =
      (AR / UN.1) * (UN.2 + √(β * √AR / (2 * ρ)) * (UN.1 - AR)) := rfl

/-- Linear solver characterization of `IsLeftNonReflectingFlow` (`α = 1`, `0 < AL`, `0 < U1.1`). -/
theorem isLeftNonReflectingFlow_one_iff_eq_leftPrescribedAreaFlowOne
    {ρ β AL : ℝ} {U1 : ℝ × ℝ} (hAL : 0 < AL) (hU1 : 0 < U1.1) (QL : ℝ) :
    IsLeftNonReflectingFlow 1 ρ β (AL, QL) U1 ↔ QL = leftPrescribedAreaFlowOne ρ β AL U1 := by
  rw [isLeftNonReflectingFlow_iff, leftPrescribedAreaFlowOne_def, waveSpeedPlus_def,
    waveSpeedDiscriminant_one]; dsimp only; rw [one_mul]
  have := hAL.ne'; have := hU1.ne'
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h]; field_simp; ring⟩
  have h1 := congrArg (AL * ·) h; field_simp at h1
  have hmul : U1.1 * QL = AL * (U1.2 - √(β * √AL / (2 * ρ)) * (U1.1 - AL)) := by linarith
  calc QL = (U1.1 * QL) / U1.1 := by field_simp
    _ = (AL / U1.1) * (U1.2 - √(β * √AL / (2 * ρ)) * (U1.1 - AL)) := by rw [hmul]; ring

/-- Linear solver characterization of `IsRightNonReflectingFlow` (`α = 1`, `0 < AR`, `0 < UN.1`). -/
theorem isRightNonReflectingFlow_one_iff_eq_rightPrescribedAreaFlowOne
    {ρ β AR : ℝ} {UN : ℝ × ℝ} (hAR : 0 < AR) (hUN : 0 < UN.1) (QR : ℝ) :
    IsRightNonReflectingFlow 1 ρ β UN (AR, QR) ↔ QR = rightPrescribedAreaFlowOne ρ β UN AR := by
  rw [isRightNonReflectingFlow_iff, rightPrescribedAreaFlowOne_def, waveSpeedMinus_def,
    waveSpeedDiscriminant_one]; dsimp only; rw [one_mul]
  have := hAR.ne'; have := hUN.ne'
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h]; field_simp; ring⟩
  have h1 := congrArg (AR * ·) h; field_simp at h1
  have hmul : UN.1 * QR = AR * (UN.2 + √(β * √AR / (2 * ρ)) * (UN.1 - AR)) := by linarith
  calc QR = (UN.1 * QR) / UN.1 := by field_simp
    _ = (AR / UN.1) * (UN.2 + √(β * √AR / (2 * ρ)) * (UN.1 - AR)) := by rw [hmul]; ring

private lemma vascularPressure_eq_iff_eq_inv {P_ext β A₀ p A : ℝ}
    (hβ : 0 < β) (hp : P_ext - β * √A₀ < p) (hA : 0 < A) :
    vascularPressure P_ext β A₀ A = p ↔ A = vascularPressureInv P_ext β A₀ p := by
  have hpos : 0 < √A₀ + (p - P_ext) / β := by
    rw [show √A₀ + (p - P_ext) / β = (√A₀ * β + (p - P_ext)) / β by field_simp]
    exact div_pos (by linarith) hβ
  exact ⟨fun h ↦ by rw [← h, vascularPressureInv_vascularPressure hA.le hβ.ne'],
    fun h ↦ by rw [h]; exact vascularPressure_vascularPressureInv hβ.ne' hpos.le⟩

/-- Unique left-boundary state-and-flux solvability under prescribed pressure `pL` (`α = 1`). -/
theorem existsUnique_leftPrescribedPressure_flowOne {ρ P_ext β A₀ lam pL : ℝ} {U1 V1 : ℝ × ℝ}
    (hβ : 0 < β) (hpL : P_ext - β * √A₀ < pL) (hU1 : 0 < U1.1) :
    ∃! B : (ℝ × ℝ) × (ℝ × ℝ), 0 < B.1.1 ∧ vascularPressure P_ext β A₀ B.1.1 = pL ∧
      IsLeftNonReflectingFlow 1 ρ β B.1 U1 ∧ IsLeftRelaxationBoundaryTrace lam B.1 B.2 U1 V1 := by
  let AL := vascularPressureInv P_ext β A₀ pL; have hAL := vascularPressureInv_pos hβ hpL
  let QL := leftPrescribedAreaFlowOne ρ β AL U1; let UL : ℝ × ℝ := (AL, QL)
  refine ⟨(UL, leftBoundaryFlux lam UL U1 V1), ⟨hAL,
    (vascularPressure_eq_iff_eq_inv hβ hpL hAL).mpr rfl,
    (isLeftNonReflectingFlow_one_iff_eq_leftPrescribedAreaFlowOne hAL hU1 QL).mpr rfl,
    isLeftRelaxationBoundaryTrace_leftBoundaryFlux lam UL U1 V1⟩, ?_⟩
  rintro ⟨⟨A, Q⟩, V⟩ ⟨hA, hp, hflow, htrace⟩
  obtain rfl : A = AL := (vascularPressure_eq_iff_eq_inv hβ hpL hA).mp hp
  obtain rfl : Q = QL :=
    (isLeftNonReflectingFlow_one_iff_eq_leftPrescribedAreaFlowOne hAL hU1 Q).mp hflow
  obtain rfl := (isLeftRelaxationBoundaryTrace_iff_eq_leftBoundaryFlux lam UL V U1 V1).mp htrace
  rfl

/-- Unique right-boundary state-and-flux solvability under prescribed pressure `pR` (`α = 1`). -/
theorem existsUnique_rightPrescribedPressure_flowOne {ρ P_ext β A₀ lam pR : ℝ} {UN VN : ℝ × ℝ}
    (hβ : 0 < β) (hpR : P_ext - β * √A₀ < pR) (hUN : 0 < UN.1) :
    ∃! B : (ℝ × ℝ) × (ℝ × ℝ), 0 < B.1.1 ∧ vascularPressure P_ext β A₀ B.1.1 = pR ∧
      IsRightNonReflectingFlow 1 ρ β UN B.1 ∧ IsRightRelaxationBoundaryTrace lam UN VN B.1 B.2 := by
  let AR := vascularPressureInv P_ext β A₀ pR; have hAR := vascularPressureInv_pos hβ hpR
  let QR := rightPrescribedAreaFlowOne ρ β UN AR; let UR : ℝ × ℝ := (AR, QR)
  refine ⟨(UR, rightBoundaryFlux lam UN VN UR), ⟨hAR,
    (vascularPressure_eq_iff_eq_inv hβ hpR hAR).mpr rfl,
    (isRightNonReflectingFlow_one_iff_eq_rightPrescribedAreaFlowOne hAR hUN QR).mpr rfl,
    isRightRelaxationBoundaryTrace_rightBoundaryFlux lam UN VN UR⟩, ?_⟩
  rintro ⟨⟨A, Q⟩, V⟩ ⟨hA, hp, hflow, htrace⟩
  obtain rfl : A = AR := (vascularPressure_eq_iff_eq_inv hβ hpR hA).mp hp
  obtain rfl : Q = QR :=
    (isRightNonReflectingFlow_one_iff_eq_rightPrescribedAreaFlowOne hAR hUN Q).mp hflow
  obtain rfl := (isRightRelaxationBoundaryTrace_iff_eq_rightBoundaryFlux lam UN VN UR V).mp htrace
  rfl

/-- Explicit left-boundary velocity `u_L` given prescribed area `AL` in velocity form (`α = 1`). -/
noncomputable def leftPrescribedAreaVel (ρ β AL : ℝ) (U1 : ℝ × ℝ) : ℝ :=
  U1.2 - AL ^ (-3 / 4 : ℝ) * √(β / (2 * ρ)) * (U1.1 - AL)
theorem leftPrescribedAreaVel_def (ρ β AL : ℝ) (U1 : ℝ × ℝ) : leftPrescribedAreaVel ρ β AL U1 =
    U1.2 - AL ^ (-3 / 4 : ℝ) * √(β / (2 * ρ)) * (U1.1 - AL) := rfl
/-- Characterization of `IsLeftNonReflectingVel` at prescribed area `AL`. -/
theorem isLeftNonReflectingVel_iff_eq_leftPrescribedAreaVel (ρ β AL uL : ℝ) (U1 : ℝ × ℝ) :
    IsLeftNonReflectingVel ρ β (AL, uL) U1 ↔ uL = leftPrescribedAreaVel ρ β AL U1 := by
  rw [isLeftNonReflectingVel_iff, leftPrescribedAreaVel_def]; dsimp only
  constructor <;> intro h <;> linarith

/-- Explicit right-boundary velocity `u_R` given prescribed area `AR` in velocity form (`α = 1`). -/
noncomputable def rightPrescribedAreaVel (ρ β : ℝ) (UN : ℝ × ℝ) (AR : ℝ) : ℝ :=
  UN.2 + AR ^ (-3 / 4 : ℝ) * √(β / (2 * ρ)) * (UN.1 - AR)
theorem rightPrescribedAreaVel_def (ρ β : ℝ) (UN : ℝ × ℝ) (AR : ℝ) :
    rightPrescribedAreaVel ρ β UN AR =
      UN.2 + AR ^ (-3 / 4 : ℝ) * √(β / (2 * ρ)) * (UN.1 - AR) := rfl
/-- Characterization of `IsRightNonReflectingVel` at prescribed area `AR`. -/
theorem isRightNonReflectingVel_iff_eq_rightPrescribedAreaVel (ρ β : ℝ) (UN : ℝ × ℝ) (AR uR : ℝ) :
    IsRightNonReflectingVel ρ β UN (AR, uR) ↔ uR = rightPrescribedAreaVel ρ β UN AR := by
  rw [isRightNonReflectingVel_iff, rightPrescribedAreaVel_def]; dsimp only
  constructor <;> intro h <;> linarith

/-- Quadratic polynomial in `QL` after eliminating the square root in `IsLeftNonReflectingFlow`. -/
noncomputable def leftPrescribedAreaQuadLHS (α ρ β AL : ℝ) (U1 : ℝ × ℝ) (QL : ℝ) : ℝ :=
  ((1 + α * (U1.1 - AL) / AL) ^ 2 - α * (α - 1) * ((U1.1 - AL) / AL) ^ 2) * QL ^ 2 -
    2 * U1.2 * (1 + α * (U1.1 - AL) / AL) * QL + (U1.2 ^ 2 - (β * √AL / (2 * ρ)) * (U1.1 - AL) ^ 2)
theorem leftPrescribedAreaQuadLHS_def (α ρ β AL : ℝ) (U1 : ℝ × ℝ) (QL : ℝ) :
    leftPrescribedAreaQuadLHS α ρ β AL U1 QL =
      ((1 + α * (U1.1 - AL) / AL) ^ 2 - α * (α - 1) * ((U1.1 - AL) / AL) ^ 2) * QL ^ 2 -
        2 * U1.2 * (1 + α * (U1.1 - AL) / AL) * QL +
        (U1.2 ^ 2 - (β * √AL / (2 * ρ)) * (U1.1 - AL) ^ 2) := rfl

/-- Quadratic polynomial in `QR` after eliminating the square root in `IsRightNonReflectingFlow`. -/
noncomputable def rightPrescribedAreaQuadLHS (α ρ β : ℝ) (UN : ℝ × ℝ) (AR QR : ℝ) : ℝ :=
  ((1 + α * (UN.1 - AR) / AR) ^ 2 - α * (α - 1) * ((UN.1 - AR) / AR) ^ 2) * QR ^ 2 -
    2 * UN.2 * (1 + α * (UN.1 - AR) / AR) * QR + (UN.2 ^ 2 - (β * √AR / (2 * ρ)) * (UN.1 - AR) ^ 2)
theorem rightPrescribedAreaQuadLHS_def (α ρ β : ℝ) (UN : ℝ × ℝ) (AR QR : ℝ) :
    rightPrescribedAreaQuadLHS α ρ β UN AR QR =
      ((1 + α * (UN.1 - AR) / AR) ^ 2 - α * (α - 1) * ((UN.1 - AR) / AR) ^ 2) * QR ^ 2 -
        2 * UN.2 * (1 + α * (UN.1 - AR) / AR) * QR +
        (UN.2 ^ 2 - (β * √AR / (2 * ρ)) * (UN.1 - AR) ^ 2) := rfl

private lemma eq_sqrt_mul_iff_sq_sub_eq_zero {X Y D : ℝ} (hD : 0 ≤ D) :
    X = √D * Y ↔ X ^ 2 - D * Y ^ 2 = 0 ∧ 0 ≤ X * Y := by
  refine ⟨?_, fun ⟨hsq, hsign⟩ ↦ ?_⟩
  · rintro rfl; rw [mul_pow, Real.sq_sqrt hD, sub_self, mul_assoc, ← sq]
    exact ⟨rfl, mul_nonneg (Real.sqrt_nonneg D) (sq_nonneg Y)⟩
  · have hsq' : X ^ 2 = (√D * Y) ^ 2 := by rw [mul_pow, Real.sq_sqrt hD]; linarith
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq' with h | h
    · exact h
    · rw [h] at hsign ⊢
      have h0 : √D * Y ^ 2 = 0 := le_antisymm
        (by linarith [show -(√D * Y) * Y = -(√D * Y ^ 2) by ring])
        (mul_nonneg (Real.sqrt_nonneg D) (sq_nonneg Y))
      rcases mul_eq_zero.mp h0 with hd | hy
      · simp [hd]
      · simp [sq_eq_zero_iff.mp hy]

/-- Quadratic characterization of `IsLeftNonReflectingFlow` (`0 ≤ waveSpeedDiscriminant`). -/
theorem isLeftNonReflectingFlow_iff_leftPrescribedAreaQuadLHS_eq_zero
    {α ρ β AL QL : ℝ} {U1 : ℝ × ℝ} (hD : 0 ≤ waveSpeedDiscriminant α ρ β (AL, QL)) :
    IsLeftNonReflectingFlow α ρ β (AL, QL) U1 ↔ leftPrescribedAreaQuadLHS α ρ β AL U1 QL = 0 ∧
      0 ≤ (U1.2 - (1 + α * (U1.1 - AL) / AL) * QL) * (U1.1 - AL) := by
  rw [isLeftNonReflectingFlow_iff, waveSpeedPlus_def]; dsimp only
  have hlin : U1.2 - QL = (α * (QL / AL) + √(waveSpeedDiscriminant α ρ β (AL, QL))) * (U1.1 - AL) ↔
      U1.2 - (1 + α * (U1.1 - AL) / AL) * QL =
        √(waveSpeedDiscriminant α ρ β (AL, QL)) * (U1.1 - AL) := by
    rw [div_eq_mul_inv, div_eq_mul_inv]; constructor <;> intro h <;> linarith
  rw [hlin, eq_sqrt_mul_iff_sq_sub_eq_zero hD, leftPrescribedAreaQuadLHS_def,
    waveSpeedDiscriminant_def]; dsimp only
  rw [show (U1.2 - (1 + α * (U1.1 - AL) / AL) * QL) ^ 2 -
      (α * (α - 1) * (QL / AL) ^ 2 + β * √AL / (2 * ρ)) * (U1.1 - AL) ^ 2 =
    ((1 + α * (U1.1 - AL) / AL) ^ 2 - α * (α - 1) * ((U1.1 - AL) / AL) ^ 2) * QL ^ 2 -
      2 * U1.2 * (1 + α * (U1.1 - AL) / AL) * QL +
      (U1.2 ^ 2 - β * √AL / (2 * ρ) * (U1.1 - AL) ^ 2) by simp only [div_eq_mul_inv]; ring]

/-- Quadratic characterization of `IsRightNonReflectingFlow` (`0 ≤ waveSpeedDiscriminant`). -/
theorem isRightNonReflectingFlow_iff_rightPrescribedAreaQuadLHS_eq_zero
    {α ρ β AR QR : ℝ} {UN : ℝ × ℝ} (hD : 0 ≤ waveSpeedDiscriminant α ρ β (AR, QR)) :
    IsRightNonReflectingFlow α ρ β UN (AR, QR) ↔ rightPrescribedAreaQuadLHS α ρ β UN AR QR = 0 ∧
      0 ≤ ((1 + α * (UN.1 - AR) / AR) * QR - UN.2) * (UN.1 - AR) := by
  rw [isRightNonReflectingFlow_iff, waveSpeedMinus_def]; dsimp only
  have hlin : UN.2 - QR = (α * (QR / AR) - √(waveSpeedDiscriminant α ρ β (AR, QR))) * (UN.1 - AR) ↔
      (1 + α * (UN.1 - AR) / AR) * QR - UN.2 =
        √(waveSpeedDiscriminant α ρ β (AR, QR)) * (UN.1 - AR) := by
    rw [div_eq_mul_inv, div_eq_mul_inv]; constructor <;> intro h <;> linarith
  rw [hlin, eq_sqrt_mul_iff_sq_sub_eq_zero hD, rightPrescribedAreaQuadLHS_def,
    waveSpeedDiscriminant_def]; dsimp only
  rw [show ((1 + α * (UN.1 - AR) / AR) * QR - UN.2) ^ 2 -
      (α * (α - 1) * (QR / AR) ^ 2 + β * √AR / (2 * ρ)) * (UN.1 - AR) ^ 2 =
    ((1 + α * (UN.1 - AR) / AR) ^ 2 - α * (α - 1) * ((UN.1 - AR) / AR) ^ 2) * QR ^ 2 -
      2 * UN.2 * (1 + α * (UN.1 - AR) / AR) * QR +
      (UN.2 ^ 2 - β * √AR / (2 * ρ) * (UN.1 - AR) ^ 2) by simp only [div_eq_mul_inv]; ring]

/-- Quartic polynomial in `s = A_L^{1/4}` for prescribed left-boundary velocity `uL` (`α = 1`). -/
noncomputable def leftPrescribedVelQuartic (ρ β A1 u1 uL s : ℝ) : ℝ :=
  √(β / (2 * ρ)) * s ^ 4 + (u1 - uL) * s ^ 3 - √(β / (2 * ρ)) * A1
theorem leftPrescribedVelQuartic_def (ρ β A1 u1 uL s : ℝ) :
    leftPrescribedVelQuartic ρ β A1 u1 uL s =
      √(β / (2 * ρ)) * s ^ 4 + (u1 - uL) * s ^ 3 - √(β / (2 * ρ)) * A1 := rfl

/-- Quartic polynomial in `s = A_R^{1/4}` for prescribed right-boundary velocity `uR` (`α = 1`). -/
noncomputable def rightPrescribedVelQuartic (ρ β AN uN uR s : ℝ) : ℝ :=
  √(β / (2 * ρ)) * s ^ 4 - (uN - uR) * s ^ 3 - √(β / (2 * ρ)) * AN
theorem rightPrescribedVelQuartic_def (ρ β AN uN uR s : ℝ) :
    rightPrescribedVelQuartic ρ β AN uN uR s =
      √(β / (2 * ρ)) * s ^ 4 - (uN - uR) * s ^ 3 - √(β / (2 * ρ)) * AN := rfl

private lemma rpow_quarter_pow_identities {A : ℝ} (hA : 0 < A) :
    0 < A ^ (1 / 4 : ℝ) ∧ (A ^ (1 / 4 : ℝ)) ^ 4 = A ∧
      (A ^ (1 / 4 : ℝ)) ^ 3 * A ^ (-3 / 4 : ℝ) = 1 := by
  refine ⟨Real.rpow_pos_of_pos hA _, ?_, ?_⟩
  · rw [← Real.rpow_natCast _ 4, Nat.cast_ofNat, ← Real.rpow_mul hA.le,
      show (1 / 4 : ℝ) * 4 = 1 by norm_num, Real.rpow_one]
  · rw [← Real.rpow_natCast _ 3, Nat.cast_ofNat, ← Real.rpow_mul hA.le, ← Real.rpow_add hA,
      show (1 / 4 : ℝ) * 3 + (-3 / 4) = 0 by norm_num, Real.rpow_zero]

/-- Quartic root characterization of `IsLeftNonReflectingVel` for `0 < AL`. -/
theorem isLeftNonReflectingVel_iff_leftPrescribedVelQuartic_eq_zero
    (ρ β A1 u1 uL : ℝ) {AL : ℝ} (hAL : 0 < AL) :
    IsLeftNonReflectingVel ρ β (AL, uL) (A1, u1) ↔
      leftPrescribedVelQuartic ρ β A1 u1 uL (AL ^ (1 / 4 : ℝ)) = 0 := by
  obtain ⟨hs, hs4, hs3⟩ := rpow_quarter_pow_identities hAL
  let s := AL ^ (1 / 4 : ℝ); have hs3_ne : s ^ 3 ≠ 0 := pow_ne_zero 3 hs.ne'
  rw [isLeftNonReflectingVel_iff, leftPrescribedVelQuartic_def]; dsimp only
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hmul := congrArg (· * s ^ 3) h
    have hrhs : AL ^ (-3 / 4 : ℝ) * √(β / (2 * ρ)) * (A1 - AL) * s ^ 3 =
        (s ^ 3 * AL ^ (-3 / 4 : ℝ)) * √(β / (2 * ρ)) * (A1 - s ^ 4) := by rw [hs4]; ring
    rw [hrhs, hs3, one_mul] at hmul; linarith
  · have h1 : (u1 - uL) * s ^ 3 = √(β / (2 * ρ)) * (A1 - AL) * (s ^ 3 * AL ^ (-3 / 4 : ℝ)) := by
      rw [hs3, mul_one, ← hs4]; linarith
    exact mul_right_cancel₀ hs3_ne (by linarith)

/-- Quartic root characterization of `IsLeftNonReflectingVel` under `AL = s ^ 4` (`0 < s`) and
flow-form substitution `u1 = Q1 / A1`. -/
theorem isLeftNonReflectingVel_pow_four_iff (ρ β A1 Q1 uL : ℝ) {s : ℝ} (hs : 0 < s) :
    IsLeftNonReflectingVel ρ β (s ^ 4, uL) (A1, Q1 / A1) ↔
      leftPrescribedVelQuartic ρ β A1 (Q1 / A1) uL s = 0 := by
  rw [isLeftNonReflectingVel_iff_leftPrescribedVelQuartic_eq_zero _ _ _ _ _ (pow_pos hs 4),
    ← Real.rpow_natCast s 4, Nat.cast_ofNat, ← Real.rpow_mul hs.le,
    show (4 : ℝ) * (1 / 4) = 1 by norm_num, Real.rpow_one]

/-- Duality between `IsRightNonReflectingVel` and `IsLeftNonReflectingVel` under negation. -/
theorem isRightNonReflectingVel_iff_isLeftNonReflectingVel_neg (ρ β AN uN AR uR : ℝ) :
    IsRightNonReflectingVel ρ β (AN, uN) (AR, uR) ↔
      IsLeftNonReflectingVel ρ β (AR, -uR) (AN, -uN) := by
  rw [isRightNonReflectingVel_iff, isLeftNonReflectingVel_iff]; dsimp only
  constructor <;> intro h <;> linarith

/-- Quartic root characterization of `IsRightNonReflectingVel` for `0 < AR`. -/
theorem isRightNonReflectingVel_iff_rightPrescribedVelQuartic_eq_zero
    (ρ β AN uN uR : ℝ) {AR : ℝ} (hAR : 0 < AR) :
    IsRightNonReflectingVel ρ β (AN, uN) (AR, uR) ↔
      rightPrescribedVelQuartic ρ β AN uN uR (AR ^ (1 / 4 : ℝ)) = 0 := by
  rw [isRightNonReflectingVel_iff_isLeftNonReflectingVel_neg,
    isLeftNonReflectingVel_iff_leftPrescribedVelQuartic_eq_zero ρ β AN (-uN) (-uR) hAR,
    leftPrescribedVelQuartic_def, rightPrescribedVelQuartic_def,
    show -uN - -uR = -(uN - uR) by ring]; ring_nf

private lemma existsUnique_pos_sub_div_cube {A1 : ℝ} (hA1 : 0 < A1) (y : ℝ) :
    ∃! s : ℝ, 0 < s ∧ s - A1 / s ^ 3 = y := by
  let g : ℝ → ℝ := fun s ↦ s - A1 / s ^ 3
  have hmono : StrictMonoOn g (Set.Ioi 0) := fun s₁ hs₁ s₂ _ hlt ↦ by
    have hdiv := div_lt_div_of_pos_left hA1 (pow_pos hs₁ 3)
      (pow_lt_pow_left₀ hlt (Set.mem_Ioi.mp hs₁).le (by norm_num))
    dsimp [g]; linarith
  let M : ℝ := |y| + 1 + A1; have hM_pos : 0 < M := by dsimp [M]; linarith [abs_nonneg y]
  let a : ℝ := min 1 (A1 / M); let b : ℝ := max 1 (|y| + A1 + 1)
  have ha_pos : 0 < a := lt_min one_pos (div_pos hA1 hM_pos)
  have ha1 : a ≤ 1 := min_le_left _ _; have hb1 : 1 ≤ b := le_max_left _ _
  have ha3 : a ^ 3 ≤ A1 / M := (calc a ^ 3 = a * a ^ 2 := by ring
    _ ≤ a * 1 := mul_le_mul_of_nonneg_left (by nlinarith) ha_pos.le
    _ = a := mul_one a).trans (min_le_right _ _)
  have hga : g a ≤ y := by
    have hdiv_ge : M ≤ A1 / a ^ 3 := (le_div_iff₀ (pow_pos ha_pos 3)).mpr
      ((mul_le_mul_of_nonneg_left ha3 hM_pos.le).trans_eq (mul_div_cancel₀ A1 hM_pos.ne'))
    dsimp [g, M] at hdiv_ge ⊢; linarith [neg_abs_le y]
  have hgb : y ≤ g b := by
    have hdiv_le : A1 / b ^ 3 ≤ A1 := div_le_self hA1.le (one_le_pow₀ hb1)
    dsimp [g]; linarith [le_max_right 1 (|y| + A1 + 1), le_abs_self y]
  have hcont : ContinuousOn g (Set.Icc a b) := continuousOn_id.sub (continuousOn_const.div
    (continuousOn_id.pow 3) fun s hs ↦ pow_ne_zero 3 (ha_pos.trans_le hs.1).ne')
  obtain ⟨s, hs_mem, hgs⟩ := intermediate_value_Icc (ha1.trans hb1) hcont ⟨hga, hgb⟩
  have hs_pos : 0 < s := ha_pos.trans_le hs_mem.1
  refine ⟨s, ⟨hs_pos, hgs⟩, fun s' ⟨hs'_pos, hgs'⟩ ↦ ?_⟩
  rcases lt_trichotomy s' s with hlt | rfl | hgt
  · linarith [hmono hs'_pos hs_pos hlt]
  · rfl
  · linarith [hmono hs_pos hs'_pos hgt]

/-- Unconditional existence and uniqueness of a strictly positive left-boundary area `AL > 0`
satisfying `IsLeftNonReflectingVel ρ β (AL, uL) (A1, u1)` (`0 < ρ`, `0 < β`, `0 < A1`). -/
theorem existsUnique_pos_area_isLeftNonReflectingVel {ρ β A1 : ℝ}
    (hρ : 0 < ρ) (hβ : 0 < β) (hA1 : 0 < A1) (u1 uL : ℝ) :
    ∃! AL : ℝ, 0 < AL ∧ IsLeftNonReflectingVel ρ β (AL, uL) (A1, u1) := by
  let κ := √(β / (2 * ρ)); have hκ_pos : 0 < κ := Real.sqrt_pos.mpr (div_pos hβ (by positivity))
  have hquart_iff : ∀ {s : ℝ}, 0 < s →
      (leftPrescribedVelQuartic ρ β A1 u1 uL s = 0 ↔ s - A1 / s ^ 3 = -(u1 - uL) / κ) := by
    intro s hs; rw [leftPrescribedVelQuartic_def]
    have := pow_ne_zero 3 hs.ne'; have hκ_ne : κ ≠ 0 := hκ_pos.ne'; dsimp [κ] at hκ_ne ⊢
    refine ⟨fun h ↦ ?_, fun h ↦ by field_simp at h; linarith⟩
    have hdiv := congrArg (· / (√(β / (2 * ρ)) * s ^ 3)) h; field_simp at hdiv ⊢; linarith
  obtain ⟨s, ⟨hs_pos, hgs⟩, hs_uniq⟩ := existsUnique_pos_sub_div_cube hA1 (-(u1 - uL) / κ)
  have hpow := isLeftNonReflectingVel_pow_four_iff ρ β A1 (A1 * u1) uL hs_pos
  rw [mul_div_cancel_left₀ u1 hA1.ne'] at hpow
  refine ⟨s ^ 4, ⟨pow_pos hs_pos 4, hpow.mpr ((hquart_iff hs_pos).mpr hgs)⟩,
    fun AL ⟨hAL_pos, hAL⟩ ↦ ?_⟩
  obtain ⟨hs', hs'4, _⟩ := rpow_quarter_pow_identities hAL_pos
  rw [isLeftNonReflectingVel_iff_leftPrescribedVelQuartic_eq_zero ρ β A1 u1 uL hAL_pos,
    hquart_iff hs'] at hAL
  rw [← hs'4, hs_uniq _ ⟨hs', hAL⟩]

/-- Unconditional existence and uniqueness of a strictly positive right-boundary area `AR > 0`
satisfying `IsRightNonReflectingVel ρ β (AN, uN) (AR, uR)` (`0 < ρ`, `0 < β`, `0 < AN`). -/
theorem existsUnique_pos_area_isRightNonReflectingVel {ρ β AN : ℝ}
    (hρ : 0 < ρ) (hβ : 0 < β) (hAN : 0 < AN) (uN uR : ℝ) :
    ∃! AR : ℝ, 0 < AR ∧ IsRightNonReflectingVel ρ β (AN, uN) (AR, uR) := by
  simp_rw [isRightNonReflectingVel_iff_isLeftNonReflectingVel_neg]
  exact existsUnique_pos_area_isLeftNonReflectingVel hρ hβ hAN (-uN) (-uR)

/-- Reflecting left-boundary simplification (`Q_L = 0`): convective `α`-terms vanish. -/
theorem isLeftNonReflectingFlow_reflecting_iff (α ρ β AL : ℝ) (U1 : ℝ × ℝ) :
    IsLeftNonReflectingFlow α ρ β (AL, 0) U1 ↔ U1.2 = √(β * √AL / (2 * ρ)) * (U1.1 - AL) := by
  rw [isLeftNonReflectingFlow_iff, waveSpeedPlus_def, waveSpeedDiscriminant_zero_flow]; simp

/-- Reflecting right-boundary simplification (`Q_R = 0`): convective `α`-terms vanish. -/
theorem isRightNonReflectingFlow_reflecting_iff (α ρ β : ℝ) (UN : ℝ × ℝ) (AR : ℝ) :
    IsRightNonReflectingFlow α ρ β UN (AR, 0) ↔ UN.2 = -√(β * √AR / (2 * ρ)) * (UN.1 - AR) := by
  rw [isRightNonReflectingFlow_iff, waveSpeedMinus_def, waveSpeedDiscriminant_zero_flow]; simp

/-- Stationary rest well-balancedness `(A, 0)` at both reflecting boundaries. -/
theorem nonReflectingFlow_rest_self (α ρ β A : ℝ) :
    IsLeftNonReflectingFlow α ρ β (A, 0) (A, 0) ∧ IsRightNonReflectingFlow α ρ β (A, 0) (A, 0) := by
  simp

/-- Sinusoidal pulse-wave inlet pressure `P_ν(t) = 60000 * sin(5 π t)` (`dyne / cm^2`). -/
noncomputable def pulseInletPressure (t : ℝ) : ℝ := 60000 * Real.sin (5 * Real.pi * t)
theorem pulseInletPressure_def (t : ℝ) :
    pulseInletPressure t = 60000 * Real.sin (5 * Real.pi * t) := rfl
@[simp, grind =] theorem pulseInletPressure_zero : pulseInletPressure 0 = 0 := by
  simp [pulseInletPressure_def]
/-- Periodicity of `pulseInletPressure` with period `2 / 5` (`0.4 s`). -/
theorem pulseInletPressure_periodic (t : ℝ) :
    pulseInletPressure (t + 2 / 5) = pulseInletPressure t := by
  rw [pulseInletPressure_def, pulseInletPressure_def,
    show 5 * Real.pi * (t + 2 / 5) = 5 * Real.pi * t + 2 * Real.pi by ring, Real.sin_add_two_pi]

/-- Alternating beating-heart inlet boundary condition (`α = 1`): imposes `pulseInletPressure t`
when `0 ≤ sin(5 π t)` and reflecting closed-valve `u_L = 0` when `sin(5 π t) < 0`. -/
def IsBeatingHeartLeftBoundary (ρ P_ext β A₀ lam t : ℝ) (UL VL U1 V1 : ℝ × ℝ) : Prop :=
  0 < UL.1 ∧ IsLeftRelaxationBoundaryTrace lam UL VL U1 V1 ∧
    if 0 ≤ Real.sin (5 * Real.pi * t) then
      vascularPressure P_ext β A₀ UL.1 = pulseInletPressure t ∧ IsLeftNonReflectingFlow 1 ρ β UL U1
    else UL.2 = 0 ∧ IsLeftNonReflectingVel ρ β (UL.1, 0) (U1.1, U1.2 / U1.1)
theorem isBeatingHeartLeftBoundary_def (ρ P_ext β A₀ lam t : ℝ) (UL VL U1 V1 : ℝ × ℝ) :
    IsBeatingHeartLeftBoundary ρ P_ext β A₀ lam t UL VL U1 V1 ↔
      0 < UL.1 ∧ IsLeftRelaxationBoundaryTrace lam UL VL U1 V1 ∧
        if 0 ≤ Real.sin (5 * Real.pi * t) then
          vascularPressure P_ext β A₀ UL.1 = pulseInletPressure t ∧
            IsLeftNonReflectingFlow 1 ρ β UL U1
        else UL.2 = 0 ∧ IsLeftNonReflectingVel ρ β (UL.1, 0) (U1.1, U1.2 / U1.1) := Iff.rfl
@[simp, grind =] theorem isBeatingHeartLeftBoundary_iff (ρ P_ext β A₀ lam t : ℝ)
    (UL VL U1 V1 : ℝ × ℝ) : IsBeatingHeartLeftBoundary ρ P_ext β A₀ lam t UL VL U1 V1 ↔
      0 < UL.1 ∧ IsLeftRelaxationBoundaryTrace lam UL VL U1 V1 ∧
        if 0 ≤ Real.sin (5 * Real.pi * t) then
          vascularPressure P_ext β A₀ UL.1 = pulseInletPressure t ∧
            IsLeftNonReflectingFlow 1 ρ β UL U1
        else UL.2 = 0 ∧ IsLeftNonReflectingVel ρ β (UL.1, 0) (U1.1, U1.2 / U1.1) := Iff.rfl

/-- Unique solvability of `(UL, VL)` for `IsBeatingHeartLeftBoundary` at every time `t : ℝ` on the
physiological human aorta (`ρ = aortaDensity`, `P_ext = 0`, `β = aortaBeta`, `A₀ = aortaAreaRef`).
-/
theorem existsUnique_aorta_beatingHeartLeftBoundary (lam t : ℝ) {U1 : ℝ × ℝ} (V1 : ℝ × ℝ)
    (hU1 : 0 < U1.1) : ∃! B : (ℝ × ℝ) × (ℝ × ℝ),
      IsBeatingHeartLeftBoundary aortaDensity 0 aortaBeta aortaAreaRef lam t B.1 B.2 U1 V1 := by
  by_cases hsin : 0 ≤ Real.sin (5 * Real.pi * t)
  · have hp_pos : 0 - aortaBeta * √aortaAreaRef < pulseInletPressure t := by
      have h1 := mul_pos aortaBeta_pos (Real.sqrt_pos.mpr aortaAreaRef_pos)
      have h2 : 0 ≤ pulseInletPressure t := by rw [pulseInletPressure_def]; positivity
      linarith
    obtain ⟨B, ⟨hA, hp, hflow, htrace⟩, huniq⟩ := existsUnique_leftPrescribedPressure_flowOne
      (ρ := aortaDensity) (lam := lam) (V1 := V1) aortaBeta_pos hp_pos hU1
    refine ⟨B, ?_, fun B' hB' ↦ huniq B' ?_⟩
    · dsimp only; rw [isBeatingHeartLeftBoundary_iff]; simp only [hsin, ↓reduceIte]
      exact ⟨hA, htrace, hp, hflow⟩
    · simp only [isBeatingHeartLeftBoundary_iff, hsin, ↓reduceIte] at hB'
      exact ⟨hB'.1, hB'.2.2.1, hB'.2.2.2, hB'.2.1⟩
  · obtain ⟨AL, ⟨hAL, hvel⟩, hAL_uniq⟩ := existsUnique_pos_area_isLeftNonReflectingVel
      aortaDensity_pos aortaBeta_pos hU1 (U1.2 / U1.1) 0
    let UL : ℝ × ℝ := (AL, 0)
    refine ⟨(UL, leftBoundaryFlux lam UL U1 V1), ?_, ?_⟩
    · dsimp only; rw [isBeatingHeartLeftBoundary_iff]; simp only [hsin, ↓reduceIte]
      exact ⟨hAL, isLeftRelaxationBoundaryTrace_leftBoundaryFlux lam UL U1 V1, rfl, hvel⟩
    · rintro ⟨⟨A, Q⟩, V⟩ hB'
      simp only [isBeatingHeartLeftBoundary_iff, hsin, ↓reduceIte] at hB'
      rcases hB' with ⟨hA, htrace, rfl, hvel'⟩
      obtain rfl : A = AL := hAL_uniq A ⟨hA, hvel'⟩
      obtain rfl := (isLeftRelaxationBoundaryTrace_iff_eq_leftBoundaryFlux lam UL V U1 V1).mp htrace
      rfl

/-! ### 4. Second-Order Three-Point Non-Reflecting Boundary Conditions -/

/-- Three-point forward finite-difference stencil `4 v_1 - 3 v_0 - v_2` at the left boundary. -/
def threePointForwardDiff (v0 v1 v2 : ℝ × ℝ) : ℝ × ℝ := (4 : ℝ) • v1 - (3 : ℝ) • v0 - v2
theorem threePointForwardDiff_def (v0 v1 v2 : ℝ × ℝ) :
    threePointForwardDiff v0 v1 v2 = (4 : ℝ) • v1 - (3 : ℝ) • v0 - v2 := rfl
@[simp, grind =] theorem threePointForwardDiff_fst (v0 v1 v2 : ℝ × ℝ) :
    (threePointForwardDiff v0 v1 v2).1 = 4 * v1.1 - 3 * v0.1 - v2.1 := rfl
@[simp, grind =] theorem threePointForwardDiff_snd (v0 v1 v2 : ℝ × ℝ) :
    (threePointForwardDiff v0 v1 v2).2 = 4 * v1.2 - 3 * v0.2 - v2.2 := rfl

/-- Three-point backward finite-difference stencil `3 v_R - 4 v_N + v_{N-1}` at the right boundary.
-/
def threePointBackwardDiff (vNm1 vN vR : ℝ × ℝ) : ℝ × ℝ := (3 : ℝ) • vR - (4 : ℝ) • vN + vNm1
theorem threePointBackwardDiff_def (vNm1 vN vR : ℝ × ℝ) :
    threePointBackwardDiff vNm1 vN vR = (3 : ℝ) • vR - (4 : ℝ) • vN + vNm1 := rfl
@[simp, grind =] theorem threePointBackwardDiff_fst (vNm1 vN vR : ℝ × ℝ) :
    (threePointBackwardDiff vNm1 vN vR).1 = 3 * vR.1 - 4 * vN.1 + vNm1.1 := rfl
@[simp, grind =] theorem threePointBackwardDiff_snd (vNm1 vN vR : ℝ × ℝ) :
    (threePointBackwardDiff vNm1 vN vR).2 = 3 * vR.2 - 4 * vN.2 + vNm1.2 := rfl

/-- Second-order exactness of `(2 * dx)⁻¹ • threePointForwardDiff` on quadratic polynomials. -/
theorem threePointForwardDiff_quadratic_exact {dx : ℝ} (hdx : dx ≠ 0) (x0 : ℝ) (a b c : ℝ × ℝ) :
    let q : ℝ → ℝ × ℝ := fun x ↦ x ^ 2 • a + x • b + c
    (2 * dx)⁻¹ • threePointForwardDiff (q x0) (q (x0 + dx)) (q (x0 + 2 * dx)) =
      (2 * x0) • a + b := by
  intro q; ext <;> simp [q] <;> field_simp <;> ring

/-- Second-order exactness of `(2 * dx)⁻¹ • threePointBackwardDiff` on quadratic polynomials. -/
theorem threePointBackwardDiff_quadratic_exact {dx : ℝ} (hdx : dx ≠ 0) (xR : ℝ) (a b c : ℝ × ℝ) :
    let q : ℝ → ℝ × ℝ := fun x ↦ x ^ 2 • a + x • b + c
    (2 * dx)⁻¹ • threePointBackwardDiff (q (xR - 2 * dx)) (q (xR - dx)) (q xR) =
      (2 * xR) • a + b := by
  intro q; ext <;> simp [q] <;> field_simp <;> ring

/-- Second-order left non-reflecting condition `l_1(U_L)^T (4 V_1 - 3 V_L - V_2) = 0`. -/
def IsLeftSecondOrderNonReflectingFlux (α ρ β : ℝ) (UL VL V1 V2 : ℝ × ℝ) : Prop :=
  dotProduct (flowLeftEigvecMinus α ρ β UL)
    ![(threePointForwardDiff VL V1 V2).1, (threePointForwardDiff VL V1 V2).2] = 0
theorem isLeftSecondOrderNonReflectingFlux_def (α ρ β : ℝ) (UL VL V1 V2 : ℝ × ℝ) :
    IsLeftSecondOrderNonReflectingFlux α ρ β UL VL V1 V2 ↔ dotProduct (flowLeftEigvecMinus α ρ β UL)
      ![(threePointForwardDiff VL V1 V2).1, (threePointForwardDiff VL V1 V2).2] = 0 := Iff.rfl
@[simp, grind =] theorem isLeftSecondOrderNonReflectingFlux_iff (α ρ β : ℝ) (UL VL V1 V2 : ℝ × ℝ) :
    IsLeftSecondOrderNonReflectingFlux α ρ β UL VL V1 V2 ↔ dotProduct (flowLeftEigvecMinus α ρ β UL)
      ![(threePointForwardDiff VL V1 V2).1, (threePointForwardDiff VL V1 V2).2] = 0 := Iff.rfl

/-- Equilibrium specialization `l_1(U_L)^T (4 F(U_1) - 3 F(U_L) - F(U_2)) = 0`. -/
theorem isLeftSecondOrderNonReflectingFlux_flowFlux_iff (α ρ P_ext β A₀ : ℝ) (UL U1 U2 : ℝ × ℝ) :
    IsLeftSecondOrderNonReflectingFlux α ρ β UL
        (flowFlux α ρ P_ext β A₀ UL) (flowFlux α ρ P_ext β A₀ U1) (flowFlux α ρ P_ext β A₀ U2) ↔
      dotProduct (flowLeftEigvecMinus α ρ β UL)
        ![4 * (flowFlux α ρ P_ext β A₀ U1).1 - 3 * (flowFlux α ρ P_ext β A₀ UL).1 -
            (flowFlux α ρ P_ext β A₀ U2).1,
          4 * (flowFlux α ρ P_ext β A₀ U1).2 - 3 * (flowFlux α ρ P_ext β A₀ UL).2 -
            (flowFlux α ρ P_ext β A₀ U2).2] = 0 := Iff.rfl

/-- Second-order right non-reflecting condition `l_2(U_R)^T (3 V_R - 4 V_N + V_{N-1}) = 0`. -/
def IsRightSecondOrderNonReflectingFlux (α ρ β : ℝ) (VNm1 VN UR VR : ℝ × ℝ) : Prop :=
  dotProduct (flowLeftEigvecPlus α ρ β UR)
    ![(threePointBackwardDiff VNm1 VN VR).1, (threePointBackwardDiff VNm1 VN VR).2] = 0
theorem isRightSecondOrderNonReflectingFlux_def (α ρ β : ℝ) (VNm1 VN UR VR : ℝ × ℝ) :
    IsRightSecondOrderNonReflectingFlux α ρ β VNm1 VN UR VR ↔
      dotProduct (flowLeftEigvecPlus α ρ β UR)
        ![(threePointBackwardDiff VNm1 VN VR).1,
          (threePointBackwardDiff VNm1 VN VR).2] = 0 := Iff.rfl
@[simp, grind =] theorem isRightSecondOrderNonReflectingFlux_iff (α ρ β : ℝ)
    (VNm1 VN UR VR : ℝ × ℝ) : IsRightSecondOrderNonReflectingFlux α ρ β VNm1 VN UR VR ↔
      dotProduct (flowLeftEigvecPlus α ρ β UR)
        ![(threePointBackwardDiff VNm1 VN VR).1,
          (threePointBackwardDiff VNm1 VN VR).2] = 0 := Iff.rfl

/-- Trace-eliminated second-order left non-reflecting condition in `(A, Q)` and `V` variables. -/
def IsLeftSecondOrderNonReflectingFlow (α ρ β lam : ℝ) (UL U1 V1 V2 : ℝ × ℝ) : Prop :=
  3 * lam * (U1.2 - UL.2) + V1.2 - V2.2 =
    waveSpeedPlus α ρ β UL * (3 * lam * (U1.1 - UL.1) + V1.1 - V2.1)
theorem isLeftSecondOrderNonReflectingFlow_def (α ρ β lam : ℝ) (UL U1 V1 V2 : ℝ × ℝ) :
    IsLeftSecondOrderNonReflectingFlow α ρ β lam UL U1 V1 V2 ↔
      3 * lam * (U1.2 - UL.2) + V1.2 - V2.2 =
        waveSpeedPlus α ρ β UL * (3 * lam * (U1.1 - UL.1) + V1.1 - V2.1) := Iff.rfl
@[simp, grind =] theorem isLeftSecondOrderNonReflectingFlow_iff (α ρ β lam : ℝ)
    (UL U1 V1 V2 : ℝ × ℝ) : IsLeftSecondOrderNonReflectingFlow α ρ β lam UL U1 V1 V2 ↔
      3 * lam * (U1.2 - UL.2) + V1.2 - V2.2 =
        waveSpeedPlus α ρ β UL * (3 * lam * (U1.1 - UL.1) + V1.1 - V2.1) := Iff.rfl

/-- Trace-eliminated second-order right non-reflecting condition in `(A, Q)` and `V` variables. -/
def IsRightSecondOrderNonReflectingFlow (α ρ β lam : ℝ) (UN VN VNm1 UR : ℝ × ℝ) : Prop :=
  3 * lam * (UN.2 - UR.2) - (VN.2 - VNm1.2) =
    waveSpeedMinus α ρ β UR * (3 * lam * (UN.1 - UR.1) - (VN.1 - VNm1.1))
theorem isRightSecondOrderNonReflectingFlow_def (α ρ β lam : ℝ) (UN VN VNm1 UR : ℝ × ℝ) :
    IsRightSecondOrderNonReflectingFlow α ρ β lam UN VN VNm1 UR ↔
      3 * lam * (UN.2 - UR.2) - (VN.2 - VNm1.2) =
        waveSpeedMinus α ρ β UR * (3 * lam * (UN.1 - UR.1) - (VN.1 - VNm1.1)) := Iff.rfl
@[simp, grind =] theorem isRightSecondOrderNonReflectingFlow_iff (α ρ β lam : ℝ)
    (UN VN VNm1 UR : ℝ × ℝ) : IsRightSecondOrderNonReflectingFlow α ρ β lam UN VN VNm1 UR ↔
      3 * lam * (UN.2 - UR.2) - (VN.2 - VNm1.2) =
        waveSpeedMinus α ρ β UR * (3 * lam * (UN.1 - UR.1) - (VN.1 - VNm1.1)) := Iff.rfl

/-- Equivalence of `IsLeftSecondOrderNonReflectingFlux` and `IsLeftSecondOrderNonReflectingFlow`
under `IsLeftRelaxationBoundaryTrace`. -/
theorem isLeftSecondOrderNonReflectingFlux_iff_flow {α ρ β lam : ℝ} {UL VL U1 V1 V2 : ℝ × ℝ}
    (htrace : IsLeftRelaxationBoundaryTrace lam UL VL U1 V1) :
    IsLeftSecondOrderNonReflectingFlux α ρ β UL VL V1 V2 ↔
      IsLeftSecondOrderNonReflectingFlow α ρ β lam UL U1 V1 V2 := by
  rw [(isLeftRelaxationBoundaryTrace_iff_eq_leftBoundaryFlux lam UL VL U1 V1).mp htrace,
    isLeftSecondOrderNonReflectingFlux_iff, isLeftSecondOrderNonReflectingFlow_iff]
  simp only [dotProduct, Fin.sum_univ_two, Fin.isValue, flowLeftEigvecMinus_zero,
    flowLeftEigvecMinus_one, Matrix.cons_val_zero, Matrix.cons_val_one, one_mul,
    threePointForwardDiff_fst, threePointForwardDiff_snd, leftBoundaryFlux_fst,
    leftBoundaryFlux_snd]
  constructor <;> intro h <;> linarith

/-- Equivalence of `IsRightSecondOrderNonReflectingFlux` and `IsRightSecondOrderNonReflectingFlow`
under `IsRightRelaxationBoundaryTrace`. -/
theorem isRightSecondOrderNonReflectingFlux_iff_flow {α ρ β lam : ℝ} {VNm1 UN VN UR VR : ℝ × ℝ}
    (htrace : IsRightRelaxationBoundaryTrace lam UN VN UR VR) :
    IsRightSecondOrderNonReflectingFlux α ρ β VNm1 VN UR VR ↔
      IsRightSecondOrderNonReflectingFlow α ρ β lam UN VN VNm1 UR := by
  rw [(isRightRelaxationBoundaryTrace_iff_eq_rightBoundaryFlux lam UN VN UR VR).mp htrace,
    isRightSecondOrderNonReflectingFlux_iff, isRightSecondOrderNonReflectingFlow_iff]
  simp only [dotProduct, Fin.sum_univ_two, Fin.isValue, flowLeftEigvecPlus_zero,
    flowLeftEigvecPlus_one, Matrix.cons_val_zero, Matrix.cons_val_one, one_mul,
    threePointBackwardDiff_fst, threePointBackwardDiff_snd, rightBoundaryFlux_fst,
    rightBoundaryFlux_snd]
  constructor <;> intro h <;> linarith

/-- Printed second-order left non-reflecting condition with `β * √A_L / (2 * ρ * A₀)`. -/
def IsLeftSecondOrderNonReflectingFlowPrinted (α ρ β A₀ lam : ℝ) (UL U1 V1 V2 : ℝ × ℝ) : Prop :=
  3 * lam * (U1.2 - UL.2) + V1.2 - V2.2 =
    (α * (UL.2 / UL.1) + √(α * (α - 1) * (UL.2 / UL.1) ^ 2 + β * √UL.1 / (2 * ρ * A₀))) *
      (3 * lam * (U1.1 - UL.1) + V1.1 - V2.1)
theorem isLeftSecondOrderNonReflectingFlowPrinted_def (α ρ β A₀ lam : ℝ) (UL U1 V1 V2 : ℝ × ℝ) :
    IsLeftSecondOrderNonReflectingFlowPrinted α ρ β A₀ lam UL U1 V1 V2 ↔
      3 * lam * (U1.2 - UL.2) + V1.2 - V2.2 =
        (α * (UL.2 / UL.1) + √(α * (α - 1) * (UL.2 / UL.1) ^ 2 + β * √UL.1 / (2 * ρ * A₀))) *
          (3 * lam * (U1.1 - UL.1) + V1.1 - V2.1) := Iff.rfl
@[simp, grind =] theorem isLeftSecondOrderNonReflectingFlowPrinted_iff (α ρ β A₀ lam : ℝ)
    (UL U1 V1 V2 : ℝ × ℝ) : IsLeftSecondOrderNonReflectingFlowPrinted α ρ β A₀ lam UL U1 V1 V2 ↔
      3 * lam * (U1.2 - UL.2) + V1.2 - V2.2 =
        (α * (UL.2 / UL.1) + √(α * (α - 1) * (UL.2 / UL.1) ^ 2 + β * √UL.1 / (2 * ρ * A₀))) *
          (3 * lam * (U1.1 - UL.1) + V1.1 - V2.1) := Iff.rfl

/-- When `A₀ = 1`, `IsLeftSecondOrderNonReflectingFlowPrinted` agrees with
`IsLeftSecondOrderNonReflectingFlow`. -/
theorem isLeftSecondOrderNonReflectingFlowPrinted_one_iff (α ρ β lam : ℝ) (UL U1 V1 V2 : ℝ × ℝ) :
    IsLeftSecondOrderNonReflectingFlowPrinted α ρ β 1 lam UL U1 V1 V2 ↔
      IsLeftSecondOrderNonReflectingFlow α ρ β lam UL U1 V1 V2 := by
  rw [isLeftSecondOrderNonReflectingFlowPrinted_iff, isLeftSecondOrderNonReflectingFlow_iff,
    waveSpeedPlus_def, waveSpeedDiscriminant_def, mul_one]

/-- Physiological human aorta counterexample separating `IsLeftSecondOrderNonReflectingFlowPrinted`
from `IsLeftSecondOrderNonReflectingFlux` and `IsLeftSecondOrderNonReflectingFlow`. -/
theorem leftSecondOrderNonReflectingFlowPrinted_aorta_counterexample :
    let UL : ℝ × ℝ := (aortaAreaRef, 0)
    let U1 : ℝ × ℝ := (2 * aortaAreaRef, waveSpeedPlus 1 aortaDensity aortaBeta UL * aortaAreaRef)
    let V1 := flowFlux 1 aortaDensity 0 aortaBeta aortaAreaRef U1
    ∃ lam : ℝ, ∃ VL : ℝ × ℝ, 0 < UL.1 ∧ 0 < U1.1 ∧ 0 < lam ∧
      IsSubcharacteristicSpeed 1 aortaDensity aortaBeta UL lam ∧
      IsSubcharacteristicSpeed 1 aortaDensity aortaBeta U1 lam ∧
      IsLeftRelaxationBoundaryTrace lam UL VL U1 V1 ∧
      IsLeftSecondOrderNonReflectingFlux 1 aortaDensity aortaBeta UL VL V1 V1 ∧
      IsLeftSecondOrderNonReflectingFlow 1 aortaDensity aortaBeta lam UL U1 V1 V1 ∧
      ¬ IsLeftSecondOrderNonReflectingFlowPrinted 1 aortaDensity aortaBeta aortaAreaRef lam
        UL U1 V1 V1 := by
  intro UL U1 V1
  obtain ⟨lam, hlam_pos, hsubL, hsub1⟩ := exists_pos_subcharacteristic_pair U1
    (waveSpeed_signs_zero_flow 1 aortaDensity_pos aortaBeta_pos aortaAreaRef_pos).2
  let VL := leftBoundaryFlux lam UL U1 V1
  have htrace := isLeftRelaxationBoundaryTrace_leftBoundaryFlux lam UL U1 V1
  have hflow : IsLeftSecondOrderNonReflectingFlow 1 aortaDensity aortaBeta lam UL U1 V1 V1 := by
    rw [isLeftSecondOrderNonReflectingFlow_iff]; dsimp [UL, U1]; ring
  refine ⟨lam, VL, aortaAreaRef_pos, by dsimp [U1]; linarith [aortaAreaRef_pos], hlam_pos, hsubL,
    hsub1, htrace, (isLeftSecondOrderNonReflectingFlux_iff_flow htrace).mpr hflow, hflow, ?_⟩
  rw [isLeftSecondOrderNonReflectingFlowPrinted_iff]; dsimp [UL, U1]
  have h3_ne : 3 * lam * aortaAreaRef ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) hlam_pos.ne') aortaAreaRef_pos.ne'
  rw [sub_zero, add_sub_cancel_right, add_sub_cancel_right, zero_div, one_mul, sub_self, mul_zero,
    zero_mul, zero_add, zero_add, show 2 * aortaAreaRef - aortaAreaRef = aortaAreaRef by ring,
    show 3 * lam * (waveSpeedPlus 1 aortaDensity aortaBeta (aortaAreaRef, 0) * aortaAreaRef) =
      waveSpeedPlus 1 aortaDensity aortaBeta (aortaAreaRef, 0) * (3 * lam * aortaAreaRef) by ring,
    mul_eq_mul_right_iff, or_iff_left h3_ne, waveSpeedPlus_def, waveSpeedDiscriminant_zero_flow]
  simp only [zero_div, one_mul, zero_add]
  exact fun heq ↦ sqrt_div_aorta_ne aortaDensity_pos aortaBeta_pos aortaAreaRef_pos
    aortaAreaRef_pos (by norm_num [aortaAreaRef_def]) heq.symm

end Papers.arxiv_2501_16115.Hemodynamics

end
