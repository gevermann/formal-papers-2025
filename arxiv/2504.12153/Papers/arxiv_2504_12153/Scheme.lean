module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Shaoshuai Chu, Alexander Kurganov, Saeed Mohammadian, and Zuduo Zheng, "Central-Upwind Scheme for
the Phase-Transition Traffic Flow Model", arXiv:2504.12153, https://arxiv.org/abs/2504.12153.
Original paper copyright (c) 2025 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2504_12153/README.md. -/

public import PaperLib.NumericalAnalysis.FiniteVolume.CentralUpwind
public import Papers.arxiv_2504_12153.Eigenstructure
public import Papers.arxiv_2504_12153.Projection

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Central-Upwind Scheme and Projected SSP-RK3 for the Phase-Transition Traffic Model

Formalization of the second-order semi-discrete central-upwind finite-volume scheme, three-domain
reconstruction with local characteristic decomposition and phase-space projection, one-sided
propagation speeds, mass conservation, and free-flow invariant-domain stability from Sections 3–4
and Appendices A–B of Chu, Kurganov, Mohammadian, and Zheng (`arXiv:2504.12153`).

## Main declarations

- Domain detection: `isPhaseInterface`, `inDomainIII`, `not_inDomainIII_of_freeFlow`,
  `not_inDomainIII_of_congested`, `isPhaseInterface_table1_test1`.
- Three-domain reconstruction and traces: `ptmDomainIReconstructLeftPlus`,
  `ptmDomainIReconstructRightMinus`, `ptmDomainIReconstructLeftPlus_mem_freeFlowCurve`,
  `ptmDomainIReconstructRightMinus_mem_freeFlowCurve`, `ptmDomainIIIReconstructLeftPlus`,
  `ptmDomainIIIReconstructRightMinus`, `ptmDomainIIIReconstructLeftPlus_mem_union`,
  `ptmDomainIIIReconstructRightMinus_mem_union`, `ptmCharMatrixPair`,
  `ptmCharMatrixPair_mul_eq_one`, `ptmDomainIIInterfaceTraces`,
  `ptmDomainIIInterfaceTraces_const`, `ptmInterfaceTraces`, `ptmInterfaceTraces_const`,
  `ptmInterfaceTraces_mem_freeFlowCurve_of_all_freeFlow`.
- One-sided propagation speeds: `ptmLambda1`, `ptmLambda2`, `ptmSpeedPlus`, `ptmSpeedMinus`,
  `ptmSpeed_congested_congested`, `ptmSpeed_freeFlow_freeFlow`, `ptmSpeed_congested_freeFlow`,
  `ptmSpeed_freeFlow_congested`, `ptmSpeedMinus_nonpos`, `ptmSpeedPlus_nonneg`,
  `ptmSpeedPlus_le_vMax`, `ptmSpeedMinus_lt_ptmSpeedPlus`.
- Numerical flux, semi-discrete ODE, conservation, and invariant-domain stability: `ptmCuFlux`,
  `ptmInterfaceFlux`, `ptmSemiDiscreteRhs`, `ptmProjectedEulerStep`, `ptmSSPRK3RawStages`,
  `ptmSSPRK3ProjectedStep`, `ptmSSPRK3StageProjectedStep`, `ptmCuFlux_self`, `ptmCuFlux_freeFlow`,
  `ptmSemiDiscreteRhs_const`, `sum_Icc_ptmSemiDiscreteRhs`, `sum_Icc_ptmSSPRK3ProjectedStep_fst`,
  `sum_Icc_ptmSSPRK3StageProjectedStep_fst`,
  `ptmProjectedEulerStep_mem_freeFlowCurve_of_all_freeFlow`,
  `ptmSSPRK3StageProjectedStep_mem_freeFlowCurve_of_all_freeFlow`.

## Source correspondence

- `CKMZ_PTM_Revised.tex`:
  Section 3, semi-discrete ODE, central-upwind numerical flux, one-sided propagation speeds
  (`\label{3.3a}`,
  lines 413–483), Remark 3.1 (lines 385–405), Section 3.1 projection,
  Appendix A generalized minmod reconstruction, Appendix B local characteristic
  decomposition, and Section 4 SSP-RK3 time integration with CFL `0.4`.

## Formalization Notes

None.
-/

@[expose] public section

namespace PhaseTransitionTraffic

open NumericalAnalysis.FiniteVolume

private lemma table1Params_rhoCrF : table1Params.rhoCrF = 0.02 := rfl

/-! ### 1. Domain I / II / III Interface Detection -/

/-- Phase-interface predicate at cell boundary $x_{J + 1/2}$: holds when adjacent cell densities
satisfy $(\bar{\rho}_J - \rho^f_{\mathrm{cr}})(\bar{\rho}_{J+1} - \rho^f_{\mathrm{cr}}) \le 0$. -/
def isPhaseInterface (p : TrafficFlowParams) (u : ℤ → Fin 2 → ℝ) (J : ℤ) : Prop :=
  (u J 0 - p.rhoCrF) * (u (J + 1) 0 - p.rhoCrF) ≤ 0

theorem isPhaseInterface_def (p : TrafficFlowParams) (u : ℤ → Fin 2 → ℝ) (J : ℤ) :
    isPhaseInterface p u J = ((u J 0 - p.rhoCrF) * (u (J + 1) 0 - p.rhoCrF) ≤ 0) := rfl

@[simp, grind =]
theorem isPhaseInterface_iff (p : TrafficFlowParams) (u : ℤ → Fin 2 → ℝ) (J : ℤ) :
    isPhaseInterface p u J ↔ (u J 0 - p.rhoCrF) * (u (J + 1) 0 - p.rhoCrF) ≤ 0 := Iff.rfl

/-- Domain III predicate for cell $j$: cell $C_j$ lies in the six-cell neighborhood
$\{J - 2, \dots, J + 3\}$ around some phase interface $x_{J + 1/2}$. -/
def inDomainIII (p : TrafficFlowParams) (u : ℤ → Fin 2 → ℝ) (j : ℤ) : Prop :=
  ∃ J : ℤ, isPhaseInterface p u J ∧ j ∈ Set.Icc (J - 2) (J + 3)

theorem inDomainIII_def (p : TrafficFlowParams) (u : ℤ → Fin 2 → ℝ) (j : ℤ) :
    inDomainIII p u j = (∃ J : ℤ, isPhaseInterface p u J ∧ j ∈ Set.Icc (J - 2) (J + 3)) := rfl

@[simp, grind =]
theorem inDomainIII_iff (p : TrafficFlowParams) (u : ℤ → Fin 2 → ℝ) (j : ℤ) :
    inDomainIII p u j ↔ ∃ J : ℤ, isPhaseInterface p u J ∧ j ∈ Set.Icc (J - 2) (J + 3) := Iff.rfl

/-- When every cell density is strictly below $\rho^f_{\mathrm{cr}}$, no cell lies in Domain III. -/
theorem not_inDomainIII_of_freeFlow (p : TrafficFlowParams) (u : ℤ → Fin 2 → ℝ)
    (hu : ∀ k : ℤ, u k 0 < p.rhoCrF) (j : ℤ) : ¬ inDomainIII p u j := by
  rintro ⟨J, hJ, _⟩
  rw [isPhaseInterface_iff] at hJ
  linarith [mul_pos_of_neg_of_neg (sub_neg.mpr (hu J)) (sub_neg.mpr (hu (J + 1)))]

/-- When every cell density is strictly above $\rho^f_{\mathrm{cr}}$, no cell lies in Domain III. -/
theorem not_inDomainIII_of_congested (p : TrafficFlowParams) (u : ℤ → Fin 2 → ℝ)
    (hu : ∀ k : ℤ, p.rhoCrF < u k 0) (j : ℤ) : ¬ inDomainIII p u j := by
  rintro ⟨J, hJ, _⟩
  rw [isPhaseInterface_iff] at hJ
  linarith [mul_pos (sub_pos.mpr (hu J)) (sub_pos.mpr (hu (J + 1)))]

/-- Table 1 Test 1 Riemann jump across $J = 0$ detects a phase interface. -/
theorem isPhaseInterface_table1_test1 :
    isPhaseInterface table1Params
      (fun k ↦ if k ≤ 0 then ![0.011, freeFlowQ table1Params 0.011] else ![0.0825, 0.7684]) 0 := by
  rw [isPhaseInterface_iff, table1Params_rhoCrF]
  have h0 : (0 : ℤ) ≤ 0 := le_rfl
  simp only [h0, ↓reduceIte, Matrix.cons_val_zero]
  norm_num

/-! ### 2. Three-Domain MUSCL Reconstruction and State Projection -/

/-- Domain I left-edge projected MUSCL reconstruction ($\theta = 3/2$ on density $\rho$). -/
noncomputable def ptmDomainIReconstructLeftPlus (p : TrafficFlowParams)
    (uL uC uR : Fin 2 → ℝ) : Fin 2 → ℝ :=
  projectState p ![genMusclLeftPlus (3 / 2) (uL 0) (uC 0) (uR 0), 0]

theorem ptmDomainIReconstructLeftPlus_def (p : TrafficFlowParams) (uL uC uR : Fin 2 → ℝ) :
    ptmDomainIReconstructLeftPlus p uL uC uR =
      projectState p ![genMusclLeftPlus (3 / 2) (uL 0) (uC 0) (uR 0), 0] := rfl

/-- Domain I right-edge projected MUSCL reconstruction ($\theta = 3/2$ on density $\rho$). -/
noncomputable def ptmDomainIReconstructRightMinus (p : TrafficFlowParams)
    (uL uC uR : Fin 2 → ℝ) : Fin 2 → ℝ :=
  projectState p ![genMusclRightMinus (3 / 2) (uL 0) (uC 0) (uR 0), 0]

theorem ptmDomainIReconstructRightMinus_def (p : TrafficFlowParams) (uL uC uR : Fin 2 → ℝ) :
    ptmDomainIReconstructRightMinus p uL uC uR =
      projectState p ![genMusclRightMinus (3 / 2) (uL 0) (uC 0) (uR 0), 0] := rfl

/-- When the neighboring densities $u_L(0), u_C(0)$ lie in $[0, \rho^f_{\mathrm{cr}}]$,
`ptmDomainIReconstructLeftPlus` lies on `freeFlowCurve p`. -/
theorem ptmDomainIReconstructLeftPlus_mem_freeFlowCurve (p : TrafficFlowParams)
    {uL uC : Fin 2 → ℝ} (huL : uL 0 ∈ Set.Icc 0 p.rhoCrF) (huC : uC 0 ∈ Set.Icc 0 p.rhoCrF)
    (uR : Fin 2 → ℝ) : ptmDomainIReconstructLeftPlus p uL uC uR ∈ freeFlowCurve p := by
  have hm :=
    genMusclLeftPlus_mem_Icc (θ := 3 / 2) (by norm_num) (by norm_num) (uL 0) (uC 0) (uR 0)
  rw [ptmDomainIReconstructLeftPlus_def]
  exact projectState_mem_freeFlowCurve_of_le p
    (le_trans (le_min huL.1 huC.1) hm.1) (le_trans hm.2 (max_le huL.2 huC.2))

/-- When the neighboring densities $u_C(0), u_R(0)$ lie in $[0, \rho^f_{\mathrm{cr}}]$,
`ptmDomainIReconstructRightMinus` lies on `freeFlowCurve p`. -/
theorem ptmDomainIReconstructRightMinus_mem_freeFlowCurve (p : TrafficFlowParams) (uL : Fin 2 → ℝ)
    {uC uR : Fin 2 → ℝ} (huC : uC 0 ∈ Set.Icc 0 p.rhoCrF) (huR : uR 0 ∈ Set.Icc 0 p.rhoCrF) :
    ptmDomainIReconstructRightMinus p uL uC uR ∈ freeFlowCurve p := by
  have hm :=
    genMusclRightMinus_mem_Icc (θ := 3 / 2) (by norm_num) (by norm_num) (uL 0) (uC 0) (uR 0)
  rw [ptmDomainIReconstructRightMinus_def]
  exact projectState_mem_freeFlowCurve_of_le p
    (le_trans (le_min huC.1 huR.1) hm.1) (le_trans hm.2 (max_le huC.2 huR.2))

/-- On a constant free-flow state $u \in L_f$, `ptmDomainIReconstructLeftPlus` returns $u$. -/
theorem ptmDomainIReconstructLeftPlus_const (p : TrafficFlowParams) {u : Fin 2 → ℝ}
    (hu : u ∈ freeFlowCurve p) : ptmDomainIReconstructLeftPlus p u u u = u := by
  rw [mem_freeFlowCurve_iff] at hu
  have hle : (![u 0, 0] : Fin 2 → ℝ) 0 ≤ p.rhoCrF := hu.2.1
  rw [ptmDomainIReconstructLeftPlus_def, genMusclLeftPlus_const, projectState_of_le_rhoCrF p hle]
  ext i; fin_cases i <;> simp [hu.2.2]

/-- On a constant free-flow state $u \in L_f$, `ptmDomainIReconstructRightMinus` returns $u$. -/
theorem ptmDomainIReconstructRightMinus_const (p : TrafficFlowParams) {u : Fin 2 → ℝ}
    (hu : u ∈ freeFlowCurve p) : ptmDomainIReconstructRightMinus p u u u = u := by
  rw [mem_freeFlowCurve_iff] at hu
  have hle : (![u 0, 0] : Fin 2 → ℝ) 0 ≤ p.rhoCrF := hu.2.1
  rw [ptmDomainIReconstructRightMinus_def, genMusclRightMinus_const,
    projectState_of_le_rhoCrF p hle]
  ext i; fin_cases i <;> simp [hu.2.2]

/-- Domain III left-edge projected MUSCL reconstruction ($\theta = 1$ on both components). -/
noncomputable def ptmDomainIIIReconstructLeftPlus (p : TrafficFlowParams)
    (uL uC uR : Fin 2 → ℝ) : Fin 2 → ℝ :=
  projectState p (piGenMusclLeftPlus 1 uL uC uR)

theorem ptmDomainIIIReconstructLeftPlus_def (p : TrafficFlowParams) (uL uC uR : Fin 2 → ℝ) :
    ptmDomainIIIReconstructLeftPlus p uL uC uR =
      projectState p (piGenMusclLeftPlus 1 uL uC uR) := rfl

/-- Domain III right-edge projected MUSCL reconstruction ($\theta = 1$ on both components). -/
noncomputable def ptmDomainIIIReconstructRightMinus (p : TrafficFlowParams)
    (uL uC uR : Fin 2 → ℝ) : Fin 2 → ℝ :=
  projectState p (piGenMusclRightMinus 1 uL uC uR)

theorem ptmDomainIIIReconstructRightMinus_def (p : TrafficFlowParams) (uL uC uR : Fin 2 → ℝ) :
    ptmDomainIIIReconstructRightMinus p uL uC uR =
      projectState p (piGenMusclRightMinus 1 uL uC uR) := rfl

/-- Under admissibility, when neighboring densities $u_L(0), u_C(0)$ lie in $[0, \rho_{\max}]$,
`ptmDomainIIIReconstructLeftPlus` lies in $L_f \cup \Omega_c$. -/
theorem ptmDomainIIIReconstructLeftPlus_mem_union (p : TrafficFlowParams) [p.IsAdmissible]
    {uL uC : Fin 2 → ℝ} (huL : uL 0 ∈ Set.Icc 0 p.rhoMax) (huC : uC 0 ∈ Set.Icc 0 p.rhoMax)
    (uR : Fin 2 → ℝ) :
    ptmDomainIIIReconstructLeftPlus p uL uC uR ∈ freeFlowCurve p ∪ congestedDomain p := by
  have hm := genMusclLeftPlus_mem_Icc (θ := 1) (by norm_num) (by norm_num) (uL 0) (uC 0) (uR 0)
  rw [ptmDomainIIIReconstructLeftPlus_def]
  exact projectState_mem_union p (by
    rw [piGenMusclLeftPlus_apply]
    exact ⟨le_trans (le_min huL.1 huC.1) hm.1, le_trans hm.2 (max_le huL.2 huC.2)⟩)

/-- Under admissibility, when neighboring densities $u_C(0), u_R(0)$ lie in $[0, \rho_{\max}]$,
`ptmDomainIIIReconstructRightMinus` lies in $L_f \cup \Omega_c$. -/
theorem ptmDomainIIIReconstructRightMinus_mem_union (p : TrafficFlowParams) [p.IsAdmissible]
    (uL : Fin 2 → ℝ) {uC uR : Fin 2 → ℝ} (huC : uC 0 ∈ Set.Icc 0 p.rhoMax)
    (huR : uR 0 ∈ Set.Icc 0 p.rhoMax) :
    ptmDomainIIIReconstructRightMinus p uL uC uR ∈ freeFlowCurve p ∪ congestedDomain p := by
  have hm := genMusclRightMinus_mem_Icc (θ := 1) (by norm_num) (by norm_num) (uL 0) (uC 0) (uR 0)
  rw [ptmDomainIIIReconstructRightMinus_def]
  exact projectState_mem_union p (by
    rw [piGenMusclRightMinus_apply]
    exact ⟨le_trans (le_min huC.1 huR.1) hm.1, le_trans hm.2 (max_le huC.2 huR.2)⟩)

/-- When neighboring densities $u_L(0), u_C(0)$ lie in $[0, \rho^f_{\mathrm{cr}}]$,
`ptmDomainIIIReconstructLeftPlus` lies on `freeFlowCurve p`. -/
theorem ptmDomainIIIReconstructLeftPlus_mem_freeFlowCurve (p : TrafficFlowParams)
    {uL uC : Fin 2 → ℝ} (huL : uL 0 ∈ Set.Icc 0 p.rhoCrF) (huC : uC 0 ∈ Set.Icc 0 p.rhoCrF)
    (uR : Fin 2 → ℝ) : ptmDomainIIIReconstructLeftPlus p uL uC uR ∈ freeFlowCurve p := by
  have hm := genMusclLeftPlus_mem_Icc (θ := 1) (by norm_num) (by norm_num) (uL 0) (uC 0) (uR 0)
  rw [ptmDomainIIIReconstructLeftPlus_def]
  exact projectState_mem_freeFlowCurve_of_le p
    (by rw [piGenMusclLeftPlus_apply]; exact le_trans (le_min huL.1 huC.1) hm.1)
    (by rw [piGenMusclLeftPlus_apply]; exact le_trans hm.2 (max_le huL.2 huC.2))

/-- When neighboring densities $u_C(0), u_R(0)$ lie in $[0, \rho^f_{\mathrm{cr}}]$,
`ptmDomainIIIReconstructRightMinus` lies on `freeFlowCurve p`. -/
theorem ptmDomainIIIReconstructRightMinus_mem_freeFlowCurve (p : TrafficFlowParams)
    (uL : Fin 2 → ℝ) {uC uR : Fin 2 → ℝ} (huC : uC 0 ∈ Set.Icc 0 p.rhoCrF)
    (huR : uR 0 ∈ Set.Icc 0 p.rhoCrF) :
    ptmDomainIIIReconstructRightMinus p uL uC uR ∈ freeFlowCurve p := by
  have hm := genMusclRightMinus_mem_Icc (θ := 1) (by norm_num) (by norm_num) (uL 0) (uC 0) (uR 0)
  rw [ptmDomainIIIReconstructRightMinus_def]
  exact projectState_mem_freeFlowCurve_of_le p
    (by rw [piGenMusclRightMinus_apply]; exact le_trans (le_min huC.1 huR.1) hm.1)
    (by rw [piGenMusclRightMinus_apply]; exact le_trans hm.2 (max_le huC.2 huR.2))

/-- Under admissibility, `ptmDomainIIIReconstructLeftPlus` fixes every $u \in L_f \cup \Omega_c$. -/
theorem ptmDomainIIIReconstructLeftPlus_const (p : TrafficFlowParams) [p.IsAdmissible]
    {u : Fin 2 → ℝ} (hu : u ∈ freeFlowCurve p ∪ congestedDomain p) :
    ptmDomainIIIReconstructLeftPlus p u u u = u := by
  rw [ptmDomainIIIReconstructLeftPlus_def, piGenMusclLeftPlus_const]
  exact projectState_eq_of_mem_union p hu

/-- Under admissibility, `ptmDomainIIIReconstructRightMinus` fixes every $u \in L_f \cup \Omega_c$.
-/
theorem ptmDomainIIIReconstructRightMinus_const (p : TrafficFlowParams) [p.IsAdmissible]
    {u : Fin 2 → ℝ} (hu : u ∈ freeFlowCurve p ∪ congestedDomain p) :
    ptmDomainIIIReconstructRightMinus p u u u = u := by
  rw [ptmDomainIIIReconstructRightMinus_def, piGenMusclRightMinus_const]
  exact projectState_eq_of_mem_union p hu

/-- Midpoint characteristic matrix pair $(R_{j+1/2}, R_{j+1/2}^{-1})$ evaluated at
$\hat{\mathbf{U}} = \frac{1}{2}(\mathbf{U}_L + \mathbf{U}_R)$, switching smoothly to the
equilibrium chart at $\hat{q} = q^*$. -/
noncomputable def ptmCharMatrixPair (p : TrafficFlowParams) (uL uR : Fin 2 → ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ × Matrix (Fin 2) (Fin 2) ℝ :=
  let uHat : Fin 2 → ℝ := (1 / 2 : ℝ) • (uL + uR)
  if uHat 1 ≠ p.qStar then
    (charRightMatrix p (uHat 0) (uHat 1), charLeftMatrix p (uHat 0) (uHat 1))
  else
    (charRightMatrixEquil p (uHat 0) (uHat 1), charLeftMatrixEquil p (uHat 0) (uHat 1))

theorem ptmCharMatrixPair_def (p : TrafficFlowParams) (uL uR : Fin 2 → ℝ) :
    ptmCharMatrixPair p uL uR =
      let uHat : Fin 2 → ℝ := (1 / 2 : ℝ) • (uL + uR)
      if uHat 1 ≠ p.qStar then
        (charRightMatrix p (uHat 0) (uHat 1), charLeftMatrix p (uHat 0) (uHat 1))
      else
        (charRightMatrixEquil p (uHat 0) (uHat 1), charLeftMatrixEquil p (uHat 0) (uHat 1)) := rfl

/-- Under admissibility, the midpoint characteristic matrices satisfy $R R^{-1} = I$ whenever
$u_L, u_R \in \Omega_c$. -/
theorem ptmCharMatrixPair_mul_eq_one (p : TrafficFlowParams) [p.IsAdmissible]
    {uL uR : Fin 2 → ℝ} (huL : uL ∈ congestedDomain p) (huR : uR ∈ congestedDomain p) :
    (ptmCharMatrixPair p uL uR).1 * (ptmCharMatrixPair p uL uR).2 = 1 := by
  obtain ⟨hρf, _, _, _, hq0, hdet⟩ := midpoint_congestedDomain_eig_nondeg p huL huR
  have hρ0 : 0 < ((1 / 2 : ℝ) • (uL + uR)) 0 :=
    lt_trans (TrafficFlowParams.IsAdmissible.rhoCrF_pos (p := p)) hρf
  rw [ptmCharMatrixPair_def]; dsimp only
  split_ifs with hq
  · exact charRightMatrix_mul_charLeftMatrix p hρ0.ne' hq0.ne' hq
      (TrafficFlowParams.IsAdmissible.rhoMax_pos (p := p)).ne' hdet.ne'
  · exact charRightMatrixEquil_mul_charLeftMatrixEquil p _ _

/-- Domain II projected interface trace pair $(\mathbf{U}_{j+1/2}^-, \mathbf{U}_{j+1/2}^+)$ built
by characteristic-variable generalized $\theta$-minmod reconstruction ($\theta = 3/2$) and
projected onto $L_f \cup \Omega_c$. -/
noncomputable def ptmDomainIIInterfaceTraces (p : TrafficFlowParams)
    (uL1 uL uR uR1 : Fin 2 → ℝ) : (Fin 2 → ℝ) × (Fin 2 → ℝ) :=
  let pair := ptmCharMatrixPair p uL uR
  (projectState p (charMusclRightMinus pair.1 pair.2 (3 / 2) uL1 uL uR),
   projectState p (charMusclLeftPlus pair.1 pair.2 (3 / 2) uL uR uR1))

theorem ptmDomainIIInterfaceTraces_def (p : TrafficFlowParams) (uL1 uL uR uR1 : Fin 2 → ℝ) :
    ptmDomainIIInterfaceTraces p uL1 uL uR uR1 =
      let pair := ptmCharMatrixPair p uL uR
      (projectState p (charMusclRightMinus pair.1 pair.2 (3 / 2) uL1 uL uR),
       projectState p (charMusclLeftPlus pair.1 pair.2 (3 / 2) uL uR uR1)) := rfl

/-- On a constant congested state $u \in \Omega_c$, `ptmDomainIIInterfaceTraces` returns `(u, u)`.
-/
theorem ptmDomainIIInterfaceTraces_const (p : TrafficFlowParams) [p.IsAdmissible]
    {u : Fin 2 → ℝ} (hu : u ∈ congestedDomain p) :
    ptmDomainIIInterfaceTraces p u u u u = (u, u) := by
  obtain ⟨hL, hR⟩ := charMuscl_const (ptmCharMatrixPair_mul_eq_one p hu hu) (3 / 2) u
  rw [ptmDomainIIInterfaceTraces_def]; dsimp only
  rw [hR, hL, projectState_eq_of_mem_congestedDomain p hu]

/-- Full three-domain interface trace selector at cell boundary $x_{j+1/2}$: uses Domain III
($\theta = 1$, componentwise) when cell $j$ or $j+1$ lies in Domain III, Domain I ($\theta = 3/2$,
density-only) in pure free flow, and Domain II ($\theta = 3/2$, characteristic) in pure congested
flow. -/
noncomputable def ptmInterfaceTraces (p : TrafficFlowParams)
    (u : ℤ → Fin 2 → ℝ) (j : ℤ) : (Fin 2 → ℝ) × (Fin 2 → ℝ) := by
  classical
  exact if inDomainIII p u j ∨ inDomainIII p u (j + 1) then
    (ptmDomainIIIReconstructRightMinus p (u (j - 1)) (u j) (u (j + 1)),
     ptmDomainIIIReconstructLeftPlus p (u j) (u (j + 1)) (u (j + 2)))
  else if u j 0 ≤ p.rhoCrF then
    (ptmDomainIReconstructRightMinus p (u (j - 1)) (u j) (u (j + 1)),
     ptmDomainIReconstructLeftPlus p (u j) (u (j + 1)) (u (j + 2)))
  else
    ptmDomainIIInterfaceTraces p (u (j - 1)) (u j) (u (j + 1)) (u (j + 2))

theorem ptmInterfaceTraces_def (p : TrafficFlowParams)
    (u : ℤ → Fin 2 → ℝ) (j : ℤ) :
    ptmInterfaceTraces p u j = by
      classical
      exact if inDomainIII p u j ∨ inDomainIII p u (j + 1) then
        (ptmDomainIIIReconstructRightMinus p (u (j - 1)) (u j) (u (j + 1)),
         ptmDomainIIIReconstructLeftPlus p (u j) (u (j + 1)) (u (j + 2)))
      else if u j 0 ≤ p.rhoCrF then
        (ptmDomainIReconstructRightMinus p (u (j - 1)) (u j) (u (j + 1)),
         ptmDomainIReconstructLeftPlus p (u j) (u (j + 1)) (u (j + 2)))
      else
        ptmDomainIIInterfaceTraces p (u (j - 1)) (u j) (u (j + 1)) (u (j + 2)) := rfl

/-- Branch evaluation of `ptmInterfaceTraces` in Domain III. -/
theorem ptmInterfaceTraces_of_inDomainIII (p : TrafficFlowParams) (u : ℤ → Fin 2 → ℝ) {j : ℤ}
    (h : inDomainIII p u j ∨ inDomainIII p u (j + 1)) :
    ptmInterfaceTraces p u j =
      (ptmDomainIIIReconstructRightMinus p (u (j - 1)) (u j) (u (j + 1)),
       ptmDomainIIIReconstructLeftPlus p (u j) (u (j + 1)) (u (j + 2))) := by
  rw [ptmInterfaceTraces_def]; exact ite_eq_left h

/-- Branch evaluation of `ptmInterfaceTraces` in Domain I. -/
theorem ptmInterfaceTraces_of_freeFlow (p : TrafficFlowParams) (u : ℤ → Fin 2 → ℝ) {j : ℤ}
    (h3 : ¬ (inDomainIII p u j ∨ inDomainIII p u (j + 1))) (h1 : u j 0 ≤ p.rhoCrF) :
    ptmInterfaceTraces p u j =
      (ptmDomainIReconstructRightMinus p (u (j - 1)) (u j) (u (j + 1)),
       ptmDomainIReconstructLeftPlus p (u j) (u (j + 1)) (u (j + 2))) := by
  rw [ptmInterfaceTraces_def, ite_eq_right h3, ite_eq_left h1]

/-- Branch evaluation of `ptmInterfaceTraces` in Domain II. -/
theorem ptmInterfaceTraces_of_congested (p : TrafficFlowParams) (u : ℤ → Fin 2 → ℝ) {j : ℤ}
    (h3 : ¬ (inDomainIII p u j ∨ inDomainIII p u (j + 1))) (h1 : p.rhoCrF < u j 0) :
    ptmInterfaceTraces p u j =
      ptmDomainIIInterfaceTraces p (u (j - 1)) (u j) (u (j + 1)) (u (j + 2)) := by
  rw [ptmInterfaceTraces_def, ite_eq_right h3, ite_eq_right (not_le.mpr h1)]

/-- Under admissibility, `ptmInterfaceTraces` on a constant profile `fun _ ↦ u₀` with
$u_0 \in L_f \cup \Omega_c$ returns `(u₀, u₀)`. -/
theorem ptmInterfaceTraces_const (p : TrafficFlowParams) [p.IsAdmissible] {u₀ : Fin 2 → ℝ}
    (hu₀ : u₀ ∈ freeFlowCurve p ∪ congestedDomain p) (j : ℤ) :
    ptmInterfaceTraces p (fun _ ↦ u₀) j = (u₀, u₀) := by
  by_cases h3 : inDomainIII p (fun _ ↦ u₀) j ∨ inDomainIII p (fun _ ↦ u₀) (j + 1)
  · rw [ptmInterfaceTraces_of_inDomainIII p _ h3,
      ptmDomainIIIReconstructRightMinus_const p hu₀, ptmDomainIIIReconstructLeftPlus_const p hu₀]
  · by_cases h1 : u₀ 0 ≤ p.rhoCrF
    · have hf : u₀ ∈ freeFlowCurve p := hu₀.elim id fun hc ↦ by
        rw [mem_congestedDomain_iff] at hc; exact absurd h1 (not_le.mpr hc.1)
      rw [ptmInterfaceTraces_of_freeFlow p _ h3 h1,
        ptmDomainIReconstructRightMinus_const p hf, ptmDomainIReconstructLeftPlus_const p hf]
    · have hc : u₀ ∈ congestedDomain p := hu₀.elim (fun hf ↦ by
        rw [mem_freeFlowCurve_iff] at hf; exact absurd hf.2.1 h1) id
      rw [ptmInterfaceTraces_of_congested p _ h3 (not_le.mp h1),
        ptmDomainIIInterfaceTraces_const p hc]

/-- Whenever every cell average lies on `freeFlowCurve p`, both reconstructed interface traces at
every cell boundary also lie on `freeFlowCurve p`. -/
theorem ptmInterfaceTraces_mem_freeFlowCurve_of_all_freeFlow (p : TrafficFlowParams)
    {u : ℤ → Fin 2 → ℝ} (hu : ∀ k : ℤ, u k ∈ freeFlowCurve p) (j : ℤ) :
    (ptmInterfaceTraces p u j).1 ∈ freeFlowCurve p ∧
      (ptmInterfaceTraces p u j).2 ∈ freeFlowCurve p := by
  have hIcc : ∀ k : ℤ, u k 0 ∈ Set.Icc 0 p.rhoCrF := fun k ↦
    let hk := (mem_freeFlowCurve_iff p (u k)).mp (hu k); ⟨hk.1, hk.2.1⟩
  by_cases h3 : inDomainIII p u j ∨ inDomainIII p u (j + 1)
  · rw [ptmInterfaceTraces_of_inDomainIII p u h3]
    exact ⟨ptmDomainIIIReconstructRightMinus_mem_freeFlowCurve p _ (hIcc j) (hIcc (j + 1)),
      ptmDomainIIIReconstructLeftPlus_mem_freeFlowCurve p (hIcc j) (hIcc (j + 1)) _⟩
  · rw [ptmInterfaceTraces_of_freeFlow p u h3 (hIcc j).2]
    exact ⟨ptmDomainIReconstructRightMinus_mem_freeFlowCurve p _ (hIcc j) (hIcc (j + 1)),
      ptmDomainIReconstructLeftPlus_mem_freeFlowCurve p (hIcc j) (hIcc (j + 1)) _⟩

/-! ### 3. One-Sided Local Propagation Speeds -/

/-- Smallest characteristic speed $\lambda_1(\mathbf{U})$ of the phase-transition flux Jacobian. -/
noncomputable def ptmLambda1 (p : TrafficFlowParams) (u : Fin 2 → ℝ) : ℝ :=
  if u 0 ≤ p.rhoCrF then freeFlowEigenvalue p else congestedEig1 p (u 0) (u 1)

theorem ptmLambda1_def (p : TrafficFlowParams) (u : Fin 2 → ℝ) :
    ptmLambda1 p u =
      if u 0 ≤ p.rhoCrF then freeFlowEigenvalue p else congestedEig1 p (u 0) (u 1) := rfl

/-- Largest characteristic speed $\lambda_2(\mathbf{U})$ of the phase-transition flux Jacobian. -/
noncomputable def ptmLambda2 (p : TrafficFlowParams) (u : Fin 2 → ℝ) : ℝ :=
  if u 0 ≤ p.rhoCrF then freeFlowEigenvalue p else congestedEig2 p (u 0) (u 1)

theorem ptmLambda2_def (p : TrafficFlowParams) (u : Fin 2 → ℝ) :
    ptmLambda2 p u =
      if u 0 ≤ p.rhoCrF then freeFlowEigenvalue p else congestedEig2 p (u 0) (u 1) := rfl

private lemma ptmLambda1_of_freeFlow (p : TrafficFlowParams) {u : Fin 2 → ℝ}
    (hu : u ∈ freeFlowCurve p) : ptmLambda1 p u = p.vMax := by
  rw [mem_freeFlowCurve_iff] at hu; rw [ptmLambda1_def, ite_eq_left hu.2.1, freeFlowEigenvalue_def]

private lemma ptmLambda2_of_freeFlow (p : TrafficFlowParams) {u : Fin 2 → ℝ}
    (hu : u ∈ freeFlowCurve p) : ptmLambda2 p u = p.vMax := by
  rw [mem_freeFlowCurve_iff] at hu; rw [ptmLambda2_def, ite_eq_left hu.2.1, freeFlowEigenvalue_def]

private lemma ptmLambda1_of_congested (p : TrafficFlowParams) {u : Fin 2 → ℝ}
    (hu : u ∈ congestedDomain p) : ptmLambda1 p u = congestedEig1 p (u 0) (u 1) := by
  rw [mem_congestedDomain_iff] at hu; rw [ptmLambda1_def, ite_eq_right (not_le.mpr hu.1)]

private lemma ptmLambda2_of_congested (p : TrafficFlowParams) {u : Fin 2 → ℝ}
    (hu : u ∈ congestedDomain p) : ptmLambda2 p u = congestedEig2 p (u 0) (u 1) := by
  rw [mem_congestedDomain_iff] at hu; rw [ptmLambda2_def, ite_eq_right (not_le.mpr hu.1)]

/-- Right-going one-sided propagation speed
$a^+ = \max\{\lambda_2(\mathbf{U}^-), \lambda_2(\mathbf{U}^+), 0\}$. -/
noncomputable def ptmSpeedPlus (p : TrafficFlowParams) (uMinus uPlus : Fin 2 → ℝ) : ℝ :=
  max (ptmLambda2 p uMinus) (max (ptmLambda2 p uPlus) 0)

theorem ptmSpeedPlus_def (p : TrafficFlowParams) (uMinus uPlus : Fin 2 → ℝ) :
    ptmSpeedPlus p uMinus uPlus = max (ptmLambda2 p uMinus) (max (ptmLambda2 p uPlus) 0) := rfl

/-- Left-going one-sided propagation speed
$a^- = \min\{\lambda_1(\mathbf{U}^-), \lambda_1(\mathbf{U}^+), 0\}$. -/
noncomputable def ptmSpeedMinus (p : TrafficFlowParams) (uMinus uPlus : Fin 2 → ℝ) : ℝ :=
  min (ptmLambda1 p uMinus) (min (ptmLambda1 p uPlus) 0)

theorem ptmSpeedMinus_def (p : TrafficFlowParams) (uMinus uPlus : Fin 2 → ℝ) :
    ptmSpeedMinus p uMinus uPlus = min (ptmLambda1 p uMinus) (min (ptmLambda1 p uPlus) 0) := rfl

/-- Unconditional nonpositivity of `ptmSpeedMinus`. -/
theorem ptmSpeedMinus_nonpos (p : TrafficFlowParams) (uMinus uPlus : Fin 2 → ℝ) :
    ptmSpeedMinus p uMinus uPlus ≤ 0 := by
  rw [ptmSpeedMinus_def]; exact (min_le_right _ _).trans (min_le_right _ _)

/-- Unconditional nonnegativity of `ptmSpeedPlus`. -/
theorem ptmSpeedPlus_nonneg (p : TrafficFlowParams) (uMinus uPlus : Fin 2 → ℝ) :
    0 ≤ ptmSpeedPlus p uMinus uPlus := by
  rw [ptmSpeedPlus_def]; exact (le_max_right _ _).trans (le_max_right _ _)

/-- Congested–congested one-sided propagation speeds. -/
theorem ptmSpeed_congested_congested (p : TrafficFlowParams) {uMinus uPlus : Fin 2 → ℝ}
    (hMinus : uMinus ∈ congestedDomain p) (hPlus : uPlus ∈ congestedDomain p) :
    ptmSpeedPlus p uMinus uPlus =
      max (congestedEig2 p (uMinus 0) (uMinus 1))
        (max (congestedEig2 p (uPlus 0) (uPlus 1)) 0) ∧
      ptmSpeedMinus p uMinus uPlus =
      min (congestedEig1 p (uMinus 0) (uMinus 1))
        (min (congestedEig1 p (uPlus 0) (uPlus 1)) 0) := by
  rw [ptmSpeedPlus_def, ptmSpeedMinus_def, ptmLambda2_of_congested p hMinus,
    ptmLambda2_of_congested p hPlus, ptmLambda1_of_congested p hMinus,
    ptmLambda1_of_congested p hPlus]
  exact ⟨rfl, rfl⟩

/-- Free-flow–free-flow one-sided propagation speeds: $a^+ = V_{\max}$ and $a^- = 0$. -/
theorem ptmSpeed_freeFlow_freeFlow (p : TrafficFlowParams) [p.IsAdmissible]
    {uMinus uPlus : Fin 2 → ℝ} (hMinus : uMinus ∈ freeFlowCurve p)
    (hPlus : uPlus ∈ freeFlowCurve p) :
    ptmSpeedPlus p uMinus uPlus = p.vMax ∧ ptmSpeedMinus p uMinus uPlus = 0 := by
  have hv : 0 ≤ p.vMax := (TrafficFlowParams.IsAdmissible.vMax_pos (p := p)).le
  rw [ptmSpeedPlus_def, ptmSpeedMinus_def, ptmLambda2_of_freeFlow p hMinus,
    ptmLambda2_of_freeFlow p hPlus, ptmLambda1_of_freeFlow p hMinus,
    ptmLambda1_of_freeFlow p hPlus]
  simp [max_eq_left hv, min_eq_right hv]

/-- Congested–free-flow one-sided propagation speeds: $a^+ = V_{\max}$ and
$a^- = \min\{\lambda^c_1(\mathbf{U}^-), 0\}$. -/
theorem ptmSpeed_congested_freeFlow (p : TrafficFlowParams) [p.IsAdmissible]
    {uMinus uPlus : Fin 2 → ℝ} (hMinus : uMinus ∈ congestedDomain p)
    (hPlus : uPlus ∈ freeFlowCurve p) :
    ptmSpeedPlus p uMinus uPlus = p.vMax ∧
      ptmSpeedMinus p uMinus uPlus = min (congestedEig1 p (uMinus 0) (uMinus 1)) 0 := by
  have hv : 0 ≤ p.vMax := (TrafficFlowParams.IsAdmissible.vMax_pos (p := p)).le
  obtain ⟨_, h2vc, hvcv⟩ := congestedEig1_le_congestedEig2_le_vcPlus_le_vMax p hMinus
  rw [ptmSpeedPlus_def, ptmSpeedMinus_def, ptmLambda2_of_congested p hMinus,
    ptmLambda2_of_freeFlow p hPlus, ptmLambda1_of_congested p hMinus,
    ptmLambda1_of_freeFlow p hPlus, max_eq_left hv, max_eq_right (h2vc.trans hvcv), min_eq_right hv]
  exact ⟨rfl, rfl⟩

/-- Free-flow–congested one-sided propagation speeds: $a^+ = V_{\max}$ and
$a^- = \min\{\lambda^c_1(\mathbf{U}^+), 0\}$. -/
theorem ptmSpeed_freeFlow_congested (p : TrafficFlowParams) [p.IsAdmissible]
    {uMinus uPlus : Fin 2 → ℝ} (hMinus : uMinus ∈ freeFlowCurve p)
    (hPlus : uPlus ∈ congestedDomain p) :
    ptmSpeedPlus p uMinus uPlus = p.vMax ∧
      ptmSpeedMinus p uMinus uPlus = min (congestedEig1 p (uPlus 0) (uPlus 1)) 0 := by
  have hv : 0 ≤ p.vMax := (TrafficFlowParams.IsAdmissible.vMax_pos (p := p)).le
  obtain ⟨_, h2vc, hvcv⟩ := congestedEig1_le_congestedEig2_le_vcPlus_le_vMax p hPlus
  rw [ptmSpeedPlus_def, ptmSpeedMinus_def, ptmLambda2_of_freeFlow p hMinus,
    ptmLambda2_of_congested p hPlus, ptmLambda1_of_freeFlow p hMinus,
    ptmLambda1_of_congested p hPlus]
  refine ⟨max_eq_left (max_le (h2vc.trans hvcv) hv), min_eq_right ((min_le_right _ _).trans hv)⟩

/-- Upper bound $a^+ \le V_{\max}$ for any physical left/right states in $L_f \cup \Omega_c$. -/
theorem ptmSpeedPlus_le_vMax (p : TrafficFlowParams) [p.IsAdmissible]
    {uMinus uPlus : Fin 2 → ℝ} (hMinus : uMinus ∈ freeFlowCurve p ∪ congestedDomain p)
    (hPlus : uPlus ∈ freeFlowCurve p ∪ congestedDomain p) :
    ptmSpeedPlus p uMinus uPlus ≤ p.vMax := by
  have hv : 0 ≤ p.vMax := (TrafficFlowParams.IsAdmissible.vMax_pos (p := p)).le
  have hlam : ∀ u ∈ freeFlowCurve p ∪ congestedDomain p, ptmLambda2 p u ≤ p.vMax := fun u hu ↦
    hu.elim (fun hf ↦ by rw [ptmLambda2_of_freeFlow p hf]) fun hc ↦ by
      rw [ptmLambda2_of_congested p hc]
      exact (congestedEig1_le_congestedEig2_le_vcPlus_le_vMax p hc).2.1.trans
        (congestedEig1_le_congestedEig2_le_vcPlus_le_vMax p hc).2.2
  rw [ptmSpeedPlus_def]
  exact max_le (hlam uMinus hMinus) (max_le (hlam uPlus hPlus) hv)

/-- Strict separation $a^- < a^+$ whenever at least one of the left/right states lies in
$L_f \cup \Omega_c$. -/
theorem ptmSpeedMinus_lt_ptmSpeedPlus (p : TrafficFlowParams) [p.IsAdmissible]
    {uMinus uPlus : Fin 2 → ℝ}
    (h : uMinus ∈ freeFlowCurve p ∪ congestedDomain p ∨
      uPlus ∈ freeFlowCurve p ∪ congestedDomain p) :
    ptmSpeedMinus p uMinus uPlus < ptmSpeedPlus p uMinus uPlus := by
  have hv : 0 < p.vMax := TrafficFlowParams.IsAdmissible.vMax_pos (p := p)
  rcases h with (hf | hc) | (hf | hc)
  · have hmin := ptmSpeedMinus_nonpos p uMinus uPlus
    have hmax : p.vMax ≤ ptmSpeedPlus p uMinus uPlus := by
      rw [ptmSpeedPlus_def, ptmLambda2_of_freeFlow p hf]; exact le_max_left _ _
    linarith
  · have hlt := congestedEig1_lt_congestedEig2_of_mem p hc
    have hmin : ptmSpeedMinus p uMinus uPlus ≤ congestedEig1 p (uMinus 0) (uMinus 1) := by
      rw [ptmSpeedMinus_def, ← ptmLambda1_of_congested p hc]; exact min_le_left _ _
    have hmax : congestedEig2 p (uMinus 0) (uMinus 1) ≤ ptmSpeedPlus p uMinus uPlus := by
      rw [ptmSpeedPlus_def, ← ptmLambda2_of_congested p hc]; exact le_max_left _ _
    linarith
  · have hmin := ptmSpeedMinus_nonpos p uMinus uPlus
    have hmax : p.vMax ≤ ptmSpeedPlus p uMinus uPlus := by
      rw [ptmSpeedPlus_def, ptmLambda2_of_freeFlow p hf]
      exact (le_max_left _ _).trans (le_max_right _ _)
    linarith
  · have hlt := congestedEig1_lt_congestedEig2_of_mem p hc
    have hmin : ptmSpeedMinus p uMinus uPlus ≤ congestedEig1 p (uPlus 0) (uPlus 1) := by
      rw [ptmSpeedMinus_def, ← ptmLambda1_of_congested p hc]
      exact (min_le_right _ _).trans (min_le_left _ _)
    have hmax : congestedEig2 p (uPlus 0) (uPlus 1) ≤ ptmSpeedPlus p uMinus uPlus := by
      rw [ptmSpeedPlus_def, ← ptmLambda2_of_congested p hc]
      exact (le_max_left _ _).trans (le_max_right _ _)
    linarith

/-! ### 4. Central-Upwind Flux, Semi-Discrete ODE, and Projected SSP-RK3 -/

/-- Phase-transition central-upwind numerical flux evaluated on left/right interface traces. -/
noncomputable def ptmCuFlux (p : TrafficFlowParams) (uMinus uPlus : Fin 2 → ℝ) : Fin 2 → ℝ :=
  cuFlux (ptmSpeedMinus p uMinus uPlus) (ptmSpeedPlus p uMinus uPlus)
    uMinus uPlus (ptmFlux p uMinus) (ptmFlux p uPlus)

theorem ptmCuFlux_def (p : TrafficFlowParams) (uMinus uPlus : Fin 2 → ℝ) :
    ptmCuFlux p uMinus uPlus =
      cuFlux (ptmSpeedMinus p uMinus uPlus) (ptmSpeedPlus p uMinus uPlus)
        uMinus uPlus (ptmFlux p uMinus) (ptmFlux p uPlus) := rfl

/-- Central-upwind numerical flux across cell boundary $x_{j + 1/2}$. -/
noncomputable def ptmInterfaceFlux (p : TrafficFlowParams) (u : ℤ → Fin 2 → ℝ) (j : ℤ) :
    Fin 2 → ℝ :=
  let tr := ptmInterfaceTraces p u j; ptmCuFlux p tr.1 tr.2

theorem ptmInterfaceFlux_def (p : TrafficFlowParams) (u : ℤ → Fin 2 → ℝ) (j : ℤ) :
    ptmInterfaceFlux p u j = let tr := ptmInterfaceTraces p u j; ptmCuFlux p tr.1 tr.2 := rfl

/-- Semi-discrete finite-volume right-hand side for the phase-transition traffic model. -/
noncomputable def ptmSemiDiscreteRhs (p : TrafficFlowParams) (dx : ℝ)
    (u : ℤ → Fin 2 → ℝ) (j : ℤ) : Fin 2 → ℝ :=
  cuSemiDiscreteRhs dx (ptmInterfaceFlux p u) j

theorem ptmSemiDiscreteRhs_def (p : TrafficFlowParams) (dx : ℝ) (u : ℤ → Fin 2 → ℝ) (j : ℤ) :
    ptmSemiDiscreteRhs p dx u j = cuSemiDiscreteRhs dx (ptmInterfaceFlux p u) j := rfl

/-- Single forward-Euler step followed by cellwise phase-space projection onto $L_f \cup \Omega_c$.
-/
noncomputable def ptmProjectedEulerStep (p : TrafficFlowParams) (dx τ : ℝ)
    (u : ℤ → Fin 2 → ℝ) (j : ℤ) : Fin 2 → ℝ :=
  projectState p (forwardEulerStep (ptmSemiDiscreteRhs p dx) τ u j)

theorem ptmProjectedEulerStep_def (p : TrafficFlowParams) (dx τ : ℝ)
    (u : ℤ → Fin 2 → ℝ) (j : ℤ) :
    ptmProjectedEulerStep p dx τ u j =
      projectState p (forwardEulerStep (ptmSemiDiscreteRhs p dx) τ u j) := rfl

/-- Unprojected 3-stage Shu–Osher SSP-RK3 stage sequence for the semi-discrete PTM ODE. -/
noncomputable def ptmSSPRK3RawStages (p : TrafficFlowParams) (dx dt : ℝ)
    (u₀ : ℤ → Fin 2 → ℝ) : ℕ → ℤ → Fin 2 → ℝ :=
  shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta (ptmSemiDiscreteRhs p dx) dt u₀

theorem ptmSSPRK3RawStages_def (p : TrafficFlowParams) (dx dt : ℝ) (u₀ : ℤ → Fin 2 → ℝ) :
    ptmSSPRK3RawStages p dx dt u₀ =
      shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta (ptmSemiDiscreteRhs p dx) dt u₀ := rfl

/-- Post-step projected 3-stage SSP-RK3 step (projects the final stage onto $L_f \cup \Omega_c$). -/
noncomputable def ptmSSPRK3ProjectedStep (p : TrafficFlowParams) (dx dt : ℝ)
    (u₀ : ℤ → Fin 2 → ℝ) (j : ℤ) : Fin 2 → ℝ :=
  projectState p (ptmSSPRK3RawStages p dx dt u₀ 3 j)

theorem ptmSSPRK3ProjectedStep_def (p : TrafficFlowParams) (dx dt : ℝ)
    (u₀ : ℤ → Fin 2 → ℝ) (j : ℤ) :
    ptmSSPRK3ProjectedStep p dx dt u₀ j = projectState p (ptmSSPRK3RawStages p dx dt u₀ 3 j) := rfl

/-- Stage-projected 3-stage SSP-RK3 time step applying `projectState` after each Shu–Osher
convex-combination Euler stage. -/
noncomputable def ptmSSPRK3StageProjectedStep (p : TrafficFlowParams) (dx dt : ℝ)
    (u₀ : ℤ → Fin 2 → ℝ) (j : ℤ) : Fin 2 → ℝ :=
  let u1 : ℤ → Fin 2 → ℝ := ptmProjectedEulerStep p dx dt u₀
  let u2 : ℤ → Fin 2 → ℝ := fun k ↦
    projectState p ((3 / 4 : ℝ) • u₀ k + (1 / 4 : ℝ) • ptmProjectedEulerStep p dx dt u1 k)
  projectState p ((1 / 3 : ℝ) • u₀ j + (2 / 3 : ℝ) • ptmProjectedEulerStep p dx dt u2 j)

theorem ptmSSPRK3StageProjectedStep_def (p : TrafficFlowParams) (dx dt : ℝ)
    (u₀ : ℤ → Fin 2 → ℝ) (j : ℤ) :
    ptmSSPRK3StageProjectedStep p dx dt u₀ j =
      let u1 : ℤ → Fin 2 → ℝ := ptmProjectedEulerStep p dx dt u₀
      let u2 : ℤ → Fin 2 → ℝ := fun k ↦
        projectState p ((3 / 4 : ℝ) • u₀ k + (1 / 4 : ℝ) • ptmProjectedEulerStep p dx dt u1 k)
      projectState p ((1 / 3 : ℝ) • u₀ j + (2 / 3 : ℝ) • ptmProjectedEulerStep p dx dt u2 j) := rfl

/-- Consistency of `ptmCuFlux`: for every $u \in L_f \cup \Omega_c$,
`ptmCuFlux p u u = ptmFlux p u`. -/
theorem ptmCuFlux_self (p : TrafficFlowParams) [p.IsAdmissible] {u : Fin 2 → ℝ}
    (hu : u ∈ freeFlowCurve p ∪ congestedDomain p) :
    ptmCuFlux p u u = ptmFlux p u := by
  rw [ptmCuFlux_def]
  exact cuFlux_self (ptmSpeedMinus_lt_ptmSpeedPlus p (Or.inl hu)).ne u (ptmFlux p u)

/-- In pure free flow ($u^-, u^+ \in L_f$), `ptmCuFlux` reduces to `ptmFlux p uMinus`. -/
theorem ptmCuFlux_freeFlow (p : TrafficFlowParams) [p.IsAdmissible] {uMinus uPlus : Fin 2 → ℝ}
    (hMinus : uMinus ∈ freeFlowCurve p) (hPlus : uPlus ∈ freeFlowCurve p) :
    ptmCuFlux p uMinus uPlus = ptmFlux p uMinus := by
  obtain ⟨hsp, hsm⟩ := ptmSpeed_freeFlow_freeFlow p hMinus hPlus
  rw [ptmCuFlux_def, hsp, hsm]
  exact cuFlux_zero_left (TrafficFlowParams.IsAdmissible.vMax_pos (p := p)).ne'
    uMinus uPlus (ptmFlux p uMinus) (ptmFlux p uPlus)

/-- Vanishing of the semi-discrete RHS on any constant profile `fun _ ↦ u₀` with
$u_0 \in L_f \cup \Omega_c$. -/
theorem ptmSemiDiscreteRhs_const (p : TrafficFlowParams) [p.IsAdmissible] (dx : ℝ)
    {u₀ : Fin 2 → ℝ} (hu₀ : u₀ ∈ freeFlowCurve p ∪ congestedDomain p) (j : ℤ) :
    ptmSemiDiscreteRhs p dx (fun _ ↦ u₀) j = 0 := by
  have hflux : ∀ k : ℤ, ptmInterfaceFlux p (fun _ ↦ u₀) k = ptmFlux p u₀ := fun k ↦ by
    rw [ptmInterfaceFlux_def]; dsimp only
    rw [ptmInterfaceTraces_const p hu₀ k, ptmCuFlux_self p hu₀]
  rw [ptmSemiDiscreteRhs_def, cuSemiDiscreteRhs_def, hflux j, hflux (j - 1), sub_self, smul_zero]

/-- Exact semi-discrete conservation telescoping over $[j_-, j_+]$ for `ptmSemiDiscreteRhs`. -/
theorem sum_Icc_ptmSemiDiscreteRhs (p : TrafficFlowParams) (dx : ℝ) (u : ℤ → Fin 2 → ℝ)
    {jMin jMax : ℤ} (h : jMin ≤ jMax) :
    ∑ j ∈ Finset.Icc jMin jMax, ptmSemiDiscreteRhs p dx u j =
      -(1 / dx) • (ptmInterfaceFlux p u jMax - ptmInterfaceFlux p u (jMin - 1)) :=
  sum_Icc_cuSemiDiscreteRhs dx (ptmInterfaceFlux p u) h

/-- Exact vehicle-mass ($\rho$) conservation for a single projected Euler step when outgoing and
incoming boundary fluxes match. -/
theorem sum_Icc_ptmProjectedEulerStep_fst (p : TrafficFlowParams) (dx τ : ℝ)
    (u : ℤ → Fin 2 → ℝ) {jMin jMax : ℤ} (h : jMin ≤ jMax)
    (hflux : ptmInterfaceFlux p u jMax = ptmInterfaceFlux p u (jMin - 1)) :
    ∑ j ∈ Finset.Icc jMin jMax, ptmProjectedEulerStep p dx τ u j 0 =
      ∑ j ∈ Finset.Icc jMin jMax, u j 0 := by
  have hrhs : ∑ j ∈ Finset.Icc jMin jMax, ptmSemiDiscreteRhs p dx u j = 0 := by
    rw [sum_Icc_ptmSemiDiscreteRhs p dx u h, hflux, sub_self, smul_zero]
  have hrhs0 : ∑ j ∈ Finset.Icc jMin jMax, ptmSemiDiscreteRhs p dx u j 0 = 0 := by
    simpa [Finset.sum_apply] using congrFun hrhs 0
  calc ∑ j ∈ Finset.Icc jMin jMax, ptmProjectedEulerStep p dx τ u j 0
      = ∑ j ∈ Finset.Icc jMin jMax, (u j 0 + τ * ptmSemiDiscreteRhs p dx u j 0) :=
        Finset.sum_congr rfl fun j _ ↦ by
          rw [ptmProjectedEulerStep_def, projectState_fst, forwardEulerStep_apply]; rfl
    _ = (∑ j ∈ Finset.Icc jMin jMax, u j 0) +
          τ * ∑ j ∈ Finset.Icc jMin jMax, ptmSemiDiscreteRhs p dx u j 0 := by
        rw [Finset.sum_add_distrib, Finset.mul_sum]
    _ = ∑ j ∈ Finset.Icc jMin jMax, u j 0 := by rw [hrhs0, mul_zero, add_zero]

/-- Exact total vehicle-mass ($\rho$) conservation of the post-step projected 3-stage SSP-RK3
scheme when outgoing and incoming boundary fluxes match at each stage ($k = 0, 1, 2$). -/
theorem sum_Icc_ptmSSPRK3ProjectedStep_fst (p : TrafficFlowParams) (dx dt : ℝ)
    (u₀ : ℤ → Fin 2 → ℝ) {jMin jMax : ℤ} (h : jMin ≤ jMax)
    (hflux : ∀ k < 3,
      ptmInterfaceFlux p (ptmSSPRK3RawStages p dx dt u₀ k) jMax =
        ptmInterfaceFlux p (ptmSSPRK3RawStages p dx dt u₀ k) (jMin - 1)) :
    ∑ j ∈ Finset.Icc jMin jMax, ptmSSPRK3ProjectedStep p dx dt u₀ j 0 =
      ∑ j ∈ Finset.Icc jMin jMax, u₀ j 0 := by
  have hL : (fun u ↦ cuSemiDiscreteRhs dx (ptmInterfaceFlux p u)) = ptmSemiDiscreteRhs p dx := by
    funext u j; rfl
  have hsum := shuOsherRK3_cuSemiDiscrete_sum_eq dx dt (ptmInterfaceFlux p) u₀ h
    (fun k hk ↦ by simpa only [ptmSSPRK3RawStages_def, hL] using hflux k hk)
  have hsum0 : ∑ j ∈ Finset.Icc jMin jMax, ptmSSPRK3RawStages p dx dt u₀ 3 j 0 =
      ∑ j ∈ Finset.Icc jMin jMax, u₀ j 0 := by
    have h0 := congrFun hsum 0
    simp only [Finset.sum_apply, hL] at h0
    simpa only [ptmSSPRK3RawStages_def] using h0
  calc ∑ j ∈ Finset.Icc jMin jMax, ptmSSPRK3ProjectedStep p dx dt u₀ j 0
      = ∑ j ∈ Finset.Icc jMin jMax, ptmSSPRK3RawStages p dx dt u₀ 3 j 0 :=
        Finset.sum_congr rfl fun j _ ↦ by rw [ptmSSPRK3ProjectedStep_def, projectState_fst]
    _ = ∑ j ∈ Finset.Icc jMin jMax, u₀ j 0 := hsum0

private lemma sum_Icc_project_convex_comb {p : TrafficFlowParams} {jMin jMax : ℤ}
    {a b : ℝ} (hab : a + b = 1) (u v : ℤ → Fin 2 → ℝ)
    (hu : ∑ j ∈ Finset.Icc jMin jMax, u j 0 = ∑ j ∈ Finset.Icc jMin jMax, v j 0) :
    ∑ j ∈ Finset.Icc jMin jMax, projectState p (a • v j + b • u j) 0 =
      ∑ j ∈ Finset.Icc jMin jMax, v j 0 := by
  calc ∑ j ∈ Finset.Icc jMin jMax, projectState p (a • v j + b • u j) 0
      = ∑ j ∈ Finset.Icc jMin jMax, (a * v j 0 + b * u j 0) :=
        Finset.sum_congr rfl fun j _ ↦ by rw [projectState_fst]; rfl
    _ = a * ∑ j ∈ Finset.Icc jMin jMax, v j 0 + b * ∑ j ∈ Finset.Icc jMin jMax, u j 0 := by
        rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
    _ = (a + b) * ∑ j ∈ Finset.Icc jMin jMax, v j 0 := by rw [hu]; ring
    _ = ∑ j ∈ Finset.Icc jMin jMax, v j 0 := by rw [hab, one_mul]

/-- Exact total vehicle-mass ($\rho$) conservation of the stage-projected 3-stage SSP-RK3 scheme
when outgoing and incoming boundary fluxes match at each of the three projected stages. -/
theorem sum_Icc_ptmSSPRK3StageProjectedStep_fst (p : TrafficFlowParams) (dx dt : ℝ)
    (u₀ : ℤ → Fin 2 → ℝ) {jMin jMax : ℤ} (h : jMin ≤ jMax)
    (hflux0 : ptmInterfaceFlux p u₀ jMax = ptmInterfaceFlux p u₀ (jMin - 1))
    (hflux1 :
      ptmInterfaceFlux p (ptmProjectedEulerStep p dx dt u₀) jMax =
        ptmInterfaceFlux p (ptmProjectedEulerStep p dx dt u₀) (jMin - 1))
    (hflux2 :
      let u1 := ptmProjectedEulerStep p dx dt u₀
      let u2 := fun k ↦
        projectState p ((3 / 4 : ℝ) • u₀ k + (1 / 4 : ℝ) • ptmProjectedEulerStep p dx dt u1 k)
      ptmInterfaceFlux p u2 jMax = ptmInterfaceFlux p u2 (jMin - 1)) :
    ∑ j ∈ Finset.Icc jMin jMax, ptmSSPRK3StageProjectedStep p dx dt u₀ j 0 =
      ∑ j ∈ Finset.Icc jMin jMax, u₀ j 0 := by
  let u1 := ptmProjectedEulerStep p dx dt u₀
  let u2 := fun k ↦
    projectState p ((3 / 4 : ℝ) • u₀ k + (1 / 4 : ℝ) • ptmProjectedEulerStep p dx dt u1 k)
  have h1 := sum_Icc_ptmProjectedEulerStep_fst p dx dt u₀ h hflux0
  have h1_step := (sum_Icc_ptmProjectedEulerStep_fst p dx dt u1 h hflux1).trans h1
  have h2 := sum_Icc_project_convex_comb (p := p) (by norm_num : (3 / 4 : ℝ) + 1 / 4 = 1)
    (ptmProjectedEulerStep p dx dt u1) u₀ h1_step
  have h2_step := (sum_Icc_ptmProjectedEulerStep_fst p dx dt u2 h hflux2).trans h2
  simpa only [ptmSSPRK3StageProjectedStep_def] using
    sum_Icc_project_convex_comb (p := p) (by norm_num : (1 / 3 : ℝ) + 2 / 3 = 1)
      (ptmProjectedEulerStep p dx dt u2) u₀ h2_step

/-! ### 5. Free-Flow 2nd-Order CU + SSP-RK3 Invariant-Domain Theorem -/

private lemma genMusclRightMinus_sub_bounds_left {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ : θ ≤ 3 / 2)
    (a b c : ℝ) :
    (a ≤ b → 0 ≤ genMusclRightMinus θ a b c - b ∧
      genMusclRightMinus θ a b c - b ≤ (3 / 4 : ℝ) * (b - a)) ∧
    (b ≤ a → (3 / 4 : ℝ) * (b - a) ≤ genMusclRightMinus θ a b c - b ∧
      genMusclRightMinus θ a b c - b ≤ 0) := by
  rw [genMusclRightMinus_def, add_sub_cancel_left]
  refine ⟨fun hab ↦ ?_, fun hba ↦ ?_⟩
  · have hd := mul_nonneg hθ0 (sub_nonneg.mpr hab)
    have h0 := minmod3_nonneg_of_nonneg (b := (c - a) / 2) (c := θ * (c - b)) hd
    have h1 := (minmod3_le_left_of_nonneg (b := (c - a) / 2) (c := θ * (c - b)) hd).trans
      (mul_le_mul_of_nonneg_right hθ (sub_nonneg.mpr hab))
    exact ⟨by linarith, by linarith⟩
  · have hd := mul_nonpos_of_nonneg_of_nonpos hθ0 (sub_nonpos.mpr hba)
    have h0 := minmod3_nonpos_of_nonpos (b := (c - a) / 2) (c := θ * (c - b)) hd
    have h1 := (mul_le_mul_of_nonpos_right hθ (sub_nonpos.mpr hba)).trans
      (left_le_minmod3_of_nonpos (b := (c - a) / 2) (c := θ * (c - b)) hd)
    exact ⟨by linarith, by linarith⟩

private lemma genMusclRightMinus_sub_bounds_right {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ : θ ≤ 3 / 2)
    (x a b : ℝ) :
    (a ≤ b → 0 ≤ genMusclRightMinus θ x a b - a ∧
      genMusclRightMinus θ x a b - a ≤ (3 / 4 : ℝ) * (b - a)) ∧
    (b ≤ a → (3 / 4 : ℝ) * (b - a) ≤ genMusclRightMinus θ x a b - a ∧
      genMusclRightMinus θ x a b - a ≤ 0) := by
  rw [genMusclRightMinus_def, add_sub_cancel_left]
  refine ⟨fun hab ↦ ?_, fun hba ↦ ?_⟩
  · have hd := mul_nonneg hθ0 (sub_nonneg.mpr hab)
    have h0 : 0 ≤ minmod3 (θ * (a - x)) ((b - x) / 2) (θ * (b - a)) := by
      rw [minmod3_comm_right, minmod3_comm_left]; exact minmod3_nonneg_of_nonneg hd
    have h1 := (minmod3_le_right_of_nonneg (a := θ * (a - x)) (b := (b - x) / 2) hd).trans
      (mul_le_mul_of_nonneg_right hθ (sub_nonneg.mpr hab))
    exact ⟨by linarith, by linarith⟩
  · have hd := mul_nonpos_of_nonneg_of_nonpos hθ0 (sub_nonpos.mpr hba)
    have h0 : minmod3 (θ * (a - x)) ((b - x) / 2) (θ * (b - a)) ≤ 0 := by
      rw [minmod3_comm_right, minmod3_comm_left]; exact minmod3_nonpos_of_nonpos hd
    have h1 := (mul_le_mul_of_nonpos_right hθ (sub_nonpos.mpr hba)).trans
      (right_le_minmod3_of_nonpos (a := θ * (a - x)) (b := (b - x) / 2) hd)
    exact ⟨by linarith, by linarith⟩

private lemma ptmInterfaceFlux_freeFlow_trace_fst (p : TrafficFlowParams) [p.IsAdmissible]
    {u : ℤ → Fin 2 → ℝ} (hu : ∀ k : ℤ, u k ∈ freeFlowCurve p) (k : ℤ) :
    ∃ θ ∈ Set.Icc (0 : ℝ) (3 / 2),
      ptmInterfaceFlux p u k 0 =
        genMusclRightMinus θ (u (k - 1) 0) (u k 0) (u (k + 1) 0) * p.vMax := by
  have htr := ptmInterfaceTraces_mem_freeFlowCurve_of_all_freeFlow p hu k
  have h0 : ptmInterfaceFlux p u k 0 = (ptmInterfaceTraces p u k).1 0 * p.vMax := by
    rw [ptmInterfaceFlux_def]; dsimp only
    rw [ptmCuFlux_freeFlow p htr.1 htr.2, ptmFlux_mem_freeFlowCurve_eq p htr.1]; rfl
  by_cases h3 : inDomainIII p u k ∨ inDomainIII p u (k + 1)
  · refine ⟨1, ⟨by norm_num, by norm_num⟩, ?_⟩
    rw [h0, ptmInterfaceTraces_of_inDomainIII p u h3]; dsimp only
    rw [ptmDomainIIIReconstructRightMinus_def, projectState_fst, piGenMusclRightMinus_apply]
  · refine ⟨3 / 2, ⟨by norm_num, le_rfl⟩, ?_⟩
    rw [h0, ptmInterfaceTraces_of_freeFlow p u h3 ((mem_freeFlowCurve_iff p (u k)).mp (hu k)).2.1]
    dsimp only; rw [ptmDomainIReconstructRightMinus_def, projectState_fst]; rfl

/-- Free-flow 2nd-order central-upwind Euler invariant-domain theorem: under admissibility and
the MUSCL-CFL step-size bound $(1 + \tfrac{3}{4})\,\tau\,V_{\max} \le \Delta x$, a projected
forward-Euler step keeps every cell average on `freeFlowCurve p`. -/
theorem ptmProjectedEulerStep_mem_freeFlowCurve_of_all_freeFlow (p : TrafficFlowParams)
    [p.IsAdmissible] {dx τ : ℝ} {u : ℤ → Fin 2 → ℝ} (hu : ∀ k : ℤ, u k ∈ freeFlowCurve p)
    (hdx : 0 < dx) (hτ : 0 ≤ τ) (hcfl : (1 + (3 / 2 : ℝ) / 2) * τ * p.vMax ≤ dx) (j : ℤ) :
    ptmProjectedEulerStep p dx τ u j ∈ freeFlowCurve p := by
  obtain ⟨θ₂, hθ₂, hFj⟩ := ptmInterfaceFlux_freeFlow_trace_fst p hu j
  obtain ⟨θ₁, hθ₁, hFj1⟩ := ptmInterfaceFlux_freeFlow_trace_fst p hu (j - 1)
  rw [sub_add_cancel] at hFj1
  set ρR := genMusclRightMinus θ₂ (u (j - 1) 0) (u j 0) (u (j + 1) 0)
  set ρL := genMusclRightMinus θ₁ (u (j - 1 - 1) 0) (u (j - 1) 0) (u j 0)
  have hF_sub : ptmInterfaceFlux p u j 0 - ptmInterfaceFlux p u (j - 1) 0 =
      (ρR - ρL) * p.vMax := by rw [hFj, hFj1]; ring
  have hb2 := genMusclRightMinus_sub_bounds_left hθ₂.1 hθ₂.2 (u (j - 1) 0) (u j 0) (u (j + 1) 0)
  have hb1 := genMusclRightMinus_sub_bounds_right hθ₁.1 hθ₁.2
    (u (j - 1 - 1) 0) (u (j - 1) 0) (u j 0)
  have hcfl_div : (7 / 4 : ℝ) * (τ * p.vMax / dx) ≤ 1 := by
    rw [mul_div_assoc', div_le_one hdx]; linarith
  have hlam_nn : 0 ≤ τ * p.vMax / dx :=
    div_nonneg (mul_nonneg hτ (TrafficFlowParams.IsAdmissible.vMax_pos (p := p)).le) hdx.le
  have hj_mem := (mem_freeFlowCurve_iff p (u j)).mp (hu j)
  have hj1_mem := (mem_freeFlowCurve_iff p (u (j - 1))).mp (hu (j - 1))
  have heuler0 : (forwardEulerStep (ptmSemiDiscreteRhs p dx) τ u j) 0 =
      u j 0 - (τ * p.vMax / dx) * (ρR - ρL) := by
    simp only [forwardEulerStep_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      ptmSemiDiscreteRhs_def, cuSemiDiscreteRhs_apply, hF_sub]; ring
  rw [ptmProjectedEulerStep_def]
  apply projectState_mem_freeFlowCurve_of_le p
  all_goals
    rw [heuler0]
    rcases le_total (u (j - 1) 0) (u j 0) with hle | hle
    · obtain ⟨h2a, h2b⟩ := hb2.1 hle
      obtain ⟨h1a, h1b⟩ := hb1.1 hle
      have hmul_hi := mul_le_mul_of_nonneg_left (show ρR - ρL ≤ (7 / 4) * (u j 0 - u (j - 1) 0)
        by linarith) hlam_nn
      have hmul_lo := mul_le_mul_of_nonneg_left (show (1 / 4) * (u j 0 - u (j - 1) 0) ≤ ρR - ρL
        by linarith) hlam_nn
      have hmul_cfl := mul_le_mul_of_nonneg_right hcfl_div (sub_nonneg.mpr hle)
      have hprod_nn := mul_nonneg hlam_nn (show 0 ≤ (1 / 4 : ℝ) * (u j 0 - u (j - 1) 0) by linarith)
      linarith [hj1_mem.1, hj_mem.2.1]
    · obtain ⟨h2a, h2b⟩ := hb2.2 hle
      obtain ⟨h1a, h1b⟩ := hb1.2 hle
      have hmul_hi := mul_le_mul_of_nonneg_left (show ρR - ρL ≤ (1 / 4) * (u j 0 - u (j - 1) 0)
        by linarith) hlam_nn
      have hmul_lo := mul_le_mul_of_nonneg_left (show (7 / 4) * (u j 0 - u (j - 1) 0) ≤ ρR - ρL
        by linarith) hlam_nn
      have hmul_cfl : (u j 0 - u (j - 1) 0) ≤ (7 / 4 : ℝ) * (τ * p.vMax / dx) *
          (u j 0 - u (j - 1) 0) := by nlinarith
      have hprod_np := mul_nonpos_of_nonneg_of_nonpos hlam_nn
        (show (1 / 4 : ℝ) * (u j 0 - u (j - 1) 0) ≤ 0 by linarith)
      linarith [hj_mem.1, hj1_mem.2.1]

/-- Free-flow 2nd-order central-upwind + stage-projected SSP-RK3 invariant-domain theorem:
under admissibility and the MUSCL-CFL bound $(1 + \tfrac{3}{4})\,\Delta t\,V_{\max} \le \Delta x$
(satisfied at Section 4's $\mathrm{CFL} = 0.4$, since $\tfrac{7}{4} \cdot 0.4 = 0.7 \le 1$),
every cell of `ptmSSPRK3StageProjectedStep` remains strictly on `freeFlowCurve p`. -/
theorem ptmSSPRK3StageProjectedStep_mem_freeFlowCurve_of_all_freeFlow (p : TrafficFlowParams)
    [p.IsAdmissible] {dx dt : ℝ} {u₀ : ℤ → Fin 2 → ℝ} (hu₀ : ∀ k : ℤ, u₀ k ∈ freeFlowCurve p)
    (hdx : 0 < dx) (hdt : 0 ≤ dt) (hcfl : (1 + (3 / 2 : ℝ) / 2) * dt * p.vMax ≤ dx) (j : ℤ) :
    ptmSSPRK3StageProjectedStep p dx dt u₀ j ∈ freeFlowCurve p := by
  let u1 := ptmProjectedEulerStep p dx dt u₀
  have hu1 : ∀ k : ℤ, u1 k ∈ freeFlowCurve p := fun k ↦
    ptmProjectedEulerStep_mem_freeFlowCurve_of_all_freeFlow p hu₀ hdx hdt hcfl k
  let u2 := fun k ↦
    projectState p ((3 / 4 : ℝ) • u₀ k + (1 / 4 : ℝ) • ptmProjectedEulerStep p dx dt u1 k)
  have hu2 : ∀ k : ℤ, u2 k ∈ freeFlowCurve p := fun k ↦ by
    have hk0 := (mem_freeFlowCurve_iff p (u₀ k)).mp (hu₀ k)
    have hk1 := (mem_freeFlowCurve_iff p (ptmProjectedEulerStep p dx dt u1 k)).mp
      (ptmProjectedEulerStep_mem_freeFlowCurve_of_all_freeFlow p hu1 hdx hdt hcfl k)
    exact projectState_mem_freeFlowCurve_of_le p
      (by change 0 ≤ (3 / 4 : ℝ) * u₀ k 0 + (1 / 4 : ℝ) * ptmProjectedEulerStep p dx dt u1 k 0
          linarith [hk0.1, hk1.1])
      (by change (3 / 4) * u₀ k 0 + (1 / 4) * ptmProjectedEulerStep p dx dt u1 k 0 ≤ p.rhoCrF
          linarith [hk0.2.1, hk1.2.1])
  have hk0 := (mem_freeFlowCurve_iff p (u₀ j)).mp (hu₀ j)
  have hk2 := (mem_freeFlowCurve_iff p (ptmProjectedEulerStep p dx dt u2 j)).mp
    (ptmProjectedEulerStep_mem_freeFlowCurve_of_all_freeFlow p hu2 hdx hdt hcfl j)
  rw [ptmSSPRK3StageProjectedStep_def]; dsimp only
  exact projectState_mem_freeFlowCurve_of_le p
    (by change 0 ≤ (1 / 3 : ℝ) * u₀ j 0 + (2 / 3 : ℝ) * ptmProjectedEulerStep p dx dt u2 j 0
        linarith [hk0.1, hk2.1])
    (by change (1 / 3 : ℝ) * u₀ j 0 + (2 / 3 : ℝ) * ptmProjectedEulerStep p dx dt u2 j 0 ≤ p.rhoCrF
        linarith [hk0.2.1, hk2.2.1])

end PhaseTransitionTraffic
