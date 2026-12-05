module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Remi Abgrall, Yongle Liu, Mario Ricchiuto,
   "Positivity-preserving Well-balanced PAMPA Schemes with Global Flux quadrature for
   One-dimensional Shallow Water Models", arXiv:2510.26862 (v1),
   https://arxiv.org/abs/2510.26862. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_26862.HighOrderScheme

/-!
# Positivity-Preserving First-Order, Blended High-Order, and SSP-RK3 Updates

Positivity preservation of water depth for first-order hydrostatic Lax–Friedrichs schemes,
monolithic convex-limited high-order PAMPA updates with oscillation-eliminating damping, abstract
hydrostatic reconstructions, and 3-stage 3rd-order Shu–Osher Runge–Kutta time integration for
`arXiv:2510.26862v1` under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2510.26862»`: `hInterfacePlus_bounds`, `hInterfaceMinus_bounds`,
  `hSubcellRightPlus_bounds`, `hSubcellRightMinus_bounds`, `hSubcellLeftPlus_bounds`,
  `hSubcellLeftMinus_bounds`, `abs_svVelocity_le_svWaveSpeed`, `svWaveSpeed_nonneg`,
  `abs_rswVelocityU_le_rswWaveSpeed`, `rswWaveSpeed_nonneg`, `svCellAvgEulerStep_low_zero`,
  `rswCellAvgEulerStep_low_zero`, `svNodeEulerStep_low_zero`, `rswNodeEulerStep_low_zero`,
  `fluxPPTheta_mem_Icc`,
  `repairedNodePPThetaRight_mem_Icc`, `repairedNodePPThetaLeft_mem_Icc`,
  `oscillationSigma_nonneg`, `oscillationThetaOE_mem_Ioc`, `effectiveThetaOE_mem_Ioc`,
  `blendedFluxPP`, `blendedResRightPP`, `blendedResLeftPP`,
  `abstractHydrostatic_blended_positivity`, `svBlended_positivity_preserving`,
  `svFirstOrder_positivity_preserving`, `svFirstOrder_llf_positivity_preserving`,
  `rswBlended_positivity_preserving`, `rswFirstOrder_positivity_preserving`,
  `rswFirstOrder_llf_positivity_preserving`, `IsHeightNonneg`, `sspRK3Stage2`, `sspRK3Step`,
  `shuOsherStages_rk3_forwardEuler`, `shuOsherStages_rk3_of_step`, `sspRK3_stages_positivity`,
  `sspRK3_iterate_positivity`.

## Source correspondence & errata

- `Abgrall_Liu_Ricchiuto.tex` (`arXiv:2510.26862v1`): hydrostatic bounds & wave speeds (L362–375,
  L594–600); Section 2.3 `\label{sec23}`, `\label{hC_v2}`, `\label{theta_j2}`, repaired
  `\label{theta_jh2}`, Remark 2.3 (L925–927), Section 2.3.1 `\label{theta_OE}`–`\label{phi_s}`
  (L853–907, L929–948, L1005–1022); Section 3, Proposition 3.1 `\label{propa1}` & `\label{CFL}`
  (L1040–1047, L1081–1104); Section 4, SSP-RK3 (L1376).
- Errata: in `\label{CFL}` (L1044), inline $\lambda = \Delta x / \Delta t$ is a typo for
  $\lambda = \Delta t / \Delta x$ so $(\Delta t / \Delta x)\,\alpha \le 1/4$; blended nodal
  positivity uses `repairedNodePPThetaRight`/`repairedNodePPThetaLeft`
  (`README.md#formalization-notes`, `Errata.lean`).
-/

public section

namespace Papers.arxiv_2510_26862

/-! ### 1. Hydrostatic Reconstruction Height Bounds and Wave-Speed Dominance -/

private lemma hydrostatic_depth_bounds {h b M : ℝ} (hb : b ≤ M) (hh : 0 ≤ h) :
    0 ≤ h + b - min (h + b) M ∧ h + b - min (h + b) M ≤ h :=
  ⟨sub_nonneg.mpr (min_le_left _ _), by linarith [le_min (by linarith : b ≤ h + b) hb]⟩
/-- Right interface hydrostatic depth $h_j^+$ satisfies $0 \le h_j^+ \le \bar{h}_{j+1/2}$. -/
theorem hInterfacePlus_bounds (hAvg bAvg : ℤ → ℝ) (j : ℤ) (hh : 0 ≤ hAvg j) :
    0 ≤ hInterfacePlus hAvg bAvg j ∧ hInterfacePlus hAvg bAvg j ≤ hAvg j := by
  rw [hInterfacePlus_apply, bInterfacePlus_apply]
  exact hydrostatic_depth_bounds (le_max_left _ _) hh
/-- Left interface hydrostatic depth $h_j^-$ satisfies $0 \le h_j^- \le \bar{h}_{j-1/2}$. -/
theorem hInterfaceMinus_bounds (hAvg bAvg : ℤ → ℝ) (j : ℤ) (hh : 0 ≤ hAvg (j - 1)) :
    0 ≤ hInterfaceMinus hAvg bAvg j ∧ hInterfaceMinus hAvg bAvg j ≤ hAvg (j - 1) := by
  rw [hInterfaceMinus_apply, bInterfaceMinus_apply]
  exact hydrostatic_depth_bounds (le_max_right _ _) hh
/-- Sub-cell depth $h_{j+1/4}^+$ satisfies $0 \le h_{j+1/4}^+ \le \bar{h}_{j+1/2}$. -/
theorem hSubcellRightPlus_bounds (bNode hAvg bAvg : ℤ → ℝ) (j : ℤ) (hh : 0 ≤ hAvg j) :
    0 ≤ hSubcellRightPlus bNode hAvg bAvg j ∧ hSubcellRightPlus bNode hAvg bAvg j ≤ hAvg j := by
  rw [hSubcellRightPlus_apply, bSubcellRightPlus_apply]
  exact hydrostatic_depth_bounds (le_max_left _ _) hh
/-- Sub-cell depth $h_{j+1/4}^-$ satisfies $0 \le h_{j+1/4}^- \le h_j$. -/
theorem hSubcellRightMinus_bounds (hNode bNode bAvg : ℤ → ℝ) (j : ℤ) (hh : 0 ≤ hNode j) :
    0 ≤ hSubcellRightMinus hNode bNode bAvg j ∧
      hSubcellRightMinus hNode bNode bAvg j ≤ hNode j := by
  rw [hSubcellRightMinus_apply, bSubcellRightMinus_apply]
  exact hydrostatic_depth_bounds (le_max_right _ _) hh
/-- Sub-cell depth $h_{j-1/4}^+$ satisfies $0 \le h_{j-1/4}^+ \le h_j$. -/
theorem hSubcellLeftPlus_bounds (hNode bNode bAvg : ℤ → ℝ) (j : ℤ) (hh : 0 ≤ hNode j) :
    0 ≤ hSubcellLeftPlus hNode bNode bAvg j ∧ hSubcellLeftPlus hNode bNode bAvg j ≤ hNode j := by
  rw [hSubcellLeftPlus_apply, bSubcellLeftPlus_apply]
  exact hydrostatic_depth_bounds (le_max_left _ _) hh
/-- Sub-cell depth $h_{j-1/4}^-$ satisfies $0 \le h_{j-1/4}^- \le \bar{h}_{j-1/2}$. -/
theorem hSubcellLeftMinus_bounds (bNode hAvg bAvg : ℤ → ℝ) (j : ℤ) (hh : 0 ≤ hAvg (j - 1)) :
    0 ≤ hSubcellLeftMinus bNode hAvg bAvg j ∧
      hSubcellLeftMinus bNode hAvg bAvg j ≤ hAvg (j - 1) := by
  rw [hSubcellLeftMinus_apply, bSubcellLeftMinus_apply]
  exact hydrostatic_depth_bounds (le_max_right _ _) hh
/-- Fluid speed $\lvert u \rvert$ is bounded by the Saint–Venant Jacobian spectral radius. -/
theorem abs_svVelocity_le_svWaveSpeed (g : ℝ) (u : Fin 2 → ℝ) :
    |svVelocity u| ≤ svWaveSpeed g u := by
  rw [svWaveSpeed_apply]; linarith [Real.sqrt_nonneg (g * max (u 0) 0)]
/-- The Saint–Venant Jacobian spectral radius `svWaveSpeed g u` is non-negative. -/
theorem svWaveSpeed_nonneg (g : ℝ) (u : Fin 2 → ℝ) : 0 ≤ svWaveSpeed g u := by
  exact (abs_nonneg _).trans (abs_svVelocity_le_svWaveSpeed g u)
/-- Longitudinal speed $\lvert u \rvert$ is bounded by the rotating shallow water wave speed. -/
theorem abs_rswVelocityU_le_rswWaveSpeed (g : ℝ) (u : Fin 3 → ℝ) :
    |rswVelocityU u| ≤ rswWaveSpeed g u := by
  rw [rswWaveSpeed_apply]; linarith [Real.sqrt_nonneg (g * max (u 0) 0)]
/-- The rotating shallow water Jacobian spectral radius `rswWaveSpeed g u` is non-negative. -/
theorem rswWaveSpeed_nonneg (g : ℝ) (u : Fin 3 → ℝ) : 0 ≤ rswWaveSpeed g u := by
  exact (abs_nonneg _).trans (abs_rswVelocityU_le_rswWaveSpeed g u)

/-! ### 2. Mass-Component Decompositions and Convex Limiter Bounds -/

/-- Mass-component convex decomposition of the first-order Saint–Venant cell-average step. -/
theorem svCellAvgEulerStep_low_zero (g n dt dx : ℝ) (αInt : ℤ → ℝ) (uAvg : ℤ → Fin 2 → ℝ)
    (bAvg : ℤ → ℝ) (rHalf : ℤ → Fin 2 → ℝ) (j : ℤ) :
    let hAvg := fun k ↦ uAvg k 0
    cellAvgEulerStep dt dx (uAvg j) (svLowFluxLeft g n dx αInt uAvg bAvg rHalf j)
        (svLowFluxRight g n dx αInt uAvg bAvg rHalf j) 0 =
      (uAvg j 0 - (1 / 2) * (dt / dx) * (αInt (j + 1) + svVelocity (uAvg j)) *
          hInterfaceMinus hAvg bAvg (j + 1) -
        (1 / 2) * (dt / dx) * (αInt j - svVelocity (uAvg j)) * hInterfacePlus hAvg bAvg j) +
      (1 / 2) * (dt / dx) * (αInt j + svVelocity (uAvg (j - 1))) * hInterfaceMinus hAvg bAvg j +
      (1 / 2) * (dt / dx) * (αInt (j + 1) - svVelocity (uAvg (j + 1))) *
        hInterfacePlus hAvg bAvg (j + 1) := by
  simp only [cellAvgEulerStep_apply, svLowFluxLeft_apply, svLowFluxRight_apply,
    interfaceLLFFlux_apply, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Matrix.cons_val_zero, svFlux_zero, svInterfaceStatePlus_zero, svInterfaceStatePlus_one,
    svInterfaceStateMinus_zero, svInterfaceStateMinus_one, Int.add_sub_cancel]; ring
/-- Mass-component convex decomposition of the first-order rotating shallow water cell step. -/
theorem rswCellAvgEulerStep_low_zero (g x₀ dt dx : ℝ) (fCor : ℝ → ℝ) (αInt : ℤ → ℝ)
    (uAvg : ℤ → Fin 3 → ℝ) (bAvg : ℤ → ℝ) (rHalf : ℤ → Fin 3 → ℝ) (j : ℤ) :
    let hAvg := fun k ↦ uAvg k 0
    cellAvgEulerStep dt dx (uAvg j) (rswLowFluxLeft g x₀ dx fCor αInt uAvg bAvg rHalf j)
        (rswLowFluxRight g x₀ dx fCor αInt uAvg bAvg rHalf j) 0 =
      (uAvg j 0 - (1 / 2) * (dt / dx) * (αInt (j + 1) + rswVelocityU (uAvg j)) *
          hInterfaceMinus hAvg bAvg (j + 1) -
        (1 / 2) * (dt / dx) * (αInt j - rswVelocityU (uAvg j)) * hInterfacePlus hAvg bAvg j) +
      (1 / 2) * (dt / dx) * (αInt j + rswVelocityU (uAvg (j - 1))) * hInterfaceMinus hAvg bAvg j +
      (1 / 2) * (dt / dx) * (αInt (j + 1) - rswVelocityU (uAvg (j + 1))) *
        hInterfacePlus hAvg bAvg (j + 1) := by
  simp only [cellAvgEulerStep_apply, rswLowFluxLeft_apply, rswLowFluxRight_apply,
    interfaceLLFFlux_apply, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Matrix.cons_val_zero, rswFlux_zero, rswInterfaceStatePlus_zero, rswInterfaceStatePlus_one,
    rswInterfaceStateMinus_zero, rswInterfaceStateMinus_one, Int.add_sub_cancel]; ring
/-- Mass-component convex decomposition of the first-order Saint–Venant point-value step. -/
theorem svNodeEulerStep_low_zero (g n dt dx : ℝ) (αSubL αSubR : ℤ → ℝ)
    (uNode uAvg : ℤ → Fin 2 → ℝ) (bNode bAvg : ℤ → ℝ) (j : ℤ) :
    let hNode := fun k ↦ uNode k 0; let hAvg := fun k ↦ uAvg k 0
    nodeEulerStep dt (uNode j) (svLowResRight g n dx αSubL uNode uAvg bNode bAvg j)
        (svLowResLeft g n dx αSubR uNode uAvg bNode bAvg j) 0 =
      (uNode j 0 -
        (dt / dx) * (αSubR j + svVelocity (uNode j)) * hSubcellRightMinus hNode bNode bAvg j -
        (dt / dx) * (αSubL j - svVelocity (uNode j)) * hSubcellLeftPlus hNode bNode bAvg j) +
      (dt / dx) * (αSubL j + svVelocity (uAvg (j - 1))) * hSubcellLeftMinus bNode hAvg bAvg j +
      (dt / dx) * (αSubR j - svVelocity (uAvg j)) * hSubcellRightPlus bNode hAvg bAvg j := by
  simp only [nodeEulerStep_apply, svLowResRight_apply, svLowResLeft_apply, interfaceLLFFlux_apply,
    Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, svFlux_zero,
    svSubcellLeftPlus_zero, svSubcellLeftPlus_one, svSubcellLeftMinus_zero, svSubcellLeftMinus_one,
    svSubcellRightPlus_zero, svSubcellRightPlus_one, svSubcellRightMinus_zero,
    svSubcellRightMinus_one, div_eq_mul_inv]; ring
/-- Mass-component convex decomposition of the first-order rotating shallow water nodal step. -/
theorem rswNodeEulerStep_low_zero (g x₀ dt dx : ℝ) (fCor : ℝ → ℝ) (αSubL αSubR : ℤ → ℝ)
    (uNode uAvg : ℤ → Fin 3 → ℝ) (bNode bAvg : ℤ → ℝ) (j : ℤ) :
    let hNode := fun k ↦ uNode k 0; let hAvg := fun k ↦ uAvg k 0
    nodeEulerStep dt (uNode j) (rswLowResRight g x₀ dx fCor αSubL uNode uAvg bNode bAvg j)
        (rswLowResLeft g x₀ dx fCor αSubR uNode uAvg bNode bAvg j) 0 =
      (uNode j 0 -
        (dt / dx) * (αSubR j + rswVelocityU (uNode j)) * hSubcellRightMinus hNode bNode bAvg j -
        (dt / dx) * (αSubL j - rswVelocityU (uNode j)) * hSubcellLeftPlus hNode bNode bAvg j) +
      (dt / dx) * (αSubL j + rswVelocityU (uAvg (j - 1))) * hSubcellLeftMinus bNode hAvg bAvg j +
      (dt / dx) * (αSubR j - rswVelocityU (uAvg j)) * hSubcellRightPlus bNode hAvg bAvg j := by
  simp only [nodeEulerStep_apply, rswLowResRight_apply, rswLowResLeft_apply, interfaceLLFFlux_apply,
    Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, rswFlux_zero,
    rswSubcellLeftPlus_zero, rswSubcellLeftPlus_one, rswSubcellLeftMinus_zero,
    rswSubcellLeftMinus_one, rswSubcellRightPlus_zero, rswSubcellRightPlus_one,
    rswSubcellRightMinus_zero, rswSubcellRightMinus_one, div_eq_mul_inv]; ring
private lemma cellAvg_central_height_nonneg {dt dx αMax hCell hMNext hP v αNext αCur : ℝ}
    (hdt : 0 ≤ dt) (hdx : 0 < dx) (hcfl : (dt / dx) * αMax ≤ 1 / 2) (hh : 0 ≤ hCell)
    (hhM : hMNext ≤ hCell) (hhP : hP ≤ hCell) (hvNext : |v| ≤ αNext) (hvCur : |v| ≤ αCur)
    (hαNext : αNext ≤ αMax) (hαCur : αCur ≤ αMax) :
    0 ≤ hCell - (1 / 2) * (dt / dx) * (αNext + v) * hMNext -
      (1 / 2) * (dt / dx) * (αCur - v) * hP := by
  obtain ⟨hvN1, hvN2⟩ := abs_le.mp hvNext; obtain ⟨hvC1, hvC2⟩ := abs_le.mp hvCur
  have h1 : (αNext + v) * hMNext ≤ 2 * αMax * hCell := by nlinarith
  have h2 : (αCur - v) * hP ≤ 2 * αMax * hCell := by nlinarith
  nlinarith [div_nonneg hdt hdx.le]
private lemma node_central_height_nonneg {dt dx αMax hPt hRM hLP vNode αSubR αSubL : ℝ}
    (hdt : 0 ≤ dt) (hdx : 0 < dx) (hcfl : (dt / dx) * αMax ≤ 1 / 4) (hh : 0 ≤ hPt)
    (hhRM : hRM ≤ hPt) (hhLP : hLP ≤ hPt) (hvR : |vNode| ≤ αSubR) (hvL : |vNode| ≤ αSubL)
    (hαR : αSubR ≤ αMax) (hαL : αSubL ≤ αMax) :
    0 ≤ hPt - (dt / dx) * (αSubR + vNode) * hRM - (dt / dx) * (αSubL - vNode) * hLP := by
  refine (cellAvg_central_height_nonneg (dt := 2 * dt) (by linarith) hdx ?_ hh hhRM hhLP hvR hvL
    hαR hαL).trans_eq (by ring)
  linarith [show (2 * dt) / dx * αMax = 2 * ((dt / dx) * αMax) by ring]
private lemma upwind_plus_eq {α u h : ℝ} (hh : 0 ≤ h) (hu : |u| ≤ α) :
    α * (h / 2) * (1 + u / α) = (1 / 2) * (α + u) * h ∧ 0 ≤ (1 / 2) * (α + u) * h := by
  refine ⟨?_, mul_nonneg (by linarith [(abs_le.mp hu).1]) hh⟩
  rcases ((abs_nonneg u).trans hu).eq_or_lt with rfl | hα
  · simp [abs_nonpos_iff.mp hu]
  · field_simp [hα.ne']
private lemma upwind_minus_eq {α u h : ℝ} (hh : 0 ≤ h) (hu : |u| ≤ α) :
    α * (h / 2) * (1 - u / α) = (1 / 2) * (α - u) * h ∧ 0 ≤ (1 / 2) * (α - u) * h := by
  simpa only [sub_eq_add_neg, neg_div] using upwind_plus_eq (u := -u) hh (by simpa using hu)
/-- The monolithic flux positivity limiter `fluxPPTheta` lies in $[0, 1]$. -/
theorem fluxPPTheta_mem_Icc {αInt hPlus hMinus uAvgR uAvgL deltaG1 : ℝ}
    (hhP : 0 ≤ hPlus) (hhM : 0 ≤ hMinus) (huR : |uAvgR| ≤ αInt) (huL : |uAvgL| ≤ αInt) :
    fluxPPTheta αInt hPlus hMinus uAvgR uAvgL deltaG1 ∈ Set.Icc (0 : ℝ) 1 := by
  obtain ⟨heqR, hR⟩ := upwind_minus_eq hhP huR; obtain ⟨heqL, hL⟩ := upwind_plus_eq hhM huL
  rw [fluxPPTheta_apply, heqR, heqL]; split_ifs
  · exact ⟨zero_le_one, le_rfl⟩
  · exact ⟨le_min zero_le_one (le_min (div_nonneg hR (abs_nonneg _))
      (div_nonneg hL (abs_nonneg _))), min_le_left _ _⟩
/-- The repaired right-going nodal limiter `repairedNodePPThetaRight` lies in $[0, 1]$. -/
theorem repairedNodePPThetaRight_mem_Icc (dx : ℝ) {αSubL hSubLM uAvgL : ℝ} (deltaPhiR1 : ℝ)
    (hhLM : 0 ≤ hSubLM) (huL : |uAvgL| ≤ αSubL) :
    repairedNodePPThetaRight dx αSubL hSubLM uAvgL deltaPhiR1 ∈ Set.Icc (0 : ℝ) 1 := by
  obtain ⟨heqL, hL⟩ := upwind_plus_eq hhLM huL
  rw [repairedNodePPThetaRight_apply, ← mul_assoc, heqL]; split_ifs
  · exact ⟨zero_le_one, le_rfl⟩
  · exact ⟨le_min zero_le_one (div_nonneg hL (abs_nonneg _)), min_le_left _ _⟩
/-- The repaired left-going nodal limiter `repairedNodePPThetaLeft` lies in $[0, 1]$. -/
theorem repairedNodePPThetaLeft_mem_Icc (dx : ℝ) {αSubR hSubRP uAvgR : ℝ} (deltaPhiL1 : ℝ)
    (hhRP : 0 ≤ hSubRP) (huR : |uAvgR| ≤ αSubR) :
    repairedNodePPThetaLeft dx αSubR hSubRP uAvgR deltaPhiL1 ∈ Set.Icc (0 : ℝ) 1 := by
  obtain ⟨heqR, hR⟩ := upwind_minus_eq hhRP huR
  rw [repairedNodePPThetaLeft_apply, ← mul_assoc, heqR]; split_ifs
  · exact ⟨zero_le_one, le_rfl⟩
  · exact ⟨le_min zero_le_one (div_nonneg hR (abs_nonneg _)), min_le_left _ _⟩
/-- The jump oscillation sensor `oscillationSigma` is non-negative for $\Delta x, \mathrm{dev} \ge
0$. -/
theorem oscillationSigma_nonneg {dx normDev : ℝ} (hdx : 0 ≤ dx) (hnd : 0 ≤ normDev)
    (jumpL jumpR : Fin 3 → ℝ) : 0 ≤ oscillationSigma dx normDev jumpL jumpR := by
  rw [oscillationSigma_apply]; refine Finset.sum_nonneg fun m _ ↦ ?_
  rw [oscillationJumpMode_apply]; split_ifs
  · exact le_rfl
  · exact mul_nonneg (pow_nonneg hdx _)
      (div_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _)) (by linarith))
/-- The oscillation-eliminating weight `oscillationThetaOE` lies in $(0, 1]$. -/
theorem oscillationThetaOE_mem_Ioc {αCell dt dx σCell : ℝ} (hα : 0 ≤ αCell) (hdt : 0 ≤ dt)
    (hdx : 0 < dx) (hσ : 0 ≤ σCell) :
    oscillationThetaOE αCell dt dx σCell ∈ Set.Ioc (0 : ℝ) 1 := by
  rw [oscillationThetaOE_apply]; refine ⟨Real.exp_pos _, Real.exp_le_one_iff.mpr ?_⟩
  linarith [div_nonneg (mul_nonneg (mul_nonneg hα hdt) hσ) hdx.le]
/-- The equilibrium-gated damping factor `effectiveThetaOE` lies in $(0, 1]$. -/
theorem effectiveThetaOE_mem_Ioc (C : ℝ) (κ : ℕ) (φ : ℝ) {αCell dt dx σCell : ℝ}
    (hα : 0 ≤ αCell) (hdt : 0 ≤ dt) (hdx : 0 < dx) (hσ : 0 ≤ σCell) :
    effectiveThetaOE C κ φ αCell dt dx σCell ∈ Set.Ioc (0 : ℝ) 1 := by
  rw [effectiveThetaOE_apply]; split_ifs
  · exact ⟨zero_lt_one, le_rfl⟩
  · exact oscillationThetaOE_mem_Ioc hα hdt hdx hσ
private lemma mul_abs_le_of_le_div {θ N D : ℝ} (hN : 0 ≤ N) (hθ0 : 0 ≤ θ)
    (h : |D| = 0 ∨ θ ≤ N / |D|) : |θ * D| ≤ N := by
  rw [abs_mul, abs_of_nonneg hθ0]; rcases h with hD | hle
  · simp [hD, hN]
  · rcases (abs_nonneg D).eq_or_lt with hD | hD
    · simp [← hD, hN]
    · exact (le_div_iff₀ hD).mp hle
private lemma flux_limiter_bounds {θ αInt hP hM uR uL dG : ℝ} (hhP : 0 ≤ hP) (hhM : 0 ≤ hM)
    (huR : |uR| ≤ αInt) (huL : |uL| ≤ αInt) (hθ0 : 0 ≤ θ)
    (hθ1 : θ ≤ fluxPPTheta αInt hP hM uR uL dG) :
    0 ≤ (1 / 2) * (αInt + uL) * hM + θ * dG ∧ 0 ≤ (1 / 2) * (αInt - uR) * hP - θ * dG := by
  obtain ⟨heqR, hR⟩ := upwind_minus_eq hhP huR; obtain ⟨heqL, hL⟩ := upwind_plus_eq hhM huL
  rw [fluxPPTheta_apply, heqR, heqL] at hθ1
  have hbR := mul_abs_le_of_le_div hR hθ0 (by
    split_ifs at hθ1 with h
    exacts [.inl h, .inr (hθ1.trans ((min_le_right _ _).trans (min_le_left _ _)))])
  have hbL := mul_abs_le_of_le_div hL hθ0 (by
    split_ifs at hθ1 with h
    exacts [.inl h, .inr (hθ1.trans ((min_le_right _ _).trans (min_le_right _ _)))])
  exact ⟨by linarith [neg_abs_le (θ * dG)], by linarith [le_abs_self (θ * dG)]⟩
private lemma node_limiter_right_bound {dt dx θ αSubL hLM uL dPhiR : ℝ} (hdt : 0 ≤ dt)
    (hdx : 0 < dx) (hhLM : 0 ≤ hLM) (huL : |uL| ≤ αSubL) (hθ0 : 0 ≤ θ)
    (hθ1 : θ ≤ repairedNodePPThetaRight dx αSubL hLM uL dPhiR) :
    0 ≤ (dt / dx) * (αSubL + uL) * hLM - dt * θ * dPhiR := by
  obtain ⟨heqL, hL⟩ := upwind_plus_eq hhLM huL
  rw [repairedNodePPThetaRight_apply, ← mul_assoc, heqL] at hθ1
  have hb := mul_abs_le_of_le_div hL hθ0 (by
    split_ifs at hθ1 with h; exacts [.inl h, .inr (hθ1.trans (min_le_right _ _))])
  have hdiff : 0 ≤ (2 * dt / dx) * ((1 / 2) * (αSubL + uL) * hLM - θ * ((dx / 2) * dPhiR)) :=
    mul_nonneg (by positivity) (by linarith [le_abs_self (θ * ((dx / 2) * dPhiR))])
  exact hdiff.trans_eq (by field_simp [hdx.ne'])
private lemma node_limiter_left_bound {dt dx θ αSubR hRP uR dPhiL : ℝ} (hdt : 0 ≤ dt)
    (hdx : 0 < dx) (hhRP : 0 ≤ hRP) (huR : |uR| ≤ αSubR) (hθ0 : 0 ≤ θ)
    (hθ1 : θ ≤ repairedNodePPThetaLeft dx αSubR hRP uR dPhiL) :
    0 ≤ (dt / dx) * (αSubR - uR) * hRP - dt * θ * dPhiL := by
  have hθ_eq : repairedNodePPThetaLeft dx αSubR hRP uR dPhiL =
      repairedNodePPThetaRight dx αSubR hRP (-uR) dPhiL := by
    rw [repairedNodePPThetaLeft_apply, repairedNodePPThetaRight_apply]; ring_nf
  linarith [node_limiter_right_bound hdt hdx hhRP (by simpa only [abs_neg] using huR) hθ0
    (hθ_eq ▸ hθ1)]
private lemma blended_cellAvg_nonneg {dt dx αMax hCell hP0 hM0 hP1 hM1 vL vC vR αC αN θL θR : ℝ}
    (dGL dGR : ℝ) (hdt : 0 ≤ dt) (hdx : 0 < dx) (hcfl : (dt / dx) * αMax ≤ 1 / 4)
    (hv : (|vC| ≤ αC ∧ |vL| ≤ αC) ∧ (|vR| ≤ αN ∧ |vC| ≤ αN) ∧ αC ≤ αMax ∧ αN ≤ αMax)
    (hh : (0 ≤ hP0 ∧ hP0 ≤ hCell) ∧ 0 ≤ hM0 ∧ 0 ≤ hP1 ∧ (0 ≤ hM1 ∧ hM1 ≤ hCell))
    (hOEL : θL ∈ Set.Icc (0 : ℝ) 1) (hOER : θR ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ (hCell - (1 / 2) * (dt / dx) * (αN + vC) * hM1 -
        (1 / 2) * (dt / dx) * (αC - vC) * hP0) +
      (dt / dx) * ((1 / 2) * (αC + vL) * hM0 + (min θL (fluxPPTheta αC hP0 hM0 vC vL dGL)) * dGL) +
      (dt / dx) *
        ((1 / 2) * (αN - vR) * hP1 - (min θR (fluxPPTheta αN hP1 hM1 vR vC dGR)) * dGR) := by
  have hlam : 0 ≤ dt / dx := div_nonneg hdt hdx.le
  have hC := cellAvg_central_height_nonneg hdt hdx (by linarith) (hh.1.1.trans hh.1.2)
    hh.2.2.2.2 hh.1.2 hv.2.1.2 hv.1.1 hv.2.2.2 hv.2.2.1
  have hpL := fluxPPTheta_mem_Icc hh.1.1 hh.2.1 hv.1.1 hv.1.2 (deltaG1 := dGL)
  have hpR := fluxPPTheta_mem_Icc hh.2.2.1 hh.2.2.2.1 hv.2.1.1 hv.2.1.2 (deltaG1 := dGR)
  have hL := mul_nonneg hlam (flux_limiter_bounds hh.1.1 hh.2.1 hv.1.1 hv.1.2
    (le_min hOEL.1 hpL.1) (min_le_right θL _)).1
  have hR := mul_nonneg hlam (flux_limiter_bounds hh.2.2.1 hh.2.2.2.1 hv.2.1.1 hv.2.1.2
    (le_min hOER.1 hpR.1) (min_le_right θR _)).2
  linarith
private lemma blended_node_nonneg {dt dx αMax hPt hLP hLM hRP hRM vL vN vR αSL αSR θR θL : ℝ}
    (dPR dPL : ℝ) (hdt : 0 ≤ dt) (hdx : 0 < dx) (hcfl : (dt / dx) * αMax ≤ 1 / 4)
    (hv : (|vN| ≤ αSL ∧ |vL| ≤ αSL) ∧ (|vN| ≤ αSR ∧ |vR| ≤ αSR) ∧ αSL ≤ αMax ∧ αSR ≤ αMax)
    (hh : (0 ≤ hLP ∧ hLP ≤ hPt) ∧ hRM ≤ hPt ∧ 0 ≤ hLM ∧ 0 ≤ hRP)
    (hOER : θR ∈ Set.Icc (0 : ℝ) 1) (hOEL : θL ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ (hPt - (dt / dx) * (αSR + vN) * hRM - (dt / dx) * (αSL - vN) * hLP) +
      ((dt / dx) * (αSL + vL) * hLM -
        dt * (min θR (repairedNodePPThetaRight dx αSL hLM vL dPR)) * dPR) +
      ((dt / dx) * (αSR - vR) * hRP -
        dt * (min θL (repairedNodePPThetaLeft dx αSR hRP vR dPL)) * dPL) := by
  have hC := node_central_height_nonneg hdt hdx hcfl (hh.1.1.trans hh.1.2) hh.2.1 hh.1.2
    hv.2.1.1 hv.1.1 hv.2.2.2 hv.2.2.1
  have hpR := repairedNodePPThetaRight_mem_Icc dx dPR hh.2.2.1 hv.1.2
  have hpL := repairedNodePPThetaLeft_mem_Icc dx dPL hh.2.2.2 hv.2.1.2
  have hR := node_limiter_right_bound hdt hdx hh.2.2.1 hv.1.2 (le_min hOER.1 hpR.1)
    (min_le_right θR _)
  have hL := node_limiter_left_bound hdt hdx hh.2.2.2 hv.2.1.2 (le_min hOEL.1 hpL.1)
    (min_le_right θL _)
  linarith

/-! ### 3. Positivity of First-Order, Blended High-Order, and Abstract Hydrostatic Schemes -/

private lemma vel_shift {v α : ℤ → ℝ} (h : ∀ j, |v (j - 1)| ≤ α j) (j : ℤ) :
    |v j| ≤ α (j + 1) := by simpa only [Int.add_sub_cancel] using h (j + 1)
private lemma depth_shift {hM hA : ℤ → ℝ} (h : ∀ j, 0 ≤ hM j ∧ hM j ≤ hA (j - 1)) (j : ℤ) :
    0 ≤ hM (j + 1) ∧ hM (j + 1) ≤ hA j := by simpa only [Int.add_sub_cancel] using h (j + 1)
private lemma llf_vel_and_max {m : ℕ} {wave vel : (Fin m → ℝ) → ℝ}
    (hdom : ∀ u, |vel u| ≤ wave u) {uL uR : ℤ → Fin m → ℝ} {αMax : ℝ}
    (hL : ∀ j, wave (uL j) ≤ αMax) (hR : ∀ j, wave (uR j) ≤ αMax) :
    let α := fun k ↦ max (wave (uL k)) (wave (uR k))
    (∀ k, |vel (uL k)| ≤ α k) ∧ (∀ k, |vel (uR k)| ≤ α k) ∧ (∀ k, α k ≤ αMax) :=
  ⟨fun _ ↦ (hdom _).trans (le_max_left _ _), fun _ ↦ (hdom _).trans (le_max_right _ _),
   fun k ↦ max_le (hL k) (hR k)⟩
/-- Convex-blended numerical flux combining `fluxPPTheta` and oscillation weight `θOE` via `min`. -/
noncomputable def blendedFluxPP {m : ℕ} [NeZero m] (θOE αInt hP hM uR uL : ℝ)
    (gLow gHigh : Fin m → ℝ) : Fin m → ℝ :=
  blendedValue (min θOE (fluxPPTheta αInt hP hM uR uL (gHigh 0 - gLow 0))) gLow gHigh
@[simp] theorem blendedFluxPP_apply {m : ℕ} [NeZero m] (θOE αInt hP hM uR uL : ℝ)
    (gLow gHigh : Fin m → ℝ) : blendedFluxPP θOE αInt hP hM uR uL gLow gHigh =
    blendedValue (min θOE (fluxPPTheta αInt hP hM uR uL (gHigh 0 - gLow 0))) gLow gHigh := by rfl
/-- Convex-blended right-going nodal residual combining `repairedNodePPThetaRight` and `θOE` via
`min`. -/
noncomputable def blendedResRightPP {m : ℕ} [NeZero m] (dx θOE αSubL hLM uL : ℝ)
    (phiLowR phiHighR : Fin m → ℝ) : Fin m → ℝ :=
  blendedValue (min θOE (repairedNodePPThetaRight dx αSubL hLM uL (phiHighR 0 - phiLowR 0)))
    phiLowR phiHighR
@[simp] theorem blendedResRightPP_apply {m : ℕ} [NeZero m] (dx θOE αSubL hLM uL : ℝ)
    (phiLowR phiHighR : Fin m → ℝ) : blendedResRightPP dx θOE αSubL hLM uL phiLowR phiHighR =
    blendedValue (min θOE (repairedNodePPThetaRight dx αSubL hLM uL (phiHighR 0 - phiLowR 0)))
      phiLowR phiHighR := by rfl
/-- Convex-blended left-going nodal residual combining `repairedNodePPThetaLeft` and `θOE` via
`min`. -/
noncomputable def blendedResLeftPP {m : ℕ} [NeZero m] (dx θOE αSubR hRP uR : ℝ)
    (phiLowL phiHighL : Fin m → ℝ) : Fin m → ℝ :=
  blendedValue (min θOE (repairedNodePPThetaLeft dx αSubR hRP uR (phiHighL 0 - phiLowL 0)))
    phiLowL phiHighL
@[simp] theorem blendedResLeftPP_apply {m : ℕ} [NeZero m] (dx θOE αSubR hRP uR : ℝ)
    (phiLowL phiHighL : Fin m → ℝ) : blendedResLeftPP dx θOE αSubR hRP uR phiLowL phiHighL =
    blendedValue (min θOE (repairedNodePPThetaLeft dx αSubR hRP uR (phiHighL 0 - phiLowL 0)))
      phiLowL phiHighL := by rfl
private lemma blendedFluxPP_zero {m : ℕ} [NeZero m] {αInt hP hM uR uL : ℝ}
    (hhP : 0 ≤ hP) (hhM : 0 ≤ hM) (huR : |uR| ≤ αInt) (huL : |uL| ≤ αInt)
    (gLow gHigh : Fin m → ℝ) : blendedFluxPP 0 αInt hP hM uR uL gLow gHigh = gLow := by
  rw [blendedFluxPP_apply, min_eq_left (fluxPPTheta_mem_Icc hhP hhM huR huL).1, blendedValue_apply]
  simp
private lemma blendedResRightPP_zero {m : ℕ} [NeZero m] (dx : ℝ) {αSubL hLM uL : ℝ}
    (hhLM : 0 ≤ hLM) (huL : |uL| ≤ αSubL) (phiLowR phiHighR : Fin m → ℝ) :
    blendedResRightPP dx 0 αSubL hLM uL phiLowR phiHighR = phiLowR := by
  rw [blendedResRightPP_apply, min_eq_left (repairedNodePPThetaRight_mem_Icc dx _ hhLM huL).1,
    blendedValue_apply]; simp
private lemma blendedResLeftPP_zero {m : ℕ} [NeZero m] (dx : ℝ) {αSubR hRP uR : ℝ}
    (hhRP : 0 ≤ hRP) (huR : |uR| ≤ αSubR) (phiLowL phiHighL : Fin m → ℝ) :
    blendedResLeftPP dx 0 αSubR hRP uR phiLowL phiHighL = phiLowL := by
  rw [blendedResLeftPP_apply, min_eq_left (repairedNodePPThetaLeft_mem_Icc dx _ hhRP huR).1,
    blendedValue_apply]; simp
/-- Monolithic convex-limiting positivity preservation for any abstract hydrostatic reconstruction
`(hPlus, hMinus, hSubLP, hSubLM, hSubRP, hSubRM)` satisfying the standard depth bounds under
$(\Delta t / \Delta x)\,\alpha_{\max} \le 1/4$ and arbitrary damping multipliers in $[0, 1]$. -/
theorem abstractHydrostatic_blended_positivity (g dt dx αMax : ℝ) (αInt αSubL αSubR : ℤ → ℝ)
    (uNode uAvg : ℤ → Fin 2 → ℝ)
    (hPlus hMinus hSubLP hSubLM hSubRP hSubRM srcFluxL srcFluxR srcResR srcResL : ℤ → ℝ)
    (rHalf : ℤ → Fin 2 → ℝ) (θOEFlux θOEResR θOEResL : ℤ → ℝ)
    (gHigh phiHighR phiHighL : ℤ → Fin 2 → ℝ) (hdt : 0 ≤ dt) (hdx : 0 < dx)
    (hcfl : (dt / dx) * αMax ≤ 1 / 4) (hIntR : ∀ j, |svVelocity (uAvg j)| ≤ αInt j)
    (hIntL : ∀ j, |svVelocity (uAvg (j - 1))| ≤ αInt j) (hIntMax : ∀ j, αInt j ≤ αMax)
    (hSubLN : ∀ j, |svVelocity (uNode j)| ≤ αSubL j)
    (hSubLA : ∀ j, |svVelocity (uAvg (j - 1))| ≤ αSubL j)
    (hSubRN : ∀ j, |svVelocity (uNode j)| ≤ αSubR j) (hSubRA : ∀ j, |svVelocity (uAvg j)| ≤ αSubR j)
    (hSubLMax : ∀ j, αSubL j ≤ αMax) (hSubRMax : ∀ j, αSubR j ≤ αMax)
    (hhPlus : ∀ j, 0 ≤ hPlus j ∧ hPlus j ≤ uAvg j 0)
    (hhMinus : ∀ j, 0 ≤ hMinus j ∧ hMinus j ≤ uAvg (j - 1) 0)
    (hhSubLP : ∀ j, 0 ≤ hSubLP j ∧ hSubLP j ≤ uNode j 0)
    (hhSubRM : ∀ j, 0 ≤ hSubRM j ∧ hSubRM j ≤ uNode j 0)
    (hhSubLM : ∀ j, 0 ≤ hSubLM j) (hhSubRP : ∀ j, 0 ≤ hSubRP j)
    (hOEFlux : ∀ j, θOEFlux j ∈ Set.Icc (0 : ℝ) 1) (hOEResR : ∀ j, θOEResR j ∈ Set.Icc (0 : ℝ) 1)
    (hOEResL : ∀ j, θOEResL j ∈ Set.Icc (0 : ℝ) 1) : (∀ j,
      let gLowL := interfaceLLFFlux (svFlux g) (αInt j) ![hPlus j, hPlus j * svVelocity (uAvg j)]
        ![hMinus j, hMinus j * svVelocity (uAvg (j - 1))] - ![0, srcFluxL j] - rHalf j
      let gLowR := interfaceLLFFlux (svFlux g) (αInt (j + 1))
        ![hPlus (j + 1), hPlus (j + 1) * svVelocity (uAvg (j + 1))]
        ![hMinus (j + 1), hMinus (j + 1) * svVelocity (uAvg j)] + ![0, srcFluxR j] - rHalf j
      0 ≤ cellAvgEulerStep dt dx (uAvg j)
        (blendedFluxPP (θOEFlux j) (αInt j) (hPlus j) (hMinus j) (svVelocity (uAvg j))
          (svVelocity (uAvg (j - 1))) gLowL (gHigh j))
        (blendedFluxPP (θOEFlux (j + 1)) (αInt (j + 1)) (hPlus (j + 1)) (hMinus (j + 1))
          (svVelocity (uAvg (j + 1))) (svVelocity (uAvg j)) gLowR (gHigh (j + 1))) 0) ∧ (∀ j,
      let phiLowR := (2 / dx) • (svFlux g (uNode j) - interfaceLLFFlux (svFlux g) (αSubL j)
        ![hSubLP j, hSubLP j * svVelocity (uNode j)]
        ![hSubLM j, hSubLM j * svVelocity (uAvg (j - 1))] + ![0, srcResR j])
      let phiLowL := (2 / dx) • (interfaceLLFFlux (svFlux g) (αSubR j)
        ![hSubRP j, hSubRP j * svVelocity (uAvg j)]
        ![hSubRM j, hSubRM j * svVelocity (uNode j)] - svFlux g (uNode j) + ![0, srcResL j])
      0 ≤ nodeEulerStep dt (uNode j)
        (blendedResRightPP dx (θOEResR j) (αSubL j) (hSubLM j) (svVelocity (uAvg (j - 1)))
          phiLowR (phiHighR j))
        (blendedResLeftPP dx (θOEResL j) (αSubR j) (hSubRP j) (svVelocity (uAvg j))
          phiLowL (phiHighL j)) 0) := by
  refine ⟨fun j ↦ ?_, fun j ↦ ?_⟩
  · intro gLowL gLowR
    refine (blended_cellAvg_nonneg (gHigh j 0 - gLowL 0) (gHigh (j + 1) 0 - gLowR 0) hdt hdx hcfl
      ⟨⟨hIntR j, hIntL j⟩, ⟨hIntR (j + 1), vel_shift (v := fun k ↦ svVelocity (uAvg k)) hIntL j⟩,
        hIntMax j, hIntMax (j + 1)⟩
      ⟨hhPlus j, (hhMinus j).1, (hhPlus (j + 1)).1, depth_shift (hA := fun k ↦ uAvg k 0) hhMinus j⟩
      (hOEFlux j) (hOEFlux (j + 1))).trans_eq ?_
    simp only [gLowL, gLowR, cellAvgEulerStep_apply, blendedFluxPP_apply, blendedValue_apply,
      interfaceLLFFlux_apply, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Matrix.cons_val_zero, Matrix.cons_val_one, svFlux_zero]; ring
  · intro phiLowR phiLowL
    refine (blended_node_nonneg (phiHighR j 0 - phiLowR 0) (phiHighL j 0 - phiLowL 0) hdt hdx hcfl
      ⟨⟨hSubLN j, hSubLA j⟩, ⟨hSubRN j, hSubRA j⟩, hSubLMax j, hSubRMax j⟩
      ⟨hhSubLP j, (hhSubRM j).2, hhSubLM j, hhSubRP j⟩ (hOEResR j) (hOEResL j)).trans_eq ?_
    simp only [phiLowR, phiLowL, nodeEulerStep_apply, blendedResRightPP_apply,
      blendedResLeftPP_apply, blendedValue_apply, interfaceLLFFlux_apply, Pi.sub_apply,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
      svFlux_zero, div_eq_mul_inv]; ring
section SaintVenantPositivity
variable (g n dt dx αMax : ℝ) (αInt αSubL αSubR : ℤ → ℝ) (uNode uAvg : ℤ → Fin 2 → ℝ)
  (bNode bAvg : ℤ → ℝ) (rHalf : ℤ → Fin 2 → ℝ) (hdt : 0 ≤ dt) (hdx : 0 < dx)
  (hcfl : (dt / dx) * αMax ≤ 1 / 4) (hIntR : ∀ j, |svVelocity (uAvg j)| ≤ αInt j)
  (hIntL : ∀ j, |svVelocity (uAvg (j - 1))| ≤ αInt j) (hIntMax : ∀ j, αInt j ≤ αMax)
  (hSubLN : ∀ j, |svVelocity (uNode j)| ≤ αSubL j)
  (hSubLA : ∀ j, |svVelocity (uAvg (j - 1))| ≤ αSubL j)
  (hSubRN : ∀ j, |svVelocity (uNode j)| ≤ αSubR j) (hSubRA : ∀ j, |svVelocity (uAvg j)| ≤ αSubR j)
  (hSubLMax : ∀ j, αSubL j ≤ αMax) (hSubRMax : ∀ j, αSubR j ≤ αMax)
  (hhAvg : ∀ j, 0 ≤ uAvg j 0) (hhNode : ∀ j, 0 ≤ uNode j 0)
include hdt hdx hcfl hIntR hIntL hIntMax hSubLN hSubLA hSubRN hSubRA hSubLMax hSubRMax hhAvg hhNode
/-- Blended high-order positivity preservation for the Saint–Venant PAMPA scheme under
$(\Delta t / \Delta x)\,\alpha_{\max} \le 1/4$ and damping multipliers in $[0, 1]$. -/
theorem svBlended_positivity_preserving (θOEFlux θOEResR θOEResL : ℤ → ℝ)
    (gHigh phiHighR phiHighL : ℤ → Fin 2 → ℝ) (hOEFlux : ∀ j, θOEFlux j ∈ Set.Icc (0 : ℝ) 1)
    (hOEResR : ∀ j, θOEResR j ∈ Set.Icc (0 : ℝ) 1)
    (hOEResL : ∀ j, θOEResL j ∈ Set.Icc (0 : ℝ) 1) :
    let hAvg := fun k ↦ uAvg k 0
    (∀ j, 0 ≤ cellAvgEulerStep dt dx (uAvg j)
        (blendedFluxPP (θOEFlux j) (αInt j) (hInterfacePlus hAvg bAvg j)
          (hInterfaceMinus hAvg bAvg j) (svVelocity (uAvg j)) (svVelocity (uAvg (j - 1)))
          (svLowFluxLeft g n dx αInt uAvg bAvg rHalf j) (gHigh j))
        (blendedFluxPP (θOEFlux (j + 1)) (αInt (j + 1)) (hInterfacePlus hAvg bAvg (j + 1))
          (hInterfaceMinus hAvg bAvg (j + 1)) (svVelocity (uAvg (j + 1))) (svVelocity (uAvg j))
          (svLowFluxRight g n dx αInt uAvg bAvg rHalf j) (gHigh (j + 1))) 0) ∧
      (∀ j, 0 ≤ nodeEulerStep dt (uNode j)
        (blendedResRightPP dx (θOEResR j) (αSubL j) (hSubcellLeftMinus bNode hAvg bAvg j)
          (svVelocity (uAvg (j - 1))) (svLowResRight g n dx αSubL uNode uAvg bNode bAvg j)
          (phiHighR j))
        (blendedResLeftPP dx (θOEResL j) (αSubR j) (hSubcellRightPlus bNode hAvg bAvg j)
          (svVelocity (uAvg j)) (svLowResLeft g n dx αSubR uNode uAvg bNode bAvg j)
          (phiHighL j)) 0) := by
  intro hAvg; refine ⟨fun j ↦ ?_, fun j ↦ ?_⟩
  · refine (blended_cellAvg_nonneg (gHigh j 0 - svLowFluxLeft g n dx αInt uAvg bAvg rHalf j 0)
      (gHigh (j + 1) 0 - svLowFluxRight g n dx αInt uAvg bAvg rHalf j 0) hdt hdx hcfl
      ⟨⟨hIntR j, hIntL j⟩, ⟨hIntR (j + 1), vel_shift (v := fun k ↦ svVelocity (uAvg k)) hIntL j⟩,
        hIntMax j, hIntMax (j + 1)⟩ ⟨hInterfacePlus_bounds hAvg bAvg j (hhAvg j),
        (hInterfaceMinus_bounds hAvg bAvg j (hhAvg (j - 1))).1,
        (hInterfacePlus_bounds hAvg bAvg (j + 1) (hhAvg (j + 1))).1,
        depth_shift (hA := hAvg) (fun k ↦ hInterfaceMinus_bounds hAvg bAvg k (hhAvg (k - 1))) j⟩
      (hOEFlux j) (hOEFlux (j + 1))).trans_eq ?_
    have hlow := svCellAvgEulerStep_low_zero g n dt dx αInt uAvg bAvg rHalf j
    simp only [cellAvgEulerStep_apply, blendedFluxPP_apply, blendedValue_apply, Pi.sub_apply,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hlow ⊢; linarith
  · refine (blended_node_nonneg
      (phiHighR j 0 - svLowResRight g n dx αSubL uNode uAvg bNode bAvg j 0)
      (phiHighL j 0 - svLowResLeft g n dx αSubR uNode uAvg bNode bAvg j 0) hdt hdx hcfl
      ⟨⟨hSubLN j, hSubLA j⟩, ⟨hSubRN j, hSubRA j⟩, hSubLMax j, hSubRMax j⟩
      ⟨hSubcellLeftPlus_bounds (fun k ↦ uNode k 0) bNode bAvg j (hhNode j),
        (hSubcellRightMinus_bounds (fun k ↦ uNode k 0) bNode bAvg j (hhNode j)).2,
        (hSubcellLeftMinus_bounds bNode hAvg bAvg j (hhAvg (j - 1))).1,
        (hSubcellRightPlus_bounds bNode hAvg bAvg j (hhAvg j)).1⟩
      (hOEResR j) (hOEResL j)).trans_eq ?_
    have hlow := svNodeEulerStep_low_zero g n dt dx αSubL αSubR uNode uAvg bNode bAvg j
    simp only [nodeEulerStep_apply, blendedResRightPP_apply, blendedResLeftPP_apply,
      blendedValue_apply, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hlow ⊢
    linarith
/-- Positivity-preserving property of the first-order hydrostatic Saint–Venant scheme under
$(\Delta t / \Delta x)\,\alpha_{\max} \le 1/4$. -/
theorem svFirstOrder_positivity_preserving :
    (∀ j, 0 ≤ cellAvgEulerStep dt dx (uAvg j) (svLowFluxLeft g n dx αInt uAvg bAvg rHalf j)
        (svLowFluxRight g n dx αInt uAvg bAvg rHalf j) 0) ∧
      (∀ j, 0 ≤ nodeEulerStep dt (uNode j) (svLowResRight g n dx αSubL uNode uAvg bNode bAvg j)
        (svLowResLeft g n dx αSubR uNode uAvg bNode bAvg j) 0) := by
  have hb := svBlended_positivity_preserving g n dt dx αMax αInt αSubL αSubR uNode uAvg
    bNode bAvg rHalf hdt hdx hcfl hIntR hIntL hIntMax hSubLN hSubLA hSubRN hSubRA hSubLMax
    hSubRMax hhAvg hhNode 0 0 0 0 0 0 (fun _ ↦ ⟨le_rfl, zero_le_one⟩)
    (fun _ ↦ ⟨le_rfl, zero_le_one⟩) (fun _ ↦ ⟨le_rfl, zero_le_one⟩)
  refine ⟨fun j ↦ ?_, fun j ↦ ?_⟩
  · have hj := hb.1 j; dsimp only [Pi.zero_apply] at hj
    rwa [blendedFluxPP_zero (hInterfacePlus_bounds _ bAvg j (hhAvg j)).1
      (hInterfaceMinus_bounds _ bAvg j (hhAvg (j - 1))).1 (hIntR j) (hIntL j),
      blendedFluxPP_zero (hInterfacePlus_bounds _ bAvg (j + 1) (hhAvg (j + 1))).1
      (depth_shift (hA := fun k ↦ uAvg k 0)
        (fun k ↦ hInterfaceMinus_bounds _ bAvg k (hhAvg (k - 1))) j).1
      (hIntR (j + 1)) (vel_shift (v := fun k ↦ svVelocity (uAvg k)) hIntL j)] at hj
  · have hj := hb.2 j; dsimp only [Pi.zero_apply] at hj
    rwa [blendedResRightPP_zero dx (hSubcellLeftMinus_bounds bNode _ bAvg j (hhAvg (j - 1))).1
      (hSubLA j), blendedResLeftPP_zero dx
      (hSubcellRightPlus_bounds bNode _ bAvg j (hhAvg j)).1 (hSubRA j)] at hj
end SaintVenantPositivity
/-- Canonical local Lax–Friedrichs specialization of first-order Saint–Venant positivity. -/
theorem svFirstOrder_llf_positivity_preserving (g n dt dx αMax : ℝ)
    (uNode uAvg : ℤ → Fin 2 → ℝ) (bNode bAvg : ℤ → ℝ) (rHalf : ℤ → Fin 2 → ℝ)
    (hdt : 0 ≤ dt) (hdx : 0 < dx) (hcfl : (dt / dx) * αMax ≤ 1 / 4)
    (hSpeedAvg : ∀ j, svWaveSpeed g (uAvg j) ≤ αMax)
    (hSpeedNode : ∀ j, svWaveSpeed g (uNode j) ≤ αMax)
    (hhAvg : ∀ j, 0 ≤ uAvg j 0) (hhNode : ∀ j, 0 ≤ uNode j 0) :
    let αInt := fun k ↦ max (svWaveSpeed g (uAvg (k - 1))) (svWaveSpeed g (uAvg k))
    let αSubL := fun k ↦ max (svWaveSpeed g (uAvg (k - 1))) (svWaveSpeed g (uNode k))
    let αSubR := fun k ↦ max (svWaveSpeed g (uNode k)) (svWaveSpeed g (uAvg k))
    (∀ j, 0 ≤ cellAvgEulerStep dt dx (uAvg j) (svLowFluxLeft g n dx αInt uAvg bAvg rHalf j)
        (svLowFluxRight g n dx αInt uAvg bAvg rHalf j) 0) ∧
      (∀ j, 0 ≤ nodeEulerStep dt (uNode j) (svLowResRight g n dx αSubL uNode uAvg bNode bAvg j)
        (svLowResLeft g n dx αSubR uNode uAvg bNode bAvg j) 0) := by
  have bI := llf_vel_and_max (abs_svVelocity_le_svWaveSpeed g) (fun k ↦ hSpeedAvg (k - 1)) hSpeedAvg
  have bL := llf_vel_and_max (abs_svVelocity_le_svWaveSpeed g) (fun k ↦ hSpeedAvg (k - 1))
    hSpeedNode
  have bR := llf_vel_and_max (abs_svVelocity_le_svWaveSpeed g) hSpeedNode hSpeedAvg
  exact svFirstOrder_positivity_preserving g n dt dx αMax _ _ _ uNode uAvg bNode bAvg rHalf
    hdt hdx hcfl bI.2.1 bI.1 bI.2.2 bL.2.1 bL.1 bR.1 bR.2.1 bL.2.2 bR.2.2 hhAvg hhNode
section RSWPositivity
variable (g x₀ dt dx αMax : ℝ) (fCor : ℝ → ℝ) (αInt αSubL αSubR : ℤ → ℝ)
  (uNode uAvg : ℤ → Fin 3 → ℝ) (bNode bAvg : ℤ → ℝ) (rHalf : ℤ → Fin 3 → ℝ)
  (hdt : 0 ≤ dt) (hdx : 0 < dx) (hcfl : (dt / dx) * αMax ≤ 1 / 4)
  (hIntR : ∀ j, |rswVelocityU (uAvg j)| ≤ αInt j)
  (hIntL : ∀ j, |rswVelocityU (uAvg (j - 1))| ≤ αInt j) (hIntMax : ∀ j, αInt j ≤ αMax)
  (hSubLN : ∀ j, |rswVelocityU (uNode j)| ≤ αSubL j)
  (hSubLA : ∀ j, |rswVelocityU (uAvg (j - 1))| ≤ αSubL j)
  (hSubRN : ∀ j, |rswVelocityU (uNode j)| ≤ αSubR j)
  (hSubRA : ∀ j, |rswVelocityU (uAvg j)| ≤ αSubR j)
  (hSubLMax : ∀ j, αSubL j ≤ αMax) (hSubRMax : ∀ j, αSubR j ≤ αMax)
  (hhAvg : ∀ j, 0 ≤ uAvg j 0) (hhNode : ∀ j, 0 ≤ uNode j 0)
include hdt hdx hcfl hIntR hIntL hIntMax hSubLN hSubLA hSubRN hSubRA hSubLMax hSubRMax hhAvg hhNode
/-- Blended high-order positivity preservation for the 3-component rotating shallow water PAMPA
scheme under $(\Delta t / \Delta x)\,\alpha_{\max} \le 1/4$ and damping multipliers in $[0, 1]$. -/
theorem rswBlended_positivity_preserving (θOEFlux θOEResR θOEResL : ℤ → ℝ)
    (gHigh phiHighR phiHighL : ℤ → Fin 3 → ℝ) (hOEFlux : ∀ j, θOEFlux j ∈ Set.Icc (0 : ℝ) 1)
    (hOEResR : ∀ j, θOEResR j ∈ Set.Icc (0 : ℝ) 1)
    (hOEResL : ∀ j, θOEResL j ∈ Set.Icc (0 : ℝ) 1) :
    let hAvg := fun k ↦ uAvg k 0
    (∀ j, 0 ≤ cellAvgEulerStep dt dx (uAvg j)
        (blendedFluxPP (θOEFlux j) (αInt j) (hInterfacePlus hAvg bAvg j)
          (hInterfaceMinus hAvg bAvg j) (rswVelocityU (uAvg j)) (rswVelocityU (uAvg (j - 1)))
          (rswLowFluxLeft g x₀ dx fCor αInt uAvg bAvg rHalf j) (gHigh j))
        (blendedFluxPP (θOEFlux (j + 1)) (αInt (j + 1)) (hInterfacePlus hAvg bAvg (j + 1))
          (hInterfaceMinus hAvg bAvg (j + 1)) (rswVelocityU (uAvg (j + 1))) (rswVelocityU (uAvg j))
          (rswLowFluxRight g x₀ dx fCor αInt uAvg bAvg rHalf j) (gHigh (j + 1))) 0) ∧
      (∀ j, 0 ≤ nodeEulerStep dt (uNode j)
        (blendedResRightPP dx (θOEResR j) (αSubL j) (hSubcellLeftMinus bNode hAvg bAvg j)
          (rswVelocityU (uAvg (j - 1)))
          (rswLowResRight g x₀ dx fCor αSubL uNode uAvg bNode bAvg j) (phiHighR j))
        (blendedResLeftPP dx (θOEResL j) (αSubR j) (hSubcellRightPlus bNode hAvg bAvg j)
          (rswVelocityU (uAvg j)) (rswLowResLeft g x₀ dx fCor αSubR uNode uAvg bNode bAvg j)
          (phiHighL j)) 0) := by
  intro hAvg; refine ⟨fun j ↦ ?_, fun j ↦ ?_⟩
  · refine (blended_cellAvg_nonneg
      (gHigh j 0 - rswLowFluxLeft g x₀ dx fCor αInt uAvg bAvg rHalf j 0)
      (gHigh (j + 1) 0 - rswLowFluxRight g x₀ dx fCor αInt uAvg bAvg rHalf j 0) hdt hdx hcfl
      ⟨⟨hIntR j, hIntL j⟩, ⟨hIntR (j + 1), vel_shift (v := fun k ↦ rswVelocityU (uAvg k)) hIntL j⟩,
        hIntMax j, hIntMax (j + 1)⟩ ⟨hInterfacePlus_bounds hAvg bAvg j (hhAvg j),
        (hInterfaceMinus_bounds hAvg bAvg j (hhAvg (j - 1))).1,
        (hInterfacePlus_bounds hAvg bAvg (j + 1) (hhAvg (j + 1))).1,
        depth_shift (hA := hAvg) (fun k ↦ hInterfaceMinus_bounds hAvg bAvg k (hhAvg (k - 1))) j⟩
      (hOEFlux j) (hOEFlux (j + 1))).trans_eq ?_
    have hlow := rswCellAvgEulerStep_low_zero g x₀ dt dx fCor αInt uAvg bAvg rHalf j
    simp only [cellAvgEulerStep_apply, blendedFluxPP_apply, blendedValue_apply, Pi.sub_apply,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hlow ⊢; linarith
  · refine (blended_node_nonneg
      (phiHighR j 0 - rswLowResRight g x₀ dx fCor αSubL uNode uAvg bNode bAvg j 0)
      (phiHighL j 0 - rswLowResLeft g x₀ dx fCor αSubR uNode uAvg bNode bAvg j 0) hdt hdx hcfl
      ⟨⟨hSubLN j, hSubLA j⟩, ⟨hSubRN j, hSubRA j⟩, hSubLMax j, hSubRMax j⟩
      ⟨hSubcellLeftPlus_bounds (fun k ↦ uNode k 0) bNode bAvg j (hhNode j),
        (hSubcellRightMinus_bounds (fun k ↦ uNode k 0) bNode bAvg j (hhNode j)).2,
        (hSubcellLeftMinus_bounds bNode hAvg bAvg j (hhAvg (j - 1))).1,
        (hSubcellRightPlus_bounds bNode hAvg bAvg j (hhAvg j)).1⟩
      (hOEResR j) (hOEResL j)).trans_eq ?_
    have hlow := rswNodeEulerStep_low_zero g x₀ dt dx fCor αSubL αSubR uNode uAvg bNode bAvg j
    simp only [nodeEulerStep_apply, blendedResRightPP_apply, blendedResLeftPP_apply,
      blendedValue_apply, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hlow ⊢
    linarith
/-- Positivity-preserving property of the first-order hydrostatic rotating shallow water scheme
under $(\Delta t / \Delta x)\,\alpha_{\max} \le 1/4$. -/
theorem rswFirstOrder_positivity_preserving : (∀ j, 0 ≤ cellAvgEulerStep dt dx (uAvg j)
        (rswLowFluxLeft g x₀ dx fCor αInt uAvg bAvg rHalf j)
        (rswLowFluxRight g x₀ dx fCor αInt uAvg bAvg rHalf j) 0) ∧
      (∀ j, 0 ≤ nodeEulerStep dt (uNode j)
        (rswLowResRight g x₀ dx fCor αSubL uNode uAvg bNode bAvg j)
        (rswLowResLeft g x₀ dx fCor αSubR uNode uAvg bNode bAvg j) 0) := by
  have hb := rswBlended_positivity_preserving g x₀ dt dx αMax fCor αInt αSubL αSubR uNode uAvg
    bNode bAvg rHalf hdt hdx hcfl hIntR hIntL hIntMax hSubLN hSubLA hSubRN hSubRA hSubLMax
    hSubRMax hhAvg hhNode 0 0 0 0 0 0 (fun _ ↦ ⟨le_rfl, zero_le_one⟩)
    (fun _ ↦ ⟨le_rfl, zero_le_one⟩) (fun _ ↦ ⟨le_rfl, zero_le_one⟩)
  refine ⟨fun j ↦ ?_, fun j ↦ ?_⟩
  · have hj := hb.1 j; dsimp only [Pi.zero_apply] at hj
    rwa [blendedFluxPP_zero (hInterfacePlus_bounds _ bAvg j (hhAvg j)).1
      (hInterfaceMinus_bounds _ bAvg j (hhAvg (j - 1))).1 (hIntR j) (hIntL j),
      blendedFluxPP_zero (hInterfacePlus_bounds _ bAvg (j + 1) (hhAvg (j + 1))).1
      (depth_shift (hA := fun k ↦ uAvg k 0)
        (fun k ↦ hInterfaceMinus_bounds _ bAvg k (hhAvg (k - 1))) j).1
      (hIntR (j + 1)) (vel_shift (v := fun k ↦ rswVelocityU (uAvg k)) hIntL j)] at hj
  · have hj := hb.2 j; dsimp only [Pi.zero_apply] at hj
    rwa [blendedResRightPP_zero dx (hSubcellLeftMinus_bounds bNode _ bAvg j (hhAvg (j - 1))).1
      (hSubLA j), blendedResLeftPP_zero dx
      (hSubcellRightPlus_bounds bNode _ bAvg j (hhAvg j)).1 (hSubRA j)] at hj
end RSWPositivity
/-- Canonical local Lax–Friedrichs specialization of first-order rotating shallow water
positivity. -/
theorem rswFirstOrder_llf_positivity_preserving (g x₀ dt dx αMax : ℝ) (fCor : ℝ → ℝ)
    (uNode uAvg : ℤ → Fin 3 → ℝ) (bNode bAvg : ℤ → ℝ) (rHalf : ℤ → Fin 3 → ℝ)
    (hdt : 0 ≤ dt) (hdx : 0 < dx) (hcfl : (dt / dx) * αMax ≤ 1 / 4)
    (hSpeedAvg : ∀ j, rswWaveSpeed g (uAvg j) ≤ αMax)
    (hSpeedNode : ∀ j, rswWaveSpeed g (uNode j) ≤ αMax)
    (hhAvg : ∀ j, 0 ≤ uAvg j 0) (hhNode : ∀ j, 0 ≤ uNode j 0) :
    let αInt := fun k ↦ max (rswWaveSpeed g (uAvg (k - 1))) (rswWaveSpeed g (uAvg k))
    let αSubL := fun k ↦ max (rswWaveSpeed g (uAvg (k - 1))) (rswWaveSpeed g (uNode k))
    let αSubR := fun k ↦ max (rswWaveSpeed g (uNode k)) (rswWaveSpeed g (uAvg k))
    (∀ j, 0 ≤ cellAvgEulerStep dt dx (uAvg j)
        (rswLowFluxLeft g x₀ dx fCor αInt uAvg bAvg rHalf j)
        (rswLowFluxRight g x₀ dx fCor αInt uAvg bAvg rHalf j) 0) ∧
      (∀ j, 0 ≤ nodeEulerStep dt (uNode j)
        (rswLowResRight g x₀ dx fCor αSubL uNode uAvg bNode bAvg j)
        (rswLowResLeft g x₀ dx fCor αSubR uNode uAvg bNode bAvg j) 0) := by
  have bI := llf_vel_and_max (abs_rswVelocityU_le_rswWaveSpeed g) (fun k ↦ hSpeedAvg (k - 1))
    hSpeedAvg
  have bL := llf_vel_and_max (abs_rswVelocityU_le_rswWaveSpeed g) (fun k ↦ hSpeedAvg (k - 1))
    hSpeedNode
  have bR := llf_vel_and_max (abs_rswVelocityU_le_rswWaveSpeed g) hSpeedNode hSpeedAvg
  exact rswFirstOrder_positivity_preserving g x₀ dt dx αMax fCor _ _ _ uNode uAvg bNode bAvg
    rHalf hdt hdx hcfl bI.2.1 bI.1 bI.2.2 bL.2.1 bL.1 bR.1 bR.2.1 bL.2.2 bR.2.2 hhAvg hhNode

/-! ### 4. Strong Stability Preserving Third-Order Runge–Kutta Time Integration -/

/-- Joint water-depth non-negativity $\bar{h}_{j+1/2} \ge 0$ and $h_j \ge 0$ on `(uAvg, uNode)`. -/
def IsHeightNonneg {m : ℕ} [NeZero m] (u : (ℤ → Fin m → ℝ) × (ℤ → Fin m → ℝ)) : Prop :=
  (∀ j, 0 ≤ u.1 j 0) ∧ (∀ j, 0 ≤ u.2 j 0)
@[simp] theorem isHeightNonneg_iff {m : ℕ} [NeZero m]
    {u : (ℤ → Fin m → ℝ) × (ℤ → Fin m → ℝ)} :
    IsHeightNonneg u ↔ (∀ j, 0 ≤ u.1 j 0) ∧ (∀ j, 0 ≤ u.2 j 0) := by rfl
private lemma IsHeightNonneg.linear_comb {m : ℕ} [NeZero m]
    {u v : (ℤ → Fin m → ℝ) × (ℤ → Fin m → ℝ)} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hu : IsHeightNonneg u) (hv : IsHeightNonneg v) : IsHeightNonneg (a • u + b • v) :=
  ⟨fun j ↦ add_nonneg (mul_nonneg ha (hu.1 j)) (mul_nonneg hb (hv.1 j)),
   fun j ↦ add_nonneg (mul_nonneg ha (hu.2 j)) (mul_nonneg hb (hv.2 j))⟩
/-- Second internal stage $\mathbf{u}^{(2)} = \frac{3}{4}\mathbf{u}^0 + \frac{1}{4}
\mathcal{E}(\mathcal{E}(\mathbf{u}^0))$ of the 3-stage 3rd-order Shu–Osher SSP-RK3 scheme. -/
noncomputable def sspRK3Stage2 {V : Type*} [AddCommGroup V] [Module ℝ V] (step : V → V) (u₀ : V) :
    V := (3 / 4 : ℝ) • u₀ + (1 / 4 : ℝ) • step (step u₀)
@[simp] theorem sspRK3Stage2_apply {V : Type*} [AddCommGroup V] [Module ℝ V]
    (step : V → V) (u₀ : V) :
    sspRK3Stage2 step u₀ = (3 / 4 : ℝ) • u₀ + (1 / 4 : ℝ) • step (step u₀) := by rfl
/-- Full step $\mathbf{u}^{n+1} = \frac{1}{3}\mathbf{u}^0 + \frac{2}{3}
\mathcal{E}(\mathbf{u}^{(2)})$ of the 3-stage 3rd-order Shu–Osher SSP-RK3 scheme. -/
noncomputable def sspRK3Step {V : Type*} [AddCommGroup V] [Module ℝ V] (step : V → V) (u₀ : V) :
    V := (1 / 3 : ℝ) • u₀ + (2 / 3 : ℝ) • step (sspRK3Stage2 step u₀)
@[simp] theorem sspRK3Step_apply {V : Type*} [AddCommGroup V] [Module ℝ V]
    (step : V → V) (u₀ : V) :
    sspRK3Step step u₀ = (1 / 3 : ℝ) • u₀ + (2 / 3 : ℝ) • step (sspRK3Stage2 step u₀) := by rfl
/-- Equivalence between explicit SSP-RK3 stages on `forwardEulerStep L dt` and
`shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta`. -/
theorem shuOsherStages_rk3_forwardEuler {V : Type*} [AddCommGroup V] [Module ℝ V]
    (L : V → V) (dt : ℝ) (u₀ : V) :
    shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta L dt u₀ 1 = forwardEulerStep L dt u₀ ∧
      shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta L dt u₀ 2 =
        sspRK3Stage2 (forwardEulerStep L dt) u₀ ∧
      shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta L dt u₀ 3 =
        sspRK3Step (forwardEulerStep L dt) u₀ := by
  have hs1 : shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta L dt u₀ 1 =
      forwardEulerStep L dt u₀ := by
    rw [shuOsherStages_succ (i := 0), Fin.sum_univ_one, Fin.val_zero, shuOsherStages_zero,
      (by rfl : shuOsherRK3Alpha 1 0 = 1), (by rfl : shuOsherRK3Beta 1 0 = 1),
      forwardEulerStep_apply]; module
  have hs2 : shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta L dt u₀ 2 =
      sspRK3Stage2 (forwardEulerStep L dt) u₀ := by
    rw [shuOsherStages_succ (i := 1), Fin.sum_univ_two, Fin.val_zero, Fin.val_one,
      shuOsherStages_zero, hs1, (by rfl : shuOsherRK3Alpha 2 0 = 3 / 4),
      (by rfl : shuOsherRK3Alpha 2 1 = 1 / 4), (by rfl : shuOsherRK3Beta 2 0 = 0),
      (by rfl : shuOsherRK3Beta 2 1 = 1 / 4), sspRK3Stage2_apply,
      forwardEulerStep_apply L dt (forwardEulerStep L dt u₀)]; module
  refine ⟨hs1, hs2, ?_⟩
  rw [shuOsherStages_succ (i := 2), Fin.sum_univ_three, Fin.val_zero, Fin.val_one, Fin.val_two,
    shuOsherStages_zero, hs1, hs2, (by rfl : shuOsherRK3Alpha 3 0 = 1 / 3),
    (by rfl : shuOsherRK3Alpha 3 1 = 0), (by rfl : shuOsherRK3Alpha 3 2 = 2 / 3),
    (by rfl : shuOsherRK3Beta 3 0 = 0), (by rfl : shuOsherRK3Beta 3 1 = 0),
    (by rfl : shuOsherRK3Beta 3 2 = 2 / 3), sspRK3Step_apply,
    forwardEulerStep_apply L dt (sspRK3Stage2 (forwardEulerStep L dt) u₀)]; module
/-- Realization of SSP-RK3 stages for an arbitrary one-step operator `step` via `shuOsherStages`. -/
theorem shuOsherStages_rk3_of_step {V : Type*} [AddCommGroup V] [Module ℝ V]
    (step : V → V) (u₀ : V) :
    shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta (fun u ↦ step u - u) 1 u₀ 1 = step u₀ ∧
      shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta (fun u ↦ step u - u) 1 u₀ 2 =
        sspRK3Stage2 step u₀ ∧
      shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta (fun u ↦ step u - u) 1 u₀ 3 =
        sspRK3Step step u₀ := by
  have hfe : forwardEulerStep (fun u ↦ step u - u) 1 = step := by
    ext u; rw [forwardEulerStep_apply, one_smul, add_sub_cancel]
  simpa only [hfe] using shuOsherStages_rk3_forwardEuler (fun u ↦ step u - u) 1 u₀
/-- If a one-step PAMPA operator `step` preserves `IsHeightNonneg`, then all stages `0 ≤ i ≤ 3`
of the 3-stage 3rd-order Shu–Osher SSP-RK3 scheme preserve `IsHeightNonneg`. -/
theorem sspRK3_stages_positivity {m : ℕ} [NeZero m]
    {step : (ℤ → Fin m → ℝ) × (ℤ → Fin m → ℝ) → (ℤ → Fin m → ℝ) × (ℤ → Fin m → ℝ)}
    (hstep : ∀ u, IsHeightNonneg u → IsHeightNonneg (step u))
    {u₀ : (ℤ → Fin m → ℝ) × (ℤ → Fin m → ℝ)} (hu₀ : IsHeightNonneg u₀) :
    IsHeightNonneg (step u₀) ∧ IsHeightNonneg (sspRK3Stage2 step u₀) ∧
      IsHeightNonneg (sspRK3Step step u₀) ∧ ∀ i ≤ 3, IsHeightNonneg
        (shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta (fun u ↦ step u - u) 1 u₀ i) := by
  have h1 : IsHeightNonneg (step u₀) := hstep u₀ hu₀
  have h2 : IsHeightNonneg (sspRK3Stage2 step u₀) :=
    IsHeightNonneg.linear_comb (by positivity) (by positivity) hu₀ (hstep _ h1)
  have h3 : IsHeightNonneg (sspRK3Step step u₀) :=
    IsHeightNonneg.linear_comb (by positivity) (by positivity) hu₀ (hstep _ h2)
  obtain ⟨hs1, hs2, hs3⟩ := shuOsherStages_rk3_of_step step u₀
  refine ⟨h1, h2, h3, fun i hi ↦ ?_⟩
  interval_cases i <;> simp only [shuOsherStages_zero, hs1, hs2, hs3] <;> assumption
/-- Inductive positivity preservation of the 3-stage 3rd-order Shu–Osher SSP-RK3 time integrator
across an arbitrary number $N \in \mathbb{N}$ of time steps. -/
theorem sspRK3_iterate_positivity {m : ℕ} [NeZero m]
    {step : (ℤ → Fin m → ℝ) × (ℤ → Fin m → ℝ) → (ℤ → Fin m → ℝ) × (ℤ → Fin m → ℝ)}
    (hstep : ∀ u, IsHeightNonneg u → IsHeightNonneg (step u)) (N : ℕ)
    {u₀ : (ℤ → Fin m → ℝ) × (ℤ → Fin m → ℝ)} (hu₀ : IsHeightNonneg u₀) :
    IsHeightNonneg ((sspRK3Step step)^[N] u₀) := by
  induction N with
  | zero => exact hu₀
  | succ k ih => rw [Function.iterate_succ_apply']; exact (sspRK3_stages_positivity hstep ih).2.2.1

end Papers.arxiv_2510_26862
