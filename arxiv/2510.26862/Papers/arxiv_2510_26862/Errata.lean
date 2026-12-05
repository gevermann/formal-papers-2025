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

public import Papers.arxiv_2510_26862.WellBalanced
public import Papers.arxiv_2510_26862.LobattoConsistency

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.Module

/-!
# Statement Discrepancies and Intended-Domain Non-Vacuity Witnesses

Strictly wet shallow-water counterexamples documenting four statement discrepancies in
`arXiv:2510.26862v1`, paired with joint intended-domain non-vacuity witnesses for the repaired
positivity, SSP-RK3, and fourth-order collocation theorems under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2510.26862»`: `pampaLimitedCellMid`, `svBlendedLLFEulerMap`,
  `svPaperNodeEulerStep0`, `paperNodePPTheta_height_swap_neg_depth`,
  `paperNodePPTheta_missing_half_dx_neg_depth`, `svFirstOrder_inverted_lambda_neg_depth`,
  `svFirstOrder_omitted_subcell_speed_neg_depth`, `rswGeostrophic_blended_non_equilibrium`,
  `scLobattoIII_svStillWater_midpoint_clipping_non_equilibrium`,
  `svBlended_and_sspRK3_nonvacuity`, `rswBlended_nonvacuity`,
  `rsw_moving_coriolis_scLobattoIII_nonvacuity`.

## Source correspondence

- `Abgrall_Liu_Ricchiuto.tex` (`arXiv:2510.26862v1`): `\label{h_C}` (L675–682),
  `\label{theta_jh2}` (L904–905), Proposition 3.1 `\label{propa1}` and `\label{CFL}` (L1044),
  Remark 3.3 `\label{rmk1}` (L1231–1242), Proposition 3.6(1) `\label{prop2}` (L1327–1366),
  SSP-RK3 (L1376), and Proposition 2.1 `\label{pp:sc-lobattoIII}` (L518–522).

## Formalization notes

1. `\label{theta_jh2}` (L904–905) uses $h_{j-1/4}^+, h_{j+1/4}^-$ instead of $h_{j-1/4}^-,
   h_{j+1/4}^+$ and omits the $\Delta x / 2$ residual scaling; each allows negative nodal depths.
2. `\label{CFL}` (L1044) inverts $\lambda = \Delta x / \Delta t$ and omits sub-cell speeds
   $\alpha_{j\pm 1/4}$ from $\alpha = \max(\alpha_j, \alpha_{j+1/2})$.
3. `\label{rmk1}` (L1231–1242): constant $\mathbf{G}_k = \mathbf{G}_{k+1/2} = \mathbf{G}_{k+1}$
   gives $\theta^{\mathrm{OE}}_{\mathrm{eff}} = 1$, yet for non-constant geostrophic equilibria the
   low-order mass flux is non-zero, forcing `fluxPPTheta < 1` and a non-stationary blended update.
4. `\label{prop2}` (L1327–1366) & `\label{h_C}` (L675–682): the $10^{-13}$ floor in the midpoint
   positivity limiter perturbs strictly wet still-water states with $0 < \mathring{h}_{k+1/2} <
   10^{-13}$, yielding non-constant `gN` and a non-zero momentum RHS unless $\mathring{h}_{k+1/2}
   \ge \varepsilon_h$.
-/

public section

namespace Papers.arxiv_2510_26862

/-- Positivity-limited PAMPA cell-midpoint evaluation $\mathbf{u}_{j+1/2}$ on $\mathbb{Z}$. -/
noncomputable def pampaLimitedCellMid {m : ℕ} [NeZero m] (uNode uAvg : ℤ → Fin m → ℝ) (j : ℤ) :
    Fin m → ℝ :=
  pampaLimitedMidpoint (pampaMidpointEta (uAvg j 0)
    (pampaRawMidpoint (uNode j) (uAvg j) (uNode (j + 1)) 0) (pampaMidpointEps (uAvg j 0)))
    (uNode j) (uAvg j) (uNode (j + 1))

@[simp] theorem pampaLimitedCellMid_apply {m : ℕ} [NeZero m] (uNode uAvg : ℤ → Fin m → ℝ)
    (j : ℤ) : pampaLimitedCellMid uNode uAvg j = pampaLimitedMidpoint (pampaMidpointEta (uAvg j 0)
      (pampaRawMidpoint (uNode j) (uAvg j) (uNode (j + 1)) 0) (pampaMidpointEps (uAvg j 0)))
      (uNode j) (uAvg j) (uNode (j + 1)) := by rfl

/-- Repaired blended Saint–Venant forward-Euler map on `(uAvg, uNode)` with canonical local
Lax–Friedrichs interface and sub-cell wave speeds. -/
noncomputable def svBlendedLLFEulerMap (g n dt dx : ℝ) (bNode bAvg : ℤ → ℝ)
    (rHalf : ℤ → Fin 2 → ℝ) (θOE : ℤ → ℝ) (gHigh phiHighR phiHighL : ℤ → Fin 2 → ℝ)
    (u : (ℤ → Fin 2 → ℝ) × (ℤ → Fin 2 → ℝ)) : (ℤ → Fin 2 → ℝ) × (ℤ → Fin 2 → ℝ) :=
  let hAvg := fun k ↦ u.1 k 0
  let αInt := fun k ↦ max (svWaveSpeed g (u.1 (k - 1))) (svWaveSpeed g (u.1 k))
  let αSubL := fun k ↦ max (svWaveSpeed g (u.1 (k - 1))) (svWaveSpeed g (u.2 k))
  let αSubR := fun k ↦ max (svWaveSpeed g (u.2 k)) (svWaveSpeed g (u.1 k))
  (fun j ↦ cellAvgEulerStep dt dx (u.1 j)
      (blendedFluxPP (θOE j) (αInt j) (hInterfacePlus hAvg bAvg j) (hInterfaceMinus hAvg bAvg j)
        (svVelocity (u.1 j)) (svVelocity (u.1 (j - 1)))
        (svLowFluxLeft g n dx αInt u.1 bAvg rHalf j) (gHigh j))
      (blendedFluxPP (θOE (j + 1)) (αInt (j + 1)) (hInterfacePlus hAvg bAvg (j + 1))
        (hInterfaceMinus hAvg bAvg (j + 1)) (svVelocity (u.1 (j + 1))) (svVelocity (u.1 j))
        (svLowFluxRight g n dx αInt u.1 bAvg rHalf j) (gHigh (j + 1))),
   fun j ↦ nodeEulerStep dt (u.2 j)
      (blendedResRightPP dx (θOE j) (αSubL j) (hSubcellLeftMinus bNode hAvg bAvg j)
        (svVelocity (u.1 (j - 1))) (svLowResRight g n dx αSubL u.2 u.1 bNode bAvg j) (phiHighR j))
      (blendedResLeftPP dx (θOE j) (αSubR j) (hSubcellRightPlus bNode hAvg bAvg j)
        (svVelocity (u.1 j)) (svLowResLeft g n dx αSubR u.2 u.1 bNode bAvg j) (phiHighL j)))

@[simp] theorem svBlendedLLFEulerMap_zero_dt (g n dx : ℝ) (bNode bAvg : ℤ → ℝ)
    (rHalf : ℤ → Fin 2 → ℝ) (θOE : ℤ → ℝ) (gHigh phiHighR phiHighL : ℤ → Fin 2 → ℝ)
    (u : (ℤ → Fin 2 → ℝ) × (ℤ → Fin 2 → ℝ)) :
    svBlendedLLFEulerMap g n 0 dx bNode bAvg rHalf θOE gHigh phiHighR phiHighL u = u := by
  ext j i <;> simp [svBlendedLLFEulerMap, cellAvgEulerStep_apply, nodeEulerStep_apply]

/-- Nodal forward-Euler update at $j = 0$ on flat frictionless bathymetry ($B = 0, n = 0,
\mathbf{R} = 0$) using `paperNodePPThetaRight`/`paperNodePPThetaLeft`, canonical local
Lax–Friedrichs sub-cell speeds, `pampaLimitedCellMid`, and upwind biased FD residuals. -/
noncomputable def svPaperNodeEulerStep0 (g dt dx : ℝ) (uNode uAvg : ℤ → Fin 2 → ℝ) : Fin 2 → ℝ :=
  let αSubL := fun k ↦ max (svWaveSpeed g (uAvg (k - 1))) (svWaveSpeed g (uNode k))
  let αSubR := fun k ↦ max (svWaveSpeed g (uNode k)) (svWaveSpeed g (uAvg k))
  let gNode := fun k ↦ highGlobalFlux (svFlux g) (uNode k) 0
  let gHalf := fun k ↦ highGlobalFlux (svFlux g) (pampaLimitedCellMid uNode uAvg k) 0
  let pHR := highResRight (svSignMatrixPos g (uNode 0)) dx gNode gHalf 0
  let pHL := highResLeft (svSignMatrixNeg g (uNode 0)) dx gNode gHalf 0
  let pLR := svLowResRight g 0 dx αSubL uNode uAvg 0 0 0
  let pLL := svLowResLeft g 0 dx αSubR uNode uAvg 0 0 0
  nodeEulerStep dt (uNode 0)
    (blendedValue (paperNodePPThetaRight (αSubL 0) (hSubcellLeftPlus (fun k ↦ uNode k 0) 0 0 0)
      (svVelocity (uAvg (-1))) (pHR 0 - pLR 0)) pLR pHR)
    (blendedValue (paperNodePPThetaLeft (αSubR 0) (hSubcellRightMinus (fun k ↦ uNode k 0) 0 0 0)
      (svVelocity (uAvg 0)) (pHL 0 - pLL 0)) pLL pHL)

@[simp] theorem svPaperNodeEulerStep0_apply (g dt dx : ℝ) (uNode uAvg : ℤ → Fin 2 → ℝ) :
    svPaperNodeEulerStep0 g dt dx uNode uAvg =
      let αSubL := fun k ↦ max (svWaveSpeed g (uAvg (k - 1))) (svWaveSpeed g (uNode k))
      let αSubR := fun k ↦ max (svWaveSpeed g (uNode k)) (svWaveSpeed g (uAvg k))
      let gNode := fun k ↦ highGlobalFlux (svFlux g) (uNode k) 0
      let gHalf := fun k ↦ highGlobalFlux (svFlux g) (pampaLimitedCellMid uNode uAvg k) 0
      let pHR := highResRight (svSignMatrixPos g (uNode 0)) dx gNode gHalf 0
      let pHL := highResLeft (svSignMatrixNeg g (uNode 0)) dx gNode gHalf 0
      let pLR := svLowResRight g 0 dx αSubL uNode uAvg 0 0 0
      let pLL := svLowResLeft g 0 dx αSubR uNode uAvg 0 0 0
      nodeEulerStep dt (uNode 0)
        (blendedValue (paperNodePPThetaRight (αSubL 0) (hSubcellLeftPlus (fun k ↦ uNode k 0) 0 0 0)
          (svVelocity (uAvg (-1))) (pHR 0 - pLR 0)) pLR pHR)
        (blendedValue (paperNodePPThetaLeft (αSubR 0) (hSubcellRightMinus (fun k ↦ uNode k 0) 0 0 0)
          (svVelocity (uAvg 0)) (pHL 0 - pLL 0)) pLL pHL) := by rfl

private lemma sqrt_eq_of_sq {x r : ℝ} (hr : 0 ≤ r) (hx : x = r ^ 2) : Real.sqrt x = r := by
  rw [hx, Real.sqrt_sq hr]

private lemma svWaveSpeed_vec {g h q c : ℝ} (hh : 0 < h) (hc : Real.sqrt (g * h) = c) :
    svWaveSpeed g ![h, q] = |q / h| + c := by
  rw [svWaveSpeed_apply, svVelocity_apply]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, hh.ne', ↓reduceIte, max_eq_left hh.le, hc]

private lemma svHighRes_unit_rest {dx : ℝ} {gNode gHalf : ℤ → Fin 2 → ℝ} :
    highResRight (svSignMatrixPos (1 / 10000) ![1, 0]) dx gNode gHalf 0 0 =
      (1 / 2) * fdDerivLeftBiased dx gNode gHalf 0 0 + 50 * fdDerivLeftBiased dx gNode gHalf 0 1 ∧
    highResLeft (svSignMatrixNeg (1 / 10000) ![1, 0]) dx gNode gHalf 0 0 =
      (1 / 2) * fdDerivRightBiased dx gNode gHalf 0 0 -
        50 * fdDerivRightBiased dx gNode gHalf 0 1 := by
  have hsq : Real.sqrt ((1 / 10000 : ℝ) * 1) = 1 / 100 :=
    sqrt_eq_of_sq (by norm_num) (by norm_num)
  refine ⟨by rw [highResRight_apply]; simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two,
    Fin.isValue, svSignMatrixPos_apply, svSignMatrixWith_apply, svVelocity_apply, eigSignPos_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, hsq]; norm_num,
    by rw [highResLeft_apply]; simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue,
      svSignMatrixNeg_apply, svSignMatrixWith_apply, svVelocity_apply, eigSignNeg_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, hsq]; norm_num; ring⟩

private theorem svBlended_llf_pos (g n dt dx αMax : ℝ) {uNode uAvg : ℤ → Fin 2 → ℝ}
    {bNode bAvg : ℤ → ℝ} {rHalf gHigh phiHighR phiHighL : ℤ → Fin 2 → ℝ} {θOE : ℤ → ℝ}
    (hdt : 0 ≤ dt) (hdx : 0 < dx) (hcfl : (dt / dx) * αMax ≤ 1 / 4)
    (hwA : ∀ k, svWaveSpeed g (uAvg k) ≤ αMax) (hwN : ∀ k, svWaveSpeed g (uNode k) ≤ αMax)
    (hhA : ∀ k, 0 ≤ uAvg k 0) (hhN : ∀ k, 0 ≤ uNode k 0) (hOE : ∀ k, θOE k ∈ Set.Icc (0 : ℝ) 1) :
    IsHeightNonneg
      (svBlendedLLFEulerMap g n dt dx bNode bAvg rHalf θOE gHigh phiHighR phiHighL (uAvg, uNode)) :=
  let vA := fun k ↦ abs_svVelocity_le_svWaveSpeed g (uAvg k)
  let vN := fun k ↦ abs_svVelocity_le_svWaveSpeed g (uNode k)
  isHeightNonneg_iff.mpr (svBlended_positivity_preserving g n dt dx αMax _ _ _ uNode uAvg bNode
    bAvg rHalf hdt hdx hcfl (fun k ↦ (vA k).trans (le_max_right _ _))
    (fun k ↦ (vA (k - 1)).trans (le_max_left _ _)) (fun k ↦ max_le (hwA (k - 1)) (hwA k))
    (fun k ↦ (vN k).trans (le_max_right _ _)) (fun k ↦ (vA (k - 1)).trans (le_max_left _ _))
    (fun k ↦ (vN k).trans (le_max_left _ _)) (fun k ↦ (vA k).trans (le_max_right _ _))
    (fun k ↦ max_le (hwA (k - 1)) (hwN k)) (fun k ↦ max_le (hwN k) (hwA k))
    hhA hhN θOE θOE θOE gHigh phiHighR phiHighL hOE hOE hOE)

private lemma fluxPPTheta_at_rest {α hP hM c : ℝ} (hα : 0 < α) (hc : 0 < c) :
    fluxPPTheta α hP hM 0 0 (c * α) = min 1 (min (hP / (2 * c)) (hM / (2 * c))) := by
  rw [fluxPPTheta_apply, abs_of_pos (mul_pos hc hα)]; split_ifs with h0
  · linarith [mul_pos hc hα]
  · rw [show α * (hP / 2) * (1 - 0 / α) / (c * α) = hP / (2 * c) by
        field_simp [hα.ne', hc.ne']; ring,
      show α * (hM / 2) * (1 + 0 / α) / (c * α) = hM / (2 * c) by
        field_simp [hα.ne', hc.ne']; ring]

/-! ### 1. Discrepancy in Nodal Positivity Limiters (Height Swap and Residual Scaling) -/

/-- When $\Delta x = 2$ (so $\Delta x / 2 = 1$), a strictly wet Saint–Venant PAMPA configuration
satisfying $(\Delta t / \Delta x)\,\alpha_{\max} \le 1 / 4$ produces negative nodal depth under
`paperNodePPThetaRight`/`paperNodePPThetaLeft` due to swapping $h_{j-1/4}^-, h_{j+1/4}^+$ with
$h_{j-1/4}^+, h_{j+1/4}^-$, whereas `svBlendedLLFEulerMap` remains non-negative everywhere. -/
theorem paperNodePPTheta_height_swap_neg_depth :
    let g : ℝ := 1 / 10000; let dx : ℝ := 2; let dt : ℝ := 1 / 2; let αMax : ℝ := 1
    let ε₀ : ℝ := 10 ^ (-16 : ℤ)
    let uAvg : ℤ → Fin 2 → ℝ := fun k ↦
      if k < 0 then ![ε₀, 99 / 100 * ε₀] else ![ε₀, -(99 / 100) * ε₀]
    let uNode : ℤ → Fin 2 → ℝ := fun k ↦
      if k < 0 then ![1, 99 / 100] else if k = 0 then ![1, 0] else ![1, -(99 / 100)]
    let gNode := fun k ↦ highGlobalFlux (svFlux g) (uNode k) 0
    let gHalf := fun k ↦ highGlobalFlux (svFlux g) (pampaLimitedCellMid uNode uAvg k) 0
    let phiHighR := fun k ↦ highResRight (svSignMatrixPos g (uNode k)) dx gNode gHalf k
    let phiHighL := fun k ↦ highResLeft (svSignMatrixNeg g (uNode k)) dx gNode gHalf k
    0 < dt ∧ 0 < dx ∧ (dt / dx) * αMax ≤ 1 / 4 ∧ (∀ k, 0 < uAvg k 0 ∧ 0 < uNode k 0) ∧
      (∀ k, svWaveSpeed g (uAvg k) ≤ αMax ∧ svWaveSpeed g (uNode k) ≤ αMax) ∧
      svPaperNodeEulerStep0 g dt dx uNode uAvg 0 < 0 ∧
      IsHeightNonneg (svBlendedLLFEulerMap g 0 dt dx 0 0 0 (fun _ ↦ 1) gNode phiHighR phiHighL
        (uAvg, uNode)) := by
  intro g dx dt αMax ε₀ uAvg uNode gNode gHalf phiHighR phiHighL
  have hsq1 : Real.sqrt (g * 1) = 1 / 100 := sqrt_eq_of_sq (by norm_num) (by norm_num [g])
  have hsqε : Real.sqrt (g * ε₀) = 10 ^ (-10 : ℤ) :=
    sqrt_eq_of_sq (by norm_num) (by norm_num [g, ε₀])
  have hwAvg (k : ℤ) : svWaveSpeed g (uAvg k) = 99 / 100 + 10 ^ (-10 : ℤ) := by
    simp only [uAvg]; split_ifs <;>
      rw [svWaveSpeed_vec (by norm_num [ε₀]) hsqε] <;> norm_num [ε₀]
  have hwNode0 : svWaveSpeed g (uNode 0) = 1 / 100 := by
    simp only [uNode, lt_irrefl, ↓reduceIte]; rw [svWaveSpeed_vec zero_lt_one hsq1]; norm_num
  have hwNode (k : ℤ) : svWaveSpeed g (uNode k) ≤ αMax := by
    simp only [uNode]; split_ifs <;> rw [svWaveSpeed_vec zero_lt_one hsq1] <;> norm_num [αMax]
  have hu0 (k : ℤ) : uNode k 0 = 1 ∧ uAvg k 0 = ε₀ :=
    ⟨by simp only [uNode]; split_ifs <;> rfl, by simp only [uAvg]; split_ifs <;> rfl⟩
  have huMid (k : ℤ) : pampaLimitedCellMid uNode uAvg k = uAvg k := by
    have hη : pampaMidpointEta (uAvg k 0) (pampaRawMidpoint (uNode k) (uAvg k) (uNode (k + 1)) 0)
        (pampaMidpointEps (uAvg k 0)) = 0 := by
      rw [pampaMidpointEta_apply, pampaRawMidpoint_apply, pampaMidpointEps_apply]
      simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, (hu0 _).1, (hu0 _).2]
      split_ifs <;> norm_num [ε₀] at *
    simp only [pampaLimitedCellMid_apply, hη, pampaLimitedMidpoint_apply, sub_zero, one_smul,
      zero_smul, add_zero]
  have huN0 : uNode 0 = ![1, 0] := by simp [uNode]
  obtain ⟨hpR, hpL⟩ := svHighRes_unit_rest (dx := dx) (gNode := gNode) (gHalf := gHalf)
  have hneg : svPaperNodeEulerStep0 g dt dx uNode uAvg 0 < 0 := by
    rw [svPaperNodeEulerStep0_apply]; change nodeEulerStep dt (uNode 0) _ _ 0 < 0
    rw [nodeEulerStep_apply]; simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      blendedValue_apply, svLowResRight_apply, svLowResLeft_apply, hwAvg, hwNode0]
    rw [show svSignMatrixPos g (uNode 0) = svSignMatrixPos (1 / 10000) ![1, 0] by rw [huN0],
      show svSignMatrixNeg g (uNode 0) = svSignMatrixNeg (1 / 10000) ![1, 0] by rw [huN0], hpR, hpL]
    simp only [paperNodePPThetaRight_apply, paperNodePPThetaLeft_apply, interfaceLLFFlux_apply,
      svSubcellLeftPlus_zero, svSubcellLeftMinus_zero, svSubcellRightPlus_zero,
      svSubcellRightMinus_zero, hSubcellLeftPlus_apply, bSubcellLeftPlus_apply,
      hSubcellLeftMinus_apply, bSubcellLeftMinus_apply, hSubcellRightPlus_apply,
      bSubcellRightPlus_apply, hSubcellRightMinus_apply, bSubcellRightMinus_apply,
      fdDerivLeftBiased_apply, fdDerivRightBiased_apply, gNode, gHalf, highGlobalFlux_apply, huMid,
      (hu0 _).1, (hu0 _).2, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul,
      zero_sub, svFlux_zero, svFlux_one, svVelocity_apply, uNode, uAvg, g, dx, dt, ε₀]; norm_num
  exact ⟨by norm_num [dt], by norm_num [dx], by norm_num [dt, dx, αMax],
    fun k ↦ ⟨by rw [(hu0 k).2]; norm_num [ε₀], by rw [(hu0 k).1]; norm_num⟩,
    fun k ↦ ⟨by rw [hwAvg k]; norm_num [αMax], hwNode k⟩, hneg,
    svBlended_llf_pos g 0 dt dx αMax (by norm_num [dt]) (by norm_num [dx])
      (by norm_num [dt, dx, αMax]) (fun k ↦ by rw [hwAvg k]; norm_num [αMax]) hwNode
      (fun k ↦ by rw [(hu0 k).2]; norm_num [ε₀]) (fun k ↦ by rw [(hu0 k).1]; norm_num)
      (fun _ ↦ ⟨zero_le_one, le_rfl⟩)⟩

/-- Even when all four sub-cell reconstructed heights at node $x_0$ equal $1$, omitting the
$\Delta x / 2$ residual scaling at $\Delta x = 4$ causes `svPaperNodeEulerStep0` to produce
negative nodal depth, while `svBlendedLLFEulerMap` remains non-negative everywhere. -/
theorem paperNodePPTheta_missing_half_dx_neg_depth :
    let g : ℝ := 1 / 10000; let dx : ℝ := 4; let dt : ℝ := 50 / 701; let αMax : ℝ := 701 / 50
    let uNode : ℤ → Fin 2 → ℝ := fun k ↦
      if k < 0 then ![4, 56] else if k = 0 then ![1, 0] else ![4, -56]
    let uAvg : ℤ → Fin 2 → ℝ := fun k ↦ if k < 0 then ![1, 10] else ![1, -10]
    let hNode := fun k ↦ uNode k 0; let hAvg := fun k ↦ uAvg k 0
    let gNode := fun k ↦ highGlobalFlux (svFlux g) (uNode k) 0
    let gHalf := fun k ↦ highGlobalFlux (svFlux g) (pampaLimitedCellMid uNode uAvg k) 0
    let phiHighR := fun k ↦ highResRight (svSignMatrixPos g (uNode k)) dx gNode gHalf k
    let phiHighL := fun k ↦ highResLeft (svSignMatrixNeg g (uNode k)) dx gNode gHalf k
    0 < dt ∧ 0 < dx ∧ (dt / dx) * αMax ≤ 1 / 4 ∧ (∀ k, 0 < uAvg k 0 ∧ 0 < uNode k 0) ∧
      (∀ k, svWaveSpeed g (uAvg k) ≤ αMax ∧ svWaveSpeed g (uNode k) ≤ αMax) ∧
      (hSubcellLeftPlus hNode 0 0 0 = 1 ∧ hSubcellLeftMinus 0 hAvg 0 0 = 1 ∧
        hSubcellRightMinus hNode 0 0 0 = 1 ∧ hSubcellRightPlus 0 hAvg 0 0 = 1) ∧
      svPaperNodeEulerStep0 g dt dx uNode uAvg 0 < 0 ∧
      IsHeightNonneg (svBlendedLLFEulerMap g 0 dt dx 0 0 0 (fun _ ↦ 1) gNode phiHighR phiHighL
        (uAvg, uNode)) := by
  intro g dx dt αMax uNode uAvg hNode hAvg gNode gHalf phiHighR phiHighL
  have hsq : Real.sqrt (g * 1) = 1 / 100 ∧ Real.sqrt (g * 4) = 1 / 50 :=
    ⟨sqrt_eq_of_sq (by norm_num) (by norm_num [g]), sqrt_eq_of_sq (by norm_num) (by norm_num [g])⟩
  have hwAvg (k : ℤ) : svWaveSpeed g (uAvg k) = 1001 / 100 := by
    simp only [uAvg]; split_ifs <;> rw [svWaveSpeed_vec zero_lt_one hsq.1] <;> norm_num
  have hwNode0 : svWaveSpeed g (uNode 0) = 1 / 100 := by
    simp only [uNode, lt_irrefl, ↓reduceIte]; rw [svWaveSpeed_vec zero_lt_one hsq.1]; norm_num
  have hwNode (k : ℤ) : svWaveSpeed g (uNode k) ≤ αMax := by
    simp only [uNode]; split_ifs
    · rw [svWaveSpeed_vec (by norm_num) hsq.2]; norm_num [αMax]
    · rw [svWaveSpeed_vec zero_lt_one hsq.1]; norm_num [αMax]
    · rw [svWaveSpeed_vec (by norm_num) hsq.2]; norm_num [αMax]
  have huAvg0 (k : ℤ) : uAvg k 0 = 1 := by simp only [uAvg]; split_ifs <;> rfl
  have huMid : pampaLimitedCellMid uNode uAvg (-1) = ![1 / 4, 1] ∧
      pampaLimitedCellMid uNode uAvg 0 = ![1 / 4, -1] := by
    refine ⟨?_, ?_⟩ <;> (ext i; fin_cases i <;> simp only [pampaLimitedCellMid_apply,
      pampaLimitedMidpoint_apply, pampaMidpointEta_apply, pampaRawMidpoint_apply,
      pampaMidpointEps_apply, uNode, uAvg, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one] <;> norm_num)
  have hsub1 : hSubcellLeftPlus hNode 0 0 0 = 1 ∧ hSubcellLeftMinus 0 hAvg 0 0 = 1 ∧
      hSubcellRightMinus hNode 0 0 0 = 1 ∧ hSubcellRightPlus 0 hAvg 0 0 = 1 := by
    simp only [hSubcellLeftPlus_apply, bSubcellLeftPlus_apply, hSubcellLeftMinus_apply,
      bSubcellLeftMinus_apply, hSubcellRightMinus_apply, bSubcellRightMinus_apply,
      hSubcellRightPlus_apply, bSubcellRightPlus_apply, hNode, hAvg, uNode, huAvg0,
      Pi.zero_apply]; norm_num
  have huN0 : uNode 0 = ![1, 0] := by simp [uNode]
  obtain ⟨hpR, hpL⟩ := svHighRes_unit_rest (dx := dx) (gNode := gNode) (gHalf := gHalf)
  have hneg : svPaperNodeEulerStep0 g dt dx uNode uAvg 0 < 0 := by
    rw [svPaperNodeEulerStep0_apply]; change nodeEulerStep dt (uNode 0) _ _ 0 < 0
    rw [nodeEulerStep_apply]; simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      blendedValue_apply, svLowResRight_apply, svLowResLeft_apply, hwAvg, hwNode0]
    rw [show svSignMatrixPos g (uNode 0) = svSignMatrixPos (1 / 10000) ![1, 0] by rw [huN0],
      show svSignMatrixNeg g (uNode 0) = svSignMatrixNeg (1 / 10000) ![1, 0] by rw [huN0], hpR, hpL]
    simp only [paperNodePPThetaRight_apply, paperNodePPThetaLeft_apply, interfaceLLFFlux_apply,
      svSubcellLeftPlus_zero, svSubcellLeftMinus_zero, svSubcellRightPlus_zero,
      svSubcellRightMinus_zero, hSubcellLeftPlus_apply, bSubcellLeftPlus_apply,
      hSubcellLeftMinus_apply, bSubcellLeftMinus_apply, hSubcellRightPlus_apply,
      bSubcellRightPlus_apply, hSubcellRightMinus_apply, bSubcellRightMinus_apply,
      fdDerivLeftBiased_apply, fdDerivRightBiased_apply, gNode, gHalf, highGlobalFlux_apply,
      huMid.1, huMid.2, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul,
      zero_sub, svFlux_zero, svFlux_one, svVelocity_apply, uNode, uAvg, g, dx, dt]; norm_num
  have hhNode (k : ℤ) : 0 < uNode k 0 := by simp only [uNode]; split_ifs <;> norm_num
  exact ⟨by norm_num [dt], by norm_num [dx], by norm_num [dt, dx, αMax],
    fun k ↦ ⟨by rw [huAvg0 k]; norm_num, hhNode k⟩,
    fun k ↦ ⟨by rw [hwAvg k]; norm_num [αMax], hwNode k⟩, hsub1, hneg,
    svBlended_llf_pos g 0 dt dx αMax (by norm_num [dt]) (by norm_num [dx])
      (by norm_num [dt, dx, αMax]) (fun k ↦ by rw [hwAvg k]; norm_num [αMax]) hwNode
      (fun k ↦ by rw [huAvg0 k]; norm_num) (fun k ↦ (hhNode k).le) (fun _ ↦ ⟨zero_le_one, le_rfl⟩)⟩

/-! ### 2. Discrepancy in the CFL Ratio and Sub-Cell Wave-Speed Definition -/

/-- Under the inverted mesh ratio $\lambda = \Delta x / \Delta t$ satisfying
$(\Delta x / \Delta t)\,\alpha_{\max} \le 1 / 4$, a strictly wet Saint–Venant state yields strictly
negative cell-average and nodal water depths in one first-order forward-Euler step. -/
theorem svFirstOrder_inverted_lambda_neg_depth :
    let uAvg : ℤ → Fin 2 → ℝ := fun k ↦ if k < 0 then ![1, -1] else ![1, 1]
    let uNode : ℤ → Fin 2 → ℝ := fun _ ↦ ![1, 0]
    let αInt := fun k ↦ max (svWaveSpeed 1 (uAvg (k - 1))) (svWaveSpeed 1 (uAvg k))
    let αSubL := fun k ↦ max (svWaveSpeed 1 (uAvg (k - 1))) (svWaveSpeed 1 (uNode k))
    let αSubR := fun k ↦ max (svWaveSpeed 1 (uNode k)) (svWaveSpeed 1 (uAvg k))
    (0 : ℝ) < 8 ∧ (0 : ℝ) < 1 ∧ ((1 : ℝ) / 8) * 2 ≤ 1 / 4 ∧ (∀ k, 0 < uAvg k 0 ∧ 0 < uNode k 0) ∧
      (∀ k, svWaveSpeed 1 (uAvg k) ≤ 2 ∧ svWaveSpeed 1 (uNode k) ≤ 2) ∧
      cellAvgEulerStep 8 1 (uAvg 0) (svLowFluxLeft 1 0 1 αInt uAvg 0 0 0)
        (svLowFluxRight 1 0 1 αInt uAvg 0 0 0) 0 < 0 ∧
      nodeEulerStep 8 (uNode 0) (svLowResRight 1 0 1 αSubL uNode uAvg 0 0 0)
        (svLowResLeft 1 0 1 αSubR uNode uAvg 0 0 0) 0 < 0 := by
  intro uAvg uNode αInt αSubL αSubR
  have hsq1 : Real.sqrt ((1 : ℝ) * 1) = 1 := sqrt_eq_of_sq zero_le_one (by norm_num)
  have hwAvg (k : ℤ) : svWaveSpeed 1 (uAvg k) = 2 := by
    simp only [uAvg]; split_ifs <;> rw [svWaveSpeed_vec zero_lt_one hsq1] <;> norm_num
  have hwNode (k : ℤ) : svWaveSpeed 1 (uNode k) = 1 := by
    simp only [uNode]; rw [svWaveSpeed_vec zero_lt_one hsq1]; norm_num
  refine ⟨by norm_num, by norm_num, by norm_num,
    fun k ↦ ⟨by simp only [uAvg]; split_ifs <;> norm_num, by simp [uNode]⟩,
    fun k ↦ ⟨(hwAvg k).le, by rw [hwNode k]; norm_num⟩, ?_, ?_⟩
  · rw [svCellAvgEulerStep_low_zero]; simp only [αInt, hwAvg]; simp only [hInterfacePlus_apply,
      bInterfacePlus_apply, hInterfaceMinus_apply, bInterfaceMinus_apply, svVelocity_apply, uAvg,
      Pi.zero_apply]; norm_num
  · rw [svNodeEulerStep_low_zero]; simp only [αSubL, αSubR, hwAvg, hwNode]
    simp only [hSubcellRightMinus_apply, bSubcellRightMinus_apply, hSubcellLeftPlus_apply,
      bSubcellLeftPlus_apply, hSubcellLeftMinus_apply, bSubcellLeftMinus_apply,
      hSubcellRightPlus_apply, bSubcellRightPlus_apply, svVelocity_apply, uNode, uAvg,
      Pi.zero_apply]; norm_num

/-- Omitting nodal/sub-cell wave speeds $\alpha_{j\pm 1/4}$ from $\max(\alpha_j, \alpha_{j+1/2})$
allows a strictly wet Saint–Venant PAMPA configuration satisfying $(\Delta t / \Delta x)\,
\max_k \max(\alpha_k, \alpha_{k+1/2}) \le 1 / 4$ to produce negative nodal water depth. -/
theorem svFirstOrder_omitted_subcell_speed_neg_depth :
    let uAvg : ℤ → Fin 2 → ℝ := fun _ ↦ ![4, 0]
    let uNode : ℤ → Fin 2 → ℝ := fun k ↦ if k % 2 = 0 then ![9, 90] else ![9, -90]
    let uMid := pampaLimitedCellMid uNode uAvg
    let αInt := fun k ↦ max (svWaveSpeed 1 (uAvg (k - 1))) (svWaveSpeed 1 (uAvg k))
    let αSubL := fun k ↦ max (svWaveSpeed 1 (uAvg (k - 1))) (svWaveSpeed 1 (uNode k))
    let αSubR := fun k ↦ max (svWaveSpeed 1 (uNode k)) (svWaveSpeed 1 (uAvg k))
    (0 : ℝ) < 1 / 8 ∧ (0 : ℝ) < 1 ∧ ((1 / 8 : ℝ) / 1) * 2 ≤ 1 / 4 ∧
      (∀ k, 0 < uAvg k 0 ∧ 0 < uNode k 0) ∧ (∀ k, max (αInt k) (svWaveSpeed 1 (uMid k)) ≤ 2) ∧
      nodeEulerStep (1 / 8) (uNode 0) (svLowResRight 1 0 1 αSubL uNode uAvg 0 0 0)
        (svLowResLeft 1 0 1 αSubR uNode uAvg 0 0 0) 0 < 0 := by
  intro uAvg uNode uMid αInt αSubL αSubR
  have hsq : Real.sqrt ((1 : ℝ) * 4) = 2 ∧ Real.sqrt ((1 : ℝ) * 9) = 3 :=
    ⟨sqrt_eq_of_sq (by norm_num) (by norm_num), sqrt_eq_of_sq (by norm_num) (by norm_num)⟩
  have hwAvg (k : ℤ) : svWaveSpeed 1 (uAvg k) = 2 := by
    simp only [uAvg]; rw [svWaveSpeed_vec (by norm_num) hsq.1]; norm_num
  have huMid (k : ℤ) : uMid k = ![3 / 2, 0] := by
    have hsum : uNode k + uNode (k + 1) = ![18, 0] := by
      ext i; fin_cases i <;>
        { simp only [uNode, Pi.add_apply]; split_ifs <;> first | omega | norm_num }
    ext i; fin_cases i <;> simp only [uMid, pampaLimitedCellMid_apply, pampaLimitedMidpoint_apply,
      pampaMidpointEta_apply, pampaRawMidpoint_apply, pampaMidpointEps_apply, hsum, uAvg,
      Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero,
      Matrix.cons_val_one] <;> norm_num
  have hwMid (k : ℤ) : svWaveSpeed 1 (uMid k) ≤ 2 := by
    rw [huMid k, svWaveSpeed_vec (by norm_num) rfl]; simp only [zero_div, abs_zero, zero_add,
      one_mul]; exact (Real.sqrt_le_sqrt (by norm_num : (3 / 2 : ℝ) ≤ 4)).trans_eq
      (sqrt_eq_of_sq (r := 2) (by norm_num) (by norm_num))
  have hwNode0 : svWaveSpeed 1 (uNode 0) = 13 := by
    simp only [uNode, Int.zero_emod, ↓reduceIte]; rw [svWaveSpeed_vec (by norm_num) hsq.2]; norm_num
  refine ⟨by norm_num, by norm_num, by norm_num,
    fun k ↦ ⟨by simp [uAvg], by simp only [uNode]; split_ifs <;> norm_num⟩,
    fun k ↦ max_le (max_le (hwAvg (k - 1)).le (hwAvg k).le) (hwMid k), ?_⟩
  rw [svNodeEulerStep_low_zero]; simp only [αSubL, αSubR, hwAvg, hwNode0]
  simp only [hSubcellRightMinus_apply, bSubcellRightMinus_apply, hSubcellLeftPlus_apply,
    bSubcellLeftPlus_apply, hSubcellLeftMinus_apply, bSubcellLeftMinus_apply,
    hSubcellRightPlus_apply, bSubcellRightPlus_apply, svVelocity_apply, uNode, Int.zero_emod,
    ↓reduceIte, uAvg, Pi.zero_apply]; norm_num

/-! ### 3. Discrepancy in Geostrophic Equilibrium Reduction under Monolithic Flux Limiting -/

/-- On a strictly wet non-constant geostrophic rotating shallow water configuration with exact
LobattoIIIA source primitives satisfying $\mathbf{G}_k = \mathbf{G}_{k+1/2} = \mathbf{G}_{k+1} =
(0, 1, 0)^\top$ everywhere on $\mathbb{Z}$, `effectiveThetaOE = 1` yet at $j = 0$ the low-order
mass flux is non-zero, forcing `fluxPPTheta = 3 / 11` and a negative blended cell mass rate. -/
theorem rswGeostrophic_blended_non_equilibrium {C domainLen dt : ℝ} {αCell σCell : ℤ → ℝ}
    {κ : ℕ} (hκ : 1 ≤ κ) :
    let uNode : ℤ → Fin 3 → ℝ := fun k ↦ if k ≤ 0 then ![1, 0, 0] else ![7, 0, 0]
    let uAvg : ℤ → Fin 3 → ℝ := fun k ↦
      if k < 0 then ![1, 0, 0] else if k = 0 then ![14 / 3, 0, 48] else ![7, 0, 0]
    let uMid := pampaLimitedCellMid uNode uAvg; let hAvg := fun k ↦ uAvg k 0
    let rNode := cumulativeIntSum (fun k ↦
      lobattoIIIACellFull (rswSource 2 0 (fun _ ↦ 1)) 0 1 (uNode k) (uMid k) (uNode (k + 1)) k) 0 0
    let rHalf := fun k ↦ rNode k +
      lobattoIIIACellHalf (rswSource 2 0 (fun _ ↦ 1)) 0 1 (uNode k) (uMid k) (uNode (k + 1)) k
    let gNode := fun k ↦ highGlobalFlux (rswFlux 2) (uNode k) (rNode k)
    let gHalf := fun k ↦ highGlobalFlux (rswFlux 2) (uMid k) (rHalf k)
    let αInt := fun k ↦ max (rswWaveSpeed 2 (uAvg (k - 1))) (rswWaveSpeed 2 (uAvg k))
    let gLowL0 := rswLowFluxLeft 2 0 1 (fun _ ↦ 1) αInt uAvg 0 rHalf 0
    let gHatL0 := blendedFluxPP 1 (αInt 0) (hInterfacePlus hAvg 0 0) (hInterfaceMinus hAvg 0 0)
      (rswVelocityU (uAvg 0)) (rswVelocityU (uAvg (-1))) gLowL0 (gNode 0)
    let gHatR0 := blendedFluxPP 1 (αInt 1) (hInterfacePlus hAvg 0 1) (hInterfaceMinus hAvg 0 1)
      (rswVelocityU (uAvg 1)) (rswVelocityU (uAvg 0))
      (rswLowFluxRight 2 0 1 (fun _ ↦ 1) αInt uAvg 0 rHalf 0) (gNode 1)
    (∀ k, 0 < uAvg k 0 ∧ 0 < uNode k 0 ∧ 0 < uMid k 0) ∧
      (∀ k, gNode k = ![0, 1, 0] ∧ gHalf k = ![0, 1, 0] ∧ gNode (k + 1) = ![0, 1, 0]) ∧
      (∀ k, effectiveThetaOE C κ
        (steadyIndicatorPhi 1 domainLen (gNode k 1) (gHalf k 1) (gNode (k + 1) 1))
        (αCell k) dt 1 (σCell k) = 1) ∧ gNode 0 0 - gLowL0 0 ≠ 0 ∧
      fluxPPTheta (αInt 0) (hInterfacePlus hAvg 0 0) (hInterfaceMinus hAvg 0 0)
        (rswVelocityU (uAvg 0)) (rswVelocityU (uAvg (-1))) (gNode 0 0 - gLowL0 0) = 3 / 11 ∧
      cellAvgSemiDiscreteRHS 1 gHatL0 gHatR0 0 < 0 := by
  intro uNode uAvg uMid hAvg rNode rHalf gNode gHalf αInt gLowL0 gHatL0 gHatR0
  have huMid (k : ℤ) :
      uMid k = if k < 0 then ![1, 0, 0] else if k = 0 then ![5, 0, 72] else ![7, 0, 0] := by
    ext i; fin_cases i <;>
      { simp only [uMid, pampaLimitedCellMid_apply, pampaLimitedMidpoint_apply,
          pampaMidpointEta_apply, pampaRawMidpoint_apply, pampaMidpointEps_apply, Pi.sub_apply,
          Pi.add_apply, Pi.smul_apply, smul_eq_mul, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
          Fin.isValue, uNode, uAvg]
        split_ifs <;> first | omega | norm_num [Matrix.cons_val_zero] at * }
  have hδ (k : ℤ) : lobattoIIIACellFull (rswSource 2 0 (fun _ ↦ 1)) 0 1
      (uNode k) (uMid k) (uNode (k + 1)) k = if k = 0 then ![0, 48, 0] else 0 := by
    ext i; fin_cases i <;>
      { simp only [lobattoIIIACellFull_apply, huMid, uNode, Pi.add_apply, Pi.smul_apply,
          smul_eq_mul, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, rswSource_zero,
          rswSource_one, rswSource_two]; split_ifs <;> first | omega | norm_num }
  have hrNode (k : ℤ) : rNode k = if k ≤ 0 then 0 else ![0, 48, 0] := by
    simp only [rNode, cumulativeIntSum_def, hδ, Finset.sum_ite_eq', Finset.mem_Ico, lt_irrefl,
      and_false, ↓reduceIte, sub_zero, zero_add, le_refl, true_and]
    split_ifs <;> first | rfl | omega
  have hgNode (k : ℤ) : gNode k = ![0, 1, 0] := by
    ext i; fin_cases i <;>
      { simp only [gNode, highGlobalFlux_apply, uNode, hrNode, Pi.sub_apply, Fin.zero_eta,
          Fin.mk_one, Fin.reduceFinMk, Fin.isValue, rswFlux_zero, rswFlux_one, rswFlux_two]
        split_ifs <;> first | omega | norm_num }
  have hgHalf (k : ℤ) : gHalf k = ![0, 1, 0] := by
    ext i; fin_cases i <;>
      { simp only [gHalf, rHalf, highGlobalFlux_apply, lobattoIIIACellHalf_apply, huMid, uNode,
          hrNode, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Fin.zero_eta, Fin.mk_one,
          Fin.reduceFinMk, Fin.isValue, rswFlux_zero, rswFlux_one, rswFlux_two, rswSource_zero,
          rswSource_one, rswSource_two]
        split_ifs <;> first | omega | norm_num [Matrix.cons_val_zero] at * }
  have hOE (k : ℤ) : effectiveThetaOE C κ
      (steadyIndicatorPhi 1 domainLen (gNode k 1) (gHalf k 1) (gNode (k + 1) 1))
      (αCell k) dt 1 (σCell k) = 1 := by
    rw [hgNode k, hgHalf k, hgNode (k + 1), effectiveThetaOE_apply, steadyCutoffH_apply,
      steadyIndicatorPhi_apply]; simp only [Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero,
      sub_self, zero_div, zero_mul, mul_zero, zero_pow (Nat.one_le_iff_ne_zero.mp hκ), add_zero]
    split_ifs with h <;> [rfl; norm_num at h]
  have hα : 0 < αInt 0 ∧ 0 < αInt 1 :=
    ⟨lt_of_lt_of_le (by simp only [rswWaveSpeed_apply, rswVelocityU_apply, uAvg, lt_irrefl,
      ↓reduceIte, Matrix.cons_val_zero, Matrix.cons_val_one]; positivity) (le_max_right _ _),
     lt_of_lt_of_le (by simp only [rswWaveSpeed_apply, rswVelocityU_apply, uAvg]; norm_num)
      (le_max_right _ _)⟩
  have hrHalf0 : rHalf 0 0 = 0 := by simp [rHalf, hrNode, lobattoIIIACellHalf_apply, rswSource_zero]
  have hgLow : gLowL0 0 = -(11 / 6) * αInt 0 ∧
      rswLowFluxRight 2 0 1 (fun _ ↦ 1) αInt uAvg 0 rHalf 0 0 = -(7 / 6) * αInt 1 := by
    refine ⟨?_, ?_⟩ <;> { simp only [gLowL0, rswLowFluxLeft_apply, rswLowFluxRight_apply,
      interfaceLLFFlux_apply, rswInterfaceStatePlus_zero, rswInterfaceStateMinus_zero,
      hInterfacePlus_apply, bInterfacePlus_apply, hInterfaceMinus_apply, bInterfaceMinus_apply,
      rswFlux_zero, rswInterfaceStatePlus_one, rswInterfaceStateMinus_one, rswVelocityU_apply,
      uAvg, hrHalf0, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul,
      Matrix.cons_val_zero]; norm_num; ring }
  have hIf : hInterfacePlus hAvg 0 0 = 14 / 3 ∧ hInterfaceMinus hAvg 0 0 = 1 ∧
      hInterfacePlus hAvg 0 1 = 7 ∧ hInterfaceMinus hAvg 0 1 = 14 / 3 ∧
      rswVelocityU (uAvg (-1)) = 0 ∧ rswVelocityU (uAvg 0) = 0 ∧ rswVelocityU (uAvg 1) = 0 := by
    simp only [hInterfacePlus_apply, bInterfacePlus_apply, hInterfaceMinus_apply,
      bInterfaceMinus_apply, rswVelocityU_apply, hAvg, uAvg, Pi.zero_apply]; norm_num
  have hθ0 : fluxPPTheta (αInt 0) (hInterfacePlus hAvg 0 0) (hInterfaceMinus hAvg 0 0)
      (rswVelocityU (uAvg 0)) (rswVelocityU (uAvg (-1))) (gNode 0 0 - gLowL0 0) = 3 / 11 := by
    rw [hIf.1, hIf.2.1, hIf.2.2.2.2.2.1, hIf.2.2.2.2.1, hgNode 0, hgLow.1]
    simp only [Matrix.cons_val_zero, zero_sub, neg_mul, neg_neg]
    rw [fluxPPTheta_at_rest hα.1 (by norm_num)]; norm_num
  have hθ1 : fluxPPTheta (αInt 1) (hInterfacePlus hAvg 0 1) (hInterfaceMinus hAvg 0 1)
      (rswVelocityU (uAvg 1)) (rswVelocityU (uAvg 0))
      (gNode 1 0 - rswLowFluxRight 2 0 1 (fun _ ↦ 1) αInt uAvg 0 rHalf 0 0) = 1 := by
    rw [hIf.2.2.1, hIf.2.2.2.1, hIf.2.2.2.2.2.2, hIf.2.2.2.2.2.1, hgNode 1, hgLow.2]
    simp only [Matrix.cons_val_zero, zero_sub, neg_mul, neg_neg]
    rw [fluxPPTheta_at_rest hα.2 (by norm_num)]; norm_num
  refine ⟨fun k ↦ ⟨by simp only [uAvg]; split_ifs <;> norm_num,
      by simp only [uNode]; split_ifs <;> norm_num, by rw [huMid]; split_ifs <;> norm_num⟩,
    fun k ↦ ⟨hgNode k, hgHalf k, hgNode (k + 1)⟩, hOE,
    by rw [hgNode 0, hgLow.1]; simp only [Matrix.cons_val_zero]; linarith [hα.1], hθ0, ?_⟩
  dsimp only [gHatL0, gHatR0]; rw [cellAvgSemiDiscreteRHS_apply, blendedFluxPP_apply,
    blendedFluxPP_apply, hθ0, hθ1]
  simp only [hgNode 0, hgNode 1, hgLow.1, hgLow.2, blendedValue_apply, Pi.neg_apply, Pi.smul_apply,
    Pi.sub_apply, Pi.add_apply, smul_eq_mul, Matrix.cons_val_zero]; norm_num; linarith [hα.1, hα.2]

/-! ### 4. Midpoint-Clipped Still-Water Perturbation (`\label{prop2}` / `\label{h_C}`) -/

/-- Even when every cell and nodal depth is $\ge 1$ and the quadratic PAMPA water depth
$h_{\mathrm{h}}(x)$ is strictly positive everywhere on $\mathbb{R}$, having raw midpoint depth
$0 < \mathring{h}_{1/2} = 10^{-14} < 10^{-13} = \varepsilon_h$ triggers `pampaCellMidpoint`
clipping, breaking global-flux constancy ($G_1 \ne G_0$) and inducing a strictly non-zero
momentum RHS. -/
theorem scLobattoIII_svStillWater_midpoint_clipping_non_equilibrium {dt : ℝ}
    (jPos jNeg : ℤ → Matrix (Fin 2) (Fin 2) ℝ) (αC σC αI αL αR : ℤ → ℝ) :
    let ε : ℝ := 10 ^ (-8 : ℤ)
    let δ : ℝ := 10 ^ (-14 : ℤ)
    let uN : ℤ → Fin 2 → ℝ := fun k ↦ if k ≤ 0 then ![1 + ε, 0] else ![1, 0]
    let uA : ℤ → Fin 2 → ℝ := fun k ↦
      if k < 0 then ![1 + ε, 0] else if k = 0 then ![1 / 3 + ε / 6 + 2 * δ / 3, 0] else ![1, 0]
    let bN : ℤ → ℝ := fun k ↦ 2 - uN k 0; let bA : ℤ → ℝ := fun k ↦ 2 - uA k 0
    let uM := pampaCellMidpoint uN uA
    let cH k := scLobattoIIICellHalf (svSource 1 0 (pampaTopographyDeriv 0 1 bN bA k)) 0 1
      (uN k) (pampaQuarterPoint (uN k) (uA k) (uN (k + 1))) (uM k) k
    let cF k := scLobattoIIICellFull (svSource 1 0 (pampaTopographyDeriv 0 1 bN bA k)) 0 1
      (uN k) (uM k) (uN (k + 1)) k
    let rN := cumulativeIntSum cF 0 0; let rH k := rN k + cH k
    let gN k := highGlobalFlux (svFlux 1) (uN k) (rN k)
    let gH k := highGlobalFlux (svFlux 1) (uM k) (rH k)
    IsSVStillWater 2 uN uA bN bA ∧
      (∀ k x, 0 < pampaCellEval 0 1 (uN k) (uA k) (uN (k + 1)) k x 0) ∧
      0 < pampaRawMidpoint (uN 0) (uA 0) (uN 1) 0 ∧
      pampaRawMidpoint (uN 0) (uA 0) (uN 1) 0 < pampaMidpointEps (uA 0 0) ∧
      gN 1 ≠ gN 0 ∧ cellAvgSemiDiscreteRHS 1 (gN 0) (gN 1) 1 < 0 ∧
      (ppBlendedRHS 10 dt 1 1 20 uA gN gH (svLowFluxLeft 1 0 1 αI uA bA rH)
        (svLowFluxRight 1 0 1 αI uA bA rH) (svLowResRight 1 0 1 αL uN uA bN bA)
        (svLowResLeft 1 0 1 αR uN uA bN bA) bN bA jPos jNeg αC σC αI αL αR 0).1 1 < 0 := by
  intro ε δ uN uA bN bA uM cH cF rN rH gN gH
  have hS : IsSVStillWater 2 uN uA bN bA := by
    rw [isSVStillWater_iff]; intro k
    refine ⟨?_, ?_, by simp [bN], by simp [bA], ?_, ?_⟩
    · simp only [uN]; split_ifs <;> norm_num [ε]
    · simp only [uA]; split_ifs <;> norm_num [ε, δ]
    · simp only [uN]; split_ifs <;> rfl
    · simp only [uA]; split_ifs <;> rfl
  have hS' := (isSVStillWater_iff 2 uN uA bN bA).mp hS
  have hSvFlux0 {u : Fin 2 → ℝ} (hu : u 1 = 0) : svFlux 1 u = ![0, 1 / 2 * (u 0) ^ 2] := by
    ext i; fin_cases i <;> simp [hu]
  have hQuadPos (k : ℤ) (x : ℝ) : 0 < pampaCellEval 0 1 (uN k) (uA k) (uN (k + 1)) k x 0 := by
    simp only [pampaCellEval_apply, gridNode_apply, zero_add, div_one, pampaBasisLeft_apply,
      pampaBasisRight_apply, pampaBasisAvg_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rcases lt_trichotomy k 0 with hk | rfl | hk
    · have hk1 : k + 1 ≤ 0 := hk
      simp only [uN, uA, hk, ↓reduceIte, hk.le, hk1, Matrix.cons_val_zero]
      nlinarith [show (1 - (x - (k : ℝ))) * (1 - 3 * (x - (k : ℝ))) +
        (x - (k : ℝ)) * (3 * (x - (k : ℝ)) - 2) + 6 * (x - (k : ℝ)) * (1 - (x - (k : ℝ))) = 1 by
          ring, show (0 : ℝ) < 1 + ε by norm_num [ε]]
    · simp only [uN, uA, le_refl, zero_add, ↓reduceIte, lt_irrefl, Int.cast_zero, zero_mul,
        sub_zero]
      rw [ite_eq_right_iff.mpr fun h ↦ by omega]
      simp only [Matrix.cons_val_zero]
      have hId : (1 - x) * (1 - 3 * x) * (1 + ε) + x * (3 * x - 2) * 1 +
          6 * x * (1 - x) * (1 / 3 + ε / 6 + 2 * δ / 3) =
          (2 * x - 1 - ε / 4) ^ 2 + (ε / 2 - δ) * (2 * x - 1) ^ 2 + (δ - ε ^ 2 / 16) := by
        ring
      rw [hId]
      have h1 : 0 ≤ (2 * x - 1 - ε / 4) ^ 2 := sq_nonneg _
      have h2 : 0 ≤ (ε / 2 - δ) * (2 * x - 1) ^ 2 :=
        mul_nonneg (by norm_num [ε, δ]) (sq_nonneg _)
      have h3 : 0 < δ - ε ^ 2 / 16 := by norm_num [ε, δ]
      linarith
    · have h1 : ¬(k ≤ 0) := by omega
      have h2 : ¬(k < 0) := by omega
      have h3 : k ≠ 0 := by omega
      have h4 : ¬(k + 1 ≤ 0) := by omega
      simp only [uN, uA, h1, ↓reduceIte, h2, h3, h4, Matrix.cons_val_zero]
      linarith [show (1 - (x - (k : ℝ))) * (1 - 3 * (x - (k : ℝ))) * 1 +
        (x - (k : ℝ)) * (3 * (x - (k : ℝ)) - 2) * 1 +
        6 * (x - (k : ℝ)) * (1 - (x - (k : ℝ))) * 1 = 1 by ring]
  have hRaw0 : pampaRawMidpoint (uN 0) (uA 0) (uN 1) = ![δ, 0] := by
    ext i; fin_cases i <;> simp [pampaRawMidpoint_apply, uN, uA, ε, δ]; norm_num
  have hEps0 : pampaMidpointEps (uA 0 0) = 10 ^ (-13 : ℤ) := by
    rw [pampaMidpointEps_apply, min_eq_left]
    simp only [uA, lt_irrefl, ↓reduceIte, Matrix.cons_val_zero]; norm_num [ε, δ]
  have huM (k : ℤ) : uM k = if k < 0 then ![1 + ε, 0]
      else if k = 0 then ![10 ^ (-13 : ℤ), 0] else ![1, 0] := by
    rcases lt_trichotomy k 0 with hk | rfl | hk
    · have hk1 : k + 1 ≤ 0 := hk
      have hRaw : pampaRawMidpoint (uN k) (uA k) (uN (k + 1)) = ![1 + ε, 0] := by
        ext i; fin_cases i <;> simp [pampaRawMidpoint_apply, uN, uA, hk, hk.le, hk1]; ring
      have hWet : pampaMidpointEps (uA k 0) ≤ pampaRawMidpoint (uN k) (uA k) (uN (k + 1)) 0 := by
        rw [hRaw]; simp only [pampaMidpointEps_apply, uA, hk, ↓reduceIte, Matrix.cons_val_zero]
        exact le_trans (min_le_left _ _) (by norm_num [ε])
      simp only [uM, pampaCellMidpoint_apply, pampaMidpointEta_apply, hWet, ↓reduceIte,
        pampaLimitedMidpoint_apply, hk]
      rw [hRaw, sub_self, zero_smul, zero_add, one_smul]
    · have hNot1 : ¬((10 ^ (-13 : ℤ) : ℝ) ≤ δ) := by norm_num [δ]
      have hNot2 : ¬(uA 0 0 ≤ (10 ^ (-13 : ℤ) : ℝ)) := by
        simp only [uA, lt_irrefl, ↓reduceIte, Matrix.cons_val_zero]; norm_num [ε, δ]
      have hRaw0_0 : pampaRawMidpoint (uN 0) (uA 0) (uN 1) 0 = δ := by rw [hRaw0]; rfl
      dsimp only [uM]
      rw [pampaCellMidpoint_apply, pampaMidpointEta_apply, show (0 : ℤ) + 1 = 1 from rfl,
        hRaw0_0, hEps0, ite_eq_right_iff.mpr fun h ↦ absurd h hNot1,
        ite_eq_right_iff.mpr fun h ↦ absurd h hNot2, pampaLimitedMidpoint_apply, hRaw0]
      simp only [lt_irrefl, ↓reduceIte]
      ext i; fin_cases i
      · change (1 - min 1 ((uA 0 0 - 10 ^ (-13 : ℤ)) / (uA 0 0 - δ))) * uA 0 0 +
          min 1 ((uA 0 0 - 10 ^ (-13 : ℤ)) / (uA 0 0 - δ)) * ![δ, 0] 0 = 10 ^ (-13 : ℤ)
        simp only [uA, lt_irrefl, ↓reduceIte, Matrix.cons_val_zero]
        rw [min_eq_right (by norm_num [ε, δ])]
        field_simp [show (1 / 3 + ε / 6 + 2 * δ / 3 - δ : ℝ) ≠ 0 by norm_num [ε, δ]]; ring
      · simp [uA]
    · have h1 : ¬(k ≤ 0) := by omega
      have h2 : ¬(k < 0) := by omega
      have h3 : k ≠ 0 := by omega
      have h4 : ¬(k + 1 ≤ 0) := by omega
      have hRaw : pampaRawMidpoint (uN k) (uA k) (uN (k + 1)) = ![1, 0] := by
        ext i; fin_cases i <;> simp [pampaRawMidpoint_apply, uN, uA, h1, h2, h3, h4]; ring
      have hWet : pampaMidpointEps (uA k 0) ≤ pampaRawMidpoint (uN k) (uA k) (uN (k + 1)) 0 := by
        rw [hRaw]; simp only [pampaMidpointEps_apply, uA, h2, h3, ↓reduceIte, Matrix.cons_val_zero]
        exact le_trans (min_le_left _ _) (by norm_num)
      simp only [uM, pampaCellMidpoint_apply, pampaMidpointEta_apply, hWet, ↓reduceIte,
        pampaLimitedMidpoint_apply, h2, h3]
      rw [hRaw, sub_self, zero_smul, zero_add, one_smul]
  have hdB0_mid : pampaTopographyDeriv 0 1 bN bA 0 (cellMidpoint 0 1 0) = ε := by
    rw [pampaTopographyDeriv_eq]
    simp only [gridNode_apply, cellMidpoint_apply, zero_add, Int.cast_zero, add_zero, mul_one,
      div_one, bN, bA, uN, le_refl, ↓reduceIte, show ¬((1 : ℤ) ≤ 0) by omega,
      Matrix.cons_val_zero]; ring
  have hcF (k : ℤ) : cF k = if k = 0 then
      ![0, 1 / 2 * (1 - (1 + ε) ^ 2) - (2 / 3) * (10 ^ (-13 : ℤ) - δ) * ε] else 0 := by
    by_cases hk0 : k = 0
    · subst hk0
      have hRawInc :=
        (scLobattoIII_svStillWater_cell_increments (g := 1) (n := 0) (x₀ := 0) one_ne_zero hS 0).2
      rw [show (0 : ℤ) + 1 = 1 from rfl] at hRawInc
      have huM0 : uM 0 = ![10 ^ (-13 : ℤ), 0] := by simp [huM]
      have hS_diff : svSource 1 0 (pampaTopographyDeriv 0 1 bN bA 0) (uM 0) (cellMidpoint 0 1 0) -
          svSource 1 0 (pampaTopographyDeriv 0 1 bN bA 0)
            (pampaRawMidpoint (uN 0) (uA 0) (uN 1)) (cellMidpoint 0 1 0) =
          ![0, -(10 ^ (-13 : ℤ) - δ) * ε] := by
        ext i; fin_cases i
        · simp [svSource_zero]
        · dsimp; rw [huM0, hRaw0, svSource_one, svSource_one, hdB0_mid]; simp; ring
      have hDiff : cF 0 - scLobattoIIICellFull (svSource 1 0 (pampaTopographyDeriv 0 1 bN bA 0))
            0 1 (uN 0) (pampaRawMidpoint (uN 0) (uA 0) (uN 1)) (uN 1) 0 =
          ![0, -(2 / 3) * (10 ^ (-13 : ℤ) - δ) * ε] := by
        dsimp only [cF]; rw [scLobattoIIICellFull_apply, scLobattoIIICellFull_apply,
          show (0 : ℤ) + 1 = 1 from rfl,
          show (1 : ℝ) • ((1 / 6 : ℝ) • svSource 1 0 (pampaTopographyDeriv 0 1 bN bA 0) (uN 0)
            (gridNode 0 1 0) + (2 / 3 : ℝ) • svSource 1 0 (pampaTopographyDeriv 0 1 bN bA 0)
            (uM 0) (cellMidpoint 0 1 0) + (1 / 6 : ℝ) • svSource 1 0
            (pampaTopographyDeriv 0 1 bN bA 0) (uN 1) (gridNode 0 1 1)) -
          (1 : ℝ) • ((1 / 6 : ℝ) • svSource 1 0 (pampaTopographyDeriv 0 1 bN bA 0) (uN 0)
            (gridNode 0 1 0) + (2 / 3 : ℝ) • svSource 1 0 (pampaTopographyDeriv 0 1 bN bA 0)
            (pampaRawMidpoint (uN 0) (uA 0) (uN 1)) (cellMidpoint 0 1 0) + (1 / 6 : ℝ) •
            svSource 1 0 (pampaTopographyDeriv 0 1 bN bA 0) (uN 1) (gridNode 0 1 1)) =
          (2 / 3 : ℝ) • (svSource 1 0 (pampaTopographyDeriv 0 1 bN bA 0) (uM 0)
            (cellMidpoint 0 1 0) - svSource 1 0 (pampaTopographyDeriv 0 1 bN bA 0)
            (pampaRawMidpoint (uN 0) (uA 0) (uN 1)) (cellMidpoint 0 1 0)) by module, hS_diff]
        ext i; fin_cases i <;> simp; ring
      rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h, ← sub_add_cancel (cF 0) _, hDiff, hRawInc]
      ext i; fin_cases i
      · simp
      · simp [uN]; ring
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hk0]
      have hdB_zero (x : ℝ) : pampaTopographyDeriv 0 1 bN bA k x = 0 := by
        rw [pampaTopographyDeriv_eq]
        rcases lt_or_gt_of_ne hk0 with hk | hk
        · have hk1 : k + 1 ≤ 0 := hk
          simp only [bN, bA, uN, uA, hk, hk.le, hk1, ↓reduceIte, Matrix.cons_val_zero]; ring
        · have h1 : ¬(k ≤ 0) := by omega
          have h2 : ¬(k < 0) := by omega
          have h4 : ¬(k + 1 ≤ 0) := by omega
          simp only [bN, bA, uN, uA, h1, h2, hk0, h4, ↓reduceIte, Matrix.cons_val_zero]; ring
      have hSrc0 (u : Fin 2 → ℝ) (_ : u 1 = 0) (x : ℝ) :
          svSource 1 0 (pampaTopographyDeriv 0 1 bN bA k) u x = 0 := by
        ext i; fin_cases i
        · simp [svSource_zero]
        · simp [svSource_one, hdB_zero]
      have huMk1 : uM k 1 = 0 := by simp only [huM]; split_ifs <;> rfl
      have huNk1 : uN k 1 = 0 := (hS' k).2.2.2.2.1
      have huNR1 : uN (k + 1) 1 = 0 := (hS' (k + 1)).2.2.2.2.1
      dsimp only [cF]; rw [scLobattoIIICellFull_apply, hSrc0 _ huNk1, hSrc0 _ huMk1, hSrc0 _ huNR1]
      simp
  have hcH0 : cH 0 = ![0, 1 / 2 * (δ ^ 2 - (1 + ε) ^ 2) - (1 / 12) * (10 ^ (-13 : ℤ) - δ) * ε] := by
    have hRawInc :=
      (scLobattoIII_svStillWater_cell_increments (g := 1) (n := 0) (x₀ := 0) one_ne_zero hS 0).1
    rw [show (0 : ℤ) + 1 = 1 from rfl] at hRawInc
    have huM0 : uM 0 = ![10 ^ (-13 : ℤ), 0] := by simp [huM]
    have hS_diff : svSource 1 0 (pampaTopographyDeriv 0 1 bN bA 0) (uM 0) (cellMidpoint 0 1 0) -
        svSource 1 0 (pampaTopographyDeriv 0 1 bN bA 0)
          (pampaRawMidpoint (uN 0) (uA 0) (uN 1)) (cellMidpoint 0 1 0) =
        ![0, -(10 ^ (-13 : ℤ) - δ) * ε] := by
      ext i; fin_cases i
      · simp [svSource_zero]
      · dsimp; rw [huM0, hRaw0, svSource_one, svSource_one, hdB0_mid]; simp; ring
    have hDiff : cH 0 - scLobattoIIICellHalf (svSource 1 0 (pampaTopographyDeriv 0 1 bN bA 0))
          0 1 (uN 0) (pampaQuarterPoint (uN 0) (uA 0) (uN 1))
          (pampaRawMidpoint (uN 0) (uA 0) (uN 1)) 0 =
        ![0, -(1 / 12) * (10 ^ (-13 : ℤ) - δ) * ε] := by
      dsimp only [cH]; rw [scLobattoIIICellHalf_apply, scLobattoIIICellHalf_apply,
        show (0 : ℤ) + 1 = 1 from rfl,
        show (1 : ℝ) • ((1 / 12 : ℝ) • svSource 1 0 (pampaTopographyDeriv 0 1 bN bA 0) (uN 0)
          (gridNode 0 1 0) + (1 / 3 : ℝ) • svSource 1 0 (pampaTopographyDeriv 0 1 bN bA 0)
          (pampaQuarterPoint (uN 0) (uA 0) (uN 1)) (cellQuarter 0 1 0) + (1 / 12 : ℝ) •
          svSource 1 0 (pampaTopographyDeriv 0 1 bN bA 0) (uM 0) (cellMidpoint 0 1 0)) -
        (1 : ℝ) • ((1 / 12 : ℝ) • svSource 1 0 (pampaTopographyDeriv 0 1 bN bA 0) (uN 0)
          (gridNode 0 1 0) + (1 / 3 : ℝ) • svSource 1 0 (pampaTopographyDeriv 0 1 bN bA 0)
          (pampaQuarterPoint (uN 0) (uA 0) (uN 1)) (cellQuarter 0 1 0) + (1 / 12 : ℝ) •
          svSource 1 0 (pampaTopographyDeriv 0 1 bN bA 0)
          (pampaRawMidpoint (uN 0) (uA 0) (uN 1)) (cellMidpoint 0 1 0)) =
        (1 / 12 : ℝ) • (svSource 1 0 (pampaTopographyDeriv 0 1 bN bA 0) (uM 0)
          (cellMidpoint 0 1 0) - svSource 1 0 (pampaTopographyDeriv 0 1 bN bA 0)
          (pampaRawMidpoint (uN 0) (uA 0) (uN 1)) (cellMidpoint 0 1 0)) by module, hS_diff]
      ext i; fin_cases i <;> simp; ring
    rw [← sub_add_cancel (cH 0) _, hDiff, hRawInc]
    ext i; fin_cases i
    · simp
    · rw [hRaw0]; simp [uN]; ring
  have hcHk_neg (k : ℤ) (hk : k ≠ 0) : cH k = 0 := by
    have hdB_zero (x : ℝ) : pampaTopographyDeriv 0 1 bN bA k x = 0 := by
      rw [pampaTopographyDeriv_eq]
      rcases lt_or_gt_of_ne hk with hk' | hk'
      · have hk1 : k + 1 ≤ 0 := hk'
        simp only [bN, bA, uN, uA, hk', hk'.le, hk1, ↓reduceIte, Matrix.cons_val_zero]; ring
      · have h1 : ¬(k ≤ 0) := by omega
        have h2 : ¬(k < 0) := by omega
        have h4 : ¬(k + 1 ≤ 0) := by omega
        simp only [bN, bA, uN, uA, h1, h2, hk, h4, ↓reduceIte, Matrix.cons_val_zero]; ring
    have hSrc0 (u : Fin 2 → ℝ) (_ : u 1 = 0) (x : ℝ) :
        svSource 1 0 (pampaTopographyDeriv 0 1 bN bA k) u x = 0 := by
      ext i; fin_cases i
      · simp [svSource_zero]
      · simp [svSource_one, hdB_zero]
    have huMk1 : uM k 1 = 0 := by simp only [huM]; split_ifs <;> rfl
    have hq1 : pampaQuarterPoint (uN k) (uA k) (uN (k + 1)) 1 = 0 := by
      rw [pampaQuarterPoint_apply]
      simp [(hS' k).2.2.2.2.1, (hS' k).2.2.2.2.2, (hS' (k + 1)).2.2.2.2.1]
    dsimp only [cH]; rw [scLobattoIIICellHalf_apply, hSrc0 _ (hS' k).2.2.2.2.1, hSrc0 _ hq1,
      hSrc0 _ huMk1]; simp
  have hrNode (k : ℤ) : rN k = if k ≤ 0 then 0 else cF 0 := by
    dsimp only [rN]; rw [cumulativeIntSum_def]
    by_cases hk : k ≤ 0
    · simp only [hk, ↓reduceIte]; split_ifs with h0
      · have hk0 : k = 0 := by omega
        subst hk0; simp
      · have hSum : ∑ m ∈ Finset.Ico k 0, cF m = 0 := Finset.sum_eq_zero fun m hm ↦ by
          have hm0 : m ≠ 0 := by simp only [Finset.mem_Ico] at hm; omega
          rw [hcF m, ite_eq_right_iff.mpr fun h ↦ absurd h hm0]
        rw [hSum, sub_zero]
    · have hk0 : (0 : ℤ) ≤ k := by omega
      simp only [hk, ↓reduceIte, hk0]
      have h0_mem : (0 : ℤ) ∈ Finset.Ico 0 k := Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩
      have hSum : ∑ m ∈ Finset.Ico 0 k, cF m = cF 0 := by
        rw [← Finset.add_sum_erase _ _ h0_mem, Finset.sum_eq_zero, add_zero]
        intro m hm; have hm0 : m ≠ 0 := (Finset.mem_erase.mp hm).1
        rw [hcF m, ite_eq_right_iff.mpr fun h ↦ absurd h hm0]
      rw [hSum, zero_add]
  have hgNode0 : gN 0 = ![0, 1 / 2 * (1 + ε) ^ 2] := by
    rw [show gN 0 = highGlobalFlux (svFlux 1) (uN 0) (rN 0) from rfl, highGlobalFlux_apply,
      hrNode 0, ite_eq_left_iff.mpr fun h ↦ absurd le_rfl h, sub_zero, hSvFlux0 (hS' 0).2.2.2.2.1]
    ext i; fin_cases i <;> simp [uN]
  have hgNode1 : gN 1 = ![0, 1 / 2 * (1 + ε) ^ 2 + (2 / 3) * (10 ^ (-13 : ℤ) - δ) * ε] := by
    rw [show gN 1 = highGlobalFlux (svFlux 1) (uN 1) (rN 1) from rfl, highGlobalFlux_apply,
      hrNode 1, ite_eq_right_iff.mpr fun h ↦ by omega, hcF 0,
      ite_eq_left_iff.mpr fun h ↦ absurd rfl h, hSvFlux0 (hS' 1).2.2.2.2.1]
    ext i; fin_cases i <;> simp [uN, show ¬((1 : ℤ) ≤ 0) by omega]; ring
  have hgNode_k (k : ℤ) : gN k = if k ≤ 0 then gN 0 else gN 1 := by
    split_ifs with hk
    · rw [show gN k = highGlobalFlux (svFlux 1) (uN k) (rN k) from rfl, highGlobalFlux_apply,
        hrNode k, ite_eq_left_iff.mpr fun h ↦ absurd hk h, sub_zero, hgNode0,
        hSvFlux0 (hS' k).2.2.2.2.1]
      ext i; fin_cases i <;> simp [uN, hk]
    · rw [show gN k = highGlobalFlux (svFlux 1) (uN k) (rN k) from rfl, highGlobalFlux_apply,
        hrNode k, ite_eq_right_iff.mpr fun h ↦ absurd h hk, hcF 0,
        ite_eq_left_iff.mpr fun h ↦ absurd rfl h, hgNode1, hSvFlux0 (hS' k).2.2.2.2.1]
      ext i; fin_cases i <;> simp [uN, hk]; ring
  have hgHalf0 : gH 0 = ![0, 1 / 2 * (1 + ε) ^ 2 + (1 / 2 * ((10 ^ (-13 : ℤ)) ^ 2 - δ ^ 2) +
      (1 / 12) * (10 ^ (-13 : ℤ) - δ) * ε)] := by
    have huM0 : uM 0 = ![10 ^ (-13 : ℤ), 0] := by simp [huM]
    rw [show gH 0 = highGlobalFlux (svFlux 1) (uM 0) (rH 0) from rfl, highGlobalFlux_apply]
    dsimp only [rH]
    rw [hrNode 0, ite_eq_left_iff.mpr fun h ↦ absurd le_rfl h, zero_add, hcH0,
      hSvFlux0 (by simp [huM0])]
    ext i; fin_cases i <;> simp [huM0]; ring
  have hgHalf_k (k : ℤ) (hk : k ≠ 0) : gH k = gN k := by
    rw [show gH k = highGlobalFlux (svFlux 1) (uM k) (rH k) from rfl, highGlobalFlux_apply]
    dsimp only [rH]; rw [hcHk_neg k hk, add_zero, show gN k = highGlobalFlux (svFlux 1) (uN k)
      (rN k) from rfl, highGlobalFlux_apply]
    rcases lt_or_gt_of_ne hk with hk' | hk'
    · have huMk : uM k = uN k := by simp [huM, uN, hk', hk'.le]
      rw [huMk]
    · have huMk : uM k = uN k := by
        simp [huM, uN, hk, show ¬(k < 0) by omega, show ¬(k ≤ 0) by omega]
      rw [huMk]
  have hDiff_pos : 0 < gN 1 1 - gN 0 1 := by
    rw [hgNode0, hgNode1]; norm_num [ε, δ]
  have hOE0 : effectiveThetaOE 10 20 (steadyIndicatorPhi 1 1 (gN 0 1) (gH 0 1) (gN 1 1))
      (αC 0) dt 1 (σC 0) = 1 := by
    have hg0_ge : 1 / 2 ≤ gN 0 1 := by rw [hgNode0]; norm_num [ε]
    have hgH_ge : 1 / 2 ≤ gH 0 1 := by rw [hgHalf0]; norm_num [ε, δ]
    have hg1_ge : 1 / 2 ≤ gN 1 1 := by rw [hgNode1]; norm_num [ε, δ]
    have hMax : 1 / 2 ≤ max (gN 0 1) (max (gH 0 1) (gN 1 1)) := le_trans hg0_ge (le_max_left _ _)
    have hPhi_nn : 0 ≤ steadyIndicatorPhi 1 1 (gN 0 1) (gH 0 1) (gN 1 1) := by
      rw [steadyIndicatorPhi_apply]
      exact mul_nonneg (by linarith) (div_nonneg zero_le_one (by linarith))
    have hPhi_ub : steadyIndicatorPhi 1 1 (gN 0 1) (gH 0 1) (gN 1 1) ≤ 2 * (gN 1 1 - gN 0 1) := by
      rw [steadyIndicatorPhi_apply, div_one, mul_one_div]
      exact div_le_of_le_mul₀ (by linarith) (by linarith) (by nlinarith)
    have hSmall : 10 * steadyIndicatorPhi 1 1 (gN 0 1) (gH 0 1) (gN 1 1) ≤ 10 ^ (-3 : ℤ) := by
      have hNum : gN 1 1 - gN 0 1 ≤ 10 ^ (-20 : ℤ) := by rw [hgNode0, hgNode1]; norm_num [ε, δ]
      linarith [hPhi_ub, show (10 : ℝ) * (2 * 10 ^ (-20 : ℤ)) ≤ 10 ^ (-3 : ℤ) by norm_num]
    have hCut : steadyCutoffH 10 20 (steadyIndicatorPhi 1 1 (gN 0 1) (gH 0 1) (gN 1 1)) ≤
        10 ^ (-3 : ℤ) := by
      rw [steadyCutoffH_apply]
      have hP0 : 0 ≤ (10 * steadyIndicatorPhi 1 1 (gN 0 1) (gH 0 1) (gN 1 1)) ^ 20 := by positivity
      have hP1 : (10 * steadyIndicatorPhi 1 1 (gN 0 1) (gH 0 1) (gN 1 1)) ^ 20 ≤
          10 * steadyIndicatorPhi 1 1 (gN 0 1) (gH 0 1) (gN 1 1) := by
        calc (10 * steadyIndicatorPhi 1 1 (gN 0 1) (gH 0 1) (gN 1 1)) ^ 20
            = (10 * steadyIndicatorPhi 1 1 (gN 0 1) (gH 0 1) (gN 1 1)) ^ 19 *
                (10 * steadyIndicatorPhi 1 1 (gN 0 1) (gH 0 1) (gN 1 1)) := by ring
          _ ≤ 1 * (10 * steadyIndicatorPhi 1 1 (gN 0 1) (gH 0 1) (gN 1 1)) :=
              mul_le_mul_of_nonneg_right
                (pow_le_one₀ (by positivity) (hSmall.trans (by norm_num))) (by positivity)
          _ = 10 * steadyIndicatorPhi 1 1 (gN 0 1) (gH 0 1) (gN 1 1) := one_mul _
      exact (div_le_self hP0 (by linarith)).trans (hP1.trans hSmall)
    simp only [effectiveThetaOE_apply, hCut, ↓reduceIte]
  have hOE_k (k : ℤ) : effectiveThetaOE 10 20
      (steadyIndicatorPhi 1 1 (gN k 1) (gH k 1) (gN (k + 1) 1)) (αC k) dt 1 (σC k) = 1 := by
    by_cases hk0 : k = 0
    · simpa only [hk0, zero_add] using hOE0
    · have hC1 : gN k = gH k := (hgHalf_k k hk0).symm
      have hC2 : gN (k + 1) = gH k := by
        rw [hgHalf_k k hk0, hgNode_k k, hgNode_k (k + 1)]
        rcases lt_or_gt_of_ne hk0 with hk' | hk'
        · have hk1 : k + 1 ≤ 0 := hk'; simp [hk'.le, hk1]
        · have h1 : ¬(k ≤ 0) := by omega
          have h2 : ¬(k + 1 ≤ 0) := by omega
          simp [h1, h2]
      rw [steadyIndicatorPhi_eq_zero_of_const 1 1 gN gH k hC1 hC2]
      exact (effectiveThetaOE_eq_one_of_zero 10 (by omega) (αC k) dt 1 (σC k)).2
  have hRHS_eq : (ppBlendedRHS 10 dt 1 1 20 uA gN gH (svLowFluxLeft 1 0 1 αI uA bA rH)
      (svLowFluxRight 1 0 1 αI uA bA rH) (svLowResRight 1 0 1 αL uN uA bN bA)
      (svLowResLeft 1 0 1 αR uN uA bN bA) bN bA jPos jNeg αC σC αI αL αR 0).1 =
      cellAvgSemiDiscreteRHS 1 (gN 0) (gN 1) := by
    rw [ppBlendedRHS_apply]; dsimp only
    rw [show (0 : ℤ) - 1 = -1 from rfl, show (0 : ℤ) + 1 - 1 = 0 from rfl,
      hOE_k (-1), show (0 : ℤ) + 1 = 1 from rfl, hOE0, hOE_k 1, min_self,
      blendedFluxPP_apply, blendedFluxPP_apply]
    obtain ⟨hFL, hFR, _, _, _, _⟩ :=
      (svFirstOrder_preserves_still_water hS 1 0 0 1 αI αL αR rH 0).1 0
    have hr0 : rN 0 0 = 0 := by
      rw [hrNode 0, ite_eq_left_iff.mpr fun h ↦ absurd le_rfl h]; rfl
    have hrH0 : rH 0 0 = 0 := by dsimp only [rH]; rw [Pi.add_apply, hr0, hcH0]; norm_num
    have hd0 : gN 0 0 - svLowFluxLeft 1 0 1 αI uA bA rH 0 0 = 0 := by
      rw [hFL, hgNode0]; simp only [Pi.sub_apply, Matrix.cons_val_zero, hrH0]; norm_num
    have hd1 : gN 1 0 - svLowFluxRight 1 0 1 αI uA bA rH 0 0 = 0 := by
      rw [hFR, hgNode1]; simp only [Pi.sub_apply, Matrix.cons_val_zero, hrH0]; norm_num
    rw [hd0, hd1, fluxPPTheta_apply, fluxPPTheta_apply, abs_zero]
    simp only [↓reduceIte, min_self, blendedValue_one]
  have hCellNeg : cellAvgSemiDiscreteRHS 1 (gN 0) (gN 1) 1 < 0 := by
    rw [cellAvgSemiDiscreteRHS_apply]; simp only [inv_one, one_smul, Pi.neg_apply, Pi.sub_apply]
    linarith [hDiff_pos]
  refine ⟨hS, hQuadPos, by rw [hRaw0]; norm_num [δ], by rw [hRaw0, hEps0]; norm_num [δ],
    fun h ↦ by linarith [congr_fun h 1, hDiff_pos], hCellNeg, by rwa [hRHS_eq]⟩

/-! ### 5. Joint Intended-Domain Non-Vacuity Witnesses -/

/-- Non-vacuity witness instantiating `svBlended_positivity_preserving` and
`sspRK3_iterate_positivity` on a moving frictional (`n = 3 / 100 > 0`) Saint–Venant flow over
non-constant bathymetry (`bNode 0 ≠ bNode 1`, `bAvg 0 ≠ bAvg 1`) with non-zero velocity. -/
theorem svBlended_and_sspRK3_nonvacuity :
    let n : ℝ := 3 / 100; let dB : ℝ → ℝ := fun x ↦ if x < 0 then 0 else 1 / 2
    let bNode : ℤ → ℝ := fun k ↦ if k ≤ 0 then 0 else 1 / 2
    let bAvg : ℤ → ℝ := fun k ↦ if k ≤ 0 then 0 else 1 / 2
    let u₀ : (ℤ → Fin 2 → ℝ) × (ℤ → Fin 2 → ℝ) := (fun _ ↦ ![4, 2], fun _ ↦ ![4, 2])
    let step (u : (ℤ → Fin 2 → ℝ) × (ℤ → Fin 2 → ℝ)) :
        (ℤ → Fin 2 → ℝ) × (ℤ → Fin 2 → ℝ) :=
      let dt := @ite ℝ
        (BddAbove (Set.range fun k ↦ max (svWaveSpeed 1 (u.1 k)) (svWaveSpeed 1 (u.2 k))))
        (Classical.propDecidable _)
        (1 / (4 * max 1 (⨆ k, max (svWaveSpeed 1 (u.1 k)) (svWaveSpeed 1 (u.2 k))))) 0
      let uMid := pampaLimitedCellMid u.2 u.1
      let rNode := cumulativeIntSum
        (fun k ↦ lobattoIIIACellFull (svSource 1 n dB) 0 1 (u.2 k) (uMid k) (u.2 (k + 1)) k) 0 0
      let rHalf := fun k ↦ rNode k +
        lobattoIIIACellHalf (svSource 1 n dB) 0 1 (u.2 k) (uMid k) (u.2 (k + 1)) k
      let gNode := fun k ↦ highGlobalFlux (svFlux 1) (u.2 k) (rNode k)
      let gHalf := fun k ↦ highGlobalFlux (svFlux 1) (uMid k) (rHalf k)
      let θOE := fun k ↦ effectiveThetaOE 1 2
        (steadyIndicatorPhi 1 1 (gNode k 1) (gHalf k 1) (gNode (k + 1) 1))
        (max (svWaveSpeed 1 (u.1 (k - 1))) (svWaveSpeed 1 (u.1 k))) dt 1 0
      svBlendedLLFEulerMap 1 n dt 1 bNode bAvg rHalf θOE gNode
        (fun k ↦ highResRight (svSignMatrixPos 1 (u.2 k)) 1 gNode gHalf k)
        (fun k ↦ highResLeft (svSignMatrixNeg 1 (u.2 k)) 1 gNode gHalf k) u
    0 < n ∧ bNode 0 ≠ bNode 1 ∧ bAvg 0 ≠ bAvg 1 ∧ svVelocity (u₀.1 0) ≠ 0 ∧
      manningFriction 1 n (u₀.1 0) ≠ 0 ∧
      BddAbove (Set.range fun k ↦ max (svWaveSpeed 1 (u₀.1 k)) (svWaveSpeed 1 (u₀.2 k))) ∧
      (⨆ k, max (svWaveSpeed 1 (u₀.1 k)) (svWaveSpeed 1 (u₀.2 k))) = 5 / 2 ∧
      IsHeightNonneg (step u₀) ∧ ∀ N : ℕ, IsHeightNonneg ((sspRK3Step step)^[N] u₀) := by
  intro n dB bNode bAvg u₀ step
  have hstep : ∀ u, IsHeightNonneg u → IsHeightNonneg (step u) := fun u hu ↦ by
    dsimp only [step]; split_ifs with hbdd
    · set αMax := max (1 : ℝ) (⨆ k, max (svWaveSpeed 1 (u.1 k)) (svWaveSpeed 1 (u.2 k)))
      have hα_pos : 0 < αMax := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
      have hdt_nn : 0 ≤ 1 / (4 * αMax) := by positivity
      have hcfl : (1 / (4 * αMax) / 1) * αMax ≤ 1 / 4 := by
        have := hα_pos.ne'; field_simp; rfl
      exact svBlended_llf_pos 1 n (1 / (4 * αMax)) 1 αMax hdt_nn zero_lt_one hcfl
        (fun k ↦ (le_max_left _ _).trans ((le_ciSup hbdd k).trans (le_max_right _ _)))
        (fun k ↦ (le_max_right _ _).trans ((le_ciSup hbdd k).trans (le_max_right _ _)))
        (isHeightNonneg_iff.mp hu).1 (isHeightNonneg_iff.mp hu).2 fun k ↦ Set.Ioc_subset_Icc_self
          (effectiveThetaOE_mem_Ioc 1 2 _ (le_trans (svWaveSpeed_nonneg 1 _) (le_max_right _ _))
            hdt_nn zero_lt_one le_rfl)
    · simpa only [svBlendedLLFEulerMap_zero_dt] using hu
  have hw0 : (fun k : ℤ ↦ max (svWaveSpeed 1 (u₀.1 k)) (svWaveSpeed 1 (u₀.2 k))) =
      fun _ ↦ 5 / 2 := by
    ext k; dsimp only [u₀]
    have hsq2 : Real.sqrt ((1 : ℝ) * 4) = 2 := sqrt_eq_of_sq (by norm_num) (by norm_num)
    rw [svWaveSpeed_vec (by norm_num) hsq2]; norm_num
  have hu₀ : IsHeightNonneg u₀ :=
    isHeightNonneg_iff.mpr ⟨fun _ ↦ by norm_num [u₀], fun _ ↦ by norm_num [u₀]⟩
  exact ⟨by norm_num [n], by simp [bNode], by simp [bAvg], by simp [u₀, svVelocity_apply],
    by rw [manningFriction_apply]; simp only [u₀, Matrix.cons_val_zero, Matrix.cons_val_one, n]
       norm_num,
    by rw [hw0]; exact ⟨5 / 2, by rintro _ ⟨_, rfl⟩; exact le_rfl⟩,
    by simp only [hw0, ciSup_const], hstep u₀ hu₀,
    fun N ↦ sspRK3_iterate_positivity hstep N hu₀⟩

/-- Non-vacuity witness instantiating `rswBlended_positivity_preserving` on a moving rotating
shallow water flow with non-zero velocities, non-constant bathymetry, and
`coriolisLinear 1 (1/2)`. -/
theorem rswBlended_nonvacuity :
    let fCor := coriolisLinear 1 (1 / 2); let uAvg : ℤ → Fin 3 → ℝ := fun _ ↦ ![4, 8, -4]
    let bNode : ℤ → ℝ := fun k ↦ if k ≤ 0 then 0 else 1 / 3; let hAvg := fun k ↦ uAvg k 0
    let gHigh := fun k ↦ highGlobalFlux (rswFlux 1) (uAvg k) 0
    let αInt := fun k ↦ max (rswWaveSpeed 1 (uAvg (k - 1))) (rswWaveSpeed 1 (uAvg k))
    let θOE := fun k ↦ effectiveThetaOE 1 2 0 (αInt k) (1 / 20) 1 0
    fCor 0 ≠ fCor 1 ∧ bNode 0 ≠ bNode 1 ∧ rswVelocityU (uAvg 0) ≠ 0 ∧ rswVelocityV (uAvg 0) ≠ 0 ∧
      (∀ j, 0 ≤ cellAvgEulerStep (1 / 20) 1 (uAvg j)
        (blendedFluxPP (θOE j) (αInt j) (hInterfacePlus hAvg bNode j)
          (hInterfaceMinus hAvg bNode j) (rswVelocityU (uAvg j)) (rswVelocityU (uAvg (j - 1)))
          (rswLowFluxLeft 1 0 1 fCor αInt uAvg bNode 0 j) (gHigh j))
        (blendedFluxPP (θOE (j + 1)) (αInt (j + 1)) (hInterfacePlus hAvg bNode (j + 1))
          (hInterfaceMinus hAvg bNode (j + 1)) (rswVelocityU (uAvg (j + 1)))
          (rswVelocityU (uAvg j)) (rswLowFluxRight 1 0 1 fCor αInt uAvg bNode 0 j)
          (gHigh (j + 1))) 0) ∧
      (∀ j, 0 ≤ nodeEulerStep (1 / 20) (uAvg j)
        (blendedResRightPP 1 (θOE j) (αInt j) (hSubcellLeftMinus bNode hAvg bNode j)
          (rswVelocityU (uAvg (j - 1))) (rswLowResRight 1 0 1 fCor αInt uAvg uAvg bNode bNode j)
          (highResRight (rswSignMatrixPos 1 (uAvg j)) 1 gHigh gHigh j))
        (blendedResLeftPP 1 (θOE j) (αInt j) (hSubcellRightPlus bNode hAvg bNode j)
          (rswVelocityU (uAvg j)) (rswLowResLeft 1 0 1 fCor αInt uAvg uAvg bNode bNode j)
          (highResLeft (rswSignMatrixNeg 1 (uAvg j)) 1 gHigh gHigh j)) 0) := by
  intro fCor uAvg bNode hAvg gHigh αInt θOE
  have hw (k : ℤ) : rswWaveSpeed 1 (uAvg k) = 4 := by
    simp only [uAvg, rswWaveSpeed_apply, rswVelocityU_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, max_eq_left (by norm_num : (0 : ℝ) ≤ 4),
      sqrt_eq_of_sq (by norm_num : (0 : ℝ) ≤ 2) (by norm_num : (1 : ℝ) * 4 = 2 ^ 2)]; norm_num
  have hα (k : ℤ) : αInt k = 4 := by dsimp only [αInt]; rw [hw 0, max_self]
  have hOE (k : ℤ) : θOE k ∈ Set.Icc (0 : ℝ) 1 := Set.Ioc_subset_Icc_self
    (effectiveThetaOE_mem_Ioc 1 2 0 (by rw [hα k]; norm_num) (by norm_num) zero_lt_one le_rfl)
  let hv := fun k ↦ abs_rswVelocityU_le_rswWaveSpeed 1 (uAvg k)
  exact ⟨by simp [fCor], by simp [bNode], by simp [uAvg, rswVelocityU_apply],
    by simp [uAvg, rswVelocityV_apply],
    rswBlended_positivity_preserving 1 0 (1 / 20) 1 5 fCor αInt αInt αInt uAvg uAvg bNode bNode 0
      (by norm_num) zero_lt_one (by norm_num)
      (fun k ↦ (hv k).trans (le_max_right _ _)) (fun k ↦ (hv (k - 1)).trans (le_max_left _ _))
      (fun k ↦ by rw [hα k]; norm_num) (fun k ↦ (hv k).trans (le_max_right _ _))
      (fun k ↦ (hv (k - 1)).trans (le_max_left _ _)) (fun k ↦ (hv k).trans (by rw [hw 0, hα k]))
      (fun k ↦ (hv k).trans (le_max_right _ _)) (fun k ↦ by rw [hα k]; norm_num)
      (fun k ↦ by rw [hα k]; norm_num) (fun _ ↦ by norm_num [uAvg]) (fun _ ↦ by norm_num [uAvg])
      θOE θOE θOE gHigh _ _ hOE hOE hOE⟩

/-- Non-vacuity witness instantiating `scLobattoIII_fourth_order_consistency` on a smooth moving
rotating shallow water steady flow over $[0, 1]$ with non-zero velocities `rswVelocityU ≠ 0` and
`rswVelocityV ≠ 0`, non-constant bathymetry slope `dB`, and beta-plane `coriolisLinear 1 1`. -/
theorem rsw_moving_coriolis_scLobattoIII_nonvacuity :
    let fCor := coriolisLinear 1 1; let u : ℝ → Fin 3 → ℝ := fun x ↦ ![1, 1, 1 - x - x ^ 2 / 2]
    let dB : ℝ → ℝ := fun x ↦ (1 + x) * (1 - x - x ^ 2 / 2)
    fCor 0 ≠ fCor 1 ∧ dB 0 ≠ dB 1 ∧ rswVelocityU (u 0) ≠ 0 ∧ rswVelocityV (u 0) ≠ 0 ∧
      (∀ x ∈ Set.Icc (0 : ℝ) 1, 0 < u x 0) ∧ ∃ C_half > 0, ∃ C_full > 0, ∀ N : ℕ, 1 ≤ N →
        let dx := (1 : ℝ) / (N : ℝ)
        (∀ k < N, let j : ℤ := k
          let uQ := (3 / 8 : ℝ) • u (gridNode 0 dx j) + (3 / 4 : ℝ) • u (cellMidpoint 0 dx j) -
            (1 / 8 : ℝ) • u (gridNode 0 dx (j + 1))
          ‖rswFlux 1 (u (cellMidpoint 0 dx j)) - rswFlux 1 (u (gridNode 0 dx j)) -
              scLobattoIIICellHalf (rswSource 1 dB fCor) 0 dx
                (u (gridNode 0 dx j)) uQ (u (cellMidpoint 0 dx j)) j‖ ≤ C_half * dx ^ 4) ∧
        (∑ k ∈ Finset.range N,
          ‖rswFlux 1 (u (gridNode 0 dx ((k : ℤ) + 1))) - rswFlux 1 (u (gridNode 0 dx (k : ℤ))) -
            scLobattoIIICellFull (rswSource 1 dB fCor) 0 dx (u (gridNode 0 dx (k : ℤ)))
              (u (cellMidpoint 0 dx (k : ℤ))) (u (gridNode 0 dx ((k : ℤ) + 1))) (k : ℤ)‖ ≤
          C_full * dx ^ 4) := by
  intro fCor u dB
  have hfu : rswFlux 1 ∘ u = fun y : ℝ ↦ ![(1 : ℝ), 3 / 2, 1 - y - y ^ 2 / 2] := by
    ext y i; fin_cases i
    · simp [Fin.zero_eta, rswFlux_zero, u]
    · simp only [Function.comp_apply, Fin.mk_one, rswFlux_one, u, Matrix.cons_val_zero,
        Matrix.cons_val_one, one_ne_zero, ↓reduceIte]; norm_num
    · change rswFlux 1 (u y) 2 = 1 - y - y ^ 2 / 2; rw [rswFlux_two]
      change (if (1 : ℝ) = 0 then 0 else 1 * (1 - y - y ^ 2 / 2) / 1) = _; norm_num
  have hq_cd : ContDiffOn ℝ 5 (fun x : ℝ ↦ 1 - x - x ^ 2 / 2) (Set.Icc 0 1) := by fun_prop
  have hu_cd : ContDiffOn ℝ 5 u (Set.Icc 0 1) := contDiffOn_pi.mpr fun i ↦ by
    fin_cases i <;> [exact contDiffOn_const; exact contDiffOn_const; exact hq_cd]
  have hfu_cd : ContDiffOn ℝ 5 (rswFlux 1 ∘ u) (Set.Icc 0 1) := by
    rw [hfu]; exact contDiffOn_pi.mpr fun i ↦ by
      fin_cases i <;> [exact contDiffOn_const; exact contDiffOn_const; exact hq_cd]
  have hODE : ∀ x ∈ Set.Icc (0 : ℝ) 1,
      HasDerivAt (rswFlux 1 ∘ u) (rswSource 1 dB fCor (u x) x) x := fun x _ ↦ by
    rw [hfu]; refine hasDerivAt_pi.mpr fun i ↦ ?_; fin_cases i
    · simpa [Fin.zero_eta, rswSource_zero] using hasDerivAt_const x (1 : ℝ)
    · refine (hasDerivAt_const x (3 / 2 : ℝ)).congr_deriv ?_
      simp only [Fin.mk_one, rswSource_one, u, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val,
        dB, fCor, coriolisLinear_apply]; ring
    · refine (((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)).sub
        (((hasDerivAt_id x).pow 2).div_const 2)).congr_deriv ?_
      change 0 - 1 - 2 * x ^ 1 * 1 / 2 = rswSource 1 dB fCor (u x) x 2
      rw [rswSource_two]; change _ = -fCor x * 1; simp only [fCor, coriolisLinear_apply]; ring
  have hLip : ∀ v w : Fin 3 → ℝ, ∀ x ∈ Set.Icc (0 : ℝ) 1,
      ‖rswSource 1 dB fCor v x - rswSource 1 dB fCor w x‖ ≤ 4 * ‖v - w‖ := fun v w x hx ↦
    (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i ↦ by
      have hdB : |dB x| ≤ 2 := by
        rw [abs_le]; dsimp only [dB]; constructor <;> nlinarith [hx.1, hx.2]
      have hfC : |fCor x| ≤ 2 := by
        rw [abs_le]; simp only [fCor, coriolisLinear_apply]; constructor <;> linarith [hx.1, hx.2]
      have hn0 := norm_le_pi_norm (v - w) 0; have hn1 := norm_le_pi_norm (v - w) 1
      have hn2 := norm_le_pi_norm (v - w) 2
      simp only [Pi.sub_apply, Real.norm_eq_abs] at hn0 hn1 hn2; fin_cases i
      · simp [rswSource_zero, norm_nonneg]
      · simp only [Fin.mk_one, Pi.sub_apply, rswSource_one, Real.norm_eq_abs]
        rw [show -1 * v 0 * dB x + fCor x * v 2 - (-1 * w 0 * dB x + fCor x * w 2) =
          -dB x * (v 0 - w 0) + fCor x * (v 2 - w 2) by ring]
        refine (abs_add_le _ _).trans ?_; rw [abs_mul (-dB x), abs_neg, abs_mul (fCor x)]
        nlinarith [abs_nonneg (v 0 - w 0), abs_nonneg (v 2 - w 2)]
      · change |rswSource 1 dB fCor v x 2 - rswSource 1 dB fCor w x 2| ≤ 4 * ‖v - w‖
        rw [rswSource_two, rswSource_two,
          show -fCor x * v 1 - -fCor x * w 1 = -fCor x * (v 1 - w 1) by ring, abs_mul, abs_neg]
        nlinarith [abs_nonneg (v 1 - w 1), norm_nonneg (v - w)]
  obtain ⟨Ch, hCh, Cf, hCf, hmain⟩ :=
    scLobattoIII_fourth_order_consistency (L_S := 4) zero_lt_one hu_cd hfu_cd hODE hLip
  refine ⟨by simp [fCor], by norm_num [dB], by simp [u, rswVelocityU_apply],
    by simp [u, rswVelocityV_apply], fun _ _ ↦ by simp [u], Ch, hCh, Cf, hCf,
    fun N hN ↦ ⟨fun k hk ↦ ?_, ?_⟩⟩
  · simpa [sub_zero] using (hmain N hN).1 k hk
  · simpa [sub_zero, one_mul] using (hmain N hN).2.2

end Papers.arxiv_2510_26862
