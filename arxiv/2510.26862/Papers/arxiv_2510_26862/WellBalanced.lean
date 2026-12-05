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

public import Papers.arxiv_2510_26862.Positivity

import Mathlib.Tactic.Module

/-!
# Still-Water Well-Balancedness and Steady-State Limiter Reduction

Exact still-water equilibrium preservation for first-order hydrostatic Lax–Friedrichs schemes,
high-order sub-cell LobattoIII and source-reformulated LobattoIIIA PAMPA schemes, and blended
positivity-preserving oscillation-eliminating PAMPA updates for `arXiv:2510.26862v1` under
standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2510.26862»`: `IsSVStillWater`, `IsRSWStillWater`,
  `IsSVStillWater.hydrostatic_depths_eq`, `IsRSWStillWater.hydrostatic_depths_eq`,
  `svFirstOrderEulerMap`, `svFirstOrder_preserves_still_water`, `rswFirstOrderEulerMap`,
  `rswFirstOrder_preserves_still_water`, `globalFlux_const_of_cell_increments`,
  `kernel_of_globalFlux_const`, `blendedValue_one`, `steadyIndicatorPhi_eq_zero_of_const`,
  `effectiveThetaOE_eq_one_of_zero`, `svStillWater_ppThetas_eq_one`,
  `rswStillWater_ppThetas_eq_one`, `rmk1_blended_reduces_to_highOrder`, `ppBlendedRHS`,
  `pampaTopographyDeriv`, `pampaTopographyDeriv_eq`, `pampaCellMidpoint`,
  `scLobattoIII_svStillWater_cell_increments`, `scLobattoIII_svStillWater_unclipped_preserved`,
  `scLobattoIII_rswStillWater_unclipped_preserved`, `scLobattoIII_svStillWater_preserved`,
  `scLobattoIII_rswStillWater_preserved`, `lobattoIIIA_hydrostatic_stillWater_const`.

## Source correspondence

- `Abgrall_Liu_Ricchiuto.tex` (`arXiv:2510.26862v1`):
  - Proposition 3.2 `\label{prop:still_low}` (L1125–1128, L1149–1182): `IsSVStillWater`,
    `IsRSWStillWater`, `IsSVStillWater.hydrostatic_depths_eq`,
    `IsRSWStillWater.hydrostatic_depths_eq`, `svFirstOrderEulerMap`, `rswFirstOrderEulerMap`,
    `svFirstOrder_preserves_still_water`, `rswFirstOrder_preserves_still_water`.
  - Remark 3.3 `\label{rmk1}` (L1231–1243): `blendedValue_one`,
    `steadyIndicatorPhi_eq_zero_of_const`, `effectiveThetaOE_eq_one_of_zero`,
    `svStillWater_ppThetas_eq_one`, `rswStillWater_ppThetas_eq_one`,
    `rmk1_blended_reduces_to_highOrder`, `ppBlendedRHS`.
  - Proposition 3.6(1) `\label{prop2}` (L1327–1366): `pampaTopographyDeriv`,
    `pampaTopographyDeriv_eq`, `pampaCellMidpoint`, `scLobattoIII_svStillWater_cell_increments`,
    `scLobattoIII_svStillWater_unclipped_preserved`,
    `scLobattoIII_rswStillWater_unclipped_preserved`, `scLobattoIII_svStillWater_preserved`,
    `scLobattoIII_rswStillWater_preserved`, `lobattoIIIA_hydrostatic_stillWater_const`.

## Formalization notes

1. In Remark 3 `\label{rmk1}` (L1231–1243), at a still-water equilibrium all low-order/high-order
   mass discrepancies vanish identically so all positivity blending weights equal $1$
   unconditionally (`svStillWater_ppThetas_eq_one`, `rswStillWater_ppThetas_eq_one`). For general
   non-constant moving or geostrophic discrete steady states satisfying $\mathbf{G}_j =
   \mathbf{G}_{j+1/2} = \mathbf{G}_{j+1}$, $\theta^{\mathrm{OE}}_{\mathrm{eff}} = 1$ holds
   unconditionally, whereas $\theta_j = \theta_{j\pm 1/2} = 1$ requires the low-order numerical
   diffusion jump to stay within the local positivity budget (`rmk1_blended_reduces_to_highOrder`).
2. In Proposition 4(1) `\label{prop2}` (L1327–1330), the unclipped WB PAMPA scheme preserves still
   water unconditionally for arbitrary topography (`scLobattoIII_svStillWater_unclipped_preserved`,
   `scLobattoIII_rswStillWater_unclipped_preserved`), whereas when the midpoint limiter
   `\label{h_C}` (`pampaCellMidpoint`) is active, its $10^{-13}$ floor perturbs still-water states
   whose raw quadratic midpoint depth satisfies $0 < \mathring{h}_{k+1/2} < \varepsilon_h$, so
   `scLobattoIII_svStillWater_preserved` and `scLobattoIII_rswStillWater_preserved` include the
   non-clipping condition $\mathring{h}_{k+1/2} \ge \varepsilon_h$ (`README.md#formalization-notes`,
   `Errata.lean`).
-/

public section

namespace Papers.arxiv_2510_26862

private theorem ext_fin2 {u v : Fin 2 → ℝ} (h0 : u 0 = v 0) (h1 : u 1 = v 1) : u = v := by
  ext i; fin_cases i
  · exact h0
  · exact h1

private theorem ext_fin3 {u v : Fin 3 → ℝ} (h0 : u 0 = v 0) (h1 : u 1 = v 1) (h2 : u 2 = v 2) :
    u = v := by
  ext i; fin_cases i
  · exact h0
  · exact h1
  · exact h2

/-! ### 1. Still-Water Preservation of the First-Order Schemes -/

/-- Discrete still-water steady state $h \ge 0$, $h + B = w_0$, and $hu = 0$ for Saint–Venant. -/
def IsSVStillWater (w₀ : ℝ) (uN uA : ℤ → Fin 2 → ℝ) (bN bA : ℤ → ℝ) : Prop :=
  ∀ j, 0 ≤ uN j 0 ∧ 0 ≤ uA j 0 ∧ uN j 0 + bN j = w₀ ∧ uA j 0 + bA j = w₀ ∧ uN j 1 = 0 ∧ uA j 1 = 0

@[simp] theorem isSVStillWater_iff (w₀ : ℝ) (uN uA : ℤ → Fin 2 → ℝ) (bN bA : ℤ → ℝ) :
    IsSVStillWater w₀ uN uA bN bA ↔ ∀ j, 0 ≤ uN j 0 ∧ 0 ≤ uA j 0 ∧ uN j 0 + bN j = w₀ ∧
      uA j 0 + bA j = w₀ ∧ uN j 1 = 0 ∧ uA j 1 = 0 := by rfl

/-- Discrete still-water steady state $h \ge 0$, $h + B = w_0$, and $hu = hv = 0$ for rotating
shallow water. -/
def IsRSWStillWater (w₀ : ℝ) (uN uA : ℤ → Fin 3 → ℝ) (bN bA : ℤ → ℝ) : Prop :=
  ∀ j, 0 ≤ uN j 0 ∧ 0 ≤ uA j 0 ∧ uN j 0 + bN j = w₀ ∧ uA j 0 + bA j = w₀ ∧
    uN j 1 = 0 ∧ uA j 1 = 0 ∧ uN j 2 = 0 ∧ uA j 2 = 0

@[simp] theorem isRSWStillWater_iff (w₀ : ℝ) (uN uA : ℤ → Fin 3 → ℝ) (bN bA : ℤ → ℝ) :
    IsRSWStillWater w₀ uN uA bN bA ↔ ∀ j, 0 ≤ uN j 0 ∧ 0 ≤ uA j 0 ∧ uN j 0 + bN j = w₀ ∧
      uA j 0 + bA j = w₀ ∧ uN j 1 = 0 ∧ uA j 1 = 0 ∧ uN j 2 = 0 ∧ uA j 2 = 0 := by rfl

private theorem llf_self {E : Type*} [AddCommGroup E] [Module ℝ E] {f : E → E} {α : ℝ} {uP uM : E}
    (h : uP = uM) : interfaceLLFFlux f α uP uM = f uP := by
  rw [← h, interfaceLLFFlux_apply, sub_self, smul_zero, sub_zero, ← two_smul ℝ (f uP), smul_smul]
  norm_num

private theorem llf_self_right {E : Type*} [AddCommGroup E] [Module ℝ E] {f : E → E} {α : ℝ}
    {uP uM : E} (h : uP = uM) : interfaceLLFFlux f α uP uM = f uM :=
  (llf_self h).trans (congr_arg f h)

private theorem svFlux_of_zero {g : ℝ} {u : Fin 2 → ℝ} (hu : u 1 = 0) :
    svFlux g u = ![0, g / 2 * (u 0) ^ 2] :=
  ext_fin2 (by rw [svFlux_zero, hu]; rfl) (by rw [svFlux_one, hu]; simp)

private theorem manning_of_zero {g n : ℝ} {u : Fin 2 → ℝ} (hu : u 1 = 0) :
    manningFriction g n u = 0 := by rw [manningFriction_apply, hu]; simp

private theorem rswFlux_of_zero {g : ℝ} {u : Fin 3 → ℝ} (hu : u 1 = 0) :
    rswFlux g u = ![0, g / 2 * (u 0) ^ 2, 0] :=
  ext_fin3 (by rw [rswFlux_zero, hu]; rfl) (by rw [rswFlux_one, hu]; simp)
    (by rw [rswFlux_two, hu]; simp)

private theorem hydro_depths_eq {w₀ : ℝ} {hN hA bN bA : ℤ → ℝ}
    (hw : ∀ k, hN k + bN k = w₀ ∧ hA k + bA k = w₀) (j : ℤ) :
    hInterfacePlus hA bA j = hInterfaceMinus hA bA j ∧
    hSubcellRightPlus bN hA bA j = hSubcellRightMinus hN bN bA j ∧
    hSubcellLeftPlus hN bN bA j = hSubcellLeftMinus bN hA bA j :=
  ⟨by simp [hInterfacePlus_apply, hInterfaceMinus_apply, (hw j).2, (hw (j - 1)).2],
   by simp [hSubcellRightPlus_apply, hSubcellRightMinus_apply, (hw j).1, (hw j).2],
   by simp [hSubcellLeftPlus_apply, hSubcellLeftMinus_apply, (hw j).1, (hw (j - 1)).2]⟩

/-- Reconstructed interface and sub-cell water depths coincide at Saint–Venant still water. -/
theorem IsSVStillWater.hydrostatic_depths_eq {w₀ : ℝ} {uN uA : ℤ → Fin 2 → ℝ} {bN bA : ℤ → ℝ}
    (hS : IsSVStillWater w₀ uN uA bN bA) (j : ℤ) :
    hInterfacePlus (uA · 0) bA j = hInterfaceMinus (uA · 0) bA j ∧
    hSubcellRightPlus bN (uA · 0) bA j = hSubcellRightMinus (uN · 0) bN bA j ∧
    hSubcellLeftPlus (uN · 0) bN bA j = hSubcellLeftMinus bN (uA · 0) bA j :=
  hydro_depths_eq (fun k ↦ ⟨(hS k).2.2.1, (hS k).2.2.2.1⟩) j

/-- Reconstructed interface and sub-cell water depths coincide at rotating shallow water still
water. -/
theorem IsRSWStillWater.hydrostatic_depths_eq {w₀ : ℝ} {uN uA : ℤ → Fin 3 → ℝ} {bN bA : ℤ → ℝ}
    (hS : IsRSWStillWater w₀ uN uA bN bA) (j : ℤ) :
    hInterfacePlus (uA · 0) bA j = hInterfaceMinus (uA · 0) bA j ∧
    hSubcellRightPlus bN (uA · 0) bA j = hSubcellRightMinus (uN · 0) bN bA j ∧
    hSubcellLeftPlus (uN · 0) bN bA j = hSubcellLeftMinus bN (uA · 0) bA j :=
  hydro_depths_eq (fun k ↦ ⟨(hS k).2.2.1, (hS k).2.2.2.1⟩) j

private theorem hydro_low_scalar (g : ℝ) (hN hA bN bA : ℤ → ℝ) (j : ℤ) :
    let hP := hInterfacePlus hA bA j; let hM := hInterfaceMinus hA bA (j + 1)
    let hL := hSubcellLeftPlus hN bN bA j; let hR := hSubcellRightMinus hN bN bA j
    g / 2 * hP ^ 2 - g * pairAvg (hA j) hP * pairJump (bA j) (bInterfacePlus hA bA j) =
      g / 2 * (hA j) ^ 2 ∧
    g / 2 * hM ^ 2 + g * pairAvg hM (hA j) * pairJump (bInterfaceMinus hA bA (j + 1)) (bA j) =
      g / 2 * (hA j) ^ 2 ∧
    g / 2 * (hN j) ^ 2 - g / 2 * hL ^ 2 +
      g * pairAvg (hN j) hL * pairJump (bN j) (bSubcellLeftPlus hN bN bA j) = 0 ∧
    g / 2 * hR ^ 2 - g / 2 * (hN j) ^ 2 +
      g * pairAvg hR (hN j) * pairJump (bSubcellRightMinus hN bN bA j) (bN j) = 0 :=
  ⟨by simp [pairAvg_apply, pairJump_apply, hInterfacePlus_apply]; ring,
   by simp [pairAvg_apply, pairJump_apply, hInterfaceMinus_apply]; ring,
   by simp [pairAvg_apply, pairJump_apply, hSubcellLeftPlus_apply]; ring,
   by simp [pairAvg_apply, pairJump_apply, hSubcellRightMinus_apply]; ring⟩

private theorem firstOrder_preserves_of_zero {E : Type*} [AddCommGroup E] [Module ℝ E]
    {dt dx : ℝ} {uN uA fL fR rR rL : ℤ → E} {F : (ℤ → E) × (ℤ → E) → (ℤ → E) × (ℤ → E)}
    (hZ : ∀ j, fR j - fL j = 0 ∧ rR j = 0 ∧ rL j = 0)
    (hF : F (uN, uA) = (fun j ↦ nodeEulerStep dt (uN j) (rR j) (rL j),
      fun j ↦ cellAvgEulerStep dt dx (uA j) (fL j) (fR j))) (N : ℕ) :
    (∀ j, cellAvgSemiDiscreteRHS dx (fL j) (fR j) = 0 ∧ nodeSemiDiscreteRHS (rR j) (rL j) = 0) ∧
    F (uN, uA) = (uN, uA) ∧ F^[N] (uN, uA) = (uN, uA) := by
  have hFix : F (uN, uA) = (uN, uA) := hF.trans (Prod.ext
    (funext fun j ↦ by dsimp only; rw [nodeEulerStep_apply, (hZ j).2.1, (hZ j).2.2]; simp)
    (funext fun j ↦ by dsimp only; rw [cellAvgEulerStep_apply, (hZ j).1]; simp))
  exact ⟨fun j ↦ ⟨by rw [cellAvgSemiDiscreteRHS_apply, (hZ j).1, smul_zero, neg_zero],
    by rw [nodeSemiDiscreteRHS_apply, (hZ j).2.1, (hZ j).2.2, add_zero, neg_zero]⟩,
    hFix, Function.iterate_fixed hFix N⟩

/-- Single forward-Euler step of the first-order Saint–Venant PAMPA scheme. -/
noncomputable def svFirstOrderEulerMap (g n dt dx : ℝ) (αI αL αR bN bA : ℤ → ℝ)
    (rH : ℤ → Fin 2 → ℝ) (s : (ℤ → Fin 2 → ℝ) × (ℤ → Fin 2 → ℝ)) :
    (ℤ → Fin 2 → ℝ) × (ℤ → Fin 2 → ℝ) :=
  (fun j ↦ nodeEulerStep dt (s.1 j) (svLowResRight g n dx αL s.1 s.2 bN bA j)
      (svLowResLeft g n dx αR s.1 s.2 bN bA j),
   fun j ↦ cellAvgEulerStep dt dx (s.2 j) (svLowFluxLeft g n dx αI s.2 bA rH j)
      (svLowFluxRight g n dx αI s.2 bA rH j))

/-- Exact still-water fluxes, zero residuals, and $N$-step invariance for the first-order
Saint–Venant scheme. -/
theorem svFirstOrder_preserves_still_water {w₀ : ℝ} {uN uA : ℤ → Fin 2 → ℝ} {bN bA : ℤ → ℝ}
    (hS : IsSVStillWater w₀ uN uA bN bA) (g n dt dx : ℝ) (αI αL αR : ℤ → ℝ)
    (rH : ℤ → Fin 2 → ℝ) (N : ℕ) :
    (∀ j, let fL := svLowFluxLeft g n dx αI uA bA rH j
      let fR := svLowFluxRight g n dx αI uA bA rH j
      let rR := svLowResRight g n dx αL uN uA bN bA j
      let rL := svLowResLeft g n dx αR uN uA bN bA j
      fL = ![0, g / 2 * (uA j 0) ^ 2] - rH j ∧ fR = ![0, g / 2 * (uA j 0) ^ 2] - rH j ∧
      fR - fL = 0 ∧ rR = 0 ∧ rL = 0 ∧
      cellAvgSemiDiscreteRHS dx fL fR = 0 ∧ nodeSemiDiscreteRHS rR rL = 0) ∧
    svFirstOrderEulerMap g n dt dx αI αL αR bN bA rH (uN, uA) = (uN, uA) ∧
    (svFirstOrderEulerMap g n dt dx αI αL αR bN bA rH)^[N] (uN, uA) = (uN, uA) := by
  have hN1 (k) := (hS k).2.2.2.2.1; have hA1 (k) := (hS k).2.2.2.2.2
  have hD := hS.hydrostatic_depths_eq; let H := hydro_low_scalar g (uN · 0) (uA · 0) bN bA
  have hFL (j) : svLowFluxLeft g n dx αI uA bA rH j = ![0, g / 2 * (uA j 0) ^ 2] - rH j := by
    rw [svLowFluxLeft_apply, llf_self (ext_fin2 (by simpa using (hD j).1) (by simp [hA1])),
      svFlux_of_zero (by simp [hA1]), manning_of_zero (hA1 j), manning_of_zero (by simp [hA1])]
    exact congr_arg (· - rH j) (ext_fin2 (by simp) (by simpa using (H j).1))
  have hFR (j) : svLowFluxRight g n dx αI uA bA rH j = ![0, g / 2 * (uA j 0) ^ 2] - rH j := by
    rw [svLowFluxRight_apply,
      llf_self_right (ext_fin2 (by simpa using (hD (j + 1)).1) (by simp [hA1])),
      svFlux_of_zero (by simp [hA1]), manning_of_zero (by simp [hA1]), manning_of_zero (hA1 j)]
    exact congr_arg (· - rH j) (ext_fin2 (by simp) (by simpa using (H j).2.1))
  have hrR (j) : svLowResRight g n dx αL uN uA bN bA j = 0 := by
    rw [svLowResRight_apply, llf_self (ext_fin2 (by simpa using (hD j).2.2) (by simp [hN1, hA1])),
      svFlux_of_zero (hN1 j), svFlux_of_zero (by simp [hN1]), manning_of_zero (hN1 j),
      manning_of_zero (by simp [hN1])]
    exact (congr_arg ((2 / dx : ℝ) • ·) (ext_fin2 (by simp) (by simpa using (H j).2.2.1))).trans
      (smul_zero _)
  have hrL (j) : svLowResLeft g n dx αR uN uA bN bA j = 0 := by
    rw [svLowResLeft_apply,
      llf_self_right (ext_fin2 (by simpa using (hD j).2.1) (by simp [hA1, hN1])),
      svFlux_of_zero (by simp [hN1]), svFlux_of_zero (hN1 j), manning_of_zero (by simp [hN1]),
      manning_of_zero (hN1 j)]
    exact (congr_arg ((2 / dx : ℝ) • ·) (ext_fin2 (by simp) (by simpa using (H j).2.2.2))).trans
      (smul_zero _)
  have hZ (j) := And.intro (sub_eq_zero.mpr ((hFR j).trans (hFL j).symm))
    (And.intro (hrR j) (hrL j))
  obtain ⟨hRHS, h1, hN⟩ := firstOrder_preserves_of_zero hZ
    (by rfl : svFirstOrderEulerMap g n dt dx αI αL αR bN bA rH (uN, uA) = _) N
  exact ⟨fun j ↦ ⟨hFL j, hFR j, (hZ j).1, hrR j, hrL j, (hRHS j).1, (hRHS j).2⟩, h1, hN⟩

/-- Single forward-Euler step of the first-order rotating shallow water PAMPA scheme. -/
noncomputable def rswFirstOrderEulerMap (g x₀ dt dx : ℝ) (fCor : ℝ → ℝ)
    (αI αL αR bN bA : ℤ → ℝ) (rH : ℤ → Fin 3 → ℝ)
    (s : (ℤ → Fin 3 → ℝ) × (ℤ → Fin 3 → ℝ)) : (ℤ → Fin 3 → ℝ) × (ℤ → Fin 3 → ℝ) :=
  (fun j ↦ nodeEulerStep dt (s.1 j) (rswLowResRight g x₀ dx fCor αL s.1 s.2 bN bA j)
      (rswLowResLeft g x₀ dx fCor αR s.1 s.2 bN bA j),
   fun j ↦ cellAvgEulerStep dt dx (s.2 j) (rswLowFluxLeft g x₀ dx fCor αI s.2 bA rH j)
      (rswLowFluxRight g x₀ dx fCor αI s.2 bA rH j))

/-- Exact still-water fluxes, zero residuals, and $N$-step invariance for the first-order rotating
shallow water scheme. -/
theorem rswFirstOrder_preserves_still_water {w₀ : ℝ} {uN uA : ℤ → Fin 3 → ℝ} {bN bA : ℤ → ℝ}
    (hS : IsRSWStillWater w₀ uN uA bN bA) (g x₀ dt dx : ℝ) (fCor : ℝ → ℝ)
    (αI αL αR : ℤ → ℝ) (rH : ℤ → Fin 3 → ℝ) (N : ℕ) :
    (∀ j, let fL := rswLowFluxLeft g x₀ dx fCor αI uA bA rH j
      let fR := rswLowFluxRight g x₀ dx fCor αI uA bA rH j
      let rR := rswLowResRight g x₀ dx fCor αL uN uA bN bA j
      let rL := rswLowResLeft g x₀ dx fCor αR uN uA bN bA j
      fL = ![0, g / 2 * (uA j 0) ^ 2, 0] - rH j ∧ fR = ![0, g / 2 * (uA j 0) ^ 2, 0] - rH j ∧
      fR - fL = 0 ∧ rR = 0 ∧ rL = 0 ∧
      cellAvgSemiDiscreteRHS dx fL fR = 0 ∧ nodeSemiDiscreteRHS rR rL = 0) ∧
    rswFirstOrderEulerMap g x₀ dt dx fCor αI αL αR bN bA rH (uN, uA) = (uN, uA) ∧
    (rswFirstOrderEulerMap g x₀ dt dx fCor αI αL αR bN bA rH)^[N] (uN, uA) = (uN, uA) := by
  have hN1 (k) := (hS k).2.2.2.2.1; have hA1 (k) := (hS k).2.2.2.2.2.1
  have hN2 (k) := (hS k).2.2.2.2.2.2.1; have hA2 (k) := (hS k).2.2.2.2.2.2.2
  have hD := hS.hydrostatic_depths_eq; let H := hydro_low_scalar g (uN · 0) (uA · 0) bN bA
  have hFL (j) : rswLowFluxLeft g x₀ dx fCor αI uA bA rH j =
      ![0, g / 2 * (uA j 0) ^ 2, 0] - rH j := by
    rw [rswLowFluxLeft_apply,
      llf_self (ext_fin3 (by simpa using (hD j).1) (by simp [hA1]) (by simp [hA2])),
      rswFlux_of_zero (by simp [hA1])]
    exact congr_arg (· - rH j) (ext_fin3 (by simp) (by simpa [hA2] using (H j).1) (by simp [hA1]))
  have hFR (j) : rswLowFluxRight g x₀ dx fCor αI uA bA rH j =
      ![0, g / 2 * (uA j 0) ^ 2, 0] - rH j := by
    rw [rswLowFluxRight_apply,
      llf_self_right (ext_fin3 (by simpa using (hD (j + 1)).1) (by simp [hA1]) (by simp [hA2])),
      rswFlux_of_zero (by simp [hA1])]
    exact congr_arg (· - rH j) (ext_fin3 (by simp) (by simpa [hA2] using (H j).2.1) (by simp [hA1]))
  have hrR (j) : rswLowResRight g x₀ dx fCor αL uN uA bN bA j = 0 := by
    rw [rswLowResRight_apply, llf_self (ext_fin3 (by simpa using (hD j).2.2) (by simp [hN1, hA1])
      (by simp [hN2, hA2])), rswFlux_of_zero (hN1 j), rswFlux_of_zero (by simp [hN1])]
    exact (congr_arg ((2 / dx : ℝ) • ·) (ext_fin3 (by simp) (by simpa [hN2] using (H j).2.2.1)
      (by simp [hN1]))).trans (smul_zero _)
  have hrL (j) : rswLowResLeft g x₀ dx fCor αR uN uA bN bA j = 0 := by
    rw [rswLowResLeft_apply, llf_self_right (ext_fin3 (by simpa using (hD j).2.1)
      (by simp [hA1, hN1]) (by simp [hA2, hN2])), rswFlux_of_zero (by simp [hN1]),
      rswFlux_of_zero (hN1 j)]
    exact (congr_arg ((2 / dx : ℝ) • ·) (ext_fin3 (by simp) (by simpa [hN2] using (H j).2.2.2)
      (by simp [hN1]))).trans (smul_zero _)
  have hZ (j) := And.intro (sub_eq_zero.mpr ((hFR j).trans (hFL j).symm))
    (And.intro (hrR j) (hrL j))
  obtain ⟨hRHS, h1, hN⟩ := firstOrder_preserves_of_zero hZ
    (by rfl : rswFirstOrderEulerMap g x₀ dt dx fCor αI αL αR bN bA rH (uN, uA) = _) N
  exact ⟨fun j ↦ ⟨hFL j, hFR j, (hZ j).1, hrR j, hrL j, (hRHS j).1, (hRHS j).2⟩, h1, hN⟩

/-! ### 2. Steady-State Reduction of Oscillation Damping and Positivity Blending -/

/-- Exact constancy of nodal and midpoint high-order global fluxes whenever cell half-interval and
full-interval source increments match physical flux differences. -/
theorem globalFlux_const_of_cell_increments {E : Type*} [AddCommGroup E] (f : E → E)
    (uN uM cH cF : ℤ → E)
    (hCol : ∀ j, f (uM j) - f (uN j) = cH j ∧ f (uN (j + 1)) - f (uN j) = cF j)
    (j₀ : ℤ) (R₀ : E) (j : ℤ) :
    highGlobalFlux f (uN j) (cumulativeIntSum cF j₀ R₀ j) = highGlobalFlux f (uN j₀) R₀ ∧
    highGlobalFlux f (uM j) (cumulativeIntSum cF j₀ R₀ j + cH j) =
      highGlobalFlux f (uN j₀) R₀ := by
  let gN : ℤ → E := fun k ↦ highGlobalFlux f (uN k) (cumulativeIntSum cF j₀ R₀ k)
  have hStep (k) : gN (k + 1) = gN k := by
    dsimp only [gN]
    rw [highGlobalFlux_apply, highGlobalFlux_apply, cumulativeIntSum_add_one, ← (hCol k).2]; abel
  have hNat (n : ℕ) (k : ℤ) : gN (k + n) = gN k := by
    induction n with | zero => simp | succ m ih => rw [Nat.cast_succ, ← add_assoc, hStep, ih]
  have hNode : gN j = gN j₀ := by
    rcases le_total j₀ j with h | h
    · rw [show j = j₀ + (j - j₀).toNat by omega, hNat]
    · symm; rw [show j₀ = j + (j₀ - j).toNat by omega, hNat]
  have hg₀ : gN j₀ = highGlobalFlux f (uN j₀) R₀ := by dsimp only [gN]; rw [cumulativeIntSum_self]
  exact ⟨hNode.trans hg₀, by rw [← hg₀, ← hNode]; dsimp only [gN]; rw [highGlobalFlux_apply,
    highGlobalFlux_apply, ← (hCol j).1]; abel⟩

/-- Constant nodal and midpoint global fluxes imply zero biased derivatives, zero upwind high-order
residuals, and zero semi-discrete cell-average and point-value right-hand sides. -/
theorem kernel_of_globalFlux_const {n : ℕ} {g₀ : Fin n → ℝ} {gN gH : ℤ → Fin n → ℝ}
    (hC : ∀ j, gN j = g₀ ∧ gH j = g₀) (dx : ℝ) (jPos jNeg : ℤ → Matrix (Fin n) (Fin n) ℝ)
    (j : ℤ) : fdDerivLeftBiased dx gN gH j = 0 ∧ fdDerivRightBiased dx gN gH j = 0 ∧
    highResRight (jPos j) dx gN gH j = 0 ∧ highResLeft (jNeg j) dx gN gH j = 0 ∧
    cellAvgSemiDiscreteRHS dx (gN j) (gN (j + 1)) = 0 ∧
    nodeSemiDiscreteRHS (highResRight (jPos j) dx gN gH j)
      (highResLeft (jNeg j) dx gN gH j) = 0 := by
  have hL : fdDerivLeftBiased dx gN gH j = 0 := by
    rw [fdDerivLeftBiased_apply, (hC (j - 1)).1, (hC (j - 1)).2, (hC j).1]; module
  have hR : fdDerivRightBiased dx gN gH j = 0 := by
    rw [fdDerivRightBiased_apply, (hC j).1, (hC j).2, (hC (j + 1)).1]; module
  have hHR : highResRight (jPos j) dx gN gH j = 0 := by
    rw [highResRight_apply, hL, Matrix.mulVec_zero]
  have hHL : highResLeft (jNeg j) dx gN gH j = 0 := by
    rw [highResLeft_apply, hR, Matrix.mulVec_zero]
  exact ⟨hL, hR, hHR, hHL,
    by rw [cellAvgSemiDiscreteRHS_apply, (hC j).1, (hC (j + 1)).1, sub_self, smul_zero, neg_zero],
    by rw [nodeSemiDiscreteRHS_apply, hHR, hHL, add_zero, neg_zero]⟩

/-- At blending weight $1$, `blendedValue` returns the high-order value. -/
theorem blendedValue_one {E : Type*} [AddCommGroup E] [Module ℝ E] (vLow vHigh : E) :
    blendedValue 1 vLow vHigh = vHigh := by simp [blendedValue_apply]

/-- Local steady indicator vanishes when $\mathbf{G}_j = \mathbf{G}_{j+1/2} = \mathbf{G}_{j+1}$. -/
theorem steadyIndicatorPhi_eq_zero_of_const {n : ℕ} (dx domL : ℝ) (gN gH : ℤ → Fin (n + 2) → ℝ)
    (j : ℤ) (hL : gN j = gH j) (hR : gN (j + 1) = gH j) :
    steadyIndicatorPhi dx domL (gN j 1) (gH j 1) (gN (j + 1) 1) = 0 := by
  rw [steadyIndicatorPhi_apply, hL, hR, sub_self, zero_div, zero_mul]

/-- At zero deviation and $\kappa \ge 1$, smooth cutoff vanishes and `effectiveThetaOE` equals 1. -/
theorem effectiveThetaOE_eq_one_of_zero (C : ℝ) {κ : ℕ} (hκ : 1 ≤ κ) (αC dt dx σC : ℝ) :
    steadyCutoffH C κ 0 = 0 ∧ effectiveThetaOE C κ 0 αC dt dx σC = 1 := by
  have hCut : steadyCutoffH C κ 0 = 0 := by
    rw [steadyCutoffH_apply, mul_zero, zero_pow (by omega), zero_div]
  exact ⟨hCut, by simp only [effectiveThetaOE_apply, hCut,
    (by positivity : (0 : ℝ) ≤ 10 ^ (-3 : ℤ)), ↓reduceIte]⟩

private theorem ppThetas_eq_one_of_zero {dG dR dL : ℝ} (hG : dG = 0) (hR : dR = 0) (hL : dL = 0)
    (dx αI hP hM uR uL αSL hSLP hSLM αSR hSRM hSRP : ℝ) :
    dG = 0 ∧ dR = 0 ∧ dL = 0 ∧ fluxPPTheta αI hP hM uR uL dG = 1 ∧
    paperNodePPThetaRight αSL hSLP uL dR = 1 ∧ paperNodePPThetaLeft αSR hSRM uR dL = 1 ∧
    repairedNodePPThetaRight dx αSL hSLM uL dR = 1 ∧
    repairedNodePPThetaLeft dx αSR hSRP uR dL = 1 := by subst hG hR hL; simp

/-- At any Saint–Venant still-water state, all mass discrepancies vanish and PP weights equal 1. -/
theorem svStillWater_ppThetas_eq_one {w₀ : ℝ} {uN uA : ℤ → Fin 2 → ℝ} {bN bA : ℤ → ℝ}
    (hS : IsSVStillWater w₀ uN uA bN bA) {g₀ : Fin 2 → ℝ} {gN gH : ℤ → Fin 2 → ℝ}
    (hC : ∀ k, gN k = g₀ ∧ gH k = g₀) {rN rH : ℤ → Fin 2 → ℝ} {j : ℤ}
    (hr0 : rN j 0 = rH j 0) (g n dx : ℝ) (jPos jNeg : ℤ → Matrix (Fin 2) (Fin 2) ℝ)
    (αI αL αR : ℤ → ℝ) (hP hM hSLP hSRM hSLM hSRP uR uL : ℝ) :
    let dG1 := highGlobalFlux (svFlux g) (uN j) (rN j) 0 - svLowFluxLeft g n dx αI uA bA rH j 0
    let dPR1 := highResRight (jPos j) dx gN gH j 0 - svLowResRight g n dx αL uN uA bN bA j 0
    let dPL1 := highResLeft (jNeg j) dx gN gH j 0 - svLowResLeft g n dx αR uN uA bN bA j 0
    dG1 = 0 ∧ dPR1 = 0 ∧ dPL1 = 0 ∧ fluxPPTheta (αI j) hP hM uR uL dG1 = 1 ∧
    paperNodePPThetaRight (αL j) hSLP uL dPR1 = 1 ∧ paperNodePPThetaLeft (αR j) hSRM uR dPL1 = 1 ∧
    repairedNodePPThetaRight dx (αL j) hSLM uL dPR1 = 1 ∧
    repairedNodePPThetaLeft dx (αR j) hSRP uR dPL1 = 1 := by
  obtain ⟨hFL, _, _, hRR, hRL, _⟩ :=
    (svFirstOrder_preserves_still_water hS g n 0 dx αI αL αR rH 0).1 j
  obtain ⟨_, _, hHR, hHL, _⟩ := kernel_of_globalFlux_const hC dx jPos jNeg j
  exact ppThetas_eq_one_of_zero (by rw [hFL]; simp [(hS j).2.2.2.2.1, hr0])
    (by rw [hHR, hRR]; simp) (by rw [hHL, hRL]; simp) _ _ _ _ _ _ _ _ _ _ _ _

/-- At any rotating shallow water still-water state, all mass discrepancies vanish and all PP
weights equal 1. -/
theorem rswStillWater_ppThetas_eq_one {w₀ : ℝ} {uN uA : ℤ → Fin 3 → ℝ} {bN bA : ℤ → ℝ}
    (hS : IsRSWStillWater w₀ uN uA bN bA) {g₀ : Fin 3 → ℝ} {gN gH : ℤ → Fin 3 → ℝ}
    (hC : ∀ k, gN k = g₀ ∧ gH k = g₀) {rN rH : ℤ → Fin 3 → ℝ} {j : ℤ}
    (hr0 : rN j 0 = rH j 0) (g x₀ dx : ℝ) (fCor : ℝ → ℝ)
    (jPos jNeg : ℤ → Matrix (Fin 3) (Fin 3) ℝ) (αI αL αR : ℤ → ℝ)
    (hP hM hSLP hSRM hSLM hSRP uR uL : ℝ) :
    let dG1 := highGlobalFlux (rswFlux g) (uN j) (rN j) 0 -
      rswLowFluxLeft g x₀ dx fCor αI uA bA rH j 0
    let dPR1 := highResRight (jPos j) dx gN gH j 0 - rswLowResRight g x₀ dx fCor αL uN uA bN bA j 0
    let dPL1 := highResLeft (jNeg j) dx gN gH j 0 - rswLowResLeft g x₀ dx fCor αR uN uA bN bA j 0
    dG1 = 0 ∧ dPR1 = 0 ∧ dPL1 = 0 ∧ fluxPPTheta (αI j) hP hM uR uL dG1 = 1 ∧
    paperNodePPThetaRight (αL j) hSLP uL dPR1 = 1 ∧ paperNodePPThetaLeft (αR j) hSRM uR dPL1 = 1 ∧
    repairedNodePPThetaRight dx (αL j) hSLM uL dPR1 = 1 ∧
    repairedNodePPThetaLeft dx (αR j) hSRP uR dPL1 = 1 := by
  obtain ⟨hFL, _, _, hRR, hRL, _⟩ :=
    (rswFirstOrder_preserves_still_water hS g x₀ 0 dx fCor αI αL αR rH 0).1 j
  obtain ⟨_, _, hHR, hHL, _⟩ := kernel_of_globalFlux_const hC dx jPos jNeg j
  exact ppThetas_eq_one_of_zero (by rw [hFL]; simp [(hS j).2.2.2.2.1, hr0])
    (by rw [hHR, hRR]; simp) (by rw [hHL, hRL]; simp) _ _ _ _ _ _ _ _ _ _ _ _

private theorem min_one_div_abs_eq_one {A d : ℝ} (h : |d| ≤ A) :
    (if |d| = 0 then 1 else min 1 (A / |d|)) = 1 := by
  split_ifs with hd; · rfl
  exact min_eq_left ((one_le_div (lt_of_le_of_ne (abs_nonneg d) (Ne.symm hd))).mpr h)

/-- Steady-state reduction of the blended PP WB PAMPA scheme under the PP limiter budgets. -/
theorem rmk1_blended_reduces_to_highOrder {n : ℕ} {g₀ : Fin (n + 2) → ℝ}
    {gN gH : ℤ → Fin (n + 2) → ℝ} (hC : ∀ k, gN k = g₀ ∧ gH k = g₀) {C : ℝ} {κ : ℕ} (hκ : 1 ≤ κ)
    (dt dx domL : ℝ) (jPos jNeg : ℤ → Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ)
    (αC σC αI hP hM uR uL dG1 αSL hSLM uAL dPR1 αSR hSRP uAR dPL1 : ℝ)
    (gLowL gLowR resLowR resLowL : Fin (n + 2) → ℝ) (j : ℤ)
    (hBudG : |dG1| ≤ min (αI * (hP / 2) * (1 - uR / αI)) (αI * (hM / 2) * (1 + uL / αI)))
    (hBudR : |(dx / 2) * dPR1| ≤ αSL * ((hSLM / 2) * (1 + uAL / αSL)))
    (hBudL : |(dx / 2) * dPL1| ≤ αSR * ((hSRP / 2) * (1 - uAR / αSR))) :
    let θOE := effectiveThetaOE C κ (steadyIndicatorPhi dx domL (gN j 1) (gH j 1) (gN (j + 1) 1))
      αC dt dx σC
    let θG := fluxPPTheta αI hP hM uR uL dG1
    let θR := repairedNodePPThetaRight dx αSL hSLM uAL dPR1
    let θL := repairedNodePPThetaLeft dx αSR hSRP uAR dPL1
    let hResR := highResRight (jPos j) dx gN gH j; let hResL := highResLeft (jNeg j) dx gN gH j
    θOE = 1 ∧ θG = 1 ∧ θR = 1 ∧ θL = 1 ∧ blendedValue (min θOE θG) gLowL (gN j) = gN j ∧
    blendedValue (min θOE θG) gLowR (gN (j + 1)) = gN (j + 1) ∧
    blendedValue (min θOE θR) resLowR hResR = hResR ∧
    blendedValue (min θOE θL) resLowL hResL = hResL ∧
    cellAvgSemiDiscreteRHS dx (blendedValue (min θOE θG) gLowL (gN j))
      (blendedValue (min θOE θG) gLowR (gN (j + 1))) = 0 ∧
    nodeSemiDiscreteRHS (blendedValue (min θOE θR) resLowR hResR)
      (blendedValue (min θOE θL) resLowL hResL) = 0 := by
  obtain ⟨_, _, hA0, hN0⟩ := (kernel_of_globalFlux_const hC dx jPos jNeg j).2.2
  have hOE : effectiveThetaOE C κ (steadyIndicatorPhi dx domL (gN j 1) (gH j 1) (gN (j + 1) 1))
      αC dt dx σC = 1 := by
    rw [steadyIndicatorPhi_eq_zero_of_const dx domL gN gH j ((hC j).1.trans (hC j).2.symm)
      ((hC (j + 1)).1.trans (hC j).2.symm)]
    exact (effectiveThetaOE_eq_one_of_zero C hκ αC dt dx σC).2
  have hθG : fluxPPTheta αI hP hM uR uL dG1 = 1 := by
    rw [fluxPPTheta_apply]; split_ifs with hd; · rfl
    have hp : 0 < |dG1| := lt_of_le_of_ne (abs_nonneg _) (Ne.symm hd); rw [le_min_iff] at hBudG
    exact min_eq_left (le_min ((one_le_div hp).mpr hBudG.1) ((one_le_div hp).mpr hBudG.2))
  have hθR : repairedNodePPThetaRight dx αSL hSLM uAL dPR1 = 1 := by
    rw [repairedNodePPThetaRight_apply]; exact min_one_div_abs_eq_one hBudR
  have hθL : repairedNodePPThetaLeft dx αSR hSRP uAR dPL1 = 1 := by
    rw [repairedNodePPThetaLeft_apply]; exact min_one_div_abs_eq_one hBudL
  dsimp only; rw [hOE, hθG, hθR, hθL, min_self]
  simp only [blendedValue_one, true_and]; exact ⟨hA0, hN0⟩

/-- Conservative `min`-blended PP WB PAMPA cell-average and point-value semi-discrete right-hand
sides at index $j$, built directly from `blendedFluxPP`, `blendedResRightPP`, and `blendedResLeftPP`
with single-valued interface damping `min (θOE (k - 1)) (θOE k)`. -/
noncomputable def ppBlendedRHS {m : ℕ} (C dt dx domL : ℝ) (κ : ℕ)
    (uA gN gH fLowL fLowR rLowR rLowL : ℤ → Fin (m + 2) → ℝ) (bN bA : ℤ → ℝ)
    (jPos jNeg : ℤ → Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ)
    (αC σC αI αL αR : ℤ → ℝ) (j : ℤ) : (Fin (m + 2) → ℝ) × (Fin (m + 2) → ℝ) :=
  let uV k := if uA k 0 = 0 then 0 else uA k 1 / uA k 0
  let θOE k := effectiveThetaOE C κ
    (steadyIndicatorPhi dx domL (gN k 1) (gH k 1) (gN (k + 1) 1)) (αC k) dt dx (σC k)
  let θOEFlux k := min (θOE (k - 1)) (θOE k)
  let hR := highResRight (jPos j) dx gN gH j; let hL := highResLeft (jNeg j) dx gN gH j
  (cellAvgSemiDiscreteRHS dx
     (blendedFluxPP (θOEFlux j) (αI j) (hInterfacePlus (uA · 0) bA j)
       (hInterfaceMinus (uA · 0) bA j) (uV j) (uV (j - 1)) (fLowL j) (gN j))
     (blendedFluxPP (θOEFlux (j + 1)) (αI (j + 1)) (hInterfacePlus (uA · 0) bA (j + 1))
       (hInterfaceMinus (uA · 0) bA (j + 1)) (uV (j + 1)) (uV j) (fLowR j) (gN (j + 1))),
   nodeSemiDiscreteRHS
     (blendedResRightPP dx (θOE (j - 1)) (αL j) (hSubcellLeftMinus bN (uA · 0) bA j)
       (uV (j - 1)) (rLowR j) hR)
     (blendedResLeftPP dx (θOE j) (αR j) (hSubcellRightPlus bN (uA · 0) bA j)
       (uV j) (rLowL j) hL))

theorem ppBlendedRHS_apply {m : ℕ} (C dt dx domL : ℝ) (κ : ℕ)
    (uA gN gH fLowL fLowR rLowR rLowL : ℤ → Fin (m + 2) → ℝ) (bN bA : ℤ → ℝ)
    (jPos jNeg : ℤ → Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ)
    (αC σC αI αL αR : ℤ → ℝ) (j : ℤ) :
    ppBlendedRHS C dt dx domL κ uA gN gH fLowL fLowR rLowR rLowL bN bA jPos jNeg
      αC σC αI αL αR j =
      let uV k := if uA k 0 = 0 then 0 else uA k 1 / uA k 0
      let θOE k := effectiveThetaOE C κ
        (steadyIndicatorPhi dx domL (gN k 1) (gH k 1) (gN (k + 1) 1)) (αC k) dt dx (σC k)
      let θOEFlux k := min (θOE (k - 1)) (θOE k)
      let hR := highResRight (jPos j) dx gN gH j; let hL := highResLeft (jNeg j) dx gN gH j
      (cellAvgSemiDiscreteRHS dx
         (blendedFluxPP (θOEFlux j) (αI j) (hInterfacePlus (uA · 0) bA j)
           (hInterfaceMinus (uA · 0) bA j) (uV j) (uV (j - 1)) (fLowL j) (gN j))
         (blendedFluxPP (θOEFlux (j + 1)) (αI (j + 1)) (hInterfacePlus (uA · 0) bA (j + 1))
           (hInterfaceMinus (uA · 0) bA (j + 1)) (uV (j + 1)) (uV j) (fLowR j) (gN (j + 1))),
       nodeSemiDiscreteRHS
         (blendedResRightPP dx (θOE (j - 1)) (αL j) (hSubcellLeftMinus bN (uA · 0) bA j)
           (uV (j - 1)) (rLowR j) hR)
         (blendedResLeftPP dx (θOE j) (αR j) (hSubcellRightPlus bN (uA · 0) bA j)
           (uV j) (rLowL j) hL)) := by rfl

/-! ### 3. Preservation of High-Order Still-Water States -/

/-- Spatial derivative $B_{\mathrm{h}}'(x)$ of the PAMPA quadratic topography on $K_{j+1/2}$. -/
noncomputable def pampaTopographyDeriv (x₀ dx : ℝ) (bN bA : ℤ → ℝ) (j : ℤ) (x : ℝ) : ℝ :=
  deriv (pampaCellEval x₀ dx (bN j) (bA j) (bN (j + 1)) j) x

/-- Explicit polynomial formula for `pampaTopographyDeriv` in local reference coordinate $\xi$. -/
theorem pampaTopographyDeriv_eq (x₀ dx : ℝ) (bN bA : ℤ → ℝ) (j : ℤ) (x : ℝ) :
    pampaTopographyDeriv x₀ dx bN bA j x =
      (let ξ := (x - gridNode x₀ dx j) / dx
       ((6 * ξ - 4) * bN j + (6 * ξ - 2) * bN (j + 1) + (-12 * ξ + 6) * bA j) / dx) := by
  let ξ := (x - gridNode x₀ dx j) / dx
  have hξ : HasDerivAt (fun y ↦ (y - gridNode x₀ dx j) / dx) (1 / dx) x :=
    ((hasDerivAt_id x).sub_const (gridNode x₀ dx j)).div_const dx
  have h1 := (hasDerivAt_const x (1 : ℝ)).sub hξ
  have h2 := (hasDerivAt_const x (1 : ℝ)).sub (hξ.const_mul 3)
  have hD : HasDerivAt (pampaCellEval x₀ dx (bN j) (bA j) (bN (j + 1)) j)
      (((0 - 1 / dx) * (1 - 3 * ξ) + (1 - ξ) * (0 - 3 * (1 / dx))) * bN j +
       (1 / dx * (3 * ξ - 2) + ξ * (3 * (1 / dx))) * bN (j + 1) +
       (6 * (1 / dx) * (1 - ξ) + 6 * ξ * (0 - 1 / dx)) * bA j) x := by
    convert (((h1.mul h2).mul_const (bN j)).add ((hξ.mul ((hξ.const_mul 3).sub_const 2)).mul_const
      (bN (j + 1)))).add (((hξ.const_mul 6).mul h1).mul_const (bA j)) using 1
    ext y; simp [smul_eq_mul]
  rw [pampaTopographyDeriv, hD.deriv]; dsimp only [ξ]; ring

/-- Positivity-limited PAMPA cell midpoint state $\mathbf{u}_{k+1/2}$ on element $K_{k+1/2}$. -/
noncomputable def pampaCellMidpoint {n : ℕ} (uN uA : ℤ → Fin (n + 1) → ℝ) (k : ℤ) :
    Fin (n + 1) → ℝ :=
  pampaLimitedMidpoint (pampaMidpointEta (uA k 0) (pampaRawMidpoint (uN k) (uA k) (uN (k + 1)) 0)
    (pampaMidpointEps (uA k 0))) (uN k) (uA k) (uN (k + 1))

@[simp] theorem pampaCellMidpoint_apply {n : ℕ} (uN uA : ℤ → Fin (n + 1) → ℝ) (k : ℤ) :
    pampaCellMidpoint uN uA k =
      pampaLimitedMidpoint (pampaMidpointEta (uA k 0)
        (pampaRawMidpoint (uN k) (uA k) (uN (k + 1)) 0) (pampaMidpointEps (uA k 0)))
        (uN k) (uA k) (uN (k + 1)) := by rfl

private theorem pampaCellMidpoint_eq_raw {n : ℕ} {uN uA : ℤ → Fin (n + 1) → ℝ} {k : ℤ}
    (hWet : pampaMidpointEps (uA k 0) ≤ pampaRawMidpoint (uN k) (uA k) (uN (k + 1)) 0) :
    pampaCellMidpoint uN uA k = pampaRawMidpoint (uN k) (uA k) (uN (k + 1)) := by
  dsimp only [pampaCellMidpoint]
  simp only [pampaMidpointEta_apply, hWet, ↓reduceIte, pampaLimitedMidpoint_apply]; simp

private theorem pampaRawMidpoint_apply_pi {n : ℕ} (uL uA uR : Fin n → ℝ) (i : Fin n) :
    pampaRawMidpoint uL uA uR i = pampaRawMidpoint (uL i) (uA i) (uR i) := by
  simp only [pampaRawMidpoint_apply, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]

private theorem pampaQuarterPoint_apply_pi {n : ℕ} (uL uA uR : Fin n → ℝ) (i : Fin n) :
    pampaQuarterPoint uL uA uR i = pampaQuarterPoint (uL i) (uA i) (uR i) := by
  simp only [pampaQuarterPoint_apply, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]

private theorem hydrostatic_scLobattoIII_scalar (w₀ g x₀ dx : ℝ) (hdx : dx ≠ 0) (bN bA : ℤ → ℝ)
    (j : ℤ) (hL hA hR : ℝ) (hbL : bN j = w₀ - hL) (hbA : bA j = w₀ - hA)
    (hbR : bN (j + 1) = w₀ - hR) :
    let hM := pampaRawMidpoint hL hA hR; let hQ := pampaQuarterPoint hL hA hR
    let s h x := -g * h * pampaTopographyDeriv x₀ dx bN bA j x
    scLobattoIIICellHalf s x₀ dx hL hQ hM j = g / 2 * (hM ^ 2 - hL ^ 2) ∧
    scLobattoIIICellFull s x₀ dx hL hM hR j = g / 2 * (hR ^ 2 - hL ^ 2) :=
  ⟨by simp only [scLobattoIIICellHalf_apply, pampaRawMidpoint_apply, pampaQuarterPoint_apply,
        pampaTopographyDeriv_eq, gridNode_apply, cellQuarter_apply, cellMidpoint_apply,
        smul_eq_mul, hbL, hbA, hbR]; field_simp [hdx]; ring,
   by simp only [scLobattoIIICellFull_apply, pampaRawMidpoint_apply, pampaTopographyDeriv_eq,
        gridNode_apply, cellMidpoint_apply, smul_eq_mul, hbL, hbA, hbR, Int.cast_add,
        Int.cast_one]; field_simp [hdx]; ring⟩

private theorem scLobattoIII_pi_single_one {m : ℕ} (S : (Fin (m + 2) → ℝ) → ℝ → Fin (m + 2) → ℝ)
    (s : ℝ → ℝ → ℝ) {x₀ dx : ℝ} {uL uQ uM uR : Fin (m + 2) → ℝ} {j : ℤ}
    (hL : ∀ x, S uL x = Pi.single 1 (s (uL 0) x)) (hQ : ∀ x, S uQ x = Pi.single 1 (s (uQ 0) x))
    (hM : ∀ x, S uM x = Pi.single 1 (s (uM 0) x)) (hR : ∀ x, S uR x = Pi.single 1 (s (uR 0) x)) :
    scLobattoIIICellHalf S x₀ dx uL uQ uM j =
      Pi.single 1 (scLobattoIIICellHalf s x₀ dx (uL 0) (uQ 0) (uM 0) j) ∧
    scLobattoIIICellFull S x₀ dx uL uM uR j =
      Pi.single 1 (scLobattoIIICellFull s x₀ dx (uL 0) (uM 0) (uR 0) j) :=
  ⟨by ext i; by_cases hi : i = 1
      · subst hi; simp [scLobattoIIICellHalf_apply, hL, hQ, hM]
      · simp [scLobattoIIICellHalf_apply, hL, hQ, hM, hi],
   by ext i; by_cases hi : i = 1
      · subst hi; simp [scLobattoIIICellFull_apply, hL, hM, hR]
      · simp [scLobattoIIICellFull_apply, hL, hM, hR, hi]⟩

/-- Exact cubic hydrostatic quadrature of `scLobattoIIICellHalf` and `scLobattoIIICellFull` at
Saint–Venant still water. -/
theorem scLobattoIII_svStillWater_cell_increments {w₀ g n x₀ dx : ℝ} (hdx : dx ≠ 0)
    {uN uA : ℤ → Fin 2 → ℝ} {bN bA : ℤ → ℝ} (hS : IsSVStillWater w₀ uN uA bN bA) (j : ℤ) :
    let uM := pampaRawMidpoint (uN j) (uA j) (uN (j + 1))
    let uQ := pampaQuarterPoint (uN j) (uA j) (uN (j + 1))
    let S := svSource g n (pampaTopographyDeriv x₀ dx bN bA j)
    scLobattoIIICellHalf S x₀ dx (uN j) uQ uM j = ![0, g / 2 * ((uM 0) ^ 2 - (uN j 0) ^ 2)] ∧
    scLobattoIIICellFull S x₀ dx (uN j) uM (uN (j + 1)) j =
      ![0, g / 2 * ((uN (j + 1) 0) ^ 2 - (uN j 0) ^ 2)] := by
  intro uM uQ S
  obtain ⟨hH, hF⟩ := hydrostatic_scLobattoIII_scalar w₀ g x₀ dx hdx bN bA j (uN j 0) (uA j 0)
    (uN (j + 1) 0) (by linarith [(hS j).2.2.1]) (by linarith [(hS j).2.2.2.1])
    (by linarith [(hS (j + 1)).2.2.1])
  have hs (u : Fin 2 → ℝ) (hu : u 1 = 0) (x : ℝ) :
      S u x = Pi.single 1 (-g * u 0 * pampaTopographyDeriv x₀ dx bN bA j x) :=
    ext_fin2 (by simp [S]) (by dsimp only [S]; rw [svSource_one, manning_of_zero hu]; simp)
  have huM1 : uM 1 = 0 := by
    dsimp only [uM]; rw [pampaRawMidpoint_apply_pi]
    simp [(hS j).2.2.2.2.1, (hS j).2.2.2.2.2, (hS (j + 1)).2.2.2.2.1]
  have huQ1 : uQ 1 = 0 := by
    dsimp only [uQ]; rw [pampaQuarterPoint_apply_pi]
    simp [(hS j).2.2.2.2.1, (hS j).2.2.2.2.2, (hS (j + 1)).2.2.2.2.1]
  obtain ⟨vH, vF⟩ := scLobattoIII_pi_single_one S
    (fun h x ↦ -g * h * pampaTopographyDeriv x₀ dx bN bA j x)
    (hs _ (hS j).2.2.2.2.1) (hs _ huQ1) (hs _ huM1) (hs _ (hS (j + 1)).2.2.2.2.1)
  exact ⟨vH.trans (ext_fin2 (by simp)
      (by dsimp only [uM, uQ]
          rw [Pi.single_eq_same, pampaRawMidpoint_apply_pi, pampaQuarterPoint_apply_pi, hH]; simp)),
    vF.trans (ext_fin2 (by simp)
      (by dsimp only [uM]; rw [Pi.single_eq_same, pampaRawMidpoint_apply_pi, hF]; simp))⟩

private theorem rswStillWater_collocation {w₀ g x₀ dx : ℝ} (hdx : dx ≠ 0) (fCor : ℝ → ℝ)
    {uN uA : ℤ → Fin 3 → ℝ} {bN bA : ℤ → ℝ} (hS : IsRSWStillWater w₀ uN uA bN bA) (k : ℤ) :
    let uM := pampaRawMidpoint (uN k) (uA k) (uN (k + 1))
    let cH := scLobattoIIICellHalf (rswSource g (pampaTopographyDeriv x₀ dx bN bA k) fCor) x₀ dx
      (uN k) (pampaQuarterPoint (uN k) (uA k) (uN (k + 1))) uM k
    let cF := scLobattoIIICellFull (rswSource g (pampaTopographyDeriv x₀ dx bN bA k) fCor) x₀ dx
      (uN k) uM (uN (k + 1)) k
    rswFlux g uM - rswFlux g (uN k) = cH ∧ rswFlux g (uN (k + 1)) - rswFlux g (uN k) = cF := by
  intro uM cH cF
  have hN1 (i) := (hS i).2.2.2.2.1; have hA1 := (hS k).2.2.2.2.2.1
  have hN2 (i) := (hS i).2.2.2.2.2.2.1; have hA2 := (hS k).2.2.2.2.2.2.2
  have hm1 : uM 1 = 0 := by
    dsimp only [uM]; rw [pampaRawMidpoint_apply_pi]; simp [hN1 k, hA1, hN1 (k + 1)]
  have hm2 : uM 2 = 0 := by
    dsimp only [uM]; rw [pampaRawMidpoint_apply_pi]; simp [hN2 k, hA2, hN2 (k + 1)]
  have hq1 : pampaQuarterPoint (uN k) (uA k) (uN (k + 1)) 1 = 0 := by
    rw [pampaQuarterPoint_apply_pi]; simp [hN1 k, hA1, hN1 (k + 1)]
  have hq2 : pampaQuarterPoint (uN k) (uA k) (uN (k + 1)) 2 = 0 := by
    rw [pampaQuarterPoint_apply_pi]; simp [hN2 k, hA2, hN2 (k + 1)]
  have hs (u : Fin 3 → ℝ) (hu1 : u 1 = 0) (hu2 : u 2 = 0) (x : ℝ) :
      rswSource g (pampaTopographyDeriv x₀ dx bN bA k) fCor u x =
        Pi.single 1 (-g * u 0 * pampaTopographyDeriv x₀ dx bN bA k x) :=
    ext_fin3 (by simp) (by simp [hu2]) (by simp [hu1])
  obtain ⟨hH, hF⟩ := hydrostatic_scLobattoIII_scalar w₀ g x₀ dx hdx bN bA k (uN k 0) (uA k 0)
    (uN (k + 1) 0) (by linarith [(hS k).2.2.1]) (by linarith [(hS k).2.2.2.1])
    (by linarith [(hS (k + 1)).2.2.1])
  obtain ⟨vH, vF⟩ := scLobattoIII_pi_single_one
    (rswSource g (pampaTopographyDeriv x₀ dx bN bA k) fCor)
    (fun h x ↦ -g * h * pampaTopographyDeriv x₀ dx bN bA k x)
    (hs _ (hN1 k) (hN2 k)) (hs _ hq1 hq2) (hs _ hm1 hm2) (hs _ (hN1 (k + 1)) (hN2 (k + 1)))
  dsimp only [cH, cF]
  rw [rswFlux_of_zero hm1, rswFlux_of_zero (hN1 k), rswFlux_of_zero (hN1 (k + 1)), vH, vF]
  exact ⟨ext_fin3 (by simp)
      (by dsimp only [uM]
          rw [Pi.single_eq_same, pampaRawMidpoint_apply_pi, pampaQuarterPoint_apply_pi, hH]
          simp; ring)
      (by simp),
    ext_fin3 (by simp)
      (by dsimp only [uM]; rw [Pi.single_eq_same, pampaRawMidpoint_apply_pi, hF]; simp; ring)
      (by simp)⟩

/-- Unconditional Saint–Venant still-water preservation for the unclipped WB PAMPA scheme with
sub-cell LobattoIII global flux quadrature and arbitrary topography. -/
theorem scLobattoIII_svStillWater_unclipped_preserved {w₀ g n x₀ dx : ℝ} (hdx : dx ≠ 0)
    {uN uA : ℤ → Fin 2 → ℝ} {bN bA : ℤ → ℝ} (hS : IsSVStillWater w₀ uN uA bN bA)
    (j₀ : ℤ) (R₀ : Fin 2 → ℝ) (jPos jNeg : ℤ → Matrix (Fin 2) (Fin 2) ℝ) (j : ℤ) :
    let uM k := pampaRawMidpoint (uN k) (uA k) (uN (k + 1))
    let cH k := scLobattoIIICellHalf (svSource g n (pampaTopographyDeriv x₀ dx bN bA k)) x₀ dx
      (uN k) (pampaQuarterPoint (uN k) (uA k) (uN (k + 1))) (uM k) k
    let cF k := scLobattoIIICellFull (svSource g n (pampaTopographyDeriv x₀ dx bN bA k)) x₀ dx
      (uN k) (uM k) (uN (k + 1)) k
    let rN := cumulativeIntSum cF j₀ R₀; let gN k := highGlobalFlux (svFlux g) (uN k) (rN k)
    let gH k := highGlobalFlux (svFlux g) (uM k) (rN k + cH k)
    gN j = ![-R₀ 0, g / 2 * (uN j₀ 0) ^ 2 - R₀ 1] ∧
    gH j = ![-R₀ 0, g / 2 * (uN j₀ 0) ^ 2 - R₀ 1] ∧
    cellAvgSemiDiscreteRHS dx (gN j) (gN (j + 1)) = 0 ∧
    nodeSemiDiscreteRHS (highResRight (jPos j) dx gN gH j)
      (highResLeft (jNeg j) dx gN gH j) = 0 := by
  intro uM cH cF rN gN gH
  have hCol (k) : svFlux g (uM k) - svFlux g (uN k) = cH k ∧
      svFlux g (uN (k + 1)) - svFlux g (uN k) = cF k := by
    have hm1 : uM k 1 = 0 := by
      dsimp only [uM]; rw [pampaRawMidpoint_apply_pi]
      simp [(hS k).2.2.2.2.1, (hS k).2.2.2.2.2, (hS (k + 1)).2.2.2.2.1]
    obtain ⟨hH, hF⟩ := scLobattoIII_svStillWater_cell_increments (n := n) hdx hS k
    exact ⟨by dsimp only [cH, uM]
              rw [svFlux_of_zero hm1, svFlux_of_zero (hS k).2.2.2.2.1, hH]
              exact ext_fin2 (by simp) (by dsimp only [uM]; simp; ring),
      by dsimp only [cF, uM]
         rw [svFlux_of_zero (hS (k + 1)).2.2.2.2.1, svFlux_of_zero (hS k).2.2.2.2.1, hF]
         exact ext_fin2 (by simp) (by simp; ring)⟩
  have hg₀ : highGlobalFlux (svFlux g) (uN j₀) R₀ = ![-R₀ 0, g / 2 * (uN j₀ 0) ^ 2 - R₀ 1] := by
    rw [highGlobalFlux_apply, svFlux_of_zero (hS j₀).2.2.2.2.1]; exact ext_fin2 (by simp) (by simp)
  have hInc := globalFlux_const_of_cell_increments (svFlux g) uN uM cH cF hCol j₀ R₀
  have hCV (k) : gN k = ![-R₀ 0, g / 2 * (uN j₀ 0) ^ 2 - R₀ 1] ∧
      gH k = ![-R₀ 0, g / 2 * (uN j₀ 0) ^ 2 - R₀ 1] := ⟨(hInc k).1.trans hg₀, (hInc k).2.trans hg₀⟩
  obtain ⟨_, _, hA0, hN0⟩ := (kernel_of_globalFlux_const hCV dx jPos jNeg j).2.2
  exact ⟨(hCV j).1, (hCV j).2, hA0, hN0⟩

/-- Unconditional rotating shallow water still-water preservation for the unclipped WB PAMPA scheme
with sub-cell LobattoIII global flux quadrature and arbitrary topography and Coriolis profile. -/
theorem scLobattoIII_rswStillWater_unclipped_preserved {w₀ g x₀ dx : ℝ} (hdx : dx ≠ 0)
    (fCor : ℝ → ℝ) {uN uA : ℤ → Fin 3 → ℝ} {bN bA : ℤ → ℝ}
    (hS : IsRSWStillWater w₀ uN uA bN bA) (j₀ : ℤ) (R₀ : Fin 3 → ℝ)
    (jPos jNeg : ℤ → Matrix (Fin 3) (Fin 3) ℝ) (j : ℤ) :
    let uM k := pampaRawMidpoint (uN k) (uA k) (uN (k + 1))
    let cH k := scLobattoIIICellHalf (rswSource g (pampaTopographyDeriv x₀ dx bN bA k) fCor) x₀ dx
      (uN k) (pampaQuarterPoint (uN k) (uA k) (uN (k + 1))) (uM k) k
    let cF k := scLobattoIIICellFull (rswSource g (pampaTopographyDeriv x₀ dx bN bA k) fCor) x₀ dx
      (uN k) (uM k) (uN (k + 1)) k
    let rN := cumulativeIntSum cF j₀ R₀; let gN k := highGlobalFlux (rswFlux g) (uN k) (rN k)
    let gH k := highGlobalFlux (rswFlux g) (uM k) (rN k + cH k)
    gN j = ![-R₀ 0, g / 2 * (uN j₀ 0) ^ 2 - R₀ 1, -R₀ 2] ∧
    gH j = ![-R₀ 0, g / 2 * (uN j₀ 0) ^ 2 - R₀ 1, -R₀ 2] ∧
    cellAvgSemiDiscreteRHS dx (gN j) (gN (j + 1)) = 0 ∧
    nodeSemiDiscreteRHS (highResRight (jPos j) dx gN gH j)
      (highResLeft (jNeg j) dx gN gH j) = 0 := by
  intro uM cH cF rN gN gH
  have hCol := rswStillWater_collocation (g := g) (x₀ := x₀) hdx fCor hS
  have hg₀ : highGlobalFlux (rswFlux g) (uN j₀) R₀ =
      ![-R₀ 0, g / 2 * (uN j₀ 0) ^ 2 - R₀ 1, -R₀ 2] := by
    rw [highGlobalFlux_apply, rswFlux_of_zero (hS j₀).2.2.2.2.1]
    exact ext_fin3 (by simp) (by simp) (by simp)
  have hInc := globalFlux_const_of_cell_increments (rswFlux g) uN uM cH cF hCol j₀ R₀
  have hCV (k) : gN k = ![-R₀ 0, g / 2 * (uN j₀ 0) ^ 2 - R₀ 1, -R₀ 2] ∧
      gH k = ![-R₀ 0, g / 2 * (uN j₀ 0) ^ 2 - R₀ 1, -R₀ 2] :=
    ⟨(hInc k).1.trans hg₀, (hInc k).2.trans hg₀⟩
  obtain ⟨_, _, hA0, hN0⟩ := (kernel_of_globalFlux_const hCV dx jPos jNeg j).2.2
  exact ⟨(hCV j).1, (hCV j).2, hA0, hN0⟩

private theorem stillWater_preserved_core {m : ℕ} (f : (Fin (m + 2) → ℝ) → Fin (m + 2) → ℝ)
    (uN uA uM cH cF fLowL fLowR rLowR rLowL : ℤ → Fin (m + 2) → ℝ) (bN bA : ℤ → ℝ)
    (j₀ : ℤ) (R₀ g₀ : Fin (m + 2) → ℝ)
    (hCol : ∀ k, f (uM k) - f (uN k) = cH k ∧ f (uN (k + 1)) - f (uN k) = cF k)
    (hg₀ : highGlobalFlux f (uN j₀) R₀ = g₀)
    (hLow0 : ∀ k, fLowL k 0 = g₀ 0 ∧ fLowR k 0 = g₀ 0 ∧ rLowR k 0 = 0 ∧ rLowL k 0 = 0)
    {C dt dx domL : ℝ} {κ : ℕ} (hκ : 1 ≤ κ) (jPos jNeg : ℤ → Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ)
    (αC σC αI αL αR : ℤ → ℝ) (j : ℤ) :
    let rN := cumulativeIntSum cF j₀ R₀; let gN k := highGlobalFlux f (uN k) (rN k)
    let gH k := highGlobalFlux f (uM k) (rN k + cH k)
    gN j = g₀ ∧ gH j = g₀ ∧ cellAvgSemiDiscreteRHS dx (gN j) (gN (j + 1)) = 0 ∧
    nodeSemiDiscreteRHS (highResRight (jPos j) dx gN gH j)
      (highResLeft (jNeg j) dx gN gH j) = 0 ∧
    ppBlendedRHS C dt dx domL κ uA gN gH fLowL fLowR rLowR rLowL bN bA jPos jNeg
      αC σC αI αL αR j = (0, 0) := by
  intro rN gN gH
  have hInc := globalFlux_const_of_cell_increments f uN uM cH cF hCol j₀ R₀
  have hCV (k) : gN k = g₀ ∧ gH k = g₀ := ⟨(hInc k).1.trans hg₀, (hInc k).2.trans hg₀⟩
  obtain ⟨hHR, hHL, hA0, hN0⟩ := (kernel_of_globalFlux_const hCV dx jPos jNeg j).2.2
  have hOE (k) : effectiveThetaOE C κ
      (steadyIndicatorPhi dx domL (gN k 1) (gH k 1) (gN (k + 1) 1)) (αC k) dt dx (σC k) = 1 := by
    rw [steadyIndicatorPhi_eq_zero_of_const dx domL gN gH k
      ((hCV k).1.trans (hCV k).2.symm) ((hCV (k + 1)).1.trans (hCV k).2.symm)]
    exact (effectiveThetaOE_eq_one_of_zero C hκ (αC k) dt dx (σC k)).2
  have hdGL : gN j 0 - fLowL j 0 = 0 := by rw [(hCV j).1, (hLow0 j).1, sub_self]
  have hdGR : gN (j + 1) 0 - fLowR j 0 = 0 := by rw [(hCV (j + 1)).1, (hLow0 j).2.1, sub_self]
  exact ⟨(hCV j).1, (hCV j).2, hA0, hN0, Prod.ext
    (by dsimp only [ppBlendedRHS]; rw [blendedFluxPP_apply, blendedFluxPP_apply, hdGL, hdGR]
        simp only [hOE, fluxPPTheta_apply, abs_zero, ↓reduceIte, min_self, blendedValue_one]
        exact hA0)
    (by dsimp only [ppBlendedRHS]; rw [blendedResRightPP_apply, blendedResLeftPP_apply,
          hOE (j - 1), hOE j,
          show highResRight (jPos j) dx gN gH j 0 - rLowR j 0 = 0 by
            rw [hHR]; simp [(hLow0 j).2.2.1],
          show highResLeft (jNeg j) dx gN gH j 0 - rLowL j 0 = 0 by
            rw [hHL]; simp [(hLow0 j).2.2.2]]
        simp only [repairedNodePPThetaRight_apply, repairedNodePPThetaLeft_apply, mul_zero,
          abs_zero, ↓reduceIte, min_self, blendedValue_one]; exact hN0)⟩

/-- Exact Saint–Venant still-water preservation for the midpoint-limited blended PP WB PAMPA scheme
using sub-cell LobattoIII global flux quadrature when the raw quadratic midpoint depth is above the
`pampaMidpointEps` floor (`README.md#formalization-notes`). -/
theorem scLobattoIII_svStillWater_preserved {w₀ g n x₀ dt dx domL C : ℝ} {κ : ℕ} (hdx : dx ≠ 0)
    (hκ : 1 ≤ κ) {uN uA : ℤ → Fin 2 → ℝ} {bN bA : ℤ → ℝ} (hS : IsSVStillWater w₀ uN uA bN bA)
    (hWet : ∀ k, pampaMidpointEps (uA k 0) ≤ pampaRawMidpoint (uN k) (uA k) (uN (k + 1)) 0)
    (j₀ : ℤ) (R₀ : Fin 2 → ℝ)
    (jPos jNeg : ℤ → Matrix (Fin 2) (Fin 2) ℝ) (αC σC αI αL αR : ℤ → ℝ) (j : ℤ) :
    let uM := pampaCellMidpoint uN uA
    let cH k := scLobattoIIICellHalf (svSource g n (pampaTopographyDeriv x₀ dx bN bA k)) x₀ dx
      (uN k) (pampaQuarterPoint (uN k) (uA k) (uN (k + 1))) (uM k) k
    let cF k := scLobattoIIICellFull (svSource g n (pampaTopographyDeriv x₀ dx bN bA k)) x₀ dx
      (uN k) (uM k) (uN (k + 1)) k
    let rN := cumulativeIntSum cF j₀ R₀; let rH k := rN k + cH k
    let gN k := highGlobalFlux (svFlux g) (uN k) (rN k)
    let gH k := highGlobalFlux (svFlux g) (uM k) (rH k)
    gN j = ![-R₀ 0, g / 2 * (uN j₀ 0) ^ 2 - R₀ 1] ∧
    gH j = ![-R₀ 0, g / 2 * (uN j₀ 0) ^ 2 - R₀ 1] ∧
    cellAvgSemiDiscreteRHS dx (gN j) (gN (j + 1)) = 0 ∧
    nodeSemiDiscreteRHS (highResRight (jPos j) dx gN gH j)
      (highResLeft (jNeg j) dx gN gH j) = 0 ∧
    ppBlendedRHS C dt dx domL κ uA gN gH (svLowFluxLeft g n dx αI uA bA rH)
      (svLowFluxRight g n dx αI uA bA rH) (svLowResRight g n dx αL uN uA bN bA)
      (svLowResLeft g n dx αR uN uA bN bA) bN bA jPos jNeg αC σC αI αL αR j = (0, 0) := by
  intro uM cH cF rN rH gN gH
  have hCol (k) : svFlux g (uM k) - svFlux g (uN k) = cH k ∧
      svFlux g (uN (k + 1)) - svFlux g (uN k) = cF k := by
    have hm := pampaCellMidpoint_eq_raw (hWet k)
    have hm1 : uM k 1 = 0 := by
      dsimp only [uM]; rw [hm, pampaRawMidpoint_apply_pi]
      simp [(hS k).2.2.2.2.1, (hS k).2.2.2.2.2, (hS (k + 1)).2.2.2.2.1]
    obtain ⟨hH, hF⟩ := scLobattoIII_svStillWater_cell_increments (n := n) hdx hS k
    exact ⟨by dsimp only [cH, uM]
              rw [svFlux_of_zero hm1, svFlux_of_zero (hS k).2.2.2.2.1, hm, hH]
              exact ext_fin2 (by simp) (by dsimp only [uM]; rw [hm]; simp; ring),
      by dsimp only [cF, uM]
         rw [svFlux_of_zero (hS (k + 1)).2.2.2.2.1, svFlux_of_zero (hS k).2.2.2.2.1, hm, hF]
         exact ext_fin2 (by simp) (by simp; ring)⟩
  have hg₀ : highGlobalFlux (svFlux g) (uN j₀) R₀ = ![-R₀ 0, g / 2 * (uN j₀ 0) ^ 2 - R₀ 1] := by
    rw [highGlobalFlux_apply, svFlux_of_zero (hS j₀).2.2.2.2.1]; exact ext_fin2 (by simp) (by simp)
  have hInc := globalFlux_const_of_cell_increments (svFlux g) uN uM cH cF hCol j₀ R₀
  exact stillWater_preserved_core (svFlux g) uN uA uM cH cF
    (svLowFluxLeft g n dx αI uA bA rH) (svLowFluxRight g n dx αI uA bA rH)
    (svLowResRight g n dx αL uN uA bN bA) (svLowResLeft g n dx αR uN uA bN bA) bN bA
    j₀ R₀ ![-R₀ 0, g / 2 * (uN j₀ 0) ^ 2 - R₀ 1] hCol hg₀
    (fun k ↦ by
      have hm1 : uM k 1 = 0 := by
        dsimp only [uM]; rw [pampaCellMidpoint_eq_raw (hWet k), pampaRawMidpoint_apply_pi]
        simp [(hS k).2.2.2.2.1, (hS k).2.2.2.2.2, (hS (k + 1)).2.2.2.2.1]
      have hgHk := congr_fun ((hInc k).2.trans hg₀) 0
      rw [highGlobalFlux_apply, svFlux_of_zero hm1] at hgHk
      simp only [Pi.sub_apply, Matrix.cons_val_zero, zero_sub] at hgHk
      obtain ⟨hFL, hFR, _, hRR, hRL, _⟩ :=
        (svFirstOrder_preserves_still_water hS g n 0 dx αI αL αR rH 0).1 k
      exact ⟨by rw [hFL]; simpa [rH, rN] using hgHk, by rw [hFR]; simpa [rH, rN] using hgHk,
        by rw [hRR]; rfl, by rw [hRL]; rfl⟩)
    hκ jPos jNeg αC σC αI αL αR j

/-- Exact rotating shallow water still-water preservation for the midpoint-limited blended PP WB
PAMPA scheme using sub-cell LobattoIII global flux quadrature when the raw quadratic midpoint depth
is above the `pampaMidpointEps` floor (`README.md#formalization-notes`). -/
theorem scLobattoIII_rswStillWater_preserved {w₀ g x₀ dt dx domL C : ℝ} {κ : ℕ} (hdx : dx ≠ 0)
    (hκ : 1 ≤ κ) (fCor : ℝ → ℝ) {uN uA : ℤ → Fin 3 → ℝ} {bN bA : ℤ → ℝ}
    (hS : IsRSWStillWater w₀ uN uA bN bA)
    (hWet : ∀ k, pampaMidpointEps (uA k 0) ≤ pampaRawMidpoint (uN k) (uA k) (uN (k + 1)) 0)
    (j₀ : ℤ) (R₀ : Fin 3 → ℝ)
    (jPos jNeg : ℤ → Matrix (Fin 3) (Fin 3) ℝ) (αC σC αI αL αR : ℤ → ℝ) (j : ℤ) :
    let uM := pampaCellMidpoint uN uA
    let cH k := scLobattoIIICellHalf (rswSource g (pampaTopographyDeriv x₀ dx bN bA k) fCor) x₀ dx
      (uN k) (pampaQuarterPoint (uN k) (uA k) (uN (k + 1))) (uM k) k
    let cF k := scLobattoIIICellFull (rswSource g (pampaTopographyDeriv x₀ dx bN bA k) fCor) x₀ dx
      (uN k) (uM k) (uN (k + 1)) k
    let rN := cumulativeIntSum cF j₀ R₀; let rH k := rN k + cH k
    let gN k := highGlobalFlux (rswFlux g) (uN k) (rN k)
    let gH k := highGlobalFlux (rswFlux g) (uM k) (rH k)
    gN j = ![-R₀ 0, g / 2 * (uN j₀ 0) ^ 2 - R₀ 1, -R₀ 2] ∧
    gH j = ![-R₀ 0, g / 2 * (uN j₀ 0) ^ 2 - R₀ 1, -R₀ 2] ∧
    cellAvgSemiDiscreteRHS dx (gN j) (gN (j + 1)) = 0 ∧
    nodeSemiDiscreteRHS (highResRight (jPos j) dx gN gH j)
      (highResLeft (jNeg j) dx gN gH j) = 0 ∧
    ppBlendedRHS C dt dx domL κ uA gN gH (rswLowFluxLeft g x₀ dx fCor αI uA bA rH)
      (rswLowFluxRight g x₀ dx fCor αI uA bA rH) (rswLowResRight g x₀ dx fCor αL uN uA bN bA)
      (rswLowResLeft g x₀ dx fCor αR uN uA bN bA) bN bA jPos jNeg αC σC αI αL αR j = (0, 0) := by
  intro uM cH cF rN rH gN gH
  have hCol (k) : rswFlux g (uM k) - rswFlux g (uN k) = cH k ∧
      rswFlux g (uN (k + 1)) - rswFlux g (uN k) = cF k := by
    have hm := pampaCellMidpoint_eq_raw (hWet k)
    simpa only [cH, cF, uM, hm] using rswStillWater_collocation (g := g) (x₀ := x₀) hdx fCor hS k
  have hg₀ : highGlobalFlux (rswFlux g) (uN j₀) R₀ =
      ![-R₀ 0, g / 2 * (uN j₀ 0) ^ 2 - R₀ 1, -R₀ 2] := by
    rw [highGlobalFlux_apply, rswFlux_of_zero (hS j₀).2.2.2.2.1]
    exact ext_fin3 (by simp) (by simp) (by simp)
  have hInc := globalFlux_const_of_cell_increments (rswFlux g) uN uM cH cF hCol j₀ R₀
  exact stillWater_preserved_core (rswFlux g) uN uA uM cH cF
    (rswLowFluxLeft g x₀ dx fCor αI uA bA rH) (rswLowFluxRight g x₀ dx fCor αI uA bA rH)
    (rswLowResRight g x₀ dx fCor αL uN uA bN bA) (rswLowResLeft g x₀ dx fCor αR uN uA bN bA)
    bN bA j₀ R₀ ![-R₀ 0, g / 2 * (uN j₀ 0) ^ 2 - R₀ 1, -R₀ 2] hCol hg₀
    (fun k ↦ by
      have hm1 : uM k 1 = 0 := by
        dsimp only [uM]; rw [pampaCellMidpoint_eq_raw (hWet k), pampaRawMidpoint_apply_pi]
        simp [(hS k).2.2.2.2.1, (hS k).2.2.2.2.2.1, (hS (k + 1)).2.2.2.2.1]
      have hgHk := congr_fun ((hInc k).2.trans hg₀) 0
      rw [highGlobalFlux_apply, rswFlux_of_zero hm1] at hgHk
      simp only [Pi.sub_apply, Matrix.cons_val_zero, zero_sub] at hgHk
      obtain ⟨hFL, hFR, _, hRR, hRL, _⟩ :=
        (rswFirstOrder_preserves_still_water hS g x₀ 0 dx fCor αI αL αR rH 0).1 k
      exact ⟨by rw [hFL]; simpa [rH, rN] using hgHk, by rw [hFR]; simpa [rH, rN] using hgHk,
        by rw [hRR]; rfl, by rw [hRL]; rfl⟩)
    hκ jPos jNeg αC σC αI αL αR j

/-- LobattoIIIA hydrostatic source reformulation $-g w B_x + g(B^2/2)_x$ preserves still water. -/
theorem lobattoIIIA_hydrostatic_stillWater_const {w₀ g x₀ dx : ℝ} (hdx : dx ≠ 0)
    {uN uA : ℤ → Fin 2 → ℝ} {bN bA : ℤ → ℝ} (hS : IsSVStillWater w₀ uN uA bN bA)
    (j₀ : ℤ) (R₀ : Fin 2 → ℝ) :
    let uM k := pampaRawMidpoint (uN k) (uA k) (uN (k + 1))
    let bM k := pampaRawMidpoint (bN k) (bA k) (bN (k + 1))
    let wS k (w x : ℝ) := -g * w * pampaTopographyDeriv x₀ dx bN bA k x
    let cH (k : ℤ) : Fin 2 → ℝ := ![0, lobattoIIIACellHalf (wS k) x₀ dx (uN k 0 + bN k)
      (uM k 0 + bM k) (uN (k + 1) 0 + bN (k + 1)) k + g / 2 * ((bM k) ^ 2 - (bN k) ^ 2)]
    let cF (k : ℤ) : Fin 2 → ℝ := ![0, lobattoIIIACellFull (wS k) x₀ dx (uN k 0 + bN k)
      (uM k 0 + bM k) (uN (k + 1) 0 + bN (k + 1)) k + g / 2 * ((bN (k + 1)) ^ 2 - (bN k) ^ 2)]
    let rN := cumulativeIntSum cF j₀ R₀; let gN k := highGlobalFlux (svFlux g) (uN k) (rN k)
    let gH k := highGlobalFlux (svFlux g) (uM k) (rN k + cH k)
    ∀ j, gN j = gN j₀ ∧ gH j = gN j₀ := by
  intro uM bM wS cH cF rN gN gH j
  have hCol (k) : svFlux g (uM k) - svFlux g (uN k) = cH k ∧
      svFlux g (uN (k + 1)) - svFlux g (uN k) = cF k := by
    have hm1 : uM k 1 = 0 := by
      dsimp only [uM]; rw [pampaRawMidpoint_apply_pi]
      simp [(hS k).2.2.2.2.1, (hS k).2.2.2.2.2, (hS (k + 1)).2.2.2.2.1]
    have hmW : uM k 0 + bM k = w₀ := by
      dsimp only [uM, bM]; rw [pampaRawMidpoint_apply_pi]
      simp only [pampaRawMidpoint_apply, smul_eq_mul]
      linarith [(hS k).2.2.1, (hS k).2.2.2.1, (hS (k + 1)).2.2.1]
    have hLinH : lobattoIIIACellHalf (wS k) x₀ dx w₀ w₀ w₀ k = -g * w₀ * (bM k - bN k) := by
      dsimp only [bM, wS]; simp only [lobattoIIIACellHalf_apply, pampaRawMidpoint_apply,
        pampaTopographyDeriv_eq, gridNode_apply, cellMidpoint_apply, smul_eq_mul, Int.cast_add,
        Int.cast_one]; field_simp [hdx]; ring
    have hLinF : lobattoIIIACellFull (wS k) x₀ dx w₀ w₀ w₀ k = -g * w₀ * (bN (k + 1) - bN k) := by
      dsimp only [wS]; simp only [lobattoIIIACellFull_apply, pampaTopographyDeriv_eq,
        gridNode_apply, cellMidpoint_apply, smul_eq_mul, Int.cast_add, Int.cast_one]
      field_simp [hdx]; ring
    rw [svFlux_of_zero hm1, svFlux_of_zero (hS k).2.2.2.2.1,
      svFlux_of_zero (hS (k + 1)).2.2.2.2.1]
    refine ⟨ext_fin2 (by simp [cH]) ?_, ext_fin2 (by simp [cF]) ?_⟩
    · dsimp only [cH]; rw [(hS k).2.2.1, hmW, (hS (k + 1)).2.2.1, hLinH]
      simp only [Pi.sub_apply, Matrix.cons_val_one, Matrix.cons_val_zero,
        show uM k 0 = w₀ - bM k by linarith,
        show uN k 0 = w₀ - bN k by linarith [(hS k).2.2.1]]; ring
    · dsimp only [cF]; rw [(hS k).2.2.1, hmW, (hS (k + 1)).2.2.1, hLinF]
      simp only [Pi.sub_apply, Matrix.cons_val_one, Matrix.cons_val_zero,
        show uN (k + 1) 0 = w₀ - bN (k + 1) by linarith [(hS (k + 1)).2.2.1],
        show uN k 0 = w₀ - bN k by linarith [(hS k).2.2.1]]; ring
  simpa [gN, gH, rN, cumulativeIntSum_self] using
    globalFlux_const_of_cell_increments (svFlux g) uN uM cH cF hCol j₀ R₀ j

end Papers.arxiv_2510_26862
