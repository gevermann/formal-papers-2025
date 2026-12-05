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

import Mathlib.Tactic.Module

/-!
# Moving Equilibria Super-Consistency and Fourth-Order Convergence

Exact preservation in the high-order WB PAMPA kernel, local fourth-order half-cell collocation
defect bounds, and discrete-Gronwall fourth-order nodal convergence of LobattoIIIA and sub-cell
LobattoIII moving equilibria for `arXiv:2510.26862v1` under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2510.26862»`: `IsLobattoIIIAMovingEquilibrium`,
  `IsLobattoIIIAMovingEquilibriumOn`, `IsLobattoIIIAMovingEquilibrium.on_mesh`,
  `IsScLobattoIIIMovingEquilibrium`, `IsScLobattoIIIMovingEquilibriumOn`,
  `IsScLobattoIIIMovingEquilibrium.on_mesh`, `lobattoIIIAMovingEquilibrium_in_kernel`,
  `scLobattoIIIMovingEquilibrium_in_kernel`, `norm_lobattoIIIACellHalf_defect_le`,
  `movingEquilibrium_nodal_error_of_flux_error`,
  `lobattoIIIAMovingEquilibrium_fourthOrder_accuracy`,
  `scLobattoIIIMovingEquilibrium_fourthOrder_accuracy`.

## Source correspondence

- `Abgrall_Liu_Ricchiuto.tex` (`arXiv:2510.26862v1`):
  - Proposition 3.4 `\label{prop3}` & `\label{eq:flux-ode}` (L1245–1276):
    `IsLobattoIIIAMovingEquilibrium`, `IsLobattoIIIAMovingEquilibriumOn`,
    `IsLobattoIIIAMovingEquilibrium.on_mesh`, `IsScLobattoIIIMovingEquilibrium`,
    `IsScLobattoIIIMovingEquilibriumOn`, `IsScLobattoIIIMovingEquilibrium.on_mesh`,
    `lobattoIIIAMovingEquilibrium_in_kernel`, `scLobattoIIIMovingEquilibrium_in_kernel`,
    `norm_lobattoIIIACellHalf_defect_le`, `movingEquilibrium_nodal_error_of_flux_error`,
    `lobattoIIIAMovingEquilibrium_fourthOrder_accuracy`,
    `scLobattoIIIMovingEquilibrium_fourthOrder_accuracy`.
-/

public section

namespace Papers.arxiv_2510_26862

/-! ### 1. Exact Kernel Preservation of Discrete Moving Equilibria -/

/-- Discrete moving equilibrium from LobattoIIIA collocation of $\mathbf{f}' = \mathbf{S}$. -/
def IsLobattoIIIAMovingEquilibrium {E : Type*} [AddCommGroup E] [Module ℝ E] (f : E → E)
    (S : E → ℝ → E) (x₀ dx : ℝ) (uN uM : ℤ → E) : Prop :=
  ∀ j : ℤ, f (uM j) - f (uN j) = lobattoIIIACellHalf S x₀ dx (uN j) (uM j) (uN (j + 1)) j ∧
    f (uN (j + 1)) - f (uN j) = lobattoIIIACellFull S x₀ dx (uN j) (uM j) (uN (j + 1)) j

@[simp] theorem isLobattoIIIAMovingEquilibrium_iff {E : Type*} [AddCommGroup E] [Module ℝ E]
    (f : E → E) (S : E → ℝ → E) (x₀ dx : ℝ) (uN uM : ℤ → E) :
    IsLobattoIIIAMovingEquilibrium f S x₀ dx uN uM ↔ ∀ j : ℤ,
      f (uM j) - f (uN j) = lobattoIIIACellHalf S x₀ dx (uN j) (uM j) (uN (j + 1)) j ∧
      f (uN (j + 1)) - f (uN j) = lobattoIIIACellFull S x₀ dx (uN j) (uM j) (uN (j + 1)) j := by rfl

/-- Mesh-localized LobattoIIIA moving equilibrium on the $N$ cells $0 \le k < N$ of $[a, b]$. -/
def IsLobattoIIIAMovingEquilibriumOn {E : Type*} [AddCommGroup E] [Module ℝ E] (N : ℕ) (f : E → E)
    (S : E → ℝ → E) (x₀ dx : ℝ) (uN uM : ℤ → E) : Prop :=
  ∀ k : ℕ, k < N →
    f (uM (k : ℤ)) - f (uN (k : ℤ)) =
      lobattoIIIACellHalf S x₀ dx (uN (k : ℤ)) (uM (k : ℤ)) (uN ((k : ℤ) + 1)) (k : ℤ) ∧
    f (uN ((k : ℤ) + 1)) - f (uN (k : ℤ)) =
      lobattoIIIACellFull S x₀ dx (uN (k : ℤ)) (uM (k : ℤ)) (uN ((k : ℤ) + 1)) (k : ℤ)

@[simp] theorem isLobattoIIIAMovingEquilibriumOn_iff {E : Type*} [AddCommGroup E] [Module ℝ E]
    (N : ℕ) (f : E → E) (S : E → ℝ → E) (x₀ dx : ℝ) (uN uM : ℤ → E) :
    IsLobattoIIIAMovingEquilibriumOn N f S x₀ dx uN uM ↔ ∀ k : ℕ, k < N →
      f (uM (k : ℤ)) - f (uN (k : ℤ)) =
        lobattoIIIACellHalf S x₀ dx (uN (k : ℤ)) (uM (k : ℤ)) (uN ((k : ℤ) + 1)) (k : ℤ) ∧
      f (uN ((k : ℤ) + 1)) - f (uN (k : ℤ)) =
        lobattoIIIACellFull S x₀ dx (uN (k : ℤ)) (uM (k : ℤ)) (uN ((k : ℤ) + 1)) (k : ℤ) := by rfl

/-- Restriction of a global `IsLobattoIIIAMovingEquilibrium` to an $N$-cell interval mesh. -/
theorem IsLobattoIIIAMovingEquilibrium.on_mesh {E : Type*} [AddCommGroup E] [Module ℝ E]
    {f : E → E} {S : E → ℝ → E} {x₀ dx : ℝ} {uN uM : ℤ → E}
    (h : IsLobattoIIIAMovingEquilibrium f S x₀ dx uN uM) (N : ℕ) :
    IsLobattoIIIAMovingEquilibriumOn N f S x₀ dx uN uM := fun k _ ↦ h (k : ℤ)

/-- Discrete moving equilibrium from sub-cell LobattoIII collocation of
$\mathbf{f}' = \mathbf{S}$. -/
def IsScLobattoIIIMovingEquilibrium {E : Type*} [AddCommGroup E] [Module ℝ E] (f : E → E)
    (S : E → ℝ → E) (x₀ dx : ℝ) (uN uA uM : ℤ → E) : Prop :=
  ∀ j : ℤ, pampaRawMidpoint (uN j) (uA j) (uN (j + 1)) = uM j ∧
    f (uM j) - f (uN j) = scLobattoIIICellHalf S x₀ dx (uN j)
      (pampaQuarterPoint (uN j) (uA j) (uN (j + 1))) (uM j) j ∧
    f (uN (j + 1)) - f (uN j) = scLobattoIIICellFull S x₀ dx (uN j) (uM j) (uN (j + 1)) j

@[simp] theorem isScLobattoIIIMovingEquilibrium_iff {E : Type*} [AddCommGroup E] [Module ℝ E]
    (f : E → E) (S : E → ℝ → E) (x₀ dx : ℝ) (uN uA uM : ℤ → E) :
    IsScLobattoIIIMovingEquilibrium f S x₀ dx uN uA uM ↔ ∀ j : ℤ,
      pampaRawMidpoint (uN j) (uA j) (uN (j + 1)) = uM j ∧
      f (uM j) - f (uN j) = scLobattoIIICellHalf S x₀ dx (uN j)
        (pampaQuarterPoint (uN j) (uA j) (uN (j + 1))) (uM j) j ∧
      f (uN (j + 1)) - f (uN j) = scLobattoIIICellFull S x₀ dx (uN j) (uM j) (uN (j + 1)) j := by
  rfl

/-- Mesh-localized sub-cell LobattoIII moving equilibrium on the $N$ cells $0 \le k < N$ of
$[a, b]$. -/
def IsScLobattoIIIMovingEquilibriumOn {E : Type*} [AddCommGroup E] [Module ℝ E] (N : ℕ) (f : E → E)
    (S : E → ℝ → E) (x₀ dx : ℝ) (uN uA uM : ℤ → E) : Prop :=
  ∀ k : ℕ, k < N →
    pampaRawMidpoint (uN (k : ℤ)) (uA (k : ℤ)) (uN ((k : ℤ) + 1)) = uM (k : ℤ) ∧
    f (uM (k : ℤ)) - f (uN (k : ℤ)) = scLobattoIIICellHalf S x₀ dx (uN (k : ℤ))
      (pampaQuarterPoint (uN (k : ℤ)) (uA (k : ℤ)) (uN ((k : ℤ) + 1))) (uM (k : ℤ)) (k : ℤ) ∧
    f (uN ((k : ℤ) + 1)) - f (uN (k : ℤ)) =
      scLobattoIIICellFull S x₀ dx (uN (k : ℤ)) (uM (k : ℤ)) (uN ((k : ℤ) + 1)) (k : ℤ)

@[simp] theorem isScLobattoIIIMovingEquilibriumOn_iff {E : Type*} [AddCommGroup E] [Module ℝ E]
    (N : ℕ) (f : E → E) (S : E → ℝ → E) (x₀ dx : ℝ) (uN uA uM : ℤ → E) :
    IsScLobattoIIIMovingEquilibriumOn N f S x₀ dx uN uA uM ↔ ∀ k : ℕ, k < N →
      pampaRawMidpoint (uN (k : ℤ)) (uA (k : ℤ)) (uN ((k : ℤ) + 1)) = uM (k : ℤ) ∧
      f (uM (k : ℤ)) - f (uN (k : ℤ)) = scLobattoIIICellHalf S x₀ dx (uN (k : ℤ))
        (pampaQuarterPoint (uN (k : ℤ)) (uA (k : ℤ)) (uN ((k : ℤ) + 1))) (uM (k : ℤ)) (k : ℤ) ∧
      f (uN ((k : ℤ) + 1)) - f (uN (k : ℤ)) =
        scLobattoIIICellFull S x₀ dx (uN (k : ℤ)) (uM (k : ℤ)) (uN ((k : ℤ) + 1)) (k : ℤ) := by
  rfl

/-- Restriction of a global `IsScLobattoIIIMovingEquilibrium` to an $N$-cell interval mesh. -/
theorem IsScLobattoIIIMovingEquilibrium.on_mesh {E : Type*} [AddCommGroup E] [Module ℝ E]
    {f : E → E} {S : E → ℝ → E} {x₀ dx : ℝ} {uN uA uM : ℤ → E}
    (h : IsScLobattoIIIMovingEquilibrium f S x₀ dx uN uA uM) (N : ℕ) :
    IsScLobattoIIIMovingEquilibriumOn N f S x₀ dx uN uA uM := fun k _ ↦ h (k : ℤ)

/-- LobattoIIIA discrete moving equilibria have constant global fluxes and zero semi-discrete
right-hand sides. -/
theorem lobattoIIIAMovingEquilibrium_in_kernel {n : ℕ} {f : (Fin n → ℝ) → Fin n → ℝ}
    {S : (Fin n → ℝ) → ℝ → Fin n → ℝ} {x₀ dx : ℝ} {uN uM : ℤ → Fin n → ℝ}
    (hEq : IsLobattoIIIAMovingEquilibrium f S x₀ dx uN uM) (j₀ : ℤ) (R₀ : Fin n → ℝ)
    (jPos jNeg : ℤ → Matrix (Fin n) (Fin n) ℝ) (j : ℤ) :
    let cF k := lobattoIIIACellFull S x₀ dx (uN k) (uM k) (uN (k + 1)) k
    let cH k := lobattoIIIACellHalf S x₀ dx (uN k) (uM k) (uN (k + 1)) k
    let rN := cumulativeIntSum cF j₀ R₀; let gN k := highGlobalFlux f (uN k) (rN k)
    let gH k := highGlobalFlux f (uM k) (rN k + cH k)
    (gN j = gN j₀ ∧ gH j = gN j₀) ∧ fdDerivLeftBiased dx gN gH j = 0 ∧
    fdDerivRightBiased dx gN gH j = 0 ∧ highResRight (jPos j) dx gN gH j = 0 ∧
    highResLeft (jNeg j) dx gN gH j = 0 ∧ cellAvgSemiDiscreteRHS dx (gN j) (gN (j + 1)) = 0 ∧
    nodeSemiDiscreteRHS (highResRight (jPos j) dx gN gH j)
      (highResLeft (jNeg j) dx gN gH j) = 0 := by
  intro cF cH rN gN gH
  have hC (k) : gN k = gN j₀ ∧ gH k = gN j₀ := by
    simpa [gN, gH, rN, cumulativeIntSum_self] using
      globalFlux_const_of_cell_increments f uN uM cH cF hEq j₀ R₀ k
  exact ⟨hC j, kernel_of_globalFlux_const hC dx jPos jNeg j⟩

/-- Sub-cell LobattoIII discrete moving equilibria have constant global fluxes and zero
semi-discrete right-hand sides. -/
theorem scLobattoIIIMovingEquilibrium_in_kernel {n : ℕ} {f : (Fin n → ℝ) → Fin n → ℝ}
    {S : (Fin n → ℝ) → ℝ → Fin n → ℝ} {x₀ dx : ℝ} {uN uA uM : ℤ → Fin n → ℝ}
    (hEq : IsScLobattoIIIMovingEquilibrium f S x₀ dx uN uA uM) (j₀ : ℤ) (R₀ : Fin n → ℝ)
    (jPos jNeg : ℤ → Matrix (Fin n) (Fin n) ℝ) (j : ℤ) :
    let cF k := scLobattoIIICellFull S x₀ dx (uN k) (uM k) (uN (k + 1)) k
    let cH k := scLobattoIIICellHalf S x₀ dx (uN k)
      (pampaQuarterPoint (uN k) (uA k) (uN (k + 1))) (uM k) k
    let rN := cumulativeIntSum cF j₀ R₀; let gN k := highGlobalFlux f (uN k) (rN k)
    let gH k := highGlobalFlux f (uM k) (rN k + cH k)
    (gN j = gN j₀ ∧ gH j = gN j₀) ∧ fdDerivLeftBiased dx gN gH j = 0 ∧
    fdDerivRightBiased dx gN gH j = 0 ∧ highResRight (jPos j) dx gN gH j = 0 ∧
    highResLeft (jNeg j) dx gN gH j = 0 ∧ cellAvgSemiDiscreteRHS dx (gN j) (gN (j + 1)) = 0 ∧
    nodeSemiDiscreteRHS (highResRight (jPos j) dx gN gH j)
      (highResLeft (jNeg j) dx gN gH j) = 0 := by
  intro cF cH rN gN gH
  have hC (k) : gN k = gN j₀ ∧ gH k = gN j₀ := by
    simpa [gN, gH, rN, cumulativeIntSum_self] using
      globalFlux_const_of_cell_increments f uN uM cH cF (fun m ↦ (hEq m).2) j₀ R₀ k
  exact ⟨hC j, kernel_of_globalFlux_const hC dx jPos jNeg j⟩

/-! ### 2. Fourth-Order Consistency and Discrete-Gronwall Convergence of Moving Equilibria -/

section GronwallConvergence

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem norm_sub_taylor_two_le {g : ℝ → E} {a b M y δ : ℝ} (_hab : a ≤ b)
    (hg : ContDiffOn ℝ 3 g (Set.Icc a b)) (hy : y ∈ Set.Icc a b) (hδ : y - a = δ)
    (hM : ∀ z ∈ Set.Icc a b, ‖iteratedDerivWithin 3 g (Set.Icc a b) z‖ ≤ M) :
    ‖g y - (g a + δ • iteratedDerivWithin 1 g (Set.Icc a b) a +
        (δ ^ 2 / 2) • iteratedDerivWithin 2 g (Set.Icc a b) a)‖ ≤ M * δ ^ 3 / 2 := by
  have h := taylor_mean_remainder_bound hg hy hM
  rw [taylor_within_apply, hδ, show (Nat.factorial 2 : ℝ) = 2 by norm_num] at h
  refine (le_of_eq (congrArg norm (congrArg (g y - ·) ?_))).trans h
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    Nat.factorial, Nat.cast_one, inv_one, pow_zero, mul_one, pow_one, one_mul,
    iteratedDerivWithin_zero]; module

/-- Local fourth-order half-cell LobattoIIIA consistency defect: bounded by
$\frac{5}{96} M_4 \Delta x^4$ for smooth steady solutions of $F' = S(u, x)$ on $[x_j, x_{j+1}]$. -/
theorem norm_lobattoIIIACellHalf_defect_le {F u : ℝ → E} {S : E → ℝ → E} {x₀ dx M₄ : ℝ} {j : ℤ}
    (hdx : 0 < dx) (hF : ContDiffOn ℝ 4 F (Set.Icc (gridNode x₀ dx j) (gridNode x₀ dx (j + 1))))
    (hODE : ∀ x ∈ Set.Icc (gridNode x₀ dx j) (gridNode x₀ dx (j + 1)),
      derivWithin F (Set.Icc (gridNode x₀ dx j) (gridNode x₀ dx (j + 1))) x = S (u x) x)
    (hM₄ : ∀ y ∈ Set.Icc (gridNode x₀ dx j) (gridNode x₀ dx (j + 1)),
      ‖iteratedDerivWithin 4 F (Set.Icc (gridNode x₀ dx j) (gridNode x₀ dx (j + 1))) y‖ ≤ M₄) :
    ‖F (cellMidpoint x₀ dx j) - F (gridNode x₀ dx j) - lobattoIIIACellHalf S x₀ dx
        (u (gridNode x₀ dx j)) (u (cellMidpoint x₀ dx j)) (u (gridNode x₀ dx (j + 1))) j‖ ≤
      (5 / 96 : ℝ) * M₄ * dx ^ 4 := by
  set a := gridNode x₀ dx j; set b := gridNode x₀ dx (j + 1); set I := Set.Icc a b
  have hsm : cellMidpoint x₀ dx j - a = dx / 2 := by
    simp only [a, gridNode_apply, cellMidpoint_apply]; ring
  have hsb : b - a = dx := by simp only [a, b, gridNode_apply, Int.cast_add, Int.cast_one]; ring
  have hab_lt : a < b := by linarith
  have hm_mem : cellMidpoint x₀ dx j ∈ I := ⟨by linarith, by linarith⟩
  set G := derivWithin F I
  have hG_cd : ContDiffOn ℝ 3 G I := hF.derivWithin (uniqueDiffOn_Icc hab_lt) (by norm_cast)
  have hG_M₄ : ∀ y ∈ I, ‖iteratedDerivWithin 3 G I y‖ ≤ M₄ := fun y hy ↦ by
    rw [← iteratedDerivWithin_succ']; exact hM₄ y hy
  set PG := fun δ : ℝ ↦ G a + δ • iteratedDerivWithin 1 G I a +
    (δ ^ 2 / 2) • iteratedDerivWithin 2 G I a
  set rF := F (cellMidpoint x₀ dx j) - taylorWithinEval F 3 I a (cellMidpoint x₀ dx j)
  set rGm := G (cellMidpoint x₀ dx j) - PG (dx / 2); set rGb := G b - PG dx
  have hrF : ‖rF‖ ≤ M₄ * (dx / 2) ^ 4 / 6 := by
    simpa only [hsm, show (Nat.factorial 3 : ℝ) = 6 by norm_num] using
      taylor_mean_remainder_bound hF hm_mem hM₄
  have hrGm := norm_sub_taylor_two_le hab_lt.le hG_cd hm_mem hsm hG_M₄
  have hrGb := norm_sub_taylor_two_le hab_lt.le hG_cd ⟨hab_lt.le, le_rfl⟩ hsb hG_M₄
  have hTF : taylorWithinEval F 3 I a (cellMidpoint x₀ dx j) = F a + (dx / 2) • G a +
      ((dx / 2) ^ 2 / 2) • iteratedDerivWithin 1 G I a +
      ((dx / 2) ^ 3 / 6) • iteratedDerivWithin 2 G I a := by
    rw [taylor_within_apply, hsm]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      Nat.factorial, Nat.cast_one, inv_one, pow_zero, mul_one, pow_one, one_mul,
      iteratedDerivWithin_zero, iteratedDerivWithin_succ', G]; module
  rw [show F (cellMidpoint x₀ dx j) - F a -
        lobattoIIIACellHalf S x₀ dx (u a) (u (cellMidpoint x₀ dx j)) (u b) j =
      rF - dx • ((1 / 3 : ℝ) • rGm - (1 / 24 : ℝ) • rGb) by
    rw [lobattoIIIACellHalf_apply, ← hODE a ⟨le_rfl, hab_lt.le⟩, ← hODE _ hm_mem,
      ← hODE b ⟨hab_lt.le, le_rfl⟩]; simp only [rF, rGm, rGb, PG, hTF]; module]
  refine ((norm_sub_le _ _).trans (add_le_add le_rfl ?_)).trans
    ((by gcongr : ‖rF‖ + dx * ((1 / 3 : ℝ) * ‖rGm‖ + (1 / 24 : ℝ) * ‖rGb‖) ≤
      M₄ * (dx / 2) ^ 4 / 6 + dx * ((1 / 3 : ℝ) * (M₄ * (dx / 2) ^ 3 / 2) +
        (1 / 24 : ℝ) * (M₄ * dx ^ 3 / 2))).trans_eq (by ring))
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos hdx]
  refine mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans ?_) hdx.le
  simp only [norm_smul, Real.norm_eq_abs]; norm_num

/-- Fourth-order nodal accuracy transfer from flux space via Lipschitz $\mathbf{u}(\mathbf{f})$. -/
theorem movingEquilibrium_nodal_error_of_flux_error {F₀ : Type*} [SeminormedAddCommGroup F₀]
    {D : Set F₀} {f uInv : F₀ → F₀} {L_inv C_flux x₀ dx : ℝ} {uN : ℤ → F₀} {uEx : ℝ → F₀} {j : ℤ}
    (hL : 0 ≤ L_inv) (hInv : ∀ u ∈ D, uInv (f u) = u)
    (hLip : ∀ y₁ y₂, ‖uInv y₁ - uInv y₂‖ ≤ L_inv * ‖y₁ - y₂‖) (huN : uN j ∈ D)
    (huEx : uEx (gridNode x₀ dx j) ∈ D)
    (hFlux : ‖f (uN j) - f (uEx (gridNode x₀ dx j))‖ ≤ C_flux * dx ^ 4) :
    ‖uN j - uEx (gridNode x₀ dx j)‖ ≤ L_inv * C_flux * dx ^ 4 := by
  rw [← hInv _ huN, ← hInv _ huEx]
  exact (hLip _ _).trans (by linarith [mul_le_mul_of_nonneg_left hFlux hL])

private theorem discrete_gronwall_nat {e : ℕ → ℝ} {N : ℕ} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (he₀ : e 0 ≤ 0) (hStep : ∀ k < N, e (k + 1) ≤ (1 + a) * e k + b) :
    ∀ k ≤ N, e k ≤ (k : ℝ) * Real.exp ((k : ℝ) * a) * b := by
  intro k hk
  induction k with
  | zero => simpa using he₀
  | succ m ih =>
    have hlt : m < N := Nat.lt_of_succ_le hk
    have hIH := ih (Nat.le_of_lt hlt)
    have hEA := Real.add_one_le_exp a
    have h0 : 0 ≤ (m : ℝ) * Real.exp ((m : ℝ) * a) * b := by positivity
    have h1 : 1 ≤ Real.exp (((m : ℝ) + 1) * a) := Real.one_le_exp (by positivity)
    refine (hStep m hlt).trans ?_
    have hExp : Real.exp a * ((m : ℝ) * Real.exp ((m : ℝ) * a) * b) + b =
        (m : ℝ) * Real.exp (((m : ℝ) + 1) * a) * b + b := by
      rw [← show a + (m : ℝ) * a = ((m : ℝ) + 1) * a by ring, Real.exp_add]; ring
    push_cast; nlinarith

private theorem collocation_gronwall_bound {eN eM : ℕ → ℝ} {N : ℕ}
    {a b L_eff C_half C_full : ℝ} (hab : a < b) (hN : 1 ≤ N) (hL : 0 ≤ L_eff)
    (hChalf : 0 ≤ C_half) (hCfull : 0 ≤ C_full)
    (hStep : ((b - a) / (N : ℝ)) * L_eff ≤ 1 / 2)
    (heN0 : ∀ k ≤ N, 0 ≤ eN k) (heM0 : ∀ k < N, 0 ≤ eM k) (hIC : eN 0 ≤ 0)
    (hHalf : ∀ k < N, let dx := (b - a) / (N : ℝ)
      eM k ≤ eN k + (dx * L_eff) * (5 / 24 * eN k + 1 / 3 * eM k + 1 / 24 * eN (k + 1)) +
        C_half * dx ^ 4)
    (hFull : ∀ k < N, let dx := (b - a) / (N : ℝ)
      eN (k + 1) ≤ eN k + (dx * L_eff) * (1 / 6 * eN k + 2 / 3 * eM k + 1 / 6 * eN (k + 1)) +
        C_full * dx ^ 5) :
    let dx := (b - a) / (N : ℝ)
    let C_flux := (b - a) * Real.exp (2 * L_eff * (b - a)) *
      (2 * (4 / 5 * L_eff * C_half + C_full))
    ∀ k ≤ N, eN k ≤ C_flux * dx ^ 4 := by
  intro dx C_flux
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hN)
  have hdx : 0 < dx := div_pos (sub_pos.mpr hab) hN_pos
  set s := dx * L_eff
  have hs0 : 0 ≤ s := mul_nonneg hdx.le hL
  set B := (4 / 5 * L_eff * C_half + C_full) * dx ^ 5
  have hB0 : 0 ≤ B := by positivity
  have hOneStep (k : ℕ) (hk : k < N) : eN (k + 1) ≤ (1 + 2 * s) * eN k + 2 * B := by
    have heLk := heN0 k (Nat.le_of_lt hk)
    have heMk := heM0 k hk
    have heRk := heN0 (k + 1) (Nat.succ_le_of_lt hk)
    have hh := hHalf k hk; have hf := hFull k hk
    have heM_lin : 5 / 6 * eM k ≤ 53 / 48 * eN k + 1 / 48 * eN (k + 1) + C_half * dx ^ 4 := by
      linarith [hh, mul_le_mul_of_nonneg_right hStep heLk,
        mul_le_mul_of_nonneg_right hStep heMk, mul_le_mul_of_nonneg_right hStep heRk]
    have hMulM : s * (2 / 3 * eM k) ≤ s * (53 / 60 * eN k + 1 / 60 * eN (k + 1)) +
        4 / 5 * L_eff * C_half * dx ^ 5 :=
      (by ring : s * (2 / 3 * eM k) = 4 / 5 * s * (5 / 6 * eM k)).trans_le
        ((mul_le_mul_of_nonneg_left heM_lin (by positivity)).trans_eq (by dsimp only [s]; ring))
    have hComb : (1 - 11 / 60 * s) * eN (k + 1) ≤ (1 + 63 / 60 * s) * eN k + B := by
      dsimp only [B]; linarith [hf, hMulM]
    have hs2 : s * s ≤ (1 / 2) * s := mul_le_mul_of_nonneg_right hStep hs0
    have hsB : s * B ≤ (1 / 2) * B := mul_le_mul_of_nonneg_right hStep hB0
    have hc1 : 1 + 63 / 60 * s ≤ (1 - 11 / 60 * s) * (1 + 2 * s) := by linarith [hs2, hs0]
    have h1 := mul_le_mul_of_nonneg_right hc1 heLk
    have h2 : B ≤ (1 - 11 / 60 * s) * (2 * B) := by linarith [hsB, hB0]
    exact le_of_mul_le_mul_left (a := 1 - 11 / 60 * s) (by linarith [hComb, h1, h2])
      (by linarith [hStep])
  have hGron := discrete_gronwall_nat (by positivity) (by positivity) hIC hOneStep
  intro k hk
  have hk_dx : (k : ℝ) * dx ≤ b - a := by
    have hkN : (k : ℝ) ≤ N := by exact_mod_cast hk
    calc (k : ℝ) * dx ≤ (N : ℝ) * ((b - a) / (N : ℝ)) := mul_le_mul_of_nonneg_right hkN hdx.le
      _ = b - a := mul_div_cancel₀ (b - a) hN_pos.ne'
  have hProd : ((k : ℝ) * dx) * Real.exp ((k : ℝ) * (2 * s)) ≤
      (b - a) * Real.exp (2 * L_eff * (b - a)) := by
    refine mul_le_mul hk_dx (Real.exp_le_exp.mpr ?_) (Real.exp_nonneg _) (sub_nonneg.mpr hab.le)
    rw [show (k : ℝ) * (2 * s) = 2 * L_eff * ((k : ℝ) * dx) by dsimp only [s]; ring]
    exact mul_le_mul_of_nonneg_left hk_dx (by positivity)
  refine (hGron k hk).trans ?_
  rw [show (k : ℝ) * Real.exp ((k : ℝ) * (2 * s)) * (2 * B) =
      (((k : ℝ) * dx) * Real.exp ((k : ℝ) * (2 * s))) *
        (2 * (4 / 5 * L_eff * C_half + C_full)) * dx ^ 4 by dsimp only [B]; ring]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hProd (by positivity))
    (by positivity)

private theorem quad3_diff_le {dx L : ℝ} (hdx : 0 ≤ dx) (w₁ w₂ w₃ : ℝ) {e₁ e₂ e₃ : ℝ}
    {a₁ a₂ a₃ b₁ b₂ b₃ : E} (h1 : ‖a₁ - b₁‖ ≤ L * e₁) (h2 : ‖a₂ - b₂‖ ≤ L * e₂)
    (h3 : ‖a₃ - b₃‖ ≤ L * e₃) :
    ‖dx • (w₁ • a₁ + w₂ • a₂ + w₃ • a₃) - dx • (w₁ • b₁ + w₂ • b₂ + w₃ • b₃)‖ ≤
      (dx * L) * (|w₁| * e₁ + |w₂| * e₂ + |w₃| * e₃) := by
  rw [← smul_sub, norm_smul, Real.norm_of_nonneg hdx, show w₁ • a₁ + w₂ • a₂ + w₃ • a₃ -
    (w₁ • b₁ + w₂ • b₂ + w₃ • b₃) = w₁ • (a₁ - b₁) + w₂ • (a₂ - b₂) + w₃ • (a₃ - b₃) by
      simp only [smul_sub]; abel]
  have hTri : ‖w₁ • (a₁ - b₁) + w₂ • (a₂ - b₂) + w₃ • (a₃ - b₃)‖ ≤
      L * (|w₁| * e₁ + |w₂| * e₂ + |w₃| * e₃) := by
    refine ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans ?_
    simp only [norm_smul, Real.norm_eq_abs]
    nlinarith [abs_nonneg w₁, abs_nonneg w₂, abs_nonneg w₃]
  exact (mul_le_mul_of_nonneg_left hTri hdx).trans_eq (by ring)

omit [NormedSpace ℝ E] in
private theorem norm_colloc_diff_le {fm fmEx fn fnEx qm qmEx : E} {bQ bDef : ℝ}
    (hEq : fm - fn = qm) (hQ : ‖qm - qmEx‖ ≤ bQ) (hDef : ‖fmEx - fnEx - qmEx‖ ≤ bDef) :
    ‖fm - fmEx‖ ≤ ‖fn - fnEx‖ + bQ + bDef := by
  rw [show fm - fmEx = (fn - fnEx) + (qm - qmEx) - (fmEx - fnEx - qmEx) by rw [← hEq]; abel]
  exact (norm_sub_le _ _).trans ((add_le_add (norm_add_le _ _) hDef).trans (by linarith))

private theorem iteratedDerivWithin_subset_Icc' {a₀ b₀ a₁ b₁ : ℝ} {n k : ℕ} {g : ℝ → E}
    (ha : a₀ ≤ a₁) (hab₁ : a₁ < b₁) (hb : b₁ ≤ b₀)
    (hg : ContDiffOn ℝ n g (Set.Icc a₀ b₀)) (hk : k ≤ n) {y : ℝ} (hy : y ∈ Set.Icc a₁ b₁) :
    iteratedDerivWithin k g (Set.Icc a₁ b₁) y = iteratedDerivWithin k g (Set.Icc a₀ b₀) y := by
  rw [iteratedDerivWithin_eq_iteratedFDerivWithin, iteratedDerivWithin_eq_iteratedFDerivWithin,
    iteratedFDerivWithin_subset (Set.Icc_subset_Icc ha hb) (uniqueDiffOn_Icc hab₁)
      (uniqueDiffOn_Icc (lt_of_le_of_lt ha (lt_of_lt_of_le hab₁ hb)))
      (hg.of_le (by exact_mod_cast hk)) hy]

private theorem gridCell_mem_Icc {a b dx : ℝ} {N k : ℕ} (hab : a < b) (hN : 1 ≤ N)
    (hdx_eq : dx = (b - a) / (N : ℝ)) (hk : k < N) :
    0 < dx ∧ a ≤ gridNode a dx (k : ℤ) ∧
      gridNode a dx (k : ℤ) < gridNode a dx ((k : ℤ) + 1) ∧
      gridNode a dx ((k : ℤ) + 1) ≤ b ∧ cellMidpoint a dx (k : ℤ) ∈ Set.Icc a b := by
  subst hdx_eq
  have hN0 : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hN)
  have hdx : 0 < (b - a) / (N : ℝ) := div_pos (sub_pos.mpr hab) hN0
  have hk1 : (k : ℝ) + 1 ≤ N := by exact_mod_cast Nat.succ_le_of_lt hk
  have ha_k : a ≤ gridNode a ((b - a) / (N : ℝ)) (k : ℤ) := by
    simp only [gridNode_apply, Int.cast_natCast]; linarith [mul_nonneg (Nat.cast_nonneg k) hdx.le]
  have hb_k : gridNode a ((b - a) / (N : ℝ)) ((k : ℤ) + 1) ≤ b := by
    simp only [gridNode_apply, Int.cast_add, Int.cast_natCast, Int.cast_one]
    linarith [mul_le_mul_of_nonneg_right hk1 hdx.le, mul_div_cancel₀ (b - a) hN0.ne']
  have hlt_k : gridNode a ((b - a) / (N : ℝ)) (k : ℤ) <
      gridNode a ((b - a) / (N : ℝ)) ((k : ℤ) + 1) := by
    simp only [gridNode_apply, Int.cast_add, Int.cast_one]; linarith
  have hm_k : cellMidpoint a ((b - a) / (N : ℝ)) (k : ℤ) ∈ Set.Icc a b := by
    simp only [gridNode_apply, cellMidpoint_apply, Int.cast_add, Int.cast_one] at ha_k hb_k ⊢
    exact ⟨by linarith, by linarith⟩
  exact ⟨hdx, ha_k, hlt_k, hb_k, hm_k⟩

private theorem gridNode_mem_Icc {a b dx : ℝ} {N k : ℕ} (hab : a < b) (hN : 1 ≤ N)
    (hdx_eq : dx = (b - a) / (N : ℝ)) (hk : k ≤ N) :
    gridNode a dx (k : ℤ) ∈ Set.Icc a b := by
  subst hdx_eq
  have hN0 : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hN)
  have hdx : 0 < (b - a) / (N : ℝ) := div_pos (sub_pos.mpr hab) hN0
  have hkN : (k : ℝ) ≤ N := by exact_mod_cast hk
  simp only [gridNode_apply, Int.cast_natCast]
  exact ⟨by linarith [mul_nonneg (Nat.cast_nonneg k) hdx.le],
    by linarith [mul_le_mul_of_nonneg_right hkN hdx.le, mul_div_cancel₀ (b - a) hN0.ne']⟩

private lemma simpson_of_pampaRawMidpoint {M : Type*} [AddCommGroup M] [Module ℝ M]
    {uL uA uR uM : M} (h : pampaRawMidpoint uL uA uR = uM) :
    uA = (1 / 6 : ℝ) • uL + (2 / 3 : ℝ) • uM + (1 / 6 : ℝ) • uR := by
  rw [← h, pampaRawMidpoint_apply]; module

/-- Fourth-order nodal accuracy of discrete moving equilibria computed by LobattoIIIA collocation
on $[a, b]$ when $\mathbf{f}$ is invertible on $D$ with Lipschitz inverse `uInv`. -/
theorem lobattoIIIAMovingEquilibrium_fourthOrder_accuracy {D : Set E} {f uInv : E → E}
    {S : E → ℝ → E} {uEx : ℝ → E} {a b L_S L_inv : ℝ} (hab : a < b)
    (hfu : ContDiffOn ℝ 5 (f ∘ uEx) (Set.Icc a b))
    (hODE : ∀ x ∈ Set.Icc a b, HasDerivAt (f ∘ uEx) (S (uEx x) x) x)
    (hInv : ∀ u ∈ D, uInv (f u) = u)
    (hSLip : ∀ x ∈ Set.Icc a b, ∀ y₁ y₂, ‖S (uInv y₁) x - S (uInv y₂) x‖ ≤ L_S * ‖y₁ - y₂‖)
    (hInvLip : ∀ y₁ y₂, ‖uInv y₁ - uInv y₂‖ ≤ L_inv * ‖y₁ - y₂‖) :
    ∃ C_flux > 0, ∀ N : ℕ, 1 ≤ N →
      let dx := (b - a) / (N : ℝ)
      dx * max L_S 0 ≤ 1 / 2 →
      ∀ uN uM : ℤ → E, IsLobattoIIIAMovingEquilibriumOn N f S a dx uN uM →
        (∀ k : ℕ, k ≤ N → uN (k : ℤ) ∈ D) → (∀ k : ℕ, k < N → uM (k : ℤ) ∈ D) →
        (∀ x ∈ Set.Icc a b, uEx x ∈ D) → f (uN 0) = f (uEx a) →
        ∀ k : ℕ, k ≤ N →
          ‖f (uN (k : ℤ)) - f (uEx (gridNode a dx (k : ℤ)))‖ ≤ C_flux * dx ^ 4 ∧
          ‖uN (k : ℤ) - uEx (gridNode a dx (k : ℤ))‖ ≤ max L_inv 0 * C_flux * dx ^ 4 := by
  obtain ⟨B₄, hB₄⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hfu.continuousOn_iteratedDerivWithin (by decide : (4 : WithTop ℕ∞) ≤ 5) (uniqueDiffOn_Icc hab))
  obtain ⟨B₅, hB₅⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hfu.continuousOn_iteratedDerivWithin le_rfl (uniqueDiffOn_Icc hab))
  set M₄ := max B₄ 1; set M₅ := max B₅ 1
  have hM₄0 : 0 < M₄ := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hM₅0 : 0 < M₅ := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  set L' := max L_S 0; have hL' : 0 ≤ L' := le_max_right _ _
  set Li := max L_inv 0; have hLi : 0 ≤ Li := le_max_right _ _
  set C_half := (5 / 96 : ℝ) * M₄; set C_full := (11 / 144 : ℝ) * M₅
  have hCh0 : 0 ≤ C_half := by positivity
  have hCf0 : 0 ≤ C_full := by positivity
  have hba : 0 < b - a := sub_pos.mpr hab
  refine ⟨(b - a) * Real.exp (2 * L' * (b - a)) * (2 * (4 / 5 * L' * C_half + C_full)),
    by positivity, fun N hN hStep uN uM hEq hDN hDM hDEx hIC ↦ ?_⟩
  set dx := (b - a) / (N : ℝ)
  let eN : ℕ → ℝ := fun k ↦ ‖f (uN (k : ℤ)) - f (uEx (gridNode a dx (k : ℤ)))‖
  let eM : ℕ → ℝ := fun k ↦ ‖f (uM (k : ℤ)) - f (uEx (cellMidpoint a dx (k : ℤ)))‖
  have hS {u v : E} {x : ℝ} (hx : x ∈ Set.Icc a b) (hu : u ∈ D) (hv : v ∈ D) :
      ‖S u x - S v x‖ ≤ L' * ‖f u - f v‖ := by
    have h1 := hSLip x hx (f u) (f v); rw [hInv u hu, hInv v hv] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
  have hInvLip' : ∀ y₁ y₂, ‖uInv y₁ - uInv y₂‖ ≤ Li * ‖y₁ - y₂‖ := fun y₁ y₂ ↦
    (hInvLip y₁ y₂).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
  have hFluxBound := collocation_gronwall_bound (eN := eN) (eM := eM)
    (C_half := C_half) (C_full := C_full) hab hN hL' hCh0 hCf0 hStep
    (fun _ _ ↦ norm_nonneg _) (fun _ _ ↦ norm_nonneg _)
    (by simp [eN, gridNode_apply, hIC])
    (fun k hk ↦ by
      obtain ⟨hdx, ha_k, hlt_k, hb_k, hm_k⟩ := gridCell_mem_Icc hab hN (dx := dx) rfl hk
      have hsub := Set.Icc_subset_Icc ha_k hb_k
      have h1 : ‖S (uN (k : ℤ)) (gridNode a dx (k : ℤ)) -
          S (uEx (gridNode a dx (k : ℤ))) (gridNode a dx (k : ℤ))‖ ≤ L' * eN k :=
        hS ⟨ha_k, hlt_k.le.trans hb_k⟩ (hDN k (Nat.le_of_lt hk))
          (hDEx _ ⟨ha_k, hlt_k.le.trans hb_k⟩)
      have h2 : ‖S (uM (k : ℤ)) (cellMidpoint a dx (k : ℤ)) -
          S (uEx (cellMidpoint a dx (k : ℤ))) (cellMidpoint a dx (k : ℤ))‖ ≤ L' * eM k :=
        hS hm_k (hDM k hk) (hDEx _ hm_k)
      have h3 : ‖S (uN ((k : ℤ) + 1)) (gridNode a dx ((k : ℤ) + 1)) -
          S (uEx (gridNode a dx ((k : ℤ) + 1))) (gridNode a dx ((k : ℤ) + 1))‖ ≤
          L' * eN (k + 1) := by
        simpa only [eN, Nat.cast_add, Nat.cast_one] using
          hS ⟨ha_k.trans hlt_k.le, hb_k⟩ (hDN (k + 1) (Nat.succ_le_of_lt hk))
            (hDEx _ ⟨ha_k.trans hlt_k.le, hb_k⟩)
      have hHD : ‖lobattoIIIACellHalf S a dx (uN (k : ℤ)) (uM (k : ℤ)) (uN ((k : ℤ) + 1)) (k : ℤ) -
          lobattoIIIACellHalf S a dx (uEx (gridNode a dx (k : ℤ))) (uEx (cellMidpoint a dx (k : ℤ)))
            (uEx (gridNode a dx ((k : ℤ) + 1))) (k : ℤ)‖ ≤
          (dx * L') * (5 / 24 * eN k + 1 / 3 * eM k + 1 / 24 * eN (k + 1)) := by
        have h := quad3_diff_le hdx.le (5 / 24) (1 / 3) (-(1 / 24)) h1 h2 h3
        rw [abs_of_pos (by positivity), abs_of_pos (by positivity), abs_neg,
          abs_of_pos (by positivity)] at h
        simpa only [lobattoIIIACellHalf_apply, neg_smul, ← sub_eq_add_neg] using h
      have hDefH := norm_lobattoIIIACellHalf_defect_le (F := f ∘ uEx) (M₄ := M₄) hdx
        ((hfu.of_le (by norm_cast)).mono hsub)
        (fun x hx ↦ (hODE x (hsub hx)).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc hlt_k x hx))
        (fun y hy ↦
          (iteratedDerivWithin_subset_Icc' (n := 5) (k := 4) ha_k hlt_k hb_k hfu (by decide)
            hy).symm ▸ (hB₄ y (hsub hy)).trans (le_max_left _ _))
      exact norm_colloc_diff_le (hEq k hk).1 hHD (by simpa [Function.comp_apply] using hDefH))
    (fun k hk ↦ by
      obtain ⟨hdx, ha_k, hlt_k, hb_k, hm_k⟩ := gridCell_mem_Icc hab hN (dx := dx) rfl hk
      have hsub := Set.Icc_subset_Icc ha_k hb_k
      have h1 : ‖S (uN (k : ℤ)) (gridNode a dx (k : ℤ)) -
          S (uEx (gridNode a dx (k : ℤ))) (gridNode a dx (k : ℤ))‖ ≤ L' * eN k :=
        hS ⟨ha_k, hlt_k.le.trans hb_k⟩ (hDN k (Nat.le_of_lt hk))
          (hDEx _ ⟨ha_k, hlt_k.le.trans hb_k⟩)
      have h2 : ‖S (uM (k : ℤ)) (cellMidpoint a dx (k : ℤ)) -
          S (uEx (cellMidpoint a dx (k : ℤ))) (cellMidpoint a dx (k : ℤ))‖ ≤ L' * eM k :=
        hS hm_k (hDM k hk) (hDEx _ hm_k)
      have h3 : ‖S (uN ((k : ℤ) + 1)) (gridNode a dx ((k : ℤ) + 1)) -
          S (uEx (gridNode a dx ((k : ℤ) + 1))) (gridNode a dx ((k : ℤ) + 1))‖ ≤
          L' * eN (k + 1) := by
        simpa only [eN, Nat.cast_add, Nat.cast_one] using
          hS ⟨ha_k.trans hlt_k.le, hb_k⟩ (hDN (k + 1) (Nat.succ_le_of_lt hk))
            (hDEx _ ⟨ha_k.trans hlt_k.le, hb_k⟩)
      have hFD : ‖lobattoIIIACellFull S a dx (uN (k : ℤ)) (uM (k : ℤ)) (uN ((k : ℤ) + 1)) (k : ℤ) -
          lobattoIIIACellFull S a dx (uEx (gridNode a dx (k : ℤ))) (uEx (cellMidpoint a dx (k : ℤ)))
            (uEx (gridNode a dx ((k : ℤ) + 1))) (k : ℤ)‖ ≤
          (dx * L') * (1 / 6 * eN k + 2 / 3 * eM k + 1 / 6 * eN (k + 1)) := by
        have h := quad3_diff_le hdx.le (1 / 6) (2 / 3) (1 / 6) h1 h2 h3
        rw [abs_of_pos (by positivity), abs_of_pos (by positivity)] at h
        simpa only [lobattoIIIACellFull_apply] using h
      have hDefF := norm_scLobattoIIICellFull_defect_le (F := f ∘ uEx) (M₅ := M₅) hdx
        (hfu.mono hsub)
        (fun x hx ↦ (hODE x (hsub hx)).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc hlt_k x hx))
        (fun y hy ↦
          (iteratedDerivWithin_subset_Icc' (n := 5) (k := 5) ha_k hlt_k hb_k hfu le_rfl hy).symm ▸
            (hB₅ y (hsub hy)).trans (le_max_left _ _))
      have hEq2 : f (uN ((k + 1 : ℕ) : ℤ)) - f (uN (k : ℤ)) =
          lobattoIIIACellFull S a dx (uN (k : ℤ)) (uM (k : ℤ)) (uN ((k : ℤ) + 1)) (k : ℤ) := by
        simpa only [Nat.cast_add, Nat.cast_one] using (hEq k hk).2
      exact norm_colloc_diff_le hEq2 hFD
        (by simpa [Function.comp_apply, scLobattoIIICellFull_apply, lobattoIIIACellFull_apply,
          Nat.cast_add, Nat.cast_one] using hDefF))
  intro k hk
  exact ⟨hFluxBound k hk, movingEquilibrium_nodal_error_of_flux_error hLi hInv hInvLip'
    (hDN k hk) (hDEx _ (gridNode_mem_Icc hab hN rfl hk)) (hFluxBound k hk)⟩

/-- Fourth-order nodal accuracy of discrete moving equilibria computed by sub-cell LobattoIII
collocation on $[a, b]$ when $\mathbf{f}$ is invertible on $D$ with Lipschitz inverse `uInv`. -/
theorem scLobattoIIIMovingEquilibrium_fourthOrder_accuracy {D : Set E} {f uInv : E → E}
    {S : E → ℝ → E} {uEx : ℝ → E} {a b L_u L_inv : ℝ} (hab : a < b)
    (hu : ContDiffOn ℝ 5 uEx (Set.Icc a b))
    (hfu : ContDiffOn ℝ 5 (f ∘ uEx) (Set.Icc a b))
    (hODE : ∀ x ∈ Set.Icc a b, HasDerivAt (f ∘ uEx) (S (uEx x) x) x)
    (hInv : ∀ u ∈ D, uInv (f u) = u)
    (hSLip : ∀ v w x, x ∈ Set.Icc a b → ‖S v x - S w x‖ ≤ L_u * ‖v - w‖)
    (hInvLip : ∀ y₁ y₂, ‖uInv y₁ - uInv y₂‖ ≤ L_inv * ‖y₁ - y₂‖) :
    ∃ C_flux > 0, ∀ N : ℕ, 1 ≤ N →
      let dx := (b - a) / (N : ℝ)
      dx * (max L_u 0 * max L_inv 0) ≤ 1 / 2 →
      ∀ uN uA uM : ℤ → E, IsScLobattoIIIMovingEquilibriumOn N f S a dx uN uA uM →
        (∀ k : ℕ, k ≤ N → uN (k : ℤ) ∈ D) → (∀ k : ℕ, k < N → uM (k : ℤ) ∈ D) →
        (∀ x ∈ Set.Icc a b, uEx x ∈ D) → f (uN 0) = f (uEx a) →
        ∀ k : ℕ, k ≤ N →
          ‖f (uN (k : ℤ)) - f (uEx (gridNode a dx (k : ℤ)))‖ ≤ C_flux * dx ^ 4 ∧
          ‖uN (k : ℤ) - uEx (gridNode a dx (k : ℤ))‖ ≤ max L_inv 0 * C_flux * dx ^ 4 := by
  obtain ⟨C_half, hCh0, C_full, hCf0, hCons⟩ :=
    scLobattoIII_fourth_order_consistency hab hu hfu hODE hSLip
  set Lu := max L_u 0; have hLu : 0 ≤ Lu := le_max_right _ _
  set Li := max L_inv 0; have hLi : 0 ≤ Li := le_max_right _ _
  set Le := Lu * Li; have hLe : 0 ≤ Le := mul_nonneg hLu hLi
  have hba : 0 < b - a := sub_pos.mpr hab
  refine ⟨(b - a) * Real.exp (2 * Le * (b - a)) * (2 * (4 / 5 * Le * C_half + C_full)),
    by positivity, fun N hN hStep uN uA uM hEq hDN hDM hDEx hIC ↦ ?_⟩
  set dx := (b - a) / (N : ℝ)
  let eN : ℕ → ℝ := fun k ↦ ‖f (uN (k : ℤ)) - f (uEx (gridNode a dx (k : ℤ)))‖
  let eM : ℕ → ℝ := fun k ↦ ‖f (uM (k : ℤ)) - f (uEx (cellMidpoint a dx (k : ℤ)))‖
  have hSLip' : ∀ v w x, x ∈ Set.Icc a b → ‖S v x - S w x‖ ≤ Lu * ‖v - w‖ := fun v w x hx ↦
    (hSLip v w x hx).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
  have hInvLip' : ∀ y₁ y₂, ‖uInv y₁ - uInv y₂‖ ≤ Li * ‖y₁ - y₂‖ := fun y₁ y₂ ↦
    (hInvLip y₁ y₂).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
  have huErr {u v : E} (huD : u ∈ D) (hvD : v ∈ D) : ‖u - v‖ ≤ Li * ‖f u - f v‖ := by
    have h := hInvLip' (f u) (f v); rwa [hInv u huD, hInv v hvD] at h
  have hFluxBound := collocation_gronwall_bound (eN := eN) (eM := eM)
    (C_half := C_half) (C_full := C_full) hab hN hLe hCh0.le hCf0.le hStep
    (fun _ _ ↦ norm_nonneg _) (fun _ _ ↦ norm_nonneg _)
    (by simp [eN, gridNode_apply, hIC])
    (fun k hk ↦ by
      obtain ⟨hdx, ha_k, hlt_k, hb_k, hm_k⟩ := gridCell_mem_Icc hab hN (dx := dx) rfl hk
      have hxQ_mem : cellQuarter a dx (k : ℤ) ∈ Set.Icc a b := by
        simp only [gridNode_apply, cellQuarter_apply, Int.cast_add, Int.cast_one] at ha_k hb_k ⊢
        exact ⟨by linarith, by linarith⟩
      have hENL : ‖uN (k : ℤ) - uEx (gridNode a dx (k : ℤ))‖ ≤ Li * eN k :=
        huErr (hDN k (Nat.le_of_lt hk)) (hDEx _ ⟨ha_k, hlt_k.le.trans hb_k⟩)
      have hEM : ‖uM (k : ℤ) - uEx (cellMidpoint a dx (k : ℤ))‖ ≤ Li * eM k :=
        huErr (hDM k hk) (hDEx _ hm_k)
      have hENR : ‖uN ((k : ℤ) + 1) - uEx (gridNode a dx ((k : ℤ) + 1))‖ ≤ Li * eN (k + 1) := by
        simpa only [eN, Nat.cast_add, Nat.cast_one] using
          huErr (hDN (k + 1) (Nat.succ_le_of_lt hk)) (hDEx _ ⟨ha_k.trans hlt_k.le, hb_k⟩)
      set uQ := pampaQuarterPoint (uN (k : ℤ)) (uA (k : ℤ)) (uN ((k : ℤ) + 1))
      set uExQ := (3 / 8 : ℝ) • uEx (gridNode a dx (k : ℤ)) +
        (3 / 4 : ℝ) • uEx (cellMidpoint a dx (k : ℤ)) -
        (1 / 8 : ℝ) • uEx (gridNode a dx ((k : ℤ) + 1))
      have huQ_eq : uQ = (3 / 8 : ℝ) • uN (k : ℤ) + (3 / 4 : ℝ) • uM (k : ℤ) -
          (1 / 8 : ℝ) • uN ((k : ℤ) + 1) :=
        pampaQuarterPoint_of_simpson (simpson_of_pampaRawMidpoint (hEq k hk).1)
      have huQ_diff : ‖uQ - uExQ‖ ≤ Li * (3 / 8 * eN k + 3 / 4 * eM k + 1 / 8 * eN (k + 1)) := by
        rw [huQ_eq, show (3 / 8 : ℝ) • uN (k : ℤ) + (3 / 4 : ℝ) • uM (k : ℤ) -
            (1 / 8 : ℝ) • uN ((k : ℤ) + 1) - uExQ =
          (3 / 8 : ℝ) • (uN (k : ℤ) - uEx (gridNode a dx (k : ℤ))) +
            (3 / 4 : ℝ) • (uM (k : ℤ) - uEx (cellMidpoint a dx (k : ℤ))) -
            (1 / 8 : ℝ) • (uN ((k : ℤ) + 1) - uEx (gridNode a dx ((k : ℤ) + 1))) by
              dsimp only [uExQ]; module]
        refine ((norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans ?_
        simp only [norm_smul, Real.norm_eq_abs]
        rw [abs_of_pos (by positivity), abs_of_pos (by positivity), abs_of_pos (by positivity)]
        linarith
      have h1 : ‖S (uN (k : ℤ)) (gridNode a dx (k : ℤ)) -
          S (uEx (gridNode a dx (k : ℤ))) (gridNode a dx (k : ℤ))‖ ≤ Le * eN k :=
        (hSLip' _ _ _ ⟨ha_k, hlt_k.le.trans hb_k⟩).trans
          ((mul_le_mul_of_nonneg_left hENL hLu).trans_eq (by dsimp only [Le]; ring))
      have h2 : ‖S uQ (cellQuarter a dx (k : ℤ)) - S uExQ (cellQuarter a dx (k : ℤ))‖ ≤
          Le * (3 / 8 * eN k + 3 / 4 * eM k + 1 / 8 * eN (k + 1)) :=
        (hSLip' _ _ _ hxQ_mem).trans
          ((mul_le_mul_of_nonneg_left huQ_diff hLu).trans_eq (by dsimp only [Le]; ring))
      have h3 : ‖S (uM (k : ℤ)) (cellMidpoint a dx (k : ℤ)) -
          S (uEx (cellMidpoint a dx (k : ℤ))) (cellMidpoint a dx (k : ℤ))‖ ≤ Le * eM k :=
        (hSLip' _ _ _ hm_k).trans
          ((mul_le_mul_of_nonneg_left hEM hLu).trans_eq (by dsimp only [Le]; ring))
      have hHD : ‖scLobattoIIICellHalf S a dx (uN (k : ℤ)) uQ (uM (k : ℤ)) (k : ℤ) -
          scLobattoIIICellHalf S a dx (uEx (gridNode a dx (k : ℤ))) uExQ
            (uEx (cellMidpoint a dx (k : ℤ))) (k : ℤ)‖ ≤
          (dx * Le) * (5 / 24 * eN k + 1 / 3 * eM k + 1 / 24 * eN (k + 1)) := by
        have h := quad3_diff_le hdx.le (1 / 12) (1 / 3) (1 / 12) h1 h2 h3
        rw [abs_of_pos (by positivity), abs_of_pos (by positivity)] at h
        refine le_trans ?_ (le_of_eq (by ring :
          (dx * Le) * (1 / 12 * eN k + 1 / 3 * (3 / 8 * eN k + 3 / 4 * eM k + 1 / 8 * eN (k + 1)) +
            1 / 12 * eM k) = (dx * Le) * (5 / 24 * eN k + 1 / 3 * eM k + 1 / 24 * eN (k + 1))))
        simpa only [scLobattoIIICellHalf_apply] using h
      exact norm_colloc_diff_le (hEq k hk).2.1 hHD ((hCons N hN).1 k hk))
    (fun k hk ↦ by
      obtain ⟨hdx, ha_k, hlt_k, hb_k, hm_k⟩ := gridCell_mem_Icc hab hN (dx := dx) rfl hk
      have hENL : ‖uN (k : ℤ) - uEx (gridNode a dx (k : ℤ))‖ ≤ Li * eN k :=
        huErr (hDN k (Nat.le_of_lt hk)) (hDEx _ ⟨ha_k, hlt_k.le.trans hb_k⟩)
      have hEM : ‖uM (k : ℤ) - uEx (cellMidpoint a dx (k : ℤ))‖ ≤ Li * eM k :=
        huErr (hDM k hk) (hDEx _ hm_k)
      have hENR : ‖uN ((k : ℤ) + 1) - uEx (gridNode a dx ((k : ℤ) + 1))‖ ≤ Li * eN (k + 1) := by
        simpa only [eN, Nat.cast_add, Nat.cast_one] using
          huErr (hDN (k + 1) (Nat.succ_le_of_lt hk)) (hDEx _ ⟨ha_k.trans hlt_k.le, hb_k⟩)
      have h1 : ‖S (uN (k : ℤ)) (gridNode a dx (k : ℤ)) -
          S (uEx (gridNode a dx (k : ℤ))) (gridNode a dx (k : ℤ))‖ ≤ Le * eN k :=
        (hSLip' _ _ _ ⟨ha_k, hlt_k.le.trans hb_k⟩).trans
          ((mul_le_mul_of_nonneg_left hENL hLu).trans_eq (by dsimp only [Le]; ring))
      have h2 : ‖S (uM (k : ℤ)) (cellMidpoint a dx (k : ℤ)) -
          S (uEx (cellMidpoint a dx (k : ℤ))) (cellMidpoint a dx (k : ℤ))‖ ≤ Le * eM k :=
        (hSLip' _ _ _ hm_k).trans
          ((mul_le_mul_of_nonneg_left hEM hLu).trans_eq (by dsimp only [Le]; ring))
      have h3 : ‖S (uN ((k : ℤ) + 1)) (gridNode a dx ((k : ℤ) + 1)) -
          S (uEx (gridNode a dx ((k : ℤ) + 1))) (gridNode a dx ((k : ℤ) + 1))‖ ≤ Le * eN (k + 1) :=
        (hSLip' _ _ _ ⟨ha_k.trans hlt_k.le, hb_k⟩).trans
          ((mul_le_mul_of_nonneg_left hENR hLu).trans_eq (by dsimp only [Le]; ring))
      have hFD : ‖scLobattoIIICellFull S a dx (uN (k : ℤ)) (uM (k : ℤ))
            (uN ((k : ℤ) + 1)) (k : ℤ) -
          scLobattoIIICellFull S a dx (uEx (gridNode a dx (k : ℤ)))
            (uEx (cellMidpoint a dx (k : ℤ))) (uEx (gridNode a dx ((k : ℤ) + 1))) (k : ℤ)‖ ≤
          (dx * Le) * (1 / 6 * eN k + 2 / 3 * eM k + 1 / 6 * eN (k + 1)) := by
        have h := quad3_diff_le hdx.le (1 / 6) (2 / 3) (1 / 6) h1 h2 h3
        rw [abs_of_pos (by positivity), abs_of_pos (by positivity)] at h
        simpa only [scLobattoIIICellFull_apply] using h
      have hEq2 : f (uN ((k + 1 : ℕ) : ℤ)) - f (uN (k : ℤ)) =
          scLobattoIIICellFull S a dx (uN (k : ℤ)) (uM (k : ℤ)) (uN ((k : ℤ) + 1)) (k : ℤ) := by
        simpa only [Nat.cast_add, Nat.cast_one] using (hEq k hk).2.2
      exact norm_colloc_diff_le hEq2 hFD
        (by simpa only [Nat.cast_add, Nat.cast_one] using (hCons N hN).2.1 k hk))
  intro k hk
  exact ⟨hFluxBound k hk, movingEquilibrium_nodal_error_of_flux_error hLi hInv hInvLip'
    (hDN k hk) (hDEx _ (gridNode_mem_Icc hab hN rfl hk)) (hFluxBound k hk)⟩

end GronwallConvergence

end Papers.arxiv_2510_26862
