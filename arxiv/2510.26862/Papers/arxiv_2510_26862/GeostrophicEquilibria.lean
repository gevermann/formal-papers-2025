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

public import Papers.arxiv_2510_26862.FluxInvertibility

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.Module

/-!
# Rotating Shallow Water Geostrophic States at Rest

Exact preservation in the high-order WB PAMPA kernel and discrete-Gronwall fourth-order nodal
accuracy for rotating shallow water geostrophic equilibria at rest ($u = 0$, $v(x) \ne 0$) with
sub-cell LobattoIII collocation, together with an explicit beta-plane inhabitation witness over
non-flat topography for `arXiv:2510.26862v1` under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2510.26862»`: `IsRSWGeostrophicAtRest`, `IsRSWGeostrophicAtRestOn`,
  `IsRSWGeostrophicAtRest.on_mesh`, `rswGeostrophicAtRest_isScLobattoIIIMovingEquilibrium`,
  `rswGeostrophicAtRest_in_kernel`, `rswGeostrophicAtRest_fourthOrder_accuracy`,
  `rswGeostrophicAtRest_nonvacuity`.

## Source correspondence

- `Abgrall_Liu_Ricchiuto.tex` (`arXiv:2510.26862v1`):
  - Proposition 3.6(2) `\label{prop2}` (L1331–1370): `IsRSWGeostrophicAtRest`,
    `IsRSWGeostrophicAtRestOn`, `IsRSWGeostrophicAtRest.on_mesh`,
    `rswGeostrophicAtRest_isScLobattoIIIMovingEquilibrium`, `rswGeostrophicAtRest_in_kernel`,
    `rswGeostrophicAtRest_fourthOrder_accuracy`, `rswGeostrophicAtRest_nonvacuity`.
-/

public section

namespace Papers.arxiv_2510_26862

private theorem ext_fin3 {u v : Fin 3 → ℝ} (h0 : u 0 = v 0) (h1 : u 1 = v 1) (h2 : u 2 = v 2) :
    u = v := by
  ext i; fin_cases i
  · exact h0
  · exact h1
  · exact h2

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
    {a₁ a₂ a₃ b₁ b₂ b₃ : ℝ} (h1 : ‖a₁ - b₁‖ ≤ L * e₁) (h2 : ‖a₂ - b₂‖ ≤ L * e₂)
    (h3 : ‖a₃ - b₃‖ ≤ L * e₃) :
    ‖dx • (w₁ • a₁ + w₂ • a₂ + w₃ • a₃) - dx • (w₁ • b₁ + w₂ • b₂ + w₃ • b₃)‖ ≤
      (dx * L) * (|w₁| * e₁ + |w₂| * e₂ + |w₃| * e₃) := by
  rw [← smul_sub, norm_smul, Real.norm_of_nonneg hdx, show w₁ • a₁ + w₂ • a₂ + w₃ • a₃ -
    (w₁ • b₁ + w₂ • b₂ + w₃ • b₃) = w₁ • (a₁ - b₁) + w₂ • (a₂ - b₂) + w₃ • (a₃ - b₃) by
      simp only [smul_sub]; abel]
  have hTri : ‖w₁ • (a₁ - b₁) + w₂ • (a₂ - b₂) + w₃ • (a₃ - b₃)‖ ≤
      L * (|w₁| * e₁ + |w₂| * e₂ + |w₃| * e₃) := by
    refine ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans ?_
    simp only [Real.norm_eq_abs] at h1 h2 h3
    simp only [norm_smul, Real.norm_eq_abs]
    nlinarith [abs_nonneg w₁, abs_nonneg w₂, abs_nonneg w₃]
  exact (mul_le_mul_of_nonneg_left hTri hdx).trans_eq (by ring)

private theorem norm_colloc_diff_le {fm fmEx fn fnEx qm qmEx : ℝ} {bQ bDef : ℝ}
    (hEq : fm - fn = qm) (hQ : ‖qm - qmEx‖ ≤ bQ) (hDef : ‖fmEx - fnEx - qmEx‖ ≤ bDef) :
    ‖fm - fmEx‖ ≤ ‖fn - fnEx‖ + bQ + bDef := by
  rw [show fm - fmEx = (fn - fnEx) + (qm - qmEx) - (fmEx - fnEx - qmEx) by rw [← hEq]; abel]
  exact (norm_sub_le _ _).trans ((add_le_add (norm_add_le _ _) hDef).trans (by linarith))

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

/-! ### 1. Geostrophic States at Rest: Exact Preservation and Fourth-Order Accuracy -/

/-- Discrete rotating shallow water geostrophic state at rest ($u = 0$, arbitrary $v$) solving
sub-cell LobattoIII collocation on the hydrostatic momentum balance. -/
def IsRSWGeostrophicAtRest (g x₀ dx : ℝ) (dB fCor : ℝ → ℝ) (uN uA uM : ℤ → Fin 3 → ℝ) : Prop :=
  ∀ j, pampaRawMidpoint (uN j) (uA j) (uN (j + 1)) = uM j ∧ uN j 1 = 0 ∧ uA j 1 = 0 ∧
    hydrostaticPressureFlux g (uM j 0) - hydrostaticPressureFlux g (uN j 0) =
      scLobattoIIICellHalf (rswSource g dB fCor) x₀ dx (uN j)
        (pampaQuarterPoint (uN j) (uA j) (uN (j + 1))) (uM j) j 1 ∧
    hydrostaticPressureFlux g (uN (j + 1) 0) - hydrostaticPressureFlux g (uN j 0) =
      scLobattoIIICellFull (rswSource g dB fCor) x₀ dx (uN j) (uM j) (uN (j + 1)) j 1

@[simp] theorem isRSWGeostrophicAtRest_iff (g x₀ dx : ℝ) (dB fCor : ℝ → ℝ)
    (uN uA uM : ℤ → Fin 3 → ℝ) : IsRSWGeostrophicAtRest g x₀ dx dB fCor uN uA uM ↔
      ∀ j, pampaRawMidpoint (uN j) (uA j) (uN (j + 1)) = uM j ∧ uN j 1 = 0 ∧ uA j 1 = 0 ∧
        hydrostaticPressureFlux g (uM j 0) - hydrostaticPressureFlux g (uN j 0) =
          scLobattoIIICellHalf (rswSource g dB fCor) x₀ dx (uN j)
            (pampaQuarterPoint (uN j) (uA j) (uN (j + 1))) (uM j) j 1 ∧
        hydrostaticPressureFlux g (uN (j + 1) 0) - hydrostaticPressureFlux g (uN j 0) =
          scLobattoIIICellFull (rswSource g dB fCor) x₀ dx (uN j) (uM j) (uN (j + 1)) j 1 := by
  rfl

/-- Mesh-localized discrete rotating shallow water geostrophic state at rest on the $N$ cells
$0 \le k < N$ of $[a, b]$. -/
def IsRSWGeostrophicAtRestOn (N : ℕ) (g x₀ dx : ℝ) (dB fCor : ℝ → ℝ)
    (uN uA uM : ℤ → Fin 3 → ℝ) : Prop :=
  (∀ k : ℕ, k ≤ N → uN (k : ℤ) 1 = 0) ∧
  ∀ k : ℕ, k < N →
    pampaRawMidpoint (uN (k : ℤ)) (uA (k : ℤ)) (uN ((k : ℤ) + 1)) = uM (k : ℤ) ∧
    uA (k : ℤ) 1 = 0 ∧
    hydrostaticPressureFlux g (uM (k : ℤ) 0) - hydrostaticPressureFlux g (uN (k : ℤ) 0) =
      scLobattoIIICellHalf (rswSource g dB fCor) x₀ dx (uN (k : ℤ))
        (pampaQuarterPoint (uN (k : ℤ)) (uA (k : ℤ)) (uN ((k : ℤ) + 1))) (uM (k : ℤ)) (k : ℤ) 1 ∧
    hydrostaticPressureFlux g (uN ((k : ℤ) + 1) 0) - hydrostaticPressureFlux g (uN (k : ℤ) 0) =
      scLobattoIIICellFull (rswSource g dB fCor) x₀ dx (uN (k : ℤ)) (uM (k : ℤ))
        (uN ((k : ℤ) + 1)) (k : ℤ) 1

@[simp] theorem isRSWGeostrophicAtRestOn_iff (N : ℕ) (g x₀ dx : ℝ) (dB fCor : ℝ → ℝ)
    (uN uA uM : ℤ → Fin 3 → ℝ) : IsRSWGeostrophicAtRestOn N g x₀ dx dB fCor uN uA uM ↔
      (∀ k : ℕ, k ≤ N → uN (k : ℤ) 1 = 0) ∧
      ∀ k : ℕ, k < N →
        pampaRawMidpoint (uN (k : ℤ)) (uA (k : ℤ)) (uN ((k : ℤ) + 1)) = uM (k : ℤ) ∧
        uA (k : ℤ) 1 = 0 ∧
        hydrostaticPressureFlux g (uM (k : ℤ) 0) - hydrostaticPressureFlux g (uN (k : ℤ) 0) =
          scLobattoIIICellHalf (rswSource g dB fCor) x₀ dx (uN (k : ℤ))
            (pampaQuarterPoint (uN (k : ℤ)) (uA (k : ℤ)) (uN ((k : ℤ) + 1)))
            (uM (k : ℤ)) (k : ℤ) 1 ∧
        hydrostaticPressureFlux g (uN ((k : ℤ) + 1) 0) - hydrostaticPressureFlux g (uN (k : ℤ) 0) =
          scLobattoIIICellFull (rswSource g dB fCor) x₀ dx (uN (k : ℤ)) (uM (k : ℤ))
            (uN ((k : ℤ) + 1)) (k : ℤ) 1 := by rfl

/-- Restriction of a global `IsRSWGeostrophicAtRest` to an $N$-cell interval mesh. -/
theorem IsRSWGeostrophicAtRest.on_mesh {g x₀ dx : ℝ} {dB fCor : ℝ → ℝ}
    {uN uA uM : ℤ → Fin 3 → ℝ} (h : IsRSWGeostrophicAtRest g x₀ dx dB fCor uN uA uM) (N : ℕ) :
    IsRSWGeostrophicAtRestOn N g x₀ dx dB fCor uN uA uM :=
  ⟨fun k _ ↦ (h (k : ℤ)).2.1, fun k _ ↦ ⟨(h (k : ℤ)).1, (h (k : ℤ)).2.2⟩⟩

private theorem rswFlux_of_u1_zero {g : ℝ} {u : Fin 3 → ℝ} (hu : u 1 = 0) :
    rswFlux g u = ![0, g / 2 * (u 0) ^ 2, 0] :=
  ext_fin3 (by rw [rswFlux_zero, hu]; rfl) (by rw [rswFlux_one, hu]; simp)
    (by rw [rswFlux_two, hu]; simp)

/-- Discrete rotating shallow water geostrophic states at rest are full 3-component sub-cell
LobattoIII moving equilibria. -/
theorem rswGeostrophicAtRest_isScLobattoIIIMovingEquilibrium {g x₀ dx : ℝ} {dB fCor : ℝ → ℝ}
    {uN uA uM : ℤ → Fin 3 → ℝ} (hG : IsRSWGeostrophicAtRest g x₀ dx dB fCor uN uA uM) :
    IsScLobattoIIIMovingEquilibrium (rswFlux g) (rswSource g dB fCor) x₀ dx uN uA uM := by
  rw [isScLobattoIIIMovingEquilibrium_iff]; rw [isRSWGeostrophicAtRest_iff] at hG
  intro j; obtain ⟨hMid, hN1, hA1, hHalf, hFull⟩ := hG j; have hNR1 := (hG (j + 1)).2.1
  have hm1 : uM j 1 = 0 := by rw [← hMid, pampaRawMidpoint_apply]; simp [hN1, hA1, hNR1]
  rw [rswFlux_of_u1_zero hm1, rswFlux_of_u1_zero hN1, rswFlux_of_u1_zero hNR1]
  exact ⟨hMid, ext_fin3 (by simp [scLobattoIIICellHalf_apply])
      (by simpa [hydrostaticPressureFlux_apply] using hHalf)
      (by rw [scLobattoIIICellHalf_apply]; simp [pampaQuarterPoint_apply, hN1, hA1, hNR1, hm1]),
    ext_fin3 (by simp [scLobattoIIICellFull_apply])
      (by simpa [hydrostaticPressureFlux_apply] using hFull)
      (by rw [scLobattoIIICellFull_apply]; simp [hN1, hm1, hNR1])⟩

private theorem rswGeostrophicAtRestOn_mesh_kernel {N : ℕ} {g x₀ dx : ℝ} {dB fCor : ℝ → ℝ}
    {uN uA uM : ℤ → Fin 3 → ℝ} (hG : IsRSWGeostrophicAtRestOn N g x₀ dx dB fCor uN uA uM)
    (j₀ : ℤ) (R₀ : Fin 3 → ℝ) (jPos jNeg : ℤ → Matrix (Fin 3) (Fin 3) ℝ) :
    let cF m := scLobattoIIICellFull (rswSource g dB fCor) x₀ dx (uN m) (uM m) (uN (m + 1)) m
    let cH m := scLobattoIIICellHalf (rswSource g dB fCor) x₀ dx (uN m)
      (pampaQuarterPoint (uN m) (uA m) (uN (m + 1))) (uM m) m
    let rN := cumulativeIntSum cF j₀ R₀
    let gN m := highGlobalFlux (rswFlux g) (uN m) (rN m)
    let gH m := highGlobalFlux (rswFlux g) (uM m) (rN m + cH m)
    (∀ k : ℕ, k < N → cellAvgSemiDiscreteRHS dx (gN (k : ℤ)) (gN ((k : ℤ) + 1)) = 0) ∧
    (∀ k : ℕ, 1 ≤ k → k < N →
      nodeSemiDiscreteRHS (highResRight (jPos (k : ℤ)) dx gN gH (k : ℤ))
        (highResLeft (jNeg (k : ℤ)) dx gN gH (k : ℤ)) = 0) := by
  intro cF cH rN gN gH
  have hCol (k : ℕ) (hk : k < N) :
      rswFlux g (uM (k : ℤ)) - rswFlux g (uN (k : ℤ)) = cH (k : ℤ) ∧
      rswFlux g (uN ((k : ℤ) + 1)) - rswFlux g (uN (k : ℤ)) = cF (k : ℤ) := by
    obtain ⟨hMid, hA1, hHalf, hFull⟩ := hG.2 k hk
    have hN1 := hG.1 k (Nat.le_of_lt hk)
    have hNR1 : uN ((k : ℤ) + 1) 1 = 0 := by
      simpa only [Nat.cast_add, Nat.cast_one] using hG.1 (k + 1) (Nat.succ_le_of_lt hk)
    have hm1 : uM (k : ℤ) 1 = 0 := by rw [← hMid, pampaRawMidpoint_apply]; simp [hN1, hA1, hNR1]
    rw [rswFlux_of_u1_zero hm1, rswFlux_of_u1_zero hN1, rswFlux_of_u1_zero hNR1]
    exact ⟨ext_fin3 (by dsimp only [cH]; simp [scLobattoIIICellHalf_apply])
        (by dsimp only [cH]
            simpa only [Pi.sub_apply, Matrix.cons_val_one, Matrix.cons_val_zero,
              hydrostaticPressureFlux_apply] using hHalf)
        (by dsimp only [cH]; rw [scLobattoIIICellHalf_apply]
            simp [pampaQuarterPoint_apply, hN1, hA1, hNR1, hm1]),
      ext_fin3 (by dsimp only [cF]; simp [scLobattoIIICellFull_apply])
        (by dsimp only [cF]
            simpa only [Pi.sub_apply, Matrix.cons_val_one, Matrix.cons_val_zero,
              hydrostaticPressureFlux_apply] using hFull)
        (by dsimp only [cF]; rw [scLobattoIIICellFull_apply]; simp [hN1, hm1, hNR1])⟩
  have hgH (k : ℕ) (hk : k < N) : gH (k : ℤ) = gN (k : ℤ) := by
    dsimp only [gH, gN, rN]; rw [highGlobalFlux_apply, highGlobalFlux_apply, ← (hCol k hk).1]; abel
  have hgStep (k : ℕ) (hk : k < N) : gN ((k : ℤ) + 1) = gN (k : ℤ) := by
    dsimp only [gN, rN]
    rw [highGlobalFlux_apply, highGlobalFlux_apply, cumulativeIntSum_add_one, ← (hCol k hk).2]; abel
  refine ⟨fun k hk ↦ by
      rw [cellAvgSemiDiscreteRHS_apply, hgStep k hk, sub_self, smul_zero, neg_zero],
    fun k hk1 hkN ↦ ?_⟩
  have hmN : k - 1 < N := Nat.lt_of_le_of_lt (Nat.sub_le k 1) hkN
  have hkm1 : (k : ℤ) - 1 = ((k - 1 : ℕ) : ℤ) := by omega
  have hkm1_add : ((k - 1 : ℕ) : ℤ) + 1 = (k : ℤ) := by omega
  have hfdL : fdDerivLeftBiased dx gN gH (k : ℤ) = 0 := by
    rw [fdDerivLeftBiased_apply, hkm1, hgH (k - 1) hmN, ← hkm1_add, hgStep (k - 1) hmN]; module
  have hfdR : fdDerivRightBiased dx gN gH (k : ℤ) = 0 := by
    rw [fdDerivRightBiased_apply, hgH k hkN, hgStep k hkN]; module
  rw [nodeSemiDiscreteRHS_apply, highResRight_apply, hfdL, Matrix.mulVec_zero,
    highResLeft_apply, hfdR, Matrix.mulVec_zero, add_zero, neg_zero]

/-- Exact preservation of discrete rotating shallow water geostrophic states at rest in the kernel
of the high-order WB PAMPA scheme. -/
theorem rswGeostrophicAtRest_in_kernel {g x₀ dx : ℝ} {dB fCor : ℝ → ℝ}
    {uN uA uM : ℤ → Fin 3 → ℝ} (hG : IsRSWGeostrophicAtRest g x₀ dx dB fCor uN uA uM)
    (j₀ j : ℤ) (R₀ : Fin 3 → ℝ) (jPos jNeg : ℤ → Matrix (Fin 3) (Fin 3) ℝ) :
    let cF k := scLobattoIIICellFull (rswSource g dB fCor) x₀ dx (uN k) (uM k) (uN (k + 1)) k
    let cH k := scLobattoIIICellHalf (rswSource g dB fCor) x₀ dx (uN k)
      (pampaQuarterPoint (uN k) (uA k) (uN (k + 1))) (uM k) k
    let rN := cumulativeIntSum cF j₀ R₀; let gN k := highGlobalFlux (rswFlux g) (uN k) (rN k)
    let gH k := highGlobalFlux (rswFlux g) (uM k) (rN k + cH k)
    (gN j = gN j₀ ∧ gH j = gN j₀) ∧
    cellAvgSemiDiscreteRHS dx (gN j) (gN (j + 1)) = 0 ∧
    nodeSemiDiscreteRHS (highResRight (jPos j) dx gN gH j)
      (highResLeft (jNeg j) dx gN gH j) = 0 := by
  obtain ⟨hC, _, _, _, _, hA0, hN0⟩ := scLobattoIIIMovingEquilibrium_in_kernel
    (rswGeostrophicAtRest_isScLobattoIIIMovingEquilibrium hG) j₀ R₀ jPos jNeg j
  exact ⟨hC, hA0, hN0⟩

/-- Exact preservation and fourth-order nodal depth accuracy of discrete rotating shallow water
geostrophic states at rest computed with sub-cell LobattoIII collocation on $[a, b]$ for a given
smooth transverse velocity profile $v(x)$ and arbitrary smooth topography. -/
theorem rswGeostrophicAtRest_fourthOrder_accuracy {g hMin a b : ℝ} (hab : a < b)
    (hg : 0 < g) (hhMin : 0 < hMin) {dB fCor v hEx : ℝ → ℝ}
    (hhEx : ContDiffOn ℝ 5 hEx (Set.Icc a b))
    (hhExMin : ∀ x ∈ Set.Icc a b, hMin ≤ hEx x)
    (hv : ContDiffOn ℝ 5 v (Set.Icc a b))
    (hdB : ContinuousOn dB (Set.Icc a b)) (hfCor : ContinuousOn fCor (Set.Icc a b))
    (hODE : ∀ x ∈ Set.Icc a b, HasDerivAt (fun ξ ↦ hydrostaticPressureFlux g (hEx ξ))
      (-g * hEx x * dB x + fCor x * (hEx x * v x)) x) :
    ∃ L_eff > 0, ∃ C_depth > 0, ∀ N : ℕ, 1 ≤ N →
      let dx := (b - a) / (N : ℝ)
      dx * L_eff ≤ 1 / 2 →
      ∀ uN uA uM : ℤ → Fin 3 → ℝ, IsRSWGeostrophicAtRestOn N g a dx dB fCor uN uA uM →
        (∀ k : ℕ, k ≤ N → hMin ≤ uN (k : ℤ) 0 ∧
          uN (k : ℤ) 2 = uN (k : ℤ) 0 * v (gridNode a dx (k : ℤ))) →
        (∀ k : ℕ, k < N → hMin ≤ uM (k : ℤ) 0 ∧
          uM (k : ℤ) 2 = uM (k : ℤ) 0 * v (cellMidpoint a dx (k : ℤ))) →
        uN 0 0 = hEx a →
        (∀ (j₀ : ℤ) (R₀ : Fin 3 → ℝ) (jPos jNeg : ℤ → Matrix (Fin 3) (Fin 3) ℝ),
          let cF m := scLobattoIIICellFull (rswSource g dB fCor) a dx (uN m) (uM m) (uN (m + 1)) m
          let cH m := scLobattoIIICellHalf (rswSource g dB fCor) a dx (uN m)
            (pampaQuarterPoint (uN m) (uA m) (uN (m + 1))) (uM m) m
          let rN := cumulativeIntSum cF j₀ R₀
          let gN m := highGlobalFlux (rswFlux g) (uN m) (rN m)
          let gH m := highGlobalFlux (rswFlux g) (uM m) (rN m + cH m)
          (∀ k : ℕ, k < N → cellAvgSemiDiscreteRHS dx (gN (k : ℤ)) (gN ((k : ℤ) + 1)) = 0) ∧
          (∀ k : ℕ, 1 ≤ k → k < N →
            nodeSemiDiscreteRHS (highResRight (jPos (k : ℤ)) dx gN gH (k : ℤ))
              (highResLeft (jNeg (k : ℤ)) dx gN gH (k : ℤ)) = 0)) ∧
        (∀ k : ℕ, k ≤ N → |uN (k : ℤ) 0 - hEx (gridNode a dx (k : ℤ))| ≤ C_depth * dx ^ 4) := by
  obtain ⟨BB, hBB⟩ := isCompact_Icc.exists_bound_of_continuousOn hdB
  obtain ⟨Bf, hBf⟩ := isCompact_Icc.exists_bound_of_continuousOn hfCor
  obtain ⟨Bv, hBv⟩ := isCompact_Icc.exists_bound_of_continuousOn hv.continuousOn
  set MB := max BB 1; set Mf := max Bf 1; set Mv := max Bv 1
  have hMB0 : 0 < MB := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hMf0 : 0 < Mf := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hMv0 : 0 < Mv := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  let uEx : ℝ → Fin 3 → ℝ := fun x ↦ ![hEx x, 0, hEx x * v x]
  let fRest : (Fin 3 → ℝ) → Fin 3 → ℝ := fun u ↦ ![0, hydrostaticPressureFlux g (u 0), 0]
  have huEx_cd : ContDiffOn ℝ 5 uEx (Set.Icc a b) := contDiffOn_pi.mpr fun i ↦ by
    fin_cases i
    · exact hhEx
    · exact contDiffOn_const
    · exact hhEx.mul hv
  have hfRest_eq : fRest ∘ uEx = fun x ↦ ![0, g / 2 * (hEx x) ^ 2, 0] := by
    ext x i; fin_cases i <;> simp [fRest, uEx, hydrostaticPressureFlux_apply]
  have hfuEx_cd : ContDiffOn ℝ 5 (fRest ∘ uEx) (Set.Icc a b) := by
    rw [hfRest_eq]; refine contDiffOn_pi.mpr fun i ↦ ?_; fin_cases i
    · exact contDiffOn_const
    · exact contDiffOn_const.mul (hhEx.pow 2)
    · exact contDiffOn_const
  have hODE3 : ∀ x ∈ Set.Icc a b,
      HasDerivAt (fRest ∘ uEx) (rswSource g dB fCor (uEx x) x) x := fun x hx ↦
    hasDerivAt_pi.mpr fun i ↦ by
      fin_cases i
      · simpa [fRest, rswSource_zero] using hasDerivAt_const x (0 : ℝ)
      · simpa [fRest, uEx, rswSource_one] using hODE x hx
      · simpa [fRest, uEx, rswSource_two] using hasDerivAt_const x (0 : ℝ)
  have hLip3 : ∀ z w : Fin 3 → ℝ, ∀ x ∈ Set.Icc a b,
      ‖rswSource g dB fCor z x - rswSource g dB fCor w x‖ ≤ (g * MB + Mf) * ‖z - w‖ :=
    fun z w x hx ↦ (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i ↦ by
      have hdBx : |dB x| ≤ MB :=
        le_trans (by simpa [Real.norm_eq_abs] using hBB x hx) (le_max_left _ _)
      have hfCx : |fCor x| ≤ Mf :=
        le_trans (by simpa [Real.norm_eq_abs] using hBf x hx) (le_max_left _ _)
      have hn0 : |z 0 - w 0| ≤ ‖z - w‖ := by
        simpa [Real.norm_eq_abs] using norm_le_pi_norm (z - w) 0
      have hn1 : |z 1 - w 1| ≤ ‖z - w‖ := by
        simpa [Real.norm_eq_abs] using norm_le_pi_norm (z - w) 1
      have hn2 : |z 2 - w 2| ≤ ‖z - w‖ := by
        simpa [Real.norm_eq_abs] using norm_le_pi_norm (z - w) 2
      fin_cases i
      · simp only [Fin.zero_eta, Fin.isValue, Pi.sub_apply, rswSource_zero, sub_self, norm_zero]
        positivity
      · simp only [Fin.mk_one, Pi.sub_apply, rswSource_one, Real.norm_eq_abs]
        rw [show -g * z 0 * dB x + fCor x * z 2 - (-g * w 0 * dB x + fCor x * w 2) =
          -(g * dB x) * (z 0 - w 0) + fCor x * (z 2 - w 2) by ring]
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_neg, abs_mul, abs_of_pos hg, abs_mul]
        have hA : g * |dB x| * |z 0 - w 0| ≤ g * MB * ‖z - w‖ :=
          mul_le_mul (mul_le_mul_of_nonneg_left hdBx hg.le) hn0 (abs_nonneg _) (by positivity)
        have hB : |fCor x| * |z 2 - w 2| ≤ Mf * ‖z - w‖ :=
          mul_le_mul hfCx hn2 (abs_nonneg _) hMf0.le
        linarith
      · change |rswSource g dB fCor z x 2 - rswSource g dB fCor w x 2| ≤ _
        rw [rswSource_two, rswSource_two,
          show -fCor x * z 1 - -fCor x * w 1 = -fCor x * (z 1 - w 1) by ring, abs_mul, abs_neg]
        have hB : |fCor x| * |z 1 - w 1| ≤ Mf * ‖z - w‖ :=
          mul_le_mul hfCx hn1 (abs_nonneg _) hMf0.le
        have hA0 : 0 ≤ g * MB * ‖z - w‖ := by positivity
        linarith
  obtain ⟨C_half, hCh0, C_full, hCf0, hCons⟩ :=
    scLobattoIII_fourth_order_consistency hab huEx_cd hfuEx_cd hODE3 hLip3
  obtain ⟨hMono, _, hInvL, _, hInvLip⟩ := hydrostaticPressureFlux_invertible hg hhMin
  set L_eff := (g * MB + Mf * Mv) / (g * hMin)
  have hLe_pos : 0 < L_eff := by positivity
  have hba : 0 < b - a := sub_pos.mpr hab
  set C_flux := (b - a) * Real.exp (2 * L_eff * (b - a)) * (2 * (4 / 5 * L_eff * C_half + C_full))
  refine ⟨L_eff, hLe_pos, C_flux / (g * hMin), by positivity,
    fun N hN hStep uN uA uM hG hUN hUM hIC ↦
      ⟨fun j₀ R₀ jPos jNeg ↦ rswGeostrophicAtRestOn_mesh_kernel hG j₀ R₀ jPos jNeg, ?_⟩⟩
  set dx := (b - a) / (N : ℝ)
  let eN : ℕ → ℝ := fun k ↦
    |hydrostaticPressureFlux g (uN (k : ℤ) 0) -
      hydrostaticPressureFlux g (hEx (gridNode a dx (k : ℤ)))|
  let eM : ℕ → ℝ := fun k ↦
    |hydrostaticPressureFlux g (uM (k : ℤ) 0) -
      hydrostaticPressureFlux g (hEx (cellMidpoint a dx (k : ℤ)))|
  have hDepthErr {h₁ h₂ : ℝ} (hh₁ : hMin ≤ h₁) (hh₂ : hMin ≤ h₂) :
      |h₁ - h₂| ≤ (1 / (g * hMin)) *
        |hydrostaticPressureFlux g h₁ - hydrostaticPressureFlux g h₂| := by
    have hy₁ := hMono.monotoneOn hhMin (lt_of_lt_of_le hhMin hh₁) hh₁
    have hy₂ := hMono.monotoneOn hhMin (lt_of_lt_of_le hhMin hh₂) hh₂
    have h := hInvLip _ _ hy₁ hy₂
    rwa [hInvL h₁ (hhMin.le.trans hh₁), hInvL h₂ (hhMin.le.trans hh₂)] at h
  have hSrc1 {z w : Fin 3 → ℝ} {x δ : ℝ} (hx : x ∈ Set.Icc a b) (hδ : 0 ≤ δ)
      (h0 : |z 0 - w 0| ≤ (1 / (g * hMin)) * δ) (h2 : |z 2 - w 2| ≤ (Mv / (g * hMin)) * δ) :
      |rswSource g dB fCor z x 1 - rswSource g dB fCor w x 1| ≤ L_eff * δ := by
    have hdBx : |dB x| ≤ MB :=
      le_trans (by simpa [Real.norm_eq_abs] using hBB x hx) (le_max_left _ _)
    have hfCx : |fCor x| ≤ Mf :=
      le_trans (by simpa [Real.norm_eq_abs] using hBf x hx) (le_max_left _ _)
    rw [rswSource_one, rswSource_one,
      show -g * z 0 * dB x + fCor x * z 2 - (-g * w 0 * dB x + fCor x * w 2) =
        -(g * dB x) * (z 0 - w 0) + fCor x * (z 2 - w 2) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_neg, abs_mul, abs_of_pos hg, abs_mul]
    have hA : g * |dB x| * |z 0 - w 0| ≤ g * MB * ((1 / (g * hMin)) * δ) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hdBx hg.le) h0 (abs_nonneg _) (by positivity)
    have hB : |fCor x| * |z 2 - w 2| ≤ Mf * ((Mv / (g * hMin)) * δ) :=
      mul_le_mul hfCx h2 (abs_nonneg _) hMf0.le
    exact (add_le_add hA hB).trans_eq (by dsimp only [L_eff]; ring)
  have hStateBounds (k : ℕ) (hk : k ≤ N) :
      |uN (k : ℤ) 0 - uEx (gridNode a dx (k : ℤ)) 0| ≤ (1 / (g * hMin)) * eN k ∧
      |uN (k : ℤ) 2 - uEx (gridNode a dx (k : ℤ)) 2| ≤ (Mv / (g * hMin)) * eN k := by
    have hx := gridNode_mem_Icc hab hN rfl hk
    have hd := hDepthErr (hUN k hk).1 (hhExMin _ hx)
    have hvx : |v (gridNode a dx (k : ℤ))| ≤ Mv :=
      le_trans (by simpa [Real.norm_eq_abs] using hBv _ hx) (le_max_left _ _)
    refine ⟨hd, ?_⟩
    change |uN (k : ℤ) 2 - hEx (gridNode a dx (k : ℤ)) * v (gridNode a dx (k : ℤ))| ≤ _
    rw [(hUN k hk).2, show uN (k : ℤ) 0 * v (gridNode a dx (k : ℤ)) -
      hEx (gridNode a dx (k : ℤ)) * v (gridNode a dx (k : ℤ)) =
      v (gridNode a dx (k : ℤ)) * (uN (k : ℤ) 0 - hEx (gridNode a dx (k : ℤ))) by ring, abs_mul]
    exact (mul_le_mul hvx hd (abs_nonneg _) hMv0.le).trans_eq (by ring)
  have hMidBounds {k : ℕ} (hk : k < N) :
      |uM (k : ℤ) 0 - uEx (cellMidpoint a dx (k : ℤ)) 0| ≤ (1 / (g * hMin)) * eM k ∧
      |uM (k : ℤ) 2 - uEx (cellMidpoint a dx (k : ℤ)) 2| ≤ (Mv / (g * hMin)) * eM k := by
    obtain ⟨_, _, _, _, hm_k⟩ := gridCell_mem_Icc hab hN (dx := dx) rfl hk
    have hd := hDepthErr (hUM k hk).1 (hhExMin _ hm_k)
    have hvx : |v (cellMidpoint a dx (k : ℤ))| ≤ Mv :=
      le_trans (by simpa [Real.norm_eq_abs] using hBv _ hm_k) (le_max_left _ _)
    refine ⟨hd, ?_⟩
    change |uM (k : ℤ) 2 - hEx (cellMidpoint a dx (k : ℤ)) * v (cellMidpoint a dx (k : ℤ))| ≤ _
    rw [(hUM k hk).2, show uM (k : ℤ) 0 * v (cellMidpoint a dx (k : ℤ)) -
      hEx (cellMidpoint a dx (k : ℤ)) * v (cellMidpoint a dx (k : ℤ)) =
      v (cellMidpoint a dx (k : ℤ)) * (uM (k : ℤ) 0 - hEx (cellMidpoint a dx (k : ℤ))) by ring,
      abs_mul]
    exact (mul_le_mul hvx hd (abs_nonneg _) hMv0.le).trans_eq (by ring)
  have heN0 (m : ℕ) : 0 ≤ eN m := abs_nonneg _
  have heM0 (m : ℕ) : 0 ≤ eM m := abs_nonneg _
  have hFluxBound := collocation_gronwall_bound (eN := eN) (eM := eM)
    (C_half := C_half) (C_full := C_full) hab hN hLe_pos.le hCh0.le hCf0.le hStep
    (fun m _ ↦ heN0 m) (fun m _ ↦ heM0 m)
    (by simp [eN, gridNode_apply, hIC])
    (fun k hk ↦ by
      obtain ⟨hdx, ha_k, hlt_k, hb_k, hm_k⟩ := gridCell_mem_Icc hab hN (dx := dx) rfl hk
      have hxQ_mem : cellQuarter a dx (k : ℤ) ∈ Set.Icc a b := by
        simp only [gridNode_apply, cellQuarter_apply, Int.cast_add, Int.cast_one] at ha_k hb_k ⊢
        exact ⟨by linarith, by linarith⟩
      obtain ⟨hL0, hL2⟩ := hStateBounds k (Nat.le_of_lt hk)
      obtain ⟨hM0, hM2⟩ := hMidBounds hk
      obtain ⟨hR0, hR2⟩ := hStateBounds (k + 1) (Nat.succ_le_of_lt hk)
      simp only [Nat.cast_add, Nat.cast_one] at hR0 hR2
      set uQ := pampaQuarterPoint (uN (k : ℤ)) (uA (k : ℤ)) (uN ((k : ℤ) + 1))
      set uExQ := (3 / 8 : ℝ) • uEx (gridNode a dx (k : ℤ)) +
        (3 / 4 : ℝ) • uEx (cellMidpoint a dx (k : ℤ)) -
        (1 / 8 : ℝ) • uEx (gridNode a dx ((k : ℤ) + 1))
      have huQ_eq : uQ = (3 / 8 : ℝ) • uN (k : ℤ) + (3 / 4 : ℝ) • uM (k : ℤ) -
          (1 / 8 : ℝ) • uN ((k : ℤ) + 1) :=
        pampaQuarterPoint_of_simpson (simpson_of_pampaRawMidpoint (hG.2 k hk).1)
      have hQ_comb (i : Fin 3) {c : ℝ} (hcL : |uN (k : ℤ) i - uEx (gridNode a dx (k : ℤ)) i| ≤
          c * eN k)
          (hcM : |uM (k : ℤ) i - uEx (cellMidpoint a dx (k : ℤ)) i| ≤ c * eM k)
          (hcR : |uN ((k : ℤ) + 1) i - uEx (gridNode a dx ((k : ℤ) + 1)) i| ≤ c * eN (k + 1)) :
          |uQ i - uExQ i| ≤ c * (3 / 8 * eN k + 3 / 4 * eM k + 1 / 8 * eN (k + 1)) := by
        have hlin : uQ i - uExQ i =
            3 / 8 * (uN (k : ℤ) i - uEx (gridNode a dx (k : ℤ)) i) +
            3 / 4 * (uM (k : ℤ) i - uEx (cellMidpoint a dx (k : ℤ)) i) -
            1 / 8 * (uN ((k : ℤ) + 1) i - uEx (gridNode a dx ((k : ℤ) + 1)) i) := by
          rw [huQ_eq]; simp only [uExQ, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          ring
        rw [hlin]
        refine ((abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl)).trans ?_
        simp only [abs_mul]
        rw [abs_of_pos (by positivity : (0 : ℝ) < 3 / 8),
          abs_of_pos (by positivity : (0 : ℝ) < 3 / 4),
          abs_of_pos (by positivity : (0 : ℝ) < 1 / 8)]
        linarith
      have hs1 := hSrc1 ⟨ha_k, hlt_k.le.trans hb_k⟩ (heN0 k) hL0 hL2
      have hs2 := hSrc1 hxQ_mem
        (by positivity : 0 ≤ 3 / 8 * eN k + 3 / 4 * eM k + 1 / 8 * eN (k + 1))
        (hQ_comb 0 hL0 hM0 hR0) (hQ_comb 2 hL2 hM2 hR2)
      have hs3 := hSrc1 hm_k (heM0 k) hM0 hM2
      have hHD : |scLobattoIIICellHalf (rswSource g dB fCor) a dx (uN (k : ℤ)) uQ (uM (k : ℤ))
            (k : ℤ) 1 -
          scLobattoIIICellHalf (rswSource g dB fCor) a dx (uEx (gridNode a dx (k : ℤ))) uExQ
            (uEx (cellMidpoint a dx (k : ℤ))) (k : ℤ) 1| ≤
          (dx * L_eff) * (5 / 24 * eN k + 1 / 3 * eM k + 1 / 24 * eN (k + 1)) := by
        have h := quad3_diff_le hdx.le (1 / 12) (1 / 3) (1 / 12)
          (by simpa only [Real.norm_eq_abs] using hs1)
          (by simpa only [Real.norm_eq_abs] using hs2)
          (by simpa only [Real.norm_eq_abs] using hs3)
        rw [abs_of_pos (by positivity), abs_of_pos (by positivity)] at h
        refine le_trans ?_ (le_of_eq (by ring :
          (dx * L_eff) *
            (1 / 12 * eN k + 1 / 3 * (3 / 8 * eN k + 3 / 4 * eM k + 1 / 8 * eN (k + 1)) +
              1 / 12 * eM k) = (dx * L_eff) * (5 / 24 * eN k + 1 / 3 * eM k + 1 / 24 * eN (k + 1))))
        simpa only [Real.norm_eq_abs, scLobattoIIICellHalf_apply, Pi.add_apply, Pi.smul_apply]
          using h
      have hDef1 : |hydrostaticPressureFlux g (hEx (cellMidpoint a dx (k : ℤ))) -
          hydrostaticPressureFlux g (hEx (gridNode a dx (k : ℤ))) -
          scLobattoIIICellHalf (rswSource g dB fCor) a dx (uEx (gridNode a dx (k : ℤ))) uExQ
            (uEx (cellMidpoint a dx (k : ℤ))) (k : ℤ) 1| ≤ C_half * dx ^ 4 := by
        have hpi := (norm_le_pi_norm _ 1).trans ((hCons N hN).1 k hk)
        simpa only [fRest, uEx, Pi.sub_apply, Matrix.cons_val_one, Matrix.cons_val_zero,
          Real.norm_eq_abs] using hpi
      dsimp only [eN, eM]
      simpa only [Real.norm_eq_abs] using
        norm_colloc_diff_le (hG.2 k hk).2.2.1
          (by simpa only [Real.norm_eq_abs] using hHD)
          (by simpa only [Real.norm_eq_abs] using hDef1))
    (fun k hk ↦ by
      obtain ⟨hdx, ha_k, hlt_k, hb_k, hm_k⟩ := gridCell_mem_Icc hab hN (dx := dx) rfl hk
      obtain ⟨hL0, hL2⟩ := hStateBounds k (Nat.le_of_lt hk)
      obtain ⟨hM0, hM2⟩ := hMidBounds hk
      obtain ⟨hR0, hR2⟩ := hStateBounds (k + 1) (Nat.succ_le_of_lt hk)
      simp only [Nat.cast_add, Nat.cast_one] at hR0 hR2
      have hs1 := hSrc1 ⟨ha_k, hlt_k.le.trans hb_k⟩ (heN0 k) hL0 hL2
      have hs2 := hSrc1 hm_k (heM0 k) hM0 hM2
      have hs3 := hSrc1 ⟨ha_k.trans hlt_k.le, hb_k⟩ (heN0 (k + 1)) hR0 hR2
      have hFD : |scLobattoIIICellFull (rswSource g dB fCor) a dx (uN (k : ℤ)) (uM (k : ℤ))
            (uN ((k : ℤ) + 1)) (k : ℤ) 1 -
          scLobattoIIICellFull (rswSource g dB fCor) a dx (uEx (gridNode a dx (k : ℤ)))
            (uEx (cellMidpoint a dx (k : ℤ))) (uEx (gridNode a dx ((k : ℤ) + 1))) (k : ℤ) 1| ≤
          (dx * L_eff) * (1 / 6 * eN k + 2 / 3 * eM k + 1 / 6 * eN (k + 1)) := by
        have h := quad3_diff_le hdx.le (1 / 6) (2 / 3) (1 / 6)
          (by simpa only [Real.norm_eq_abs] using hs1)
          (by simpa only [Real.norm_eq_abs] using hs2)
          (by simpa only [Real.norm_eq_abs] using hs3)
        rw [abs_of_pos (by positivity), abs_of_pos (by positivity)] at h
        simpa only [Real.norm_eq_abs, scLobattoIIICellFull_apply, Pi.add_apply, Pi.smul_apply]
          using h
      have hDef2 : |hydrostaticPressureFlux g (hEx (gridNode a dx ((k : ℤ) + 1))) -
          hydrostaticPressureFlux g (hEx (gridNode a dx (k : ℤ))) -
          scLobattoIIICellFull (rswSource g dB fCor) a dx (uEx (gridNode a dx (k : ℤ)))
            (uEx (cellMidpoint a dx (k : ℤ))) (uEx (gridNode a dx ((k : ℤ) + 1))) (k : ℤ) 1| ≤
          C_full * dx ^ 5 := by
        have hpi := (norm_le_pi_norm _ 1).trans ((hCons N hN).2.1 k hk)
        simpa only [fRest, uEx, Pi.sub_apply, Matrix.cons_val_one, Matrix.cons_val_zero,
          Real.norm_eq_abs] using hpi
      have hStepFull : |hydrostaticPressureFlux g (uN ((k : ℤ) + 1) 0) -
            hydrostaticPressureFlux g (hEx (gridNode a dx ((k : ℤ) + 1)))| ≤
          eN k + (dx * L_eff) * (1 / 6 * eN k + 2 / 3 * eM k + 1 / 6 * eN (k + 1)) +
            C_full * dx ^ 5 := by
        simpa only [Real.norm_eq_abs] using
          norm_colloc_diff_le (hG.2 k hk).2.2.2
            (by simpa only [Real.norm_eq_abs] using hFD)
            (by simpa only [Real.norm_eq_abs] using hDef2)
      rw [show (k : ℤ) + 1 = ((k + 1 : ℕ) : ℤ) by push_cast; rfl] at hStepFull
      exact hStepFull)
  intro k hk
  exact (hStateBounds k hk).1.trans
    ((mul_le_mul_of_nonneg_left (hFluxBound k hk) (by positivity)).trans_eq (by ring))

/-! ### 2. Explicit Geostrophic Beta-Plane Inhabitation Witness -/

/-- Intended-domain non-vacuity witness constructing an explicit non-constant beta-plane geostrophic
equilibrium `(uN, uA, uM)` over non-flat topography with non-zero transverse velocity $v(x) = 2$ on
$[0, 1]$, inhabiting `IsRSWGeostrophicAtRest` and jointly instantiating
`rswGeostrophicAtRest_fourthOrder_accuracy`. -/
theorem rswGeostrophicAtRest_nonvacuity :
    let fCor := coriolisLinear 1 1
    let dB : ℝ → ℝ := fun x ↦ x
    let v : ℝ → ℝ := fun _ ↦ 2
    let hEx : ℝ → ℝ := fun x ↦ 2 + x
    fCor 0 ≠ fCor 1 ∧ dB 0 ≠ dB 1 ∧ (∀ x ∈ Set.Icc (0 : ℝ) 1, v x ≠ 0 ∧ 2 ≤ hEx x) ∧
      ∃ L_eff > 0, ∃ C_depth > 0, ∀ N : ℕ, 1 ≤ N →
        let dx := (1 : ℝ) / (N : ℝ)
        dx * L_eff ≤ 1 / 2 →
        ∃ uN uA uM : ℤ → Fin 3 → ℝ,
          IsRSWGeostrophicAtRest 2 0 dx dB fCor uN uA uM ∧ uN 0 0 ≠ uN 1 0 ∧
          (∀ (j₀ : ℤ) (R₀ : Fin 3 → ℝ) (jPos jNeg : ℤ → Matrix (Fin 3) (Fin 3) ℝ),
            let cF m := scLobattoIIICellFull (rswSource 2 dB fCor) 0 dx (uN m) (uM m) (uN (m + 1)) m
            let cH m := scLobattoIIICellHalf (rswSource 2 dB fCor) 0 dx (uN m)
              (pampaQuarterPoint (uN m) (uA m) (uN (m + 1))) (uM m) m
            let rN := cumulativeIntSum cF j₀ R₀
            let gN m := highGlobalFlux (rswFlux 2) (uN m) (rN m)
            let gH m := highGlobalFlux (rswFlux 2) (uM m) (rN m + cH m)
            (∀ k : ℕ, k < N → cellAvgSemiDiscreteRHS dx (gN (k : ℤ)) (gN ((k : ℤ) + 1)) = 0) ∧
            (∀ k : ℕ, 1 ≤ k → k < N →
              nodeSemiDiscreteRHS (highResRight (jPos (k : ℤ)) dx gN gH (k : ℤ))
                (highResLeft (jNeg (k : ℤ)) dx gN gH (k : ℤ)) = 0)) ∧
          (∀ k : ℕ, k ≤ N → |uN (k : ℤ) 0 - hEx (gridNode 0 dx (k : ℤ))| ≤ C_depth * dx ^ 4) := by
  intro fCor dB v hEx
  have hhEx_cd : ContDiffOn ℝ 5 hEx (Set.Icc 0 1) := by dsimp only [hEx]; fun_prop
  have hv_cd : ContDiffOn ℝ 5 v (Set.Icc 0 1) := by dsimp only [v]; fun_prop
  have hdB_c : ContinuousOn dB (Set.Icc 0 1) := by dsimp only [dB]; fun_prop
  have hfC_c : ContinuousOn fCor (Set.Icc 0 1) := by simp only [fCor, coriolisLinear_def]; fun_prop
  have hhMin : ∀ x ∈ Set.Icc (0 : ℝ) 1, 2 ≤ hEx x := fun x hx ↦ by dsimp only [hEx]; linarith [hx.1]
  have hODE : ∀ x ∈ Set.Icc (0 : ℝ) 1, HasDerivAt (fun ξ ↦ hydrostaticPressureFlux 2 (hEx ξ))
      (-2 * hEx x * dB x + fCor x * (hEx x * v x)) x := fun x _ ↦ by
    have hd : HasDerivAt hEx (0 + 1) x := (hasDerivAt_const x (2 : ℝ)).add (hasDerivAt_id x)
    refine (((hd.pow 2).const_mul (2 / 2 : ℝ)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun ξ ↦ by simp [hydrostaticPressureFlux_apply])).congr_deriv ?_
    simp only [hEx, dB, v, fCor, coriolisLinear_apply]; ring
  obtain ⟨Le, hLe, Cd, hCd, hMain⟩ := rswGeostrophicAtRest_fourthOrder_accuracy zero_lt_one
    (by norm_num : (0 : ℝ) < 2) (by norm_num : (0 : ℝ) < 2) hhEx_cd hhMin hv_cd hdB_c hfC_c hODE
  refine ⟨by simp [fCor], by norm_num [dB],
    fun x hx ↦ ⟨by norm_num [v], hhMin x hx⟩, Le, hLe, Cd, hCd, fun N hN hStep ↦ ?_⟩
  set dx := (1 : ℝ) / (N : ℝ)
  have hdx_pos : 0 < dx := div_pos zero_lt_one (Nat.cast_pos.mpr (by omega))
  let uEx : ℝ → Fin 3 → ℝ := fun x ↦ ![hEx x, 0, 2 * hEx x]
  let uN : ℤ → Fin 3 → ℝ := fun j ↦ uEx (gridNode 0 dx j)
  let uM : ℤ → Fin 3 → ℝ := fun j ↦ uEx (cellMidpoint 0 dx j)
  let uA : ℤ → Fin 3 → ℝ := fun j ↦ (1 / 6 : ℝ) • uN j + (2 / 3 : ℝ) • uM j +
    (1 / 6 : ℝ) • uN (j + 1)
  have huQ (j : ℤ) : pampaQuarterPoint (uN j) (uA j) (uN (j + 1)) = uEx (cellQuarter 0 dx j) := by
    rw [pampaQuarterPoint_of_simpson rfl]
    exact ext_fin3 (by simp [uN, uM, uEx, hEx, gridNode_apply, cellMidpoint_apply,
        cellQuarter_apply]; ring)
      (by simp [uN, uM, uEx])
      (by simp [uN, uM, uEx, hEx, gridNode_apply, cellMidpoint_apply, cellQuarter_apply]; ring)
  have hG : IsRSWGeostrophicAtRest 2 0 dx dB fCor uN uA uM := by
    rw [isRSWGeostrophicAtRest_iff]; intro j
    have huEx0 (x : ℝ) : uEx x 0 = hEx x := rfl
    have huEx2 (x : ℝ) : uEx x 2 = 2 * hEx x := rfl
    refine ⟨pampaRawMidpoint_of_simpson rfl, rfl, by simp [uA, uN, uM, uEx], ?_, ?_⟩
    · rw [huQ j]; simp only [hydrostaticPressureFlux_apply, scLobattoIIICellHalf_apply,
        Pi.add_apply, Pi.smul_apply, smul_eq_mul, rswSource_one, uN, uM, huEx0, huEx2, hEx, dB,
        fCor, coriolisLinear_apply, gridNode_apply, cellMidpoint_apply, cellQuarter_apply]; ring
    · simp only [hydrostaticPressureFlux_apply, scLobattoIIICellFull_apply, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul, rswSource_one, uN, uM, huEx0, huEx2, hEx, dB, fCor,
        coriolisLinear_apply, gridNode_apply, cellMidpoint_apply, Int.cast_add, Int.cast_one]; ring
  have hMainN := hMain N hN
  dsimp only at hMainN
  rw [sub_zero] at hMainN
  have hdx_eq : (1 - 0 : ℝ) / (N : ℝ) = dx := by simp [dx]
  have hInst := hMainN hStep uN uA uM (hG.on_mesh N)
    (fun k hk ↦ ⟨hhMin _ (gridNode_mem_Icc zero_lt_one hN hdx_eq.symm hk),
      by simp [uN, uEx, v]; ring⟩)
    (fun k hk ↦ ⟨hhMin _ (gridCell_mem_Icc zero_lt_one hN (dx := dx) hdx_eq.symm hk).2.2.2.2,
      by simp [uM, uEx, v]; ring⟩)
    (by simp [uN, uEx, gridNode_apply])
  exact ⟨uN, uA, uM, hG, by simp only [uN, uEx, hEx, gridNode_apply, zero_add, Int.cast_zero,
    zero_mul, Int.cast_one, one_mul, Matrix.cons_val_zero]; linarith, hInst.1, hInst.2⟩

end Papers.arxiv_2510_26862
