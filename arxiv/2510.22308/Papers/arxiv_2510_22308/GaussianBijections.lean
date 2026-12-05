module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Anas A. Rahman, Daniel Munoz George, and James A. Mingo, "Corrections to Classical Matrix
Ensemble Moments, Non-Crossing Annular Pairings, and Ribbon Graphs", arXiv:2510.22308 (2025-10-25),
https://arxiv.org/abs/2510.22308v1. Original paper copyright (c) 2025 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2510_22308.RibbonGraphs

import TauCeti.GroupTheory.Perm.SumCongr

/-!
# Gaussian Ensemble Ribbon Graph Bijections and Annular Pairings

Formalization of Sections 2.1, 2.2, and 2.3 of Rahman, Munoz George, and Mingo (`arXiv:2510.22308`,
2025-10-25): the bijections between next-to-leading and order `1/N²` ribbon graph sets for the GOE
and GUE and symmetric, toroidal, and Klein bottle non-crossing annular pairings.

## Main declarations

All declarations reside in `namespace Papers.arxiv_2510_22308`:

- `nonorientableGenusOneEquivSymAnnular`, `card_nonorientableRibbonGraphs_one`, `fig7Tau1`:
  bijection `b₁(n) ≃ NC₂^δ(n, -n)` (`τ₁ ↦ τ₁ * tau0 n`) for projective-plane ribbon graphs, its
  cardinality identity, and the concrete `n = 6` witness from Figure 7.
- `torusRefPerm`, `orbitCount_torusRefPerm`, `sameCycle_torusRefPerm_iff`,
  `orbitCount_inv_mul_torusRefPerm`, `isPretransitive_closure_torusRefPerm`, `ncTorusPairingSlice`,
  `ncTorusPairing`, `orientableRibbonGraphs_one_eq_ncTorusPairing`, `orientableGenusOneEquivTorus`,
  `card_orientableRibbonGraphs_one`, `fig8Pairing`: toroidal reference permutations `1_n(u - 1, v)`,
  reusable cycle-splitting and transitivity lemmas, toroidal annular pairing slices
  `NC_{2,u,v}^T(n)` and union `NC_2^T(n)`, equality `a₁(n) = NC_2^T(n)`, and the concrete `n = 6`
  witness from Figure 8.
- `kleinRefPerm`, `kleinRefPerm_eq_tildeOne_mul`, `tau0_mul_kleinRefPerm_mul_tau0`, `inKleinCycle`,
  `orbitCount_kleinRefPerm`, `sameCycle_kleinRefPerm_iff`, `orbitCount_inv_mul_kleinRefPerm`,
  `isPretransitive_closure_kleinRefPerm`: Klein bottle reference permutations `1̃_{n,u,v}`, exact
  cycle decomposition into two `n`-cycles, and reusable cycle-splitting and sign-parity
  transitivity theorems for `δ`-symmetric permutations.
- `ncKleinPairingSlice`, `ncKleinPairingLiteral`, `ncKleinPairing`, `erratum2Witness`,
  `erratum2Witness_mem_nonorientableRibbonGraphs`,
  `erratum2Witness_mul_tau0_notMem_ncKleinPairingLiteral`,
  `erratum2Witness_mul_tau0_mem_ncKleinPairing`,
  `card_nonorientableRibbonGraphs_two_four_gt_literal`, `nonorientableGenusTwoEquivKlein`,
  `card_nonorientableRibbonGraphs_two`, `fig9Tau1`: Klein bottle annular pairing slices
  `NC_{2,u,v}^K(n)`, literal (`1 ≤ u < v < n`) and repaired (`1 ≤ u < v ≤ n`) unions, the `n = 4`
  witness separating them, the bijection `b₂(n) ≃ NC₂^K(n)` (`τ₁ ↦ τ₁ * tau0 n`), and the
  concrete `n = 4` witness from Figure 9.

## Source correspondence

- `AnnularPairings.tex` (`\label{s2.1}`, lines 412–858):
  - `\label{prop5}` and `\label{fig7}`: `nonorientableGenusOneEquivSymAnnular`,
    `card_nonorientableRibbonGraphs_one`, `fig7Tau1`.
  - `\label{def8}`: `torusRefPerm`, `ncTorusPairingSlice`, `ncTorusPairing`.
  - `\label{prop6}` and `\label{fig8}`: `orbitCount_inv_mul_torusRefPerm`,
    `orientableRibbonGraphs_one_eq_ncTorusPairing`, `orientableGenusOneEquivTorus`,
    `card_orientableRibbonGraphs_one`, `fig8Pairing`.
  - `\label{def9}`: `kleinRefPerm`, `ncKleinPairingSlice`, `ncKleinPairingLiteral`,
    `ncKleinPairing`.
  - `\label{prop7}` and Fig. 9: `orbitCount_inv_mul_kleinRefPerm`,
    `isPretransitive_closure_kleinRefPerm`, `nonorientableGenusTwoEquivKlein`,
    `card_nonorientableRibbonGraphs_two`, `fig9Tau1`.

## Formalization Notes

- Statement discrepancy in `\label{def9}` (lines 638, 647) and the proof of `\label{prop7}`
  (line 817): the union defining `NC_2^K(n)` is indexed over `1 ≤ u < v < n` instead of
  `1 ≤ u < v ≤ n`. On `n = 4`, the Klein bottle ribbon graph
  `τ₁ = (1, 4)(-1, -4)(2, 3)(-2, -3) ∈ b₂(4)` (`erratum2Witness`) maps under `τ₁ ↦ τ₁ * tau0 4`
  to `(1, -4)(4, -1)(2, -3)(3, -2)`, whose unique twisted minimal positive index has `u = 1` and
  `v = 4 = n`; hence `erratum2Witness * tau0 4 ∉ ncKleinPairingLiteral 4` (with
  `|b₂(4)| = 4 > 2 = |ncKleinPairingLiteral 4|`), whereas allowing `v ≤ n` (`u < v` in `Fin n`,
  `ncKleinPairing n`) restores the bijection `b₂(n) ≃ NC₂^K(n)`.
-/

public section

namespace Papers.arxiv_2510_22308

open Equiv Equiv.Perm Finset TauCeti

/-! ### Shared Permutation Helpers and Decidability Instances -/

section HelpersAndDecidability

/-- Decidability of membership in `ncSet γ`. -/
instance instDecidablePredMemNcSet {α : Type*} [Fintype α] [DecidableEq α] (γ : Equiv.Perm α) :
    DecidablePred (· ∈ ncSet γ) := fun π ↦
  decidable_of_iff (IsNoncrossingWrt π γ) mem_ncSet_iff.symm

/-- Decidability of membership in `ncPairingSet γ`. -/
instance instDecidablePredMemNcPairingSet {α : Type*} [Fintype α] [DecidableEq α]
    (γ : Equiv.Perm α) : DecidablePred (· ∈ ncPairingSet γ) := fun π ↦
  decidable_of_iff (IsNoncrossingWrt π γ ∧ TauCeti.IsPerfectMatching π) mem_ncPairingSet_iff.symm

/-- Decidability of membership in `ncDeltaSet n γ`. -/
instance instDecidablePredMemNcDeltaSet (n : ℕ) (γ : Equiv.Perm (Fin n × Bool)) :
    DecidablePred (· ∈ ncDeltaSet n γ) := fun π ↦
  decidable_of_iff (IsNoncrossingWrt π γ ∧ IsDeltaSymmetric n π) mem_ncDeltaSet_iff.symm

/-- Decidability of membership in `ncDeltaPairingSet n γ`. -/
instance instDecidablePredMemNcDeltaPairingSet (n : ℕ) (γ : Equiv.Perm (Fin n × Bool)) :
    DecidablePred (· ∈ ncDeltaPairingSet n γ) := fun π ↦
  decidable_of_iff
    (IsNoncrossingWrt π γ ∧ IsDeltaSymmetric n π ∧ TauCeti.IsPerfectMatching π)
    mem_ncDeltaPairingSet_iff.symm

/-- Decidability of membership in `ncSymAnnular n`. -/
instance instDecidablePredMemNcSymAnnular (n : ℕ) :
    DecidablePred (· ∈ ncSymAnnular n) := fun π ↦
  decidable_of_iff (IsNoncrossingWrt π (tildeOne n) ∧ IsDeltaSymmetric n π)
    mem_ncSymAnnular_iff.symm

/-- Decidability of membership in `ncPairingSymAnnular n`. -/
instance instDecidablePredMemNcPairingSymAnnular (n : ℕ) :
    DecidablePred (· ∈ ncPairingSymAnnular n) := fun π ↦
  decidable_of_iff
    (IsNoncrossingWrt π (tildeOne n) ∧ IsDeltaSymmetric n π ∧ TauCeti.IsPerfectMatching π)
    mem_ncPairingSymAnnular_iff.symm

private theorem inv_eq_self_of_isPerfectMatching {α : Type*} {σ : Equiv.Perm α}
    (hσ : TauCeti.IsPerfectMatching σ) : σ⁻¹ = σ :=
  inv_eq_iff_mul_eq_one.mpr (Equiv.ext fun x ↦ by change σ (σ x) = x; exact hσ.apply_apply x)

private theorem orbitCount_conj_perm {α : Type*} (g σ : Equiv.Perm α) :
    TauCeti.orbitCount (g * σ * g⁻¹) = TauCeti.orbitCount σ := by
  have h : g.permCongr σ = g * σ * g⁻¹ := Equiv.ext fun x ↦ by
    simp only [Equiv.permCongr_apply, Equiv.Perm.mul_apply, Equiv.Perm.coe_inv]
  rw [← h, Equiv.orbitCount_permCongr]

private theorem orbitCount_subtype_add {α : Type*} [Finite α] (σ : Equiv.Perm α)
    (P : α → Prop) (hP : ∀ x, P (σ x) ↔ P x) :
    TauCeti.orbitCount (σ.subtypePerm hP) +
      TauCeti.orbitCount (σ.subtypePerm (p := fun x ↦ ¬ P x) fun x ↦ not_congr (hP x)) =
      TauCeti.orbitCount σ := by
  classical
  let e : {x // P x} ⊕ {x // ¬ P x} ≃ α := Equiv.sumCompl P
  have hσe : e.permCongr (Equiv.Perm.sumCongr (σ.subtypePerm hP)
      (σ.subtypePerm (p := fun x ↦ ¬ P x) fun x ↦ not_congr (hP x))) = σ := by
    ext1 x; by_cases hx : P x <;> simp [e, Equiv.permCongr_apply, hx]
  rw [← Equiv.Perm.orbitCount_sumCongr, ← Equiv.orbitCount_permCongr e, hσe]

private theorem subtypePerm_zpow_val {α : Type*} (σ : Equiv.Perm α) {P : α → Prop}
    (hP : ∀ x, P (σ x) ↔ P x) (m : ℤ) (w : {x // P x}) :
    (((σ.subtypePerm hP) ^ m) w).1 = (σ ^ m) w.1 := by
  induction m using Int.induction_on generalizing w with
  | zero => simp
  | succ m ih =>
    have h1 : ((σ.subtypePerm hP) ^ ((m : ℤ) + 1)) w =
        ((σ.subtypePerm hP) ^ (m : ℤ)) ((σ.subtypePerm hP) w) := by
      rw [zpow_add, zpow_one, Equiv.Perm.mul_apply]
    have h2 : (σ ^ ((m : ℤ) + 1)) w.1 = (σ ^ (m : ℤ)) (σ w.1) := by
      rw [zpow_add, zpow_one, Equiv.Perm.mul_apply]
    rw [h1, ih, Equiv.Perm.subtypePerm_apply, h2]
  | pred m ih =>
    have h1 : ((σ.subtypePerm hP) ^ (-(m : ℤ) - 1)) w =
        ((σ.subtypePerm hP) ^ (-(m : ℤ))) ((σ.subtypePerm hP)⁻¹ w) := by
      rw [sub_eq_add_neg, zpow_add, zpow_neg_one, Equiv.Perm.mul_apply]
    have h2 : (σ ^ (-(m : ℤ) - 1)) w.1 = (σ ^ (-(m : ℤ))) (σ⁻¹ w.1) := by
      rw [sub_eq_add_neg, zpow_add, zpow_neg_one, Equiv.Perm.mul_apply]
    have hinv : ((σ.subtypePerm hP)⁻¹ w).1 = σ⁻¹ w.1 := by
      apply σ.injective
      have hsub := (σ.subtypePerm hP).apply_symm_apply w
      exact (congrArg Subtype.val hsub).trans (by rw [← Equiv.Perm.mul_apply, mul_inv_cancel]; rfl)
    rw [h1, ih, hinv, h2]

private theorem zpow_invariance_of_apply {α β : Type*} (σ : Equiv.Perm α) (f : α → β)
    (hf : ∀ x, f (σ x) = f x) (k : ℤ) (x : α) : f ((σ ^ k) x) = f x := by
  induction k using Int.induction_on generalizing x with
  | zero => simp
  | succ k ih =>
    have h : (σ ^ ((k : ℤ) + 1)) x = (σ ^ (k : ℤ)) (σ x) := by
      rw [zpow_add, zpow_one, Equiv.Perm.mul_apply]
    rw [h, ih, hf]
  | pred k ih =>
    have h1 := hf ((σ ^ (-(k : ℤ) - 1)) x)
    have h2 : σ ((σ ^ (-(k : ℤ) - 1)) x) = (σ ^ (-(k : ℤ))) x := by
      rw [← Equiv.Perm.mul_apply, ← zpow_one_add, show (1 : ℤ) + (-(k : ℤ) - 1) = -(k : ℤ) by omega]
    rw [h2, ih] at h1; exact h1.symm

private theorem isPretransitive_of_two_halves {α : Type*} {π γ : Equiv.Perm α} {f : α → Bool}
    (hsame : ∀ p q : α, f p = f q → γ.SameCycle p q)
    {x₀ : α} (hx₀ : f x₀ = true) (hπx₀ : f (π x₀) = false) :
    MulAction.IsPretransitive (Subgroup.closure {π, γ}) α := by
  refine ⟨fun x y ↦ ?_⟩
  let G := Subgroup.closure ({π, γ} : Set (Equiv.Perm α))
  have hπG : π ∈ G := Subgroup.subset_closure (by simp)
  have hγG : γ ∈ G := Subgroup.subset_closure (by simp)
  have hstep : ∀ p q : α, f p = f q → ∃ g : G, (g : Equiv.Perm α) p = q := fun p q hpq ↦ by
    obtain ⟨k, hk⟩ := hsame p q hpq; exact ⟨⟨γ ^ k, zpow_mem hγG k⟩, hk⟩
  by_cases hxy : f x = f y
  · obtain ⟨g, hg⟩ := hstep x y hxy; exact ⟨g, hg⟩
  · cases hx : f x
    · have hy : f y = true := by cases hy' : f y <;> simp_all
      obtain ⟨g₁, hg₁⟩ := hstep x (π x₀) (hx.trans hπx₀.symm)
      obtain ⟨g₂, hg₂⟩ := hstep x₀ y (hx₀.trans hy.symm)
      refine ⟨g₂ * ⟨π⁻¹, inv_mem hπG⟩ * g₁, ?_⟩
      change (g₂ : Equiv.Perm α) (π⁻¹ ((g₁ : Equiv.Perm α) x)) = y
      have hcancel : π⁻¹ (π x₀) = x₀ := by rw [← Equiv.Perm.mul_apply, inv_mul_cancel]; rfl
      rw [hg₁, hcancel, hg₂]
    · have hy : f y = false := by cases hy' : f y <;> simp_all
      obtain ⟨g₁, hg₁⟩ := hstep x x₀ (hx.trans hx₀.symm)
      obtain ⟨g₂, hg₂⟩ := hstep (π x₀) y (hπx₀.trans hy.symm)
      refine ⟨g₂ * ⟨π, hπG⟩ * g₁, ?_⟩
      change (g₂ : Equiv.Perm α) (π ((g₁ : Equiv.Perm α) x)) = y
      rw [hg₁, hg₂]

private theorem perm_preserves_bool_of_forall_true {α : Type*} [Finite α]
    (π : Equiv.Perm α) (f : α → Bool) (hmaps : ∀ x, f x = true → f (π x) = true) (x : α) :
    f (π x) = true ↔ f x = true := by
  classical
  let _ := Fintype.ofFinite α
  let s := (Finset.univ : Finset α).filter fun z ↦ f z = true
  have hsub : s.image π ⊆ s := fun y hy ↦ by
    rcases Finset.mem_image.1 hy with ⟨z, hz, rfl⟩
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hmaps z (Finset.mem_filter.1 hz).2⟩
  have heq := Finset.eq_of_subset_of_card_le hsub
    (by rw [Finset.card_image_of_injective _ π.injective])
  refine ⟨fun hx ↦ ?_, hmaps x⟩
  have hm : π x ∈ s.image π := by rw [heq]; exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hx⟩
  rcases Finset.mem_image.1 hm with ⟨z, hz, hzx⟩
  rw [← π.injective hzx]; exact (Finset.mem_filter.1 hz).2

private theorem val_finRotate_eq_ite {m : ℕ} (i : Fin m) :
    (finRotate m i : ℕ) = if i.1 + 1 = m then 0 else i.1 + 1 := by
  cases m with
  | zero => exact i.elim0
  | succ k =>
    by_cases h : i.1 + 1 = k + 1
    · rw [show i = Fin.last k from Fin.ext (by simp [Fin.val_last]; omega), finRotate_last]; simp
    · have hlt : i.1 < k := by omega
      have heq : (⟨i.1, hlt.trans_le k.le_succ⟩ : Fin (k + 1)) = i := rfl
      rw [← heq, finRotate_of_lt hlt]; simp; omega

private theorem val_finRotate_symm_eq_ite {m : ℕ} (i : Fin m) :
    ((finRotate m).symm i : ℕ) = if i.1 = 0 then m - 1 else i.1 - 1 := by
  have hi := i.isLt
  let j : Fin m := ⟨if i.1 = 0 then m - 1 else i.1 - 1, by split_ifs <;> omega⟩
  have hj : finRotate m j = i := by
    apply Fin.ext; rw [val_finRotate_eq_ite]; dsimp only [j]; split_ifs <;> omega
  have h1 : (finRotate m).symm i = j := by rw [← hj, Equiv.symm_apply_apply]
  rw [h1]

end HelpersAndDecidability

/-! ### Section 2.1: Projective-Plane Ribbon Graphs (`b₁(n) ≃ NC₂^δ(n, -n)`) -/

section ProjectivePlane

private theorem isDeltaSymmetric_and_pm_of_comm_tau0 {n : ℕ} {τ₁ : Equiv.Perm (Fin n × Bool)}
    (hpm : TauCeti.IsPerfectMatching τ₁) (hcomm : tau0 n * τ₁ = τ₁ * tau0 n)
    (hprod : TauCeti.IsPerfectMatching (tau0 n * τ₁)) :
    IsDeltaSymmetric n (τ₁ * tau0 n) ∧ TauCeti.IsPerfectMatching (τ₁ * tau0 n) := by
  have hpm_mul : TauCeti.IsPerfectMatching (τ₁ * tau0 n) := hcomm ▸ hprod
  refine ⟨isDeltaSymmetric_iff _ _ |>.2 ⟨fun r ⟨hr, _⟩ ↦ ?_, ?_⟩, hpm_mul⟩
  · apply hpm.apply_ne (r, false)
    exact (show τ₁ (r, false) = (τ₁ * tau0 n) (r, true) by simp [Equiv.Perm.mul_apply]).trans hr
  · rw [inv_eq_self_of_isPerfectMatching hpm_mul]
    calc tau0 n * (τ₁ * tau0 n) * tau0 n = (tau0 n * τ₁) * (tau0 n * tau0 n) := by group
      _ = τ₁ * tau0 n := by rw [tau0_mul_self, mul_one, hcomm]

private theorem comm_tau0_and_pm_of_isDeltaSymmetric {n : ℕ} {π : Equiv.Perm (Fin n × Bool)}
    (hδ : IsDeltaSymmetric n π) (hpm : TauCeti.IsPerfectMatching π) :
    TauCeti.IsPerfectMatching (π * tau0 n) ∧ tau0 n * (π * tau0 n) = (π * tau0 n) * tau0 n ∧
      TauCeti.IsPerfectMatching (tau0 n * (π * tau0 n)) := by
  have hconj := (isDeltaSymmetric_iff _ _).1 hδ |>.2
  rw [inv_eq_self_of_isPerfectMatching hpm] at hconj
  have hcomm_π : tau0 n * π = π * tau0 n := by
    calc tau0 n * π = (tau0 n * π * tau0 n) * tau0 n := by
            rw [mul_assoc, mul_assoc, tau0_mul_self, mul_one]
      _ = π * tau0 n := by rw [hconj]
  have hcomm_τ : tau0 n * (π * tau0 n) = (π * tau0 n) * tau0 n := by
    rw [← mul_assoc, hcomm_π]
  have hprod : tau0 n * (π * tau0 n) = π := by
    rw [← mul_assoc, hcomm_π, mul_assoc, tau0_mul_self, mul_one]
  exact ⟨hδ.mul_tau0_isPerfectMatching hpm, hcomm_τ, hprod.symm ▸ hpm⟩

private theorem orbitCount_tau2_mul_mul_tau0 {n : ℕ} (π : Equiv.Perm (Fin n × Bool)) :
    TauCeti.orbitCount (tau2 n * (π * tau0 n)) = TauCeti.orbitCount (π⁻¹ * tildeOne n) := by
  calc
    TauCeti.orbitCount (tau2 n * (π * tau0 n))
      = TauCeti.orbitCount ((tau2 n * π) * tau0 n) := by rw [mul_assoc]
    _ = TauCeti.orbitCount (tau0 n * (tau2 n * π)) := TauCeti.orbitCount_mul_comm _ _
    _ = TauCeti.orbitCount ((tau0 n * tau2 n) * π) := by rw [mul_assoc]
    _ = TauCeti.orbitCount (π * (tau0 n * tau2 n)) := TauCeti.orbitCount_mul_comm _ _
    _ = TauCeti.orbitCount ((π * (tau0 n * tau2 n))⁻¹) := (Equiv.Perm.orbitCount_inv _).symm
    _ = TauCeti.orbitCount (tau2 n * tau0 n * π⁻¹) := by
          rw [mul_inv_rev, mul_inv_rev, tau2_inv, tau0_inv, mul_assoc]
    _ = TauCeti.orbitCount (π⁻¹ * tildeOne n) := by
          rw [tau2_mul_tau0_eq_tildeOne, TauCeti.orbitCount_mul_comm]

private theorem mul_tau0_mem_ncPairingSymAnnular {n : ℕ} {τ₁ : Equiv.Perm (Fin n × Bool)}
    (hτ₁ : τ₁ ∈ nonorientableRibbonGraphs 1 n) :
    τ₁ * tau0 n ∈ ncPairingSymAnnular n := by
  have ⟨hn, _⟩ := pos_and_even_of_mem_nonorientableRibbonGraphs hτ₁
  obtain ⟨hpm, hcomm, hprod, ⟨a, ha⟩, hcnt⟩ := mem_nonorientableRibbonGraphs_iff.1 hτ₁
  obtain ⟨hδ, hpm_φ⟩ := isDeltaSymmetric_and_pm_of_comm_tau0 hpm hcomm hprod
  have hφ_inv : (τ₁ * tau0 n)⁻¹ = tau0 n * τ₁ := by
    rw [mul_inv_rev, tau0_inv, inv_eq_self_of_isPerfectMatching hpm]
  have horb_φ : TauCeti.orbitCount (τ₁ * tau0 n) = n := by
    have hc := hpm_φ.two_mul_orbitCount
    simp only [Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_bool] at hc
    omega
  have horb_prod : TauCeti.orbitCount ((τ₁ * tau0 n)⁻¹ * tildeOne n) = n := by
    have h1 : (τ₁ * tau0 n)⁻¹ * tildeOne n = tau0 n * (τ₁ * tau2 n) * (tau0 n)⁻¹ := by
      rw [hφ_inv, ← tau2_mul_tau0_eq_tildeOne, tau0_inv]; group
    rw [h1, orbitCount_conj_perm, TauCeti.orbitCount_mul_comm]; omega
  have horb_tilde : TauCeti.orbitCount (tildeOne n) = 2 := by
    rw [orbitCount_tildeOne, ite_eq_right hn.ne']
  have hcross : (!(((τ₁ * tau0 n) (a, false)).2) : Bool) = false := by
    have h1 : ((τ₁ * tau0 n) (a, false)).2 = true := by simpa [Equiv.Perm.mul_apply] using ha
    rw [h1]; rfl
  have htrans := isPretransitive_of_two_halves (π := τ₁ * tau0 n) (γ := tildeOne n)
    (f := fun p ↦ !p.2) (fun p q hpq ↦ sameCycle_tildeOne_iff.2 (Bool.not_inj hpq))
    (x₀ := (a, false)) rfl hcross
  have hnc : IsNoncrossingWrt (τ₁ * tau0 n) (tildeOne n) := by
    rw [isNoncrossingWrt_iff_isPretransitive]
    refine ⟨htrans, ?_⟩
    simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]; omega
  exact mem_ncPairingSymAnnular_iff.2 ⟨hnc, hδ, hpm_φ⟩

private theorem mul_tau0_mem_nonorientableRibbonGraphs_one {n : ℕ}
    {π : Equiv.Perm (Fin n × Bool)} (hπ : π ∈ ncPairingSymAnnular n) :
    π * tau0 n ∈ nonorientableRibbonGraphs 1 n := by
  obtain ⟨hnc, hδ, hpm⟩ := mem_ncPairingSymAnnular_iff.1 hπ
  have _ : Nonempty (Fin n × Bool) := hnc.nonempty
  have hn : 0 < n := (Classical.arbitrary (Fin n × Bool)).1.pos
  obtain ⟨hpm_τ, hcomm, hprod⟩ := comm_tau0_and_pm_of_isDeltaSymmetric hδ hpm
  obtain ⟨htrans, heul⟩ := isNoncrossingWrt_iff_isPretransitive π (tildeOne n) |>.1 hnc
  have hex : ∃ a : Fin n, (π (a, false)).2 = true := by
    by_contra hno; push Not at hno
    have hmaps : ∀ p : Fin n × Bool, (!p.2) = true → (!(π p).2) = true := by
      rintro ⟨a, (_ | _)⟩ hp
      · cases hb : (π (a, false)).2 <;> [rfl; exact absurd hb (hno a)]
      · simp at hp
    have hpres := perm_preserves_bool_of_forall_true π (fun p ↦ !p.2) hmaps
    have hinv_G : ∀ g ∈ Subgroup.closure ({π, tildeOne n} : Set (Equiv.Perm (Fin n × Bool))),
        ∀ p : Fin n × Bool, (!(g p).2) = true ↔ (!p.2) = true := fun g hg ↦ by
      induction hg using Subgroup.closure_induction with
      | mem f hf => intro p; rcases hf with rfl | rfl <;> [exact hpres p; simp]
      | one => intro p; rfl
      | mul _ _ _ _ ih₁ ih₂ => intro p; exact (ih₁ _).trans (ih₂ p)
      | inv f _ ih => intro p; simpa using (ih (f⁻¹ p)).symm
    let i0 : Fin n := ⟨0, hn⟩
    obtain ⟨⟨g, hg⟩, hgx⟩ := htrans.exists_smul_eq (i0, false) (i0, true)
    have h1 := (hinv_G g hg (i0, false)).2 rfl
    change (!(g (i0, false)).2) = true at h1; change g (i0, false) = (i0, true) at hgx
    rw [hgx] at h1; simp at h1
  obtain ⟨a, ha⟩ := hex
  have htw : ((π * tau0 n) (a, true)).2 = true := by simpa [Equiv.Perm.mul_apply] using ha
  have horb_π : TauCeti.orbitCount π = n := by
    have hc := hpm.two_mul_orbitCount
    simp only [Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_bool] at hc
    omega
  have horb_tilde : TauCeti.orbitCount (tildeOne n) = 2 := by
    rw [orbitCount_tildeOne, ite_eq_right hn.ne']
  have horb_inv : TauCeti.orbitCount (π⁻¹ * tildeOne n) = n := by
    simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool] at heul; omega
  exact mem_nonorientableRibbonGraphs_iff.2
    ⟨hpm_τ, hcomm, hprod, ⟨a, htw⟩, by rw [orbitCount_tau2_mul_mul_tau0]; omega⟩

/-- Bijection `b₁(n) ≃ NC₂^δ(n, -n)` between Euler genus `1` non-orientable ribbon graphs on `n`
half-edges and symmetric non-crossing annular pairings on `±[n]`, given in both directions by
right-multiplication by `tau0 n`. -/
def nonorientableGenusOneEquivSymAnnular (n : ℕ) :
    nonorientableRibbonGraphs 1 n ≃ ncPairingSymAnnular n where
  toFun τ₁ := ⟨τ₁.1 * tau0 n, mul_tau0_mem_ncPairingSymAnnular τ₁.2⟩
  invFun π := ⟨π.1 * tau0 n, mul_tau0_mem_nonorientableRibbonGraphs_one π.2⟩
  left_inv τ₁ := Subtype.ext (by dsimp only; rw [mul_assoc, tau0_mul_self, mul_one])
  right_inv π := Subtype.ext (by dsimp only; rw [mul_assoc, tau0_mul_self, mul_one])

/-- Forward evaluation of `nonorientableGenusOneEquivSymAnnular`. -/
@[simp, grind =]
theorem nonorientableGenusOneEquivSymAnnular_apply (n : ℕ)
    (τ₁ : nonorientableRibbonGraphs 1 n) :
    (nonorientableGenusOneEquivSymAnnular n τ₁ : Equiv.Perm (Fin n × Bool)) = τ₁.1 * tau0 n := by
  rfl

/-- Inverse evaluation of `nonorientableGenusOneEquivSymAnnular`. -/
@[simp, grind =]
theorem nonorientableGenusOneEquivSymAnnular_symm_apply (n : ℕ)
    (π : ncPairingSymAnnular n) :
    ((nonorientableGenusOneEquivSymAnnular n).symm π : Equiv.Perm (Fin n × Bool)) =
      π.1 * tau0 n := by
  rfl

/-- Cardinality identity `|b₁(n)| = |NC₂^δ(n, -n)|` for all `n : ℕ`. -/
theorem card_nonorientableRibbonGraphs_one (n : ℕ) :
    Fintype.card (nonorientableRibbonGraphs 1 n) = Fintype.card (ncPairingSymAnnular n) :=
  Fintype.card_congr (nonorientableGenusOneEquivSymAnnular n)

/-- Concrete projective-plane ribbon graph `τ₁ = (1, 5)(-1, -5)(2, 6)(-2, -6)(3, -4)(-3, 4)` on
`±[6]`. -/
@[expose] def fig7Tau1 : Equiv.Perm (Fin 6 × Bool) :=
  Equiv.swap (0, true) (4, true) * Equiv.swap (0, false) (4, false) *
    Equiv.swap (1, true) (5, true) * Equiv.swap (1, false) (5, false) *
    Equiv.swap (2, true) (3, false) * Equiv.swap (2, false) (3, true)

/-- `fig7Tau1` belongs to `nonorientableRibbonGraphs 1 6` (`b₁(6)`). -/
theorem fig7Tau1_mem_nonorientableRibbonGraphs :
    fig7Tau1 ∈ nonorientableRibbonGraphs 1 6 := by decide

/-- The image `fig7Tau1 * tau0 6` belongs to `ncPairingSymAnnular 6` (`NC₂^δ(6, -6)`). -/
theorem fig7Tau1_mul_tau0_mem_ncPairingSymAnnular :
    fig7Tau1 * tau0 6 ∈ ncPairingSymAnnular 6 :=
  mul_tau0_mem_ncPairingSymAnnular fig7Tau1_mem_nonorientableRibbonGraphs

end ProjectivePlane

/-! ### Section 2.2: Toroidal Annular Pairings (`a₁(n) = NC₂^T(n)`) -/

section Toroidal

/-- Toroidal reference permutation `1_n(u - 1, v) = finRotate n * swap ((finRotate n).symm u) v`
on `Fin n`, uniformly handling `u = 0` (`(0, v) ≡ (n, v)` in 1-based indexing). -/
@[expose] def torusRefPerm {n : ℕ} (u v : Fin n) : Equiv.Perm (Fin n) :=
  finRotate n * Equiv.swap ((finRotate n).symm u) v

/-- Definitional formula for `torusRefPerm`. -/
theorem torusRefPerm_def {n : ℕ} (u v : Fin n) :
    torusRefPerm u v = finRotate n * Equiv.swap ((finRotate n).symm u) v := rfl

/-- Evaluation of `torusRefPerm u v` on `Fin n`. -/
@[simp, grind =]
theorem torusRefPerm_apply {n : ℕ} (u v x : Fin n) :
    torusRefPerm u v x = finRotate n (Equiv.swap ((finRotate n).symm u) v x) := rfl

/-- When `u < v` and `v + 1 < n`, `(finRotate n).symm u ≠ v`. -/
theorem finRotate_symm_ne_of_lt_of_add_one_lt {n : ℕ} {u v : Fin n}
    (huv : u < v) (hv : (v : ℕ) + 1 < n) : (finRotate n).symm u ≠ v := by
  intro heq
  have hval := congrArg Fin.val heq
  rw [val_finRotate_symm_eq_ite] at hval
  have huv' : u.1 < v.1 := huv
  split_ifs at hval <;> omega

/-- When `u < v` and `v + 1 < n`, `torusRefPerm u v` has exactly `2` cycles. -/
theorem orbitCount_torusRefPerm {n : ℕ} {u v : Fin n}
    (huv : u < v) (hv : (v : ℕ) + 1 < n) :
    TauCeti.orbitCount (torusRefPerm u v) = 2 := by
  have hn : n ≠ 0 := by omega
  have hne := finRotate_symm_ne_of_lt_of_add_one_lt huv hv
  have hrot : TauCeti.orbitCount (finRotate n) = 1 := by simp [TauCeti.orbitCount_finRotate, hn]
  have hsc : (finRotate n).SameCycle ((finRotate n).symm u) v :=
    TauCeti.orbitCount_le_one_iff.1 (by omega) _ _
  rw [torusRefPerm_def, TauCeti.orbitCount_mul_swap_of_sameCycle hne hsc, hrot]

/-- Boolean indicator of the outer cycle `[u, v]` of `torusRefPerm u v`. -/
@[expose] def inTorusOuter {n : ℕ} (u v x : Fin n) : Bool := decide (u ≤ x ∧ x ≤ v)

/-- Definitional formula for `inTorusOuter`. -/
theorem inTorusOuter_def {n : ℕ} (u v x : Fin n) :
    inTorusOuter u v x = decide (u ≤ x ∧ x ≤ v) := rfl

/-- Characterization of `inTorusOuter u v x = true`. -/
@[simp, grind =]
theorem inTorusOuter_eq_true_iff {n : ℕ} (u v x : Fin n) :
    inTorusOuter u v x = true ↔ u ≤ x ∧ x ≤ v := decide_eq_true_iff

private theorem torusRefPerm_val_of_mem_outer {n : ℕ} {u v x : Fin n}
    (hv : (v : ℕ) + 1 < n) (hx : u ≤ x ∧ x ≤ v) :
    (torusRefPerm u v x : ℕ) = if x = v then u.1 else x.1 + 1 := by
  by_cases hxv : x = v
  · subst hxv
    rw [torusRefPerm_apply, Equiv.swap_apply_right, Equiv.apply_symm_apply, ite_eq_left rfl]
  · have hx_lt_v : x.1 < v.1 := lt_of_le_of_ne hx.2 (Fin.val_ne_of_ne hxv)
    have hx_ne_symm : x ≠ (finRotate n).symm u := by
      intro heq; have hval := congrArg Fin.val heq
      rw [val_finRotate_symm_eq_ite] at hval; have hux : u.1 ≤ x.1 := hx.1
      split_ifs at hval <;> omega
    rw [torusRefPerm_apply, Equiv.swap_apply_of_ne_of_ne hx_ne_symm hxv, val_finRotate_eq_ite,
      ite_eq_right hxv, ite_eq_right (by omega)]

private theorem inTorusOuter_torusRefPerm {n : ℕ} {u v : Fin n}
    (huv : u < v) (hv : (v : ℕ) + 1 < n) (x : Fin n) :
    inTorusOuter u v (torusRefPerm u v x) = inTorusOuter u v x := by
  by_cases hx : u ≤ x ∧ x ≤ v
  · have hval := torusRefPerm_val_of_mem_outer hv hx
    have hmem : u ≤ torusRefPerm u v x ∧ torusRefPerm u v x ≤ v := by
      have huv' : u.1 < v.1 := huv; have h1 : u.1 ≤ x.1 ∧ x.1 ≤ v.1 := hx
      constructor <;> [change u.1 ≤ (torusRefPerm u v x : ℕ);
        change (torusRefPerm u v x : ℕ) ≤ v.1] <;> rw [hval] <;> split_ifs with hxv
      · exact le_rfl
      · omega
      · exact huv.le
      · have hne : x.1 ≠ v.1 := Fin.val_ne_of_ne hxv; omega
    rw [inTorusOuter_def, inTorusOuter_def, decide_eq_true hmem, decide_eq_true hx]
  · have hnot : ¬ (u ≤ torusRefPerm u v x ∧ torusRefPerm u v x ≤ v) := by
      by_cases hxs : x = (finRotate n).symm u
      · subst hxs; rw [torusRefPerm_apply, Equiv.swap_apply_left]; rintro ⟨_, h2⟩
        change (finRotate n v : ℕ) ≤ v.1 at h2
        rw [val_finRotate_eq_ite, ite_eq_right (by omega)] at h2; omega
      · have hxv : x ≠ v := fun h ↦ by subst h; exact hx ⟨huv.le, le_rfl⟩
        rw [torusRefPerm_apply, Equiv.swap_apply_of_ne_of_ne hxs hxv]; rintro ⟨h1, h2⟩
        change u.1 ≤ (finRotate n x : ℕ) at h1; change (finRotate n x : ℕ) ≤ v.1 at h2
        rw [val_finRotate_eq_ite] at h1 h2
        have hx_not : ¬ (u.1 ≤ x.1 ∧ x.1 ≤ v.1) := hx
        have hxs_val : x.1 ≠ ((finRotate n).symm u : ℕ) := Fin.val_ne_of_ne hxs
        rw [val_finRotate_symm_eq_ite] at hxs_val; have hlt_x := x.isLt
        split_ifs at h1 h2 hxs_val <;> omega
    rw [inTorusOuter_def, inTorusOuter_def, decide_eq_false hnot, decide_eq_false hx]

private theorem sameCycle_torusRefPerm_of_outer {n : ℕ} {u v x : Fin n}
    (hv : (v : ℕ) + 1 < n) (hx : u ≤ x ∧ x ≤ v) :
    (torusRefPerm u v).SameCycle u x := by
  have hstep : ∀ k : ℕ, u.1 + k ≤ v.1 →
      (((torusRefPerm u v) ^ k) u : ℕ) = u.1 + k := fun k hk ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      have ih_val := ih (by omega)
      let y := ((torusRefPerm u v) ^ k) u
      have hy : u ≤ y ∧ y ≤ v := ⟨by change u.1 ≤ y.1; omega, by change y.1 ≤ v.1; omega⟩
      have hyv : y ≠ v := fun h ↦ by have := congrArg Fin.val h; omega
      rw [pow_succ', Equiv.Perm.mul_apply, torusRefPerm_val_of_mem_outer hv hy,
        ite_eq_right hyv, ih_val]
      omega
  refine ⟨(x.1 - u.1 : ℕ), Fin.ext ?_⟩
  have hux : u.1 ≤ x.1 := hx.1; have hxv : x.1 ≤ v.1 := hx.2
  simpa [Nat.add_sub_of_le hux] using hstep (x.1 - u.1) (by omega)

/-- When `u < v` and `v + 1 < n`, two elements of `Fin n` lie in the same cycle of
`torusRefPerm u v` iff both lie in `[u, v]` or both lie outside `[u, v]`. -/
theorem sameCycle_torusRefPerm_iff {n : ℕ} {u v x y : Fin n}
    (huv : u < v) (hv : (v : ℕ) + 1 < n) :
    (torusRefPerm u v).SameCycle x y ↔ inTorusOuter u v x = inTorusOuter u v y := by
  have hpres : ∀ z : Fin n,
      (inTorusOuter u v (torusRefPerm u v z) = true) ↔ (inTorusOuter u v z = true) :=
    fun z ↦ by rw [inTorusOuter_torusRefPerm huv hv z]
  constructor
  · rintro ⟨k, rfl⟩
    exact (zpow_invariance_of_apply (torusRefPerm u v) (inTorusOuter u v)
      (inTorusOuter_torusRefPerm huv hv) k x).symm
  · intro heq
    cases hbx : inTorusOuter u v x
    · have hby : inTorusOuter u v y = false := heq.symm.trans hbx
      have hsplit := orbitCount_subtype_add (torusRefPerm u v)
        (fun z ↦ inTorusOuter u v z = true) hpres
      have horb_out : TauCeti.orbitCount
          ((torusRefPerm u v).subtypePerm (p := fun z ↦ inTorusOuter u v z = true) hpres) =
          1 := by
        have _ : Nonempty {z : Fin n // inTorusOuter u v z = true} :=
          ⟨⟨u, (inTorusOuter_eq_true_iff u v u).2 ⟨le_rfl, huv.le⟩⟩⟩
        refine le_antisymm (TauCeti.orbitCount_le_one_iff.2 fun a b ↦ ?_)
          (Equiv.Perm.orbitCount_pos _)
        obtain ⟨ka, hka⟩ := (sameCycle_torusRefPerm_of_outer hv
          ((inTorusOuter_eq_true_iff u v a.1).1 a.2)).symm
        obtain ⟨kb, hkb⟩ := sameCycle_torusRefPerm_of_outer hv
          ((inTorusOuter_eq_true_iff u v b.1).1 b.2)
        exact ⟨kb + ka, Subtype.ext
          (by rw [subtypePerm_zpow_val, zpow_add, Equiv.Perm.mul_apply, hka, hkb])⟩
      have horb_tot := orbitCount_torusRefPerm huv hv
      have horb_in : TauCeti.orbitCount
          ((torusRefPerm u v).subtypePerm (p := fun z ↦ ¬ inTorusOuter u v z = true)
            fun z ↦ not_congr (hpres z)) ≤ 1 := by omega
      obtain ⟨k, hk⟩ := TauCeti.orbitCount_le_one_iff.1 horb_in
        ⟨x, by rw [hbx]; decide⟩ ⟨y, by rw [hby]; decide⟩
      exact ⟨k, by simpa [subtypePerm_zpow_val] using congrArg Subtype.val hk⟩
    · have hby : inTorusOuter u v y = true := heq.symm.trans hbx
      exact (sameCycle_torusRefPerm_of_outer hv ((inTorusOuter_eq_true_iff u v x).1 hbx)).symm.trans
        (sameCycle_torusRefPerm_of_outer hv ((inTorusOuter_eq_true_iff u v y).1 hby))

/-- Reusable toroidal cut lemma: for any permutation `π : Equiv.Perm (Fin n)` with `π⁻¹ u = v`,
`u < v`, and `v + 1 < n`, replacing `finRotate n` by `torusRefPerm u v` splits a cycle of
`π⁻¹ * finRotate n`, increasing `orbitCount` by `1`. -/
theorem orbitCount_inv_mul_torusRefPerm {n : ℕ} (π : Equiv.Perm (Fin n)) {u v : Fin n}
    (huv : u < v) (hv : (v : ℕ) + 1 < n) (hπu : π⁻¹ u = v) :
    TauCeti.orbitCount (π⁻¹ * torusRefPerm u v) = TauCeti.orbitCount (π⁻¹ * finRotate n) + 1 := by
  have hne := finRotate_symm_ne_of_lt_of_add_one_lt huv hv
  have hsc : (π⁻¹ * finRotate n).SameCycle ((finRotate n).symm u) v :=
    ⟨1, by change π⁻¹ (finRotate n ((finRotate n).symm u)) = v; rw [Equiv.apply_symm_apply, hπu]⟩
  rw [torusRefPerm_def, ← mul_assoc]
  exact TauCeti.orbitCount_mul_swap_of_sameCycle hne hsc

/-- If `u < v`, `v + 1 < n`, and `π : Equiv.Perm (Fin n)` maps some `u' ∈ [u, v]` to a point
outside `[u, v]`, then `⟨π, torusRefPerm u v⟩` acts transitively on `Fin n`. -/
theorem isPretransitive_closure_torusRefPerm {n : ℕ} {π : Equiv.Perm (Fin n)} {u v u' : Fin n}
    (huv : u < v) (hv : (v : ℕ) + 1 < n) (hu' : u ≤ u' ∧ u' ≤ v)
    (hπu' : ¬ (u ≤ π u' ∧ π u' ≤ v)) :
    MulAction.IsPretransitive (Subgroup.closure {π, torusRefPerm u v}) (Fin n) :=
  isPretransitive_of_two_halves (f := inTorusOuter u v)
    (fun _ _ h ↦ (sameCycle_torusRefPerm_iff huv hv).2 h)
    ((inTorusOuter_eq_true_iff u v u').2 hu')
    (Bool.eq_false_iff.2 fun h ↦ hπu' ((inTorusOuter_eq_true_iff u v (π u')).1 h))

/-- Slice `NC_{2,u,v}^T(n)` of toroidal non-crossing annular pairings with respect to
`torusRefPerm u v` having `(u, v)` as a pair and mapping every `a < u` outside `[u, v]`. -/
@[expose] def ncTorusPairingSlice (n : ℕ) (u v : Fin n) : Set (Equiv.Perm (Fin n)) :=
  {π : Equiv.Perm (Fin n) | π ∈ ncPairingSet (torusRefPerm u v) ∧ π u = v ∧
    ∀ a : Fin n, a < u → ¬ (u ≤ π a ∧ π a ≤ v)}

/-- Membership characterization for `ncTorusPairingSlice`. -/
@[simp, grind =]
theorem mem_ncTorusPairingSlice_iff {n : ℕ} {u v : Fin n} {π : Equiv.Perm (Fin n)} :
    π ∈ ncTorusPairingSlice n u v ↔
      π ∈ ncPairingSet (torusRefPerm u v) ∧ π u = v ∧
        ∀ a : Fin n, a < u → ¬ (u ≤ π a ∧ π a ≤ v) := Iff.rfl

/-- Decidability of membership in `ncTorusPairingSlice n u v`. -/
instance instDecidablePredMemNcTorusPairingSlice (n : ℕ) (u v : Fin n) :
    DecidablePred (· ∈ ncTorusPairingSlice n u v) := fun π ↦
  decidable_of_iff
    (π ∈ ncPairingSet (torusRefPerm u v) ∧ π u = v ∧
      ∀ a : Fin n, a < u → ¬ (u ≤ π a ∧ π a ≤ v))
    mem_ncTorusPairingSlice_iff.symm

/-- Toroidal non-crossing annular pairings `NC_2^T(n)`: the union of `ncTorusPairingSlice n u v`
over `0 ≤ u < v` with `v + 1 < n` (`1 ≤ u < v < n` in 1-based indexing). -/
@[expose] def ncTorusPairing (n : ℕ) : Set (Equiv.Perm (Fin n)) :=
  {π : Equiv.Perm (Fin n) |
    ∃ u v : Fin n, u < v ∧ (v : ℕ) + 1 < n ∧ π ∈ ncTorusPairingSlice n u v}

/-- Membership characterization for `ncTorusPairing`. -/
@[simp, grind =]
theorem mem_ncTorusPairing_iff {n : ℕ} {π : Equiv.Perm (Fin n)} :
    π ∈ ncTorusPairing n ↔
      ∃ u v : Fin n, u < v ∧ (v : ℕ) + 1 < n ∧ π ∈ ncTorusPairingSlice n u v := Iff.rfl

/-- Decidability of membership in `ncTorusPairing n`. -/
instance instDecidablePredMemNcTorusPairing (n : ℕ) :
    DecidablePred (· ∈ ncTorusPairing n) := fun π ↦
  decidable_of_iff
    (∃ u : Fin n, ∃ v : Fin n, u < v ∧ (v : ℕ) + 1 < n ∧ π ∈ ncTorusPairingSlice n u v)
    mem_ncTorusPairing_iff.symm

/-- As subsets of `Equiv.Perm (Fin n)`, the genus `1` orientable ribbon graphs `a₁(n)` coincide
with the toroidal non-crossing annular pairings `NC₂^T(n)` for all `n : ℕ`. -/
theorem orientableRibbonGraphs_one_eq_ncTorusPairing (n : ℕ) :
    orientableRibbonGraphs 1 n = ncTorusPairing n := by
  ext π; constructor
  · intro hπ
    have ⟨hn_pos, _⟩ := pos_and_even_of_mem_orientableRibbonGraphs hπ
    obtain ⟨hpm, hcnt⟩ := mem_orientableRibbonGraphs_iff.1 hπ
    have hn_ne : n ≠ 0 := hn_pos.ne'
    have horb_π : 2 * TauCeti.orbitCount π = n := by
      simpa [Nat.card_eq_fintype_card, Fintype.card_fin] using hpm.two_mul_orbitCount
    have hnot_nc : ¬ IsNoncrossingWrt π (finRotate n) := fun hnc ↦ by
      have heul := (isNoncrossingWrt_iff π (finRotate n)).1 hnc |>.2
      have hrot : TauCeti.orbitCount (finRotate n) = 1 := by
        simp [TauCeti.orbitCount_finRotate, hn_ne]
      rw [Fintype.card_fin, hrot] at heul; omega
    obtain ⟨u₀, u₀', v₀, v₀', hu₀, hu₀', hv₀, hπu₀, hπu₀'⟩ :=
      (not_isNoncrossingWrt_finRotate_iff hn_ne hpm).1 hnot_nc
    classical
    let S := (Finset.univ : Finset (Fin n)).filter fun x ↦
      ∃ u' v' : Fin n, x < u' ∧ u' < π x ∧ π x < v' ∧ π u' = v'
    have hS : S.Nonempty := ⟨u₀, Finset.mem_filter.2 ⟨Finset.mem_univ _,
      ⟨u₀', v₀', hu₀, hπu₀.symm ▸ hu₀', hπu₀.symm ▸ hv₀, hπu₀'⟩⟩⟩
    let u := S.min' hS
    obtain ⟨u', v', huu', hu'v, hvv', hπu'⟩ := (Finset.mem_filter.1 (S.min'_mem hS)).2
    let v := π u
    have huv : u < v := huu'.trans hu'v
    have hv_lt : (v : ℕ) + 1 < n := by have h1 : v.1 < v'.1 := hvv'; have := v'.isLt; omega
    have hπinv_u : π⁻¹ u = v := by rw [inv_eq_self_of_isPerfectMatching hpm]
    have hsplit := orbitCount_inv_mul_torusRefPerm π huv hv_lt hπinv_u
    have horb_γ := orbitCount_torusRefPerm huv hv_lt
    have htrans := isPretransitive_closure_torusRefPerm (u := u) (v := v) (u' := u') huv hv_lt
      ⟨huu'.le, hu'v.le⟩ (by rw [hπu']; intro h; exact not_le_of_gt hvv' h.2)
    have hnc_tor : IsNoncrossingWrt π (torusRefPerm u v) := by
      rw [isNoncrossingWrt_iff_isPretransitive]
      refine ⟨htrans, ?_⟩; rw [hsplit, horb_γ, Fintype.card_fin]; omega
    have hno_through : ∀ a : Fin n, a < u → ¬ (u ≤ π a ∧ π a ≤ v) := by
      intro a hau ⟨hu_pa, hpa_v⟩
      have hpa_ne_u : π a ≠ u := fun h ↦ by
        have hv_eq : a = v := by rw [← hpm.apply_apply a, h]
        exact absurd (hv_eq ▸ hau) (not_lt_of_gt huv)
      have hpa_ne_v : π a ≠ v := fun h ↦ hau.ne (π.injective h)
      have haS : a ∈ S := Finset.mem_filter.2 ⟨Finset.mem_univ _,
        ⟨u, v, hau, lt_of_le_of_ne hu_pa hpa_ne_u.symm, lt_of_le_of_ne hpa_v hpa_ne_v, rfl⟩⟩
      exact not_le_of_gt hau (S.min'_le a haS)
    exact mem_ncTorusPairing_iff.2
      ⟨u, v, huv, hv_lt, mem_ncTorusPairingSlice_iff.2 ⟨⟨hnc_tor, hpm⟩, rfl, hno_through⟩⟩
  · intro hπ
    obtain ⟨u, v, huv, hv_lt, hslice⟩ := mem_ncTorusPairing_iff.1 hπ
    obtain ⟨⟨hnc, hpm⟩, hπu, _⟩ := mem_ncTorusPairingSlice_iff.1 hslice
    have hπinv_u : π⁻¹ u = v := by rw [inv_eq_self_of_isPerfectMatching hpm, hπu]
    have hsplit := orbitCount_inv_mul_torusRefPerm π huv hv_lt hπinv_u
    have horb_γ := orbitCount_torusRefPerm huv hv_lt
    have horb_π : 2 * TauCeti.orbitCount π = n := by
      simpa [Nat.card_eq_fintype_card, Fintype.card_fin] using hpm.two_mul_orbitCount
    have heul := (isNoncrossingWrt_iff π (torusRefPerm u v)).1 hnc |>.2
    rw [hsplit, horb_γ, Fintype.card_fin] at heul
    exact mem_orientableRibbonGraphs_iff.2 ⟨hpm, by omega⟩

/-- Equivalence `a₁(n) ≃ NC₂^T(n)` induced by the subset equality
`orientableRibbonGraphs_one_eq_ncTorusPairing`. -/
@[expose] def orientableGenusOneEquivTorus (n : ℕ) :
    orientableRibbonGraphs 1 n ≃ ncTorusPairing n where
  toFun π := ⟨π.1, orientableRibbonGraphs_one_eq_ncTorusPairing n ▸ π.2⟩
  invFun π := ⟨π.1, (orientableRibbonGraphs_one_eq_ncTorusPairing n).symm ▸ π.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Forward evaluation of `orientableGenusOneEquivTorus`. -/
@[simp, grind =]
theorem orientableGenusOneEquivTorus_apply (n : ℕ) (π : orientableRibbonGraphs 1 n) :
    (orientableGenusOneEquivTorus n π : Equiv.Perm (Fin n)) = π.1 := rfl

/-- Inverse evaluation of `orientableGenusOneEquivTorus`. -/
@[simp, grind =]
theorem orientableGenusOneEquivTorus_symm_apply (n : ℕ) (π : ncTorusPairing n) :
    ((orientableGenusOneEquivTorus n).symm π : Equiv.Perm (Fin n)) = π.1 := rfl

/-- Cardinality identity `|a₁(n)| = |NC₂^T(n)|` for all `n : ℕ`. -/
theorem card_orientableRibbonGraphs_one (n : ℕ) :
    Fintype.card (orientableRibbonGraphs 1 n) = Fintype.card (ncTorusPairing n) :=
  Fintype.card_congr (orientableGenusOneEquivTorus n)

/-- Concrete toroidal ribbon graph / annular pairing `(1, 6)(2, 4)(3, 5)` (`0`-based
`(0, 5)(1, 3)(2, 4)`) in `NC_{2,2,4}^T(6)`. -/
@[expose] def fig8Pairing : Equiv.Perm (Fin 6) :=
  Equiv.swap 0 5 * Equiv.swap 1 3 * Equiv.swap 2 4

/-- `fig8Pairing` belongs to `orientableRibbonGraphs 1 6` (`a₁(6)`). -/
theorem fig8Pairing_mem_orientableRibbonGraphs :
    fig8Pairing ∈ orientableRibbonGraphs 1 6 := by decide

/-- `fig8Pairing` belongs to `ncTorusPairingSlice 6 1 3` (`NC_{2,2,4}^T(6)` in 1-based indexing). -/
theorem fig8Pairing_mem_ncTorusPairingSlice :
    fig8Pairing ∈ ncTorusPairingSlice 6 1 3 := by decide

/-- `fig8Pairing` belongs to `ncTorusPairing 6` (`NC_2^T(6)`). -/
theorem fig8Pairing_mem_ncTorusPairing :
    fig8Pairing ∈ ncTorusPairing 6 :=
  (orientableRibbonGraphs_one_eq_ncTorusPairing 6) ▸ fig8Pairing_mem_orientableRibbonGraphs

end Toroidal

/-! ### Section 2.3: Klein Bottle Annular Pairings (`b₂(n) ≃ NC₂^K(n)`) -/

section KleinBottle

/-- Klein bottle annular reference permutation `1̃_{n,u,v}`:
`swap (u, true) (tau2 n (v, true)) * swap (v, true) (tau2 n (u, true)) * tildeOne n`
on `Fin n × Bool`. -/
@[expose] def kleinRefPerm {n : ℕ} (u v : Fin n) : Equiv.Perm (Fin n × Bool) :=
  Equiv.swap (u, true) (tau2 n (v, true)) *
    Equiv.swap (v, true) (tau2 n (u, true)) * tildeOne n

/-- Definitional formula for `kleinRefPerm`. -/
theorem kleinRefPerm_def {n : ℕ} (u v : Fin n) :
    kleinRefPerm u v =
      Equiv.swap (u, true) (tau2 n (v, true)) *
        Equiv.swap (v, true) (tau2 n (u, true)) * tildeOne n := rfl

/-- Evaluation of `kleinRefPerm u v`. -/
@[simp, grind =]
theorem kleinRefPerm_apply {n : ℕ} (u v : Fin n) (x : Fin n × Bool) :
    kleinRefPerm u v x =
      Equiv.swap (u, true) (tau2 n (v, true))
        (Equiv.swap (v, true) (tau2 n (u, true)) (tildeOne n x)) := rfl

private theorem mul_swap_comm_disjoint {α : Type*} [DecidableEq α] {a b c d : α}
    (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) :
    Equiv.swap a b * Equiv.swap c d = Equiv.swap c d * Equiv.swap a b := by
  ext1 x
  by_cases hxa : x = a
  · subst hxa; rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hac had,
      Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hbc hbd]
  · by_cases hxb : x = b
    · subst hxb; rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply,
        Equiv.swap_apply_of_ne_of_ne hbc hbd, Equiv.swap_apply_right,
        Equiv.swap_apply_of_ne_of_ne hac had]
    · by_cases hxc : x = c
      · subst hxc; rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, Equiv.swap_apply_left,
          Equiv.swap_apply_of_ne_of_ne hxa hxb, Equiv.swap_apply_of_ne_of_ne had.symm hbd.symm,
          Equiv.swap_apply_left]
      · by_cases hxd : x = d
        · subst hxd; rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, Equiv.swap_apply_right,
            Equiv.swap_apply_of_ne_of_ne hxa hxb, Equiv.swap_apply_of_ne_of_ne hac.symm hbc.symm,
            Equiv.swap_apply_right]
        · rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hxc hxd,
            Equiv.swap_apply_of_ne_of_ne hxa hxb, Equiv.swap_apply_of_ne_of_ne hxc hxd]

/-- Right-factorized form `kleinRefPerm u v = tildeOne n * swap (u, false) (v - 1, true) *
swap (v, false) (u - 1, true)` on `Fin n × Bool`. -/
theorem kleinRefPerm_eq_tildeOne_mul {n : ℕ} (u v : Fin n) :
    kleinRefPerm u v =
      tildeOne n * Equiv.swap (u, false) ((finRotate n).symm v, true) *
        Equiv.swap (v, false) ((finRotate n).symm u, true) := by
  have hswap : ∀ a b : Fin n, tildeOne n * Equiv.swap (a, false) ((finRotate n).symm b, true) =
      Equiv.swap (tau2 n (a, true)) (b, true) * tildeOne n := fun a b ↦ by
    rw [Equiv.mul_swap_eq_swap_mul, tildeOne_apply_false, tildeOne_apply_true,
      Equiv.apply_symm_apply, tau2_apply_true]
  by_cases huv : u = v
  · subst huv
    rw [kleinRefPerm_def, Equiv.swap_mul_self, one_mul, mul_assoc (tildeOne n),
      Equiv.swap_mul_self, mul_one]
  · have hdisj : Equiv.swap (u, true) (tau2 n (v, true)) *
        Equiv.swap (v, true) (tau2 n (u, true)) =
        Equiv.swap (tau2 n (u, true)) (v, true) * Equiv.swap (tau2 n (v, true)) (u, true) := by
      rw [Equiv.swap_comm (tau2 n (u, true)), Equiv.swap_comm (tau2 n (v, true))]
      exact mul_swap_comm_disjoint (by simp [huv]) (by simp) (by simp)
        (fun h ↦ huv ((tau2 n).injective h.symm |> congrArg Prod.fst))
    rw [kleinRefPerm_def, hdisj, mul_assoc, ← hswap v u, ← mul_assoc, ← hswap u v]

/-- Conjugating `kleinRefPerm u v` by `tau0 n` yields `(kleinRefPerm u v)⁻¹` whenever `u ≠ v`. -/
theorem tau0_mul_kleinRefPerm_mul_tau0 {n : ℕ} {u v : Fin n} (huv : u ≠ v) :
    tau0 n * kleinRefPerm u v * tau0 n = (kleinRefPerm u v)⁻¹ := by
  have hdisj : Equiv.swap (u, true) (tau2 n (v, true)) * Equiv.swap (v, true) (tau2 n (u, true)) =
      Equiv.swap (v, true) (tau2 n (u, true)) * Equiv.swap (u, true) (tau2 n (v, true)) :=
    mul_swap_comm_disjoint (by simp [huv]) (by simp) (by simp)
      (fun h ↦ huv ((tau2 n).injective h.symm |> congrArg Prod.fst))
  have hc_swap : ∀ a b : Fin n,
      tau0 n * Equiv.swap (a, true) (tau2 n (b, true)) * tau0 n =
        Equiv.swap (a, false) ((finRotate n).symm b, true) := fun a b ↦ by
    rw [Equiv.mul_swap_eq_swap_mul (tau0 n), mul_assoc, tau0_mul_self, mul_one,
      tau2_apply_true, tau0_apply, tau0_apply]; rfl
  have h0 := tau0_mul_self n
  calc
    tau0 n * kleinRefPerm u v * tau0 n
      = tau0 n * Equiv.swap (v, true) (tau2 n (u, true)) * (tau0 n * tau0 n) *
          Equiv.swap (u, true) (tau2 n (v, true)) * (tau0 n * tau0 n) *
          tildeOne n * tau0 n := by rw [kleinRefPerm_def, hdisj, h0]; group
    _ = (tau0 n * Equiv.swap (v, true) (tau2 n (u, true)) * tau0 n) *
          (tau0 n * Equiv.swap (u, true) (tau2 n (v, true)) * tau0 n) *
          (tau0 n * tildeOne n * tau0 n) := by group
    _ = (kleinRefPerm u v)⁻¹ := by
          rw [hc_swap v u, hc_swap u v, tau0_mul_tildeOne_mul_tau0, kleinRefPerm_eq_tildeOne_mul,
            mul_inv_rev, mul_inv_rev, Equiv.swap_inv, Equiv.swap_inv, mul_assoc]

/-- Boolean indicator of the first `n`-cycle
`{u, …, v - 1} ∪ (-[n] \ {-v + 1, …, -u})` of `kleinRefPerm u v`. -/
@[expose] def inKleinCycle {n : ℕ} (u v : Fin n) (x : Fin n × Bool) : Bool :=
  x.2 == decide (u ≤ x.1 ∧ x.1 < v)

/-- Definitional formula for `inKleinCycle`. -/
theorem inKleinCycle_def {n : ℕ} (u v : Fin n) (x : Fin n × Bool) :
    inKleinCycle u v x = (x.2 == decide (u ≤ x.1 ∧ x.1 < v)) := rfl

/-- Characterization of `inKleinCycle u v x = true`. -/
theorem inKleinCycle_eq_true_iff {n : ℕ} (u v : Fin n) (x : Fin n × Bool) :
    inKleinCycle u v x = true ↔ (x.2 = true ↔ u ≤ x.1 ∧ x.1 < v) := by
  rw [inKleinCycle_def, beq_iff_eq]; cases x.2 <;> simp

/-- `tau0 n` flips `inKleinCycle u v`, exchanging the two halves of `Fin n × Bool`. -/
theorem inKleinCycle_tau0 {n : ℕ} (u v : Fin n) (x : Fin n × Bool) :
    inKleinCycle u v (tau0 n x) = !inKleinCycle u v x := by
  rcases x with ⟨i, (_ | _)⟩ <;> simp [inKleinCycle_def]

private def kleinSwapEquiv {n : ℕ} (u v : Fin n) :
    {x : Fin n × Bool // inKleinCycle u v x = true} ≃
      {x : Fin n × Bool // ¬ inKleinCycle u v x = true} where
  toFun x := ⟨tau0 n x.1, by rw [inKleinCycle_tau0, x.2]; decide⟩
  invFun x := ⟨tau0 n x.1, by
    rw [inKleinCycle_tau0]
    cases hb : inKleinCycle u v x.1 <;> [rfl; exact absurd hb x.2]⟩
  left_inv x := Subtype.ext (tau0_involutive n x.1)
  right_inv x := Subtype.ext (tau0_involutive n x.1)

private def kleinCycleParam {n : ℕ} (u v : Fin n) (k : Fin n) : Fin n × Bool :=
  if k.1 < v.1 - u.1 then
    (⟨(u.1 + k.1) % n, Nat.mod_lt _ u.pos⟩, true)
  else if k.1 - (v.1 - u.1) < u.1 then
    (⟨(u.1 - 1 - (k.1 - (v.1 - u.1))) % n, Nat.mod_lt _ u.pos⟩, false)
  else
    (⟨(n - 1 - (k.1 - (v.1 - u.1) - u.1)) % n, Nat.mod_lt _ u.pos⟩, false)

private theorem kleinCycleParam_eq_pos {n : ℕ} (u v : Fin n) {k : Fin n}
    (hk : k.1 < v.1 - u.1) :
    kleinCycleParam u v k = (⟨u.1 + k.1, by have := v.isLt; omega⟩, true) := by
  have hv := v.isLt; dsimp only [kleinCycleParam]; rw [ite_eq_left hk]
  exact Prod.ext (Fin.ext (Nat.mod_eq_of_lt (by omega))) rfl

private theorem kleinCycleParam_eq_neg {n : ℕ} {u v : Fin n} (huv : u < v) {k : Fin n}
    (hk : ¬ k.1 < v.1 - u.1) :
    kleinCycleParam u v k =
      (⟨if k.1 - (v.1 - u.1) < u.1 then u.1 - 1 - (k.1 - (v.1 - u.1))
        else n - 1 - (k.1 - (v.1 - u.1) - u.1),
        by have := u.isLt; have := k.isLt; split_ifs <;> omega⟩, false) := by
  have hu := u.isLt; have hk_lt := k.isLt; have huv' : u.1 < v.1 := huv
  dsimp only [kleinCycleParam]; rw [ite_eq_right hk]
  split_ifs <;> exact Prod.ext (Fin.ext (Nat.mod_eq_of_lt (by omega))) rfl

private theorem inKleinCycle_kleinCycleParam {n : ℕ} {u v : Fin n} (huv : u < v) (k : Fin n) :
    inKleinCycle u v (kleinCycleParam u v k) = true := by
  have huv' : u.1 < v.1 := huv; have hk_lt := k.isLt; have hv_lt := v.isLt; have hu_lt := u.isLt
  by_cases hk : k.1 < v.1 - u.1
  · rw [kleinCycleParam_eq_pos u v hk, inKleinCycle_eq_true_iff]
    exact ⟨fun _ ↦ ⟨by change u.1 ≤ u.1 + k.1; omega, by change u.1 + k.1 < v.1; omega⟩,
      fun _ ↦ rfl⟩
  · rw [kleinCycleParam_eq_neg huv hk, inKleinCycle_eq_true_iff]
    refine ⟨fun h ↦ by simp at h, fun ⟨h1, h2⟩ ↦ ?_⟩
    have h1' : u.1 ≤ if k.1 - (v.1 - u.1) < u.1 then u.1 - 1 - (k.1 - (v.1 - u.1))
        else n - 1 - (k.1 - (v.1 - u.1) - u.1) := h1
    have h2' : (if k.1 - (v.1 - u.1) < u.1 then u.1 - 1 - (k.1 - (v.1 - u.1))
        else n - 1 - (k.1 - (v.1 - u.1) - u.1)) < v.1 := h2
    split_ifs at h1' h2' <;> omega

private theorem kleinCycleParam_injective {n : ℕ} {u v : Fin n} (huv : u < v) :
    Function.Injective (kleinCycleParam u v) := by
  intro k₁ k₂ heq
  have huv' : u.1 < v.1 := huv; have h1 := k₁.isLt; have h2 := k₂.isLt
  have hv := v.isLt; have hu := u.isLt
  by_cases hk₁ : k₁.1 < v.1 - u.1 <;> by_cases hk₂ : k₂.1 < v.1 - u.1
  · rw [kleinCycleParam_eq_pos u v hk₁, kleinCycleParam_eq_pos u v hk₂] at heq
    have hfst := congrArg (fun p ↦ p.1.1) heq; dsimp at hfst; exact Fin.ext (by omega)
  · rw [kleinCycleParam_eq_pos u v hk₁, kleinCycleParam_eq_neg huv hk₂] at heq; simp at heq
  · rw [kleinCycleParam_eq_neg huv hk₁, kleinCycleParam_eq_pos u v hk₂] at heq; simp at heq
  · rw [kleinCycleParam_eq_neg huv hk₁, kleinCycleParam_eq_neg huv hk₂] at heq
    have hfst := congrArg (fun p ↦ p.1.1) heq; dsimp only at hfst
    split_ifs at hfst <;> exact Fin.ext (by omega)

private theorem kleinRefPerm_kleinCycleParam {n : ℕ} {u v : Fin n} (huv : u < v) (k : Fin n) :
    kleinRefPerm u v (kleinCycleParam u v k) = kleinCycleParam u v (finRotate n k) := by
  have huv' : u.1 < v.1 := huv; have hk_lt := k.isLt; have hv_lt := v.isLt; have hu_lt := u.isLt
  by_cases hk : k.1 < v.1 - u.1
  · rw [kleinCycleParam_eq_pos u v hk]
    by_cases hlast_pos : k.1 + 1 < v.1 - u.1
    · have hrot_k : (finRotate n k : ℕ) = k.1 + 1 := by
        rw [val_finRotate_eq_ite, ite_eq_right (by omega)]
      have hk' : (finRotate n k).1 < v.1 - u.1 := by rw [hrot_k]; exact hlast_pos
      rw [kleinCycleParam_eq_pos u v hk', kleinRefPerm_apply, tildeOne_apply_true]
      let w : Fin n := ⟨u.1 + (k.1 + 1), by omega⟩
      have hrot_i : finRotate n ⟨u.1 + k.1, by omega⟩ = w := by
        apply Fin.ext; rw [val_finRotate_eq_ite]; dsimp [w]; rw [ite_eq_right (by omega)]; omega
      have hne_v : (w, true) ≠ (v, true) :=
        fun h ↦ by have := congrArg (fun p ↦ p.1.1) h; dsimp [w] at this; omega
      have hne_u : (w, true) ≠ (u, true) :=
        fun h ↦ by have := congrArg (fun p ↦ p.1.1) h; dsimp [w] at this; omega
      have hs1 : Equiv.swap (v, true) (tau2 n (u, true)) (w, true) = (w, true) :=
        Equiv.swap_apply_of_ne_of_ne hne_v (by simp)
      have hs2 : Equiv.swap (u, true) (tau2 n (v, true)) (w, true) = (w, true) :=
        Equiv.swap_apply_of_ne_of_ne hne_u (by simp)
      rw [hrot_i, hs1, hs2]
      exact Prod.ext (Fin.ext (by dsimp [w]; rw [hrot_k])) rfl
    · have hk_eq : u.1 + k.1 + 1 = v.1 := by omega
      have hrot_i : finRotate n ⟨u.1 + k.1, by omega⟩ = v := by
        apply Fin.ext; rw [val_finRotate_eq_ite]; dsimp; rw [ite_eq_right (by omega), hk_eq]
      rw [kleinRefPerm_apply, tildeOne_apply_true, hrot_i, Equiv.swap_apply_left]
      have hne_s2 : tau2 n (u, true) ≠ tau2 n (v, true) :=
        fun h ↦ huv.ne ((tau2 n).injective h |> congrArg Prod.fst)
      rw [Equiv.swap_apply_of_ne_of_ne (by simp) hne_s2, tau2_apply_true]
      have hrot_k : (finRotate n k : ℕ) = k.1 + 1 := by
        rw [val_finRotate_eq_ite, ite_eq_right (by omega)]
      have hk' : ¬ (finRotate n k).1 < v.1 - u.1 := by rw [hrot_k]; omega
      rw [kleinCycleParam_eq_neg huv hk']
      refine Prod.ext (Fin.ext ?_) rfl
      rw [val_finRotate_symm_eq_ite]; dsimp only; rw [hrot_k]; split_ifs <;> omega
  · rw [kleinCycleParam_eq_neg huv hk]
    by_cases hkn : k.1 + 1 = n
    · have hfst_v : (⟨if k.1 - (v.1 - u.1) < u.1 then u.1 - 1 - (k.1 - (v.1 - u.1))
          else n - 1 - (k.1 - (v.1 - u.1) - u.1),
          by split_ifs <;> omega⟩ : Fin n) = v := by
        apply Fin.ext; dsimp only; split_ifs <;> omega
      have hrot_k : (finRotate n k : ℕ) = 0 := by rw [val_finRotate_eq_ite, ite_eq_left hkn]
      have hk0 : (finRotate n k).1 < v.1 - u.1 := by rw [hrot_k]; omega
      rw [hfst_v, kleinCycleParam_eq_pos u v hk0, kleinRefPerm_apply, tildeOne_apply_false]
      have hne_s2 : ((finRotate n).symm v, false) ≠ tau2 n (u, true) := by
        rw [tau2_apply_true]
        exact fun h ↦ huv.ne' ((finRotate n).symm.injective (congrArg Prod.fst h))
      rw [Equiv.swap_apply_of_ne_of_ne (by simp) hne_s2, ← tau2_apply_true,
        Equiv.swap_apply_right]
      refine Prod.ext (Fin.ext ?_) rfl
      change u.1 = u.1 + (finRotate n k : ℕ); rw [hrot_k]; omega
    · have hrot_k : (finRotate n k : ℕ) = k.1 + 1 := by rw [val_finRotate_eq_ite, ite_eq_right hkn]
      have hk' : ¬ (finRotate n k).1 < v.1 - u.1 := by rw [hrot_k]; omega
      let j : Fin n := ⟨if k.1 - (v.1 - u.1) < u.1 then u.1 - 1 - (k.1 - (v.1 - u.1))
        else n - 1 - (k.1 - (v.1 - u.1) - u.1), by split_ifs <;> omega⟩
      have hj_ne_u : j ≠ u := fun h ↦ by
        have hval := congrArg Fin.val h; dsimp only [j] at hval; split_ifs at hval <;> omega
      have hj_ne_v : j ≠ v := fun h ↦ by
        have hval := congrArg Fin.val h; dsimp only [j] at hval; split_ifs at hval <;> omega
      change kleinRefPerm u v (j, false) = _
      rw [kleinRefPerm_apply, tildeOne_apply_false, kleinCycleParam_eq_neg huv hk']
      have hne_su : ((finRotate n).symm j, false) ≠ tau2 n (u, true) := by
        rw [tau2_apply_true]
        exact fun h ↦ hj_ne_u ((finRotate n).symm.injective (congrArg Prod.fst h))
      have hne_sv : ((finRotate n).symm j, false) ≠ tau2 n (v, true) := by
        rw [tau2_apply_true]
        exact fun h ↦ hj_ne_v ((finRotate n).symm.injective (congrArg Prod.fst h))
      rw [Equiv.swap_apply_of_ne_of_ne (by simp) hne_su,
        Equiv.swap_apply_of_ne_of_ne (by simp) hne_sv]
      refine Prod.ext (Fin.ext ?_) rfl
      rw [val_finRotate_symm_eq_ite]; dsimp only [j]; rw [hrot_k]; split_ifs <;> omega

private theorem card_inKleinCycle_eq {n : ℕ} (u v : Fin n) :
    Fintype.card {x : Fin n × Bool // inKleinCycle u v x = true} = n := by
  have hsum := Fintype.card_congr (Equiv.sumCompl fun x ↦ inKleinCycle u v x = true)
  have hswap := Fintype.card_congr (kleinSwapEquiv u v)
  have htot : Fintype.card (Fin n × Bool) = 2 * n := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, mul_comm]
  rw [Fintype.card_sum, htot, ← hswap] at hsum; omega

/-- Equivalence between `Fin n` and `{x : Fin n × Bool // inKleinCycle u v x = true}` conjugating
`finRotate n` to the restriction of `kleinRefPerm u v`. -/
noncomputable def kleinCycleEquiv {n : ℕ} {u v : Fin n} (huv : u < v) :
    Fin n ≃ {x : Fin n × Bool // inKleinCycle u v x = true} :=
  let f : Fin n → {x : Fin n × Bool // inKleinCycle u v x = true} :=
    fun k ↦ ⟨kleinCycleParam u v k, inKleinCycle_kleinCycleParam huv k⟩
  Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).2
    ⟨fun _ _ h ↦ kleinCycleParam_injective huv (congrArg Subtype.val h),
      by rw [Fintype.card_fin, card_inKleinCycle_eq]⟩)

private theorem kleinCycleEquiv_val {n : ℕ} {u v : Fin n} (huv : u < v) (k : Fin n) :
    (kleinCycleEquiv huv k).1 = kleinCycleParam u v k := rfl

/-- `kleinRefPerm u v` preserves `inKleinCycle u v` for `u < v`. -/
theorem inKleinCycle_kleinRefPerm {n : ℕ} {u v : Fin n} (huv : u < v) (x : Fin n × Bool) :
    inKleinCycle u v (kleinRefPerm u v x) = inKleinCycle u v x := by
  cases hbx : inKleinCycle u v x
  · have htx : inKleinCycle u v (tau0 n x) = true := by rw [inKleinCycle_tau0, hbx]; rfl
    obtain ⟨k, hk⟩ := (kleinCycleEquiv huv).surjective ⟨tau0 n x, htx⟩
    have hkx : tau0 n x = kleinCycleParam u v k := (congrArg Subtype.val hk).symm
    have hconj := DFunLike.congr_fun (tau0_mul_kleinRefPerm_mul_tau0 huv.ne).symm (tau0 n x)
    simp only [Equiv.Perm.mul_apply] at hconj
    rw [tau0_involutive] at hconj
    let k' := (finRotate n).symm k
    have hstep := kleinRefPerm_kleinCycleParam huv k'
    rw [Equiv.apply_symm_apply] at hstep
    have hinv_eq : (kleinRefPerm u v)⁻¹ (tau0 n x) = kleinCycleParam u v k' := by
      rw [hkx, ← hstep, Equiv.Perm.coe_inv, Equiv.symm_apply_apply]
    have hgx : kleinRefPerm u v x = tau0 n (kleinCycleParam u v k') :=
      (tau0 n).injective (by rw [tau0_involutive, ← hinv_eq, hconj])
    rw [hgx, inKleinCycle_tau0, inKleinCycle_kleinCycleParam huv]; rfl
  · obtain ⟨k, hk⟩ := (kleinCycleEquiv huv).surjective ⟨x, hbx⟩
    have hkx : x = kleinCycleParam u v k := (congrArg Subtype.val hk).symm
    rw [hkx, kleinRefPerm_kleinCycleParam huv, inKleinCycle_kleinCycleParam huv]

private theorem conj_kleinCycleEquiv {n : ℕ} {u v : Fin n} (huv : u < v) :
    (kleinCycleEquiv huv).symm.permCongr
      ((kleinRefPerm u v).subtypePerm (p := fun x ↦ inKleinCycle u v x = true)
        fun x ↦ by rw [inKleinCycle_kleinRefPerm huv]) = finRotate n := by
  ext1 k; apply (kleinCycleEquiv huv).injective; apply Subtype.ext
  simp only [Equiv.permCongr_apply, Equiv.symm_symm, Equiv.apply_symm_apply,
    Equiv.Perm.subtypePerm_apply, kleinCycleEquiv_val]
  exact kleinRefPerm_kleinCycleParam huv k

/-- For `u < v` in `Fin n`, `kleinRefPerm u v` has exactly `2` cycles. -/
theorem orbitCount_kleinRefPerm {n : ℕ} {u v : Fin n} (huv : u < v) :
    TauCeti.orbitCount (kleinRefPerm u v) = 2 := by
  have hn : n ≠ 0 := u.pos.ne'
  have hpres : ∀ x,
      (inKleinCycle u v (kleinRefPerm u v x) = true) ↔ (inKleinCycle u v x = true) :=
    fun x ↦ by rw [inKleinCycle_kleinRefPerm huv]
  have hsplit := orbitCount_subtype_add (kleinRefPerm u v)
    (fun x ↦ inKleinCycle u v x = true) hpres
  have hc1 : TauCeti.orbitCount
      ((kleinRefPerm u v).subtypePerm (p := fun x ↦ inKleinCycle u v x = true) hpres) = 1 := by
    rw [← Equiv.orbitCount_permCongr (kleinCycleEquiv huv).symm, conj_kleinCycleEquiv huv]
    simp [TauCeti.orbitCount_finRotate, hn]
  have hconj2 : (kleinSwapEquiv u v).symm.permCongr
      ((kleinRefPerm u v).subtypePerm (p := fun x ↦ ¬ inKleinCycle u v x = true)
        fun x ↦ not_congr (hpres x)) =
      ((kleinRefPerm u v).subtypePerm (p := fun x ↦ inKleinCycle u v x = true) hpres)⁻¹ := by
    ext1 x; apply Subtype.ext
    have hc := DFunLike.congr_fun (tau0_mul_kleinRefPerm_mul_tau0 huv.ne) x.1
    simpa [kleinSwapEquiv, Equiv.permCongr_apply, Equiv.Perm.mul_apply] using hc
  have hc2 : TauCeti.orbitCount
      ((kleinRefPerm u v).subtypePerm (p := fun x ↦ ¬ inKleinCycle u v x = true)
        fun x ↦ not_congr (hpres x)) = 1 := by
    rw [← Equiv.orbitCount_permCongr (kleinSwapEquiv u v).symm, hconj2,
      Equiv.Perm.orbitCount_inv, hc1]
  rw [← hsplit, hc1, hc2]

/-- For `u < v` in `Fin n`, two elements of `Fin n × Bool` lie in the same cycle of
`kleinRefPerm u v` iff they have the same `inKleinCycle u v` indicator. -/
theorem sameCycle_kleinRefPerm_iff {n : ℕ} {u v : Fin n} (huv : u < v) {x y : Fin n × Bool} :
    (kleinRefPerm u v).SameCycle x y ↔ inKleinCycle u v x = inKleinCycle u v y := by
  constructor
  · rintro ⟨k, rfl⟩
    exact (zpow_invariance_of_apply (kleinRefPerm u v) (inKleinCycle u v)
      (inKleinCycle_kleinRefPerm huv) k x).symm
  · intro heq
    have hn : n ≠ 0 := u.pos.ne'
    have hpres : ∀ z,
        (inKleinCycle u v (kleinRefPerm u v z) = true) ↔ (inKleinCycle u v z = true) :=
      fun z ↦ by rw [inKleinCycle_kleinRefPerm huv]
    have hc1 : TauCeti.orbitCount
        ((kleinRefPerm u v).subtypePerm (p := fun z ↦ inKleinCycle u v z = true) hpres) ≤ 1 := by
      rw [← Equiv.orbitCount_permCongr (kleinCycleEquiv huv).symm, conj_kleinCycleEquiv huv]
      simp [TauCeti.orbitCount_finRotate, hn]
    cases hbx : inKleinCycle u v x
    · have hby : inKleinCycle u v y = false := heq.symm.trans hbx
      have htx : inKleinCycle u v (tau0 n x) = true := by rw [inKleinCycle_tau0, hbx]; rfl
      have hty : inKleinCycle u v (tau0 n y) = true := by rw [inKleinCycle_tau0, hby]; rfl
      obtain ⟨k, hk⟩ := TauCeti.orbitCount_le_one_iff.1 hc1 ⟨tau0 n x, htx⟩ ⟨tau0 n y, hty⟩
      have h1 : ((kleinRefPerm u v) ^ k) (tau0 n x) = tau0 n y := by
        simpa [subtypePerm_zpow_val] using congrArg Subtype.val hk
      refine ⟨-k, ?_⟩
      have hconj_zpow :
          tau0 n * ((kleinRefPerm u v) ^ k) * tau0 n = (kleinRefPerm u v) ^ (-k) := by
        have hhom := map_zpow (tau0 n).permCongrHom (kleinRefPerm u v) k
        have hp1 : ∀ σ : Equiv.Perm (Fin n × Bool),
            (tau0 n).permCongrHom σ = tau0 n * σ * tau0 n := fun σ ↦
          Equiv.ext fun z ↦ by simp only [Equiv.permCongrHom_coe, Equiv.permCongr_apply,
            Equiv.Perm.mul_apply, tau0_symm]
        rw [← hp1, hhom, hp1, tau0_mul_kleinRefPerm_mul_tau0 huv.ne, inv_zpow, zpow_neg]
      have h2 := DFunLike.congr_fun hconj_zpow.symm x
      change ((kleinRefPerm u v) ^ (-k)) x = tau0 n (((kleinRefPerm u v) ^ k) (tau0 n x)) at h2
      rwa [h1, tau0_involutive] at h2
    · have hby : inKleinCycle u v y = true := heq.symm.trans hbx
      obtain ⟨k, hk⟩ := TauCeti.orbitCount_le_one_iff.1 hc1 ⟨x, hbx⟩ ⟨y, hby⟩
      exact ⟨k, by simpa [subtypePerm_zpow_val] using congrArg Subtype.val hk⟩

/-- Reusable Klein bottle orbit-splitting lemma: for any permutation `π` on `Fin n × Bool`
satisfying `tau0 n * π * tau0 n = π⁻¹` and `π⁻¹ (u, true) = (v, false)` with `u < v` in `Fin n`,
replacing `tildeOne n` by `kleinRefPerm u v` splits two cycles of `π⁻¹ * tildeOne n`:
`orbitCount (π⁻¹ * kleinRefPerm u v) = orbitCount (π⁻¹ * tildeOne n) + 2`. -/
theorem orbitCount_inv_mul_kleinRefPerm {n : ℕ} (π : Equiv.Perm (Fin n × Bool)) {u v : Fin n}
    (huv : u < v) (hconj : tau0 n * π * tau0 n = π⁻¹) (hπu : π⁻¹ (u, true) = (v, false)) :
    TauCeti.orbitCount (π⁻¹ * kleinRefPerm u v) =
      TauCeti.orbitCount (π⁻¹ * tildeOne n) + 2 := by
  have hπv : π⁻¹ (v, true) = (u, false) := by
    have h1 : π (v, false) = (u, true) := by
      rw [← hπu, ← Equiv.Perm.mul_apply, mul_inv_cancel]; rfl
    simpa [Equiv.Perm.mul_apply, h1] using (DFunLike.congr_fun hconj (v, true)).symm
  let σ := tildeOne n * π⁻¹
  have hcomm_klein : TauCeti.orbitCount (π⁻¹ * kleinRefPerm u v) =
      TauCeti.orbitCount (σ * Equiv.swap (u, true) (tau2 n (v, true)) *
        Equiv.swap (v, true) (tau2 n (u, true))) := by
    rw [kleinRefPerm_def]
    calc
      TauCeti.orbitCount (π⁻¹ * (Equiv.swap (u, true) (tau2 n (v, true)) *
          Equiv.swap (v, true) (tau2 n (u, true)) * tildeOne n))
        = TauCeti.orbitCount ((π⁻¹ * Equiv.swap (u, true) (tau2 n (v, true)) *
            Equiv.swap (v, true) (tau2 n (u, true))) * tildeOne n) := by group
      _ = TauCeti.orbitCount (tildeOne n * (π⁻¹ * Equiv.swap (u, true) (tau2 n (v, true)) *
            Equiv.swap (v, true) (tau2 n (u, true)))) := TauCeti.orbitCount_mul_comm _ _
      _ = TauCeti.orbitCount (σ * Equiv.swap (u, true) (tau2 n (v, true)) *
            Equiv.swap (v, true) (tau2 n (u, true))) := by dsimp [σ]; group
  have hsc1 : σ.SameCycle (u, true) (tau2 n (v, true)) :=
    ⟨1, by change tildeOne n (π⁻¹ (u, true)) = _; rw [hπu, tildeOne_apply_false, tau2_apply_true]⟩
  have hstep1 := TauCeti.orbitCount_mul_swap_of_sameCycle (by simp) hsc1
  let σ₁ := σ * Equiv.swap (u, true) (tau2 n (v, true))
  have hsc2 : σ₁.SameCycle (v, true) (tau2 n (u, true)) := ⟨1, by
    change tildeOne n (π⁻¹ (Equiv.swap (u, true) (tau2 n (v, true)) (v, true))) = _
    rw [Equiv.swap_apply_of_ne_of_ne (by simp [huv.ne']) (by simp), hπv, tildeOne_apply_false,
      tau2_apply_true]⟩
  rw [hcomm_klein, TauCeti.orbitCount_mul_swap_of_sameCycle (by simp) hsc2, hstep1,
    TauCeti.orbitCount_mul_comm π⁻¹ (tildeOne n)]

/-- Reusable Klein bottle sign-parity transitivity theorem: for any `u < v` in `Fin n` and any
permutation `π` on `Fin n × Bool` satisfying `tau0 n * π * tau0 n = π⁻¹` and
`orbitCount π + orbitCount (π⁻¹ * kleinRefPerm u v) = 2 * n`, the subgroup
`⟨π, kleinRefPerm u v⟩` acts transitively on `Fin n × Bool`. -/
theorem isPretransitive_closure_kleinRefPerm {n : ℕ} (π : Equiv.Perm (Fin n × Bool))
    {u v : Fin n} (huv : u < v) (hconj : tau0 n * π * tau0 n = π⁻¹)
    (heul : TauCeti.orbitCount π + TauCeti.orbitCount (π⁻¹ * kleinRefPerm u v) = 2 * n) :
    MulAction.IsPretransitive (Subgroup.closure {π, kleinRefPerm u v}) (Fin n × Bool) := by
  by_cases hcross : ∃ x : Fin n × Bool, inKleinCycle u v x = true ∧
      inKleinCycle u v (π x) = false
  · obtain ⟨x₀, hx₀, hπx₀⟩ := hcross
    exact isPretransitive_of_two_halves (f := inKleinCycle u v)
      (fun _ _ h ↦ (sameCycle_kleinRefPerm_iff huv).2 h) hx₀ hπx₀
  · exfalso; push Not at hcross
    let P : Fin n × Bool → Prop := fun x ↦ inKleinCycle u v x = true
    have hmaps : ∀ x, inKleinCycle u v x = true → inKleinCycle u v (π x) = true := fun x hx ↦ by
      cases hb : inKleinCycle u v (π x) <;> [exact absurd hb (hcross x hx); rfl]
    have hpres_π : ∀ x, P (π x) ↔ P x := perm_preserves_bool_of_forall_true π (inKleinCycle u v)
      hmaps
    have hpres_γ : ∀ x, P (kleinRefPerm u v x) ↔ P x := fun x ↦ by
      dsimp only [P]; rw [inKleinCycle_kleinRefPerm huv]
    have hpres_prod : ∀ x, P ((π⁻¹ * kleinRefPerm u v) x) ↔ P x := fun x ↦ by
      have hcancel : π (π⁻¹ (kleinRefPerm u v x)) = kleinRefPerm u v x := by
        rw [← Equiv.Perm.mul_apply, mul_inv_cancel]; rfl
      rw [Equiv.Perm.mul_apply, ← hpres_π (π⁻¹ (kleinRefPerm u v x)), hcancel, hpres_γ]
    have hconj_π : (kleinSwapEquiv u v).symm.permCongr
        (π.subtypePerm (p := fun x ↦ ¬ P x) fun x ↦ not_congr (hpres_π x)) =
        (π.subtypePerm (p := P) hpres_π)⁻¹ := by
      ext1 x; apply Subtype.ext
      simpa [kleinSwapEquiv, Equiv.permCongr_apply, Equiv.Perm.mul_apply] using
        DFunLike.congr_fun hconj x.1
    have horb_π : TauCeti.orbitCount π = 2 * TauCeti.orbitCount (π.subtypePerm hpres_π) := by
      rw [← orbitCount_subtype_add π P hpres_π,
        ← Equiv.orbitCount_permCongr (kleinSwapEquiv u v).symm, hconj_π,
        Equiv.Perm.orbitCount_inv]; omega
    have hsub_prod : (π⁻¹ * kleinRefPerm u v).subtypePerm hpres_prod =
        (π.subtypePerm hpres_π)⁻¹ * (kleinRefPerm u v).subtypePerm hpres_γ := by
      ext1 x; apply Subtype.ext; rfl
    have hconj_prod : (kleinSwapEquiv u v).symm.permCongr
        ((π⁻¹ * kleinRefPerm u v).subtypePerm (p := fun x ↦ ¬ P x)
          fun x ↦ not_congr (hpres_prod x)) =
        (((kleinRefPerm u v).subtypePerm hpres_γ) * (π.subtypePerm hpres_π)⁻¹)⁻¹ := by
      ext1 x; apply Subtype.ext
      have hcπ : tau0 n * π⁻¹ * tau0 n = π := by
        calc tau0 n * π⁻¹ * tau0 n = tau0 n * (tau0 n * π * tau0 n) * tau0 n := by rw [← hconj]
          _ = (tau0 n * tau0 n) * π * (tau0 n * tau0 n) := by group
          _ = π := by rw [tau0_mul_self, one_mul, mul_one]
      have htot : tau0 n * (π⁻¹ * kleinRefPerm u v) * tau0 n = π * (kleinRefPerm u v)⁻¹ := by
        have h0 := tau0_mul_self n
        calc tau0 n * (π⁻¹ * kleinRefPerm u v) * tau0 n
            = tau0 n * π⁻¹ * (tau0 n * tau0 n) * kleinRefPerm u v * tau0 n := by rw [h0]; group
          _ = (tau0 n * π⁻¹ * tau0 n) * (tau0 n * kleinRefPerm u v * tau0 n) := by group
          _ = π * (kleinRefPerm u v)⁻¹ := by rw [hcπ, tau0_mul_kleinRefPerm_mul_tau0 huv.ne]
      have hrhs : ((((kleinRefPerm u v).subtypePerm hpres_γ) *
          (π.subtypePerm hpres_π)⁻¹)⁻¹ x).1 = (π * (kleinRefPerm u v)⁻¹) x.1 := by
        rw [mul_inv_rev, inv_inv]; rfl
      rw [hrhs]; simpa [kleinSwapEquiv, Equiv.permCongr_apply, Equiv.Perm.mul_apply] using
        DFunLike.congr_fun htot x.1
    have horb_prod : TauCeti.orbitCount (π⁻¹ * kleinRefPerm u v) =
        2 * TauCeti.orbitCount
          ((π.subtypePerm hpres_π)⁻¹ * (kleinRefPerm u v).subtypePerm hpres_γ) := by
      rw [← orbitCount_subtype_add (π⁻¹ * kleinRefPerm u v) P hpres_prod, hsub_prod,
        ← Equiv.orbitCount_permCongr (kleinSwapEquiv u v).symm, hconj_prod,
        Equiv.Perm.orbitCount_inv, TauCeti.orbitCount_mul_comm]; omega
    set c₁ := TauCeti.orbitCount (π.subtypePerm hpres_π)
    set c₂ := TauCeti.orbitCount
      ((π.subtypePerm hpres_π)⁻¹ * (kleinRefPerm u v).subtypePerm hpres_γ)
    have hsum1 : c₁ + c₂ = n := by omega
    have hcardC : Fintype.card {x // P x} = n := card_inKleinCycle_eq u v
    have horb_γ₁ : TauCeti.orbitCount ((kleinRefPerm u v).subtypePerm hpres_γ) = 1 := by
      rw [← Equiv.orbitCount_permCongr (kleinCycleEquiv huv).symm, conj_kleinCycleEquiv huv]
      simp [TauCeti.orbitCount_finRotate, u.pos.ne']
    have hle1 : c₁ ≤ n := by
      have h := (π.subtypePerm hpres_π).orbitCount_le_card
      rwa [Nat.card_eq_fintype_card, hcardC] at h
    have hle2 : c₂ ≤ n := by
      have h := ((π.subtypePerm hpres_π)⁻¹ *
        (kleinRefPerm u v).subtypePerm hpres_γ).orbitCount_le_card
      rwa [Nat.card_eq_fintype_card, hcardC] at h
    have hsign : Equiv.Perm.sign (π.subtypePerm hpres_π) *
        Equiv.Perm.sign ((π.subtypePerm hpres_π)⁻¹ * (kleinRefPerm u v).subtypePerm hpres_γ) =
        Equiv.Perm.sign ((kleinRefPerm u v).subtypePerm hpres_γ) := by
      rw [← Equiv.Perm.sign_mul, mul_inv_cancel_left]
    rw [Equiv.Perm.sign_eq_neg_one_pow_card_sub_orbitCount,
      Equiv.Perm.sign_eq_neg_one_pow_card_sub_orbitCount,
      Equiv.Perm.sign_eq_neg_one_pow_card_sub_orbitCount, hcardC, ← pow_add,
      show n - c₁ + (n - c₂) = n by omega, horb_γ₁, show n = (n - 1) + 1 by omega,
      pow_succ] at hsign
    have hmul : (-1 : ℤˣ) ^ (n - 1) * (-1 : ℤˣ) = (-1 : ℤˣ) ^ (n - 1) * 1 := by
      rw [mul_one]; exact hsign
    exact absurd (mul_left_cancel hmul) (by decide)

/-- Slice `NC_{2,u,v}^K(n)` of Klein bottle non-crossing annular pairings with respect to
`kleinRefPerm u v` having `(u, -v)` as a pair and mapping every positive `a < u` to a positive
element. -/
@[expose] def ncKleinPairingSlice (n : ℕ) (u v : Fin n) : Set (Equiv.Perm (Fin n × Bool)) :=
  {π : Equiv.Perm (Fin n × Bool) | π ∈ ncDeltaPairingSet n (kleinRefPerm u v) ∧
    π (u, true) = (v, false) ∧ ∀ a : Fin n, a < u → (π (a, true)).2 = true}

/-- Membership characterization for `ncKleinPairingSlice`. -/
@[simp, grind =]
theorem mem_ncKleinPairingSlice_iff {n : ℕ} {u v : Fin n} {π : Equiv.Perm (Fin n × Bool)} :
    π ∈ ncKleinPairingSlice n u v ↔
      π ∈ ncDeltaPairingSet n (kleinRefPerm u v) ∧
        π (u, true) = (v, false) ∧ ∀ a : Fin n, a < u → (π (a, true)).2 = true := Iff.rfl

/-- Decidability of membership in `ncKleinPairingSlice n u v`. -/
instance instDecidablePredMemNcKleinPairingSlice (n : ℕ) (u v : Fin n) :
    DecidablePred (· ∈ ncKleinPairingSlice n u v) := fun π ↦
  decidable_of_iff
    (π ∈ ncDeltaPairingSet n (kleinRefPerm u v) ∧
      π (u, true) = (v, false) ∧ ∀ a : Fin n, a < u → (π (a, true)).2 = true)
    mem_ncKleinPairingSlice_iff.symm

/-- Strict-upper-bound union `⋃_{1 ≤ u < v < n} NC_{2,u,v}^K(n)` over `u < v` with
`(v : ℕ) + 1 < n` in 0-based `Fin n` (excluding `v = n`). -/
@[expose] def ncKleinPairingLiteral (n : ℕ) : Set (Equiv.Perm (Fin n × Bool)) :=
  {π : Equiv.Perm (Fin n × Bool) |
    ∃ u v : Fin n, u < v ∧ (v : ℕ) + 1 < n ∧ π ∈ ncKleinPairingSlice n u v}

/-- Membership characterization for `ncKleinPairingLiteral`. -/
@[simp, grind =]
theorem mem_ncKleinPairingLiteral_iff {n : ℕ} {π : Equiv.Perm (Fin n × Bool)} :
    π ∈ ncKleinPairingLiteral n ↔
      ∃ u v : Fin n, u < v ∧ (v : ℕ) + 1 < n ∧ π ∈ ncKleinPairingSlice n u v := Iff.rfl

/-- Decidability of membership in `ncKleinPairingLiteral n`. -/
instance instDecidablePredMemNcKleinPairingLiteral (n : ℕ) :
    DecidablePred (· ∈ ncKleinPairingLiteral n) := fun π ↦
  decidable_of_iff
    (∃ u : Fin n, ∃ v : Fin n, u < v ∧ (v : ℕ) + 1 < n ∧ π ∈ ncKleinPairingSlice n u v)
    mem_ncKleinPairingLiteral_iff.symm

/-- Klein bottle non-crossing annular pairings `NC_2^K(n)`: the union `⋃_{1 ≤ u < v ≤ n}
NC_{2,u,v}^K(n)` over all `u < v` in `Fin n` (including `v = n - 1`, i.e., `v = n` in 1-based
indexing). -/
@[expose] def ncKleinPairing (n : ℕ) : Set (Equiv.Perm (Fin n × Bool)) :=
  {π : Equiv.Perm (Fin n × Bool) | ∃ u v : Fin n, u < v ∧ π ∈ ncKleinPairingSlice n u v}

/-- Membership characterization for `ncKleinPairing`. -/
@[simp, grind =]
theorem mem_ncKleinPairing_iff {n : ℕ} {π : Equiv.Perm (Fin n × Bool)} :
    π ∈ ncKleinPairing n ↔ ∃ u v : Fin n, u < v ∧ π ∈ ncKleinPairingSlice n u v := Iff.rfl

/-- Decidability of membership in `ncKleinPairing n`. -/
instance instDecidablePredMemNcKleinPairing (n : ℕ) :
    DecidablePred (· ∈ ncKleinPairing n) := fun π ↦
  decidable_of_iff
    (∃ u : Fin n, ∃ v : Fin n, u < v ∧ π ∈ ncKleinPairingSlice n u v)
    mem_ncKleinPairing_iff.symm

/-- Uniqueness of the slice `(u, v)` for any `π ∈ ncKleinPairingSlice n u v`: `u` is uniquely
determined as the first positive index sent by `π` to a negative index, and
`v = (π (u, true)).1`. -/
theorem eq_of_mem_ncKleinPairingSlice {n : ℕ} {u₁ v₁ u₂ v₂ : Fin n}
    {π : Equiv.Perm (Fin n × Bool)} (h₁ : π ∈ ncKleinPairingSlice n u₁ v₁)
    (h₂ : π ∈ ncKleinPairingSlice n u₂ v₂) : u₁ = u₂ ∧ v₁ = v₂ := by
  obtain ⟨_, hπ₁, hno₁⟩ := mem_ncKleinPairingSlice_iff.1 h₁
  obtain ⟨_, hπ₂, hno₂⟩ := mem_ncKleinPairingSlice_iff.1 h₂
  have hu : u₁ = u₂ := by
    rcases lt_trichotomy u₁ u₂ with hlt | rfl | hgt
    · have h := hno₂ u₁ hlt; rw [hπ₁] at h; simp at h
    · rfl
    · have h := hno₁ u₂ hgt; rw [hπ₂] at h; simp at h
  subst hu
  exact ⟨rfl, congrArg Prod.fst (hπ₁.symm.trans hπ₂)⟩

private theorem mul_tau0_mem_ncKleinPairing {n : ℕ} {τ₁ : Equiv.Perm (Fin n × Bool)}
    (hτ₁ : τ₁ ∈ nonorientableRibbonGraphs 2 n) :
    τ₁ * tau0 n ∈ ncKleinPairing n := by
  obtain ⟨hpm, hcomm, hprod, ⟨a₀, ha₀⟩, hcnt⟩ := mem_nonorientableRibbonGraphs_iff.1 hτ₁
  obtain ⟨hδ, hpm_φ⟩ := isDeltaSymmetric_and_pm_of_comm_tau0 hpm hcomm hprod
  classical
  let S := (Finset.univ : Finset (Fin n)).filter fun a ↦ (τ₁ (a, true)).2 = true
  have hS : S.Nonempty := ⟨a₀, Finset.mem_filter.2 ⟨Finset.mem_univ _, ha₀⟩⟩
  let u := S.min' hS
  have hu_tw : (τ₁ (u, true)).2 = true := (Finset.mem_filter.1 (S.min'_mem hS)).2
  let v := (τ₁ (u, true)).1
  have hτ_uv : τ₁ (u, true) = (v, true) := Prod.ext rfl hu_tw
  have huv_ne : u ≠ v := fun heq ↦ hpm.apply_ne (u, true) (heq ▸ hτ_uv)
  have huv : u < v := by
    rcases lt_trichotomy u v with hlt | heq | hgt
    · exact hlt
    · exact absurd heq huv_ne
    · have hv_tw : (τ₁ (v, true)).2 = true := by
        have h1 : τ₁ (v, true) = (u, true) := by rw [← hτ_uv, hpm.apply_apply]
        rw [h1]
      exact absurd (S.min'_le v (Finset.mem_filter.2 ⟨Finset.mem_univ _, hv_tw⟩)) (not_le_of_gt hgt)
  have hφ_uv : (τ₁ * tau0 n) (u, true) = (v, false) := by
    rw [← hcomm, Equiv.Perm.mul_apply, hτ_uv]; rfl
  have hφ_inv_u : (τ₁ * tau0 n)⁻¹ (u, true) = (v, false) :=
    (inv_eq_self_of_isPerfectMatching hpm_φ).symm ▸ hφ_uv
  have horb_φ : TauCeti.orbitCount (τ₁ * tau0 n) = n := by
    have hc := hpm_φ.two_mul_orbitCount
    simp only [Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_bool] at hc
    omega
  have horb_tilde :
      TauCeti.orbitCount ((τ₁ * tau0 n)⁻¹ * tildeOne n) = TauCeti.orbitCount (tau2 n * τ₁) := by
    have h1 : (τ₁ * tau0 n)⁻¹ * tildeOne n = tau0 n * (τ₁ * tau2 n) * (tau0 n)⁻¹ := by
      rw [show (τ₁ * tau0 n)⁻¹ = tau0 n * τ₁ by
        rw [mul_inv_rev, tau0_inv, inv_eq_self_of_isPerfectMatching hpm],
        ← tau2_mul_tau0_eq_tildeOne, tau0_inv]; group
    rw [h1, orbitCount_conj_perm, TauCeti.orbitCount_mul_comm]
  have hsplit := orbitCount_inv_mul_kleinRefPerm (τ₁ * tau0 n) huv hδ.2 hφ_inv_u
  have heul_sum : TauCeti.orbitCount (τ₁ * tau0 n) +
      TauCeti.orbitCount ((τ₁ * tau0 n)⁻¹ * kleinRefPerm u v) = 2 * n := by omega
  have htrans := isPretransitive_closure_kleinRefPerm (τ₁ * tau0 n) huv hδ.2 heul_sum
  have horb_γ := orbitCount_kleinRefPerm huv
  have hnc : IsNoncrossingWrt (τ₁ * tau0 n) (kleinRefPerm u v) := by
    rw [isNoncrossingWrt_iff_isPretransitive]
    refine ⟨htrans, ?_⟩; simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]; omega
  have hbelow : ∀ a : Fin n, a < u → ((τ₁ * tau0 n) (a, true)).2 = true := fun a hau ↦ by
    have ha_not : (τ₁ (a, true)).2 = false := by
      cases hb : (τ₁ (a, true)).2
      · rfl
      · exact absurd (S.min'_le a (Finset.mem_filter.2 ⟨Finset.mem_univ _, hb⟩)) (not_le_of_gt hau)
    rw [DFunLike.congr_fun hcomm.symm (a, true), Equiv.Perm.mul_apply, tau0_apply, ha_not]; rfl
  exact mem_ncKleinPairing_iff.2
    ⟨u, v, huv, mem_ncKleinPairingSlice_iff.2 ⟨mem_ncDeltaPairingSet_iff.2 ⟨hnc, hδ, hpm_φ⟩,
      hφ_uv, hbelow⟩⟩

private theorem mul_tau0_mem_nonorientableRibbonGraphs_two {n : ℕ}
    {π : Equiv.Perm (Fin n × Bool)} (hπ : π ∈ ncKleinPairing n) :
    π * tau0 n ∈ nonorientableRibbonGraphs 2 n := by
  obtain ⟨u, v, huv, hslice⟩ := mem_ncKleinPairing_iff.1 hπ
  obtain ⟨hncδ, hπu, _⟩ := mem_ncKleinPairingSlice_iff.1 hslice
  obtain ⟨hnc, hδ, hpm⟩ := mem_ncDeltaPairingSet_iff.1 hncδ
  obtain ⟨hpm_τ, hcomm, hprod⟩ := comm_tau0_and_pm_of_isDeltaSymmetric hδ hpm
  have hπinv_u : π⁻¹ (u, true) = (v, false) := (inv_eq_self_of_isPerfectMatching hpm).symm ▸ hπu
  have hsplit := orbitCount_inv_mul_kleinRefPerm π huv hδ.2 hπinv_u
  have horb_π : TauCeti.orbitCount π = n := by
    have hc := hpm.two_mul_orbitCount
    simp only [Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_bool] at hc
    omega
  have horb_γ := orbitCount_kleinRefPerm huv
  have heul := (isNoncrossingWrt_iff π (kleinRefPerm u v)).1 hnc |>.2
  simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool] at heul
  have htw : ((π * tau0 n) (v, true)).2 = true := by
    have hπvf : π (v, false) = (u, true) := by rw [← hπu, hpm.apply_apply]
    simp [Equiv.Perm.mul_apply, hπvf]
  have hn_ge : 2 ≤ n := by have := v.isLt; have : u.1 < v.1 := huv; omega
  exact mem_nonorientableRibbonGraphs_iff.2
    ⟨hpm_τ, hcomm, hprod, ⟨v, htw⟩, by rw [orbitCount_tau2_mul_mul_tau0]; omega⟩

/-- Bijection `b₂(n) ≃ NC₂^K(n)` between Euler genus `2` non-orientable ribbon graphs on `n`
half-edges and Klein bottle non-crossing annular pairings (with `1 ≤ u < v ≤ n` in 1-based
indexing), given in both directions by right-multiplication by `tau0 n`. -/
def nonorientableGenusTwoEquivKlein (n : ℕ) :
    nonorientableRibbonGraphs 2 n ≃ ncKleinPairing n where
  toFun τ₁ := ⟨τ₁.1 * tau0 n, mul_tau0_mem_ncKleinPairing τ₁.2⟩
  invFun π := ⟨π.1 * tau0 n, mul_tau0_mem_nonorientableRibbonGraphs_two π.2⟩
  left_inv τ₁ := Subtype.ext (by dsimp only; rw [mul_assoc, tau0_mul_self, mul_one])
  right_inv π := Subtype.ext (by dsimp only; rw [mul_assoc, tau0_mul_self, mul_one])

/-- Forward evaluation of `nonorientableGenusTwoEquivKlein`. -/
@[simp, grind =]
theorem nonorientableGenusTwoEquivKlein_apply (n : ℕ) (τ₁ : nonorientableRibbonGraphs 2 n) :
    (nonorientableGenusTwoEquivKlein n τ₁ : Equiv.Perm (Fin n × Bool)) = τ₁.1 * tau0 n := by rfl

/-- Inverse evaluation of `nonorientableGenusTwoEquivKlein`. -/
@[simp, grind =]
theorem nonorientableGenusTwoEquivKlein_symm_apply (n : ℕ) (π : ncKleinPairing n) :
    ((nonorientableGenusTwoEquivKlein n).symm π : Equiv.Perm (Fin n × Bool)) = π.1 * tau0 n := by
  rfl

/-- Cardinality identity `|b₂(n)| = |NC₂^K(n)|` for all `n : ℕ`. -/
theorem card_nonorientableRibbonGraphs_two (n : ℕ) :
    Fintype.card (nonorientableRibbonGraphs 2 n) = Fintype.card (ncKleinPairing n) :=
  Fintype.card_congr (nonorientableGenusTwoEquivKlein n)

/-! #### Erratum 2 Witness and Figure 9 Example -/

/-- Counterexample witness `τ₁ = (1, 4)(-1, -4)(2, 3)(-2, -3)` on `±[4]` separating
`ncKleinPairingLiteral 4` (`1 ≤ u < v < 4`) from `ncKleinPairing 4` (`1 ≤ u < v ≤ 4`). -/
@[expose] def erratum2Witness : Equiv.Perm (Fin 4 × Bool) :=
  Equiv.swap (0, true) (3, true) * Equiv.swap (0, false) (3, false) *
    Equiv.swap (1, true) (2, true) * Equiv.swap (1, false) (2, false)

/-- `erratum2Witness` belongs to `nonorientableRibbonGraphs 2 4` (`b₂(4)`). -/
theorem erratum2Witness_mem_nonorientableRibbonGraphs :
    erratum2Witness ∈ nonorientableRibbonGraphs 2 4 := by decide

/-- Under `τ₁ ↦ τ₁ * tau0 4`, `erratum2Witness` does not land in `ncKleinPairingLiteral 4`
because its minimal twisted positive half-edge `u = 1` pairs with `v = 4 = n`. -/
theorem erratum2Witness_mul_tau0_notMem_ncKleinPairingLiteral :
    erratum2Witness * tau0 4 ∉ ncKleinPairingLiteral 4 := by decide

/-- `erratum2Witness * tau0 4` belongs to the `v = n` slice `ncKleinPairingSlice 4 0 3`
(`NC_{2,1,4}^K(4)`) and therefore to the repaired union `ncKleinPairing 4`. -/
theorem erratum2Witness_mul_tau0_mem_ncKleinPairing :
    erratum2Witness * tau0 4 ∈ ncKleinPairing 4 :=
  mul_tau0_mem_ncKleinPairing erratum2Witness_mem_nonorientableRibbonGraphs

/-- `ncKleinPairingLiteral 4` is a strict subset of `ncKleinPairing 4`, so its cardinality is
strictly smaller than `|b₂(4)|`. -/
theorem card_nonorientableRibbonGraphs_two_four_gt_literal :
    Fintype.card (ncKleinPairingLiteral 4) < Fintype.card (nonorientableRibbonGraphs 2 4) := by
  rw [card_nonorientableRibbonGraphs_two]
  refine Set.card_lt_card ⟨fun π hπ ↦ ?_, fun hsub ↦ ?_⟩
  · obtain ⟨u, v, huv, _, hsl⟩ := mem_ncKleinPairingLiteral_iff.1 hπ
    exact mem_ncKleinPairing_iff.2 ⟨u, v, huv, hsl⟩
  · exact erratum2Witness_mul_tau0_notMem_ncKleinPairingLiteral
      (hsub erratum2Witness_mul_tau0_mem_ncKleinPairing)

/-- Concrete Klein bottle ribbon graph `τ₁ = (1, 3)(-1, -3)(2, -4)(-2, 4)` on `±[4]` (`u = 1`,
`v = 3 < 4` in 1-based indexing). -/
@[expose] def fig9Tau1 : Equiv.Perm (Fin 4 × Bool) :=
  Equiv.swap (0, true) (2, true) * Equiv.swap (0, false) (2, false) *
    Equiv.swap (1, true) (3, false) * Equiv.swap (1, false) (3, true)

/-- `fig9Tau1` belongs to `nonorientableRibbonGraphs 2 4` (`b₂(4)`). -/
theorem fig9Tau1_mem_nonorientableRibbonGraphs :
    fig9Tau1 ∈ nonorientableRibbonGraphs 2 4 := by decide

/-- `fig9Tau1 * tau0 4` belongs to `ncKleinPairingLiteral 4` (`u = 0, v = 2 < 3` in 0-based
indexing) and to `ncKleinPairing 4`. -/
theorem fig9Tau1_mul_tau0_mem_ncKleinPairingLiteral :
    fig9Tau1 * tau0 4 ∈ ncKleinPairingLiteral 4 := by decide

end KleinBottle

end Papers.arxiv_2510_22308
