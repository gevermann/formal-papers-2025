module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jasmin Katz, Xiaopan Lian, Alexandru
   Malekshahian, Andrey Shapiro, "A linear upper bound for zero-sum Ramsey numbers of bounded
   degree graphs", arXiv:2512.17790 (v2), https://arxiv.org/abs/2512.17790. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2512_17790.Counts
public import Papers.arxiv_2512_17790.PhaseCommon

import Mathlib.Data.Int.GCD
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Phase 2 Blueprint Realization (Section 10.2)

Formalization of Section 10.2 (`\subsection{If Phase 2 fails}`, `\label{phase_2}`) of Katz,
Lian, Malekshahian, and Shapiro (`arXiv:2512.17790`), together with the concrete counterexample
motivating the `- 6Δ²(n/|Γ|)` repair in the `|Γ| ≥ n/α` branch of `\label{R_size}`. All
results are proved under standard Lean axioms.

## Main declarations

- `erratum_R_size_if_branch_counterexample`: explicit counterexample showing the un-repaired
  `if` branch of `\label{R_size}` is not preserved across the Phase 1 to Phase 2 transition.
- `phase2_cross_shift`: cross-class affine edge-color shift (`\label{lem:Xab}`).
- `phase2_order_bound`: order divisibility `κ • t' ∈ H''` for shifted vertex colors
  (`\label{prot2_T_order}`).
- `phase2_c_correct`: affine edge-color correctness modulo `H''` (`\label{lem_C_correct}`).
- `nonempty_blueprintRealization_phase2`: every Phase 2 state of `Embedding-Algorithm` admits a
  `BlueprintRealization` at multiplicity `λ = 2` (`\label{phase_2}`).

## Source correspondence

- `\label{lem:Xab}`: `phase2_cross_shift`.
- `\label{prot2_T_order}`: `phase2_order_bound`.
- `\label{lem_C_correct}`: `phase2_c_correct`.
- `\label{phase_2}`: `nonempty_blueprintRealization_phase2`.
-/

public section

namespace Papers.arxiv_2512_17790

open SimpleGraph Finset

/-! ### 1. Counterexample for the Un-Repaired `R_size` `if`-Branch -/

/-- Explicit counterexample showing the un-repaired `if` branch of `\label{R_size}` (without
`- 6Δ²(n/|Γ|)`) is not invariant under the Phase 1 to Phase 2 transition when `|H'| ≥ n/α`
while `|Γ / H'| < n/α`. -/
theorem erratum_R_size_if_branch_counterexample :
    let Δ : ℕ := 128
    let n : ℕ := 5 * 2 ^ 71
    let R₀_card : ℕ := 2 ^ 95
    let σ : ℕ := 2 ^ 29
    let h : ℕ := 2 ^ 28
    let R_card : ℝ := (R₀_card : ℝ) - 14 * (Δ : ℝ) ^ 3 * ((n : ℝ) - (σ : ℝ))
    let T_card : ℝ := (n : ℝ) / (σ : ℝ)
    let I_card : ℝ := R_card - 7 * (Δ : ℝ) ^ 3 * (σ : ℝ) - 6 * (Δ : ℝ) ^ 2 * T_card
    200 * Δ ^ 9 ≤ n ∧ (n : ℝ) ≤ (alpha Δ : ℝ) * (σ : ℝ) ∧
      (n : ℝ) ≤ (alpha Δ : ℝ) * (h : ℝ) ∧ 2 * h ≤ σ ∧
      I_card < (R₀_card : ℝ) - 14 * (Δ : ℝ) ^ 3 * ((n : ℝ) - (h : ℝ)) := by
  refine ⟨by decide, ?_, ?_, by decide, ?_⟩
  · simp only [alpha_def]; norm_num
  · simp only [alpha_def]; norm_num
  · norm_num

/-! ### 2. Private Monotonicity, Order, and Quotient Helpers -/

private lemma isEmpty_starGadget_mono {R₀ Γ₀ : Type*} [DecidableEq R₀] [AddCommGroup Γ₀]
    {Γ : AddSubgroup Γ₀} {H' : AddSubgroup Γ} [DecidableEq (Γ ⧸ H')]
    {X' X : Finset R₀} {c : TopEdgeLabeling R₀ (Γ ⧸ H')} {C : R₀ → Γ₀} {d lam : ℕ}
    (hsub : X' ⊆ X) (hno : IsEmpty (StarGadget Γ H' X c C d lam)) :
    IsEmpty (StarGadget Γ H' X' c C d lam) :=
  ⟨fun sg ↦ hno.false
    ⟨sg.S, sg.X, sg.S_sub.trans hsub, sg.X_sub.trans hsub,
      sg.disj, sg.card_S, sg.card_X_le, sg.colourful⟩⟩

private lemma isEmpty_gadget_mono {R₀ Γ₀ : Type*} [DecidableEq R₀] [AddCommGroup Γ₀]
    {Γ : AddSubgroup Γ₀} {H' : AddSubgroup Γ} [DecidableEq (Γ ⧸ H')]
    {X' X : Finset R₀} {c : TopEdgeLabeling R₀ (Γ ⧸ H')} {C : R₀ → Γ₀} {d₁ d₂ m lam : ℕ}
    (hsub : X' ⊆ X) (hno : IsEmpty (Gadget Γ H' X c C d₁ d₂ m lam)) :
    IsEmpty (Gadget Γ H' X' c C d₁ d₂ m lam) :=
  ⟨fun γ ↦ hno.false
    { D₁ := γ.D₁, D₂ := γ.D₂, M := γ.M, X₁ := γ.X₁, X₂ := γ.X₂, P := γ.P
      D₁_sub := γ.D₁_sub.trans hsub, D₂_sub := γ.D₂_sub.trans hsub
      M_sub := γ.M_sub.trans hsub, X₁_sub := γ.X₁_sub.trans hsub
      X₂_sub := γ.X₂_sub.trans hsub, P_sub := fun v hv ↦ (γ.P_sub v hv).trans hsub
      disj_D₁_D₂ := γ.disj_D₁_D₂, disj_D₁_M := γ.disj_D₁_M, disj_D₂_M := γ.disj_D₂_M
      disj_X₁_fixed := γ.disj_X₁_fixed, disj_X₂_fixed := γ.disj_X₂_fixed
      disj_X₁_X₂ := γ.disj_X₁_X₂, disj_P_core := γ.disj_P_core, hm_d₁ := γ.hm_d₁
      hm_d₂ := γ.hm_d₂, P_pairwiseDisjoint := γ.P_pairwiseDisjoint, card_D₁ := γ.card_D₁
      card_D₂ := γ.card_D₂, card_M := γ.card_M, card_X₁_le := γ.card_X₁_le
      card_X₂_le := γ.card_X₂_le, P_color := γ.P_color, colourful := γ.colourful }⟩

private lemma bezout_nsmul_eq_zero {G : Type*} [AddCommGroup G] {a b : ℕ} {x : G}
    (ha : a • x = 0) (hb : b • x = 0) : Nat.gcd a b • x = 0 := by
  have h1 : (a : ℤ) • a.gcdA b • x = 0 := by rw [smul_comm, natCast_zsmul, ha, smul_zero]
  have h2 : (b : ℤ) • a.gcdB b • x = 0 := by rw [smul_comm, natCast_zsmul, hb, smul_zero]
  rw [← natCast_zsmul x (Nat.gcd a b), Nat.gcd_eq_gcd_ab a b, add_smul, mul_smul, mul_smul,
    h1, h2, add_zero]

private lemma nsmul_mem_of_dvd {G : Type*} [AddCommGroup G] {H : AddSubgroup G} {κ d : ℕ}
    {x : G} (hκd : κ ∣ d) (hx : κ • x ∈ H) : d • x ∈ H := by
  obtain ⟨m, rfl⟩ := hκd; rw [mul_nsmul]; exact H.nsmul_mem hx m

private lemma mk'_eq_zero_iff {G : Type*} [AddCommGroup G] {H : AddSubgroup G} {x : G} :
    QuotientAddGroup.mk' H x = 0 ↔ x ∈ H := by
  rw [QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff]

private lemma nsmul_mk'_eq_zero_of_dvd {G : Type*} [AddCommGroup G] {H : AddSubgroup G}
    {κ d : ℕ} {x : G} (hκd : κ ∣ d) (hx : κ • x ∈ H) :
    d • QuotientAddGroup.mk' H x = 0 := by
  rw [← map_nsmul, mk'_eq_zero_iff]; exact nsmul_mem_of_dvd hκd hx

private lemma pred_nsmul_mk'_eq_neg_of_dvd {G : Type*} [AddCommGroup G] {H : AddSubgroup G}
    {κ d : ℕ} (hd1 : 1 ≤ d) (hκd : κ ∣ d) {x : G} (hx : κ • x ∈ H) :
    (d - 1) • QuotientAddGroup.mk' H x = -QuotientAddGroup.mk' H x := by
  have hsum : (d - 1) • QuotientAddGroup.mk' H x + QuotientAddGroup.mk' H x = 0 := by
    conv_lhs => rhs; rw [← one_nsmul (QuotientAddGroup.mk' H x)]
    rw [← add_nsmul, Nat.sub_add_cancel hd1, nsmul_mk'_eq_zero_of_dvd hκd hx]
  exact eq_neg_of_add_eq_zero_left hsum

private lemma mk'_map_subtype_eq {Γ₀ : Type*} [AddCommGroup Γ₀] {Γ : AddSubgroup Γ₀}
    {H' : AddSubgroup Γ} {g₁ g₂ : Γ}
    (h : QuotientAddGroup.mk' H' g₁ = QuotientAddGroup.mk' H' g₂) :
    QuotientAddGroup.mk' (H'.map Γ.subtype) (g₁ : Γ₀) =
      QuotientAddGroup.mk' (H'.map Γ.subtype) (g₂ : Γ₀) := by
  have hsub : g₁ - g₂ ∈ H' := mk'_eq_zero_iff.mp (by rw [map_sub, h, sub_self])
  exact sub_eq_zero.mp (map_sub (QuotientAddGroup.mk' (H'.map Γ.subtype)) (g₁ : Γ₀) g₂ ▸
    mk'_eq_zero_iff.mpr ⟨g₁ - g₂, hsub, rfl⟩)

private lemma mem_map_subtype_of_mem {Γ₀ : Type*} [AddCommGroup Γ₀] {Γ : AddSubgroup Γ₀}
    {H' : AddSubgroup Γ} {g : Γ} (hg : g ∈ H') : (g : Γ₀) ∈ H'.map Γ.subtype :=
  ⟨g, hg, rfl⟩

/-! ### 3. Phase 2 Affine Cross-Shift, Order Bound, and Correctness -/

private lemma cross_shift_step {R₀ Γ₀ : Type*} [DecidableEq R₀] [AddCommGroup Γ₀]
    {Γ : AddSubgroup Γ₀} {H' : AddSubgroup Γ} [DecidableEq (Γ ⧸ H')]
    {X : Finset R₀} {c : TopEdgeLabeling R₀ (Γ ⧸ H')} {C : R₀ → Γ₀}
    {d Δ κ : ℕ} (hd1 : 1 ≤ d) (hdΔ : d ≤ Δ) (hΔ : 2 ≤ Δ) (hκd : κ ∣ d)
    (hno_star : IsEmpty (StarGadget Γ H' X c C d 2))
    {I_a I_b : Finset R₀} {C_star : R₀ → Γ} {s_a : Γ} {a b : Γ₀} (hab : a ≠ b)
    (ha_sub : I_a ⊆ X) (hb_sub : I_b ⊆ X) (ha_card : 2 * Δ ^ 2 ≤ I_a.card)
    (ha_C : ∀ x ∈ I_a, C x = a) (hb_C : ∀ y ∈ I_b, C y = b)
    (hκ_C : ∀ x ∈ I_a, κ • C_star x ∈ H')
    (hwithin : ∀ x ∈ I_a, ∀ y ∈ I_a, ∀ hxy : x ≠ y,
      c.get x y hxy = QuotientAddGroup.mk' H' (s_a + C_star x + C_star y))
    {a₁ a₂ b₁ : R₀} (ha₁ : a₁ ∈ I_a) (ha₂ : a₂ ∈ I_a) (hb₁ : b₁ ∈ I_b) :
    edgeColor c a₁ b₁ = edgeColor c a₂ b₁ + QuotientAddGroup.mk' H' (C_star a₁ - C_star a₂) := by
  have hle : d - 1 ≤ ((I_a.erase a₁).erase a₂).card := by
    have h1 : I_a.card - 1 ≤ (I_a.erase a₁).card := by rw [Finset.card_erase_of_mem ha₁]
    have h2 : (I_a.erase a₁).card - 1 ≤ ((I_a.erase a₁).erase a₂).card :=
      Finset.pred_card_le_card_erase
    have h3 : d + 1 ≤ 2 * Δ ^ 2 := by nlinarith
    omega
  obtain ⟨V, hV_sub, hV_card⟩ := Finset.exists_subset_card_eq hle
  have hb₁_not_Ia : b₁ ∉ I_a := fun h ↦ hab ((ha_C b₁ h).symm.trans (hb_C b₁ hb₁))
  have hb₁V : b₁ ∉ V := fun h ↦
    hb₁_not_Ia (Finset.erase_subset a₁ I_a (Finset.erase_subset a₂ _ (hV_sub h)))
  let S := insert b₁ V
  have hS_sub : S ⊆ X := Finset.insert_subset_iff.mpr ⟨hb_sub hb₁,
    hV_sub.trans ((Finset.erase_subset _ _).trans ((Finset.erase_subset _ _).trans ha_sub))⟩
  have hS_card : S.card = d := by rw [Finset.card_insert_of_notMem hb₁V, hV_card]; omega
  have ha₁S : a₁ ∉ S := fun h ↦ (Finset.mem_insert.mp h).elim
    (fun heq ↦ hb₁_not_Ia (heq ▸ ha₁))
    (fun hV ↦ Finset.notMem_erase a₁ I_a (Finset.erase_subset a₂ _ (hV_sub hV)))
  have ha₂S : a₂ ∉ S := fun h ↦ (Finset.mem_insert.mp h).elim
    (fun heq ↦ hb₁_not_Ia (heq ▸ ha₂))
    (fun hV ↦ Finset.notMem_erase a₂ (I_a.erase a₁) (hV_sub hV))
  have hstar := StarGadget.eq_of_not_nonempty_two (fun h ↦ hno_star.false h.some)
    hS_sub hS_card (ha_sub ha₁) (ha_sub ha₂) ha₁S ha₂S
  rw [ha_C a₁ ha₁, ha_C a₂ ha₂] at hstar
  have hst := add_right_cancel hstar
  rw [starSum_insert c a₁ hb₁V, starSum_insert c a₂ hb₁V] at hst
  have hV_sum : ∀ {x : R₀}, x ∈ I_a → x ∉ V →
      starSum c x V = QuotientAddGroup.mk' H' ((d - 1) • s_a + ∑ v ∈ V, C_star v) -
        QuotientAddGroup.mk' H' (C_star x) := by
    intro x hx hxV
    have hV_Ia : ∀ v ∈ V, v ∈ I_a := fun v hv ↦
      Finset.erase_subset a₁ I_a (Finset.erase_subset a₂ _ (hV_sub hv))
    calc starSum c x V
        = ∑ v ∈ V, edgeColor c x v := starSum_def c x V
      _ = ∑ v ∈ V, (QuotientAddGroup.mk' H' s_a + QuotientAddGroup.mk' H' (C_star x) +
            QuotientAddGroup.mk' H' (C_star v)) :=
          Finset.sum_congr rfl fun v hv ↦ by
            have hxv : x ≠ v := fun heq ↦ hxV (heq ▸ hv)
            rw [edgeColor_of_ne c hxv, hwithin x hx v (hV_Ia v hv) hxv, map_add, map_add]
      _ = (d - 1) • QuotientAddGroup.mk' H' s_a +
            (d - 1) • QuotientAddGroup.mk' H' (C_star x) +
            ∑ v ∈ V, QuotientAddGroup.mk' H' (C_star v) := by
          simp only [Finset.sum_add_distrib, Finset.sum_const, hV_card]
      _ = QuotientAddGroup.mk' H' ((d - 1) • s_a + ∑ v ∈ V, C_star v) -
            QuotientAddGroup.mk' H' (C_star x) := by
          rw [pred_nsmul_mk'_eq_neg_of_dvd hd1 hκd (hκ_C x hx), map_add, map_nsmul, map_sum]
          abel
  have ha₁V : a₁ ∉ V := fun h ↦
    Finset.notMem_erase a₁ I_a (Finset.erase_subset a₂ _ (hV_sub h))
  have ha₂V : a₂ ∉ V := fun h ↦ Finset.notMem_erase a₂ (I_a.erase a₁) (hV_sub h)
  rw [hV_sum ha₁ ha₁V, hV_sum ha₂ ha₂V] at hst
  rw [map_sub, eq_sub_of_add_eq hst]
  abel

/-- Cross-class affine edge-color shift: when no `(d, 2)`-star gadget exists in `X`, edge
colors between sufficiently large `C`-monochromatic pools `I_t a` and `I_t b` (`a, b ∈ T_big`)
are given modulo `H'` by `C_star x + C_star y + s_ab a b`, with `s_ab a a = s_fn a`. -/
theorem phase2_cross_shift {R₀ Γ₀ : Type*} [DecidableEq R₀] [AddCommGroup Γ₀]
    {Γ : AddSubgroup Γ₀} {H' : AddSubgroup Γ} [DecidableEq (Γ ⧸ H')]
    {X : Finset R₀} {c : TopEdgeLabeling R₀ (Γ ⧸ H')} {C : R₀ → Γ₀}
    {d Δ κ : ℕ} (hd1 : 1 ≤ d) (hdΔ : d ≤ Δ) (hΔ : 2 ≤ Δ) (hκd : κ ∣ d)
    (hno_star : IsEmpty (StarGadget Γ H' X c C d 2))
    (T_big : Finset Γ₀) (I_t : Γ₀ → Finset R₀) (C_star : R₀ → Γ) (s_fn : Γ₀ → Γ)
    (hI_sub : ∀ a ∈ T_big, I_t a ⊆ X)
    (hI_card : ∀ a ∈ T_big, 2 * Δ ^ 2 ≤ (I_t a).card)
    (hI_C : ∀ a ∈ T_big, ∀ x ∈ I_t a, C x = a)
    (hκ_C : ∀ a ∈ T_big, ∀ x ∈ I_t a, κ • C_star x ∈ H')
    (hwithin : ∀ a ∈ T_big, ∀ x ∈ I_t a, ∀ y ∈ I_t a, ∀ hxy : x ≠ y,
      c.get x y hxy = QuotientAddGroup.mk' H' (s_fn a + C_star x + C_star y)) :
    ∃ s_ab : Γ₀ → Γ₀ → Γ, (∀ a ∈ T_big, s_ab a a = s_fn a) ∧
      ∀ a ∈ T_big, ∀ b ∈ T_big, ∀ a₁ ∈ I_t a, ∀ b₁ ∈ I_t b, ∀ hne : a₁ ≠ b₁,
        c.get a₁ b₁ hne = QuotientAddGroup.mk' H' (C_star a₁ + C_star b₁ + s_ab a b) := by
  classical
  have hpos : 0 < 2 * Δ ^ 2 := Nat.mul_pos (by decide) (pow_pos (by omega) 2)
  let s_ab : Γ₀ → Γ₀ → Γ := fun a b ↦
    if ha : a ∈ T_big then
      if hb : b ∈ T_big then
        if hab : a = b then s_fn a
        else
          let ha_ne : (I_t a).Nonempty := Finset.card_pos.mp (hpos.trans_le (hI_card a ha))
          let hb_ne : (I_t b).Nonempty := Finset.card_pos.mp (hpos.trans_le (hI_card b hb))
          let a₀ := ha_ne.choose; let b₀ := hb_ne.choose
          have ha₀b₀ : a₀ ≠ b₀ := fun h ↦
            hab ((hI_C a ha a₀ ha_ne.choose_spec).symm.trans
              (h ▸ hI_C b hb b₀ hb_ne.choose_spec))
          Quotient.out (c.get a₀ b₀ ha₀b₀) - C_star a₀ - C_star b₀
      else 0
    else 0
  refine ⟨s_ab, fun a ha ↦ by dsimp only [s_ab]; simp [ha],
    fun a ha b hb a₁ ha₁ b₁ hb₁ hne ↦ ?_⟩
  by_cases hab : a = b
  · subst hab
    have heq : s_ab a a = s_fn a := by dsimp only [s_ab]; simp [ha]
    rw [heq, hwithin a ha a₁ ha₁ b₁ hb₁ hne]; congr 1; abel
  · have ha_ne : (I_t a).Nonempty := Finset.card_pos.mp (hpos.trans_le (hI_card a ha))
    have hb_ne : (I_t b).Nonempty := Finset.card_pos.mp (hpos.trans_le (hI_card b hb))
    let a₀ := ha_ne.choose; let b₀ := hb_ne.choose
    have ha₀ : a₀ ∈ I_t a := ha_ne.choose_spec
    have hb₀ : b₀ ∈ I_t b := hb_ne.choose_spec
    have ha₀b₀ : a₀ ≠ b₀ := fun h ↦
      hab ((hI_C a ha a₀ ha₀).symm.trans (h ▸ hI_C b hb b₀ hb₀))
    have hs_eq : s_ab a b = Quotient.out (c.get a₀ b₀ ha₀b₀) - C_star a₀ - C_star b₀ := by
      dsimp only [s_ab]; simp only [ha, hb, hab, ↓reduceDIte]; rfl
    have h1 := cross_shift_step hd1 hdΔ hΔ hκd hno_star hab (hI_sub a ha) (hI_sub b hb)
      (hI_card a ha) (hI_C a ha) (hI_C b hb) (hκ_C a ha) (hwithin a ha) ha₁ ha₀ hb₁
    have h2 := cross_shift_step hd1 hdΔ hΔ hκd hno_star (Ne.symm hab) (hI_sub b hb)
      (hI_sub a ha) (hI_card b hb) (hI_C b hb) (hI_C a ha) (hκ_C b hb) (hwithin b hb)
      hb₁ hb₀ ha₀
    rw [hs_eq, ← edgeColor_of_ne c hne, h1, edgeColor_comm c a₀ b₁, h2, edgeColor_comm c b₀ a₀,
      edgeColor_of_ne c ha₀b₀]
    have hout : QuotientAddGroup.mk' H' (Quotient.out (c.get a₀ b₀ ha₀b₀)) =
        c.get a₀ b₀ ha₀b₀ := Quotient.out_eq (c.get a₀ b₀ ha₀b₀)
    conv_lhs => rw [← hout]
    simp only [map_add, map_sub]; abel

private lemma star_order_diff_mem {R₀ Γ₀ : Type*} [DecidableEq R₀] [AddCommGroup Γ₀]
    {Γ : AddSubgroup Γ₀} {H' : AddSubgroup Γ} [DecidableEq (Γ ⧸ H')]
    {X : Finset R₀} {c : TopEdgeLabeling R₀ (Γ ⧸ H')} {C : R₀ → Γ₀}
    {δ Δ κ : ℕ} (hδΔ : δ ≤ Δ) (hΔ : 2 ≤ Δ) (hκδ : κ ∣ δ)
    (hno_star : IsEmpty (StarGadget Γ H' X c C δ 2))
    (T_big : Finset Γ₀) (I_t : Γ₀ → Finset R₀) (C_star : R₀ → Γ) (s_ab : Γ₀ → Γ₀ → Γ)
    (hT_order : ∀ t ∈ T_big, κ • t ∈ Γ) (hI_sub : ∀ t ∈ T_big, I_t t ⊆ X)
    (hI_card : ∀ t ∈ T_big, 2 * Δ ^ 2 ≤ (I_t t).card)
    (hI_C : ∀ t ∈ T_big, ∀ z ∈ I_t t, C z = t)
    (hκ_C : ∀ t ∈ T_big, ∀ z ∈ I_t t, κ • C_star z ∈ H')
    (hs_ab : ∀ t₁ ∈ T_big, ∀ t₂ ∈ T_big, ∀ u ∈ I_t t₁, ∀ v ∈ I_t t₂, ∀ huv : u ≠ v,
      c.get u v huv = QuotientAddGroup.mk' H' (C_star u + C_star v + s_ab t₁ t₂))
    {r a : Γ₀} (hr : r ∈ T_big) (ha : a ∈ T_big) (har : a ≠ r) {x : R₀} (hx : x ∈ I_t a) :
    δ • (a + (s_ab r a : Γ₀) - (s_ab r r : Γ₀) - r) ∈ H'.map Γ.subtype := by
  have hr_ne : (I_t r).Nonempty := Finset.card_pos.mp (by have := hI_card r hr; nlinarith)
  obtain ⟨z, hz⟩ := hr_ne
  have hle : δ ≤ ((I_t r).erase z).card := by
    have h1 : (I_t r).card - 1 ≤ ((I_t r).erase z).card := by rw [Finset.card_erase_of_mem hz]
    have h2 : δ + 1 ≤ 2 * Δ ^ 2 := by nlinarith
    have := hI_card r hr; omega
  obtain ⟨Z, hZ_sub, hZ_card⟩ := Finset.exists_subset_card_eq hle
  have hZ_r : Z ⊆ I_t r := hZ_sub.trans (Finset.erase_subset _ _)
  have hzZ : z ∉ Z := fun h ↦ Finset.notMem_erase z (I_t r) (hZ_sub h)
  have hxZ : x ∉ Z := fun h ↦ har ((hI_C a ha x hx).symm.trans (hI_C r hr x (hZ_r h)))
  have hstar := StarGadget.eq_of_not_nonempty_two (fun h ↦ hno_star.false h.some)
    (hZ_r.trans (hI_sub r hr)) hZ_card (hI_sub r hr hz) (hI_sub a ha hx) hzZ hxZ
  have hsum_z : starSum c z Z =
      QuotientAddGroup.mk' H' (∑ u ∈ Z, C_star u + δ • s_ab r r) := by
    calc starSum c z Z
        = ∑ u ∈ Z, edgeColor c z u := starSum_def c z Z
      _ = ∑ u ∈ Z, (QuotientAddGroup.mk' H' (C_star z) + QuotientAddGroup.mk' H' (C_star u) +
            QuotientAddGroup.mk' H' (s_ab r r)) :=
          Finset.sum_congr rfl fun u hu ↦ by
            have hzu : z ≠ u := fun h ↦ hzZ (h ▸ hu)
            rw [edgeColor_of_ne c hzu, hs_ab r hr r hr z hz u (hZ_r hu) hzu, map_add, map_add]
      _ = δ • QuotientAddGroup.mk' H' (C_star z) + ∑ u ∈ Z, QuotientAddGroup.mk' H' (C_star u) +
            δ • QuotientAddGroup.mk' H' (s_ab r r) := by
          simp only [Finset.sum_add_distrib, Finset.sum_const, hZ_card]
      _ = QuotientAddGroup.mk' H' (∑ u ∈ Z, C_star u + δ • s_ab r r) := by
          rw [nsmul_mk'_eq_zero_of_dvd hκδ (hκ_C r hr z hz), zero_add, map_add, map_sum,
            map_nsmul]
  have hsum_x : starSum c x Z =
      QuotientAddGroup.mk' H' (∑ u ∈ Z, C_star u + δ • s_ab r a) := by
    calc starSum c x Z
        = ∑ u ∈ Z, edgeColor c x u := starSum_def c x Z
      _ = ∑ u ∈ Z, (QuotientAddGroup.mk' H' (C_star u) + QuotientAddGroup.mk' H' (C_star x) +
            QuotientAddGroup.mk' H' (s_ab r a)) :=
          Finset.sum_congr rfl fun u hu ↦ by
            have hux : u ≠ x := fun h ↦ hxZ (h ▸ hu)
            rw [edgeColor_comm c x u, edgeColor_of_ne c hux,
              hs_ab r hr a ha u (hZ_r hu) x hx hux, map_add, map_add]
      _ = ∑ u ∈ Z, QuotientAddGroup.mk' H' (C_star u) + δ • QuotientAddGroup.mk' H' (C_star x) +
            δ • QuotientAddGroup.mk' H' (s_ab r a) := by
          simp only [Finset.sum_add_distrib, Finset.sum_const, hZ_card]
      _ = QuotientAddGroup.mk' H' (∑ u ∈ Z, C_star u + δ • s_ab r a) := by
          rw [nsmul_mk'_eq_zero_of_dvd hκδ (hκ_C a ha x hx), add_zero, map_add, map_sum,
            map_nsmul]
  have hδr : δ • r ∈ Γ := nsmul_mem_of_dvd hκδ (hT_order r hr)
  have hδa : δ • a ∈ Γ := nsmul_mem_of_dvd hκδ (hT_order a ha)
  rw [hsum_z, hsum_x, hI_C r hr z hz, hI_C a ha x hx,
    projΓ_of_mem Γ H' hδr, projΓ_of_mem Γ H' hδa, ← map_add, ← map_add] at hstar
  have hstar' : QuotientAddGroup.mk' H' (∑ u ∈ Z, C_star u) +
      QuotientAddGroup.mk' H' (δ • s_ab r r + ⟨δ • r, hδr⟩) =
      QuotientAddGroup.mk' H' (∑ u ∈ Z, C_star u) +
        QuotientAddGroup.mk' H' (δ • s_ab r a + ⟨δ • a, hδa⟩) := by
    simpa only [map_add, add_assoc] using hstar
  have heq_sub := mk'_map_subtype_eq (add_left_cancel hstar').symm
  simp only [AddSubgroup.coe_add, AddSubgroup.coe_nsmul] at heq_sub
  rw [← sub_eq_zero, ← map_sub, mk'_eq_zero_iff] at heq_sub
  rwa [show δ • (a + (s_ab r a : Γ₀) - (s_ab r r : Γ₀) - r) =
      (δ • (s_ab r a : Γ₀) + δ • a) - (δ • (s_ab r r : Γ₀) + δ • r) by
    simp only [nsmul_sub, nsmul_add]; abel]

/-- Order bound for the shifted Phase 2 vertex colors: every `x ∈ I_t a` (`a ∈ T_big`) has
`κ • C' x ∈ H'.map Γ.subtype`. -/
theorem phase2_order_bound {R₀ Γ₀ : Type*} [DecidableEq R₀] [AddCommGroup Γ₀]
    {Γ : AddSubgroup Γ₀} {H' : AddSubgroup Γ} [DecidableEq (Γ ⧸ H')]
    {X : Finset R₀} {c : TopEdgeLabeling R₀ (Γ ⧸ H')} {C : R₀ → Γ₀}
    {d d' Δ κ : ℕ} (hdΔ : d ≤ Δ) (hd'Δ : d' ≤ Δ) (hΔ : 2 ≤ Δ)
    (hgcd : Nat.gcd (Nat.gcd d d') (Nat.card Γ₀) = κ)
    (hno_star₁ : IsEmpty (StarGadget Γ H' X c C d 2))
    (hno_star₂ : IsEmpty (StarGadget Γ H' X c C d' 2))
    (T_big : Finset Γ₀) (I_t : Γ₀ → Finset R₀) (C_star : R₀ → Γ) (s_ab : Γ₀ → Γ₀ → Γ)
    (hT_order : ∀ t ∈ T_big, κ • t ∈ Γ) (hI_sub : ∀ t ∈ T_big, I_t t ⊆ X)
    (hI_card : ∀ t ∈ T_big, 2 * Δ ^ 2 ≤ (I_t t).card)
    (hI_C : ∀ t ∈ T_big, ∀ z ∈ I_t t, C z = t)
    (hκ_C : ∀ t ∈ T_big, ∀ z ∈ I_t t, κ • C_star z ∈ H')
    (hs_ab : ∀ t₁ ∈ T_big, ∀ t₂ ∈ T_big, ∀ u ∈ I_t t₁, ∀ v ∈ I_t t₂, ∀ huv : u ≠ v,
      c.get u v huv = QuotientAddGroup.mk' H' (C_star u + C_star v + s_ab t₁ t₂))
    {r a : Γ₀} (hr : r ∈ T_big) (ha : a ∈ T_big) {x : R₀} (hx : x ∈ I_t a) :
    κ • (C x + (C_star x : Γ₀) + (s_ab r a : Γ₀) - (s_ab r r : Γ₀) - r) ∈
      H'.map Γ.subtype := by
  let H'' : AddSubgroup Γ₀ := H'.map Γ.subtype
  have hκ_star : κ • (C_star x : Γ₀) ∈ H'' := by
    rw [← AddSubgroup.coe_nsmul]; exact mem_map_subtype_of_mem (hκ_C a ha x hx)
  have hdiff : κ • (a + (s_ab r a : Γ₀) - (s_ab r r : Γ₀) - r) ∈ H'' := by
    by_cases har : a = r
    · subst har; rw [show a + (s_ab a a : Γ₀) - (s_ab a a : Γ₀) - a = 0 by abel, smul_zero]
      exact H''.zero_mem
    · have hκd : κ ∣ d := (hgcd ▸ Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_left d d')
      have hκd' : κ ∣ d' := (hgcd ▸ Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_right d d')
      let diff : Γ₀ := a + (s_ab r a : Γ₀) - (s_ab r r : Γ₀) - r
      have hd_q : d • QuotientAddGroup.mk' H'' diff = 0 := by
        rw [← map_nsmul, mk'_eq_zero_iff]
        exact star_order_diff_mem hdΔ hΔ hκd hno_star₁ T_big I_t C_star s_ab
          hT_order hI_sub hI_card hI_C hκ_C hs_ab hr ha har hx
      have hd'_q : d' • QuotientAddGroup.mk' H'' diff = 0 := by
        rw [← map_nsmul, mk'_eq_zero_iff]
        exact star_order_diff_mem hd'Δ hΔ hκd' hno_star₂ T_big I_t C_star s_ab
          hT_order hI_sub hI_card hI_C hκ_C hs_ab hr ha har hx
      have hcard_q : Nat.card Γ₀ • QuotientAddGroup.mk' H'' diff = 0 := by
        have hzero : Nat.card Γ₀ • diff = 0 :=
          addOrderOf_dvd_iff_nsmul_eq_zero.mp (addOrderOf_dvd_natCard diff)
        rw [← map_nsmul, hzero, map_zero]
      rw [← mk'_eq_zero_iff, map_nsmul, ← hgcd]
      exact bezout_nsmul_eq_zero (bezout_nsmul_eq_zero hd_q hd'_q) hcard_q
  rw [hI_C a ha x hx,
    show a + (C_star x : Γ₀) + (s_ab r a : Γ₀) - (s_ab r r : Γ₀) - r =
      (a + (s_ab r a : Γ₀) - (s_ab r r : Γ₀) - r) + (C_star x : Γ₀) by abel, nsmul_add]
  exact H''.add_mem hdiff hκ_star

/-- Edge-color correctness modulo `H'.map wb.Γ.subtype` for the Phase 2 shifted tuple
`C' x := wb.C x + C_star x + s_ab r (wb.C x) - s_ab r r - r` and
`s' := wb.s + s_ab r r + 2 • r`. -/
theorem phase2_c_correct {R₀ Γ₀ : Type*} [Fintype R₀] [DecidableEq R₀] [AddCommGroup Γ₀]
    [Finite Γ₀] {c₀ : TopEdgeLabeling R₀ Γ₀} {Δ' κ : ℕ} (wb : WellBehavedTuple c₀ Δ' κ)
    {H' : AddSubgroup wb.Γ} [DecidableEq (wb.Γ ⧸ H')]
    {X : Finset R₀} (hX_sub : X ⊆ wb.R)
    {d Δ : ℕ} (hd1 : 1 ≤ d) (hdΔ : d ≤ Δ) (hΔ : 2 ≤ Δ) (hκd : κ ∣ d)
    (hno_star : IsEmpty (StarGadget wb.Γ H' X (finderColoring wb H') wb.C d 2))
    (T_big : Finset Γ₀) (I_t : Γ₀ → Finset R₀) (C_star : R₀ → wb.Γ) (s_ab : Γ₀ → Γ₀ → wb.Γ)
    (hI_sub : ∀ t ∈ T_big, I_t t ⊆ X)
    (hI_card : ∀ t ∈ T_big, 2 * Δ ^ 2 ≤ (I_t t).card)
    (hI_C : ∀ t ∈ T_big, ∀ z ∈ I_t t, wb.C z = t)
    (hκ_C : ∀ t ∈ T_big, ∀ z ∈ I_t t, κ • C_star z ∈ H')
    (hs_ab : ∀ t₁ ∈ T_big, ∀ t₂ ∈ T_big, ∀ u ∈ I_t t₁, ∀ v ∈ I_t t₂, ∀ huv : u ≠ v,
      (finderColoring wb H').get u v huv =
        QuotientAddGroup.mk' H' (C_star u + C_star v + s_ab t₁ t₂))
    {r : Γ₀} (hr : r ∈ T_big)
    (hC'_order : ∀ t ∈ T_big, ∀ z ∈ I_t t,
      κ • (wb.C z + (C_star z : Γ₀) + (s_ab r t : Γ₀) - (s_ab r r : Γ₀) - r) ∈
        H'.map wb.Γ.subtype)
    {a b : Γ₀} (ha : a ∈ T_big) (hb : b ∈ T_big)
    {x y : R₀} (hx : x ∈ I_t a) (hy : y ∈ I_t b) (hxy : x ≠ y) :
    let H'' : AddSubgroup Γ₀ := H'.map wb.Γ.subtype
    let C' : R₀ → Γ₀ := fun z ↦
      wb.C z + (C_star z : Γ₀) + (s_ab r (wb.C z) : Γ₀) - (s_ab r r : Γ₀) - r
    let s' : Γ₀ := wb.s + (s_ab r r : Γ₀) + 2 • r
    QuotientAddGroup.mk' H'' (c₀.get x y hxy) = QuotientAddGroup.mk' H'' (s' + C' x + C' y) := by
  let H'' : AddSubgroup Γ₀ := H'.map wb.Γ.subtype
  let c := finderColoring wb H'
  have hs_shift : QuotientAddGroup.mk' H'' (s_ab a b : Γ₀) =
      QuotientAddGroup.mk' H'' ((s_ab r a : Γ₀) + (s_ab r b : Γ₀) - (s_ab r r : Γ₀)) := by
    by_cases har : a = r <;> by_cases hbr : b = r
    · subst har hbr; congr 1; abel
    · subst har; congr 1; abel
    · subst hbr
      have hsab : QuotientAddGroup.mk' H' (s_ab a b) = QuotientAddGroup.mk' H' (s_ab b a) := by
        have heq : QuotientAddGroup.mk' H' (C_star x + C_star y + s_ab a b) =
            QuotientAddGroup.mk' H' (C_star y + C_star x + s_ab b a) := by
          rw [← hs_ab a ha b hb x hx y hy hxy, ← hs_ab b hb a ha y hy x hx hxy.symm,
            EdgeLabeling.get_comm]
        simp only [map_add] at heq
        rw [add_comm (QuotientAddGroup.mk' H' (C_star y))] at heq
        exact add_left_cancel heq
      rw [mk'_map_subtype_eq hsab]; congr 1; abel
    · have hr_ne : (I_t r).Nonempty := Finset.card_pos.mp (by have := hI_card r hr; nlinarith)
      obtain ⟨z₁, hz₁⟩ := hr_ne
      have hle : d - 1 ≤ ((I_t r).erase z₁).card := by
        have h1 : (I_t r).card - 1 ≤ ((I_t r).erase z₁).card := by
          rw [Finset.card_erase_of_mem hz₁]
        have h2 : d + 1 ≤ 2 * Δ ^ 2 := by nlinarith
        have := hI_card r hr; omega
      obtain ⟨Z, hZ_sub, hZ_card⟩ := Finset.exists_subset_card_eq hle
      have hZ_r : Z ⊆ I_t r := hZ_sub.trans (Finset.erase_subset _ _)
      have hz₁Z : z₁ ∉ Z := fun h ↦ Finset.notMem_erase z₁ (I_t r) (hZ_sub h)
      have hxZ : x ∉ Z := fun h ↦ har ((hI_C a ha x hx).symm.trans (hI_C r hr x (hZ_r h)))
      have hyZ : y ∉ Z := fun h ↦ hbr ((hI_C b hb y hy).symm.trans (hI_C r hr y (hZ_r h)))
      let S := insert x Z
      have hS_sub : S ⊆ X := Finset.insert_subset_iff.mpr ⟨hI_sub a ha hx, hZ_r.trans (hI_sub r hr)⟩
      have hS_card : S.card = d := by rw [Finset.card_insert_of_notMem hxZ, hZ_card]; omega
      have hyS : y ∉ S := fun h ↦ (Finset.mem_insert.mp h).elim hxy.symm hyZ
      have hz₁S : z₁ ∉ S := fun h ↦ (Finset.mem_insert.mp h).elim
        (fun heq ↦ har ((hI_C a ha x hx).symm.trans (heq ▸ hI_C r hr z₁ hz₁))) hz₁Z
      have hstar := StarGadget.eq_of_not_nonempty_two (fun h ↦ hno_star.false h.some)
        hS_sub hS_card (hI_sub b hb hy) (hI_sub r hr hz₁) hyS hz₁S
      have hsum_y : starSum c y S = QuotientAddGroup.mk' H'
          (C_star x + ∑ u ∈ Z, C_star u + s_ab a b + (d - 1) • s_ab r b) := by
        rw [starSum_insert c y hxZ, starSum_def, edgeColor_comm c y x,
          edgeColor_of_ne c hxy, hs_ab a ha b hb x hx y hy hxy]
        have hZ : ∑ u ∈ Z, edgeColor c y u = ∑ u ∈ Z, (QuotientAddGroup.mk' H' (C_star u) +
            QuotientAddGroup.mk' H' (C_star y) + QuotientAddGroup.mk' H' (s_ab r b)) :=
          Finset.sum_congr rfl fun u hu ↦ by
            have huy : u ≠ y := fun h ↦ hyZ (h ▸ hu)
            rw [edgeColor_comm c y u, edgeColor_of_ne c huy,
              hs_ab r hr b hb u (hZ_r hu) y hy huy, map_add, map_add]
        rw [hZ, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const,
          Finset.sum_const, hZ_card]
        have hdy : QuotientAddGroup.mk' H' (C_star y) +
            (d - 1) • QuotientAddGroup.mk' H' (C_star y) = 0 := by
          rw [pred_nsmul_mk'_eq_neg_of_dvd hd1 hκd (hκ_C b hb y hy), add_neg_cancel]
        simp only [map_add, map_sum, map_nsmul]
        calc _ = (QuotientAddGroup.mk' H' (C_star y) + (d - 1) • QuotientAddGroup.mk' H'
                (C_star y)) + (QuotientAddGroup.mk' H' (C_star x) + ∑ u ∈ Z, QuotientAddGroup.mk'
                H' (C_star u) + QuotientAddGroup.mk' H' (s_ab a b) +
                (d - 1) • QuotientAddGroup.mk' H' (s_ab r b)) := by abel
          _ = _ := by rw [hdy, zero_add]
      have hsum_z₁ : starSum c z₁ S = QuotientAddGroup.mk' H'
          (C_star x + ∑ u ∈ Z, C_star u + s_ab r a + (d - 1) • s_ab r r) := by
        have hz₁x : z₁ ≠ x := fun h ↦ har ((hI_C a ha x hx).symm.trans (h ▸ hI_C r hr z₁ hz₁))
        rw [starSum_insert c z₁ hxZ, starSum_def, edgeColor_of_ne c hz₁x,
          hs_ab r hr a ha z₁ hz₁ x hx hz₁x]
        have hZ : ∑ u ∈ Z, edgeColor c z₁ u = ∑ u ∈ Z, (QuotientAddGroup.mk' H' (C_star z₁) +
            QuotientAddGroup.mk' H' (C_star u) + QuotientAddGroup.mk' H' (s_ab r r)) :=
          Finset.sum_congr rfl fun u hu ↦ by
            have hz₁u : z₁ ≠ u := fun h ↦ hz₁Z (h ▸ hu)
            rw [edgeColor_of_ne c hz₁u, hs_ab r hr r hr z₁ hz₁ u (hZ_r hu) hz₁u, map_add,
              map_add]
        rw [hZ, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const,
          Finset.sum_const, hZ_card]
        have hdz₁ : QuotientAddGroup.mk' H' (C_star z₁) +
            (d - 1) • QuotientAddGroup.mk' H' (C_star z₁) = 0 := by
          rw [pred_nsmul_mk'_eq_neg_of_dvd hd1 hκd (hκ_C r hr z₁ hz₁), add_neg_cancel]
        simp only [map_add, map_sum, map_nsmul]
        calc _ = (QuotientAddGroup.mk' H' (C_star z₁) + (d - 1) • QuotientAddGroup.mk' H'
                (C_star z₁)) + (QuotientAddGroup.mk' H' (C_star x) + ∑ u ∈ Z, QuotientAddGroup.mk'
                H' (C_star u) + QuotientAddGroup.mk' H' (s_ab r a) +
                (d - 1) • QuotientAddGroup.mk' H' (s_ab r r)) := by abel
          _ = _ := by rw [hdz₁, zero_add]
      have hdb : d • b ∈ wb.Γ := by
        rw [← hI_C b hb y hy]; exact nsmul_mem_of_dvd_of_mem_R wb (hX_sub (hI_sub b hb hy)) hκd
      have hdr : d • r ∈ wb.Γ := by
        rw [← hI_C r hr z₁ hz₁]; exact nsmul_mem_of_dvd_of_mem_R wb (hX_sub (hI_sub r hr hz₁)) hκd
      rw [hsum_y, hsum_z₁, hI_C b hb y hy, hI_C r hr z₁ hz₁,
        projΓ_of_mem wb.Γ H' hdb, projΓ_of_mem wb.Γ H' hdr, ← map_add, ← map_add] at hstar
      have hstar' : QuotientAddGroup.mk' H' (C_star x + ∑ u ∈ Z, C_star u) +
          QuotientAddGroup.mk' H' (s_ab a b + (d - 1) • s_ab r b + ⟨d • b, hdb⟩) =
          QuotientAddGroup.mk' H' (C_star x + ∑ u ∈ Z, C_star u) +
            QuotientAddGroup.mk' H' (s_ab r a + (d - 1) • s_ab r r + ⟨d • r, hdr⟩) := by
        simpa only [map_add, add_assoc] using hstar
      have hlift := mk'_map_subtype_eq (add_left_cancel hstar')
      simp only [AddSubgroup.coe_add, AddSubgroup.coe_nsmul] at hlift
      have hd_C' : QuotientAddGroup.mk' H''
          (d • (wb.C y + (C_star y : Γ₀) + (s_ab r b : Γ₀) - (s_ab r r : Γ₀) - r)) = 0 :=
        nsmul_mk'_eq_zero_of_dvd hκd (hC'_order b hb y hy)
      have hd_j : QuotientAddGroup.mk' H'' (d • (C_star y : Γ₀)) = 0 := by
        apply nsmul_mk'_eq_zero_of_dvd hκd
        rw [← AddSubgroup.coe_nsmul]; exact mem_map_subtype_of_mem (hκ_C b hb y hy)
      have hd_diff : QuotientAddGroup.mk' H''
          (d • b + d • (s_ab r b : Γ₀) - d • (s_ab r r : Γ₀) - d • r) = 0 := by
        rw [hI_C b hb y hy] at hd_C'
        rw [show d • b + d • (s_ab r b : Γ₀) - d • (s_ab r r : Γ₀) - d • r =
            d • (b + (C_star y : Γ₀) + (s_ab r b : Γ₀) - (s_ab r r : Γ₀) - r) -
              d • (C_star y : Γ₀) by simp only [nsmul_sub, nsmul_add]; abel,
          map_sub, hd_C', hd_j, sub_zero]
      have hsplit : ∀ g : Γ₀, (d - 1) • g + g = d • g := fun g ↦ by
        conv_lhs => rhs; rw [← one_nsmul g]
        rw [← add_nsmul, Nat.sub_add_cancel hd1]
      have hdiff_mem : QuotientAddGroup.mk' H''
          ((s_ab a b : Γ₀) - ((s_ab r a : Γ₀) + (s_ab r b : Γ₀) - (s_ab r r : Γ₀))) = 0 := by
        have h1 : QuotientAddGroup.mk' H'' (((s_ab a b : Γ₀) + (d - 1) • (s_ab r b : Γ₀) +
            d • b) - ((s_ab r a : Γ₀) + (d - 1) • (s_ab r r : Γ₀) + d • r)) = 0 := by
          rw [map_sub, hlift, sub_self]
        have hid : (s_ab a b : Γ₀) - ((s_ab r a : Γ₀) + (s_ab r b : Γ₀) - (s_ab r r : Γ₀)) =
            (((s_ab a b : Γ₀) + (d - 1) • (s_ab r b : Γ₀) + d • b) -
              ((s_ab r a : Γ₀) + (d - 1) • (s_ab r r : Γ₀) + d • r)) -
            (d • b + d • (s_ab r b : Γ₀) - d • (s_ab r r : Γ₀) - d • r) := by
          rw [← hsplit (s_ab r b : Γ₀), ← hsplit (s_ab r r : Γ₀)]; abel
        rw [hid, map_sub, h1, hd_diff, sub_zero]
      exact sub_eq_zero.mp (by rwa [map_sub] at hdiff_mem)
  have hc_get : QuotientAddGroup.mk' H'' ((shiftedEdgeColoring wb).get x y hxy : Γ₀) =
      QuotientAddGroup.mk' H'' ((C_star x : Γ₀) + (C_star y : Γ₀) + (s_ab a b : Γ₀)) := by
    have hq : QuotientAddGroup.mk' H' ((shiftedEdgeColoring wb).get x y hxy) =
        QuotientAddGroup.mk' H' (C_star x + C_star y + s_ab a b) := by
      have hfc := hs_ab a ha b hb x hx y hy hxy
      rwa [finderColoring_def, EdgeLabeling.compRight_get] at hfc
    simpa only [AddSubgroup.coe_add] using mk'_map_subtype_eq hq
  dsimp only
  have hc₀ := c₀_get_eq_shiftedEdgeColoring wb (hX_sub (hI_sub a ha hx))
    (hX_sub (hI_sub b hb hy)) hxy
  rw [hc₀]
  simp only [map_add, map_sub]
  rw [hc_get]
  simp only [map_add, hs_shift, map_sub, hI_C a ha x hx, hI_C b hb y hy, two_nsmul]
  abel

/-! ### 4. Main Phase 2 Theorem (`\label{phase_2}`) -/

/-- Main Phase 2 realization theorem: whenever `Embedding-Algorithm` reaches a Phase 2
iteration (`st.inPhase1Eff = false`) with a nontrivial quotient `1 < |wb.Γ / st.H'|` and
a partial `FinderRun` without a nontrivial coset in `evalSet`, every remaining blueprint pair
`pair ∈ stF.K` admits a `BlueprintRealization` at multiplicity `st.effLam = 2`. -/
theorem nonempty_blueprintRealization_phase2
    {V R₀ Γ₀ : Type*} {G : SimpleGraph V} [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    [Fintype R₀] [DecidableEq R₀] [AddCommGroup Γ₀] [Finite Γ₀] [DecidableEq Γ₀]
    {c₀ : SimpleGraph.TopEdgeLabeling R₀ Γ₀} {Δ κ : ℕ}
    (wb : WellBehavedTuple c₀ Δ κ)
    (hwb_min : ∀ wb' : WellBehavedTuple c₀ Δ κ, wb.size ≤ wb'.size)
    (hΔ : 2 ≤ Δ) (hn : 200 * Δ ^ 9 ≤ Nat.card Γ₀) (hκ : 1 ≤ κ) (hκ_le : κ ≤ Δ)
    (hR₀ : vertexThreshold Δ * Nat.card Γ₀ ≤ Fintype.card R₀)
    {P0 : Finpartition (Finset.univ : Finset V)} {K₀ : Finset (BlueprintPair G)}
    {hK_pw : (K₀ : Set (BlueprintPair G)).Pairwise BlueprintPair.NonOverlapping}
    {hP0_disj : ∀ p ∈ K₀, ∀ q ∈ K₀, ∀ u ∈ p.vertices, ∀ v ∈ q.vertices, u ≠ v →
      Disjoint (P0.part u) (P0.part v)}
    (hdeg : ∀ p ∈ K₀, p.type₁ ≤ Δ ∧ p.type₂ ≤ Δ ∧
      Nat.gcd (Nat.gcd p.type₁ p.type₂) (Nat.card Γ₀) = κ)
    (hP0_κ : ∀ p ∈ K₀, ∀ u ∈ p.zeta, #(P0.part u) ≤ κ ∧ Disjoint (P0.part u \ {u}) p.vertices)
    (hT_mul : wb.T.card * wb.size ≤ Nat.card Γ₀)
    (h0max : wb.R.Nonempty → ∀ t ∈ wb.T,
      (wb.R.filter fun x ↦ wb.C x = t).card ≤ (wb.R.filter fun x ↦ wb.C x = 0).card)
    {st : AlgoPhaseState wb P0 K₀ Δ} (run : AlgoRun wb P0 K₀ Δ hK_pw hP0_disj st)
    (heff : st.inPhase1Eff = false) (hm : 1 < Nat.card (wb.Γ ⧸ st.H'))
    [DecidableEq (wb.Γ ⧸ st.H')] {stF : FinderState wb P0 st.effPool st.K}
    (f_run : FinderRun wb P0 st.H' st.effPool st.K st.effLam Δ
      (st.K_pairwise hK_pw) (st.K_P0_disjoint hP0_disj) stF)
    (hno_coset : ¬ HasNontrivialCoset (evalSet wb.Γ st.H' (finderColoring wb st.H') wb.C stF.F))
    {pair : BlueprintPair G} (hpair : pair ∈ stF.K) :
    Nonempty (BlueprintRealization wb.Γ st.H' stF.R (finderColoring wb st.H') wb.C pair P0
      st.effLam) := by
  classical
  by_contra hno_br
  rw [not_nonempty_iff] at hno_br
  have hlam : st.effLam = 2 := st.effLam_of_not_inPhase1Eff heff
  rw [hlam] at hno_br
  have hlarge : HasLargeColorClasses wb.C Δ stF.R := by
    by_cases hused : stF.usedPairs.Nonempty
    · exact f_run.hasLargeColorClasses_of_nonempty hused
    · rw [f_run.eq_init_of_not_usedPairs_nonempty hused, FinderState.init_R]
      exact run.hasLargeColorClasses_effPool_of_not_inPhase1Eff heff
  rw [hasLargeColorClasses_iff] at hlarge
  have hpK₀ : pair ∈ K₀ := sdiff_subset (st.K_eq ▸ (sdiff_subset (stF.K_eq ▸ hpair)))
  obtain ⟨hd_le, hd'_le, hgcd⟩ := hdeg pair hpK₀
  set d := pair.type₁; set d' := pair.type₂; set c := finderColoring wb st.H'
  have hclasses : ∀ v ∈ stF.R, 2 * Δ * (2 - 2 + Δ) ≤ (stF.R.filter fun w ↦ wb.C w = wb.C v).card :=
    fun v hv ↦ (by ring : 2 * Δ * (2 - 2 + Δ) = 2 * Δ ^ 2).symm ▸
      hlarge (wb.C v) ⟨v, Finset.mem_filter.mpr ⟨hv, rfl⟩⟩
  obtain ⟨hno_star₁, hno_star₂, hno_gad⟩ := no_gadgets_of_no_blueprintRealization
    wb.Γ st.H' stF.R c wb.C pair P0 hΔ (le_refl 2) hd_le hd'_le hκ hκ_le
    (fun u hu ↦ (hP0_κ pair hpK₀ u hu).1) (fun u hu ↦ (hP0_κ pair hpK₀ u hu).2)
    hclasses hno_br
  let X_t : Γ₀ → Finset R₀ := fun t ↦ stF.R.filter fun x ↦ wb.C x = t
  have hex : ∀ t : Γ₀, ∃ (It : Finset R₀) (Ct : R₀ → wb.Γ) (st_shift : wb.Γ),
      It ⊆ X_t t ∧ (X_t t).card - (d + d') - 2 ≤ It.card ∧
      (∀ x ∈ It, κ • Ct x ∈ st.H') ∧
      (2 ≤ It.card → ∀ x ∈ It, ∀ y ∈ It, ∀ hxy : x ≠ y,
        c.get x y hxy = QuotientAddGroup.mk' st.H' (st_shift + Ct x + Ct y)) := by
    intro t
    have hX_sub : X_t t ⊆ stF.R := Finset.filter_subset _ _
    obtain ⟨It, St, _, Ct, hIt_sub, _, hIt_card, _, _, _, hκ_Ct, hSt_card, hSt_ne, hget⟩ :=
      exists_phase_coloring_of_no_gadgets wb.Γ st.H' (X_t t) c wb.C
        pair.commonCard_add_one_le_type₁ pair.commonCard_add_one_le_type₂ (le_refl 2) hgcd
        ⟨t, fun x hx ↦ (Finset.mem_filter.mp hx).2⟩
        (isEmpty_starGadget_mono hX_sub hno_star₁)
        (isEmpty_starGadget_mono hX_sub hno_star₂) (isEmpty_gadget_mono hX_sub hno_gad)
    simp only [show (2 : ℕ) - 1 = 1 by rfl, one_pow, Nat.div_one, mul_one] at hIt_card hSt_card
    refine ⟨It, Ct, (if h : St.Nonempty then h.choose else 0), hIt_sub, hIt_card, hκ_Ct,
      fun h2 x hx y hy hxy ↦ ?_⟩
    have hne : St.Nonempty := hSt_ne h2
    obtain ⟨s, hs, hcs⟩ := hget x hx y hy hxy
    have hseq : s = if h : St.Nonempty then h.choose else 0 := by
      simp only [hne, ↓reduceDIte]
      exact Finset.card_le_one.mp hSt_card s hs hne.choose hne.choose_spec
    exact hseq ▸ hcs
  let I_t : Γ₀ → Finset R₀ := fun t ↦ (hex t).choose
  let C_star_fn : Γ₀ → R₀ → wb.Γ := fun t ↦ (hex t).choose_spec.choose
  let s_fn : Γ₀ → wb.Γ := fun t ↦ (hex t).choose_spec.choose_spec.choose
  have hIt_sub : ∀ t, I_t t ⊆ X_t t := fun t ↦ (hex t).choose_spec.choose_spec.choose_spec.1
  have hIt_card : ∀ t, (X_t t).card - (d + d') - 2 ≤ (I_t t).card :=
    fun t ↦ (hex t).choose_spec.choose_spec.choose_spec.2.1
  have hIt_κ : ∀ t, ∀ x ∈ I_t t, κ • C_star_fn t x ∈ st.H' :=
    fun t ↦ (hex t).choose_spec.choose_spec.choose_spec.2.2.1
  have hIt_get : ∀ t, 2 ≤ (I_t t).card → ∀ x ∈ I_t t, ∀ y ∈ I_t t, ∀ hxy : x ≠ y,
      c.get x y hxy = QuotientAddGroup.mk' st.H' (s_fn t + C_star_fn t x + C_star_fn t y) :=
    fun t ↦ (hex t).choose_spec.choose_spec.choose_spec.2.2.2
  let T_big : Finset Γ₀ := wb.T.filter fun t ↦ 2 * Δ ^ 2 ≤ (I_t t).card
  let I : Finset R₀ := T_big.biUnion I_t
  have hR_sub : stF.R ⊆ wb.R := stF.R_sub.trans st.effPool_subset_wb_R
  have hI_disj : (T_big : Set Γ₀).PairwiseDisjoint I_t := fun t₁ _ t₂ _ hne ↦
    Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦ hne
      ((Finset.mem_filter.mp (hIt_sub t₁ hx₁)).2.symm.trans
        (Finset.mem_filter.mp (hIt_sub t₂ hx₂)).2)
  have hR_le_I : stF.R.card ≤ I.card + 4 * Δ ^ 2 * wb.T.card := by
    have hsum_R : stF.R.card = ∑ t ∈ wb.T, (X_t t).card :=
      Finset.card_eq_sum_card_fiberwise fun x hx ↦ wb.C_mem x (hR_sub hx)
    have hterm : ∀ t ∈ wb.T,
        (X_t t).card ≤ (if t ∈ T_big then (I_t t).card else 0) + 4 * Δ ^ 2 := fun t ht ↦ by
      have hdd' : d + d' + 2 ≤ 2 * Δ ^ 2 := by nlinarith
      have hX_le : (X_t t).card ≤ (I_t t).card + 2 * Δ ^ 2 := by have := hIt_card t; omega
      split_ifs with htbig
      · omega
      · have : (I_t t).card < 2 * Δ ^ 2 := by
          by_contra! hge; exact htbig (Finset.mem_filter.mpr ⟨ht, hge⟩)
        omega
    have hflt : wb.T.filter (· ∈ T_big) = T_big := by ext t; simp [T_big]
    have hsum_if : (∑ t ∈ wb.T, if t ∈ T_big then (I_t t).card else 0) = I.card := by
      rw [← Finset.sum_filter, hflt, Finset.card_biUnion hI_disj]
    calc stF.R.card = ∑ t ∈ wb.T, (X_t t).card := hsum_R
      _ ≤ ∑ t ∈ wb.T, ((if t ∈ T_big then (I_t t).card else 0) + 4 * Δ ^ 2) :=
          Finset.sum_le_sum hterm
      _ = I.card + 4 * Δ ^ 2 * wb.T.card := by
          rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, hsum_if, mul_comm wb.T.card]
  rw [vertexThreshold_def] at hR₀
  have h8R := run.eight_mul_sq_card_le_finder_R hR₀ hΔ hn hκ hκ_le
    (fun p hp ↦ ⟨(hdeg p hp).1, (hdeg p hp).2.1⟩) (fun p hp u hu ↦ (hP0_κ p hp u hu).1)
    hT_mul h0max hm f_run hno_coset
  have h4I : 4 * Δ ^ 2 * Nat.card Γ₀ ≤ I.card := by
    have : 4 * Δ ^ 2 * wb.T.card ≤ 4 * Δ ^ 2 * Nat.card Γ₀ :=
      Nat.mul_le_mul_left _ wb.card_T_le_natCard
    linarith
  have hI_ne : I.Nonempty := Finset.card_pos.mp
    (lt_of_lt_of_le (Nat.mul_pos (by positivity) Nat.card_pos) h4I)
  obtain ⟨r, hr, _⟩ := Finset.mem_biUnion.mp hI_ne.choose_spec
  let C_star : R₀ → wb.Γ := fun x ↦ C_star_fn (wb.C x) x
  have hI_sub_R : ∀ a ∈ T_big, I_t a ⊆ stF.R :=
    fun a _ ↦ (hIt_sub a).trans (Finset.filter_subset _ _)
  have hI_C : ∀ a ∈ T_big, ∀ x ∈ I_t a, wb.C x = a :=
    fun a _ x hx ↦ (Finset.mem_filter.mp (hIt_sub a hx)).2
  have hI_card_big : ∀ a ∈ T_big, 2 * Δ ^ 2 ≤ (I_t a).card :=
    fun a ha ↦ (Finset.mem_filter.mp ha).2
  have hκ_C : ∀ a ∈ T_big, ∀ x ∈ I_t a, κ • C_star x ∈ st.H' := fun a ha x hx ↦ by
    dsimp only [C_star]; rw [hI_C a ha x hx]; exact hIt_κ a x hx
  have hwithin : ∀ a ∈ T_big, ∀ x ∈ I_t a, ∀ y ∈ I_t a, ∀ hxy : x ≠ y,
      c.get x y hxy = QuotientAddGroup.mk' st.H' (s_fn a + C_star x + C_star y) := by
    intro a ha x hx y hy hxy
    have h2 : 2 ≤ (I_t a).card := (by nlinarith : 2 ≤ 2 * Δ ^ 2).trans (hI_card_big a ha)
    dsimp only [C_star]; rw [hI_C a ha x hx, hI_C a ha y hy]
    exact hIt_get a h2 x hx y hy hxy
  have hκd : κ ∣ d := (hgcd ▸ Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_left d d')
  obtain ⟨s_ab, _, hs_ab⟩ := phase2_cross_shift pair.one_le_type₁ hd_le hΔ hκd hno_star₁
    T_big I_t C_star s_fn hI_sub_R hI_card_big hI_C hκ_C hwithin
  let H'' : AddSubgroup Γ₀ := st.H'.map wb.Γ.subtype
  let C' : R₀ → Γ₀ := fun z ↦
    wb.C z + (C_star z : Γ₀) + (s_ab r (wb.C z) : Γ₀) - (s_ab r r : Γ₀) - r
  let s' : Γ₀ := wb.s + (s_ab r r : Γ₀) + 2 • r
  have hT_order : ∀ t ∈ T_big, κ • t ∈ wb.Γ :=
    fun t ht ↦ wb.T_order t (Finset.filter_subset _ _ ht)
  have hC'_order : ∀ t ∈ T_big, ∀ z ∈ I_t t,
      κ • (wb.C z + (C_star z : Γ₀) + (s_ab r t : Γ₀) - (s_ab r r : Γ₀) - r) ∈ H'' :=
    fun t ht z hz ↦ phase2_order_bound hd_le hd'_le hΔ hgcd hno_star₁ hno_star₂ T_big I_t
      C_star s_ab hT_order hI_sub_R hI_card_big hI_C hκ_C hs_ab hr ht hz
  have hc_corr : ∀ x ∈ I, ∀ y ∈ I, ∀ hxy : x ≠ y,
      QuotientAddGroup.mk' H'' (c₀.get x y hxy) = QuotientAddGroup.mk' H'' (s' + C' x + C' y) := by
    intro x hx y hy hxy
    obtain ⟨a, ha, hxa⟩ := Finset.mem_biUnion.mp hx
    obtain ⟨b, hb, hyb⟩ := Finset.mem_biUnion.mp hy
    exact phase2_c_correct wb hR_sub pair.one_le_type₁ hd_le hΔ hκd hno_star₁ T_big I_t C_star
      s_ab hI_sub_R hI_card_big hI_C hκ_C hs_ab hr hC'_order ha hb hxa hyb hxy
  have hcard_H'' : Nat.card H'' = Nat.card st.H' :=
    Nat.card_congr
      (AddSubgroup.equivMapOfInjective st.H' wb.Γ.subtype Subtype.val_injective).symm.toEquiv
  have hmul_idx : Nat.card st.H' * Nat.card (wb.Γ ⧸ st.H') = wb.size := by
    rw [WellBehavedTuple.size_def, ← AddSubgroup.index_eq_card, AddSubgroup.card_mul_index]
  have h2_le : 2 * Nat.card H'' ≤ wb.size := by
    rw [hcard_H'', ← hmul_idx, mul_comm (Nat.card st.H')]
    exact Nat.mul_le_mul_right _ hm
  have hI_R_sub : wb.R.card ≤ I.card + 7 * Δ ^ 3 * wb.size + 6 * Δ ^ 2 * wb.T.card := by
    have hph2 := run.phase2_card_finder_R_sub_le hΔ hκ hκ_le hn
      (fun p hp ↦ ⟨(hdeg p hp).1, (hdeg p hp).2.1⟩) (fun p hp u hu ↦ (hP0_κ p hp u hu).1)
      heff hm f_run hno_coset
    have h6eq : 4 * Δ ^ 2 * wb.T.card + 2 * Δ ^ 2 * wb.T.card = 6 * Δ ^ 2 * wb.T.card := by ring
    omega
  have hR_size_wb'' : let n := Nat.card Γ₀
      if (n : ℝ) ≤ (alpha Δ : ℝ) * (Nat.card H'' : ℝ) then
        (Fintype.card R₀ : ℝ) - 14 * (Δ : ℝ) ^ 3 * ((n : ℝ) - (Nat.card H'' : ℝ)) -
          6 * (Δ : ℝ) ^ 2 * ((n : ℝ) / (Nat.card H'' : ℝ)) ≤ (I.card : ℝ)
      else
        (Fintype.card R₀ : ℝ) / ((alpha Δ : ℝ) * (beta Δ : ℝ) ^ (2 * Δ)) -
          14 * (Δ : ℝ) ^ 3 * ((n : ℝ) - (Nat.card H'' : ℝ)) -
          6 * (Δ : ℝ) ^ 2 * ((n : ℝ) / (Nat.card H'' : ℝ)) ≤ (I.card : ℝ) := by
    dsimp only
    have hσ_pos : (0 : ℝ) < (wb.size : ℝ) := by exact_mod_cast wb.size_pos
    have hh_pos : (0 : ℝ) < (Nat.card H'' : ℝ) := by exact_mod_cast Nat.card_pos (α := H'')
    have h2h_r : 2 * (Nat.card H'' : ℝ) ≤ (wb.size : ℝ) := by exact_mod_cast h2_le
    have hdiv_le : (Nat.card Γ₀ : ℝ) / (wb.size : ℝ) ≤
        (Nat.card Γ₀ : ℝ) / (2 * (Nat.card H'' : ℝ)) :=
      div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity) h2h_r
    have hdiv_mul : 12 * (Δ : ℝ) ^ 2 * ((Nat.card Γ₀ : ℝ) / (wb.size : ℝ)) ≤
        6 * (Δ : ℝ) ^ 2 * ((Nat.card Γ₀ : ℝ) / (Nat.card H'' : ℝ)) := by
      have heq : 12 * (Δ : ℝ) ^ 2 * ((Nat.card Γ₀ : ℝ) / (2 * (Nat.card H'' : ℝ))) =
          6 * (Δ : ℝ) ^ 2 * ((Nat.card Γ₀ : ℝ) / (Nat.card H'' : ℝ)) := by ring
      linarith [mul_le_mul_of_nonneg_left hdiv_le (by positivity : (0 : ℝ) ≤ 12 * (Δ : ℝ) ^ 2)]
    have hT_div : (wb.T.card : ℝ) ≤ (Nat.card Γ₀ : ℝ) / (wb.size : ℝ) :=
      (le_div_iff₀ hσ_pos).mpr (by exact_mod_cast hT_mul)
    have hT_mul_r : 6 * (Δ : ℝ) ^ 2 * (wb.T.card : ℝ) ≤
        6 * (Δ : ℝ) ^ 2 * ((Nat.card Γ₀ : ℝ) / (wb.size : ℝ)) :=
      mul_le_mul_of_nonneg_left hT_div (by positivity)
    have hI_cast : (wb.R.card : ℝ) ≤ (I.card : ℝ) + 7 * (Δ : ℝ) ^ 3 * (wb.size : ℝ) +
        6 * (Δ : ℝ) ^ 2 * (wb.T.card : ℝ) := by exact_mod_cast hI_R_sub
    have h14_le : 14 * (Δ : ℝ) ^ 3 * (Nat.card H'' : ℝ) ≤ 7 * (Δ : ℝ) ^ 3 * (wb.size : ℝ) := by
      nlinarith [show (0 : ℝ) ≤ (Δ : ℝ) ^ 3 by positivity]
    split_ifs with hbranch
    · have hwb_le : Nat.card Γ₀ ≤ alpha Δ * wb.size := by
        have h1 : (Nat.card H'' : ℝ) ≤ (wb.size : ℝ) := by
          exact_mod_cast (by omega : Nat.card H'' ≤ wb.size)
        exact_mod_cast (by nlinarith [show (0 : ℝ) ≤ (alpha Δ : ℝ) by positivity] :
          (Nat.card Γ₀ : ℝ) ≤ (alpha Δ : ℝ) * (wb.size : ℝ))
      have hwb_R := wb.card_R_ge_of_le_alpha_mul hwb_le
      linarith
    · have hwb_R := wb.card_R_ge_div (by omega : 1 ≤ Δ)
      linarith
  let wb'' : WellBehavedTuple c₀ Δ κ :=
    { R := I, Γ := H'', T := I.image C', C := C', s := s'
      C_mem := fun z hz ↦ Finset.mem_image_of_mem C' hz
      c_correct := hc_corr
      T_order := fun t ht ↦ by
        obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp ht
        obtain ⟨a, ha, hza⟩ := Finset.mem_biUnion.mp hz
        have h1 := hC'_order a ha z hza
        dsimp only [C', H'']
        rw [hI_C a ha z hza] at h1
        rw [hI_C a ha z hza]
        exact h1
      R_size := hR_size_wb'' }
  have hmin := hwb_min wb''
  simp only [WellBehavedTuple.size_def] at hmin h2_le
  change Nat.card wb.Γ ≤ Nat.card H'' at hmin
  have hpos_H'' : 0 < Nat.card H'' := Nat.card_pos
  omega

end Papers.arxiv_2512_17790

end
