module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leroy Chew, Tomáš Peitl, "Better Extension
   Variables in DQBF via Independence", arXiv:2505.20069, https://arxiv.org/abs/2505.20069.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_20069.DRRSElim
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Repaired Lemma 8 and Full-Prefix `D^{rrs}` Simulation (Section 4.3)

This module proves the repaired **Lemma 8** (`mainlncs.tex:1556–1605`) and iterates it across all
universal variables of an active universal set:
- **Repaired Lemma 8 (`lem_drrs_sim`)**: combines Phase 1 (`drrs_elim_group3`) with two
  applications of `drrs_elim_one_side` (for `u` and `¬u`) to remove `u` from `D_x` for all
  `x ∈ S` with `(u, x) ∉ D^{rrs}` while replacing dependent variables `(u, x) ∈ D^{rrs}` with
  fresh copies preserving `D_x`.
- **`lem_drrs_prefix_sim`**: iterates `lem_drrs_sim` across all universal variables to simulate
  an entire `D^{rrs}` prefix reduction in `O(M^6)` steps and `O(M^2)` max formula size.

## Main results

- `Papers.arxiv_2505_20069.lem_drrs_sim`: **Repaired Lemma 8 (`mainlncs.tex:1556`)**.
- `Papers.arxiv_2505_20069.lem_drrs_prefix_sim`: full-prefix `D^{rrs}` simulation.
-/

public section

namespace Papers.arxiv_2505_20069

open Cslib.Logic.PL

variable {V : Type*}

/-! ### 1. Repaired Lemma 8 (`lem_drrs_sim`) and Full-Prefix `D^{rrs}` Simulation -/

/-- `cnfSize` is invariant under `List.map (substClauseVars f)`. -/
private theorem cnfSize_map_substClauseVars (f : ℕ → ℕ) (φ : CNF ℕ) :
    cnfSize (φ.map (substClauseVars f)) = cnfSize φ := by
  induction φ with
  | nil => rfl
  | cons C rest ih =>
    simp only [List.map_cons, cnfSize_eq_sum, List.sum_cons, substClauseVars_length] at ih ⊢
    omega

/-- **Repaired Lemma 8 (`mainlncs.tex:1556–1605`, active-set form)**: for any DQBF `(pfx1, φ)`,
active existential subset `Eact ⊆ pfx1.existVars`, dependency bound `Ubound`, and universal
variable `u ∈ pfx1.univVars`, `IndExtFrege + ∀red` extends `pfx1` to `pfx2` (preserving
`univVars`) and constructs an injection `f` on `Eact` (fixing `pfx1.univVars` and `Eact \ S`) such
that `pfx2.deps (f x)` equals `pfx1.deps x` when `(u, x) ∈ D^{rrs}` and `pfx1.deps x \ {u}`
otherwise, deriving all substituted clauses of `φ` in `O(M^5)` steps and `O(M^2)` max formula
size. -/
theorem lem_drrs_sim :
    ∃ k B : ℕ, ∀ {pfx0 pfx1 : DQBFPrefix ℕ} {φ₀ L₁ : List (Proposition ℕ)}
      {φ : CNF ℕ} {u : ℕ} (Eact : Finset ℕ) (Ubound : ℕ),
      VarsInPrefix pfx0 φ₀ →
      VarsInPrefix pfx1 L₁ →
      pfx0.Extends pfx1 →
      Eact ⊆ pfx1.existVars →
      (∀ x ∈ Eact, (pfx1.deps x).card ≤ Ubound) →
      u ∈ pfx1.univVars →
      (∀ D ∈ φ, clauseToProp D ∈ L₁) →
      (∀ D ∈ φ, ∀ r ∈ D, r.1 ∈ pfx1.allVars) →
      (∀ D ∈ φ, ∀ r ∈ D, r.1 ∈ pfx1.existVars → r.1 ∈ Eact) →
      let S := depExistVarsIn pfx1 Eact u
      let M := cnfSize φ + Eact.card + Ubound + 1
      ∃ (pfx2 : DQBFPrefix ℕ) (L₂ : List (Proposition ℕ)) (f : ℕ → ℕ),
        IndExtGrows pfx0 φ₀ pfx1 L₁ pfx2 L₂ (k * M ^ 5) (B * M ^ 2) ∧
        pfx2.univVars = pfx1.univVars ∧
        (∀ v ∈ pfx1.univVars ∪ (Eact \ S), f v = v) ∧
        (∀ x ∈ Eact, f x ∈ pfx2.existVars ∧
          pfx2.deps (f x) =
            if drrsRelIn pfx1 Eact φ u x then pfx1.deps x else pfx1.deps x \ {u}) ∧
        (∀ x ∈ Eact, ∀ y ∈ Eact, f x = f y → x = y) ∧
        ∀ D ∈ φ, clauseToProp (substClauseVars f D) ∈ L₂ := by
  obtain ⟨kG3, BG3, hG3⟩ := drrs_elim_group3
  obtain ⟨kOS, BOS, hOS⟩ := drrs_elim_one_side
  refine ⟨kG3 + 2 * kOS + 4, BG3 + 2 * BOS + 4,
    fun {pfx0 pfx1 φ₀ L₁ φ u} Eact Ubound hφ₀ hL₁ hext0 hEact hUbound huU hφL hφV hφE => ?_⟩
  intro S M
  have hM1 : 1 ≤ M := by omega
  have hM2 : M ≤ M ^ 2 := by rw [sq]; exact Nat.le_mul_of_pos_right M hM1
  have hM3 : M ^ 2 ≤ M ^ 3 := by rw [pow_succ]; exact Nat.le_mul_of_pos_right (M ^ 2) hM1
  have hM4 : M ^ 3 ≤ M ^ 4 := by rw [pow_succ]; exact Nat.le_mul_of_pos_right (M ^ 3) hM1
  have hM5 : M ^ 4 ≤ M ^ 5 := by rw [pow_succ]; exact Nat.le_mul_of_pos_right (M ^ 4) hM1
  set G3p := drrsGroup3Pos pfx1 Eact φ u
  set G3n := drrsGroup3Neg pfx1 Eact φ u
  set G3 := G3p ∪ G3n
  set Lu := drrsLitSet φ S (u, true)
  set Lnu := drrsLitSet φ S (u, false)
  have hS_sub_E : S ⊆ Eact := Finset.filter_subset _ _
  have hG3_sub_S : G3 ⊆ S := Finset.union_subset (Finset.filter_subset _ _)
    (Finset.filter_subset _ _)
  -- Phase 1: eliminate `G3 = G3p ∪ G3n`.
  obtain ⟨pfxA, LA, pv1, hg1, hUA, hpv1_info, hpv1_inj, hφ1_in⟩ :=
    hG3 (pfx0 := pfx0) (pfx1 := pfx1) (φ₀ := φ₀) (L₁ := L₁) (φ := φ) (u := u)
      Eact Ubound hφ₀ hL₁ hext0 hEact huU hφL hφV hφE
  let f1 : ℕ → ℕ := fun v => if v ∈ G3 then pv1 v else v
  let φ1 : CNF ℕ := φ.map (substClauseVars f1)
  let E1 : Finset ℕ := Eact.image f1
  have hE1_card : E1.card ≤ Eact.card := Finset.card_image_le
  have hf1_info : ∀ x ∈ Eact, f1 x ∈ pfxA.existVars ∧
      pfxA.deps (f1 x) = if x ∈ G3 then pfx1.deps x \ {u} else pfx1.deps x := by
    intro x hx
    by_cases hxG : x ∈ G3
    · simp only [f1, hxG, ↓reduceIte]; exact ⟨(hpv1_info x hxG).2.1, (hpv1_info x hxG).2.2⟩
    · simp only [f1, hxG, ↓reduceIte]; exact ⟨hg1.1.2.1 (hEact hx), hg1.1.2.2 x (hEact hx)⟩
  have hf1_inj : ∀ x ∈ Eact, ∀ y ∈ Eact, f1 x = f1 y → x = y := by
    intro x hx y hy hEq
    by_cases hxG : x ∈ G3 <;> by_cases hyG : y ∈ G3
    · simp only [f1, hxG, hyG, ↓reduceIte] at hEq; exact hpv1_inj x hxG y hyG hEq
    · simp only [f1, hxG, hyG, ↓reduceIte] at hEq
      exact absurd (hEq ▸ Finset.mem_union_right _ (hEact hy)) (hpv1_info x hxG).1
    · simp only [f1, hxG, hyG, ↓reduceIte] at hEq
      exact absurd (hEq.symm ▸ Finset.mem_union_right _ (hEact hx)) (hpv1_info y hyG).1
    · simp only [f1, hxG, hyG, ↓reduceIte] at hEq; exact hEq
  have hf1_fix : ∀ v ∈ pfx1.univVars ∪ (Eact \ S), f1 v = v := by
    intro v hv
    have hvG : v ∉ G3 := by
      rcases Finset.mem_union.1 hv with hU | hES
      · exact fun h => Finset.disjoint_left.1 pfx1.disjoint hU (hEact (hS_sub_E (hG3_sub_S h)))
      · exact fun h => (Finset.mem_sdiff.1 hES).2 (hG3_sub_S h)
    simp [f1, hvG]
  have hE1_sub : E1 ⊆ pfxA.existVars := fun w hw => by
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hw; exact (hf1_info x hx).1
  have hUbound1 : ∀ w ∈ E1, (pfxA.deps w).card ≤ Ubound := fun w hw => by
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hw
    rw [(hf1_info x hx).2]
    split_ifs
    · exact (Finset.card_le_card Finset.sdiff_subset).trans (hUbound x hx)
    · exact hUbound x hx
  have hS1_eq : depExistVarsIn pfxA E1 u = S \ G3 := by
    ext w
    simp only [depExistVarsIn_eq_filter, E1, Finset.mem_filter, Finset.mem_image, Finset.mem_sdiff]
    constructor
    · rintro ⟨⟨x, hxE, rfl⟩, huw⟩
      rw [(hf1_info x hxE).2] at huw
      by_cases hxG : x ∈ G3
      · simp only [hxG, ↓reduceIte, Finset.mem_sdiff, Finset.mem_singleton] at huw
        exact False.elim (huw.2 trivial)
      · simp only [hxG, ↓reduceIte] at huw
        have hfx : f1 x = x := by simp [f1, hxG]
        rw [hfx]
        exact ⟨Finset.mem_filter.2 ⟨hxE, huw⟩, hxG⟩
    · rintro ⟨hwS, hwG⟩
      have hwE : w ∈ Eact := hS_sub_E hwS
      refine ⟨⟨w, hwE, by simp [f1, hwG]⟩, ?_⟩
      have := (hf1_info w hwE).2
      simp only [f1, hwG, ↓reduceIte] at this
      rw [this]; exact (Finset.mem_filter.1 hwS).2
  have hφ1_V : ∀ D ∈ φ1, ∀ r ∈ D, r.1 ∈ pfxA.allVars := fun D hD r hr => by
    obtain ⟨K, hK, rfl⟩ := List.mem_map.1 hD
    obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hr
    rcases Finset.mem_union.1 (hφV K hK l hl) with hU | hE
    · rw [hf1_fix l.1 (Finset.mem_union_left _ hU)]
      exact Finset.mem_union_left _ (hUA.symm ▸ hU)
    · exact Finset.mem_union_right _ (hf1_info l.1 (hφE K hK l hl hE)).1
  have hφ1_E : ∀ D ∈ φ1, ∀ r ∈ D, r.1 ∈ pfxA.existVars → r.1 ∈ E1 := fun D hD r hr hrE => by
    obtain ⟨K, hK, rfl⟩ := List.mem_map.1 hD
    obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hr
    rcases Finset.mem_union.1 (hφV K hK l hl) with hU | hE
    · rw [hf1_fix l.1 (Finset.mem_union_left _ hU)] at hrE
      exact absurd (hUA.symm ▸ hU) (Finset.disjoint_right.1 pfxA.disjoint hrE)
    · exact Finset.mem_image.2 ⟨l.1, hφE K hK l hl hE, rfl⟩
  -- Phase 2: eliminate `G4u` using `ul = (u, true)`.
  let G4u : Finset ℕ := (S \ G3).filter (fun x => (x, true) ∉ Lnu ∧ (x, false) ∉ Lnu)
  have hG4u_sub : G4u ⊆ depExistVarsIn pfxA E1 u := by
    rw [hS1_eq]; exact Finset.filter_subset _ _
  have hG4u_not : ∀ x ∈ G4u,
      (x, true) ∉ drrsLitSet φ1 (depExistVarsIn pfxA E1 u) (u, false) ∧
      (x, false) ∉ drrsLitSet φ1 (depExistVarsIn pfxA E1 u) (u, false) := by
    intro x hx
    have hpb := drrsLitSet_map_pullback (φ := φ) (S₀ := S) (S₁ := depExistVarsIn pfxA E1 u)
      (ul := (u, false)) (f := f1)
      (fun D hD l hl hEq => by
        rcases Finset.mem_union.1 (hφV D hD l hl) with hU | hE
        · rwa [hf1_fix l.1 (Finset.mem_union_left _ hU)] at hEq
        · exact absurd (hEq ▸ (hf1_info l.1 (hφE D hD l hl hE)).1)
            (Finset.disjoint_left.1 pfxA.disjoint (hUA.symm ▸ huU)))
      (fun D hD l hl hS1 => by
        rw [hS1_eq] at hS1
        have hlG : l.1 ∉ G3 := fun h => by
          simp only [f1, h, ↓reduceIte] at hS1
          exact absurd (Finset.mem_union_right _ (hEact (hS_sub_E (Finset.mem_sdiff.1 hS1).1)))
            (hpv1_info l.1 h).1
        simp only [f1, hlG, ↓reduceIte] at hS1
        exact (Finset.mem_sdiff.1 hS1).1)
      (fun y hy D hD l hl hEq => by
        have hlE : l.1 ∈ Eact := by
          rcases Finset.mem_union.1 (hφV D hD l hl) with hU | hE
          · rw [hf1_fix l.1 (Finset.mem_union_left _ hU)] at hEq
            exact absurd (hEq.symm ▸ (hf1_info y (hS_sub_E hy)).1)
              (Finset.disjoint_left.1 pfxA.disjoint (hUA.symm ▸ hU))
          · exact hφE D hD l hl hE
        exact hf1_inj l.1 hlE y (hS_sub_E hy) hEq)
    have hx_notG3 : x ∉ G3 := (Finset.mem_sdiff.1 (Finset.mem_filter.1 hx).1).2
    have hfx_eq : f1 x = x := by simp [f1, hx_notG3]
    constructor
    · intro hmem
      obtain ⟨y, hyS, hfy, hyL⟩ := hpb (x, true) hmem
      have hyx : y = x := hf1_inj y (hS_sub_E hyS) x (hS_sub_E (Finset.mem_sdiff.1
        (Finset.mem_filter.1 hx).1).1) (hfy.trans hfx_eq.symm)
      subst hyx; exact (Finset.mem_filter.1 hx).2.1 hyL
    · intro hmem
      obtain ⟨y, hyS, hfy, hyL⟩ := hpb (x, false) hmem
      have hyx : y = x := hf1_inj y (hS_sub_E hyS) x (hS_sub_E (Finset.mem_sdiff.1
        (Finset.mem_filter.1 hx).1).1) (hfy.trans hfx_eq.symm)
      subst hyx; exact (Finset.mem_filter.1 hx).2.2 hyL
  obtain ⟨pfxB, LB, f2, hg2, hUB, hf2_fix, hf2_info, hf2_inj, hφ2_in⟩ :=
    hOS (pfx0 := pfx0) (pfx1 := pfxA) (φ₀ := φ₀) (L₁ := LA) (φ := φ1) (ul := (u, true))
      E1 G4u Ubound hφ₀ (hg1.varsInPrefix hL₁) (hext0.trans hg1.1) hE1_sub hUbound1
      (hUA.symm ▸ huU) (fun D hD => by obtain ⟨K, hK, rfl⟩ := List.mem_map.1 hD; exact hφ1_in K hK)
      hφ1_V hφ1_E hG4u_sub (by simpa [Std.Sat.Literal.negate] using hG4u_not)
  -- Phase 3: eliminate `G4nu` using `ul = (u, false)`.
  let f12 : ℕ → ℕ := f2 ∘ f1
  let φ2 : CNF ℕ := φ.map (substClauseVars f12)
  have hφ2_eq : φ1.map (substClauseVars f2) = φ2 := by
    simp [φ1, φ2, f12, List.map_map, Function.comp_def, substClauseVars_eq_map]
  let E2 : Finset ℕ := Eact.image f12
  have hE2_card : E2.card ≤ Eact.card := Finset.card_image_le
  have hf12_info : ∀ x ∈ Eact, f12 x ∈ pfxB.existVars ∧
      pfxB.deps (f12 x) = if x ∈ G3 ∨ x ∈ G4u then pfx1.deps x \ {u} else pfx1.deps x := by
    intro x hx
    have h1 := hf1_info x hx
    have h2 := hf2_info (f1 x) (Finset.mem_image.2 ⟨x, hx, rfl⟩)
    refine ⟨h2.1, ?_⟩
    dsimp only [f12, Function.comp_apply]
    rw [h2.2, h1.2]
    by_cases hxG3 : x ∈ G3
    · have hnot4 : f1 x ∉ G4u := fun h => by
        have hS1 := hG4u_sub h; rw [hS1_eq] at hS1
        simp only [f1, hxG3, ↓reduceIte] at hS1
        exact absurd (Finset.mem_union_right _ (hEact (hS_sub_E (Finset.mem_sdiff.1 hS1).1)))
          (hpv1_info x hxG3).1
      simp only [hxG3, true_or, hnot4, ↓reduceIte]
    · simp only [f1, hxG3, ↓reduceIte, false_or]
  have hf12_inj : ∀ x ∈ Eact, ∀ y ∈ Eact, f12 x = f12 y → x = y := fun x hx y hy hEq =>
    hf1_inj x hx y hy (hf2_inj _ (Finset.mem_image.2 ⟨x, hx, rfl⟩) _
      (Finset.mem_image.2 ⟨y, hy, rfl⟩) hEq)
  have hf12_fix : ∀ v ∈ pfx1.univVars ∪ (Eact \ S), f12 v = v := fun v hv => by
    have h1 : f1 v = v := hf1_fix v hv
    have hv_in : v ∈ pfxA.univVars ∪ (E1 \ depExistVarsIn pfxA E1 u) := by
      rcases Finset.mem_union.1 hv with hU | hES
      · exact Finset.mem_union_left _ (hUA.symm ▸ hU)
      · obtain ⟨hvE, hvS⟩ := Finset.mem_sdiff.1 hES
        refine Finset.mem_union_right _ (Finset.mem_sdiff.2
          ⟨Finset.mem_image.2 ⟨v, hvE, h1⟩, ?_⟩)
        rw [hS1_eq]; exact fun h => hvS (Finset.mem_sdiff.1 h).1
    simp only [f12, Function.comp_apply, h1]
    exact hf2_fix v hv_in
  have hE2_sub : E2 ⊆ pfxB.existVars := fun w hw => by
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hw; exact (hf12_info x hx).1
  have hUbound2 : ∀ w ∈ E2, (pfxB.deps w).card ≤ Ubound := fun w hw => by
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hw
    rw [(hf12_info x hx).2]
    split_ifs
    · exact (Finset.card_le_card Finset.sdiff_subset).trans (hUbound x hx)
    · exact hUbound x hx
  have hS2_eq : depExistVarsIn pfxB E2 u = (S \ (G3 ∪ G4u)).image f12 := by
    ext w
    simp only [depExistVarsIn_eq_filter, E2, Finset.mem_filter, Finset.mem_image, Finset.mem_sdiff,
      Finset.mem_union, not_or]
    constructor
    · rintro ⟨⟨x, hxE, rfl⟩, huw⟩
      rw [(hf12_info x hxE).2] at huw
      by_cases hx34 : x ∈ G3 ∨ x ∈ G4u
      · simp only [hx34, ↓reduceIte, Finset.mem_sdiff, Finset.mem_singleton] at huw
        exact False.elim (huw.2 trivial)
      · simp only [hx34, ↓reduceIte] at huw
        push Not at hx34
        exact ⟨x, ⟨Finset.mem_filter.2 ⟨hxE, huw⟩, hx34⟩, rfl⟩
    · rintro ⟨x, ⟨hxS, hx3, hx4⟩, rfl⟩
      have hxE : x ∈ Eact := hS_sub_E hxS
      refine ⟨⟨x, hxE, rfl⟩, ?_⟩
      rw [(hf12_info x hxE).2]
      have : ¬ (x ∈ G3 ∨ x ∈ G4u) := fun h => h.elim hx3 hx4
      simp only [this, ↓reduceIte]
      exact (Finset.mem_filter.1 hxS).2
  have hφ2_V : ∀ D ∈ φ2, ∀ r ∈ D, r.1 ∈ pfxB.allVars := fun D hD r hr => by
    obtain ⟨K, hK, rfl⟩ := List.mem_map.1 hD
    obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hr
    rcases Finset.mem_union.1 (hφV K hK l hl) with hU | hE
    · rw [hf12_fix l.1 (Finset.mem_union_left _ hU)]
      exact Finset.mem_union_left _ ((hUB.trans hUA).symm ▸ hU)
    · exact Finset.mem_union_right _ (hf12_info l.1 (hφE K hK l hl hE)).1
  have hφ2_E : ∀ D ∈ φ2, ∀ r ∈ D, r.1 ∈ pfxB.existVars → r.1 ∈ E2 := fun D hD r hr hrE => by
    obtain ⟨K, hK, rfl⟩ := List.mem_map.1 hD
    obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hr
    rcases Finset.mem_union.1 (hφV K hK l hl) with hU | hE
    · rw [hf12_fix l.1 (Finset.mem_union_left _ hU)] at hrE
      exact absurd ((hUB.trans hUA).symm ▸ hU) (Finset.disjoint_right.1 pfxB.disjoint hrE)
    · exact Finset.mem_image.2 ⟨l.1, hφE K hK l hl hE, rfl⟩
  let G4nu0 : Finset ℕ := (S \ (G3 ∪ G4u)).filter (fun x => (x, true) ∉ Lu ∧ (x, false) ∉ Lu)
  let G4nu : Finset ℕ := G4nu0.image f12
  have hG4nu_sub : G4nu ⊆ depExistVarsIn pfxB E2 u := by
    rw [hS2_eq]; exact Finset.image_subset_image (Finset.filter_subset _ _)
  have hG4nu_not : ∀ z ∈ G4nu,
      (z, true) ∉ drrsLitSet φ2 (depExistVarsIn pfxB E2 u) (u, true) ∧
      (z, false) ∉ drrsLitSet φ2 (depExistVarsIn pfxB E2 u) (u, true) := by
    intro z hz
    obtain ⟨x, hx4, rfl⟩ := Finset.mem_image.1 hz
    have hpb := drrsLitSet_map_pullback (φ := φ) (S₀ := S) (S₁ := depExistVarsIn pfxB E2 u)
      (ul := (u, true)) (f := f12)
      (fun D hD l hl hEq => by
        rcases Finset.mem_union.1 (hφV D hD l hl) with hU | hE
        · rwa [hf12_fix l.1 (Finset.mem_union_left _ hU)] at hEq
        · exact absurd (hEq ▸ (hf12_info l.1 (hφE D hD l hl hE)).1)
            (Finset.disjoint_left.1 pfxB.disjoint ((hUB.trans hUA).symm ▸ huU)))
      (fun D hD l hl hS2 => by
        rw [hS2_eq] at hS2
        obtain ⟨y, hyS, hfy⟩ := Finset.mem_image.1 hS2
        have hlE : l.1 ∈ Eact := by
          rcases Finset.mem_union.1 (hφV D hD l hl) with hU | hE
          · rw [hf12_fix l.1 (Finset.mem_union_left _ hU)] at hfy
            exact absurd (hfy ▸ (hf12_info y (hS_sub_E (Finset.mem_sdiff.1 hyS).1)).1)
              (Finset.disjoint_left.1 pfxB.disjoint ((hUB.trans hUA).symm ▸ hU))
          · exact hφE D hD l hl hE
        have hly := hf12_inj l.1 hlE y (hS_sub_E (Finset.mem_sdiff.1 hyS).1) hfy.symm
        exact hly ▸ (Finset.mem_sdiff.1 hyS).1)
      (fun y hy D hD l hl hEq => by
        have hlE : l.1 ∈ Eact := by
          rcases Finset.mem_union.1 (hφV D hD l hl) with hU | hE
          · rw [hf12_fix l.1 (Finset.mem_union_left _ hU)] at hEq
            exact absurd (hEq.symm ▸ (hf12_info y (hS_sub_E hy)).1)
              (Finset.disjoint_left.1 pfxB.disjoint ((hUB.trans hUA).symm ▸ hU))
          · exact hφE D hD l hl hE
        exact hf12_inj l.1 hlE y (hS_sub_E hy) hEq)
    have hxS : x ∈ S := (Finset.mem_sdiff.1 (Finset.mem_filter.1 hx4).1).1
    constructor
    · intro hmem
      obtain ⟨y, hyS, hfy, hyL⟩ := hpb (f12 x, true) hmem
      have hyx := hf12_inj y (hS_sub_E hyS) x (hS_sub_E hxS) hfy
      subst hyx; exact (Finset.mem_filter.1 hx4).2.1 hyL
    · intro hmem
      obtain ⟨y, hyS, hfy, hyL⟩ := hpb (f12 x, false) hmem
      have hyx := hf12_inj y (hS_sub_E hyS) x (hS_sub_E hxS) hfy
      subst hyx; exact (Finset.mem_filter.1 hx4).2.2 hyL
  obtain ⟨pfxC, LC, f3, hg3, hUC, hf3_fix, hf3_info, hf3_inj, hφ3_in⟩ :=
    hOS (pfx0 := pfx0) (pfx1 := pfxB) (φ₀ := φ₀) (L₁ := LB) (φ := φ2) (ul := (u, false))
      E2 G4nu Ubound hφ₀ ((hg1.trans hg2).varsInPrefix hL₁) (hext0.trans (hg1.1.trans hg2.1))
      hE2_sub hUbound2 ((hUB.trans hUA).symm ▸ huU)
      (fun D hD => by
        rw [← hφ2_eq] at hD
        obtain ⟨K, hK, rfl⟩ := List.mem_map.1 hD
        exact hφ2_in K hK)
      hφ2_V hφ2_E hG4nu_sub (by simpa [Std.Sat.Literal.negate] using hG4nu_not)
  let f : ℕ → ℕ := f3 ∘ f12
  refine ⟨pfxC, LC, f, ((hg1.trans hg2).trans hg3).mono ?_ ?_, hUC.trans (hUB.trans hUA),
    ?_, ?_, ?_, ?_⟩
  · have hcs1 : cnfSize φ1 = cnfSize φ := cnfSize_map_substClauseVars f1 φ
    have hcs2 : cnfSize φ2 = cnfSize φ := cnfSize_map_substClauseVars f12 φ
    have hM1_le : cnfSize φ1 + E1.card + Ubound + 1 ≤ M := by omega
    have hM2_le : cnfSize φ2 + E2.card + Ubound + 1 ≤ M := by omega
    have h1 : kG3 * M ^ 3 ≤ kG3 * M ^ 5 := Nat.mul_le_mul_left _ (hM4.trans hM5)
    have h2 : kOS * (cnfSize φ1 + E1.card + Ubound + 1) ^ 5 ≤ kOS * M ^ 5 :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hM1_le 5)
    have h3 : kOS * (cnfSize φ2 + E2.card + Ubound + 1) ^ 5 ≤ kOS * M ^ 5 :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hM2_le 5)
    have hrhs : (kG3 + 2 * kOS + 4) * M ^ 5 =
        kG3 * M ^ 5 + kOS * M ^ 5 + kOS * M ^ 5 + 4 * M ^ 5 := by ring
    dsimp only [M] at h1 h2 h3 hrhs ⊢; omega
  · have hcs1 : cnfSize φ1 = cnfSize φ := cnfSize_map_substClauseVars f1 φ
    have hcs2 : cnfSize φ2 = cnfSize φ := cnfSize_map_substClauseVars f12 φ
    have hM1_le : cnfSize φ1 + E1.card + Ubound + 1 ≤ M := by omega
    have hM2_le : cnfSize φ2 + E2.card + Ubound + 1 ≤ M := by omega
    have h1 : BG3 * M ≤ (BG3 + 2 * BOS + 4) * M ^ 2 :=
      (Nat.mul_le_mul_left _ hM2).trans (Nat.mul_le_mul_right _ (by omega))
    have h2 : BOS * (cnfSize φ1 + E1.card + Ubound + 1) ^ 2 ≤ (BG3 + 2 * BOS + 4) * M ^ 2 :=
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hM1_le 2)).trans
        (Nat.mul_le_mul_right _ (by omega))
    have h3 : BOS * (cnfSize φ2 + E2.card + Ubound + 1) ^ 2 ≤ (BG3 + 2 * BOS + 4) * M ^ 2 :=
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hM2_le 2)).trans
        (Nat.mul_le_mul_right _ (by omega))
    exact max_le (max_le h1 h2) h3
  · intro v hv
    have h12 : f12 v = v := hf12_fix v hv
    have hv_in : v ∈ pfxB.univVars ∪ (E2 \ depExistVarsIn pfxB E2 u) := by
      rcases Finset.mem_union.1 hv with hU | hES
      · exact Finset.mem_union_left _ ((hUB.trans hUA).symm ▸ hU)
      · obtain ⟨hvE, hvS⟩ := Finset.mem_sdiff.1 hES
        refine Finset.mem_union_right _ (Finset.mem_sdiff.2
          ⟨Finset.mem_image.2 ⟨v, hvE, h12⟩, ?_⟩)
        rw [hS2_eq]; intro h
        obtain ⟨y, hy, hEq⟩ := Finset.mem_image.1 h
        exact hvS (hf12_inj y (hS_sub_E (Finset.mem_sdiff.1 hy).1) v hvE (hEq.trans h12.symm) ▸
          (Finset.mem_sdiff.1 hy).1)
    simp only [f, Function.comp_apply, h12]
    exact hf3_fix v hv_in
  · intro x hx
    have h12 := hf12_info x hx
    have h3 := hf3_info (f12 x) (Finset.mem_image.2 ⟨x, hx, rfl⟩)
    refine ⟨h3.1, ?_⟩
    dsimp only [f, Function.comp_apply]
    rw [h3.2, h12.2]
    by_cases hrel : drrsRelIn pfx1 Eact φ u x
    · simp only [hrel, ↓reduceIte]
      have hcases : ((x, true) ∈ Lu ∧ (x, false) ∈ Lnu) ∨ ((x, false) ∈ Lu ∧ (x, true) ∈ Lnu) :=
        hrel.2.2
      have hnot3 : x ∉ G3 := fun h => by
        rcases Finset.mem_union.1 h with hp | hn
        · have hf := (Finset.mem_filter.1 hp).2
          rcases hcases with ⟨_, h2⟩ | ⟨h1, _⟩
          · exact hf.2.2.2 h2
          · exact hf.2.2.1 h1
        · have hf := (Finset.mem_filter.1 hn).2
          rcases hcases with ⟨h1, _⟩ | ⟨_, h2⟩
          · exact hf.2.2.1 h1
          · exact hf.2.2.2 h2
      have hnot4u : x ∉ G4u := fun h => by
        have hf := (Finset.mem_filter.1 h).2
        rcases hcases with ⟨_, h2⟩ | ⟨_, h2⟩
        · exact hf.2 h2
        · exact hf.1 h2
      have hnot4nu : f12 x ∉ G4nu := fun h => by
        obtain ⟨y, hy, hEq⟩ := Finset.mem_image.1 h
        have hyx := hf12_inj y (hS_sub_E (Finset.mem_sdiff.1 (Finset.mem_filter.1 hy).1).1) x hx hEq
        subst hyx
        have hf := (Finset.mem_filter.1 hy).2
        rcases hcases with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact hf.1 h1
        · exact hf.2 h1
      have hnot34 : ¬ (x ∈ G3 ∨ x ∈ G4u) := fun h => h.elim hnot3 hnot4u
      simp only [hnot4nu, hnot34, ↓reduceIte]
    · simp only [hrel, ↓reduceIte]
      by_cases huD : u ∈ pfx1.deps x
      · have hxS : x ∈ S := Finset.mem_filter.2 ⟨hx, huD⟩
        have hnot_cross : ¬ (((x, true) ∈ Lu ∧ (x, false) ∈ Lnu) ∨
            ((x, false) ∈ Lu ∧ (x, true) ∈ Lnu)) := fun h => hrel ⟨hx, huD, h⟩
        by_cases hx34 : x ∈ G3 ∨ x ∈ G4u
        · simp only [hx34, ↓reduceIte]
          split_ifs
          · ext w; simp [Finset.mem_sdiff]
          · rfl
        · push Not at hx34
          have hx4nu0 : x ∈ G4nu0 := by
            refine Finset.mem_filter.2 ⟨Finset.mem_sdiff.2
              ⟨hxS, fun h => (Finset.mem_union.1 h).elim hx34.1 hx34.2⟩, ?_, ?_⟩
            · intro hT
              have hF_not_Lnu : (x, false) ∉ Lnu := fun h => hnot_cross (Or.inl ⟨hT, h⟩)
              by_cases hT_Lnu : (x, true) ∈ Lnu
              · have hF_not_Lu : (x, false) ∉ Lu := fun h => hnot_cross (Or.inr ⟨h, hT_Lnu⟩)
                exact hx34.1 (Finset.mem_union_left _
                  (Finset.mem_filter.2 ⟨hxS, hT, hT_Lnu, hF_not_Lu, hF_not_Lnu⟩))
              · exact hx34.2 (Finset.mem_filter.2
                  ⟨Finset.mem_sdiff.2 ⟨hxS, hx34.1⟩, hT_Lnu, hF_not_Lnu⟩)
            · intro hF
              have hT_not_Lnu : (x, true) ∉ Lnu := fun h => hnot_cross (Or.inr ⟨hF, h⟩)
              by_cases hF_Lnu : (x, false) ∈ Lnu
              · have hT_not_Lu : (x, true) ∉ Lu := fun h => hnot_cross (Or.inl ⟨h, hF_Lnu⟩)
                exact hx34.1 (Finset.mem_union_right _
                  (Finset.mem_filter.2 ⟨hxS, hF, hF_Lnu, hT_not_Lu, hT_not_Lnu⟩))
              · exact hx34.2 (Finset.mem_filter.2
                  ⟨Finset.mem_sdiff.2 ⟨hxS, hx34.1⟩, hT_not_Lnu, hF_Lnu⟩)
          have hmem4 : f12 x ∈ G4nu := Finset.mem_image.2 ⟨x, hx4nu0, rfl⟩
          have hnot34' : ¬ (x ∈ G3 ∨ x ∈ G4u) := fun h => h.elim hx34.1 hx34.2
          simp only [hmem4, hnot34', ↓reduceIte]
      · have hsdiff : pfx1.deps x \ {u} = pfx1.deps x := by
          ext w; simp only [Finset.mem_sdiff, Finset.mem_singleton, and_iff_left_iff_imp]
          intro hw hwu; exact huD (hwu ▸ hw)
        split_ifs <;> simp [hsdiff]
  · intro x hx y hy hEq
    exact hf12_inj x hx y hy (hf3_inj _ (Finset.mem_image.2 ⟨x, hx, rfl⟩) _
      (Finset.mem_image.2 ⟨y, hy, rfl⟩) hEq)
  · intro D hD
    have := hφ3_in (substClauseVars f12 D) (List.mem_map.2 ⟨D, hD, rfl⟩)
    simpa [f, substClauseVars_eq_map, List.map_map, Function.comp_def] using this

/-- **Full-prefix `D^{rrs}` simulation**: iterating `lem_drrs_sim` across an active universal set
`Uact ⊆ pfx1.univVars` (containing `pfx1.deps x` for all `x ∈ Eact`) yields an injection `f` on
`Eact` (fixing `pfx1.univVars`) whose dependency sets match `D^{rrs}` across all of `Uact` in
`O(M^6)` steps and `O(M^2)` max formula size. -/
theorem lem_drrs_prefix_sim :
    ∃ k B : ℕ, ∀ {pfx0 pfx1 : DQBFPrefix ℕ} {φ₀ L₁ : List (Proposition ℕ)}
      {φ : CNF ℕ} (Eact Uact : Finset ℕ) (Ubound : ℕ),
      VarsInPrefix pfx0 φ₀ →
      VarsInPrefix pfx1 L₁ →
      pfx0.Extends pfx1 →
      Eact ⊆ pfx1.existVars →
      Uact ⊆ pfx1.univVars →
      (∀ x ∈ Eact, pfx1.deps x ⊆ Uact) →
      Uact.card ≤ Ubound →
      (∀ D ∈ φ, clauseToProp D ∈ L₁) →
      (∀ D ∈ φ, ∀ r ∈ D, r.1 ∈ pfx1.allVars) →
      (∀ D ∈ φ, ∀ r ∈ D, r.1 ∈ pfx1.existVars → r.1 ∈ Eact) →
      let M := cnfSize φ + Eact.card + Ubound + 1
      ∃ (pfx2 : DQBFPrefix ℕ) (L₂ : List (Proposition ℕ)) (f : ℕ → ℕ),
        IndExtGrows pfx0 φ₀ pfx1 L₁ pfx2 L₂ (k * M ^ 6) (B * M ^ 2) ∧
        pfx2.univVars = pfx1.univVars ∧
        (∀ v ∈ pfx1.univVars, f v = v) ∧
        (∀ x ∈ Eact, f x ∈ pfx2.existVars ∧
          pfx2.deps (f x) = (pfx1.deps x).filter (fun u => decide (drrsRelIn pfx1 Eact φ u x))) ∧
        (∀ x ∈ Eact, ∀ y ∈ Eact, f x = f y → x = y) ∧
        ∀ D ∈ φ, clauseToProp (substClauseVars f D) ∈ L₂ := by
  obtain ⟨kD, BD, hD⟩ := lem_drrs_sim
  refine ⟨kD + 1, BD + 1, fun {pfx0 pfx1 φ₀ L₁ φ} Eact Uact Ubound
    hφ₀ hL₁ hext0 hEact hUact hdepsU hUcard hφL hφV hφE => ?_⟩
  intro M
  have hloop : ∀ (us : List ℕ), us.Nodup → (∀ u ∈ us, u ∈ Uact) →
      ∃ (pfxC : DQBFPrefix ℕ) (LC : List (Proposition ℕ)) (f : ℕ → ℕ),
        IndExtGrows pfx0 φ₀ pfx1 L₁ pfxC LC (us.length * (kD * M ^ 5)) (BD * M ^ 2) ∧
        pfxC.univVars = pfx1.univVars ∧
        (∀ v ∈ pfx1.univVars, f v = v) ∧
        (∀ x ∈ Eact, f x ∈ pfxC.existVars ∧
          pfxC.deps (f x) = (pfx1.deps x).filter
            (fun u => u ∉ us ∨ drrsRelIn pfx1 Eact φ u x)) ∧
        (∀ x ∈ Eact, ∀ y ∈ Eact, f x = f y → x = y) ∧
        ∀ D ∈ φ, clauseToProp (substClauseVars f D) ∈ LC := by
    intro us
    induction us with
    | nil =>
      intro _ _
      refine ⟨pfx1, L₁, id, IndExtGrows.refl.mono (by simp) (Nat.zero_le _), rfl,
        fun _ _ => rfl, fun x hx => ⟨hEact hx, by simp⟩, fun _ _ _ _ h => h,
        fun D hD => by simpa [substClauseVars_eq_map] using hφL D hD⟩
    | cons u rest ih =>
      intro hnd hus
      obtain ⟨hu_not_rest, hnd_rest⟩ := List.nodup_cons.1 hnd
      obtain ⟨pfxR, LR, fR, hgR, hUR, hfR_u, hfR_info, hfR_inj, hφR_in⟩ :=
        ih hnd_rest (fun w hw => hus w (List.mem_cons_of_mem _ hw))
      have huU : u ∈ pfx1.univVars := hUact (hus u List.mem_cons_self)
      let ER : Finset ℕ := Eact.image fR
      let φR : CNF ℕ := φ.map (substClauseVars fR)
      have hER_sub : ER ⊆ pfxR.existVars := fun w hw => by
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hw; exact (hfR_info x hx).1
      have hER_card : ER.card ≤ Eact.card := Finset.card_image_le
      have hUboundR : ∀ w ∈ ER, (pfxR.deps w).card ≤ Ubound := fun w hw => by
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hw
        rw [(hfR_info x hx).2]
        exact (Finset.card_le_card ((Finset.filter_subset _ _).trans (hdepsU x hx))).trans hUcard
      have hφR_V : ∀ D ∈ φR, ∀ r ∈ D, r.1 ∈ pfxR.allVars := fun D hD r hr => by
        obtain ⟨K, hK, rfl⟩ := List.mem_map.1 hD
        obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hr
        rcases Finset.mem_union.1 (hφV K hK l hl) with hU | hE
        · rw [hfR_u l.1 hU]; exact Finset.mem_union_left _ (hUR.symm ▸ hU)
        · exact Finset.mem_union_right _ (hfR_info l.1 (hφE K hK l hl hE)).1
      have hφR_E : ∀ D ∈ φR, ∀ r ∈ D, r.1 ∈ pfxR.existVars → r.1 ∈ ER := fun D hD r hr hrE => by
        obtain ⟨K, hK, rfl⟩ := List.mem_map.1 hD
        obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hr
        rcases Finset.mem_union.1 (hφV K hK l hl) with hU | hE
        · rw [hfR_u l.1 hU] at hrE
          exact absurd (hUR.symm ▸ hU) (Finset.disjoint_right.1 pfxR.disjoint hrE)
        · exact Finset.mem_image.2 ⟨l.1, hφE K hK l hl hE, rfl⟩
      have hSR_eq : depExistVarsIn pfxR ER u = (depExistVarsIn pfx1 Eact u).image fR := by
        ext w
        simp only [depExistVarsIn_eq_filter, ER, Finset.mem_filter, Finset.mem_image]
        constructor
        · rintro ⟨⟨x, hxE, rfl⟩, huw⟩
          rw [(hfR_info x hxE).2, Finset.mem_filter] at huw
          exact ⟨x, ⟨hxE, huw.1⟩, rfl⟩
        · rintro ⟨x, ⟨hxE, hux⟩, rfl⟩
          refine ⟨⟨x, hxE, rfl⟩, ?_⟩
          rw [(hfR_info x hxE).2, Finset.mem_filter]
          exact ⟨hux, Or.inl hu_not_rest⟩
      have hdrrs_iff : ∀ x ∈ Eact,
          drrsRelIn pfxR ER φR u (fR x) ↔ drrsRelIn pfx1 Eact φ u x := by
        intro x hxE
        have hlit_iff : ∀ b : Bool, ∀ pol : Bool,
            (fR x, pol) ∈ drrsLitSet φR (depExistVarsIn pfxR ER u) (u, b) ↔
            (x, pol) ∈ drrsLitSet φ (depExistVarsIn pfx1 Eact u) (u, b) := by
          intro b pol
          constructor
          · intro hm
            have hpb := drrsLitSet_map_pullback (φ := φ) (S₀ := depExistVarsIn pfx1 Eact u)
              (S₁ := depExistVarsIn pfxR ER u) (ul := (u, b)) (f := fR)
              (fun D hD l hl hEq => by
                rcases Finset.mem_union.1 (hφV D hD l hl) with hU | hE
                · rwa [hfR_u l.1 hU] at hEq
                · exact absurd (hEq ▸ (hfR_info l.1 (hφE D hD l hl hE)).1)
                    (Finset.disjoint_left.1 pfxR.disjoint (hUR.symm ▸ huU)))
              (fun D hD l hl hSR => by
                rw [hSR_eq] at hSR
                obtain ⟨y, hyS, hfy⟩ := Finset.mem_image.1 hSR
                have hlE : l.1 ∈ Eact := by
                  rcases Finset.mem_union.1 (hφV D hD l hl) with hU | hE
                  · rw [hfR_u l.1 hU] at hfy
                    exact absurd (hfy ▸ (hfR_info y (Finset.mem_filter.1 hyS).1).1)
                      (Finset.disjoint_left.1 pfxR.disjoint (hUR.symm ▸ hU))
                  · exact hφE D hD l hl hE
                exact (hfR_inj l.1 hlE y (Finset.mem_filter.1 hyS).1 hfy.symm) ▸ hyS)
              (fun y hyS D hD l hl hEq => by
                have hlE : l.1 ∈ Eact := by
                  rcases Finset.mem_union.1 (hφV D hD l hl) with hU | hE
                  · rw [hfR_u l.1 hU] at hEq
                    exact absurd (hEq.symm ▸ (hfR_info y (Finset.mem_filter.1 hyS).1).1)
                      (Finset.disjoint_left.1 pfxR.disjoint (hUR.symm ▸ hU))
                  · exact hφE D hD l hl hE
                exact hfR_inj l.1 hlE y (Finset.mem_filter.1 hyS).1 hEq)
            obtain ⟨y, hyS, hfy, hyL⟩ := hpb (fR x, pol) hm
            have hyx := hfR_inj y (Finset.mem_filter.1 hyS).1 x hxE hfy
            rwa [← hyx]
          · intro hm
            exact drrsLitSet_map_pushforward (φ := φ) (S₀ := depExistVarsIn pfx1 Eact u)
              (S₁ := depExistVarsIn pfxR ER u) (ul := (u, b)) (f := fR)
              (hfR_u u huU)
              (fun y hy => by rw [hSR_eq]; exact Finset.mem_image.2 ⟨y, hy, rfl⟩)
              (fun a ha b' hb => hfR_inj a (Finset.mem_filter.1 ha).1 b' (Finset.mem_filter.1 hb).1)
              (x, pol) hm
        simp only [drrsRelIn_iff, (hfR_info x hxE).2, hlit_iff]
        constructor
        · rintro ⟨_, hu_f, hc⟩; exact ⟨hxE, (Finset.mem_filter.1 hu_f).1, hc⟩
        · rintro ⟨_, hux, hc⟩
          exact ⟨Finset.mem_image.2 ⟨x, hxE, rfl⟩,
            Finset.mem_filter.2 ⟨hux, Or.inl hu_not_rest⟩, hc⟩
      obtain ⟨pfxN, LN, fN, hgN, hUN, hfN_fix, hfN_info, hfN_inj, hφN_in⟩ :=
        hD (pfx0 := pfx0) (pfx1 := pfxR) (φ₀ := φ₀) (L₁ := LR) (φ := φR) (u := u)
          ER Ubound hφ₀ (hgR.varsInPrefix hL₁) (hext0.trans hgR.1) hER_sub hUboundR
          (hUR.symm ▸ huU)
          (fun D hD => by obtain ⟨K, hK, rfl⟩ := List.mem_map.1 hD; exact hφR_in K hK)
          hφR_V hφR_E
      let f' : ℕ → ℕ := fN ∘ fR
      have hMR_le : cnfSize φR + ER.card + Ubound + 1 ≤ M := by
        rw [cnfSize_map_substClauseVars]; omega
      refine ⟨pfxN, LN, f', (hgR.trans hgN).mono ?_ ?_, hUN.trans hUR, ?_, ?_, ?_, ?_⟩
      · have h1 : kD * (cnfSize φR + ER.card + Ubound + 1) ^ 5 ≤ kD * M ^ 5 :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hMR_le 5)
        have hrhs : (u :: rest).length * (kD * M ^ 5) =
            rest.length * (kD * M ^ 5) + kD * M ^ 5 := by
          simp only [List.length_cons, Nat.add_mul, Nat.one_mul]
        rw [hrhs]; omega
      · exact max_le le_rfl (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hMR_le 2))
      · intro v hv
        simp only [f', Function.comp_apply, hfR_u v hv]
        exact hfN_fix v (Finset.mem_union_left _ (hUR.symm ▸ hv))
      · intro x hx
        have hN := hfN_info (fR x) (Finset.mem_image.2 ⟨x, hx, rfl⟩)
        refine ⟨hN.1, ?_⟩
        dsimp only [f', Function.comp_apply]
        rw [hN.2, (hfR_info x hx).2]
        ext w
        by_cases hrel : drrsRelIn pfxR ER φR u (fR x)
        · have hrel1 : drrsRelIn pfx1 Eact φ u x := (hdrrs_iff x hx).1 hrel
          simp only [hrel, ↓reduceIte, Finset.mem_filter, List.mem_cons, not_or]
          constructor
          · rintro ⟨hw, h1 | h2⟩
            · by_cases hwu : w = u
              · subst hwu; exact ⟨hw, Or.inr hrel1⟩
              · exact ⟨hw, Or.inl ⟨hwu, h1⟩⟩
            · exact ⟨hw, Or.inr h2⟩
          · rintro ⟨hw, ⟨_, h1⟩ | h2⟩
            · exact ⟨hw, Or.inl h1⟩
            · exact ⟨hw, Or.inr h2⟩
        · have hrel1 : ¬ drrsRelIn pfx1 Eact φ u x := fun h => hrel ((hdrrs_iff x hx).2 h)
          simp only [hrel, ↓reduceIte, Finset.mem_sdiff, Finset.mem_singleton, Finset.mem_filter,
            List.mem_cons, not_or]
          constructor
          · rintro ⟨⟨hw, h1 | h2⟩, hne⟩
            · exact ⟨hw, Or.inl ⟨hne, h1⟩⟩
            · exact ⟨hw, Or.inr h2⟩
          · rintro ⟨hw, ⟨hne, h1⟩ | h2⟩
            · exact ⟨⟨hw, Or.inl h1⟩, hne⟩
            · refine ⟨⟨hw, Or.inr h2⟩, fun hwu => hrel1 (hwu ▸ h2)⟩
      · intro x hx y hy hEq
        exact hfR_inj x hx y hy (hfN_inj _ (Finset.mem_image.2 ⟨x, hx, rfl⟩) _
          (Finset.mem_image.2 ⟨y, hy, rfl⟩) hEq)
      · intro D hD
        have := hφN_in (substClauseVars fR D) (List.mem_map.2 ⟨D, hD, rfl⟩)
        simpa [f', substClauseVars_eq_map, List.map_map, Function.comp_def] using this
  obtain ⟨pfx2, L₂, f, hg, hU2, hf_u, hf_info, hf_inj, hφ2⟩ :=
    hloop Uact.toList Uact.nodup_toList (fun _ h => Finset.mem_toList.1 h)
  refine ⟨pfx2, L₂, f, hg.mono ?_ (Nat.mul_le_mul_right _ (by omega)), hU2, hf_u, ?_, hf_inj, hφ2⟩
  · rw [Finset.length_toList]
    have hcardM : Uact.card ≤ M := hUcard.trans (by omega)
    calc Uact.card * (kD * M ^ 5) ≤ M * (kD * M ^ 5) := Nat.mul_le_mul_right _ hcardM
      _ = kD * M ^ 6 := by ring
      _ ≤ (kD + 1) * M ^ 6 := Nat.mul_le_mul_right _ (by omega)
  · intro x hx
    refine ⟨(hf_info x hx).1, ?_⟩
    rw [(hf_info x hx).2]
    ext w
    simp only [Finset.mem_filter, Finset.mem_toList, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, hnot | hrel⟩
      · exact absurd (hdepsU x hx hw) hnot
      · exact ⟨hw, hrel⟩
    · rintro ⟨hw, hrel⟩
      exact ⟨hw, Or.inr hrel⟩

end Papers.arxiv_2505_20069
