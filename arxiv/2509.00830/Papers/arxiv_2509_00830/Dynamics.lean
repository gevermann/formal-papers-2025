module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eunghyun Lee, "Multispecies totally
   asymmetric simple exclusion process with long-range swap", arXiv:2509.00830 (v1),
   https://arxiv.org/abs/2509.00830v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_00830.Defs

/-!
# Long-Range Swap Dynamics and Local Hidden States

This module formalizes the microscopic dynamics of the multispecies totally asymmetric simple
exclusion process with long-range swap of Eunghyun Lee, *Multispecies totally asymmetric simple
exclusion process with long-range swap* (`arXiv:2509.00830v1`), including lattice occupancy, the
single-particle long-range swap transition rule, weight monotonicity, the decomposition into local
nearest-neighbor hidden-state updates, and concrete worked examples and remarks, under standard
Lean axioms.

## Main declarations

* `Papers.arxiv_2509_00830.siteOccupancy`: lattice occupancy map `ℤ → WithBot (Fin N)`.
* `Papers.arxiv_2509_00830.blockEnd`, `Papers.arxiv_2509_00830.nearestWeakerIdx`,
  `Papers.arxiv_2509_00830.jumpStep`, `Papers.arxiv_2509_00830.configWeight`: cluster boundary,
  nearest weaker particle to the right, single-particle transition map, and weight monotonicity.
* `Papers.arxiv_2509_00830.MoveDir`, `Papers.arxiv_2509_00830.HiddenState`,
  `Papers.arxiv_2509_00830.hiddenStep`, `Papers.arxiv_2509_00830.initHidden`,
  `Papers.arxiv_2509_00830.hiddenStep_iterate_eq_jumpStep`: local hidden-state update rules and
  equivalence to `jumpStep`.
* `Papers.arxiv_2509_00830.example_2_1`,
  `Papers.arxiv_2509_00830.remark_2_1_same_species_jump_over`: explicit verification of the
  three-particle long-range swap and same-species jump-over behavior.

## Source correspondence

* Section 2.2, Definition 2.1 (`\label{614pm89}`,
  `Multispecies_totally_asymmetric_exclusion_process_with_long_range_swap.tex:445-564`),
  Figures `fig889`/`fig88`: `siteOccupancy`, `blockEnd`, `nearestWeakerIdx`, `jumpStep`,
  `hiddenStep`, `hiddenStep_iterate_eq_jumpStep`.
* Example 2.1 (`\label{123pm813}`,
  `Multispecies_totally_asymmetric_exclusion_process_with_long_range_swap.tex:566-711`,
  Figures `fig0811A`/`fig0811B`/`fig0811C`) and Remark 2.1 (`lines 713-715`):
  `example_2_1`, `remark_2_1_same_species_jump_over`.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2509_00830

open BigOperators Finset

/-! ### Lattice occupancy and cluster boundaries -/

/-- Lattice occupancy map `ℤ → WithBot (Fin N)` for a physical configuration `c`: an occupied site
`c.1.1 k` carries species `↑(c.2 k)` and every unoccupied site carries `⊥` (species $0$). -/
noncomputable def siteOccupancy {n N : ℕ} (c : Config n N) (x : ℤ) : WithBot (Fin N) :=
  if h : ∃ k : Fin n, c.1.1 k = x then ↑(c.2 h.choose) else ⊥

theorem siteOccupancy_def {n N : ℕ} (c : Config n N) (x : ℤ) :
    siteOccupancy c x = if h : ∃ k : Fin n, c.1.1 k = x then ↑(c.2 h.choose) else ⊥ := by
  rfl

@[simp]
theorem siteOccupancy_pos {n N : ℕ} (c : Config n N) (k : Fin n) :
    siteOccupancy c (c.1.1 k) = ↑(c.2 k) := by
  have hex : ∃ j : Fin n, c.1.1 j = c.1.1 k := ⟨k, rfl⟩
  rw [siteOccupancy_def, dite_eq_left hex]
  exact congrArg WithBot.some (congrArg c.2 (c.1.2.injective hex.choose_spec))

theorem siteOccupancy_empty {n N : ℕ} (c : Config n N) {x : ℤ} (hx : ∀ k : Fin n, c.1.1 k ≠ x) :
    siteOccupancy c x = ⊥ := by
  rw [siteOccupancy_def, dite_eq_right (fun ⟨k, hk⟩ ↦ hx k hk)]

@[simp]
theorem siteOccupancy_eq_bot_iff {n N : ℕ} (c : Config n N) (x : ℤ) :
    siteOccupancy c x = ⊥ ↔ ∀ k : Fin n, c.1.1 k ≠ x :=
  ⟨fun h k hk ↦ WithBot.coe_ne_bot (by rwa [← hk, siteOccupancy_pos] at h), siteOccupancy_empty c⟩

@[simp]
theorem siteOccupancy_eq_coe_iff {n N : ℕ} (c : Config n N) (x : ℤ) (s : Fin N) :
    siteOccupancy c x = ↑s ↔ ∃ k : Fin n, c.1.1 k = x ∧ c.2 k = s := by
  refine ⟨fun h ↦ ?_, by rintro ⟨k, rfl, rfl⟩; exact siteOccupancy_pos c k⟩
  by_cases hex : ∃ k : Fin n, c.1.1 k = x
  · rcases hex with ⟨k, rfl⟩
    rw [siteOccupancy_pos] at h
    exact ⟨k, rfl, WithBot.coe_injective h⟩
  · push Not at hex
    rw [siteOccupancy_empty c hex] at h
    exact absurd h.symm WithBot.coe_ne_bot

/-- Two configurations with identical lattice occupancy maps are equal. -/
theorem siteOccupancy_injective {n N : ℕ} :
    Function.Injective (siteOccupancy (n := n) (N := N)) := by
  intro c₁ c₂ h
  have hrange : Set.range c₁.1.1 = Set.range c₂.1.1 := by
    ext x; simp only [Set.mem_range]
    have hx := congrFun h x
    constructor <;> rintro ⟨k, rfl⟩ <;> by_contra hno <;> push Not at hno
    · rw [siteOccupancy_pos, siteOccupancy_empty c₂ hno] at hx; exact WithBot.coe_ne_bot hx
    · rw [siteOccupancy_pos, siteOccupancy_empty c₁ hno] at hx; exact WithBot.coe_ne_bot hx.symm
  have hX : c₁.1 = c₂.1 := by
    apply Subtype.ext; funext ⟨k, hk⟩
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      obtain ⟨j₂, hj₂⟩ : ∃ j₂, c₂.1.1 j₂ = c₁.1.1 ⟨k, hk⟩ :=
        Set.mem_range.mp (hrange ▸ Set.mem_range_self (⟨k, hk⟩ : Fin n))
      obtain ⟨j₁, hj₁⟩ : ∃ j₁, c₁.1.1 j₁ = c₂.1.1 ⟨k, hk⟩ :=
        Set.mem_range.mp (hrange.symm ▸ Set.mem_range_self (⟨k, hk⟩ : Fin n))
      apply le_antisymm <;> by_contra hlt <;> push Not at hlt
      · have hj1lt : j₁ < ⟨k, hk⟩ := c₁.1.2.lt_iff_lt.mp (hj₁.symm ▸ hlt)
        exact (c₂.1.2 hj1lt).ne ((ih j₁.1 hj1lt j₁.2).symm.trans hj₁)
      · have hj2lt : j₂ < ⟨k, hk⟩ := c₂.1.2.lt_iff_lt.mp (hj₂.symm ▸ hlt)
        exact (c₁.1.2 hj2lt).ne ((ih j₂.1 hj2lt j₂.2).trans hj₂)
  refine Prod.ext hX (funext fun k ↦ WithBot.coe_injective ?_)
  have hk := congrFun h (c₁.1.1 k)
  rwa [siteOccupancy_pos, hX, siteOccupancy_pos] at hk

private theorem orderedPos_sub_ge {n : ℕ} (X : OrderedPos n) {a b : Fin n} (hab : a ≤ b) :
    (b.1 : ℤ) - a.1 ≤ X.1 b - X.1 a := by
  obtain ⟨d, hd⟩ : ∃ d : ℕ, b.1 = a.1 + d := ⟨b.1 - a.1, by omega⟩
  induction d generalizing b with
  | zero => have : b = a := Fin.ext (by omega); subst this; simp
  | succ d ih =>
    let b' : Fin n := ⟨a.1 + d, by omega⟩
    have hb' : b'.1 = a.1 + d := rfl
    have h1 := ih (b := b') (by change a.1 ≤ a.1 + d; omega) rfl
    have h2 : X.1 b' < X.1 b := X.2 (show b' < b by change a.1 + d < b.1; omega)
    omega

/-- Rightmost index `r ≥ k` in the maximal consecutive particle cluster containing `k`. -/
def blockEnd {n : ℕ} (X : OrderedPos n) (k : Fin n) : Fin n :=
  (Finset.univ.filter fun r : Fin n ↦ k ≤ r ∧ X.1 r - X.1 k = (r.1 : ℤ) - k.1).max'
    ⟨k, by simp⟩

theorem blockEnd_def {n : ℕ} (X : OrderedPos n) (k : Fin n) :
    blockEnd X k =
      (Finset.univ.filter fun r : Fin n ↦ k ≤ r ∧ X.1 r - X.1 k = (r.1 : ℤ) - k.1).max'
        ⟨k, by simp⟩ := by
  rfl

theorem le_blockEnd {n : ℕ} (X : OrderedPos n) (k : Fin n) : k ≤ blockEnd X k := by
  rw [blockEnd_def]
  let S := Finset.univ.filter fun r : Fin n ↦ k ≤ r ∧ X.1 r - X.1 k = (r.1 : ℤ) - k.1
  exact (Finset.mem_filter.mp (Finset.max'_mem S ⟨k, by simp [S]⟩)).2.1

theorem blockEnd_consec {n : ℕ} (X : OrderedPos n) (k : Fin n) :
    X.1 (blockEnd X k) - X.1 k = ((blockEnd X k).1 : ℤ) - k.1 := by
  rw [blockEnd_def]
  let S := Finset.univ.filter fun r : Fin n ↦ k ≤ r ∧ X.1 r - X.1 k = (r.1 : ℤ) - k.1
  exact (Finset.mem_filter.mp (Finset.max'_mem S ⟨k, by simp [S]⟩)).2.2

theorem blockEnd_consec_of_le {n : ℕ} (X : OrderedPos n) {k i : Fin n}
    (hki : k ≤ i) (hir : i ≤ blockEnd X k) :
    X.1 i - X.1 k = (i.1 : ℤ) - k.1 := by
  have h1 := orderedPos_sub_ge X hki
  have h2 := orderedPos_sub_ge X hir
  have h3 := blockEnd_consec X k
  omega

theorem blockEnd_isEnd {n : ℕ} (X : OrderedPos n) (k : Fin n) :
    (blockEnd X k).1 + 1 = n ∨
      ∃ h : (blockEnd X k).1 + 1 < n,
        X.1 (blockEnd X k) + 1 < X.1 ⟨(blockEnd X k).1 + 1, h⟩ := by
  by_cases h : (blockEnd X k).1 + 1 < n
  · right; refine ⟨h, ?_⟩
    let r' : Fin n := ⟨(blockEnd X k).1 + 1, h⟩
    have hr' : r'.1 = (blockEnd X k).1 + 1 := rfl
    have hgt : blockEnd X k < r' := by change (blockEnd X k).1 < (blockEnd X k).1 + 1; omega
    have hlt : X.1 (blockEnd X k) < X.1 r' := X.2 hgt
    have hnot : r' ∉ Finset.univ.filter
        (fun r : Fin n ↦ k ≤ r ∧ X.1 r - X.1 k = (r.1 : ℤ) - k.1) :=
      fun hm ↦ not_lt.mpr (Finset.le_max' _ r' hm) hgt
    have hne : X.1 r' - X.1 k ≠ (r'.1 : ℤ) - k.1 := fun heq ↦
      hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_trans (le_blockEnd X k) hgt.le, heq⟩)
    have hcon := blockEnd_consec X k
    change X.1 (blockEnd X k) + 1 < X.1 r'
    omega
  · left; have := (blockEnd X k).2; omega

theorem siteOccupancy_blockEnd_succ_eq_bot {n N : ℕ} (c : Config n N) (k : Fin n) :
    siteOccupancy c (c.1.1 (blockEnd c.1 k) + 1) = ⊥ := by
  rw [siteOccupancy_eq_bot_iff]; intro j hj
  by_cases hle : j ≤ blockEnd c.1 k
  · have := c.1.2.monotone hle; omega
  · push Not at hle
    rcases blockEnd_isEnd c.1 k with hend | ⟨h, hgap⟩
    · have := j.2; omega
    · have h1 : (⟨(blockEnd c.1 k).1 + 1, h⟩ : Fin n) ≤ j :=
        by change (blockEnd c.1 k).1 + 1 ≤ j.1; have : (blockEnd c.1 k).1 < j.1 := hle; omega
      have := c.1.2.monotone h1; omega

/-! ### Single-particle long-range swap transition rule -/

/-- Index of the nearest weaker particle `j` to the right of `k` within the consecutive cluster
ending at `blockEnd c.1 k`, or `none` if all particles in `(k, blockEnd c.1 k]` have species
`≥ c.2 k`. -/
def nearestWeakerIdx {n N : ℕ} (c : Config n N) (k : Fin n) : Option (Fin n) :=
  let S := Finset.univ.filter fun j : Fin n ↦ k < j ∧ j ≤ blockEnd c.1 k ∧ c.2 j < c.2 k
  if h : S.Nonempty then some (S.min' h) else none

theorem nearestWeakerIdx_def {n N : ℕ} (c : Config n N) (k : Fin n) :
    nearestWeakerIdx c k =
      let S := Finset.univ.filter fun j : Fin n ↦ k < j ∧ j ≤ blockEnd c.1 k ∧ c.2 j < c.2 k
      if h : S.Nonempty then some (S.min' h) else none := by
  rfl

theorem nearestWeakerIdx_eq_some_iff {n N : ℕ} (c : Config n N) (k j : Fin n) :
    nearestWeakerIdx c k = some j ↔
      k < j ∧ j ≤ blockEnd c.1 k ∧ c.2 j < c.2 k ∧
        ∀ i : Fin n, k < i → i < j → c.2 k ≤ c.2 i := by
  rw [nearestWeakerIdx_def]
  dsimp only
  set S := Finset.univ.filter fun m : Fin n ↦ k < m ∧ m ≤ blockEnd c.1 k ∧ c.2 m < c.2 k
  constructor
  · intro h
    by_cases hne : S.Nonempty
    · rw [dite_eq_left hne] at h
      have hjeq : S.min' hne = j := Option.some.inj h
      rcases (Finset.mem_filter.mp (hjeq ▸ Finset.min'_mem S hne)).2 with ⟨hkj, hjr, hsp⟩
      refine ⟨hkj, hjr, hsp, fun i hki hij ↦ ?_⟩
      by_contra hlt; push Not at hlt
      exact not_lt.mpr (hjeq ▸ Finset.min'_le S i (Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, hki, le_trans hij.le hjr, hlt⟩)) hij
    · rw [dite_eq_right hne] at h; exact absurd h (by simp)
  · rintro ⟨hkj, hjr, hsp, hmin⟩
    have hjmem : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hkj, hjr, hsp⟩
    have hne : S.Nonempty := ⟨j, hjmem⟩
    rw [dite_eq_left hne]
    refine congrArg some (le_antisymm (Finset.min'_le S j hjmem) ?_)
    by_contra hlt; push Not at hlt
    rcases (Finset.mem_filter.mp (Finset.min'_mem S hne)).2 with ⟨hkm, _, hmsp⟩
    exact not_lt.mpr (hmin _ hkm hlt) hmsp

theorem nearestWeakerIdx_eq_none_iff {n N : ℕ} (c : Config n N) (k : Fin n) :
    nearestWeakerIdx c k = none ↔
      ∀ j : Fin n, k < j → j ≤ blockEnd c.1 k → c.2 k ≤ c.2 j := by
  rw [nearestWeakerIdx_def]
  dsimp only
  set S := Finset.univ.filter fun m : Fin n ↦ k < m ∧ m ≤ blockEnd c.1 k ∧ c.2 m < c.2 k
  constructor
  · intro h j hkj hjr
    by_contra hlt; push Not at hlt
    have hne : S.Nonempty := ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hkj, hjr, hlt⟩⟩
    rw [dite_eq_left hne] at h; exact absurd h (by simp)
  · intro hall
    exact dite_eq_right fun ⟨j, hj⟩ ↦ by
      rcases (Finset.mem_filter.mp hj).2 with ⟨hkj, hjr, hlt⟩
      exact not_lt.mpr (hall j hkj hjr) hlt

private def forwardJumpPos {n : ℕ} (X : OrderedPos n) (k : Fin n) : OrderedPos n :=
  ⟨fun i ↦ if k ≤ i ∧ i ≤ blockEnd X k then X.1 i + 1 else X.1 i, by
    intro a b hab; dsimp only
    split_ifs with ha hb hb
    · have := X.2 hab; omega
    · have hr : blockEnd X k < b := by
        by_contra hle; push Not at hle; exact hb ⟨le_trans ha.1 hab.le, hle⟩
      rcases blockEnd_isEnd X k with hend | ⟨h, hgap⟩
      · have := b.2; omega
      · have hbge : (⟨(blockEnd X k).1 + 1, h⟩ : Fin n) ≤ b :=
          by change (blockEnd X k).1 + 1 ≤ b.1; have : (blockEnd X k).1 < b.1 := hr; omega
        have := X.2.monotone ha.2; have := X.2.monotone hbge; omega
    · have := X.2 hab; omega
    · exact X.2 hab⟩

private def forwardJumpWord {n N : ℕ} (c : Config n N) (k : Fin n) : Word n N :=
  fun i ↦
    if h : k ≤ i ∧ i < blockEnd c.1 k then c.2 ⟨i.1 + 1, by have := (blockEnd c.1 k).2; omega⟩
    else if i = blockEnd c.1 k then c.2 k else c.2 i

/-- Single-particle jump transition of particle `k` in configuration `c` under the long-range swap
dynamics. -/
def jumpStep {n N : ℕ} (c : Config n N) (k : Fin n) : Config n N :=
  match nearestWeakerIdx c k with
  | some j => (c.1, c.2 ∘ Equiv.swap k j)
  | none => (forwardJumpPos c.1 k, forwardJumpWord c k)

theorem jumpStep_of_some {n N : ℕ} {c : Config n N} {k j : Fin n}
    (h : nearestWeakerIdx c k = some j) : jumpStep c k = (c.1, c.2 ∘ Equiv.swap k j) := by
  simp [jumpStep, h]

theorem jumpStep_of_none_pos {n N : ℕ} {c : Config n N} {k : Fin n}
    (h : nearestWeakerIdx c k = none) (i : Fin n) :
    (jumpStep c k).1.1 i = if k ≤ i ∧ i ≤ blockEnd c.1 k then c.1.1 i + 1 else c.1.1 i := by
  simp [jumpStep, h, forwardJumpPos]

theorem jumpStep_of_none_word {n N : ℕ} {c : Config n N} {k : Fin n}
    (h : nearestWeakerIdx c k = none) (i : Fin n) :
    (jumpStep c k).2 i =
      if hi : k ≤ i ∧ i < blockEnd c.1 k then
        c.2 ⟨i.1 + 1, by have := (blockEnd c.1 k).2; omega⟩
      else if i = blockEnd c.1 k then c.2 k else c.2 i := by
  simp [jumpStep, h, forwardJumpWord]

theorem pos_le_jumpStep_pos {n N : ℕ} (c : Config n N) (k i : Fin n) :
    c.1.1 i ≤ (jumpStep c k).1.1 i := by
  cases h : nearestWeakerIdx c k with
  | some j => rw [jumpStep_of_some h]
  | none => rw [jumpStep_of_none_pos h]; split_ifs <;> omega

/-- Lexicographic weight `(∑ X_i, ∑ (i + 1) * π_i)` that strictly increases under every jump. -/
def configWeight {n N : ℕ} (c : Config n N) : ℤ × ℕ :=
  (∑ i : Fin n, c.1.1 i, ∑ i : Fin n, (i.1 + 1) * (c.2 i).1)

theorem configWeight_def {n N : ℕ} (c : Config n N) :
    configWeight c = (∑ i : Fin n, c.1.1 i, ∑ i : Fin n, (i.1 + 1) * (c.2 i).1) := by
  rfl

private theorem posSum_lt_of_none {n N : ℕ} {c : Config n N} {k : Fin n}
    (h : nearestWeakerIdx c k = none) :
    (configWeight c).1 < (configWeight (jumpStep c k)).1 := by
  simp only [configWeight_def]
  exact Finset.sum_lt_sum (fun i _ ↦ pos_le_jumpStep_pos c k i)
    ⟨k, Finset.mem_univ k, by rw [jumpStep_of_none_pos h]; simp [le_blockEnd c.1 k]⟩

/-- Every single-particle jump strictly increases `configWeight` lexicographically. -/
theorem configWeight_lt_jumpStep {n N : ℕ} (c : Config n N) (k : Fin n) :
    (configWeight c).1 < (configWeight (jumpStep c k)).1 ∨
      ((configWeight c).1 = (configWeight (jumpStep c k)).1 ∧
        (configWeight c).2 < (configWeight (jumpStep c k)).2) := by
  cases h : nearestWeakerIdx c k with
  | none => exact Or.inl (posSum_lt_of_none h)
  | some j =>
    right
    rcases (nearestWeakerIdx_eq_some_iff c k j).mp h with ⟨hkj, _, hsp, _⟩
    rw [jumpStep_of_some h]; refine ⟨rfl, ?_⟩
    simp only [configWeight_def, Function.comp_apply]
    have hjmem : j ∈ Finset.univ.erase k := Finset.mem_erase.mpr ⟨hkj.ne', Finset.mem_univ j⟩
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k), ← Finset.add_sum_erase _ _ hjmem,
      ← Finset.add_sum_erase _ _ (Finset.mem_univ k), ← Finset.add_sum_erase _ _ hjmem,
      Equiv.swap_apply_left, Equiv.swap_apply_right]
    have hrest : ∑ i ∈ (Finset.univ.erase k).erase j, (i.1 + 1) * (c.2 (Equiv.swap k j i)).1 =
        ∑ i ∈ (Finset.univ.erase k).erase j, (i.1 + 1) * (c.2 i).1 :=
      Finset.sum_congr rfl fun i hi ↦ by
        rw [Equiv.swap_apply_of_ne_of_ne (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
          (Finset.mem_erase.mp hi).1]
    rw [hrest]
    have h1 : k.1 < j.1 := hkj; have h2 : (c.2 j).1 < (c.2 k).1 := hsp
    set d := j.1 - k.1
    set e := (c.2 k).1 - (c.2 j).1
    have hmul : 0 < d * e := Nat.mul_pos (by omega) (by omega)
    have hj_eq : j.1 = k.1 + d := (Nat.add_sub_of_le h1.le).symm
    have hck_eq : (c.2 k).1 = (c.2 j).1 + e := (Nat.add_sub_of_le h2.le).symm
    have hsum : (k.1 + 1) * (c.2 k).1 + (j.1 + 1) * (c.2 j).1 + d * e =
        (k.1 + 1) * (c.2 j).1 + (j.1 + 1) * (c.2 k).1 := by
      rw [hj_eq, hck_eq]; ring
    omega

theorem jumpStep_ne {n N : ℕ} (c : Config n N) (k : Fin n) : jumpStep c k ≠ c := fun heq ↦ by
  rcases configWeight_lt_jumpStep c k with h | ⟨_, h⟩ <;> exact lt_irrefl _ (heq ▸ h)

theorem jumpStep_injective {n N : ℕ} (c : Config n N) : Function.Injective (jumpStep c) := by
  intro k₁ k₂ heq
  cases h₁ : nearestWeakerIdx c k₁ with
  | some j₁ =>
    cases h₂ : nearestWeakerIdx c k₂ with
    | none =>
      have hs := congrArg (fun x ↦ (configWeight x).1) heq
      rw [jumpStep_of_some h₁] at hs; exact absurd hs (posSum_lt_of_none h₂).ne
    | some j₂ =>
      rcases (nearestWeakerIdx_eq_some_iff c k₁ j₁).mp h₁ with ⟨hkj₁, _, hsp₁, _⟩
      rcases (nearestWeakerIdx_eq_some_iff c k₂ j₂).mp h₂ with ⟨hkj₂, _, hsp₂, _⟩
      rw [jumpStep_of_some h₁, jumpStep_of_some h₂] at heq
      have hw := congrFun (congrArg Prod.snd heq)
      have hne_iff : ∀ (a b : Fin n), c.2 b < c.2 a → ∀ i,
          c.2 (Equiv.swap a b i) ≠ c.2 i ↔ i = a ∨ i = b := fun a b hab i ↦
        ⟨fun hne ↦ by by_contra hn; push Not at hn
                      exact hne (by rw [Equiv.swap_apply_of_ne_of_ne hn.1 hn.2]),
         by rintro (rfl | rfl)
            · rw [Equiv.swap_apply_left]; exact hab.ne
            · rw [Equiv.swap_apply_right]; exact hab.ne'⟩
      have hm1 : k₁ = k₂ ∨ k₁ = j₂ := (hne_iff k₂ j₂ hsp₂ k₁).mp <|
        (hw k₁ ▸ (hne_iff k₁ j₁ hsp₁ k₁).mpr (Or.inl rfl))
      have hm2 : k₂ = k₁ ∨ k₂ = j₁ := (hne_iff k₁ j₁ hsp₁ k₂).mp <|
        ((hw k₂).symm ▸ (hne_iff k₂ j₂ hsp₂ k₂).mpr (Or.inl rfl))
      rcases hm1 with rfl | rfl
      · rfl
      · rcases hm2 with h | h
        · exact h.symm
        · exact absurd (h ▸ hkj₁) (not_lt.mpr hkj₂.le)
  | none =>
    cases h₂ : nearestWeakerIdx c k₂ with
    | some j₂ =>
      have hs := congrArg (fun x ↦ (configWeight x).1) heq
      rw [jumpStep_of_some h₂] at hs; exact absurd hs.symm (posSum_lt_of_none h₁).ne
    | none =>
      have hiff : ∀ i, (k₁ ≤ i ∧ i ≤ blockEnd c.1 k₁) ↔ (k₂ ≤ i ∧ i ≤ blockEnd c.1 k₂) := by
        intro i; have hi := congrFun (congrArg (fun x : Config n N ↦ x.1.1) heq) i
        rw [jumpStep_of_none_pos h₁, jumpStep_of_none_pos h₂] at hi
        by_cases hL : k₁ ≤ i ∧ i ≤ blockEnd c.1 k₁ <;>
          by_cases hR : k₂ ≤ i ∧ i ≤ blockEnd c.1 k₂
        · exact iff_of_true hL hR
        · rw [ite_eq_left_iff.mpr (fun hn ↦ absurd hL hn),
            ite_eq_right_iff.mpr (fun hp ↦ absurd hp hR)] at hi
          omega
        · rw [ite_eq_right_iff.mpr (fun hp ↦ absurd hp hL),
            ite_eq_left_iff.mpr (fun hn ↦ absurd hR hn)] at hi
          omega
        · exact iff_of_false hL hR
      exact le_antisymm ((hiff k₂).mpr ⟨le_rfl, le_blockEnd c.1 k₂⟩).1
        ((hiff k₁).mp ⟨le_rfl, le_blockEnd c.1 k₁⟩).1

/-! ### Local hidden-state rules, worked example, and remark -/

/-- Direction of motion of an active particle during a local hidden-state transition. -/
inductive MoveDir : Type
  | right
  | left
  deriving DecidableEq

/-- Hidden state during a local nearest-neighbor transition: either `settled` at a complete lattice
occupancy map, or `active` with background occupancy `occ`, moving particle species `s`, target site
`pos`, and motion direction `dir`. -/
inductive HiddenState (N : ℕ) : Type
  | settled (occ : ℤ → WithBot (Fin N))
  | active (occ : ℤ → WithBot (Fin N)) (s : Fin N) (pos : ℤ) (dir : MoveDir)

/-- One local nearest-neighbor update combining the backward-push rule (`fig889`) and the jump-over
rule (`fig88`). -/
def hiddenStep {N : ℕ} : HiddenState N → HiddenState N
  | .settled occ => .settled occ
  | .active occ s pos dir =>
    match occ pos with
    | ⊥ => .settled (Function.update occ pos ↑s)
    | (r : Fin N) =>
      if r < s then
        .active (Function.update occ pos ↑s) r
          (pos + match dir with | .right => -1 | .left => 1)
          (match dir with | .right => .left | .left => .right)
      else
        .active occ s (pos + match dir with | .right => 1 | .left => -1) dir

/-- Initial hidden state created when particle `k` vacates `c.1.1 k` and hops to `c.1.1 k + 1`. -/
noncomputable def initHidden {n N : ℕ} (c : Config n N) (k : Fin n) : HiddenState N :=
  .active (Function.update (siteOccupancy c) (c.1.1 k) ⊥) (c.2 k) (c.1.1 k + 1) .right

/-- Number of local hidden-state updates needed to realize `jumpStep c k`. -/
def hiddenStepCount {n N : ℕ} (c : Config n N) (k : Fin n) : ℕ :=
  match nearestWeakerIdx c k with
  | some j => 2 * (j.1 - k.1)
  | none => (blockEnd c.1 k).1 - k.1 + 1

private theorem hiddenStep_right_walk {n N : ℕ} (c : Config n N) (k : Fin n)
    (m : ℕ) (hm : k.1 + m ≤ (blockEnd c.1 k).1)
    (hall : ∀ i : Fin n, k < i → i.1 ≤ k.1 + m → c.2 k ≤ c.2 i) :
    hiddenStep^[m] (initHidden c k) =
      .active (Function.update (siteOccupancy c) (c.1.1 k) ⊥)
        (c.2 k) (c.1.1 k + 1 + m) .right := by
  induction m with
  | zero => simp [initHidden]
  | succ m ih =>
    rw [Function.iterate_succ_apply', ih (by omega) (fun i h1 h2 ↦ hall i h1 (by omega))]
    let i : Fin n := ⟨k.1 + 1 + m, by have := (blockEnd c.1 k).2; omega⟩
    have hi_val : i.1 = k.1 + 1 + m := rfl
    have hki : k < i := by change k.1 < k.1 + 1 + m; omega
    have hir : i ≤ blockEnd c.1 k := by change k.1 + 1 + m ≤ (blockEnd c.1 k).1; omega
    have hpos : c.1.1 i = c.1.1 k + 1 + m := by
      have := blockEnd_consec_of_le c.1 hki.le hir; omega
    have hocc : Function.update (siteOccupancy c) (c.1.1 k) ⊥ (c.1.1 k + 1 + m) = ↑(c.2 i) := by
      rw [← hpos, Function.update_of_ne (c.1.2 hki).ne', siteOccupancy_pos]
    have hle : ¬ c.2 i < c.2 k := not_lt.mpr (hall i hki (by omega))
    simp only [hiddenStep, hocc, hle, ↓reduceIte]; congr 1; push_cast; ring

private theorem hiddenStep_left_walk {n N : ℕ} (c : Config n N) {k j : Fin n}
    (hkj : k < j) (hjr : j ≤ blockEnd c.1 k) (hsp : c.2 j < c.2 k)
    (hall : ∀ i : Fin n, k < i → i < j → c.2 k ≤ c.2 i)
    (occ : ℤ → WithBot (Fin N))
    (hocc_eq : ∀ i : Fin n, k < i → i < j → occ (c.1.1 i) = ↑(c.2 i))
    (m : ℕ) (hm : m ≤ j.1 - k.1 - 1) :
    hiddenStep^[m] (.active occ (c.2 j) (c.1.1 j - 1) .left) =
      .active occ (c.2 j) (c.1.1 j - 1 - m) .left := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply', ih (by omega)]
    let i : Fin n := ⟨j.1 - 1 - m, by have := j.2; omega⟩
    have hi_val : i.1 = j.1 - 1 - m := rfl
    have hkj' : k.1 < j.1 := hkj
    have hki : k < i := by change k.1 < j.1 - 1 - m; omega
    have hij : i < j := by change j.1 - 1 - m < j.1; omega
    have hpos : c.1.1 i = c.1.1 j - 1 - m := by
      have h1 := blockEnd_consec_of_le c.1 hki.le (le_trans hij.le hjr)
      have h2 := blockEnd_consec_of_le c.1 hkj.le hjr
      omega
    have hocc : occ (c.1.1 j - 1 - m) = ↑(c.2 i) := by rw [← hpos]; exact hocc_eq i hki hij
    have hle : ¬ c.2 i < c.2 j := not_lt.mpr (lt_of_lt_of_le hsp (hall i hki hij)).le
    simp only [hiddenStep, hocc, hle, ↓reduceIte]; congr 1; push_cast; ring

private theorem siteOccupancy_jumpStep_of_none {n N : ℕ} {c : Config n N} {k : Fin n}
    (h : nearestWeakerIdx c k = none) :
    Function.update (Function.update (siteOccupancy c) (c.1.1 k) ⊥)
        (c.1.1 (blockEnd c.1 k) + 1) ↑(c.2 k) = siteOccupancy (jumpStep c k) := by
  funext x
  by_cases hxr : x = c.1.1 (blockEnd c.1 k) + 1
  · subst hxr; rw [Function.update_self]
    have hp : (jumpStep c k).1.1 (blockEnd c.1 k) = c.1.1 (blockEnd c.1 k) + 1 := by
      rw [jumpStep_of_none_pos h]; simp [le_blockEnd c.1 k]
    have hw : (jumpStep c k).2 (blockEnd c.1 k) = c.2 k := by rw [jumpStep_of_none_word h]; simp
    rw [← hp, siteOccupancy_pos, hw]
  · rw [Function.update_of_ne hxr]
    by_cases hxk : x = c.1.1 k
    · subst hxk; rw [Function.update_self]; symm; rw [siteOccupancy_eq_bot_iff]
      intro i; rw [jumpStep_of_none_pos h]
      split_ifs with hi
      · have := c.1.2.monotone hi.1; omega
      · push Not at hi
        by_cases hlt : i < k
        · exact (c.1.2 hlt).ne
        · push Not at hlt
          have := c.1.2.monotone (le_blockEnd c.1 k); have := c.1.2 (hi hlt); omega
    · rw [Function.update_of_ne hxk]
      by_cases hex : ∃ i : Fin n, c.1.1 i = x
      · rcases hex with ⟨i, rfl⟩; rw [siteOccupancy_pos]
        by_cases hin : k < i ∧ i ≤ blockEnd c.1 k
        · let i' : Fin n := ⟨i.1 - 1, by have := i.2; omega⟩
          have hi'_val : i'.1 = i.1 - 1 := rfl
          have hki : k.1 < i.1 := hin.1; have hir : i.1 ≤ (blockEnd c.1 k).1 := hin.2
          have hi'1 : k ≤ i' := by change k.1 ≤ i.1 - 1; omega
          have hi'2 : i' < blockEnd c.1 k := by change i.1 - 1 < (blockEnd c.1 k).1; omega
          have hp : (jumpStep c k).1.1 i' = c.1.1 i := by
            rw [jumpStep_of_none_pos h, ite_eq_left_iff.mpr (fun hn ↦ absurd ⟨hi'1, hi'2.le⟩ hn)]
            have h1 := blockEnd_consec_of_le c.1 hi'1 hi'2.le
            have h2 := blockEnd_consec_of_le c.1 hin.1.le hin.2
            omega
          have hw : (jumpStep c k).2 i' = c.2 i := by
            rw [jumpStep_of_none_word h, dite_eq_left ⟨hi'1, hi'2⟩]
            exact congrArg c.2 (Fin.ext (by dsimp [i']; omega))
          rw [← hp, siteOccupancy_pos, hw]
        · have hnot : ¬ (k ≤ i ∧ i ≤ blockEnd c.1 k) := fun ⟨h1, h2⟩ ↦
            (eq_or_lt_of_le h1).elim (fun e ↦ hxk (congrArg c.1.1 e.symm)) (fun lt ↦ hin ⟨lt, h2⟩)
          have hp : (jumpStep c k).1.1 i = c.1.1 i := by
            rw [jumpStep_of_none_pos h, ite_eq_right_iff.mpr fun hc ↦ absurd hc hnot]
          have hw : (jumpStep c k).2 i = c.2 i := by
            rw [jumpStep_of_none_word h, dite_eq_right fun hi ↦ hnot ⟨hi.1, hi.2.le⟩]
            split_ifs with hr
            · exact absurd ⟨hr ▸ le_blockEnd c.1 k, hr ▸ le_rfl⟩ hnot
            · rfl
          rw [← hp, siteOccupancy_pos, hw]
      · push Not at hex; rw [siteOccupancy_empty c hex]; symm; rw [siteOccupancy_eq_bot_iff]
        intro i; rw [jumpStep_of_none_pos h]
        split_ifs with hi
        · by_cases hir : i = blockEnd c.1 k
          · subst hir; exact Ne.symm hxr
          · have hi' : i.1 + 1 < n := by have := (blockEnd c.1 k).2; omega
            have hne : i.1 ≠ (blockEnd c.1 k).1 := fun e ↦ hir (Fin.ext e)
            have hle : (⟨i.1 + 1, hi'⟩ : Fin n) ≤ blockEnd c.1 k := by
              change i.1 + 1 ≤ (blockEnd c.1 k).1; have : i.1 ≤ (blockEnd c.1 k).1 := hi.2; omega
            have h1 := blockEnd_consec_of_le c.1 hi.1 hi.2
            have h2 := blockEnd_consec_of_le c.1
              (le_trans hi.1 (by change i.1 ≤ i.1 + 1; omega)) hle
            have heq : c.1.1 i + 1 = c.1.1 ⟨i.1 + 1, hi'⟩ := by dsimp at h2; omega
            rw [heq]; exact hex ⟨i.1 + 1, hi'⟩
        · exact hex i

/-- Equivalence between the local nearest-neighbor hidden-state dynamics (`fig889`, `fig88`) and
the long-range swap transition `jumpStep`. -/
theorem hiddenStep_iterate_eq_jumpStep {n N : ℕ} (c : Config n N) (k : Fin n) :
    hiddenStep^[hiddenStepCount c k] (initHidden c k) =
      .settled (siteOccupancy (jumpStep c k)) := by
  cases h : nearestWeakerIdx c k with
  | some j =>
    rcases (nearestWeakerIdx_eq_some_iff c k j).mp h with ⟨hkj, hjr, hsp, hmin⟩
    have hkj' : k.1 < j.1 := hkj; have hjr' : j.1 ≤ (blockEnd c.1 k).1 := hjr
    have hcount : hiddenStepCount c k = 1 + ((j.1 - k.1 - 1) + (1 + (j.1 - k.1 - 1))) := by
      simp only [hiddenStepCount, h]; omega
    rw [hcount]
    simp only [Function.iterate_add_apply, Function.iterate_one]
    rw [hiddenStep_right_walk c k (j.1 - k.1 - 1) (by omega)
      (fun i h1 h2 ↦ hmin i h1 (by change i.1 < j.1; omega))]
    have hc := blockEnd_consec_of_le c.1 hkj.le hjr
    have hjpos : c.1.1 k + 1 + ((j.1 - k.1 - 1 : ℕ) : ℤ) = c.1.1 j := by omega
    rw [hjpos]
    have hne : c.1.1 j ≠ c.1.1 k := (c.1.2 hkj).ne'
    have hoccj : Function.update (siteOccupancy c) (c.1.1 k) ⊥ (c.1.1 j) = ↑(c.2 j) := by
      rw [Function.update_of_ne hne, siteOccupancy_pos]
    have hpush : hiddenStep (.active (Function.update (siteOccupancy c) (c.1.1 k) ⊥)
        (c.2 k) (c.1.1 j) .right) =
        .active (Function.update (Function.update (siteOccupancy c) (c.1.1 k) ⊥)
          (c.1.1 j) ↑(c.2 k)) (c.2 j) (c.1.1 j - 1) .left := by
      simp only [hiddenStep, hoccj, hsp, ↓reduceIte]; rfl
    rw [hpush]
    set occ' := Function.update (Function.update (siteOccupancy c) (c.1.1 k) ⊥) (c.1.1 j) ↑(c.2 k)
    rw [hiddenStep_left_walk c hkj hjr hsp hmin occ' (fun i hki hij ↦ by
      simp only [occ', Function.update_of_ne (c.1.2 hij).ne,
        Function.update_of_ne (c.1.2 hki).ne', siteOccupancy_pos]) (j.1 - k.1 - 1) le_rfl]
    have hkpos : c.1.1 j - 1 - ((j.1 - k.1 - 1 : ℕ) : ℤ) = c.1.1 k := by omega
    rw [hkpos]
    have hocck : occ' (c.1.1 k) = ⊥ := by simp [occ', Function.update_of_ne hne.symm]
    simp only [hiddenStep, hocck]; congr 1; funext x; rw [jumpStep_of_some h]
    by_cases hxk : x = c.1.1 k
    · subst hxk; simp [Function.update_self, siteOccupancy_pos]
    · by_cases hxj : x = c.1.1 j
      · subst hxj; simp [occ', Function.update_of_ne hxk, siteOccupancy_pos]
      · simp only [occ', Function.update_of_ne hxk, Function.update_of_ne hxj]
        by_cases hex : ∃ m : Fin n, c.1.1 m = x
        · rcases hex with ⟨m, rfl⟩
          rw [siteOccupancy_pos, siteOccupancy_pos]
          dsimp only
          rw [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne
            (fun e ↦ hxk (congrArg c.1.1 e)) (fun e ↦ hxj (congrArg c.1.1 e))]
        · push Not at hex
          rw [siteOccupancy_empty c hex, siteOccupancy_empty (c.1, c.2 ∘ Equiv.swap k j) hex]
  | none =>
    have hall := (nearestWeakerIdx_eq_none_iff c k).mp h
    have hkr : k.1 ≤ (blockEnd c.1 k).1 := le_blockEnd c.1 k
    simp only [hiddenStepCount, h]; rw [Function.iterate_succ_apply']
    rw [hiddenStep_right_walk c k ((blockEnd c.1 k).1 - k.1) (by omega)
      (fun i h1 h2 ↦ hall i h1 (by change i.1 ≤ (blockEnd c.1 k).1; omega))]
    have hc := blockEnd_consec c.1 k
    have hrpos : c.1.1 k + 1 + (((blockEnd c.1 k).1 - k.1 : ℕ) : ℤ) =
        c.1.1 (blockEnd c.1 k) + 1 := by omega
    rw [hrpos]
    have hne : c.1.1 (blockEnd c.1 k) + 1 ≠ c.1.1 k := by
      have := c.1.2.monotone (le_blockEnd c.1 k); omega
    have hbot : Function.update (siteOccupancy c) (c.1.1 k) ⊥ (c.1.1 (blockEnd c.1 k) + 1) = ⊥ := by
      rw [Function.update_of_ne hne, siteOccupancy_blockEnd_succ_eq_bot]
    simp only [hiddenStep, hbot]
    exact congrArg HiddenState.settled (siteOccupancy_jumpStep_of_none h)

/-- Explicit verification of the three-particle long-range swap `(x, x+1, x+2, 231) ↦
(x, x+1, x+2, 132)` and its local hidden-state decomposition
(`fig0811A`, `fig0811B`, `fig0811C`). -/
theorem example_2_1 {N : ℕ} (hN : 3 ≤ N) (x : ℤ) :
    let X : OrderedPos 3 :=
      ⟨![x, x + 1, x + 2], by intro a b hab; fin_cases a <;> fin_cases b <;> simp_all⟩
    let π₀ : Word 3 N := ![⟨1, by omega⟩, ⟨2, by omega⟩, ⟨0, by omega⟩]
    let π₁ : Word 3 N := ![⟨0, by omega⟩, ⟨2, by omega⟩, ⟨1, by omega⟩]
    jumpStep (X, π₀) ⟨0, by omega⟩ = (X, π₁) ∧
      hiddenStep^[4] (initHidden (X, π₀) ⟨0, by omega⟩) = .settled (siteOccupancy (X, π₁)) := by
  intro X π₀ π₁
  have hbe : blockEnd X ⟨0, by omega⟩ = ⟨2, by omega⟩ :=
    le_antisymm (Fin.le_last _) (Finset.le_max' _ _ (by simp [X]))
  have hnw : nearestWeakerIdx (X, π₀) ⟨0, by omega⟩ = some ⟨2, by omega⟩ := by
    rw [nearestWeakerIdx_eq_some_iff]
    refine ⟨by simp, hbe ▸ le_rfl, by simp [π₀], fun i h0 h2 ↦ ?_⟩
    fin_cases i <;> simp_all [π₀]
  have hj : jumpStep (X, π₀) ⟨0, by omega⟩ = (X, π₁) := by
    rw [jumpStep_of_some hnw]
    refine Prod.ext rfl (funext fun i ↦ ?_)
    have hs1 : Equiv.swap (0 : Fin 3) 2 1 = 1 := by decide
    fin_cases i
    · simp [π₀, π₁]
    · dsimp [π₀, π₁]
      change π₀ (Equiv.swap (0 : Fin 3) 2 1) = π₁ 1
      rw [hs1]; rfl
    · simp [π₀, π₁]
  refine ⟨hj, ?_⟩
  have hcount : hiddenStepCount (X, π₀) ⟨0, by omega⟩ = 4 := by
    rw [hiddenStepCount, hnw]; rfl
  rw [← hcount, ← hj]
  exact hiddenStep_iterate_eq_jumpStep (X, π₀) ⟨0, by omega⟩

/-- Same-species jump-over behavior: when particle `k` jumps onto an adjacent site occupied by an
identical species, it does not swap with its immediate neighbor and immediately skips to
`c.1.1 k + 2`. -/
theorem remark_2_1_same_species_jump_over {n N : ℕ} (c : Config n N) (k : Fin n)
    (hk : k.1 + 1 < n) (hadj : c.1.1 ⟨k.1 + 1, hk⟩ = c.1.1 k + 1)
    (heq : c.2 ⟨k.1 + 1, hk⟩ = c.2 k) :
    nearestWeakerIdx c k ≠ some ⟨k.1 + 1, hk⟩ ∧
      hiddenStep (initHidden c k) =
        .active (Function.update (siteOccupancy c) (c.1.1 k) ⊥)
          (c.2 k) (c.1.1 k + 2) .right := by
  refine ⟨fun h ↦ lt_irrefl _ (heq ▸ ((nearestWeakerIdx_eq_some_iff c k _).mp h).2.2.1), ?_⟩
  have hocc : Function.update (siteOccupancy c) (c.1.1 k) ⊥ (c.1.1 k + 1) = ↑(c.2 k) := by
    rw [← hadj, Function.update_of_ne (by omega), siteOccupancy_pos, heq]
  simp only [initHidden, hiddenStep, hocc, lt_irrefl, ↓reduceIte]; congr 1; ring

end Papers.arxiv_2509_00830
