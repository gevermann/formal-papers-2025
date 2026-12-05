module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kaimei Huang, Sherry H. F. Yan, "Further
   results on $r$-Euler-Mahonian statistics", arXiv:2501.12083,
   https://arxiv.org/abs/2501.12083v1, DOI: https://doi.org/10.1016/j.aam.2025.102882. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_12083.DenLabel

/-!
# The $g$-Gap-$(g+\ell)$-Level-Den-Labeling, Remark 4.1, and Domain Partitions

This module defines the $g$-gap-$(g+\ell)$-level-den-labeling `addLevelDenLabel`, proves its
coincidence with `denLabel` and `Equiv.Perm.gapLevelLiuLabel` on `prefixA` and spaces
`ℓ - 1 ≤ p.val` (Remark 4.1), and defines the four-way and three-way domain partition predicates
`InDomainX`, `InDomainY`, `InDomainZ`, `InDomainW`, and `InDomainYStar`.

## Main declarations

* `addLevelDenLabelFun`, `addLevelDenLabel`, `addLevelDenLabel_apply`,
  `addLevelDenLabel_apply_ge`, `addLevelDenLabel_apply_last`, `addLevelDenLabel_symm_zero`,
  `addLevelDenLabel_apply_excl`, `addLevelDenLabel_apply_prefixBStar`,
  `addLevelDenLabel_apply_rem`, `addLevelDenLabel_le_threshold_iff`.
* `addLevelDenLabel_eq_denLabel_of_mem_prefixA`, `addLevelDenLabel_eq_denLabel_of_ge`,
  `denLabel_eq_gapLevelLiuLabel_of_ge`, `addLevelDenLabel_eq_gapLevelLiuLabel_of_ge`: Remark 4.1
  and agreement with Liu's labeling.
* `InDomainX`, `InDomainY`, `InDomainZ`, `InDomainW`, `InDomainYStar`: domain partitions with
  exhaustiveness and mutual disjointness.

## Source correspondence

- `main.tex` (`arXiv:2501.12083v1`):
  - L499, L1275, L1561: domain sets $\mathcal{X}_{n,g,\ell}$, $\mathcal{Y}_{n,g,\ell}$,
    $\mathcal{Z}_{n,g,\ell}$, $\mathcal{W}_{n,g,\ell}$, $\mathcal{Y}^*_{n,g,\ell}$.
  - L1524--1530, L1542--1544: $g$-gap-$(g+\ell)$-level-den-labeling and
    Remark 4.1.

## Formalization Notes

None for the definitions in this module.
-/

public section

open Equiv

namespace Papers.arxiv_2501_12083

private lemma card_filter_lt_add_one_add_card_filter_gt {α : Type*} [LinearOrder α]
    (T : Finset α) {x : α} (hx : x ∈ T) :
    (T.filter fun y ↦ y < x).card + 1 + (T.filter fun y ↦ x < y).card = T.card := by
  have hsplit := Finset.card_filter_add_card_filter_not (s := T) (p := fun y ↦ y < x)
  rw [show (T.filter fun y ↦ ¬ (y < x)) = insert x (T.filter fun y ↦ x < y) from by
    ext y; simp only [Finset.mem_filter, Finset.mem_insert]
    exact ⟨fun ⟨hy, hnot⟩ ↦ (eq_or_lt_of_le (not_lt.mp hnot)).elim (Or.inl ∘ Eq.symm)
        (fun h ↦ Or.inr ⟨hy, h⟩),
      by rintro (rfl | ⟨hy, h⟩) <;> [exact ⟨hx, lt_irrefl _⟩; exact ⟨hy, lt_asymm h⟩]⟩,
    Finset.card_insert_of_notMem (by simp)] at hsplit; omega

private lemma card_filter_lt_injOn {α : Type*} [LinearOrder α] (T : Finset α)
    {x y : α} (hx : x ∈ T) (hy : y ∈ T)
    (h : (T.filter fun z ↦ z < x).card = (T.filter fun z ↦ z < y).card) : x = y := by
  have hlt : ∀ {a b : α}, a ∈ T → a < b →
      (T.filter fun z ↦ z < a).card < (T.filter fun z ↦ z < b).card := fun {a b} ha hab ↦
    Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
      ⟨fun z hz ↦ Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hz).1,
          lt_trans (Finset.mem_filter.mp hz).2 hab⟩,
        fun heq ↦ by
          have ha' : a ∈ T.filter fun z ↦ z < b := Finset.mem_filter.mpr ⟨ha, hab⟩
          rw [← heq] at ha'; exact lt_irrefl a (Finset.mem_filter.mp ha').2⟩)
  rcases lt_trichotomy x y with hxy | rfl | hyx
  · exact absurd h (hlt hx hxy).ne
  · rfl
  · exact absurd h.symm (hlt hy hyx).ne

private lemma card_filter_gt_injOn {α : Type*} [LinearOrder α] (T : Finset α)
    {x y : α} (hx : x ∈ T) (hy : y ∈ T)
    (h : (T.filter fun z ↦ x < z).card = (T.filter fun z ↦ y < z).card) : x = y := by
  have hx' := card_filter_lt_add_one_add_card_filter_gt T hx
  have hy' := card_filter_lt_add_one_add_card_filter_gt T hy
  exact card_filter_lt_injOn T hx hy (by omega)

section AddLevelLabel

variable {m : ℕ}

/-- Underlying function of `addLevelDenLabel` ($g$-gap-$(g+\ell)$-level-den-labeling). -/
def addLevelDenLabelFun (π : Perm (Fin m)) (g ℓ : ℕ) (hg : 1 ≤ g) (hℓ : 1 ≤ ℓ)
    (hn : g + ℓ ≤ m + 1) (p : Fin (m + 1)) : Fin (m + 1) :=
  if hp : m + 1 - g ≤ p.val then ⟨m - p.val, by omega⟩
  else if hgl : ℓ - 1 ≤ p.val ∧
      (⟨p.val + g - 1, by omega⟩ : Fin m) ∈ π.gGapLevelExcl g (g + ℓ) then
    ⟨g + ((π.gGapLevelExcl g (g + ℓ)).filter fun w ↦ ⟨p.val + g - 1, by omega⟩ < w).card, by
      have := card_filter_lt_add_one_add_card_filter_gt (π.gGapLevelExcl g (g + ℓ)) hgl.2
      have := Perm.card_gGapLevelExcl_le (g := g) (ℓ := g + ℓ) π; omega⟩
  else if hBS : ∃ hlt : p.val < m, (⟨p.val, hlt⟩ : Fin m) ∈ prefixBStar π g ℓ then
    ⟨g + (π.gGapLevelExcl g (g + ℓ)).card +
        ((prefixBStar π g ℓ).filter fun j ↦ j < ⟨p.val, hBS.1⟩).card, by
      have := card_filter_lt_add_one_add_card_filter_gt (prefixBStar π g ℓ) hBS.2
      have := card_prefixBStar_add_card_gapLevelExcl_add π hg hn
      have := gapLevelExc_add_le_m π hg hℓ hn; omega⟩
  else
    ⟨π.gGapLevelExcedanceCount g ℓ + g + ℓ - 1 +
        ((denRemSpaces π g ℓ).filter fun q ↦ q < p).card, by
      have hrem : p ∈ denRemSpaces π g ℓ :=
        (mem_denRemSpaces_iff π g ℓ p).mpr ⟨Nat.lt_of_not_ge hp, fun i hiBS heq ↦ by
          have hpi : p.val = i.val := (congrArg Fin.val heq).symm
          exact hBS ⟨by omega, (show (⟨p.val, by omega⟩ : Fin m) = i from Fin.ext hpi) ▸ hiBS⟩,
        fun v hv heq ↦ by
          rw [Perm.mem_gGapLevelExcl_iff_symm] at hv
          exact hgl ⟨by omega,
            (show (⟨p.val + g - 1, by omega⟩ : Fin m) = v from Fin.ext (by dsimp; omega)) ▸
              (Perm.mem_gGapLevelExcl_iff_symm π g (g + ℓ) v).mpr hv⟩⟩
      have := card_filter_lt_add_one_add_card_filter_gt (denRemSpaces π g ℓ) hrem
      have := card_denRemSpaces π hg hℓ hn; omega⟩

private lemma addLevelDenLabelFun_injective (π : Perm (Fin m)) {g ℓ : ℕ} (hg : 1 ≤ g) (hℓ : 1 ≤ ℓ)
    (hn : g + ℓ ≤ m + 1) : Function.Injective (addLevelDenLabelFun π g ℓ hg hℓ hn) := by
  have hBS := card_prefixBStar_add_card_gapLevelExcl_add π hg hn
  intro p₁ p₂ h
  have hv_eq := congrArg Fin.val h; simp only [addLevelDenLabelFun] at hv_eq
  split_ifs at hv_eq with hp₁ hp₂ hgl₂ hBS₂ hgl₁ hp₂' hgl₂' hBS₂' hBS₁ hp₂'' hgl₂'' hBS₂''
    hp₂''' hgl₂''' hBS₂'''
  all_goals dsimp at hv_eq
  · exact Fin.ext (by omega)
  · omega
  · omega
  · omega
  · omega
  · have heq := card_filter_gt_injOn (π.gGapLevelExcl g (g + ℓ)) hgl₁.2 hgl₂'.2 (by omega)
    have hval := congrArg Fin.val heq; dsimp at hval; exact Fin.ext (by omega)
  · have := card_filter_lt_add_one_add_card_filter_gt (π.gGapLevelExcl g (g + ℓ)) hgl₁.2; omega
  · have := card_filter_lt_add_one_add_card_filter_gt (π.gGapLevelExcl g (g + ℓ)) hgl₁.2; omega
  · omega
  · have := card_filter_lt_add_one_add_card_filter_gt (π.gGapLevelExcl g (g + ℓ)) hgl₂''.2
    omega
  · have hfin := card_filter_lt_injOn (prefixBStar π g ℓ) hBS₁.2 hBS₂''.2 (by omega)
    exact Fin.ext (by simpa using congrArg Fin.val hfin)
  · have := card_filter_lt_add_one_add_card_filter_gt (prefixBStar π g ℓ) hBS₁.2; omega
  · omega
  · have := card_filter_lt_add_one_add_card_filter_gt (π.gGapLevelExcl g (g + ℓ)) hgl₂'''.2
    omega
  · have := card_filter_lt_add_one_add_card_filter_gt (prefixBStar π g ℓ) hBS₂'''.2; omega
  · have mkRem : ∀ {p : Fin (m + 1)} (hp : ¬ m + 1 - g ≤ p.val),
        ¬ (ℓ - 1 ≤ p.val ∧
            (⟨p.val + g - 1, by omega⟩ : Fin m) ∈ π.gGapLevelExcl g (g + ℓ)) →
        (¬ ∃ hlt : p.val < m, (⟨p.val, hlt⟩ : Fin m) ∈ prefixBStar π g ℓ) →
        p ∈ denRemSpaces π g ℓ := fun {p} hp hgl hBS ↦
      (mem_denRemSpaces_iff π g ℓ p).mpr ⟨Nat.lt_of_not_ge hp, fun i hiBS heq ↦ by
        have hpi : p.val = i.val := (congrArg Fin.val heq).symm
        exact hBS ⟨by omega, (show (⟨p.val, by omega⟩ : Fin m) = i from Fin.ext hpi) ▸ hiBS⟩,
      fun v hv heq ↦ by
        rw [Perm.mem_gGapLevelExcl_iff_symm] at hv
        exact hgl ⟨by omega,
          (show (⟨p.val + g - 1, by omega⟩ : Fin m) = v from Fin.ext (by dsimp; omega)) ▸
            (Perm.mem_gGapLevelExcl_iff_symm π g (g + ℓ) v).mpr hv⟩⟩
    exact card_filter_lt_injOn (denRemSpaces π g ℓ) (mkRem hp₁ hgl₁ hBS₁)
      (mkRem hp₂''' hgl₂''' hBS₂''') (by omega)

/-- The $g$-gap-$(g+\ell)$-level-den-labeling `Perm (Fin (m + 1))` of the index sequence of
`π : Perm (Fin m)` for `1 ≤ g`, `1 ≤ ℓ`, and `g + ℓ ≤ m + 1`. -/
noncomputable def addLevelDenLabel (π : Perm (Fin m)) (g ℓ : ℕ) (hg : 1 ≤ g) (hℓ : 1 ≤ ℓ)
    (hn : g + ℓ ≤ m + 1) : Perm (Fin (m + 1)) :=
  Equiv.ofBijective (addLevelDenLabelFun π g ℓ hg hℓ hn)
    ((Nat.bijective_iff_injective_and_card _).mpr ⟨addLevelDenLabelFun_injective π hg hℓ hn, rfl⟩)

theorem addLevelDenLabel_apply (π : Perm (Fin m)) {g ℓ : ℕ} (hg : 1 ≤ g) (hℓ : 1 ≤ ℓ)
    (hn : g + ℓ ≤ m + 1) (p : Fin (m + 1)) :
    addLevelDenLabel π g ℓ hg hℓ hn p = addLevelDenLabelFun π g ℓ hg hℓ hn p := by rfl

/-- Case 1 of `addLevelDenLabel`: rightmost `g` spaces `m + 1 - g ≤ p.val`. -/
theorem addLevelDenLabel_apply_ge (π : Perm (Fin m)) {g ℓ : ℕ} (hg : 1 ≤ g) (hℓ : 1 ≤ ℓ)
    (hn : g + ℓ ≤ m + 1) {p : Fin (m + 1)} (hp : m + 1 - g ≤ p.val) :
    (addLevelDenLabel π g ℓ hg hℓ hn p).val = m - p.val := by
  rw [addLevelDenLabel_apply, addLevelDenLabelFun, dite_eq_left hp]

@[simp, grind =]
theorem addLevelDenLabel_apply_last (π : Perm (Fin m)) {g ℓ : ℕ} (hg : 1 ≤ g) (hℓ : 1 ≤ ℓ)
    (hn : g + ℓ ≤ m + 1) : addLevelDenLabel π g ℓ hg hℓ hn (Fin.last m) = 0 := by
  ext; rw [addLevelDenLabel_apply_ge π hg hℓ hn (by simp only [Fin.val_last]; omega)]; simp

@[simp, grind =]
theorem addLevelDenLabel_symm_zero (π : Perm (Fin m)) {g ℓ : ℕ} (hg : 1 ≤ g) (hℓ : 1 ≤ ℓ)
    (hn : g + ℓ ≤ m + 1) : (addLevelDenLabel π g ℓ hg hℓ hn).symm 0 = Fin.last m :=
  (addLevelDenLabel π g ℓ hg hℓ hn).injective (by simp)

/-- Case 2 of `addLevelDenLabel`: excedance space `⟨v.val + 1 - g, _⟩` for
`v ∈ π.gGapLevelExcl g (g + ℓ)`. -/
theorem addLevelDenLabel_apply_excl (π : Perm (Fin m)) {g ℓ : ℕ} (hg : 1 ≤ g) (hℓ : 1 ≤ ℓ)
    (hn : g + ℓ ≤ m + 1) {v : Fin m} (hv : v ∈ π.gGapLevelExcl g (g + ℓ))
    (hbound : v.val + 1 - g < m + 1 := by omega) :
    (addLevelDenLabel π g ℓ hg hℓ hn ⟨v.val + 1 - g, hbound⟩).val =
      g + ((π.gGapLevelExcl g (g + ℓ)).filter fun w ↦ v < w).card := by
  have hvs := (Perm.mem_gGapLevelExcl_iff_symm π g (g + ℓ) v).mp hv
  rw [addLevelDenLabel_apply, addLevelDenLabelFun]
  have hnot_hi : ¬ m + 1 - g ≤ (⟨v.val + 1 - g, hbound⟩ : Fin (m + 1)).val := by dsimp; omega
  have hveq : (⟨v.val + 1 - g + g - 1, by omega⟩ : Fin m) = v := Fin.ext (by dsimp; omega)
  have hcond : ℓ - 1 ≤ (⟨v.val + 1 - g, hbound⟩ : Fin (m + 1)).val ∧
      (⟨(⟨v.val + 1 - g, hbound⟩ : Fin (m + 1)).val + g - 1, by omega⟩ : Fin m) ∈
        π.gGapLevelExcl g (g + ℓ) := ⟨by dsimp; omega, by simpa [hveq] using hv⟩
  rw [dite_eq_right hnot_hi, dite_eq_left hcond]; simp [hveq]

/-- Case 3 of `addLevelDenLabel`: index `i ∈ prefixBStar π g ℓ`. -/
theorem addLevelDenLabel_apply_prefixBStar (π : Perm (Fin m)) {g ℓ : ℕ} (hg : 1 ≤ g) (hℓ : 1 ≤ ℓ)
    (hn : g + ℓ ≤ m + 1) {i : Fin m} (hi : i ∈ prefixBStar π g ℓ) :
    (addLevelDenLabel π g ℓ hg hℓ hn i.castSucc).val =
      g + (π.gGapLevelExcl g (g + ℓ)).card +
        ((prefixBStar π g ℓ).filter fun j ↦ j < i).card := by
  have hi' := (mem_prefixBStar_iff π g ℓ i).mp hi
  rw [addLevelDenLabel_apply, addLevelDenLabelFun]
  have hnot_hi : ¬ m + 1 - g ≤ i.castSucc.val := by dsimp; omega
  have hnot_gl : ¬ (ℓ - 1 ≤ i.castSucc.val ∧
      (⟨i.castSucc.val + g - 1, by omega⟩ : Fin m) ∈ π.gGapLevelExcl g (g + ℓ)) := by
    rintro ⟨h1, _⟩; dsimp at h1; omega
  have hcond : ∃ hlt : i.castSucc.val < m, (⟨i.castSucc.val, hlt⟩ : Fin m) ∈ prefixBStar π g ℓ :=
    ⟨i.isLt, hi⟩
  rw [dite_eq_right hnot_hi, dite_eq_right hnot_gl, dite_eq_left hcond]; rfl

/-- Case 4 of `addLevelDenLabel`: remaining space `p ∈ denRemSpaces π g ℓ`. -/
theorem addLevelDenLabel_apply_rem (π : Perm (Fin m)) {g ℓ : ℕ} (hg : 1 ≤ g) (hℓ : 1 ≤ ℓ)
    (hn : g + ℓ ≤ m + 1) {p : Fin (m + 1)} (hp : p ∈ denRemSpaces π g ℓ) :
    (addLevelDenLabel π g ℓ hg hℓ hn p).val =
      π.gGapLevelExcedanceCount g ℓ + g + ℓ - 1 +
        ((denRemSpaces π g ℓ).filter fun q ↦ q < p).card := by
  have hcompl := (mem_denRemSpaces_iff π g ℓ p).mp hp
  rw [addLevelDenLabel_apply, addLevelDenLabelFun]
  have hnot_hi : ¬ m + 1 - g ≤ p.val := Nat.not_le_of_gt hcompl.1
  have hnot_gl : ¬ (ℓ - 1 ≤ p.val ∧
      (⟨p.val + g - 1, by omega⟩ : Fin m) ∈ π.gGapLevelExcl g (g + ℓ)) := by
    rintro ⟨_, hv⟩; exact hcompl.2.2 _ hv (by dsimp; omega)
  have hnot_BS : ¬ ∃ hlt : p.val < m, (⟨p.val, hlt⟩ : Fin m) ∈ prefixBStar π g ℓ := by
    rintro ⟨hlt, hBS⟩; exact hcompl.2.1 ⟨p.val, hlt⟩ hBS (Fin.ext rfl)
  rw [dite_eq_right hnot_hi, dite_eq_right hnot_gl, dite_eq_right hnot_BS]

/-- Threshold characterization for `addLevelDenLabel`. -/
theorem addLevelDenLabel_le_threshold_iff (π : Perm (Fin m)) {g ℓ : ℕ} (hg : 1 ≤ g) (hℓ : 1 ≤ ℓ)
    (hn : g + ℓ ≤ m + 1) (p : Fin (m + 1)) :
    (addLevelDenLabel π g ℓ hg hℓ hn p).val ≤ π.gGapLevelExcedanceCount g ℓ + g + ℓ - 2 ↔
      p ∉ denRemSpaces π g ℓ := by
  have hBS := card_prefixBStar_add_card_gapLevelExcl_add π hg hn
  by_cases hrem : p ∈ denRemSpaces π g ℓ
  · rw [addLevelDenLabel_apply_rem π hg hℓ hn hrem]
    exact ⟨fun hle ↦ by omega, fun hnot ↦ absurd hrem hnot⟩
  · simp only [hrem, not_false_eq_true, iff_true]
    by_cases hhi : m + 1 - g ≤ p.val
    · rw [addLevelDenLabel_apply_ge π hg hℓ hn hhi]; omega
    · have hplt : p.val < m + 1 - g := Nat.lt_of_not_ge hhi
      by_cases hbs : ∃ i ∈ prefixBStar π g ℓ, i.castSucc = p
      · rcases hbs with ⟨i, hiBS, rfl⟩
        rw [addLevelDenLabel_apply_prefixBStar π hg hℓ hn hiBS]
        have := card_filter_lt_add_one_add_card_filter_gt (prefixBStar π g ℓ) hiBS; omega
      · push Not at hbs
        have he : ∃ v ∈ π.gGapLevelExcl g (g + ℓ), v.val + 1 - g = p.val := by
          by_contra hnot; push Not at hnot
          exact hrem ((mem_denRemSpaces_iff π g ℓ p).mpr ⟨hplt, hbs, hnot⟩)
        rcases he with ⟨v, hv, hveq⟩
        have hp_eq : p = ⟨v.val + 1 - g, by omega⟩ := Fin.ext hveq.symm
        rw [hp_eq, addLevelDenLabel_apply_excl π hg hℓ hn hv]
        have := card_filter_lt_add_one_add_card_filter_gt (π.gGapLevelExcl g (g + ℓ)) hv; omega

/-- Coincidence of `addLevelDenLabel` and `denLabel` on `prefixA`. -/
theorem addLevelDenLabel_eq_denLabel_of_mem_prefixA (π : Perm (Fin m)) {g ℓ : ℕ} (hg : 1 ≤ g)
    (hℓ : 1 ≤ ℓ) (hn : g + ℓ ≤ m + 1) {x : Fin m} (hx : x ∈ prefixA π g ℓ) :
    addLevelDenLabel π g ℓ hg hℓ hn x.castSucc = denLabel π g ℓ hg hℓ hn x.castSucc := by
  have hrem : x.castSucc ∈ denRemSpaces π g ℓ :=
    (mem_denRemSpaces_iff_cases π hℓ hn _).mpr (Or.inl ⟨x, hx, rfl⟩)
  exact Fin.ext (by rw [addLevelDenLabel_apply_rem π hg hℓ hn hrem,
    denLabel_apply_rem π hg hℓ hn hrem])

/-- Coincidence of `addLevelDenLabel` and `denLabel` on all spaces `p` with `ℓ - 1 ≤ p.val`. -/
theorem addLevelDenLabel_eq_denLabel_of_ge (π : Perm (Fin m)) {g ℓ : ℕ} (hg : 1 ≤ g) (hℓ : 1 ≤ ℓ)
    (hn : g + ℓ ≤ m + 1) {p : Fin (m + 1)} (hp : ℓ - 1 ≤ p.val) :
    addLevelDenLabel π g ℓ hg hℓ hn p = denLabel π g ℓ hg hℓ hn p := by
  apply Fin.ext
  by_cases hhi : m + 1 - g ≤ p.val
  · rw [addLevelDenLabel_apply_ge π hg hℓ hn hhi, denLabel_apply_ge π hg hℓ hn hhi]
  · have hplt : p.val < m + 1 - g := Nat.lt_of_not_ge hhi
    by_cases hv : (⟨p.val + g - 1, by omega⟩ : Fin m) ∈ π.gGapLevelExcl g (g + ℓ)
    · let v : Fin m := ⟨p.val + g - 1, by omega⟩
      have hvs := (Perm.mem_gGapLevelExcl_iff_symm π g (g + ℓ) v).mp hv
      have hp_eq : p = ⟨v.val + 1 - g, by omega⟩ := Fin.ext (by dsimp [v]; omega)
      have hv_sp : denExclSpace π g ℓ v = p := by
        rw [denExclSpace_of_ge π g ℓ hvs.2]; exact hp_eq.symm
      have hL : (addLevelDenLabel π g ℓ hg hℓ hn p).val =
          g + ((π.gGapLevelExcl g (g + ℓ)).filter fun w ↦ v < w).card := by
        rw [hp_eq]; exact addLevelDenLabel_apply_excl π hg hℓ hn hv (by omega)
      have hR : (denLabel π g ℓ hg hℓ hn p).val =
          g + ((π.gGapLevelExcl g ℓ).filter fun w ↦ v < w).card := by
        rw [← hv_sp]
        exact denLabel_apply_excl π hg hℓ hn (gapLevelExcl_add_subset π g ℓ hv)
      rw [hL, hR]; congr 2; ext w
      simp only [Finset.mem_filter, Perm.mem_gGapLevelExcl_iff_symm, Fin.lt_def]; omega
    · have hrem : p ∈ denRemSpaces π g ℓ :=
        (mem_denRemSpaces_iff_cases π hℓ hn p).mpr (Or.inr ⟨hp, hplt, fun v hvE _ ↦ by
          have := (Perm.mem_gGapLevelExcl_iff_symm π g (g + ℓ) v).mp hvE
          exact hv ((show (⟨p.val + g - 1, by omega⟩ : Fin m) = v from Fin.ext (by dsimp; omega))
            ▸ hvE)⟩)
      rw [addLevelDenLabel_apply_rem π hg hℓ hn hrem, denLabel_apply_rem π hg hℓ hn hrem]

/-- On every space `p` with `ℓ - 1 ≤ p.val`, `denLabel π g ℓ` agrees with Liu's labeling
`π.gapLevelLiuLabel g (g + ℓ)`. -/
theorem denLabel_eq_gapLevelLiuLabel_of_ge (π : Perm (Fin m)) {g ℓ : ℕ} (hg : 1 ≤ g) (hℓ : 1 ≤ ℓ)
    (hn : g + ℓ ≤ m + 1) {p : Fin (m + 1)} (hp : ℓ - 1 ≤ p.val) :
    denLabel π g ℓ hg hℓ hn p =
      π.gapLevelLiuLabel g (g + ℓ) hg (by omega) (by rw [max_le_iff]; omega) p := by
  rw [← addLevelDenLabel_eq_denLabel_of_ge π hg hℓ hn hp]
  apply Fin.ext
  by_cases hhi : m + 1 - g ≤ p.val
  · rw [addLevelDenLabel_apply_ge π hg hℓ hn hhi,
      Perm.gapLevelLiuLabel_apply_ge π hg (by omega) (by rw [max_le_iff]; omega) hhi]
  · have hplt : p.val < m + 1 - g := Nat.lt_of_not_ge hhi
    by_cases hv : (⟨p.val + g - 1, by omega⟩ : Fin m) ∈ π.gGapLevelExcl g (g + ℓ)
    · let v : Fin m := ⟨p.val + g - 1, by omega⟩
      have hvs := (Perm.mem_gGapLevelExcl_iff_symm π g (g + ℓ) v).mp hv
      have hp_eq : p = ⟨v.val + 1 - g, by omega⟩ := Fin.ext (by dsimp [v]; omega)
      have hL : (addLevelDenLabel π g ℓ hg hℓ hn p).val =
          g + ((π.gGapLevelExcl g (g + ℓ)).filter fun w ↦ v < w).card := by
        rw [hp_eq]; exact addLevelDenLabel_apply_excl π hg hℓ hn hv (by omega)
      have hR : (π.gapLevelLiuLabel g (g + ℓ) hg (by omega) (by rw [max_le_iff]; omega) p).val =
          g + ((π.gGapLevelExcl g (g + ℓ)).filter fun w ↦ v < w).card := by
        rw [congrArg (π.gapLevelLiuLabel g (g + ℓ) hg (by omega) (by rw [max_le_iff]; omega)) hp_eq]
        exact Perm.gapLevelLiuLabel_apply_excl π hg (by omega) (by rw [max_le_iff]; omega) hv
          (by omega)
      rw [hL, hR]
    · have hnotE : ∀ v ∈ π.gGapLevelExcl g (g + ℓ), v.val + 1 - g ≠ p.val := fun v hvE _ ↦ by
        have := (Perm.mem_gGapLevelExcl_iff_symm π g (g + ℓ) v).mp hvE
        exact hv ((show (⟨p.val + g - 1, by omega⟩ : Fin m) = v from Fin.ext (by dsimp; omega))
          ▸ hvE)
      have hrem : p ∈ denRemSpaces π g ℓ :=
        (mem_denRemSpaces_iff_cases π hℓ hn p).mpr (Or.inr ⟨hp, hplt, hnotE⟩)
      rw [addLevelDenLabel_apply_rem π hg hℓ hn hrem,
        Perm.gapLevelLiuLabel_apply_rem π hg (by omega) (by rw [max_le_iff]; omega) hplt hnotE]
      let S2 : Finset (Fin (m + 1)) := Finset.univ.filter fun q : Fin (m + 1) ↦
        ℓ - 1 ≤ q.val ∧ q < p ∧ ∀ v ∈ π.gGapLevelExcl g (g + ℓ), v.val + 1 - g ≠ q.val
      have hsplit_den : ((denRemSpaces π g ℓ).filter fun q ↦ q < p).card =
          (prefixA π g ℓ).card + S2.card := by
        let S1 : Finset (Fin (m + 1)) := (prefixA π g ℓ).map Fin.castSuccEmb
        have hd : Disjoint S1 S2 := Finset.disjoint_left.mpr fun q hq1 hq2 ↦ by
          rcases Finset.mem_map.mp hq1 with ⟨i, hiA, rfl⟩
          have := ((mem_prefixA_iff π g ℓ i).mp hiA).2
          have := (Finset.mem_filter.mp hq2).2.1; dsimp at this; omega
        have heq : (denRemSpaces π g ℓ).filter (fun q ↦ q < p) = S1 ∪ S2 := by
          ext q; simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_map,
            Fin.castSuccEmb_apply, Finset.mem_univ, true_and, mem_denRemSpaces_iff_cases π hℓ hn,
            S1, S2]
          constructor
          · rintro ⟨⟨i, hiA, rfl⟩ | ⟨hqℓ, _, hqE⟩, hqp⟩
            · exact Or.inl ⟨i, hiA, rfl⟩
            · exact Or.inr ⟨hqℓ, hqp, hqE⟩
          · rintro (⟨i, hiA, rfl⟩ | ⟨hqℓ, hqp, hqE⟩)
            · have := ((mem_prefixA_iff π g ℓ i).mp hiA).2
              exact ⟨Or.inl ⟨i, hiA, rfl⟩, Fin.lt_def.mpr (by dsimp; omega)⟩
            · exact ⟨Or.inr ⟨hqℓ, lt_trans hqp hplt, hqE⟩, hqp⟩
        rw [heq, Finset.card_union_of_disjoint hd, Finset.card_map]
      have hsplit_liu : (Finset.univ.filter fun q : Fin (m + 1) ↦
            q < p ∧ ∀ v ∈ π.gGapLevelExcl g (g + ℓ), v.val + 1 - g ≠ q.val).card =
          (ℓ - 1) + S2.card := by
        let T1 : Finset (Fin (m + 1)) := Finset.univ.filter fun q : Fin (m + 1) ↦ q.val < ℓ - 1
        have hd : Disjoint T1 S2 := Finset.disjoint_left.mpr fun q hq1 hq2 ↦ by
          have := (Finset.mem_filter.mp hq1).2; have := (Finset.mem_filter.mp hq2).2.1; omega
        have heq : (Finset.univ.filter fun q : Fin (m + 1) ↦
            q < p ∧ ∀ v ∈ π.gGapLevelExcl g (g + ℓ), v.val + 1 - g ≠ q.val) = T1 ∪ S2 := by
          ext q; simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_univ, true_and, T1, S2]
          constructor
          · rintro ⟨hqp, hqE⟩
            by_cases hqℓ : q.val < ℓ - 1
            · exact Or.inl hqℓ
            · exact Or.inr ⟨Nat.le_of_not_lt hqℓ, hqp, hqE⟩
          · rintro (hqℓ | ⟨_, hqp, hqE⟩)
            · refine ⟨Fin.lt_def.mpr (by omega), fun v hv _ ↦ ?_⟩
              have := (Perm.mem_gGapLevelExcl_iff_symm π g (g + ℓ) v).mp hv; omega
            · exact ⟨hqp, hqE⟩
        have hT1 : T1.card = ℓ - 1 :=
          (Finset.card_bij (fun q hq ↦ (⟨q.val, (Finset.mem_filter.mp hq).2⟩ : Fin (ℓ - 1)))
            (fun _ _ ↦ Finset.mem_univ _)
            (fun a _ b _ h ↦ Fin.ext (by have := congrArg Fin.val h; exact this))
            (fun b _ ↦ ⟨⟨b.val, by omega⟩, by simp, Fin.ext rfl⟩)).trans (by simp)
        rw [heq, Finset.card_union_of_disjoint hd, hT1]
      have hAexc := card_prefixA_add_gapLevelExc π g ℓ
      rw [hsplit_den, hsplit_liu]; omega

/-- On every space `p` with `ℓ - 1 ≤ p.val`, `addLevelDenLabel π g ℓ` also agrees with
`π.gapLevelLiuLabel g (g + ℓ)`. -/
theorem addLevelDenLabel_eq_gapLevelLiuLabel_of_ge (π : Perm (Fin m)) {g ℓ : ℕ} (hg : 1 ≤ g)
    (hℓ : 1 ≤ ℓ) (hn : g + ℓ ≤ m + 1) {p : Fin (m + 1)} (hp : ℓ - 1 ≤ p.val) :
    addLevelDenLabel π g ℓ hg hℓ hn p =
      π.gapLevelLiuLabel g (g + ℓ) hg (by omega) (by rw [max_le_iff]; omega) p := by
  rw [addLevelDenLabel_eq_denLabel_of_ge π hg hℓ hn hp,
    denLabel_eq_gapLevelLiuLabel_of_ge π hg hℓ hn hp]

end AddLevelLabel

section DomainPartition

variable {m : ℕ}

/-- Domain predicate $\mathcal{X}_{m+1, g, \ell}$: the space labeled `c` under `denLabel` lies
immediately before an index `x ∈ prefixA π g ℓ`. -/
def InDomainX (g ℓ : ℕ) (hg : 1 ≤ g) (hℓ : 1 ≤ ℓ) (hn : g + ℓ ≤ m + 1)
    (π : Perm (Fin m)) (c : Fin (m + 1)) : Prop :=
  ∃ x ∈ prefixA π g ℓ, denLabel π g ℓ hg hℓ hn x.castSucc = c

@[simp, grind =]
theorem inDomainX_iff (g ℓ : ℕ) (hg : 1 ≤ g) (hℓ : 1 ≤ ℓ) (hn : g + ℓ ≤ m + 1)
    (π : Perm (Fin m)) (c : Fin (m + 1)) :
    InDomainX g ℓ hg hℓ hn π c ↔
      ∃ x ∈ prefixA π g ℓ, denLabel π g ℓ hg hℓ hn x.castSucc = c := Iff.rfl

theorem inDomainX_iff_addLevel (g ℓ : ℕ) (hg : 1 ≤ g) (hℓ : 1 ≤ ℓ) (hn : g + ℓ ≤ m + 1)
    (π : Perm (Fin m)) (c : Fin (m + 1)) :
    InDomainX g ℓ hg hℓ hn π c ↔
      ∃ x ∈ prefixA π g ℓ, addLevelDenLabel π g ℓ hg hℓ hn x.castSucc = c := by
  simp only [inDomainX_iff]
  exact exists_congr fun x ↦ and_congr_right fun hx ↦ by
    rw [addLevelDenLabel_eq_denLabel_of_mem_prefixA π hg hℓ hn hx]

theorem inDomainX_ne_zero {g ℓ : ℕ} {hg : 1 ≤ g} {hℓ : 1 ≤ ℓ} {hn : g + ℓ ≤ m + 1}
    {π : Perm (Fin m)} {c : Fin (m + 1)} (h : InDomainX g ℓ hg hℓ hn π c) : c ≠ 0 := by
  rcases h with ⟨x, _, rfl⟩; intro h0
  exact Fin.castSucc_ne_last x
    ((denLabel π g ℓ hg hℓ hn).injective (h0.trans (denLabel_apply_last π hg hℓ hn).symm))

/-- Domain predicate $\mathcal{Y}_{m+1, g, \ell}$: the space labeled `c` under `denLabel` lies
immediately before an index `x ∈ prefixB π g ℓ`. -/
def InDomainY (g ℓ : ℕ) (hg : 1 ≤ g) (hℓ : 1 ≤ ℓ) (hn : g + ℓ ≤ m + 1)
    (π : Perm (Fin m)) (c : Fin (m + 1)) : Prop :=
  ∃ x ∈ prefixB π g ℓ, denLabel π g ℓ hg hℓ hn x.castSucc = c

@[simp, grind =]
theorem inDomainY_iff (g ℓ : ℕ) (hg : 1 ≤ g) (hℓ : 1 ≤ ℓ) (hn : g + ℓ ≤ m + 1)
    (π : Perm (Fin m)) (c : Fin (m + 1)) :
    InDomainY g ℓ hg hℓ hn π c ↔
      ∃ x ∈ prefixB π g ℓ, denLabel π g ℓ hg hℓ hn x.castSucc = c := Iff.rfl

/-- Domain predicate $\mathcal{Z}_{m+1, g, \ell}$: the space labeled `c` under `denLabel` lies
immediately before an index `x ∈ prefixC π g ℓ`. -/
def InDomainZ (g ℓ : ℕ) (hg : 1 ≤ g) (hℓ : 1 ≤ ℓ) (hn : g + ℓ ≤ m + 1)
    (π : Perm (Fin m)) (c : Fin (m + 1)) : Prop :=
  ∃ x ∈ prefixC π g ℓ, denLabel π g ℓ hg hℓ hn x.castSucc = c

@[simp, grind =]
theorem inDomainZ_iff (g ℓ : ℕ) (hg : 1 ≤ g) (hℓ : 1 ≤ ℓ) (hn : g + ℓ ≤ m + 1)
    (π : Perm (Fin m)) (c : Fin (m + 1)) :
    InDomainZ g ℓ hg hℓ hn π c ↔
      ∃ x ∈ prefixC π g ℓ, denLabel π g ℓ hg hℓ hn x.castSucc = c := Iff.rfl

/-- Domain predicate $\mathcal{W}_{m+1, g, \ell}$: either `c = 0` or the space labeled `c` under
`denLabel` satisfies `ℓ - 1 ≤ p.val`. -/
def InDomainW (g ℓ : ℕ) (hg : 1 ≤ g) (hℓ : 1 ≤ ℓ) (hn : g + ℓ ≤ m + 1)
    (π : Perm (Fin m)) (c : Fin (m + 1)) : Prop :=
  c = 0 ∨ ℓ - 1 ≤ ((denLabel π g ℓ hg hℓ hn).symm c).val

@[simp, grind =]
theorem inDomainW_iff (g ℓ : ℕ) (hg : 1 ≤ g) (hℓ : 1 ≤ ℓ) (hn : g + ℓ ≤ m + 1)
    (π : Perm (Fin m)) (c : Fin (m + 1)) :
    InDomainW g ℓ hg hℓ hn π c ↔ ℓ - 1 ≤ ((denLabel π g ℓ hg hℓ hn).symm c).val :=
  ⟨fun h ↦ h.elim
    (fun h0 ↦ by subst h0; rw [denLabel_symm_zero]; simp only [Fin.val_last]; omega) id, Or.inr⟩

theorem inDomainW_iff_zero_or (g ℓ : ℕ) (hg : 1 ≤ g) (hℓ : 1 ≤ ℓ) (hn : g + ℓ ≤ m + 1)
    (π : Perm (Fin m)) (c : Fin (m + 1)) :
    InDomainW g ℓ hg hℓ hn π c ↔ c = 0 ∨ ℓ - 1 ≤ ((denLabel π g ℓ hg hℓ hn).symm c).val := Iff.rfl

theorem inDomainW_iff_addLevel (g ℓ : ℕ) (hg : 1 ≤ g) (hℓ : 1 ≤ ℓ) (hn : g + ℓ ≤ m + 1)
    (π : Perm (Fin m)) (c : Fin (m + 1)) :
    InDomainW g ℓ hg hℓ hn π c ↔ ℓ - 1 ≤ ((addLevelDenLabel π g ℓ hg hℓ hn).symm c).val := by
  rw [inDomainW_iff]; constructor
  · intro h
    have heq := addLevelDenLabel_eq_denLabel_of_ge π hg hℓ hn h
    rw [Equiv.apply_symm_apply] at heq
    have hs : (addLevelDenLabel π g ℓ hg hℓ hn).symm c = (denLabel π g ℓ hg hℓ hn).symm c :=
      (addLevelDenLabel π g ℓ hg hℓ hn).injective (by rw [Equiv.apply_symm_apply, heq])
    rwa [hs]
  · intro h
    have heq := addLevelDenLabel_eq_denLabel_of_ge π hg hℓ hn h
    rw [Equiv.apply_symm_apply] at heq
    have hs : (denLabel π g ℓ hg hℓ hn).symm c = (addLevelDenLabel π g ℓ hg hℓ hn).symm c :=
      (denLabel π g ℓ hg hℓ hn).injective (by rw [Equiv.apply_symm_apply, ← heq])
    rwa [hs]

/-- Domain predicate $\mathcal{Y}^*_{m+1, g, \ell}$: the space labeled `c` under
`addLevelDenLabel` lies immediately before an index `x ∈ prefixBStar π g ℓ`. -/
def InDomainYStar (g ℓ : ℕ) (hg : 1 ≤ g) (hℓ : 1 ≤ ℓ) (hn : g + ℓ ≤ m + 1)
    (π : Perm (Fin m)) (c : Fin (m + 1)) : Prop :=
  ∃ x ∈ prefixBStar π g ℓ, addLevelDenLabel π g ℓ hg hℓ hn x.castSucc = c

@[simp, grind =]
theorem inDomainYStar_iff (g ℓ : ℕ) (hg : 1 ≤ g) (hℓ : 1 ≤ ℓ) (hn : g + ℓ ≤ m + 1)
    (π : Perm (Fin m)) (c : Fin (m + 1)) :
    InDomainYStar g ℓ hg hℓ hn π c ↔
      ∃ x ∈ prefixBStar π g ℓ, addLevelDenLabel π g ℓ hg hℓ hn x.castSucc = c := Iff.rfl

/-- Exhaustiveness of the four-way domain partition into `X`, `Y`, `Z`, `W`. -/
theorem inDomain_four_exhaustive (g ℓ : ℕ) (hg : 1 ≤ g) (hℓ : 1 ≤ ℓ) (hn : g + ℓ ≤ m + 1)
    (π : Perm (Fin m)) (c : Fin (m + 1)) :
    InDomainX g ℓ hg hℓ hn π c ∨ InDomainY g ℓ hg hℓ hn π c ∨
      InDomainZ g ℓ hg hℓ hn π c ∨ InDomainW g ℓ hg hℓ hn π c := by
  set p := (denLabel π g ℓ hg hℓ hn).symm c
  by_cases hp : ℓ - 1 ≤ p.val
  · exact Or.inr (Or.inr (Or.inr ((inDomainW_iff g ℓ hg hℓ hn π c).mpr hp)))
  · let x : Fin m := ⟨p.val, by omega⟩
    have hx_eq : denLabel π g ℓ hg hℓ hn x.castSucc = c := by
      have : x.castSucc = p := Fin.ext rfl; rw [this, Equiv.apply_symm_apply]
    have hx_lt : x.val + 1 < ℓ := by dsimp [x]; omega
    by_cases hgl : g + ℓ ≤ (π x).val + 1
    · exact Or.inl ⟨x, (mem_prefixA_iff π g ℓ x).mpr ⟨hgl, hx_lt⟩, hx_eq⟩
    · by_cases he : x ∈ π.gGapLevelExcedanceLetterPos g ℓ
      · exact Or.inr (Or.inr (Or.inl ⟨x, (mem_prefixC_iff π g ℓ x).mpr
          ⟨he, Nat.lt_of_not_ge hgl, hx_lt⟩, hx_eq⟩))
      · exact Or.inr (Or.inl ⟨x, (mem_prefixB_iff π g ℓ x).mpr ⟨he, hx_lt⟩, hx_eq⟩)

theorem not_inDomainX_and_inDomainY {g ℓ : ℕ} {hg : 1 ≤ g} {hℓ : 1 ≤ ℓ} {hn : g + ℓ ≤ m + 1}
    {π : Perm (Fin m)} {c : Fin (m + 1)} :
    ¬ (InDomainX g ℓ hg hℓ hn π c ∧ InDomainY g ℓ hg hℓ hn π c) := by
  rintro ⟨⟨x, hxA, hx⟩, ⟨y, hyB, hy⟩⟩
  have := Fin.castSucc_inj.mp ((denLabel π g ℓ hg hℓ hn).injective (hx.trans hy.symm)); subst this
  exact Finset.disjoint_left.mp (disjoint_prefixA_prefixB π g ℓ) hxA hyB

theorem not_inDomainX_and_inDomainZ {g ℓ : ℕ} {hg : 1 ≤ g} {hℓ : 1 ≤ ℓ} {hn : g + ℓ ≤ m + 1}
    {π : Perm (Fin m)} {c : Fin (m + 1)} :
    ¬ (InDomainX g ℓ hg hℓ hn π c ∧ InDomainZ g ℓ hg hℓ hn π c) := by
  rintro ⟨⟨x, hxA, hx⟩, ⟨y, hyC, hy⟩⟩
  have := Fin.castSucc_inj.mp ((denLabel π g ℓ hg hℓ hn).injective (hx.trans hy.symm)); subst this
  exact Finset.disjoint_left.mp (disjoint_prefixA_prefixC π g ℓ) hxA hyC

theorem not_inDomainY_and_inDomainZ {g ℓ : ℕ} {hg : 1 ≤ g} {hℓ : 1 ≤ ℓ} {hn : g + ℓ ≤ m + 1}
    {π : Perm (Fin m)} {c : Fin (m + 1)} :
    ¬ (InDomainY g ℓ hg hℓ hn π c ∧ InDomainZ g ℓ hg hℓ hn π c) := by
  rintro ⟨⟨x, hxB, hx⟩, ⟨y, hyC, hy⟩⟩
  have := Fin.castSucc_inj.mp ((denLabel π g ℓ hg hℓ hn).injective (hx.trans hy.symm)); subst this
  exact Finset.disjoint_left.mp (disjoint_prefixB_prefixC π g ℓ) hxB hyC

theorem not_inDomainX_and_inDomainW {g ℓ : ℕ} {hg : 1 ≤ g} {hℓ : 1 ≤ ℓ} {hn : g + ℓ ≤ m + 1}
    {π : Perm (Fin m)} {c : Fin (m + 1)} :
    ¬ (InDomainX g ℓ hg hℓ hn π c ∧ InDomainW g ℓ hg hℓ hn π c) := by
  rintro ⟨⟨x, hxA, rfl⟩, hW⟩
  rw [inDomainW_iff, Equiv.symm_apply_apply] at hW
  have := ((mem_prefixA_iff π g ℓ x).mp hxA).2; dsimp at hW; omega

theorem not_inDomainY_and_inDomainW {g ℓ : ℕ} {hg : 1 ≤ g} {hℓ : 1 ≤ ℓ} {hn : g + ℓ ≤ m + 1}
    {π : Perm (Fin m)} {c : Fin (m + 1)} :
    ¬ (InDomainY g ℓ hg hℓ hn π c ∧ InDomainW g ℓ hg hℓ hn π c) := by
  rintro ⟨⟨x, hxB, rfl⟩, hW⟩
  rw [inDomainW_iff, Equiv.symm_apply_apply] at hW
  have := ((mem_prefixB_iff π g ℓ x).mp hxB).2; dsimp at hW; omega

theorem not_inDomainZ_and_inDomainW {g ℓ : ℕ} {hg : 1 ≤ g} {hℓ : 1 ≤ ℓ} {hn : g + ℓ ≤ m + 1}
    {π : Perm (Fin m)} {c : Fin (m + 1)} :
    ¬ (InDomainZ g ℓ hg hℓ hn π c ∧ InDomainW g ℓ hg hℓ hn π c) := by
  rintro ⟨⟨x, hxC, rfl⟩, hW⟩
  rw [inDomainW_iff, Equiv.symm_apply_apply] at hW
  have := ((mem_prefixC_iff π g ℓ x).mp hxC).2.2; dsimp at hW; omega

/-- Exhaustiveness of the three-way domain partition into `X`, `Y*`, `W`. -/
theorem inDomain_three_exhaustive (g ℓ : ℕ) (hg : 1 ≤ g) (hℓ : 1 ≤ ℓ) (hn : g + ℓ ≤ m + 1)
    (π : Perm (Fin m)) (c : Fin (m + 1)) :
    InDomainX g ℓ hg hℓ hn π c ∨ InDomainYStar g ℓ hg hℓ hn π c ∨
      InDomainW g ℓ hg hℓ hn π c := by
  set p := (addLevelDenLabel π g ℓ hg hℓ hn).symm c
  by_cases hp : ℓ - 1 ≤ p.val
  · exact Or.inr (Or.inr ((inDomainW_iff_addLevel g ℓ hg hℓ hn π c).mpr hp))
  · let x : Fin m := ⟨p.val, by omega⟩
    have hx_eq : addLevelDenLabel π g ℓ hg hℓ hn x.castSucc = c := by
      have : x.castSucc = p := Fin.ext rfl; rw [this, Equiv.apply_symm_apply]
    have hx_lt : x.val + 1 < ℓ := by dsimp [x]; omega
    by_cases hgl : g + ℓ ≤ (π x).val + 1
    · exact Or.inl ((inDomainX_iff_addLevel g ℓ hg hℓ hn π c).mpr
        ⟨x, (mem_prefixA_iff π g ℓ x).mpr ⟨hgl, hx_lt⟩, hx_eq⟩)
    · exact Or.inr (Or.inl ⟨x, (mem_prefixBStar_iff π g ℓ x).mpr
        ⟨Nat.lt_of_not_ge hgl, hx_lt⟩, hx_eq⟩)

theorem not_inDomainX_and_inDomainYStar {g ℓ : ℕ} {hg : 1 ≤ g} {hℓ : 1 ≤ ℓ} {hn : g + ℓ ≤ m + 1}
    {π : Perm (Fin m)} {c : Fin (m + 1)} :
    ¬ (InDomainX g ℓ hg hℓ hn π c ∧ InDomainYStar g ℓ hg hℓ hn π c) := by
  rintro ⟨hX, ⟨y, hyBS, hy⟩⟩
  rcases (inDomainX_iff_addLevel g ℓ hg hℓ hn π c).mp hX with ⟨x, hxA, hx⟩
  have := Fin.castSucc_inj.mp ((addLevelDenLabel π g ℓ hg hℓ hn).injective (hx.trans hy.symm))
  subst this; exact Finset.disjoint_left.mp (disjoint_prefixA_prefixBStar π g ℓ) hxA hyBS

theorem not_inDomainYStar_and_inDomainW {g ℓ : ℕ} {hg : 1 ≤ g} {hℓ : 1 ≤ ℓ} {hn : g + ℓ ≤ m + 1}
    {π : Perm (Fin m)} {c : Fin (m + 1)} :
    ¬ (InDomainYStar g ℓ hg hℓ hn π c ∧ InDomainW g ℓ hg hℓ hn π c) := by
  rintro ⟨⟨x, hxBS, rfl⟩, hW⟩
  rw [inDomainW_iff_addLevel, Equiv.symm_apply_apply] at hW
  have := ((mem_prefixBStar_iff π g ℓ x).mp hxBS).2; dsimp at hW; omega

end DomainPartition

end Papers.arxiv_2501_12083
