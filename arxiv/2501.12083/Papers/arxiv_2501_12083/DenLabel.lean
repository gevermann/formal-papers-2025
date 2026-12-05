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

public import Papers.arxiv_2501_12083.Defs

/-!
# The $g$-Gap-$\ell$-Level-Den-Labeling for `arxiv-2501.12083`

This module defines the shared remaining-space set `denRemSpaces` and the
$g$-gap-$\ell$-level-den-labeling `denLabel` on `Fin (m + 1)` together with its evaluation
formulas on each of the four space regions and its threshold characterization.

## Main declarations

* `denExclSpace`, `denRemSpaces`, `mem_denRemSpaces_iff_cases`, `card_denRemSpaces`,
  `gapLevelExc_add_le_m`: excedance-space assignment and remaining-space set.
* `denLabelFun`, `denLabel`, `denLabel_apply`, `denLabel_apply_ge`, `denLabel_apply_last`,
  `denLabel_symm_zero`, `denLabel_apply_excl`, `denLabel_apply_prefixC`,
  `denLabel_apply_prefixB`, `denLabel_apply_rem`, `denLabel_apply_prefixA`,
  `denLabel_le_threshold_iff`: the $g$-gap-$\ell$-level-den-labeling bijection and API.

## Source correspondence

- `main.tex` (`arXiv:2501.12083v1`):
  - L403--410: definition and evaluation cases of the $g$-gap-$\ell$-level-den-labeling.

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

section DenLabel

variable {m : ℕ}

/-- Target space in `Fin (m + 1)` for a `(g, ℓ)`-excedance letter `v` under `denLabel`:
`⟨v.val + 1 - g, _⟩` if `g + ℓ ≤ v.val + 1`, and `(π.symm v).castSucc` otherwise. -/
def denExclSpace (π : Perm (Fin m)) (g ℓ : ℕ) (v : Fin m) : Fin (m + 1) :=
  if g + ℓ ≤ v.val + 1 then ⟨v.val + 1 - g, by omega⟩ else (π.symm v).castSucc

theorem denExclSpace_def (π : Perm (Fin m)) (g ℓ : ℕ) (v : Fin m) :
    denExclSpace π g ℓ v =
      if g + ℓ ≤ v.val + 1 then ⟨v.val + 1 - g, by omega⟩ else (π.symm v).castSucc := by rfl

@[simp, grind =]
theorem denExclSpace_of_ge (π : Perm (Fin m)) (g ℓ : ℕ) {v : Fin m} (hv : g + ℓ ≤ v.val + 1) :
    denExclSpace π g ℓ v = ⟨v.val + 1 - g, by omega⟩ := by
  rw [denExclSpace_def]; exact ite_eq_left_iff.mpr fun h ↦ absurd hv h

@[simp, grind =]
theorem denExclSpace_of_lt (π : Perm (Fin m)) (g ℓ : ℕ) {v : Fin m} (hv : v.val + 1 < g + ℓ) :
    denExclSpace π g ℓ v = (π.symm v).castSucc := by
  rw [denExclSpace_def]; exact ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.not_le_of_gt hv)

/-- `denExclSpace` is injective on `π.gGapLevelExcl g ℓ`. -/
theorem denExclSpace_injOn (π : Perm (Fin m)) (g ℓ : ℕ) :
    Set.InjOn (denExclSpace π g ℓ) (π.gGapLevelExcl g ℓ : Set (Fin m)) := by
  intro v₁ hv₁ v₂ hv₂ heq
  rw [Finset.mem_coe, Perm.mem_gGapLevelExcl_iff_symm] at hv₁ hv₂
  by_cases h₁ : g + ℓ ≤ v₁.val + 1 <;> by_cases h₂ : g + ℓ ≤ v₂.val + 1
  · rw [denExclSpace_of_ge π g ℓ h₁, denExclSpace_of_ge π g ℓ h₂] at heq
    have hv := congrArg Fin.val heq; dsimp at hv; exact Fin.ext (by omega)
  · rw [denExclSpace_of_ge π g ℓ h₁, denExclSpace_of_lt π g ℓ (Nat.lt_of_not_ge h₂)] at heq
    have hv := congrArg Fin.val heq; dsimp at hv; omega
  · rw [denExclSpace_of_lt π g ℓ (Nat.lt_of_not_ge h₁), denExclSpace_of_ge π g ℓ h₂] at heq
    have hv := congrArg Fin.val heq; dsimp at hv; omega
  · rw [denExclSpace_of_lt π g ℓ (Nat.lt_of_not_ge h₁),
      denExclSpace_of_lt π g ℓ (Nat.lt_of_not_ge h₂)] at heq
    exact π.symm.injective (Fin.castSucc_inj.mp heq)

/-- Every `denExclSpace` for `v ∈ π.gGapLevelExcl g ℓ` lies strictly below `m + 1 - g`. -/
theorem denExclSpace_val_lt (π : Perm (Fin m)) {g ℓ : ℕ} (hn : g + ℓ ≤ m + 1)
    {v : Fin m} (hv : v ∈ π.gGapLevelExcl g ℓ) :
    (denExclSpace π g ℓ v).val < m + 1 - g := by
  rw [Perm.mem_gGapLevelExcl_iff_symm] at hv
  by_cases hgl : g + ℓ ≤ v.val + 1
  · rw [denExclSpace_of_ge π g ℓ hgl]; dsimp; omega
  · rw [denExclSpace_of_lt π g ℓ (Nat.lt_of_not_ge hgl)]; dsimp; omega

/-- The remaining spaces shared by `denLabel` and `addLevelDenLabel`: spaces `q` with
`q.val < m + 1 - g` outside `prefixBStar` and outside
`{v.val + 1 - g | v ∈ gGapLevelExcl g (g+ℓ)}`. -/
def denRemSpaces (π : Perm (Fin m)) (g ℓ : ℕ) : Finset (Fin (m + 1)) :=
  Finset.univ.filter fun q : Fin (m + 1) ↦
    q.val < m + 1 - g ∧
      (∀ i ∈ prefixBStar π g ℓ, i.castSucc ≠ q) ∧
      (∀ v ∈ π.gGapLevelExcl g (g + ℓ), v.val + 1 - g ≠ q.val)

theorem denRemSpaces_def (π : Perm (Fin m)) (g ℓ : ℕ) :
    denRemSpaces π g ℓ = Finset.univ.filter fun q : Fin (m + 1) ↦
      q.val < m + 1 - g ∧
        (∀ i ∈ prefixBStar π g ℓ, i.castSucc ≠ q) ∧
        (∀ v ∈ π.gGapLevelExcl g (g + ℓ), v.val + 1 - g ≠ q.val) := by rfl

@[simp, grind =]
theorem mem_denRemSpaces_iff (π : Perm (Fin m)) (g ℓ : ℕ) (q : Fin (m + 1)) :
    q ∈ denRemSpaces π g ℓ ↔
      q.val < m + 1 - g ∧
        (∀ i ∈ prefixBStar π g ℓ, i.castSucc ≠ q) ∧
        (∀ v ∈ π.gGapLevelExcl g (g + ℓ), v.val + 1 - g ≠ q.val) := by
  simp [denRemSpaces_def]

/-- Explicit split characterization of `denRemSpaces`: either `i.castSucc` for `i ∈ prefixA` or
`ℓ - 1 ≤ q.val < m + 1 - g` avoiding all `(g, g + ℓ)`-excedance spaces. -/
theorem mem_denRemSpaces_iff_cases (π : Perm (Fin m)) {g ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    (hn : g + ℓ ≤ m + 1) (q : Fin (m + 1)) :
    q ∈ denRemSpaces π g ℓ ↔
      (∃ i ∈ prefixA π g ℓ, i.castSucc = q) ∨
        (ℓ - 1 ≤ q.val ∧ q.val < m + 1 - g ∧
          ∀ v ∈ π.gGapLevelExcl g (g + ℓ), v.val + 1 - g ≠ q.val) := by
  rw [mem_denRemSpaces_iff]; constructor
  · rintro ⟨hqlt, hnotBS, hnotE⟩
    by_cases hqℓ : ℓ - 1 ≤ q.val
    · exact Or.inr ⟨hqℓ, hqlt, hnotE⟩
    · left; let i : Fin m := ⟨q.val, by omega⟩
      have hi_lt : i.val + 1 < ℓ := by dsimp [i]; omega
      have hge : g + ℓ ≤ (π i).val + 1 := Nat.le_of_not_lt fun hlt ↦
        hnotBS i ((mem_prefixBStar_iff π g ℓ i).mpr ⟨hlt, hi_lt⟩) (Fin.ext rfl)
      exact ⟨i, (mem_prefixA_iff π g ℓ i).mpr ⟨hge, hi_lt⟩, Fin.ext rfl⟩
  · rintro (⟨i, hiA, rfl⟩ | ⟨hqℓ, hqlt, hnotE⟩)
    · rw [mem_prefixA_iff] at hiA
      refine ⟨by dsimp; omega, fun j hj heq ↦ ?_, fun v hv heq ↦ ?_⟩
      · have := Fin.castSucc_inj.mp heq; subst this; rw [mem_prefixBStar_iff] at hj; omega
      · rw [Perm.mem_gGapLevelExcl_iff_symm] at hv; dsimp at heq; omega
    · refine ⟨hqlt, fun j hj heq ↦ ?_, hnotE⟩
      rw [mem_prefixBStar_iff] at hj; have hv := congrArg Fin.val heq; dsimp at hv; omega

/-- Total count of `denRemSpaces` complements
`π.gGapLevelExcedanceCount g ℓ + g + ℓ - 1` inside `m + 1`. -/
theorem card_denRemSpaces (π : Perm (Fin m)) {g ℓ : ℕ} (hg : 1 ≤ g) (hℓ : 1 ≤ ℓ)
    (hn : g + ℓ ≤ m + 1) :
    (π.gGapLevelExcedanceCount g ℓ + g + ℓ - 1) + (denRemSpaces π g ℓ).card = m + 1 := by
  let S_hi : Finset (Fin (m + 1)) := Finset.univ.filter fun q : Fin (m + 1) ↦ m + 1 - g ≤ q.val
  let S_exc : Finset (Fin (m + 1)) := (π.gGapLevelExcl g (g + ℓ)).image
    fun v : Fin m ↦ (⟨v.val + 1 - g, by omega⟩ : Fin (m + 1))
  let S_bs : Finset (Fin (m + 1)) := (prefixBStar π g ℓ).map Fin.castSuccEmb
  have hS_hi_card : S_hi.card = g :=
    (Finset.card_bij (fun q hq ↦ (⟨m - q.val, by have := (Finset.mem_filter.mp hq).2; omega⟩ :
        Fin g))
      (fun _ _ ↦ Finset.mem_univ _)
      (fun a ha b hb h ↦ by
        have := (Finset.mem_filter.mp ha).2; have := (Finset.mem_filter.mp hb).2
        have hv := congrArg Fin.val h; dsimp at hv; exact Fin.ext (by omega))
      (fun b _ ↦ ⟨⟨m - b.val, by omega⟩,
        by simp only [S_hi, Finset.mem_filter, Finset.mem_univ, true_and]; omega,
        Fin.ext (by dsimp; omega)⟩)).trans
      (by simp)
  have hS_exc_card : S_exc.card = (π.gGapLevelExcl g (g + ℓ)).card :=
    Finset.card_image_of_injOn fun v₁ hv₁ v₂ hv₂ h ↦ by
      rw [Finset.mem_coe, Perm.mem_gGapLevelExcl_iff_symm] at hv₁ hv₂
      have hv := congrArg Fin.val h; dsimp at hv; exact Fin.ext (by omega)
  have hd_hi_exc : Disjoint S_hi S_exc := Finset.disjoint_left.mpr fun q hq1 hq2 ↦ by
    have := (Finset.mem_filter.mp hq1).2
    rcases Finset.mem_image.mp hq2 with ⟨v, hv, rfl⟩
    rw [Perm.mem_gGapLevelExcl_iff_symm] at hv; dsimp at this; omega
  have hd_hi_bs : Disjoint S_hi S_bs := Finset.disjoint_left.mpr fun q hq1 hq2 ↦ by
    have := (Finset.mem_filter.mp hq1).2
    rcases Finset.mem_map.mp hq2 with ⟨i, hi, rfl⟩
    rw [mem_prefixBStar_iff] at hi; dsimp at this; omega
  have hd_exc_bs : Disjoint S_exc S_bs := Finset.disjoint_left.mpr fun q hq1 hq2 ↦ by
    rcases Finset.mem_image.mp hq1 with ⟨v, hv, rfl⟩
    rcases Finset.mem_map.mp hq2 with ⟨i, hi, heq⟩
    rw [Perm.mem_gGapLevelExcl_iff_symm] at hv; rw [mem_prefixBStar_iff] at hi
    have hval := congrArg Fin.val heq; dsimp at hval; omega
  have hd_rem : Disjoint (S_hi ∪ S_exc ∪ S_bs) (denRemSpaces π g ℓ) :=
    Finset.disjoint_left.mpr fun q hq1 hq2 ↦ by
      rw [mem_denRemSpaces_iff] at hq2; simp only [Finset.mem_union] at hq1
      rcases hq1 with (hq_hi | hq_exc) | hq_bs
      · have := (Finset.mem_filter.mp hq_hi).2; omega
      · rcases Finset.mem_image.mp hq_exc with ⟨v, hv, rfl⟩; exact hq2.2.2 v hv rfl
      · rcases Finset.mem_map.mp hq_bs with ⟨i, hi, rfl⟩; exact hq2.2.1 i hi rfl
  have hunion : S_hi ∪ S_exc ∪ S_bs ∪ denRemSpaces π g ℓ = Finset.univ := by
    ext q; simp only [Finset.mem_union, Finset.mem_univ, iff_true]
    by_cases hhi : m + 1 - g ≤ q.val
    · exact Or.inl (Or.inl (Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hhi⟩)))
    · have hqlt : q.val < m + 1 - g := Nat.lt_of_not_ge hhi
      by_cases he : ∃ v ∈ π.gGapLevelExcl g (g + ℓ), v.val + 1 - g = q.val
      · rcases he with ⟨v, hv, hveq⟩
        exact Or.inl (Or.inl (Or.inr (Finset.mem_image.mpr ⟨v, hv, Fin.ext hveq⟩)))
      · push Not at he
        by_cases hbs : ∃ i ∈ prefixBStar π g ℓ, i.castSucc = q
        · rcases hbs with ⟨i, hi, hieq⟩
          exact Or.inl (Or.inr (Finset.mem_map.mpr ⟨i, hi, hieq⟩))
        · push Not at hbs
          exact Or.inr ((mem_denRemSpaces_iff π g ℓ q).mpr ⟨hqlt, hbs, he⟩)
  have htot := congrArg Finset.card hunion
  rw [Finset.card_univ, Fintype.card_fin, Finset.card_union_of_disjoint hd_rem,
    Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hd_hi_bs, hd_exc_bs⟩),
    Finset.card_union_of_disjoint hd_hi_exc, hS_hi_card, hS_exc_card, Finset.card_map] at htot
  have hbs_eq := card_prefixBStar_add_card_gapLevelExcl_add π hg hn; omega

/-- Upper bound `π.gGapLevelExcedanceCount g ℓ + g + ℓ - 1 ≤ m + 1`. -/
theorem gapLevelExc_add_le_m (π : Perm (Fin m)) {g ℓ : ℕ} (hg : 1 ≤ g) (hℓ : 1 ≤ ℓ)
    (hn : g + ℓ ≤ m + 1) : π.gGapLevelExcedanceCount g ℓ + g + ℓ - 1 ≤ m + 1 := by
  have := card_denRemSpaces π hg hℓ hn; omega

/-- Underlying function of `denLabel` ($g$-gap-$\ell$-level-den-labeling). -/
def denLabelFun (π : Perm (Fin m)) (g ℓ : ℕ) (hg : 1 ≤ g) (hℓ : 1 ≤ ℓ)
    (hn : g + ℓ ≤ m + 1) (p : Fin (m + 1)) : Fin (m + 1) :=
  if hp : m + 1 - g ≤ p.val then ⟨m - p.val, by omega⟩
  else if hgl : ℓ - 1 ≤ p.val ∧
      (⟨p.val + g - 1, by omega⟩ : Fin m) ∈ π.gGapLevelExcl g (g + ℓ) then
    ⟨g + ((π.gGapLevelExcl g ℓ).filter fun w ↦ ⟨p.val + g - 1, by omega⟩ < w).card, by
      have hv := gapLevelExcl_add_subset π g ℓ hgl.2
      have := card_filter_lt_add_one_add_card_filter_gt (π.gGapLevelExcl g ℓ) hv
      have := Perm.card_gGapLevelExcl_le (g := g) (ℓ := ℓ) π; omega⟩
  else if hC : ∃ hlt : p.val < m, (⟨p.val, hlt⟩ : Fin m) ∈ prefixC π g ℓ then
    ⟨g + ((π.gGapLevelExcl g ℓ).filter fun w ↦ π ⟨p.val, hC.1⟩ < w).card, by
      have hv : π ⟨p.val, hC.1⟩ ∈ π.gGapLevelExcl g ℓ :=
        (Perm.mem_gGapLevelExcl_iff π g ℓ _).mpr ⟨_, ((mem_prefixC_iff π g ℓ _).mp hC.2).1, rfl⟩
      have := card_filter_lt_add_one_add_card_filter_gt (π.gGapLevelExcl g ℓ) hv
      have := Perm.card_gGapLevelExcl_le (g := g) (ℓ := ℓ) π; omega⟩
  else if hB : ∃ hlt : p.val < m, (⟨p.val, hlt⟩ : Fin m) ∈ prefixB π g ℓ then
    ⟨g + (π.gGapLevelExcl g ℓ).card +
        ((prefixB π g ℓ).filter fun j ↦ j < ⟨p.val, hB.1⟩).card, by
      have := card_filter_lt_add_one_add_card_filter_gt (prefixB π g ℓ) hB.2
      have := card_prefixB_add_card_gapLevelExcl π hg hn
      have := gapLevelExc_add_le_m π hg hℓ hn; omega⟩
  else
    ⟨π.gGapLevelExcedanceCount g ℓ + g + ℓ - 1 +
        ((denRemSpaces π g ℓ).filter fun q ↦ q < p).card, by
      have hrem : p ∈ denRemSpaces π g ℓ := by
        rw [mem_denRemSpaces_iff]
        refine ⟨Nat.lt_of_not_ge hp, fun i hiBS heq ↦ ?_, fun v hv heq ↦ ?_⟩
        · have hpi : p.val = i.val := (congrArg Fin.val heq).symm
          have hi_eq : (⟨p.val, by omega⟩ : Fin m) = i := Fin.ext hpi
          rw [prefixBStar_eq_union, Finset.mem_union] at hiBS
          rcases hiBS with hiB | hiC
          · exact hB ⟨by omega, hi_eq ▸ hiB⟩
          · exact hC ⟨by omega, hi_eq ▸ hiC⟩
        · rw [Perm.mem_gGapLevelExcl_iff_symm] at hv
          exact hgl ⟨by omega,
            (show (⟨p.val + g - 1, by omega⟩ : Fin m) = v from Fin.ext (by dsimp; omega)) ▸
              (Perm.mem_gGapLevelExcl_iff_symm π g (g + ℓ) v).mpr hv⟩
      have := card_filter_lt_add_one_add_card_filter_gt (denRemSpaces π g ℓ) hrem
      have := card_denRemSpaces π hg hℓ hn; omega⟩

private lemma denLabelFun_injective (π : Perm (Fin m)) {g ℓ : ℕ} (hg : 1 ≤ g) (hℓ : 1 ≤ ℓ)
    (hn : g + ℓ ≤ m + 1) : Function.Injective (denLabelFun π g ℓ hg hℓ hn) := by
  have hBS := card_prefixB_add_card_gapLevelExcl π hg hn
  intro p₁ p₂ h
  have hv_eq := congrArg Fin.val h; simp only [denLabelFun] at hv_eq
  split_ifs at hv_eq with hp₁ hp₂ hgl₂ hC₂ hB₂ hgl₁ hp₂' hgl₂' hC₂' hB₂' hC₁ hp₂'' hgl₂'' hC₂''
    hB₂'' hB₁ hp₂''' hgl₂''' hC₂''' hB₂''' hp₂'''' hgl₂'''' hC₂'''' hB₂''''
  all_goals dsimp at hv_eq
  · exact Fin.ext (by omega)
  · omega
  · omega
  · omega
  · omega
  · omega
  · have heq := card_filter_gt_injOn (π.gGapLevelExcl g ℓ) (gapLevelExcl_add_subset π g ℓ hgl₁.2)
      (gapLevelExcl_add_subset π g ℓ hgl₂'.2) (by omega)
    have hval := congrArg Fin.val heq; dsimp at hval; exact Fin.ext (by omega)
  · have h2 : π ⟨p₂.val, hC₂'.1⟩ ∈ π.gGapLevelExcl g ℓ :=
      (Perm.mem_gGapLevelExcl_iff π g ℓ _).mpr ⟨_, ((mem_prefixC_iff π g ℓ _).mp hC₂'.2).1, rfl⟩
    have heq := card_filter_gt_injOn (π.gGapLevelExcl g ℓ) (gapLevelExcl_add_subset π g ℓ hgl₁.2)
      h2 (by omega)
    have hval := congrArg Fin.val heq; dsimp at hval
    have := (mem_prefixC_iff π g ℓ _).mp hC₂'.2
    have := (Perm.mem_gGapLevelExcl_iff_symm π g (g + ℓ) _).mp hgl₁.2; dsimp at this; omega
  · have := card_filter_lt_add_one_add_card_filter_gt (π.gGapLevelExcl g ℓ)
      (gapLevelExcl_add_subset π g ℓ hgl₁.2); omega
  · have := card_filter_lt_add_one_add_card_filter_gt (π.gGapLevelExcl g ℓ)
      (gapLevelExcl_add_subset π g ℓ hgl₁.2); omega
  · omega
  · have h1 : π ⟨p₁.val, hC₁.1⟩ ∈ π.gGapLevelExcl g ℓ :=
      (Perm.mem_gGapLevelExcl_iff π g ℓ _).mpr ⟨_, ((mem_prefixC_iff π g ℓ _).mp hC₁.2).1, rfl⟩
    have heq := card_filter_gt_injOn (π.gGapLevelExcl g ℓ) h1
      (gapLevelExcl_add_subset π g ℓ hgl₂''.2) (by omega)
    have hval := congrArg Fin.val heq; dsimp at hval
    have := (mem_prefixC_iff π g ℓ _).mp hC₁.2
    have := (Perm.mem_gGapLevelExcl_iff_symm π g (g + ℓ) _).mp hgl₂''.2; dsimp at this; omega
  · have h1 : π ⟨p₁.val, hC₁.1⟩ ∈ π.gGapLevelExcl g ℓ :=
      (Perm.mem_gGapLevelExcl_iff π g ℓ _).mpr ⟨_, ((mem_prefixC_iff π g ℓ _).mp hC₁.2).1, rfl⟩
    have h2 : π ⟨p₂.val, hC₂''.1⟩ ∈ π.gGapLevelExcl g ℓ :=
      (Perm.mem_gGapLevelExcl_iff π g ℓ _).mpr ⟨_, ((mem_prefixC_iff π g ℓ _).mp hC₂''.2).1, rfl⟩
    exact Fin.ext (by have := congrArg Fin.val (π.injective
      (card_filter_gt_injOn (π.gGapLevelExcl g ℓ) h1 h2 (by omega))); dsimp at this; exact this)
  · have h1 : π ⟨p₁.val, hC₁.1⟩ ∈ π.gGapLevelExcl g ℓ :=
      (Perm.mem_gGapLevelExcl_iff π g ℓ _).mpr ⟨_, ((mem_prefixC_iff π g ℓ _).mp hC₁.2).1, rfl⟩
    have := card_filter_lt_add_one_add_card_filter_gt (π.gGapLevelExcl g ℓ) h1; omega
  · have h1 : π ⟨p₁.val, hC₁.1⟩ ∈ π.gGapLevelExcl g ℓ :=
      (Perm.mem_gGapLevelExcl_iff π g ℓ _).mpr ⟨_, ((mem_prefixC_iff π g ℓ _).mp hC₁.2).1, rfl⟩
    have := card_filter_lt_add_one_add_card_filter_gt (π.gGapLevelExcl g ℓ) h1; omega
  · omega
  · have := card_filter_lt_add_one_add_card_filter_gt (π.gGapLevelExcl g ℓ)
      (gapLevelExcl_add_subset π g ℓ hgl₂'''.2); omega
  · have h2 : π ⟨p₂.val, hC₂'''.1⟩ ∈ π.gGapLevelExcl g ℓ :=
      (Perm.mem_gGapLevelExcl_iff π g ℓ _).mpr ⟨_, ((mem_prefixC_iff π g ℓ _).mp hC₂'''.2).1, rfl⟩
    have := card_filter_lt_add_one_add_card_filter_gt (π.gGapLevelExcl g ℓ) h2; omega
  · have hfin := card_filter_lt_injOn (prefixB π g ℓ) hB₁.2 hB₂'''.2 (by omega)
    exact Fin.ext (by simpa using congrArg Fin.val hfin)
  · have := card_filter_lt_add_one_add_card_filter_gt (prefixB π g ℓ) hB₁.2; omega
  · omega
  · have := card_filter_lt_add_one_add_card_filter_gt (π.gGapLevelExcl g ℓ)
      (gapLevelExcl_add_subset π g ℓ hgl₂''''.2); omega
  · have h2 : π ⟨p₂.val, hC₂''''.1⟩ ∈ π.gGapLevelExcl g ℓ :=
      (Perm.mem_gGapLevelExcl_iff π g ℓ _).mpr ⟨_, ((mem_prefixC_iff π g ℓ _).mp hC₂''''.2).1, rfl⟩
    have := card_filter_lt_add_one_add_card_filter_gt (π.gGapLevelExcl g ℓ) h2; omega
  · have := card_filter_lt_add_one_add_card_filter_gt (prefixB π g ℓ) hB₂''''.2; omega
  · have mkRem : ∀ {p : Fin (m + 1)} (hp : ¬ m + 1 - g ≤ p.val),
        ¬ (ℓ - 1 ≤ p.val ∧
            (⟨p.val + g - 1, by omega⟩ : Fin m) ∈ π.gGapLevelExcl g (g + ℓ)) →
        (¬ ∃ hlt : p.val < m, (⟨p.val, hlt⟩ : Fin m) ∈ prefixC π g ℓ) →
        (¬ ∃ hlt : p.val < m, (⟨p.val, hlt⟩ : Fin m) ∈ prefixB π g ℓ) →
        p ∈ denRemSpaces π g ℓ := fun {p} hp hgl hC hB ↦
      (mem_denRemSpaces_iff π g ℓ p).mpr ⟨Nat.lt_of_not_ge hp, fun i hiBS heq ↦ by
        have hpi : p.val = i.val := (congrArg Fin.val heq).symm
        have hi_eq : (⟨p.val, by omega⟩ : Fin m) = i := Fin.ext hpi
        rw [prefixBStar_eq_union, Finset.mem_union] at hiBS
        exact hiBS.elim (fun h ↦ hB ⟨by omega, hi_eq ▸ h⟩) (fun h ↦ hC ⟨by omega, hi_eq ▸ h⟩),
      fun v hv heq ↦ by
        rw [Perm.mem_gGapLevelExcl_iff_symm] at hv
        exact hgl ⟨by omega,
          (show (⟨p.val + g - 1, by omega⟩ : Fin m) = v from Fin.ext (by dsimp; omega)) ▸
            (Perm.mem_gGapLevelExcl_iff_symm π g (g + ℓ) v).mpr hv⟩⟩
    exact card_filter_lt_injOn (denRemSpaces π g ℓ) (mkRem hp₁ hgl₁ hC₁ hB₁)
      (mkRem hp₂'''' hgl₂'''' hC₂'''' hB₂'''') (by omega)

/-- The $g$-gap-$\ell$-level-den-labeling `Perm (Fin (m + 1))` of the index sequence of
`π : Perm (Fin m)` for `1 ≤ g`, `1 ≤ ℓ`, and `g + ℓ ≤ m + 1`. -/
noncomputable def denLabel (π : Perm (Fin m)) (g ℓ : ℕ) (hg : 1 ≤ g) (hℓ : 1 ≤ ℓ)
    (hn : g + ℓ ≤ m + 1) : Perm (Fin (m + 1)) :=
  Equiv.ofBijective (denLabelFun π g ℓ hg hℓ hn)
    ((Nat.bijective_iff_injective_and_card _).mpr ⟨denLabelFun_injective π hg hℓ hn, rfl⟩)

theorem denLabel_apply (π : Perm (Fin m)) {g ℓ : ℕ} (hg : 1 ≤ g) (hℓ : 1 ≤ ℓ)
    (hn : g + ℓ ≤ m + 1) (p : Fin (m + 1)) :
    denLabel π g ℓ hg hℓ hn p = denLabelFun π g ℓ hg hℓ hn p := by rfl

/-- Case 1 of `denLabel`: rightmost `g` spaces `m + 1 - g ≤ p.val`. -/
theorem denLabel_apply_ge (π : Perm (Fin m)) {g ℓ : ℕ} (hg : 1 ≤ g) (hℓ : 1 ≤ ℓ)
    (hn : g + ℓ ≤ m + 1) {p : Fin (m + 1)} (hp : m + 1 - g ≤ p.val) :
    (denLabel π g ℓ hg hℓ hn p).val = m - p.val := by
  rw [denLabel_apply, denLabelFun, dite_eq_left hp]

@[simp, grind =]
theorem denLabel_apply_last (π : Perm (Fin m)) {g ℓ : ℕ} (hg : 1 ≤ g) (hℓ : 1 ≤ ℓ)
    (hn : g + ℓ ≤ m + 1) : denLabel π g ℓ hg hℓ hn (Fin.last m) = 0 := by
  ext; rw [denLabel_apply_ge π hg hℓ hn (by simp only [Fin.val_last]; omega)]; simp

@[simp, grind =]
theorem denLabel_symm_zero (π : Perm (Fin m)) {g ℓ : ℕ} (hg : 1 ≤ g) (hℓ : 1 ≤ ℓ)
    (hn : g + ℓ ≤ m + 1) : (denLabel π g ℓ hg hℓ hn).symm 0 = Fin.last m :=
  (denLabel π g ℓ hg hℓ hn).injective (by simp)

/-- Case 2 of `denLabel`: excedance space `denExclSpace π g ℓ v` for
`v ∈ π.gGapLevelExcl g ℓ`. -/
theorem denLabel_apply_excl (π : Perm (Fin m)) {g ℓ : ℕ} (hg : 1 ≤ g) (hℓ : 1 ≤ ℓ)
    (hn : g + ℓ ≤ m + 1) {v : Fin m} (hv : v ∈ π.gGapLevelExcl g ℓ) :
    (denLabel π g ℓ hg hℓ hn (denExclSpace π g ℓ v)).val =
      g + ((π.gGapLevelExcl g ℓ).filter fun w ↦ v < w).card := by
  have hvs := (Perm.mem_gGapLevelExcl_iff_symm π g ℓ v).mp hv
  by_cases hgl : g + ℓ ≤ v.val + 1
  · rw [denExclSpace_of_ge π g ℓ hgl, denLabel_apply, denLabelFun]
    have hnot : ¬ m + 1 - g ≤ (⟨v.val + 1 - g, by omega⟩ : Fin (m + 1)).val := by dsimp; omega
    have hveq : (⟨v.val + 1 - g + g - 1, by omega⟩ : Fin m) = v := Fin.ext (by dsimp; omega)
    have hcond : ℓ - 1 ≤ (⟨v.val + 1 - g, by omega⟩ : Fin (m + 1)).val ∧
        (⟨(⟨v.val + 1 - g, by omega⟩ : Fin (m + 1)).val + g - 1, by omega⟩ : Fin m) ∈
          π.gGapLevelExcl g (g + ℓ) :=
      ⟨by dsimp; omega, by
        simpa [hveq] using (Perm.mem_gGapLevelExcl_iff_symm π g (g + ℓ) v).mpr ⟨hvs.1, hgl⟩⟩
    rw [dite_eq_right hnot, dite_eq_left hcond]; simp [hveq]
  · have hlt_gl : v.val + 1 < g + ℓ := Nat.lt_of_not_ge hgl
    rw [denExclSpace_of_lt π g ℓ hlt_gl, denLabel_apply, denLabelFun]
    have hiC := symm_mem_prefixC_of_mem_excl_lt π g ℓ hv hlt_gl
    have hiC' := (mem_prefixC_iff π g ℓ (π.symm v)).mp hiC
    have hnot_hi : ¬ m + 1 - g ≤ (π.symm v).castSucc.val := by dsimp; omega
    have hnot_gl : ¬ (ℓ - 1 ≤ (π.symm v).castSucc.val ∧
        (⟨(π.symm v).castSucc.val + g - 1, by omega⟩ : Fin m) ∈
          π.gGapLevelExcl g (g + ℓ)) := by
      rintro ⟨h1, _⟩; dsimp at h1; omega
    have hcondC : ∃ hlt : (π.symm v).castSucc.val < m,
        (⟨(π.symm v).castSucc.val, hlt⟩ : Fin m) ∈ prefixC π g ℓ := ⟨(π.symm v).isLt, hiC⟩
    rw [dite_eq_right hnot_hi, dite_eq_right hnot_gl, dite_eq_left hcondC]; simp

/-- Case 2b of `denLabel`: index `i ∈ prefixC π g ℓ`. -/
theorem denLabel_apply_prefixC (π : Perm (Fin m)) {g ℓ : ℕ} (hg : 1 ≤ g) (hℓ : 1 ≤ ℓ)
    (hn : g + ℓ ≤ m + 1) {i : Fin m} (hi : i ∈ prefixC π g ℓ) :
    (denLabel π g ℓ hg hℓ hn i.castSucc).val =
      g + ((π.gGapLevelExcl g ℓ).filter fun w ↦ π i < w).card := by
  have hi' := (mem_prefixC_iff π g ℓ i).mp hi
  have hv : π i ∈ π.gGapLevelExcl g ℓ := (Perm.mem_gGapLevelExcl_iff π g ℓ _).mpr ⟨i, hi'.1, rfl⟩
  have hsp : denExclSpace π g ℓ (π i) = i.castSucc := by
    rw [denExclSpace_of_lt π g ℓ hi'.2.1, Equiv.symm_apply_apply]
  rw [← hsp, denLabel_apply_excl π hg hℓ hn hv]

/-- Case 3 of `denLabel`: index `i ∈ prefixB π g ℓ`. -/
theorem denLabel_apply_prefixB (π : Perm (Fin m)) {g ℓ : ℕ} (hg : 1 ≤ g) (hℓ : 1 ≤ ℓ)
    (hn : g + ℓ ≤ m + 1) {i : Fin m} (hi : i ∈ prefixB π g ℓ) :
    (denLabel π g ℓ hg hℓ hn i.castSucc).val =
      g + (π.gGapLevelExcl g ℓ).card + ((prefixB π g ℓ).filter fun j ↦ j < i).card := by
  have hi' := (mem_prefixB_iff π g ℓ i).mp hi
  rw [denLabel_apply, denLabelFun]
  have hnot_hi : ¬ m + 1 - g ≤ i.castSucc.val := by dsimp; omega
  have hnot_gl : ¬ (ℓ - 1 ≤ i.castSucc.val ∧
      (⟨i.castSucc.val + g - 1, by omega⟩ : Fin m) ∈ π.gGapLevelExcl g (g + ℓ)) := by
    rintro ⟨h1, _⟩; dsimp at h1; omega
  have hnot_C : ¬ ∃ hlt : i.castSucc.val < m,
      (⟨i.castSucc.val, hlt⟩ : Fin m) ∈ prefixC π g ℓ := by
    rintro ⟨_, hC⟩; exact Finset.disjoint_left.mp (disjoint_prefixB_prefixC π g ℓ) hi hC
  have hcondB : ∃ hlt : i.castSucc.val < m,
      (⟨i.castSucc.val, hlt⟩ : Fin m) ∈ prefixB π g ℓ := ⟨i.isLt, hi⟩
  rw [dite_eq_right hnot_hi, dite_eq_right hnot_gl, dite_eq_right hnot_C, dite_eq_left hcondB]; rfl

/-- Case 4 of `denLabel`: remaining space `p ∈ denRemSpaces π g ℓ`. -/
theorem denLabel_apply_rem (π : Perm (Fin m)) {g ℓ : ℕ} (hg : 1 ≤ g) (hℓ : 1 ≤ ℓ)
    (hn : g + ℓ ≤ m + 1) {p : Fin (m + 1)} (hp : p ∈ denRemSpaces π g ℓ) :
    (denLabel π g ℓ hg hℓ hn p).val =
      π.gGapLevelExcedanceCount g ℓ + g + ℓ - 1 +
        ((denRemSpaces π g ℓ).filter fun q ↦ q < p).card := by
  have hcompl := (mem_denRemSpaces_iff π g ℓ p).mp hp
  rw [denLabel_apply, denLabelFun]
  have hnot_hi : ¬ m + 1 - g ≤ p.val := Nat.not_le_of_gt hcompl.1
  have hnot_gl : ¬ (ℓ - 1 ≤ p.val ∧
      (⟨p.val + g - 1, by omega⟩ : Fin m) ∈ π.gGapLevelExcl g (g + ℓ)) := by
    rintro ⟨_, hv⟩; exact hcompl.2.2 _ hv (by dsimp; omega)
  have hnot_C : ¬ ∃ hlt : p.val < m, (⟨p.val, hlt⟩ : Fin m) ∈ prefixC π g ℓ := by
    rintro ⟨hlt, hC⟩
    exact hcompl.2.1 ⟨p.val, hlt⟩ (by rw [prefixBStar_eq_union]; exact Finset.mem_union_right _ hC)
      (Fin.ext rfl)
  have hnot_B : ¬ ∃ hlt : p.val < m, (⟨p.val, hlt⟩ : Fin m) ∈ prefixB π g ℓ := by
    rintro ⟨hlt, hB⟩
    exact hcompl.2.1 ⟨p.val, hlt⟩ (by rw [prefixBStar_eq_union]; exact Finset.mem_union_left _ hB)
      (Fin.ext rfl)
  rw [dite_eq_right hnot_hi, dite_eq_right hnot_gl, dite_eq_right hnot_C, dite_eq_right hnot_B]

/-- Case 4a of `denLabel`: `i ∈ prefixA π g ℓ`. -/
theorem denLabel_apply_prefixA (π : Perm (Fin m)) {g ℓ : ℕ} (hg : 1 ≤ g) (hℓ : 1 ≤ ℓ)
    (hn : g + ℓ ≤ m + 1) {i : Fin m} (hi : i ∈ prefixA π g ℓ) :
    (denLabel π g ℓ hg hℓ hn i.castSucc).val =
      π.gGapLevelExcedanceCount g ℓ + g + ℓ - 1 +
        ((prefixA π g ℓ).filter fun j ↦ j < i).card := by
  have hrem : i.castSucc ∈ denRemSpaces π g ℓ :=
    (mem_denRemSpaces_iff_cases π hℓ hn _).mpr (Or.inl ⟨i, hi, rfl⟩)
  rw [denLabel_apply_rem π hg hℓ hn hrem]; congr 1
  refine Finset.card_bij
    (fun q hq ↦ (⟨q.val, by have := (Finset.mem_filter.mp hq).2; omega⟩ : Fin m))
    (fun q hq ↦ by
      obtain ⟨hqR, hqlt⟩ := Finset.mem_filter.mp hq
      have hi_lt := ((mem_prefixA_iff π g ℓ i).mp hi).2
      rw [mem_denRemSpaces_iff_cases π hℓ hn] at hqR
      rcases hqR with ⟨j, hjA, rfl⟩ | ⟨hqℓ, _, _⟩
      · exact Finset.mem_filter.mpr ⟨hjA, Fin.castSucc_lt_castSucc_iff.mp hqlt⟩
      · have : q.val < i.val := hqlt; omega)
    (fun a _ b _ h ↦ Fin.ext (by have := congrArg Fin.val h; exact this))
    (fun j hj ↦ by
      obtain ⟨hjA, hji⟩ := Finset.mem_filter.mp hj
      exact ⟨j.castSucc, Finset.mem_filter.mpr
        ⟨(mem_denRemSpaces_iff_cases π hℓ hn _).mpr (Or.inl ⟨j, hjA, rfl⟩),
          Fin.castSucc_lt_castSucc_iff.mpr hji⟩, Fin.ext rfl⟩)

/-- Threshold characterization for `denLabel`: a space `p` receives a label
`≤ π.gGapLevelExcedanceCount g ℓ + g + ℓ - 2` iff `p ∉ denRemSpaces π g ℓ`. -/
theorem denLabel_le_threshold_iff (π : Perm (Fin m)) {g ℓ : ℕ} (hg : 1 ≤ g) (hℓ : 1 ≤ ℓ)
    (hn : g + ℓ ≤ m + 1) (p : Fin (m + 1)) :
    (denLabel π g ℓ hg hℓ hn p).val ≤ π.gGapLevelExcedanceCount g ℓ + g + ℓ - 2 ↔
      p ∉ denRemSpaces π g ℓ := by
  have hB := card_prefixB_add_card_gapLevelExcl π hg hn
  by_cases hrem : p ∈ denRemSpaces π g ℓ
  · rw [denLabel_apply_rem π hg hℓ hn hrem]
    exact ⟨fun hle ↦ by omega, fun hnot ↦ absurd hrem hnot⟩
  · simp only [hrem, not_false_eq_true, iff_true]
    by_cases hhi : m + 1 - g ≤ p.val
    · rw [denLabel_apply_ge π hg hℓ hn hhi]; omega
    · have hplt : p.val < m + 1 - g := Nat.lt_of_not_ge hhi
      by_cases hbs : ∃ i ∈ prefixBStar π g ℓ, i.castSucc = p
      · rcases hbs with ⟨i, hiBS, rfl⟩
        rw [prefixBStar_eq_union, Finset.mem_union] at hiBS
        rcases hiBS with hiB | hiC
        · rw [denLabel_apply_prefixB π hg hℓ hn hiB]
          have := card_filter_lt_add_one_add_card_filter_gt (prefixB π g ℓ) hiB; omega
        · rw [denLabel_apply_prefixC π hg hℓ hn hiC]
          have hv : π i ∈ π.gGapLevelExcl g ℓ :=
            (Perm.mem_gGapLevelExcl_iff π g ℓ _).mpr
              ⟨i, ((mem_prefixC_iff π g ℓ i).mp hiC).1, rfl⟩
          have := card_filter_lt_add_one_add_card_filter_gt (π.gGapLevelExcl g ℓ) hv; omega
      · push Not at hbs
        have he : ∃ v ∈ π.gGapLevelExcl g (g + ℓ), v.val + 1 - g = p.val := by
          by_contra hnot; push Not at hnot
          exact hrem ((mem_denRemSpaces_iff π g ℓ p).mpr ⟨hplt, hbs, hnot⟩)
        rcases he with ⟨v, hv, hveq⟩
        have hv' := gapLevelExcl_add_subset π g ℓ hv
        have hgl := ((Perm.mem_gGapLevelExcl_iff_symm π g (g + ℓ) v).mp hv).2
        have hsp : denExclSpace π g ℓ v = p := by
          rw [denExclSpace_of_ge π g ℓ hgl]; exact Fin.ext hveq
        rw [← hsp, denLabel_apply_excl π hg hℓ hn hv']
        have := card_filter_lt_add_one_add_card_filter_gt (π.gGapLevelExcl g ℓ) hv'; omega

end DenLabel

end Papers.arxiv_2501_12083
