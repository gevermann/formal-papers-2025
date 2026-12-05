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

public import Papers.arxiv_2501_12083.Gamma
public import Papers.arxiv_2501_12083.Step1Counting

/-!
# Step 1--2 Denert Counting Helpers for $\gamma_{n,g,\ell}$ (`arxiv-2501.12083`)

This module establishes the label-value decomposition (`denLabel_val_prefixC_eq`), the Step 2
excedance-place sum increment (`sum_gapLevelExcp_gammaStep2`, Eq. `\label{gammare3}`), and the
Step 2 non-excedance word inversion increment (`wordInvCount_nexc_gammaStep2`,
Eq. `\label{gammare4}`) used by `GammaDen` to prove `gapLevelDen_gammaMap`.

## Main declarations

* `lt_of_ge_y_of_excp`: value comparison for `gGapLevelExcedanceLetterPos` indices at or right
  of `(π x).val + 1 - g`.
* `denLabel_val_prefixC_eq`: decomposition of `(denLabel π g ℓ hg hℓ hn x.castSucc).val + 1` on
  `prefixC π g ℓ`.
* `sum_gapLevelExcp_gammaStep2`: Step 2 excedance-place sum increment (Eq. `\label{gammare3}`).
* `filter_finRange_eq_of_sortedLT`: list-filter identity for `SortedLT` lists on `Fin n`.
* `wordInvCount_nexc_gammaStep2`: Step 2 non-excedance word inversion increment via Lemma 3.7
  (Eq. `\label{gammare4}`).

## Source correspondence

- `main.tex` (`arXiv:2501.12083v1`):
  - L1062--1112: label decomposition, excedance-place
    sum increment, and non-excedance inversion count increment across Step 2.

## Formalization Notes

None for the definitions and theorems in this module (see `Step1Counting` for the level-bound
note on `\label{lemgamma2}`).
-/

public section

namespace Papers.arxiv_2501_12083

open Equiv

section GammaDenSteps

variable {m : ℕ}

/-! ### Section 1: Label Value Decomposition and Excedance-Place Sum (Eq. `gammare3`) -/

/-- Any `(g, ℓ)`-excedance position `i ≥ (π x).val + 1 - g` for `x ∈ prefixC π g ℓ` satisfies
`π x < π i`. -/
theorem lt_of_ge_y_of_excp (π : Perm (Fin m)) {g ℓ : ℕ} {x i : Fin m}
    (hx : x ∈ prefixC π g ℓ) (hi : i ∈ π.gGapLevelExcedanceLetterPos g ℓ)
    (hy : (π x).val + 1 - g ≤ i.val) : π x < π i := by
  have hxE :=
    (Perm.mem_gGapLevelExcedanceLetterPos_iff π g ℓ x).mp ((mem_prefixC_iff π g ℓ x).mp hx).1
  have hiE := (Perm.mem_gGapLevelExcedanceLetterPos_iff π g ℓ i).mp hi
  exact Fin.lt_def.mpr (by omega)

/-- Decomposition of `(denLabel π g ℓ hg hℓ hn x.castSucc).val + 1` on `x ∈ prefixC π g ℓ` into
`g + π.gGapLevelExcedanceCount g ℓ + u + u' + v + v'`. -/
theorem denLabel_val_prefixC_eq (π : Perm (Fin m)) {g ℓ : ℕ} (hg : 1 ≤ g) (hℓ : 1 ≤ ℓ)
    (hn : g + ℓ ≤ m + 1) {x : Fin m} (hx : x ∈ prefixC π g ℓ) :
    let y := (π x).val + 1 - g
    let u := ((π.gGapLevelExcedanceLetterPos g (g + ℓ)).filter fun i : Fin m ↦ i.val < y).card
    let u' := ((π.gGapLevelExcedanceLetterPos g (g + ℓ)).filter fun i : Fin m ↦
      y ≤ i.val ∧ i.val + 1 < ℓ).card
    let v := ((π.gGapLevelExcedanceLetterPos g ℓ).filter fun i : Fin m ↦
      i.val < y ∧ (π x).val ≤ (π i).val ∧ (π i).val + 1 < g + ℓ).card
    let v' := ((π.gGapLevelExcedanceLetterPos g ℓ).filter fun i : Fin m ↦
      y ≤ i.val ∧ i.val + 1 < ℓ ∧ (π i).val + 1 < g + ℓ).card
    (denLabel π g ℓ hg hℓ hn x.castSucc).val + 1 =
      g + π.gGapLevelExcedanceCount g ℓ + u + u' + v + v' := by
  intro y u u' v v'
  have hxC := (mem_prefixC_iff π g ℓ x).mp hx
  have hxE := (Perm.mem_gGapLevelExcedanceLetterPos_iff π g ℓ x).mp hxC.1
  rw [denLabel_apply_prefixC π hg hℓ hn hx]
  have hbij : ((π.gGapLevelExcl g ℓ).filter fun w ↦ π x < w).card =
      ((π.gGapLevelExcedanceLetterPos g ℓ).filter fun i : Fin m ↦ π x < π i).card := by
    refine (Finset.card_bij (fun i _ ↦ π i)
      (fun i hi ↦ by
        obtain ⟨hiE, hgt⟩ := Finset.mem_filter.mp hi
        exact Finset.mem_filter.mpr
          ⟨(Perm.mem_gGapLevelExcl_iff _ _ _ _).mpr ⟨i, hiE, rfl⟩, hgt⟩)
      (fun _ _ _ _ h ↦ π.injective h)
      (fun w hw ↦ by
        obtain ⟨hwE, hgt⟩ := Finset.mem_filter.mp hw
        obtain ⟨i, hiE, rfl⟩ := (Perm.mem_gGapLevelExcl_iff _ _ _ _).mp hwE
        exact ⟨i, Finset.mem_filter.mpr ⟨hiE, hgt⟩, rfl⟩)).symm
  let S_ge := (π.gGapLevelExcedanceLetterPos g ℓ).filter fun i : Fin m ↦ ℓ ≤ i.val + 1
  let S_u := (π.gGapLevelExcedanceLetterPos g (g + ℓ)).filter fun i : Fin m ↦ i.val < y
  let S_u' := (π.gGapLevelExcedanceLetterPos g (g + ℓ)).filter fun i : Fin m ↦
    y ≤ i.val ∧ i.val + 1 < ℓ
  let S_v := (π.gGapLevelExcedanceLetterPos g ℓ).filter fun i : Fin m ↦
    i.val < y ∧ (π x).val ≤ (π i).val ∧ (π i).val + 1 < g + ℓ
  let S_v0 := S_v.filter fun i ↦ i ≠ x
  let S_v' := (π.gGapLevelExcedanceLetterPos g ℓ).filter fun i : Fin m ↦
    y ≤ i.val ∧ i.val + 1 < ℓ ∧ (π i).val + 1 < g + ℓ
  have hge_card : S_ge.card = π.gGapLevelExcedanceCount g ℓ :=
    (Perm.gGapLevelExcedanceCount_eq_card_filter_excedanceLetterPos π g ℓ).symm
  have hx_mem_Sv : x ∈ S_v := Finset.mem_filter.mpr
    ⟨hxC.1, by dsimp [y]; omega, le_rfl, hxC.2.1⟩
  have hSv_card : S_v0.card + 1 = v := by
    have hsplit := Finset.card_filter_add_card_filter_not (s := S_v) (p := fun i ↦ i ≠ x)
    have h1 : S_v.filter (fun i ↦ ¬ i ≠ x) = {x} := by
      ext i; simp only [Finset.mem_filter, not_not, Finset.mem_singleton]
      exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨h.symm ▸ hx_mem_Sv, h⟩⟩
    rw [h1, Finset.card_singleton] at hsplit; exact hsplit
  have hpart : (π.gGapLevelExcedanceLetterPos g ℓ).filter (fun i : Fin m ↦ π x < π i) =
      S_ge ∪ S_u ∪ S_u' ∪ S_v0 ∪ S_v' := by
    ext i; simp only [Finset.mem_union, Finset.mem_filter, S_ge, S_u, S_u', S_v0, S_v, S_v']
    constructor
    · rintro ⟨hiE, hgt⟩
      have hiE' := (Perm.mem_gGapLevelExcedanceLetterPos_iff π g ℓ i).mp hiE
      by_cases hiℓ : ℓ ≤ i.val + 1
      · exact Or.inl (Or.inl (Or.inl (Or.inl ⟨hiE, hiℓ⟩)))
      · have hilt : i.val + 1 < ℓ := Nat.lt_of_not_ge hiℓ
        by_cases hgl : g + ℓ ≤ (π i).val + 1
        · have hi_add : i ∈ π.gGapLevelExcedanceLetterPos g (g + ℓ) :=
            (Perm.mem_gGapLevelExcedanceLetterPos_iff _ _ _ _).mpr ⟨hiE'.1, hgl⟩
          by_cases hiy : i.val < y
          · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨hi_add, hiy⟩)))
          · exact Or.inl (Or.inl (Or.inr ⟨hi_add, Nat.le_of_not_lt hiy, hilt⟩))
        · have hgl_lt : (π i).val + 1 < g + ℓ := Nat.lt_of_not_ge hgl
          by_cases hiy : i.val < y
          · exact Or.inl (Or.inr ⟨⟨hiE, hiy, Fin.le_def.mpr hgt.le, hgl_lt⟩,
              fun h ↦ (h ▸ hgt).ne rfl⟩)
          · exact Or.inr ⟨hiE, Nat.le_of_not_lt hiy, hilt, hgl_lt⟩
    · rintro ((((⟨hiE, hiℓ⟩ | ⟨hi_add, hiy⟩) | ⟨hi_add, _, _⟩) |
        ⟨⟨hiE, _, hle, _⟩, hne⟩) | ⟨hiE, hiy, _, _⟩)
      · have hiE' := (Perm.mem_gGapLevelExcedanceLetterPos_iff π g ℓ i).mp hiE
        exact ⟨hiE, Fin.lt_def.mpr (by omega)⟩
      · have hi_add' := (Perm.mem_gGapLevelExcedanceLetterPos_iff π g (g + ℓ) i).mp hi_add
        exact ⟨(Perm.mem_gGapLevelExcedanceLetterPos_iff π g ℓ i).mpr ⟨hi_add'.1, by omega⟩,
          Fin.lt_def.mpr (by omega)⟩
      · have hi_add' := (Perm.mem_gGapLevelExcedanceLetterPos_iff π g (g + ℓ) i).mp hi_add
        exact ⟨(Perm.mem_gGapLevelExcedanceLetterPos_iff π g ℓ i).mpr ⟨hi_add'.1, by omega⟩,
          Fin.lt_def.mpr (by omega)⟩
      · exact ⟨hiE, lt_of_le_of_ne (Fin.le_def.mpr hle) fun h ↦ hne (π.injective h.symm)⟩
      · exact ⟨hiE, lt_of_ge_y_of_excp π hx hiE hiy⟩
  have hd_ge_u : Disjoint S_ge S_u := Finset.disjoint_left.mpr fun i h1 h2 ↦ by
    have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2
    dsimp [y] at *; omega
  have hd_u' : Disjoint (S_ge ∪ S_u) S_u' := Finset.disjoint_left.mpr fun i h1 h2 ↦ by
    have := (Finset.mem_filter.mp h2).2
    rcases Finset.mem_union.mp h1 with h | h <;> have := (Finset.mem_filter.mp h).2 <;> omega
  have hd_v0 : Disjoint (S_ge ∪ S_u ∪ S_u') S_v0 := Finset.disjoint_left.mpr fun i h1 h2 ↦ by
    have := (Finset.mem_filter.mp (Finset.mem_filter.mp h2).1).2
    simp only [Finset.mem_union, Finset.mem_filter, S_ge, S_u, S_u'] at h1
    rcases h1 with (⟨_, _⟩ | ⟨ha, _⟩) | ⟨ha, _⟩
    · dsimp [y] at *; omega
    · have := (Perm.mem_gGapLevelExcedanceLetterPos_iff _ _ _ _).mp ha; omega
    · have := (Perm.mem_gGapLevelExcedanceLetterPos_iff _ _ _ _).mp ha; omega
  have hd_v' : Disjoint (S_ge ∪ S_u ∪ S_u' ∪ S_v0) S_v' :=
    Finset.disjoint_left.mpr fun i h1 h2 ↦ by
      have := (Finset.mem_filter.mp h2).2
      simp only [Finset.mem_union, Finset.mem_filter, S_ge, S_u, S_u', S_v0, S_v] at h1
      rcases h1 with ((⟨_, _⟩ | ⟨_, _⟩) | ⟨ha, _⟩) | ⟨⟨_, _, _, _⟩, _⟩
      · omega
      · omega
      · have := (Perm.mem_gGapLevelExcedanceLetterPos_iff _ _ _ _).mp ha; omega
      · omega
  rw [hbij, hpart, Finset.card_union_of_disjoint hd_v', Finset.card_union_of_disjoint hd_v0,
    Finset.card_union_of_disjoint hd_u', Finset.card_union_of_disjoint hd_ge_u, hge_card]
  dsimp only [u, u', v', S_u, S_u', S_v'] at *
  omega

/-- **Equation `gammare3`**: Step 2 increases the sum `∑ i ∈ gExcp_ℓ, (i.val + g)` by
`π.gGapLevelExcedanceCount g ℓ`. -/
theorem sum_gapLevelExcp_gammaStep2 (π : Perm (Fin m)) {g ℓ : ℕ} (hg : 1 ≤ g)
    (hn : g + ℓ ≤ m + 1) {x : Fin m} (hx : x ∈ prefixC π g ℓ) :
    ∑ j ∈ (gammaStep2 π g ℓ hg hn x hx).gGapLevelExcedanceLetterPos g ℓ, (j.val + g) =
      (∑ i ∈ π.gGapLevelExcedanceLetterPos g ℓ, (i.val + g)) +
        π.gGapLevelExcedanceCount g ℓ := by
  let ℓ₀ : Fin (m + 1) := ⟨ℓ - 1, by omega⟩
  have hxC := (mem_prefixC_iff π g ℓ x).mp hx
  rw [gapLevelExcp_gammaStep2 π hg hn hx, Finset.sum_map]
  have hterm : ∀ i ∈ π.gGapLevelExcedanceLetterPos g ℓ, ((ℓ₀.succAboveEmb i).val + g) =
      (i.val + g) + if ℓ ≤ i.val + 1 then 1 else 0 := fun i _ ↦ by
    dsimp [Fin.succAboveEmb_apply]
    rcases lt_or_ge i.castSucc ℓ₀ with hlt | hle
    · have hnot : ¬ (ℓ ≤ i.val + 1) := by
        have : i.val < ℓ₀.val := hlt; dsimp [ℓ₀] at this; omega
      rw [Fin.succAbove_of_castSucc_lt ℓ₀ i hlt, Fin.val_castSucc, ite_eq_right hnot, add_zero]
    · have hge : ℓ ≤ i.val + 1 := by
        have : ℓ₀.val ≤ i.val := hle; dsimp [ℓ₀] at this; omega
      rw [Fin.succAbove_of_le_castSucc ℓ₀ i hle, Fin.val_succ, ite_eq_left hge]; omega
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_ite, Finset.sum_const,
    Finset.sum_const_zero, smul_eq_mul, mul_one, add_zero,
    Perm.gGapLevelExcedanceCount_eq_card_filter_excedanceLetterPos]

/-! ### Section 2: Step 2 Non-Excedance Inversion Count (Eq. `gammare4`) -/

/-- Filtering `List.finRange n` by membership in a `SortedLT` list `L` recovers `L`. -/
theorem filter_finRange_eq_of_sortedLT {n : ℕ} {L : List (Fin n)} (hL : L.SortedLT) :
    (List.finRange n).filter (fun i ↦ decide (i ∈ L)) = L :=
  (List.sortedLT_iff_pairwise.mpr ((List.sortedLT_finRange n).pairwise.filter _)).eq_of_mem_iff
    hL fun i ↦ by simp

/-- **Equation `gammare4`**: Step 2 increments `(gGapLevelNexcWord g ℓ).wordInvCount` by
`u + v + (g - 1)`. -/
theorem wordInvCount_nexc_gammaStep2 (π : Perm (Fin m)) {g ℓ : ℕ} (hg : 1 ≤ g)
    (hn : g + ℓ ≤ m + 1) {x : Fin m} (hx : x ∈ prefixC π g ℓ) :
    ((gammaStep2 π g ℓ hg hn x hx).gGapLevelNexcWord g ℓ).wordInvCount =
      (π.gGapLevelNexcWord g ℓ).wordInvCount +
        ((π.gGapLevelExcedanceLetterPos g (g + ℓ)).filter fun i : Fin m ↦
          i.val < (π x).val + 1 - g).card +
        ((π.gGapLevelExcedanceLetterPos g ℓ).filter fun i : Fin m ↦
          i.val < (π x).val + 1 - g ∧ (π x).val ≤ (π i).val ∧
            (π i).val + 1 < g + ℓ).card +
        (g - 1) := by
  have hxC := (mem_prefixC_iff π g ℓ x).mp hx
  have hxE := (Perm.mem_gGapLevelExcedanceLetterPos_iff π g ℓ x).mp hxC.1
  let θ := gammaStep2 π g ℓ hg hn x hx
  let I := gammaIList π g ℓ x
  let J := gammaJList π g ℓ x
  let y := (π x).val + 1 - g
  let ℓ₀ : Fin (m + 1) := ⟨ℓ - 1, by omega⟩
  let Iext : List (Fin (m + 1)) := ℓ₀ :: I.map Fin.castSucc
  let ik : Fin (m + 1) := Iext[I.length]'(by simp [Iext])
  have hθ_ik : θ ik = (π x).castSucc := by
    have h := gammaStep2_apply_Iext_val π hg hn hx (r := I.length) (Nat.lt_succ_self _)
    dsimp only [I] at h
    rw [dite_eq_right (lt_irrefl _)] at h
    exact h
  have hik_nexc : ik ∉ θ.gGapLevelExcedanceLetterPos g ℓ := by
    simpa [θ, I, Iext, ik, ℓ₀] using
      gammaStep2_apply_Iext_not_excp π hg hn hx (r := I.length) (Nat.lt_succ_self _)
  let S_I : Finset (Fin m) := Finset.univ.filter fun i : Fin m ↦
    y ≤ i.val ∧ i.val < ℓ - 1 ∧ i ∉ π.gGapLevelExcedanceLetterPos g ℓ
  have hI_eq_rev : I = (S_I.sort (· ≤ ·)).reverse := gammaIList_def π g ℓ x
  have hik_last : ∀ hpos : 0 < I.length,
      ik = (I[I.length - 1]'(Nat.sub_lt hpos Nat.zero_lt_one)).castSucc := fun hpos ↦ by
    have h1 : (ℓ₀ :: List.map Fin.castSucc I)[(I.length - 1) + 1]'(by simp; omega) =
        (List.map Fin.castSucc I)[I.length - 1]'(by simp; omega) := by
      rw [List.getElem_cons_succ]
    have h2 : (List.map Fin.castSucc I)[I.length - 1]'(by simp; omega) =
        (I[I.length - 1]'(Nat.sub_lt hpos Nat.zero_lt_one)).castSucc := List.getElem_map _
    have hopt := congrArg (fun k : ℕ ↦ (ℓ₀ :: List.map Fin.castSucc I)[k]?)
      (show I.length = (I.length - 1) + 1 by omega)
    rw [List.getElem?_eq_getElem (by simp), List.getElem?_eq_getElem (by simp; omega),
      Option.some.injEq, h1, h2] at hopt
    exact hopt
  have hik_le_ell : ik.val ≤ ℓ - 1 := by
    rcases Nat.eq_zero_or_pos I.length with h0 | hpos
    · have h0' : Iext[I.length]'(by simp [Iext]) = ℓ₀ := by simp [Iext, h0]
      change (Iext[I.length]'(by simp [Iext])).val ≤ ℓ - 1
      rw [h0']
    · rw [hik_last hpos, Fin.val_castSucc]
      exact ((mem_gammaIList_iff π g ℓ x _).mp (List.getElem_mem _)).2.1.le
  have hy_le_ik : y ≤ ik.val := by
    rcases Nat.eq_zero_or_pos I.length with h0 | hpos
    · have h0' : Iext[I.length]'(by simp [Iext]) = ℓ₀ := by simp [Iext, h0]
      change y ≤ (Iext[I.length]'(by simp [Iext])).val
      rw [h0']; dsimp [ℓ₀, y]; omega
    · rw [hik_last hpos, Fin.val_castSucc]
      exact ((mem_gammaIList_iff π g ℓ x _).mp (List.getElem_mem _)).1
  have hik_eq_min : ∀ hne : S_I.Nonempty, ik = (S_I.min' hne).castSucc := fun hne ↦ by
    have hneL : I ≠ [] := by
      rcases hne with ⟨i, hi⟩
      exact List.ne_nil_of_mem ((mem_gammaIList_iff π g ℓ x i).mpr (Finset.mem_filter.mp hi).2)
    have hpos : 0 < I.length := List.length_pos_of_ne_nil hneL
    have hlast_opt : some (I[I.length - 1]'(Nat.sub_lt hpos Nat.zero_lt_one)) =
        (S_I.sort (· ≤ ·)).reverse.getLast? := by
      rw [← List.getLast_eq_getElem hneL, ← List.getLast?_eq_some_getLast hneL, hI_eq_rev]
    rw [List.getLast?_eq_some_getLast (by rw [← hI_eq_rev]; exact hneL),
      Option.some.injEq] at hlast_opt
    rw [hik_last hpos, Fin.castSucc_inj, hlast_opt]
    exact getLast_reverse_sort_eq_min' S_I hne
  have hinterval : ∀ z : Fin (m + 1), (θ ik).val + 1 - g ≤ z.val → z.val < ik.val →
      z ∈ θ.gGapLevelExcedanceLetterPos g ℓ := fun z hz1 hz2 ↦ by
    rw [hθ_ik, Fin.val_castSucc] at hz1
    by_contra hnot
    have hz_mem := (gammaStep2_fact1 π hg hn hx z).mp ⟨hz1, by omega, hnot⟩
    rcases List.mem_cons.mp hz_mem with rfl | hm
    · dsimp [ℓ₀] at hz2; omega
    · obtain ⟨j, hjI, rfl⟩ := List.mem_map.mp hm
      have hjS : j ∈ S_I := Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, (mem_gammaIList_iff π g ℓ x j).mp hjI⟩
      rw [hik_eq_min ⟨j, hjS⟩, Fin.val_castSucc, Fin.val_castSucc] at hz2
      exact absurd hz2 (not_lt_of_ge (Finset.min'_le S_I j hjS))
  have h1_nexc := card_nexc_gt_lt_eq_zero θ ik (by rw [hθ_ik]; simp; omega)
    (by rw [hθ_ik]; simp; omega) hinterval
  have h2_nexc := card_nexc_lt_gt_eq_add hg θ ik (by rw [hθ_ik]; simp; omega)
    (by rw [hθ_ik]; simp; omega) (by rw [hθ_ik]; simp only [Fin.val_castSucc]; omega)
    (by rw [hθ_ik]; simp; omega) hinterval
  let f (i : Fin m) : Fin (m + 1) :=
    if i.val < y then i.castSucc
    else if i.val < ℓ - 1 then
      if hne : (S_I.filter fun j ↦ i < j).Nonempty then
        ((S_I.filter fun j ↦ i < j).min' hne).castSucc
      else ℓ₀
    else i.succ
  have hf_lt : ∀ i, i.val < y → f i = i.castSucc := fun i hi ↦ by
    dsimp only [f]; rw [ite_eq_left hi]
  have hf_mid : ∀ i, y ≤ i.val → i.val < ℓ - 1 →
      ∀ hne : (S_I.filter fun j ↦ i < j).Nonempty,
      f i = ((S_I.filter fun j ↦ i < j).min' hne).castSucc := fun i hi1 hi2 hne ↦ by
    dsimp only [f]; rw [ite_eq_right (not_lt.mpr hi1), ite_eq_left hi2, dite_eq_left hne]
  have hf_top : ∀ i, y ≤ i.val → i.val < ℓ - 1 →
      ¬ (S_I.filter fun j ↦ i < j).Nonempty → f i = ℓ₀ := fun i hi1 hi2 hne ↦ by
    dsimp only [f]; rw [ite_eq_right (not_lt.mpr hi1), ite_eq_left hi2, dite_eq_right hne]
  have hf_ge : ∀ i, ℓ - 1 ≤ i.val → f i = i.succ := fun i hi ↦ by
    dsimp only [f]
    rw [ite_eq_right (by dsimp [y]; omega), ite_eq_right (not_lt.mpr hi)]
  have hf_mem : ∀ i ∉ π.gGapLevelExcedanceLetterPos g ℓ,
      f i ∉ θ.gGapLevelExcedanceLetterPos g ℓ ∧ θ (f i) = (π i).castSucc := by
    intro i hiN
    by_cases hiy : i.val < y
    · rw [hf_lt i hiy]
      have hi_lt : i.val < ℓ - 1 := by dsimp [y] at hiy; omega
      have hiI : i ∉ I := fun hm ↦ by
        have := ((mem_gammaIList_iff π g ℓ x i).mp hm).1; dsimp [y] at hiy; omega
      have hiJ : i ∉ J := fun hm ↦ hiN ((mem_gammaJList_iff π g ℓ x i).mp hm).2.1
      have hi_not_add : i ∉ π.gGapLevelExcedanceLetterPos g (g + ℓ) := fun hm ↦ by
        rw [Perm.mem_gGapLevelExcedanceLetterPos_iff] at hm
        exact hiN ((Perm.mem_gGapLevelExcedanceLetterPos_iff π g ℓ i).mpr ⟨hm.1, by omega⟩)
      refine ⟨mt ((gammaStep2_fact3 π hg hn hx).1 i hi_lt).mp hiN, ?_⟩
      rw [gammaStep2_apply_castSucc_of_notMem π hg hn hx hi_lt hiI hiJ,
        shiftAddLevelVal_of_not_excp π g ℓ hi_not_add]
    · have hiy' : y ≤ i.val := Nat.le_of_not_lt hiy
      by_cases hiℓ : i.val < ℓ - 1
      · have hiS : i ∈ S_I := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hiy', hiℓ, hiN⟩
        have hiI : i ∈ I := (mem_gammaIList_iff π g ℓ x i).mpr ⟨hiy', hiℓ, hiN⟩
        by_cases hne : (S_I.filter fun j ↦ i < j).Nonempty
        · rw [hf_mid i hiy' hiℓ hne]
          let nxt := (S_I.filter fun j ↦ i < j).min' hne
          have hnxt_mem : nxt ∈ S_I := (Finset.mem_filter.mp (Finset.min'_mem _ hne)).1
          have hi_lt_nxt : i < nxt := (Finset.mem_filter.mp (Finset.min'_mem _ hne)).2
          have hnxt_I : nxt ∈ I := (mem_gammaIList_iff π g ℓ x nxt).mpr
            (Finset.mem_filter.mp hnxt_mem).2
          obtain ⟨r, hr, hreq⟩ := List.getElem_of_mem hnxt_I
          have hr1_lt : r + 1 < I.length := by
            by_contra hnot
            have hr_last : r = I.length - 1 := by omega
            have hneL : I ≠ [] := List.ne_nil_of_mem hnxt_I
            have hmin : I[r]'hr = S_I.min' ⟨i, hiS⟩ := by
              have hopt : some (I[r]'hr) = (S_I.sort (· ≤ ·)).reverse.getLast? := by
                rw [← List.getElem?_eq_getElem hr, hr_last,
                  List.getElem?_eq_getElem (Nat.sub_lt (by omega) Nat.zero_lt_one),
                  ← List.getLast_eq_getElem hneL, ← List.getLast?_eq_some_getLast hneL, hI_eq_rev]
              rw [List.getLast?_eq_some_getLast (by rw [← hI_eq_rev]; exact hneL),
                Option.some.injEq] at hopt
              rw [hopt]; exact getLast_reverse_sort_eq_min' S_I ⟨i, hiS⟩
            rw [hreq] at hmin
            exact not_le_of_gt hi_lt_nxt (hmin ▸ Finset.min'_le S_I i hiS)
          have hsucc_eq : I[r + 1]'hr1_lt = i := by
            have hr1_rev : r + 1 < (S_I.sort (· ≤ ·)).reverse.length := hI_eq_rev ▸ hr1_lt
            have hmax := reverse_sort_getElem_succ_eq_max' S_I (k := r) hr1_rev
            have hget_r :
                (S_I.sort (· ≤ ·)).reverse[r]'(Nat.lt_of_succ_lt hr1_rev) = I[r]'hr := by
              have hopt := congrArg (fun l : List (Fin m) ↦ l[r]?) hI_eq_rev
              rw [List.getElem?_eq_getElem hr,
                List.getElem?_eq_getElem (Nat.lt_of_succ_lt hr1_rev), Option.some.injEq] at hopt
              exact hopt.symm
            have hget_r1 : (S_I.sort (· ≤ ·)).reverse[r + 1]'hr1_rev = I[r + 1]'hr1_lt := by
              have hopt := congrArg (fun l : List (Fin m) ↦ l[r + 1]?) hI_eq_rev
              rw [List.getElem?_eq_getElem hr1_lt, List.getElem?_eq_getElem hr1_rev,
                Option.some.injEq] at hopt
              exact hopt.symm
            dsimp only at hmax
            rw [← hget_r1, hmax]
            refine le_antisymm (Finset.max'_le _ _ _ fun w hw ↦ ?_)
              (Finset.le_max' _ _ (Finset.mem_filter.mpr
                ⟨hiS, by rw [hget_r, hreq]; exact hi_lt_nxt⟩))
            obtain ⟨hwS, hwnxt⟩ := Finset.mem_filter.mp hw
            rw [hget_r, hreq] at hwnxt
            by_contra hlt
            exact not_le_of_gt hwnxt
              (Finset.min'_le _ w (Finset.mem_filter.mpr ⟨hwS, lt_of_not_ge hlt⟩))
          have h_nexc := gammaStep2_apply_Iext_not_excp π hg hn hx (r := r + 1)
            (Nat.succ_lt_succ hr)
          have h_val := gammaStep2_apply_Iext_val π hg hn hx (r := r + 1)
            (Nat.succ_lt_succ hr)
          have hget : ((ℓ₀ :: I.map Fin.castSucc)[r + 1]'(by simp [hr])) = nxt.castSucc := by
            rw [List.getElem_cons_succ, List.getElem_map, hreq]
          dsimp only at h_nexc h_val
          rw [show (⟨ℓ - 1, by omega⟩ : Fin (m + 1)) = ℓ₀ from rfl, hget] at h_nexc h_val
          rw [dite_eq_left hr1_lt, hsucc_eq] at h_val
          exact ⟨h_nexc, h_val⟩
        · rw [hf_top i hiy' hiℓ hne]
          have hneL : I ≠ [] := List.ne_nil_of_mem hiI
          have h0_lt : 0 < I.length := List.length_pos_of_ne_nil hneL
          have h0_eq : I[0]'h0_lt = i := by
            have hopt : some (I[0]'h0_lt) = (S_I.sort (· ≤ ·)).reverse.head? := by
              rw [← List.head_eq_getElem_zero hneL, ← List.head?_eq_some_head hneL, hI_eq_rev]
            rw [List.head?_eq_some_head (by rw [← hI_eq_rev]; exact hneL),
              Option.some.injEq] at hopt
            rw [hopt, head_reverse_sort_eq_max' S_I ⟨i, hiS⟩]
            refine le_antisymm (by
              by_contra hnot
              exact hne ⟨S_I.max' ⟨i, hiS⟩, Finset.mem_filter.mpr
                ⟨Finset.max'_mem S_I ⟨i, hiS⟩, lt_of_not_ge hnot⟩⟩)
              (Finset.le_max' S_I i hiS)
          have h_nexc := gammaStep2_apply_Iext_not_excp π hg hn hx (r := 0) (Nat.zero_lt_succ _)
          have h_val := gammaStep2_apply_Iext_val π hg hn hx (r := 0) (Nat.zero_lt_succ _)
          dsimp only at h_nexc h_val
          rw [List.getElem_cons_zero] at h_nexc h_val
          rw [dite_eq_left h0_lt, h0_eq] at h_val
          exact ⟨h_nexc, h_val⟩
      · have hi_ge : ℓ - 1 ≤ i.val := Nat.le_of_not_lt hiℓ
        rw [hf_ge i hi_ge]
        have hi_not_add : i ∉ π.gGapLevelExcedanceLetterPos g (g + ℓ) := fun hm ↦ by
          rw [Perm.mem_gGapLevelExcedanceLetterPos_iff] at hm
          exact hiN ((Perm.mem_gGapLevelExcedanceLetterPos_iff π g ℓ i).mpr ⟨hm.1, by omega⟩)
        refine ⟨mt (gammaStep2_fact4 π hg hn hx hi_ge).1.mp hiN, ?_⟩
        rw [gammaStep2_apply_succ π hg hn hx hi_ge, shiftAddLevelVal_of_not_excp π g ℓ hi_not_add]
  have hf_strict : ∀ a ∉ π.gGapLevelExcedanceLetterPos g ℓ,
      ∀ b ∉ π.gGapLevelExcedanceLetterPos g ℓ, a < b → f a < f b := by
    intro a ha b hb hab
    by_cases hay : a.val < y
    · rw [hf_lt a hay]
      by_cases hby : b.val < y
      · rw [hf_lt b hby, Fin.castSucc_lt_castSucc_iff]; exact hab
      · have hby' : y ≤ b.val := Nat.le_of_not_lt hby
        by_cases hbℓ : b.val < ℓ - 1
        · by_cases hbne : (S_I.filter fun j ↦ b < j).Nonempty
          · rw [hf_mid b hby' hbℓ hbne, Fin.castSucc_lt_castSucc_iff]
            exact lt_trans hab (Finset.mem_filter.mp (Finset.min'_mem _ hbne)).2
          · rw [hf_top b hby' hbℓ hbne]
            exact Fin.lt_def.mpr (by dsimp [ℓ₀, y] at *; omega)
        · rw [hf_ge b (Nat.le_of_not_lt hbℓ)]
          exact Fin.lt_def.mpr (by simp only [Fin.val_castSucc, Fin.val_succ]; omega)
    · have hay' : y ≤ a.val := Nat.le_of_not_lt hay
      have hby' : y ≤ b.val := le_trans hay' (Fin.le_def.mp hab.le)
      by_cases haℓ : a.val < ℓ - 1
      · have haS : a ∈ S_I := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hay', haℓ, ha⟩
        by_cases hane : (S_I.filter fun j ↦ a < j).Nonempty
        · rw [hf_mid a hay' haℓ hane]
          have hm := (Finset.mem_filter.mp (Finset.min'_mem _ hane)).1
          have hm_lt := (Finset.mem_filter.mp hm).2.2.1
          by_cases hbℓ : b.val < ℓ - 1
          · have hbS : b ∈ S_I := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hby', hbℓ, hb⟩
            have hle : (S_I.filter fun j ↦ a < j).min' hane ≤ b :=
              Finset.min'_le _ b (Finset.mem_filter.mpr ⟨hbS, hab⟩)
            by_cases hbne : (S_I.filter fun j ↦ b < j).Nonempty
            · rw [hf_mid b hby' hbℓ hbne, Fin.castSucc_lt_castSucc_iff]
              exact lt_of_le_of_lt hle (Finset.mem_filter.mp (Finset.min'_mem _ hbne)).2
            · rw [hf_top b hby' hbℓ hbne]
              exact Fin.lt_def.mpr (by dsimp [ℓ₀]; exact hm_lt)
          · rw [hf_ge b (Nat.le_of_not_lt hbℓ)]
            exact Fin.lt_def.mpr (by simp only [Fin.val_castSucc, Fin.val_succ]; omega)
        · rw [hf_top a hay' haℓ hane]
          have hbℓ : ¬ b.val < ℓ - 1 := fun hlt ↦
            hane ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
              ⟨Finset.mem_univ _, hby', hlt, hb⟩, hab⟩⟩
          rw [hf_ge b (Nat.le_of_not_lt hbℓ)]
          exact Fin.lt_def.mpr (by simp only [Fin.val_succ]; dsimp [ℓ₀]; omega)
      · have ha_ge : ℓ - 1 ≤ a.val := Nat.le_of_not_lt haℓ
        have hb_ge : ℓ - 1 ≤ b.val := le_trans ha_ge (Fin.le_def.mp hab.le)
        rw [hf_ge a ha_ge, hf_ge b hb_ge]
        exact Fin.lt_def.mpr (Nat.succ_lt_succ hab)
  have hf_ne_ik : ∀ i ∉ π.gGapLevelExcedanceLetterPos g ℓ, f i ≠ ik := by
    intro i hiN heq
    by_cases hiy : i.val < y
    · rw [hf_lt i hiy] at heq
      have hval := congrArg Fin.val heq; rw [Fin.val_castSucc] at hval; omega
    · have hiy' : y ≤ i.val := Nat.le_of_not_lt hiy
      by_cases hiℓ : i.val < ℓ - 1
      · have hiS : i ∈ S_I := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hiy', hiℓ, hiN⟩
        have hik_val := hik_eq_min ⟨i, hiS⟩
        by_cases hne : (S_I.filter fun j ↦ i < j).Nonempty
        · rw [hf_mid i hiy' hiℓ hne, hik_val, Fin.castSucc_inj] at heq
          have hi_lt := (Finset.mem_filter.mp (Finset.min'_mem _ hne)).2
          have hle := Finset.min'_le S_I i hiS
          rw [heq] at hi_lt; exact not_lt_of_ge hle hi_lt
        · rw [hf_top i hiy' hiℓ hne, hik_val] at heq
          have hmin_mem := (Finset.mem_filter.mp (Finset.min'_mem S_I ⟨i, hiS⟩)).2.2.1
          have hval := congrArg Fin.val heq
          rw [Fin.val_castSucc] at hval; dsimp [ℓ₀] at hval; omega
      · rw [hf_ge i (Nat.le_of_not_lt hiℓ)] at heq
        have hval := congrArg Fin.val heq; simp only [Fin.val_succ] at hval; omega
  let N_π : Finset (Fin m) :=
    Finset.univ.filter fun i ↦ i ∉ π.gGapLevelExcedanceLetterPos g ℓ
  let N_θ : Finset (Fin (m + 1)) :=
    Finset.univ.filter fun j ↦ j ∉ θ.gGapLevelExcedanceLetterPos g ℓ
  have himg : insert ik (N_π.image f) = N_θ := by
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · rw [Finset.insert_subset_iff]
      refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hik_nexc⟩,
        Finset.image_subset_iff.mpr fun i hi ↦
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hf_mem i (Finset.mem_filter.mp hi).2).1⟩⟩
    · have hnot_mem : ik ∉ N_π.image f := by
        rw [Finset.mem_image]; rintro ⟨i, hi, heq⟩
        exact hf_ne_ik i (Finset.mem_filter.mp hi).2 heq
      rw [Finset.card_insert_of_notMem hnot_mem, Finset.card_image_of_injOn fun a ha b hb h ↦ by
        rcases lt_trichotomy a b with hab | rfl | hba
        · exact absurd h (hf_strict a (Finset.mem_filter.mp ha).2
            b (Finset.mem_filter.mp hb).2 hab).ne
        · rfl
        · exact absurd h.symm (hf_strict b (Finset.mem_filter.mp hb).2
            a (Finset.mem_filter.mp ha).2 hba).ne]
      have hc_π := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin m)))
        (p := fun i ↦ i ∈ π.gGapLevelExcedanceLetterPos g ℓ)
      have hc_θ := Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset (Fin (m + 1))))
        (p := fun j ↦ j ∈ θ.gGapLevelExcedanceLetterPos g ℓ)
      have hE_card : (θ.gGapLevelExcedanceLetterPos g ℓ).card =
          (π.gGapLevelExcedanceLetterPos g ℓ).card := by
        dsimp only [θ]; rw [gapLevelExcp_gammaStep2 π hg hn hx, Finset.card_map]
      simp only [Finset.card_univ, Fintype.card_fin, Finset.filter_mem_eq_inter,
        Finset.univ_inter] at hc_π hc_θ
      dsimp only [N_π, N_θ]; omega
  let P_θ := (Finset.univ : Finset (Fin (m + 1) × Fin (m + 1))).filter fun p ↦
    p.1 < p.2 ∧ p.1 ∉ θ.gGapLevelExcedanceLetterPos g ℓ ∧
      p.2 ∉ θ.gGapLevelExcedanceLetterPos g ℓ ∧ θ p.2 < θ p.1
  let P₁ := P_θ.filter fun p ↦ p.1 ≠ ik ∧ p.2 ≠ ik
  let P₂ := P_θ.filter fun p ↦ p.2 = ik
  let P₃ := P_θ.filter fun p ↦ p.1 = ik
  have hd12 : Disjoint P₁ P₂ := Finset.disjoint_left.mpr fun p h1 h2 ↦
    (Finset.mem_filter.mp h1).2.2 (Finset.mem_filter.mp h2).2
  have hd13 : Disjoint P₁ P₃ := Finset.disjoint_left.mpr fun p h1 h3 ↦
    (Finset.mem_filter.mp h1).2.1 (Finset.mem_filter.mp h3).2
  have hd23 : Disjoint P₂ P₃ := Finset.disjoint_left.mpr fun p h2 h3 ↦ by
    have hlt := (Finset.mem_filter.mp (Finset.mem_filter.mp h2).1).2.1
    rw [(Finset.mem_filter.mp h2).2, (Finset.mem_filter.mp h3).2] at hlt
    exact lt_irrefl _ hlt
  have hun : P_θ = P₁ ∪ P₂ ∪ P₃ := by
    ext p; simp only [P₁, P₂, P₃, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro hp
      by_cases h1 : p.1 = ik
      · exact Or.inr ⟨hp, h1⟩
      · by_cases h2 : p.2 = ik
        · exact Or.inl (Or.inr ⟨hp, h2⟩)
        · exact Or.inl (Or.inl ⟨hp, h1, h2⟩)
    · rintro ((⟨hp, _⟩ | ⟨hp, _⟩) | ⟨hp, _⟩) <;> exact hp
  have hP₁ : P₁.card = (π.gGapLevelNexcWord g ℓ).wordInvCount := by
    rw [wordInvCount_gapLevelNexcWord_eq_card]
    refine (Finset.card_bij (fun p _ ↦ (f p.1, f p.2))
      (fun p hp ↦ by
        obtain ⟨hp12, hp1, hp2, hpval⟩ := (Finset.mem_filter.mp hp).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          hf_strict p.1 hp1 p.2 hp2 hp12, (hf_mem p.1 hp1).1, (hf_mem p.2 hp2).1, ?_⟩,
          hf_ne_ik p.1 hp1, hf_ne_ik p.2 hp2⟩
        rw [(hf_mem p.1 hp1).2, (hf_mem p.2 hp2).2, Fin.castSucc_lt_castSucc_iff]; exact hpval)
      (fun a ha b hb h ↦ by
        have ha1 := (Finset.mem_filter.mp ha).2.2.1
        have ha2 := (Finset.mem_filter.mp ha).2.2.2.1
        have hb1 := (Finset.mem_filter.mp hb).2.2.1
        have hb2 := (Finset.mem_filter.mp hb).2.2.2.1
        have hinj : ∀ u v, u ∉ π.gGapLevelExcedanceLetterPos g ℓ →
            v ∉ π.gGapLevelExcedanceLetterPos g ℓ → f u = f v → u = v :=
          fun u v hu hv huv ↦ by
            rcases lt_trichotomy u v with hlt | rfl | hgt
            · exact absurd huv (hf_strict u hu v hv hlt).ne
            · rfl
            · exact absurd huv.symm (hf_strict v hv u hu hgt).ne
        exact Prod.ext (hinj _ _ ha1 hb1 (Prod.ext_iff.mp h).1)
          (hinj _ _ ha2 hb2 (Prod.ext_iff.mp h).2))
      (fun q hq ↦ by
        obtain ⟨hqI, hq1_ne, hq2_ne⟩ := Finset.mem_filter.mp hq
        obtain ⟨_, hq12, hq1N, hq2N, hqval⟩ := Finset.mem_filter.mp hqI
        have hq1_mem : q.1 ∈ N_θ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq1N⟩
        have hq2_mem : q.2 ∈ N_θ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq2N⟩
        rw [← himg, Finset.mem_insert, Finset.mem_image] at hq1_mem hq2_mem
        obtain ⟨a, ha, haeq⟩ := hq1_mem.resolve_left hq1_ne
        obtain ⟨b, hb, hbeq⟩ := hq2_mem.resolve_left hq2_ne
        have haN := (Finset.mem_filter.mp ha).2; have hbN := (Finset.mem_filter.mp hb).2
        have hab : a < b := by
          by_contra hnot
          rcases eq_or_lt_of_le (not_lt.mp hnot) with rfl | hba
          · exact hq12.ne (haeq.symm.trans hbeq)
          · exact lt_asymm hq12 (haeq ▸ hbeq ▸ hf_strict b hbN a haN hba)
        refine ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab, haN, hbN, ?_⟩,
          Prod.ext haeq hbeq⟩
        rw [← Fin.castSucc_lt_castSucc_iff, ← (hf_mem a haN).2, ← (hf_mem b hbN).2, haeq, hbeq]
        exact hqval)).symm
  have hP₂ : P₂.card = 0 := by
    rw [← h1_nexc]; refine Finset.card_bij (fun p _ ↦ p.1)
      (fun p hp ↦ by
        obtain ⟨hpI, hp2⟩ := Finset.mem_filter.mp hp
        obtain ⟨_, hp12, hp1N, _, hval⟩ := Finset.mem_filter.mp hpI
        rw [hp2] at hp12 hval
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hval, hp1N, hp12⟩)
      (fun a ha b hb h ↦ Prod.ext h
        ((Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm))
      (fun i hi ↦ by
        obtain ⟨_, hgt, hiN, hilt⟩ := Finset.mem_filter.mp hi
        exact ⟨(i, ik), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, hilt, hiN, hik_nexc, hgt⟩, rfl⟩, rfl⟩)
  have hP₃ : P₃.card = (Finset.univ.filter fun i : Fin (m + 1) ↦
      i.val < (θ ik).val + 1 - g ∧ i ∈ θ.gGapLevelExcedanceLetterPos g ℓ ∧
        θ ik < θ i).card + (g - 1) := by
    rw [← h2_nexc]; refine Finset.card_bij (fun p _ ↦ p.2)
      (fun p hp ↦ by
        obtain ⟨hpI, hp1⟩ := Finset.mem_filter.mp hp
        obtain ⟨_, hp12, _, hp2N, hval⟩ := Finset.mem_filter.mp hpI
        rw [hp1] at hp12 hval
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hval, hp2N, hp12⟩)
      (fun a ha b hb h ↦ Prod.ext
        ((Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm) h)
      (fun i hi ↦ by
        obtain ⟨_, hlt, hiN, higt⟩ := Finset.mem_filter.mp hi
        exact ⟨(ik, i), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, higt, hik_nexc, hiN, hlt⟩, rfl⟩, rfl⟩)
  have hp_split : (Finset.univ.filter fun z : Fin (m + 1) ↦
        z.val < (θ ik).val + 1 - g ∧ z ∈ θ.gGapLevelExcedanceLetterPos g ℓ ∧
          θ ik < θ z).card =
      ((π.gGapLevelExcedanceLetterPos g (g + ℓ)).filter fun i : Fin m ↦ i.val < y).card +
        ((π.gGapLevelExcedanceLetterPos g ℓ).filter fun i : Fin m ↦
          i.val < y ∧ (π x).val ≤ (π i).val ∧ (π i).val + 1 < g + ℓ).card := by
    let Au := (π.gGapLevelExcedanceLetterPos g (g + ℓ)).filter fun i : Fin m ↦ i.val < y
    let Av := (π.gGapLevelExcedanceLetterPos g ℓ).filter fun i : Fin m ↦
      i.val < y ∧ (π x).val ≤ (π i).val ∧ (π i).val + 1 < g + ℓ
    have hd : Disjoint Au Av := Finset.disjoint_left.mpr fun i h1 h2 ↦ by
      have h1' :=
        (Perm.mem_gGapLevelExcedanceLetterPos_iff _ _ _ _).mp (Finset.mem_filter.mp h1).1
      have h2' := (Finset.mem_filter.mp h2).2.2.2; omega
    rw [← Finset.card_union_of_disjoint hd]
    refine Finset.card_bij (fun z hz ↦ ⟨z.val, by
        have := (Finset.mem_filter.mp hz).2.1; rw [hθ_ik, Fin.val_castSucc] at this; omega⟩)
      (fun z hz ↦ by
        obtain ⟨_, hzy, hzE, hzgt⟩ := Finset.mem_filter.mp hz
        rw [hθ_ik] at hzy hzgt
        rw [Fin.val_castSucc] at hzy
        let i : Fin m := ⟨z.val, by omega⟩
        have hieq : i.castSucc = z := Fin.ext rfl
        have hiy : i.val < y := hzy
        have hi_lt : i.val < ℓ - 1 := by dsimp [y] at hiy; omega
        have hiE : i ∈ π.gGapLevelExcedanceLetterPos g ℓ :=
          (gammaStep2_fact3 π hg hn hx).1 i hi_lt |>.mp (hieq ▸ hzE)
        by_cases hiJ : i ∈ J
        · have hiJ' := (mem_gammaJList_iff π g ℓ x i).mp hiJ
          exact Finset.mem_union_right _ (Finset.mem_filter.mpr
            ⟨hiE, hiy, hiJ'.2.2.1, hiJ'.2.2.2⟩)
        · have hiI : i ∉ I := fun hm ↦ by
            have := ((mem_gammaIList_iff π g ℓ x i).mp hm).1; dsimp [y] at hiy; omega
          have hθz := gammaStep2_apply_castSucc_of_notMem π hg hn hx hi_lt hiI hiJ
          rw [hieq] at hθz
          by_cases hi_add : i ∈ π.gGapLevelExcedanceLetterPos g (g + ℓ)
          · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hi_add, hiy⟩)
          · exfalso
            rw [hθz, shiftAddLevelVal_of_not_excp π g ℓ hi_add, Fin.castSucc_lt_castSucc_iff]
              at hzgt
            have hgl : (π i).val + 1 < g + ℓ := by
              rw [Perm.mem_gGapLevelExcedanceLetterPos_iff] at hiE hi_add; omega
            exact hiJ ((mem_gammaJList_iff π g ℓ x i).mpr
              ⟨hiy, hiE, Fin.le_def.mp hzgt.le, hgl⟩))
      (fun _ _ _ _ h ↦ Fin.ext (congrArg (Fin.val : Fin m → ℕ) h))
      (fun i hi ↦ by
        refine ⟨i.castSucc, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_, ?_⟩, Fin.ext rfl⟩
        · rw [hθ_ik, Fin.val_castSucc]; rcases Finset.mem_union.mp hi with h1 | h2
          · exact (Finset.mem_filter.mp h1).2
          · exact (Finset.mem_filter.mp h2).2.1
        · have hi_lt : i.val < ℓ - 1 := by
            rcases Finset.mem_union.mp hi with h1 | h2
            · have := (Finset.mem_filter.mp h1).2; dsimp [y] at this; omega
            · have := (Finset.mem_filter.mp h2).2.1; dsimp [y] at this; omega
          refine (gammaStep2_fact3 π hg hn hx).1 i hi_lt |>.mpr ?_
          rcases Finset.mem_union.mp hi with h1 | h2
          · have h1' :=
              (Perm.mem_gGapLevelExcedanceLetterPos_iff _ _ _ _).mp (Finset.mem_filter.mp h1).1
            exact (Perm.mem_gGapLevelExcedanceLetterPos_iff _ _ _ _).mpr ⟨h1'.1, by omega⟩
          · exact (Finset.mem_filter.mp h2).1
        · rw [hθ_ik]; rcases Finset.mem_union.mp hi with h1 | h2
          · obtain ⟨hi_add, hiy⟩ := Finset.mem_filter.mp h1
            have hi_lt : i.val < ℓ - 1 := by dsimp [y] at hiy; omega
            have hiI : i ∉ I := fun hm ↦ by
              have := ((mem_gammaIList_iff π g ℓ x i).mp hm).1; dsimp [y] at hiy; omega
            have hiJ : i ∉ J := fun hm ↦ by
              have := ((mem_gammaJList_iff π g ℓ x i).mp hm).2.2.2
              have := (Perm.mem_gGapLevelExcedanceLetterPos_iff _ _ _ _).mp hi_add; omega
            rw [gammaStep2_apply_castSucc_of_notMem π hg hn hx hi_lt hiI hiJ]
            have hadd := add_le_minAddLevelLetter_val_succ π hn
            have hlt := minAddLevelLetter_lt_shiftAddLevelCycle_of_mem π g ℓ
              ((Perm.mem_gGapLevelExcl_iff _ _ _ _).mpr ⟨i, hi_add, rfl⟩)
            rw [← shiftAddLevelVal_def] at hlt
            exact Fin.lt_def.mpr (by have : (minAddLevelLetter π g ℓ).val <
              (shiftAddLevelVal π g ℓ i).val := hlt; simp only [Fin.val_castSucc]; omega)
          · obtain ⟨hiE, hiy, hle, hgl⟩ := Finset.mem_filter.mp h2
            have hiJ : i ∈ J := (mem_gammaJList_iff π g ℓ x i).mpr ⟨hiy, hiE, hle, hgl⟩
            exact ((gammaStep2_fact2 π hg hn hx i.castSucc).mpr
              (List.mem_map.mpr ⟨i, hiJ, rfl⟩)).2.2.1)
  rw [wordInvCount_gapLevelNexcWord_eq_card]
  change P_θ.card = _
  rw [hun, Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hd13, hd23⟩),
    Finset.card_union_of_disjoint hd12, hP₁, hP₂, hP₃, hp_split]
  dsimp only [y]; omega

end GammaDenSteps

end Papers.arxiv_2501_12083
