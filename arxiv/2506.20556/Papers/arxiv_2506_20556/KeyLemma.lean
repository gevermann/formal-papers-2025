module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Philipp Heering,
"On the Erdős-Ko-Rado problem of flags with type {1, n-3} of finite sets",
arXiv:2506.20556 (v1), https://arxiv.org/abs/2506.20556v1.
Original paper copyright (c) 2025 Philipp Heering, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original author is implied. See README.md. -/

public import Papers.arxiv_2506_20556.Shifting
public import Papers.arxiv_2506_20556.Weights

import PaperLib.Combinatorics.SetFamily.ErdosKoRado

/-!
# Structural Properties of Left-Shifted Independent Sets in `Γ(n, 1, n - 3)`

Structural properties of the subfamily `ℱ₂ = ℱ.filter (0 ∉ ·.upper)` in a left-shifted
independent set `ℱ` of `twoFlagGraph (Fin n) 1 (n - 3)` (Philipp Heering, arXiv:2506.20556v1):

1. **Two-flag structure in `ℱ₂` (`TwoFlag.exists_two_flags_compl_two_of_isLeftShifted`)**: if
   `ℱ` is a left-shifted independent set of `twoFlagGraph (Fin n) 1 (n - 3)` (`7 ≤ n`) and
   `ℱ₂ = ℱ.filter (0 ∉ ·.upper)` has size `> n - 3`, then `ℱ₂` contains two flags `f₁, f₂`
   with `f₁.lower = f₂.lower = {1}`, `n - 1 ∉ f₁.upper ∪ f₂.upper`, and
   `#(univ \ (f₁.upper ∪ f₂.upper)) = 2`.
2. **Intersecting upper complements in `ℱ₂`**: no two flags `f, f' ∈ ℱ₂` satisfy
   `f.upper ∪ f'.upper = univ.erase 0` (`TwoFlag.not_union_upper_eq_erase_zero_of_isLeftShifted`),
   so by Erdős–Ko–Rado `ℱ₂` uses at most `n - 2` distinct upper sets
   (`TwoFlag.card_image_upper_filter_zero_notMem_le`).

## Main declarations

- **Structure of `ℱ₂`**: `TwoFlag.exists_two_flags_compl_two_of_isLeftShifted`,
  `TwoFlag.not_union_upper_eq_erase_zero_of_isLeftShifted`,
  `TwoFlag.card_image_upper_filter_zero_notMem_le`.

## Source correspondence

Corresponds to `EKR_flags_1,n-3_Heering.tex` (arXiv:2506.20556v1):
- Section 5, `\label{L:ABproperties}` (Lemma 5.3, lines 513–547):
  `TwoFlag.exists_two_flags_compl_two_of_isLeftShifted`.
- Section 5, `\label{L: key for the proof}` (Lemma 5.4, lines 586–598):
  `TwoFlag.not_union_upper_eq_erase_zero_of_isLeftShifted` and
  `TwoFlag.card_image_upper_filter_zero_notMem_le`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2506_20556

open Finset Function SimpleGraph

/-! ### 1. Two-Flag Structure in `ℱ₂` (`Lemma 5.3`) -/

section ABProperties

private lemma shift_mem_filter_zero_notMem {n : ℕ} [NeZero n]
    {ℱ : Finset (TwoFlag (Fin n) 1 (n - 3))}
    (hls : TwoFlag.IsLeftShifted ℱ) {f : TwoFlag (Fin n) 1 (n - 3)}
    (hf : f ∈ ℱ.filter fun g ↦ (0 : Fin n) ∉ g.upper)
    {i j : Fin n} (hji : j ≤ i) (hj0 : j ≠ 0) :
    f.shift i j ∈ ℱ.filter fun g ↦ (0 : Fin n) ∉ g.upper := by
  obtain ⟨hfℱ, hf0⟩ := Finset.mem_filter.mp hf
  refine Finset.mem_filter.mpr ⟨TwoFlag.mem_of_isLeftShifted hls hfℱ hji, ?_⟩
  simp only [TwoFlag.shift_upper]
  by_cases hs : i ∈ f.upper ∧ j ∉ f.upper
  · rw [shiftSet_of_mem_of_notMem hs.1 hs.2, Finset.mem_insert, not_or]
    exact ⟨hj0.symm, fun h ↦ hf0 (Finset.mem_erase.mp h).2⟩
  · rwa [shiftSet_of_not hs]

private lemma shift_last_notMem_upper {n : ℕ} (hn : 4 ≤ n) (f : TwoFlag (Fin n) 1 (n - 3))
    {i : Fin n} (hi : i ∉ f.upper) :
    (⟨n - 1, by omega⟩ : Fin n) ∉ (f.shift ⟨n - 1, by omega⟩ i).upper := by
  let last : Fin n := ⟨n - 1, by omega⟩
  simp only [TwoFlag.shift_upper]
  by_cases hlast : last ∈ f.upper
  · rw [shiftSet_of_mem_of_notMem hlast hi, Finset.mem_insert, not_or]
    exact ⟨fun h ↦ hi (h ▸ hlast), Finset.notMem_erase last _⟩
  · rwa [shiftSet_of_not fun h ↦ hlast h.1]

private lemma shift_last_upper_ne {n : ℕ} (hn : 4 ≤ n) (f : TwoFlag (Fin n) 1 (n - 3))
    (hlast : (⟨n - 1, by omega⟩ : Fin n) ∈ f.upper)
    {i₁ i₂ : Fin n} (hi₁ : i₁ ∉ f.upper) (hi₂ : i₂ ∉ f.upper) (hne : i₁ ≠ i₂) :
    (f.shift ⟨n - 1, by omega⟩ i₁).upper ≠ (f.shift ⟨n - 1, by omega⟩ i₂).upper := by
  let last : Fin n := ⟨n - 1, by omega⟩
  intro heq
  have hmem : i₁ ∈ (f.shift last i₁).upper := by
    simp only [TwoFlag.shift_upper]
    rw [shiftSet_of_mem_of_notMem hlast hi₁]
    exact Finset.mem_insert_self i₁ _
  rw [heq, TwoFlag.shift_upper, shiftSet_of_mem_of_notMem hlast hi₂, Finset.mem_insert] at hmem
  rcases hmem with rfl | hmem'
  · exact hne rfl
  · exact hi₁ (Finset.mem_erase.mp hmem').2

private lemma shift_one_mem_upper {n : ℕ} (hn : 4 ≤ n) (f : TwoFlag (Fin n) 1 (n - 3))
    {x : Fin n} (hx : x ∈ f.upper) :
    (⟨1, by omega⟩ : Fin n) ∈ (f.shift x ⟨1, by omega⟩).upper := by
  let one : Fin n := ⟨1, by omega⟩
  simp only [TwoFlag.shift_upper]
  by_cases hone : one ∈ f.upper
  · rwa [shiftSet_of_not (fun h ↦ h.2 hone)]
  · rw [shiftSet_of_mem_of_notMem hx hone]
    exact Finset.mem_insert_self one _

private lemma shift_one_upper_ne {n : ℕ} (hn : 4 ≤ n) (f : TwoFlag (Fin n) 1 (n - 3))
    (hone : (⟨1, by omega⟩ : Fin n) ∉ f.upper)
    {x₁ x₂ : Fin n} (hx₁ : x₁ ∈ f.upper) (hx₂ : x₂ ∈ f.upper) (hne : x₁ ≠ x₂) :
    (f.shift x₁ ⟨1, by omega⟩).upper ≠ (f.shift x₂ ⟨1, by omega⟩).upper := by
  let one : Fin n := ⟨1, by omega⟩
  intro heq
  have hmem : x₁ ∈ (f.shift x₂ one).upper := by
    simp only [TwoFlag.shift_upper]
    rw [shiftSet_of_mem_of_notMem hx₂ hone]
    exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hne, hx₁⟩)
  rw [← heq, TwoFlag.shift_upper, shiftSet_of_mem_of_notMem hx₁ hone, Finset.mem_insert] at hmem
  rcases hmem with rfl | hmem'
  · exact hone hx₁
  · exact (Finset.mem_erase.mp hmem').1 rfl

/-- **Lemma 5.3 (`L:ABproperties`)**: if `ℱ` is a left-shifted independent set of
`twoFlagGraph (Fin n) 1 (n - 3)` (`7 ≤ n`) and `ℱ₂ = ℱ.filter (0 ∉ ·.upper)` has cardinality
`> n - 3`, then `ℱ₂` contains two flags `f₁, f₂` with `f₁.upper ≠ f₂.upper`,
`⟨n - 1, _⟩ ∉ f₁.upper ∪ f₂.upper`, `f₁.lower = {⟨1, _⟩}`, `f₂.lower = {⟨1, _⟩}`, and
`#(Finset.univ \ (f₁.upper ∪ f₂.upper)) = 2`. -/
theorem TwoFlag.exists_two_flags_compl_two_of_isLeftShifted {n : ℕ} [NeZero n] (h7 : 7 ≤ n)
    {ℱ : Finset (TwoFlag (Fin n) 1 (n - 3))}
    (hls : TwoFlag.IsLeftShifted ℱ)
    (hgt : n - 3 < #(ℱ.filter fun f ↦ (0 : Fin n) ∉ f.upper)) :
    ∃ f₁ ∈ ℱ.filter fun f ↦ (0 : Fin n) ∉ f.upper,
      ∃ f₂ ∈ ℱ.filter fun f ↦ (0 : Fin n) ∉ f.upper,
        f₁.upper ≠ f₂.upper ∧
          (⟨n - 1, by omega⟩ : Fin n) ∉ f₁.upper ∪ f₂.upper ∧
          f₁.lower = {(⟨1, by omega⟩ : Fin n)} ∧
          f₂.lower = {(⟨1, by omega⟩ : Fin n)} ∧
          #(Finset.univ \ (f₁.upper ∪ f₂.upper)) = 2 := by
  let ℱ₂ := ℱ.filter fun f ↦ (0 : Fin n) ∉ f.upper
  let zero : Fin n := 0
  let one : Fin n := ⟨1, by omega⟩
  let last : Fin n := ⟨n - 1, by omega⟩
  have h01 : zero ≠ one := by intro h; have := congrArg Fin.val h; simp [zero, one] at this
  have h1last : one ≠ last := by
    intro h; have := congrArg Fin.val h; simp [one, last] at this; omega
  have hex_two : ∃ g₁ ∈ ℱ₂, ∃ g₂ ∈ ℱ₂, g₁.upper ≠ g₂.upper := by
    have hpos : 0 < #ℱ₂ := by dsimp [ℱ₂]; omega
    obtain ⟨g₁, hg₁⟩ := Finset.card_pos.mp hpos
    by_contra hall
    push Not at hall
    have hsub : ℱ₂ ⊆ ℱ.filter fun f ↦ f.upper = g₁.upper := fun f hf ↦
      Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hf).1, hall f hf g₁ hg₁⟩
    have hle1 : #ℱ₂ ≤ TwoFlag.upperWeight ℱ g₁.upper := by
      rw [TwoFlag.upperWeight_def]
      exact Finset.card_le_card hsub
    have hle2 : TwoFlag.upperWeight ℱ g₁.upper ≤ (n - 3).choose 1 :=
      TwoFlag.upperWeight_le_choose ℱ g₁.upper
    rw [Nat.choose_one_right] at hle2
    dsimp [ℱ₂] at hle1
    omega
  obtain ⟨g₁, hg₁, g₂, hg₂, hg_ne⟩ := hex_two
  have hex_no_last : ∃ h₁ ∈ ℱ₂, ∃ h₂ ∈ ℱ₂,
      h₁.upper ≠ h₂.upper ∧ last ∉ h₁.upper ∧ last ∉ h₂.upper := by
    have hex_i : ∀ g ∈ ℱ₂, ∃ i₁ i₂ : Fin n,
        i₁ ≠ i₂ ∧ i₁ ≠ zero ∧ i₂ ≠ zero ∧ i₁ ∉ g.upper ∧ i₂ ∉ g.upper := by
      intro g hg
      have hg0 : zero ∉ g.upper := (Finset.mem_filter.mp hg).2
      let R := (Finset.univ \ g.upper).erase zero
      have hR_card : #R = 2 := by
        rw [Finset.card_erase_of_mem (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hg0⟩),
          Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
          Fintype.card_fin, g.card_upper]
        omega
      obtain ⟨i₁, i₂, hi₁₂, hR_eq⟩ := Finset.card_eq_two.mp hR_card
      have hi₁R : i₁ ∈ R := hR_eq ▸ Finset.mem_insert_self i₁ _
      have hi₂R : i₂ ∈ R := hR_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self i₂)
      exact ⟨i₁, i₂, hi₁₂, Finset.ne_of_mem_erase hi₁R, Finset.ne_of_mem_erase hi₂R,
        (Finset.mem_sdiff.mp (Finset.mem_of_mem_erase hi₁R)).2,
        (Finset.mem_sdiff.mp (Finset.mem_of_mem_erase hi₂R)).2⟩
    by_cases hl₁ : last ∉ g₁.upper <;> by_cases hl₂ : last ∉ g₂.upper
    · exact ⟨g₁, hg₁, g₂, hg₂, hg_ne, hl₁, hl₂⟩
    · obtain ⟨i₁, i₂, hi₁₂, hi₁0, hi₂0, hi₁u, hi₂u⟩ := hex_i g₂ hg₂
      have hne_s := shift_last_upper_ne (by omega) g₂ (not_not.mp hl₂) hi₁u hi₂u hi₁₂
      have hlast_le : ∀ x : Fin n, x ≤ last := fun x ↦ Nat.le_pred_of_lt x.isLt
      by_cases hc : (g₂.shift last i₁).upper ≠ g₁.upper
      · exact ⟨g₁, hg₁, g₂.shift last i₁,
          shift_mem_filter_zero_notMem hls hg₂ (hlast_le i₁) hi₁0,
          hc.symm, hl₁, shift_last_notMem_upper (by omega) g₂ hi₁u⟩
      · exact ⟨g₁, hg₁, g₂.shift last i₂,
          shift_mem_filter_zero_notMem hls hg₂ (hlast_le i₂) hi₂0,
          fun h ↦ hne_s ((not_not.mp hc).trans h),
          hl₁, shift_last_notMem_upper (by omega) g₂ hi₂u⟩
    · obtain ⟨i₁, i₂, hi₁₂, hi₁0, hi₂0, hi₁u, hi₂u⟩ := hex_i g₁ hg₁
      have hne_s := shift_last_upper_ne (by omega) g₁ (not_not.mp hl₁) hi₁u hi₂u hi₁₂
      have hlast_le : ∀ x : Fin n, x ≤ last := fun x ↦ Nat.le_pred_of_lt x.isLt
      by_cases hc : (g₁.shift last i₁).upper ≠ g₂.upper
      · exact ⟨g₁.shift last i₁,
          shift_mem_filter_zero_notMem hls hg₁ (hlast_le i₁) hi₁0,
          g₂, hg₂, hc, shift_last_notMem_upper (by omega) g₁ hi₁u, hl₂⟩
      · exact ⟨g₁.shift last i₂,
          shift_mem_filter_zero_notMem hls hg₁ (hlast_le i₂) hi₂0,
          g₂, hg₂, fun h ↦ hne_s ((not_not.mp hc).trans h.symm),
          shift_last_notMem_upper (by omega) g₁ hi₂u, hl₂⟩
    · obtain ⟨k₁, _, _, hk₁0, _, hk₁u, _⟩ := hex_i g₁ hg₁
      obtain ⟨i₁, i₂, hi₁₂, hi₁0, hi₂0, hi₁u, hi₂u⟩ := hex_i g₂ hg₂
      have hlast_le : ∀ x : Fin n, x ≤ last := fun x ↦ Nat.le_pred_of_lt x.isLt
      let h₁ := g₁.shift last k₁
      have hh₁ : h₁ ∈ ℱ₂ := shift_mem_filter_zero_notMem hls hg₁ (hlast_le k₁) hk₁0
      have hh₁_last : last ∉ h₁.upper := shift_last_notMem_upper (by omega) g₁ hk₁u
      have hne_s := shift_last_upper_ne (by omega) g₂ (not_not.mp hl₂) hi₁u hi₂u hi₁₂
      by_cases hc : (g₂.shift last i₁).upper ≠ h₁.upper
      · exact ⟨h₁, hh₁, g₂.shift last i₁,
          shift_mem_filter_zero_notMem hls hg₂ (hlast_le i₁) hi₁0,
          hc.symm, hh₁_last, shift_last_notMem_upper (by omega) g₂ hi₁u⟩
      · exact ⟨h₁, hh₁, g₂.shift last i₂,
          shift_mem_filter_zero_notMem hls hg₂ (hlast_le i₂) hi₂0,
          fun h ↦ hne_s ((not_not.mp hc).trans h),
          hh₁_last, shift_last_notMem_upper (by omega) g₂ hi₂u⟩
  obtain ⟨h₁, hh₁, h₂, hh₂, hh_ne, hh₁_last, hh₂_last⟩ := hex_no_last
  have hex_one : ∃ k₁ ∈ ℱ₂, ∃ k₂ ∈ ℱ₂,
      k₁.upper ≠ k₂.upper ∧ last ∉ k₁.upper ∧ last ∉ k₂.upper ∧
        one ∈ k₁.upper ∧ one ∈ k₂.upper := by
    have hex_x : ∀ h ∈ ℱ₂, ∃ x₁ x₂ : Fin n, x₁ ≠ x₂ ∧ x₁ ∈ h.upper ∧ x₂ ∈ h.upper := by
      intro h _
      have h2le : 1 < #h.upper := by rw [h.card_upper]; omega
      obtain ⟨x₁, hx₁u, x₂, hx₂u, hx₁₂⟩ := Finset.one_lt_card.mp h2le
      exact ⟨x₁, x₂, hx₁₂, hx₁u, hx₂u⟩
    have hone_le : ∀ h ∈ ℱ₂, ∀ x ∈ h.upper, one ≤ x := by
      intro h hh x hx
      have hx0 : x ≠ zero := fun heq ↦ by
        have hx' : zero ∈ h.upper := heq ▸ hx
        exact (Finset.mem_filter.mp hh).2 hx'
      exact Nat.pos_of_ne_zero (fun hv ↦ hx0 (Fin.ext hv))
    have hshift_last : ∀ h : TwoFlag (Fin n) 1 (n - 3), last ∉ h.upper →
        ∀ x : Fin n, last ∉ (h.shift x one).upper := by
      intro h hl x
      simp only [TwoFlag.shift_upper]
      by_cases hs : x ∈ h.upper ∧ one ∉ h.upper
      · rw [shiftSet_of_mem_of_notMem hs.1 hs.2, Finset.mem_insert, not_or]
        exact ⟨h1last.symm, fun hm ↦ hl (Finset.mem_erase.mp hm).2⟩
      · rwa [shiftSet_of_not hs]
    by_cases ho₁ : one ∈ h₁.upper <;> by_cases ho₂ : one ∈ h₂.upper
    · exact ⟨h₁, hh₁, h₂, hh₂, hh_ne, hh₁_last, hh₂_last, ho₁, ho₂⟩
    · obtain ⟨x₁, x₂, hx₁₂, hx₁u, hx₂u⟩ := hex_x h₂ hh₂
      have hne_s := shift_one_upper_ne (by omega) h₂ ho₂ hx₁u hx₂u hx₁₂
      by_cases hc : (h₂.shift x₁ one).upper ≠ h₁.upper
      · exact ⟨h₁, hh₁, h₂.shift x₁ one,
          shift_mem_filter_zero_notMem hls hh₂ (hone_le h₂ hh₂ x₁ hx₁u) h01.symm,
          hc.symm, hh₁_last, hshift_last h₂ hh₂_last x₁, ho₁,
          shift_one_mem_upper (by omega) h₂ hx₁u⟩
      · exact ⟨h₁, hh₁, h₂.shift x₂ one,
          shift_mem_filter_zero_notMem hls hh₂ (hone_le h₂ hh₂ x₂ hx₂u) h01.symm,
          fun h ↦ hne_s ((not_not.mp hc).trans h),
          hh₁_last, hshift_last h₂ hh₂_last x₂, ho₁,
          shift_one_mem_upper (by omega) h₂ hx₂u⟩
    · obtain ⟨x₁, x₂, hx₁₂, hx₁u, hx₂u⟩ := hex_x h₁ hh₁
      have hne_s := shift_one_upper_ne (by omega) h₁ ho₁ hx₁u hx₂u hx₁₂
      by_cases hc : (h₁.shift x₁ one).upper ≠ h₂.upper
      · exact ⟨h₁.shift x₁ one,
          shift_mem_filter_zero_notMem hls hh₁ (hone_le h₁ hh₁ x₁ hx₁u) h01.symm,
          h₂, hh₂, hc, hshift_last h₁ hh₁_last x₁, hh₂_last,
          shift_one_mem_upper (by omega) h₁ hx₁u, ho₂⟩
      · exact ⟨h₁.shift x₂ one,
          shift_mem_filter_zero_notMem hls hh₁ (hone_le h₁ hh₁ x₂ hx₂u) h01.symm,
          h₂, hh₂, fun h ↦ hne_s ((not_not.mp hc).trans h.symm),
          hshift_last h₁ hh₁_last x₂, hh₂_last,
          shift_one_mem_upper (by omega) h₁ hx₂u, ho₂⟩
    · obtain ⟨y₁, _, _, hy₁u, _⟩ := hex_x h₁ hh₁
      obtain ⟨x₁, x₂, hx₁₂, hx₁u, hx₂u⟩ := hex_x h₂ hh₂
      let k₁ := h₁.shift y₁ one
      have hk₁ : k₁ ∈ ℱ₂ :=
        shift_mem_filter_zero_notMem hls hh₁ (hone_le h₁ hh₁ y₁ hy₁u) h01.symm
      have hk₁_last : last ∉ k₁.upper := hshift_last h₁ hh₁_last y₁
      have hk₁_one : one ∈ k₁.upper := shift_one_mem_upper (by omega) h₁ hy₁u
      have hne_s := shift_one_upper_ne (by omega) h₂ ho₂ hx₁u hx₂u hx₁₂
      by_cases hc : (h₂.shift x₁ one).upper ≠ k₁.upper
      · exact ⟨k₁, hk₁, h₂.shift x₁ one,
          shift_mem_filter_zero_notMem hls hh₂ (hone_le h₂ hh₂ x₁ hx₁u) h01.symm,
          hc.symm, hk₁_last, hshift_last h₂ hh₂_last x₁, hk₁_one,
          shift_one_mem_upper (by omega) h₂ hx₁u⟩
      · exact ⟨k₁, hk₁, h₂.shift x₂ one,
          shift_mem_filter_zero_notMem hls hh₂ (hone_le h₂ hh₂ x₂ hx₂u) h01.symm,
          fun h ↦ hne_s ((not_not.mp hc).trans h),
          hk₁_last, hshift_last h₂ hh₂_last x₂, hk₁_one,
          shift_one_mem_upper (by omega) h₂ hx₂u⟩
  obtain ⟨k₁, hk₁, k₂, hk₂, hk_ne, hk₁_last, hk₂_last, hk₁_one, hk₂_one⟩ := hex_one
  have hfix_low : ∀ k ∈ ℱ₂, one ∈ k.upper →
      ∃ f ∈ ℱ₂, f.upper = k.upper ∧ f.lower = {one} := by
    intro k hk hk_one
    obtain ⟨x, hx⟩ := Finset.card_eq_one.mp k.card_lower
    have hxk : x ∈ k.upper := k.lower_subset_upper (hx ▸ Finset.mem_singleton_self x)
    have hx0 : x ≠ zero := fun heq ↦ by
      have hx' : zero ∈ k.upper := heq ▸ hxk
      exact (Finset.mem_filter.mp hk).2 hx'
    have hx_le : one ≤ x := Nat.pos_of_ne_zero (fun hv ↦ hx0 (Fin.ext hv))
    refine ⟨k.shift x one, shift_mem_filter_zero_notMem hls hk hx_le h01.symm, ?_, ?_⟩
    · simp only [TwoFlag.shift_upper]
      exact shiftSet_of_not fun h ↦ h.2 hk_one
    · simp only [TwoFlag.shift_lower, hx]
      by_cases hxo : x = one
      · subst hxo; simp
      · rw [shiftSet_of_mem_of_notMem (Finset.mem_singleton_self x) (by simp [Ne.symm hxo])]
        ext y
        simp
  obtain ⟨f₁, hf₁, hf₁u, hf₁l⟩ := hfix_low k₁ hk₁ hk₁_one
  obtain ⟨f₂, hf₂, hf₂u, hf₂l⟩ := hfix_low k₂ hk₂ hk₂_one
  have hf_ne : f₁.upper ≠ f₂.upper := by rw [hf₁u, hf₂u]; exact hk_ne
  have hlast_notMem : last ∉ f₁.upper ∪ f₂.upper := by
    rw [hf₁u, hf₂u, Finset.mem_union, not_or]
    exact ⟨hk₁_last, hk₂_last⟩
  have hcompl_card : #(Finset.univ \ (f₁.upper ∪ f₂.upper)) = 2 := by
    have h0_notMem : zero ∉ f₁.upper ∪ f₂.upper := by
      rw [Finset.mem_union, not_or]
      exact ⟨(Finset.mem_filter.mp hf₁).2, (Finset.mem_filter.mp hf₂).2⟩
    have h0last : zero ≠ last := by
      intro h; have := congrArg Fin.val h; simp [zero, last] at this; omega
    have hsub2 : ({zero, last} : Finset (Fin n)) ⊆ Finset.univ \ (f₁.upper ∪ f₂.upper) :=
      Finset.insert_subset_iff.mpr
        ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h0_notMem⟩,
          Finset.singleton_subset_iff.mpr
            (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hlast_notMem⟩)⟩
    have h2le : 2 ≤ #(Finset.univ \ (f₁.upper ∪ f₂.upper)) := by
      have := Finset.card_le_card hsub2
      rwa [Finset.card_pair h0last] at this
    have hlt_u : #(f₁.upper) < #(f₁.upper ∪ f₂.upper) := by
      refine Finset.card_lt_card
        (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_union_left, fun h ↦ ?_⟩)
      have hsub21 : f₂.upper ⊆ f₁.upper := by
        rw [h]; exact Finset.subset_union_right
      have heq12 : f₁.upper = f₂.upper :=
        (Finset.eq_of_subset_of_card_le hsub21 (by rw [f₁.card_upper, f₂.card_upper])).symm
      exact hf_ne heq12
    rw [f₁.card_upper] at hlt_u
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
      at h2le ⊢
    omega
  exact ⟨f₁, hf₁, f₂, hf₂, hf_ne, hlast_notMem, hf₁l, hf₂l, hcompl_card⟩

end ABProperties

/-! ### 2. Intersecting Upper Complements in `ℱ₂` -/

section UpperComplements

private lemma union_insert_zero_erase_eq_univ {n : ℕ} [NeZero n]
    {U U' : Finset (Fin n)} {k : Fin n}
    (hunion : U ∪ U' = Finset.univ.erase 0) (hkU : k ∈ U) :
    U ∪ insert 0 (U'.erase k) = Finset.univ := by
  ext x
  simp only [Finset.mem_union, Finset.mem_univ, iff_true, Finset.mem_insert, Finset.mem_erase]
  rcases eq_or_ne x 0 with rfl | hx0
  · exact Or.inr (Or.inl rfl)
  · rcases eq_or_ne x k with rfl | hxk
    · exact Or.inl hkU
    · have hxu : x ∈ U ∪ U' := hunion ▸ Finset.mem_erase.mpr ⟨hx0, Finset.mem_univ x⟩
      rcases Finset.mem_union.mp hxu with hxf | hxf'
      · exact Or.inl hxf
      · exact Or.inr (Or.inr ⟨hxk, hxf'⟩)

private lemma opposite_of_union_erase_zero_case_one {n : ℕ} [NeZero n] (h9 : 9 ≤ n)
    {f f' : TwoFlag (Fin n) 1 (n - 3)} {i j : Fin n}
    (hf0 : (0 : Fin n) ∉ f.upper) (hf'0 : (0 : Fin n) ∉ f'.upper)
    (hfl : f.lower = {i}) (hf'l : f'.lower = {j})
    (hunion : f.upper ∪ f'.upper = Finset.univ.erase 0)
    (hj_in_f : j ∈ f.upper) (hi_not_f' : i ∉ f'.upper) :
    (twoFlagGraph (Fin n) 1 (n - 3)).Adj f (f'.shift j 0) := by
  have hj_in_f' : j ∈ f'.upper := f'.lower_subset_upper (hf'l ▸ Finset.mem_singleton_self j)
  have hi_in_f : i ∈ f.upper := f.lower_subset_upper (hfl ▸ Finset.mem_singleton_self i)
  have hi0 : i ≠ 0 := fun h ↦ hf0 (h ▸ hi_in_f)
  have hj0 : j ≠ 0 := fun h ↦ hf'0 (h ▸ hj_in_f')
  have hshift_u : (f'.shift j 0).upper = insert 0 (f'.upper.erase j) := by
    simp only [TwoFlag.shift_upper]
    exact shiftSet_of_mem_of_notMem hj_in_f' hf'0
  have hshift_l : (f'.shift j 0).lower = {0} := by
    simp only [TwoFlag.shift_lower, hf'l]
    rw [shiftSet_of_mem_of_notMem (Finset.mem_singleton_self j) (by simp [Ne.symm hj0])]
    ext x
    simp
  refine (twoFlagGraph_adj_iff_of_standing
    (by rw [Fintype.card_fin]; omega) (by rw [Fintype.card_fin]; omega) f (f'.shift j 0)).mpr
    ⟨?_, ?_, ?_⟩
  · rw [hshift_u]
    exact union_insert_zero_erase_eq_univ hunion hj_in_f
  · rw [hfl, hshift_u, Finset.disjoint_singleton_left, Finset.mem_insert, Finset.mem_erase, not_or]
    exact ⟨hi0, fun h ↦ hi_not_f' h.2⟩
  · rw [hshift_l, Finset.disjoint_singleton_left]
    exact hf0

private lemma opposite_of_union_erase_zero_case_three {n : ℕ} [NeZero n] (h9 : 9 ≤ n)
    {f f' : TwoFlag (Fin n) 1 (n - 3)} {i j : Fin n}
    (hf0 : (0 : Fin n) ∉ f.upper) (hf'0 : (0 : Fin n) ∉ f'.upper)
    (hfl : f.lower = {i}) (hf'l : f'.lower = {j})
    (hunion : f.upper ∪ f'.upper = Finset.univ.erase 0)
    (hj_in_f : j ∈ f.upper) (hi_in_f' : i ∈ f'.upper) (hji : j ≤ i) :
    (twoFlagGraph (Fin n) 1 (n - 3)).Adj f ((f'.shift j 0).shift i j) := by
  have hj_in_f' : j ∈ f'.upper := f'.lower_subset_upper (hf'l ▸ Finset.mem_singleton_self j)
  have hi_in_f : i ∈ f.upper := f.lower_subset_upper (hfl ▸ Finset.mem_singleton_self i)
  have hi0 : i ≠ 0 := fun h ↦ hf0 (h ▸ hi_in_f)
  have hj0 : j ≠ 0 := fun h ↦ hf'0 (h ▸ hj_in_f')
  rcases eq_or_lt_of_le hji with rfl | hjlti
  · rw [TwoFlag.shift_self j]
    have hshift_u : (f'.shift j 0).upper = insert 0 (f'.upper.erase j) := by
      simp only [TwoFlag.shift_upper]
      exact shiftSet_of_mem_of_notMem hj_in_f' hf'0
    have hshift_l : (f'.shift j 0).lower = {0} := by
      simp only [TwoFlag.shift_lower, hf'l]
      rw [shiftSet_of_mem_of_notMem (Finset.mem_singleton_self j) (by simp [Ne.symm hj0])]
      ext x; simp
    refine (twoFlagGraph_adj_iff_of_standing
      (by rw [Fintype.card_fin]; omega) (by rw [Fintype.card_fin]; omega) f (f'.shift j 0)).mpr
      ⟨?_, ?_, ?_⟩
    · rw [hshift_u]
      exact union_insert_zero_erase_eq_univ hunion hj_in_f
    · rw [hfl, hshift_u, Finset.disjoint_singleton_left, Finset.mem_insert,
        Finset.mem_erase, not_or]
      exact ⟨hj0, fun h ↦ h.1 rfl⟩
    · rw [hshift_l, Finset.disjoint_singleton_left]
      exact hf0
  · have hij : i ≠ j := hjlti.ne'
    let g₁ := f'.shift j 0
    have hg₁_u : g₁.upper = insert 0 (f'.upper.erase j) := by
      simp only [g₁, TwoFlag.shift_upper]
      exact shiftSet_of_mem_of_notMem hj_in_f' hf'0
    have hg₁_l : g₁.lower = {0} := by
      simp only [g₁, TwoFlag.shift_lower, hf'l]
      rw [shiftSet_of_mem_of_notMem (Finset.mem_singleton_self j) (by simp [Ne.symm hj0])]
      ext x; simp
    have hi_g₁ : i ∈ g₁.upper := by
      rw [hg₁_u]
      exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hij, hi_in_f'⟩)
    have hj_not_g₁ : j ∉ g₁.upper := by
      rw [hg₁_u, Finset.mem_insert, not_or]
      exact ⟨hj0, Finset.notMem_erase j _⟩
    have hg₂_u : (g₁.shift i j).upper = insert j (g₁.upper.erase i) := by
      simp only [TwoFlag.shift_upper]
      exact shiftSet_of_mem_of_notMem hi_g₁ hj_not_g₁
    have hg₂_l : (g₁.shift i j).lower = {0} := by
      simp only [TwoFlag.shift_lower, hg₁_l]
      exact shiftSet_of_not fun h ↦ hi0 (Finset.mem_singleton.mp h.1)
    refine (twoFlagGraph_adj_iff_of_standing
      (by rw [Fintype.card_fin]; omega) (by rw [Fintype.card_fin]; omega) f (g₁.shift i j)).mpr
      ⟨?_, ?_, ?_⟩
    · ext x
      simp only [Finset.mem_union, Finset.mem_univ, iff_true, hg₂_u, hg₁_u, Finset.mem_insert,
        Finset.mem_erase]
      rcases eq_or_ne x 0 with rfl | hx0
      · exact Or.inr (Or.inr ⟨hi0.symm, Or.inl rfl⟩)
      · rcases eq_or_ne x i with rfl | hxi
        · exact Or.inl hi_in_f
        · rcases eq_or_ne x j with rfl | hxj
          · exact Or.inr (Or.inl rfl)
          · have hxu : x ∈ f.upper ∪ f'.upper :=
              hunion ▸ Finset.mem_erase.mpr ⟨hx0, Finset.mem_univ x⟩
            rcases Finset.mem_union.mp hxu with hxf | hxf'
            · exact Or.inl hxf
            · exact Or.inr (Or.inr ⟨hxi, Or.inr ⟨hxj, hxf'⟩⟩)
    · rw [hfl, hg₂_u, Finset.disjoint_singleton_left, Finset.mem_insert, not_or]
      exact ⟨hij, Finset.notMem_erase i _⟩
    · rw [hg₂_l, Finset.disjoint_singleton_left]
      exact hf0

private lemma opposite_of_union_erase_zero_case_four {n : ℕ} [NeZero n] (h9 : 9 ≤ n)
    {f f' : TwoFlag (Fin n) 1 (n - 3)} {i j : Fin n}
    (hf0 : (0 : Fin n) ∉ f.upper) (hf'0 : (0 : Fin n) ∉ f'.upper)
    (hfl : f.lower = {i}) (hf'l : f'.lower = {j})
    (hunion : f.upper ∪ f'.upper = Finset.univ.erase 0)
    (hj_not_f : j ∉ f.upper) (hi_not_f' : i ∉ f'.upper) :
    ∃ k : Fin n, (twoFlagGraph (Fin n) 1 (n - 3)).Adj f (f'.shift k 0) := by
  have hi_in_f : i ∈ f.upper := f.lower_subset_upper (hfl ▸ Finset.mem_singleton_self i)
  have hi0 : i ≠ 0 := fun h ↦ hf0 (h ▸ hi_in_f)
  have hinter_card : #(f.upper ∩ f'.upper) = n - 5 := by
    have hsum := Finset.card_union_add_card_inter f.upper f'.upper
    rw [hunion, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin,
      f.card_upper, f'.card_upper] at hsum
    omega
  obtain ⟨k, hk⟩ := Finset.card_pos.mp (by omega : 0 < #(f.upper ∩ f'.upper))
  obtain ⟨hkf, hkf'⟩ := Finset.mem_inter.mp hk
  have hkj : k ≠ j := fun h ↦ hj_not_f (h ▸ hkf)
  have hshift_u : (f'.shift k 0).upper = insert 0 (f'.upper.erase k) := by
    simp only [TwoFlag.shift_upper]
    exact shiftSet_of_mem_of_notMem hkf' hf'0
  have hshift_l : (f'.shift k 0).lower = {j} := by
    simp only [TwoFlag.shift_lower, hf'l]
    exact shiftSet_of_not fun h ↦ hkj (Finset.mem_singleton.mp h.1)
  refine ⟨k, (twoFlagGraph_adj_iff_of_standing
    (by rw [Fintype.card_fin]; omega) (by rw [Fintype.card_fin]; omega) f (f'.shift k 0)).mpr
    ⟨?_, ?_, ?_⟩⟩
  · rw [hshift_u]
    exact union_insert_zero_erase_eq_univ hunion hkf
  · rw [hfl, hshift_u, Finset.disjoint_singleton_left, Finset.mem_insert, Finset.mem_erase, not_or]
    exact ⟨hi0, fun h ↦ hi_not_f' h.2⟩
  · rw [hshift_l, Finset.disjoint_singleton_left]
    exact hj_not_f

/-- In a left-shifted independent set `ℱ` of `twoFlagGraph (Fin n) 1 (n - 3)` (`9 ≤ n`), no two
flags `f, f' ∈ ℱ` avoiding `0` in their upper sets can satisfy
`f.upper ∪ f'.upper = Finset.univ.erase 0`. -/
theorem TwoFlag.not_union_upper_eq_erase_zero_of_isLeftShifted {n : ℕ} [NeZero n] (h9 : 9 ≤ n)
    {ℱ : Finset (TwoFlag (Fin n) 1 (n - 3))}
    (hind : (twoFlagGraph (Fin n) 1 (n - 3)).IsIndepSet
      (ℱ : Set (TwoFlag (Fin n) 1 (n - 3))))
    (hls : TwoFlag.IsLeftShifted ℱ)
    {f f' : TwoFlag (Fin n) 1 (n - 3)}
    (hf : f ∈ ℱ) (hf0 : (0 : Fin n) ∉ f.upper)
    (hf' : f' ∈ ℱ) (hf'0 : (0 : Fin n) ∉ f'.upper) :
    f.upper ∪ f'.upper ≠ Finset.univ.erase 0 := by
  intro hunion
  obtain ⟨i, hfl⟩ := Finset.card_eq_one.mp f.card_lower
  obtain ⟨j, hf'l⟩ := Finset.card_eq_one.mp f'.card_lower
  have hshift_mem : ∀ (g : TwoFlag (Fin n) 1 (n - 3)) (x : Fin n),
      g ∈ ℱ → g.shift x 0 ∈ ℱ := fun g x hg ↦
    TwoFlag.mem_of_isLeftShifted hls hg (Fin.zero_le x)
  by_cases hjf : j ∈ f.upper <;> by_cases hif' : i ∈ f'.upper
  · rcases le_total j i with hji | hij
    · have hg_mem : (f'.shift j 0).shift i j ∈ ℱ :=
        TwoFlag.mem_of_isLeftShifted hls (hshift_mem f' j hf') hji
      have hadj := opposite_of_union_erase_zero_case_three h9 hf0 hf'0 hfl hf'l hunion hjf hif' hji
      exact hind hf hg_mem ((twoFlagGraph (Fin n) 1 (n - 3)).ne_of_adj hadj) hadj
    · have hunion' : f'.upper ∪ f.upper = Finset.univ.erase 0 := by
        rw [Finset.union_comm]; exact hunion
      have hg_mem : (f.shift i 0).shift j i ∈ ℱ :=
        TwoFlag.mem_of_isLeftShifted hls (hshift_mem f i hf) hij
      have hadj :=
        opposite_of_union_erase_zero_case_three h9 hf'0 hf0 hf'l hfl hunion' hif' hjf hij
      exact hind hf' hg_mem ((twoFlagGraph (Fin n) 1 (n - 3)).ne_of_adj hadj) hadj
  · have hadj := opposite_of_union_erase_zero_case_one h9 hf0 hf'0 hfl hf'l hunion hjf hif'
    exact hind hf (hshift_mem f' j hf') ((twoFlagGraph (Fin n) 1 (n - 3)).ne_of_adj hadj) hadj
  · have hunion' : f'.upper ∪ f.upper = Finset.univ.erase 0 := by
      rw [Finset.union_comm]; exact hunion
    have hadj := opposite_of_union_erase_zero_case_one h9 hf'0 hf0 hf'l hfl hunion' hif' hjf
    exact hind hf' (hshift_mem f i hf) ((twoFlagGraph (Fin n) 1 (n - 3)).ne_of_adj hadj) hadj
  · obtain ⟨k, hadj⟩ := opposite_of_union_erase_zero_case_four h9 hf0 hf'0 hfl hf'l hunion hjf hif'
    exact hind hf (hshift_mem f' k hf') ((twoFlagGraph (Fin n) 1 (n - 3)).ne_of_adj hadj) hadj

/-- By Erdős–Ko–Rado on `{x : Fin n // x ≠ 0}`, the flags in a left-shifted independent set
`ℱ` of `twoFlagGraph (Fin n) 1 (n - 3)` (`9 ≤ n`) that avoid `0` in their upper sets use at
most `n - 2` distinct upper sets. -/
theorem TwoFlag.card_image_upper_filter_zero_notMem_le {n : ℕ} [NeZero n] (h9 : 9 ≤ n)
    {ℱ : Finset (TwoFlag (Fin n) 1 (n - 3))}
    (hind : (twoFlagGraph (Fin n) 1 (n - 3)).IsIndepSet
      (ℱ : Set (TwoFlag (Fin n) 1 (n - 3))))
    (hls : TwoFlag.IsLeftShifted ℱ) :
    #((ℱ.filter fun f ↦ (0 : Fin n) ∉ f.upper).image TwoFlag.upper) ≤ n - 2 := by
  let U₀ : Finset (Fin n) := Finset.univ.erase 0
  let ℱ₂ := ℱ.filter fun f ↦ (0 : Fin n) ∉ f.upper
  let ℬ₂ := ℱ₂.image TwoFlag.upper
  let comp : Finset (Fin n) → Finset {x : Fin n // x ≠ 0} :=
    fun B ↦ (U₀ \ B).subtype (· ≠ 0)
  have hcomp_inj : Set.InjOn comp (ℬ₂ : Set (Finset (Fin n))) := by
    intro B₁ hB₁ B₂ hB₂ heq
    obtain ⟨f₁, hf₁, rfl⟩ := Finset.mem_image.mp hB₁
    obtain ⟨f₂, hf₂, rfl⟩ := Finset.mem_image.mp hB₂
    have hf₁0 : (0 : Fin n) ∉ f₁.upper := (Finset.mem_filter.mp hf₁).2
    have hf₂0 : (0 : Fin n) ∉ f₂.upper := (Finset.mem_filter.mp hf₂).2
    ext x
    rcases eq_or_ne x 0 with rfl | hx0
    · simp [hf₁0, hf₂0]
    · have hmem := Finset.ext_iff.mp heq ⟨x, hx0⟩
      simp only [comp, U₀, Finset.mem_subtype, Finset.mem_sdiff, Finset.mem_erase,
        Finset.mem_univ] at hmem
      tauto
  let 𝒞 := ℬ₂.image comp
  have hcard_ground : Fintype.card {x : Fin n // x ≠ 0} = n - 1 := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]
  have hsz : (𝒞 : Set (Finset {x : Fin n // x ≠ 0})).Sized 2 := by
    intro C hC
    obtain ⟨B, hB, rfl⟩ := Finset.mem_image.mp hC
    obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp hB
    have hf0 : (0 : Fin n) ∉ f.upper := (Finset.mem_filter.mp hf).2
    have hsub : f.upper ⊆ U₀ := Finset.subset_erase.mpr ⟨Finset.subset_univ _, hf0⟩
    rw [Finset.card_subtype, Finset.filter_true_of_mem (fun x hx ↦
        (Finset.mem_erase.mp (Finset.mem_sdiff.mp hx).1).1),
      Finset.card_sdiff_of_subset hsub, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, Fintype.card_fin, f.card_upper]
    omega
  have hint : (𝒞 : Set (Finset {x : Fin n // x ≠ 0})).Intersecting := by
    intro C₁ hC₁ C₂ hC₂ hdisj
    obtain ⟨B₁, hB₁, rfl⟩ := Finset.mem_image.mp hC₁
    obtain ⟨B₂, hB₂, rfl⟩ := Finset.mem_image.mp hC₂
    obtain ⟨f₁, hf₁, rfl⟩ := Finset.mem_image.mp hB₁
    obtain ⟨f₂, hf₂, rfl⟩ := Finset.mem_image.mp hB₂
    obtain ⟨hf₁ℱ, hf₁0⟩ := Finset.mem_filter.mp hf₁
    obtain ⟨hf₂ℱ, hf₂0⟩ := Finset.mem_filter.mp hf₂
    apply TwoFlag.not_union_upper_eq_erase_zero_of_isLeftShifted h9 hind hls hf₁ℱ hf₁0 hf₂ℱ hf₂0
    ext x
    simp only [Finset.mem_union, Finset.mem_erase, Finset.mem_univ, and_true]
    constructor
    · rintro (hx₁ | hx₂)
      · exact fun hx0 ↦ hf₁0 (hx0 ▸ hx₁)
      · exact fun hx0 ↦ hf₂0 (hx0 ▸ hx₂)
    · intro hx0
      by_contra hnot
      rw [not_or] at hnot
      have hc₁ : ⟨x, hx0⟩ ∈ comp f₁.upper := by
        simp [comp, U₀, hx0, hnot.1]
      have hc₂ : ⟨x, hx0⟩ ∈ comp f₂.upper := by
        simp [comp, U₀, hx0, hnot.2]
      exact Finset.disjoint_left.mp hdisj hc₁ hc₂
  have hekr := PaperLib.Finset.card_le_choose_pred_of_sized_intersecting (by omega : 1 ≤ 2)
    (by omega : 2 * 2 ≤ Fintype.card {x : Fin n // x ≠ 0}) hsz hint
  rw [hcard_ground, Nat.choose_one_right, Finset.card_image_of_injOn hcomp_inj] at hekr
  omega

/-- Counting lower-`{z₀}` flags in `TwoFlag V 1 7` (for `#V = 10`) whose upper sets contain
`{z₀, c}`, avoid `y`, and hit at least one of three distinct elements `x₁, x₂, x₃`: there are at
least `7.choose 5 = 21` such flags. -/
theorem TwoFlag.card_filter_singleton_lower_union_three_same_of_card_ten
    {V : Type*} [Fintype V] [DecidableEq V] (hV : Fintype.card V = 10)
    {z₀ c x₁ x₂ x₃ y : V} (hcz : z₀ ≠ c)
    (hx₁z : x₁ ≠ z₀) (hx₁c : x₁ ≠ c)
    (hx₂z : x₂ ≠ z₀) (hx₂c : x₂ ≠ c)
    (hx₃z : x₃ ≠ z₀) (hx₃c : x₃ ≠ c)
    (hx₁₂ : x₁ ≠ x₂) (hx₁₃ : x₁ ≠ x₃) (hx₂₃ : x₂ ≠ x₃)
    (hyz : y ≠ z₀) (hyc : y ≠ c) (hy₁ : y ≠ x₁) (hy₂ : y ≠ x₂) (hy₃ : y ≠ x₃) :
    21 ≤ #(Finset.univ.filter fun g : TwoFlag V 1 7 ↦
      g.lower = {z₀} ∧ {z₀, c} ⊆ g.upper ∧ y ∉ g.upper ∧
      (x₁ ∈ g.upper ∨ x₂ ∈ g.upper ∨ x₃ ∈ g.upper)) := by
  let U := Finset.univ \ {z₀, c, y}
  have hU_card : #U = 7 := by
    have hc3 : #({z₀, c, y} : Finset V) = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [hcz, hyz.symm]),
        Finset.card_insert_of_notMem (by simp [hyc.symm]), Finset.card_singleton]
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hV, hc3]
  have hcard_u : ∀ T ∈ U.powersetCard 5, #({z₀, c} ∪ T) = 7 := by
    intro T hT
    obtain ⟨hTU, hT5⟩ := Finset.mem_powersetCard.mp hT
    have hdisj : Disjoint ({z₀, c} : Finset V) T :=
      Finset.disjoint_left.mpr fun z hz hzT ↦ by
        have hzU := (Finset.mem_sdiff.mp (hTU hzT)).2
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz hzU
        rcases hz with rfl | rfl <;> exact hzU (by simp)
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_pair hcz, hT5]
  let φ : (T : Finset V) → T ∈ U.powersetCard 5 → TwoFlag V 1 7 := fun T hT ↦
    { lower := {z₀}
      upper := {z₀, c} ∪ T
      card_lower := Finset.card_singleton z₀
      card_upper := hcard_u T hT
      lower_subset_upper := Finset.singleton_subset_iff.mpr
        (Finset.mem_union_left _ (Finset.mem_insert_self z₀ _)) }
  have hmaps : ∀ p ∈ (U.powersetCard 5).attach,
      φ p.1 p.2 ∈ Finset.univ.filter fun g : TwoFlag V 1 7 ↦
        g.lower = {z₀} ∧ {z₀, c} ⊆ g.upper ∧ y ∉ g.upper ∧
        (x₁ ∈ g.upper ∨ x₂ ∈ g.upper ∨ x₃ ∈ g.upper) := by
    intro ⟨T, hT⟩ _
    obtain ⟨hTU, hT5⟩ := Finset.mem_powersetCard.mp hT
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, Finset.subset_union_left, ?_, ?_⟩
    · simp only [φ, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, not_or]
      refine ⟨⟨hyz, hyc⟩, fun hyT ↦ (Finset.mem_sdiff.mp (hTU hyT)).2 (by simp)⟩
    · by_contra hnone
      push Not at hnone
      have hsub_rem : T ⊆ U \ {x₁, x₂, x₃} := fun z hzT ↦
        Finset.mem_sdiff.mpr ⟨hTU hzT, by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨fun h ↦ hnone.1 (Finset.mem_union_right _ (h ▸ hzT)),
            fun h ↦ hnone.2.1 (Finset.mem_union_right _ (h ▸ hzT)),
            fun h ↦ hnone.2.2 (Finset.mem_union_right _ (h ▸ hzT))⟩⟩
      have hrem_card : #(U \ {x₁, x₂, x₃}) = 4 := by
        have hsub3 : ({x₁, x₂, x₃} : Finset V) ⊆ U := by
          intro z hz
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl | rfl <;>
            simp [U, hx₁z, hx₁c, hy₁.symm, hx₂z, hx₂c, hy₂.symm, hx₃z, hx₃c, hy₃.symm]
        have hc3 : #({x₁, x₂, x₃} : Finset V) = 3 := by
          rw [Finset.card_insert_of_notMem (by simp [hx₁₂, hx₁₃]),
            Finset.card_insert_of_notMem (by simp [hx₂₃]), Finset.card_singleton]
        rw [Finset.card_sdiff_of_subset hsub3, hU_card, hc3]
      have hle := Finset.card_le_card hsub_rem
      omega
  have hinj : Set.InjOn (fun p : {T // T ∈ U.powersetCard 5} ↦ φ p.1 p.2)
      ((U.powersetCard 5).attach : Set {T // T ∈ U.powersetCard 5}) := by
    intro ⟨T₁, h₁⟩ _ ⟨T₂, h₂⟩ _ heq
    obtain ⟨hT₁U, _⟩ := Finset.mem_powersetCard.mp h₁
    obtain ⟨hT₂U, _⟩ := Finset.mem_powersetCard.mp h₂
    have hu : {z₀, c} ∪ T₁ = {z₀, c} ∪ T₂ := congrArg TwoFlag.upper heq
    apply Subtype.ext
    ext z
    constructor
    · intro hz
      have hz' : z ∈ {z₀, c} ∪ T₂ := hu ▸ Finset.mem_union_right _ hz
      rcases Finset.mem_union.mp hz' with hzc | hz2
      · exfalso
        have hzU := (Finset.mem_sdiff.mp (hT₁U hz)).2
        simp only [Finset.mem_insert, Finset.mem_singleton] at hzc hzU
        rcases hzc with rfl | rfl <;> exact hzU (by simp)
      · exact hz2
    · intro hz
      have hz' : z ∈ {z₀, c} ∪ T₁ := hu.symm ▸ Finset.mem_union_right _ hz
      rcases Finset.mem_union.mp hz' with hzc | hz1
      · exfalso
        have hzU := (Finset.mem_sdiff.mp (hT₂U hz)).2
        simp only [Finset.mem_insert, Finset.mem_singleton] at hzc hzU
        rcases hzc with rfl | rfl <;> exact hzU (by simp)
      · exact hz1
  have hcard_p : #((U.powersetCard 5).attach) = 21 := by
    rw [Finset.card_attach, Finset.card_powersetCard, hU_card]
    decide
  calc 21 = #((U.powersetCard 5).attach) := hcard_p.symm
    _ ≤ _ := Finset.card_le_card_of_injOn (fun p ↦ φ p.1 p.2) hmaps hinj

/-- Inclusion-exclusion bound for lower-`{z₀}` flags in `TwoFlag V 1 7` (for `#V = 10`) blocked by
two star-centered upper sets with distinct lower singletons `{y₁} ≠ {y₂}`: at least `24` flags are
blocked. -/
theorem TwoFlag.card_filter_singleton_lower_union_two_distinct_of_card_ten
    {V : Type*} [Fintype V] [DecidableEq V] (hV : Fintype.card V = 10)
    {z₀ c x₁ x₂ y₁ y₂ : V} (hcz : z₀ ≠ c)
    (hx₁z : x₁ ≠ z₀) (hx₁c : x₁ ≠ c)
    (hx₂z : x₂ ≠ z₀) (hx₂c : x₂ ≠ c)
    (hx₁₂ : x₁ ≠ x₂)
    (hy₁z : y₁ ≠ z₀) (hy₁c : y₁ ≠ c) (hy₁x₁ : y₁ ≠ x₁)
    (hy₂z : y₂ ≠ z₀) (hy₂c : y₂ ≠ c) (hy₂x₂ : y₂ ≠ x₂)
    (hy₁₂ : y₁ ≠ y₂) :
    24 ≤ #(Finset.univ.filter fun g : TwoFlag V 1 7 ↦
      g.lower = {z₀} ∧
      (({z₀, c, x₁} ⊆ g.upper ∧ y₁ ∉ g.upper) ∨
       ({z₀, c, x₂} ⊆ g.upper ∧ y₂ ∉ g.upper))) := by
  let S₁ := Finset.univ.filter fun g : TwoFlag V 1 7 ↦
    g.lower = {z₀} ∧ {z₀, c, x₁} ⊆ g.upper ∧ y₁ ∉ g.upper
  let S₂ := Finset.univ.filter fun g : TwoFlag V 1 7 ↦
    g.lower = {z₀} ∧ {z₀, c, x₂} ⊆ g.upper ∧ y₂ ∉ g.upper
  let S_union := Finset.univ.filter fun g : TwoFlag V 1 7 ↦
    g.lower = {z₀} ∧
    (({z₀, c, x₁} ⊆ g.upper ∧ y₁ ∉ g.upper) ∨
     ({z₀, c, x₂} ⊆ g.upper ∧ y₂ ∉ g.upper))
  let S_inter := Finset.univ.filter fun g : TwoFlag V 1 7 ↦
    g.lower = {z₀} ∧
    {z₀, c, x₁} ⊆ g.upper ∧ y₁ ∉ g.upper ∧
    {z₀, c, x₂} ⊆ g.upper ∧ y₂ ∉ g.upper
  have h15_of : ∀ {x y : V}, x ≠ z₀ → x ≠ c → y ≠ z₀ → y ≠ c → y ≠ x →
      15 ≤ #(Finset.univ.filter fun g : TwoFlag V 1 7 ↦
        g.lower = {z₀} ∧ {z₀, c, x} ⊆ g.upper ∧ y ∉ g.upper) := by
    intro x y hxz hxc hyz hyc hyx
    let U := Finset.univ \ {z₀, c, x, y}
    have hU_card : #U = 6 := by
      have hc4 : #({z₀, c, x, y} : Finset V) = 4 := by
        rw [Finset.card_insert_of_notMem (by simp [hcz, hxz.symm, hyz.symm]),
          Finset.card_insert_of_notMem (by simp [hxc.symm, hyc.symm]),
          Finset.card_insert_of_notMem (by simp [hyx.symm]), Finset.card_singleton]
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hV, hc4]
    have hcard_u : ∀ T ∈ U.powersetCard 4, #({z₀, c, x} ∪ T) = 7 := by
      intro T hT
      obtain ⟨hTU, hT4⟩ := Finset.mem_powersetCard.mp hT
      have hdisj : Disjoint ({z₀, c, x} : Finset V) T :=
        Finset.disjoint_left.mpr fun z hz hzT ↦ by
          have hzU := (Finset.mem_sdiff.mp (hTU hzT)).2
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz hzU
          rcases hz with rfl | rfl | rfl <;> exact hzU (by simp)
      have hc3 : #({z₀, c, x} : Finset V) = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [hcz, hxz.symm]),
          Finset.card_insert_of_notMem (by simp [hxc.symm]), Finset.card_singleton]
      rw [Finset.card_union_of_disjoint hdisj, hc3, hT4]
    let ψ : (T : Finset V) → T ∈ U.powersetCard 4 → TwoFlag V 1 7 := fun T hT ↦
      { lower := {z₀}
        upper := {z₀, c, x} ∪ T
        card_lower := Finset.card_singleton z₀
        card_upper := hcard_u T hT
        lower_subset_upper := Finset.singleton_subset_iff.mpr
          (Finset.mem_union_left _ (Finset.mem_insert_self z₀ _)) }
    have hmaps : ∀ p ∈ (U.powersetCard 4).attach,
        ψ p.1 p.2 ∈ Finset.univ.filter fun g : TwoFlag V 1 7 ↦
          g.lower = {z₀} ∧ {z₀, c, x} ⊆ g.upper ∧ y ∉ g.upper := by
      intro ⟨T, hT⟩ _
      obtain ⟨hTU, _⟩ := Finset.mem_powersetCard.mp hT
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, Finset.subset_union_left, ?_⟩
      simp only [ψ, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨⟨hyz, hyc, hyx⟩, fun hyT ↦ (Finset.mem_sdiff.mp (hTU hyT)).2 (by simp)⟩
    have hinj : Set.InjOn (fun p : {T // T ∈ U.powersetCard 4} ↦ ψ p.1 p.2)
        ((U.powersetCard 4).attach : Set {T // T ∈ U.powersetCard 4}) := by
      intro ⟨T₁, h₁⟩ _ ⟨T₂, h₂⟩ _ heq
      obtain ⟨hT₁U, _⟩ := Finset.mem_powersetCard.mp h₁
      obtain ⟨hT₂U, _⟩ := Finset.mem_powersetCard.mp h₂
      have hu : {z₀, c, x} ∪ T₁ = {z₀, c, x} ∪ T₂ := congrArg TwoFlag.upper heq
      apply Subtype.ext
      ext z
      constructor
      · intro hz
        have hz' : z ∈ {z₀, c, x} ∪ T₂ := hu ▸ Finset.mem_union_right _ hz
        rcases Finset.mem_union.mp hz' with hzc | hz2
        · exfalso
          have hzU := (Finset.mem_sdiff.mp (hT₁U hz)).2
          simp only [Finset.mem_insert, Finset.mem_singleton] at hzc hzU
          rcases hzc with rfl | rfl | rfl <;> exact hzU (by simp)
        · exact hz2
      · intro hz
        have hz' : z ∈ {z₀, c, x} ∪ T₁ := hu.symm ▸ Finset.mem_union_right _ hz
        rcases Finset.mem_union.mp hz' with hzc | hz1
        · exfalso
          have hzU := (Finset.mem_sdiff.mp (hT₂U hz)).2
          simp only [Finset.mem_insert, Finset.mem_singleton] at hzc hzU
          rcases hzc with rfl | rfl | rfl <;> exact hzU (by simp)
        · exact hz1
    have hcard_p : #((U.powersetCard 4).attach) = 15 := by
      rw [Finset.card_attach, Finset.card_powersetCard, hU_card]
      decide
    calc 15 = #((U.powersetCard 4).attach) := hcard_p.symm
      _ ≤ _ := Finset.card_le_card_of_injOn (fun p ↦ ψ p.1 p.2) hmaps hinj
  have hS₁ : 15 ≤ #S₁ := h15_of hx₁z hx₁c hy₁z hy₁c hy₁x₁
  have hS₂ : 15 ≤ #S₂ := h15_of hx₂z hx₂c hy₂z hy₂c hy₂x₂
  have hinter_le : #S_inter ≤ 4 := by
    by_cases hcross : y₁ = x₂ ∨ y₂ = x₁
    · have hemp : S_inter = ∅ := by
        ext g
        simp only [S_inter, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.notMem_empty, iff_false]
        rintro ⟨_, hsub1, hy1, hsub2, hy2⟩
        rcases hcross with rfl | rfl
        · exact hy1 (hsub2 (by simp))
        · exact hy2 (hsub1 (by simp))
      rw [hemp, Finset.card_empty]
      omega
    · push Not at hcross
      let W := Finset.univ \ {z₀, c, x₁, x₂, y₁, y₂}
      have hW_card : #W = 4 := by
        have hc6 : #({z₀, c, x₁, x₂, y₁, y₂} : Finset V) = 6 := by
          rw [Finset.card_insert_of_notMem
                (by simp [hcz, hx₁z.symm, hx₂z.symm, hy₁z.symm, hy₂z.symm]),
            Finset.card_insert_of_notMem (by simp [hx₁c.symm, hx₂c.symm, hy₁c.symm, hy₂c.symm]),
            Finset.card_insert_of_notMem (by simp [hx₁₂, hy₁x₁.symm, hcross.2.symm]),
            Finset.card_insert_of_notMem (by simp [hcross.1.symm, hy₂x₂.symm]),
            Finset.card_insert_of_notMem (by simp [hy₁₂]), Finset.card_singleton]
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hV, hc6]
      let proj : TwoFlag V 1 7 → Finset V := fun g ↦ g.upper \ {z₀, c, x₁, x₂}
      have hproj_mem : ∀ g ∈ S_inter, proj g ∈ W.powersetCard 3 := by
        intro g hg
        obtain ⟨_, _, hsub1, hy1, hsub2, hy2⟩ := Finset.mem_filter.mp hg
        have hsub4 : {z₀, c, x₁, x₂} ⊆ g.upper := by
          intro z hz
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl | rfl | rfl
          · exact hsub1 (by simp)
          · exact hsub1 (by simp)
          · exact hsub1 (by simp)
          · exact hsub2 (by simp)
        have hc4 : #({z₀, c, x₁, x₂} : Finset V) = 4 := by
          rw [Finset.card_insert_of_notMem (by simp [hcz, hx₁z.symm, hx₂z.symm]),
            Finset.card_insert_of_notMem (by simp [hx₁c.symm, hx₂c.symm]),
            Finset.card_insert_of_notMem (by simp [hx₁₂]), Finset.card_singleton]
        refine Finset.mem_powersetCard.mpr ⟨fun z hz ↦ ?_, ?_⟩
        · obtain ⟨hzu, hzn⟩ := Finset.mem_sdiff.mp hz
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hzn
          refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ?_⟩
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨hzn.1, hzn.2.1, hzn.2.2.1, hzn.2.2.2,
            fun h ↦ hy1 (h ▸ hzu), fun h ↦ hy2 (h ▸ hzu)⟩
        · rw [Finset.card_sdiff_of_subset hsub4, g.card_upper, hc4]
      have hinj : Set.InjOn proj (S_inter : Set (TwoFlag V 1 7)) := by
        intro g₁ hg₁ g₂ hg₂ heq
        obtain ⟨_, hl1, hsub1a, _, hsub1b, _⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hg₁)
        obtain ⟨_, hl2, hsub2a, _, hsub2b, _⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hg₂)
        ext z
        · rw [hl1, hl2]
        · by_cases hz4 : z ∈ ({z₀, c, x₁, x₂} : Finset V)
          · simp only [Finset.mem_insert, Finset.mem_singleton] at hz4
            rcases hz4 with rfl | rfl | rfl | rfl
            · exact ⟨fun _ ↦ hsub2a (by simp), fun _ ↦ hsub1a (by simp)⟩
            · exact ⟨fun _ ↦ hsub2a (by simp), fun _ ↦ hsub1a (by simp)⟩
            · exact ⟨fun _ ↦ hsub2a (by simp), fun _ ↦ hsub1a (by simp)⟩
            · exact ⟨fun _ ↦ hsub2b (by simp), fun _ ↦ hsub1b (by simp)⟩
          · have hm := Finset.ext_iff.mp heq z
            simp only [proj, Finset.mem_sdiff, hz4, not_false_eq_true, and_true] at hm
            exact hm
      calc #S_inter ≤ #(W.powersetCard 3) := Finset.card_le_card_of_injOn proj hproj_mem hinj
        _ = 4 := by rw [Finset.card_powersetCard, hW_card]; decide
  have hpart1 : #(S_union.filter fun g ↦ {z₀, c, x₁} ⊆ g.upper ∧ y₁ ∉ g.upper) +
      #(S_union.filter fun g ↦ ¬({z₀, c, x₁} ⊆ g.upper ∧ y₁ ∉ g.upper)) = #S_union :=
    Finset.card_filter_add_card_filter_not _
  have hpart2 : #(S₂.filter fun g ↦ {z₀, c, x₁} ⊆ g.upper ∧ y₁ ∉ g.upper) +
      #(S₂.filter fun g ↦ ¬({z₀, c, x₁} ⊆ g.upper ∧ y₁ ∉ g.upper)) = #S₂ :=
    Finset.card_filter_add_card_filter_not _
  have heq1 : (S_union.filter fun g ↦ {z₀, c, x₁} ⊆ g.upper ∧ y₁ ∉ g.upper) = S₁ := by
    ext g
    simp only [S_union, S₁, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨hl, _⟩, h1⟩
      exact ⟨hl, h1⟩
    · rintro ⟨hl, h1⟩
      exact ⟨⟨hl, Or.inl h1⟩, h1⟩
  have heq2 : (S_union.filter fun g ↦ ¬({z₀, c, x₁} ⊆ g.upper ∧ y₁ ∉ g.upper)) =
      (S₂.filter fun g ↦ ¬({z₀, c, x₁} ⊆ g.upper ∧ y₁ ∉ g.upper)) := by
    ext g
    simp only [S_union, S₂, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨hl, h1 | h2⟩, hn⟩
      · exact False.elim (hn h1)
      · exact ⟨⟨hl, h2⟩, hn⟩
    · rintro ⟨⟨hl, h2⟩, hn⟩
      exact ⟨⟨hl, Or.inr h2⟩, hn⟩
  have heq3 : (S₂.filter fun g ↦ {z₀, c, x₁} ⊆ g.upper ∧ y₁ ∉ g.upper) = S_inter := by
    ext g
    simp only [S₂, S_inter, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨hl, h2⟩, h1⟩
      exact ⟨hl, h1.1, h1.2, h2.1, h2.2⟩
    · rintro ⟨hl, h1a, h1b, h2a, h2b⟩
      exact ⟨⟨hl, ⟨h2a, h2b⟩⟩, ⟨h1a, h1b⟩⟩
  rw [heq1, heq2] at hpart1
  rw [heq3] at hpart2
  change 24 ≤ #S_union
  omega

end UpperComplements

end Papers.arxiv_2506_20556
