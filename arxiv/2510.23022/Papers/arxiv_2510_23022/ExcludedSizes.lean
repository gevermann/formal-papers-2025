module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Isaac Rajagopal, "Possible Sizes of
   Sumsets", arXiv:2510.23022, https://arxiv.org/abs/2510.23022, DOI:
   https://doi.org/10.19086/da.165102. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_23022.Basic

import PaperLib.Combinatorics.Additive.IntegerSumset.LevBound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Excluded Sumset Cardinalities from Diameter Control

Formalization of Section 2 of Isaac Rajagopal, *Possible Sizes of Sumsets*
(`arXiv:2510.23022`, Discrete Analysis 2026), ruling out the missing blocks
`Finset.rajagopalMissingSet h k` from `Finset.sumsetSizeSet ℤ h k`:

* Small-diameter control (`Finset.intDiam A ≤ 2 * k - 3`): upper bound from containment in
  `[0, h * d]` and lower bound from shifted blocks together with the two-fold sumset dichotomy
  `w ∈ 2 • N ∨ w + d ∈ 2 • N`.
* Large-diameter control (`2 * k - 3 ≤ Finset.intDiam A`): induction on `h ≥ 2` using Lev's
  sumset growth theorem `Finset.lev_sumset_lower_bound`.
* Main exclusion theorem: `Finset.rajagopalMissingSet h k` is disjoint from
  `Finset.sumsetSizeSet ℤ h k` for all `h : ℕ+` and `k : ℕ`.

## Main declarations

* `Papers.arxiv_2510_23022.lemma1`
* `Papers.arxiv_2510_23022.lemma2`
* `Papers.arxiv_2510_23022.mainthm`

## Source correspondence

Corresponds to `main.tex` (arXiv:2510.23022):
* Section 2, Lemma `\label{lemma1}` (L312-332): `lemma1`.
* Section 2, Lemma `\label{lemma2}` (L336-346): `lemma2`.
* Section 1 & 2, Theorem `\label{mainthm}` (L232-234, L347-352): `mainthm`.

## Formalization Notes

None.
-/

public section

open scoped BigOperators Pointwise

namespace Papers.arxiv_2510_23022

section Helpers

private lemma zero_mem_nsmul_of_mem {A : Finset ℤ} (h0 : (0 : ℤ) ∈ A) :
    ∀ t : ℕ, (0 : ℤ) ∈ t • A
  | 0 => by rw [zero_nsmul, Finset.mem_zero]
  | t + 1 => by
    rw [succ_nsmul]
    simpa only [add_zero] using Finset.add_mem_add (zero_mem_nsmul_of_mem h0 t) h0

private lemma mul_mem_nsmul_of_mem {A : Finset ℤ} {x : ℤ} (hx : x ∈ A) :
    ∀ t : ℕ, (t : ℤ) * x ∈ t • A
  | 0 => by rw [Nat.cast_zero, zero_mul, zero_nsmul, Finset.mem_zero]
  | t + 1 => by
    rw [Nat.cast_succ, add_mul, one_mul, succ_nsmul]
    exact Finset.add_mem_add (mul_mem_nsmul_of_mem hx t) hx

private lemma add_mem_nsmul {A : Finset ℤ} {a b : ℤ} {p : ℕ} (ha : a ∈ p • A) :
    ∀ {q : ℕ}, b ∈ q • A → a + b ∈ (p + q) • A
  | 0, hb => by
    rw [zero_nsmul, Finset.mem_zero] at hb
    subst hb
    simpa only [add_zero, Nat.add_zero] using ha
  | q + 1, hb => by
    rw [succ_nsmul, Finset.mem_add] at hb
    obtain ⟨u, hu, v, hv, rfl⟩ := hb
    rw [← Nat.add_assoc, succ_nsmul, ← add_assoc]
    exact Finset.add_mem_add (add_mem_nsmul ha hu) hv

private lemma nsmul_subset_Icc_zero {N : Finset ℤ} {M : ℤ}
    (hN : N ⊆ Finset.Icc 0 M) : ∀ t : ℕ, t • N ⊆ Finset.Icc 0 ((t : ℤ) * M)
  | 0 => by
    intro z hz
    rw [zero_nsmul, Finset.mem_zero] at hz
    subst hz
    simp
  | t + 1 => by
    intro z hz
    rw [succ_nsmul, Finset.mem_add] at hz
    obtain ⟨u, hu, v, hv, rfl⟩ := hz
    have huI := Finset.mem_Icc.mp (nsmul_subset_Icc_zero hN t hu)
    have hvI := Finset.mem_Icc.mp (hN hv)
    rw [Nat.cast_succ, add_mul, one_mul]
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩

private lemma mem_two_nsmul_or_add_max'_mem_two_nsmul {N : Finset ℤ}
    (hN : PaperLib.Finset.IsNormalized N)
    {d : ℕ} (hd_eq : (d : ℤ) = N.max' hN.nonempty) (hdiam : d ≤ 2 * N.card - 3)
    {w : ℤ} (hw : w ∈ Finset.Icc (1 : ℤ) (d : ℤ) \ N) :
    w ∈ 2 • N ∨ w + (d : ℤ) ∈ 2 • N := by
  obtain ⟨hwI, hw_not⟩ := Finset.mem_sdiff.mp hw
  obtain ⟨hw1, hwd⟩ := Finset.mem_Icc.mp hwI
  have hd_mem : (d : ℤ) ∈ N := hd_eq ▸ Finset.max'_mem N hN.nonempty
  have hw_lt : w < (d : ℤ) := lt_of_le_of_ne hwd (fun h ↦ hw_not (h ▸ hd_mem))
  have hN_sub : N ⊆ Finset.Icc 0 (d : ℤ) := fun x hx ↦
    Finset.mem_Icc.mpr ⟨hN.nonneg hx, hd_eq ▸ Finset.le_max' N x hx⟩
  by_contra hboth
  push Not at hboth
  rcases hboth with ⟨hw2N, hwd2N⟩
  let N₁ := N.filter fun a ↦ 0 < a ∧ a < w
  let N₂ := N.filter fun a ↦ w < a ∧ a < (d : ℤ)
  let T₁ := N₁.image fun a ↦ w - a
  let T₂ := N₂.image fun a ↦ w + (d : ℤ) - a
  have hN₁_T₁ : Disjoint N₁ T₁ := Finset.disjoint_left.mpr fun z hz1 hz2 ↦ by
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hz2
    exact hw2N (two_nsmul N ▸ Finset.mem_add.mpr
      ⟨w - a, (Finset.mem_filter.mp hz1).1, a, (Finset.mem_filter.mp ha).1, by ring⟩)
  have hN₂_T₂ : Disjoint N₂ T₂ := Finset.disjoint_left.mpr fun z hz1 hz2 ↦ by
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hz2
    exact hwd2N (two_nsmul N ▸ Finset.mem_add.mpr
      ⟨w + (d : ℤ) - a, (Finset.mem_filter.mp hz1).1, a, (Finset.mem_filter.mp ha).1, by ring⟩)
  have hN₁_sub : N₁ ⊆ Finset.Icc 1 (w - 1) := fun a ha ↦ by
    have := (Finset.mem_filter.mp ha).2
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hT₁_sub : T₁ ⊆ Finset.Icc 1 (w - 1) := fun z hz ↦ by
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hz
    have := (Finset.mem_filter.mp ha).2
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hN₂_sub : N₂ ⊆ Finset.Icc (w + 1) ((d : ℤ) - 1) := fun a ha ↦ by
    have := (Finset.mem_filter.mp ha).2
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hT₂_sub : T₂ ⊆ Finset.Icc (w + 1) ((d : ℤ) - 1) := fun z hz ↦ by
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hz
    have := (Finset.mem_filter.mp ha).2
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hU_sub : (N₁ ∪ T₁) ∪ (N₂ ∪ T₂) ∪ {w} ⊆ Finset.Icc 1 ((d : ℤ) - 1) := by
    intro z hz
    rcases Finset.mem_union.mp hz with h | h
    · rcases Finset.mem_union.mp h with h1 | h2
      · rcases Finset.mem_union.mp h1 with hN1 | hT1
        · have := Finset.mem_Icc.mp (hN₁_sub hN1); exact Finset.mem_Icc.mpr ⟨this.1, by omega⟩
        · have := Finset.mem_Icc.mp (hT₁_sub hT1); exact Finset.mem_Icc.mpr ⟨this.1, by omega⟩
      · rcases Finset.mem_union.mp h2 with hN2 | hT2
        · have := Finset.mem_Icc.mp (hN₂_sub hN2); exact Finset.mem_Icc.mpr ⟨by omega, this.2⟩
        · have := Finset.mem_Icc.mp (hT₂_sub hT2); exact Finset.mem_Icc.mpr ⟨by omega, this.2⟩
    · rw [Finset.mem_singleton.mp h]
      exact Finset.mem_Icc.mpr ⟨hw1, by omega⟩
  have hd12 : Disjoint (N₁ ∪ T₁) (N₂ ∪ T₂) := Finset.disjoint_left.mpr fun z h1 h2 ↦ by
    have hz1 : z ≤ w - 1 := by
      rcases Finset.mem_union.mp h1 with hN1 | hT1
      · exact (Finset.mem_Icc.mp (hN₁_sub hN1)).2
      · exact (Finset.mem_Icc.mp (hT₁_sub hT1)).2
    have hz2 : w + 1 ≤ z := by
      rcases Finset.mem_union.mp h2 with hN2 | hT2
      · exact (Finset.mem_Icc.mp (hN₂_sub hN2)).1
      · exact (Finset.mem_Icc.mp (hT₂_sub hT2)).1
    omega
  have hdw : Disjoint ((N₁ ∪ T₁) ∪ (N₂ ∪ T₂)) {w} :=
    Finset.disjoint_singleton_right.mpr fun hm ↦ by
      rcases Finset.mem_union.mp hm with h1 | h2
      · rcases Finset.mem_union.mp h1 with hN1 | hT1
        · have := (Finset.mem_Icc.mp (hN₁_sub hN1)).2; omega
        · have := (Finset.mem_Icc.mp (hT₁_sub hT1)).2; omega
      · rcases Finset.mem_union.mp h2 with hN2 | hT2
        · have := (Finset.mem_Icc.mp (hN₂_sub hN2)).1; omega
        · have := (Finset.mem_Icc.mp (hT₂_sub hT2)).1; omega
  have hN_part : N.card = N₁.card + N₂.card + 2 := by
    have hN_split : N = (N₁ ∪ N₂) ∪ {0, (d : ℤ)} := by
      ext a
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_insert,
        Finset.mem_singleton, N₁, N₂]
      constructor
      · intro ha
        have haI := Finset.mem_Icc.mp (hN_sub ha)
        rcases eq_or_lt_of_le haI.1 with rfl | ha_pos
        · exact Or.inr (Or.inl rfl)
        · rcases eq_or_lt_of_le haI.2 with rfl | ha_lt
          · exact Or.inr (Or.inr rfl)
          · have ha_ne_w : a ≠ w := fun h ↦ hw_not (h ▸ ha)
            rcases lt_or_gt_of_ne ha_ne_w with h1 | h2
            · exact Or.inl (Or.inl ⟨ha, ha_pos, h1⟩)
            · exact Or.inl (Or.inr ⟨ha, h2, ha_lt⟩)
      · rintro ((⟨ha, _⟩ | ⟨ha, _⟩) | (rfl | rfl))
        · exact ha
        · exact ha
        · exact hN.zero_mem
        · exact hd_mem
    have hd_N12 : Disjoint N₁ N₂ := Finset.disjoint_left.mpr fun a ha1 ha2 ↦ by
      have := (Finset.mem_filter.mp ha1).2
      have := (Finset.mem_filter.mp ha2).2
      omega
    have hd_N0d : Disjoint (N₁ ∪ N₂) {0, (d : ℤ)} := Finset.disjoint_left.mpr fun a h1 h2 ↦ by
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at h1 h2
      rcases h1 with hN1 | hN2
      · have := (Finset.mem_filter.mp hN1).2
        rcases h2 with rfl | rfl <;> omega
      · have := (Finset.mem_filter.mp hN2).2
        rcases h2 with rfl | rfl <;> omega
    rw [hN_split, Finset.card_union_of_disjoint hd_N0d, Finset.card_union_of_disjoint hd_N12,
      Finset.card_pair (by omega : (0 : ℤ) ≠ d)]
  have hT₁_card : T₁.card = N₁.card := Finset.card_image_of_injective N₁ (fun _ _ h ↦ by omega)
  have hT₂_card : T₂.card = N₂.card := Finset.card_image_of_injective N₂ (fun _ _ h ↦ by omega)
  have hcard_le := Finset.card_le_card hU_sub
  rw [Finset.card_union_of_disjoint hdw, Finset.card_union_of_disjoint hd12,
    Finset.card_union_of_disjoint hN₁_T₁, Finset.card_union_of_disjoint hN₂_T₂,
    Finset.card_singleton, hT₁_card, hT₂_card, Int.card_Icc] at hcard_le
  have hN_two := hN.two_le_card
  omega

end Helpers

section DiameterBounds

/-- For `h, k ≥ 2` and a finite set `A : Finset ℤ` of cardinality `k` with
`Finset.intDiam A ≤ 2 * k - 3`, writing `r = Finset.intDiam A - (k - 1)` and
`m = h * (k - 1) + 1`, the `h`-fold sumset cardinality `(h • A).card` lies in
`[m + r * (h - 1), m + r * h]`. -/
theorem lemma1 {h k : ℕ} (hh : 2 ≤ h) (hk : 2 ≤ k) {A : Finset ℤ} (hcard : A.card = k)
    (hdiam : Finset.intDiam A ≤ 2 * k - 3) :
    h * (k - 1) + 1 + (Finset.intDiam A - (k - 1)) * (h - 1) ≤ (h • A).card ∧
      (h • A).card ≤ h * (k - 1) + 1 + (Finset.intDiam A - (k - 1)) * h := by
  obtain ⟨N, hN, hAN⟩ := PaperLib.Finset.exists_isNormalized_isAffineEquiv (A := A) (by omega)
  have hN_card : N.card = k := by rw [← hAN.card_eq, hcard]
  have hN_sum : (h • N).card = (h • A).card := hAN.symm.card_nsmul_eq h
  let d : ℕ := (N.max' hN.nonempty).toNat
  have hd_pos : 0 < d := by
    have := hN.max'_pos
    omega
  have hd_cast : (d : ℤ) = N.max' hN.nonempty := by
    have := hN.max'_pos
    omega
  have hd_eq : Finset.intDiam A = d := by
    rw [← Finset.IsAffineEquiv.intDiam_eq hAN.symm, Finset.IsNormalized.intDiam_eq_max' hN]
  have hd_ge : k - 1 ≤ d := by
    have := Finset.card_sub_one_le_intDiam N
    rw [Finset.IsNormalized.intDiam_eq_max' hN, hN_card] at this
    exact this
  have hd_mem : (d : ℤ) ∈ N := hd_cast ▸ Finset.max'_mem N hN.nonempty
  have hN_sub : N ⊆ Finset.Icc 0 (d : ℤ) := fun x hx ↦
    Finset.mem_Icc.mpr ⟨hN.nonneg hx, hd_cast ▸ Finset.le_max' N x hx⟩
  rw [← hN_sum, hd_eq]
  constructor
  · let S : Finset ℤ := (Finset.range h).biUnion fun i ↦ N.image (· + (i : ℤ) * (d : ℤ))
    let R : Finset ℤ := Finset.Icc (1 : ℤ) (d : ℤ) \ N
    let b : ℤ → ℤ := fun w ↦ if w ∈ 2 • N then w else w + (d : ℤ)
    let T : Finset ℤ :=
      (R ×ˢ Finset.range (h - 1)).image fun p ↦ b p.1 + (p.2 : ℤ) * (d : ℤ)
    have hS_sub : S ⊆ h • N := by
      intro z hz
      rw [Finset.mem_biUnion] at hz
      obtain ⟨i, hi, hz_img⟩ := hz
      rw [Finset.mem_range] at hi
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hz_img
      have ha1 : a ∈ 1 • N := by simpa only [one_nsmul] using ha
      have hid : (i : ℤ) * (d : ℤ) ∈ i • N := mul_mem_nsmul_of_mem hd_mem i
      have h0r : (0 : ℤ) ∈ (h - 1 - i) • N := zero_mem_nsmul_of_mem hN.zero_mem (h - 1 - i)
      have hsum : a + (i : ℤ) * (d : ℤ) + 0 ∈ (1 + i + (h - 1 - i)) • N :=
        add_mem_nsmul (add_mem_nsmul ha1 hid) h0r
      rw [show 1 + i + (h - 1 - i) = h by omega, add_zero] at hsum
      exact hsum
    let B : ℕ → Finset ℤ := fun i ↦ (N.erase 0).image (· + (i : ℤ) * (d : ℤ))
    have hS_eq : S = insert 0 ((Finset.range h).biUnion B) := by
      ext z
      simp only [S, B, Finset.mem_insert, Finset.mem_biUnion, Finset.mem_range,
        Finset.mem_image, Finset.mem_erase]
      constructor
      · rintro ⟨i, hi, a, ha, rfl⟩
        by_cases ha0 : a = 0
        · subst ha0
          rcases Nat.eq_zero_or_pos i with rfl | hi_pos
          · left
            simp
          · right
            refine ⟨i - 1, by omega, (d : ℤ), ⟨by omega, hd_mem⟩, ?_⟩
            have hcast : ((i - 1 : ℕ) : ℤ) + 1 = (i : ℤ) := by omega
            calc (d : ℤ) + ((i - 1 : ℕ) : ℤ) * (d : ℤ)
                = (((i - 1 : ℕ) : ℤ) + 1) * (d : ℤ) := by ring
              _ = 0 + (i : ℤ) * (d : ℤ) := by rw [hcast, zero_add]
        · exact Or.inr ⟨i, hi, a, ⟨ha0, ha⟩, rfl⟩
      · rintro (rfl | ⟨i, hi, a, ⟨_, ha⟩, rfl⟩)
        · exact ⟨0, by omega, 0, hN.zero_mem, by simp⟩
        · exact ⟨i, hi, a, ha, rfl⟩
    have h0_not : (0 : ℤ) ∉ (Finset.range h).biUnion B := by
      intro h0
      rw [Finset.mem_biUnion] at h0
      obtain ⟨i, _, hz⟩ := h0
      obtain ⟨a, ha, ha_eq⟩ := Finset.mem_image.mp hz
      have ha_ne : a ≠ 0 := (Finset.mem_erase.mp ha).1
      have ha_nn : 0 ≤ a := hN.nonneg (Finset.mem_erase.mp ha).2
      have hid : 0 ≤ (i : ℤ) * (d : ℤ) := mul_nonneg (Nat.cast_nonneg i) (Nat.cast_nonneg d)
      omega
    have hB_disj : (Finset.range h : Set ℕ).PairwiseDisjoint B := by
      intro i₁ _ i₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro z hz1 hz2
      obtain ⟨a₁, ha₁, rfl⟩ := Finset.mem_image.mp hz1
      obtain ⟨a₂, ha₂, ha_eq⟩ := Finset.mem_image.mp hz2
      have ha₁_I := Finset.mem_Icc.mp (hN_sub (Finset.mem_erase.mp ha₁).2)
      have ha₂_I := Finset.mem_Icc.mp (hN_sub (Finset.mem_erase.mp ha₂).2)
      have ha₁_pos : 1 ≤ a₁ := by have := (Finset.mem_erase.mp ha₁).1; omega
      have ha₂_pos : 1 ≤ a₂ := by have := (Finset.mem_erase.mp ha₂).1; omega
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · have hstep : ((i₁ : ℤ) + 1) * (d : ℤ) ≤ (i₂ : ℤ) * (d : ℤ) := by
          have : (i₁ + 1 : ℤ) ≤ (i₂ : ℤ) := by omega
          exact mul_le_mul_of_nonneg_right this (Nat.cast_nonneg d)
        linarith
      · have hstep : ((i₂ : ℤ) + 1) * (d : ℤ) ≤ (i₁ : ℤ) * (d : ℤ) := by
          have : (i₂ + 1 : ℤ) ≤ (i₁ : ℤ) := by omega
          exact mul_le_mul_of_nonneg_right this (Nat.cast_nonneg d)
        linarith
    have hS_card : S.card = h * (k - 1) + 1 := by
      rw [hS_eq, Finset.card_insert_of_notMem h0_not, Finset.card_biUnion hB_disj]
      have hB_card : ∀ i ∈ Finset.range h, (B i).card = k - 1 := fun i _ ↦ by
        dsimp [B]
        rw [Finset.card_image_of_injective _ (fun _ _ hxy ↦ by omega),
          Finset.card_erase_of_mem hN.zero_mem, hN_card]
      rw [Finset.sum_congr rfl hB_card, Finset.sum_const, Finset.card_range, smul_eq_mul]
    have hR_card : R.card = d - (k - 1) := by
      have hN0_sub : N.erase 0 ⊆ Finset.Icc (1 : ℤ) (d : ℤ) := fun x hx ↦ by
        have hx0 : x ≠ 0 := (Finset.mem_erase.mp hx).1
        have hxI := Finset.mem_Icc.mp (hN_sub (Finset.mem_erase.mp hx).2)
        exact Finset.mem_Icc.mpr ⟨by omega, hxI.2⟩
      have hR_eq : R = Finset.Icc (1 : ℤ) (d : ℤ) \ N.erase 0 := by
        ext x
        simp only [R, Finset.mem_sdiff, Finset.mem_Icc, Finset.mem_erase]
        exact and_congr_right fun hx ↦ not_congr ⟨fun h ↦ ⟨by omega, h⟩, fun h ↦ h.2⟩
      rw [hR_eq, Finset.card_sdiff_of_subset hN0_sub, Int.card_Icc,
        Finset.card_erase_of_mem hN.zero_mem, hN_card]
      omega
    have hpig : ∀ w ∈ R, b w ∈ 2 • N := fun w hw ↦ by
      have h2 := mem_two_nsmul_or_add_max'_mem_two_nsmul hN hd_cast (by omega) hw
      dsimp [b]
      split_ifs with hw2
      · exact hw2
      · exact h2.resolve_left hw2
    have hT_sub : T ⊆ h • N := by
      intro z hz
      obtain ⟨⟨w, t⟩, hp, rfl⟩ := Finset.mem_image.mp hz
      rw [Finset.mem_product, Finset.mem_range] at hp
      have hbw : b w ∈ 2 • N := hpig w hp.1
      have htd : (t : ℤ) * (d : ℤ) ∈ t • N := mul_mem_nsmul_of_mem hd_mem t
      have h0r : (0 : ℤ) ∈ (h - 2 - t) • N := zero_mem_nsmul_of_mem hN.zero_mem (h - 2 - t)
      have hsum : b w + (t : ℤ) * (d : ℤ) + 0 ∈ (2 + t + (h - 2 - t)) • N :=
        add_mem_nsmul (add_mem_nsmul hbw htd) h0r
      rw [show 2 + t + (h - 2 - t) = h by omega, add_zero] at hsum
      exact hsum
    have hmod_b : ∀ w ∈ R, ∀ m : ℤ, (b w + m * (d : ℤ)) % (d : ℤ) = w := by
      intro w hw m
      obtain ⟨hwI, hw_not⟩ := Finset.mem_sdiff.mp hw
      obtain ⟨hw1, hwd⟩ := Finset.mem_Icc.mp hwI
      have hw_lt : w < (d : ℤ) := lt_of_le_of_ne hwd (fun h ↦ hw_not (h ▸ hd_mem))
      dsimp [b]
      split_ifs
      · rw [Int.add_mul_emod_self_right, Int.emod_eq_of_lt (by omega) (by omega)]
      · rw [show w + (d : ℤ) + m * (d : ℤ) = w + (m + 1) * (d : ℤ) by ring,
          Int.add_mul_emod_self_right, Int.emod_eq_of_lt (by omega) (by omega)]
    have hT_card : T.card = (d - (k - 1)) * (h - 1) := by
      have hinj : Set.InjOn (fun p : ℤ × ℕ ↦ b p.1 + (p.2 : ℤ) * (d : ℤ))
          (R ×ˢ Finset.range (h - 1) : Finset (ℤ × ℕ)) := by
        rintro ⟨w₁, t₁⟩ hp₁ ⟨w₂, t₂⟩ hp₂ hEq
        rw [Finset.mem_coe, Finset.mem_product] at hp₁ hp₂
        dsimp only at hEq
        have hw_eq : w₁ = w₂ := by
          have h1 := hmod_b w₁ hp₁.1 (t₁ : ℤ)
          have h2 := hmod_b w₂ hp₂.1 (t₂ : ℤ)
          rw [hEq] at h1
          exact h1.symm.trans h2
        subst hw_eq
        have hmul : (t₁ : ℤ) * (d : ℤ) = (t₂ : ℤ) * (d : ℤ) := by linarith
        have ht_eq : (t₁ : ℤ) = (t₂ : ℤ) := mul_right_cancel₀ (by omega : (d : ℤ) ≠ 0) hmul
        exact Prod.ext rfl (Int.ofNat.inj ht_eq)
      rw [Finset.card_image_of_injOn hinj, Finset.card_product, hR_card, Finset.card_range]
    have hST_disj : Disjoint S T := Finset.disjoint_left.mpr fun z hzS hzT ↦ by
      rw [Finset.mem_biUnion] at hzS
      obtain ⟨i, _, hz_img⟩ := hzS
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hz_img
      obtain ⟨⟨w, t⟩, hp, hz_eq⟩ := Finset.mem_image.mp hzT
      rw [Finset.mem_product] at hp
      have haI := Finset.mem_Icc.mp (hN_sub ha)
      have hmodS : (a + (i : ℤ) * (d : ℤ)) % (d : ℤ) ∈ N := by
        rcases eq_or_lt_of_le haI.2 with rfl | ha_lt
        · rw [show (d : ℤ) + (i : ℤ) * (d : ℤ) = 0 + ((i : ℤ) + 1) * (d : ℤ) by ring,
            Int.add_mul_emod_self_right, Int.zero_emod]
          exact hN.zero_mem
        · rw [Int.add_mul_emod_self_right, Int.emod_eq_of_lt haI.1 ha_lt]
          exact ha
      have hmodT : (a + (i : ℤ) * (d : ℤ)) % (d : ℤ) = w := by
        rw [← hz_eq]
        exact hmod_b w hp.1 (t : ℤ)
      rw [hmodT] at hmodS
      exact (Finset.mem_sdiff.mp hp.1).2 hmodS
    have hcard_le := Finset.card_le_card (Finset.union_subset hS_sub hT_sub)
    rw [Finset.card_union_of_disjoint hST_disj, hS_card, hT_card] at hcard_le
    exact hcard_le
  · have hsub : h • N ⊆ Finset.Icc 0 ((h : ℤ) * (d : ℤ)) := nsmul_subset_Icc_zero hN_sub h
    have hle := Finset.card_le_card hsub
    rw [Int.card_Icc] at hle
    have hhd_nn : 0 ≤ (h : ℤ) * (d : ℤ) := mul_nonneg (Nat.cast_nonneg h) (Nat.cast_nonneg d)
    zify [hd_ge]
    have hle_z : ((h • N).card : ℤ) ≤ (h : ℤ) * (d : ℤ) + 1 := by omega
    linarith

/-- For `h, k ≥ 2` and a finite set `A : Finset ℤ` of cardinality `k` with
`2 * k - 3 ≤ Finset.intDiam A`, the `h`-fold sumset cardinality `(h • A).card` is at least
`2 * h * k - 3 * h - k + 3`. -/
theorem lemma2 {h k : ℕ} (hh : 2 ≤ h) (hk : 2 ≤ k) {A : Finset ℤ} (hcard : A.card = k)
    (hdiam : 2 * k - 3 ≤ Finset.intDiam A) :
    2 * h * k - 3 * h - k + 3 ≤ (h • A).card := by
  obtain ⟨N, hN, hAN⟩ := PaperLib.Finset.exists_isNormalized_isAffineEquiv (A := A) (by omega)
  have hN_card : N.card = k := by rw [← hAN.card_eq, hcard]
  have hN_diam : (N.max' hN.nonempty).natAbs = Finset.intDiam A := by
    have hmax_pos := hN.max'_pos
    have hdiam_eq := Finset.IsNormalized.intDiam_eq_max' hN
    rw [Finset.IsAffineEquiv.intDiam_eq hAN.symm] at hdiam_eq
    omega
  rw [← hAN.symm.card_nsmul_eq h]
  induction h, hh using Nat.le_induction with
  | base =>
    have hlev := PaperLib.Finset.lev_sumset_lower_bound hN (h := 2) le_rfl
    rw [show 2 - 1 = 1 by rfl, one_nsmul, hN_card, hN_diam] at hlev
    have hmin : 2 * k - 3 ≤ min (Finset.intDiam A) (2 * (k - 2) + 1) := by
      refine le_min hdiam ?_
      omega
    omega
  | succ m hm ih =>
    have hlev := PaperLib.Finset.lev_sumset_lower_bound hN (h := m + 1) (by omega)
    rw [Nat.add_sub_cancel, hN_card, hN_diam] at hlev
    have hmin : 2 * k - 3 ≤ min (Finset.intDiam A) ((m + 1) * (k - 2) + 1) := by
      refine le_min hdiam ?_
      have h2m : 2 * (k - 2) ≤ (m + 1) * (k - 2) := Nat.mul_le_mul_right _ (by omega)
      omega
    have hsub1 : 3 * m + k ≤ 2 * m * k := by nlinarith
    have hsub2 : 3 * (m + 1) + k ≤ 2 * (m + 1) * k := by nlinarith
    rw [Nat.sub_sub] at ih ⊢
    zify [show 3 ≤ 2 * k by omega, hsub1, hsub2] at ih ⊢
    have hstep : ((m • N).card : ℤ) + (2 * (k : ℤ) - 3) ≤ (((m + 1) • N).card : ℤ) := by
      zify [show 3 ≤ 2 * k by omega] at hmin
      have hlev_z : ((m • N).card : ℤ) +
          ((min (Finset.intDiam A) ((m + 1) * (k - 2) + 1) : ℕ) : ℤ) ≤
          (((m + 1) • N).card : ℤ) := Int.ofNat_le.mpr hlev
      linarith
    linarith

/-- For all `h : ℕ+` and `k : ℕ`, the missing-block set `Finset.rajagopalMissingSet h k` is
disjoint from `Finset.sumsetSizeSet ℤ h k`. -/
theorem mainthm (h : ℕ+) (k : ℕ) :
    Disjoint (Finset.rajagopalMissingSet h k : Set ℕ) (Finset.sumsetSizeSet ℤ h k) := by
  rw [Set.disjoint_left]
  intro t ht_miss ht_sum
  rw [Finset.mem_coe] at ht_miss
  have ht_miss' := ht_miss
  rw [Finset.mem_rajagopalMissingSet_iff] at ht_miss
  obtain ⟨ℓ, hℓ, hlo, hhi⟩ := ht_miss
  have hh3 : 3 ≤ (h : ℕ) := by omega
  have hk3 : 3 ≤ k := by omega
  rw [Finset.mem_sumsetSizeSet_iff] at ht_sum
  obtain ⟨A, hcard, hsum⟩ := ht_sum
  rw [Finset.pnatSumset_eq_nsmul] at hsum
  by_cases hdiam : 2 * k - 3 ≤ Finset.intDiam A
  · have h2 := lemma2 (by omega : 2 ≤ (h : ℕ)) (by omega : 2 ≤ k) hcard hdiam
    have hb := (mem_rajagopalMissingSet_bounds ht_miss').2
    omega
  · have h1 := lemma1 (by omega : 2 ≤ (h : ℕ)) (by omega : 2 ≤ k) hcard (by omega)
    let r : ℕ := Finset.intDiam A - (k - 1)
    have hup : t ≤ (h : ℕ) * (k - 1) + 1 + r * (h : ℕ) := hsum ▸ h1.2
    have hlt_mul : ℓ * (h : ℕ) < r * (h : ℕ) := by omega
    have hlr : ℓ + 1 ≤ r := Nat.lt_of_mul_lt_mul_right hlt_mul
    have hmul : (ℓ + 1) * ((h : ℕ) - 1) ≤ r * ((h : ℕ) - 1) := Nat.mul_le_mul_right _ hlr
    have hdn : (h : ℕ) * (k - 1) + 1 + r * ((h : ℕ) - 1) ≤ t := hsum ▸ h1.1
    have h1h : 1 ≤ (h : ℕ) := by omega
    have h2h : 2 ≤ (h : ℕ) := by omega
    have hℓh : ℓ ≤ (h : ℕ) - 2 := by omega
    zify [h1h, h2h, hℓh] at hlo hhi hdn hmul ⊢
    nlinarith

end DiameterBounds

end Papers.arxiv_2510_23022
