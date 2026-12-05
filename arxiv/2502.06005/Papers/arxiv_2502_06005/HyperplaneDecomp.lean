module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oliver Dawson, Oleg Shuvaev, José Felipe
   Voloch, "Greedy capsets", arXiv:2502.06005, https://arxiv.org/abs/2502.06005v1. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_06005.Defs

import Mathlib.Data.Fintype.Card
import Mathlib.LinearAlgebra.AffineSpace.Restrict
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Complement Line Counting and Parallel Hyperplane Interleaving

Supporting lemmas for the proof of Theorem `\label{thm:main}` in Dawson–Shuvaev–Voloch
(*Greedy capsets*, `arXiv:2502.06005`):

1. **Complement line counting and line-closed obstruction**: exact line-count identity
   `lineCountIn_compl_add_image_card`, lower bound `le_lineCountIn_compl`, and strict line-count
   advantage `exists_gt_lineCountIn_of_subset_hyperplane` on a partially removed hyperplane using
   `AffineSubspace.eq_of_subset_of_affineSpan_le_of_isLineClosed`.
2. **Parallel hyperplane decomposition**: `isGreedyCapsetFrom_union_iff`, showing that on a union
   `S₀ ⊆ H₁ ∪ H₂` of two parallel hyperplanes disjoint from `H₀`, a greedy construction from `S₀`
   to `C` decomposes into independent greedy constructions inside `H₁` and `H₂`.

## Main declarations

* `Papers.arxiv_2502_06005.lineCountIn_compl_add_image_card`
* `Papers.arxiv_2502_06005.le_lineCountIn_compl`
* `Papers.arxiv_2502_06005.exists_gt_lineCountIn_of_subset_hyperplane`
* `Papers.arxiv_2502_06005.isGreedyCapsetFrom_union_iff`

## Source correspondence

Corresponds to the two key intermediate steps in the proof of Theorem `\label{thm:main}` in
Section 3 of `arXiv:2502.06005v1`.

## Formalization Notes

None.
-/

public section

open AffineSubspace
open PaperLib.AffineSubspace hiding IsHyperplane
open scoped Affine

namespace Papers.arxiv_2502_06005

/-! ### 1. Complement Line Counting and Line-Closed Obstruction -/

section ComplementCounting

variable {V P : Type*} [AddCommGroup V] [Module (ZMod 3) V] [AddTorsor V P]

private lemma linesThrough_sdiff_linesThroughIn_compl [Finite P] (R : Finset P) {p : P}
    (hp : p ∉ R) :
    (by classical exact (linesThrough (ZMod 3) p) \ linesThroughIn (R : Set P)ᶜ p) =
      by classical exact R.image fun q ↦ line[ZMod 3, p, q] := by
  classical
  ext L
  simp only [Finset.mem_sdiff, mem_linesThrough_iff, mem_linesThroughIn_iff, Finset.mem_image]
  constructor
  · rintro ⟨⟨hL, hpL⟩, hnot⟩
    have hnot' : ¬ (L : Set P) ⊆ (R : Set P)ᶜ := fun hsub ↦ hnot ⟨hL, hpL, hsub⟩
    rw [Set.not_subset] at hnot'
    obtain ⟨q, hqL, hqnot⟩ := hnot'
    have hqR : q ∈ R := by simpa using hqnot
    have hqp : q ≠ p := fun heq ↦ hp (heq ▸ hqR)
    exact ⟨q, hqR, hL.eq_affineSpan_pair hpL hqL (Ne.symm hqp)⟩
  · rintro ⟨q, hqR, rfl⟩
    have hpq : p ≠ q := fun heq ↦ hp (heq ▸ hqR)
    refine ⟨⟨isLine_affineSpan_pair hpq, left_mem_affineSpan_pair (ZMod 3) p q⟩,
      fun ⟨_, _, hsub⟩ ↦ ?_⟩
    have hqc : q ∈ (R : Set P)ᶜ := hsub (right_mem_affineSpan_pair (ZMod 3) p q)
    exact hqc hqR

/-- Exact line-count identity for the complement of a finite subset `R`: the number of lines
through `p ∉ R` contained in `Rᶜ` plus the number of distinct lines `line[ZMod 3, p, q]` (`q ∈ R`)
equals `(3 ^ Module.finrank (ZMod 3) V - 1) / 2`. -/
theorem lineCountIn_compl_add_image_card [FiniteDimensional (ZMod 3) V] [Finite P]
    (R : Finset P) {p : P} (hp : p ∉ R) :
    lineCountIn (R : Set P)ᶜ p + (by classical exact (R.image fun q ↦ line[ZMod 3, p, q]).card) =
      (3 ^ Module.finrank (ZMod 3) V - 1) / 2 := by
  classical
  have hsub : linesThroughIn (R : Set P)ᶜ p ⊆ linesThrough (ZMod 3) p := by
    intro L hL
    rcases mem_linesThroughIn_iff.mp hL with ⟨hL', hpL, _⟩
    exact mem_linesThrough_iff.mpr ⟨hL', hpL⟩
  have hpart := Finset.card_sdiff_add_card_eq_card hsub
  rw [linesThrough_sdiff_linesThroughIn_compl R hp, ← lineCountIn_def,
    card_linesThrough_zmod_three p, Nat.add_comm] at hpart
  exact hpart

/-- For any finite subset `R` and `p ∉ R`, at least `(3 ^ finrank - 1) / 2 - R.card` lines
through `p` lie inside `Rᶜ`. -/
theorem le_lineCountIn_compl [FiniteDimensional (ZMod 3) V] [Finite P]
    (R : Finset P) {p : P} (hp : p ∉ R) :
    (3 ^ Module.finrank (ZMod 3) V - 1) / 2 - R.card ≤ lineCountIn (R : Set P)ᶜ p := by
  classical
  have hadd := lineCountIn_compl_add_image_card R hp
  have himg : (R.image fun q ↦ line[ZMod 3, p, q]).card ≤ R.card := Finset.card_image_le
  omega

private lemma lineCountIn_compl_lt_of_not_injOn [FiniteDimensional (ZMod 3) V] [Finite P]
    (R : Finset P) (hR : R.card ≤ (3 ^ Module.finrank (ZMod 3) V - 1) / 2) {p : P} (hp : p ∉ R)
    (hnotInj : ¬ Set.InjOn (fun q : P ↦ line[ZMod 3, p, q]) (R : Set P)) :
    (3 ^ Module.finrank (ZMod 3) V - 1) / 2 - R.card < lineCountIn (R : Set P)ᶜ p := by
  classical
  have hadd := lineCountIn_compl_add_image_card R hp
  have himg : (R.image fun q ↦ line[ZMod 3, p, q]).card < R.card :=
    lt_of_le_of_ne Finset.card_image_le (Finset.card_image_iff.not.mpr hnotInj)
  omega

/-- If `R` is a proper subset of a hyperplane `H₀` that already affinely spans `H₀`, then some
remaining point `p ∈ Rᶜ ∩ H₀` has strictly more than `(3 ^ finrank - 1) / 2 - R.card` lines
contained in `Rᶜ`. -/
theorem exists_gt_lineCountIn_of_subset_hyperplane [FiniteDimensional (ZMod 3) V] [Finite P]
    {H₀ : AffineSubspace (ZMod 3) P} (hH₀ : H₀.IsHyperplane) (R : Finset P)
    (hRH₀ : (R : Set P) ⊆ H₀) (hspan : H₀ ≤ affineSpan (ZMod 3) (R : Set P))
    {p₀ : P} (hp₀H₀ : p₀ ∈ H₀) (hp₀R : p₀ ∉ R) :
    ∃ p ∈ (R : Set P)ᶜ ∩ H₀,
      (3 ^ Module.finrank (ZMod 3) V - 1) / 2 - R.card < lineCountIn (R : Set P)ᶜ p := by
  classical
  let instP : Fintype P := Fintype.ofFinite P
  have hR_le : R.card ≤ (3 ^ Module.finrank (ZMod 3) V - 1) / 2 := by
    let H₀fin : Finset P := Finset.univ.filter fun x : P ↦ x ∈ H₀
    have hss : R ⊂ H₀fin := by
      refine Finset.ssubset_iff_of_subset (fun x hx ↦ ?_) |>.mpr ⟨p₀, ?_, hp₀R⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ x, hRH₀ hx⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ p₀, hp₀H₀⟩
    have hlt : R.card < H₀fin.card := Finset.card_lt_card hss
    have : Nonempty H₀ := hH₀.nonempty.to_subtype
    let instH₀ : Fintype H₀ := Fintype.ofFinite H₀
    have : FiniteDimensional (ZMod 3) H₀.direction :=
      Submodule.finiteDimensional_of_le (le_top : H₀.direction ≤ ⊤)
    obtain ⟨_, hfin⟩ := (isHyperplane_iff_finrank_direction_add_one_eq H₀).mp hH₀
    have hnat : Nat.card H₀ = 3 ^ Module.finrank (ZMod 3) H₀.direction := by
      rw [natCard_eq_pow_finrank_direction hH₀.nonempty, Nat.card_zmod]
    have hbij : H₀fin.card = Fintype.card H₀ := by
      refine Finset.card_bij (fun x hx ↦ ⟨x, (Finset.mem_filter.mp hx).2⟩) ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro _ _ _ _ h; exact congrArg Subtype.val h
      · rintro ⟨x, hx⟩ _; exact ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩, rfl⟩
    have hcardH₀ : H₀fin.card = 3 ^ Module.finrank (ZMod 3) H₀.direction := by
      rw [hbij, ← Nat.card_eq_fintype_card, hnat]
    have hpow_pos : 1 ≤ 3 ^ Module.finrank (ZMod 3) H₀.direction :=
      Nat.one_le_pow _ 3 (by decide)
    have hpow_V : 3 ^ Module.finrank (ZMod 3) V = 3 * 3 ^ Module.finrank (ZMod 3) H₀.direction := by
      rw [← hfin, pow_succ']
    omega
  by_contra hnone
  push Not at hnone
  have hinj : ∀ p ∈ H₀, p ∉ R → Set.InjOn (fun q : P ↦ line[ZMod 3, p, q]) (R : Set P) := by
    intro p hpH₀ hpR
    by_contra hnotInj
    have hlt := lineCountIn_compl_lt_of_not_injOn R hR_le hpR hnotInj
    have hle := hnone p ⟨hpR, hpH₀⟩
    omega
  have hclosed : IsLineClosed (ZMod 3) (R : Set P) := by
    rw [isLineClosed_iff]
    intro q₁ q₂ hq₁ hq₂ x hx
    rcases eq_or_ne q₁ q₂ with rfl | hne
    · rcases (mem_affineSpan_pair_zmod_three_iff q₁ q₁ x).mp hx with rfl | rfl | rfl
      · exact hq₁
      · exact hq₁
      · simpa using hq₁
    · rcases (mem_affineSpan_pair_zmod_three_iff q₁ q₂ x).mp hx with rfl | rfl | rfl
      · exact hq₁
      · exact hq₂
      · set r : P := (-1 : ZMod 3) • (q₂ -ᵥ q₁) +ᵥ q₁
        have hL : (line[ZMod 3, q₁, q₂]).IsLine := isLine_affineSpan_pair hne
        have hrL : r ∈ line[ZMod 3, q₁, q₂] :=
          (mem_affineSpan_pair_zmod_three_iff q₁ q₂ r).mpr (Or.inr (Or.inr rfl))
        have hr1 : r ≠ q₁ := by
          intro heq
          have hv : (-1 : ZMod 3) • (q₂ -ᵥ q₁) = 0 := by
            have h := congrArg (· -ᵥ q₁) heq
            simpa [r] using h
          exact hne (vsub_eq_zero_iff_eq.mp ((smul_eq_zero.mp hv).resolve_left (by decide))).symm
        have hr2 : r ≠ q₂ := by
          intro heq
          have hsub : (-1 : ZMod 3) • (q₂ -ᵥ q₁) = q₂ -ᵥ q₁ := by
            have h := congrArg (· -ᵥ q₁) heq
            simpa [r] using h
          have hv : (1 : ZMod 3) • (q₂ -ᵥ q₁) = 0 := by
            have h1 : ((-1 : ZMod 3) - 1) = (1 : ZMod 3) := by decide
            rw [← h1, sub_smul, one_smul, hsub, sub_self]
          exact hne (vsub_eq_zero_iff_eq.mp (by simpa using hv)).symm
        have hrH₀ : r ∈ H₀ := (affineSpan_le.mpr (Set.pair_subset (hRH₀ hq₁) (hRH₀ hq₂))) hrL
        by_contra hrR
        have heqLine : line[ZMod 3, r, q₁] = line[ZMod 3, r, q₂] := by
          have h1 := hL.eq_affineSpan_pair hrL (left_mem_affineSpan_pair (ZMod 3) q₁ q₂) hr1
          have h2 := hL.eq_affineSpan_pair hrL (right_mem_affineSpan_pair (ZMod 3) q₁ q₂) hr2
          exact h1.trans h2.symm
        exact hne (hinj r hrH₀ hrR hq₁ hq₂ heqLine)
  have hEq : (R : Set P) = (H₀ : Set P) :=
    eq_of_subset_of_affineSpan_le_of_isLineClosed hRH₀ hspan hclosed
  have hp₀R_mem : p₀ ∈ (R : Set P) := hEq ▸ hp₀H₀
  exact hp₀R hp₀R_mem

end ComplementCounting

/-! ### 2. Hyperplane Decomposition of Greedy Constructions -/

section HyperplaneDecomposition

variable {V P : Type*} [AddCommGroup V] [Module (ZMod 3) V] [AddTorsor V P]

private lemma subset_union_line_iff {H₀ H₁ H₂ : AffineSubspace (ZMod 3) P}
    (hH₀ : H₀.IsHyperplane) (hH₁ : H₁.IsHyperplane) (hH₂ : H₂.IsHyperplane)
    (h01 : H₀ ∥ H₁) (h02 : H₀ ∥ H₂) (hne01 : H₀ ≠ H₁) (hne02 : H₀ ≠ H₂) (hne12 : H₁ ≠ H₂)
    {S : Set P} (hS : S ⊆ (H₁ : Set P) ∪ H₂) {L : AffineSubspace (ZMod 3) P} (hL : L.IsLine) :
    (L : Set P) ⊆ S ↔ (L ≤ H₁ ∧ (L : Set P) ⊆ S) ∨ (L ≤ H₂ ∧ (L : Set P) ⊆ S) := by
  refine ⟨fun hLS ↦ ?_, fun h ↦ h.elim (fun h1 ↦ h1.2) (fun h2 ↦ h2.2)⟩
  obtain ⟨hd01, hd02, _, _⟩ :=
    parallel_hyperplane_trichotomy hH₀ hH₁ hH₂ h01 h02 hne01 hne02 hne12
  rcases line_hyperplane_trichotomy hH₀ hH₁ hH₂ h01 h02 hne01 hne02 hne12 hL with
    (h0 | h1 | h2) | ⟨⟨x, ⟨hxL, hx0⟩, _⟩, _, _⟩
  · exfalso
    obtain ⟨p, hpL⟩ := hL.nonempty
    rcases hS (hLS hpL) with hp1 | hp2
    · exact Set.disjoint_left.mp hd01 (h0 hpL) hp1
    · exact Set.disjoint_left.mp hd02 (h0 hpL) hp2
  · exact Or.inl ⟨h1, hLS⟩
  · exact Or.inr ⟨h2, hLS⟩
  · exfalso
    rcases hS (hLS hxL) with hx1 | hx2
    · exact Set.disjoint_left.mp hd01 hx0 hx1
    · exact Set.disjoint_left.mp hd02 hx0 hx2

private lemma lineCountIn_union_eq_left [Finite P] {H₀ H₁ H₂ : AffineSubspace (ZMod 3) P}
    (hH₀ : H₀.IsHyperplane) (hH₁ : H₁.IsHyperplane) (hH₂ : H₂.IsHyperplane)
    (h01 : H₀ ∥ H₁) (h02 : H₀ ∥ H₂) (hne01 : H₀ ≠ H₁) (hne02 : H₀ ≠ H₂) (hne12 : H₁ ≠ H₂)
    {S : Set P} (hS : S ⊆ (H₁ : Set P) ∪ H₂) :
    let _ : Nonempty H₁ := hH₁.nonempty.to_subtype
    ∀ p : H₁, lineCountIn S (p : P) = lineCountIn (Subtype.val ⁻¹' S : Set H₁) p := by
  classical
  dsimp only
  let _ : Nonempty H₁ := hH₁.nonempty.to_subtype
  intro p
  obtain ⟨_, _, hd12, _⟩ :=
    parallel_hyperplane_trichotomy hH₀ hH₁ hH₂ h01 h02 hne01 hne02 hne12
  simp only [lineCountIn_def]
  refine Finset.card_bij
    (fun (L : AffineSubspace (ZMod 3) P) _ ↦ L.comap H₁.subtype) ?_ ?_ ?_
  · intro L hL
    rcases mem_linesThroughIn_iff.mp hL with ⟨hL, hpL, hLS⟩
    have hLH₁ : L ≤ H₁ := by
      rcases (subset_union_line_iff hH₀ hH₁ hH₂ h01 h02 hne01 hne02 hne12 hS hL).mp hLS with
        ⟨h1, _⟩ | ⟨h2, _⟩
      · exact h1
      · exact absurd (h2 hpL) (Set.disjoint_left.mp hd12 p.2)
    have hEq : (L.comap H₁.subtype).map H₁.subtype = L := by
      ext x
      simp only [mem_map, mem_comap, subtype_apply, Subtype.exists, exists_and_right,
        exists_eq_right]
      exact ⟨fun ⟨_, hx⟩ ↦ hx, fun hx ↦ ⟨hLH₁ hx, hx⟩⟩
    refine mem_linesThroughIn_iff.mpr
      ⟨(isLine_subtype_iff (L.comap H₁.subtype)).mpr (by rw [hEq]; exact hL), hpL, fun y hy ↦ ?_⟩
    exact hLS hy
  · intro L₁ hL₁ L₂ hL₂ h
    rcases mem_linesThroughIn_iff.mp hL₁ with ⟨hL₁, hpL₁, hL₁S⟩
    rcases mem_linesThroughIn_iff.mp hL₂ with ⟨hL₂, hpL₂, hL₂S⟩
    have h1H : L₁ ≤ H₁ := by
      rcases (subset_union_line_iff hH₀ hH₁ hH₂ h01 h02 hne01 hne02 hne12 hS hL₁).mp hL₁S with
        ⟨h1, _⟩ | ⟨h2, _⟩
      · exact h1
      · exact absurd (h2 hpL₁) (Set.disjoint_left.mp hd12 p.2)
    have h2H : L₂ ≤ H₁ := by
      rcases (subset_union_line_iff hH₀ hH₁ hH₂ h01 h02 hne01 hne02 hne12 hS hL₂).mp hL₂S with
        ⟨h1, _⟩ | ⟨h2, _⟩
      · exact h1
      · exact absurd (h2 hpL₂) (Set.disjoint_left.mp hd12 p.2)
    ext x
    refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
    · have hmem : (⟨x, h1H hx⟩ : H₁) ∈ L₁.comap H₁.subtype := hx
      rw [h] at hmem
      exact hmem
    · have hmem : (⟨x, h2H hx⟩ : H₁) ∈ L₂.comap H₁.subtype := hx
      rw [← h] at hmem
      exact hmem
  · intro L hL
    rcases mem_linesThroughIn_iff.mp hL with ⟨hL, hpL, hLS⟩
    refine ⟨L.map H₁.subtype, mem_linesThroughIn_iff.mpr
      ⟨(isLine_subtype_iff L).mp hL, mem_map.mpr ⟨p, hpL, rfl⟩, ?_⟩, ?_⟩
    · rintro _ ⟨y, hyL, rfl⟩
      exact hLS hyL
    · ext y
      simp

private lemma lineCountIn_union_eq_right [Finite P] {H₀ H₁ H₂ : AffineSubspace (ZMod 3) P}
    (hH₀ : H₀.IsHyperplane) (hH₁ : H₁.IsHyperplane) (hH₂ : H₂.IsHyperplane)
    (h01 : H₀ ∥ H₁) (h02 : H₀ ∥ H₂) (hne01 : H₀ ≠ H₁) (hne02 : H₀ ≠ H₂) (hne12 : H₁ ≠ H₂)
    {S : Set P} (hS : S ⊆ (H₁ : Set P) ∪ H₂) :
    let _ : Nonempty H₂ := hH₂.nonempty.to_subtype
    ∀ p : H₂, lineCountIn S (p : P) = lineCountIn (Subtype.val ⁻¹' S : Set H₂) p := by
  have hS' : S ⊆ (H₂ : Set P) ∪ H₁ := fun _ hx ↦ (hS hx).symm
  exact lineCountIn_union_eq_left hH₀ hH₂ hH₁ h02 h01 hne02 hne01 hne12.symm hS'

private lemma isCapset_union_iff [Finite P] {H₀ H₁ H₂ : AffineSubspace (ZMod 3) P}
    (hH₀ : H₀.IsHyperplane) (hH₁ : H₁.IsHyperplane) (hH₂ : H₂.IsHyperplane)
    (h01 : H₀ ∥ H₁) (h02 : H₀ ∥ H₂) (hne01 : H₀ ≠ H₁) (hne02 : H₀ ≠ H₂) (hne12 : H₁ ≠ H₂)
    {S : Set P} (hS : S ⊆ (H₁ : Set P) ∪ H₂) :
    let _ : Nonempty H₁ := hH₁.nonempty.to_subtype
    let _ : Nonempty H₂ := hH₂.nonempty.to_subtype
    IsCapset S ↔
      IsCapset (Subtype.val ⁻¹' S : Set H₁) ∧ IsCapset (Subtype.val ⁻¹' S : Set H₂) := by
  let _ : Nonempty H₁ := hH₁.nonempty.to_subtype
  let _ : Nonempty H₂ := hH₂.nonempty.to_subtype
  simp_rw [isCapset_iff_forall_lineCountIn_eq_zero]
  have hL := lineCountIn_union_eq_left hH₀ hH₁ hH₂ h01 h02 hne01 hne02 hne12 hS
  have hR := lineCountIn_union_eq_right hH₀ hH₁ hH₂ h01 h02 hne01 hne02 hne12 hS
  refine ⟨fun h ↦ ⟨fun p hp ↦ (hL p) ▸ h p hp, fun p hp ↦ (hR p) ▸ h p hp⟩,
    fun ⟨h1, h2⟩ p hp ↦ ?_⟩
  rcases hS hp with hp1 | hp2
  · exact (hL ⟨p, hp1⟩).trans (h1 ⟨p, hp1⟩ hp)
  · exact (hR ⟨p, hp2⟩).trans (h2 ⟨p, hp2⟩ hp)

/-- On any subset `S₀ ⊆ H₁ ∪ H₂` of the two parallel hyperplanes opposite `H₀`, a greedy
construction from `S₀` to `C` holds if and only if its preimages in `H₁` and `H₂` are greedy
constructions. -/
theorem isGreedyCapsetFrom_union_iff [Finite P] {H₀ H₁ H₂ : AffineSubspace (ZMod 3) P}
    (hH₀ : H₀.IsHyperplane) (hH₁ : H₁.IsHyperplane) (hH₂ : H₂.IsHyperplane)
    (h01 : H₀ ∥ H₁) (h02 : H₀ ∥ H₂) (hne01 : H₀ ≠ H₁) (hne02 : H₀ ≠ H₂) (hne12 : H₁ ≠ H₂)
    {S₀ C : Set P} (hS₀ : S₀ ⊆ (H₁ : Set P) ∪ H₂) (hC : C ⊆ (H₁ : Set P) ∪ H₂) :
    let _ : Nonempty H₁ := hH₁.nonempty.to_subtype
    let _ : Nonempty H₂ := hH₂.nonempty.to_subtype
    IsGreedyCapsetFrom S₀ C ↔
      IsGreedyCapsetFrom (Subtype.val ⁻¹' S₀ : Set H₁) (Subtype.val ⁻¹' C : Set H₁) ∧
      IsGreedyCapsetFrom (Subtype.val ⁻¹' S₀ : Set H₂) (Subtype.val ⁻¹' C : Set H₂) := by
  let _ : Nonempty H₁ := hH₁.nonempty.to_subtype
  let _ : Nonempty H₂ := hH₂.nonempty.to_subtype
  obtain ⟨_, _, hd12, _⟩ :=
    parallel_hyperplane_trichotomy hH₀ hH₁ hH₂ h01 h02 hne01 hne02 hne12
  refine ⟨fun h ↦ ?_, fun ⟨hG1, hG2⟩ ↦ ?_⟩
  · induction h with
    | @stop S hS =>
      rcases (isCapset_union_iff hH₀ hH₁ hH₂ h01 h02 hne01 hne02 hne12 hS₀).mp hS with ⟨h1, h2⟩
      exact ⟨IsGreedyCapsetFrom.stop h1, IsGreedyCapsetFrom.stop h2⟩
    | @step S S' C hstep hrest ih =>
      obtain ⟨p, hpS, hpos, hmax, rfl⟩ := isGreedyStep_iff.mp hstep
      have hS' : S \ {p} ⊆ (H₁ : Set P) ∪ H₂ := Set.sdiff_subset.trans hS₀
      rcases ih hS' hC with ⟨ih1, ih2⟩
      have hL := lineCountIn_union_eq_left hH₀ hH₁ hH₂ h01 h02 hne01 hne02 hne12 hS₀
      have hR := lineCountIn_union_eq_right hH₀ hH₁ hH₂ h01 h02 hne01 hne02 hne12 hS₀
      rcases hS₀ hpS with hp1 | hp2
      · have hpre1 : (Subtype.val ⁻¹' (S \ {p}) : Set H₁) =
            (Subtype.val ⁻¹' S : Set H₁) \ {⟨p, hp1⟩} := by
          ext x
          simp [Subtype.ext_iff]
        have hpre2 : (Subtype.val ⁻¹' (S \ {p}) : Set H₂) = (Subtype.val ⁻¹' S : Set H₂) := by
          ext x
          simp only [Set.preimage_sdiff, Set.mem_sdiff, Set.mem_preimage, Set.mem_singleton_iff,
            and_iff_left_iff_imp]
          intro _ heq
          exact Set.disjoint_left.mp hd12 hp1 (heq ▸ x.2)
        have hstep1 : IsGreedyStep (Subtype.val ⁻¹' S : Set H₁)
            (Subtype.val ⁻¹' (S \ {p}) : Set H₁) := by
          refine isGreedyStep_iff.mpr ⟨⟨p, hp1⟩, hpS, (hL ⟨p, hp1⟩) ▸ hpos, fun q hq ↦ ?_, hpre1⟩
          rw [← hL q, ← hL ⟨p, hp1⟩]
          exact hmax q hq
        rw [hpre2] at ih2
        exact ⟨IsGreedyCapsetFrom.step hstep1 ih1, ih2⟩
      · have hpre2 : (Subtype.val ⁻¹' (S \ {p}) : Set H₂) =
            (Subtype.val ⁻¹' S : Set H₂) \ {⟨p, hp2⟩} := by
          ext x
          simp [Subtype.ext_iff]
        have hpre1 : (Subtype.val ⁻¹' (S \ {p}) : Set H₁) = (Subtype.val ⁻¹' S : Set H₁) := by
          ext x
          simp only [Set.preimage_sdiff, Set.mem_sdiff, Set.mem_preimage, Set.mem_singleton_iff,
            and_iff_left_iff_imp]
          intro _ heq
          exact Set.disjoint_left.mp hd12 (heq ▸ x.2) hp2
        have hstep2 : IsGreedyStep (Subtype.val ⁻¹' S : Set H₂)
            (Subtype.val ⁻¹' (S \ {p}) : Set H₂) := by
          refine isGreedyStep_iff.mpr ⟨⟨p, hp2⟩, hpS, (hR ⟨p, hp2⟩) ▸ hpos, fun q hq ↦ ?_, hpre2⟩
          rw [← hR q, ← hR ⟨p, hp2⟩]
          exact hmax q hq
        rw [hpre1] at ih1
        exact ⟨ih1, IsGreedyCapsetFrom.step hstep2 ih2⟩
  · obtain ⟨a, A, hA0, hAsteps, hAa, hDa⟩ := isGreedyCapsetFrom_iff_exists_seq.mp hG1
    obtain ⟨b, B, hB0, hBsteps, hBb, hDb⟩ := isGreedyCapsetFrom_iff_exists_seq.mp hG2
    have hCcap : IsCapset C :=
      (isCapset_union_iff hH₀ hH₁ hH₂ h01 h02 hne01 hne02 hne12 hC).mpr ⟨hAa ▸ hDa, hBb ▸ hDb⟩
    let S_uv : ℕ → ℕ → Set P := fun u v ↦ (Subtype.val '' A u) ∪ (Subtype.val '' B v)
    have hS_uv_sub : ∀ u v, S_uv u v ⊆ (H₁ : Set P) ∪ H₂ := by
      intro u v x hx
      rcases hx with ⟨y, _, rfl⟩ | ⟨y, _, rfl⟩
      · exact Or.inl y.2
      · exact Or.inr y.2
    have hpre_left : ∀ u v, (Subtype.val ⁻¹' S_uv u v : Set H₁) = A u := by
      intro u v
      ext x
      simp only [S_uv, Set.mem_preimage, Set.mem_union, Set.mem_image, Subtype.exists,
        exists_and_right, exists_eq_right]
      refine ⟨fun h ↦ h.elim (fun ⟨_, hx⟩ ↦ hx) (fun ⟨hx2, _⟩ ↦
        absurd x.2 (Set.disjoint_right.mp hd12 hx2)), fun hx ↦ Or.inl ⟨x.2, hx⟩⟩
    have hpre_right : ∀ u v, (Subtype.val ⁻¹' S_uv u v : Set H₂) = B v := by
      intro u v
      ext x
      simp only [S_uv, Set.mem_preimage, Set.mem_union, Set.mem_image, Subtype.exists,
        exists_and_right, exists_eq_right]
      refine ⟨fun h ↦ h.elim (fun ⟨hx1, _⟩ ↦
        absurd x.2 (Set.disjoint_left.mp hd12 hx1)) (fun ⟨_, hx⟩ ↦ hx), fun hx ↦ Or.inr ⟨x.2, hx⟩⟩
    have hinterleave : ∀ (m u v : ℕ), u ≤ a → v ≤ b → (a - u) + (b - v) = m →
        IsGreedyCapsetFrom (S_uv u v) C := by
      intro m
      induction m with
      | zero =>
        intro u v hua hvb hm
        have hua' : u = a := by omega
        have hvb' : v = b := by omega
        rcases hua' with rfl
        rcases hvb' with rfl
        have hEqC : S_uv u v = C := by
          dsimp only [S_uv]
          rw [hAa, hBb]
          ext x
          simp only [Set.mem_union, Set.mem_image, Set.mem_preimage, Subtype.exists,
            exists_and_right, exists_eq_right]
          exact ⟨fun h ↦ h.elim (fun h1 ↦ h1.2) (fun h2 ↦ h2.2),
            fun hx ↦ (hC hx).elim (fun h1 ↦ Or.inl ⟨h1, hx⟩) (fun h2 ↦ Or.inr ⟨h2, hx⟩)⟩
        rw [hEqC]
        exact IsGreedyCapsetFrom.stop hCcap
      | succ m' ih =>
        intro u v hua hvb hm
        have hstep_left : ∀ (hu : u < a) (p₁ : H₁) (hp₁A : p₁ ∈ A u)
            (hpos₁ : 0 < lineCountIn (A u) p₁)
            (hmax₁ : ∀ q ∈ A u, lineCountIn (A u) q ≤ lineCountIn (A u) p₁)
            (hdiff₁ : A (u + 1) = A u \ {p₁})
            (hcond : v = b ∨ ∃ p₂ ∈ B v,
              (∀ q ∈ B v, lineCountIn (B v) q ≤ lineCountIn (B v) p₂) ∧
              lineCountIn (B v) p₂ ≤ lineCountIn (A u) p₁),
            IsGreedyCapsetFrom (S_uv u v) C := by
          intro hu p₁ hp₁A hpos₁ hmax₁ hdiff₁ hcond
          have hL := lineCountIn_union_eq_left hH₀ hH₁ hH₂ h01 h02 hne01 hne02 hne12
            (hS_uv_sub u v)
          have hR := lineCountIn_union_eq_right hH₀ hH₁ hH₂ h01 h02 hne01 hne02 hne12
            (hS_uv_sub u v)
          have hp₁S : (p₁ : P) ∈ S_uv u v := Or.inl (Set.mem_image_of_mem Subtype.val hp₁A)
          have hposS : 0 < lineCountIn (S_uv u v) (p₁ : P) := by
            rw [hL p₁, hpre_left u v]
            exact hpos₁
          have hmaxS : ∀ q ∈ S_uv u v,
              lineCountIn (S_uv u v) q ≤ lineCountIn (S_uv u v) (p₁ : P) := by
            intro q hqS
            rw [hL p₁, hpre_left u v]
            rcases hS_uv_sub u v hqS with hq1 | hq2
            · have hqA : (⟨q, hq1⟩ : H₁) ∈ A u := (hpre_left u v) ▸ hqS
              rw [hL ⟨q, hq1⟩, hpre_left u v]
              exact hmax₁ ⟨q, hq1⟩ hqA
            · have hqB : (⟨q, hq2⟩ : H₂) ∈ B v := (hpre_right u v) ▸ hqS
              rw [hR ⟨q, hq2⟩, hpre_right u v]
              rcases hcond with rfl | ⟨p₂, _, hmax₂, hle⟩
              · rw [hBb] at hqB ⊢
                rw [(isCapset_iff_forall_lineCountIn_eq_zero.mp hDb) ⟨q, hq2⟩ hqB]
                exact Nat.zero_le _
              · exact (hmax₂ ⟨q, hq2⟩ hqB).trans hle
          have hdiffS : S_uv (u + 1) v = S_uv u v \ {(p₁ : P)} := by
            change (Subtype.val '' A (u + 1)) ∪ (Subtype.val '' B v) =
              ((Subtype.val '' A u) ∪ (Subtype.val '' B v)) \ {(p₁ : P)}
            rw [hdiff₁]
            ext x
            simp only [Set.mem_union, Set.mem_image, Subtype.exists, exists_and_right,
              exists_eq_right, Set.mem_sdiff, Set.mem_singleton_iff]
            constructor
            · rintro (⟨hx1, hxp, hne⟩ | ⟨hx2, hxB⟩)
              · exact ⟨Or.inl ⟨hx1, hxp⟩, fun heq ↦ hne (Subtype.ext heq)⟩
              · exact ⟨Or.inr ⟨hx2, hxB⟩, fun heq ↦
                  Set.disjoint_left.mp hd12 (heq ▸ p₁.2) hx2⟩
            · rintro ⟨⟨hx1, hxp⟩ | ⟨hx2, hxB⟩, hne⟩
              · exact Or.inl ⟨hx1, hxp, fun heq ↦ hne (congrArg Subtype.val heq)⟩
              · exact Or.inr ⟨hx2, hxB⟩
          have hsum' : (a - (u + 1)) + (b - v) = m' := by
            clear hmaxS hposS hL hR hcond hmax₁
            omega
          exact IsGreedyCapsetFrom.step
            (isGreedyStep_iff.mpr ⟨(p₁ : P), hp₁S, hposS, hmaxS, hdiffS⟩)
            (ih (u + 1) v hu hvb hsum')
        have hstep_right : ∀ (hv : v < b) (p₂ : H₂) (hp₂B : p₂ ∈ B v)
            (hpos₂ : 0 < lineCountIn (B v) p₂)
            (hmax₂ : ∀ q ∈ B v, lineCountIn (B v) q ≤ lineCountIn (B v) p₂)
            (hdiff₂ : B (v + 1) = B v \ {p₂})
            (hcond : u = a ∨ ∃ p₁ ∈ A u,
              (∀ q ∈ A u, lineCountIn (A u) q ≤ lineCountIn (A u) p₁) ∧
              lineCountIn (A u) p₁ ≤ lineCountIn (B v) p₂),
            IsGreedyCapsetFrom (S_uv u v) C := by
          intro hv p₂ hp₂B hpos₂ hmax₂ hdiff₂ hcond
          have hL := lineCountIn_union_eq_left hH₀ hH₁ hH₂ h01 h02 hne01 hne02 hne12
            (hS_uv_sub u v)
          have hR := lineCountIn_union_eq_right hH₀ hH₁ hH₂ h01 h02 hne01 hne02 hne12
            (hS_uv_sub u v)
          have hp₂S : (p₂ : P) ∈ S_uv u v := Or.inr (Set.mem_image_of_mem Subtype.val hp₂B)
          have hposS : 0 < lineCountIn (S_uv u v) (p₂ : P) := by
            rw [hR p₂, hpre_right u v]
            exact hpos₂
          have hmaxS : ∀ q ∈ S_uv u v,
              lineCountIn (S_uv u v) q ≤ lineCountIn (S_uv u v) (p₂ : P) := by
            intro q hqS
            rw [hR p₂, hpre_right u v]
            rcases hS_uv_sub u v hqS with hq1 | hq2
            · have hqA : (⟨q, hq1⟩ : H₁) ∈ A u := (hpre_left u v) ▸ hqS
              rw [hL ⟨q, hq1⟩, hpre_left u v]
              rcases hcond with rfl | ⟨p₁, _, hmax₁, hle⟩
              · rw [hAa] at hqA ⊢
                rw [(isCapset_iff_forall_lineCountIn_eq_zero.mp hDa) ⟨q, hq1⟩ hqA]
                exact Nat.zero_le _
              · exact (hmax₁ ⟨q, hq1⟩ hqA).trans hle
            · have hqB : (⟨q, hq2⟩ : H₂) ∈ B v := (hpre_right u v) ▸ hqS
              rw [hR ⟨q, hq2⟩, hpre_right u v]
              exact hmax₂ ⟨q, hq2⟩ hqB
          have hdiffS : S_uv u (v + 1) = S_uv u v \ {(p₂ : P)} := by
            change (Subtype.val '' A u) ∪ (Subtype.val '' B (v + 1)) =
              ((Subtype.val '' A u) ∪ (Subtype.val '' B v)) \ {(p₂ : P)}
            rw [hdiff₂]
            ext x
            simp only [Set.mem_union, Set.mem_image, Subtype.exists, exists_and_right,
              exists_eq_right, Set.mem_sdiff, Set.mem_singleton_iff]
            constructor
            · rintro (⟨hx1, hxA⟩ | ⟨hx2, hxp, hne⟩)
              · exact ⟨Or.inl ⟨hx1, hxA⟩, fun heq ↦
                  Set.disjoint_left.mp hd12 (heq ▸ hx1) p₂.2⟩
              · exact ⟨Or.inr ⟨hx2, hxp⟩, fun heq ↦ hne (Subtype.ext heq)⟩
            · rintro ⟨⟨hx1, hxA⟩ | ⟨hx2, hxp⟩, hne⟩
              · exact Or.inl ⟨hx1, hxA⟩
              · exact Or.inr ⟨hx2, hxp, fun heq ↦ hne (congrArg Subtype.val heq)⟩
          have hsum' : (a - u) + (b - (v + 1)) = m' := by
            clear hmaxS hposS hL hR hcond hmax₂
            omega
          exact IsGreedyCapsetFrom.step
            (isGreedyStep_iff.mpr ⟨(p₂ : P), hp₂S, hposS, hmaxS, hdiffS⟩)
            (ih u (v + 1) hua hv hsum')
        rcases lt_or_eq_of_le hua with hu | rfl
        · obtain ⟨p₁, hp₁A, hpos₁, hmax₁, hdiff₁⟩ := isGreedyStep_iff.mp (hAsteps u hu)
          rcases lt_or_eq_of_le hvb with hv | rfl
          · obtain ⟨p₂, hp₂B, hpos₂, hmax₂, hdiff₂⟩ := isGreedyStep_iff.mp (hBsteps v hv)
            rcases le_total (lineCountIn (B v) p₂) (lineCountIn (A u) p₁) with hle | hle
            · exact hstep_left hu p₁ hp₁A hpos₁ hmax₁ hdiff₁ (Or.inr ⟨p₂, hp₂B, hmax₂, hle⟩)
            · exact hstep_right hv p₂ hp₂B hpos₂ hmax₂ hdiff₂ (Or.inr ⟨p₁, hp₁A, hmax₁, hle⟩)
          · exact hstep_left hu p₁ hp₁A hpos₁ hmax₁ hdiff₁ (Or.inl rfl)
        · have hv : v < b := by omega
          obtain ⟨p₂, hp₂B, hpos₂, hmax₂, hdiff₂⟩ := isGreedyStep_iff.mp (hBsteps v hv)
          exact hstep_right hv p₂ hp₂B hpos₂ hmax₂ hdiff₂ (Or.inl rfl)
    have hS00 : S_uv 0 0 = S₀ := by
      change (Subtype.val '' A 0) ∪ (Subtype.val '' B 0) = S₀
      rw [hA0, hB0]
      ext x
      simp only [Set.mem_union, Set.mem_image, Set.mem_preimage, Subtype.exists,
        exists_and_right, exists_eq_right]
      exact ⟨fun h ↦ h.elim (fun h1 ↦ h1.2) (fun h2 ↦ h2.2),
        fun hx ↦ (hS₀ hx).elim (fun h1 ↦ Or.inl ⟨h1, hx⟩) (fun h2 ↦ Or.inr ⟨h2, hx⟩)⟩
    rw [← hS00]
    exact hinterleave (a + b) 0 0 (Nat.zero_le a) (Nat.zero_le b) rfl

end HyperplaneDecomposition

end Papers.arxiv_2502_06005
