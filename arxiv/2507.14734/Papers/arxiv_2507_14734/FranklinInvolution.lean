module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Krishnaswami Alladi, "Basis partitions and
   their signature", arXiv:2507.14734, https://arxiv.org/abs/2507.14734. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_14734.RankVectors
import TauCeti.Combinatorics.Enumerative.Partition.Conjugate
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Group.Even
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Franklin-Type Involution, Signature Parity, and Conjugation on Basis Partitions

Formalizes Type B and Type R basis partitions, the Franklin-type block-sliding involution on
Ferrers diagrams of basis partitions, the combinatorial proof of Theorem 3 (difference between
even-signature and odd-signature basis partition counts), and the conjugation involution showing
that $b(n)$ is even whenever $n$ is not a perfect square.

## Main declarations

- `Papers.«arxiv-2507.14734».rightBlockSet`, `bottomBlockSet`, `IsPureDurfee`, `IsTypeB`,
  `IsTypeR`, `basisDiagram_trichotomy`: extreme right and bottom block structure and the
  disjoint trichotomy of basis diagrams.
- `Papers.«arxiv-2507.14734».franklinDiagram`, `franklinDiagram_involutive`,
  `franklinBasisEquiv`: Franklin-type involution on basis diagrams and basis partitions.
- `Papers.«arxiv-2507.14734».theorem_3`, `theorem_3_int`: parity difference between basis
  partitions of even and odd signature equals $1$ on squares and $0$ otherwise.
- `Papers.«arxiv-2507.14734».isBasisPartition_conjugate`, `conjugate_eq_self_iff_isPureDurfee`,
  `odd_basisTotalCount_iff_isSquare`, `even_basisTotalCount_of_not_isSquare`: conjugation
  involution and parity of $b(n)$.

## Source correspondence

Corresponds to Section 5 (`thm:3`) and Section 6 (Definitions B and R, Franklin-type involution,
and Conjugation as an involution) of K. Alladi, *Basis partitions and their signature*
(`arXiv:2507.14734v2`).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2507_14734

open Finset

/-! ### Block Sets and Type B / Type R Basis Diagrams -/

/-- Set of distinct column lengths occurring strictly to the right of the Durfee square of `μ`. -/
def rightBlockSet (μ : YoungDiagram) : Finset ℕ :=
  μ.durfeeRightArm.rowLens.toFinset

theorem rightBlockSet_def (μ : YoungDiagram) :
    rightBlockSet μ = μ.durfeeRightArm.rowLens.toFinset := by
  rfl

/-- Set of distinct row lengths occurring strictly below the Durfee square of `μ`. -/
def bottomBlockSet (μ : YoungDiagram) : Finset ℕ :=
  μ.durfeeBottomLeg.rowLens.toFinset

theorem bottomBlockSet_def (μ : YoungDiagram) :
    bottomBlockSet μ = μ.durfeeBottomLeg.rowLens.toFinset := by
  rfl

/-- Membership in `rightBlockSet μ` is equivalent to positive right-arm column multiplicity. -/
theorem mem_rightBlockSet_iff (μ : YoungDiagram) (l : ℕ) :
    l ∈ rightBlockSet μ ↔ 0 < rightColMult μ l := by
  rw [rightBlockSet_def, List.mem_toFinset, rightColMult_def, List.count_pos_iff]

/-- Membership in `bottomBlockSet μ` is equivalent to positive bottom-leg row multiplicity. -/
theorem mem_bottomBlockSet_iff (μ : YoungDiagram) (l : ℕ) :
    l ∈ bottomBlockSet μ ↔ 0 < bottomRowMult μ l := by
  rw [bottomBlockSet_def, List.mem_toFinset, bottomRowMult_def, List.count_pos_iff]

/-- A Young diagram is a pure Durfee square when neither right-arm columns nor bottom-leg rows
exist. -/
def IsPureDurfee (μ : YoungDiagram) : Prop :=
  rightBlockSet μ = ∅ ∧ bottomBlockSet μ = ∅

theorem isPureDurfee_iff (μ : YoungDiagram) :
    IsPureDurfee μ ↔ rightBlockSet μ = ∅ ∧ bottomBlockSet μ = ∅ := by
  rfl

/-- Decidability of `IsPureDurfee`. -/
instance instDecidableIsPureDurfee (μ : YoungDiagram) : Decidable (IsPureDurfee μ) :=
  decidable_of_iff (rightBlockSet μ = ∅ ∧ bottomBlockSet μ = ∅) (isPureDurfee_iff μ).symm

/-- Type B basis diagram: `μ` is a basis diagram whose bottom block exists and has strictly
smaller length than the right block (whenever the right block exists). -/
def IsTypeB (μ : YoungDiagram) : Prop :=
  IsBasisDiagram μ ∧
    ∃ hb : (bottomBlockSet μ).Nonempty,
      ∀ hr : (rightBlockSet μ).Nonempty,
        (bottomBlockSet μ).min' hb < (rightBlockSet μ).min' hr

theorem isTypeB_iff (μ : YoungDiagram) :
    IsTypeB μ ↔
      IsBasisDiagram μ ∧
        ∃ hb : (bottomBlockSet μ).Nonempty,
          ∀ hr : (rightBlockSet μ).Nonempty,
            (bottomBlockSet μ).min' hb < (rightBlockSet μ).min' hr := by
  rfl

/-- Decidability of `IsTypeB`. -/
instance instDecidableIsTypeB (μ : YoungDiagram) : Decidable (IsTypeB μ) := by
  refine decidable_of_iff
    (IsBasisDiagram μ ∧
      if hb : (bottomBlockSet μ).Nonempty then
        if hr : (rightBlockSet μ).Nonempty then
          (bottomBlockSet μ).min' hb < (rightBlockSet μ).min' hr
        else True
      else False) ?_
  rw [isTypeB_iff]
  split_ifs with hb hr
  · exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, hb, fun _ ↦ h2⟩, fun ⟨h1, _, h2⟩ ↦ ⟨h1, h2 hr⟩⟩
  · exact ⟨fun ⟨h1, _⟩ ↦ ⟨h1, hb, fun h ↦ absurd h hr⟩, fun ⟨h1, _⟩ ↦ ⟨h1, trivial⟩⟩
  · exact ⟨fun ⟨_, h⟩ ↦ False.elim h, fun ⟨_, hb', _⟩ ↦ absurd hb' hb⟩

/-- Type R basis diagram: `μ` is a basis diagram whose right block exists and has strictly
smaller length than the bottom block (whenever the bottom block exists). -/
def IsTypeR (μ : YoungDiagram) : Prop :=
  IsBasisDiagram μ ∧
    ∃ hr : (rightBlockSet μ).Nonempty,
      ∀ hb : (bottomBlockSet μ).Nonempty,
        (rightBlockSet μ).min' hr < (bottomBlockSet μ).min' hb

theorem isTypeR_iff (μ : YoungDiagram) :
    IsTypeR μ ↔
      IsBasisDiagram μ ∧
        ∃ hr : (rightBlockSet μ).Nonempty,
          ∀ hb : (bottomBlockSet μ).Nonempty,
            (rightBlockSet μ).min' hr < (bottomBlockSet μ).min' hb := by
  rfl

/-- Decidability of `IsTypeR`. -/
instance instDecidableIsTypeR (μ : YoungDiagram) : Decidable (IsTypeR μ) := by
  refine decidable_of_iff
    (IsBasisDiagram μ ∧
      if hr : (rightBlockSet μ).Nonempty then
        if hb : (bottomBlockSet μ).Nonempty then
          (rightBlockSet μ).min' hr < (bottomBlockSet μ).min' hb
        else True
      else False) ?_
  rw [isTypeR_iff]
  split_ifs with hr hb
  · exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, hr, fun _ ↦ h2⟩, fun ⟨h1, _, h2⟩ ↦ ⟨h1, h2 hb⟩⟩
  · exact ⟨fun ⟨h1, _⟩ ↦ ⟨h1, hr, fun h ↦ absurd h hb⟩, fun ⟨h1, _⟩ ↦ ⟨h1, trivial⟩⟩
  · exact ⟨fun ⟨_, h⟩ ↦ False.elim h, fun ⟨_, hr', _⟩ ↦ absurd hr' hr⟩

/-- Disjointness of `rightBlockSet μ` and `bottomBlockSet μ` for any basis diagram `μ`. -/
theorem disjoint_blockSets_of_isBasisDiagram {μ : YoungDiagram} (hμ : IsBasisDiagram μ) :
    Disjoint (rightBlockSet μ) (bottomBlockSet μ) := by
  have hchar := (basisChar_iff μ).mp ((isBasisDiagram_iff_basisChar μ).mp hμ)
  rw [Finset.disjoint_left]
  intro l hlR hlB
  rw [rightBlockSet_def, List.mem_toFinset] at hlR
  rw [bottomBlockSet_def, List.mem_toFinset] at hlB
  exact hchar l hlR hlB

/-- Every basis diagram is exclusively either a pure Durfee square, Type B, or Type R. -/
theorem basisDiagram_trichotomy {μ : YoungDiagram} (hμ : IsBasisDiagram μ) :
    (IsPureDurfee μ ∨ IsTypeB μ ∨ IsTypeR μ) ∧
      ¬ (IsPureDurfee μ ∧ IsTypeB μ) ∧
      ¬ (IsPureDurfee μ ∧ IsTypeR μ) ∧
      ¬ (IsTypeB μ ∧ IsTypeR μ) := by
  have hdisj := disjoint_blockSets_of_isBasisDiagram hμ
  refine ⟨?_, ?_, ?_, ?_⟩
  · by_cases hb : (bottomBlockSet μ).Nonempty
    · by_cases hr : (rightBlockSet μ).Nonempty
      · have hne : (bottomBlockSet μ).min' hb ≠ (rightBlockSet μ).min' hr := by
          intro heq
          have hmR : (rightBlockSet μ).min' hr ∈ rightBlockSet μ := Finset.min'_mem _ hr
          have hmB : (bottomBlockSet μ).min' hb ∈ bottomBlockSet μ := Finset.min'_mem _ hb
          exact Finset.disjoint_left.mp hdisj hmR (heq ▸ hmB)
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact Or.inr (Or.inl ⟨hμ, hb, fun _ ↦ hlt⟩)
        · exact Or.inr (Or.inr ⟨hμ, hr, fun _ ↦ hgt⟩)
      · exact Or.inr (Or.inl ⟨hμ, hb, fun hr' ↦ absurd hr' hr⟩)
    · by_cases hr : (rightBlockSet μ).Nonempty
      · exact Or.inr (Or.inr ⟨hμ, hr, fun hb' ↦ absurd hb' hb⟩)
      · rw [Finset.not_nonempty_iff_eq_empty] at hb hr
        exact Or.inl ⟨hr, hb⟩
  · rintro ⟨⟨_, hb0⟩, ⟨_, hb, _⟩⟩
    rw [hb0] at hb
    exact Finset.not_nonempty_empty hb
  · rintro ⟨⟨hr0, _⟩, ⟨_, hr, _⟩⟩
    rw [hr0] at hr
    exact Finset.not_nonempty_empty hr
  · rintro ⟨⟨_, hb, hltB⟩, ⟨_, hr, hltR⟩⟩
    exact lt_asymm (hltB hr) (hltR hb)

/-! ### Franklin-Type Block-Sliding Involution -/

private def moveBottomToRight (μ : YoungDiagram) (lb : ℕ) : YoungDiagram :=
  YoungDiagram.ofDurfeeDecomp μ.durfee
    (ofPartMult μ.durfee fun l ↦ if l = lb then bottomRowMult μ lb else rightColMult μ l)
    (ofPartMult μ.durfee fun l ↦ if l = lb then 0 else bottomRowMult μ l)
    (rowLen_zero_ofPartMult_le _ _)
    (rowLen_zero_ofPartMult_le _ _)

private def moveRightToBottom (μ : YoungDiagram) (lr : ℕ) : YoungDiagram :=
  YoungDiagram.ofDurfeeDecomp μ.durfee
    (ofPartMult μ.durfee fun l ↦ if l = lr then 0 else rightColMult μ l)
    (ofPartMult μ.durfee fun l ↦ if l = lr then rightColMult μ lr else bottomRowMult μ l)
    (rowLen_zero_ofPartMult_le _ _)
    (rowLen_zero_ofPartMult_le _ _)

/-- Franklin-type involution on Young diagrams: moves the bottom block to the extreme right on
Type B basis diagrams, moves the right block to the very bottom on Type R basis diagrams, and
fixes all other diagrams (in particular pure Durfee squares). -/
def franklinDiagram (μ : YoungDiagram) : YoungDiagram :=
  if hB : IsTypeB μ then
    moveBottomToRight μ ((bottomBlockSet μ).min' hB.2.choose)
  else if hR : IsTypeR μ then
    moveRightToBottom μ ((rightBlockSet μ).min' hR.2.choose)
  else
    μ

private theorem moveBottomToRight_props {μ : YoungDiagram} (hB : IsTypeB μ) :
    let lb := (bottomBlockSet μ).min' hB.2.choose
    let ν := moveBottomToRight μ lb
    ν.durfee = μ.durfee ∧
      ν.card = μ.card ∧
      rightBlockSet ν = insert lb (rightBlockSet μ) ∧
      bottomBlockSet ν = (bottomBlockSet μ).erase lb ∧
      IsTypeR ν ∧
      signature ν + 1 = signature μ ∧
      moveRightToBottom ν lb = μ := by
  intro lb ν
  have hμ := hB.1
  have hdisj := disjoint_blockSets_of_isBasisDiagram hμ
  have hlb_mem : lb ∈ bottomBlockSet μ := Finset.min'_mem _ hB.2.choose
  have hlb_notR : lb ∉ rightBlockSet μ := fun hR ↦ Finset.disjoint_left.mp hdisj hR hlb_mem
  have hlb_bounds : 1 ≤ lb ∧ lb ≤ μ.durfee :=
    rowLens_mem_bounds μ.durfeeBottomLeg_rowLen_zero_le (List.mem_toFinset.mp hlb_mem)
  have hlb_Bpos : 0 < bottomRowMult μ lb := (mem_bottomBlockSet_iff μ lb).mp hlb_mem
  have hlb_R0 : rightColMult μ lb = 0 := by
    by_contra hne
    exact hlb_notR ((mem_rightBlockSet_iff μ lb).mpr (Nat.pos_of_ne_zero hne))
  have hd : ν.durfee = μ.durfee := YoungDiagram.durfee_ofDurfeeDecomp _ _ _ _ _
  have hR_mult : ∀ l, 1 ≤ l → l ≤ μ.durfee →
      rightColMult ν l = if l = lb then bottomRowMult μ lb else rightColMult μ l := by
    intro l hl1 hl2
    dsimp only [ν, moveBottomToRight]
    rw [rightColMult_def, YoungDiagram.durfeeRightArm_ofDurfeeDecomp, count_rowLens_ofPartMult]
    simp [hl1, hl2]
  have hB_mult : ∀ l, 1 ≤ l → l ≤ μ.durfee →
      bottomRowMult ν l = if l = lb then 0 else bottomRowMult μ l := by
    intro l hl1 hl2
    dsimp only [ν, moveBottomToRight]
    rw [bottomRowMult_def, YoungDiagram.durfeeBottomLeg_ofDurfeeDecomp, count_rowLens_ofPartMult]
    simp [hl1, hl2]
  have hcard : ν.card = μ.card := by
    rw [card_eq_durfee_sq_add_sum_mult, card_eq_durfee_sq_add_sum_mult, hd]
    congr 1
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    rw [Finset.mem_Icc] at hl
    rw [hR_mult l hl.1 hl.2, hB_mult l hl.1 hl.2]
    by_cases h : l = lb
    · subst h; simp [hlb_R0]
    · simp [h]
  have hRset : rightBlockSet ν = insert lb (rightBlockSet μ) := by
    ext l
    rw [mem_rightBlockSet_iff, Finset.mem_insert, mem_rightBlockSet_iff]
    by_cases hbd : 1 ≤ l ∧ l ≤ μ.durfee
    · rw [hR_mult l hbd.1 hbd.2]
      by_cases h : l = lb
      · subst h; simp [hlb_Bpos]
      · simp [h]
    · constructor
      · intro hpos
        have hmem : l ∈ ν.durfeeRightArm.rowLens :=
          List.count_pos_iff.mp (by rwa [← rightColMult_def])
        have hb' := rowLens_mem_bounds (ν.durfeeRightArm_rowLen_zero_le.trans_eq hd) hmem
        exact absurd hb' hbd
      · rintro (rfl | hpos)
        · exact absurd hlb_bounds hbd
        · have hmem : l ∈ μ.durfeeRightArm.rowLens :=
            List.count_pos_iff.mp (by rwa [← rightColMult_def])
          exact absurd (rowLens_mem_bounds μ.durfeeRightArm_rowLen_zero_le hmem) hbd
  have hBset : bottomBlockSet ν = (bottomBlockSet μ).erase lb := by
    ext l
    rw [mem_bottomBlockSet_iff, Finset.mem_erase, mem_bottomBlockSet_iff]
    by_cases hbd : 1 ≤ l ∧ l ≤ μ.durfee
    · rw [hB_mult l hbd.1 hbd.2]
      by_cases h : l = lb
      · subst h; simp
      · simp [h]
    · constructor
      · intro hpos
        have hmem : l ∈ ν.durfeeBottomLeg.rowLens :=
          List.count_pos_iff.mp (by rwa [← bottomRowMult_def])
        have hb' := rowLens_mem_bounds (ν.durfeeBottomLeg_rowLen_zero_le.trans_eq hd) hmem
        exact absurd hb' hbd
      · rintro ⟨_, hpos⟩
        have hmem : l ∈ μ.durfeeBottomLeg.rowLens :=
          List.count_pos_iff.mp (by rwa [← bottomRowMult_def])
        exact absurd (rowLens_mem_bounds μ.durfeeBottomLeg_rowLen_zero_le hmem) hbd
  have hν_basis : IsBasisDiagram ν := by
    rw [isBasisDiagram_iff_basisChar, basisChar_iff]
    intro l hlR hlB
    have hmR : l ∈ rightBlockSet ν := by rwa [rightBlockSet_def, List.mem_toFinset]
    have hmB : l ∈ bottomBlockSet ν := by rwa [bottomBlockSet_def, List.mem_toFinset]
    rw [hRset, Finset.mem_insert] at hmR
    rw [hBset, Finset.mem_erase] at hmB
    rcases hmR with rfl | hmR'
    · exact hmB.1 rfl
    · exact Finset.disjoint_left.mp hdisj hmR' hmB.2
  have hR_nonempty : (rightBlockSet ν).Nonempty := by
    rw [hRset]; exact Finset.insert_nonempty lb _
  have hmin_ν : (rightBlockSet ν).min' hR_nonempty = lb := by
    apply le_antisymm
    · exact Finset.min'_le _ lb (by rw [hRset]; exact Finset.mem_insert_self _ _)
    · refine Finset.le_min' _ _ _ fun x hx ↦ ?_
      rw [hRset, Finset.mem_insert] at hx
      rcases hx with rfl | hxR
      · exact le_refl _
      · have hr_ne : (rightBlockSet μ).Nonempty := ⟨x, hxR⟩
        exact le_of_lt ((hB.2.choose_spec hr_ne).trans_le (Finset.min'_le _ x hxR))
  have hν_typeR : IsTypeR ν := by
    refine ⟨hν_basis, hR_nonempty, fun hb_ν ↦ ?_⟩
    rw [hmin_ν]
    set m := (bottomBlockSet ν).min' hb_ν
    have hm : m ∈ bottomBlockSet ν := Finset.min'_mem _ hb_ν
    rw [hBset, Finset.mem_erase] at hm
    have hle : lb ≤ m := Finset.min'_le _ _ hm.2
    exact lt_of_le_of_ne hle (Ne.symm hm.1)
  have hsig : signature ν + 1 = signature μ := by
    rw [signature_eq_bottomDistinctCount hν_basis, signature_eq_bottomDistinctCount hμ,
      bottomDistinctCount_def, bottomDistinctCount_def, ← bottomBlockSet_def, ← bottomBlockSet_def,
      hBset, Finset.card_erase_add_one hlb_mem]
  have hinv : moveRightToBottom ν lb = μ := by
    apply eq_of_durfee_mult_eq
    · dsimp only [moveRightToBottom]
      rw [YoungDiagram.durfee_ofDurfeeDecomp, hd]
    · intro l hl1 hl2
      dsimp only [moveRightToBottom] at hl2 ⊢
      rw [YoungDiagram.durfee_ofDurfeeDecomp, hd] at hl2
      rw [rightColMult_def, YoungDiagram.durfeeRightArm_ofDurfeeDecomp, count_rowLens_ofPartMult]
      simp only [hd, hl1, hl2, and_self, ↓reduceIte]
      rw [hR_mult l hl1 hl2]
      by_cases h : l = lb
      · subst h; simp [hlb_R0]
      · simp [h]
    · intro l hl1 hl2
      dsimp only [moveRightToBottom] at hl2 ⊢
      rw [YoungDiagram.durfee_ofDurfeeDecomp, hd] at hl2
      rw [bottomRowMult_def, YoungDiagram.durfeeBottomLeg_ofDurfeeDecomp, count_rowLens_ofPartMult]
      simp only [hd, hl1, hl2, and_self, ↓reduceIte]
      rw [hR_mult lb hlb_bounds.1 hlb_bounds.2, hB_mult l hl1 hl2]
      by_cases h : l = lb
      · subst h; simp
      · simp [h]
  exact ⟨hd, hcard, hRset, hBset, hν_typeR, hsig, hinv⟩

private theorem moveRightToBottom_props {μ : YoungDiagram} (hR : IsTypeR μ) :
    let lr := (rightBlockSet μ).min' hR.2.choose
    let ν := moveRightToBottom μ lr
    ν.durfee = μ.durfee ∧
      ν.card = μ.card ∧
      rightBlockSet ν = (rightBlockSet μ).erase lr ∧
      bottomBlockSet ν = insert lr (bottomBlockSet μ) ∧
      IsTypeB ν ∧
      signature ν = signature μ + 1 ∧
      moveBottomToRight ν lr = μ := by
  intro lr ν
  have hμ := hR.1
  have hdisj := disjoint_blockSets_of_isBasisDiagram hμ
  have hlr_mem : lr ∈ rightBlockSet μ := Finset.min'_mem _ hR.2.choose
  have hlr_notB : lr ∉ bottomBlockSet μ := fun hB ↦ Finset.disjoint_left.mp hdisj hlr_mem hB
  have hlr_bounds : 1 ≤ lr ∧ lr ≤ μ.durfee :=
    rowLens_mem_bounds μ.durfeeRightArm_rowLen_zero_le (List.mem_toFinset.mp hlr_mem)
  have hlr_Rpos : 0 < rightColMult μ lr := (mem_rightBlockSet_iff μ lr).mp hlr_mem
  have hlr_B0 : bottomRowMult μ lr = 0 := by
    by_contra hne
    exact hlr_notB ((mem_bottomBlockSet_iff μ lr).mpr (Nat.pos_of_ne_zero hne))
  have hd : ν.durfee = μ.durfee := YoungDiagram.durfee_ofDurfeeDecomp _ _ _ _ _
  have hR_mult : ∀ l, 1 ≤ l → l ≤ μ.durfee →
      rightColMult ν l = if l = lr then 0 else rightColMult μ l := by
    intro l hl1 hl2
    dsimp only [ν, moveRightToBottom]
    rw [rightColMult_def, YoungDiagram.durfeeRightArm_ofDurfeeDecomp, count_rowLens_ofPartMult]
    simp [hl1, hl2]
  have hB_mult : ∀ l, 1 ≤ l → l ≤ μ.durfee →
      bottomRowMult ν l = if l = lr then rightColMult μ lr else bottomRowMult μ l := by
    intro l hl1 hl2
    dsimp only [ν, moveRightToBottom]
    rw [bottomRowMult_def, YoungDiagram.durfeeBottomLeg_ofDurfeeDecomp, count_rowLens_ofPartMult]
    simp [hl1, hl2]
  have hcard : ν.card = μ.card := by
    rw [card_eq_durfee_sq_add_sum_mult, card_eq_durfee_sq_add_sum_mult, hd]
    congr 1
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    rw [Finset.mem_Icc] at hl
    rw [hR_mult l hl.1 hl.2, hB_mult l hl.1 hl.2]
    by_cases h : l = lr
    · subst h; simp [hlr_B0]
    · simp [h]
  have hRset : rightBlockSet ν = (rightBlockSet μ).erase lr := by
    ext l
    rw [mem_rightBlockSet_iff, Finset.mem_erase, mem_rightBlockSet_iff]
    by_cases hbd : 1 ≤ l ∧ l ≤ μ.durfee
    · rw [hR_mult l hbd.1 hbd.2]
      by_cases h : l = lr
      · subst h; simp
      · simp [h]
    · constructor
      · intro hpos
        have hmem : l ∈ ν.durfeeRightArm.rowLens :=
          List.count_pos_iff.mp (by rwa [← rightColMult_def])
        have hb' := rowLens_mem_bounds (ν.durfeeRightArm_rowLen_zero_le.trans_eq hd) hmem
        exact absurd hb' hbd
      · rintro ⟨_, hpos⟩
        have hmem : l ∈ μ.durfeeRightArm.rowLens :=
          List.count_pos_iff.mp (by rwa [← rightColMult_def])
        exact absurd (rowLens_mem_bounds μ.durfeeRightArm_rowLen_zero_le hmem) hbd
  have hBset : bottomBlockSet ν = insert lr (bottomBlockSet μ) := by
    ext l
    rw [mem_bottomBlockSet_iff, Finset.mem_insert, mem_bottomBlockSet_iff]
    by_cases hbd : 1 ≤ l ∧ l ≤ μ.durfee
    · rw [hB_mult l hbd.1 hbd.2]
      by_cases h : l = lr
      · subst h; simp [hlr_Rpos]
      · simp [h]
    · constructor
      · intro hpos
        have hmem : l ∈ ν.durfeeBottomLeg.rowLens :=
          List.count_pos_iff.mp (by rwa [← bottomRowMult_def])
        have hb' := rowLens_mem_bounds (ν.durfeeBottomLeg_rowLen_zero_le.trans_eq hd) hmem
        exact absurd hb' hbd
      · rintro (rfl | hpos)
        · exact absurd hlr_bounds hbd
        · have hmem : l ∈ μ.durfeeBottomLeg.rowLens :=
            List.count_pos_iff.mp (by rwa [← bottomRowMult_def])
          exact absurd (rowLens_mem_bounds μ.durfeeBottomLeg_rowLen_zero_le hmem) hbd
  have hν_basis : IsBasisDiagram ν := by
    rw [isBasisDiagram_iff_basisChar, basisChar_iff]
    intro l hlR hlB
    have hmR : l ∈ rightBlockSet ν := by rwa [rightBlockSet_def, List.mem_toFinset]
    have hmB : l ∈ bottomBlockSet ν := by rwa [bottomBlockSet_def, List.mem_toFinset]
    rw [hRset, Finset.mem_erase] at hmR
    rw [hBset, Finset.mem_insert] at hmB
    rcases hmB with rfl | hmB'
    · exact hmR.1 rfl
    · exact Finset.disjoint_left.mp hdisj hmR.2 hmB'
  have hB_nonempty : (bottomBlockSet ν).Nonempty := by
    rw [hBset]; exact Finset.insert_nonempty lr _
  have hmin_ν : (bottomBlockSet ν).min' hB_nonempty = lr := by
    apply le_antisymm
    · exact Finset.min'_le _ lr (by rw [hBset]; exact Finset.mem_insert_self _ _)
    · refine Finset.le_min' _ _ _ fun x hx ↦ ?_
      rw [hBset, Finset.mem_insert] at hx
      rcases hx with rfl | hxB
      · exact le_refl _
      · have hb_ne : (bottomBlockSet μ).Nonempty := ⟨x, hxB⟩
        exact le_of_lt ((hR.2.choose_spec hb_ne).trans_le (Finset.min'_le _ x hxB))
  have hν_typeB : IsTypeB ν := by
    refine ⟨hν_basis, hB_nonempty, fun hr_ν ↦ ?_⟩
    rw [hmin_ν]
    set m := (rightBlockSet ν).min' hr_ν
    have hm : m ∈ rightBlockSet ν := Finset.min'_mem _ hr_ν
    rw [hRset, Finset.mem_erase] at hm
    have hle : lr ≤ m := Finset.min'_le _ _ hm.2
    exact lt_of_le_of_ne hle (Ne.symm hm.1)
  have hsig : signature ν = signature μ + 1 := by
    rw [signature_eq_bottomDistinctCount hν_basis, signature_eq_bottomDistinctCount hμ,
      bottomDistinctCount_def, bottomDistinctCount_def, ← bottomBlockSet_def, ← bottomBlockSet_def,
      hBset, Finset.card_insert_of_notMem hlr_notB]
  have hinv : moveBottomToRight ν lr = μ := by
    apply eq_of_durfee_mult_eq
    · dsimp only [moveBottomToRight]
      rw [YoungDiagram.durfee_ofDurfeeDecomp, hd]
    · intro l hl1 hl2
      dsimp only [moveBottomToRight] at hl2 ⊢
      rw [YoungDiagram.durfee_ofDurfeeDecomp, hd] at hl2
      rw [rightColMult_def, YoungDiagram.durfeeRightArm_ofDurfeeDecomp, count_rowLens_ofPartMult]
      simp only [hd, hl1, hl2, and_self, ↓reduceIte]
      rw [hB_mult lr hlr_bounds.1 hlr_bounds.2, hR_mult l hl1 hl2]
      by_cases h : l = lr
      · subst h; simp
      · simp [h]
    · intro l hl1 hl2
      dsimp only [moveBottomToRight] at hl2 ⊢
      rw [YoungDiagram.durfee_ofDurfeeDecomp, hd] at hl2
      rw [bottomRowMult_def, YoungDiagram.durfeeBottomLeg_ofDurfeeDecomp, count_rowLens_ofPartMult]
      simp only [hd, hl1, hl2, and_self, ↓reduceIte]
      rw [hB_mult l hl1 hl2]
      by_cases h : l = lr
      · subst h; simp [hlr_B0]
      · simp [h]
  exact ⟨hd, hcard, hRset, hBset, hν_typeB, hsig, hinv⟩

/-- `franklinDiagram` preserves `IsBasisDiagram`. -/
theorem isBasisDiagram_franklinDiagram {μ : YoungDiagram} (hμ : IsBasisDiagram μ) :
    IsBasisDiagram (franklinDiagram μ) := by
  unfold franklinDiagram
  split_ifs with hB hR
  · exact (moveBottomToRight_props hB).2.2.2.2.1.1
  · exact (moveRightToBottom_props hR).2.2.2.2.1.1
  · exact hμ

/-- `franklinDiagram` preserves total cell count. -/
theorem card_franklinDiagram (μ : YoungDiagram) :
    (franklinDiagram μ).card = μ.card := by
  unfold franklinDiagram
  split_ifs with hB hR
  · exact (moveBottomToRight_props hB).2.1
  · exact (moveRightToBottom_props hR).2.1
  · rfl

/-- `franklinDiagram` preserves Durfee square side length. -/
theorem durfee_franklinDiagram (μ : YoungDiagram) :
    (franklinDiagram μ).durfee = μ.durfee := by
  unfold franklinDiagram
  split_ifs with hB hR
  · exact (moveBottomToRight_props hB).1
  · exact (moveRightToBottom_props hR).1
  · rfl

/-- `franklinDiagram` sends Type B diagrams to Type R diagrams and vice versa. -/
theorem isTypeR_franklinDiagram_of_isTypeB {μ : YoungDiagram} (hB : IsTypeB μ) :
    IsTypeR (franklinDiagram μ) := by
  unfold franklinDiagram
  simp only [hB, ↓reduceDIte]
  exact (moveBottomToRight_props hB).2.2.2.2.1

/-- `franklinDiagram` sends Type R diagrams to Type B diagrams. -/
theorem isTypeB_franklinDiagram_of_isTypeR {μ : YoungDiagram} (hR : IsTypeR μ) :
    IsTypeB (franklinDiagram μ) := by
  have hnotB : ¬ IsTypeB μ := fun hB ↦ (basisDiagram_trichotomy hR.1).2.2.2 ⟨hB, hR⟩
  unfold franklinDiagram
  simp only [hnotB, hR, ↓reduceDIte]
  exact (moveRightToBottom_props hR).2.2.2.2.1

/-- `franklinDiagram` is an involution on all Young diagrams. -/
theorem franklinDiagram_involutive (μ : YoungDiagram) :
    franklinDiagram (franklinDiagram μ) = μ := by
  by_cases hB : IsTypeB μ
  · have hprops := moveBottomToRight_props hB
    set lb := (bottomBlockSet μ).min' hB.2.choose
    set ν := moveBottomToRight μ lb
    have hf1 : franklinDiagram μ = ν := by
      unfold franklinDiagram; simp only [hB, ↓reduceDIte]; rfl
    rw [hf1]
    have hRν : IsTypeR ν := hprops.2.2.2.2.1
    have hnotBν : ¬ IsTypeB ν := fun hBν ↦ (basisDiagram_trichotomy hRν.1).2.2.2 ⟨hBν, hRν⟩
    have hmin_eq : (rightBlockSet ν).min' hRν.2.choose = lb := by
      apply le_antisymm
      · exact Finset.min'_le _ lb (by rw [hprops.2.2.1]; exact Finset.mem_insert_self _ _)
      · refine Finset.le_min' _ _ _ fun x hx ↦ ?_
        rw [hprops.2.2.1, Finset.mem_insert] at hx
        rcases hx with rfl | hxR
        · exact le_refl _
        · have hr_ne : (rightBlockSet μ).Nonempty := ⟨x, hxR⟩
          exact le_of_lt ((hB.2.choose_spec hr_ne).trans_le (Finset.min'_le _ x hxR))
    unfold franklinDiagram
    simp only [hnotBν, hRν, ↓reduceDIte, hmin_eq]
    exact hprops.2.2.2.2.2.2
  · by_cases hR : IsTypeR μ
    · have hprops := moveRightToBottom_props hR
      set lr := (rightBlockSet μ).min' hR.2.choose
      set ν := moveRightToBottom μ lr
      have hf1 : franklinDiagram μ = ν := by
        unfold franklinDiagram; simp only [hB, hR, ↓reduceDIte]; rfl
      rw [hf1]
      have hBν : IsTypeB ν := hprops.2.2.2.2.1
      have hmin_eq : (bottomBlockSet ν).min' hBν.2.choose = lr := by
        apply le_antisymm
        · exact Finset.min'_le _ lr (by rw [hprops.2.2.2.1]; exact Finset.mem_insert_self _ _)
        · refine Finset.le_min' _ _ _ fun x hx ↦ ?_
          rw [hprops.2.2.2.1, Finset.mem_insert] at hx
          rcases hx with rfl | hxB
          · exact le_refl _
          · have hb_ne : (bottomBlockSet μ).Nonempty := ⟨x, hxB⟩
            exact le_of_lt ((hR.2.choose_spec hb_ne).trans_le (Finset.min'_le _ x hxB))
      unfold franklinDiagram
      simp only [hBν, ↓reduceDIte, hmin_eq]
      exact hprops.2.2.2.2.2.2
    · have hf1 : franklinDiagram μ = μ := by
        unfold franklinDiagram; simp only [hB, hR, ↓reduceDIte]
      rw [hf1, hf1]

/-- On any non-pure-Durfee basis diagram, `franklinDiagram` flips the parity of the signature. -/
theorem even_signature_franklinDiagram_iff {μ : YoungDiagram} (hμ : IsBasisDiagram μ)
    (hnot : ¬ IsPureDurfee μ) :
    Even (signature (franklinDiagram μ)) ↔ ¬ Even (signature μ) := by
  have htri := (basisDiagram_trichotomy hμ).1
  rcases htri with hpure | hB | hR
  · exact absurd hpure hnot
  · have hsig : signature (franklinDiagram μ) + 1 = signature μ := by
      unfold franklinDiagram; simp only [hB, ↓reduceDIte]
      exact (moveBottomToRight_props hB).2.2.2.2.2.1
    rw [← hsig, Nat.even_add_one]
    exact Classical.not_not.symm
  · have hnotB : ¬ IsTypeB μ := fun hB ↦ (basisDiagram_trichotomy hμ).2.2.2 ⟨hB, hR⟩
    have hsig : signature (franklinDiagram μ) = signature μ + 1 := by
      unfold franklinDiagram
      simp only [hnotB, hR, ↓reduceDIte]
      exact (moveRightToBottom_props hR).2.2.2.2.2.1
    rw [hsig, Nat.even_add_one]

/-- Self-inverse equivalence induced by `franklinDiagram` on basis partitions of `n`. -/
def franklinBasisEquiv (n : ℕ) :
    {p : Nat.Partition n // IsBasisPartition p} ≃ {p : Nat.Partition n // IsBasisPartition p} where
  toFun p :=
    let ν := franklinDiagram (YoungDiagram.ofPartition p.1)
    have hcard : ν.card = n :=
      (card_franklinDiagram _).trans (YoungDiagram.card_ofPartition p.1)
    ⟨ν.toPartition hcard, by
      rw [isBasisPartition_iff, YoungDiagram.ofPartition_toPartition]
      exact isBasisDiagram_franklinDiagram ((isBasisPartition_iff p.1).mp p.2)⟩
  invFun p :=
    let ν := franklinDiagram (YoungDiagram.ofPartition p.1)
    have hcard : ν.card = n :=
      (card_franklinDiagram _).trans (YoungDiagram.card_ofPartition p.1)
    ⟨ν.toPartition hcard, by
      rw [isBasisPartition_iff, YoungDiagram.ofPartition_toPartition]
      exact isBasisDiagram_franklinDiagram ((isBasisPartition_iff p.1).mp p.2)⟩
  left_inv p := by
    apply Subtype.ext
    apply YoungDiagram.ofPartition_injective
    simp only [YoungDiagram.ofPartition_toPartition]
    exact franklinDiagram_involutive (YoungDiagram.ofPartition p.1)
  right_inv p := by
    apply Subtype.ext
    apply YoungDiagram.ofPartition_injective
    simp only [YoungDiagram.ofPartition_toPartition]
    exact franklinDiagram_involutive (YoungDiagram.ofPartition p.1)

/-! ### Combinatorial Proof of Theorem 3 via the Franklin Involution -/

private theorem isPureDurfee_iff_card_eq_durfee_sq (μ : YoungDiagram) :
    IsPureDurfee μ ↔ μ.card = μ.durfee ^ 2 := by
  rw [isPureDurfee_iff, card_eq_durfee_sq_add_sum_mult]
  constructor
  · rintro ⟨hr0, hb0⟩
    have hsum : ∑ l ∈ Finset.Icc 1 μ.durfee, l * (rightColMult μ l + bottomRowMult μ l) = 0 := by
      apply Finset.sum_eq_zero
      intro l _
      have hr : rightColMult μ l = 0 := by
        by_contra hne
        have hm : l ∈ rightBlockSet μ := (mem_rightBlockSet_iff μ l).mpr (Nat.pos_of_ne_zero hne)
        rw [hr0] at hm; exact Finset.notMem_empty l hm
      have hb : bottomRowMult μ l = 0 := by
        by_contra hne
        have hm : l ∈ bottomBlockSet μ := (mem_bottomBlockSet_iff μ l).mpr (Nat.pos_of_ne_zero hne)
        rw [hb0] at hm; exact Finset.notMem_empty l hm
      simp [hr, hb]
    omega
  · intro hcard
    have hsum : ∑ l ∈ Finset.Icc 1 μ.durfee, l * (rightColMult μ l + bottomRowMult μ l) = 0 := by
      omega
    rw [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ Nat.zero_le _)] at hsum
    refine ⟨Finset.eq_empty_iff_forall_notMem.mpr fun l hl ↦ ?_,
      Finset.eq_empty_iff_forall_notMem.mpr fun l hl ↦ ?_⟩
    · have hbd := rowLens_mem_bounds μ.durfeeRightArm_rowLen_zero_le
        (by rwa [rightBlockSet_def, List.mem_toFinset] at hl)
      have h0 := hsum l (Finset.mem_Icc.mpr hbd)
      have hpos := (mem_rightBlockSet_iff μ l).mp hl
      have : l * (rightColMult μ l + bottomRowMult μ l) > 0 :=
        Nat.mul_pos hbd.1 (by omega)
      omega
    · have hbd := rowLens_mem_bounds μ.durfeeBottomLeg_rowLen_zero_le
        (by rwa [bottomBlockSet_def, List.mem_toFinset] at hl)
      have h0 := hsum l (Finset.mem_Icc.mpr hbd)
      have hpos := (mem_bottomBlockSet_iff μ l).mp hl
      have : l * (rightColMult μ l + bottomRowMult μ l) > 0 :=
        Nat.mul_pos hbd.1 (by omega)
      omega

private theorem card_pureDurfee_partitions (n : ℕ) :
    (Finset.univ.filter fun p : Nat.Partition n ↦
      IsPureDurfee (YoungDiagram.ofPartition p)).card =
      if IsSquare n then 1 else 0 := by
  classical
  split_ifs with hsq
  · obtain ⟨k, hk⟩ := hsq
    have hk_sq : k ^ 2 = n := by rw [hk, sq]
    let μ₀ := YoungDiagram.ofDurfeeDecomp k ⊥ ⊥ (by simp) (by simp)
    have hc_bot : (⊥ : YoungDiagram).card = 0 := by
      rw [← YoungDiagram.sum_rowLens_eq_card]
      have hnil : (⊥ : YoungDiagram).rowLens = [] := by
        rw [List.eq_nil_iff_forall_not_mem]
        intro l hl
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hl
        have hp := YoungDiagram.pos_of_mem_rowLens ⊥ _ (List.getElem_mem hi)
        rw [YoungDiagram.get_rowLens] at hp
        exact YoungDiagram.notMem_bot (i, 0) (YoungDiagram.mem_iff_lt_rowLen.mpr hp)
      simp [hnil]
    have hcard₀ : μ₀.card = n := by
      rw [YoungDiagram.card_eq_durfee_sq_add, YoungDiagram.durfee_ofDurfeeDecomp,
        YoungDiagram.durfeeRightArm_ofDurfeeDecomp, YoungDiagram.durfeeBottomLeg_ofDurfeeDecomp,
        hc_bot, add_zero, add_zero]
      exact hk_sq
    let p₀ := μ₀.toPartition hcard₀
    have hsing : (Finset.univ.filter fun p : Nat.Partition n ↦
        IsPureDurfee (YoungDiagram.ofPartition p)) = {p₀} := by
      ext p
      rw [Finset.mem_filter, Finset.mem_singleton]
      constructor
      · rintro ⟨_, hpure⟩
        have hc := (isPureDurfee_iff_card_eq_durfee_sq (YoungDiagram.ofPartition p)).mp hpure
        rw [YoungDiagram.card_ofPartition] at hc
        have hdk : (YoungDiagram.ofPartition p).durfee = μ₀.durfee := by
          rw [YoungDiagram.durfee_ofDurfeeDecomp]
          nlinarith
        apply YoungDiagram.ofPartition_injective
        rw [YoungDiagram.ofPartition_toPartition]
        apply eq_of_durfee_mult_eq hdk
        · intro l hl1 hl2
          have hr0 := hpure.1
          have h1 : rightColMult (YoungDiagram.ofPartition p) l = 0 := by
            by_contra hne
            have hm : l ∈ rightBlockSet (YoungDiagram.ofPartition p) :=
              (mem_rightBlockSet_iff _ l).mpr (Nat.pos_of_ne_zero hne)
            rw [hr0] at hm; exact Finset.notMem_empty l hm
          have h2 : rightColMult μ₀ l = 0 := by
            dsimp only [μ₀]
            rw [rightColMult_def, YoungDiagram.durfeeRightArm_ofDurfeeDecomp, List.count_eq_zero]
            intro hmem
            have hp := YoungDiagram.pos_of_mem_rowLens _ _ hmem
            obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hmem
            rw [YoungDiagram.get_rowLens] at hp
            have hmem0 : (idx, 0) ∈ (⊥ : YoungDiagram) := YoungDiagram.mem_iff_lt_rowLen.mpr hp
            exact YoungDiagram.notMem_bot (idx, 0) hmem0
          rw [h1, h2]
        · intro l hl1 hl2
          have hb0 := hpure.2
          have h1 : bottomRowMult (YoungDiagram.ofPartition p) l = 0 := by
            by_contra hne
            have hm : l ∈ bottomBlockSet (YoungDiagram.ofPartition p) :=
              (mem_bottomBlockSet_iff _ l).mpr (Nat.pos_of_ne_zero hne)
            rw [hb0] at hm; exact Finset.notMem_empty l hm
          have h2 : bottomRowMult μ₀ l = 0 := by
            dsimp only [μ₀]
            rw [bottomRowMult_def, YoungDiagram.durfeeBottomLeg_ofDurfeeDecomp, List.count_eq_zero]
            intro hmem
            have hp := YoungDiagram.pos_of_mem_rowLens _ _ hmem
            obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hmem
            rw [YoungDiagram.get_rowLens] at hp
            have hmem0 : (idx, 0) ∈ (⊥ : YoungDiagram) := YoungDiagram.mem_iff_lt_rowLen.mpr hp
            exact YoungDiagram.notMem_bot (idx, 0) hmem0
          rw [h1, h2]
      · rintro rfl
        refine ⟨Finset.mem_univ _, ?_⟩
        rw [isPureDurfee_iff_card_eq_durfee_sq, YoungDiagram.ofPartition_toPartition, hcard₀,
          YoungDiagram.durfee_ofDurfeeDecomp, hk_sq]
    rw [hsing, Finset.card_singleton]
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro p _ hpure
    have hc := (isPureDurfee_iff_card_eq_durfee_sq (YoungDiagram.ofPartition p)).mp hpure
    rw [YoungDiagram.card_ofPartition, sq] at hc
    exact hsq ⟨(YoungDiagram.ofPartition p).durfee, hc⟩

/-- For any natural number `n`, the difference between the number of basis partitions of `n`
with even signature and the number of basis partitions of `n` with odd signature equals `1` if
`n` is a perfect square and `0` otherwise. -/
theorem theorem_3 (n : ℕ) :
    ((Finset.univ.filter fun p : Nat.Partition n ↦
        IsBasisPartition p ∧ Even (partSignature p)).card : ℤ) -
      ((Finset.univ.filter fun p : Nat.Partition n ↦
        IsBasisPartition p ∧ Odd (partSignature p)).card : ℤ) =
      if IsSquare n then 1 else 0 := by
  classical
  set E := Finset.univ.filter fun p : Nat.Partition n ↦
    IsBasisPartition p ∧ Even (partSignature p)
  set O := Finset.univ.filter fun p : Nat.Partition n ↦
    IsBasisPartition p ∧ Odd (partSignature p)
  set E_np := E.filter fun p ↦ ¬ IsPureDurfee (YoungDiagram.ofPartition p)
  set E_p := E.filter fun p ↦ IsPureDurfee (YoungDiagram.ofPartition p)
  set O_np := O.filter fun p ↦ ¬ IsPureDurfee (YoungDiagram.ofPartition p)
  set O_p := O.filter fun p ↦ IsPureDurfee (YoungDiagram.ofPartition p)
  have hE_split : E.card = E_p.card + E_np.card :=
    (Finset.card_filter_add_card_filter_not (s := E)
      (p := fun p ↦ IsPureDurfee (YoungDiagram.ofPartition p))).symm
  have hO_split : O.card = O_p.card + O_np.card :=
    (Finset.card_filter_add_card_filter_not (s := O)
      (p := fun p ↦ IsPureDurfee (YoungDiagram.ofPartition p))).symm
  have hOp_zero : O_p.card = 0 := by
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro p hp hpure
    have hbasis : IsBasisDiagram (YoungDiagram.ofPartition p) :=
      (isBasisPartition_iff p).mp (Finset.mem_filter.mp hp).2.1
    have hodd : Odd (partSignature p) := (Finset.mem_filter.mp hp).2.2
    have hsig0 : partSignature p = 0 := by
      rw [partSignature_def, signature_eq_bottomDistinctCount hbasis, bottomDistinctCount_def,
        ← bottomBlockSet_def, hpure.2, Finset.card_empty]
    rw [hsig0] at hodd
    exact Nat.not_odd_zero hodd
  have hEp_eq : E_p = Finset.univ.filter fun p : Nat.Partition n ↦
      IsPureDurfee (YoungDiagram.ofPartition p) := by
    ext p
    simp only [E_p, E, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · exact fun h ↦ h.2
    · intro hpure
      have hbasis : IsBasisDiagram (YoungDiagram.ofPartition p) := by
        rw [isBasisDiagram_iff_basisChar, basisChar_iff]
        intro l hlR _
        have hm : l ∈ rightBlockSet (YoungDiagram.ofPartition p) := by
          rwa [rightBlockSet_def, List.mem_toFinset]
        rw [hpure.1] at hm
        exact absurd hm (Finset.notMem_empty l)
      have hsig0 : partSignature p = 0 := by
        rw [partSignature_def, signature_eq_bottomDistinctCount hbasis, bottomDistinctCount_def,
          ← bottomBlockSet_def, hpure.2, Finset.card_empty]
      exact ⟨⟨(isBasisPartition_iff p).mpr hbasis, hsig0 ▸ Even.zero⟩, hpure⟩
  have hbij_np : E_np.card = O_np.card := by
    refine Finset.card_bij
      (fun p hp ↦
        (franklinBasisEquiv n ⟨p, (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2.1⟩).1)
      ?_ ?_ ?_
    · intro p hp
      have hp1 := Finset.mem_filter.mp hp
      have hpE := Finset.mem_filter.mp hp1.1
      have hbasis : IsBasisDiagram (YoungDiagram.ofPartition p) :=
        (isBasisPartition_iff p).mp hpE.2.1
      set q := (franklinBasisEquiv n ⟨p, hpE.2.1⟩).1
      have hq_diag : YoungDiagram.ofPartition q = franklinDiagram (YoungDiagram.ofPartition p) := by
        simp only [q, franklinBasisEquiv, Equiv.coe_fn_mk, YoungDiagram.ofPartition_toPartition]
      have hq_not_pure : ¬ IsPureDurfee (YoungDiagram.ofPartition q) := by
        rw [hq_diag, isPureDurfee_iff_card_eq_durfee_sq, card_franklinDiagram,
          durfee_franklinDiagram, ← isPureDurfee_iff_card_eq_durfee_sq]
        exact hp1.2
      have hq_odd : Odd (partSignature q) := by
        rw [← Nat.not_even_iff_odd, partSignature_def, hq_diag,
          even_signature_franklinDiagram_iff hbasis hp1.2, ← partSignature_def]
        exact fun hnot ↦ hnot hpE.2.2
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, (franklinBasisEquiv n ⟨p, hpE.2.1⟩).2, hq_odd⟩,
          hq_not_pure⟩
    · intro p₁ hp₁ p₂ hp₂ heq
      have hb1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hp₁).1).2.1
      have hb2 := (Finset.mem_filter.mp (Finset.mem_filter.mp hp₂).1).2.1
      have hsub : (⟨p₁, hb1⟩ : {p : Nat.Partition n // IsBasisPartition p}) = ⟨p₂, hb2⟩ :=
        (franklinBasisEquiv n).injective (Subtype.ext heq)
      exact congrArg Subtype.val hsub
    · intro q hq
      have hq1 := Finset.mem_filter.mp hq
      have hqO := Finset.mem_filter.mp hq1.1
      have hbasis_q : IsBasisDiagram (YoungDiagram.ofPartition q) :=
        (isBasisPartition_iff q).mp hqO.2.1
      set p := (franklinBasisEquiv n ⟨q, hqO.2.1⟩).1
      have hp_basis : IsBasisPartition p := (franklinBasisEquiv n ⟨q, hqO.2.1⟩).2
      have hp_diag : YoungDiagram.ofPartition p = franklinDiagram (YoungDiagram.ofPartition q) := by
        simp only [p, franklinBasisEquiv, Equiv.coe_fn_mk, YoungDiagram.ofPartition_toPartition]
      have hp_not_pure : ¬ IsPureDurfee (YoungDiagram.ofPartition p) := by
        rw [hp_diag, isPureDurfee_iff_card_eq_durfee_sq, card_franklinDiagram,
          durfee_franklinDiagram, ← isPureDurfee_iff_card_eq_durfee_sq]
        exact hq1.2
      have hp_even : Even (partSignature p) := by
        rw [partSignature_def, hp_diag, even_signature_franklinDiagram_iff hbasis_q hq1.2,
          ← partSignature_def, Nat.not_even_iff_odd]
        exact hqO.2.2
      have hp_mem : p ∈ E_np := Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp_basis, hp_even⟩, hp_not_pure⟩
      refine ⟨p, hp_mem, ?_⟩
      have hinv := (franklinBasisEquiv n).left_inv ⟨q, hqO.2.1⟩
      exact congrArg Subtype.val hinv
  rw [hE_split, hO_split, hOp_zero, zero_add, hbij_np, hEp_eq, card_pureDurfee_partitions]
  split_ifs <;> push_cast <;> ring

/-- Integer-indexed parity balance identity: for every `n : ℤ` (extending partition counts by
`0` for `n < 0`), the difference between even-signature and odd-signature basis partition counts
equals `1` if `IsSquare n` and `0` otherwise. -/
theorem theorem_3_int (n : ℤ) :
    (if 0 ≤ n then
        ((Finset.univ.filter fun p : Nat.Partition n.toNat ↦
            IsBasisPartition p ∧ Even (partSignature p)).card : ℤ) -
          ((Finset.univ.filter fun p : Nat.Partition n.toNat ↦
            IsBasisPartition p ∧ Odd (partSignature p)).card : ℤ)
      else 0) =
      if IsSquare n then 1 else 0 := by
  classical
  by_cases hn : 0 ≤ n
  · simp only [hn, ↓reduceIte, theorem_3 n.toNat]
    have hiff : IsSquare n.toNat ↔ IsSquare n := by
      constructor
      · rintro ⟨k, hk⟩
        refine ⟨(k : ℤ), ?_⟩
        have hn_eq : ((n.toNat : ℕ) : ℤ) = n := Int.toNat_of_nonneg hn
        rw [← hn_eq, hk]
        push_cast
        rfl
      · rintro ⟨k, hk⟩
        refine ⟨k.natAbs, ?_⟩
        have h1 : (n.toNat : ℤ) = (k.natAbs * k.natAbs : ℕ) := by
          rw [Int.toNat_of_nonneg hn, hk]
          push_cast
          rcases le_or_gt 0 k with hk0 | hk0
          · rw [abs_of_nonneg hk0]
          · rw [abs_of_neg hk0]; ring
        exact_mod_cast h1
    simp [hiff]
  · simp only [hn, ↓reduceIte]
    have hnot : ¬ IsSquare n := by
      rintro ⟨k, rfl⟩
      exact hn (mul_self_nonneg k)
    simp [hnot]

/-! ### Conjugation as an Involution on Basis Partitions -/

/-- Transposing a Young diagram preserves `IsBasisDiagram`. -/
theorem isBasisDiagram_transpose (μ : YoungDiagram) :
    IsBasisDiagram μ.transpose ↔ IsBasisDiagram μ := by
  rw [isBasisDiagram_iff_basisChar, isBasisDiagram_iff_basisChar, basisChar_iff, basisChar_iff,
    YoungDiagram.durfeeRightArm_transpose,
    show μ.transpose.durfeeBottomLeg = μ.durfeeRightArm by
      have h := YoungDiagram.durfeeRightArm_transpose μ.transpose
      rw [YoungDiagram.transpose_transpose] at h
      exact h.symm]
  exact ⟨fun H l hR hB ↦ H l hB hR, fun H l hB hR ↦ H l hR hB⟩

/-- Conjugating a partition preserves `IsBasisPartition`. -/
theorem isBasisPartition_conjugate {n : ℕ} (p : Nat.Partition n) :
    IsBasisPartition p.conjugate ↔ IsBasisPartition p := by
  rw [isBasisPartition_iff, isBasisPartition_iff, YoungDiagram.ofPartition_conjugate]
  exact isBasisDiagram_transpose (YoungDiagram.ofPartition p)

/-- Self-inverse conjugation equivalence on basis partitions of `n`. -/
def basisConjugateEquiv (n : ℕ) :
    {p : Nat.Partition n // IsBasisPartition p} ≃ {p : Nat.Partition n // IsBasisPartition p} where
  toFun p := ⟨p.1.conjugate, (isBasisPartition_conjugate p.1).mpr p.2⟩
  invFun p := ⟨p.1.conjugate, (isBasisPartition_conjugate p.1).mpr p.2⟩
  left_inv p := Subtype.ext (Nat.Partition.conjugate_conjugate p.1)
  right_inv p := Subtype.ext (Nat.Partition.conjugate_conjugate p.1)

/-- A basis partition equals its conjugate if and only if its Ferrers diagram is a pure Durfee
square. -/
theorem conjugate_eq_self_iff_isPureDurfee {n : ℕ} {p : Nat.Partition n}
    (hp : IsBasisPartition p) :
    p.conjugate = p ↔ IsPureDurfee (YoungDiagram.ofPartition p) := by
  set μ := YoungDiagram.ofPartition p
  have hbasis : IsBasisDiagram μ := (isBasisPartition_iff p).mp hp
  have hchar := (basisChar_iff μ).mp ((isBasisDiagram_iff_basisChar μ).mp hbasis)
  constructor
  · intro hconj
    have htr : μ.transpose = μ := by
      rw [← YoungDiagram.ofPartition_conjugate, hconj]
    have harm : μ.durfeeBottomLeg = μ.durfeeRightArm := by
      rw [← YoungDiagram.durfeeRightArm_transpose, htr]
    rw [isPureDurfee_iff]
    refine ⟨Finset.eq_empty_iff_forall_notMem.mpr fun l hl ↦ ?_,
      Finset.eq_empty_iff_forall_notMem.mpr fun l hl ↦ ?_⟩
    · rw [rightBlockSet_def, List.mem_toFinset] at hl
      exact hchar l hl (harm ▸ hl)
    · rw [bottomBlockSet_def, List.mem_toFinset] at hl
      exact hchar l (harm.symm ▸ hl) hl
  · intro hpure
    apply YoungDiagram.ofPartition_injective
    rw [YoungDiagram.ofPartition_conjugate]
    apply eq_of_durfee_mult_eq (YoungDiagram.durfee_transpose μ)
    · intro l _ _
      have hr0 : rightColMult μ.transpose l = 0 := by
        rw [rightColMult_def, YoungDiagram.durfeeRightArm_transpose, ← bottomRowMult_def]
        by_contra hne
        have hm : l ∈ bottomBlockSet μ := (mem_bottomBlockSet_iff μ l).mpr (Nat.pos_of_ne_zero hne)
        rw [hpure.2] at hm; exact Finset.notMem_empty l hm
      have hr1 : rightColMult μ l = 0 := by
        by_contra hne
        have hm : l ∈ rightBlockSet μ := (mem_rightBlockSet_iff μ l).mpr (Nat.pos_of_ne_zero hne)
        rw [hpure.1] at hm; exact Finset.notMem_empty l hm
      rw [hr0, hr1]
    · intro l _ _
      have hb0 : bottomRowMult μ.transpose l = 0 := by
        have harm : μ.transpose.durfeeBottomLeg = μ.durfeeRightArm := by
          have h := YoungDiagram.durfeeRightArm_transpose μ.transpose
          rw [YoungDiagram.transpose_transpose] at h
          exact h.symm
        rw [bottomRowMult_def, harm, ← rightColMult_def]
        by_contra hne
        have hm : l ∈ rightBlockSet μ := (mem_rightBlockSet_iff μ l).mpr (Nat.pos_of_ne_zero hne)
        rw [hpure.1] at hm; exact Finset.notMem_empty l hm
      have hb1 : bottomRowMult μ l = 0 := by
        by_contra hne
        have hm : l ∈ bottomBlockSet μ := (mem_bottomBlockSet_iff μ l).mpr (Nat.pos_of_ne_zero hne)
        rw [hpure.2] at hm; exact Finset.notMem_empty l hm
      rw [hb0, hb1]

/-- The total number $b(n)$ of basis partitions of $n$ is odd if and only if $n$ is a perfect
square. -/
theorem odd_basisTotalCount_iff_isSquare (n : ℕ) :
    Odd (basisTotalCount n) ↔ IsSquare n := by
  classical
  have hsplit : basisTotalCount n =
      (Finset.univ.filter fun p : Nat.Partition n ↦
        IsBasisPartition p ∧ Even (partSignature p)).card +
      (Finset.univ.filter fun p : Nat.Partition n ↦
        IsBasisPartition p ∧ Odd (partSignature p)).card := by
    rw [basisTotalCount_def]
    have h := Finset.card_filter_add_card_filter_not
      (s := Finset.univ.filter fun p : Nat.Partition n ↦ IsBasisPartition p)
      (p := fun p : Nat.Partition n ↦ Even (partSignature p))
    rw [Finset.filter_filter, Finset.filter_filter] at h
    have hset : Finset.univ.filter (fun p : Nat.Partition n ↦
        IsBasisPartition p ∧ ¬ Even (partSignature p)) =
        Finset.univ.filter (fun p : Nat.Partition n ↦
          IsBasisPartition p ∧ Odd (partSignature p)) := by
      ext p; simp [Nat.not_even_iff_odd]
    rw [hset] at h
    exact h.symm
  have hdiff := theorem_3 n
  set e := (Finset.univ.filter fun p : Nat.Partition n ↦
    IsBasisPartition p ∧ Even (partSignature p)).card
  set o := (Finset.univ.filter fun p : Nat.Partition n ↦
    IsBasisPartition p ∧ Odd (partSignature p)).card
  rw [hsplit]
  split_ifs at hdiff with hsq
  · have he : e = o + 1 := by omega
    simp only [hsq, iff_true, he]
    exact ⟨o, by ring⟩
  · have he : e = o := by omega
    simp only [hsq, iff_false, Nat.not_odd_iff_even, he]
    exact ⟨o, by ring⟩

/-- When $n$ is not a perfect square, the total number $b(n)$ of basis partitions of $n$ is
even. -/
theorem even_basisTotalCount_of_not_isSquare {n : ℕ} (hn : ¬ IsSquare n) :
    Even (basisTotalCount n) := by
  rw [← Nat.not_odd_iff_even, odd_basisTotalCount_iff_isSquare]
  exact hn

end Papers.arxiv_2507_14734
