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

public import Papers.arxiv_2506_20556.Defs
public import Papers.arxiv_2506_20556.Examples

import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# Flag Shifting, Left-Shifted Independent Sets, and Termination

The `(i, j)`-shifting operator on finite subsets, general flags `SetFlag V T`, 2-flags
`TwoFlag V a b`, and independent flag families, together with left-shiftedness and termination of
iterated left-shifting (Philipp Heering, arXiv:2506.20556v1):

1. **Subset shifting (`shiftSet`)**: replacing `i` by `j` when `i ∈ A` and `j ∉ A`, proving
   cardinality preservation, inclusion monotonicity, idempotence, intersection-size
   non-decrease, and preservation of non-opposition (`not_areOppositeSets_shiftSet`).
2. **Flag shifting (`SetFlag.shift`, `TwoFlag.shift`)**: preservation of flag non-opposition
   (`SetFlag.not_opposite_shift`, `TwoFlag.not_opposite_shift`) and the `n = 4, T = {2}`
   counterexample showing that opposite flags need not remain opposite under shifting
   (`exists_opposite_not_opposite_shift`).
3. **Family shifting (`SetFlag.shiftFamily`, `TwoFlag.shiftFamily`)**: preservation of
   independence and cardinality under `S_{i, j}` (`SetFlag.isIndepSet_shiftFamily`,
   `SetFlag.card_shiftFamily`, `TwoFlag.isIndepSet_shiftFamily`, `TwoFlag.card_shiftFamily`).
4. **Left-shiftedness and termination (`SetFlag.IsLeftShifted`, `TwoFlag.IsLeftShifted`)**:
   closedness under individual left-shifts (`SetFlag.mem_of_isLeftShifted`,
   `TwoFlag.mem_of_isLeftShifted`), existence of a left-shifted independent set of equal
   cardinality via coordinate-sum descent (`SetFlag.exists_isLeftShifted_isIndepSet`,
   `TwoFlag.exists_isLeftShifted_isIndepSet`,
   `TwoFlag.exists_isLeftShifted_isNIndepSet_indepNum`), and left-shiftedness of
   `TwoFlag.metschExample n a b 0` (`TwoFlag.isLeftShifted_metschExample_zero`).

## Main declarations

- **Subset shifting**: `shiftSet`, `shiftSet_def`, `shiftSet_of_mem_of_notMem`,
  `shiftSet_of_not`, `shiftSet_self`, `shiftSet_idem`, `card_shiftSet`, `shiftSet_mono`,
  `card_inter_le_card_inter_shiftSet`, `not_areOppositeSets_shiftSet`.
- **Flag shifting**: `SetFlag.shift`, `TwoFlag.shift`, `SetFlag.not_opposite_shift`,
  `TwoFlag.not_opposite_shift`, `exists_opposite_not_opposite_shift`.
- **Family shifting**: `SetFlag.shiftInFamily`, `SetFlag.shiftFamily`,
  `SetFlag.isIndepSet_shiftFamily`, `SetFlag.card_shiftFamily`, `TwoFlag.shiftInFamily`,
  `TwoFlag.shiftFamily`, `TwoFlag.isIndepSet_shiftFamily`, `TwoFlag.card_shiftFamily`.
- **Left-shiftedness**: `SetFlag.IsLeftShifted`, `TwoFlag.IsLeftShifted`,
  `SetFlag.mem_of_isLeftShifted`, `TwoFlag.mem_of_isLeftShifted`,
  `SetFlag.exists_isLeftShifted_isIndepSet`, `TwoFlag.exists_isLeftShifted_isIndepSet`,
  `TwoFlag.exists_isLeftShifted_isNIndepSet_indepNum`,
  `TwoFlag.isLeftShifted_metschExample_zero`.

## Source correspondence

Corresponds to `EKR_flags_1,n-3_Heering.tex` (arXiv:2506.20556v1):
- Section 2.2, `\label{D: shift}` (Definition 2.8, lines 283–289): `shiftSet`.
- Section 2.2, `\label{D: shift of flag}` (Definition 2.9, lines 297–307): `SetFlag.shift`,
  `TwoFlag.shift`, `SetFlag.shiftInFamily`, `SetFlag.shiftFamily`, `TwoFlag.shiftInFamily`,
  `TwoFlag.shiftFamily`.
- Section 2.2, `\label{L: S(f) and S(f') non-opp}` (Lemma 2.10, lines 317–324):
  `SetFlag.not_opposite_shift` and `TwoFlag.not_opposite_shift`.
- Section 2.2, line 327 (non-preservation of opposition under shifting):
  `exists_opposite_not_opposite_shift`.
- Section 2.2, Lemma 2.11 (lines 330–367): `SetFlag.isIndepSet_shiftFamily`,
  `SetFlag.card_shiftFamily`, `TwoFlag.isIndepSet_shiftFamily`, `TwoFlag.card_shiftFamily`.
- Section 2.2, lines 370–371 and `\label{L: left-shift}` (Lemma 2.12, lines 377–380):
  `SetFlag.IsLeftShifted`, `TwoFlag.IsLeftShifted`, `SetFlag.mem_of_isLeftShifted`,
  `TwoFlag.mem_of_isLeftShifted`, `SetFlag.exists_isLeftShifted_isIndepSet`,
  `TwoFlag.exists_isLeftShifted_isIndepSet`, and
  `TwoFlag.exists_isLeftShifted_isNIndepSet_indepNum`.
- Section 3, `\label{R: weight of examples}` (Remark 3.2, line 405):
  `TwoFlag.isLeftShifted_metschExample_zero`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2506_20556

open Finset Function SimpleGraph

/-! ### 1. Subset Shifting -/

section SubsetShift

variable {V : Type*} [DecidableEq V]

/-- The `(i, j)`-shift `S_{i, j}(A)` of a finite subset `A`: replaces `i` by `j` when `i ∈ A` and
`j ∉ A`, and leaves `A` unchanged otherwise. -/
def shiftSet (i j : V) (A : Finset V) : Finset V :=
  if i ∈ A ∧ j ∉ A then insert j (A.erase i) else A

/-- Definitional unfolding of `shiftSet`. -/
theorem shiftSet_def (i j : V) (A : Finset V) :
    shiftSet i j A = if i ∈ A ∧ j ∉ A then insert j (A.erase i) else A := rfl

/-- Evaluation of `shiftSet i j A` when `i ∈ A` and `j ∉ A`. -/
theorem shiftSet_of_mem_of_notMem {i j : V} {A : Finset V} (hi : i ∈ A) (hj : j ∉ A) :
    shiftSet i j A = insert j (A.erase i) :=
  ite_eq_left_iff.mpr fun hnot ↦ absurd ⟨hi, hj⟩ hnot

/-- Evaluation of `shiftSet i j A` when `¬ (i ∈ A ∧ j ∉ A)`. -/
theorem shiftSet_of_not {i j : V} {A : Finset V} (h : ¬ (i ∈ A ∧ j ∉ A)) :
    shiftSet i j A = A :=
  ite_eq_right_iff.mpr fun hm ↦ absurd hm h

/-- Shifting with `j = i` is the identity. -/
@[simp, grind =] theorem shiftSet_self (i : V) (A : Finset V) : shiftSet i i A = A :=
  ite_eq_right_iff.mpr fun h ↦ absurd h.1 h.2

/-- `shiftSet i j` is idempotent. -/
@[simp, grind =] theorem shiftSet_idem (i j : V) (A : Finset V) :
    shiftSet i j (shiftSet i j A) = shiftSet i j A := by
  by_cases h : i ∈ A ∧ j ∉ A
  · rw [shiftSet_of_mem_of_notMem h.1 h.2, shiftSet_of_not]
    intro h'
    exact h'.2 (Finset.mem_insert_self j _)
  · rw [shiftSet_of_not h, shiftSet_of_not h]

/-- If `shiftSet i j A ≠ A`, then `i ∈ A` and `j ∉ A`. -/
theorem mem_and_notMem_of_shiftSet_ne {i j : V} {A : Finset V} (hne : shiftSet i j A ≠ A) :
    i ∈ A ∧ j ∉ A := by
  by_contra h
  exact hne (shiftSet_of_not h)

/-- When `shiftSet i j A ≠ A`, `j` belongs to `shiftSet i j A` and `i` does not. -/
theorem mem_and_notMem_shiftSet_of_ne {i j : V} {A : Finset V} (hne : shiftSet i j A ≠ A) :
    j ∈ shiftSet i j A ∧ i ∉ shiftSet i j A := by
  obtain ⟨hi, hj⟩ := mem_and_notMem_of_shiftSet_ne hne
  have hij : i ≠ j := fun heq ↦ hj (heq ▸ hi)
  rw [shiftSet_of_mem_of_notMem hi hj]
  refine ⟨Finset.mem_insert_self j _, ?_⟩
  simp [hij]

/-- Shifting preserves subset cardinality. -/
@[simp, grind =] theorem card_shiftSet (i j : V) (A : Finset V) :
    (shiftSet i j A).card = A.card := by
  by_cases h : i ∈ A ∧ j ∉ A
  · rw [shiftSet_of_mem_of_notMem h.1 h.2,
      Finset.card_insert_of_notMem (by simp [h.2]), Finset.card_erase_add_one h.1]
  · rw [shiftSet_of_not h]

/-- Shifting is monotone with respect to subset inclusion. -/
theorem shiftSet_mono {i j : V} {A B : Finset V} (hAB : A ⊆ B) :
    shiftSet i j A ⊆ shiftSet i j B := by
  by_cases hA : i ∈ A ∧ j ∉ A <;> by_cases hB : i ∈ B ∧ j ∉ B
  · rw [shiftSet_of_mem_of_notMem hA.1 hA.2, shiftSet_of_mem_of_notMem hB.1 hB.2]
    exact Finset.insert_subset_insert j (Finset.erase_subset_erase i hAB)
  · rw [shiftSet_of_mem_of_notMem hA.1 hA.2, shiftSet_of_not hB]
    have hjB : j ∈ B := by
      by_contra hjB
      exact hB ⟨hAB hA.1, hjB⟩
    exact Finset.insert_subset hjB ((Finset.erase_subset i A).trans hAB)
  · rw [shiftSet_of_not hA, shiftSet_of_mem_of_notMem hB.1 hB.2]
    intro x hx
    by_cases hxi : x = i
    · subst hxi
      have hjA : j ∈ A := by
        by_contra hjA
        exact hA ⟨hx, hjA⟩
      exact False.elim (hB.2 (hAB hjA))
    · exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hxi, hAB hx⟩)
  · rw [shiftSet_of_not hA, shiftSet_of_not hB]
    exact hAB

/-- If `shiftSet i j A = shiftSet i j B` and `shiftSet i j A ≠ A` and `shiftSet i j B ≠ B`, then
`A = B`. -/
theorem eq_of_shiftSet_eq_of_ne {i j : V} {A B : Finset V}
    (heq : shiftSet i j A = shiftSet i j B)
    (hA : shiftSet i j A ≠ A) (hB : shiftSet i j B ≠ B) : A = B := by
  obtain ⟨hiA, hjA⟩ := mem_and_notMem_of_shiftSet_ne hA
  obtain ⟨hiB, hjB⟩ := mem_and_notMem_of_shiftSet_ne hB
  rw [shiftSet_of_mem_of_notMem hiA hjA, shiftSet_of_mem_of_notMem hiB hjB] at heq
  have herase : A.erase i = B.erase i := by
    ext x
    by_cases hxj : x = j
    · subst hxj
      simp [hjA, hjB]
    · have hmem := Finset.ext_iff.mp heq x
      simpa [Finset.mem_insert, hxj] using hmem
  calc A = insert i (A.erase i) := (Finset.insert_erase hiA).symm
    _ = insert i (B.erase i) := by rw [herase]
    _ = B := Finset.insert_erase hiB

/-- Shifting does not decrease the intersection size of any two subsets. -/
theorem card_inter_le_card_inter_shiftSet (i j : V) (A B : Finset V) :
    (A ∩ B).card ≤ (shiftSet i j A ∩ shiftSet i j B).card := by
  by_cases hcase : i ∈ A ∩ B ∧ j ∉ A ∩ B
  · obtain ⟨hiAB, hjAB⟩ := hcase
    obtain ⟨hiA, hiB⟩ := Finset.mem_inter.mp hiAB
    let f : V → V := fun x ↦ if x = i then j else x
    have hf_sub : (A ∩ B).image f ⊆ shiftSet i j A ∩ shiftSet i j B := by
      intro y hy
      obtain ⟨x, hxAB, rfl⟩ := Finset.mem_image.mp hy
      obtain ⟨hxA, hxB⟩ := Finset.mem_inter.mp hxAB
      rcases eq_or_ne x i with rfl | hxi
      · simp only [f, ↓reduceIte, Finset.mem_inter]
        constructor
        · by_cases hjA : j ∈ A
          · have hnot : ¬ (x ∈ A ∧ j ∉ A) := fun h ↦ h.2 hjA
            rwa [shiftSet_of_not hnot]
          · rw [shiftSet_of_mem_of_notMem hiA hjA]
            exact Finset.mem_insert_self j _
        · by_cases hjB : j ∈ B
          · have hnot : ¬ (x ∈ B ∧ j ∉ B) := fun h ↦ h.2 hjB
            rwa [shiftSet_of_not hnot]
          · rw [shiftSet_of_mem_of_notMem hiB hjB]
            exact Finset.mem_insert_self j _
      · simp only [f, hxi, ↓reduceIte, Finset.mem_inter]
        constructor
        · by_cases hA : i ∈ A ∧ j ∉ A
          · rw [shiftSet_of_mem_of_notMem hA.1 hA.2]
            exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hxi, hxA⟩)
          · rwa [shiftSet_of_not hA]
        · by_cases hB : i ∈ B ∧ j ∉ B
          · rw [shiftSet_of_mem_of_notMem hB.1 hB.2]
            exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hxi, hxB⟩)
          · rwa [shiftSet_of_not hB]
    have hf_inj : Set.InjOn f ((A ∩ B : Finset V) : Set V) := by
      intro x hx y hy hxy
      simp only [Finset.mem_coe] at hx hy
      simp only [f] at hxy
      split_ifs at hxy with hxi hyi hyi
      · exact hxi.trans hyi.symm
      · exact False.elim (hjAB (hxy ▸ hy))
      · exact False.elim (hjAB (hxy.symm ▸ hx))
      · exact hxy
    calc (A ∩ B).card = ((A ∩ B).image f).card := (Finset.card_image_of_injOn hf_inj).symm
      _ ≤ (shiftSet i j A ∩ shiftSet i j B).card := Finset.card_le_card hf_sub
  · have intro_sub : A ∩ B ⊆ shiftSet i j A ∩ shiftSet i j B := by
      intro x hx
      obtain ⟨hxA, hxB⟩ := Finset.mem_inter.mp hx
      by_cases hxi : x = i
      · subst hxi
        have hjAB : j ∈ A ∩ B := by
          by_contra hjAB
          exact hcase ⟨hx, hjAB⟩
        obtain ⟨hjA, hjB⟩ := Finset.mem_inter.mp hjAB
        rw [shiftSet_of_not (fun h ↦ h.2 hjA), shiftSet_of_not (fun h ↦ h.2 hjB)]
        exact hx
      · simp only [Finset.mem_inter]
        constructor
        · by_cases hA : i ∈ A ∧ j ∉ A
          · rw [shiftSet_of_mem_of_notMem hA.1 hA.2]
            exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hxi, hxA⟩)
          · rwa [shiftSet_of_not hA]
        · by_cases hB : i ∈ B ∧ j ∉ B
          · rw [shiftSet_of_mem_of_notMem hB.1 hB.2]
            exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hxi, hxB⟩)
          · rwa [shiftSet_of_not hB]
    exact Finset.card_le_card intro_sub

/-- On a finite ground type, shifting preserves non-opposition of subsets. -/
theorem not_areOppositeSets_shiftSet [Finite V] (i j : V) {A B : Finset V}
    (hnopp : ¬ AreOppositeSets V A B) :
    ¬ AreOppositeSets V (shiftSet i j A) (shiftSet i j B) :=
  not_areOppositeSets_of_card_inter_le (card_shiftSet i j A) (card_shiftSet i j B) hnopp
    (card_inter_le_card_inter_shiftSet i j A B)

end SubsetShift

/-! ### 2. Flag Shifting on `SetFlag` and `TwoFlag` -/

section FlagShift

variable {V : Type*} [DecidableEq V]

/-- The `(i, j)`-shift `S_{i, j}(f)` of a general flag `f : SetFlag V T`. -/
def SetFlag.shift {T : Finset ℕ} (i j : V) (f : SetFlag V T) : SetFlag V T where
  members := f.members.image (shiftSet i j)
  isChain := by
    intro X hX Y hY _
    obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hX
    obtain ⟨B, hB, rfl⟩ := Finset.mem_image.mp hY
    by_cases hAB : A = B
    · subst hAB; exact Or.inl Subset.rfl
    · exact (f.isChain hA hB hAB).imp shiftSet_mono shiftSet_mono
  card_mem_iff k := by
    simp only [Finset.mem_image, exists_exists_and_eq_and, card_shiftSet]
    exact f.card_mem_iff k

@[simp, grind =] theorem SetFlag.shift_members {T : Finset ℕ} (i j : V) (f : SetFlag V T) :
    (f.shift i j).members = f.members.image (shiftSet i j) := rfl

@[simp, grind =] theorem SetFlag.shift_self {T : Finset ℕ} (i : V) (f : SetFlag V T) :
    f.shift i i = f := by
  ext X
  simp [SetFlag.shift_members]

@[simp, grind =] theorem SetFlag.shift_idem {T : Finset ℕ} (i j : V) (f : SetFlag V T) :
    (f.shift i j).shift i j = f.shift i j := by
  ext X
  simp [SetFlag.shift_members, Finset.image_image, Function.comp_def]

/-- If `f` and `f'` are non-opposite flags on a finite type `V`, then `f.shift i j` and
`f'.shift i j` are also non-opposite. -/
theorem SetFlag.not_opposite_shift [Finite V] {T : Finset ℕ} (i j : V) {f f' : SetFlag V T}
    (hnopp : ¬ f.Opposite f') : ¬ (f.shift i j).Opposite (f'.shift i j) := by
  rw [SetFlag.opposite_def] at hnopp ⊢
  push Not at hnopp ⊢
  obtain ⟨A, hA, A', hA', hAA'⟩ := hnopp
  exact ⟨shiftSet i j A, Finset.mem_image_of_mem _ hA,
    shiftSet i j A', Finset.mem_image_of_mem _ hA',
    not_areOppositeSets_shiftSet i j hAA'⟩

/-- Shifting preserves non-adjacency in `setFlagGraph V T` when `V` is finite. -/
theorem not_setFlagGraph_adj_shift [Finite V] {T : Finset ℕ} (i j : V) {f f' : SetFlag V T}
    (hnadj : ¬ (setFlagGraph V T).Adj f f') :
    ¬ (setFlagGraph V T).Adj (f.shift i j) (f'.shift i j) := by
  by_cases heq : f = f'
  · subst heq; simp
  · rw [setFlagGraph_adj] at hnadj ⊢
    exact fun h ↦ hnadj ⟨heq, by
      by_contra hopp
      exact SetFlag.not_opposite_shift i j hopp h.2⟩

/-- Counterexample showing that opposite flags need not remain opposite after shifting: on `Fin 4`
with `T = {2}`, the flags `({0, 1})` and `({2, 3})` are opposite, whereas their `(2, 1)`-shifts
`({0, 1})` and `({1, 3})` are non-opposite. -/
theorem exists_opposite_not_opposite_shift :
    ∃ (f₁ f₂ : SetFlag (Fin 4) {2}) (i j : Fin 4),
      f₁.Opposite f₂ ∧ ¬ (f₁.shift i j).Opposite (f₂.shift i j) := by
  let S₁ : Finset (Fin 4) := {0, 1}
  let S₂ : Finset (Fin 4) := {2, 3}
  have hS₁ : S₁.card = 2 := by decide
  have hS₂ : S₂.card = 2 := by decide
  let f₁ : SetFlag (Fin 4) {2} := (SetFlag.singletonEquiv (Fin 4) 2).symm ⟨S₁, hS₁⟩
  let f₂ : SetFlag (Fin 4) {2} := (SetFlag.singletonEquiv (Fin 4) 2).symm ⟨S₂, hS₂⟩
  refine ⟨f₁, f₂, 2, 1, ?_, ?_⟩
  · rw [← SetFlag.singletonEquiv_opposite_iff 2 f₁ f₂]
    simp only [f₁, f₂, Equiv.apply_symm_apply, areOppositeSets_iff_disjoint_or_union_eq_univ]
    left
    decide
  · intro hopp
    have hmem₁ : shiftSet (2 : Fin 4) 1 S₁ ∈ (f₁.shift 2 1).members :=
      Finset.mem_image_of_mem _ (by simp [f₁])
    have hmem₂ : shiftSet (2 : Fin 4) 1 S₂ ∈ (f₂.shift 2 1).members :=
      Finset.mem_image_of_mem _ (by simp [f₂])
    have hsets := hopp hmem₁ hmem₂
    rw [areOppositeSets_iff_disjoint_or_union_eq_univ] at hsets
    revert hsets
    decide

/-- The `(i, j)`-shift `S_{i, j}(f)` of a 2-flag `f : TwoFlag V a b`. -/
def TwoFlag.shift {a b : ℕ} (i j : V) (f : TwoFlag V a b) : TwoFlag V a b where
  lower := shiftSet i j f.lower
  upper := shiftSet i j f.upper
  card_lower := by rw [card_shiftSet, f.card_lower]
  card_upper := by rw [card_shiftSet, f.card_upper]
  lower_subset_upper := shiftSet_mono f.lower_subset_upper

@[simp, grind =] theorem TwoFlag.shift_lower {a b : ℕ} (i j : V) (f : TwoFlag V a b) :
    (f.shift i j).lower = shiftSet i j f.lower := rfl

@[simp, grind =] theorem TwoFlag.shift_upper {a b : ℕ} (i j : V) (f : TwoFlag V a b) :
    (f.shift i j).upper = shiftSet i j f.upper := rfl

@[simp, grind =] theorem TwoFlag.shift_self {a b : ℕ} (i : V) (f : TwoFlag V a b) :
    f.shift i i = f := by
  ext <;> simp

@[simp, grind =] theorem TwoFlag.shift_idem {a b : ℕ} (i j : V) (f : TwoFlag V a b) :
    (f.shift i j).shift i j = f.shift i j := by
  ext <;> simp

/-- `TwoFlag.shift` agrees with `SetFlag.shift` under `TwoFlag.toSetFlag` when `a < b`. -/
theorem TwoFlag.toSetFlag_shift {a b : ℕ} (hab : a < b) (i j : V) (f : TwoFlag V a b) :
    (f.shift i j).toSetFlag hab = (f.toSetFlag hab).shift i j := by
  ext X
  simp [SetFlag.shift_members, eq_comm]

/-- If `f` and `f'` are non-opposite 2-flags on a finite type `V`, then `f.shift i j` and
`f'.shift i j` are also non-opposite. -/
theorem TwoFlag.not_opposite_shift [Finite V] {a b : ℕ} (i j : V) {f f' : TwoFlag V a b}
    (hnopp : ¬ f.Opposite f') : ¬ (f.shift i j).Opposite (f'.shift i j) := by
  rw [TwoFlag.opposite_def, not_and_or, not_and_or, not_and_or] at hnopp ⊢
  rcases hnopp with h1 | h2 | h3 | h4
  · exact Or.inl (not_areOppositeSets_shiftSet i j h1)
  · exact Or.inr (Or.inl (not_areOppositeSets_shiftSet i j h2))
  · exact Or.inr (Or.inr (Or.inl (not_areOppositeSets_shiftSet i j h3)))
  · exact Or.inr (Or.inr (Or.inr (not_areOppositeSets_shiftSet i j h4)))

/-- Shifting preserves non-adjacency in `twoFlagGraph V a b` when `V` is finite. -/
theorem not_twoFlagGraph_adj_shift [Finite V] {a b : ℕ} (i j : V) {f f' : TwoFlag V a b}
    (hnadj : ¬ (twoFlagGraph V a b).Adj f f') :
    ¬ (twoFlagGraph V a b).Adj (f.shift i j) (f'.shift i j) := by
  by_cases heq : f = f'
  · subst heq; simp
  · rw [twoFlagGraph_adj] at hnadj ⊢
    exact fun h ↦ hnadj ⟨heq, by
      by_contra hopp
      exact TwoFlag.not_opposite_shift i j hopp h.2⟩

end FlagShift

/-! ### 3. Family Shifting on Independent Sets of Flags -/

section FamilyShift

variable {V : Type*} [DecidableEq V]

private lemma opposite_shift_of_notMem_members [Finite V] {T : Finset ℕ} {i j : V}
    {f f' : SetFlag V T} (hopp : f.Opposite (f'.shift i j)) (hshift_ne : f'.shift i j ≠ f') :
    (f.shift i j).Opposite f' := by
  rw [SetFlag.opposite_def] at hopp ⊢
  intro X hX A' hA'
  obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hX
  by_cases hAA' : AreOppositeSets V A A'
  · by_contra hnopp
    have hlt := card_inter_lt_of_areOppositeSets_of_not_areOppositeSets
      (card_shiftSet i j A).symm rfl hAA' hnopp
    have hA_ne : shiftSet i j A ≠ A := fun heq ↦ by rw [heq] at hlt; exact lt_irrefl _ hlt
    obtain ⟨hiA, hjA⟩ := mem_and_notMem_of_shiftSet_ne hA_ne
    have hjA' : j ∈ A' := by
      by_contra hjA'
      have hsub : shiftSet i j A ∩ A' ⊆ A ∩ A' := by
        intro x hx
        obtain ⟨hx1, hx2⟩ := Finset.mem_inter.mp hx
        rw [shiftSet_of_mem_of_notMem hiA hjA] at hx1
        rcases Finset.mem_insert.mp hx1 with rfl | hx1'
        · exact False.elim (hjA' hx2)
        · exact Finset.mem_inter.mpr ⟨(Finset.mem_erase.mp hx1').2, hx2⟩
      exact not_lt_of_ge (Finset.card_le_card hsub) hlt
    have hiA' : i ∉ A' := by
      intro hiA'
      have hsub : shiftSet i j A ∩ A' ⊆ insert j ((A ∩ A').erase i) := by
        intro x hx
        obtain ⟨hx1, hx2⟩ := Finset.mem_inter.mp hx
        rw [shiftSet_of_mem_of_notMem hiA hjA] at hx1
        rcases Finset.mem_insert.mp hx1 with rfl | hx1'
        · exact Finset.mem_insert_self x _
        · obtain ⟨hxi, hxA⟩ := Finset.mem_erase.mp hx1'
          exact Finset.mem_insert_of_mem
            (Finset.mem_erase.mpr ⟨hxi, Finset.mem_inter.mpr ⟨hxA, hx2⟩⟩)
      have hle : (shiftSet i j A ∩ A').card ≤ (A ∩ A').card := by
        calc (shiftSet i j A ∩ A').card
            ≤ (insert j ((A ∩ A').erase i)).card := Finset.card_le_card hsub
          _ ≤ ((A ∩ A').erase i).card + 1 := Finset.card_insert_le _ _
          _ = (A ∩ A').card :=
            Finset.card_erase_add_one (Finset.mem_inter.mpr ⟨hiA, hiA'⟩)
      omega
    have hex_B' : ∃ B' ∈ f'.members, shiftSet i j B' ≠ B' := by
      by_contra hall
      push Not at hall
      apply hshift_ne
      ext Z
      simp only [SetFlag.shift_members, Finset.mem_image]
      exact ⟨by rintro ⟨B', hB', rfl⟩; rwa [hall B' hB'],
        fun hZ ↦ ⟨Z, hZ, hall Z hZ⟩⟩
    obtain ⟨B', hB', hB'_ne⟩ := hex_B'
    obtain ⟨hiB', hjB'⟩ := mem_and_notMem_of_shiftSet_ne hB'_ne
    have hne_AB' : A' ≠ B' := fun heq ↦ hiA' (heq ▸ hiB')
    rcases f'.isChain hA' hB' hne_AB' with hsub | hsub
    · exact hjB' (hsub hjA')
    · exact hiA' (hsub hiB')
  · have hopp_s : AreOppositeSets V A (shiftSet i j A') :=
      hopp hA (Finset.mem_image_of_mem _ hA')
    have hlt := card_inter_lt_of_areOppositeSets_of_not_areOppositeSets
      rfl (card_shiftSet i j A') hopp_s hAA'
    have hA'_ne : shiftSet i j A' ≠ A' := fun heq ↦ by rw [heq] at hlt; exact lt_irrefl _ hlt
    obtain ⟨hiA', hjA'⟩ := mem_and_notMem_of_shiftSet_ne hA'_ne
    have hiA : i ∈ A := by
      by_contra hiA
      have hsub : A ∩ A' ⊆ A ∩ shiftSet i j A' := by
        intro x hx
        obtain ⟨hx1, hx2⟩ := Finset.mem_inter.mp hx
        have hxi : x ≠ i := fun heq ↦ hiA (heq ▸ hx1)
        rw [shiftSet_of_mem_of_notMem hiA' hjA']
        exact Finset.mem_inter.mpr ⟨hx1, Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hxi, hx2⟩)⟩
      exact not_lt_of_ge (Finset.card_le_card hsub) hlt
    have hjA : j ∉ A := by
      intro hjA
      let g : V → V := fun x ↦ if x = i then j else x
      have hg_sub : (A ∩ A').image g ⊆ A ∩ shiftSet i j A' := by
        intro y hy
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
        obtain ⟨hx1, hx2⟩ := Finset.mem_inter.mp hx
        by_cases hxi : x = i
        · subst hxi
          simp only [g, ↓reduceIte, Finset.mem_inter]
          rw [shiftSet_of_mem_of_notMem hiA' hjA']
          exact ⟨hjA, Finset.mem_insert_self j _⟩
        · simp only [g, hxi, ↓reduceIte, Finset.mem_inter]
          rw [shiftSet_of_mem_of_notMem hiA' hjA']
          exact ⟨hx1, Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hxi, hx2⟩)⟩
      have hg_inj : Set.InjOn g ((A ∩ A' : Finset V) : Set V) := by
        intro x hx y hy hxy
        simp only [Finset.mem_coe] at hx hy
        simp only [g] at hxy
        split_ifs at hxy with hxi hyi hyi
        · exact hxi.trans hyi.symm
        · exact False.elim (hjA' (hxy ▸ (Finset.mem_inter.mp hy).2))
        · exact False.elim (hjA' (hxy.symm ▸ (Finset.mem_inter.mp hx).2))
        · exact hxy
      have hle : (A ∩ A').card ≤ (A ∩ shiftSet i j A').card := by
        rw [← Finset.card_image_of_injOn hg_inj]
        exact Finset.card_le_card hg_sub
      omega
    have heq_inter : shiftSet i j A ∩ A' = A ∩ shiftSet i j A' := by
      rw [shiftSet_of_mem_of_notMem hiA hjA, shiftSet_of_mem_of_notMem hiA' hjA']
      ext x
      simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_erase]
      constructor
      · rintro ⟨rfl | ⟨hxi, hxA⟩, hxA'⟩
        · exact False.elim (hjA' hxA')
        · exact ⟨hxA, Or.inr ⟨hxi, hxA'⟩⟩
      · rintro ⟨hxA, rfl | ⟨hxi, hxA'⟩⟩
        · exact False.elim (hjA hxA)
        · exact ⟨Or.inr ⟨hxi, hxA⟩, hxA'⟩
    by_contra hnopp
    have hlt2 := card_inter_lt_of_areOppositeSets_of_not_areOppositeSets
      (card_shiftSet i j A).symm (card_shiftSet i j A') hopp_s hnopp
    rw [heq_inter] at hlt2
    exact lt_irrefl _ hlt2

private lemma eq_of_shift_eq_of_shift_ne {T : Finset ℕ} {i j : V} {f f' : SetFlag V T}
    (heq : f.shift i j = f'.shift i j)
    (hf : f.shift i j ≠ f) (hf' : f'.shift i j ≠ f') : f = f' := by
  ext X
  suffices hcard_eq : ∀ {g₁ g₂ : SetFlag V T}, g₁.shift i j = g₂.shift i j →
      g₁.shift i j ≠ g₁ → g₂.shift i j ≠ g₂ → ∀ Y ∈ g₁.members, Y ∈ g₂.members by
    exact ⟨hcard_eq heq hf hf' X, hcard_eq heq.symm hf' hf X⟩
  intro g₁ g₂ h12 hg₁ hg₂ Y hY
  have hk : Y.card ∈ T := (g₁.card_mem_iff Y.card).mp ⟨Y, hY, rfl⟩
  obtain ⟨Y', hY', hY'_card⟩ := (g₂.card_mem_iff Y.card).mpr hk
  have hsY_mem : shiftSet i j Y ∈ (g₂.shift i j).members := by
    rw [← h12, SetFlag.shift_members]
    exact Finset.mem_image_of_mem _ hY
  obtain ⟨Z', hZ', hZ'_eq⟩ := Finset.mem_image.mp hsY_mem
  have hZ'_card : Z'.card = Y'.card := by
    rw [← card_shiftSet i j Z', hZ'_eq, card_shiftSet, hY'_card]
  have hZ'_eq_Y' : Z' = Y' := g₂.eq_of_mem_of_card_eq hZ' hY' hZ'_card
  subst Z'
  by_cases hY_fix : shiftSet i j Y = Y <;> by_cases hY'_fix : shiftSet i j Y' = Y'
  · have hYY' : Y = Y' := by rw [← hY_fix, ← hZ'_eq, hY'_fix]
    rwa [hYY']
  · exfalso
    apply hg₁
    ext W
    simp only [SetFlag.shift_members, Finset.mem_image]
    obtain ⟨hiY', hjY'⟩ := mem_and_notMem_of_shiftSet_ne hY'_fix
    have hY_eq : Y = insert j (Y'.erase i) := by
      rw [← hY_fix, ← hZ'_eq, shiftSet_of_mem_of_notMem hiY' hjY']
    have hjY : j ∈ Y := hY_eq ▸ Finset.mem_insert_self j _
    have hij : i ≠ j := fun h ↦ hjY' (h ▸ hiY')
    have hiY : i ∉ Y := by rw [hY_eq]; simp [hij]
    have hfixW : ∀ W ∈ g₁.members, shiftSet i j W = W := fun W hW ↦ by
      by_cases hWY : W = Y
      · subst hWY; exact hY_fix
      · rcases g₁.isChain hW hY hWY with hsub | hsub
        · exact shiftSet_of_not fun h ↦ hiY (hsub h.1)
        · exact shiftSet_of_not fun h ↦ h.2 (hsub hjY)
    exact ⟨by rintro ⟨W, hW, rfl⟩; rwa [hfixW W hW], fun hW ↦ ⟨W, hW, hfixW W hW⟩⟩
  · exfalso
    apply hg₂
    ext W
    simp only [SetFlag.shift_members, Finset.mem_image]
    obtain ⟨hiY, hjY⟩ := mem_and_notMem_of_shiftSet_ne hY_fix
    have hY'_eq : Y' = insert j (Y.erase i) := by
      rw [← hY'_fix, hZ'_eq, shiftSet_of_mem_of_notMem hiY hjY]
    have hjY' : j ∈ Y' := hY'_eq ▸ Finset.mem_insert_self j _
    have hij : i ≠ j := fun h ↦ hjY (h ▸ hiY)
    have hiY' : i ∉ Y' := by rw [hY'_eq]; simp [hij]
    have hfixW : ∀ W ∈ g₂.members, shiftSet i j W = W := fun W hW ↦ by
      by_cases hWY' : W = Y'
      · subst hWY'; exact hY'_fix
      · rcases g₂.isChain hW hY' hWY' with hsub | hsub
        · exact shiftSet_of_not fun h ↦ hiY' (hsub h.1)
        · exact shiftSet_of_not fun h ↦ h.2 (hsub hjY')
    exact ⟨by rintro ⟨W, hW, rfl⟩; rwa [hfixW W hW], fun hW ↦ ⟨W, hW, hfixW W hW⟩⟩
  · have hYY' : Y = Y' := eq_of_shiftSet_eq_of_ne hZ'_eq.symm hY_fix hY'_fix
    rwa [hYY']

/-- The individual `(i, j)`-shift `S_{i, j}^ℱ(f)` of a flag `f` relative to a family
`ℱ : Finset (SetFlag V T)`. -/
def SetFlag.shiftInFamily {T : Finset ℕ} (i j : V) (ℱ : Finset (SetFlag V T))
    (f : SetFlag V T) : SetFlag V T :=
  if f.shift i j ∉ ℱ then f.shift i j else f

private lemma setFlag_shiftInFamily_of_notMem {T : Finset ℕ} {i j : V}
    {ℱ : Finset (SetFlag V T)} {f : SetFlag V T} (h : f.shift i j ∉ ℱ) :
    SetFlag.shiftInFamily i j ℱ f = f.shift i j :=
  ite_eq_left_iff.mpr fun hm ↦ absurd h hm

private lemma setFlag_shiftInFamily_of_mem {T : Finset ℕ} {i j : V}
    {ℱ : Finset (SetFlag V T)} {f : SetFlag V T} (h : f.shift i j ∈ ℱ) :
    SetFlag.shiftInFamily i j ℱ f = f :=
  ite_eq_right_iff.mpr fun hnot ↦ absurd h hnot

/-- The `(i, j)`-shift `S_{i, j}(ℱ)` of a family `ℱ : Finset (SetFlag V T)`. -/
def SetFlag.shiftFamily {T : Finset ℕ} (i j : V) (ℱ : Finset (SetFlag V T)) :
    Finset (SetFlag V T) :=
  ℱ.image (SetFlag.shiftInFamily i j ℱ)

@[simp, grind =] theorem SetFlag.shiftFamily_self {T : Finset ℕ} (i : V)
    (ℱ : Finset (SetFlag V T)) : SetFlag.shiftFamily i i ℱ = ℱ := by
  ext f
  simp [SetFlag.shiftFamily, SetFlag.shiftInFamily]

private lemma setFlag_injOn_shiftInFamily {T : Finset ℕ} (i j : V) (ℱ : Finset (SetFlag V T)) :
    Set.InjOn (SetFlag.shiftInFamily i j ℱ) (ℱ : Set (SetFlag V T)) := by
  intro f₁ hf₁ f₂ hf₂ heq
  by_cases h1 : f₁.shift i j ∉ ℱ <;> by_cases h2 : f₂.shift i j ∉ ℱ
  · rw [setFlag_shiftInFamily_of_notMem h1, setFlag_shiftInFamily_of_notMem h2] at heq
    exact eq_of_shift_eq_of_shift_ne heq (fun h ↦ h1 (h.symm ▸ hf₁)) (fun h ↦ h2 (h.symm ▸ hf₂))
  · rw [setFlag_shiftInFamily_of_notMem h1, setFlag_shiftInFamily_of_mem (not_not.mp h2)] at heq
    exact False.elim (h1 (heq ▸ hf₂))
  · rw [setFlag_shiftInFamily_of_mem (not_not.mp h1), setFlag_shiftInFamily_of_notMem h2] at heq
    exact False.elim (h2 (heq.symm ▸ hf₁))
  · rw [setFlag_shiftInFamily_of_mem (not_not.mp h1),
      setFlag_shiftInFamily_of_mem (not_not.mp h2)] at heq
    exact heq

/-- Shifting an independent set `ℱ` of `setFlagGraph V T` produces an independent set. -/
theorem SetFlag.isIndepSet_shiftFamily [Finite V] {T : Finset ℕ} (i j : V)
    {ℱ : Finset (SetFlag V T)}
    (hind : (setFlagGraph V T).IsIndepSet (ℱ : Set (SetFlag V T))) :
    (setFlagGraph V T).IsIndepSet (SetFlag.shiftFamily i j ℱ : Set (SetFlag V T)) := by
  intro g₁ hg₁ g₂ hg₂ hne hadj
  obtain ⟨f₁, hf₁, rfl⟩ := Finset.mem_image.mp hg₁
  obtain ⟨f₂, hf₂, rfl⟩ := Finset.mem_image.mp hg₂
  have hopp : (SetFlag.shiftInFamily i j ℱ f₁).Opposite (SetFlag.shiftInFamily i j ℱ f₂) :=
    ((setFlagGraph_adj _ _).mp hadj).2
  by_cases h1 : f₁.shift i j ∉ ℱ <;> by_cases h2 : f₂.shift i j ∉ ℱ
  · rw [setFlag_shiftInFamily_of_notMem h1, setFlag_shiftInFamily_of_notMem h2] at hopp
    have hf₁₂ : f₁ ≠ f₂ := fun heq ↦ hne (congrArg _ heq)
    exact SetFlag.not_opposite_shift i j
      (fun h ↦ hind hf₁ hf₂ hf₁₂ ((setFlagGraph_adj f₁ f₂).mpr ⟨hf₁₂, h⟩)) hopp
  · rw [setFlag_shiftInFamily_of_notMem h1, setFlag_shiftInFamily_of_mem (not_not.mp h2)] at hopp
    have h2' : f₂.shift i j ∈ ℱ := not_not.mp h2
    have h1_ne : f₁.shift i j ≠ f₁ := fun heq ↦ h1 (heq.symm ▸ hf₁)
    have hopp' : (f₂.shift i j).Opposite f₁ :=
      opposite_shift_of_notMem_members hopp.symm h1_ne
    have hne' : f₂.shift i j ≠ f₁ := fun heq ↦ h1 (by rw [← heq, SetFlag.shift_idem]; exact h2')
    exact hind h2' hf₁ hne' ((setFlagGraph_adj _ _).mpr ⟨hne', hopp'⟩)
  · rw [setFlag_shiftInFamily_of_mem (not_not.mp h1), setFlag_shiftInFamily_of_notMem h2] at hopp
    have h1' : f₁.shift i j ∈ ℱ := not_not.mp h1
    have h2_ne : f₂.shift i j ≠ f₂ := fun heq ↦ h2 (heq.symm ▸ hf₂)
    have hopp' : (f₁.shift i j).Opposite f₂ :=
      opposite_shift_of_notMem_members hopp h2_ne
    have hne' : f₁.shift i j ≠ f₂ := fun heq ↦ h2 (by rw [← heq, SetFlag.shift_idem]; exact h1')
    exact hind h1' hf₂ hne' ((setFlagGraph_adj _ _).mpr ⟨hne', hopp'⟩)
  · rw [setFlag_shiftInFamily_of_mem (not_not.mp h1),
      setFlag_shiftInFamily_of_mem (not_not.mp h2)] at hopp
    have hf₁₂ : f₁ ≠ f₂ := fun heq ↦ hne (congrArg _ heq)
    exact hind hf₁ hf₂ hf₁₂ ((setFlagGraph_adj f₁ f₂).mpr ⟨hf₁₂, hopp⟩)

/-- Shifting preserves the cardinality of any family `ℱ : Finset (SetFlag V T)`. -/
@[simp, grind =] theorem SetFlag.card_shiftFamily {T : Finset ℕ} (i j : V)
    (ℱ : Finset (SetFlag V T)) : #(SetFlag.shiftFamily i j ℱ) = #ℱ :=
  Finset.card_image_of_injOn (setFlag_injOn_shiftInFamily i j ℱ)

/-- The individual `(i, j)`-shift `S_{i, j}^ℱ(f)` of a 2-flag `f` relative to a family
`ℱ : Finset (TwoFlag V a b)`. -/
def TwoFlag.shiftInFamily {a b : ℕ} (i j : V) (ℱ : Finset (TwoFlag V a b))
    (f : TwoFlag V a b) : TwoFlag V a b :=
  if f.shift i j ∉ ℱ then f.shift i j else f

private lemma twoFlag_shiftInFamily_of_notMem {a b : ℕ} {i j : V}
    {ℱ : Finset (TwoFlag V a b)} {f : TwoFlag V a b} (h : f.shift i j ∉ ℱ) :
    TwoFlag.shiftInFamily i j ℱ f = f.shift i j :=
  ite_eq_left_iff.mpr fun hm ↦ absurd h hm

private lemma twoFlag_shiftInFamily_of_mem {a b : ℕ} {i j : V}
    {ℱ : Finset (TwoFlag V a b)} {f : TwoFlag V a b} (h : f.shift i j ∈ ℱ) :
    TwoFlag.shiftInFamily i j ℱ f = f :=
  ite_eq_right_iff.mpr fun hnot ↦ absurd h hnot

/-- The `(i, j)`-shift `S_{i, j}(ℱ)` of a family `ℱ : Finset (TwoFlag V a b)`. -/
def TwoFlag.shiftFamily {a b : ℕ} (i j : V) (ℱ : Finset (TwoFlag V a b)) :
    Finset (TwoFlag V a b) :=
  ℱ.image (TwoFlag.shiftInFamily i j ℱ)

@[simp, grind =] theorem TwoFlag.shiftFamily_self {a b : ℕ} (i : V)
    (ℱ : Finset (TwoFlag V a b)) : TwoFlag.shiftFamily i i ℱ = ℱ := by
  ext f
  simp [TwoFlag.shiftFamily, TwoFlag.shiftInFamily]

private lemma twoFlag_opposite_shift_of_notMem [Finite V] {a b : ℕ} {i j : V}
    {f f' : TwoFlag V a b} (hopp : f.Opposite (f'.shift i j)) (hshift_ne : f'.shift i j ≠ f') :
    (f.shift i j).Opposite f' := by
  by_cases hab : a < b
  · have h1 : (SetFlag.twoEquiv hab).symm (f.shift i j) =
        ((SetFlag.twoEquiv hab).symm f).shift i j :=
      TwoFlag.toSetFlag_shift hab i j f
    have h2 : (SetFlag.twoEquiv hab).symm (f'.shift i j) =
        ((SetFlag.twoEquiv hab).symm f').shift i j :=
      TwoFlag.toSetFlag_shift hab i j f'
    have hopp' : ((SetFlag.twoEquiv hab).symm f).Opposite
        (((SetFlag.twoEquiv hab).symm f').shift i j) := by
      rw [← h2, ← TwoFlag.twoEquiv_opposite_iff hab]
      simpa [-SetFlag.twoEquiv_symm_apply] using hopp
    have hne' : ((SetFlag.twoEquiv hab).symm f').shift i j ≠ (SetFlag.twoEquiv hab).symm f' :=
      fun heq ↦ hshift_ne ((SetFlag.twoEquiv hab).symm.injective (h2.trans heq))
    have res : (((SetFlag.twoEquiv hab).symm f).shift i j).Opposite
        ((SetFlag.twoEquiv hab).symm f') :=
      opposite_shift_of_notMem_members hopp' hne'
    rw [← h1] at res
    have res' := (TwoFlag.twoEquiv_opposite_iff hab
      ((SetFlag.twoEquiv hab).symm (f.shift i j)) ((SetFlag.twoEquiv hab).symm f')).mpr res
    simpa [-SetFlag.twoEquiv_symm_apply] using res'
  · have hba : b ≤ a := Nat.le_of_not_lt hab
    have heq_low_upp : ∀ g : TwoFlag V a b, g.lower = g.upper := fun g ↦
      Finset.eq_of_subset_of_card_le g.lower_subset_upper
        (by rw [g.card_lower, g.card_upper]; omega)
    rw [TwoFlag.opposite_def] at hopp ⊢
    rcases hopp with ⟨hll, _, _, _⟩
    have h1 : AreOppositeSets V (shiftSet i j f.lower) f'.lower := by
      by_cases hAA' : AreOppositeSets V f.lower f'.lower
      · by_contra hnopp
        have hlt := card_inter_lt_of_areOppositeSets_of_not_areOppositeSets
          rfl (card_shiftSet i j f.lower).symm hAA'.symm (fun h ↦ hnopp h.symm)
        rw [Finset.inter_comm f'.lower, Finset.inter_comm f'.lower] at hlt
        have hne_l : shiftSet i j f.lower ≠ f.lower := fun h ↦ by
          rw [h] at hlt; exact lt_irrefl _ hlt
        obtain ⟨hiA, hjA⟩ := mem_and_notMem_of_shiftSet_ne hne_l
        have hjA' : j ∈ f'.lower := by
          by_contra hjA'
          have hsub : shiftSet i j f.lower ∩ f'.lower ⊆ f.lower ∩ f'.lower := by
            intro x hx
            obtain ⟨hx1, hx2⟩ := Finset.mem_inter.mp hx
            rw [shiftSet_of_mem_of_notMem hiA hjA] at hx1
            rcases Finset.mem_insert.mp hx1 with rfl | hx1'
            · exact False.elim (hjA' hx2)
            · exact Finset.mem_inter.mpr ⟨(Finset.mem_erase.mp hx1').2, hx2⟩
          exact not_lt_of_ge (Finset.card_le_card hsub) hlt
        have hiA' : i ∉ f'.lower := by
          intro hiA'
          have hsub :
              shiftSet i j f.lower ∩ f'.lower ⊆ insert j ((f.lower ∩ f'.lower).erase i) := by
            intro x hx
            obtain ⟨hx1, hx2⟩ := Finset.mem_inter.mp hx
            rw [shiftSet_of_mem_of_notMem hiA hjA] at hx1
            rcases Finset.mem_insert.mp hx1 with rfl | hx1'
            · exact Finset.mem_insert_self x _
            · obtain ⟨hxi, hxA⟩ := Finset.mem_erase.mp hx1'
              exact Finset.mem_insert_of_mem
                (Finset.mem_erase.mpr ⟨hxi, Finset.mem_inter.mpr ⟨hxA, hx2⟩⟩)
          have hle : (shiftSet i j f.lower ∩ f'.lower).card ≤ (f.lower ∩ f'.lower).card := by
            calc (shiftSet i j f.lower ∩ f'.lower).card
                ≤ (insert j ((f.lower ∩ f'.lower).erase i)).card := Finset.card_le_card hsub
              _ ≤ ((f.lower ∩ f'.lower).erase i).card + 1 := Finset.card_insert_le _ _
              _ = (f.lower ∩ f'.lower).card :=
                Finset.card_erase_add_one (Finset.mem_inter.mpr ⟨hiA, hiA'⟩)
          omega
        apply hshift_ne
        rw [TwoFlag.ext_iff]
        refine ⟨shiftSet_of_not (fun h ↦ hiA' h.1), ?_⟩
        rw [TwoFlag.shift_upper, ← heq_low_upp f', shiftSet_of_not (fun h ↦ hiA' h.1)]
      · have hlt := card_inter_lt_of_areOppositeSets_of_not_areOppositeSets
          rfl (card_shiftSet i j f'.lower) hll hAA'
        have hne_l' : shiftSet i j f'.lower ≠ f'.lower := fun h ↦ by
          rw [h] at hlt; exact lt_irrefl _ hlt
        obtain ⟨hiA', hjA'⟩ := mem_and_notMem_of_shiftSet_ne hne_l'
        have hiA : i ∈ f.lower := by
          by_contra hiA
          have hsub : f.lower ∩ f'.lower ⊆ f.lower ∩ shiftSet i j f'.lower := by
            intro x hx
            obtain ⟨hx1, hx2⟩ := Finset.mem_inter.mp hx
            have hxi : x ≠ i := fun heq ↦ hiA (heq ▸ hx1)
            rw [shiftSet_of_mem_of_notMem hiA' hjA']
            exact Finset.mem_inter.mpr
              ⟨hx1, Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hxi, hx2⟩)⟩
          exact not_lt_of_ge (Finset.card_le_card hsub) hlt
        have hjA : j ∉ f.lower := by
          intro hjA
          let g : V → V := fun x ↦ if x = i then j else x
          have hg_sub : (f.lower ∩ f'.lower).image g ⊆ f.lower ∩ shiftSet i j f'.lower := by
            intro y hy
            obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
            obtain ⟨hx1, hx2⟩ := Finset.mem_inter.mp hx
            by_cases hxi : x = i
            · subst hxi
              simp only [g, ↓reduceIte, Finset.mem_inter]
              rw [shiftSet_of_mem_of_notMem hiA' hjA']
              exact ⟨hjA, Finset.mem_insert_self j _⟩
            · simp only [g, hxi, ↓reduceIte, Finset.mem_inter]
              rw [shiftSet_of_mem_of_notMem hiA' hjA']
              exact ⟨hx1, Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hxi, hx2⟩)⟩
          have hg_inj : Set.InjOn g ((f.lower ∩ f'.lower : Finset V) : Set V) := by
            intro x hx y hy hxy
            simp only [Finset.mem_coe] at hx hy
            simp only [g] at hxy
            split_ifs at hxy with hxi hyi hyi
            · exact hxi.trans hyi.symm
            · exact False.elim (hjA' (hxy ▸ (Finset.mem_inter.mp hy).2))
            · exact False.elim (hjA' (hxy.symm ▸ (Finset.mem_inter.mp hx).2))
            · exact hxy
          have hle : (f.lower ∩ f'.lower).card ≤ (f.lower ∩ shiftSet i j f'.lower).card := by
            rw [← Finset.card_image_of_injOn hg_inj]
            exact Finset.card_le_card hg_sub
          omega
        have heq_inter : shiftSet i j f.lower ∩ f'.lower = f.lower ∩ shiftSet i j f'.lower := by
          rw [shiftSet_of_mem_of_notMem hiA hjA, shiftSet_of_mem_of_notMem hiA' hjA']
          ext x
          simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_erase]
          constructor
          · rintro ⟨rfl | ⟨hxi, hxA⟩, hxA'⟩
            · exact False.elim (hjA' hxA')
            · exact ⟨hxA, Or.inr ⟨hxi, hxA'⟩⟩
          · rintro ⟨hxA, rfl | ⟨hxi, hxA'⟩⟩
            · exact False.elim (hjA hxA)
            · exact ⟨Or.inr ⟨hxi, hxA⟩, hxA'⟩
        by_contra hnopp
        have hlt2 := card_inter_lt_of_areOppositeSets_of_not_areOppositeSets
          (card_shiftSet i j f.lower).symm (card_shiftSet i j f'.lower) hll hnopp
        rw [heq_inter] at hlt2
        exact lt_irrefl _ hlt2
    refine ⟨h1, ?_, ?_, ?_⟩ <;>
      simpa only [TwoFlag.shift_lower, TwoFlag.shift_upper, heq_low_upp f, heq_low_upp f'] using h1

private lemma twoFlag_eq_of_shift_eq_of_shift_ne {a b : ℕ} {i j : V} {f f' : TwoFlag V a b}
    (heq : f.shift i j = f'.shift i j)
    (hf : f.shift i j ≠ f) (hf' : f'.shift i j ≠ f') : f = f' := by
  by_cases hab : a < b
  · apply (SetFlag.twoEquiv hab).symm.injective
    simp only [SetFlag.twoEquiv_symm_apply]
    refine eq_of_shift_eq_of_shift_ne (i := i) (j := j) ?_ ?_ ?_
    · rw [← TwoFlag.toSetFlag_shift hab, ← TwoFlag.toSetFlag_shift hab, heq]
    · intro h
      apply hf
      apply (SetFlag.twoEquiv hab).symm.injective
      simpa [TwoFlag.toSetFlag_shift] using h
    · intro h
      apply hf'
      apply (SetFlag.twoEquiv hab).symm.injective
      simpa [TwoFlag.toSetFlag_shift] using h
  · have hba : b ≤ a := Nat.le_of_not_lt hab
    have heq_lu : ∀ g : TwoFlag V a b, g.lower = g.upper := fun g ↦
      Finset.eq_of_subset_of_card_le g.lower_subset_upper
        (by rw [g.card_lower, g.card_upper]; omega)
    have hlow_eq : shiftSet i j f.lower = shiftSet i j f'.lower := congrArg TwoFlag.lower heq
    have hlow_ne : shiftSet i j f.lower ≠ f.lower := fun h ↦ hf <| by
      rw [TwoFlag.ext_iff]
      refine ⟨h, ?_⟩
      rw [TwoFlag.shift_upper, ← heq_lu f, h]
    have hlow_ne' : shiftSet i j f'.lower ≠ f'.lower := fun h ↦ hf' <| by
      rw [TwoFlag.ext_iff]
      refine ⟨h, ?_⟩
      rw [TwoFlag.shift_upper, ← heq_lu f', h]
    have hl : f.lower = f'.lower := eq_of_shiftSet_eq_of_ne hlow_eq hlow_ne hlow_ne'
    rw [TwoFlag.ext_iff]
    refine ⟨hl, ?_⟩
    rw [← heq_lu f, ← heq_lu f', hl]

private lemma twoFlag_injOn_shiftInFamily {a b : ℕ} (i j : V) (ℱ : Finset (TwoFlag V a b)) :
    Set.InjOn (TwoFlag.shiftInFamily i j ℱ) (ℱ : Set (TwoFlag V a b)) := by
  intro f₁ hf₁ f₂ hf₂ heq
  by_cases h1 : f₁.shift i j ∉ ℱ <;> by_cases h2 : f₂.shift i j ∉ ℱ
  · rw [twoFlag_shiftInFamily_of_notMem h1, twoFlag_shiftInFamily_of_notMem h2] at heq
    exact twoFlag_eq_of_shift_eq_of_shift_ne heq
      (fun h ↦ h1 (h.symm ▸ hf₁)) (fun h ↦ h2 (h.symm ▸ hf₂))
  · rw [twoFlag_shiftInFamily_of_notMem h1, twoFlag_shiftInFamily_of_mem (not_not.mp h2)] at heq
    exact False.elim (h1 (heq ▸ hf₂))
  · rw [twoFlag_shiftInFamily_of_mem (not_not.mp h1), twoFlag_shiftInFamily_of_notMem h2] at heq
    exact False.elim (h2 (heq.symm ▸ hf₁))
  · rw [twoFlag_shiftInFamily_of_mem (not_not.mp h1),
      twoFlag_shiftInFamily_of_mem (not_not.mp h2)] at heq
    exact heq

/-- Shifting an independent set `ℱ` of `twoFlagGraph V a b` produces an independent set. -/
theorem TwoFlag.isIndepSet_shiftFamily [Finite V] {a b : ℕ} (i j : V)
    {ℱ : Finset (TwoFlag V a b)}
    (hind : (twoFlagGraph V a b).IsIndepSet (ℱ : Set (TwoFlag V a b))) :
    (twoFlagGraph V a b).IsIndepSet (TwoFlag.shiftFamily i j ℱ : Set (TwoFlag V a b)) := by
  intro g₁ hg₁ g₂ hg₂ hne hadj
  obtain ⟨f₁, hf₁, rfl⟩ := Finset.mem_image.mp hg₁
  obtain ⟨f₂, hf₂, rfl⟩ := Finset.mem_image.mp hg₂
  have hopp : (TwoFlag.shiftInFamily i j ℱ f₁).Opposite (TwoFlag.shiftInFamily i j ℱ f₂) :=
    ((twoFlagGraph_adj _ _).mp hadj).2
  by_cases h1 : f₁.shift i j ∉ ℱ <;> by_cases h2 : f₂.shift i j ∉ ℱ
  · rw [twoFlag_shiftInFamily_of_notMem h1, twoFlag_shiftInFamily_of_notMem h2] at hopp
    have hf₁₂ : f₁ ≠ f₂ := fun heq ↦ hne (congrArg _ heq)
    exact TwoFlag.not_opposite_shift i j
      (fun h ↦ hind hf₁ hf₂ hf₁₂ ((twoFlagGraph_adj f₁ f₂).mpr ⟨hf₁₂, h⟩)) hopp
  · rw [twoFlag_shiftInFamily_of_notMem h1, twoFlag_shiftInFamily_of_mem (not_not.mp h2)] at hopp
    have h2' : f₂.shift i j ∈ ℱ := not_not.mp h2
    have h1_ne : f₁.shift i j ≠ f₁ := fun heq ↦ h1 (heq.symm ▸ hf₁)
    have hopp' : (f₂.shift i j).Opposite f₁ :=
      twoFlag_opposite_shift_of_notMem hopp.symm h1_ne
    have hne' : f₂.shift i j ≠ f₁ := fun heq ↦ h1 (by rw [← heq, TwoFlag.shift_idem]; exact h2')
    exact hind h2' hf₁ hne' ((twoFlagGraph_adj _ _).mpr ⟨hne', hopp'⟩)
  · rw [twoFlag_shiftInFamily_of_mem (not_not.mp h1), twoFlag_shiftInFamily_of_notMem h2] at hopp
    have h1' : f₁.shift i j ∈ ℱ := not_not.mp h1
    have h2_ne : f₂.shift i j ≠ f₂ := fun heq ↦ h2 (heq.symm ▸ hf₂)
    have hopp' : (f₁.shift i j).Opposite f₂ :=
      twoFlag_opposite_shift_of_notMem hopp h2_ne
    have hne' : f₁.shift i j ≠ f₂ := fun heq ↦ h2 (by rw [← heq, TwoFlag.shift_idem]; exact h1')
    exact hind h1' hf₂ hne' ((twoFlagGraph_adj _ _).mpr ⟨hne', hopp'⟩)
  · rw [twoFlag_shiftInFamily_of_mem (not_not.mp h1),
      twoFlag_shiftInFamily_of_mem (not_not.mp h2)] at hopp
    have hf₁₂ : f₁ ≠ f₂ := fun heq ↦ hne (congrArg _ heq)
    exact hind hf₁ hf₂ hf₁₂ ((twoFlagGraph_adj f₁ f₂).mpr ⟨hf₁₂, hopp⟩)

/-- Shifting preserves the cardinality of any family `ℱ : Finset (TwoFlag V a b)`. -/
@[simp, grind =] theorem TwoFlag.card_shiftFamily {a b : ℕ} (i j : V)
    (ℱ : Finset (TwoFlag V a b)) : #(TwoFlag.shiftFamily i j ℱ) = #ℱ :=
  Finset.card_image_of_injOn (twoFlag_injOn_shiftInFamily i j ℱ)

end FamilyShift

/-! ### 4. Left-Shifted Families and Termination -/

section LeftShifted

/-- A family `ℱ` of general flags on `Fin n` is left-shifted if `SetFlag.shiftFamily i j ℱ = ℱ`
whenever `j ≤ i`. -/
def SetFlag.IsLeftShifted {n : ℕ} {T : Finset ℕ} (ℱ : Finset (SetFlag (Fin n) T)) : Prop :=
  ∀ i j : Fin n, j ≤ i → SetFlag.shiftFamily i j ℱ = ℱ

/-- A family `ℱ` of 2-flags on `Fin n` is left-shifted if `TwoFlag.shiftFamily i j ℱ = ℱ` whenever
`j ≤ i`. -/
def TwoFlag.IsLeftShifted {n a b : ℕ} (ℱ : Finset (TwoFlag (Fin n) a b)) : Prop :=
  ∀ i j : Fin n, j ≤ i → TwoFlag.shiftFamily i j ℱ = ℱ

/-- In a left-shifted family `ℱ : Finset (SetFlag (Fin n) T)`, every left-shift `f.shift i j`
(`j ≤ i`) of a member `f ∈ ℱ` remains in `ℱ`. -/
theorem SetFlag.mem_of_isLeftShifted {n : ℕ} {T : Finset ℕ} {ℱ : Finset (SetFlag (Fin n) T)}
    (hls : SetFlag.IsLeftShifted ℱ) {f : SetFlag (Fin n) T} (hf : f ∈ ℱ)
    {i j : Fin n} (hji : j ≤ i) : f.shift i j ∈ ℱ := by
  by_contra hnot
  have hmem : f.shift i j ∈ SetFlag.shiftFamily i j ℱ :=
    Finset.mem_image.mpr ⟨f, hf, setFlag_shiftInFamily_of_notMem hnot⟩
  rw [hls i j hji] at hmem
  exact hnot hmem

/-- In a left-shifted family `ℱ : Finset (TwoFlag (Fin n) a b)`, every left-shift `f.shift i j`
(`j ≤ i`) of a member `f ∈ ℱ` remains in `ℱ`. -/
theorem TwoFlag.mem_of_isLeftShifted {n a b : ℕ} {ℱ : Finset (TwoFlag (Fin n) a b)}
    (hls : TwoFlag.IsLeftShifted ℱ) {f : TwoFlag (Fin n) a b} (hf : f ∈ ℱ)
    {i j : Fin n} (hji : j ≤ i) : f.shift i j ∈ ℱ := by
  by_contra hnot
  have hmem : f.shift i j ∈ TwoFlag.shiftFamily i j ℱ :=
    Finset.mem_image.mpr ⟨f, hf, twoFlag_shiftInFamily_of_notMem hnot⟩
  rw [hls i j hji] at hmem
  exact hnot hmem

private lemma sum_val_shiftSet_lt {n : ℕ} {i j : Fin n} {A : Finset (Fin n)}
    (hji : j < i) (hne : shiftSet i j A ≠ A) :
    ∑ x ∈ shiftSet i j A, x.val < ∑ x ∈ A, x.val := by
  obtain ⟨hiA, hjA⟩ := mem_and_notMem_of_shiftSet_ne hne
  rw [shiftSet_of_mem_of_notMem hiA hjA,
    Finset.sum_insert (by simp [hjA]), ← Finset.add_sum_erase A (fun x : Fin n ↦ x.val) hiA]
  exact Nat.add_lt_add_right hji _

private lemma sum_val_shiftSet_le {n : ℕ} {i j : Fin n} (A : Finset (Fin n)) (hji : j ≤ i) :
    ∑ x ∈ shiftSet i j A, x.val ≤ ∑ x ∈ A, x.val := by
  by_cases hne : shiftSet i j A = A
  · rw [hne]
  · have hij_ne : j ≠ i := fun h ↦ hne (by subst h; exact shiftSet_self j A)
    exact (sum_val_shiftSet_lt (lt_of_le_of_ne hji hij_ne) hne).le

private lemma sum_lt_sum_of_mem_lt {α : Type*} (s : Finset α) (f g : α → ℕ)
    (hle : ∀ x ∈ s, f x ≤ g x) {x₀ : α} (hx₀ : x₀ ∈ s) (hlt : f x₀ < g x₀) :
    ∑ x ∈ s, f x < ∑ x ∈ s, g x := by
  classical
  rw [← Finset.add_sum_erase s f hx₀, ← Finset.add_sum_erase s g hx₀]
  exact Nat.add_lt_add_of_lt_of_le hlt
    (Finset.sum_le_sum fun x hx ↦ hle x (Finset.mem_of_mem_erase hx))

private def setFlagPotential {n : ℕ} {T : Finset ℕ} (ℱ : Finset (SetFlag (Fin n) T)) : ℕ :=
  ∑ f ∈ ℱ, ∑ X ∈ f.members, ∑ x ∈ X, x.val

private lemma setFlagPotential_shiftFamily_lt {n : ℕ} {T : Finset ℕ}
    {ℱ : Finset (SetFlag (Fin n) T)} {i j : Fin n} (hji : j ≤ i)
    (hne : SetFlag.shiftFamily i j ℱ ≠ ℱ) :
    setFlagPotential (SetFlag.shiftFamily i j ℱ) < setFlagPotential ℱ := by
  unfold setFlagPotential SetFlag.shiftFamily
  rw [Finset.sum_image (setFlag_injOn_shiftInFamily i j ℱ)]
  have hex : ∃ f ∈ ℱ, SetFlag.shiftInFamily i j ℱ f ≠ f := by
    by_contra hall
    push Not at hall
    apply hne
    ext g
    simp only [SetFlag.shiftFamily, Finset.mem_image]
    exact ⟨by rintro ⟨f, hf, rfl⟩; rwa [hall f hf], fun hg ↦ ⟨g, hg, hall g hg⟩⟩
  obtain ⟨f₀, hf₀, hf₀_ne⟩ := hex
  have hnot₀ : f₀.shift i j ∉ ℱ := by
    by_contra hmem₀
    exact hf₀_ne (setFlag_shiftInFamily_of_mem hmem₀)
  have hf₀_shift_ne : f₀.shift i j ≠ f₀ := fun heq ↦ hnot₀ (heq.symm ▸ hf₀)
  have hex_X : ∃ X₀ ∈ f₀.members, shiftSet i j X₀ ≠ X₀ := by
    by_contra hallX
    push Not at hallX
    apply hf₀_shift_ne
    ext Z
    simp only [SetFlag.shift_members, Finset.mem_image]
    exact ⟨by rintro ⟨X, hX, rfl⟩; rwa [hallX X hX], fun hZ ↦ ⟨Z, hZ, hallX Z hZ⟩⟩
  obtain ⟨X₀, hX₀, hX₀_ne⟩ := hex_X
  have hij_ne : j ≠ i := fun h ↦ hX₀_ne (by subst h; exact shiftSet_self j X₀)
  have hinj_mem : ∀ f : SetFlag (Fin n) T,
      Set.InjOn (shiftSet i j) (f.members : Set (Finset (Fin n))) := by
    intro f X hX Y hY hXY
    by_cases hXY_eq : X = Y
    · exact hXY_eq
    · exfalso
      rcases f.isChain hX hY hXY_eq with hsub | hsub
      · have hlt : X.card < Y.card :=
          Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hXY_eq⟩)
        have heq_c : (shiftSet i j X).card = (shiftSet i j Y).card := congrArg Finset.card hXY
        simp only [card_shiftSet] at heq_c
        omega
      · have hlt : Y.card < X.card :=
          Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, Ne.symm hXY_eq⟩)
        have heq_c : (shiftSet i j X).card = (shiftSet i j Y).card := congrArg Finset.card hXY
        simp only [card_shiftSet] at heq_c
        omega
  refine sum_lt_sum_of_mem_lt ℱ _ _ (fun f _ ↦ ?_) hf₀ ?_
  · by_cases hnot : f.shift i j ∉ ℱ
    · rw [setFlag_shiftInFamily_of_notMem hnot, SetFlag.shift_members,
        Finset.sum_image (hinj_mem f)]
      exact Finset.sum_le_sum fun X _ ↦ sum_val_shiftSet_le X hji
    · rw [setFlag_shiftInFamily_of_mem (not_not.mp hnot)]
  · rw [setFlag_shiftInFamily_of_notMem hnot₀, SetFlag.shift_members,
      Finset.sum_image (hinj_mem f₀)]
    exact sum_lt_sum_of_mem_lt f₀.members _ _ (fun X _ ↦ sum_val_shiftSet_le X hji)
      hX₀ (sum_val_shiftSet_lt (lt_of_le_of_ne hji hij_ne) hX₀_ne)

/-- Every independent set `ℱ` of `setFlagGraph (Fin n) T` can be transformed into a left-shifted
independent set `ℱ'` of the same cardinality via a finite sequence of left-shifts. -/
theorem SetFlag.exists_isLeftShifted_isIndepSet {n : ℕ} {T : Finset ℕ}
    {ℱ : Finset (SetFlag (Fin n) T)}
    (hind : (setFlagGraph (Fin n) T).IsIndepSet (ℱ : Set (SetFlag (Fin n) T))) :
    ∃ ℱ' : Finset (SetFlag (Fin n) T),
      (setFlagGraph (Fin n) T).IsIndepSet (ℱ' : Set (SetFlag (Fin n) T)) ∧
        SetFlag.IsLeftShifted ℱ' ∧ #ℱ' = #ℱ := by
  induction hpot : setFlagPotential ℱ using Nat.strong_induction_on generalizing ℱ with
  | ind m ih =>
    by_cases hls : SetFlag.IsLeftShifted ℱ
    · exact ⟨ℱ, hind, hls, rfl⟩
    · unfold SetFlag.IsLeftShifted at hls
      push Not at hls
      obtain ⟨i, j, hji, hne⟩ := hls
      have hlt : setFlagPotential (SetFlag.shiftFamily i j ℱ) < m :=
        hpot ▸ setFlagPotential_shiftFamily_lt hji hne
      obtain ⟨ℱ', hind', hls', hcard'⟩ :=
        ih _ hlt (SetFlag.isIndepSet_shiftFamily i j hind) rfl
      exact ⟨ℱ', hind', hls', hcard'.trans (SetFlag.card_shiftFamily i j ℱ)⟩

private def twoFlagPotential {n a b : ℕ} (ℱ : Finset (TwoFlag (Fin n) a b)) : ℕ :=
  ∑ f ∈ ℱ, ((∑ x ∈ f.lower, x.val) + ∑ x ∈ f.upper, x.val)

private lemma twoFlagPotential_shiftFamily_lt {n a b : ℕ} {ℱ : Finset (TwoFlag (Fin n) a b)}
    {i j : Fin n} (hji : j ≤ i) (hne : TwoFlag.shiftFamily i j ℱ ≠ ℱ) :
    twoFlagPotential (TwoFlag.shiftFamily i j ℱ) < twoFlagPotential ℱ := by
  unfold twoFlagPotential TwoFlag.shiftFamily
  rw [Finset.sum_image (twoFlag_injOn_shiftInFamily i j ℱ)]
  have hex : ∃ f ∈ ℱ, TwoFlag.shiftInFamily i j ℱ f ≠ f := by
    by_contra hall
    push Not at hall
    apply hne
    ext g
    simp only [TwoFlag.shiftFamily, Finset.mem_image]
    exact ⟨by rintro ⟨f, hf, rfl⟩; rwa [hall f hf], fun hg ↦ ⟨g, hg, hall g hg⟩⟩
  obtain ⟨f₀, hf₀, hf₀_ne⟩ := hex
  have hnot₀ : f₀.shift i j ∉ ℱ := by
    by_contra hmem₀
    exact hf₀_ne (twoFlag_shiftInFamily_of_mem hmem₀)
  have hf₀_shift_ne : f₀.shift i j ≠ f₀ := fun heq ↦ hnot₀ (heq.symm ▸ hf₀)
  have hij_ne : j ≠ i := fun h ↦ hf₀_shift_ne (by subst h; exact TwoFlag.shift_self j f₀)
  have hjlt : j < i := lt_of_le_of_ne hji hij_ne
  refine sum_lt_sum_of_mem_lt ℱ _ _ (fun f _ ↦ ?_) hf₀ ?_
  · by_cases hnot : f.shift i j ∉ ℱ
    · rw [twoFlag_shiftInFamily_of_notMem hnot, TwoFlag.shift_lower, TwoFlag.shift_upper]
      exact Nat.add_le_add (sum_val_shiftSet_le f.lower hji) (sum_val_shiftSet_le f.upper hji)
    · rw [twoFlag_shiftInFamily_of_mem (not_not.mp hnot)]
  · rw [twoFlag_shiftInFamily_of_notMem hnot₀, TwoFlag.shift_lower, TwoFlag.shift_upper]
    by_cases hlow : shiftSet i j f₀.lower = f₀.lower
    · have hupp : shiftSet i j f₀.upper ≠ f₀.upper := fun hu ↦
        hf₀_shift_ne (TwoFlag.ext hlow hu)
      rw [hlow]
      exact Nat.add_lt_add_left (sum_val_shiftSet_lt hjlt hupp) _
    · exact Nat.add_lt_add_of_lt_of_le
        (sum_val_shiftSet_lt hjlt hlow) (sum_val_shiftSet_le f₀.upper hji)

/-- Every independent set `ℱ` of `twoFlagGraph (Fin n) a b` can be transformed into a left-shifted
independent set `ℱ'` of the same cardinality via a finite sequence of left-shifts. -/
theorem TwoFlag.exists_isLeftShifted_isIndepSet {n a b : ℕ} {ℱ : Finset (TwoFlag (Fin n) a b)}
    (hind : (twoFlagGraph (Fin n) a b).IsIndepSet (ℱ : Set (TwoFlag (Fin n) a b))) :
    ∃ ℱ' : Finset (TwoFlag (Fin n) a b),
      (twoFlagGraph (Fin n) a b).IsIndepSet (ℱ' : Set (TwoFlag (Fin n) a b)) ∧
        TwoFlag.IsLeftShifted ℱ' ∧ #ℱ' = #ℱ := by
  induction hpot : twoFlagPotential ℱ using Nat.strong_induction_on generalizing ℱ with
  | ind m ih =>
    by_cases hls : TwoFlag.IsLeftShifted ℱ
    · exact ⟨ℱ, hind, hls, rfl⟩
    · unfold TwoFlag.IsLeftShifted at hls
      push Not at hls
      obtain ⟨i, j, hji, hne⟩ := hls
      have hlt : twoFlagPotential (TwoFlag.shiftFamily i j ℱ) < m :=
        hpot ▸ twoFlagPotential_shiftFamily_lt hji hne
      obtain ⟨ℱ', hind', hls', hcard'⟩ :=
        ih _ hlt (TwoFlag.isIndepSet_shiftFamily i j hind) rfl
      exact ⟨ℱ', hind', hls', hcard'.trans (TwoFlag.card_shiftFamily i j ℱ)⟩

/-- For every `n, a, b : ℕ`, the opposition graph `twoFlagGraph (Fin n) a b` admits a left-shifted
maximum independent set of size `(twoFlagGraph (Fin n) a b).indepNum`. -/
theorem TwoFlag.exists_isLeftShifted_isNIndepSet_indepNum (n a b : ℕ) :
    ∃ ℱ : Finset (TwoFlag (Fin n) a b),
      (twoFlagGraph (Fin n) a b).IsNIndepSet (twoFlagGraph (Fin n) a b).indepNum ℱ ∧
        TwoFlag.IsLeftShifted ℱ := by
  obtain ⟨ℱ₀, hℱ₀⟩ := (twoFlagGraph (Fin n) a b).exists_isNIndepSet_indepNum
  obtain ⟨ℱ, hind, hls, hcard⟩ := TwoFlag.exists_isLeftShifted_isIndepSet hℱ₀.isIndepSet
  exact ⟨ℱ, ⟨hind, hcard.trans hℱ₀.card_eq⟩, hls⟩

/-- Metsch's `i = 0` extremal family `TwoFlag.metschExample n a b 0` is left-shifted. -/
theorem TwoFlag.isLeftShifted_metschExample_zero (n a b : ℕ) :
    TwoFlag.IsLeftShifted (TwoFlag.metschExample n a b 0) := by
  intro i j hji
  ext f
  simp only [TwoFlag.shiftFamily, Finset.mem_image]
  refine ⟨?_, fun hf ↦ ⟨f, hf, ?_⟩⟩
  · rintro ⟨g, hg, rfl⟩
    by_cases hnot : g.shift i j ∉ TwoFlag.metschExample n a b 0
    · exfalso
      apply hnot
      rw [TwoFlag.metschExample_zero, Finset.mem_filter] at hg ⊢
      refine ⟨Finset.mem_univ _, fun x hx ↦ ?_⟩
      simp only [TwoFlag.shift_upper] at hx
      by_cases hgs : i ∈ g.upper ∧ j ∉ g.upper
      · rw [shiftSet_of_mem_of_notMem hgs.1 hgs.2] at hx
        rcases Finset.mem_insert.mp hx with rfl | hx'
        · exact lt_of_le_of_lt (Nat.add_le_add_right hji 1) (hg.2 i hgs.1)
        · exact hg.2 x (Finset.mem_erase.mp hx').2
      · rw [shiftSet_of_not hgs] at hx
        exact hg.2 x hx
    · rw [twoFlag_shiftInFamily_of_mem (not_not.mp hnot)]
      exact hg
  · apply twoFlag_shiftInFamily_of_mem
    rw [TwoFlag.metschExample_zero, Finset.mem_filter] at hf ⊢
    refine ⟨Finset.mem_univ _, fun x hx ↦ ?_⟩
    simp only [TwoFlag.shift_upper] at hx
    by_cases hfs : i ∈ f.upper ∧ j ∉ f.upper
    · rw [shiftSet_of_mem_of_notMem hfs.1 hfs.2] at hx
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact lt_of_le_of_lt (Nat.add_le_add_right hji 1) (hf.2 i hfs.1)
      · exact hf.2 x (Finset.mem_erase.mp hx').2
    · rw [shiftSet_of_not hfs] at hx
      exact hf.2 x hx

end LeftShifted

end Papers.arxiv_2506_20556
