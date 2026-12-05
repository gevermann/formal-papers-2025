module

/- Source paper attribution (adapted work):
Hai Jin, "Graded automorphisms of quantum affine spaces",
arXiv:2502.09946 (https://arxiv.org/abs/2502.09946),
Proc. Amer. Math. Soc. (2025), DOI: https://doi.org/10.1090/proc/17093.
Copyright © 2025 Hai Jin.
Licensed under Creative Commons Attribution 4.0 International (CC BY 4.0):
https://creativecommons.org/licenses/by/4.0/
Legal code: https://creativecommons.org/licenses/by/4.0/legalcode
Distributed without warranties (CC BY 4.0 Section 5).
Modifications: AI-generated Lean 4 formalization adapted from the source preprint.
No endorsement by the author is implied. -/

public import Mathlib.GroupTheory.SpecificGroups.Dihedral
public import Papers.arxiv_2502_09946.MainTheorem

/-!
# Concrete Examples, Characteristic Sharpness, and Counterexamples

This module formalizes the `4 × 4` block-decomposition and dihedral-group example from Section 4
of the paper (culminating in its graded automorphism semidirect product isomorphism), verifies
sharpness of the characteristic hypothesis `(-1 : k) ≠ 1` via `ZMod 2`, exhibits a concrete
counterexample to the literal left-multiplication direction in `\label{lemskel}` part (2), and
provides intended-domain non-vacuity witnesses for multi-parameter quantum affine spaces and their
graded automorphism groups.

For `exampleMatrixQ4 k` when `(-1 : k) ≠ 1`, the blocks are `{0, 1}` and `{2, 3}`,
`invariantPermSubgroup (exampleMatrixQ4 k)` has order `4` and is isomorphic to `C₂ × C₂`,
`compatiblePermSubgroup (exampleMatrixQ4 k)` has order `8` and is isomorphic to `DihedralGroup 4`,
their quotient is isomorphic to `C₂`, `blockDiagSubgroup (exampleMatrixQ4 k)` is isomorphic to
`GL (Fin 2) k × GL (Fin 2) k`, and over any field `k` with `(-1 : k) ≠ 1` we obtain
`GradedAut (exampleMatrixQ4 k) ≃* (GL (Fin 2) k × GL (Fin 2) k) ⋊[swapGLProdAction k] C₂`. Over
`ZMod 2`, `-1 = 1` collapses `exampleMatrixQ4 (ZMod 2)` to all ones (`blockCount = 1`, `24`
compatible permutations). On `exampleMatrixQ2 (2 : ℚ)` with `π = (0 1 2)` and
`m = permMatrixGL ℚ π`, `permMatrixGL ℚ π * m ∉ blockDiagSubgroup (exampleMatrixQ2 (2 : ℚ))`
whereas `permMatrixGL ℚ π⁻¹ * m ∈ blockDiagSubgroup (exampleMatrixQ2 (2 : ℚ))`.

## Main declarations

* `QuantumAffineSpace.exampleMatrixQ4`, `QuantumAffineSpace.isMultAntisymmetric_exampleMatrixQ4`:
  the `4 × 4` parameter matrix of Section 4 and its multiplicative antisymmetry.
* `QuantumAffineSpace.block_exampleMatrixQ4_zero`, `QuantumAffineSpace.block_exampleMatrixQ4_one`,
  `QuantumAffineSpace.block_exampleMatrixQ4_two`, `QuantumAffineSpace.block_exampleMatrixQ4_three`,
  `QuantumAffineSpace.blockCount_exampleMatrixQ4`: explicit block decomposition when `(-1 : k) ≠ 1`.
* `QuantumAffineSpace.invariantPermSubgroup_exampleMatrixQ4_eq`,
  `QuantumAffineSpace.card_invariantPermSubgroup_exampleMatrixQ4`,
  `QuantumAffineSpace.invariantPermExampleMatrixQ4MulEquiv`: `C₂ × C₂` structure of `I_q`.
* `QuantumAffineSpace.compatiblePermSubgroup_exampleMatrixQ4_eq`,
  `QuantumAffineSpace.card_compatiblePermSubgroup_exampleMatrixQ4`,
  `QuantumAffineSpace.compatiblePermExampleMatrixQ4DihedralEquiv`: `D₄` structure of `P_q`.
* `QuantumAffineSpace.quotientExampleMatrixQ4MulEquiv`,
  `QuantumAffineSpace.blockDiagExampleMatrixQ4MulEquiv`, `QuantumAffineSpace.swapGLProdAction`,
  `QuantumAffineSpace.gradedAutExampleMatrixQ4MulEquiv`: quotient `C₂`, `GL₂(k) × GL₂(k)`
  block-diagonal isomorphism, swap action, and `(GL₂(k) × GL₂(k)) ⋊ C₂` graded automorphism group.
* `QuantumAffineSpace.exampleMatrixQ4_zmod2_eq_allOnes`,
  `QuantumAffineSpace.blockCount_exampleMatrixQ4_zmod2`,
  `QuantumAffineSpace.card_compatiblePermSubgroup_exampleMatrixQ4_zmod2`: characteristic-2
  sharpness counterexample.
* `QuantumAffineSpace.isMultAntisymmetric_exampleMatrixQ1`,
  `QuantumAffineSpace.isMultAntisymmetric_exampleMatrixQ2`,
  `QuantumAffineSpace.isMultAntisymmetric_exampleMatrixQ2_two`,
  `QuantumAffineSpace.counterexamplePerm`, `QuantumAffineSpace.counterexampleAutMatrix`,
  `QuantumAffineSpace.permMatrixGL_mul_notMem_blockDiagSubgroup_exampleMatrixQ2_two`,
  `QuantumAffineSpace.permMatrixGL_inv_mul_mem_blockDiagSubgroup_exampleMatrixQ2_two`:
  counterexample to literal `r_π m ∈ Im Φ` in `\label{lemskel}` part (2) and confirmation of
  `r_{π⁻¹} m ∈ Im Φ`.

* `QuantumAffineSpace.counterexampleAlevChamarieQ`,
  `QuantumAffineSpace.counterexampleAlevChamarieMat`: `2 × 2` multiplicatively antisymmetric
  parameter matrix and invertible matrix satisfying literal `\label{lemmaquantumplane1}` for
  `i < j`, `s < t` while failing `autMatrixSubgroup` at `s = n - 1` (`s = n`).

## Source correspondence

* `\label{lemmaquantumplane1}` and `\label{remarkquantumplane1}`
  (`s = n` quantifier counterexample):
  `QuantumAffineSpace.counterexampleAlevChamarieQ`,
  `QuantumAffineSpace.counterexampleAlevChamarieMat`,
  `QuantumAffineSpace.counterexampleAlevChamarie_literal_eq1`,
  `QuantumAffineSpace.counterexampleAlevChamarie_literal_eq2`,
  `QuantumAffineSpace.transposeGL_counterexampleAlevChamarie_notMem_autMatrixSubgroup`,
  `QuantumAffineSpace.counterexampleAlevChamarie_all_indices_fail`.
* Section 3 (Examples for `3 × 3` matrices `q₁`, `q₂`):
  `QuantumAffineSpace.isMultAntisymmetric_exampleMatrixQ1`,
  `QuantumAffineSpace.isMultAntisymmetric_exampleMatrixQ2`,
  `QuantumAffineSpace.gen_mul_ne_exampleMatrixQ1_two`,
  `QuantumAffineSpace.gen_mul_ne_exampleMatrixQ2_two`.
* `\label{lemskel}` (part (2) counterexample and repaired statement verification):
  `QuantumAffineSpace.counterexamplePerm`, `QuantumAffineSpace.counterexampleAutMatrix`,
  `QuantumAffineSpace.counterexampleAutMatrix_mem_autMatrixSubgroup`,
  `QuantumAffineSpace.counterexamplePerm_mem_skeletonSet`,
  `QuantumAffineSpace.permMatrixGL_mul_notMem_blockDiagSubgroup_exampleMatrixQ2_two`,
  `QuantumAffineSpace.permMatrixGL_inv_mul_mem_blockDiagSubgroup_exampleMatrixQ2_two`.
* Section 4 (Example for `4 × 4` block matrix with `±1` entries):
  `QuantumAffineSpace.exampleMatrixQ4`, `QuantumAffineSpace.isMultAntisymmetric_exampleMatrixQ4`,
  `QuantumAffineSpace.block_exampleMatrixQ4_zero`, `QuantumAffineSpace.block_exampleMatrixQ4_one`,
  `QuantumAffineSpace.block_exampleMatrixQ4_two`, `QuantumAffineSpace.block_exampleMatrixQ4_three`,
  `QuantumAffineSpace.blockCount_exampleMatrixQ4`,
  `QuantumAffineSpace.invariantPermSubgroup_exampleMatrixQ4_eq`,
  `QuantumAffineSpace.card_invariantPermSubgroup_exampleMatrixQ4`,
  `QuantumAffineSpace.invariantPermExampleMatrixQ4MulEquiv`,
  `QuantumAffineSpace.compatiblePermSubgroup_exampleMatrixQ4_eq`,
  `QuantumAffineSpace.card_compatiblePermSubgroup_exampleMatrixQ4`,
  `QuantumAffineSpace.compatiblePermExampleMatrixQ4DihedralEquiv`,
  `QuantumAffineSpace.quotientExampleMatrixQ4MulEquiv`,
  `QuantumAffineSpace.blockDiagExampleMatrixQ4MulEquiv`,
  `QuantumAffineSpace.swapGLProdAction`,
  `QuantumAffineSpace.gradedAutExampleMatrixQ4MulEquiv`.

## Formalization Notes

1. In `\label{lemmaquantumplane1}` (`main.tex` lines 124–131), Equations `(2.1)` and `(2.2)`
   share `\forall 1 \le i < j \le n, 1 \le s < t \le n`, omitting `s = n` in `(2.2)`. On
   `counterexampleAlevChamarieQ` and `counterexampleAlevChamarieMat` over `ℚ`, the literal
   `i < j, s < t` conditions hold while `transposeGL` lies outside `autMatrixSubgroup`.
2. In `\label{lemskel}` part (2), the source states `r_π m ∈ Im Φ` for `m ∈ M(O_q(k^n))` and
   `π ∈ Skel(m)` under `(r_π)_{ij} = δ_{i, π(j)}`. Over `ℚ` with `q = exampleMatrixQ2 (2 : ℚ)`,
   `π = (0 1 2)`, and `m = permMatrixGL ℚ π`,
   `permMatrixGL ℚ π * m ∉ blockDiagSubgroup (exampleMatrixQ2 (2 : ℚ))`, whereas
   `permMatrixGL ℚ π⁻¹ * m ∈ blockDiagSubgroup (exampleMatrixQ2 (2 : ℚ))`.
3. In the Section 4 example for `exampleMatrixQ4 k`, the text assumes implicitly `char k ≠ 2`
   (`(-1 : k) ≠ 1`); in characteristic `2`, `-1 = 1` gives `1` block and `24` compatible
   permutations. The text also calls `D₄` the dihedral group "of order 4" when its order is `8`.
-/

public section

open scoped Matrix

namespace QuantumAffineSpace

/-! ### 1. The `4 × 4` block matrix example -/

section ExampleQ4

variable (k : Type*) [Ring k]

/-- The `4 × 4` parameter matrix with `1` in the two diagonal `2 × 2` blocks `{0, 1}` and `{2, 3}`
and `-1` in the two off-diagonal `2 × 2` blocks. -/
def exampleMatrixQ4 : Matrix (Fin 4) (Fin 4) k :=
  Matrix.of fun i j ↦
    if (i.val < 2 ∧ j.val < 2) ∨ (2 ≤ i.val ∧ 2 ≤ j.val) then 1 else -1

theorem exampleMatrixQ4_def :
    exampleMatrixQ4 k =
      Matrix.of fun i j ↦
        if (i.val < 2 ∧ j.val < 2) ∨ (2 ≤ i.val ∧ 2 ≤ j.val) then 1 else -1 := by rfl

@[simp, grind =]
theorem exampleMatrixQ4_apply (i j : Fin 4) :
    exampleMatrixQ4 k i j =
      if (i.val < 2 ∧ j.val < 2) ∨ (2 ≤ i.val ∧ 2 ≤ j.val) then 1 else -1 := by rfl

/-- `exampleMatrixQ4 k` is multiplicatively antisymmetric over any ring `k`. -/
theorem isMultAntisymmetric_exampleMatrixQ4 : (exampleMatrixQ4 k).IsMultAntisymmetric := by
  refine ⟨fun i ↦ ?_, fun i j ↦ ?_⟩
  · fin_cases i <;> simp
  · fin_cases i <;> fin_cases j <;> simp

end ExampleQ4

section ExampleQ4Blocks

variable {k : Type*} [Ring k]

private lemma exampleMatrixQ4_apply_iff (i j : Fin 4) :
    exampleMatrixQ4 k i j = if (i.val < 2 ↔ j.val < 2) then 1 else -1 := by
  rw [exampleMatrixQ4_apply]
  have hiff : ((i.val < 2 ∧ j.val < 2) ∨ (2 ≤ i.val ∧ 2 ≤ j.val)) ↔ (i.val < 2 ↔ j.val < 2) := by
    omega
  simp only [hiff]

private lemma row_eq_iff_exampleMatrixQ4 (hchar : (-1 : k) ≠ 1) (i j : Fin 4) :
    (∀ s : Fin 4, exampleMatrixQ4 k i s = exampleMatrixQ4 k j s) ↔
      (i.val < 2 ↔ j.val < 2) := by
  refine ⟨fun h ↦ ?_, fun h s ↦ ?_⟩
  · have h0 := h 0
    rw [exampleMatrixQ4_apply_iff, exampleMatrixQ4_apply_iff] at h0
    have h0lt : (0 : Fin 4).val < 2 := by decide
    by_cases hi : i.val < 2 <;> by_cases hj : j.val < 2
    · exact iff_of_true hi hj
    · exfalso; simp only [hi, hj, h0lt, iff_true, ↓reduceIte] at h0; exact hchar h0.symm
    · exfalso; simp only [hi, hj, h0lt, iff_true, ↓reduceIte] at h0; exact hchar h0
    · exact iff_of_false hi hj
  · rw [exampleMatrixQ4_apply_iff, exampleMatrixQ4_apply_iff]; simp only [h]

private lemma block_exampleMatrixQ4_of_lt (hchar : (-1 : k) ≠ 1) {a : Fin 4} (ha : a.val < 2) :
    block (exampleMatrixQ4 k) a = {0, 1} := by
  ext i; rw [mem_block_iff, row_eq_iff_exampleMatrixQ4 hchar]; fin_cases i <;> simp [ha]

private lemma block_exampleMatrixQ4_of_ge (hchar : (-1 : k) ≠ 1) {a : Fin 4} (ha : ¬a.val < 2) :
    block (exampleMatrixQ4 k) a = {2, 3} := by
  ext i; rw [mem_block_iff, row_eq_iff_exampleMatrixQ4 hchar]; fin_cases i <;> simp [ha]

/-- When `(-1 : k) ≠ 1`, the block of `0` in `exampleMatrixQ4 k` is `{0, 1}`. -/
theorem block_exampleMatrixQ4_zero (hchar : (-1 : k) ≠ 1) :
    block (exampleMatrixQ4 k) 0 = {0, 1} := block_exampleMatrixQ4_of_lt hchar (by decide)

/-- When `(-1 : k) ≠ 1`, the block of `1` in `exampleMatrixQ4 k` is `{0, 1}`. -/
theorem block_exampleMatrixQ4_one (hchar : (-1 : k) ≠ 1) :
    block (exampleMatrixQ4 k) 1 = {0, 1} := block_exampleMatrixQ4_of_lt hchar (by decide)

/-- When `(-1 : k) ≠ 1`, the block of `2` in `exampleMatrixQ4 k` is `{2, 3}`. -/
theorem block_exampleMatrixQ4_two (hchar : (-1 : k) ≠ 1) :
    block (exampleMatrixQ4 k) 2 = {2, 3} := block_exampleMatrixQ4_of_ge hchar (by decide)

/-- When `(-1 : k) ≠ 1`, the block of `3` in `exampleMatrixQ4 k` is `{2, 3}`. -/
theorem block_exampleMatrixQ4_three (hchar : (-1 : k) ≠ 1) :
    block (exampleMatrixQ4 k) 3 = {2, 3} := block_exampleMatrixQ4_of_ge hchar (by decide)

private lemma block_exampleMatrixQ4_eq_iff (hchar : (-1 : k) ≠ 1) (i j : Fin 4) :
    block (exampleMatrixQ4 k) i = block (exampleMatrixQ4 k) j ↔ (i.val < 2 ↔ j.val < 2) := by
  rw [block_eq_block_iff, row_eq_iff_exampleMatrixQ4 hchar]

/-- When `(-1 : k) ≠ 1`, `exampleMatrixQ4 k` has exactly `2` blocks. -/
theorem blockCount_exampleMatrixQ4 (hchar : (-1 : k) ≠ 1) :
    blockCount (exampleMatrixQ4 k) = 2 := by
  rw [← card_blockPartition_parts, blockPartition_parts]
  have himg : (Finset.univ.image (block (exampleMatrixQ4 k)) : Finset (Finset (Fin 4))) =
      {{0, 1}, {2, 3}} := by
    ext s
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    refine ⟨?_, ?_⟩
    · rintro ⟨i, rfl⟩
      fin_cases i
      · exact Or.inl (block_exampleMatrixQ4_zero hchar)
      · exact Or.inl (block_exampleMatrixQ4_one hchar)
      · exact Or.inr (block_exampleMatrixQ4_two hchar)
      · exact Or.inr (block_exampleMatrixQ4_three hchar)
    · rintro (rfl | rfl)
      · exact ⟨0, block_exampleMatrixQ4_zero hchar⟩
      · exact ⟨2, block_exampleMatrixQ4_two hchar⟩
  rw [himg]; decide

end ExampleQ4Blocks

section ExampleQ4Perms

variable {k : Type*} [Ring k]

private abbrev q4Rot : Equiv.Perm (Fin 4) :=
  Equiv.swap (0 : Fin 4) 2 * Equiv.swap 2 1 * Equiv.swap 1 3

private abbrev q4Refl : Equiv.Perm (Fin 4) := Equiv.swap (0 : Fin 4) 1

private abbrev q4PermSet : Finset (Equiv.Perm (Fin 4)) :=
  { 1, Equiv.swap (0 : Fin 4) 1, Equiv.swap (2 : Fin 4) 3,
    Equiv.swap (0 : Fin 4) 1 * Equiv.swap 2 3,
    Equiv.swap (0 : Fin 4) 3 * Equiv.swap 1 2,
    Equiv.swap (0 : Fin 4) 2 * Equiv.swap 1 3,
    Equiv.swap (0 : Fin 4) 3 * Equiv.swap 3 1 * Equiv.swap 1 2,
    Equiv.swap (0 : Fin 4) 2 * Equiv.swap 2 1 * Equiv.swap 1 3 }

private abbrev q4InvSet : Finset (Equiv.Perm (Fin 4)) :=
  { 1, Equiv.swap (0 : Fin 4) 1, Equiv.swap (2 : Fin 4) 3,
    Equiv.swap (0 : Fin 4) 1 * Equiv.swap 2 3 }

private lemma mem_compatiblePermSubgroup_exampleMatrixQ4_iff (hchar : (-1 : k) ≠ 1)
    (π : Equiv.Perm (Fin 4)) :
    π ∈ compatiblePermSubgroup (exampleMatrixQ4 k) ↔
      ∀ i j : Fin 4, ((π i).val < 2 ↔ (π j).val < 2) ↔ (i.val < 2 ↔ j.val < 2) := by
  rw [mem_compatiblePermSubgroup_iff]
  refine forall₂_congr fun i j ↦ ?_
  rw [exampleMatrixQ4_apply_iff, exampleMatrixQ4_apply_iff]
  by_cases h1 : (π i).val < 2 ↔ (π j).val < 2 <;> by_cases h2 : i.val < 2 ↔ j.val < 2
  · simp only [h1, h2, ↓reduceIte]
  · simp only [h1, h2, ↓reduceIte, iff_false, not_true_eq_false]; exact hchar.symm
  · simp only [h1, h2, ↓reduceIte, false_iff, not_true_eq_false]; exact ⟨hchar, False.elim⟩
  · simp only [h1, h2, ↓reduceIte]

private lemma mem_compatiblePermSubgroup_exampleMatrixQ4_iff_mem_finset (hchar : (-1 : k) ≠ 1)
    (π : Equiv.Perm (Fin 4)) :
    π ∈ compatiblePermSubgroup (exampleMatrixQ4 k) ↔ π ∈ q4PermSet := by
  rw [mem_compatiblePermSubgroup_exampleMatrixQ4_iff hchar]; revert π; decide

/-- When `(-1 : k) ≠ 1`, the compatible permutation subgroup of `exampleMatrixQ4 k` consists of the
8 permutations `1`, `(0 1)`, `(2 3)`, `(0 1)(2 3)`, `(0 3)(1 2)`, `(0 2)(1 3)`, `(0 3 1 2)`, and
`(0 2 1 3)`. -/
theorem compatiblePermSubgroup_exampleMatrixQ4_eq (hchar : (-1 : k) ≠ 1) :
    (compatiblePermSubgroup (exampleMatrixQ4 k) : Set (Equiv.Perm (Fin 4))) =
      { 1, Equiv.swap (0 : Fin 4) 1, Equiv.swap (2 : Fin 4) 3,
        Equiv.swap (0 : Fin 4) 1 * Equiv.swap 2 3,
        Equiv.swap (0 : Fin 4) 3 * Equiv.swap 1 2,
        Equiv.swap (0 : Fin 4) 2 * Equiv.swap 1 3,
        Equiv.swap (0 : Fin 4) 3 * Equiv.swap 3 1 * Equiv.swap 1 2,
        Equiv.swap (0 : Fin 4) 2 * Equiv.swap 2 1 * Equiv.swap 1 3 } := by
  ext π
  rw [SetLike.mem_coe, mem_compatiblePermSubgroup_exampleMatrixQ4_iff_mem_finset hchar]
  simp [q4PermSet]

/-- When `(-1 : k) ≠ 1`, `compatiblePermSubgroup (exampleMatrixQ4 k)` has cardinality `8`. -/
theorem card_compatiblePermSubgroup_exampleMatrixQ4 (hchar : (-1 : k) ≠ 1) :
    Nat.card (compatiblePermSubgroup (exampleMatrixQ4 k)) = 8 := by
  have e : compatiblePermSubgroup (exampleMatrixQ4 k) ≃ q4PermSet :=
    Equiv.subtypeEquivRight (mem_compatiblePermSubgroup_exampleMatrixQ4_iff_mem_finset hchar)
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe]; decide

private lemma mem_invariantPermSubgroup_exampleMatrixQ4_iff_mem_finset (hchar : (-1 : k) ≠ 1)
    (π : compatiblePermSubgroup (exampleMatrixQ4 k)) :
    π ∈ invariantPermSubgroup (exampleMatrixQ4 k) ↔ π.1 ∈ q4InvSet := by
  rw [mem_invariantPermSubgroup_iff_block_apply]
  simp only [block_exampleMatrixQ4_eq_iff hchar]
  exact (show ∀ σ : Equiv.Perm (Fin 4),
    (∀ i : Fin 4, (σ i).val < 2 ↔ i.val < 2) ↔ σ ∈ q4InvSet by decide) π.1

/-- When `(-1 : k) ≠ 1`, the underlying permutations of `invariantPermSubgroup (exampleMatrixQ4 k)`
are `{1, (0 1), (2 3), (0 1)(2 3)}`. -/
theorem invariantPermSubgroup_exampleMatrixQ4_eq (hchar : (-1 : k) ≠ 1) :
    Subtype.val '' (invariantPermSubgroup (exampleMatrixQ4 k) :
        Set (compatiblePermSubgroup (exampleMatrixQ4 k))) =
      { 1, Equiv.swap (0 : Fin 4) 1, Equiv.swap (2 : Fin 4) 3,
        Equiv.swap (0 : Fin 4) 1 * Equiv.swap 2 3 } := by
  ext σ
  simp only [Set.mem_image, SetLike.mem_coe, Set.mem_insert_iff, Set.mem_singleton_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨π, hπ, rfl⟩
    simpa [q4InvSet] using (mem_invariantPermSubgroup_exampleMatrixQ4_iff_mem_finset hchar π).mp hπ
  · intro hσ
    have hmem_inv : σ ∈ q4InvSet := by simpa [q4InvSet] using hσ
    have hsub : q4InvSet ⊆ q4PermSet := by decide
    have hcomp : σ ∈ compatiblePermSubgroup (exampleMatrixQ4 k) :=
      (mem_compatiblePermSubgroup_exampleMatrixQ4_iff_mem_finset hchar σ).mpr (hsub hmem_inv)
    exact ⟨⟨σ, hcomp⟩,
      (mem_invariantPermSubgroup_exampleMatrixQ4_iff_mem_finset hchar ⟨σ, hcomp⟩).mpr hmem_inv, rfl⟩

/-- When `(-1 : k) ≠ 1`, `invariantPermSubgroup (exampleMatrixQ4 k)` has cardinality `4`. -/
theorem card_invariantPermSubgroup_exampleMatrixQ4 (hchar : (-1 : k) ≠ 1) :
    Nat.card (invariantPermSubgroup (exampleMatrixQ4 k)) = 4 := by
  let e : invariantPermSubgroup (exampleMatrixQ4 k) ≃ q4InvSet :=
    { toFun := fun x ↦
        ⟨x.1.1, (mem_invariantPermSubgroup_exampleMatrixQ4_iff_mem_finset hchar x.1).mp x.2⟩
      invFun := fun y ↦
        let hsub : q4InvSet ⊆ q4PermSet := by decide
        let hcomp : y.1 ∈ compatiblePermSubgroup (exampleMatrixQ4 k) :=
          (mem_compatiblePermSubgroup_exampleMatrixQ4_iff_mem_finset hchar y.1).mpr (hsub y.2)
        ⟨⟨y.1, hcomp⟩,
          (mem_invariantPermSubgroup_exampleMatrixQ4_iff_mem_finset hchar ⟨y.1, hcomp⟩).mpr y.2⟩
      left_inv := fun _ ↦ Subtype.ext (Subtype.ext rfl)
      right_inv := fun _ ↦ Subtype.ext rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe]; decide

private def q4InvOfC2Prod (p : Multiplicative (ZMod 2) × Multiplicative (ZMod 2)) :
    Equiv.Perm (Fin 4) :=
  (if Multiplicative.toAdd p.1 = 0 then (1 : Equiv.Perm (Fin 4)) else Equiv.swap 0 1) *
    (if Multiplicative.toAdd p.2 = 0 then (1 : Equiv.Perm (Fin 4)) else Equiv.swap 2 3)

private lemma q4InvOfC2Prod_mem (p : Multiplicative (ZMod 2) × Multiplicative (ZMod 2)) :
    q4InvOfC2Prod p ∈ q4InvSet := by
  rcases p with ⟨a, b⟩
  change q4InvOfC2Prod (Multiplicative.ofAdd (Multiplicative.toAdd a),
    Multiplicative.ofAdd (Multiplicative.toAdd b)) ∈ q4InvSet
  generalize Multiplicative.toAdd a = x; generalize Multiplicative.toAdd b = y
  fin_cases x <;> fin_cases y <;> decide

private lemma q4InvOfC2Prod_mul
    (p₁ p₂ : Multiplicative (ZMod 2) × Multiplicative (ZMod 2)) :
    q4InvOfC2Prod (p₁ * p₂) = q4InvOfC2Prod p₁ * q4InvOfC2Prod p₂ := by
  rcases p₁ with ⟨a₁, b₁⟩; rcases p₂ with ⟨a₂, b₂⟩
  change q4InvOfC2Prod (Multiplicative.ofAdd (Multiplicative.toAdd a₁ + Multiplicative.toAdd a₂),
    Multiplicative.ofAdd (Multiplicative.toAdd b₁ + Multiplicative.toAdd b₂)) =
    q4InvOfC2Prod (Multiplicative.ofAdd (Multiplicative.toAdd a₁),
      Multiplicative.ofAdd (Multiplicative.toAdd b₁)) *
    q4InvOfC2Prod (Multiplicative.ofAdd (Multiplicative.toAdd a₂),
      Multiplicative.ofAdd (Multiplicative.toAdd b₂))
  generalize Multiplicative.toAdd a₁ = x₁; generalize Multiplicative.toAdd b₁ = y₁
  generalize Multiplicative.toAdd a₂ = x₂; generalize Multiplicative.toAdd b₂ = y₂
  fin_cases x₁ <;> fin_cases y₁ <;> fin_cases x₂ <;> fin_cases y₂ <;> decide

private def q4InvToC2Prod (π : Equiv.Perm (Fin 4)) :
    Multiplicative (ZMod 2) × Multiplicative (ZMod 2) :=
  (Multiplicative.ofAdd (if π 0 = 0 then 0 else 1),
    Multiplicative.ofAdd (if π 2 = 2 then 0 else 1))

private lemma q4InvToC2Prod_left_inv
    (p : Multiplicative (ZMod 2) × Multiplicative (ZMod 2)) :
    q4InvToC2Prod (q4InvOfC2Prod p) = p := by
  rcases p with ⟨a, b⟩
  have ha : Multiplicative.ofAdd (Multiplicative.toAdd a) = a := rfl
  have hb : Multiplicative.ofAdd (Multiplicative.toAdd b) = b := rfl
  rw [← ha, ← hb]
  generalize Multiplicative.toAdd a = x; generalize Multiplicative.toAdd b = y
  fin_cases x <;> fin_cases y <;> decide

private lemma q4InvToC2Prod_right_inv {π : Equiv.Perm (Fin 4)} (hπ : π ∈ q4InvSet) :
    q4InvOfC2Prod (q4InvToC2Prod π) = π := by revert π hπ; decide

/-- When `(-1 : k) ≠ 1`, the invariant compatible permutation subgroup of `exampleMatrixQ4 k` is
isomorphic to `C₂ × C₂ = Multiplicative (ZMod 2) × Multiplicative (ZMod 2)`. -/
def invariantPermExampleMatrixQ4MulEquiv (hchar : (-1 : k) ≠ 1) :
    invariantPermSubgroup (exampleMatrixQ4 k) ≃*
      (Multiplicative (ZMod 2) × Multiplicative (ZMod 2)) :=
  MulEquiv.symm
    { toFun := fun p ↦
        let hsub : q4InvSet ⊆ q4PermSet := by decide
        let hinv : q4InvOfC2Prod p ∈ q4InvSet := q4InvOfC2Prod_mem p
        let hcomp : q4InvOfC2Prod p ∈ compatiblePermSubgroup (exampleMatrixQ4 k) :=
          (mem_compatiblePermSubgroup_exampleMatrixQ4_iff_mem_finset hchar _).mpr (hsub hinv)
        ⟨⟨q4InvOfC2Prod p, hcomp⟩,
          (mem_invariantPermSubgroup_exampleMatrixQ4_iff_mem_finset hchar ⟨_, hcomp⟩).mpr hinv⟩
      invFun := fun π ↦ q4InvToC2Prod π.1.1
      left_inv := q4InvToC2Prod_left_inv
      right_inv := fun π ↦ Subtype.ext <| Subtype.ext <|
        q4InvToC2Prod_right_inv
          ((mem_invariantPermSubgroup_exampleMatrixQ4_iff_mem_finset hchar π.1).mp π.2)
      map_mul' := fun p₁ p₂ ↦ Subtype.ext <| Subtype.ext <| q4InvOfC2Prod_mul p₁ p₂ }

@[simp, grind =]
theorem coe_invariantPermExampleMatrixQ4MulEquiv_symm_apply (hchar : (-1 : k) ≠ 1)
    (p : Multiplicative (ZMod 2) × Multiplicative (ZMod 2)) :
    (((invariantPermExampleMatrixQ4MulEquiv hchar).symm p :
        invariantPermSubgroup (exampleMatrixQ4 k)) :
        compatiblePermSubgroup (exampleMatrixQ4 k)).1 =
      (if Multiplicative.toAdd p.1 = 0 then (1 : Equiv.Perm (Fin 4)) else Equiv.swap 0 1) *
        (if Multiplicative.toAdd p.2 = 0 then (1 : Equiv.Perm (Fin 4)) else Equiv.swap 2 3) := by
  rfl

@[simp, grind =]
theorem invariantPermExampleMatrixQ4MulEquiv_apply (hchar : (-1 : k) ≠ 1)
    (π : invariantPermSubgroup (exampleMatrixQ4 k)) :
    invariantPermExampleMatrixQ4MulEquiv hchar π =
      (Multiplicative.ofAdd (if π.1.1 0 = 0 then 0 else 1),
        Multiplicative.ofAdd (if π.1.1 2 = 2 then 0 else 1)) := by rfl

private def q4PermOfDihedral : DihedralGroup 4 → Equiv.Perm (Fin 4)
  | DihedralGroup.r i => q4Rot ^ i.val
  | DihedralGroup.sr i => q4Refl * q4Rot ^ i.val

private lemma q4PermOfDihedral_mem (d : DihedralGroup 4) : q4PermOfDihedral d ∈ q4PermSet := by
  rcases d with i | i <;> fin_cases i <;> decide

private lemma q4PermOfDihedral_mul (d₁ d₂ : DihedralGroup 4) :
    q4PermOfDihedral (d₁ * d₂) = q4PermOfDihedral d₁ * q4PermOfDihedral d₂ := by
  rcases d₁ with i | i <;> rcases d₂ with j | j <;> fin_cases i <;> fin_cases j <;> decide

private def q4PermToDihedral (π : Equiv.Perm (Fin 4)) : DihedralGroup 4 :=
  if π = 1 then DihedralGroup.r 0
  else if π = q4Rot then DihedralGroup.r 1
  else if π = q4Rot ^ 2 then DihedralGroup.r 2
  else if π = q4Rot ^ 3 then DihedralGroup.r 3
  else if π = q4Refl then DihedralGroup.sr 0
  else if π = q4Refl * q4Rot then DihedralGroup.sr 1
  else if π = q4Refl * q4Rot ^ 2 then DihedralGroup.sr 2
  else DihedralGroup.sr 3

private lemma q4PermToDihedral_left_inv (d : DihedralGroup 4) :
    q4PermToDihedral (q4PermOfDihedral d) = d := by
  rcases d with i | i <;> fin_cases i <;> decide

private lemma q4PermToDihedral_right_inv {π : Equiv.Perm (Fin 4)} (hπ : π ∈ q4PermSet) :
    q4PermOfDihedral (q4PermToDihedral π) = π := by revert π hπ; decide

/-- When `(-1 : k) ≠ 1`, the compatible permutation subgroup of `exampleMatrixQ4 k` is isomorphic
to the dihedral group `DihedralGroup 4` of order `8`. -/
def compatiblePermExampleMatrixQ4DihedralEquiv (hchar : (-1 : k) ≠ 1) :
    compatiblePermSubgroup (exampleMatrixQ4 k) ≃* DihedralGroup 4 :=
  MulEquiv.symm
    { toFun := fun d ↦
        ⟨q4PermOfDihedral d,
          (mem_compatiblePermSubgroup_exampleMatrixQ4_iff_mem_finset hchar _).mpr
            (q4PermOfDihedral_mem d)⟩
      invFun := fun π ↦ q4PermToDihedral π.1
      left_inv := q4PermToDihedral_left_inv
      right_inv := fun π ↦ Subtype.ext <|
        q4PermToDihedral_right_inv
          ((mem_compatiblePermSubgroup_exampleMatrixQ4_iff_mem_finset hchar π.1).mp π.2)
      map_mul' := fun d₁ d₂ ↦ Subtype.ext <| q4PermOfDihedral_mul d₁ d₂ }

@[simp, grind =]
theorem coe_compatiblePermExampleMatrixQ4DihedralEquiv_symm_r (hchar : (-1 : k) ≠ 1)
    (i : ZMod 4) :
    ((compatiblePermExampleMatrixQ4DihedralEquiv hchar).symm (DihedralGroup.r i) :
        Equiv.Perm (Fin 4)) =
      (Equiv.swap (0 : Fin 4) 2 * Equiv.swap 2 1 * Equiv.swap 1 3) ^ i.val := by rfl

@[simp, grind =]
theorem coe_compatiblePermExampleMatrixQ4DihedralEquiv_symm_sr (hchar : (-1 : k) ≠ 1)
    (i : ZMod 4) :
    ((compatiblePermExampleMatrixQ4DihedralEquiv hchar).symm (DihedralGroup.sr i) :
        Equiv.Perm (Fin 4)) =
      Equiv.swap (0 : Fin 4) 1 *
        (Equiv.swap (0 : Fin 4) 2 * Equiv.swap 2 1 * Equiv.swap 1 3) ^ i.val := by rfl

private def q4BlockParity (π : Equiv.Perm (Fin 4)) : Multiplicative (ZMod 2) :=
  Multiplicative.ofAdd (if (π 0).val < 2 then 0 else 1)

private lemma q4BlockParity_mul {π σ : Equiv.Perm (Fin 4)}
    (hπ : π ∈ q4PermSet) (hσ : σ ∈ q4PermSet) :
    q4BlockParity (π * σ) = q4BlockParity π * q4BlockParity σ := by
  revert π σ hπ hσ; decide

private lemma q4BlockParity_eq_one_iff {π : Equiv.Perm (Fin 4)} (hπ : π ∈ q4PermSet) :
    q4BlockParity π = 1 ↔ π ∈ q4InvSet := by revert π hπ; decide

private def q4BlockParityHom (hchar : (-1 : k) ≠ 1) :
    compatiblePermSubgroup (exampleMatrixQ4 k) →* Multiplicative (ZMod 2) where
  toFun π := q4BlockParity π.1
  map_one' := rfl
  map_mul' π σ :=
    q4BlockParity_mul
      ((mem_compatiblePermSubgroup_exampleMatrixQ4_iff_mem_finset hchar π.1).mp π.2)
      ((mem_compatiblePermSubgroup_exampleMatrixQ4_iff_mem_finset hchar σ.1).mp σ.2)

private lemma q4BlockParityHom_ker (hchar : (-1 : k) ≠ 1) :
    (q4BlockParityHom hchar).ker = invariantPermSubgroup (exampleMatrixQ4 k) := by
  ext π
  rw [MonoidHom.mem_ker, mem_invariantPermSubgroup_exampleMatrixQ4_iff_mem_finset hchar]
  exact q4BlockParity_eq_one_iff
    ((mem_compatiblePermSubgroup_exampleMatrixQ4_iff_mem_finset hchar π.1).mp π.2)

private lemma q4BlockParityHom_surjective (hchar : (-1 : k) ≠ 1) :
    Function.Surjective (q4BlockParityHom hchar) := by
  intro y
  have hy : Multiplicative.ofAdd (Multiplicative.toAdd y) = y := rfl
  rw [← hy]; generalize Multiplicative.toAdd y = x
  fin_cases x
  · exact ⟨1, rfl⟩
  · have hmem : q4Rot ∈ compatiblePermSubgroup (exampleMatrixQ4 k) :=
      (mem_compatiblePermSubgroup_exampleMatrixQ4_iff_mem_finset hchar q4Rot).mpr (by decide)
    exact ⟨⟨q4Rot, hmem⟩, show q4BlockParity q4Rot = Multiplicative.ofAdd (1 : ZMod 2) by decide⟩

/-- When `(-1 : k) ≠ 1`, the quotient of `compatiblePermSubgroup (exampleMatrixQ4 k)` by
`invariantPermSubgroup (exampleMatrixQ4 k)` is isomorphic to `Multiplicative (ZMod 2)`. -/
noncomputable def quotientExampleMatrixQ4MulEquiv (hchar : (-1 : k) ≠ 1) :
    (compatiblePermSubgroup (exampleMatrixQ4 k) ⧸ invariantPermSubgroup (exampleMatrixQ4 k)) ≃*
      Multiplicative (ZMod 2) :=
  (QuotientGroup.quotientMulEquivOfEq (q4BlockParityHom_ker hchar).symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective (q4BlockParityHom hchar)
      (q4BlockParityHom_surjective hchar))

@[simp, grind =]
theorem quotientExampleMatrixQ4MulEquiv_mk (hchar : (-1 : k) ≠ 1)
    (π : compatiblePermSubgroup (exampleMatrixQ4 k)) :
    quotientExampleMatrixQ4MulEquiv hchar (QuotientGroup.mk π) =
      Multiplicative.ofAdd (if (π.1 0).val < 2 then 0 else 1) := by rfl

@[grind =]
theorem quotientExampleMatrixQ4MulEquiv_symm_ofAdd_zero (hchar : (-1 : k) ≠ 1) :
    (quotientExampleMatrixQ4MulEquiv hchar).symm (Multiplicative.ofAdd (0 : ZMod 2)) = 1 := by
  change (quotientExampleMatrixQ4MulEquiv hchar).symm 1 = 1
  exact map_one _

@[simp, grind =]
theorem quotientExampleMatrixQ4MulEquiv_symm_ofAdd_one (hchar : (-1 : k) ≠ 1) :
    (quotientExampleMatrixQ4MulEquiv hchar).symm (Multiplicative.ofAdd (1 : ZMod 2)) =
      QuotientGroup.mk
        ⟨Equiv.swap (0 : Fin 4) 2 * Equiv.swap 1 3, by
          rw [← SetLike.mem_coe, compatiblePermSubgroup_exampleMatrixQ4_eq hchar]
          simp⟩ := by
  apply (quotientExampleMatrixQ4MulEquiv hchar).injective
  rw [MulEquiv.apply_symm_apply, quotientExampleMatrixQ4MulEquiv_mk]
  change Multiplicative.ofAdd (1 : ZMod 2) =
    Multiplicative.ofAdd
      (if (((Equiv.swap (0 : Fin 4) 2 * Equiv.swap 1 3 : Equiv.Perm (Fin 4)) 0).val < 2)
        then 0 else 1)
  exact congr_arg Multiplicative.ofAdd (by decide)

end ExampleQ4Perms

section ExampleQ4BlockDiag

variable {k : Type*} [CommRing k]

private def q4BlockDiagMat (A B : Matrix (Fin 2) (Fin 2) k) : Matrix (Fin 4) (Fin 4) k :=
  Matrix.of fun i j ↦
    if hi : i.val < 2 then
      if hj : j.val < 2 then A ⟨i.val, hi⟩ ⟨j.val, hj⟩ else 0
    else
      if hj : j.val < 2 then 0 else B ⟨i.val - 2, by omega⟩ ⟨j.val - 2, by omega⟩

private lemma q4BlockDiagMat_one :
    q4BlockDiagMat (1 : Matrix (Fin 2) (Fin 2) k) 1 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [q4BlockDiagMat]

private lemma q4BlockDiagMat_mul (A₁ B₁ A₂ B₂ : Matrix (Fin 2) (Fin 2) k) :
    q4BlockDiagMat (A₁ * A₂) (B₁ * B₂) = q4BlockDiagMat A₁ B₁ * q4BlockDiagMat A₂ B₂ := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [q4BlockDiagMat, Matrix.mul_apply, Fin.sum_univ_four, Fin.sum_univ_two]

private def q4UpperLeft (M : Matrix (Fin 4) (Fin 4) k) : Matrix (Fin 2) (Fin 2) k :=
  Matrix.of fun i j ↦ M ⟨i.val, by omega⟩ ⟨j.val, by omega⟩

private def q4LowerRight (M : Matrix (Fin 4) (Fin 4) k) : Matrix (Fin 2) (Fin 2) k :=
  Matrix.of fun i j ↦ M ⟨i.val + 2, by omega⟩ ⟨j.val + 2, by omega⟩

private lemma q4UpperLeft_q4BlockDiagMat (A B : Matrix (Fin 2) (Fin 2) k) :
    q4UpperLeft (q4BlockDiagMat A B) = A := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [q4UpperLeft, q4BlockDiagMat]

private lemma q4LowerRight_q4BlockDiagMat (A B : Matrix (Fin 2) (Fin 2) k) :
    q4LowerRight (q4BlockDiagMat A B) = B := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [q4LowerRight, q4BlockDiagMat]

private lemma q4BlockDiagMat_of_offDiag_zero {M : Matrix (Fin 4) (Fin 4) k}
    (h : ∀ i j : Fin 4, ¬(i.val < 2 ↔ j.val < 2) → M i j = 0) :
    q4BlockDiagMat (q4UpperLeft M) (q4LowerRight M) = M := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp only [q4BlockDiagMat, q4UpperLeft, q4LowerRight,
    Matrix.of_apply]
  all_goals first | rfl | exact (h _ _ (by decide)).symm

private lemma q4BlockDiagMat_mem_blockDiagSubgroup (hchar : (-1 : k) ≠ 1)
    (A B : GL (Fin 2) k) :
    (⟨q4BlockDiagMat A.val B.val, q4BlockDiagMat A.inv B.inv,
      by rw [← q4BlockDiagMat_mul, A.val_inv, B.val_inv, q4BlockDiagMat_one],
      by rw [← q4BlockDiagMat_mul, A.inv_val, B.inv_val, q4BlockDiagMat_one]⟩ : GL (Fin 4) k) ∈
      blockDiagSubgroup (exampleMatrixQ4 k) := by
  rw [mem_blockDiagSubgroup_iff]
  intro i j hij
  have hij' : ¬(i.val < 2 ↔ j.val < 2) := mt (block_exampleMatrixQ4_eq_iff hchar i j).mpr hij
  fin_cases i <;> fin_cases j <;> simp [q4BlockDiagMat] at hij' ⊢

private lemma q4UpperLeft_mul_of_offDiag_zero {M N : Matrix (Fin 4) (Fin 4) k}
    (hM : ∀ i j : Fin 4, ¬(i.val < 2 ↔ j.val < 2) → M i j = 0)
    (hN : ∀ i j : Fin 4, ¬(i.val < 2 ↔ j.val < 2) → N i j = 0) :
    q4UpperLeft (M * N) = q4UpperLeft M * q4UpperLeft N := by
  conv_lhs =>
    rw [← q4BlockDiagMat_of_offDiag_zero hM, ← q4BlockDiagMat_of_offDiag_zero hN,
      ← q4BlockDiagMat_mul, q4UpperLeft_q4BlockDiagMat]

private lemma q4LowerRight_mul_of_offDiag_zero {M N : Matrix (Fin 4) (Fin 4) k}
    (hM : ∀ i j : Fin 4, ¬(i.val < 2 ↔ j.val < 2) → M i j = 0)
    (hN : ∀ i j : Fin 4, ¬(i.val < 2 ↔ j.val < 2) → N i j = 0) :
    q4LowerRight (M * N) = q4LowerRight M * q4LowerRight N := by
  conv_lhs =>
    rw [← q4BlockDiagMat_of_offDiag_zero hM, ← q4BlockDiagMat_of_offDiag_zero hN,
      ← q4BlockDiagMat_mul, q4LowerRight_q4BlockDiagMat]

private lemma q4UpperLeft_one : q4UpperLeft (1 : Matrix (Fin 4) (Fin 4) k) = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [q4UpperLeft]

private lemma q4LowerRight_one : q4LowerRight (1 : Matrix (Fin 4) (Fin 4) k) = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [q4LowerRight]

private lemma offDiag_zero_of_mem_blockDiagSubgroup (hchar : (-1 : k) ≠ 1)
    {m : GL (Fin 4) k} (hm : m ∈ blockDiagSubgroup (exampleMatrixQ4 k)) :
    ∀ i j : Fin 4, ¬(i.val < 2 ↔ j.val < 2) → m.val i j = 0 := fun i j hij ↦
  (mem_blockDiagSubgroup_iff.mp hm) i j (mt (block_exampleMatrixQ4_eq_iff hchar i j).mp hij)

/-- When `(-1 : k) ≠ 1`, `blockDiagSubgroup (exampleMatrixQ4 k)` is canonically isomorphic to
`GL (Fin 2) k × GL (Fin 2) k` by extracting the two `2 × 2` diagonal blocks. -/
noncomputable def blockDiagExampleMatrixQ4MulEquiv (hchar : (-1 : k) ≠ 1) :
    blockDiagSubgroup (exampleMatrixQ4 k) ≃* (GL (Fin 2) k × GL (Fin 2) k) where
  toFun m :=
    let hm := offDiag_zero_of_mem_blockDiagSubgroup hchar m.2
    let hminv : ∀ i j : Fin 4, ¬(i.val < 2 ↔ j.val < 2) → m.1.inv i j = 0 :=
      offDiag_zero_of_mem_blockDiagSubgroup hchar
        ((blockDiagSubgroup (exampleMatrixQ4 k)).inv_mem m.2)
    ( ⟨q4UpperLeft m.1.val, q4UpperLeft m.1.inv,
        by rw [← q4UpperLeft_mul_of_offDiag_zero hm hminv, m.1.val_inv, q4UpperLeft_one],
        by rw [← q4UpperLeft_mul_of_offDiag_zero hminv hm, m.1.inv_val, q4UpperLeft_one]⟩,
      ⟨q4LowerRight m.1.val, q4LowerRight m.1.inv,
        by rw [← q4LowerRight_mul_of_offDiag_zero hm hminv, m.1.val_inv, q4LowerRight_one],
        by rw [← q4LowerRight_mul_of_offDiag_zero hminv hm, m.1.inv_val, q4LowerRight_one]⟩ )
  invFun p :=
    ⟨⟨q4BlockDiagMat p.1.val p.2.val, q4BlockDiagMat p.1.inv p.2.inv,
      by rw [← q4BlockDiagMat_mul, p.1.val_inv, p.2.val_inv, q4BlockDiagMat_one],
      by rw [← q4BlockDiagMat_mul, p.1.inv_val, p.2.inv_val, q4BlockDiagMat_one]⟩,
      q4BlockDiagMat_mem_blockDiagSubgroup hchar p.1 p.2⟩
  left_inv m := Subtype.ext <| Units.ext <|
    q4BlockDiagMat_of_offDiag_zero (offDiag_zero_of_mem_blockDiagSubgroup hchar m.2)
  right_inv p := Prod.ext
    (Units.ext (q4UpperLeft_q4BlockDiagMat p.1.val p.2.val))
    (Units.ext (q4LowerRight_q4BlockDiagMat p.1.val p.2.val))
  map_mul' m₁ m₂ := by
    have hm₁ := offDiag_zero_of_mem_blockDiagSubgroup hchar m₁.2
    have hm₂ := offDiag_zero_of_mem_blockDiagSubgroup hchar m₂.2
    exact Prod.ext
      (Units.ext (q4UpperLeft_mul_of_offDiag_zero hm₁ hm₂))
      (Units.ext (q4LowerRight_mul_of_offDiag_zero hm₁ hm₂))

@[simp, grind =]
theorem blockDiagExampleMatrixQ4MulEquiv_apply_fst_val (hchar : (-1 : k) ≠ 1)
    (m : blockDiagSubgroup (exampleMatrixQ4 k)) (i j : Fin 2) :
    (blockDiagExampleMatrixQ4MulEquiv hchar m).1.val i j =
      m.1.val ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ := by rfl

@[simp, grind =]
theorem blockDiagExampleMatrixQ4MulEquiv_apply_snd_val (hchar : (-1 : k) ≠ 1)
    (m : blockDiagSubgroup (exampleMatrixQ4 k)) (i j : Fin 2) :
    (blockDiagExampleMatrixQ4MulEquiv hchar m).2.val i j =
      m.1.val ⟨i.val + 2, by omega⟩ ⟨j.val + 2, by omega⟩ := by rfl

@[simp, grind =]
theorem coe_blockDiagExampleMatrixQ4MulEquiv_symm_val (hchar : (-1 : k) ≠ 1)
    (A B : GL (Fin 2) k) (i j : Fin 4) :
    (((blockDiagExampleMatrixQ4MulEquiv hchar).symm (A, B) :
        blockDiagSubgroup (exampleMatrixQ4 k)) : GL (Fin 4) k).val i j =
      if hi : i.val < 2 then
        if hj : j.val < 2 then A.val ⟨i.val, hi⟩ ⟨j.val, hj⟩ else 0
      else
        if hj : j.val < 2 then 0 else B.val ⟨i.val - 2, by omega⟩ ⟨j.val - 2, by omega⟩ := by
  rfl

variable (k) in
/-- The swap action of `Multiplicative (ZMod 2)` on `GL (Fin 2) k × GL (Fin 2) k`, sending the
nontrivial element to `(A, B) ↦ (B, A)`. -/
def swapGLProdAction :
    Multiplicative (ZMod 2) →* MulAut (GL (Fin 2) k × GL (Fin 2) k) where
  toFun x :=
    if Multiplicative.toAdd x = 0 then MulEquiv.refl _
    else MulEquiv.prodComm
  map_one' := by
    change (if (0 : ZMod 2) = 0 then MulEquiv.refl _ else MulEquiv.prodComm) = 1; rfl
  map_mul' x y := by
    change (if Multiplicative.toAdd x + Multiplicative.toAdd y = 0 then MulEquiv.refl _
      else MulEquiv.prodComm) =
      (if Multiplicative.toAdd x = 0 then MulEquiv.refl _ else MulEquiv.prodComm) *
      (if Multiplicative.toAdd y = 0 then MulEquiv.refl _ else MulEquiv.prodComm)
    generalize Multiplicative.toAdd x = a; generalize Multiplicative.toAdd y = b
    fin_cases a <;> fin_cases b <;> ext ⟨A, B⟩ <;> rfl

/-- The identity element of `Multiplicative (ZMod 2)` acts trivially under `swapGLProdAction k`. -/
@[grind =]
theorem swapGLProdAction_one (p : GL (Fin 2) k × GL (Fin 2) k) :
    swapGLProdAction k 1 p = p := by rw [map_one, MulAut.one_apply]

@[simp, grind =]
theorem swapGLProdAction_gen (p : GL (Fin 2) k × GL (Fin 2) k) :
    swapGLProdAction k (Multiplicative.ofAdd (1 : ZMod 2)) p = (p.2, p.1) := by
  change (if (1 : ZMod 2) = 0 then MulEquiv.refl _ else MulEquiv.prodComm) p = (p.2, p.1)
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  simp [h10, Prod.swap]

/-- `blockDiagExampleMatrixQ4MulEquiv` and `quotientExampleMatrixQ4MulEquiv` intertwine the
canonical block-permutation conjugation action `blockPermConjAction` with `swapGLProdAction k`. -/
theorem blockDiag_exampleMatrixQ4_mulEquiv_conj (hchar : (-1 : k) ≠ 1)
    (x : compatiblePermSubgroup (exampleMatrixQ4 k) ⧸ invariantPermSubgroup (exampleMatrixQ4 k))
    (m : blockDiagSubgroup (exampleMatrixQ4 k)) :
    blockDiagExampleMatrixQ4MulEquiv hchar
        (blockPermConjAction (isMultAntisymmetric_exampleMatrixQ4 k).mul_swap x m) =
      swapGLProdAction k (quotientExampleMatrixQ4MulEquiv hchar x)
        (blockDiagExampleMatrixQ4MulEquiv hchar m) := by
  induction x using QuotientGroup.induction_on with
  | H π =>
    have hπ : π.1 ∈ q4PermSet :=
      (mem_compatiblePermSubgroup_exampleMatrixQ4_iff_mem_finset hchar π.1).mp π.2
    have hq_val : quotientExampleMatrixQ4MulEquiv hchar (QuotientGroup.mk π) =
        q4BlockParity π.1 := rfl
    rw [hq_val]
    by_cases hinv : π ∈ invariantPermSubgroup (exampleMatrixQ4 k)
    · have h1 : q4BlockParity π.1 = 1 :=
        (q4BlockParity_eq_one_iff hπ).mpr
          ((mem_invariantPermSubgroup_exampleMatrixQ4_iff_mem_finset hchar π).mp hinv)
      have hmk1 : (QuotientGroup.mk π :
          compatiblePermSubgroup (exampleMatrixQ4 k) ⧸ invariantPermSubgroup (exampleMatrixQ4 k)) =
          1 := (QuotientGroup.eq_one_iff π).mpr hinv
      rw [h1, hmk1, map_one, MulAut.one_apply, swapGLProdAction_one]
    · have hpar : q4BlockParity π.1 = Multiplicative.ofAdd (1 : ZMod 2) := by
        have hnotinv : π.1 ∉ q4InvSet :=
          mt (mem_invariantPermSubgroup_exampleMatrixQ4_iff_mem_finset hchar π).mpr hinv
        have hne : q4BlockParity π.1 ≠ 1 := mt (q4BlockParity_eq_one_iff hπ).mp hnotinv
        exact (show ∀ σ : Equiv.Perm (Fin 4), σ ∈ q4PermSet → q4BlockParity σ ≠ 1 →
          q4BlockParity σ = Multiplicative.ofAdd (1 : ZMod 2) by decide) π.1 hπ hne
      have hswap : Equiv.swap (0 : Fin 4) 2 * Equiv.swap 1 3 ∈
          compatiblePermSubgroup (exampleMatrixQ4 k) :=
        (mem_compatiblePermSubgroup_exampleMatrixQ4_iff_mem_finset hchar _).mpr (by decide)
      let τ : compatiblePermSubgroup (exampleMatrixQ4 k) :=
        ⟨Equiv.swap (0 : Fin 4) 2 * Equiv.swap 1 3, hswap⟩
      have hord : ordRep (exampleMatrixQ4 k) π = τ.1 := by
        have hπ_blocks : ∀ i : Fin 4,
            block (exampleMatrixQ4 k) (π.1 i) = block (exampleMatrixQ4 k) (τ.1 i) := by
          have hnotinv : π.1 ∉ q4InvSet :=
            mt (mem_invariantPermSubgroup_exampleMatrixQ4_iff_mem_finset hchar π).mpr hinv
          intro i; rw [block_exampleMatrixQ4_eq_iff hchar]
          exact (show ∀ σ : Equiv.Perm (Fin 4), σ ∈ q4PermSet → σ ∉ q4InvSet → ∀ a : Fin 4,
            (σ a).val < 2 ↔
              (((Equiv.swap (0 : Fin 4) 2 * Equiv.swap 1 3 : Equiv.Perm (Fin 4)) a).val < 2) by
            decide) π.1 hπ hnotinv i
        have hord_eq : ordRep (exampleMatrixQ4 k) π = ordRep (exampleMatrixQ4 k) τ := by
          refine ordRep_congr (Equiv.ext fun w ↦ ?_)
          induction w using blockQuotient_ind with
          | h i =>
            rw [compatiblePermToBlockQuotientPerm_apply_mk,
              compatiblePermToBlockQuotientPerm_apply_mk, blockQuotientMk_eq_iff]
            exact hπ_blocks i
        rw [hord_eq]
        have hlt_ord : ∀ a b : Fin 4,
            block (exampleMatrixQ4 k) a = block (exampleMatrixQ4 k) b → a < b →
              ordRep (exampleMatrixQ4 k) τ a < ordRep (exampleMatrixQ4 k) τ b := by
          intro a b hab hlt
          have hmk : blockQuotientMk (exampleMatrixQ4 k) a =
              blockQuotientMk (exampleMatrixQ4 k) b := blockQuotientMk_eq_iff.mpr hab
          have ha : a ∈ blockOfQuotient (exampleMatrixQ4 k)
              (blockQuotientMk (exampleMatrixQ4 k) a) := (mem_blockOfQuotient_iff _).mpr rfl
          have hb : b ∈ blockOfQuotient (exampleMatrixQ4 k)
              (blockQuotientMk (exampleMatrixQ4 k) a) := (mem_blockOfQuotient_iff _).mpr hmk.symm
          rw [ordRep_apply_block _ τ ⟨a, ha⟩, ordRep_apply_block _ τ ⟨b, hb⟩]
          exact (blockOrderIsoOfCompatiblePerm (exampleMatrixQ4 k) τ _).strictMono hlt
        have h01 : (ordRep (exampleMatrixQ4 k) τ 0).val < (ordRep (exampleMatrixQ4 k) τ 1).val :=
          hlt_ord 0 1 (by rw [block_exampleMatrixQ4_zero hchar, block_exampleMatrixQ4_one hchar])
            (by decide)
        have h23 : (ordRep (exampleMatrixQ4 k) τ 2).val < (ordRep (exampleMatrixQ4 k) τ 3).val :=
          hlt_ord 2 3 (by rw [block_exampleMatrixQ4_two hchar, block_exampleMatrixQ4_three hchar])
            (by decide)
        have hmem_ord (i : Fin 4) :
            (ordRep (exampleMatrixQ4 k) τ i).val < 2 ↔
              ((Equiv.swap (0 : Fin 4) 2 * Equiv.swap 1 3 : Equiv.Perm (Fin 4)) i).val < 2 :=
          (block_exampleMatrixQ4_eq_iff hchar _ _).mp (block_ordRep_eq _ τ i)
        have hm0 : ¬(ordRep (exampleMatrixQ4 k) τ 0).val < 2 := (hmem_ord 0).not.mpr (by decide)
        have hm1 : ¬(ordRep (exampleMatrixQ4 k) τ 1).val < 2 := (hmem_ord 1).not.mpr (by decide)
        have hm2 : (ordRep (exampleMatrixQ4 k) τ 2).val < 2 := (hmem_ord 2).mpr (by decide)
        have hm3 : (ordRep (exampleMatrixQ4 k) τ 3).val < 2 := (hmem_ord 3).mpr (by decide)
        ext i; fin_cases i
        · change (ordRep (exampleMatrixQ4 k) τ 0).val = 2; omega
        · change (ordRep (exampleMatrixQ4 k) τ 1).val = 3; omega
        · change (ordRep (exampleMatrixQ4 k) τ 2).val = 0; omega
        · change (ordRep (exampleMatrixQ4 k) τ 3).val = 1; omega
      rw [hpar, swapGLProdAction_gen]
      have hconj_entry (a b : Fin 4) :
          ((blockPermConjAction (isMultAntisymmetric_exampleMatrixQ4 k).mul_swap
            (QuotientGroup.mk π) m : blockDiagSubgroup (exampleMatrixQ4 k)) : GL (Fin 4) k).val
            a b = m.1.val (τ.1 a) (τ.1 b) := by
        rw [coe_blockPermConjAction_apply, blockPermMatrixSection_mk, hord]
        have hτinv : τ.1⁻¹ = τ.1 :=
          show (Equiv.swap (0 : Fin 4) 2 * Equiv.swap 1 3)⁻¹ =
            Equiv.swap (0 : Fin 4) 2 * Equiv.swap 1 3 by decide
        rw [← map_inv, hτinv]
        simpa only [Units.val_mul, coe_permMatrixGL, hτinv] using
          permMatrix_mul_matrix_mul_permMatrix_inv_apply (k := k) τ.1 m.1.val a b
      refine Prod.ext (Units.ext <| Matrix.ext fun r s ↦ ?_) (Units.ext <| Matrix.ext fun r s ↦ ?_)
      · change ((blockPermConjAction (isMultAntisymmetric_exampleMatrixQ4 k).mul_swap
          (QuotientGroup.mk π) m : blockDiagSubgroup (exampleMatrixQ4 k)) : GL (Fin 4) k).val
          ⟨r.val, by omega⟩ ⟨s.val, by omega⟩ =
          m.1.val ⟨r.val + 2, by omega⟩ ⟨s.val + 2, by omega⟩
        rw [hconj_entry]; fin_cases r <;> fin_cases s <;> rfl
      · change ((blockPermConjAction (isMultAntisymmetric_exampleMatrixQ4 k).mul_swap
          (QuotientGroup.mk π) m : blockDiagSubgroup (exampleMatrixQ4 k)) : GL (Fin 4) k).val
          ⟨r.val + 2, by omega⟩ ⟨s.val + 2, by omega⟩ =
          m.1.val ⟨r.val, by omega⟩ ⟨s.val, by omega⟩
        rw [hconj_entry]; fin_cases r <;> fin_cases s <;> rfl

end ExampleQ4BlockDiag

section ExampleQ4GradedAut

variable {k : Type*} [Field k]

/-- Over any field `k` with `(-1 : k) ≠ 1` (`char k ≠ 2`), the graded automorphism group of
`QuantumAffineSpace (exampleMatrixQ4 k)` is isomorphic to the semidirect product
`(GL (Fin 2) k × GL (Fin 2) k) ⋊[swapGLProdAction k] Multiplicative (ZMod 2)`. -/
noncomputable def gradedAutExampleMatrixQ4MulEquiv (hchar : (-1 : k) ≠ 1) :
    GradedAut (exampleMatrixQ4 k) ≃*
      (GL (Fin 2) k × GL (Fin 2) k) ⋊[swapGLProdAction k] Multiplicative (ZMod 2) := by
  let eBD : (∀ w : blockQuotient (exampleMatrixQ4 k),
      GL (Fin (blockOfQuotient (exampleMatrixQ4 k) w).card) k) ≃*
      (GL (Fin 2) k × GL (Fin 2) k) :=
    (blockDiagFinMulEquivRange (exampleMatrixQ4 k)).trans (blockDiagExampleMatrixQ4MulEquiv hchar)
  let eQ := quotientExampleMatrixQ4MulEquiv hchar
  have heBD_conj : ∀ x M,
      eBD (blockPermFinConjAction (isMultAntisymmetric_exampleMatrixQ4 k).mul_swap x M) =
        swapGLProdAction k (eQ x) (eBD M) := by
    intro x M
    have hrange : blockDiagFinMulEquivRange (exampleMatrixQ4 k)
        (blockPermFinConjAction (isMultAntisymmetric_exampleMatrixQ4 k).mul_swap x M) =
        blockPermConjAction (isMultAntisymmetric_exampleMatrixQ4 k).mul_swap x
          (blockDiagFinMulEquivRange (exampleMatrixQ4 k) M) := by
      apply Subtype.ext
      rw [coe_blockDiagFinMulEquivRange, coe_blockPermConjAction_apply,
        coe_blockDiagFinMulEquivRange, blockDiagFinEmbedding_blockPermFinConjAction]
    change blockDiagExampleMatrixQ4MulEquiv hchar (blockDiagFinMulEquivRange (exampleMatrixQ4 k)
      (blockPermFinConjAction (isMultAntisymmetric_exampleMatrixQ4 k).mul_swap x M)) = _
    rw [hrange]
    exact blockDiag_exampleMatrixQ4_mulEquiv_conj hchar x
      (blockDiagFinMulEquivRange (exampleMatrixQ4 k) M)
  refine (gradedAutMulEquivSemidirect (isMultAntisymmetric_exampleMatrixQ4 k)).trans
    { toFun := fun p ↦ ⟨eBD p.left, eQ p.right⟩
      invFun := fun p ↦ ⟨eBD.symm p.left, eQ.symm p.right⟩
      left_inv := fun p ↦ by cases p; simp
      right_inv := fun p ↦ by cases p; simp
      map_mul' := fun p₁ p₂ ↦ by
        cases p₁ with | mk M₁ x₁ =>
        cases p₂ with | mk M₂ x₂ =>
        apply SemidirectProduct.ext
        · simp only [SemidirectProduct.mul_left, map_mul, heBD_conj]
        · simp only [SemidirectProduct.mul_right, map_mul] }

@[simp, grind =]
theorem gradedAutExampleMatrixQ4MulEquiv_apply_right (hchar : (-1 : k) ≠ 1)
    (f : GradedAut (exampleMatrixQ4 k)) :
    (gradedAutExampleMatrixQ4MulEquiv hchar f).right =
      quotientExampleMatrixQ4MulEquiv hchar
        (autMatrixToQuotientPerm (isMultAntisymmetric_exampleMatrixQ4 k)
          (gradedAutMulEquivAutMatrix (exampleMatrixQ4 k) f)) := by
  change quotientExampleMatrixQ4MulEquiv hchar
    (gradedAutMulEquivSemidirect (isMultAntisymmetric_exampleMatrixQ4 k) f).right = _
  rw [gradedAutMulEquivSemidirect_apply_right]

@[simp, grind =]
theorem autMatrix_gradedAutExampleMatrixQ4MulEquiv_symm (hchar : (-1 : k) ≠ 1)
    (p : (GL (Fin 2) k × GL (Fin 2) k) ⋊[swapGLProdAction k] Multiplicative (ZMod 2)) :
    autMatrix (exampleMatrixQ4 k) ((gradedAutExampleMatrixQ4MulEquiv hchar).symm p) =
      ((blockDiagExampleMatrixQ4MulEquiv hchar).symm p.left : GL (Fin 4) k) *
        blockPermMatrixSection (isMultAntisymmetric_exampleMatrixQ4 k).mul_swap
          ((quotientExampleMatrixQ4MulEquiv hchar).symm p.right) := by
  change autMatrix (exampleMatrixQ4 k)
    ((gradedAutMulEquivSemidirect (isMultAntisymmetric_exampleMatrixQ4 k)).symm
      ⟨(blockDiagFinMulEquivRange (exampleMatrixQ4 k)).symm
          ((blockDiagExampleMatrixQ4MulEquiv hchar).symm p.left),
        (quotientExampleMatrixQ4MulEquiv hchar).symm p.right⟩) = _
  rw [autMatrix_gradedAutMulEquivSemidirect_symm,
    blockDiagFinEmbedding_blockDiagFinMulEquivRange_symm]

end ExampleQ4GradedAut

/-! ### 2. Characteristic-2 sharpness counterexample -/

section Char2Sharpness

/-- Over `ZMod 2`, `-1 = 1` so `exampleMatrixQ4 (ZMod 2)` equals the `4 × 4` all-ones matrix. -/
theorem exampleMatrixQ4_zmod2_eq_allOnes :
    exampleMatrixQ4 (ZMod 2) = Matrix.of fun _ _ : Fin 4 ↦ (1 : ZMod 2) := by
  ext i j; fin_cases i <;> fin_cases j <;> decide

/-- Over `ZMod 2`, `exampleMatrixQ4 (ZMod 2)` has only `1` block (not `2`). -/
theorem blockCount_exampleMatrixQ4_zmod2 :
    blockCount (exampleMatrixQ4 (ZMod 2)) = 1 := by
  rw [← card_blockPartition_parts, blockPartition_parts]
  have hall : ∀ i : Fin 4, block (exampleMatrixQ4 (ZMod 2)) i = Finset.univ := fun i ↦ by
    ext j; rw [mem_block_iff, exampleMatrixQ4_zmod2_eq_allOnes]; simp
  have himg : (Finset.univ.image (block (exampleMatrixQ4 (ZMod 2))) : Finset (Finset (Fin 4))) =
      {Finset.univ} := by
    ext s
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_singleton, hall]
    exact ⟨fun ⟨_, h⟩ ↦ h.symm, fun h ↦ ⟨0, h.symm⟩⟩
  rw [himg, Finset.card_singleton]

/-- Over `ZMod 2`, every permutation of `Fin 4` is compatible with `exampleMatrixQ4 (ZMod 2)`. -/
theorem compatiblePermSubgroup_exampleMatrixQ4_zmod2 :
    compatiblePermSubgroup (exampleMatrixQ4 (ZMod 2)) = ⊤ := by
  ext π; simp [exampleMatrixQ4_zmod2_eq_allOnes]

/-- Over `ZMod 2`, `compatiblePermSubgroup (exampleMatrixQ4 (ZMod 2))` has order `24` (not `8`). -/
theorem card_compatiblePermSubgroup_exampleMatrixQ4_zmod2 :
    Nat.card (compatiblePermSubgroup (exampleMatrixQ4 (ZMod 2))) = 24 := by
  rw [compatiblePermSubgroup_exampleMatrixQ4_zmod2]
  have e : (⊤ : Subgroup (Equiv.Perm (Fin 4))) ≃ Equiv.Perm (Fin 4) := Subgroup.topEquiv.toEquiv
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]
  decide

end Char2Sharpness

/-! ### 3. Counterexample to literal `r_π m ∈ Im Φ` in `\label{lemskel}` part (2) -/

section Lemma42Counterexample

/-- For any nonzero `a` in a field `k`, `exampleMatrixQ1 a` is multiplicatively antisymmetric. -/
theorem isMultAntisymmetric_exampleMatrixQ1 {k : Type*} [Field k] {a : k} (ha : a ≠ 0) :
    (exampleMatrixQ1 a).IsMultAntisymmetric := by
  refine ⟨fun i ↦ ?_, fun i j ↦ ?_⟩
  · fin_cases i <;> simp
  · fin_cases i <;> fin_cases j <;> simp [mul_inv_cancel₀ ha, inv_mul_cancel₀ ha]

/-- For any nonzero `a` in a field `k`, `exampleMatrixQ2 a` is multiplicatively antisymmetric. -/
theorem isMultAntisymmetric_exampleMatrixQ2 {k : Type*} [Field k] {a : k} (ha : a ≠ 0) :
    (exampleMatrixQ2 a).IsMultAntisymmetric := by
  refine ⟨fun i ↦ ?_, fun i j ↦ ?_⟩
  · fin_cases i <;> simp
  · fin_cases i <;> fin_cases j <;> simp [mul_inv_cancel₀ ha, inv_mul_cancel₀ ha]

/-- `exampleMatrixQ2 (2 : ℚ)` is multiplicatively antisymmetric. -/
theorem isMultAntisymmetric_exampleMatrixQ2_two :
    (exampleMatrixQ2 (2 : ℚ)).IsMultAntisymmetric :=
  isMultAntisymmetric_exampleMatrixQ2 (by norm_num)

/-- The `3`-cycle `0 ↦ 1 ↦ 2 ↦ 0` in `Equiv.Perm (Fin 3)`. -/
def counterexamplePerm : Equiv.Perm (Fin 3) :=
  Equiv.swap 0 1 * Equiv.swap 1 2

theorem counterexamplePerm_def :
    counterexamplePerm = Equiv.swap 0 1 * Equiv.swap 1 2 := by rfl

/-- The permutation matrix `permMatrixGL ℚ counterexamplePerm` in `GL (Fin 3) ℚ`. -/
noncomputable def counterexampleAutMatrix : GL (Fin 3) ℚ :=
  permMatrixGL ℚ counterexamplePerm

theorem counterexampleAutMatrix_def :
    counterexampleAutMatrix = permMatrixGL ℚ counterexamplePerm := by rfl

/-- `counterexamplePerm` is compatible with `exampleMatrixQ2 (2 : ℚ)`. -/
theorem counterexamplePerm_mem_compatiblePermSubgroup :
    counterexamplePerm ∈ compatiblePermSubgroup (exampleMatrixQ2 (2 : ℚ)) := by
  rw [← SetLike.mem_coe,
    compatiblePermSubgroup_exampleMatrixQ2 (by norm_num) (by norm_num) (by norm_num)]
  simp [counterexamplePerm_def]

/-- `counterexampleAutMatrix` belongs to `autMatrixSubgroup (exampleMatrixQ2 (2 : ℚ))`. -/
theorem counterexampleAutMatrix_mem_autMatrixSubgroup :
    counterexampleAutMatrix ∈ autMatrixSubgroup (exampleMatrixQ2 (2 : ℚ)) :=
  permMatrixGL_mem_autMatrixSubgroup isMultAntisymmetric_exampleMatrixQ2_two
    counterexamplePerm_mem_compatiblePermSubgroup

/-- `counterexamplePerm` belongs to `skeletonSet counterexampleAutMatrix.val`. -/
theorem counterexamplePerm_mem_skeletonSet :
    counterexamplePerm ∈ skeletonSet counterexampleAutMatrix.val := by
  rw [counterexampleAutMatrix_def, coe_permMatrixGL, skeletonSet_permMatrix]
  exact Set.mem_singleton _

/-- Counterexample to the literal left-multiplication statement `r_π m ∈ Im Φ`: for
`q = exampleMatrixQ2 (2 : ℚ)`, `π = counterexamplePerm`, and `m = counterexampleAutMatrix`,
we have `m ∈ autMatrixSubgroup q` and `π ∈ skeletonSet m.val`, yet
`permMatrixGL ℚ π * m ∉ blockDiagSubgroup q`. -/
theorem permMatrixGL_mul_notMem_blockDiagSubgroup_exampleMatrixQ2_two :
    permMatrixGL ℚ counterexamplePerm * counterexampleAutMatrix ∉
      blockDiagSubgroup (exampleMatrixQ2 (2 : ℚ)) := by
  intro hmem
  have hblk_ne :
      block (exampleMatrixQ2 (2 : ℚ)) 2 ≠ block (exampleMatrixQ2 (2 : ℚ)) 0 := by
    intro hblk
    have hrow := block_eq_block_iff.mp hblk 0
    simp only [exampleMatrixQ2_apply] at hrow
    norm_num at hrow
  have hzero := (mem_blockDiagSubgroup_iff.mp hmem) 2 0 hblk_ne
  have hone :
      (permMatrixGL ℚ counterexamplePerm * counterexampleAutMatrix).val 2 0 = 1 := by
    rw [counterexampleAutMatrix_def, ← map_mul, coe_permMatrixGL, permMatrix_apply]
    have h20 : (2 : Fin 3) = (counterexamplePerm * counterexamplePerm) 0 := by
      rw [counterexamplePerm_def]; decide
    simp [h20]
  rw [hone] at hzero
  exact one_ne_zero hzero

/-- Repaired statement verification on the same witness: left multiplication by
`permMatrixGL ℚ counterexamplePerm⁻¹` lands in `blockDiagSubgroup (exampleMatrixQ2 (2 : ℚ))`
(indeed equals `1`). -/
theorem permMatrixGL_inv_mul_mem_blockDiagSubgroup_exampleMatrixQ2_two :
    permMatrixGL ℚ counterexamplePerm⁻¹ * counterexampleAutMatrix ∈
      blockDiagSubgroup (exampleMatrixQ2 (2 : ℚ)) :=
  permMatrixGL_inv_mul_mem_blockDiagSubgroup isMultAntisymmetric_exampleMatrixQ2_two
    counterexampleAutMatrix_mem_autMatrixSubgroup counterexamplePerm_mem_skeletonSet

/-- On `counterexampleAutMatrix`, `permMatrixGL ℚ counterexamplePerm⁻¹ * counterexampleAutMatrix`
equals `1`. -/
theorem permMatrixGL_inv_mul_counterexampleAutMatrix_eq_one :
    permMatrixGL ℚ counterexamplePerm⁻¹ * counterexampleAutMatrix = 1 := by
  rw [counterexampleAutMatrix_def, ← map_mul, inv_mul_cancel, map_one]

end Lemma42Counterexample

/-! ### 4. Counterexample to literal `s < t` quantifier in `\label{lemmaquantumplane1}` -/

section AlevChamarieCounterexample

/-- The `2 × 2` quantum-plane parameter matrix over `ℚ` with `1` on the diagonal and `-1` off
it. -/
def counterexampleAlevChamarieQ : Matrix (Fin 2) (Fin 2) ℚ :=
  Matrix.of fun i j ↦ if i = j then 1 else -1

theorem counterexampleAlevChamarieQ_def :
    counterexampleAlevChamarieQ = Matrix.of fun i j : Fin 2 ↦ if i = j then (1 : ℚ) else -1 := by
  rfl

@[simp, grind =]
theorem counterexampleAlevChamarieQ_apply (i j : Fin 2) :
    counterexampleAlevChamarieQ i j = if i = j then (1 : ℚ) else -1 := by rfl

/-- `counterexampleAlevChamarieQ` is multiplicatively antisymmetric. -/
theorem isMultAntisymmetric_counterexampleAlevChamarieQ :
    counterexampleAlevChamarieQ.IsMultAntisymmetric := by
  refine ⟨fun i ↦ by simp, fun i j ↦ ?_⟩
  fin_cases i <;> fin_cases j <;> simp

/-- The invertible upper-triangular shear matrix `[[1, 1], [0, 1]]` in `GL (Fin 2) ℚ`. -/
def counterexampleAlevChamarieMat : GL (Fin 2) ℚ where
  val := Matrix.of fun i j ↦ match i, j with
    | 0, 0 => 1 | 0, 1 => 1
    | 1, 0 => 0 | 1, 1 => 1
  inv := Matrix.of fun i j ↦ match i, j with
    | 0, 0 => 1 | 0, 1 => -1
    | 1, 0 => 0 | 1, 1 => 1
  val_inv := by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]
  inv_val := by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]

@[simp, grind =]
theorem counterexampleAlevChamarieMat_val_apply (i j : Fin 2) :
    counterexampleAlevChamarieMat.val i j = match i, j with
      | 0, 0 => 1 | 0, 1 => 1
      | 1, 0 => 0 | 1, 1 => 1 := by rfl

/-- `counterexampleAlevChamarieMat` satisfies the first Alev–Chamarie equation `(2.1)` for all
`i < j`, `s < t`. -/
theorem counterexampleAlevChamarie_literal_eq1 :
    ∀ i j s t : Fin 2, i < j → s < t →
      (counterexampleAlevChamarieQ i j - counterexampleAlevChamarieQ s t) *
          counterexampleAlevChamarieMat.val i s * counterexampleAlevChamarieMat.val j t =
        (1 - counterexampleAlevChamarieQ i j * counterexampleAlevChamarieQ s t) *
          counterexampleAlevChamarieMat.val j s * counterexampleAlevChamarieMat.val i t := by
  intro i j s t hij hst
  fin_cases i <;> fin_cases j <;> fin_cases s <;> fin_cases t <;> simp_all

/-- `counterexampleAlevChamarieMat` satisfies the second Alev–Chamarie equation `(2.2)` under the
literal `i < j, s < t` quantifier (which misses `s = 1`, i.e. `s = n` in 1-based indexing). -/
theorem counterexampleAlevChamarie_literal_eq2 :
    ∀ i j s t : Fin 2, i < j → s < t →
      (counterexampleAlevChamarieQ i j - 1) *
        counterexampleAlevChamarieMat.val i s * counterexampleAlevChamarieMat.val j s = 0 := by
  intro i j s t hij hst
  fin_cases i <;> fin_cases j <;> fin_cases s <;> fin_cases t <;> simp_all

/-- Nevertheless, `transposeGL counterexampleAlevChamarieMat` does not lie in
`autMatrixSubgroup counterexampleAlevChamarieQ` (failing at `s = 1`). -/
theorem transposeGL_counterexampleAlevChamarie_notMem_autMatrixSubgroup :
    transposeGL counterexampleAlevChamarieMat ∉
      autMatrixSubgroup counterexampleAlevChamarieQ := by
  intro hmem
  have h1 := ((transposeGL_mem_autMatrixSubgroup_iff_alevChamarie
    counterexampleAlevChamarieMat).mp hmem).2 0 1 1 (by decide)
  simp only [counterexampleAlevChamarieQ_apply, counterexampleAlevChamarieMat_val_apply] at h1
  norm_num at h1

/-- Likewise, the unrestricted `(2.2)` equation fails for `counterexampleAlevChamarieMat` at
`(i, j, s) = (0, 1, 1)` (`s = n`), refuting the literal equivalence in `\label{remarkquantumplane1}`
when `(2.2)` omits `s = n`. -/
theorem counterexampleAlevChamarie_all_indices_fail :
    ¬ ((∀ i j s t : Fin 2,
          (counterexampleAlevChamarieQ i j - counterexampleAlevChamarieQ s t) *
              counterexampleAlevChamarieMat.val i s * counterexampleAlevChamarieMat.val j t =
            (1 - counterexampleAlevChamarieQ i j * counterexampleAlevChamarieQ s t) *
              counterexampleAlevChamarieMat.val j s * counterexampleAlevChamarieMat.val i t) ∧
        (∀ i j s : Fin 2,
          (counterexampleAlevChamarieQ i j - 1) * counterexampleAlevChamarieMat.val i s *
            counterexampleAlevChamarieMat.val j s = 0)) := by
  intro ⟨_, h2⟩
  have h1 := h2 0 1 1
  simp only [counterexampleAlevChamarieQ_apply, counterexampleAlevChamarieMat_val_apply] at h1
  norm_num at h1

end AlevChamarieCounterexample

/-! ### 5. Concrete intended-domain non-vacuity witnesses -/

section NonVacuityWitnesses

private lemma gen_mul_ne_of_entry_ne_one {n : ℕ} {q : Matrix (Fin n) (Fin n) ℚ} {i j : Fin n}
    (hij : i < j) (hq : q i j ≠ 1) :
    (gen (q := q) j) * gen i ≠ gen i * gen j := fun h ↦ by
  have hc := congr_arg (coeff (Pi.single i 1 + Pi.single j 1)) h
  rw [gen_mul_gen_of_lt hij, gen_mul_gen_of_le hij.le, map_smul, coeff_basis_self, smul_eq_mul,
    mul_one] at hc
  exact hq hc

/-- `exampleMatrixQ1 (2 : ℚ)` is multiplicatively antisymmetric. -/
theorem isMultAntisymmetric_exampleMatrixQ1_two :
    (exampleMatrixQ1 (2 : ℚ)).IsMultAntisymmetric :=
  isMultAntisymmetric_exampleMatrixQ1 (by norm_num)

/-- `QuantumAffineSpace (exampleMatrixQ1 (2 : ℚ))` is genuinely noncommutative:
`gen 1 * gen 0 ≠ gen 0 * gen 1`. -/
theorem gen_mul_ne_exampleMatrixQ1_two :
    (gen (q := exampleMatrixQ1 (2 : ℚ)) 1) * gen 0 ≠ gen 0 * gen 1 :=
  gen_mul_ne_of_entry_ne_one (by decide) (by rw [exampleMatrixQ1_apply]; norm_num)

/-- `QuantumAffineSpace (exampleMatrixQ2 (2 : ℚ))` is genuinely noncommutative:
`gen 1 * gen 0 ≠ gen 0 * gen 1`. -/
theorem gen_mul_ne_exampleMatrixQ2_two :
    (gen (q := exampleMatrixQ2 (2 : ℚ)) 1) * gen 0 ≠ gen 0 * gen 1 :=
  gen_mul_ne_of_entry_ne_one (by decide) (by rw [exampleMatrixQ2_apply]; norm_num)

/-- `QuantumAffineSpace (exampleMatrixQ4 ℚ)` is genuinely noncommutative:
`gen 2 * gen 0 ≠ gen 0 * gen 2`. -/
theorem gen_mul_ne_exampleMatrixQ4_rat :
    (gen (q := exampleMatrixQ4 ℚ) 2) * gen 0 ≠ gen 0 * gen 2 :=
  gen_mul_ne_of_entry_ne_one (by decide) (by rw [exampleMatrixQ4_apply]; norm_num)

/-- Over `ℚ`, `autMatrixSubgroup (exampleMatrixQ2 (2 : ℚ))` is non-trivial. -/
theorem nontrivial_autMatrixSubgroup_exampleMatrixQ2_two :
    Nontrivial (autMatrixSubgroup (exampleMatrixQ2 (2 : ℚ))) := by
  refine ⟨⟨1, ⟨counterexampleAutMatrix, counterexampleAutMatrix_mem_autMatrixSubgroup⟩, fun h ↦ ?_⟩⟩
  have hval : (permMatrixGL ℚ) 1 = (permMatrixGL ℚ) counterexamplePerm := by
    simpa only [Subgroup.coe_one, map_one, counterexampleAutMatrix_def] using
      congr_arg Subtype.val h
  have hperm := permMatrixGL_injective (k := ℚ) hval
  rw [counterexamplePerm_def] at hperm
  exact absurd hperm (by decide)

/-- Over `ℚ`, `blockDiagSubgroup (exampleMatrixQ4 ℚ)` is non-trivial. -/
theorem nontrivial_blockDiagSubgroup_exampleMatrixQ4_rat :
    Nontrivial (blockDiagSubgroup (exampleMatrixQ4 ℚ)) := by
  have hchar : (-1 : ℚ) ≠ 1 := by norm_num
  have hswap_compat : Equiv.swap (0 : Fin 4) 1 ∈ compatiblePermSubgroup (exampleMatrixQ4 ℚ) := by
    rw [← SetLike.mem_coe, compatiblePermSubgroup_exampleMatrixQ4_eq hchar]; simp
  have hswap_inv : (⟨Equiv.swap (0 : Fin 4) 1, hswap_compat⟩ :
      compatiblePermSubgroup (exampleMatrixQ4 ℚ)) ∈
      invariantPermSubgroup (exampleMatrixQ4 ℚ) := by
    rw [mem_invariantPermSubgroup_iff_block_apply]; intro i
    fin_cases i <;> simp [Equiv.swap_apply_def, block_exampleMatrixQ4_zero hchar,
      block_exampleMatrixQ4_one hchar]
  refine ⟨⟨1, ⟨permMatrixGL ℚ (Equiv.swap (0 : Fin 4) 1),
    permMatrixGL_mem_blockDiagSubgroup_of_mem_invariantPermSubgroup hswap_inv⟩, fun h ↦ ?_⟩⟩
  have hval : (permMatrixGL ℚ) 1 = (permMatrixGL ℚ) (Equiv.swap (0 : Fin 4) 1) := by
    simpa only [Subgroup.coe_one, map_one] using congr_arg Subtype.val h
  exact absurd (permMatrixGL_injective (k := ℚ) hval) (by decide)

/-- Over `ℚ`, `compatiblePermSubgroup (exampleMatrixQ4 ℚ)` is non-trivial. -/
theorem nontrivial_compatiblePermSubgroup_exampleMatrixQ4_rat :
    Nontrivial (compatiblePermSubgroup (exampleMatrixQ4 ℚ)) :=
  (compatiblePermExampleMatrixQ4DihedralEquiv (k := ℚ)
    (by norm_num)).toEquiv.nontrivial

/-- Over `ℚ`, the quotient
`compatiblePermSubgroup (exampleMatrixQ4 ℚ) ⧸ invariantPermSubgroup (exampleMatrixQ4 ℚ)` is
non-trivial. -/
theorem nontrivial_quotient_exampleMatrixQ4_rat :
    Nontrivial
      (compatiblePermSubgroup (exampleMatrixQ4 ℚ) ⧸ invariantPermSubgroup (exampleMatrixQ4 ℚ)) :=
  (quotientExampleMatrixQ4MulEquiv (k := ℚ) (by norm_num)).toEquiv.nontrivial

end NonVacuityWitnesses

end QuantumAffineSpace
