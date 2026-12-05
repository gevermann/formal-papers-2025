module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Akihiro Higashitani, Masato Konoike,
   Norihiro Nakashima, Satoshi Ono, "Characteristic quasi-polynomials of deletions of Shi
   arrangements of type C and type D", arXiv:2509.02043, https://arxiv.org/abs/2509.02043.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.HyperplaneArrangement.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Papers.arxiv_2509_02043.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Shi Arrangements of Types B, C, and D in the Standard Basis

Formalizes the standard-basis affine hyperplanes, the Shi arrangements `shiTypeB`, `shiTypeC`, and
`shiTypeD` (Definition 1.1), rational non-nestedness of distinct hyperplanes, the classification of
parallel hyperplane pairs, flat-restriction irreducibility for `{x_i - x_j = 0, x_j = -1}` and
`{x_i + x_j = 1, x_j = -1}`, and the determinant-`2` basis transformation matrices between simple
roots and the standard basis (Remark 1.3) from Akihiro Higashitani, Masato Konoike, Norihiro
Nakashima, and Satoshi Ono, *Characteristic quasi-polynomials of deletions of Shi arrangements of
type C and type D* (`arXiv:2509.02043`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2509_02043.coordHyp`, `doubleCoordHyp`, `diffHyp`, `sumHyp`: coordinate,
  doubled-coordinate, difference (`braidForm`), and sum hyperplanes in `ℤ^m`.
- `Papers.arxiv_2509_02043.shiTypeB`, `shiTypeC`, `shiTypeD`: Shi arrangements of types B, C,
  and D in the standard basis of `ℤ^m`.
- `Papers.arxiv_2509_02043.not_ratHyperplane_subset_of_mem_shiTypeB`,
  `not_ratHyperplane_subset_of_mem_shiTypeC`, `not_ratHyperplane_subset_of_mem_shiTypeD`:
  rational non-nestedness of distinct hyperplanes.
- `Papers.arxiv_2509_02043.isParallel_iff_of_mem_shiTypeC`,
  `isParallel_iff_of_mem_shiTypeD`: classification of parallel hyperplane pairs.
- `Papers.arxiv_2509_02043.det_typeCSimpleRootMatrix`, `det_typeDSimpleRootMatrix`:
  determinant `2` of the simple-root to standard-basis transformation matrices (Remark 1.3).

## Source correspondence

- `main.tex` lines 105–122 (Definition 1.1): `shiTypeB`,
  `shiTypeC`, `shiTypeD`.
- `main.tex` lines 143–158:
  `typeCSimpleRootMatrix`, `typeDSimpleRootMatrix`, `det_typeCSimpleRootMatrix`,
  `det_typeDSimpleRootMatrix`.
- `main.tex` lines 287–301, 1035–1044, 1303, 1487: standard-basis
  hyperplanes, parallel pairs, and auxiliary hyperplanes `{x_j = -1}`.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2509_02043

open Finset Module

/-! ### 1. Standard-basis hyperplanes of types B, C, and D -/

/-- The coordinate hyperplane `{x ∈ ℤ^m | x_i = c}`. -/
def coordHyp {m : ℕ} (i : Fin m) (c : ℤ) : IntegralHyperplane m :=
  mkHyperplane (LinearMap.proj (R := ℤ) (φ := fun _ : Fin m ↦ ℤ) i) c

/-- The doubled-coordinate hyperplane `{x ∈ ℤ^m | 2 x_i = c}`. -/
def doubleCoordHyp {m : ℕ} (i : Fin m) (c : ℤ) : IntegralHyperplane m :=
  mkHyperplane (2 • LinearMap.proj (R := ℤ) (φ := fun _ : Fin m ↦ ℤ) i) c

/-- The coordinate-difference hyperplane `{x ∈ ℤ^m | x_i - x_j = c}`, built on
`HyperplaneArrangement.braidForm`. -/
def diffHyp {m : ℕ} (i j : Fin m) (c : ℤ) : IntegralHyperplane m :=
  mkHyperplane (HyperplaneArrangement.braidForm ℤ i j) c

/-- The coordinate-sum hyperplane `{x ∈ ℤ^m | x_i + x_j = c}`. -/
def sumHyp {m : ℕ} (i j : Fin m) (c : ℤ) : IntegralHyperplane m :=
  mkHyperplane
    (LinearMap.proj (R := ℤ) (φ := fun _ : Fin m ↦ ℤ) i +
      LinearMap.proj (R := ℤ) (φ := fun _ : Fin m ↦ ℤ) j) c

/-- Unfolding lemma for `coordHyp`. -/
theorem coordHyp_def {m : ℕ} (i : Fin m) (c : ℤ) :
    coordHyp i c = mkHyperplane (LinearMap.proj (R := ℤ) (φ := fun _ : Fin m ↦ ℤ) i) c := by rfl

/-- Unfolding lemma for `doubleCoordHyp`. -/
theorem doubleCoordHyp_def {m : ℕ} (i : Fin m) (c : ℤ) :
    doubleCoordHyp i c =
      mkHyperplane (2 • LinearMap.proj (R := ℤ) (φ := fun _ : Fin m ↦ ℤ) i) c := by rfl

/-- Unfolding lemma for `diffHyp`. -/
theorem diffHyp_def {m : ℕ} (i j : Fin m) (c : ℤ) :
    diffHyp i j c = mkHyperplane (HyperplaneArrangement.braidForm ℤ i j) c := by rfl

/-- Unfolding lemma for `sumHyp`. -/
theorem sumHyp_def {m : ℕ} (i j : Fin m) (c : ℤ) :
    sumHyp i j c = mkHyperplane
      (LinearMap.proj (R := ℤ) (φ := fun _ : Fin m ↦ ℤ) i +
        LinearMap.proj (R := ℤ) (φ := fun _ : Fin m ↦ ℤ) j) c := by rfl

/-- Symmetry of the coordinate-sum hyperplane `{x_i + x_j = c}`. -/
theorem sumHyp_comm {m : ℕ} (i j : Fin m) (c : ℤ) :
    sumHyp i j c = sumHyp j i c := by
  simp [sumHyp_def, add_comm]

@[simp] theorem sumHyp_self {m : ℕ} (i : Fin m) (c : ℤ) :
    sumHyp i i c = doubleCoordHyp i c := by
  simp [sumHyp_def, doubleCoordHyp_def, two_smul]

/-- Swapping `i` and `j` negates the constant term of `diffHyp`. -/
theorem diffHyp_swap {m : ℕ} (i j : Fin m) (c : ℤ) :
    diffHyp j i (-c) = diffHyp i j c := by
  rw [diffHyp_def, diffHyp_def, HyperplaneArrangement.braidForm_swap, mkHyperplane_neg]

/-- Symmetry of the homogeneous coordinate-difference hyperplane `{x_i - x_j = 0}`. -/
theorem diffHyp_zero_comm {m : ℕ} (i j : Fin m) :
    diffHyp i j 0 = diffHyp j i 0 := by
  simpa using (diffHyp_swap i j 0).symm

@[simp] theorem isNonzeroLinear_coordHyp {m : ℕ} (i : Fin m) (c : ℤ) :
    (coordHyp i c).IsNonzeroLinear := by
  rw [coordHyp_def, isNonzeroLinear_mkHyperplane]
  intro h
  have := LinearMap.congr_fun h (Pi.single i (1 : ℤ))
  simp at this

@[simp] theorem isNonzeroLinear_doubleCoordHyp {m : ℕ} (i : Fin m) (c : ℤ) :
    (doubleCoordHyp i c).IsNonzeroLinear := by
  rw [doubleCoordHyp_def, isNonzeroLinear_mkHyperplane]
  intro h
  have := LinearMap.congr_fun h (Pi.single i (1 : ℤ))
  simp at this

/-- For `i ≠ j`, `diffHyp i j c` has a nonzero linear functional. -/
theorem isNonzeroLinear_diffHyp {m : ℕ} {i j : Fin m} (hij : i ≠ j) (c : ℤ) :
    (diffHyp i j c).IsNonzeroLinear := by
  rw [diffHyp_def, isNonzeroLinear_mkHyperplane]
  exact HyperplaneArrangement.braidForm_ne_zero ℤ hij

@[simp] theorem isNonzeroLinear_sumHyp {m : ℕ} (i j : Fin m) (c : ℤ) :
    (sumHyp i j c).IsNonzeroLinear := by
  rw [sumHyp_def, isNonzeroLinear_mkHyperplane]
  intro h
  have hv := LinearMap.congr_fun h (Pi.single i (1 : ℤ))
  by_cases hij : i = j
  · subst hij; simp at hv
  · simp [Pi.single_eq_same, Pi.single_eq_of_ne (Ne.symm hij)] at hv

@[simp] theorem mem_ratHyperplane_coordHyp {m : ℕ} (i : Fin m) (c : ℤ) (x : Fin m → ℚ) :
    x ∈ (coordHyp i c).ratHyperplane ↔ x i = (c : ℚ) := by
  rw [coordHyp_def, mem_ratHyperplane_mkHyperplane, Finset.sum_eq_single i]
  · simp
  · intro r _ hr; simp [Pi.single_eq_of_ne hr.symm]
  · intro h; exact (h (Finset.mem_univ i)).elim

@[simp] theorem mem_ratHyperplane_doubleCoordHyp {m : ℕ} (i : Fin m) (c : ℤ) (x : Fin m → ℚ) :
    x ∈ (doubleCoordHyp i c).ratHyperplane ↔ 2 * x i = (c : ℚ) := by
  rw [doubleCoordHyp_def, mem_ratHyperplane_mkHyperplane, Finset.sum_eq_single i]
  · simp
  · intro r _ hr; simp [Pi.single_eq_of_ne hr.symm]
  · intro h; exact (h (Finset.mem_univ i)).elim

@[simp] theorem mem_ratHyperplane_diffHyp {m : ℕ} (i j : Fin m) (c : ℤ) (x : Fin m → ℚ) :
    x ∈ (diffHyp i j c).ratHyperplane ↔ x i - x j = (c : ℚ) := by
  rw [diffHyp_def, mem_ratHyperplane_mkHyperplane]
  have hsum : ∑ r : Fin m,
      ((HyperplaneArrangement.braidForm ℤ i j (Pi.single r 1) : ℤ) : ℚ) * x r = x i - x j := by
    simp only [HyperplaneArrangement.braidForm_apply, Int.cast_sub, sub_mul,
      Finset.sum_sub_distrib]
    rw [Finset.sum_eq_single i (fun r _ hr ↦ by simp [Pi.single_eq_of_ne hr.symm])
      (fun h ↦ (h (Finset.mem_univ i)).elim),
      Finset.sum_eq_single j (fun r _ hr ↦ by simp [Pi.single_eq_of_ne hr.symm])
      (fun h ↦ (h (Finset.mem_univ j)).elim)]
    simp
  rw [hsum]

@[simp] theorem mem_ratHyperplane_sumHyp {m : ℕ} (i j : Fin m) (c : ℤ) (x : Fin m → ℚ) :
    x ∈ (sumHyp i j c).ratHyperplane ↔ x i + x j = (c : ℚ) := by
  rw [sumHyp_def, mem_ratHyperplane_mkHyperplane]
  have hsum : ∑ r : Fin m,
      ((((LinearMap.proj (R := ℤ) (φ := fun _ : Fin m ↦ ℤ) i +
          LinearMap.proj (R := ℤ) (φ := fun _ : Fin m ↦ ℤ) j)
        (Pi.single r 1)) : ℤ) : ℚ) * x r = x i + x j := by
    simp only [LinearMap.add_apply, LinearMap.proj_apply, Int.cast_add, add_mul,
      Finset.sum_add_distrib]
    rw [Finset.sum_eq_single i (fun r _ hr ↦ by simp [Pi.single_eq_of_ne hr.symm])
      (fun h ↦ (h (Finset.mem_univ i)).elim),
      Finset.sum_eq_single j (fun r _ hr ↦ by simp [Pi.single_eq_of_ne hr.symm])
      (fun h ↦ (h (Finset.mem_univ j)).elim)]
    simp
  rw [hsum]

@[simp] theorem mem_modHyperplaneSet_coordHyp {m : ℕ} (i : Fin m) (c : ℤ) (q : ℕ)
    (x : Fin m → ZMod q) :
    x ∈ modHyperplaneSet (coordHyp i c) q ↔ x i = (c : ZMod q) := by
  rw [coordHyp_def, mem_modHyperplaneSet_mkHyperplane, Finset.sum_eq_single i]
  · simp
  · intro r _ hr; simp [Pi.single_eq_of_ne hr.symm]
  · intro h; exact (h (Finset.mem_univ i)).elim

@[simp] theorem mem_modHyperplaneSet_doubleCoordHyp {m : ℕ} (i : Fin m) (c : ℤ) (q : ℕ)
    (x : Fin m → ZMod q) :
    x ∈ modHyperplaneSet (doubleCoordHyp i c) q ↔ 2 * x i = (c : ZMod q) := by
  rw [doubleCoordHyp_def, mem_modHyperplaneSet_mkHyperplane, Finset.sum_eq_single i]
  · simp
  · intro r _ hr; simp [Pi.single_eq_of_ne hr.symm]
  · intro h; exact (h (Finset.mem_univ i)).elim

@[simp] theorem mem_modHyperplaneSet_diffHyp {m : ℕ} (i j : Fin m) (c : ℤ) (q : ℕ)
    (x : Fin m → ZMod q) :
    x ∈ modHyperplaneSet (diffHyp i j c) q ↔ x i - x j = (c : ZMod q) := by
  rw [diffHyp_def, mem_modHyperplaneSet_mkHyperplane]
  have hsum : ∑ r : Fin m,
      ((HyperplaneArrangement.braidForm ℤ i j (Pi.single r 1) : ℤ) : ZMod q) * x r =
      x i - x j := by
    simp only [HyperplaneArrangement.braidForm_apply, Int.cast_sub, sub_mul,
      Finset.sum_sub_distrib]
    rw [Finset.sum_eq_single i (fun r _ hr ↦ by simp [Pi.single_eq_of_ne hr.symm])
      (fun h ↦ (h (Finset.mem_univ i)).elim),
      Finset.sum_eq_single j (fun r _ hr ↦ by simp [Pi.single_eq_of_ne hr.symm])
      (fun h ↦ (h (Finset.mem_univ j)).elim)]
    simp
  rw [hsum]

@[simp] theorem mem_modHyperplaneSet_sumHyp {m : ℕ} (i j : Fin m) (c : ℤ) (q : ℕ)
    (x : Fin m → ZMod q) :
    x ∈ modHyperplaneSet (sumHyp i j c) q ↔ x i + x j = (c : ZMod q) := by
  rw [sumHyp_def, mem_modHyperplaneSet_mkHyperplane]
  have hsum : ∑ r : Fin m,
      ((((LinearMap.proj (R := ℤ) (φ := fun _ : Fin m ↦ ℤ) i +
          LinearMap.proj (R := ℤ) (φ := fun _ : Fin m ↦ ℤ) j)
        (Pi.single r 1)) : ℤ) : ZMod q) * x r = x i + x j := by
    simp only [LinearMap.add_apply, LinearMap.proj_apply, Int.cast_add, add_mul,
      Finset.sum_add_distrib]
    rw [Finset.sum_eq_single i (fun r _ hr ↦ by simp [Pi.single_eq_of_ne hr.symm])
      (fun h ↦ (h (Finset.mem_univ i)).elim),
      Finset.sum_eq_single j (fun r _ hr ↦ by simp [Pi.single_eq_of_ne hr.symm])
      (fun h ↦ (h (Finset.mem_univ j)).elim)]
    simp
  rw [hsum]

/-! ### 2. Shi arrangements of types B, C, and D (Definition 1.1) -/

/-- The Shi arrangement `D_m = {{x_i ± x_j = 0}, {x_i ± x_j = 1} | 1 ≤ i < j ≤ m}` of type D in
the standard basis of `ℤ^m`. -/
noncomputable def shiTypeD (m : ℕ) : Finset (IntegralHyperplane m) := by
  classical
  exact ((Finset.univ : Finset {p : Fin m × Fin m // p.1 < p.2}).biUnion fun p ↦
    {diffHyp p.1.1 p.1.2 0, diffHyp p.1.1 p.1.2 1,
     sumHyp p.1.1 p.1.2 0, sumHyp p.1.1 p.1.2 1})

/-- The Shi arrangement
`B_m = {{x_i = 0}, {x_i = 1} | i ∈ [m]} ∪ D_m` of type B in the standard basis of `ℤ^m`. -/
noncomputable def shiTypeB (m : ℕ) : Finset (IntegralHyperplane m) := by
  classical
  exact ((Finset.univ : Finset (Fin m)).biUnion fun i ↦ {coordHyp i 0, coordHyp i 1}) ∪
    shiTypeD m

/-- The Shi arrangement
`C_m = {{2 x_i = 0}, {2 x_i = 1} | i ∈ [m]} ∪ D_m` of type C in the standard basis of `ℤ^m`. -/
noncomputable def shiTypeC (m : ℕ) : Finset (IntegralHyperplane m) := by
  classical
  exact ((Finset.univ : Finset (Fin m)).biUnion fun i ↦
    {doubleCoordHyp i 0, doubleCoordHyp i 1}) ∪ shiTypeD m

@[simp] theorem mem_shiTypeD_iff {m : ℕ} {H : IntegralHyperplane m} :
    H ∈ shiTypeD m ↔ ∃ i j : Fin m, i < j ∧
      (H = diffHyp i j 0 ∨ H = diffHyp i j 1 ∨ H = sumHyp i j 0 ∨ H = sumHyp i j 1) := by
  classical
  simp only [shiTypeD, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_insert,
    Finset.mem_singleton, Subtype.exists, Prod.exists, exists_prop]

@[simp] theorem mem_shiTypeB_iff {m : ℕ} {H : IntegralHyperplane m} :
    H ∈ shiTypeB m ↔
      (∃ i : Fin m, H = coordHyp i 0 ∨ H = coordHyp i 1) ∨ H ∈ shiTypeD m := by
  classical
  simp [shiTypeB]

@[simp] theorem mem_shiTypeC_iff {m : ℕ} {H : IntegralHyperplane m} :
    H ∈ shiTypeC m ↔
      (∃ i : Fin m, H = doubleCoordHyp i 0 ∨ H = doubleCoordHyp i 1) ∨ H ∈ shiTypeD m := by
  classical
  simp [shiTypeC]

/-- Inclusion `D_m ⊆ B_m`. -/
theorem shiTypeD_subset_shiTypeB (m : ℕ) : shiTypeD m ⊆ shiTypeB m :=
  fun _ h ↦ mem_shiTypeB_iff.mpr (Or.inr h)

/-- Inclusion `D_m ⊆ C_m`. -/
theorem shiTypeD_subset_shiTypeC (m : ℕ) : shiTypeC m ⊇ shiTypeD m :=
  fun _ h ↦ mem_shiTypeC_iff.mpr (Or.inr h)

/-- Every hyperplane in `shiTypeD m` has a nonzero linear functional. -/
theorem isNonzeroLinear_of_mem_shiTypeD {m : ℕ} {H : IntegralHyperplane m}
    (hH : H ∈ shiTypeD m) : H.IsNonzeroLinear := by
  obtain ⟨i, j, hij, rfl | rfl | rfl | rfl⟩ := mem_shiTypeD_iff.mp hH
  · exact isNonzeroLinear_diffHyp hij.ne 0
  · exact isNonzeroLinear_diffHyp hij.ne 1
  · exact isNonzeroLinear_sumHyp i j 0
  · exact isNonzeroLinear_sumHyp i j 1

/-- Every hyperplane in `shiTypeB m` has a nonzero linear functional. -/
theorem isNonzeroLinear_of_mem_shiTypeB {m : ℕ} {H : IntegralHyperplane m}
    (hH : H ∈ shiTypeB m) : H.IsNonzeroLinear := by
  rcases mem_shiTypeB_iff.mp hH with ⟨i, rfl | rfl⟩ | hD
  · exact isNonzeroLinear_coordHyp i 0
  · exact isNonzeroLinear_coordHyp i 1
  · exact isNonzeroLinear_of_mem_shiTypeD hD

/-- Every hyperplane in `shiTypeC m` has a nonzero linear functional. -/
theorem isNonzeroLinear_of_mem_shiTypeC {m : ℕ} {H : IntegralHyperplane m}
    (hH : H ∈ shiTypeC m) : H.IsNonzeroLinear := by
  rcases mem_shiTypeC_iff.mp hH with ⟨i, rfl | rfl⟩ | hD
  · exact isNonzeroLinear_doubleCoordHyp i 0
  · exact isNonzeroLinear_doubleCoordHyp i 1
  · exact isNonzeroLinear_of_mem_shiTypeD hD

/-- Coordinate-level characterization of the mod-`q` complement `M((D_m)_q)`. -/
theorem mem_modComplementSet_shiTypeD_iff {m q : ℕ} {x : Fin m → ZMod q} :
    x ∈ modComplementSet (shiTypeD m) q ↔
      ∀ i j : Fin m, i < j →
        x i - x j ≠ 0 ∧ x i - x j ≠ 1 ∧ x i + x j ≠ 0 ∧ x i + x j ≠ 1 := by
  rw [mem_modComplementSet_iff]
  constructor
  · intro hx i j hij
    refine ⟨?_, ?_, ?_, ?_⟩
    · simpa using hx (diffHyp i j 0) (mem_shiTypeD_iff.mpr ⟨i, j, hij, Or.inl rfl⟩)
    · simpa using hx (diffHyp i j 1) (mem_shiTypeD_iff.mpr ⟨i, j, hij, Or.inr (Or.inl rfl)⟩)
    · simpa using hx (sumHyp i j 0) (mem_shiTypeD_iff.mpr ⟨i, j, hij, Or.inr (Or.inr (Or.inl rfl))⟩)
    · simpa using hx (sumHyp i j 1) (mem_shiTypeD_iff.mpr ⟨i, j, hij, Or.inr (Or.inr (Or.inr rfl))⟩)
  · intro hx H hH
    obtain ⟨i, j, hij, rfl | rfl | rfl | rfl⟩ := mem_shiTypeD_iff.mp hH
    · simpa using (hx i j hij).1
    · simpa using (hx i j hij).2.1
    · simpa using (hx i j hij).2.2.1
    · simpa using (hx i j hij).2.2.2

/-- Coordinate-level characterization of the mod-`q` complement `M((B_m)_q)`. -/
theorem mem_modComplementSet_shiTypeB_iff {m q : ℕ} {x : Fin m → ZMod q} :
    x ∈ modComplementSet (shiTypeB m) q ↔
      (∀ i : Fin m, x i ≠ 0 ∧ x i ≠ 1) ∧ x ∈ modComplementSet (shiTypeD m) q := by
  simp only [mem_modComplementSet_iff, mem_shiTypeB_iff]
  constructor
  · intro hx
    refine ⟨fun i ↦ ⟨?_, ?_⟩, fun H hD ↦ hx H (Or.inr hD)⟩
    · simpa using hx (coordHyp i 0) (Or.inl ⟨i, Or.inl rfl⟩)
    · simpa using hx (coordHyp i 1) (Or.inl ⟨i, Or.inr rfl⟩)
  · rintro ⟨hc, hD⟩ H (⟨i, rfl | rfl⟩ | hHD)
    · simpa using (hc i).1
    · simpa using (hc i).2
    · exact hD H hHD

/-- Coordinate-level characterization of the mod-`q` complement `M((C_m)_q)`. -/
theorem mem_modComplementSet_shiTypeC_iff {m q : ℕ} {x : Fin m → ZMod q} :
    x ∈ modComplementSet (shiTypeC m) q ↔
      (∀ i : Fin m, 2 * x i ≠ 0 ∧ 2 * x i ≠ 1) ∧ x ∈ modComplementSet (shiTypeD m) q := by
  simp only [mem_modComplementSet_iff, mem_shiTypeC_iff]
  constructor
  · intro hx
    refine ⟨fun i ↦ ⟨?_, ?_⟩, fun H hD ↦ hx H (Or.inr hD)⟩
    · simpa using hx (doubleCoordHyp i 0) (Or.inl ⟨i, Or.inl rfl⟩)
    · simpa using hx (doubleCoordHyp i 1) (Or.inl ⟨i, Or.inr rfl⟩)
  · rintro ⟨hc, hD⟩ H (⟨i, rfl | rfl⟩ | hHD)
    · simpa using (hc i).1
    · simpa using (hc i).2
    · exact hD H hHD

/-! ### 3. Distinctness of rational hyperplanes and parallel pairs -/

private def supportSet {m : ℕ} (H : IntegralHyperplane m) : Set (Fin m) :=
  {r : Fin m | (Pi.single r (1 : ℚ) : Fin m → ℚ) ∉ H.direction}

private lemma mem_supportSet_coordHyp {m : ℕ} (i r : Fin m) (c : ℤ) :
    r ∈ supportSet (coordHyp i c) ↔ r = i := by
  rw [supportSet, Set.mem_ofPred_eq, coordHyp_def, mem_direction_mkHyperplane,
    Finset.sum_eq_single i (fun s _ hs ↦ by simp [Pi.single_eq_of_ne hs.symm])
      (fun h ↦ (h (Finset.mem_univ i)).elim)]
  by_cases hri : r = i <;> simp [hri]

private lemma mem_supportSet_doubleCoordHyp {m : ℕ} (i r : Fin m) (c : ℤ) :
    r ∈ supportSet (doubleCoordHyp i c) ↔ r = i := by
  rw [supportSet, Set.mem_ofPred_eq, doubleCoordHyp_def, mem_direction_mkHyperplane,
    Finset.sum_eq_single i (fun s _ hs ↦ by simp [Pi.single_eq_of_ne hs.symm])
      (fun h ↦ (h (Finset.mem_univ i)).elim)]
  by_cases hri : r = i <;> simp [hri]

private lemma mem_supportSet_diffHyp {m : ℕ} {a b : Fin m} (hab : a < b) (r : Fin m) (c : ℤ) :
    r ∈ supportSet (diffHyp a b c) ↔ r = a ∨ r = b := by
  rw [supportSet, Set.mem_ofPred_eq, diffHyp_def, mem_direction_mkHyperplane]
  have hsum : ∑ s : Fin m,
      ((HyperplaneArrangement.braidForm ℤ a b (Pi.single s 1) : ℤ) : ℚ) *
        (Pi.single r (1 : ℚ) : Fin m → ℚ) s =
      (Pi.single r (1 : ℚ) : Fin m → ℚ) a - (Pi.single r (1 : ℚ) : Fin m → ℚ) b := by
    simp only [HyperplaneArrangement.braidForm_apply, Int.cast_sub, sub_mul, Finset.sum_sub_distrib]
    rw [Finset.sum_eq_single a (fun s _ hs ↦ by simp [Pi.single_eq_of_ne hs.symm])
        (fun h ↦ (h (Finset.mem_univ a)).elim),
      Finset.sum_eq_single b (fun s _ hs ↦ by simp [Pi.single_eq_of_ne hs.symm])
        (fun h ↦ (h (Finset.mem_univ b)).elim)]
    simp
  rw [hsum]
  by_cases hra : r = a
  · subst hra; simp [Pi.single_eq_of_ne hab.ne']
  · by_cases hrb : r = b
    · subst hrb; simp [Pi.single_eq_of_ne hab.ne]
    · simp [hra, hrb]

private lemma mem_supportSet_sumHyp {m : ℕ} {a b : Fin m} (hab : a < b) (r : Fin m) (c : ℤ) :
    r ∈ supportSet (sumHyp a b c) ↔ r = a ∨ r = b := by
  rw [supportSet, Set.mem_ofPred_eq, sumHyp_def, mem_direction_mkHyperplane]
  have hsum : ∑ s : Fin m,
      ((((LinearMap.proj (R := ℤ) (φ := fun _ : Fin m ↦ ℤ) a +
          LinearMap.proj (R := ℤ) (φ := fun _ : Fin m ↦ ℤ) b)
        (Pi.single s 1)) : ℤ) : ℚ) * (Pi.single r (1 : ℚ) : Fin m → ℚ) s =
      (Pi.single r (1 : ℚ) : Fin m → ℚ) a + (Pi.single r (1 : ℚ) : Fin m → ℚ) b := by
    simp only [LinearMap.add_apply, LinearMap.proj_apply, Int.cast_add, add_mul,
      Finset.sum_add_distrib]
    rw [Finset.sum_eq_single a (fun s _ hs ↦ by simp [Pi.single_eq_of_ne hs.symm])
        (fun h ↦ (h (Finset.mem_univ a)).elim),
      Finset.sum_eq_single b (fun s _ hs ↦ by simp [Pi.single_eq_of_ne hs.symm])
        (fun h ↦ (h (Finset.mem_univ b)).elim)]
    simp
  rw [hsum]
  by_cases hra : r = a
  · subst hra; simp [Pi.single_eq_of_ne hab.ne']
  · by_cases hrb : r = b
    · subst hrb; simp [Pi.single_eq_of_ne hab.ne]
    · simp [hra, hrb]

private lemma pair_eq_of_support_eq {m : ℕ} {a b a' b' : Fin m} (hab : a < b) (hab' : a' < b')
    (heq : ∀ r : Fin m, (r = a ∨ r = b) ↔ (r = a' ∨ r = b')) : a' = a ∧ b' = b := by
  have ha' : a' = a ∨ a' = b := (heq a').mpr (Or.inl rfl)
  have hb' : b' = a ∨ b' = b := (heq b').mpr (Or.inr rfl)
  rcases ha' with rfl | rfl <;> rcases hb' with rfl | rfl
  · exact (hab'.ne rfl).elim
  · exact ⟨rfl, rfl⟩
  · exact (lt_asymm hab hab').elim
  · exact (hab'.ne rfl).elim

private lemma not_direction_eq_diffHyp_sumHyp {m : ℕ} {a b : Fin m} (hab : a < b) (c₁ c₂ : ℤ) :
    (diffHyp a b c₁).direction ≠ (sumHyp a b c₂).direction := by
  intro hdir
  rw [diffHyp_def, sumHyp_def] at hdir
  obtain ⟨t, -, ht⟩ := (direction_eq_iff_exists_rat
    (HyperplaneArrangement.braidForm_ne_zero ℤ hab.ne)
    ((isNonzeroLinear_mkHyperplane _ c₂).mp (isNonzeroLinear_sumHyp a b c₂))).mp hdir
  have ha := ht a; have hb := ht b
  simp only [LinearMap.add_apply, LinearMap.proj_apply, HyperplaneArrangement.braidForm_apply,
    Pi.single_eq_same, Pi.single_eq_of_ne hab.ne, Pi.single_eq_of_ne hab.ne',
    Int.cast_add, Int.cast_sub, Int.cast_one, Int.cast_zero] at ha hb
  linarith

private lemma mem_supportSet_of_shiTypeD_cases {m : ℕ} {a b : Fin m} (hab : a < b)
    {H : IntegralHyperplane m}
    (hD : H = diffHyp a b 0 ∨ H = diffHyp a b 1 ∨ H = sumHyp a b 0 ∨ H = sumHyp a b 1)
    (r : Fin m) : r ∈ supportSet H ↔ r = a ∨ r = b := by
  rcases hD with rfl | rfl | rfl | rfl
  · exact mem_supportSet_diffHyp hab r 0
  · exact mem_supportSet_diffHyp hab r 1
  · exact mem_supportSet_sumHyp hab r 0
  · exact mem_supportSet_sumHyp hab r 1

private lemma shiTypeD_eq_of_ratHyperplane_subset {m : ℕ} {H H' : IntegralHyperplane m}
    (hH : H ∈ shiTypeD m) (hH' : H' ∈ shiTypeD m)
    (hsub : H.ratHyperplane ⊆ H'.ratHyperplane) : H' = H := by
  have hdir := direction_eq_of_ratHyperplane_subset
    (isNonzeroLinear_of_mem_shiTypeD hH) (isNonzeroLinear_of_mem_shiTypeD hH') hsub
  have hsupp : ∀ r : Fin m, r ∈ supportSet H ↔ r ∈ supportSet H' :=
    fun r ↦ by simp [supportSet, hdir]
  obtain ⟨a, b, hab, hHD⟩ := mem_shiTypeD_iff.mp hH
  obtain ⟨a', b', hab', hH'D⟩ := mem_shiTypeD_iff.mp hH'
  obtain ⟨rfl, rfl⟩ := pair_eq_of_support_eq hab hab' fun r ↦
    (mem_supportSet_of_shiTypeD_cases hab hHD r).symm.trans
      ((hsupp r).trans (mem_supportSet_of_shiTypeD_cases hab' hH'D r))
  rcases hHD with rfl | rfl | rfl | rfl <;> rcases hH'D with rfl | rfl | rfl | rfl
  · rfl
  · exfalso
    have h0 : (0 : Fin m → ℚ) ∈ (diffHyp a' b' 1).ratHyperplane := hsub (by simp)
    simp at h0
  · exact (not_direction_eq_diffHyp_sumHyp hab' _ _ hdir).elim
  · exact (not_direction_eq_diffHyp_sumHyp hab' _ _ hdir).elim
  · exfalso
    have h1 : (Pi.single a' (1 : ℚ) : Fin m → ℚ) ∈ (diffHyp a' b' 0).ratHyperplane :=
      hsub (by simp [Pi.single_eq_of_ne hab'.ne'])
    simp [Pi.single_eq_of_ne hab'.ne'] at h1
  · rfl
  · exact (not_direction_eq_diffHyp_sumHyp hab' _ _ hdir).elim
  · exact (not_direction_eq_diffHyp_sumHyp hab' _ _ hdir).elim
  · exact (not_direction_eq_diffHyp_sumHyp hab' _ _ hdir.symm).elim
  · exact (not_direction_eq_diffHyp_sumHyp hab' _ _ hdir.symm).elim
  · rfl
  · exfalso
    have h0 : (0 : Fin m → ℚ) ∈ (sumHyp a' b' 1).ratHyperplane := hsub (by simp)
    simp at h0
  · exact (not_direction_eq_diffHyp_sumHyp hab' _ _ hdir.symm).elim
  · exact (not_direction_eq_diffHyp_sumHyp hab' _ _ hdir.symm).elim
  · exfalso
    have h1 : (Pi.single a' (1 : ℚ) : Fin m → ℚ) ∈ (sumHyp a' b' 0).ratHyperplane :=
      hsub (by simp [Pi.single_eq_of_ne hab'.ne'])
    simp [Pi.single_eq_of_ne hab'.ne'] at h1
  · rfl

private lemma not_support_eq_shiTypeD {m : ℕ} {H G : IntegralHyperplane m} {i : Fin m}
    (hH : ∀ r : Fin m, r ∈ supportSet H ↔ r = i) (hGD : G ∈ shiTypeD m)
    (hsupp : ∀ r : Fin m, r ∈ supportSet H ↔ r ∈ supportSet G) : False := by
  obtain ⟨a, b, hab, hD⟩ := mem_shiTypeD_iff.mp hGD
  have ha : a = i := (hH a).mp ((hsupp a).mpr
    ((mem_supportSet_of_shiTypeD_cases hab hD a).mpr (Or.inl rfl)))
  have hb : b = i := (hH b).mp ((hsupp b).mpr
    ((mem_supportSet_of_shiTypeD_cases hab hD b).mpr (Or.inr rfl)))
  exact hab.ne (ha.trans hb.symm)

/-- Distinct hyperplanes in `shiTypeD m` have non-nested rational hyperplanes. -/
theorem not_ratHyperplane_subset_of_mem_shiTypeD {m : ℕ} {H H' : IntegralHyperplane m}
    (hH : H ∈ shiTypeD m) (hH' : H' ∈ shiTypeD m) (hne : H' ≠ H) :
    ¬ (H.ratHyperplane ⊆ H'.ratHyperplane) :=
  fun hsub ↦ hne (shiTypeD_eq_of_ratHyperplane_subset hH hH' hsub)

/-- Distinct hyperplanes in `shiTypeC m` have non-nested rational hyperplanes. -/
theorem not_ratHyperplane_subset_of_mem_shiTypeC {m : ℕ} {H H' : IntegralHyperplane m}
    (hH : H ∈ shiTypeC m) (hH' : H' ∈ shiTypeC m) (hne : H' ≠ H) :
    ¬ (H.ratHyperplane ⊆ H'.ratHyperplane) := by
  intro hsub
  have hdir := direction_eq_of_ratHyperplane_subset
    (isNonzeroLinear_of_mem_shiTypeC hH) (isNonzeroLinear_of_mem_shiTypeC hH') hsub
  have hsupp : ∀ r : Fin m, r ∈ supportSet H ↔ r ∈ supportSet H' :=
    fun r ↦ by simp [supportSet, hdir]
  apply hne
  rcases mem_shiTypeC_iff.mp hH with ⟨i, rfl | rfl⟩ | hHD <;>
    rcases mem_shiTypeC_iff.mp hH' with ⟨i', rfl | rfl⟩ | hH'D
  · rw [(mem_supportSet_doubleCoordHyp i i' 0).mp
      ((hsupp i').mpr ((mem_supportSet_doubleCoordHyp i' i' 0).mpr rfl))]
  · exfalso
    have h0 : (0 : Fin m → ℚ) ∈ (doubleCoordHyp i' 1).ratHyperplane := hsub (by simp)
    simp at h0
  · exact (not_support_eq_shiTypeD (fun r ↦ mem_supportSet_doubleCoordHyp i r 0) hH'D hsupp).elim
  · exfalso
    have hi : i' = i := (mem_supportSet_doubleCoordHyp i i' 1).mp
      ((hsupp i').mpr ((mem_supportSet_doubleCoordHyp i' i' 0).mpr rfl))
    subst hi
    have h1 : (Pi.single i' (1 / 2 : ℚ) : Fin m → ℚ) ∈ (doubleCoordHyp i' 0).ratHyperplane :=
      hsub (by rw [mem_ratHyperplane_doubleCoordHyp, Pi.single_eq_same]; norm_num)
    simp at h1
  · rw [(mem_supportSet_doubleCoordHyp i i' 1).mp
      ((hsupp i').mpr ((mem_supportSet_doubleCoordHyp i' i' 1).mpr rfl))]
  · exact (not_support_eq_shiTypeD (fun r ↦ mem_supportSet_doubleCoordHyp i r 1) hH'D hsupp).elim
  · exact (not_support_eq_shiTypeD (fun r ↦ mem_supportSet_doubleCoordHyp i' r 0) hHD
      fun r ↦ (hsupp r).symm).elim
  · exact (not_support_eq_shiTypeD (fun r ↦ mem_supportSet_doubleCoordHyp i' r 1) hHD
      fun r ↦ (hsupp r).symm).elim
  · exact shiTypeD_eq_of_ratHyperplane_subset hHD hH'D hsub

/-- Distinct hyperplanes in `shiTypeB m ∪ {{x_{j₀} = -1}}` have non-nested rational
hyperplanes. -/
theorem not_ratHyperplane_subset_of_mem_shiTypeB_union_negOne {m : ℕ} (j₀ : Fin m)
    {H H' : IntegralHyperplane m}
    (hH : H = coordHyp j₀ (-1) ∨ H ∈ shiTypeB m)
    (hH' : H' = coordHyp j₀ (-1) ∨ H' ∈ shiTypeB m) (hne : H' ≠ H) :
    ¬ (H.ratHyperplane ⊆ H'.ratHyperplane) := by
  intro hsub
  have hlin : ∀ {G : IntegralHyperplane m}, G = coordHyp j₀ (-1) ∨ G ∈ shiTypeB m →
      G.IsNonzeroLinear := by
    rintro G (rfl | hB)
    · exact isNonzeroLinear_coordHyp j₀ (-1)
    · exact isNonzeroLinear_of_mem_shiTypeB hB
  have hdir := direction_eq_of_ratHyperplane_subset (hlin hH) (hlin hH') hsub
  have hsupp : ∀ r : Fin m, r ∈ supportSet H ↔ r ∈ supportSet H' :=
    fun r ↦ by simp [supportSet, hdir]
  have hFlat : ∀ {G : IntegralHyperplane m}, G = coordHyp j₀ (-1) ∨ G ∈ shiTypeB m →
      (∃ i : Fin m, ∃ c : ℤ, G = coordHyp i c) ∨ G ∈ shiTypeD m := by
    rintro G (rfl | hB)
    · exact Or.inl ⟨j₀, -1, rfl⟩
    · rcases mem_shiTypeB_iff.mp hB with ⟨i, rfl | rfl⟩ | hD
      · exact Or.inl ⟨i, 0, rfl⟩
      · exact Or.inl ⟨i, 1, rfl⟩
      · exact Or.inr hD
  apply hne
  rcases hFlat hH with ⟨i, c, rfl⟩ | hHD <;> rcases hFlat hH' with ⟨i', c', rfl⟩ | hH'D
  · have hi : i' = i := (mem_supportSet_coordHyp i i' c).mp
      ((hsupp i').mpr ((mem_supportSet_coordHyp i' i' c').mpr rfl))
    subst hi
    have hpt : (Pi.single i' (c : ℚ) : Fin m → ℚ) ∈ (coordHyp i' c').ratHyperplane :=
      hsub (by simp)
    rw [mem_ratHyperplane_coordHyp, Pi.single_eq_same] at hpt
    exact congrArg (coordHyp i') (Int.cast_injective hpt.symm)
  · exact (not_support_eq_shiTypeD (fun r ↦ mem_supportSet_coordHyp i r c) hH'D hsupp).elim
  · exact (not_support_eq_shiTypeD (fun r ↦ mem_supportSet_coordHyp i' r c') hHD
      fun r ↦ (hsupp r).symm).elim
  · exact shiTypeD_eq_of_ratHyperplane_subset hHD hH'D hsub

/-- Distinct hyperplanes in `shiTypeB m` have non-nested rational hyperplanes. -/
theorem not_ratHyperplane_subset_of_mem_shiTypeB {m : ℕ} {H H' : IntegralHyperplane m}
    (hH : H ∈ shiTypeB m) (hH' : H' ∈ shiTypeB m) (hne : H' ≠ H) :
    ¬ (H.ratHyperplane ⊆ H'.ratHyperplane) := by
  have hm : 0 < m := by
    rcases mem_shiTypeB_iff.mp hH with ⟨i, _⟩ | hD
    · exact i.pos
    · obtain ⟨i, _, _, _⟩ := mem_shiTypeD_iff.mp hD; exact i.pos
  exact not_ratHyperplane_subset_of_mem_shiTypeB_union_negOne ⟨0, hm⟩
    (Or.inr hH) (Or.inr hH') hne

/-- The hyperplane `{x_{j₀} = -1}` does not belong to `shiTypeB m`. -/
theorem coordHyp_negOne_notMem_shiTypeB {m : ℕ} (j₀ : Fin m) :
    coordHyp j₀ (-1) ∉ shiTypeB m := by
  intro hmem
  rcases mem_shiTypeB_iff.mp hmem with ⟨i, h0 | h1⟩ | hD
  · have hpt : (fun _ : Fin m ↦ (-1 : ℚ)) ∈ (coordHyp i 0).ratHyperplane := by
      rw [← h0]; simp
    simp at hpt
  · have hpt : (fun _ : Fin m ↦ (-1 : ℚ)) ∈ (coordHyp i 1).ratHyperplane := by
      rw [← h1]; simp
    rw [mem_ratHyperplane_coordHyp] at hpt; norm_num at hpt
  · exact not_support_eq_shiTypeD (fun r ↦ mem_supportSet_coordHyp j₀ r (-1)) hD fun _ ↦ Iff.rfl

/-- No hyperplane `G ∈ shiTypeB m` other than `{x_i - x_j = 0}` contains the codimension-`2`
rational flat `{x_i - x_j = 0} ∩ {x_j = -1}` (`i < j`). -/
theorem not_ratHyperplane_inter_subset_shiTypeB_diffHyp {m : ℕ} {i j : Fin m} (hij : i < j)
    {G : IntegralHyperplane m} (hG : G ∈ shiTypeB m) (hne : G ≠ diffHyp i j 0) :
    ¬ ((diffHyp i j 0).ratHyperplane ∩ (coordHyp j (-1)).ratHyperplane ⊆ G.ratHyperplane) := by
  intro hsub
  let p : ℚ → (Fin m → ℚ) := fun t r ↦ if r = i ∨ r = j then -1 else t
  have hp : ∀ t : ℚ, p t ∈ (diffHyp i j 0).ratHyperplane ∩ (coordHyp j (-1)).ratHyperplane :=
    fun t ↦ by simp [p]
  have hp0 := hsub (hp 0)
  have hp2 := hsub (hp 2)
  rcases mem_shiTypeB_iff.mp hG with ⟨k, rfl | rfl⟩ | hGD
  · rw [mem_ratHyperplane_coordHyp] at hp0 hp2
    by_cases hk : k = i ∨ k = j <;> simp [p, hk] at hp0 hp2
  · rw [mem_ratHyperplane_coordHyp] at hp0 hp2
    by_cases hk : k = i ∨ k = j <;> simp [p, hk] at hp0 hp2; norm_num at hp0
  · obtain ⟨a, b, hab, rfl | rfl | rfl | rfl⟩ := mem_shiTypeD_iff.mp hGD
    · rw [mem_ratHyperplane_diffHyp] at hp0
      by_cases ha : a = i ∨ a = j <;> by_cases hb : b = i ∨ b = j
      · rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
        · exact hab.ne rfl
        · exact hne rfl
        · exact lt_asymm hij hab
        · exact hab.ne rfl
      · simp [p, ha, hb] at hp0
      · simp [p, ha, hb] at hp0
      · have hpA : (fun r ↦ if r = i ∨ r = j then (-1 : ℚ) else if r = a then 1 else 0) ∈
            (diffHyp a b 0).ratHyperplane :=
          hsub (by simp)
        simp [ha, hb, hab.ne'] at hpA
    · rw [mem_ratHyperplane_diffHyp] at hp0 hp2
      by_cases ha : a = i ∨ a = j <;> by_cases hb : b = i ∨ b = j <;>
        simp [p, ha, hb] at hp0 hp2; linarith
    · rw [mem_ratHyperplane_sumHyp] at hp0 hp2
      by_cases ha : a = i ∨ a = j <;> by_cases hb : b = i ∨ b = j <;>
        simp [p, ha, hb] at hp0 hp2
    · rw [mem_ratHyperplane_sumHyp] at hp0 hp2
      by_cases ha : a = i ∨ a = j <;> by_cases hb : b = i ∨ b = j <;>
        simp [p, ha, hb] at hp0 hp2 <;> linarith

/-- No hyperplane `G ∈ shiTypeB m` other than `{x_i + x_j = 1}` contains the codimension-`2`
rational flat `{x_i + x_j = 1} ∩ {x_j = -1}` (`i < j`). -/
theorem not_ratHyperplane_inter_subset_shiTypeB_sumHyp {m : ℕ} {i j : Fin m} (hij : i < j)
    {G : IntegralHyperplane m} (hG : G ∈ shiTypeB m) (hne : G ≠ sumHyp i j 1) :
    ¬ ((sumHyp i j 1).ratHyperplane ∩ (coordHyp j (-1)).ratHyperplane ⊆ G.ratHyperplane) := by
  intro hsub
  let p : ℚ → (Fin m → ℚ) := fun t r ↦ if r = i then 2 else if r = j then -1 else t
  have hp : ∀ t : ℚ, p t ∈ (sumHyp i j 1).ratHyperplane ∩ (coordHyp j (-1)).ratHyperplane :=
    fun t ↦ by simp [p, hij.ne']; norm_num
  have hp0 := hsub (hp 0)
  have hp3 := hsub (hp 3)
  rcases mem_shiTypeB_iff.mp hG with ⟨k, rfl | rfl⟩ | hGD
  · rw [mem_ratHyperplane_coordHyp, Int.cast_zero] at hp0 hp3
    dsimp only [p] at hp0 hp3
    split_ifs at hp0 hp3 <;> linarith
  · rw [mem_ratHyperplane_coordHyp, Int.cast_one] at hp0 hp3
    dsimp only [p] at hp0 hp3
    split_ifs at hp0 hp3 <;> linarith
  · obtain ⟨a, b, hab, rfl | rfl | rfl | rfl⟩ := mem_shiTypeD_iff.mp hGD
    · let qA : Fin m → ℚ := fun r ↦
        if r = i then 2 else if r = j then -1 else if r = a then 5 else 0
      have hpA : qA ∈ (diffHyp a b 0).ratHyperplane := hsub (by simp [qA, hij.ne']; norm_num)
      rw [mem_ratHyperplane_diffHyp, Int.cast_zero] at hp0 hpA
      dsimp only [p, qA] at hp0 hpA
      split_ifs at hp0 hpA
      all_goals first
        | linarith
        | (subst_vars; exact hab.ne rfl)
        | contradiction
    · rw [mem_ratHyperplane_diffHyp, Int.cast_one] at hp0 hp3
      dsimp only [p] at hp0 hp3
      split_ifs at hp0 hp3 <;> linarith
    · rw [mem_ratHyperplane_sumHyp, Int.cast_zero] at hp0 hp3
      dsimp only [p] at hp0 hp3
      split_ifs at hp0 hp3 <;> linarith
    · rw [mem_ratHyperplane_sumHyp, Int.cast_one] at hp0 hp3
      dsimp only [p] at hp0 hp3
      split_ifs at hp0 hp3
      all_goals first
        | linarith
        | (subst_vars; exact hne rfl)
        | (subst_vars; exact lt_asymm hij hab)

private lemma isParallel_of_pair_eq {m : ℕ} [DecidableEq (IntegralHyperplane m)]
    {H H' X Y : IntegralHyperplane m} (hXY : X.IsParallel Y)
    (hpair : ({H, H'} : Finset (IntegralHyperplane m)) = {X, Y}) : H.IsParallel H' := by
  have hcard : ({H, H'} : Finset (IntegralHyperplane m)).card = 2 :=
    hpair.symm ▸ Finset.card_pair hXY.ne
  have hne : H ≠ H' := fun h ↦ by simp [h] at hcard
  have hmH : H ∈ ({X, Y} : Finset (IntegralHyperplane m)) := hpair ▸ Finset.mem_insert_self H _
  have hmH' : H' ∈ ({X, Y} : Finset (IntegralHyperplane m)) :=
    hpair ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self H')
  rcases Finset.mem_insert.mp hmH with rfl | hHY <;>
    rcases Finset.mem_insert.mp hmH' with rfl | hH'Y
  · exact (hne rfl).elim
  · rw [Finset.mem_singleton.mp hH'Y]; exact hXY
  · rw [Finset.mem_singleton.mp hHY]; exact hXY.symm
  · rw [Finset.mem_singleton.mp hHY, Finset.mem_singleton.mp hH'Y] at hne
    exact (hne rfl).elim

/-- Classification of parallel pairs in `shiTypeD m`: two hyperplanes `H, H' ∈ shiTypeD m` are
parallel iff `{H, H'}` is `{x_i - x_j = 0, x_i - x_j = 1}` or `{x_i + x_j = 0, x_i + x_j = 1}`
for some `i < j`. -/
theorem isParallel_iff_of_mem_shiTypeD {m : ℕ} [DecidableEq (IntegralHyperplane m)]
    {H H' : IntegralHyperplane m} (hH : H ∈ shiTypeD m) (hH' : H' ∈ shiTypeD m) :
    H.IsParallel H' ↔ ∃ i j : Fin m, i < j ∧
      (({H, H'} : Finset (IntegralHyperplane m)) = {diffHyp i j 0, diffHyp i j 1} ∨
       ({H, H'} : Finset (IntegralHyperplane m)) = {sumHyp i j 0, sumHyp i j 1}) := by
  constructor
  · intro hpar
    have hne := hpar.ne
    obtain ⟨_, _, hdir, _⟩ := (IntegralHyperplane.isParallel_def H H').mp hpar
    have hsupp : ∀ r : Fin m, r ∈ supportSet H ↔ r ∈ supportSet H' :=
      fun r ↦ by simp [supportSet, hdir]
    obtain ⟨a, b, hab, hHD⟩ := mem_shiTypeD_iff.mp hH
    obtain ⟨a', b', hab', hH'D⟩ := mem_shiTypeD_iff.mp hH'
    obtain ⟨rfl, rfl⟩ := pair_eq_of_support_eq hab hab' fun r ↦
      (mem_supportSet_of_shiTypeD_cases hab hHD r).symm.trans
        ((hsupp r).trans (mem_supportSet_of_shiTypeD_cases hab' hH'D r))
    refine ⟨a', b', hab', ?_⟩
    rcases hHD with rfl | rfl | rfl | rfl <;> rcases hH'D with rfl | rfl | rfl | rfl
    · exact (hne rfl).elim
    · exact Or.inl rfl
    · exact (not_direction_eq_diffHyp_sumHyp hab' _ _ hdir).elim
    · exact (not_direction_eq_diffHyp_sumHyp hab' _ _ hdir).elim
    · exact Or.inl (Finset.pair_comm _ _)
    · exact (hne rfl).elim
    · exact (not_direction_eq_diffHyp_sumHyp hab' _ _ hdir).elim
    · exact (not_direction_eq_diffHyp_sumHyp hab' _ _ hdir).elim
    · exact (not_direction_eq_diffHyp_sumHyp hab' _ _ hdir.symm).elim
    · exact (not_direction_eq_diffHyp_sumHyp hab' _ _ hdir.symm).elim
    · exact (hne rfl).elim
    · exact Or.inr rfl
    · exact (not_direction_eq_diffHyp_sumHyp hab' _ _ hdir.symm).elim
    · exact (not_direction_eq_diffHyp_sumHyp hab' _ _ hdir.symm).elim
    · exact Or.inr (Finset.pair_comm _ _)
    · exact (hne rfl).elim
  · rintro ⟨i, j, hij, hpair | hpair⟩
    · refine isParallel_of_pair_eq ((IntegralHyperplane.isParallel_def _ _).mpr
        ⟨isNonzeroLinear_diffHyp hij.ne 0, isNonzeroLinear_diffHyp hij.ne 1, ?_, ?_⟩) hpair
      · ext v; rw [diffHyp_def, diffHyp_def, mem_direction_mkHyperplane, mem_direction_mkHyperplane]
      · rw [Set.disjoint_left]; intro x hx0 hx1
        simp only [mem_ratHyperplane_diffHyp, Int.cast_zero, Int.cast_one] at hx0 hx1; linarith
    · refine isParallel_of_pair_eq ((IntegralHyperplane.isParallel_def _ _).mpr
        ⟨isNonzeroLinear_sumHyp i j 0, isNonzeroLinear_sumHyp i j 1, ?_, ?_⟩) hpair
      · ext v; rw [sumHyp_def, sumHyp_def, mem_direction_mkHyperplane, mem_direction_mkHyperplane]
      · rw [Set.disjoint_left]; intro x hx0 hx1
        simp only [mem_ratHyperplane_sumHyp, Int.cast_zero, Int.cast_one] at hx0 hx1; linarith

/-- Classification of parallel pairs in `shiTypeC m`: two hyperplanes `H, H' ∈ shiTypeC m` are
parallel iff `{H, H'}` is `{2 x_i = 0, 2 x_i = 1}` for some `i`, or a parallel pair in
`shiTypeD m`. -/
theorem isParallel_iff_of_mem_shiTypeC {m : ℕ} [DecidableEq (IntegralHyperplane m)]
    {H H' : IntegralHyperplane m} (hH : H ∈ shiTypeC m) (hH' : H' ∈ shiTypeC m) :
    H.IsParallel H' ↔
      (∃ i : Fin m, ({H, H'} : Finset (IntegralHyperplane m)) =
        {doubleCoordHyp i 0, doubleCoordHyp i 1}) ∨
      (∃ i j : Fin m, i < j ∧
        (({H, H'} : Finset (IntegralHyperplane m)) = {diffHyp i j 0, diffHyp i j 1} ∨
         ({H, H'} : Finset (IntegralHyperplane m)) = {sumHyp i j 0, sumHyp i j 1})) := by
  constructor
  · intro hpar
    have hne := hpar.ne
    obtain ⟨_, _, hdir, _⟩ := (IntegralHyperplane.isParallel_def H H').mp hpar
    have hsupp : ∀ r : Fin m, r ∈ supportSet H ↔ r ∈ supportSet H' :=
      fun r ↦ by simp [supportSet, hdir]
    rcases mem_shiTypeC_iff.mp hH with ⟨i, rfl | rfl⟩ | hHD <;>
      rcases mem_shiTypeC_iff.mp hH' with ⟨i', rfl | rfl⟩ | hH'D
    · have hi : i' = i := (mem_supportSet_doubleCoordHyp i i' 0).mp
        ((hsupp i').mpr ((mem_supportSet_doubleCoordHyp i' i' 0).mpr rfl))
      exact (hne (hi ▸ rfl)).elim
    · have hi : i' = i := (mem_supportSet_doubleCoordHyp i i' 0).mp
        ((hsupp i').mpr ((mem_supportSet_doubleCoordHyp i' i' 1).mpr rfl))
      subst hi; exact Or.inl ⟨i', rfl⟩
    · exact (not_support_eq_shiTypeD (fun r ↦ mem_supportSet_doubleCoordHyp i r 0) hH'D hsupp).elim
    · have hi : i' = i := (mem_supportSet_doubleCoordHyp i i' 1).mp
        ((hsupp i').mpr ((mem_supportSet_doubleCoordHyp i' i' 0).mpr rfl))
      subst hi; exact Or.inl ⟨i', Finset.pair_comm _ _⟩
    · have hi : i' = i := (mem_supportSet_doubleCoordHyp i i' 1).mp
        ((hsupp i').mpr ((mem_supportSet_doubleCoordHyp i' i' 1).mpr rfl))
      exact (hne (hi ▸ rfl)).elim
    · exact (not_support_eq_shiTypeD (fun r ↦ mem_supportSet_doubleCoordHyp i r 1) hH'D hsupp).elim
    · exact (not_support_eq_shiTypeD (fun r ↦ mem_supportSet_doubleCoordHyp i' r 0) hHD
        fun r ↦ (hsupp r).symm).elim
    · exact (not_support_eq_shiTypeD (fun r ↦ mem_supportSet_doubleCoordHyp i' r 1) hHD
        fun r ↦ (hsupp r).symm).elim
    · exact Or.inr ((isParallel_iff_of_mem_shiTypeD hHD hH'D).mp hpar)
  · rintro (⟨i, hpair⟩ | ⟨i, j, hij, hpair | hpair⟩)
    · refine isParallel_of_pair_eq ((IntegralHyperplane.isParallel_def _ _).mpr
        ⟨isNonzeroLinear_doubleCoordHyp i 0, isNonzeroLinear_doubleCoordHyp i 1, ?_, ?_⟩) hpair
      · ext v
        rw [doubleCoordHyp_def, doubleCoordHyp_def, mem_direction_mkHyperplane,
          mem_direction_mkHyperplane]
      · rw [Set.disjoint_left]; intro x hx0 hx1
        simp only [mem_ratHyperplane_doubleCoordHyp, Int.cast_zero, Int.cast_one] at hx0 hx1
        linarith
    · refine isParallel_of_pair_eq ((IntegralHyperplane.isParallel_def _ _).mpr
        ⟨isNonzeroLinear_diffHyp hij.ne 0, isNonzeroLinear_diffHyp hij.ne 1, ?_, ?_⟩) hpair
      · ext v; rw [diffHyp_def, diffHyp_def, mem_direction_mkHyperplane, mem_direction_mkHyperplane]
      · rw [Set.disjoint_left]; intro x hx0 hx1
        simp only [mem_ratHyperplane_diffHyp, Int.cast_zero, Int.cast_one] at hx0 hx1; linarith
    · refine isParallel_of_pair_eq ((IntegralHyperplane.isParallel_def _ _).mpr
        ⟨isNonzeroLinear_sumHyp i j 0, isNonzeroLinear_sumHyp i j 1, ?_, ?_⟩) hpair
      · ext v; rw [sumHyp_def, sumHyp_def, mem_direction_mkHyperplane, mem_direction_mkHyperplane]
      · rw [Set.disjoint_left]; intro x hx0 hx1
        simp only [mem_ratHyperplane_sumHyp, Int.cast_zero, Int.cast_one] at hx0 hx1; linarith

/-- Parallel hyperplanes in `shiTypeC m` have disjoint mod-`q` loci for every `q ≥ 2`. -/
theorem disjoint_modHyperplaneSet_of_isParallel_shiTypeC {m q : ℕ}
    {H H' : IntegralHyperplane m}
    (hH : H ∈ shiTypeC m) (hH' : H' ∈ shiTypeC m) (hpar : H.IsParallel H') (hq : 2 ≤ q) :
    Disjoint (modHyperplaneSet H q) (modHyperplaneSet H' q) := by
  classical
  have : Fact (1 < q) := ⟨hq⟩
  have h10 : (1 : ZMod q) ≠ 0 := one_ne_zero
  have hdisjPair : ∀ {X Y : IntegralHyperplane m},
      Disjoint (modHyperplaneSet X q) (modHyperplaneSet Y q) → X ≠ Y →
      ({H, H'} : Finset (IntegralHyperplane m)) = {X, Y} →
      Disjoint (modHyperplaneSet H q) (modHyperplaneSet H' q) := by
    intro X Y hd hXY hpair
    have hmH : H ∈ ({X, Y} : Finset (IntegralHyperplane m)) := hpair ▸ Finset.mem_insert_self H _
    have hmH' : H' ∈ ({X, Y} : Finset (IntegralHyperplane m)) :=
      hpair ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self H')
    rcases Finset.mem_insert.mp hmH with rfl | hHY <;>
      rcases Finset.mem_insert.mp hmH' with rfl | hH'Y
    · exact (hpar.ne rfl).elim
    · rw [Finset.mem_singleton.mp hH'Y]; exact hd
    · rw [Finset.mem_singleton.mp hHY]; exact hd.symm
    · rw [Finset.mem_singleton.mp hHY, Finset.mem_singleton.mp hH'Y] at hpar
      exact (hpar.ne rfl).elim
  rcases (isParallel_iff_of_mem_shiTypeC hH hH').mp hpar with
    ⟨i, hpair⟩ | ⟨i, j, hij, hpair | hpair⟩
  · refine hdisjPair (Set.disjoint_left.mpr fun x hx0 hx1 ↦ ?_) ?_ hpair
    · simp only [mem_modHyperplaneSet_doubleCoordHyp, Int.cast_zero, Int.cast_one] at hx0 hx1
      exact h10 (hx1.symm.trans hx0)
    · intro heq; have h0 : (0 : Fin m → ℚ) ∈ (doubleCoordHyp i 1).ratHyperplane := by
        rw [← heq]; simp
      simp at h0
  · refine hdisjPair (Set.disjoint_left.mpr fun x hx0 hx1 ↦ ?_) ?_ hpair
    · simp only [mem_modHyperplaneSet_diffHyp, Int.cast_zero, Int.cast_one] at hx0 hx1
      exact h10 (hx1.symm.trans hx0)
    · intro heq; have h0 : (0 : Fin m → ℚ) ∈ (diffHyp i j 1).ratHyperplane := by
        rw [← heq]; simp
      simp at h0
  · refine hdisjPair (Set.disjoint_left.mpr fun x hx0 hx1 ↦ ?_) ?_ hpair
    · simp only [mem_modHyperplaneSet_sumHyp, Int.cast_zero, Int.cast_one] at hx0 hx1
      exact h10 (hx1.symm.trans hx0)
    · intro heq; have h0 : (0 : Fin m → ℚ) ∈ (sumHyp i j 1).ratHyperplane := by
        rw [← heq]; simp
      simp at h0

/-! ### 4. Simple-root vs standard-basis transformation determinant (Remark 1.3) -/

/-- Simple-root basis matrix of root system `C_{m+1}` in the standard basis of `ℤ^{m+1}`:
rows `0..m-1` are `e_r - e_{r+1}` and the last row is `2 e_m`. -/
def typeCSimpleRootMatrix (m : ℕ) : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ :=
  Matrix.of fun r c ↦
    if r.1 < m then
      (if c.1 = r.1 then 1 else 0) - (if c.1 = r.1 + 1 then 1 else 0)
    else
      if c.1 = m then 2 else 0

/-- Simple-root basis matrix of root system `D_{m+2}` in the standard basis of `ℤ^{m+2}`:
rows `0..m` are `e_r - e_{r+1}` and the last row is `e_m + e_{m+1}`. -/
def typeDSimpleRootMatrix (m : ℕ) : Matrix (Fin (m + 2)) (Fin (m + 2)) ℤ :=
  Matrix.of fun r c ↦
    if r.1 < m + 1 then
      (if c.1 = r.1 then 1 else 0) - (if c.1 = r.1 + 1 then 1 else 0)
    else
      (if c.1 = m then 1 else 0) + (if c.1 = m + 1 then 1 else 0)

/-- The transformation matrix between the simple-root basis and the standard basis for type
`C_{m+1}` has determinant `2`, hence is not unimodular over `ℤ` (Remark 1.3). -/
theorem det_typeCSimpleRootMatrix (m : ℕ) : (typeCSimpleRootMatrix m).det = 2 := by
  induction m with
  | zero =>
    decide
  | succ k ih =>
    rw [Matrix.det_succ_column_zero]
    have hcol0 : ∀ r : Fin (k + 1), typeCSimpleRootMatrix (k + 1) r.succ 0 = 0 := fun r ↦ by
      simp [typeCSimpleRootMatrix]
    have h00 : typeCSimpleRootMatrix (k + 1) 0 0 = 1 := by
      simp [typeCSimpleRootMatrix]
    have hsub : (typeCSimpleRootMatrix (k + 1)).submatrix (Fin.succAbove 0) Fin.succ =
        typeCSimpleRootMatrix k := by
      ext r c
      have hr := r.isLt
      have hc := c.isLt
      simp only [Fin.succAbove_zero, Matrix.submatrix_apply, typeCSimpleRootMatrix,
        Matrix.of_apply, Fin.val_succ]
      split_ifs <;> omega
    rw [Fin.sum_univ_succ, h00, hsub,
      Finset.sum_eq_zero fun r _ ↦ by simp [hcol0 r], add_zero, ih]
    simp

/-- The transformation matrix between the simple-root basis and the standard basis for type
`D_{m+2}` has determinant `2`, hence is not unimodular over `ℤ` (Remark 1.3). -/
theorem det_typeDSimpleRootMatrix (m : ℕ) : (typeDSimpleRootMatrix m).det = 2 := by
  induction m with
  | zero =>
    decide
  | succ k ih =>
    rw [Matrix.det_succ_column_zero]
    have hcol0 : ∀ r : Fin (k + 2), typeDSimpleRootMatrix (k + 1) r.succ 0 = 0 := fun r ↦ by
      simp [typeDSimpleRootMatrix]
    have h00 : typeDSimpleRootMatrix (k + 1) 0 0 = 1 := by
      simp [typeDSimpleRootMatrix]
    have hsub : (typeDSimpleRootMatrix (k + 1)).submatrix (Fin.succAbove 0) Fin.succ =
        typeDSimpleRootMatrix k := by
      ext r c
      have hr := r.isLt
      have hc := c.isLt
      simp only [Fin.succAbove_zero, Matrix.submatrix_apply, typeDSimpleRootMatrix,
        Matrix.of_apply, Fin.val_succ]
      split_ifs <;> omega
    rw [Fin.sum_univ_succ, h00, hsub,
      Finset.sum_eq_zero fun r _ ↦ by simp [hcol0 r], add_zero, ih]
    simp

end Papers.arxiv_2509_02043
