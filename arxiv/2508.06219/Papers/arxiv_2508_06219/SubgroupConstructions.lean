/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vinayak Ramkumar, Xiangliang Kong, G.
   Yeswanth Sai, Myna Vajha, M. Nikhil Krishnan, "On MDS Convertible Codes in the Merge Regime",
   arXiv:2508.06219, https://arxiv.org/abs/2508.06219, DOI:
   https://doi.org/10.1109/tit.2026.3675319. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import Papers.arxiv_2508_06219.BlockReconstructible

import Mathlib.LinearAlgebra.Lagrange

/-!
# Subgroup-Based Per-Symbol Access-Optimal MDS Convertible Code Constructions

This module formalizes Section III of Vinayak Ramkumar, Xiangliang Kong,
G. Yeswanth Sai, Myna Vajha, and M. Nikhil Krishnan, *On MDS Convertible Codes in the Merge Regime*
(`arXiv:2508.06219`), constructing multiplicative-subgroup and additive-subgroup Cauchy and
extended Cauchy parity matrices that are `(kI, lam * kI, r)`-parallel-block-reconstructible and
yield per-symbol access-optimal MDS convertible codes over linear-size finite fields:

1. **Extended Cauchy column reindexing (`extendedColMap`,
   `isParallelBlockReconstructible_extendedCauchySub_submatrix`)**: reindexing
   `Matrix.extendedCauchySub` to `Fin r` lifts `(kI, lam * kI, r - 1)`-parallel-block
   reconstructibility of `Matrix.rectCauchySub x y` after appending the all-ones column.
2. **Multiplicative subgroup construction and variants (`multSubgroupNodes`,
   `multSubgroupCauchy`, `multSubgroupZeroCauchy`, `multSubgroupExtendedCauchy`)**:
   multiplicative coset nodes, base, zero-adjoined, and extended Cauchy matrices, primitive-element
   coset constructors over `Fˣ`, finite-field existence via `IsCyclic Fˣ`, conditional field-size
   optimality at `n^F = q + 1` (`3 < r`) under `Coding.MDSConjecture`, and the
   `(9, 5; 14, 10, λ = 2)` witness over `ZMod 13`.
3. **Additive subgroup construction and variant (`addSubgroupNodes`, `addSubgroupCauchy`,
   `addSubgroupExtendedCauchy`)**: additive coset nodes over `Y : AddSubgroup F`, base and
   extended variants, complementary `ZMod (ringChar F)`-subspace splitting whenever
   `r ∣ Fintype.card F`, finite-field existence, conditional field-size optimality under
   `Coding.MDSConjecture`, and the `(10, 7; 17, 14, λ = 2)` witness over `GaloisField 2 4`.

## Main declarations

* `Papers.arxiv_2508_06219.extendedColMap`,
  `Papers.arxiv_2508_06219.extendedColMap_injective`,
  `Papers.arxiv_2508_06219.isParallelBlockReconstructible_extendedCauchySub_submatrix`.
* `Papers.arxiv_2508_06219.multSubgroupNodes`,
  `Papers.arxiv_2508_06219.multSubgroupCauchy`,
  `Papers.arxiv_2508_06219.isParallelBlockReconstructible_multSubgroupCauchy`,
  `Papers.arxiv_2508_06219.isPerSymbolAccessOptimal_multSubgroupCauchy`,
  `Papers.arxiv_2508_06219.multSubgroupZeroCols`,
  `Papers.arxiv_2508_06219.multSubgroupZeroCauchy`,
  `Papers.arxiv_2508_06219.isParallelBlockReconstructible_multSubgroupZeroCauchy`,
  `Papers.arxiv_2508_06219.isPerSymbolAccessOptimal_multSubgroupZeroCauchy`,
  `Papers.arxiv_2508_06219.multSubgroupExtendedCauchy`,
  `Papers.arxiv_2508_06219.isParallelBlockReconstructible_multSubgroupExtendedCauchy`,
  `Papers.arxiv_2508_06219.isPerSymbolAccessOptimal_multSubgroupExtendedCauchy`.
* `Papers.arxiv_2508_06219.cosetMultSubgroupCauchy`,
  `Papers.arxiv_2508_06219.isParallelBlockReconstructible_cosetMultSubgroupCauchy`,
  `Papers.arxiv_2508_06219.exists_isPerSymbolAccessOptimal_of_dvd_card_sub_one`,
  `Papers.arxiv_2508_06219.exists_isPerSymbolAccessOptimal_of_sub_one_dvd_card_sub_one`,
  `Papers.arxiv_2508_06219.exists_isPerSymbolAccessOptimal_of_sub_two_dvd_card_sub_one`,
  `Papers.arxiv_2508_06219.card_le_of_mdsConjecture_of_isMDSConvertible`,
  `exists_isPerSymbolAccessOptimal_and_card_le_of_sub_two_dvd_card_sub_one`,
  `Papers.arxiv_2508_06219.zmodThirteenParityMatrix`,
  `Papers.arxiv_2508_06219.zmodThirteenConvertibleCode`,
  `Papers.arxiv_2508_06219.isPerSymbolAccessOptimal_zmodThirteenConvertibleCode`.
* `Papers.arxiv_2508_06219.addSubgroupNodes`,
  `Papers.arxiv_2508_06219.addSubgroupCauchy`,
  `Papers.arxiv_2508_06219.isParallelBlockReconstructible_addSubgroupCauchy`,
  `Papers.arxiv_2508_06219.isPerSymbolAccessOptimal_addSubgroupCauchy`,
  `Papers.arxiv_2508_06219.addSubgroupExtendedCauchy`,
  `Papers.arxiv_2508_06219.isParallelBlockReconstructible_addSubgroupExtendedCauchy`,
  `Papers.arxiv_2508_06219.isPerSymbolAccessOptimal_addSubgroupExtendedCauchy`.
* `Papers.arxiv_2508_06219.exists_isCompl_zmod_submodule_of_dvd_card`,
  `Papers.arxiv_2508_06219.exists_addSubgroup_coset_reps_of_dvd_card`,
  `Papers.arxiv_2508_06219.exists_isPerSymbolAccessOptimal_of_dvd_card`,
  `Papers.arxiv_2508_06219.exists_isPerSymbolAccessOptimal_of_sub_one_dvd_card`,
  `Papers.arxiv_2508_06219.exists_isPerSymbolAccessOptimal_and_card_le_of_sub_one_dvd_card`,
  `Papers.arxiv_2508_06219.galoisSixteenRoot`,
  `Papers.arxiv_2508_06219.galoisSixteenParityMatrix`,
  `Papers.arxiv_2508_06219.galoisSixteenConvertibleCode`,
  `Papers.arxiv_2508_06219.isPerSymbolAccessOptimal_galoisSixteenConvertibleCode`.

## Source correspondence

* `journal.tex` (`\label{sec:sg_constr}`, lines 448–641):
  * Section III.A (`\label{sec:constr1}`, `journal.tex:454–555`):
    * Construction 1 & Theorem 1:
      `multSubgroupNodes`, `multSubgroupCauchy`,
      `isParallelBlockReconstructible_multSubgroupCauchy`,
      `isPerSymbolAccessOptimal_multSubgroupCauchy`.
    * Primitive-element cosets (`journal.tex:505–506`): `cosetMultSubgroupCauchy`,
      `isParallelBlockReconstructible_cosetMultSubgroupCauchy`,
      `exists_multSubgroupCauchy_isParallelBlockReconstructible`,
      `exists_isPerSymbolAccessOptimal_of_dvd_card_sub_one`.
    * Variants 1-A & 1-B (`journal.tex:511–518`): `multSubgroupZeroCauchy`,
      `isParallelBlockReconstructible_multSubgroupZeroCauchy`,
      `exists_isPerSymbolAccessOptimal_of_sub_one_dvd_card_sub_one`,
      `multSubgroupExtendedCauchy`, `isParallelBlockReconstructible_multSubgroupExtendedCauchy`,
      `exists_isPerSymbolAccessOptimal_of_sub_two_dvd_card_sub_one`.
    * Field-size optimality (`journal.tex:520–526`) & Example 1:
      `card_le_of_mdsConjecture_of_isMDSConvertible`,
      `exists_isPerSymbolAccessOptimal_and_card_le_of_sub_two_dvd_card_sub_one`,
      `zmodThirteenParityMatrix`, `zmodThirteenNodes_eq`,
      `isParallelBlockReconstructible_zmodThirteenParityMatrix`, `zmodThirteenConvertibleCode`,
      `isPerSymbolAccessOptimal_zmodThirteenConvertibleCode`.
  * Section III.B (`\label{sec:constr2}`, `journal.tex:558–635`):
    * Construction 2 & Theorem 2:
      `addSubgroupNodes`, `addSubgroupCauchy`, `isParallelBlockReconstructible_addSubgroupCauchy`,
      `isPerSymbolAccessOptimal_addSubgroupCauchy`.
    * Complementary `𝔽_p`-subspaces & cosets (`journal.tex:593–596`):
      `exists_isCompl_zmod_submodule_of_dvd_card`, `exists_addSubgroup_coset_reps_of_dvd_card`,
      `exists_addSubgroupCauchy_isParallelBlockReconstructible`,
      `exists_isPerSymbolAccessOptimal_of_dvd_card`.
    * Variant 2-A (`journal.tex:600–602`), optimality (`journal.tex:604–606`) & Example 2:
      `addSubgroupExtendedCauchy`,
      `isParallelBlockReconstructible_addSubgroupExtendedCauchy`,
      `exists_isPerSymbolAccessOptimal_of_sub_one_dvd_card`,
      `exists_isPerSymbolAccessOptimal_and_card_le_of_sub_one_dvd_card`, `galoisSixteenRoot`,
      `galoisSixteenParityMatrix`, `isParallelBlockReconstructible_galoisSixteenParityMatrix`,
      `galoisSixteenConvertibleCode`, `isPerSymbolAccessOptimal_galoisSixteenConvertibleCode`.

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2508_06219

open TauCeti Coding Polynomial
open scoped Matrix

/-! ### 1. Extended Cauchy column reindexing and appended all-ones preservation -/

/-- Column-index embedding `Fin r → Fin (r - 1) ⊕ Unit` sending `(j : ℕ) < r - 1` to `Sum.inl` and
`(j : ℕ) = r - 1` to `Sum.inr ()`. -/
def extendedColMap (r : ℕ) (j : Fin r) : Fin (r - 1) ⊕ Unit :=
  if hj : (j : ℕ) < r - 1 then Sum.inl ⟨(j : ℕ), hj⟩ else Sum.inr ()

/-- Definitional unfolding of `extendedColMap`. -/
theorem extendedColMap_def (r : ℕ) (j : Fin r) :
    extendedColMap r j =
      if hj : (j : ℕ) < r - 1 then Sum.inl ⟨(j : ℕ), hj⟩ else Sum.inr () := by rfl

/-- Evaluation of `extendedColMap r j` on the Cauchy columns `(j : ℕ) < r - 1`. -/
theorem extendedColMap_of_lt {r : ℕ} {j : Fin r} (hj : (j : ℕ) < r - 1) :
    extendedColMap r j = Sum.inl ⟨(j : ℕ), hj⟩ := by simp [extendedColMap, hj]

/-- Evaluation of `extendedColMap r j` on the appended column `¬ (j : ℕ) < r - 1`. -/
theorem extendedColMap_of_not_lt {r : ℕ} {j : Fin r} (hj : ¬ (j : ℕ) < r - 1) :
    extendedColMap r j = Sum.inr () := by simp [extendedColMap, hj]

/-- The column reindexing `extendedColMap r` is injective for every `r : ℕ`. -/
theorem extendedColMap_injective (r : ℕ) : Function.Injective (extendedColMap r) := by
  intro j₁ j₂ h
  rw [extendedColMap_def, extendedColMap_def] at h
  split_ifs at h
  · exact Fin.ext (Fin.mk.inj (Sum.inl.inj h))
  · exact Fin.ext (by omega)

private lemma rowBlock_finProdFinEquiv_eq {kI lam : ℕ} (ℓ : Fin lam) (t : Fin kI) :
    (⟨ℓ.1 * kI + t.1, rowBlock_index_lt ℓ t⟩ : Fin (lam * kI)) = finProdFinEquiv (ℓ, t) := by
  ext; simp [Nat.mul_comm, Nat.add_comm]

/-- Appending the all-ones column to a `(kI, lam * kI, r - 1)`-parallel-block-reconstructible
Cauchy matrix `Matrix.rectCauchySub x y` via `Matrix.extendedCauchySub` and `extendedColMap r`
yields a `(kI, lam * kI, r)`-parallel-block-reconstructible matrix. -/
theorem isParallelBlockReconstructible_extendedCauchySub_submatrix {F : Type*} [Field F]
    {kI lam r : ℕ} {x : Fin (lam * kI) → F} {y : Fin (r - 1) → F}
    (hx : Function.Injective x) (hy : Function.Injective y) (hxy : ∀ i j, x i ≠ y j)
    (hQ : IsParallelBlockReconstructible kI lam (r - 1) (Matrix.rectCauchySub x y)) :
    IsParallelBlockReconstructible kI lam r
      ((Matrix.extendedCauchySub x y).submatrix id (extendedColMap r)) := by
  have hSR : ((Matrix.extendedCauchySub x y).submatrix id (extendedColMap r)).IsSuperregular :=
    (Matrix.isSuperregular_extendedCauchySub hx hy hxy).submatrix Function.injective_id
      (extendedColMap_injective r)
  refine isParallelBlockReconstructible_of_forall_entry hQ.one_le_lam hSR fun ℓ j ↦ ?_
  by_cases hj : (j : ℕ) < r - 1
  · obtain ⟨j₀, c, hc⟩ := hQ.exists_col_eq_smul ℓ ⟨(j : ℕ), hj⟩
    refine ⟨⟨(j₀ : ℕ), by omega⟩, c, fun t ↦ ?_⟩
    have hj' : ((⟨(j₀ : ℕ), by omega⟩ : Fin r) : ℕ) < r - 1 := j₀.2
    simp only [rowBlock_apply, Matrix.submatrix_apply, id_eq, extendedColMap_of_lt hj,
      extendedColMap_of_lt hj', Matrix.extendedCauchySub_apply_inl]
    simpa only [Matrix.col_apply, Pi.smul_apply, smul_eq_mul, rowBlock_apply,
      Matrix.rectCauchySub_apply] using congrFun hc t
  · exact ⟨j, 1, fun t ↦ by simp [rowBlock_apply, extendedColMap_of_not_lt hj]⟩

/-! ### 2. Multiplicative subgroup Cauchy construction and variants (Section III.A) -/

section MultSubgroupNodes

variable {F : Type*} [Semiring F] {kI lam : ℕ}

/-- Multiplicative coset row-node map `Fin (lam * kI) → F` assigning `γ ^ (m ℓ) * x0 t` to the
`t`-th row of the `ℓ`-th `kI`-row block. -/
def multSubgroupNodes (γ : F) (x0 : Fin kI → F) (m : Fin lam → ℕ) (i : Fin (lam * kI)) : F :=
  let p := finProdFinEquiv.symm i
  γ ^ m p.1 * x0 p.2

/-- Definitional unfolding of `multSubgroupNodes`. -/
theorem multSubgroupNodes_def (γ : F) (x0 : Fin kI → F) (m : Fin lam → ℕ) (i : Fin (lam * kI)) :
    multSubgroupNodes γ x0 m i =
      γ ^ m (finProdFinEquiv.symm i).1 * x0 (finProdFinEquiv.symm i).2 := by rfl

@[simp, grind =]
theorem multSubgroupNodes_finProdFinEquiv (γ : F) (x0 : Fin kI → F) (m : Fin lam → ℕ)
    (p : Fin lam × Fin kI) :
    multSubgroupNodes γ x0 m (finProdFinEquiv p) = γ ^ m p.1 * x0 p.2 := by
  simp [multSubgroupNodes]

@[simp, grind =]
theorem multSubgroupNodes_rowBlock_index (γ : F) (x0 : Fin kI → F) (m : Fin lam → ℕ)
    (ℓ : Fin lam) (t : Fin kI) :
    multSubgroupNodes γ x0 m ⟨ℓ.1 * kI + t.1, rowBlock_index_lt ℓ t⟩ = γ ^ m ℓ * x0 t := by
  rw [rowBlock_finProdFinEquiv_eq, multSubgroupNodes_finProdFinEquiv]

/-- Column node map `Fin r → F` evaluating to `γ ^ (j : ℕ)` for `(j : ℕ) < r - 1` and `0` at
`(j : ℕ) = r - 1`. -/
def multSubgroupZeroCols (γ : F) (r : ℕ) (j : Fin r) : F :=
  if (j : ℕ) < r - 1 then γ ^ (j : ℕ) else 0

/-- Definitional unfolding of `multSubgroupZeroCols`. -/
theorem multSubgroupZeroCols_def (γ : F) (r : ℕ) (j : Fin r) :
    multSubgroupZeroCols γ r j = if (j : ℕ) < r - 1 then γ ^ (j : ℕ) else 0 := by rfl

/-- Evaluation of `multSubgroupZeroCols γ r j` for `(j : ℕ) < r - 1`. -/
theorem multSubgroupZeroCols_of_lt (γ : F) {r : ℕ} {j : Fin r} (hj : (j : ℕ) < r - 1) :
    multSubgroupZeroCols γ r j = γ ^ (j : ℕ) := by simp [multSubgroupZeroCols, hj]

/-- Evaluation of `multSubgroupZeroCols γ r j` to `0` at `¬ (j : ℕ) < r - 1`. -/
theorem multSubgroupZeroCols_of_not_lt (γ : F) {r : ℕ} {j : Fin r} (hj : ¬ (j : ℕ) < r - 1) :
    multSubgroupZeroCols γ r j = 0 := by simp [multSubgroupZeroCols, hj]

end MultSubgroupNodes

section MultSubgroupMatrices

variable {F : Type*} [Field F] {kI lam : ℕ}

private lemma pow_shifted_mod_eq {γ : F} {s : ℕ} (hs : 1 ≤ s) (hγ : IsPrimitiveRoot γ s)
    (a : ℕ) (j : Fin s) :
    γ ^ a * γ ^ ((j.1 + (s - a % s)) % s) = γ ^ (j : ℕ) := by
  have hmod_pow : ∀ n : ℕ, γ ^ n = γ ^ (n % s) := fun n ↦ by
    conv_lhs => rw [← Nat.div_add_mod n s]
    rw [pow_add, pow_mul, hγ.pow_eq_one, one_pow, one_mul]
  have hlt : a % s < s := Nat.mod_lt a hs
  have hmod : (a + (j.1 + (s - a % s)) % s) % s = j.1 := by
    rw [← Nat.mod_add_mod, Nat.add_mod_mod,
      show a % s + (j.1 + (s - a % s)) = j.1 + (a % s + (s - a % s)) by omega,
      Nat.add_sub_of_le hlt.le, Nat.add_mod_right, Nat.mod_eq_of_lt j.2]
  rw [← pow_add, hmod_pow, hmod]

private lemma injective_multSubgroupZeroCols {γ : F} {r : ℕ} (hr : 2 ≤ r)
    (hγ : IsPrimitiveRoot γ (r - 1)) :
    Function.Injective (multSubgroupZeroCols γ r) := by
  have hγ0 : γ ≠ 0 := (hγ.isUnit (by omega)).ne_zero
  intro j₁ j₂ h
  rw [multSubgroupZeroCols_def, multSubgroupZeroCols_def] at h
  split_ifs at h with h1 h2 h2
  · exact Fin.ext (hγ.pow_inj h1 h2 h)
  · exact False.elim (pow_ne_zero _ hγ0 h)
  · exact False.elim (pow_ne_zero _ hγ0 h.symm)
  · exact Fin.ext (by omega)

/-- The **multiplicative subgroup Cauchy matrix** `multSubgroupCauchy γ x0 m r` of dimensions
`(lam * kI) × r`, with row nodes `multSubgroupNodes γ x0 m` and column nodes `j ↦ γ ^ (j : ℕ)`. -/
def multSubgroupCauchy (γ : F) (x0 : Fin kI → F) (m : Fin lam → ℕ) (r : ℕ) :
    Matrix (Fin (lam * kI)) (Fin r) F :=
  Matrix.rectCauchySub (multSubgroupNodes γ x0 m) (fun j : Fin r ↦ γ ^ (j : ℕ))

/-- Definitional unfolding of `multSubgroupCauchy`. -/
theorem multSubgroupCauchy_def (γ : F) (x0 : Fin kI → F) (m : Fin lam → ℕ) (r : ℕ) :
    multSubgroupCauchy γ x0 m r =
      Matrix.rectCauchySub (multSubgroupNodes γ x0 m) (fun j : Fin r ↦ γ ^ (j : ℕ)) := by rfl

@[simp, grind =]
theorem multSubgroupCauchy_apply (γ : F) (x0 : Fin kI → F) (m : Fin lam → ℕ) (r : ℕ)
    (i : Fin (lam * kI)) (j : Fin r) :
    multSubgroupCauchy γ x0 m r i j = (multSubgroupNodes γ x0 m i - γ ^ (j : ℕ))⁻¹ := by
  rw [multSubgroupCauchy_def, Matrix.rectCauchySub_apply]

/-- **Parallel-block-reconstructibility of the multiplicative subgroup Cauchy matrix**: if
`1 ≤ lam`, `1 ≤ r`, `γ` is a primitive `r`-th root of unity, `m ⟨0, hlam⟩ = 0`, and
`multSubgroupNodes γ x0 m` is injective and disjoint from `{γ^0, ..., γ^(r-1)}`, then
`multSubgroupCauchy γ x0 m r` is `(kI, lam * kI, r)`-parallel-block-reconstructible. -/
theorem isParallelBlockReconstructible_multSubgroupCauchy {γ : F} {x0 : Fin kI → F}
    {m : Fin lam → ℕ} {r : ℕ} (hlam : 1 ≤ lam) (hr : 1 ≤ r) (hγ : IsPrimitiveRoot γ r)
    (hm0 : m ⟨0, hlam⟩ = 0) (hx : Function.Injective (multSubgroupNodes γ x0 m))
    (hdisj : ∀ i (j : Fin r), multSubgroupNodes γ x0 m i ≠ γ ^ (j : ℕ)) :
    IsParallelBlockReconstructible kI lam r (multSubgroupCauchy γ x0 m r) := by
  have hSR : (multSubgroupCauchy γ x0 m r).IsSuperregular :=
    Matrix.isSuperregular_rectCauchySub hx
      (fun _ _ h ↦ Fin.ext (hγ.pow_inj (Fin.is_lt _) (Fin.is_lt _) h)) hdisj
  refine isParallelBlockReconstructible_of_forall_entry hlam hSR fun ℓ j ↦ ?_
  refine ⟨⟨(j.1 + (r - m ℓ % r)) % r, Nat.mod_lt _ hr⟩, (γ ^ m ℓ)⁻¹, fun t ↦ ?_⟩
  rw [rowBlock_apply, rowBlock_apply, multSubgroupCauchy_apply, multSubgroupCauchy_apply,
    multSubgroupNodes_rowBlock_index, multSubgroupNodes_rowBlock_index, hm0, pow_zero, one_mul,
    ← pow_shifted_mod_eq hr hγ (m ℓ) j, ← mul_sub, mul_inv]

/-- The **zero-adjoined multiplicative subgroup Cauchy matrix** `multSubgroupZeroCauchy γ x0 m r`
on `{γ^0, ..., γ^(r-2)} ∪ {0}`. -/
def multSubgroupZeroCauchy (γ : F) (x0 : Fin kI → F) (m : Fin lam → ℕ) (r : ℕ) :
    Matrix (Fin (lam * kI)) (Fin r) F :=
  Matrix.rectCauchySub (multSubgroupNodes γ x0 m) (multSubgroupZeroCols γ r)

/-- Definitional unfolding of `multSubgroupZeroCauchy`. -/
theorem multSubgroupZeroCauchy_def (γ : F) (x0 : Fin kI → F) (m : Fin lam → ℕ) (r : ℕ) :
    multSubgroupZeroCauchy γ x0 m r =
      Matrix.rectCauchySub (multSubgroupNodes γ x0 m) (multSubgroupZeroCols γ r) := by rfl

@[simp, grind =]
theorem multSubgroupZeroCauchy_apply (γ : F) (x0 : Fin kI → F) (m : Fin lam → ℕ) (r : ℕ)
    (i : Fin (lam * kI)) (j : Fin r) :
    multSubgroupZeroCauchy γ x0 m r i j =
      (multSubgroupNodes γ x0 m i - multSubgroupZeroCols γ r j)⁻¹ := by
  rw [multSubgroupZeroCauchy_def, Matrix.rectCauchySub_apply]

/-- **Parallel-block-reconstructibility of the zero-adjoined multiplicative subgroup Cauchy
matrix**: if `1 ≤ lam`, `2 ≤ r`, `γ` is a primitive `(r - 1)`-th root of unity, `m ⟨0, hlam⟩ = 0`,
and `multSubgroupNodes γ x0 m` is injective, nonzero, and disjoint from `{γ^0, ..., γ^(r-2)}`, then
`multSubgroupZeroCauchy γ x0 m r` is `(kI, lam * kI, r)`-parallel-block-reconstructible. -/
theorem isParallelBlockReconstructible_multSubgroupZeroCauchy {γ : F} {x0 : Fin kI → F}
    {m : Fin lam → ℕ} {r : ℕ} (hlam : 1 ≤ lam) (hr : 2 ≤ r) (hγ : IsPrimitiveRoot γ (r - 1))
    (hm0 : m ⟨0, hlam⟩ = 0) (hx : Function.Injective (multSubgroupNodes γ x0 m))
    (hx0 : ∀ i, multSubgroupNodes γ x0 m i ≠ 0)
    (hdisj : ∀ i (j : Fin (r - 1)), multSubgroupNodes γ x0 m i ≠ γ ^ (j : ℕ)) :
    IsParallelBlockReconstructible kI lam r (multSubgroupZeroCauchy γ x0 m r) := by
  have hSR : (multSubgroupZeroCauchy γ x0 m r).IsSuperregular := by
    refine Matrix.isSuperregular_rectCauchySub hx (injective_multSubgroupZeroCols hr hγ)
      fun i j ↦ ?_
    rw [multSubgroupZeroCols_def]; split_ifs with hj
    · exact hdisj i ⟨(j : ℕ), hj⟩
    · exact hx0 i
  refine isParallelBlockReconstructible_of_forall_entry hlam hSR fun ℓ j ↦ ?_
  by_cases hj : (j : ℕ) < r - 1
  · have hr1 : 1 ≤ r - 1 := by omega
    let jSub : Fin (r - 1) := ⟨(j.1 + ((r - 1) - m ℓ % (r - 1))) % (r - 1), Nat.mod_lt _ hr1⟩
    refine ⟨⟨jSub.1, by omega⟩, (γ ^ m ℓ)⁻¹, fun t ↦ ?_⟩
    have hj' : ((⟨jSub.1, by omega⟩ : Fin r) : ℕ) < r - 1 := jSub.2
    rw [rowBlock_apply, rowBlock_apply, multSubgroupZeroCauchy_apply, multSubgroupZeroCauchy_apply,
      multSubgroupNodes_rowBlock_index, multSubgroupNodes_rowBlock_index,
      multSubgroupZeroCols_of_lt γ hj, multSubgroupZeroCols_of_lt γ hj', hm0, pow_zero, one_mul]
    change (γ ^ m ℓ * x0 t - γ ^ (j : ℕ))⁻¹ = (γ ^ m ℓ)⁻¹ * (x0 t - γ ^ jSub.1)⁻¹
    rw [← pow_shifted_mod_eq hr1 hγ (m ℓ) ⟨(j : ℕ), hj⟩, ← mul_sub, mul_inv]
  · refine ⟨j, (γ ^ m ℓ)⁻¹, fun t ↦ ?_⟩
    rw [rowBlock_apply, rowBlock_apply, multSubgroupZeroCauchy_apply, multSubgroupZeroCauchy_apply,
      multSubgroupNodes_rowBlock_index, multSubgroupNodes_rowBlock_index,
      multSubgroupZeroCols_of_not_lt γ hj, hm0, pow_zero, one_mul, sub_zero, sub_zero, mul_inv]

/-- The **extended multiplicative subgroup Cauchy matrix** `multSubgroupExtendedCauchy γ x0 m r`,
adjoining `0` to `{γ^0, ..., γ^(r-3)}` and appending the all-ones column via
`Matrix.extendedCauchySub`. -/
def multSubgroupExtendedCauchy (γ : F) (x0 : Fin kI → F) (m : Fin lam → ℕ) (r : ℕ) :
    Matrix (Fin (lam * kI)) (Fin r) F :=
  (Matrix.extendedCauchySub (multSubgroupNodes γ x0 m) (multSubgroupZeroCols γ (r - 1))).submatrix
    id (extendedColMap r)

/-- Definitional unfolding of `multSubgroupExtendedCauchy`. -/
theorem multSubgroupExtendedCauchy_def (γ : F) (x0 : Fin kI → F) (m : Fin lam → ℕ) (r : ℕ) :
    multSubgroupExtendedCauchy γ x0 m r =
      (Matrix.extendedCauchySub (multSubgroupNodes γ x0 m)
        (multSubgroupZeroCols γ (r - 1))).submatrix id (extendedColMap r) := by rfl

@[simp, grind =]
theorem multSubgroupExtendedCauchy_apply (γ : F) (x0 : Fin kI → F) (m : Fin lam → ℕ) (r : ℕ)
    (i : Fin (lam * kI)) (j : Fin r) :
    multSubgroupExtendedCauchy γ x0 m r i j =
      Matrix.extendedCauchySub (multSubgroupNodes γ x0 m) (multSubgroupZeroCols γ (r - 1)) i
        (extendedColMap r j) := by rfl

/-- **Parallel-block-reconstructibility of the extended multiplicative subgroup Cauchy matrix**: if
`1 ≤ lam`, `3 ≤ r`, `γ` is a primitive `(r - 2)`-th root of unity, `m ⟨0, hlam⟩ = 0`, and
`multSubgroupNodes γ x0 m` is injective, nonzero, and disjoint from `{γ^0, ..., γ^(r-3)}`, then
`multSubgroupExtendedCauchy γ x0 m r` is `(kI, lam * kI, r)`-parallel-block-reconstructible. -/
theorem isParallelBlockReconstructible_multSubgroupExtendedCauchy {γ : F} {x0 : Fin kI → F}
    {m : Fin lam → ℕ} {r : ℕ} (hlam : 1 ≤ lam) (hr : 3 ≤ r) (hγ : IsPrimitiveRoot γ (r - 2))
    (hm0 : m ⟨0, hlam⟩ = 0) (hx : Function.Injective (multSubgroupNodes γ x0 m))
    (hx0 : ∀ i, multSubgroupNodes γ x0 m i ≠ 0)
    (hdisj : ∀ i (j : Fin (r - 2)), multSubgroupNodes γ x0 m i ≠ γ ^ (j : ℕ)) :
    IsParallelBlockReconstructible kI lam r (multSubgroupExtendedCauchy γ x0 m r) := by
  have hr1 : 2 ≤ r - 1 := by omega
  have hγ' : IsPrimitiveRoot γ ((r - 1) - 1) := by simpa [Nat.sub_sub] using hγ
  have hdisj' : ∀ i (j : Fin ((r - 1) - 1)), multSubgroupNodes γ x0 m i ≠ γ ^ (j : ℕ) :=
    fun i j ↦ hdisj i ⟨j.1, by omega⟩
  have hZero := isParallelBlockReconstructible_multSubgroupZeroCauchy hlam hr1 hγ' hm0 hx hx0 hdisj'
  have hxy : ∀ i j, multSubgroupNodes γ x0 m i ≠ multSubgroupZeroCols γ (r - 1) j := fun i j ↦ by
    rw [multSubgroupZeroCols_def]; split_ifs with hj
    · exact hdisj' i ⟨j.1, hj⟩
    · exact hx0 i
  exact isParallelBlockReconstructible_extendedCauchySub_submatrix hx
    (injective_multSubgroupZeroCols hr1 hγ') hxy hZero

end MultSubgroupMatrices

section MultSubgroupCodes

variable {F : Type*} [Field F] [DecidableEq F] {kI lam r rF : ℕ}

/-- **Per-symbol access-optimality of the multiplicative subgroup Cauchy construction** for
`1 ≤ kI`, `1 ≤ r`, `2 ≤ lam`, and `rF ≤ min kI r`. -/
theorem isPerSymbolAccessOptimal_multSubgroupCauchy {γ : F} {x0 : Fin kI → F} {m : Fin lam → ℕ}
    (hkI : 1 ≤ kI) (hr : 1 ≤ r) (hlam : 2 ≤ lam) (hrF : rF ≤ min kI r)
    (hγ : IsPrimitiveRoot γ r) (hm0 : m ⟨0, by omega⟩ = 0)
    (hx : Function.Injective (multSubgroupNodes γ x0 m))
    (hdisj : ∀ i (j : Fin r), multSubgroupNodes γ x0 m i ≠ γ ^ (j : ℕ)) :
    (parallelBlockConvertibleCode (le_trans hrF (min_le_right kI r))
      (isParallelBlockReconstructible_multSubgroupCauchy (by omega) hr hγ hm0 hx
        hdisj)).IsPerSymbolAccessOptimal :=
  isPerSymbolAccessOptimal_parallelBlockConvertibleCode hkI hlam hrF _

/-- **Per-symbol access-optimality of the zero-adjoined multiplicative subgroup construction** for
`1 ≤ kI`, `2 ≤ r`, `2 ≤ lam`, and `rF ≤ min kI r`. -/
theorem isPerSymbolAccessOptimal_multSubgroupZeroCauchy {γ : F} {x0 : Fin kI → F}
    {m : Fin lam → ℕ} (hkI : 1 ≤ kI) (hr : 2 ≤ r) (hlam : 2 ≤ lam) (hrF : rF ≤ min kI r)
    (hγ : IsPrimitiveRoot γ (r - 1)) (hm0 : m ⟨0, by omega⟩ = 0)
    (hx : Function.Injective (multSubgroupNodes γ x0 m))
    (hx0 : ∀ i, multSubgroupNodes γ x0 m i ≠ 0)
    (hdisj : ∀ i (j : Fin (r - 1)), multSubgroupNodes γ x0 m i ≠ γ ^ (j : ℕ)) :
    (parallelBlockConvertibleCode (le_trans hrF (min_le_right kI r))
      (isParallelBlockReconstructible_multSubgroupZeroCauchy (by omega) hr hγ hm0 hx hx0
        hdisj)).IsPerSymbolAccessOptimal :=
  isPerSymbolAccessOptimal_parallelBlockConvertibleCode hkI hlam hrF _

/-- **Per-symbol access-optimality of the extended multiplicative subgroup construction** for
`1 ≤ kI`, `3 ≤ r`, `2 ≤ lam`, and `rF ≤ min kI r`. -/
theorem isPerSymbolAccessOptimal_multSubgroupExtendedCauchy {γ : F} {x0 : Fin kI → F}
    {m : Fin lam → ℕ} (hkI : 1 ≤ kI) (hr : 3 ≤ r) (hlam : 2 ≤ lam) (hrF : rF ≤ min kI r)
    (hγ : IsPrimitiveRoot γ (r - 2)) (hm0 : m ⟨0, by omega⟩ = 0)
    (hx : Function.Injective (multSubgroupNodes γ x0 m))
    (hx0 : ∀ i, multSubgroupNodes γ x0 m i ≠ 0)
    (hdisj : ∀ i (j : Fin (r - 2)), multSubgroupNodes γ x0 m i ≠ γ ^ (j : ℕ)) :
    (parallelBlockConvertibleCode (le_trans hrF (min_le_right kI r))
      (isParallelBlockReconstructible_multSubgroupExtendedCauchy (by omega) hr hγ hm0 hx hx0
        hdisj)).IsPerSymbolAccessOptimal :=
  isPerSymbolAccessOptimal_parallelBlockConvertibleCode hkI hlam hrF _

end MultSubgroupCodes

/-! ### 3. Explicit primitive-element coset constructors and finite-field existence -/

private lemma units_pow_eq_iff_of_lt_orderOf {F : Type*} [Field F] {α : Fˣ} {a b : ℕ}
    (ha : a < orderOf α) (hb : b < orderOf α) (heq : (α : F) ^ a = (α : F) ^ b) :
    a = b := by
  suffices ∀ {u v : ℕ}, u ≤ v → v < orderOf α → α ^ u = α ^ v → u = v by
    have hu : α ^ a = α ^ b := Units.ext (by simpa using heq)
    rcases le_total a b with hab | hba
    · exact this hab hb hu
    · exact (this hba ha hu.symm).symm
  intro u v huv hv huv_eq
  have hsub : α ^ (v - u) = 1 := mul_left_cancel (a := α ^ u)
    (by rw [← pow_add, Nat.add_sub_of_le huv, mul_one, huv_eq])
  have hzero : v - u = 0 :=
    Nat.eq_zero_of_dvd_of_lt (orderOf_dvd_iff_pow_eq_one.mpr hsub) (by omega)
  omega

section FiniteFieldMultCoset

variable {F : Type*} [Field F] [Fintype F]

private lemma orderOf_generator_units {α : Fˣ} (hα : ∀ u : Fˣ, u ∈ Subgroup.zpowers α) :
    orderOf α = Fintype.card F - 1 := by
  classical
  rw [orderOf_eq_card_of_forall_mem_zpowers hα, Nat.card_eq_fintype_card, Fintype.card_units]

private lemma coset_nodes_props {α : Fˣ} (hα : ∀ u : Fˣ, u ∈ Subgroup.zpowers α)
    {kI lam s : ℕ} (hs : 1 ≤ s) (hlam_le : lam ≤ s) (hdvd : s ∣ Fintype.card F - 1)
    (hq : (kI + 1) * s + 1 ≤ Fintype.card F) :
    let ν := (Fintype.card F - 1) / s
    let γ := (α : F) ^ ν
    let x0 : Fin kI → F := fun t ↦ (α : F) ^ (t.1 + 1)
    let m : Fin lam → ℕ := fun ℓ ↦ ℓ.1
    IsPrimitiveRoot γ s ∧ Function.Injective (multSubgroupNodes γ x0 m) ∧
      (∀ i, multSubgroupNodes γ x0 m i ≠ 0) ∧
      (∀ i (j : Fin s), multSubgroupNodes γ x0 m i ≠ γ ^ (j : ℕ)) := by
  intro ν γ x0 m
  have hmul : s * ν = Fintype.card F - 1 := Nat.mul_div_cancel' hdvd
  have hmul' : ν * s = Fintype.card F - 1 := by rw [Nat.mul_comm, hmul]
  have hkI_lt : kI + 1 ≤ ν := Nat.le_of_mul_le_mul_right (by omega : (kI + 1) * s ≤ ν * s) hs
  have hν_pos : 0 < ν := by omega
  have hord : orderOf α = Fintype.card F - 1 := orderOf_generator_units hα
  have hγ : IsPrimitiveRoot γ s := by
    rw [IsPrimitiveRoot.iff_def]
    refine ⟨?_, fun d hd ↦ ?_⟩
    · change ((α : F) ^ ν) ^ s = 1
      rw [← pow_mul, hmul', ← hord, ← Units.val_pow_eq_pow_val, pow_orderOf_eq_one, Units.val_one]
    · have hu : α ^ (ν * d) = 1 := Units.ext
        (by rw [Units.val_pow_eq_pow_val, Units.val_one, pow_mul]; exact hd)
      have hdvd_ord : ν * s ∣ ν * d := by rwa [hmul', ← hord, orderOf_dvd_iff_pow_eq_one]
      exact (mul_dvd_mul_iff_left hν_pos.ne').mp hdvd_ord
  have heval : ∀ (ℓ : Fin lam) (t : Fin kI),
      multSubgroupNodes γ x0 m (finProdFinEquiv (ℓ, t)) = (α : F) ^ (ℓ.1 * ν + (t.1 + 1)) := by
    intro ℓ t; rw [multSubgroupNodes_finProdFinEquiv]
    change ((α : F) ^ ν) ^ ℓ.1 * (α : F) ^ (t.1 + 1) = _
    rw [← pow_mul, Nat.mul_comm ν ℓ.1, ← pow_add]
  have hexp_lt : ∀ (ℓ : Fin lam) (t : Fin kI), ℓ.1 * ν + (t.1 + 1) < orderOf α := fun ℓ t ↦ by
    rw [hord, ← hmul']
    calc ℓ.1 * ν + (t.1 + 1) < ℓ.1 * ν + ν := Nat.add_lt_add_left (by omega) _
      _ = (ℓ.1 + 1) * ν := (Nat.succ_mul ℓ.1 ν).symm
      _ ≤ s * ν := Nat.mul_le_mul_right ν (by omega)
      _ = ν * s := Nat.mul_comm s ν
  have hx : Function.Injective (multSubgroupNodes γ x0 m) := by
    intro i₁ i₂ h
    obtain ⟨⟨ℓ₁, t₁⟩, rfl⟩ := finProdFinEquiv.surjective i₁
    obtain ⟨⟨ℓ₂, t₂⟩, rfl⟩ := finProdFinEquiv.surjective i₂
    rw [heval, heval] at h
    have hexp := units_pow_eq_iff_of_lt_orderOf (hexp_lt ℓ₁ t₁) (hexp_lt ℓ₂ t₂) h
    have ht1 : t₁.1 + 1 < ν := by omega
    have ht2 : t₂.1 + 1 < ν := by omega
    have hdiv : ((t₁.1 + 1) + ℓ₁.1 * ν) / ν = ((t₂.1 + 1) + ℓ₂.1 * ν) / ν := by
      simpa [Nat.add_comm] using congrArg (· / ν) hexp
    rw [Nat.add_mul_div_right _ _ hν_pos, Nat.add_mul_div_right _ _ hν_pos,
      Nat.div_eq_of_lt ht1, Nat.div_eq_of_lt ht2, Nat.zero_add, Nat.zero_add] at hdiv
    have ht_eq : t₁.1 = t₂.1 := by rw [hdiv] at hexp; omega
    exact congrArg finProdFinEquiv (Prod.ext (Fin.ext hdiv) (Fin.ext ht_eq))
  have hx0 : ∀ i, multSubgroupNodes γ x0 m i ≠ 0 := fun i ↦ by
    obtain ⟨⟨ℓ, t⟩, rfl⟩ := finProdFinEquiv.surjective i
    rw [heval]; exact pow_ne_zero _ (Units.ne_zero α)
  have hdisj : ∀ i (j : Fin s), multSubgroupNodes γ x0 m i ≠ γ ^ (j : ℕ) := fun i j h ↦ by
    obtain ⟨⟨ℓ, t⟩, rfl⟩ := finProdFinEquiv.surjective i
    have hj_lt : (j : ℕ) * ν < orderOf α := by
      rw [hord, ← hmul]; exact Nat.mul_lt_mul_of_pos_right j.2 hν_pos
    have hγj : γ ^ (j : ℕ) = (α : F) ^ ((j : ℕ) * ν) := by
      change ((α : F) ^ ν) ^ (j : ℕ) = _; rw [← pow_mul, Nat.mul_comm]
    rw [heval, hγj] at h
    have hexp := units_pow_eq_iff_of_lt_orderOf (hexp_lt ℓ t) hj_lt h
    have ht_lt : t.1 + 1 < ν := by omega
    have hmod : ((t.1 + 1) + ℓ.1 * ν) % ν = ((j : ℕ) * ν) % ν := by
      simpa [Nat.add_comm] using congrArg (· % ν) hexp
    rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt ht_lt, Nat.mul_mod_left] at hmod
    omega
  exact ⟨hγ, hx, hx0, hdisj⟩

/-- Explicit **primitive-element coset Cauchy matrix** over a finite field `F` given `α : Fˣ`,
setting `γ = α ^ ((Fintype.card F - 1) / r)`, `x0 t = α ^ (t + 1)`, and `m ℓ = ℓ`. -/
def cosetMultSubgroupCauchy (α : Fˣ) (kI lam r : ℕ) : Matrix (Fin (lam * kI)) (Fin r) F :=
  multSubgroupCauchy ((α : F) ^ ((Fintype.card F - 1) / r))
    (fun t : Fin kI ↦ (α : F) ^ (t.1 + 1)) (fun ℓ : Fin lam ↦ ℓ.1) r

/-- Definitional unfolding of `cosetMultSubgroupCauchy`. -/
theorem cosetMultSubgroupCauchy_def (α : Fˣ) (kI lam r : ℕ) :
    cosetMultSubgroupCauchy α kI lam r =
      multSubgroupCauchy ((α : F) ^ ((Fintype.card F - 1) / r))
        (fun t : Fin kI ↦ (α : F) ^ (t.1 + 1)) (fun ℓ : Fin lam ↦ ℓ.1) r := by rfl

@[simp, grind =]
theorem cosetMultSubgroupCauchy_apply (α : Fˣ) (kI lam r : ℕ) (i : Fin (lam * kI)) (j : Fin r) :
    cosetMultSubgroupCauchy α kI lam r i j =
      (multSubgroupNodes ((α : F) ^ ((Fintype.card F - 1) / r))
        (fun t : Fin kI ↦ (α : F) ^ (t.1 + 1)) (fun ℓ : Fin lam ↦ ℓ.1) i -
        ((α : F) ^ ((Fintype.card F - 1) / r)) ^ (j : ℕ))⁻¹ := by
  rw [cosetMultSubgroupCauchy_def, multSubgroupCauchy_apply]

/-- Explicit **parallel-block-reconstructibility of `cosetMultSubgroupCauchy`** for a multiplicative
generator `α : Fˣ` of `Fˣ` when `1 ≤ lam`, `1 ≤ r`, `lam ≤ r`, `r ∣ Fintype.card F - 1`, and
`(kI + 1) * r + 1 ≤ Fintype.card F`. -/
theorem isParallelBlockReconstructible_cosetMultSubgroupCauchy {α : Fˣ}
    (hα : ∀ u : Fˣ, u ∈ Subgroup.zpowers α) {kI lam r : ℕ}
    (hlam : 1 ≤ lam) (hr : 1 ≤ r) (hlam_le : lam ≤ r) (hdvd : r ∣ Fintype.card F - 1)
    (hq : (kI + 1) * r + 1 ≤ Fintype.card F) :
    IsParallelBlockReconstructible kI lam r (cosetMultSubgroupCauchy α kI lam r) := by
  obtain ⟨hγ, hx, _, hdisj⟩ := coset_nodes_props hα hr hlam_le hdvd hq
  exact isParallelBlockReconstructible_multSubgroupCauchy hlam hr hγ rfl hx hdisj

/-- **Unconditional finite-field existence of a parallel-block-reconstructible multiplicative
subgroup Cauchy matrix** when `1 ≤ lam`, `1 ≤ r`, `lam ≤ r`, `r ∣ Fintype.card F - 1`, and
`(kI + 1) * r + 1 ≤ Fintype.card F`. -/
theorem exists_multSubgroupCauchy_isParallelBlockReconstructible
    {kI lam r : ℕ} (hlam : 1 ≤ lam) (hr : 1 ≤ r) (hlam_le : lam ≤ r)
    (hdvd : r ∣ Fintype.card F - 1) (hq : (kI + 1) * r + 1 ≤ Fintype.card F) :
    ∃ (γ : F) (x0 : Fin kI → F) (m : Fin lam → ℕ),
      IsParallelBlockReconstructible kI lam r (multSubgroupCauchy γ x0 m r) := by
  obtain ⟨α, hα⟩ := IsCyclic.exists_generator (α := Fˣ)
  exact ⟨_, _, _, isParallelBlockReconstructible_cosetMultSubgroupCauchy hα hlam hr hlam_le hdvd hq⟩

/-- **Unconditional finite-field existence of a zero-adjoined multiplicative subgroup Cauchy
matrix** when `1 ≤ lam`, `2 ≤ r`, `lam ≤ r - 1`, `(r - 1) ∣ Fintype.card F - 1`, and
`(kI + 1) * (r - 1) + 1 ≤ Fintype.card F`. -/
theorem exists_multSubgroupZeroCauchy_isParallelBlockReconstructible
    {kI lam r : ℕ} (hlam : 1 ≤ lam) (hr : 2 ≤ r) (hlam_le : lam ≤ r - 1)
    (hdvd : (r - 1) ∣ Fintype.card F - 1) (hq : (kI + 1) * (r - 1) + 1 ≤ Fintype.card F) :
    ∃ (γ : F) (x0 : Fin kI → F) (m : Fin lam → ℕ),
      IsParallelBlockReconstructible kI lam r (multSubgroupZeroCauchy γ x0 m r) := by
  obtain ⟨α, hα⟩ := IsCyclic.exists_generator (α := Fˣ)
  obtain ⟨hγ, hx, hx0, hdisj⟩ := coset_nodes_props hα (by omega : 1 ≤ r - 1) hlam_le hdvd hq
  exact ⟨_, _, _, isParallelBlockReconstructible_multSubgroupZeroCauchy hlam hr hγ rfl hx hx0 hdisj⟩

/-- **Unconditional finite-field existence of an extended multiplicative subgroup Cauchy matrix**
when `1 ≤ lam`, `3 ≤ r`, `lam ≤ r - 2`, `(r - 2) ∣ Fintype.card F - 1`, and
`(kI + 1) * (r - 2) + 1 ≤ Fintype.card F`. -/
theorem exists_multSubgroupExtendedCauchy_isParallelBlockReconstructible
    {kI lam r : ℕ} (hlam : 1 ≤ lam) (hr : 3 ≤ r) (hlam_le : lam ≤ r - 2)
    (hdvd : (r - 2) ∣ Fintype.card F - 1) (hq : (kI + 1) * (r - 2) + 1 ≤ Fintype.card F) :
    ∃ (γ : F) (x0 : Fin kI → F) (m : Fin lam → ℕ),
      IsParallelBlockReconstructible kI lam r (multSubgroupExtendedCauchy γ x0 m r) := by
  obtain ⟨α, hα⟩ := IsCyclic.exists_generator (α := Fˣ)
  obtain ⟨hγ, hx, hx0, hdisj⟩ := coset_nodes_props hα (by omega : 1 ≤ r - 2) hlam_le hdvd hq
  exact ⟨_, _, _,
    isParallelBlockReconstructible_multSubgroupExtendedCauchy hlam hr hγ rfl hx hx0 hdisj⟩

end FiniteFieldMultCoset

section FiniteFieldMultExistence

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] {kI r rF lam : ℕ}

/-- **Finite-field existence of per-symbol access-optimal MDS convertible codes via multiplicative
subgroups**: when `1 ≤ kI`, `1 ≤ r`, `2 ≤ lam`, `lam ≤ r`, `rF ≤ min kI r`,
`r ∣ Fintype.card F - 1`, and `(kI + 1) * r + 1 ≤ Fintype.card F`. -/
theorem exists_isPerSymbolAccessOptimal_of_dvd_card_sub_one
    (hkI : 1 ≤ kI) (hr : 1 ≤ r) (hlam : 2 ≤ lam) (hlam_le : lam ≤ r)
    (hrF : rF ≤ min kI r) (hdvd : r ∣ Fintype.card F - 1)
    (hq : (kI + 1) * r + 1 ≤ Fintype.card F) :
    ∃ C : ConvertibleCode F kI r rF lam, C.IsPerSymbolAccessOptimal := by
  obtain ⟨_, _, _, hP⟩ :=
    exists_multSubgroupCauchy_isParallelBlockReconstructible (kI := kI) (by omega) hr
      hlam_le hdvd hq
  exact ⟨_, isPerSymbolAccessOptimal_parallelBlockConvertibleCode hkI hlam hrF hP⟩

/-- **Finite-field existence of per-symbol access-optimal MDS convertible codes via the
zero-adjoined multiplicative subgroup construction**: when `1 ≤ kI`, `2 ≤ r`, `2 ≤ lam`,
`lam ≤ r - 1`, `rF ≤ min kI r`, `(r - 1) ∣ Fintype.card F - 1`, and
`(kI + 1) * (r - 1) + 1 ≤ Fintype.card F`. -/
theorem exists_isPerSymbolAccessOptimal_of_sub_one_dvd_card_sub_one
    (hkI : 1 ≤ kI) (hr : 2 ≤ r) (hlam : 2 ≤ lam) (hlam_le : lam ≤ r - 1)
    (hrF : rF ≤ min kI r) (hdvd : (r - 1) ∣ Fintype.card F - 1)
    (hq : (kI + 1) * (r - 1) + 1 ≤ Fintype.card F) :
    ∃ C : ConvertibleCode F kI r rF lam, C.IsPerSymbolAccessOptimal := by
  obtain ⟨_, _, _, hP⟩ :=
    exists_multSubgroupZeroCauchy_isParallelBlockReconstructible (kI := kI) (by omega) hr
      hlam_le hdvd hq
  exact ⟨_, isPerSymbolAccessOptimal_parallelBlockConvertibleCode hkI hlam hrF hP⟩

/-- **Finite-field existence of per-symbol access-optimal MDS convertible codes via the extended
multiplicative subgroup construction**: when `1 ≤ kI`, `3 ≤ r`, `2 ≤ lam`, `lam ≤ r - 2`,
`rF ≤ min kI r`, `(r - 2) ∣ Fintype.card F - 1`, and `(kI + 1) * (r - 2) + 1 ≤ Fintype.card F`. -/
theorem exists_isPerSymbolAccessOptimal_of_sub_two_dvd_card_sub_one
    (hkI : 1 ≤ kI) (hr : 3 ≤ r) (hlam : 2 ≤ lam) (hlam_le : lam ≤ r - 2)
    (hrF : rF ≤ min kI r) (hdvd : (r - 2) ∣ Fintype.card F - 1)
    (hq : (kI + 1) * (r - 2) + 1 ≤ Fintype.card F) :
    ∃ C : ConvertibleCode F kI r rF lam, C.IsPerSymbolAccessOptimal := by
  obtain ⟨_, _, _, hP⟩ :=
    exists_multSubgroupExtendedCauchy_isParallelBlockReconstructible (kI := kI) (by omega)
      hr hlam_le hdvd hq
  exact ⟨_, isPerSymbolAccessOptimal_parallelBlockConvertibleCode hkI hlam hrF hP⟩

end FiniteFieldMultExistence

/-! ### 4. Conditional field-size optimality under Segre's MDS Conjecture and `ZMod 13` witness -/

/-- **Conditional field-size lower bound at final length `q + 1` under `Coding.MDSConjecture`**: if
Segre's MDS Conjecture holds, `3 < r`, `2 ≤ kI`, and `lam * kI + r = q + 1`, then any finite field
`F'` admitting an MDS convertible code `ConvertibleCode F' kI r r lam` satisfies
`q ≤ Fintype.card F'`. -/
theorem card_le_of_mdsConjecture_of_isMDSConvertible (hMDS : MDSConjecture)
    {kI r lam q : ℕ} (hr : 3 < r) (hkI : 2 ≤ kI) (hnF : lam * kI + r = q + 1)
    {F' : Type*} [Field F'] [Fintype F'] [DecidableEq F']
    {C' : ConvertibleCode F' kI r r lam} (hC' : C'.IsMDSConvertible) :
    q ≤ Fintype.card F' := by
  have hkF_ge : 4 ≤ lam * kI := Nat.mul_le_mul hC'.two_le_lam hkI
  have hcard_ι : Fintype.card ((Fin lam × Fin kI) ⊕ Fin r) = lam * kI + r := by simp
  have hfor := (mdsConjectureFor_iff_fintype F' ((Fin lam × Fin kI) ⊕ Fin r) (lam * kI)).mp
    (hMDS.mdsConjectureFor F' _ (lam * kI))
  have hor := hfor (by omega) (by rw [hcard_ι]; omega)
    ⟨C'.finalCode, hC'.finrank_finalCode, hC'.isMDS_finalCode⟩
  rw [hcard_ι, hnF] at hor
  rcases hor with hle | ⟨_, hk3, _⟩
  · omega
  · rcases hk3 with hk_eq | hn_eq <;> omega

/-- **Conditional field-size optimality of the extended multiplicative subgroup construction**:
assuming `Coding.MDSConjecture`, when `3 < r`, `(r - 2) ∣ Fintype.card F - 1`, `lam = r - 2`,
`kI = (Fintype.card F - 1) / (r - 2) - 1`, and `r ≤ kI`, there exists a per-symbol access-optimal
`ConvertibleCode F kI r r lam`, and every finite field `F'` admitting an MDS convertible code with
parameters `(kI, r, r, lam)` satisfies `Fintype.card F ≤ Fintype.card F'`. -/
theorem exists_isPerSymbolAccessOptimal_and_card_le_of_sub_two_dvd_card_sub_one
    (hMDS : MDSConjecture) {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {kI r lam : ℕ} (hr : 3 < r) (hdvd : (r - 2) ∣ Fintype.card F - 1)
    (hlam : lam = r - 2) (hkI : kI = (Fintype.card F - 1) / (r - 2) - 1) (hrk : r ≤ kI) :
    (∃ C : ConvertibleCode F kI r r lam, C.IsPerSymbolAccessOptimal) ∧
      ∀ (F' : Type*) [Field F'] [Fintype F'] [DecidableEq F'],
        (∃ C' : ConvertibleCode F' kI r r lam, C'.IsMDSConvertible) →
        Fintype.card F ≤ Fintype.card F' := by
  subst hlam
  set ν := (Fintype.card F - 1) / (r - 2)
  have hmul : (r - 2) * ν = Fintype.card F - 1 := Nat.mul_div_cancel' hdvd
  have hν_ge : 5 ≤ ν := by omega
  have hq_pos : 1 ≤ Fintype.card F := by
    have hprod : 10 ≤ (r - 2) * ν := Nat.mul_le_mul (by omega : 2 ≤ r - 2) hν_ge
    omega
  have hkI1 : ν = kI + 1 := by omega
  have hq_req : (kI + 1) * (r - 2) + 1 ≤ Fintype.card F := by
    rw [← hkI1, Nat.mul_comm, hmul]; omega
  have hnF : (r - 2) * kI + r = Fintype.card F + 1 := by
    rw [hkI1, Nat.mul_add, Nat.mul_one] at hmul; omega
  exact ⟨exists_isPerSymbolAccessOptimal_of_sub_two_dvd_card_sub_one (by omega) (by omega)
    (by omega) le_rfl (le_min hrk le_rfl) hdvd hq_req, fun F' _ _ _ ⟨_, hC'⟩ ↦
    card_le_of_mdsConjecture_of_isMDSConvertible hMDS hr (by omega) hnF hC'⟩

section ZModThirteenExample

/-- Local primality fact for `13`, synthesizing `Field (ZMod 13)` locally without global export. -/
local instance instFactPrimeThirteen : Fact (Nat.Prime 13) := ⟨by decide⟩

/-- The concrete `10 × 4` extended multiplicative-subgroup Cauchy parity matrix over `ZMod 13` with
`k^I = 5`, `r = 4`, `λ = 2`, `γ = 12`, `Y = {1, 12, 0}` + all-ones column, and
`X^(1) = ![2, 4, 8, 3, 6]`. -/
def zmodThirteenParityMatrix : Matrix (Fin (2 * 5)) (Fin 4) (ZMod 13) :=
  multSubgroupExtendedCauchy 12 ![2, 4, 8, 3, 6] ![0, 1] 4

/-- Definitional unfolding of `zmodThirteenParityMatrix`. -/
theorem zmodThirteenParityMatrix_def :
    zmodThirteenParityMatrix =
      multSubgroupExtendedCauchy (12 : ZMod 13) ![2, 4, 8, 3, 6] ![0, 1] 4 := by rfl

/-- Explicit evaluation of the `10` row nodes over `ZMod 13` to
`![2, 4, 8, 3, 6, 11, 9, 5, 10, 7]`. -/
theorem zmodThirteenNodes_eq :
    multSubgroupNodes (12 : ZMod 13) ![2, 4, 8, 3, 6] ![0, 1] =
      ![2, 4, 8, 3, 6, 11, 9, 5, 10, 7] := by
  ext i; fin_cases i <;> decide

/-- The concrete `10 × 4` parity matrix `zmodThirteenParityMatrix` over `ZMod 13` is
`(5, 10, 4)`-parallel-block-reconstructible. -/
theorem isParallelBlockReconstructible_zmodThirteenParityMatrix :
    IsParallelBlockReconstructible 5 2 4 zmodThirteenParityMatrix := by
  rw [zmodThirteenParityMatrix_def]
  have hγ : IsPrimitiveRoot (12 : ZMod 13) (4 - 2) := by
    refine IsPrimitiveRoot.mk_of_lt 12 (by omega) (by decide) fun l hl1 hl2 ↦ ?_
    obtain rfl : l = 1 := by omega
    decide
  have hx : Function.Injective
      (multSubgroupNodes (12 : ZMod 13) ![2, 4, 8, 3, 6] ![0, 1]) := by
    rw [zmodThirteenNodes_eq]; decide
  have hx0 : ∀ i, multSubgroupNodes (12 : ZMod 13) ![2, 4, 8, 3, 6] ![0, 1] i ≠ 0 := by
    rw [zmodThirteenNodes_eq]; decide
  have hdisj : ∀ i (j : Fin (4 - 2)),
      multSubgroupNodes (12 : ZMod 13) ![2, 4, 8, 3, 6] ![0, 1] i ≠
        (12 : ZMod 13) ^ (j : ℕ) := by
    rw [zmodThirteenNodes_eq]; decide
  exact isParallelBlockReconstructible_multSubgroupExtendedCauchy (by omega) (by omega)
    hγ rfl hx hx0 hdisj

/-- The concrete `(9, 5; 14, 10, λ = 2)` convertible code over `ZMod 13`. -/
def zmodThirteenConvertibleCode : ConvertibleCode (ZMod 13) 5 4 4 2 :=
  parallelBlockConvertibleCode le_rfl isParallelBlockReconstructible_zmodThirteenParityMatrix

/-- Definitional unfolding of `zmodThirteenConvertibleCode`. -/
theorem zmodThirteenConvertibleCode_def :
    zmodThirteenConvertibleCode =
      parallelBlockConvertibleCode le_rfl
        isParallelBlockReconstructible_zmodThirteenParityMatrix := by rfl

/-- The `(9, 5; 14, 10)` convertible code `zmodThirteenConvertibleCode` over `ZMod 13` is
per-symbol access-optimal with total access cost `12`. -/
theorem isPerSymbolAccessOptimal_zmodThirteenConvertibleCode :
    zmodThirteenConvertibleCode.IsPerSymbolAccessOptimal ∧
      zmodThirteenConvertibleCode.accessCost = 12 := by
  have hopt : zmodThirteenConvertibleCode.IsPerSymbolAccessOptimal :=
    isPerSymbolAccessOptimal_parallelBlockConvertibleCode_self (by omega) (by omega) (by omega)
      isParallelBlockReconstructible_zmodThirteenParityMatrix
  exact ⟨hopt, by rw [hopt.isAccessOptimal.accessCost_eq, optimalAccessCost_of_le (by omega)]⟩

end ZModThirteenExample

/-! ### 5. Additive subgroup Cauchy construction and extended variant (Section III.B) -/

section AddSubgroupNodes

variable {F : Type*} [Add F] {kI lam r : ℕ}

/-- Additive coset row-node map `Fin (lam * kI) → F` assigning `y (m ℓ) + x0 t` to the `t`-th row
of the `ℓ`-th `kI`-row block. -/
def addSubgroupNodes (y : Fin r → F) (x0 : Fin kI → F) (m : Fin lam → Fin r)
    (i : Fin (lam * kI)) : F :=
  let p := finProdFinEquiv.symm i
  y (m p.1) + x0 p.2

/-- Definitional unfolding of `addSubgroupNodes`. -/
theorem addSubgroupNodes_def (y : Fin r → F) (x0 : Fin kI → F) (m : Fin lam → Fin r)
    (i : Fin (lam * kI)) :
    addSubgroupNodes y x0 m i =
      y (m (finProdFinEquiv.symm i).1) + x0 (finProdFinEquiv.symm i).2 := by rfl

@[simp, grind =]
theorem addSubgroupNodes_finProdFinEquiv (y : Fin r → F) (x0 : Fin kI → F) (m : Fin lam → Fin r)
    (p : Fin lam × Fin kI) :
    addSubgroupNodes y x0 m (finProdFinEquiv p) = y (m p.1) + x0 p.2 := by
  simp [addSubgroupNodes]

@[simp, grind =]
theorem addSubgroupNodes_rowBlock_index (y : Fin r → F) (x0 : Fin kI → F) (m : Fin lam → Fin r)
    (ℓ : Fin lam) (t : Fin kI) :
    addSubgroupNodes y x0 m ⟨ℓ.1 * kI + t.1, rowBlock_index_lt ℓ t⟩ = y (m ℓ) + x0 t := by
  rw [rowBlock_finProdFinEquiv_eq, addSubgroupNodes_finProdFinEquiv]

end AddSubgroupNodes

section AddSubgroupMatrices

variable {F : Type*} [Field F] {kI lam r : ℕ}

/-- The **additive subgroup Cauchy matrix** `addSubgroupCauchy y x0 m` of dimensions
`(lam * kI) × r`, with row nodes `addSubgroupNodes y x0 m` and column nodes `y : Fin r → F`. -/
def addSubgroupCauchy (y : Fin r → F) (x0 : Fin kI → F) (m : Fin lam → Fin r) :
    Matrix (Fin (lam * kI)) (Fin r) F :=
  Matrix.rectCauchySub (addSubgroupNodes y x0 m) y

/-- Definitional unfolding of `addSubgroupCauchy`. -/
theorem addSubgroupCauchy_def (y : Fin r → F) (x0 : Fin kI → F) (m : Fin lam → Fin r) :
    addSubgroupCauchy y x0 m = Matrix.rectCauchySub (addSubgroupNodes y x0 m) y := by rfl

@[simp, grind =]
theorem addSubgroupCauchy_apply (y : Fin r → F) (x0 : Fin kI → F) (m : Fin lam → Fin r)
    (i : Fin (lam * kI)) (j : Fin r) :
    addSubgroupCauchy y x0 m i j = (addSubgroupNodes y x0 m i - y j)⁻¹ := by
  rw [addSubgroupCauchy_def, Matrix.rectCauchySub_apply]

/-- **Parallel-block-reconstructibility of the additive subgroup Cauchy matrix**: if `1 ≤ lam`,
`Y : AddSubgroup F` is enumerated injectively by `y : Fin r → F` (`Set.range y = (Y : Set F)`),
`y (m ⟨0, hlam⟩) = 0`, and `addSubgroupNodes y x0 m` is injective and disjoint from `y`, then
`addSubgroupCauchy y x0 m` is `(kI, lam * kI, r)`-parallel-block-reconstructible. -/
theorem isParallelBlockReconstructible_addSubgroupCauchy (Y : AddSubgroup F) {y : Fin r → F}
    {x0 : Fin kI → F} {m : Fin lam → Fin r} (hlam : 1 ≤ lam) (hy : Function.Injective y)
    (hyY : Set.range y = (Y : Set F)) (hm0 : y (m ⟨0, hlam⟩) = 0)
    (hx : Function.Injective (addSubgroupNodes y x0 m))
    (hdisj : ∀ i j, addSubgroupNodes y x0 m i ≠ y j) :
    IsParallelBlockReconstructible kI lam r (addSubgroupCauchy y x0 m) := by
  refine isParallelBlockReconstructible_of_forall_entry hlam
    (Matrix.isSuperregular_rectCauchySub hx hy hdisj) fun ℓ j ↦ ?_
  have hj_mem : y j ∈ Y := SetLike.mem_coe.mp (hyY ▸ Set.mem_range_self j)
  have hm_mem : y (m ℓ) ∈ Y := SetLike.mem_coe.mp (hyY ▸ Set.mem_range_self (m ℓ))
  obtain ⟨j', hj'⟩ : y j - y (m ℓ) ∈ Set.range y :=
    hyY.symm ▸ SetLike.mem_coe.mpr (Y.sub_mem hj_mem hm_mem)
  refine ⟨j', 1, fun t ↦ ?_⟩
  rw [rowBlock_apply, rowBlock_apply, addSubgroupCauchy_apply, addSubgroupCauchy_apply,
    addSubgroupNodes_rowBlock_index, addSubgroupNodes_rowBlock_index, hm0, zero_add, one_mul, hj']
  congr 1; ring

/-- The **extended additive subgroup Cauchy matrix** `addSubgroupExtendedCauchy r y x0 m` of
dimensions `(lam * kI) × r`, appending the all-ones column via `Matrix.extendedCauchySub`. -/
def addSubgroupExtendedCauchy (r : ℕ) (y : Fin (r - 1) → F) (x0 : Fin kI → F)
    (m : Fin lam → Fin (r - 1)) : Matrix (Fin (lam * kI)) (Fin r) F :=
  (Matrix.extendedCauchySub (addSubgroupNodes y x0 m) y).submatrix id (extendedColMap r)

/-- Definitional unfolding of `addSubgroupExtendedCauchy`. -/
theorem addSubgroupExtendedCauchy_def (r : ℕ) (y : Fin (r - 1) → F) (x0 : Fin kI → F)
    (m : Fin lam → Fin (r - 1)) :
    addSubgroupExtendedCauchy r y x0 m =
      (Matrix.extendedCauchySub (addSubgroupNodes y x0 m) y).submatrix id (extendedColMap r) := by
  rfl

@[simp, grind =]
theorem addSubgroupExtendedCauchy_apply (r : ℕ) (y : Fin (r - 1) → F) (x0 : Fin kI → F)
    (m : Fin lam → Fin (r - 1)) (i : Fin (lam * kI)) (j : Fin r) :
    addSubgroupExtendedCauchy r y x0 m i j =
      Matrix.extendedCauchySub (addSubgroupNodes y x0 m) y i (extendedColMap r j) := by rfl

/-- **Parallel-block-reconstructibility of the extended additive subgroup Cauchy matrix**: if
`1 ≤ lam`, `Y : AddSubgroup F` is enumerated injectively by `y : Fin (r - 1) → F`,
`y (m ⟨0, hlam⟩) = 0`, and `addSubgroupNodes y x0 m` is injective and disjoint from `y`, then
`addSubgroupExtendedCauchy r y x0 m` is `(kI, lam * kI, r)`-parallel-block-reconstructible. -/
theorem isParallelBlockReconstructible_addSubgroupExtendedCauchy (Y : AddSubgroup F)
    {y : Fin (r - 1) → F} {x0 : Fin kI → F} {m : Fin lam → Fin (r - 1)}
    (hlam : 1 ≤ lam) (hy : Function.Injective y) (hyY : Set.range y = (Y : Set F))
    (hm0 : y (m ⟨0, hlam⟩) = 0) (hx : Function.Injective (addSubgroupNodes y x0 m))
    (hdisj : ∀ i j, addSubgroupNodes y x0 m i ≠ y j) :
    IsParallelBlockReconstructible kI lam r (addSubgroupExtendedCauchy r y x0 m) :=
  isParallelBlockReconstructible_extendedCauchySub_submatrix hx hy hdisj
    (isParallelBlockReconstructible_addSubgroupCauchy Y hlam hy hyY hm0 hx hdisj)

end AddSubgroupMatrices

section AddSubgroupCodes

variable {F : Type*} [Field F] [DecidableEq F] {kI lam r rF : ℕ}

/-- **Per-symbol access-optimality of the additive subgroup Cauchy construction** for `1 ≤ kI`,
`2 ≤ lam`, and `rF ≤ min kI r`. -/
theorem isPerSymbolAccessOptimal_addSubgroupCauchy (Y : AddSubgroup F) {y : Fin r → F}
    {x0 : Fin kI → F} {m : Fin lam → Fin r} (hkI : 1 ≤ kI) (hlam : 2 ≤ lam)
    (hrF : rF ≤ min kI r) (hy : Function.Injective y) (hyY : Set.range y = (Y : Set F))
    (hm0 : y (m ⟨0, by omega⟩) = 0)
    (hx : Function.Injective (addSubgroupNodes y x0 m))
    (hdisj : ∀ i j, addSubgroupNodes y x0 m i ≠ y j) :
    (parallelBlockConvertibleCode (le_trans hrF (min_le_right kI r))
      (isParallelBlockReconstructible_addSubgroupCauchy Y (by omega) hy hyY hm0 hx
        hdisj)).IsPerSymbolAccessOptimal :=
  isPerSymbolAccessOptimal_parallelBlockConvertibleCode hkI hlam hrF _

/-- **Per-symbol access-optimality of the extended additive subgroup construction** for `1 ≤ kI`,
`2 ≤ lam`, and `rF ≤ min kI r`. -/
theorem isPerSymbolAccessOptimal_addSubgroupExtendedCauchy (Y : AddSubgroup F)
    {y : Fin (r - 1) → F} {x0 : Fin kI → F} {m : Fin lam → Fin (r - 1)}
    (hkI : 1 ≤ kI) (hlam : 2 ≤ lam) (hrF : rF ≤ min kI r)
    (hy : Function.Injective y) (hyY : Set.range y = (Y : Set F))
    (hm0 : y (m ⟨0, by omega⟩) = 0)
    (hx : Function.Injective (addSubgroupNodes y x0 m))
    (hdisj : ∀ i j, addSubgroupNodes y x0 m i ≠ y j) :
    (parallelBlockConvertibleCode (le_trans hrF (min_le_right kI r))
      (isParallelBlockReconstructible_addSubgroupExtendedCauchy Y (by omega) hy hyY hm0
        hx hdisj)).IsPerSymbolAccessOptimal :=
  isPerSymbolAccessOptimal_parallelBlockConvertibleCode hkI hlam hrF _

end AddSubgroupCodes

/-! ### 6. Complementary `𝔽_p`-subspace splitting, additive cosets, and Remark 4 -/

section FiniteFieldSubspaceSplitting

variable {F : Type*} [Field F] [Fintype F]

/-- **Complementary `ZMod (ringChar F)`-subspace decomposition of a finite field**: whenever
`r ∣ Fintype.card F`, `F` splits into complementary `ZMod (ringChar F)`-subspaces `U` and `W`
(`IsCompl U W`) of cardinalities `Nat.card U = r = (ringChar F) ^ u` and
`Nat.card W = Fintype.card F / r = (ringChar F) ^ (d - u)`. -/
theorem exists_isCompl_zmod_submodule_of_dvd_card {r : ℕ} (hdvd : r ∣ Fintype.card F) :
    let _ : CharP F (ringChar F) := ringChar.of_eq rfl
    let _ : Algebra (ZMod (ringChar F)) F := ZMod.algebra F (ringChar F)
    ∃ (u d : ℕ) (U W : Submodule (ZMod (ringChar F)) F),
      u ≤ d ∧ Fintype.card F = (ringChar F) ^ d ∧ r = (ringChar F) ^ u ∧
      IsCompl U W ∧ Nat.card U = r ∧ Nat.card W = Fintype.card F / r := by
  classical
  let _ : CharP F (ringChar F) := ringChar.of_eq rfl
  let _ : Algebra (ZMod (ringChar F)) F := ZMod.algebra F (ringChar F)
  obtain ⟨p, _, d₀, hp, hcard⟩ := FiniteField.card' F
  have hp_eq : ringChar F = p := ringChar.eq F p
  have hp_prime : (ringChar F).Prime := hp_eq ▸ hp
  have _ : Fact (ringChar F).Prime := ⟨hp_prime⟩
  have hcard_rc : Fintype.card F = (ringChar F) ^ (d₀ : ℕ) := hp_eq ▸ hcard
  obtain ⟨u, hu_le_d₀, hr_pow⟩ := (Nat.dvd_prime_pow hp_prime).mp (hcard_rc ▸ hdvd)
  let b := Module.finBasis (ZMod (ringChar F)) F
  set d := Module.finrank (ZMod (ringChar F)) F
  have hcard_b : Fintype.card F = (ringChar F) ^ d := by
    simpa [ZMod.card] using Fintype.card_congr b.equivFun.toEquiv
  have hu : u ≤ d :=
    Nat.pow_right_injective hp_prime.two_le (hcard_b.symm.trans hcard_rc) ▸ hu_le_d₀
  let e : (Fin d → ZMod (ringChar F)) ≃ₗ[ZMod (ringChar F)] F := b.equivFun.symm
  let U₀ : Submodule (ZMod (ringChar F)) (Fin d → ZMod (ringChar F)) :=
    { carrier := {v | ∀ i : Fin d, u ≤ i.1 → v i = 0}
      add_mem' := fun hv₁ hv₂ i hi ↦ by simp [hv₁ i hi, hv₂ i hi]
      zero_mem' := fun _ _ ↦ rfl
      smul_mem' := fun _ _ hv i hi ↦ by simp [hv i hi] }
  let W₀ : Submodule (ZMod (ringChar F)) (Fin d → ZMod (ringChar F)) :=
    { carrier := {v | ∀ i : Fin d, i.1 < u → v i = 0}
      add_mem' := fun hv₁ hv₂ i hi ↦ by simp [hv₁ i hi, hv₂ i hi]
      zero_mem' := fun _ _ ↦ rfl
      smul_mem' := fun _ _ hv i hi ↦ by simp [hv i hi] }
  have hcompl₀ : IsCompl U₀ W₀ := by
    refine ⟨disjoint_iff.mpr (eq_bot_iff.mpr fun v ⟨hvU, hvW⟩ ↦ funext fun i ↦ ?_),
      codisjoint_iff.mpr (eq_top_iff.mpr fun v _ ↦ ?_)⟩
    · exact if hi : i.1 < u then hvW i hi else hvU i (by omega)
    · let v₁ : Fin d → ZMod (ringChar F) := fun i ↦ if i.1 < u then v i else 0
      let v₂ : Fin d → ZMod (ringChar F) := fun i ↦ if i.1 < u then 0 else v i
      have hv₁ : v₁ ∈ U₀ := fun i hi ↦ by simp [v₁]; omega
      have hv₂ : v₂ ∈ W₀ := fun i hi ↦ by simp [v₂, hi]
      have hsum : v₁ + v₂ = v := funext fun i ↦ by by_cases hi : i.1 < u <;> simp [v₁, v₂, hi]
      exact hsum ▸ Submodule.add_mem_sup hv₁ hv₂
  let eU₀ : U₀ ≃ (Fin u → ZMod (ringChar F)) :=
    { toFun := fun v j ↦ v.1 ⟨j.1, by omega⟩
      invFun := fun f ↦ ⟨fun i ↦ if hi : i.1 < u then f ⟨i.1, hi⟩ else 0,
        fun i hi ↦ by simp [show ¬ i.1 < u by omega]⟩
      left_inv := fun ⟨v, hv⟩ ↦ Subtype.ext <| funext fun i ↦ by
        by_cases hi : i.1 < u <;> simp [hi, show ¬ i.1 < u → v i = 0 from fun h ↦ hv i (by omega)]
      right_inv := fun f ↦ funext fun j ↦ by simp [j.2] }
  let eW₀ : W₀ ≃ (Fin (d - u) → ZMod (ringChar F)) :=
    { toFun := fun v j ↦ v.1 ⟨u + j.1, by omega⟩
      invFun := fun g ↦ ⟨fun i ↦ if hi : i.1 < u then 0 else g ⟨i.1 - u, by omega⟩,
        fun i hi ↦ by simp [hi]⟩
      left_inv := fun ⟨v, hv⟩ ↦ Subtype.ext <| funext fun i ↦ by
        by_cases hi : i.1 < u
        · simp [hi, hv i hi]
        · simp only [hi, ↓reduceDIte]; exact congrArg v (Fin.ext (by dsimp; omega))
      right_inv := fun g ↦ funext fun j ↦ by
        simp only [show ¬ u + j.1 < u by omega, ↓reduceDIte]
        exact congrArg g (Fin.ext (by dsimp; omega)) }
  let U := U₀.map e.toLinearMap
  let W := W₀.map e.toLinearMap
  have hcompl : IsCompl U W := ⟨by
    rw [disjoint_iff, ← Submodule.map_inf e.toLinearMap e.injective,
      disjoint_iff.mp hcompl₀.disjoint, Submodule.map_bot], by
    rw [codisjoint_iff, ← Submodule.map_sup, codisjoint_iff.mp hcompl₀.codisjoint,
      Submodule.map_top, LinearMap.range_eq_top.mpr e.surjective]⟩
  have hcardU : Nat.card U = r := by
    calc Nat.card U = Nat.card (Fin u → ZMod (ringChar F)) :=
          (Nat.card_congr (e.submoduleMap U₀).toEquiv).symm.trans (Nat.card_congr eU₀)
      _ = (ringChar F) ^ u := by rw [Nat.card_eq_fintype_card]; simp [ZMod.card]
      _ = r := hr_pow.symm
  have hcardW : Nat.card W = Fintype.card F / r := by
    calc Nat.card W = Nat.card (Fin (d - u) → ZMod (ringChar F)) :=
          (Nat.card_congr (e.submoduleMap W₀).toEquiv).symm.trans (Nat.card_congr eW₀)
      _ = (ringChar F) ^ (d - u) := by rw [Nat.card_eq_fintype_card]; simp [ZMod.card]
      _ = Fintype.card F / r := by rw [hcard_b, hr_pow, Nat.pow_div hu hp_prime.pos]
  exact ⟨u, d, U, W, hu, hcard_b, hr_pow, hcompl, hcardU, hcardW⟩

/-- **Additive subgroup and nonzero complementary coset representatives**: whenever
`r ∣ Fintype.card F`, there exist `Y : AddSubgroup F` enumerated injectively by `y : Fin r → F` and
an injective map `w : Fin (Fintype.card F / r - 1) → F` of nonzero coset representatives outside `Y`
with pairwise differences outside `Y`. -/
theorem exists_addSubgroup_coset_reps_of_dvd_card {r : ℕ} (hdvd : r ∣ Fintype.card F) :
    ∃ (Y : AddSubgroup F) (y : Fin r → F) (w : Fin (Fintype.card F / r - 1) → F),
      Function.Injective y ∧ Set.range y = (Y : Set F) ∧ Function.Injective w ∧
      (∀ a, w a ∉ Y) ∧ (∀ a₁ a₂, w a₁ - w a₂ ∈ Y → a₁ = a₂) := by
  classical
  let _ : CharP F (ringChar F) := ringChar.of_eq rfl
  let _ : Algebra (ZMod (ringChar F)) F := ZMod.algebra F (ringChar F)
  obtain ⟨_, _, U, W, _, _, _, hcompl, hcardU, hcardW⟩ :=
    exists_isCompl_zmod_submodule_of_dvd_card hdvd
  let Y : AddSubgroup F := U.toAddSubgroup
  have hU_fin : Fintype.card U = Fintype.card (Fin r) := by
    rw [← Nat.card_eq_fintype_card, hcardU, Fintype.card_fin]
  have hW_fin : Fintype.card W = Fintype.card F / r := by rwa [← Nat.card_eq_fintype_card]
  let eY : Fin r ≃ U := (Fintype.equivOfCardEq hU_fin).symm
  let y : Fin r → F := fun j ↦ (eY j).1
  have hy_inj : Function.Injective y := Subtype.val_injective.comp eY.injective
  have hy_range : Set.range y = (Y : Set F) := by
    ext z; exact ⟨fun ⟨j, hj⟩ ↦ hj ▸ (eY j).2, fun hz ↦ ⟨eY.symm ⟨z, hz⟩, by simp [y]⟩⟩
  let Wnz : Finset W := Finset.univ.erase 0
  have hWnz_card : Fintype.card Wnz = Fintype.card (Fin (Fintype.card F / r - 1)) := by
    rw [Fintype.card_coe, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, hW_fin,
      Fintype.card_fin]
  let eW : Fin (Fintype.card F / r - 1) ≃ Wnz := (Fintype.equivOfCardEq hWnz_card).symm
  let w : Fin (Fintype.card F / r - 1) → F := fun a ↦ (eW a).1.1
  have hw_inj : Function.Injective w :=
    Subtype.val_injective.comp (Subtype.val_injective.comp eW.injective)
  have hw_not_mem : ∀ a, w a ∉ Y := fun a hmem ↦ by
    have hbot : w a ∈ U ⊓ W := ⟨hmem, (eW a).1.2⟩
    rw [disjoint_iff.mp hcompl.disjoint, Submodule.mem_bot] at hbot
    exact (Finset.mem_erase.mp (eW a).2).1 (Subtype.ext hbot)
  have hw_diff : ∀ a₁ a₂, w a₁ - w a₂ ∈ Y → a₁ = a₂ := fun a₁ a₂ hsub ↦ by
    have hbot : w a₁ - w a₂ ∈ U ⊓ W := ⟨hsub, W.sub_mem (eW a₁).1.2 (eW a₂).1.2⟩
    rw [disjoint_iff.mp hcompl.disjoint, Submodule.mem_bot, sub_eq_zero] at hbot
    exact hw_inj hbot
  exact ⟨Y, y, w, hy_inj, hy_range, hw_inj, hw_not_mem, hw_diff⟩

end FiniteFieldSubspaceSplitting

section FiniteFieldAddExistence

variable {F : Type*} [Field F] [Fintype F]

private lemma exists_add_coset_data {kI lam s : ℕ}
    (hlam : 1 ≤ lam) (hs : 1 ≤ s) (hlam_le : lam ≤ s) (hdvd : s ∣ Fintype.card F)
    (hq : (kI + 1) * s ≤ Fintype.card F) :
    ∃ (Y : AddSubgroup F) (y : Fin s → F) (x0 : Fin kI → F) (m : Fin lam → Fin s),
      Function.Injective y ∧ Set.range y = (Y : Set F) ∧ y (m ⟨0, hlam⟩) = 0 ∧
      Function.Injective (addSubgroupNodes y x0 m) ∧
      (∀ i j, addSubgroupNodes y x0 m i ≠ y j) := by
  classical
  obtain ⟨Y, y, w, hy_inj, hy_range, _, hw_not_mem, hw_diff⟩ :=
    exists_addSubgroup_coset_reps_of_dvd_card (F := F) hdvd
  have hkI_le : kI ≤ Fintype.card F / s - 1 := by
    have hdiv : kI + 1 ≤ Fintype.card F / s := (Nat.le_div_iff_mul_le hs).mpr hq
    omega
  let x0 : Fin kI → F := fun t ↦ w (Fin.castLE hkI_le t)
  obtain ⟨j₀, hj₀⟩ : (0 : F) ∈ Set.range y := hy_range.symm ▸ SetLike.mem_coe.mpr Y.zero_mem
  let emb : Fin lam → Fin s := Fin.castLE hlam_le
  let m : Fin lam → Fin s := fun ℓ ↦ Equiv.swap (emb ⟨0, hlam⟩) j₀ (emb ℓ)
  have hm_inj : Function.Injective m :=
    (Equiv.swap _ _).injective.comp (Fin.castLE_injective hlam_le)
  have hm0 : y (m ⟨0, hlam⟩) = 0 := by simp [m, hj₀]
  have hy_mem : ∀ j, y j ∈ Y := fun j ↦ SetLike.mem_coe.mp (hy_range ▸ Set.mem_range_self j)
  have hx : Function.Injective (addSubgroupNodes y x0 m) := by
    intro i₁ i₂ h
    obtain ⟨⟨ℓ₁, t₁⟩, rfl⟩ := finProdFinEquiv.surjective i₁
    obtain ⟨⟨ℓ₂, t₂⟩, rfl⟩ := finProdFinEquiv.surjective i₂
    rw [addSubgroupNodes_finProdFinEquiv, addSubgroupNodes_finProdFinEquiv] at h
    have hdiff_eq : w (Fin.castLE hkI_le t₁) - w (Fin.castLE hkI_le t₂) =
        y (m ℓ₂) - y (m ℓ₁) := by change x0 t₁ - x0 t₂ = _; linear_combination h
    have ht_eq : t₁ = t₂ := Fin.castLE_injective hkI_le
      (hw_diff _ _ (hdiff_eq ▸ Y.sub_mem (hy_mem _) (hy_mem _)))
    subst ht_eq
    exact congrArg finProdFinEquiv (Prod.ext (hm_inj (hy_inj (add_right_cancel h))) rfl)
  have hdisj : ∀ i j, addSubgroupNodes y x0 m i ≠ y j := fun i j h ↦ by
    obtain ⟨⟨ℓ, t⟩, rfl⟩ := finProdFinEquiv.surjective i
    rw [addSubgroupNodes_finProdFinEquiv] at h
    have hx_eq : w (Fin.castLE hkI_le t) = y j - y (m ℓ) := by
      change x0 t = _; linear_combination h
    exact hw_not_mem (Fin.castLE hkI_le t) (hx_eq ▸ Y.sub_mem (hy_mem _) (hy_mem _))
  exact ⟨Y, y, x0, m, hy_inj, hy_range, hm0, hx, hdisj⟩

/-- **Unconditional finite-field existence of a parallel-block-reconstructible additive subgroup
Cauchy matrix** when `1 ≤ lam`, `1 ≤ r`, `lam ≤ r`, `r ∣ Fintype.card F`, and
`(kI + 1) * r ≤ Fintype.card F`. -/
theorem exists_addSubgroupCauchy_isParallelBlockReconstructible {kI lam r : ℕ}
    (hlam : 1 ≤ lam) (hr : 1 ≤ r) (hlam_le : lam ≤ r) (hdvd : r ∣ Fintype.card F)
    (hq : (kI + 1) * r ≤ Fintype.card F) :
    ∃ (Y : AddSubgroup F) (y : Fin r → F) (x0 : Fin kI → F) (m : Fin lam → Fin r),
      Function.Injective y ∧ Set.range y = (Y : Set F) ∧
      IsParallelBlockReconstructible kI lam r (addSubgroupCauchy y x0 m) := by
  obtain ⟨Y, y, x0, m, hy_inj, hy_range, hm0, hx, hdisj⟩ :=
    exists_add_coset_data (F := F) hlam hr hlam_le hdvd hq
  exact ⟨Y, y, x0, m, hy_inj, hy_range,
    isParallelBlockReconstructible_addSubgroupCauchy Y hlam hy_inj hy_range hm0 hx hdisj⟩

/-- **Unconditional finite-field existence of an extended additive subgroup Cauchy matrix** when
`1 ≤ lam`, `2 ≤ r`, `lam ≤ r - 1`, `(r - 1) ∣ Fintype.card F`, and
`(kI + 1) * (r - 1) ≤ Fintype.card F`. -/
theorem exists_addSubgroupExtendedCauchy_isParallelBlockReconstructible {kI lam r : ℕ}
    (hlam : 1 ≤ lam) (hr : 2 ≤ r) (hlam_le : lam ≤ r - 1) (hdvd : (r - 1) ∣ Fintype.card F)
    (hq : (kI + 1) * (r - 1) ≤ Fintype.card F) :
    ∃ (y : Fin (r - 1) → F) (x0 : Fin kI → F) (m : Fin lam → Fin (r - 1)),
      IsParallelBlockReconstructible kI lam r (addSubgroupExtendedCauchy r y x0 m) := by
  obtain ⟨Y, y, x0, m, hy_inj, hy_range, hm0, hx, hdisj⟩ :=
    exists_add_coset_data (F := F) (kI := kI) hlam (Nat.sub_pos_of_lt hr) hlam_le hdvd hq
  exact ⟨y, x0, m,
    isParallelBlockReconstructible_addSubgroupExtendedCauchy Y hlam hy_inj hy_range hm0 hx hdisj⟩

end FiniteFieldAddExistence

section FiniteFieldAddCodes

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] {kI r rF lam : ℕ}

/-- **Finite-field existence of per-symbol access-optimal MDS convertible codes via additive
subgroups**: when `1 ≤ kI`, `1 ≤ r`, `2 ≤ lam`, `lam ≤ r`, `rF ≤ min kI r`, `r ∣ Fintype.card F`,
and `(kI + 1) * r ≤ Fintype.card F`. -/
theorem exists_isPerSymbolAccessOptimal_of_dvd_card
    (hkI : 1 ≤ kI) (hr : 1 ≤ r) (hlam : 2 ≤ lam) (hlam_le : lam ≤ r)
    (hrF : rF ≤ min kI r) (hdvd : r ∣ Fintype.card F) (hq : (kI + 1) * r ≤ Fintype.card F) :
    ∃ C : ConvertibleCode F kI r rF lam, C.IsPerSymbolAccessOptimal := by
  obtain ⟨_, _, _, _, _, _, hP⟩ :=
    exists_addSubgroupCauchy_isParallelBlockReconstructible (F := F) (kI := kI) (by omega)
      hr hlam_le hdvd hq
  exact ⟨_, isPerSymbolAccessOptimal_parallelBlockConvertibleCode hkI hlam hrF hP⟩

/-- **Finite-field existence of per-symbol access-optimal MDS convertible codes via the extended
additive subgroup construction**: when `1 ≤ kI`, `2 ≤ r`, `2 ≤ lam`, `lam ≤ r - 1`,
`rF ≤ min kI r`, `(r - 1) ∣ Fintype.card F`, and `(kI + 1) * (r - 1) ≤ Fintype.card F`. -/
theorem exists_isPerSymbolAccessOptimal_of_sub_one_dvd_card
    (hkI : 1 ≤ kI) (hr : 2 ≤ r) (hlam : 2 ≤ lam) (hlam_le : lam ≤ r - 1)
    (hrF : rF ≤ min kI r) (hdvd : (r - 1) ∣ Fintype.card F)
    (hq : (kI + 1) * (r - 1) ≤ Fintype.card F) :
    ∃ C : ConvertibleCode F kI r rF lam, C.IsPerSymbolAccessOptimal := by
  obtain ⟨_, _, _, hP⟩ :=
    exists_addSubgroupExtendedCauchy_isParallelBlockReconstructible (F := F) (kI := kI)
      (by omega) hr hlam_le hdvd hq
  exact ⟨_, isPerSymbolAccessOptimal_parallelBlockConvertibleCode hkI hlam hrF hP⟩

/-- **Conditional field-size optimality of the extended additive subgroup construction**: assuming
`Coding.MDSConjecture`, when `3 < r`, `(r - 1) ∣ Fintype.card F`, `lam = r - 1`,
`kI = Fintype.card F / (r - 1) - 1`, and `r ≤ kI`, there exists a per-symbol access-optimal
`ConvertibleCode F kI r r lam`, and every finite field `F'` admitting an MDS convertible code with
parameters `(kI, r, r, lam)` satisfies `Fintype.card F ≤ Fintype.card F'`. -/
theorem exists_isPerSymbolAccessOptimal_and_card_le_of_sub_one_dvd_card
    (hMDS : MDSConjecture) {kI r lam : ℕ} (hr : 3 < r) (hdvd : (r - 1) ∣ Fintype.card F)
    (hlam : lam = r - 1) (hkI : kI = Fintype.card F / (r - 1) - 1) (hrk : r ≤ kI) :
    (∃ C : ConvertibleCode F kI r r lam, C.IsPerSymbolAccessOptimal) ∧
      ∀ (F' : Type*) [Field F'] [Fintype F'] [DecidableEq F'],
        (∃ C' : ConvertibleCode F' kI r r lam, C'.IsMDSConvertible) →
        Fintype.card F ≤ Fintype.card F' := by
  subst hlam
  set μ := Fintype.card F / (r - 1)
  have hmul : (r - 1) * μ = Fintype.card F := Nat.mul_div_cancel' hdvd
  have hkI1 : μ = kI + 1 := by omega
  have hq_req : (kI + 1) * (r - 1) ≤ Fintype.card F := by
    rw [← hkI1, Nat.mul_comm, hmul]
  have hnF : (r - 1) * kI + r = Fintype.card F + 1 := by
    rw [hkI1, Nat.mul_add, Nat.mul_one] at hmul; omega
  exact ⟨exists_isPerSymbolAccessOptimal_of_sub_one_dvd_card (by omega) (by omega) (by omega)
    le_rfl (le_min hrk le_rfl) hdvd hq_req, fun F' _ _ _ ⟨_, hC'⟩ ↦
    card_le_of_mdsConjecture_of_isMDSConvertible hMDS hr (by omega) hnF hC'⟩

end FiniteFieldAddCodes

/-! ### 7. Concrete `(10, 7; 17, 14, λ = 2)` witness over `GaloisField 2 4` (`𝔽_{16}`) -/

section GaloisFieldSixteenExample

/-- Local `Fintype` instance on `GaloisField 2 4` (`𝔽_{16}`). -/
local instance instFintypeGaloisFieldTwoFour : Fintype (GaloisField 2 4) :=
  Fintype.ofFinite (GaloisField 2 4)

/-- Local `DecidableEq` instance on `GaloisField 2 4` (`𝔽_{16}`). -/
local instance instDecidableEqGaloisFieldTwoFour : DecidableEq (GaloisField 2 4) :=
  Classical.decEq (GaloisField 2 4)

private lemma two_eq_zero_galoisField_two_four : (2 : GaloisField 2 4) = 0 :=
  calc (2 : GaloisField 2 4) = algebraMap (ZMod 2) (GaloisField 2 4) (2 : ZMod 2) :=
        (map_ofNat _ 2).symm
    _ = 0 := map_zero _

private lemma add_self_galoisField_two_four (x : GaloisField 2 4) : x + x = 0 := by
  rw [← two_mul, two_eq_zero_galoisField_two_four, zero_mul]

private lemma card_galoisField_two_four : Fintype.card (GaloisField 2 4) = 16 := by
  rw [Fintype.card_eq_nat_card, GaloisField.card 2 4 (by omega)]; norm_num

/-- Existence of a root `α ∈ GaloisField 2 4` of the primitive polynomial `x^4 + x + 1 = 0`. -/
theorem exists_root_pow_four_add_self_add_one_galoisField_two_four :
    ∃ α : GaloisField 2 4, α ^ 4 + α + 1 = 0 := by
  by_contra hno
  push Not at hno
  let Q : (GaloisField 2 4)[X] :=
    X ^ 12 + X ^ 9 + X ^ 8 + X ^ 6 + X ^ 4 + X ^ 3 + X ^ 2 + X
  have htwo : (2 : GaloisField 2 4) = 0 := two_eq_zero_galoisField_two_four
  have heval_zero : ∀ z : GaloisField 2 4, Q.eval z = 0 := fun z ↦ by
    have hz16 : z ^ 16 = z := by simpa [card_galoisField_two_four] using FiniteField.pow_card z
    have hprod : (z ^ 4 + z + 1) * Q.eval z = 0 := by
      simp only [Q, eval_add, eval_pow, eval_X]
      calc (z ^ 4 + z + 1) * (z ^ 12 + z ^ 9 + z ^ 8 + z ^ 6 + z ^ 4 + z ^ 3 + z ^ 2 + z)
          = (z ^ 16 - z) + 2 * (z ^ 13 + z ^ 12 + z ^ 10 + z ^ 9 + z ^ 8 + z ^ 7 +
              z ^ 6 + z ^ 5 + z ^ 4 + z ^ 3 + z ^ 2 + z) := by ring
        _ = 0 := by rw [hz16, sub_self, htwo, zero_mul, add_zero]
    exact (mul_eq_zero.mp hprod).resolve_left (hno z)
  have hadd {f g : (GaloisField 2 4)[X]} (hf : f.degree ≤ 12) (hg : g.degree ≤ 12) :
      (f + g).degree ≤ 12 := (degree_add_le f g).trans (max_le hf hg)
  have hxp (k : ℕ) (hk : k ≤ 12) : (X ^ k : (GaloisField 2 4)[X]).degree ≤ 12 :=
    (degree_X_pow_le k).trans (Nat.cast_le.mpr hk)
  have hdeg_le : Q.degree ≤ 12 :=
    hadd (hadd (hadd (hadd (hadd (hadd (hadd (hxp 12 le_rfl) (hxp 9 (by omega)))
      (hxp 8 (by omega))) (hxp 6 (by omega))) (hxp 4 (by omega))) (hxp 3 (by omega)))
      (hxp 2 (by omega))) (degree_X_le.trans (by norm_num))
  have hdeg_lt : Q.degree < ↑(Finset.univ : Finset (GaloisField 2 4)).card := by
    rw [Finset.card_univ, card_galoisField_two_four]; exact hdeg_le.trans_lt (by norm_num)
  have hQ0 : Q = 0 := Polynomial.eq_zero_of_degree_lt_of_eval_index_eq_zero Finset.univ
    Function.injective_id.injOn hdeg_lt fun z _ ↦ heval_zero z
  have hcoeff1 : Q.coeff 1 = 1 := by simp [Q, coeff_X_pow]
  rw [hQ0, coeff_zero] at hcoeff1
  exact zero_ne_one hcoeff1

/-- Chosen root `α : GaloisField 2 4` of the primitive polynomial `x^4 + x + 1 = 0`. -/
def galoisSixteenRoot : GaloisField 2 4 :=
  Classical.choose exists_root_pow_four_add_self_add_one_galoisField_two_four

/-- Defining equation `galoisSixteenRoot ^ 4 + galoisSixteenRoot + 1 = 0` in `GaloisField 2 4`. -/
theorem galoisSixteenRoot_spec :
    galoisSixteenRoot ^ 4 + galoisSixteenRoot + 1 = 0 :=
  Classical.choose_spec exists_root_pow_four_add_self_add_one_galoisField_two_four

private lemma galoisSixteenRoot_pows :
    let α := galoisSixteenRoot
    1 + α = α ^ 4 ∧ α ^ 2 + α = α ^ 5 ∧ α ^ 3 + α ^ 2 = α ^ 6 ∧
    1 + (α ^ 3 + α) = α ^ 7 ∧ 1 + α ^ 2 = α ^ 8 ∧ α ^ 3 + α = α ^ 9 ∧
    1 + (α ^ 2 + α) = α ^ 10 ∧ α ^ 3 + α ^ 2 + α = α ^ 11 ∧
    1 + (α ^ 3 + α ^ 2 + α) = α ^ 12 ∧ 1 + (α ^ 3 + α ^ 2) = α ^ 13 ∧
    1 + α ^ 3 = α ^ 14 ∧ α ^ 15 = 1 := by
  intro α
  have hα : α ^ 4 + α + 1 = 0 := galoisSixteenRoot_spec
  have htwo : (2 : GaloisField 2 4) = 0 := two_eq_zero_galoisField_two_four
  have h4 : α ^ 4 = 1 + α := eq_of_sub_eq_zero (by linear_combination hα - (α + 1) * htwo)
  have h5 : α ^ 5 = α ^ 2 + α := by rw [pow_succ', h4]; ring
  have h6 : α ^ 6 = α ^ 3 + α ^ 2 := by rw [pow_succ', h5]; ring
  have h7 : α ^ 7 = 1 + (α ^ 3 + α) := by
    calc α ^ 7 = α ^ 4 + α ^ 3 := by rw [pow_succ', h6]; ring
      _ = 1 + (α ^ 3 + α) := by rw [h4]; ring
  have h8 : α ^ 8 = 1 + α ^ 2 := by
    calc α ^ 8 = 1 + α ^ 2 + 2 * α := by rw [show α ^ 8 = (α ^ 4) ^ 2 by ring, h4]; ring
      _ = 1 + α ^ 2 := by rw [htwo]; ring
  have h9 : α ^ 9 = α ^ 3 + α := by rw [pow_succ', h8]; ring
  have h10 : α ^ 10 = 1 + (α ^ 2 + α) := by
    calc α ^ 10 = α ^ 4 + α ^ 2 := by rw [pow_succ', h9]; ring
      _ = 1 + (α ^ 2 + α) := by rw [h4]; ring
  have h11 : α ^ 11 = α ^ 3 + α ^ 2 + α := by rw [pow_succ', h10]; ring
  have h12 : α ^ 12 = 1 + (α ^ 3 + α ^ 2 + α) := by
    calc α ^ 12 = α ^ 4 + α ^ 3 + α ^ 2 := by rw [pow_succ', h11]; ring
      _ = 1 + (α ^ 3 + α ^ 2 + α) := by rw [h4]; ring
  have h13 : α ^ 13 = 1 + (α ^ 3 + α ^ 2) := by
    calc α ^ 13 = 1 + (α ^ 3 + α ^ 2) + 2 * α := by
          rw [pow_succ', h12]; linear_combination h4
      _ = 1 + (α ^ 3 + α ^ 2) := by rw [htwo]; ring
  have h14 : α ^ 14 = 1 + α ^ 3 := by
    calc α ^ 14 = 1 + α ^ 3 + 2 * α := by rw [pow_succ', h13]; linear_combination h4
      _ = 1 + α ^ 3 := by rw [htwo]; ring
  have h15 : α ^ 15 = 1 := by
    calc α ^ 15 = 1 + 2 * α := by rw [pow_succ', h14]; linear_combination h4
      _ = 1 := by rw [htwo]; ring
  exact ⟨h4.symm, h5.symm, h6.symm, h7.symm, h8.symm, h9.symm, h10.symm, h11.symm, h12.symm,
    h13.symm, h14.symm, h15⟩

/-- The root `galoisSixteenRoot` of `x^4 + x + 1 = 0` is a primitive `15`-th root of unity in
`GaloisField 2 4`. -/
theorem isPrimitiveRoot_galoisSixteenRoot : IsPrimitiveRoot galoisSixteenRoot 15 := by
  obtain ⟨h4, h5_eq, _, _, _, _, h10_eq, _, _, _, _, hα15⟩ := galoisSixteenRoot_pows
  have h11_zero : (1 : GaloisField 2 4) + 1 = 0 := add_self_galoisField_two_four 1
  have hα1 : galoisSixteenRoot ≠ 1 := fun h1 ↦ one_ne_zero (by
    have h := h4; rw [h1, one_pow] at h; exact h.symm.trans h11_zero)
  have hα3 : galoisSixteenRoot ^ 3 ≠ 1 := fun h3 ↦ one_ne_zero (by
    have h : 1 + galoisSixteenRoot = 0 + galoisSixteenRoot := by
      rw [zero_add, h4, show galoisSixteenRoot ^ 4 = galoisSixteenRoot * galoisSixteenRoot ^ 3 by
        ring, h3, mul_one]
    exact add_right_cancel h)
  have hα5 : galoisSixteenRoot ^ 5 ≠ 1 := fun h5 ↦ one_ne_zero (by
    have h10_one : galoisSixteenRoot ^ 10 = 1 := by
      rw [show galoisSixteenRoot ^ 10 = (galoisSixteenRoot ^ 5) ^ 2 by ring, h5, one_pow]
    have h := h10_eq; rw [h5_eq, h5, h10_one] at h; exact h.symm.trans h11_zero)
  have hord_dvd : orderOf galoisSixteenRoot ∣ 15 := orderOf_dvd_iff_pow_eq_one.mpr hα15
  have hord_pos : 0 < orderOf galoisSixteenRoot := Nat.pos_of_dvd_of_pos hord_dvd (by omega)
  have hord_le : orderOf galoisSixteenRoot ≤ 15 := Nat.le_of_dvd (by omega) hord_dvd
  have hpord : galoisSixteenRoot ^ orderOf galoisSixteenRoot = 1 := pow_orderOf_eq_one _
  have hord : orderOf galoisSixteenRoot = 15 := by
    by_contra hne
    set k := orderOf galoisSixteenRoot
    rcases (by omega : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨
        k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14) with
      h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> rw [h] at hord_dvd hpord
    · exact hα1 (by simpa using hpord)
    · omega
    · exact hα3 hpord
    · omega
    · exact hα5 hpord
    all_goals omega
  exact ⟨hα15, fun l hl ↦ hord ▸ orderOf_dvd_iff_pow_eq_one.mpr hl⟩

/-- The `7` nonzero `𝔽_2`-coset representatives `![α, α^2, α^2 + α, α^3, α^3 + α, α^3 + α^2,
α^3 + α^2 + α]` in `GaloisField 2 4`, corresponding to `{2, 4, 6, 8, 10, 12, 14}`. -/
def galoisSixteenBaseNodes : Fin 7 → GaloisField 2 4 :=
  let α := galoisSixteenRoot
  ![α, α ^ 2, α ^ 2 + α, α ^ 3, α ^ 3 + α, α ^ 3 + α ^ 2, α ^ 3 + α ^ 2 + α]

/-- Definitional unfolding of `galoisSixteenBaseNodes`. -/
theorem galoisSixteenBaseNodes_def :
    galoisSixteenBaseNodes =
      ![galoisSixteenRoot, galoisSixteenRoot ^ 2, galoisSixteenRoot ^ 2 + galoisSixteenRoot,
        galoisSixteenRoot ^ 3, galoisSixteenRoot ^ 3 + galoisSixteenRoot,
        galoisSixteenRoot ^ 3 + galoisSixteenRoot ^ 2,
        galoisSixteenRoot ^ 3 + galoisSixteenRoot ^ 2 + galoisSixteenRoot] := by rfl

private def galoisSixteenPrimeAddSubgroup : AddSubgroup (GaloisField 2 4) where
  carrier := {z | z = 0 ∨ z = 1}
  zero_mem' := Or.inl rfl
  add_mem' := by
    rintro a b (rfl | rfl) (rfl | rfl)
    · exact Or.inl (add_zero 0)
    · exact Or.inr (zero_add 1)
    · exact Or.inr (add_zero 1)
    · exact Or.inl (add_self_galoisField_two_four 1)
  neg_mem' := by
    rintro a (rfl | rfl)
    · exact Or.inl neg_zero
    · exact Or.inr (eq_of_sub_eq_zero (by linear_combination -two_eq_zero_galoisField_two_four))

/-- The concrete `14 × 3` extended additive-subgroup Cauchy parity matrix over `GaloisField 2 4`
with `k^I = 7`, `r = 3`, `λ = 2`, and `Y = {0, 1}` plus the all-ones column. -/
def galoisSixteenParityMatrix : Matrix (Fin (2 * 7)) (Fin 3) (GaloisField 2 4) :=
  addSubgroupExtendedCauchy 3 ![0, 1] galoisSixteenBaseNodes ![0, 1]

/-- Definitional unfolding of `galoisSixteenParityMatrix`. -/
theorem galoisSixteenParityMatrix_def :
    galoisSixteenParityMatrix =
      addSubgroupExtendedCauchy 3 ![0, 1] galoisSixteenBaseNodes ![0, 1] := by rfl

private lemma galoisSixteen_nodes_eq_pow (i : Fin (2 * 7)) :
    addSubgroupNodes (![0, 1] : Fin 2 → GaloisField 2 4) galoisSixteenBaseNodes ![0, 1] i =
      galoisSixteenRoot ^
        ((![1, 2, 5, 3, 9, 6, 11, 4, 8, 10, 14, 7, 13, 12] : Fin (2 * 7) → Fin 15) i : ℕ) := by
  obtain ⟨h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, _⟩ := galoisSixteenRoot_pows
  have hidx : ∀ (ℓ : Fin 2) (t : Fin 7),
      addSubgroupNodes (![0, 1] : Fin 2 → GaloisField 2 4) galoisSixteenBaseNodes ![0, 1]
        ⟨ℓ.1 * 7 + t.1, rowBlock_index_lt ℓ t⟩ =
        (![0, 1] : Fin 2 → GaloisField 2 4) ((![0, 1] : Fin 2 → Fin 2) ℓ) +
          galoisSixteenBaseNodes t :=
    fun ℓ t ↦ addSubgroupNodes_rowBlock_index _ _ _ ℓ t
  fin_cases i
  · simpa [galoisSixteenBaseNodes_def] using hidx 0 0
  · simpa [galoisSixteenBaseNodes_def] using hidx 0 1
  · exact (hidx 0 2).trans (by simpa [galoisSixteenBaseNodes_def] using h5)
  · simpa [galoisSixteenBaseNodes_def] using hidx 0 3
  · exact (hidx 0 4).trans (by simpa [galoisSixteenBaseNodes_def] using h9)
  · exact (hidx 0 5).trans (by simpa [galoisSixteenBaseNodes_def] using h6)
  · exact (hidx 0 6).trans (by simpa [galoisSixteenBaseNodes_def] using h11)
  · exact (hidx 1 0).trans (by simpa [galoisSixteenBaseNodes_def] using h4)
  · exact (hidx 1 1).trans (by simpa [galoisSixteenBaseNodes_def] using h8)
  · exact (hidx 1 2).trans (by simpa [galoisSixteenBaseNodes_def] using h10)
  · exact (hidx 1 3).trans (by simpa [galoisSixteenBaseNodes_def] using h14)
  · exact (hidx 1 4).trans (by simpa [galoisSixteenBaseNodes_def] using h7)
  · exact (hidx 1 5).trans (by simpa [galoisSixteenBaseNodes_def] using h13)
  · exact (hidx 1 6).trans (by simpa [galoisSixteenBaseNodes_def] using h12)

/-- The concrete `14 × 3` parity matrix `galoisSixteenParityMatrix` over `GaloisField 2 4` is
`(7, 14, 3)`-parallel-block-reconstructible. -/
theorem isParallelBlockReconstructible_galoisSixteenParityMatrix :
    IsParallelBlockReconstructible 7 2 3 galoisSixteenParityMatrix := by
  rw [galoisSixteenParityMatrix_def]
  have hprim := isPrimitiveRoot_galoisSixteenRoot
  have hα_ne0 : galoisSixteenRoot ≠ 0 := (hprim.isUnit (by omega)).ne_zero
  let exps : Fin (2 * 7) → Fin 15 := ![1, 2, 5, 3, 9, 6, 11, 4, 8, 10, 14, 7, 13, 12]
  have hexps_inj : Function.Injective exps := by decide
  have hexps_ne0 : ∀ i, exps i ≠ 0 := by decide
  have hy_inj : Function.Injective (![0, 1] : Fin (3 - 1) → GaloisField 2 4) := fun a b h ↦ by
    fin_cases a <;> fin_cases b <;> simp_all
  have hyY : Set.range (![0, 1] : Fin (3 - 1) → GaloisField 2 4) =
      (galoisSixteenPrimeAddSubgroup : Set (GaloisField 2 4)) := by
    ext z; refine ⟨?_, ?_⟩
    · rintro ⟨j, rfl⟩; fin_cases j <;> simp [galoisSixteenPrimeAddSubgroup]
    · rintro (rfl | rfl); exacts [⟨0, rfl⟩, ⟨1, rfl⟩]
  have hx : Function.Injective
      (addSubgroupNodes (![0, 1] : Fin (3 - 1) → GaloisField 2 4)
        galoisSixteenBaseNodes ![0, 1]) := fun i₁ i₂ h ↦ by
    rw [galoisSixteen_nodes_eq_pow i₁, galoisSixteen_nodes_eq_pow i₂] at h
    exact hexps_inj (Fin.ext (hprim.pow_inj (exps i₁).2 (exps i₂).2 h))
  have hdisj : ∀ i (j : Fin (3 - 1)),
      addSubgroupNodes (![0, 1] : Fin (3 - 1) → GaloisField 2 4)
        galoisSixteenBaseNodes ![0, 1] i ≠ (![0, 1] : Fin (3 - 1) → GaloisField 2 4) j := by
    intro i j h
    rw [galoisSixteen_nodes_eq_pow i] at h
    fin_cases j
    · exact pow_ne_zero _ hα_ne0 h
    · exact hexps_ne0 i (Fin.ext (hprim.pow_inj (exps i).2 (by omega) (by simpa using h)))
  exact isParallelBlockReconstructible_addSubgroupExtendedCauchy
    galoisSixteenPrimeAddSubgroup (by omega) hy_inj hyY rfl hx hdisj

/-- The concrete `(10, 7; 17, 14, λ = 2)` convertible code over `GaloisField 2 4`. -/
def galoisSixteenConvertibleCode : ConvertibleCode (GaloisField 2 4) 7 3 3 2 :=
  parallelBlockConvertibleCode le_rfl isParallelBlockReconstructible_galoisSixteenParityMatrix

/-- Definitional unfolding of `galoisSixteenConvertibleCode`. -/
theorem galoisSixteenConvertibleCode_def :
    galoisSixteenConvertibleCode =
      parallelBlockConvertibleCode le_rfl
        isParallelBlockReconstructible_galoisSixteenParityMatrix := by rfl

/-- The `(10, 7; 17, 14)` convertible code `galoisSixteenConvertibleCode` over `GaloisField 2 4` is
per-symbol access-optimal with total access cost `9`. -/
theorem isPerSymbolAccessOptimal_galoisSixteenConvertibleCode :
    galoisSixteenConvertibleCode.IsPerSymbolAccessOptimal ∧
      galoisSixteenConvertibleCode.accessCost = 9 := by
  have hopt : galoisSixteenConvertibleCode.IsPerSymbolAccessOptimal :=
    isPerSymbolAccessOptimal_parallelBlockConvertibleCode_self (by omega) (by omega) (by omega)
      isParallelBlockReconstructible_galoisSixteenParityMatrix
  exact ⟨hopt, by rw [hopt.isAccessOptimal.accessCost_eq, optimalAccessCost_of_le (by omega)]⟩

end GaloisFieldSixteenExample

end Papers.arxiv_2508_06219
