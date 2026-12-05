module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oliver Daisey, Yue Ren, Yuvraj Singh,
   "Embedding polynomial systems into vertically parametrised families: A case study on
   ODEbase", arXiv:2501.00156 (v1), https://arxiv.org/abs/2501.00156. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Field.Rat
public import Mathlib.Algebra.Order.Ring.Rat
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Sort
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Papers.arxiv_2501_00156.LaurentSystem

import Mathlib.Algebra.Order.Field.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Macaulay Matrices and Minor-Based Embedding Scores

Formalization of Macaulay matrices, trivial and nontrivial minors, minor-based embedding features
and scores, positivity of minor counts for full-row-rank matrices, and the worked two-embedding
score comparison from Sections 2.3 and 3.1 of Oliver Daisey, Yue Ren, and Yuvraj Singh,
*Embedding polynomial systems into vertically parametrised families: A case study on ODEbase*
(`arXiv:2501.00156v1`).

## Main declarations

- **Macaulay matrix and minors**: `macaulayMatrix`, `macaulayMatrix_apply`, `minorMatrix`,
  `minorMatrix_def`, `minorMatrix_apply`, `minorDet`, `minorDet_def`, `IsNontrivialMinor`,
  `isNontrivialMinor_iff`, `isNontrivialMinor_iff_exists_equiv`, `IsTrivialMinor`,
  `isTrivialMinor_iff`, `minorDet_eq_zero_of_isTrivialMinor`.
- **Minor counts and scores**: `numMinors`, `numMinors_def`, `numMinors_eq_choose`,
  `numZeroMinors`, `numNontrivialMinors`, `numNontrivialZeroMinors`, `scoreS`, `scoreS0`,
  `scoreS0Nt`, `scoreR0`, `scoreR0Nt`, monotonicity bounds, and column-permutation invariance.
- **Full-row-rank positivity**: `exists_minorDet_ne_zero_of_linearIndependent`,
  `numNontrivialMinors_pos_of_linearIndependent`, `numMinors_pos_of_linearIndependent`.
- **Canonical two-embedding systems and score table**: `embeddingSuppF`, `embeddingSuppG`,
  `embeddingSysF`, `embeddingSysG`, `exMacF`, `exMacG`, `macaulayMatrix_embeddingSysF`,
  `macaulayMatrix_embeddingSysG`, exact feature and score theorems, `scoreR0Nt_exMacF`, and
  `scoreR0Nt_exMacF_ne_one`.

## Source correspondence

References to `arXiv:2501.00156v1`:
- Section 2.2, Example 2.6 (`\label{ex:embedding}`): `embeddingSuppF`, `embeddingSuppG`,
  `embeddingSysF`, `embeddingSysG`.
- Section 2.3, Definition 2.9 (`\label{def:macaulayMatrix}`): `macaulayMatrix`, `minorMatrix`,
  `minorDet`, `IsNontrivialMinor`, `IsTrivialMinor`.
- Section 2.3, Lemma 2.10 (`\label{lem:trivialMinors}`): `minorDet_eq_zero_of_isTrivialMinor`.
- Section 3.1, Definition 3.1 (`\label{def:featuresAndScores}`): `numMinors`, `numZeroMinors`,
  `numNontrivialMinors`, `numNontrivialZeroMinors`, `scoreS`, `scoreS0`, `scoreS0Nt`, `scoreR0`,
  `scoreR0Nt`, `exists_minorDet_ne_zero_of_linearIndependent`,
  `numNontrivialMinors_pos_of_linearIndependent`, `numMinors_pos_of_linearIndependent`.
- Section 3.1, Example 3.2 (`\label{ex:embeddingScores}`): `exMacF`, `exMacG`,
  `macaulayMatrix_embeddingSysF`, `macaulayMatrix_embeddingSysG`, `numMinors_exMacF`–
  `scoreR0Nt_exMacG`, `scoreR0Nt_exMacF_ne_one`.
-/

public section

namespace Papers.arxiv_2501_00156

open Equiv Equiv.Perm Finset

/-! ### Macaulay matrices and minors -/

/-- The Macaulay matrix of a Laurent polynomial system `F` with respect to exponent family `S`. -/
def macaulayMatrix {K : Type*} [CommSemiring K] {k m n : ℕ} (S : Fin m → Fin n → ℤ)
    (F : Fin k → MvLaurent n K) : Matrix (Fin k) (Fin m) K :=
  Matrix.of fun i j ↦ (F i).coeff (S j)

@[simp]
theorem macaulayMatrix_apply {K : Type*} [CommSemiring K] {k m n : ℕ}
    (S : Fin m → Fin n → ℤ) (F : Fin k → MvLaurent n K) (i : Fin k) (j : Fin m) :
    macaulayMatrix S F i j = (F i).coeff (S j) := by rfl

section BasicMinor

variable {K : Type*} {k m : ℕ}

/-- The `k × k` submatrix of `A` formed by selecting columns in `J` in increasing order. -/
def minorMatrix (A : Matrix (Fin k) (Fin m) K) (J : Finset (Fin m)) (hJ : J.card = k) :
    Matrix (Fin k) (Fin k) K :=
  A.submatrix id (J.orderEmbOfFin hJ)

theorem minorMatrix_def (A : Matrix (Fin k) (Fin m) K) (J : Finset (Fin m)) (hJ : J.card = k) :
    minorMatrix A J hJ = A.submatrix id (J.orderEmbOfFin hJ) := by rfl

@[simp]
theorem minorMatrix_apply (A : Matrix (Fin k) (Fin m) K) (J : Finset (Fin m))
    (hJ : J.card = k) (i j : Fin k) :
    minorMatrix A J hJ i j = A i (J.orderEmbOfFin hJ j) := by rfl

/-- Total number of `k × k` minors of a `k × m` matrix. -/
def numMinors (_ : Matrix (Fin k) (Fin m) K) : ℕ :=
  ((Finset.univ : Finset (Fin m)).powersetCard k).card

theorem numMinors_def (A : Matrix (Fin k) (Fin m) K) :
    numMinors A = ((Finset.univ : Finset (Fin m)).powersetCard k).card := by rfl

@[simp]
theorem numMinors_eq_choose (A : Matrix (Fin k) (Fin m) K) :
    numMinors A = m.choose k := by
  simp [numMinors]

theorem numMinors_submatrix_id (A : Matrix (Fin k) (Fin m) K) (e : Perm (Fin m)) :
    numMinors (A.submatrix id e) = numMinors A := by
  simp [numMinors]

/-- Support-size score `S(A) = -M(A)`. -/
def scoreS (A : Matrix (Fin k) (Fin m) K) : ℤ :=
  -(numMinors A : ℤ)

theorem scoreS_def (A : Matrix (Fin k) (Fin m) K) :
    scoreS A = -(numMinors A : ℤ) := by rfl

@[simp]
theorem scoreS_submatrix_id (A : Matrix (Fin k) (Fin m) K) (e : Perm (Fin m)) :
    scoreS (A.submatrix id e) = scoreS A := by
  simp [scoreS]

end BasicMinor

section ZeroMinor

variable {K : Type*} [Zero K] {k m : ℕ}

/-- A `k × k` minor of `A` on columns `J` is nontrivial if some bijection from rows to `J`
yields nonzero matrix entries everywhere. -/
def IsNontrivialMinor (A : Matrix (Fin k) (Fin m) K) (J : Finset (Fin m)) (hJ : J.card = k) :
    Prop :=
  ∃ σ : Perm (Fin k), ∀ i : Fin k, A i (J.orderEmbOfFin hJ (σ i)) ≠ 0

theorem isNontrivialMinor_iff (A : Matrix (Fin k) (Fin m) K) (J : Finset (Fin m))
    (hJ : J.card = k) :
    IsNontrivialMinor A J hJ ↔
      ∃ σ : Perm (Fin k), ∀ i : Fin k, A i (J.orderEmbOfFin hJ (σ i)) ≠ 0 := by rfl

/-- Equivalence between `IsNontrivialMinor` and an explicit bijection `Fin k ≃ J`. -/
theorem isNontrivialMinor_iff_exists_equiv (A : Matrix (Fin k) (Fin m) K) (J : Finset (Fin m))
    (hJ : J.card = k) :
    IsNontrivialMinor A J hJ ↔ ∃ e : Fin k ≃ J, ∀ i : Fin k, A i (e i) ≠ 0 := by
  refine ⟨fun ⟨σ, hσ⟩ ↦ ⟨σ.trans (J.orderIsoOfFin hJ).toEquiv,
    fun i ↦ by simpa [Finset.coe_orderIsoOfFin_apply] using hσ i⟩, fun ⟨e, he⟩ ↦ ?_⟩
  refine ⟨e.trans (J.orderIsoOfFin hJ).toEquiv.symm, fun i ↦ ?_⟩
  rw [← Finset.coe_orderIsoOfFin_apply]
  simpa using he i

/-- A `k × k` minor of `A` on columns `J` is trivial if it is not nontrivial. -/
def IsTrivialMinor (A : Matrix (Fin k) (Fin m) K) (J : Finset (Fin m)) (hJ : J.card = k) :
    Prop :=
  ¬ IsNontrivialMinor A J hJ

theorem isTrivialMinor_iff (A : Matrix (Fin k) (Fin m) K) (J : Finset (Fin m))
    (hJ : J.card = k) :
    IsTrivialMinor A J hJ ↔ ¬ IsNontrivialMinor A J hJ := by rfl

/-- Number of nontrivial `k × k` minors of `A`. -/
noncomputable def numNontrivialMinors (A : Matrix (Fin k) (Fin m) K) : ℕ :=
  (@Finset.filter _ (fun J ↦ ∃ hJ : J.card = k, IsNontrivialMinor A J hJ)
    (Classical.decPred _) ((Finset.univ : Finset (Fin m)).powersetCard k)).card

theorem numNontrivialMinors_def (A : Matrix (Fin k) (Fin m) K) :
    numNontrivialMinors A =
      (@Finset.filter _ (fun J ↦ ∃ hJ : J.card = k, IsNontrivialMinor A J hJ)
        (Classical.decPred _) ((Finset.univ : Finset (Fin m)).powersetCard k)).card := by rfl

/-- The number of nontrivial minors does not exceed the total number of minors. -/
theorem numNontrivialMinors_le_numMinors (A : Matrix (Fin k) (Fin m) K) :
    numNontrivialMinors A ≤ numMinors A :=
  @Finset.card_filter_le _ ((Finset.univ : Finset (Fin m)).powersetCard k) _ (Classical.decPred _)

end ZeroMinor

section CommRingMinor

variable {K : Type*} [CommRing K] {k m : ℕ}

/-- The determinant of the `k × k` minor of `A` selected by column set `J`. -/
def minorDet (A : Matrix (Fin k) (Fin m) K) (J : Finset (Fin m)) (hJ : J.card = k) : K :=
  (minorMatrix A J hJ).det

theorem minorDet_def (A : Matrix (Fin k) (Fin m) K) (J : Finset (Fin m)) (hJ : J.card = k) :
    minorDet A J hJ = (minorMatrix A J hJ).det := by rfl

/-- Every trivial `k × k` minor has determinant zero. -/
theorem minorDet_eq_zero_of_isTrivialMinor (A : Matrix (Fin k) (Fin m) K) {J : Finset (Fin m)}
    (hJ : J.card = k) (ht : IsTrivialMinor A J hJ) : minorDet A J hJ = 0 := by
  rw [minorDet_def, Matrix.det_apply']
  refine Finset.sum_eq_zero fun σ _ ↦ ?_
  have hnot : ¬ ∀ j : Fin k, A j (J.orderEmbOfFin hJ (σ⁻¹ j)) ≠ 0 :=
    fun hall ↦ ht ⟨σ⁻¹, hall⟩
  push Not at hnot
  rcases hnot with ⟨j, hj⟩
  have hprod : ∏ i : Fin k, A (σ i) (J.orderEmbOfFin hJ i) = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ (σ⁻¹ j)) (by simpa using hj)
  simp [hprod]

/-- Number of `k × k` minors of `A` whose determinant vanishes. -/
noncomputable def numZeroMinors (A : Matrix (Fin k) (Fin m) K) : ℕ :=
  (@Finset.filter _ (fun J ↦ ∃ hJ : J.card = k, minorDet A J hJ = 0)
    (Classical.decPred _) ((Finset.univ : Finset (Fin m)).powersetCard k)).card

theorem numZeroMinors_def (A : Matrix (Fin k) (Fin m) K) :
    numZeroMinors A =
      (@Finset.filter _ (fun J ↦ ∃ hJ : J.card = k, minorDet A J hJ = 0)
        (Classical.decPred _) ((Finset.univ : Finset (Fin m)).powersetCard k)).card := by rfl

/-- Number of nontrivial `k × k` minors of `A` whose determinant vanishes. -/
noncomputable def numNontrivialZeroMinors (A : Matrix (Fin k) (Fin m) K) : ℕ :=
  (@Finset.filter _
    (fun J ↦ ∃ hJ : J.card = k, IsNontrivialMinor A J hJ ∧ minorDet A J hJ = 0)
    (Classical.decPred _) ((Finset.univ : Finset (Fin m)).powersetCard k)).card

theorem numNontrivialZeroMinors_def (A : Matrix (Fin k) (Fin m) K) :
    numNontrivialZeroMinors A =
      (@Finset.filter _
        (fun J ↦ ∃ hJ : J.card = k, IsNontrivialMinor A J hJ ∧ minorDet A J hJ = 0)
        (Classical.decPred _) ((Finset.univ : Finset (Fin m)).powersetCard k)).card := by rfl

/-- Every nontrivial zero minor is a zero minor. -/
theorem numNontrivialZeroMinors_le_numZeroMinors (A : Matrix (Fin k) (Fin m) K) :
    numNontrivialZeroMinors A ≤ numZeroMinors A := by
  classical
  refine Finset.card_le_card fun J hJ ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_powersetCard] at hJ ⊢
  exact ⟨hJ.1, hJ.2.1, hJ.2.2.2⟩

/-- Every nontrivial zero minor is a nontrivial minor. -/
theorem numNontrivialZeroMinors_le_numNontrivialMinors (A : Matrix (Fin k) (Fin m) K) :
    numNontrivialZeroMinors A ≤ numNontrivialMinors A := by
  classical
  refine Finset.card_le_card fun J hJ ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_powersetCard] at hJ ⊢
  exact ⟨hJ.1, hJ.2.1, hJ.2.2.1⟩

/-- The number of zero minors does not exceed the total number of minors. -/
theorem numZeroMinors_le_numMinors (A : Matrix (Fin k) (Fin m) K) :
    numZeroMinors A ≤ numMinors A :=
  @Finset.card_filter_le _ ((Finset.univ : Finset (Fin m)).powersetCard k) _ (Classical.decPred _)

/-- If `A` has at least one nonvanishing `k × k` minor, then `0 < numNontrivialMinors A`. -/
theorem numNontrivialMinors_pos_of_exists_minorDet_ne_zero (A : Matrix (Fin k) (Fin m) K)
    (h : ∃ (J : Finset (Fin m)) (hJ : J.card = k), minorDet A J hJ ≠ 0) :
    0 < numNontrivialMinors A := by
  classical
  rcases h with ⟨J, hJ, hdet⟩
  have hnt : IsNontrivialMinor A J hJ := by
    by_contra ht
    exact hdet (minorDet_eq_zero_of_isTrivialMinor A hJ ht)
  refine Finset.card_pos.mpr ⟨J, ?_⟩
  simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and]
  exact ⟨hJ, hJ, hnt⟩

end CommRingMinor

/-! ### Column-permutation invariance and scores -/

private def permRestrict {m : ℕ} (e : Perm (Fin m)) (J : Finset (Fin m)) :
    J.map e.symm.toEmbedding ≃ J where
  toFun x := ⟨e x.1, by rcases Finset.mem_map.mp x.2 with ⟨y, hy, hyx⟩; simpa [← hyx] using hy⟩
  invFun y := ⟨e.symm y.1, Finset.mem_map.mpr ⟨y.1, y.2, rfl⟩⟩
  left_inv x := Subtype.ext (e.symm_apply_apply x.1)
  right_inv y := Subtype.ext (e.apply_symm_apply y.1)

private lemma minorDet_submatrix_perm_eq_zero_iff {K : Type*} [CommRing K] {k m : ℕ}
    (A : Matrix (Fin k) (Fin m) K) (e : Perm (Fin m)) (J : Finset (Fin m)) (hJ : J.card = k) :
    minorDet (A.submatrix id e) (J.map e.symm.toEmbedding) (by simp [hJ]) = 0 ↔
      minorDet A J hJ = 0 := by
  let J' := J.map e.symm.toEmbedding
  have hJ' : J'.card = k := by simp [J', hJ]
  let σ : Perm (Fin k) :=
    ((J'.orderIsoOfFin hJ').toEquiv.trans (permRestrict e J)).trans
      (J.orderIsoOfFin hJ).toEquiv.symm
  have hmat : minorMatrix (A.submatrix id e) J' hJ' = (minorMatrix A J hJ).submatrix id σ := by
    ext i j
    have hcol : e (J'.orderEmbOfFin hJ' j) = J.orderEmbOfFin hJ (σ j) := by
      change e (J'.orderEmbOfFin hJ' j) =
        ((J.orderIsoOfFin hJ) ((J.orderIsoOfFin hJ).toEquiv.symm
          (permRestrict e J (J'.orderIsoOfFin hJ' j))) : Fin m)
      simp [permRestrict, Finset.coe_orderIsoOfFin_apply]
    simp only [minorMatrix_apply, Matrix.submatrix_apply, id_eq]
    rw [hcol]
  rw [minorDet_def, minorDet_def, hmat, Matrix.det_permute']
  rcases Int.units_eq_one_or (Perm.sign σ) with hσ | hσ <;> simp [hσ]

private lemma isNontrivialMinor_submatrix_perm_iff {K : Type*} [Zero K] {k m : ℕ}
    (A : Matrix (Fin k) (Fin m) K) (e : Perm (Fin m)) (J : Finset (Fin m)) (hJ : J.card = k) :
    IsNontrivialMinor (A.submatrix id e) (J.map e.symm.toEmbedding) (by simp [hJ]) ↔
      IsNontrivialMinor A J hJ := by
  rw [isNontrivialMinor_iff_exists_equiv, isNontrivialMinor_iff_exists_equiv]
  exact ⟨fun ⟨f, hf⟩ ↦ ⟨f.trans (permRestrict e J), fun i ↦ by simpa [permRestrict] using hf i⟩,
    fun ⟨f, hf⟩ ↦ ⟨f.trans (permRestrict e J).symm, fun i ↦ by simpa [permRestrict] using hf i⟩⟩

private lemma card_filter_powersetCard_submatrix_perm {m k : ℕ} (e : Perm (Fin m))
    (P Q : ∀ J : Finset (Fin m), J.card = k → Prop)
    (hPQ : ∀ J (hJ : J.card = k), P (J.map e.symm.toEmbedding) (by simp [hJ]) ↔ Q J hJ) :
    (@Finset.filter _ (fun J ↦ ∃ hJ : J.card = k, P J hJ)
      (Classical.decPred _) ((Finset.univ : Finset (Fin m)).powersetCard k)).card =
    (@Finset.filter _ (fun J ↦ ∃ hJ : J.card = k, Q J hJ)
      (Classical.decPred _) ((Finset.univ : Finset (Fin m)).powersetCard k)).card := by
  classical
  symm
  refine Finset.card_bij (fun J _ ↦ J.map e.symm.toEmbedding)
    (fun J hJ ↦ by
      simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and] at hJ ⊢
      exact ⟨by simp [hJ.1], by simp [hJ.1], (hPQ J hJ.1).mpr hJ.2.2⟩)
    (fun _ _ _ _ hmap ↦ Finset.map_injective e.symm.toEmbedding hmap) fun J' hJ' ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and] at hJ'
  refine ⟨J'.map e.toEmbedding, ?_, by ext x; simp⟩
  have hcard : (J'.map e.toEmbedding).card = k := by simp [hJ'.1]
  have hmap : (J'.map e.toEmbedding).map e.symm.toEmbedding = J' := by ext x; simp
  simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and]
  exact ⟨hcard, hcard, (hPQ (J'.map e.toEmbedding) hcard).mp (by simpa [hmap] using hJ'.2.2)⟩

@[simp]
theorem numNontrivialMinors_submatrix_id {K : Type*} [Zero K] {k m : ℕ}
    (A : Matrix (Fin k) (Fin m) K) (e : Perm (Fin m)) :
    numNontrivialMinors (A.submatrix id e) = numNontrivialMinors A :=
  card_filter_powersetCard_submatrix_perm e
    (fun J hJ ↦ IsNontrivialMinor (A.submatrix id e) J hJ)
    (fun J hJ ↦ IsNontrivialMinor A J hJ)
    (fun J hJ ↦ isNontrivialMinor_submatrix_perm_iff A e J hJ)

section Scores

variable {K : Type*} [CommRing K] {k m : ℕ}

@[simp]
theorem numZeroMinors_submatrix_id (A : Matrix (Fin k) (Fin m) K) (e : Perm (Fin m)) :
    numZeroMinors (A.submatrix id e) = numZeroMinors A :=
  card_filter_powersetCard_submatrix_perm e
    (fun J hJ ↦ minorDet (A.submatrix id e) J hJ = 0)
    (fun J hJ ↦ minorDet A J hJ = 0)
    (fun J hJ ↦ minorDet_submatrix_perm_eq_zero_iff A e J hJ)

@[simp]
theorem numNontrivialZeroMinors_submatrix_id (A : Matrix (Fin k) (Fin m) K) (e : Perm (Fin m)) :
    numNontrivialZeroMinors (A.submatrix id e) = numNontrivialZeroMinors A :=
  card_filter_powersetCard_submatrix_perm e
    (fun J hJ ↦ IsNontrivialMinor (A.submatrix id e) J hJ ∧ minorDet (A.submatrix id e) J hJ = 0)
    (fun J hJ ↦ IsNontrivialMinor A J hJ ∧ minorDet A J hJ = 0)
    (fun J hJ ↦ and_congr (isNontrivialMinor_submatrix_perm_iff A e J hJ)
      (minorDet_submatrix_perm_eq_zero_iff A e J hJ))

/-- Zero-minor count score `S₀(A) = M₀(A)`. -/
noncomputable def scoreS0 (A : Matrix (Fin k) (Fin m) K) : ℕ :=
  numZeroMinors A

theorem scoreS0_def (A : Matrix (Fin k) (Fin m) K) :
    scoreS0 A = numZeroMinors A := by rfl

/-- Nontrivial zero-minor count score `S₀^{nt}(A) = M₀^{nt}(A)`. -/
noncomputable def scoreS0Nt (A : Matrix (Fin k) (Fin m) K) : ℕ :=
  numNontrivialZeroMinors A

theorem scoreS0Nt_def (A : Matrix (Fin k) (Fin m) K) :
    scoreS0Nt A = numNontrivialZeroMinors A := by rfl

/-- Zero-minor ratio score `R₀(A) = M₀(A) / M(A)`. -/
noncomputable def scoreR0 (A : Matrix (Fin k) (Fin m) K) : ℚ :=
  (numZeroMinors A : ℚ) / (numMinors A : ℚ)

theorem scoreR0_def (A : Matrix (Fin k) (Fin m) K) :
    scoreR0 A = (numZeroMinors A : ℚ) / (numMinors A : ℚ) := by rfl

/-- Nontrivial zero-minor ratio score `R₀^{nt}(A) = M₀^{nt}(A) / M^{nt}(A)`. -/
noncomputable def scoreR0Nt (A : Matrix (Fin k) (Fin m) K) : ℚ :=
  (numNontrivialZeroMinors A : ℚ) / (numNontrivialMinors A : ℚ)

theorem scoreR0Nt_def (A : Matrix (Fin k) (Fin m) K) :
    scoreR0Nt A = (numNontrivialZeroMinors A : ℚ) / (numNontrivialMinors A : ℚ) := by rfl

@[simp]
theorem scoreS0_submatrix_id (A : Matrix (Fin k) (Fin m) K) (e : Perm (Fin m)) :
    scoreS0 (A.submatrix id e) = scoreS0 A := by
  simp [scoreS0]

@[simp]
theorem scoreS0Nt_submatrix_id (A : Matrix (Fin k) (Fin m) K) (e : Perm (Fin m)) :
    scoreS0Nt (A.submatrix id e) = scoreS0Nt A := by
  simp [scoreS0Nt]

@[simp]
theorem scoreR0_submatrix_id (A : Matrix (Fin k) (Fin m) K) (e : Perm (Fin m)) :
    scoreR0 (A.submatrix id e) = scoreR0 A := by
  simp [scoreR0]

@[simp]
theorem scoreR0Nt_submatrix_id (A : Matrix (Fin k) (Fin m) K) (e : Perm (Fin m)) :
    scoreR0Nt (A.submatrix id e) = scoreR0Nt A := by
  simp [scoreR0Nt]

/-- `scoreR0 A` is nonnegative. -/
theorem scoreR0_nonneg (A : Matrix (Fin k) (Fin m) K) : 0 ≤ scoreR0 A := by
  rw [scoreR0_def]
  positivity

/-- When `k ≤ m`, `scoreR0 A ≤ 1`. -/
theorem scoreR0_le_one (A : Matrix (Fin k) (Fin m) K) (hk : k ≤ m) : scoreR0 A ≤ 1 := by
  rw [scoreR0_def, div_le_one (by exact_mod_cast (by simpa using Nat.choose_pos hk))]
  exact_mod_cast numZeroMinors_le_numMinors A

/-- `scoreR0Nt A` is nonnegative. -/
theorem scoreR0Nt_nonneg (A : Matrix (Fin k) (Fin m) K) : 0 ≤ scoreR0Nt A := by
  rw [scoreR0Nt_def]
  positivity

/-- When `0 < numNontrivialMinors A`, `scoreR0Nt A ≤ 1`. -/
theorem scoreR0Nt_le_one (A : Matrix (Fin k) (Fin m) K) (hnt : 0 < numNontrivialMinors A) :
    scoreR0Nt A ≤ 1 := by
  rw [scoreR0Nt_def, div_le_one (by exact_mod_cast hnt)]
  exact_mod_cast numNontrivialZeroMinors_le_numNontrivialMinors A

end Scores

/-! ### Nonvanishing minors for matrices with linearly independent rows -/

section FullRowRank

open scoped Matrix

/-- A `k × m` matrix over a field with `K`-linearly independent rows admits a nonvanishing `k × k`
minor. -/
theorem exists_minorDet_ne_zero_of_linearIndependent {K : Type*} [Field K] {k m : ℕ}
    (A : Matrix (Fin k) (Fin m) K) (hA : LinearIndependent K A) :
    ∃ (J : Finset (Fin m)) (hJ : J.card = k), minorDet A J hJ ≠ 0 := by
  classical
  have hrank_T : Aᵀ.rank = k := by
    rw [Matrix.rank, Matrix.range_mulVecLin]
    have hcol : Aᵀ.col = A := by rfl
    rw [hcol, finrank_span_eq_card hA, Fintype.card_fin]
  have hrank : A.rank = k := by
    rw [← Matrix.rank_transpose, hrank_T]
  have hspan : Submodule.span K (Set.range A.col) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [← Matrix.range_mulVecLin, ← Matrix.rank, hrank, Module.finrank_fin_fun]
  obtain ⟨b, hb_sub, hb_span, hb_li⟩ := exists_linearIndependent K (Set.range A.col)
  rw [hspan] at hb_span
  have hb_fin : b.Finite := (Set.finite_range A.col).subset hb_sub
  let _ : Fintype b := hb_fin.fintype
  have hb_card : Fintype.card b = k := by
    have h1 := finrank_span_eq_card hb_li
    rw [Subtype.range_coe_subtype, Set.ofPred_mem_eq, hb_span, finrank_top,
      Module.finrank_fin_fun] at h1
    exact h1.symm
  have hchoose : ∀ v : b, ∃ j : Fin m, A.col j = v.1 := fun v ↦ hb_sub v.2
  let idx : b → Fin m := fun v ↦ (hchoose v).choose
  have hidx_spec : ∀ v : b, A.col (idx v) = v.1 := fun v ↦ (hchoose v).choose_spec
  have hidx_inj : Function.Injective idx := fun v₁ v₂ h ↦ Subtype.ext <| by
    rw [← hidx_spec v₁, ← hidx_spec v₂, h]
  let J : Finset (Fin m) := Finset.univ.image idx
  have hJ : J.card = k := by
    rw [Finset.card_image_of_injective _ hidx_inj, Finset.card_univ, hb_card]
  refine ⟨J, hJ, ?_⟩
  let M : Matrix (Fin k) (Fin k) K := minorMatrix A J hJ
  let e_idx : b ≃ J := Equiv.ofBijective
    (fun v ↦ ⟨idx v, Finset.mem_image_of_mem idx (Finset.mem_univ v)⟩)
    ⟨fun v₁ v₂ h ↦ hidx_inj (congrArg Subtype.val h), fun y ↦ by
      rcases Finset.mem_image.mp y.2 with ⟨v, _, hv⟩
      exact ⟨v, Subtype.ext hv⟩⟩
  let e : Fin k ≃ b := (J.orderIsoOfFin hJ).toEquiv.trans e_idx.symm
  have hM_col : M.col = ((↑) : b → Fin k → K) ∘ e := by
    funext j i
    have hj : idx (e j) = J.orderEmbOfFin hJ j := by
      have h1 : idx (e j) = (J.orderIsoOfFin hJ j : Fin m) :=
        congrArg Subtype.val (e_idx.apply_symm_apply (J.orderIsoOfFin hJ j))
      simpa [Finset.coe_orderIsoOfFin_apply] using h1
    have hspec := congrFun (hidx_spec (e j)) i
    simpa [M, Matrix.col, minorMatrix_apply, hj] using hspec
  have hM_li : LinearIndependent K M.col := by
    rw [hM_col]
    exact hb_li.comp e e.injective
  have hker : LinearMap.ker M.mulVecLin = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro v hv
    have hsum : ∑ j : Fin k, v j • M.col j = 0 := by
      ext i
      have hi : (M.mulVecLin v) i = 0 := congrFun (LinearMap.mem_ker.mp hv) i
      simpa [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.col, mul_comm,
        Finset.sum_apply] using hi
    funext j
    exact Fintype.linearIndependent_iff.mp hM_li v hsum j
  have hinj : Function.Injective M.mulVecLin := LinearMap.ker_eq_bot.mp hker
  have hbij : Function.Bijective M.mulVecLin :=
    ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
  let eM : (Fin k → K) ≃ₗ[K] (Fin k → K) := LinearEquiv.ofBijective M.mulVecLin hbij
  let N : Matrix (Fin k) (Fin k) K := LinearMap.toMatrix' eM.symm.toLinearMap
  have hNM : N * M = 1 := by
    apply Matrix.toLin'.injective
    rw [Matrix.toLin'_mul, Matrix.toLin'_one, Matrix.toLin'_toMatrix']
    apply LinearMap.ext
    intro v
    exact eM.symm_apply_apply v
  exact Matrix.det_ne_zero_of_left_inverse hNM

/-- A `k × m` matrix over a field with `K`-linearly independent rows has at least one nontrivial
`k × k` minor. -/
theorem numNontrivialMinors_pos_of_linearIndependent {K : Type*} [Field K] {k m : ℕ}
    (A : Matrix (Fin k) (Fin m) K) (hA : LinearIndependent K A) :
    0 < numNontrivialMinors A :=
  numNontrivialMinors_pos_of_exists_minorDet_ne_zero A
    (exists_minorDet_ne_zero_of_linearIndependent A hA)

/-- A `k × m` matrix over a field with `K`-linearly independent rows has at least one `k × k`
minor. -/
theorem numMinors_pos_of_linearIndependent {K : Type*} [Field K] {k m : ℕ}
    (A : Matrix (Fin k) (Fin m) K) (hA : LinearIndependent K A) :
    0 < numMinors A :=
  lt_of_lt_of_le (numNontrivialMinors_pos_of_linearIndependent A hA)
    (numNontrivialMinors_le_numMinors A)

end FullRowRank

/-! ### Worked example of two vertical embeddings -/

private lemma pair_minor_char {K : Type*} [CommRing K] {m : ℕ}
    (A : Matrix (Fin 2) (Fin m) K) {a b : Fin m} (hab : a < b)
    (hcard : ({a, b} : Finset (Fin m)).card = 2) :
    minorDet A {a, b} hcard = A 0 a * A 1 b - A 0 b * A 1 a ∧
    (IsNontrivialMinor A {a, b} hcard ↔
      (A 0 a ≠ 0 ∧ A 1 b ≠ 0) ∨ (A 0 b ≠ 0 ∧ A 1 a ≠ 0)) := by
  let f : Fin 2 → Fin m := fun i ↦ if i = 0 then a else b
  have hf_mem : ∀ x, f x ∈ ({a, b} : Finset (Fin m)) := fun x ↦ by fin_cases x <;> simp [f]
  have hf_mono : StrictMono f := fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all [f]
  have huniq := Finset.orderEmbOfFin_unique hcard hf_mem hf_mono
  have h0 : ({a, b} : Finset (Fin m)).orderEmbOfFin hcard 0 = a := by simp [← huniq, f]
  have h1 : ({a, b} : Finset (Fin m)).orderEmbOfFin hcard 1 = b := by simp [← huniq, f]
  refine ⟨by rw [minorDet_def, Matrix.det_fin_two]; simp [minorMatrix_apply, h0, h1],
    fun ⟨σ, hσ⟩ ↦ ?_, ?_⟩
  · have hσ0 := hσ 0
    have hσ1 := hσ 1
    rcases Fin.exists_fin_two.mp ⟨σ 0, rfl⟩ with h0' | h0' <;>
      rcases Fin.exists_fin_two.mp ⟨σ 1, rfl⟩ with h1' | h1'
    · exact False.elim (by have := σ.injective (h0'.trans h1'.symm); omega)
    · rw [h0', h0] at hσ0; rw [h1', h1] at hσ1; exact Or.inl ⟨hσ0, hσ1⟩
    · rw [h0', h1] at hσ0; rw [h1', h0] at hσ1; exact Or.inr ⟨hσ0, hσ1⟩
    · exact False.elim (by have := σ.injective (h0'.trans h1'.symm); omega)
  · rintro (⟨ha, hb⟩ | ⟨hb, ha⟩)
    · exact ⟨1, fun i ↦ by fin_cases i <;> simp [h0, h1, ha, hb]⟩
    · exact ⟨Equiv.swap 0 1, fun i ↦ by fin_cases i <;> simp [h0, h1, ha, hb]⟩

private lemma card_filter_powersetCard_two_eq_pairs {m : ℕ}
    (P : ∀ J : Finset (Fin m), J.card = 2 → Prop) (Q : Fin m → Fin m → Prop)
    [DecidablePred fun p : Fin m × Fin m ↦ p.1 < p.2 ∧ Q p.1 p.2]
    (hPQ : ∀ {a b : Fin m} (hab : a < b), P {a, b} (Finset.card_pair hab.ne) ↔ Q a b) :
    (@Finset.filter _ (fun J ↦ ∃ hJ : J.card = 2, P J hJ)
      (Classical.decPred _) ((Finset.univ : Finset (Fin m)).powersetCard 2)).card =
    ((Finset.univ : Finset (Fin m × Fin m)).filter fun p ↦ p.1 < p.2 ∧ Q p.1 p.2).card := by
  classical
  symm
  refine Finset.card_bij (fun p _ ↦ ({p.1, p.2} : Finset (Fin m)))
    (fun ⟨a, b⟩ hp ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, Finset.mem_powersetCard,
        Finset.subset_univ, true_and] at hp ⊢
      exact ⟨Finset.card_pair hp.1.ne, Finset.card_pair hp.1.ne, (hPQ hp.1).mpr hp.2⟩) ?_ ?_
  · rintro ⟨a₁, b₁⟩ hp₁ ⟨a₂, b₂⟩ hp₂ hpair
    have h1 : a₁ < b₁ := (Finset.mem_filter.mp hp₁).2.1
    have h2 : a₂ < b₂ := (Finset.mem_filter.mp hp₂).2.1
    have hpair' : ({a₁, b₁} : Finset (Fin m)) = {a₂, b₂} := hpair
    have ha₁ : a₁ = a₂ ∨ a₁ = b₂ := by
      simpa using (by rw [← hpair']; simp : a₁ ∈ ({a₂, b₂} : Finset (Fin m)))
    have hb₁ : b₁ = a₂ ∨ b₁ = b₂ := by
      simpa using (by rw [← hpair']; simp : b₁ ∈ ({a₂, b₂} : Finset (Fin m)))
    rcases ha₁ with rfl | rfl <;> rcases hb₁ with rfl | rfl
    · exact False.elim (lt_irrefl _ h1)
    · rfl
    · exact False.elim (lt_asymm h1 h2)
    · exact False.elim (lt_irrefl _ h1)
  · intro J hJ
    simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and] at hJ
    rcases hJ with ⟨hcard, _, hp⟩
    let a := J.orderEmbOfFin hcard 0
    let b := J.orderEmbOfFin hcard 1
    have hab : a < b := (J.orderEmbOfFin hcard).strictMono (by decide)
    have hJeq : J = {a, b} := (Finset.eq_of_subset_of_card_le
      (fun x hx ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> exact Finset.orderEmbOfFin_mem J hcard _)
      (by rw [hcard, Finset.card_pair hab.ne])).symm
    obtain ⟨_, hp_ab⟩ : ∃ h : ({a, b} : Finset (Fin m)).card = 2, P {a, b} h :=
      hJeq ▸ ⟨hcard, hp⟩
    refine ⟨(a, b), ?_, hJeq.symm⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨hab, (hPQ hab).mp hp_ab⟩

/-- Support exponents for `embeddingSysF`: `x₁², x₂², x₁, 1`. -/
def embeddingSuppF : Fin 4 → Fin 2 → ℤ
  | 0 => ![2, 0]
  | 1 => ![0, 2]
  | 2 => ![1, 0]
  | 3 => ![0, 0]

@[simp] theorem embeddingSuppF_zero : embeddingSuppF 0 = ![2, 0] := by rfl
@[simp] theorem embeddingSuppF_one : embeddingSuppF 1 = ![0, 2] := by rfl
@[simp] theorem embeddingSuppF_two : embeddingSuppF 2 = ![1, 0] := by rfl
@[simp] theorem embeddingSuppF_three : embeddingSuppF 3 = ![0, 0] := by rfl

/-- Support exponents for `embeddingSysG`: `x₁², x₂², x₁, x₁² x₂, x₂³, x₂`. -/
def embeddingSuppG : Fin 6 → Fin 2 → ℤ
  | 0 => ![2, 0]
  | 1 => ![0, 2]
  | 2 => ![1, 0]
  | 3 => ![2, 1]
  | 4 => ![0, 3]
  | 5 => ![0, 1]

@[simp] theorem embeddingSuppG_zero : embeddingSuppG 0 = ![2, 0] := by rfl
@[simp] theorem embeddingSuppG_one : embeddingSuppG 1 = ![0, 2] := by rfl
@[simp] theorem embeddingSuppG_two : embeddingSuppG 2 = ![1, 0] := by rfl
@[simp] theorem embeddingSuppG_three : embeddingSuppG 3 = ![2, 1] := by rfl
@[simp] theorem embeddingSuppG_four : embeddingSuppG 4 = ![0, 3] := by rfl
@[simp] theorem embeddingSuppG_five : embeddingSuppG 5 = ![0, 1] := by rfl

/-- Laurent polynomial system `F = {x₁² + x₂² + x₁, x₁² + x₂² + 1}` in `K[x₁±, x₂±]`. -/
noncomputable def embeddingSysF (K : Type*) [CommRing K] : Fin 2 → MvLaurent 2 K
  | 0 => MvLaurent.monomial ![2, 0] 1 + MvLaurent.monomial ![0, 2] 1 +
      MvLaurent.monomial ![1, 0] 1
  | 1 => MvLaurent.monomial ![2, 0] 1 + MvLaurent.monomial ![0, 2] 1 +
      MvLaurent.monomial ![0, 0] 1

@[simp]
theorem embeddingSysF_zero (K : Type*) [CommRing K] :
    embeddingSysF K 0 =
      MvLaurent.monomial ![2, 0] 1 + MvLaurent.monomial ![0, 2] 1 +
        MvLaurent.monomial ![1, 0] 1 := by rfl

@[simp]
theorem embeddingSysF_one (K : Type*) [CommRing K] :
    embeddingSysF K 1 =
      MvLaurent.monomial ![2, 0] 1 + MvLaurent.monomial ![0, 2] 1 +
        MvLaurent.monomial ![0, 0] 1 := by rfl

/-- Laurent polynomial system `G = {x₁² + x₂² + x₁, x₁² x₂ + x₂³ + x₂}` in `K[x₁±, x₂±]`. -/
noncomputable def embeddingSysG (K : Type*) [CommRing K] : Fin 2 → MvLaurent 2 K
  | 0 => MvLaurent.monomial ![2, 0] 1 + MvLaurent.monomial ![0, 2] 1 +
      MvLaurent.monomial ![1, 0] 1
  | 1 => MvLaurent.monomial ![2, 1] 1 + MvLaurent.monomial ![0, 3] 1 +
      MvLaurent.monomial ![0, 1] 1

@[simp]
theorem embeddingSysG_zero (K : Type*) [CommRing K] :
    embeddingSysG K 0 =
      MvLaurent.monomial ![2, 0] 1 + MvLaurent.monomial ![0, 2] 1 +
        MvLaurent.monomial ![1, 0] 1 := by rfl

@[simp]
theorem embeddingSysG_one (K : Type*) [CommRing K] :
    embeddingSysG K 1 =
      MvLaurent.monomial ![2, 1] 1 + MvLaurent.monomial ![0, 3] 1 +
        MvLaurent.monomial ![0, 1] 1 := by rfl

/-- `embeddingSuppF` is injective. -/
theorem injective_embeddingSuppF : Function.Injective embeddingSuppF := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all [embeddingSuppF]

/-- `embeddingSuppG` is injective. -/
theorem injective_embeddingSuppG : Function.Injective embeddingSuppG := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all [embeddingSuppG]

/-- Macaulay matrix of `F = {x₁² + x₂² + x₁, x₁² + x₂² + 1}` in `K[x₁±, x₂±]`. -/
def exMacF (K : Type*) [CommRing K] : Matrix (Fin 2) (Fin 4) K :=
  Matrix.of fun i j ↦ if (i = 0 ∧ j ≠ 3) ∨ (i = 1 ∧ j ≠ 2) then 1 else 0

@[simp]
theorem exMacF_apply (K : Type*) [CommRing K] (i : Fin 2) (j : Fin 4) :
    exMacF K i j = if (i = 0 ∧ j ≠ 3) ∨ (i = 1 ∧ j ≠ 2) then 1 else 0 := by rfl

/-- Macaulay matrix of `G = {x₁² + x₂² + x₁, x₁² x₂ + x₂³ + x₂}` in `K[x₁±, x₂±]`. -/
def exMacG (K : Type*) [CommRing K] : Matrix (Fin 2) (Fin 6) K :=
  Matrix.of fun i j ↦ if (i = 0 ∧ j.val < 3) ∨ (i = 1 ∧ 3 ≤ j.val) then 1 else 0

@[simp]
theorem exMacG_apply (K : Type*) [CommRing K] (i : Fin 2) (j : Fin 6) :
    exMacG K i j = if (i = 0 ∧ j.val < 3) ∨ (i = 1 ∧ 3 ≤ j.val) then 1 else 0 := by rfl

private def exMacFInt : Matrix (Fin 2) (Fin 4) ℤ :=
  Matrix.of fun i j ↦ if (i = 0 ∧ j ≠ 3) ∨ (i = 1 ∧ j ≠ 2) then 1 else 0

private def exMacGInt : Matrix (Fin 2) (Fin 6) ℤ :=
  Matrix.of fun i j ↦ if (i = 0 ∧ j.val < 3) ∨ (i = 1 ∧ 3 ≤ j.val) then 1 else 0

private lemma exMacF_eq_map_int (K : Type*) [CommRing K] :
    exMacF K = exMacFInt.map Int.cast := by
  ext i j
  dsimp only [exMacF, exMacFInt, Matrix.of_apply, Matrix.map_apply]
  split_ifs <;> simp

private lemma exMacG_eq_map_int (K : Type*) [CommRing K] :
    exMacG K = exMacGInt.map Int.cast := by
  ext i j
  dsimp only [exMacG, exMacGInt, Matrix.of_apply, Matrix.map_apply]
  split_ifs <;> simp

private lemma intCast_eq_zero_iff_of_mem_pm_one {K : Type*} [CommRing K] [Nontrivial K] {z : ℤ}
    (hz : z = -1 ∨ z = 0 ∨ z = 1) : (z : K) = 0 ↔ z = 0 := by
  rcases hz with rfl | rfl | rfl <;> simp

private lemma minorCounts_map_int {K : Type*} [CommRing K] [Nontrivial K] {m : ℕ}
    (M : Matrix (Fin 2) (Fin m) ℤ)
    (hM : ∀ i j, M i j = -1 ∨ M i j = 0 ∨ M i j = 1)
    (hdet : ∀ a b,
      M 0 a * M 1 b - M 0 b * M 1 a = -1 ∨
      M 0 a * M 1 b - M 0 b * M 1 a = 0 ∨
      M 0 a * M 1 b - M 0 b * M 1 a = 1) :
    numZeroMinors (M.map (Int.cast : ℤ → K)) = ((Finset.univ : Finset (Fin m × Fin m)).filter
      fun p ↦ p.1 < p.2 ∧ M 0 p.1 * M 1 p.2 - M 0 p.2 * M 1 p.1 = 0).card ∧
    numNontrivialMinors (M.map (Int.cast : ℤ → K)) = ((Finset.univ : Finset (Fin m × Fin m)).filter
      fun p ↦ p.1 < p.2 ∧ ((M 0 p.1 ≠ 0 ∧ M 1 p.2 ≠ 0) ∨ (M 0 p.2 ≠ 0 ∧ M 1 p.1 ≠ 0))).card ∧
    numNontrivialZeroMinors (M.map (Int.cast : ℤ → K)) =
      ((Finset.univ : Finset (Fin m × Fin m)).filter fun p ↦ p.1 < p.2 ∧
        ((M 0 p.1 ≠ 0 ∧ M 1 p.2 ≠ 0) ∨ (M 0 p.2 ≠ 0 ∧ M 1 p.1 ≠ 0)) ∧
        M 0 p.1 * M 1 p.2 - M 0 p.2 * M 1 p.1 = 0).card := by
  have hcast_det : ∀ a b,
      (M.map (Int.cast : ℤ → K)) 0 a * (M.map (Int.cast : ℤ → K)) 1 b -
        (M.map (Int.cast : ℤ → K)) 0 b * (M.map (Int.cast : ℤ → K)) 1 a = 0 ↔
      M 0 a * M 1 b - M 0 b * M 1 a = 0 := fun a b ↦ by
    simp only [Matrix.map_apply]
    rw [← Int.cast_mul, ← Int.cast_mul, ← Int.cast_sub]
    exact intCast_eq_zero_iff_of_mem_pm_one (hdet a b)
  have hcast_ne : ∀ i j, (M.map (Int.cast : ℤ → K)) i j ≠ 0 ↔ M i j ≠ 0 := fun i j ↦ by
    simp only [Matrix.map_apply, ne_eq, intCast_eq_zero_iff_of_mem_pm_one (hM i j)]
  exact ⟨card_filter_powersetCard_two_eq_pairs
    (fun J hJ ↦ minorDet (M.map (Int.cast : ℤ → K)) J hJ = 0)
    (fun a b ↦ M 0 a * M 1 b - M 0 b * M 1 a = 0) fun hab ↦ by
      rw [(pair_minor_char _ hab _).1, hcast_det],
   card_filter_powersetCard_two_eq_pairs
    (fun J hJ ↦ IsNontrivialMinor (M.map (Int.cast : ℤ → K)) J hJ)
    (fun a b ↦ (M 0 a ≠ 0 ∧ M 1 b ≠ 0) ∨ (M 0 b ≠ 0 ∧ M 1 a ≠ 0)) fun hab ↦ by
      rw [(pair_minor_char _ hab _).2, hcast_ne, hcast_ne, hcast_ne, hcast_ne],
   card_filter_powersetCard_two_eq_pairs
    (fun J hJ ↦ IsNontrivialMinor (M.map (Int.cast : ℤ → K)) J hJ ∧
      minorDet (M.map (Int.cast : ℤ → K)) J hJ = 0)
    (fun a b ↦ ((M 0 a ≠ 0 ∧ M 1 b ≠ 0) ∨ (M 0 b ≠ 0 ∧ M 1 a ≠ 0)) ∧
      M 0 a * M 1 b - M 0 b * M 1 a = 0) fun hab ↦ by
      rw [(pair_minor_char _ hab _).2, (pair_minor_char _ hab _).1,
        hcast_det, hcast_ne, hcast_ne, hcast_ne, hcast_ne]⟩

/-- `exMacF K` is the Macaulay matrix of `embeddingSysF K` with respect to `embeddingSuppF`. -/
theorem macaulayMatrix_embeddingSysF (K : Type*) [CommRing K] :
    macaulayMatrix embeddingSuppF (embeddingSysF K) = exMacF K := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [macaulayMatrix_apply, AddMonoidAlgebra.coeff_add, MvLaurent.coeff_monomial]

/-- `exMacG K` is the Macaulay matrix of `embeddingSysG K` with respect to `embeddingSuppG`. -/
theorem macaulayMatrix_embeddingSysG (K : Type*) [CommRing K] :
    macaulayMatrix embeddingSuppG (embeddingSysG K) = exMacG K := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [macaulayMatrix_apply, AddMonoidAlgebra.coeff_add, MvLaurent.coeff_monomial]

/-- `exMacF K` has `6` minors of order `2`. -/
theorem numMinors_exMacF (K : Type*) [CommRing K] : numMinors (exMacF K) = 6 := by
  simp only [numMinors_eq_choose]; decide

/-- `exMacF K` has support score `S = -6`. -/
theorem scoreS_exMacF (K : Type*) [CommRing K] : scoreS (exMacF K) = -6 := by
  simp only [scoreS_def, numMinors_eq_choose]; decide

private lemma exMacFInt_entries (i : Fin 2) (j : Fin 4) :
    exMacFInt i j = -1 ∨ exMacFInt i j = 0 ∨ exMacFInt i j = 1 := by
  fin_cases i <;> fin_cases j <;> simp [exMacFInt]

private lemma exMacFInt_dets (a b : Fin 4) :
    exMacFInt 0 a * exMacFInt 1 b - exMacFInt 0 b * exMacFInt 1 a = -1 ∨
    exMacFInt 0 a * exMacFInt 1 b - exMacFInt 0 b * exMacFInt 1 a = 0 ∨
    exMacFInt 0 a * exMacFInt 1 b - exMacFInt 0 b * exMacFInt 1 a = 1 := by
  fin_cases a <;> fin_cases b <;> simp [exMacFInt]

private lemma exMacGInt_entries (i : Fin 2) (j : Fin 6) :
    exMacGInt i j = -1 ∨ exMacGInt i j = 0 ∨ exMacGInt i j = 1 := by
  fin_cases i <;> fin_cases j <;> simp [exMacGInt]

private lemma exMacGInt_dets (a b : Fin 6) :
    exMacGInt 0 a * exMacGInt 1 b - exMacGInt 0 b * exMacGInt 1 a = -1 ∨
    exMacGInt 0 a * exMacGInt 1 b - exMacGInt 0 b * exMacGInt 1 a = 0 ∨
    exMacGInt 0 a * exMacGInt 1 b - exMacGInt 0 b * exMacGInt 1 a = 1 := by
  fin_cases a <;> fin_cases b <;> simp [exMacGInt]

/-- `exMacF K` has `1` vanishing `2 × 2` minor over any nontrivial commutative ring `K`. -/
theorem numZeroMinors_exMacF (K : Type*) [CommRing K] [Nontrivial K] :
    numZeroMinors (exMacF K) = 1 := by
  rw [exMacF_eq_map_int K, (minorCounts_map_int exMacFInt exMacFInt_entries exMacFInt_dets).1]
  decide

/-- All `6` minors of `exMacF K` are nontrivial over any nontrivial commutative ring `K`. -/
theorem numNontrivialMinors_exMacF (K : Type*) [CommRing K] [Nontrivial K] :
    numNontrivialMinors (exMacF K) = 6 := by
  rw [exMacF_eq_map_int K, (minorCounts_map_int exMacFInt exMacFInt_entries exMacFInt_dets).2.1]
  decide

/-- `exMacF K` has `1` nontrivial vanishing `2 × 2` minor over any nontrivial commutative ring
`K`. -/
theorem numNontrivialZeroMinors_exMacF (K : Type*) [CommRing K] [Nontrivial K] :
    numNontrivialZeroMinors (exMacF K) = 1 := by
  rw [exMacF_eq_map_int K, (minorCounts_map_int exMacFInt exMacFInt_entries exMacFInt_dets).2.2]
  decide

/-- `exMacF K` has zero-minor score `S₀ = 1` over any nontrivial commutative ring `K`. -/
theorem scoreS0_exMacF (K : Type*) [CommRing K] [Nontrivial K] : scoreS0 (exMacF K) = 1 := by
  rw [scoreS0_def]; exact numZeroMinors_exMacF K

/-- `exMacF K` has nontrivial zero-minor score `S₀^{nt} = 1` over any nontrivial commutative ring
`K`. -/
theorem scoreS0Nt_exMacF (K : Type*) [CommRing K] [Nontrivial K] :
    scoreS0Nt (exMacF K) = 1 := by
  rw [scoreS0Nt_def]; exact numNontrivialZeroMinors_exMacF K

/-- `exMacF K` has zero-minor ratio `R₀ = 1 / 6` over any nontrivial commutative ring `K`. -/
theorem scoreR0_exMacF (K : Type*) [CommRing K] [Nontrivial K] :
    scoreR0 (exMacF K) = 1 / 6 := by
  rw [scoreR0_def, numZeroMinors_exMacF K, numMinors_exMacF K]; norm_num

/-- `exMacF K` has nontrivial zero-minor ratio `R₀^{nt} = 1 / 6` over any nontrivial commutative
ring `K`. -/
theorem scoreR0Nt_exMacF (K : Type*) [CommRing K] [Nontrivial K] :
    scoreR0Nt (exMacF K) = 1 / 6 := by
  rw [scoreR0Nt_def, numNontrivialZeroMinors_exMacF K, numNontrivialMinors_exMacF K]; norm_num

/-- Exact verification that `scoreR0Nt (exMacF K) = 1 / 6 ≠ 1` over any nontrivial commutative
ring `K`. -/
theorem scoreR0Nt_exMacF_ne_one (K : Type*) [CommRing K] [Nontrivial K] :
    scoreR0Nt (exMacF K) ≠ 1 := by
  rw [scoreR0Nt_exMacF K]; norm_num

/-- `exMacG K` has `15` minors of order `2`. -/
theorem numMinors_exMacG (K : Type*) [CommRing K] : numMinors (exMacG K) = 15 := by
  simp only [numMinors_eq_choose]; decide

/-- `exMacG K` has support score `S = -15`. -/
theorem scoreS_exMacG (K : Type*) [CommRing K] : scoreS (exMacG K) = -15 := by
  simp only [scoreS_def, numMinors_eq_choose]; decide

/-- `exMacG K` has `6` vanishing `2 × 2` minors over any nontrivial commutative ring `K`. -/
theorem numZeroMinors_exMacG (K : Type*) [CommRing K] [Nontrivial K] :
    numZeroMinors (exMacG K) = 6 := by
  rw [exMacG_eq_map_int K, (minorCounts_map_int exMacGInt exMacGInt_entries exMacGInt_dets).1]
  decide

/-- `exMacG K` has `9` nontrivial `2 × 2` minors over any nontrivial commutative ring `K`. -/
theorem numNontrivialMinors_exMacG (K : Type*) [CommRing K] [Nontrivial K] :
    numNontrivialMinors (exMacG K) = 9 := by
  rw [exMacG_eq_map_int K, (minorCounts_map_int exMacGInt exMacGInt_entries exMacGInt_dets).2.1]
  decide

/-- `exMacG K` has `0` nontrivial vanishing `2 × 2` minors over any nontrivial commutative ring
`K`. -/
theorem numNontrivialZeroMinors_exMacG (K : Type*) [CommRing K] [Nontrivial K] :
    numNontrivialZeroMinors (exMacG K) = 0 := by
  rw [exMacG_eq_map_int K, (minorCounts_map_int exMacGInt exMacGInt_entries exMacGInt_dets).2.2]
  decide

/-- `exMacG K` has zero-minor score `S₀ = 6` over any nontrivial commutative ring `K`. -/
theorem scoreS0_exMacG (K : Type*) [CommRing K] [Nontrivial K] : scoreS0 (exMacG K) = 6 := by
  rw [scoreS0_def]; exact numZeroMinors_exMacG K

/-- `exMacG K` has nontrivial zero-minor score `S₀^{nt} = 0` over any nontrivial commutative ring
`K`. -/
theorem scoreS0Nt_exMacG (K : Type*) [CommRing K] [Nontrivial K] :
    scoreS0Nt (exMacG K) = 0 := by
  rw [scoreS0Nt_def]; exact numNontrivialZeroMinors_exMacG K

/-- `exMacG K` has zero-minor ratio `R₀ = 6 / 15` over any nontrivial commutative ring `K`. -/
theorem scoreR0_exMacG (K : Type*) [CommRing K] [Nontrivial K] :
    scoreR0 (exMacG K) = 6 / 15 := by
  rw [scoreR0_def, numZeroMinors_exMacG K, numMinors_exMacG K]; norm_num

/-- `exMacG K` has nontrivial zero-minor ratio `R₀^{nt} = 0` over any nontrivial commutative ring
`K`. -/
theorem scoreR0Nt_exMacG (K : Type*) [CommRing K] [Nontrivial K] : scoreR0Nt (exMacG K) = 0 := by
  rw [scoreR0Nt_def, numNontrivialZeroMinors_exMacG K, numNontrivialMinors_exMacG K]; norm_num

end Papers.arxiv_2501_00156
