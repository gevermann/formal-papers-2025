module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anil Khairnar, Sanjay More, "On Generalized
   Rickart $*$-rings", arXiv:2508.20842 (v1), https://arxiv.org/abs/2508.20842. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.OperatorAlgebraClassification.GroupVonNeumann
public import PaperLib.LinearAlgebra.Matrix.TriangularSubring
public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Fin.Rev
public import Papers.arxiv_2508_20842.LocalGroupExamples

import Mathlib.Tactic.Ring

/-!
# Triangular Matrix $*$-Algebras, Banach $*$-Algebras, and Von Neumann Direct Sums

This module formalizes the anti-diagonal transpose triangular matrix $*$-subalgebras
$S_n(R), A_n(R), B_n(R), U_n(R), V_n(R)$, their Banach $*$-algebra structure over $\mathbb{C}$ and
commutative $C^*$-algebras, Baer/Rickart $*$-ring structure on von Neumann algebras, and infinite-
dimensional commutative von Neumann direct-sum examples from Section 2 (lines 117–135) of Anil
Khairnar and Sanjay More, *"On Generalized Rickart $*$-rings"* (`arXiv:2508.20842v1`), in Lean under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2508_20842.jordanShiftMatrix`,
  `Papers.arxiv_2508_20842.boundedUpperToeplitzStarSubalgebra`,
  `Papers.arxiv_2508_20842.matrixSn`, `Papers.arxiv_2508_20842.matrixVn`,
  `Papers.arxiv_2508_20842.matrixAn`, `Papers.arxiv_2508_20842.matrixBn`,
  `Papers.arxiv_2508_20842.matrixUn`, `Papers.arxiv_2508_20842.mem_matrixSn_iff_exists_sum`,
  `Papers.arxiv_2508_20842.mem_matrixVn_iff_exists_sum`,
  `Papers.arxiv_2508_20842.mem_matrixAn_iff_exists_sum`,
  `Papers.arxiv_2508_20842.mem_matrixUn_iff_exists_sum`,
  `Papers.arxiv_2508_20842.mem_matrixBn_iff_exists_sum`: the five triangular $*$-subalgebras in
  `AntiDiagMatrix n R` (`Defs.lean`) with exact generator-sum characterizations.
* `exists_isGenRightProjAt_forall_le_of_constDiagUpperTriangularSubalgebra`,
  `Papers.arxiv_2508_20842.isGenRickartStarRing_of_constDiagUpperTriangularSubalgebra`,
  `Papers.arxiv_2508_20842.not_isRickartStarRing_of_corner_antiDiagSubalgebra`,
  `Papers.arxiv_2508_20842.isGenRickartStarRing_matrixSn`,
  `Papers.arxiv_2508_20842.isGenRickartStarRing_matrixVn`,
  `Papers.arxiv_2508_20842.isGenRickartStarRing_matrixAn`,
  `Papers.arxiv_2508_20842.isGenRickartStarRing_matrixUn`,
  `Papers.arxiv_2508_20842.isGenRickartStarRing_matrixBn`,
  `Papers.arxiv_2508_20842.not_isGenRickartStarRing_matrixBn_of_le_three`,
  `Papers.arxiv_2508_20842.isGenRickartStarRing_prod_matrixSn_complex`: master constant-diagonal
  upper-triangular generalized Rickart theorem, non-Rickart corner theorem, counterexamples on
  $B_2(R)$ and $B_3(R)$, and Rickart direct-product theorems.
* `Papers.arxiv_2508_20842.instNormedRingAntiDiagMatrix`,
  `Papers.arxiv_2508_20842.instNormedAlgebraAntiDiagMatrix`,
  `Papers.arxiv_2508_20842.instNormedAlgebraAntiDiagSubalgebra`,
  `Papers.arxiv_2508_20842.instStarModuleAntiDiagSubalgebra`,
  `Papers.arxiv_2508_20842.instNormedStarGroupAntiDiagSubalgebra`,
  `Papers.arxiv_2508_20842.instCompleteSpaceAntiDiagMatrix`,
  `Papers.arxiv_2508_20842.isClosed_boundedUpperToeplitzStarSubalgebra`,
  `Papers.arxiv_2508_20842.isClosed_matrixUn`,
  `Papers.arxiv_2508_20842.instIsBaerStarRingVonNeumannAlgebra`,
  `Papers.arxiv_2508_20842.mul_comm_groupVonNeumannAlgebra`,
  `Papers.arxiv_2508_20842.vonNeumann_prod_matrixSn_banach`,
  `Papers.arxiv_2508_20842.IntGroupVonNeumann`,
  `Papers.arxiv_2508_20842.groupVonNeumann_int_prod_matrixSn_witness`: $\ell^1$ Banach $*$-algebra
  norm, `NormedAlgebra`, `StarModule`, `NormedStarGroup`, and completeness on `AntiDiagMatrix n A`
  and the five triangular $*$-subalgebras, proof that every von Neumann algebra is a Baer $*$-ring
  (hence Rickart), and the infinite-dimensional commutative von Neumann max-norm Banach $*$-algebra
  direct sums $M \times R$.

## Source correspondence

* `OnGeneralizedRickartrings.tex` (`arXiv:2508.20842v1`):
  * Section 2, Definition 2.2 (lines 117–124): `jordanShiftMatrix`, `matrixSn`, `matrixVn`,
    `matrixAn`, `matrixBn`, `matrixUn`, and `mem_matrix*_iff_exists_sum`.
  * Section 2, Proposition 2.3 (lines 126–130): `isGenRickartStarRing_matrixSn`,
    `not_isRickartStarRing_matrixSn`, `isGenRickartStarRing_matrixVn`,
    `not_isRickartStarRing_matrixVn`, `isGenRickartStarRing_matrixAn`,
    `not_isRickartStarRing_matrixAn`, `isGenRickartStarRing_matrixUn`,
    `not_isRickartStarRing_matrixUn`, `isGenRickartStarRing_matrixBn` ($n \ge 4$),
    `not_isRickartStarRing_matrixBn`, Banach $*$-algebra instances and completeness
    `completeSpace_matrixSn`–`matrixUn`, and $n \in \{2, 3\}$ counterexamples
    `not_isGenRickartStarRing_matrixBn_of_le_three`,
    `not_isGenRickartStarRing_matrixBn_two_complex`,
    `not_isGenRickartStarRing_matrixBn_three_complex`.
  * Section 2, Example 2.4 (lines 132–134): `instIsBaerStarRingVonNeumannAlgebra`,
    `mul_comm_groupVonNeumannAlgebra`, `vonNeumann_prod_matrixSn_banach`,
    `vonNeumann_prod_matrixVn_banach`, `vonNeumann_prod_matrixAn_banach`,
    `vonNeumann_prod_matrixUn_banach`, `vonNeumann_prod_matrixBn_banach`,
    `IntGroupVonNeumann`, `groupVonNeumann_int_prod_matrixSn_witness`,
    `isGenRickartStarRing_prod_matrixSn_complex`,
    `isGenRickartStarRing_prod_matrixVn_complex`, `isGenRickartStarRing_prod_matrixAn_complex`,
    `isGenRickartStarRing_prod_matrixUn_complex`, `isGenRickartStarRing_prod_matrixBn_complex`.

## Formalization Notes

* **Section 2, Proposition 2.3 & Example 2.4 (`arXiv:2508.20842v1`, lines 118–134)**: Definition 2.2
  poses the triangular matrix rings for $n \ge 2$, but in $B_n(R)$ at $n \in \{2, 3\}$ the sum
  $\sum_{l=3}^{\lfloor n/2 \rfloor} R V_n^{l-2}$ is empty and $\lfloor n/2 \rfloor - 1 = 0$, so
  $B_n(R) = T_n(R)$ contains $E_{0,0}$ with $E_{0,0} E_{0,0}^* = E_{0,0} E_{n-1,n-1} = 0$ and
  $E_{0,0}^m = E_{0,0} \ne 0$ (`not_isGenRickartStarRing_matrixBn_of_le_three`). Thus $B_2(R)$ and
  $B_3(R)$ fail weak properness and generalized Rickart over every nontrivial $*$-ring (including
  $\mathbb{C}$); $n \ge 4$ repairs $B_n(A)$ (`isGenRickartStarRing_matrixBn`).
-/

@[expose] public section

namespace Papers.arxiv_2508_20842

/-! ### 1. Anti-Diagonal Matrix Algebras $S_n, V_n, A_n, B_n, U_n$ -/

section AntiDiagMatrices
/-- The superdiagonal Jordan shift matrix $V_n$ inside `AntiDiagMatrix n R`. -/
def jordanShiftMatrix (n : ℕ) (R : Type*) [Zero R] [One R] : AntiDiagMatrix n R :=
  AntiDiagMatrix.ofMat (Matrix.jordanShift R n)
/-- Definitional unfolding of `jordanShiftMatrix`. -/
theorem jordanShiftMatrix_def (n : ℕ) (R : Type*) [Zero R] [One R] :
    jordanShiftMatrix n R = AntiDiagMatrix.ofMat (Matrix.jordanShift R n) := rfl
/-- `jordanShiftMatrix` is self-adjoint under the anti-diagonal conjugate transpose. -/
@[simp, grind =] theorem star_jordanShiftMatrix (n : ℕ) (R : Type*) [Ring R] [StarRing R] :
    star (jordanShiftMatrix n R) = jordanShiftMatrix n R := by
  ext i j; rw [AntiDiagMatrix.toMat_star]
  change star (Matrix.jordanShift R n j.rev i.rev) = Matrix.jordanShift R n i j
  simp only [Matrix.jordanShift_apply]; have := i.isLt; have := j.isLt
  have hiff : j.rev.1 + 1 = i.rev.1 ↔ i.1 + 1 = j.1 := by simp only [Fin.val_rev]; omega
  by_cases h : i.1 + 1 = j.1 <;>
    [rw [ite_eq_left (hiff.mpr h), ite_eq_left h, star_one];
     rw [ite_eq_right (mt hiff.mp h), ite_eq_right h, star_zero]]
private lemma boundedUpperToeplitz_mul_mem {n bound : ℕ} {R : Type*} [Ring R]
    {A B : Matrix (Fin n) (Fin n) R}
    (hA : A.IsUpperTriangular ∧ ∀ (i j i' j' : Fin n),
      i ≤ j → i' ≤ j' → j.1 - i.1 = j'.1 - i'.1 → j.1 - i.1 < bound → A i j = A i' j')
    (hB : B.IsUpperTriangular ∧ ∀ (i j i' j' : Fin n),
      i ≤ j → i' ≤ j' → j.1 - i.1 = j'.1 - i'.1 → j.1 - i.1 < bound → B i j = B i' j') :
    (A * B).IsUpperTriangular ∧ ∀ (i j i' j' : Fin n), i ≤ j → i' ≤ j' →
      j.1 - i.1 = j'.1 - i'.1 → j.1 - i.1 < bound → (A * B) i j = (A * B) i' j' := by
  refine ⟨hA.1.mul hB.1, fun i j i' j' hij hi'j' hdiff hbd ↦ ?_⟩
  have hs (a b : Fin n) : (A * B) a b = ∑ k ∈ Finset.Icc a b, A a k * B k b := by
    rw [Matrix.mul_apply, ← Finset.sum_subset (Finset.subset_univ _)]; intro k _ hk
    simp only [Finset.mem_Icc, not_and_or, not_le] at hk
    rcases hk with h | h <;> [rw [hA.1 h, zero_mul]; rw [hB.1 h, mul_zero]]
  rw [hs i j, hs i' j']
  refine Finset.sum_bij (fun k _ ↦ ⟨k.1 - i.1 + i'.1, by
      have := j'.isLt; simp only [Finset.mem_Icc, Fin.le_iff_val_le_val] at *; omega⟩)
    (fun k hk ↦ by simp only [Finset.mem_Icc, Fin.le_iff_val_le_val] at hk ⊢; omega)
    (fun k₁ hk₁ k₂ hk₂ heq ↦ by
      simp only [Finset.mem_Icc, Fin.le_iff_val_le_val] at hk₁ hk₂
      ext; have := congrArg Fin.val heq; dsimp at this; omega)
    (fun k' hk' ↦ ⟨⟨k'.1 - i'.1 + i.1, by
        have := j.isLt; simp only [Finset.mem_Icc, Fin.le_iff_val_le_val] at hk'; omega⟩,
      by simp only [Finset.mem_Icc, Fin.le_iff_val_le_val] at hk' ⊢; omega,
      by ext; simp only [Finset.mem_Icc, Fin.le_iff_val_le_val] at hk'; dsimp; omega⟩)
    (fun k hk ↦ by
      simp only [Finset.mem_Icc, Fin.le_iff_val_le_val] at hk
      let k' : Fin n := ⟨k.1 - i.1 + i'.1, by have := j'.isLt; omega⟩
      rw [hA.2 i k i' k' hk.1 (Fin.le_iff_val_le_val.mpr (by dsimp [k']; omega))
          (by dsimp [k']; omega) (by omega), hB.2 k j k' j' hk.2
          (Fin.le_iff_val_le_val.mpr (by dsimp [k']; omega)) (by dsimp [k']; omega) (by omega)])
/-- Upper-triangular matrices in `AntiDiagMatrix n R` constant on offsets `< bound`. -/
def boundedUpperToeplitzStarSubalgebra (n bound : ℕ) (R : Type*) [Ring R] [StarRing R] :
    StarSubalgebra ℤ (AntiDiagMatrix n R) where
  carrier := {M : AntiDiagMatrix n R | M.toMat.IsUpperTriangular ∧ ∀ (i j i' j' : Fin n),
    i ≤ j → i' ≤ j' → j.1 - i.1 = j'.1 - i'.1 → j.1 - i.1 < bound → M.toMat i j = M.toMat i' j'}
  mul_mem' hA hB := by exact boundedUpperToeplitz_mul_mem hA hB
  add_mem' {A B} hA hB := ⟨hA.1.add hB.1, fun i j i' j' hij hi'j' hd hb ↦ by
    change A.toMat i j + B.toMat i j = A.toMat i' j' + B.toMat i' j'
    rw [hA.2 i j i' j' hij hi'j' hd hb, hB.2 i j i' j' hij hi'j' hd hb]⟩
  algebraMap_mem' z := ⟨fun i j hji ↦ by
    have hij : ¬ i = j := fun h ↦ absurd h (ne_of_gt hji)
    change (algebraMap ℤ (Matrix (Fin n) (Fin n) R) z) i j = 0
    rw [Algebra.algebraMap_eq_smul_one, Matrix.smul_apply, Matrix.one_apply, ite_eq_right hij,
      smul_zero], fun i j i' j' hij hi'j' hdiff _ ↦ by
    change (algebraMap ℤ (Matrix (Fin n) (Fin n) R) z) i j =
      (algebraMap ℤ (Matrix (Fin n) (Fin n) R) z) i' j'
    rw [Algebra.algebraMap_eq_smul_one, Matrix.smul_apply, Matrix.smul_apply, Matrix.one_apply,
      Matrix.one_apply]
    have h1 : i = j ↔ i' = j' := by
      have : i.1 ≤ j.1 := hij; have : i'.1 ≤ j'.1 := hi'j'; simp only [Fin.ext_iff]; omega
    by_cases h : i = j <;>
      [rw [ite_eq_left h, ite_eq_left (h1.mp h)]; rw [ite_eq_right h, ite_eq_right (mt h1.mpr h)]]⟩
  star_mem' {M} hM := ⟨fun i j hji ↦ by
    change star (M.toMat j.rev i.rev) = 0
    have h0 : M.toMat j.rev i.rev = 0 := hM.1 (Fin.rev_lt_rev.mpr hji); rw [h0, star_zero],
    fun i j i' j' hij hi'j' hdiff hbd ↦ by
      rw [AntiDiagMatrix.toMat_star, AntiDiagMatrix.toMat_star]
      have := i.isLt; have := j.isLt; have := i'.isLt; have := j'.isLt
      have h1 : i.rev.1 - j.rev.1 = j.1 - i.1 := by simp only [Fin.val_rev]; omega
      have h2 : i'.rev.1 - j'.rev.1 = j'.1 - i'.1 := by simp only [Fin.val_rev]; omega
      rw [hM.2 j.rev i.rev j'.rev i'.rev (Fin.rev_le_rev.mpr hij) (Fin.rev_le_rev.mpr hi'j')
        (by omega) (by omega)]⟩
/-- The triangular $*$-subalgebra $S_n(R)$ of upper-triangular matrices with constant diagonal. -/
def matrixSn (n : ℕ) (R : Type*) [Ring R] [StarRing R] : StarSubalgebra ℤ (AntiDiagMatrix n R) :=
  boundedUpperToeplitzStarSubalgebra n 1 R
/-- Definitional unfolding of `matrixSn`. -/
theorem matrixSn_def (n : ℕ) (R : Type*) [Ring R] [StarRing R] :
    matrixSn n R = boundedUpperToeplitzStarSubalgebra n 1 R := rfl
/-- Membership characterization for `matrixSn n R`. -/
@[simp, grind =] theorem mem_matrixSn_iff {n : ℕ} {R : Type*} [Ring R] [StarRing R]
    {M : AntiDiagMatrix n R} :
    M ∈ matrixSn n R ↔ M.toMat.IsUpperTriangular ∧ ∀ i j : Fin n, M.toMat i i = M.toMat j j := by
  refine ⟨fun h ↦ ⟨h.1, fun i j ↦ h.2 i i j j le_rfl le_rfl (by omega) (by omega)⟩,
    fun h ↦ ⟨h.1, fun i j i' j' hij hi'j' hdiff hbd ↦ ?_⟩⟩
  obtain rfl : i = j := Fin.ext (by have : i.1 ≤ j.1 := hij; omega)
  obtain rfl : i' = j' := Fin.ext (by have : i'.1 ≤ j'.1 := hi'j'; omega); exact h.2 i i'
/-- The upper-Toeplitz $*$-subalgebra $V_n(R)$. -/
def matrixVn (n : ℕ) (R : Type*) [Ring R] [StarRing R] : StarSubalgebra ℤ (AntiDiagMatrix n R) :=
  boundedUpperToeplitzStarSubalgebra n n R
/-- Definitional unfolding of `matrixVn`. -/
theorem matrixVn_def (n : ℕ) (R : Type*) [Ring R] [StarRing R] :
    matrixVn n R = boundedUpperToeplitzStarSubalgebra n n R := rfl
/-- Membership characterization for `matrixVn n R`. -/
@[simp, grind =] theorem mem_matrixVn_iff {n : ℕ} {R : Type*} [Ring R] [StarRing R]
    {M : AntiDiagMatrix n R} :
    M ∈ matrixVn n R ↔ M.toMat.IsUpperTriangular ∧ ∀ (i j i' j' : Fin n),
      i ≤ j → i' ≤ j' → j.1 - i.1 = j'.1 - i'.1 → M.toMat i j = M.toMat i' j' :=
  ⟨fun h ↦ ⟨h.1, fun i j i' j' hij hi'j' hd ↦
      h.2 i j i' j' hij hi'j' hd (by have := j.isLt; omega)⟩,
    fun h ↦ ⟨h.1, fun i j i' j' hij hi'j' hd _ ↦ h.2 i j i' j' hij hi'j' hd⟩⟩
/-- The triangular $*$-subalgebra $A_n(R)$ (Toeplitz on offsets $< \lfloor n/2 \rfloor$). -/
def matrixAn (n : ℕ) (R : Type*) [Ring R] [StarRing R] : StarSubalgebra ℤ (AntiDiagMatrix n R) :=
  boundedUpperToeplitzStarSubalgebra n (n / 2) R
/-- Definitional unfolding of `matrixAn`. -/
theorem matrixAn_def (n : ℕ) (R : Type*) [Ring R] [StarRing R] :
    matrixAn n R = boundedUpperToeplitzStarSubalgebra n (n / 2) R := rfl
/-- Membership characterization for `matrixAn n R`. -/
@[simp, grind =] theorem mem_matrixAn_iff {n : ℕ} {R : Type*} [Ring R] [StarRing R]
    {M : AntiDiagMatrix n R} : M ∈ matrixAn n R ↔ M.toMat.IsUpperTriangular ∧
      ∀ (i j i' j' : Fin n), i ≤ j → i' ≤ j' → j.1 - i.1 = j'.1 - i'.1 → j.1 - i.1 < n / 2 →
        M.toMat i j = M.toMat i' j' := Iff.rfl
/-- The triangular $*$-subalgebra $B_n(R)$ ($= T_n(R)$ for $n \in \{2, 3\}$). -/
def matrixBn (n : ℕ) (R : Type*) [Ring R] [StarRing R] : StarSubalgebra ℤ (AntiDiagMatrix n R) :=
  boundedUpperToeplitzStarSubalgebra n (n / 2 - 1) R
/-- Definitional unfolding of `matrixBn`. -/
theorem matrixBn_def (n : ℕ) (R : Type*) [Ring R] [StarRing R] :
    matrixBn n R = boundedUpperToeplitzStarSubalgebra n (n / 2 - 1) R := rfl
/-- Membership characterization for `matrixBn n R`. -/
@[simp, grind =] theorem mem_matrixBn_iff {n : ℕ} {R : Type*} [Ring R] [StarRing R]
    {M : AntiDiagMatrix n R} : M ∈ matrixBn n R ↔ M.toMat.IsUpperTriangular ∧
      ∀ (i j i' j' : Fin n), i ≤ j → i' ≤ j' → j.1 - i.1 = j'.1 - i'.1 → j.1 - i.1 < n / 2 - 1 →
        M.toMat i j = M.toMat i' j' := Iff.rfl
private lemma uCond_lt {n : ℕ} {i j : Fin n}
    (h : (i.1 < (n - 1) / 2 ∧ n / 2 ≤ j.1) ∨ (i.1 = (n - 1) / 2 ∧ (n - 1) / 2 + 1 ≤ j.1)) :
    i < j := by rcases h with ⟨_, _⟩ | ⟨_, _⟩ <;> exact Fin.lt_def.mpr (by omega)
private lemma uCond_trans {n : ℕ} {i k j : Fin n}
    (h1 : (i.1 < (n - 1) / 2 ∧ n / 2 ≤ k.1) ∨ (i.1 = (n - 1) / 2 ∧ (n - 1) / 2 + 1 ≤ k.1))
    (h2 : (k.1 < (n - 1) / 2 ∧ n / 2 ≤ j.1) ∨ (k.1 = (n - 1) / 2 ∧ (n - 1) / 2 + 1 ≤ j.1)) :
    (i.1 < (n - 1) / 2 ∧ n / 2 ≤ j.1) ∨ (i.1 = (n - 1) / 2 ∧ (n - 1) / 2 + 1 ≤ j.1) := by
  rcases h1 with ⟨ha, _⟩ | ⟨_, _⟩ <;> rcases h2 with ⟨_, _⟩ | ⟨_, _⟩ <;>
    first | exact Or.inl ⟨ha, by omega⟩ | omega
private lemma uCond_rev_iff {n : ℕ} {i j : Fin n} :
    ((j.rev.1 < (n - 1) / 2 ∧ n / 2 ≤ i.rev.1) ∨
      (j.rev.1 = (n - 1) / 2 ∧ (n - 1) / 2 + 1 ≤ i.rev.1)) ↔
    ((i.1 < (n - 1) / 2 ∧ n / 2 ≤ j.1) ∨ (i.1 = (n - 1) / 2 ∧ (n - 1) / 2 + 1 ≤ j.1)) := by
  have := i.isLt; have := j.isLt; simp only [Fin.val_rev]; omega
/-- The triangular $*$-subalgebra $U_n(R)$ of constant-diagonal matrices on the $U_n$ pattern. -/
def matrixUn (n : ℕ) (R : Type*) [Ring R] [StarRing R] : StarSubalgebra ℤ (AntiDiagMatrix n R) where
  carrier := {M : AntiDiagMatrix n R | (∀ i j : Fin n, M.toMat i i = M.toMat j j) ∧
    ∀ i j : Fin n, i ≠ j → ¬ ((i.1 < (n - 1) / 2 ∧ n / 2 ≤ j.1) ∨
      (i.1 = (n - 1) / 2 ∧ (n - 1) / 2 + 1 ≤ j.1)) → M.toMat i j = 0}
  mul_mem' {A B} hA hB := by
    have hdiag (i : Fin n) : (A * B).toMat i i = A.toMat i i * B.toMat i i := by
      change ∑ k : Fin n, A.toMat i k * B.toMat k i = A.toMat i i * B.toMat i i
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i), add_eq_left]
      refine Finset.sum_eq_zero fun k hk ↦ ?_; have hki : k ≠ i := (Finset.mem_erase.mp hk).1
      rcases lt_or_gt_of_ne hki with h | h <;>
        [rw [hA.2 i k hki.symm (fun hc ↦ lt_asymm h (uCond_lt hc)), zero_mul];
         rw [hB.2 k i hki (fun hc ↦ lt_asymm h (uCond_lt hc)), mul_zero]]
    refine ⟨fun i j ↦ by rw [hdiag i, hdiag j, hA.1 i j, hB.1 i j], fun i j hij hnot ↦ ?_⟩
    change ∑ k : Fin n, A.toMat i k * B.toMat k j = 0; refine Finset.sum_eq_zero fun k _ ↦ ?_
    by_cases hik : i = k; · rw [← hik, hB.2 i j hij hnot, mul_zero]
    by_cases hkj : k = j; · rw [hkj, hA.2 i j hij hnot, zero_mul]
    by_cases hu1 : (i.1 < (n - 1) / 2 ∧ n / 2 ≤ k.1) ∨
        (i.1 = (n - 1) / 2 ∧ (n - 1) / 2 + 1 ≤ k.1)
    · rw [hB.2 k j hkj (fun hu2 ↦ hnot (uCond_trans hu1 hu2)), mul_zero]
    · rw [hA.2 i k hik hu1, zero_mul]
  add_mem' {A B} hA hB := ⟨fun i j ↦ by
    change A.toMat i i + B.toMat i i = A.toMat j j + B.toMat j j; rw [hA.1 i j, hB.1 i j],
    fun i j hij hnot ↦ by
      change A.toMat i j + B.toMat i j = 0; rw [hA.2 i j hij hnot, hB.2 i j hij hnot, add_zero]⟩
  algebraMap_mem' z := ⟨fun i j ↦ by
    change (algebraMap ℤ (Matrix (Fin n) (Fin n) R) z) i i =
      (algebraMap ℤ (Matrix (Fin n) (Fin n) R) z) j j
    rw [Algebra.algebraMap_eq_smul_one]; simp, fun i j hij _ ↦ by
    change (algebraMap ℤ (Matrix (Fin n) (Fin n) R) z) i j = 0
    rw [Algebra.algebraMap_eq_smul_one, Matrix.smul_apply, Matrix.one_apply_ne hij, smul_zero]⟩
  star_mem' {M} hM := ⟨fun i j ↦ by
    rw [AntiDiagMatrix.toMat_star, AntiDiagMatrix.toMat_star, hM.1 i.rev j.rev],
    fun i j hij hnot ↦ by rw [AntiDiagMatrix.toMat_star, hM.2 j.rev i.rev
      (fun h ↦ hij (Fin.rev_injective h).symm) (fun hc ↦ hnot (uCond_rev_iff.mp hc)), star_zero]⟩
/-- Definitional unfolding of `matrixUn`. -/
theorem matrixUn_def (n : ℕ) (R : Type*) [Ring R] [StarRing R] :
    (matrixUn n R : Set (AntiDiagMatrix n R)) =
      {M : AntiDiagMatrix n R | (∀ i j : Fin n, M.toMat i i = M.toMat j j) ∧
        ∀ i j : Fin n, i ≠ j → ¬ ((i.1 < (n - 1) / 2 ∧ n / 2 ≤ j.1) ∨
          (i.1 = (n - 1) / 2 ∧ (n - 1) / 2 + 1 ≤ j.1)) → M.toMat i j = 0} := rfl
/-- Membership characterization for `matrixUn n R`. -/
@[simp, grind =] theorem mem_matrixUn_iff {n : ℕ} {R : Type*} [Ring R] [StarRing R]
    {M : AntiDiagMatrix n R} :
    M ∈ matrixUn n R ↔ (∀ i j : Fin n, M.toMat i i = M.toMat j j) ∧
      ∀ i j : Fin n, i ≠ j → ¬ ((i.1 < (n - 1) / 2 ∧ n / 2 ≤ j.1) ∨
        (i.1 = (n - 1) / 2 ∧ (n - 1) / 2 + 1 ≤ j.1)) → M.toMat i j = 0 := Iff.rfl
private lemma boundedUpperToeplitz_le_of_le {n b₁ b₂ : ℕ} {R : Type*} [Ring R] [StarRing R]
    (hb : b₂ ≤ b₁) :
    boundedUpperToeplitzStarSubalgebra n b₁ R ≤ boundedUpperToeplitzStarSubalgebra n b₂ R :=
  fun _ hM ↦ ⟨hM.1, fun i j i' j' hij hi'j' hd hb' ↦
    hM.2 i j i' j' hij hi'j' hd (lt_of_lt_of_le hb' hb)⟩
/-- `matrixVn n R ≤ matrixAn n R`. -/
theorem matrixVn_le_matrixAn (n : ℕ) (R : Type*) [Ring R] [StarRing R] :
    matrixVn n R ≤ matrixAn n R :=
  matrixVn_def n R ▸ matrixAn_def n R ▸ boundedUpperToeplitz_le_of_le (Nat.div_le_self n 2)
/-- `matrixVn n R ≤ matrixBn n R`. -/
theorem matrixVn_le_matrixBn (n : ℕ) (R : Type*) [Ring R] [StarRing R] :
    matrixVn n R ≤ matrixBn n R :=
  matrixVn_def n R ▸ matrixBn_def n R ▸ boundedUpperToeplitz_le_of_le (by omega)
/-- For $2 \le n$, `matrixAn n R ≤ matrixSn n R`. -/
theorem matrixAn_le_matrixSn {n : ℕ} (hn : 2 ≤ n) (R : Type*) [Ring R] [StarRing R] :
    matrixAn n R ≤ matrixSn n R := matrixAn_def n R ▸ matrixSn_def n R ▸
  boundedUpperToeplitz_le_of_le ((Nat.le_div_iff_mul_le (by omega)).mpr (by omega))
/-- For $4 \le n$, `matrixBn n R ≤ matrixSn n R`. -/
theorem matrixBn_le_matrixSn {n : ℕ} (hn : 4 ≤ n) (R : Type*) [Ring R] [StarRing R] :
    matrixBn n R ≤ matrixSn n R :=
  matrixBn_def n R ▸ matrixSn_def n R ▸ boundedUpperToeplitz_le_of_le (by omega)
/-- `matrixUn n R ≤ matrixSn n R`. -/
theorem matrixUn_le_matrixSn (n : ℕ) (R : Type*) [Ring R] [StarRing R] :
    matrixUn n R ≤ matrixSn n R := fun _ hM ↦ mem_matrixSn_iff.mpr
  ⟨fun i j hji ↦ hM.2 i j (ne_of_gt hji) fun hc ↦ lt_asymm hji (uCond_lt hc), hM.1⟩
/-- Every scalar matrix belongs to `matrixSn n R`. -/
theorem scalar_mem_matrixSn {n : ℕ} {R : Type*} [Ring R] [StarRing R] (a : R) :
    AntiDiagMatrix.ofMat (Matrix.scalar (Fin n) a) ∈ matrixSn n R :=
  mem_matrixSn_iff.mpr ⟨Matrix.blockTriangular_diagonal _, fun i j ↦ by simp⟩
/-- Every scalar matrix belongs to `matrixVn n R`. -/
theorem scalar_mem_matrixVn {n : ℕ} {R : Type*} [Ring R] [StarRing R] (a : R) :
    AntiDiagMatrix.ofMat (Matrix.scalar (Fin n) a) ∈ matrixVn n R := by
  rw [mem_matrixVn_iff]; refine ⟨Matrix.blockTriangular_diagonal _, fun i j i' j' hij hi'j' hd ↦ ?_⟩
  have h1 : i = j ↔ i' = j' := by
    have : i.1 ≤ j.1 := hij; have : i'.1 ≤ j'.1 := hi'j'; simp only [Fin.ext_iff]; omega
  by_cases h : i = j <;> [rw [h, h1.mp h]; simp [Matrix.scalar_apply, h, mt h1.mpr h]]; simp
/-- Every scalar matrix belongs to `matrixAn n R`. -/
theorem scalar_mem_matrixAn {n : ℕ} {R : Type*} [Ring R] [StarRing R] (a : R) :
    AntiDiagMatrix.ofMat (Matrix.scalar (Fin n) a) ∈ matrixAn n R :=
  matrixVn_le_matrixAn n R (scalar_mem_matrixVn a)
/-- Every scalar matrix belongs to `matrixBn n R`. -/
theorem scalar_mem_matrixBn {n : ℕ} {R : Type*} [Ring R] [StarRing R] (a : R) :
    AntiDiagMatrix.ofMat (Matrix.scalar (Fin n) a) ∈ matrixBn n R :=
  matrixVn_le_matrixBn n R (scalar_mem_matrixVn a)
/-- Every scalar matrix belongs to `matrixUn n R`. -/
theorem scalar_mem_matrixUn {n : ℕ} {R : Type*} [Ring R] [StarRing R] (a : R) :
    AntiDiagMatrix.ofMat (Matrix.scalar (Fin n) a) ∈ matrixUn n R :=
  ⟨fun i j ↦ by simp, fun i j hij _ ↦ by simp [Matrix.scalar_apply, hij]⟩
/-- For $2 \le n$, the top-right corner matrix $E_{0, n-1}$ belongs to `matrixVn n R`. -/
theorem corner_single_mem_matrixVn {n : ℕ} (hn : 2 ≤ n) (R : Type*) [Ring R] [StarRing R] :
    AntiDiagMatrix.ofMat (Matrix.single ⟨0, by omega⟩ ⟨n - 1, by omega⟩ (1 : R)) ∈
      matrixVn n R := by
  let _ : NeZero n := ⟨by omega⟩
  simpa only [show (⟨0, by omega⟩ : Fin n) = 0 from rfl, show (⟨n - 1, by omega⟩ : Fin n) = ⊤ from
    Fin.ext (by simp [Fin.val_top]), mem_matrixVn_iff] using
    Matrix.mem_upperToeplitzSubring.mp (Matrix.single_zero_last_mem_upperToeplitzSubring (m := n) 1)
/-- For $2 \le n$, $E_{0, n-1} \in S_n(R)$. -/
theorem corner_single_mem_matrixSn {n : ℕ} (hn : 2 ≤ n) (R : Type*) [Ring R] [StarRing R] :
    AntiDiagMatrix.ofMat (Matrix.single ⟨0, by omega⟩ ⟨n - 1, by omega⟩ (1 : R)) ∈ matrixSn n R :=
  matrixAn_le_matrixSn hn R (matrixVn_le_matrixAn n R (corner_single_mem_matrixVn hn R))
/-- For $2 \le n$, $E_{0, n-1} \in A_n(R)$. -/
theorem corner_single_mem_matrixAn {n : ℕ} (hn : 2 ≤ n) (R : Type*) [Ring R] [StarRing R] :
    AntiDiagMatrix.ofMat (Matrix.single ⟨0, by omega⟩ ⟨n - 1, by omega⟩ (1 : R)) ∈ matrixAn n R :=
  matrixVn_le_matrixAn n R (corner_single_mem_matrixVn hn R)
/-- For $2 \le n$, $E_{0, n-1} \in B_n(R)$. -/
theorem corner_single_mem_matrixBn {n : ℕ} (hn : 2 ≤ n) (R : Type*) [Ring R] [StarRing R] :
    AntiDiagMatrix.ofMat (Matrix.single ⟨0, by omega⟩ ⟨n - 1, by omega⟩ (1 : R)) ∈ matrixBn n R :=
  matrixVn_le_matrixBn n R (corner_single_mem_matrixVn hn R)
/-- For $2 \le n$, $E_{0, n-1} \in U_n(R)$. -/
theorem corner_single_mem_matrixUn {n : ℕ} (hn : 2 ≤ n) (R : Type*) [Ring R] [StarRing R] :
    AntiDiagMatrix.ofMat (Matrix.single ⟨0, by omega⟩ ⟨n - 1, by omega⟩ (1 : R)) ∈ matrixUn n R :=
  ⟨fun i j ↦ by
    have hne (k : Fin n) : ¬ (⟨0, by omega⟩ = k ∧ (⟨n - 1, by omega⟩ : Fin n) = k) :=
      fun ⟨h1, h2⟩ ↦ by have := congrArg Fin.val (h1.trans h2.symm); dsimp at this; omega
    simp only [Matrix.single_apply_of_ne _ _ _ _ _ (hne i),
      Matrix.single_apply_of_ne _ _ _ _ _ (hne j)],
   fun i j _ hnot ↦ Matrix.single_apply_of_ne _ _ _ _ _ fun ⟨h1, h2⟩ ↦ by
     subst h1 h2; apply hnot
     by_cases hn2 : n = 2 <;> [exact Or.inr ⟨by subst hn2; rfl, by subst hn2; exact le_rfl⟩;
       exact Or.inl ⟨by dsimp; omega, by dsimp; omega⟩]⟩
private lemma single_mem_boundedUpperToeplitz_of_ge {n b : ℕ} {R : Type*} [Ring R] [StarRing R]
    {i j : Fin n} (hij : i ≤ j) (hbd : b ≤ j.1 - i.1) (r : R) :
    AntiDiagMatrix.ofMat (Matrix.single i j r) ∈ boundedUpperToeplitzStarSubalgebra n b R := by
  have hs (x y : Fin n) (hlt : y.1 - x.1 < b) : Matrix.single i j r x y = 0 :=
    Matrix.single_apply_of_ne _ _ _ _ _ fun ⟨h1, h2⟩ ↦ by subst h1 h2; omega
  exact ⟨Matrix.blockTriangular_single hij r, fun a b' a' b'' _ _ hdiff hlt ↦ by
    change Matrix.single i j r a b' = Matrix.single i j r a' b''
    rw [hs a b' hlt, hs a' b'' (by omega)]⟩
private lemma diag_mul_jordanShift_pow_apply {n : ℕ} {R : Type*} [Ring R] (r : R) (k : ℕ)
    (a b : Fin n) : (Matrix.diagonal (fun _ : Fin n ↦ r) * Matrix.jordanShift R n ^ k) a b =
      if a.1 + k = b.1 then r else 0 := by
  simp only [Matrix.diagonal_mul, Matrix.jordanShift_pow_apply]; split_ifs <;> simp
private lemma diag_mul_jordanShift_pow_mem_matrixVn {n : ℕ} {R : Type*} [Ring R] [StarRing R]
    (r : R) (k : ℕ) : AntiDiagMatrix.ofMat
      (Matrix.diagonal (fun _ : Fin n ↦ r) * Matrix.jordanShift R n ^ k) ∈ matrixVn n R := by
  rw [mem_matrixVn_iff]; refine ⟨fun i j hji ↦ ?_, fun i j i' j' hij hi'j' hd ↦ ?_⟩
  · change (Matrix.diagonal (fun _ : Fin n ↦ r) * Matrix.jordanShift R n ^ k) i j = 0
    rw [diag_mul_jordanShift_pow_apply, ite_eq_right]; have : j.1 < i.1 := hji; omega
  · change (Matrix.diagonal (fun _ : Fin n ↦ r) * Matrix.jordanShift R n ^ k) i j =
      (Matrix.diagonal (fun _ : Fin n ↦ r) * Matrix.jordanShift R n ^ k) i' j'
    simp only [diag_mul_jordanShift_pow_apply]
    have hiff : i.1 + k = j.1 ↔ i'.1 + k = j'.1 := by
      have : i.1 ≤ j.1 := hij; have : i'.1 ≤ j'.1 := hi'j'; omega
    by_cases h : i.1 + k = j.1 <;> simp [h, hiff.mp, mt hiff.mpr]
private lemma sum_single_if_apply {n : ℕ} {R : Type*} [Ring R] (P : Fin n → Fin n → Prop)
    [DecidableRel P] (c : Fin n → Fin n → R) (a b : Fin n) :
    (∑ i : Fin n, ∑ j : Fin n, if P i j then Matrix.single i j (c i j) else 0) a b =
      if P a b then c a b else 0 := by
  rw [Matrix.sum_apply, Finset.sum_eq_single a (fun i _ hi ↦ by
      rw [Matrix.sum_apply]; exact Finset.sum_eq_zero fun j _ ↦ by
        split_ifs <;> [exact Matrix.single_apply_of_ne _ _ _ _ _ fun ⟨h, _⟩ ↦ hi h; rfl])
    (fun h ↦ absurd (Finset.mem_univ a) h), Matrix.sum_apply, Finset.sum_eq_single b
    (fun j _ hj ↦ by split_ifs <;>
      [exact Matrix.single_apply_of_ne _ _ _ _ _ fun ⟨_, h⟩ ↦ hj h; rfl])
    (fun h ↦ absurd (Finset.mem_univ b) h)]; split_ifs <;> simp
private lemma sum_single_row_if_apply {n : ℕ} {R : Type*} [Ring R] (r : Fin n)
    (P : Fin n → Prop) [DecidablePred P] (d : Fin n → R) (a b : Fin n) :
    (∑ j : Fin n, if P j then Matrix.single r j (d j) else 0) a b =
      if a = r ∧ P b then d b else 0 := by
  rw [Matrix.sum_apply, Finset.sum_eq_single b]
  · split_ifs with hc ha h
    · rw [ha.1, Matrix.single_apply_same]
    · exact Matrix.single_apply_of_ne _ _ _ _ _ fun ⟨h1, _⟩ ↦ ha ⟨h1.symm, hc⟩
    · exact absurd h.2 hc
    · rfl
  · intro j _ hj; split_ifs <;> [exact Matrix.single_apply_of_ne _ _ _ _ _ fun ⟨_, h⟩ ↦ hj h; rfl]
  · intro h; exact absurd (Finset.mem_univ b) h
private lemma mem_boundedUpperToeplitz_iff_exists_sum {n b shift : ℕ} (hn : 2 ≤ n) (hb1 : 1 ≤ b)
    (hbn : b ≤ n) (hsh : 1 ≤ shift) {R : Type*} [Ring R] [StarRing R] (M : AntiDiagMatrix n R) :
    M ∈ boundedUpperToeplitzStarSubalgebra n b R ↔ ∃ (a : R) (d : ℕ → R) (c : Fin n → Fin n → R),
      M.toMat = Matrix.scalar (Fin n) a + (∑ l ∈ Finset.Icc (shift + 1) (shift + b - 1),
        Matrix.diagonal (fun _ : Fin n ↦ d l) * Matrix.jordanShift R n ^ (l - shift)) +
        ∑ i : Fin n, ∑ j : Fin n, if b ≤ j.1 - i.1 ∧ i ≤ j then Matrix.single i j (c i j)
          else 0 := by classical
  refine ⟨fun hM ↦ ⟨M.toMat ⟨0, by omega⟩ ⟨0, by omega⟩, fun l ↦ if hl : l - shift < n then
      M.toMat ⟨0, by omega⟩ ⟨l - shift, hl⟩ else 0, M.toMat, ?_⟩, fun ⟨a, d, c, hEq⟩ ↦ ?_⟩
  · ext a b'; simp only [Matrix.add_apply, Matrix.scalar_apply]
    rw [sum_single_if_apply (fun i j ↦ b ≤ j.1 - i.1 ∧ i ≤ j) M.toMat a b']
    simp only [Matrix.sum_apply, diag_mul_jordanShift_pow_apply]
    rcases lt_trichotomy a b' with hlt | rfl | hji
    · rw [Matrix.diagonal_apply_ne _ hlt.ne, zero_add]; have hlt' : a.1 < b'.1 := hlt
      by_cases hbd : b'.1 - a.1 < b
      · rw [ite_eq_right (fun _ ↦ by omega), add_zero]; symm
        have hba : b'.1 - a.1 < n := by have := b'.isLt; omega
        refine (Finset.sum_eq_single (b'.1 - a.1 + shift) (fun l _ hn ↦ ite_eq_right fun h ↦ hn
            (by omega)) (fun hn ↦ absurd (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) hn)).trans ?_
        simp only [Nat.add_sub_cancel, hba, ↓reduceDIte,
          ite_eq_left (by omega : a.1 + (b'.1 - a.1) = b'.1)]
        exact (hM.2 a b' ⟨0, by omega⟩ ⟨b'.1 - a.1, hba⟩ hlt.le (by simp) (by simp) hbd).symm
      · rw [Finset.sum_eq_zero (fun l hl ↦ ite_eq_right fun _ ↦ by
          simp only [Finset.mem_Icc] at hl; omega), zero_add, ite_eq_left ⟨by omega, hlt.le⟩]
    · rw [Matrix.diagonal_apply_eq, hM.2 a a ⟨0, by omega⟩ ⟨0, by omega⟩ le_rfl le_rfl (by simp)
        (by omega), ite_eq_right (fun _ ↦ by omega), add_zero, Finset.sum_eq_zero
        (fun l hl ↦ ite_eq_right fun _ ↦ by simp only [Finset.mem_Icc] at hl; omega), add_zero]
    · rw [hM.1 hji, Matrix.diagonal_apply_ne _ (ne_of_gt hji), zero_add, ite_eq_right
        fun hc ↦ absurd hc.2 (not_le_of_gt hji), add_zero]
      exact (Finset.sum_eq_zero fun l hl ↦ ite_eq_right fun _ ↦ by
        simp only [Finset.mem_Icc] at hl; have : b'.1 < a.1 := hji; omega).symm
  · have hle : matrixVn n R ≤ boundedUpperToeplitzStarSubalgebra n b R :=
      matrixVn_def n R ▸ boundedUpperToeplitz_le_of_le hbn
    change AntiDiagMatrix.ofMat M.toMat ∈ boundedUpperToeplitzStarSubalgebra n b R; rw [hEq]
    refine add_mem (add_mem (hle (scalar_mem_matrixVn a)) (sum_mem fun l _ ↦
      hle (diag_mul_jordanShift_pow_mem_matrixVn _ _))) (sum_mem fun i _ ↦ sum_mem fun j _ ↦ ?_)
    split_ifs with hc <;>
      [exact single_mem_boundedUpperToeplitz_of_ge hc.2 hc.1 _; exact zero_mem _]
/-- Exact generator-sum correspondence for $S_n(R) = R I_n + \sum_{i < j} R E_{i,j}$ ($2 \le n$). -/
theorem mem_matrixSn_iff_exists_sum {n : ℕ} (hn : 2 ≤ n) {R : Type*} [Ring R] [StarRing R]
    (M : AntiDiagMatrix n R) : M ∈ matrixSn n R ↔ ∃ (a : R) (c : Fin n → Fin n → R),
      M.toMat = Matrix.scalar (Fin n) a + ∑ i : Fin n, ∑ j : Fin n,
        if i < j then Matrix.single i j (c i j) else 0 := by
  rw [matrixSn_def, mem_boundedUpperToeplitz_iff_exists_sum hn le_rfl (by omega) le_rfl]
  have hiff (i j : Fin n) : (1 ≤ j.1 - i.1 ∧ i ≤ j) ↔ i < j := by rw [Fin.lt_def, Fin.le_def]; omega
  simp only [Finset.Icc_eq_empty (by omega : ¬ 1 + 1 ≤ 1 + 1 - 1), Finset.sum_empty, add_zero, hiff]
  exact ⟨fun ⟨a, _, c, h⟩ ↦ ⟨a, c, h⟩, fun ⟨a, c, h⟩ ↦ ⟨a, fun _ ↦ 0, c, h⟩⟩
/-- Exact generator-sum form for $V_n(R) = R I_n + \sum_{l=2}^n R V_n^{l-1}$ ($2 \le n$). -/
theorem mem_matrixVn_iff_exists_sum {n : ℕ} (hn : 2 ≤ n) {R : Type*} [Ring R] [StarRing R]
    (M : AntiDiagMatrix n R) : M ∈ matrixVn n R ↔ ∃ (a : R) (d : ℕ → R),
      M.toMat = Matrix.scalar (Fin n) a + ∑ l ∈ Finset.Icc 2 n,
        Matrix.diagonal (fun _ : Fin n ↦ d l) * Matrix.jordanShift R n ^ (l - 1) := by
  rw [matrixVn_def, mem_boundedUpperToeplitz_iff_exists_sum hn (by omega) le_rfl le_rfl]
  have hf (i j : Fin n) : ¬ (n ≤ j.1 - i.1 ∧ i ≤ j) := fun ⟨h, _⟩ ↦ by have := j.isLt; omega
  simp only [show 1 + 1 = 2 from rfl, show 1 + n - 1 = n from by omega, hf, ↓reduceIte,
    Finset.sum_const_zero, add_zero]
  exact ⟨fun ⟨a, d, _, h⟩ ↦ ⟨a, d, h⟩, fun ⟨a, d, h⟩ ↦ ⟨a, d, fun _ _ ↦ 0, h⟩⟩
/-- Exact generator-sum correspondence for $A_n(R)$ ($2 \le n$). -/
theorem mem_matrixAn_iff_exists_sum {n : ℕ} (hn : 2 ≤ n) {R : Type*} [Ring R] [StarRing R]
    (M : AntiDiagMatrix n R) : M ∈ matrixAn n R ↔ ∃ (a : R) (d : ℕ → R) (c : Fin n → Fin n → R),
      M.toMat = Matrix.scalar (Fin n) a + (∑ l ∈ Finset.Icc 2 (n / 2),
        Matrix.diagonal (fun _ : Fin n ↦ d l) * Matrix.jordanShift R n ^ (l - 1)) +
        ∑ i : Fin n, ∑ j : Fin n, if (i.1 + 1 ≤ (n + 1) / 2 ∧ n / 2 + (i.1 + 1) ≤ j.1 + 1) then
          Matrix.single i j (c i j) else 0 := by
  rw [matrixAn_def, mem_boundedUpperToeplitz_iff_exists_sum hn (by omega)
    (Nat.div_le_self n 2) le_rfl]
  have hiff (i j : Fin n) : (n / 2 ≤ j.1 - i.1 ∧ i ≤ j) ↔ (i.1 + 1 ≤ (n + 1) / 2 ∧
      n / 2 + (i.1 + 1) ≤ j.1 + 1) := by have := j.isLt; rw [Fin.le_def]; omega
  simp only [show 1 + 1 = 2 from rfl, show 1 + n / 2 - 1 = n / 2 from by omega, hiff]
/-- Exact generator-sum correspondence for $U_n(R)$ ($2 \le n$). -/
theorem mem_matrixUn_iff_exists_sum {n : ℕ} (hn : 2 ≤ n) {R : Type*} [Ring R] [StarRing R]
    (M : AntiDiagMatrix n R) : M ∈ matrixUn n R ↔ ∃ (a : R) (c : Fin n → Fin n → R) (d : Fin n → R),
      M.toMat = Matrix.scalar (Fin n) a + (∑ i : Fin n, ∑ j : Fin n,
        if (i.1 + 1 ≤ (n - 1) / 2 ∧ n / 2 + 1 ≤ j.1 + 1) then
          Matrix.single i j (c i j) else 0) + ∑ j : Fin n,
        if ((n - 1) / 2 + 2 ≤ j.1 + 1) then Matrix.single ⟨(n - 1) / 2, by omega⟩ j (d j)
          else 0 := by classical
  refine ⟨fun hM ↦ ⟨M.toMat ⟨0, by omega⟩ ⟨0, by omega⟩, M.toMat,
      fun j ↦ M.toMat ⟨(n - 1) / 2, by omega⟩ j, ?_⟩, fun ⟨a, c, d, hEq⟩ ↦ ?_⟩
  · ext a b; simp only [Matrix.add_apply, Matrix.scalar_apply]
    rw [sum_single_if_apply (fun i j ↦ i.1 + 1 ≤ (n - 1) / 2 ∧ n / 2 + 1 ≤ j.1 + 1) M.toMat a b,
      sum_single_row_if_apply ⟨(n - 1) / 2, by omega⟩ (fun j ↦ (n - 1) / 2 + 2 ≤ j.1 + 1) _ a b]
    by_cases hab : a = b
    · subst hab; rw [Matrix.diagonal_apply_eq, hM.1 a ⟨0, by omega⟩, ite_eq_right (fun _ ↦ by
        omega), ite_eq_right (fun h ↦ by have := congrArg Fin.val h.1; dsimp at this; omega),
        add_zero, add_zero]
    · rw [Matrix.diagonal_apply_ne _ hab, zero_add]
      by_cases h1 : a.1 < (n - 1) / 2 ∧ n / 2 ≤ b.1
      · rw [ite_eq_left ⟨by omega, by omega⟩, ite_eq_right (fun h ↦ by
          have := congrArg Fin.val h.1; dsimp at this; omega), add_zero]
      · by_cases h2 : a.1 = (n - 1) / 2 ∧ (n - 1) / 2 + 1 ≤ b.1
        · rw [ite_eq_right (fun _ ↦ by omega), ite_eq_left ⟨Fin.ext h2.1, by omega⟩, zero_add]
          exact congrArg (fun r : Fin n ↦ M.toMat r b) (Fin.ext h2.1)
        · rw [hM.2 a b hab (not_or.mpr ⟨h1, h2⟩), ite_eq_right (fun h ↦ h1 ⟨by omega, by omega⟩),
            ite_eq_right (fun h ↦ h2 ⟨congrArg Fin.val h.1, by omega⟩), add_zero]
  · have hs (i j : Fin n) (hu : (i.1 < (n - 1) / 2 ∧ n / 2 ≤ j.1) ∨
        (i.1 = (n - 1) / 2 ∧ (n - 1) / 2 + 1 ≤ j.1)) (r : R) :
        AntiDiagMatrix.ofMat (Matrix.single i j r) ∈ matrixUn n R :=
      ⟨fun x y ↦ by have hk (k : Fin n) : ¬ (i = k ∧ j = k) :=
                      fun ⟨h1, h2⟩ ↦ (uCond_lt hu).ne (h1.trans h2.symm)
                    simp [Matrix.single_apply_of_ne _ _ _ _ _ (hk x),
                      Matrix.single_apply_of_ne _ _ _ _ _ (hk y)],
       fun x y _ hn ↦ Matrix.single_apply_of_ne _ _ _ _ _ fun ⟨h1, h2⟩ ↦ by
         subst h1 h2; exact hn hu⟩
    change AntiDiagMatrix.ofMat M.toMat ∈ matrixUn n R; rw [hEq]
    refine add_mem (add_mem (scalar_mem_matrixUn a) (sum_mem fun i _ ↦ sum_mem fun j _ ↦ ?_))
      (sum_mem fun j _ ↦ ?_)
    · split_ifs with hc <;> [exact hs i j (Or.inl ⟨by omega, by omega⟩) _; exact zero_mem _]
    · split_ifs with hc <;> [exact hs ⟨(n - 1) / 2, by omega⟩ j (Or.inr ⟨rfl, by omega⟩) _;
        exact zero_mem _]
/-- Exact generator-sum correspondence for $B_n(R)$ ($2 \le n$). -/
theorem mem_matrixBn_iff_exists_sum {n : ℕ} (hn : 2 ≤ n) {R : Type*} [Ring R] [StarRing R]
    (M : AntiDiagMatrix n R) : M ∈ matrixBn n R ↔ ∃ (a : R) (d : ℕ → R) (c : Fin n → Fin n → R),
      M.toMat = Matrix.scalar (Fin n) a + (∑ l ∈ Finset.Icc 3 (n / 2),
        Matrix.diagonal (fun _ : Fin n ↦ d l) * Matrix.jordanShift R n ^ (l - 2)) +
        ∑ i : Fin n, ∑ j : Fin n,
          if (i.1 + 1 ≤ (n + 1) / 2 + 1 ∧ n / 2 + (i.1 + 1) - 1 ≤ j.1 + 1) then
            Matrix.single i j (c i j) else 0 := by classical
  by_cases hn4 : 4 ≤ n
  · rw [matrixBn_def, mem_boundedUpperToeplitz_iff_exists_sum (shift := 2) hn (by omega)
      (le_trans (Nat.sub_le _ _) (Nat.div_le_self n 2)) (by omega)]
    have hiff (i j : Fin n) : (n / 2 - 1 ≤ j.1 - i.1 ∧ i ≤ j) ↔ (i.1 + 1 ≤ (n + 1) / 2 + 1 ∧
        n / 2 + (i.1 + 1) - 1 ≤ j.1 + 1) := by have := j.isLt; rw [Fin.le_def]; omega
    rw [show (2 : ℕ) + 1 = 3 from rfl, show 2 + (n / 2 - 1) - 1 = n / 2 from by omega]
    simp only [hiff]
  · have hiff (i j : Fin n) : (i.1 + 1 ≤ (n + 1) / 2 + 1 ∧ n / 2 + (i.1 + 1) - 1 ≤ j.1 + 1) ↔
        i ≤ j := by have := i.isLt; rw [Fin.le_def]; omega
    simp only [Finset.Icc_eq_empty (by omega : ¬ 3 ≤ n / 2), Finset.sum_empty, add_zero, hiff]
    refine ⟨fun hM ↦ ⟨0, fun _ ↦ 0, M.toMat, ?_⟩, fun ⟨a, _, c, hEq⟩ ↦ ?_⟩
    · ext a b; rw [Matrix.add_apply, Matrix.scalar_apply, Matrix.diagonal_zero, Matrix.zero_apply,
        zero_add, sum_single_if_apply (fun i j ↦ i ≤ j) M.toMat a b]
      by_cases hab : a ≤ b <;> [rw [ite_eq_left hab]; rw [ite_eq_right hab, hM.1 (not_le.mp hab)]]
    · change AntiDiagMatrix.ofMat M.toMat ∈ matrixBn n R; rw [hEq]
      refine add_mem (scalar_mem_matrixBn a) (sum_mem fun i _ ↦ sum_mem fun j _ ↦ ?_)
      split_ifs with hij <;> [exact (matrixBn_def n R).symm ▸
        single_mem_boundedUpperToeplitz_of_ge hij (by omega) _; exact zero_mem _]
end AntiDiagMatrices

/-! ### 2. Master Theorem, Proposition 2.3, Erratum Witnesses, and Rickart Products -/
section TriangularMasterAndProp23
private lemma scalar_antiDiag_comm {n : ℕ} {A : Type*} [CommRing A] (a : A)
    (M : AntiDiagMatrix n A) : M * AntiDiagMatrix.ofMat (Matrix.scalar (Fin n) a) =
      AntiDiagMatrix.ofMat (Matrix.scalar (Fin n) a) * M := by
  ext i j; change (M.toMat * Matrix.scalar (Fin n) a) i j = (Matrix.scalar (Fin n) a * M.toMat) i j
  rw [Matrix.scalar_apply, Matrix.mul_diagonal, Matrix.diagonal_mul]; exact mul_comm _ _
private lemma ppow_mul_proj_of_commute {R : Type*} [Ring R] (M G : R) (hcomm : M * G = G * M)
    (hG : G * G = G) (k : ℕ+) : Semigroup.ppow (M * G) k = Semigroup.ppow M k * G := by
  induction k using PNat.recOn with
  | one => simp
  | succ m ih =>
    rw [Semigroup.ppow_succ, ih, Semigroup.ppow_succ]
    calc Semigroup.ppow M m * G * (M * G) = Semigroup.ppow M m * (G * M) * G := by simp [mul_assoc]
      _ = Semigroup.ppow M m * (M * G) * G := by rw [hcomm]
      _ = Semigroup.ppow M m * M * (G * G) := by simp [mul_assoc]
      _ = Semigroup.ppow M m * M * G := by rw [hG]
private lemma single_mul_single_eq_zero {n : ℕ} {R : Type*} [Ring R] {i j k l : Fin n}
    (h : j ≠ k) (a b : R) : Matrix.single i j a * Matrix.single k l b = 0 := by
  ext x y; rw [Matrix.mul_apply, Matrix.zero_apply]; refine Finset.sum_eq_zero fun t _ ↦ ?_
  by_cases hjt : j = t
  · rw [Matrix.single_apply_of_ne k l b t y (fun ⟨hkt, _⟩ ↦ h (hjt.trans hkt.symm)), mul_zero]
  · rw [Matrix.single_apply_of_ne i j a x t (fun ⟨_, hjt'⟩ ↦ hjt hjt'), zero_mul]
/-- Master stabilization and generalized-Rickart theorem for constant-diagonal upper-triangular
$*$-subalgebras of `AntiDiagMatrix n A` over a commutative generalized Rickart $*$-ring $A$. -/
theorem exists_isGenRightProjAt_forall_le_of_constDiagUpperTriangularSubalgebra
    {A : Type*} [CommRing A] [StarRing A] [IsGenRickartStarRing A] {n : ℕ} (hn : 2 ≤ n)
    (B : StarSubalgebra ℤ (AntiDiagMatrix n A))
    (hscalar : ∀ a : A, AntiDiagMatrix.ofMat (Matrix.scalar (Fin n) a) ∈ B)
    (hupper : ∀ M ∈ B, M.toMat.IsUpperTriangular ∧
      ∀ i : Fin n, M.toMat i i = M.toMat ⟨0, by omega⟩ ⟨0, by omega⟩) (M : B) :
    ∃ (n₀ : ℕ+) (E : B), ∀ K : ℕ+, n₀ ≤ K → IsGenRightProjAt M K E := by
  let a : A := (M : AntiDiagMatrix n A).toMat ⟨0, by omega⟩ ⟨0, by omega⟩
  obtain ⟨m, e, he⟩ := exists_isGenRightProjAt_of_isGenRickartStarRing a
  let E : B := ⟨AntiDiagMatrix.ofMat (Matrix.scalar (Fin n) e), hscalar e⟩
  have hEp : IsStarProjection E := isStarProjection_iff'.mpr ⟨Subtype.ext (by
    change AntiDiagMatrix.ofMat (Matrix.scalar (Fin n) e * Matrix.scalar (Fin n) e) = _
    rw [Matrix.scalar_apply, Matrix.diagonal_mul_diagonal]; congr 2; funext _
    exact he.isStarProjection.isIdempotentElem.eq), Subtype.ext (by
    change star (AntiDiagMatrix.ofMat (Matrix.scalar (Fin n) e)) = _
    rw [AntiDiagMatrix.star_ofMat_scalar, he.isStarProjection.isSelfAdjoint.star_eq])⟩
  have hcE : M * E = E * M := Subtype.ext (scalar_antiDiag_comm e (M : AntiDiagMatrix n A))
  refine ⟨m * ⟨n, by omega⟩, E, fun K hK ↦ isGenRightProjAt_iff.mpr ⟨hEp, ?_, fun Y hY ↦ ?_⟩⟩
  · suffices h0 : Semigroup.ppow M K * (1 - E) = 0 by
      rw [mul_sub, mul_one, sub_eq_zero] at h0; exact h0.symm
    rw [← ppow_mul_proj_of_commute M (1 - E) (by rw [mul_sub, sub_mul, mul_one, one_mul, hcE])
      hEp.one_sub.isIdempotentElem.eq K, Semigroup.ppow_eq_pow]; apply Subtype.ext
    let P : Matrix (Fin n) (Fin n) A := ((M * (1 - E) : B) : AntiDiagMatrix n A).toMat
    change P ^ (K : ℕ) = 0; have hPup : P.IsUpperTriangular := (hupper _ (M * (1 - E)).2).1
    have hPm : (P ^ (m : ℕ)).IsStrictlyUpperTriangular :=
      Matrix.isStrictlyUpperTriangular_iff_isUpperTriangular_and_diag.mpr ⟨hPup.pow _, fun i ↦ by
        have hPd : P i i = a * (1 - e) := by
          change (M.1.toMat * (1 - Matrix.scalar (Fin n) e)) i i = a * (1 - e)
          rw [mul_sub, mul_one, Matrix.sub_apply, Matrix.scalar_apply, Matrix.mul_diagonal,
            (hupper M.1 M.2).2 i]; ring
        rw [Matrix.pow_apply_diag_of_isUpperTriangular hPup, hPd, mul_pow, ← Semigroup.ppow_eq_pow,
          ← Semigroup.ppow_eq_pow, Semigroup.IsIdempotentElem.ppow_eq
            he.isStarProjection.one_sub.isIdempotentElem m, mul_sub, mul_one, he.ppow_mul,
          sub_self]⟩
    have hPmn : P ^ ((m : ℕ) * n) = 0 := by
      rw [pow_mul]; simpa only [Fintype.card_fin] using hPm.pow_card_eq_zero
    exact pow_eq_zero_of_le (hK : (m : ℕ) * n ≤ (K : ℕ)) hPmn
  · let Z : B := E * Y
    have hMZ : (M.1.toMat ^ (K : ℕ)) * Z.1.toMat = 0 := by
      have h := congrArg (fun x : B ↦ (x : AntiDiagMatrix n A).toMat)
        (show Semigroup.ppow M K * Z = 0 by dsimp [Z]; rw [← mul_assoc, Semigroup.ppow_eq_pow,
          (Commute.pow_left hcE (K : ℕ)).eq, ← Semigroup.ppow_eq_pow, mul_assoc, hY, mul_zero])
      simp only [Semigroup.ppow_eq_pow, MulMemClass.coe_mul, SubmonoidClass.coe_pow] at h
      exact h
    have heK := he.of_commute_le (mul_comm a e)
      (le_trans (Nat.le_mul_of_pos_right (m : ℕ) (by omega : 0 < n)) hK)
    have hZ0 (j : Fin n) (d : ℕ) : ∀ i : Fin n, n - 1 - i.1 = d → Z.1.toMat i j = 0 := by
      induction d using Nat.strong_induction_on with | _ d ih =>
      intro i _; have hsum : ∑ k : Fin n, (M.1.toMat ^ (K : ℕ)) i k * Z.1.toMat k j = 0 := by
        simpa only [Matrix.mul_apply, Matrix.zero_apply] using congrFun (congrFun hMZ i) j
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i), Finset.sum_eq_zero (fun k hk ↦
        by rcases lt_or_gt_of_ne (Finset.mem_erase.mp hk).1 with hlt | hgt
           · rw [(hupper M.1 M.2).1.pow (K : ℕ) hlt, zero_mul]
           · have := k.isLt; exact mul_eq_zero_of_right _ (ih (n - 1 - k.1)
               (by have : i.1 < k.1 := hgt; omega) k rfl)), add_zero,
        Matrix.pow_apply_diag_of_isUpperTriangular (hupper M.1 M.2).1, (hupper M.1 M.2).2 i,
        ← Semigroup.ppow_eq_pow] at hsum
      have hZe : Z.1.toMat i j = e * Y.1.toMat i j := by
        change (Matrix.scalar (Fin n) e * Y.1.toMat) i j = e * Y.1.toMat i j
        rw [Matrix.scalar_apply, Matrix.diagonal_mul]
      rw [hZe, ← he.isStarProjection.isIdempotentElem.eq, mul_assoc, ← hZe]
      exact heK.mul_eq_zero_of_ppow_mul hsum
    exact Subtype.ext (AntiDiagMatrix.ext fun i j ↦ hZ0 j (n - 1 - i.1) i rfl)
/-- Any constant-diagonal upper-triangular $*$-subalgebra $B \subseteq \mathrm{AntiDiagMatrix}\, n\,
A$ over a commutative generalized Rickart $*$-ring $A$ ($2 \le n$) is generalized Rickart. -/
theorem isGenRickartStarRing_of_constDiagUpperTriangularSubalgebra
    {A : Type*} [CommRing A] [StarRing A] [IsGenRickartStarRing A] {n : ℕ} (hn : 2 ≤ n)
    (B : StarSubalgebra ℤ (AntiDiagMatrix n A))
    (hscalar : ∀ a : A, AntiDiagMatrix.ofMat (Matrix.scalar (Fin n) a) ∈ B)
    (hupper : ∀ M ∈ B, M.toMat.IsUpperTriangular ∧
      ∀ i : Fin n, M.toMat i i = M.toMat ⟨0, by omega⟩ ⟨0, by omega⟩) :
    IsGenRickartStarRing B :=
  let _ : IsGenWeaklyRickartStarRing B := ⟨fun M ↦ let ⟨n₀, E, hE⟩ :=
    exists_isGenRightProjAt_forall_le_of_constDiagUpperTriangularSubalgebra hn B hscalar hupper M
    ⟨E, n₀, hE n₀ le_rfl⟩⟩
  (isGenRickartStarRing_iff_isGenWeaklyRickartStarRing_and_exists_unity B).mpr
    ⟨inferInstance, 1, fun M ↦ ⟨one_mul M, mul_one M⟩⟩
private lemma isGenRickartStarRing_of_le_matrixSn {A : Type*} [CommRing A] [StarRing A]
    [IsGenRickartStarRing A] {n : ℕ} (hn : 2 ≤ n) (B : StarSubalgebra ℤ (AntiDiagMatrix n A))
    (hscalar : ∀ a : A, AntiDiagMatrix.ofMat (Matrix.scalar (Fin n) a) ∈ B)
    (hle : B ≤ matrixSn n A) : IsGenRickartStarRing B :=
  isGenRickartStarRing_of_constDiagUpperTriangularSubalgebra hn B hscalar fun M hM ↦
    let h := mem_matrixSn_iff.mp (hle hM); ⟨h.1, fun i ↦ h.2 i ⟨0, by omega⟩⟩
/-- Any $*$-subalgebra $B \subseteq \mathrm{AntiDiagMatrix}\, n\, A$ ($2 \le n$, $[Nontrivial\, A]$)
containing $E_{0, n-1}$ is neither proper nor Rickart. -/
theorem not_isRickartStarRing_of_corner_antiDiagSubalgebra
    {A : Type*} [Ring A] [StarRing A] [Nontrivial A] {n : ℕ} (hn : 2 ≤ n)
    (B : StarSubalgebra ℤ (AntiDiagMatrix n A))
    (hcorner : AntiDiagMatrix.ofMat (Matrix.single ⟨0, by omega⟩ ⟨n - 1, by omega⟩ (1 : A)) ∈ B) :
    ¬ IsProperStar B ∧ ¬ IsRickartStarRing B := by
  let i0 : Fin n := ⟨0, by omega⟩; let i1 : Fin n := ⟨n - 1, by omega⟩
  have hne : i0 ≠ i1 := fun h ↦ by have := congrArg Fin.val h; dsimp [i0, i1] at this; omega
  let X : B := ⟨AntiDiagMatrix.ofMat (Matrix.single i0 i1 (1 : A)), hcorner⟩
  have hXne : X ≠ 0 := fun h0 ↦ one_ne_zero (by
    have h0' := congrArg (fun b : B ↦ b.1.toMat i0 i1) h0
    change Matrix.single i0 i1 (1 : A) i0 i1 = 0 at h0'; rwa [Matrix.single_apply_same] at h0')
  have hXs : star X = X := Subtype.ext (by
    change star (AntiDiagMatrix.ofMat (Matrix.single i0 i1 (1 : A))) = _
    rw [AntiDiagMatrix.star_ofMat_single, star_one]; congr 2; ext
    simp [i0, i1, Fin.val_rev]; omega)
  have hXsq : X * X = 0 := Subtype.ext (congrArg AntiDiagMatrix.ofMat
    (single_mul_single_eq_zero hne.symm 1 1))
  refine ⟨fun hP ↦ hXne (by let _ := hP; exact mul_star_self_eq_zero.mp (by rw [hXs, hXsq])),
    fun hRic ↦ ?_⟩
  obtain ⟨g, hg, hEq⟩ := @IsRickartStarRing.exists_rightAnnElem_eq B _ _ hRic X
  obtain ⟨z, hz⟩ := hEq ▸ (mem_rightAnnElem_iff.mpr hXsq)
  have hgX : g * X = X := by rw [← hz, ← mul_assoc, hg.isIdempotentElem.eq]
  have hXg : X * g = X := by rw [← hXs, ← hg.isSelfAdjoint.star_eq, ← star_mul, hgX, hXs]
  exact hXne (hXg.symm.trans (mem_rightAnnElem_iff.mp (hEq.symm ▸ ⟨1, mul_one g⟩)))
/-- For $2 \le n$, $S_n(A)$ is a generalized Rickart $*$-ring. -/
theorem isGenRickartStarRing_matrixSn {A : Type*} [CommRing A] [StarRing A]
    [IsGenRickartStarRing A] {n : ℕ} (hn : 2 ≤ n) : IsGenRickartStarRing (matrixSn n A) :=
  isGenRickartStarRing_of_le_matrixSn hn (matrixSn n A) scalar_mem_matrixSn le_rfl
/-- For $2 \le n$ and $[Nontrivial\, A]$, $S_n(A)$ is not a Rickart $*$-ring. -/
theorem not_isRickartStarRing_matrixSn {A : Type*} [CommRing A] [StarRing A] [Nontrivial A]
    {n : ℕ} (hn : 2 ≤ n) : ¬ IsRickartStarRing (matrixSn n A) :=
  (not_isRickartStarRing_of_corner_antiDiagSubalgebra hn (matrixSn n A)
    (corner_single_mem_matrixSn hn A)).2
/-- For $2 \le n$, $V_n(A)$ is a generalized Rickart $*$-ring. -/
theorem isGenRickartStarRing_matrixVn {A : Type*} [CommRing A] [StarRing A]
    [IsGenRickartStarRing A] {n : ℕ} (hn : 2 ≤ n) : IsGenRickartStarRing (matrixVn n A) :=
  isGenRickartStarRing_of_le_matrixSn hn (matrixVn n A) scalar_mem_matrixVn
    ((matrixVn_le_matrixAn n A).trans (matrixAn_le_matrixSn hn A))
/-- For $2 \le n$ and $[Nontrivial\, A]$, $V_n(A)$ is not a Rickart $*$-ring. -/
theorem not_isRickartStarRing_matrixVn {A : Type*} [CommRing A] [StarRing A] [Nontrivial A]
    {n : ℕ} (hn : 2 ≤ n) : ¬ IsRickartStarRing (matrixVn n A) :=
  (not_isRickartStarRing_of_corner_antiDiagSubalgebra hn (matrixVn n A)
    (corner_single_mem_matrixVn hn A)).2
/-- For $2 \le n$, $A_n(A)$ is a generalized Rickart $*$-ring. -/
theorem isGenRickartStarRing_matrixAn {A : Type*} [CommRing A] [StarRing A]
    [IsGenRickartStarRing A] {n : ℕ} (hn : 2 ≤ n) : IsGenRickartStarRing (matrixAn n A) :=
  isGenRickartStarRing_of_le_matrixSn hn (matrixAn n A) scalar_mem_matrixAn
    (matrixAn_le_matrixSn hn A)
/-- For $2 \le n$ and $[Nontrivial\, A]$, $A_n(A)$ is not a Rickart $*$-ring. -/
theorem not_isRickartStarRing_matrixAn {A : Type*} [CommRing A] [StarRing A] [Nontrivial A]
    {n : ℕ} (hn : 2 ≤ n) : ¬ IsRickartStarRing (matrixAn n A) :=
  (not_isRickartStarRing_of_corner_antiDiagSubalgebra hn (matrixAn n A)
    (corner_single_mem_matrixAn hn A)).2
/-- For $2 \le n$, $U_n(A)$ is a generalized Rickart $*$-ring. -/
theorem isGenRickartStarRing_matrixUn {A : Type*} [CommRing A] [StarRing A]
    [IsGenRickartStarRing A] {n : ℕ} (hn : 2 ≤ n) : IsGenRickartStarRing (matrixUn n A) :=
  isGenRickartStarRing_of_le_matrixSn hn (matrixUn n A) scalar_mem_matrixUn
    (matrixUn_le_matrixSn n A)
/-- For $2 \le n$ and $[Nontrivial\, A]$, $U_n(A)$ is not a Rickart $*$-ring. -/
theorem not_isRickartStarRing_matrixUn {A : Type*} [CommRing A] [StarRing A] [Nontrivial A]
    {n : ℕ} (hn : 2 ≤ n) : ¬ IsRickartStarRing (matrixUn n A) :=
  (not_isRickartStarRing_of_corner_antiDiagSubalgebra hn (matrixUn n A)
    (corner_single_mem_matrixUn hn A)).2
/-- For $4 \le n$, $B_n(A)$ is a generalized Rickart $*$-ring. -/
theorem isGenRickartStarRing_matrixBn {A : Type*} [CommRing A] [StarRing A]
    [IsGenRickartStarRing A] {n : ℕ} (hn : 4 ≤ n) : IsGenRickartStarRing (matrixBn n A) :=
  isGenRickartStarRing_of_le_matrixSn (by omega) (matrixBn n A) scalar_mem_matrixBn
    (matrixBn_le_matrixSn hn A)
/-- For $2 \le n$ and $[Nontrivial\, A]$, $B_n(A)$ is not a Rickart $*$-ring. -/
theorem not_isRickartStarRing_matrixBn {A : Type*} [CommRing A] [StarRing A] [Nontrivial A]
    {n : ℕ} (hn : 2 ≤ n) : ¬ IsRickartStarRing (matrixBn n A) :=
  (not_isRickartStarRing_of_corner_antiDiagSubalgebra hn (matrixBn n A)
    (corner_single_mem_matrixBn hn A)).2
/-- For $n \in \{2, 3\}$ and nontrivial $R$, $E_{0,0} \in B_n(R)$ satisfies $E_{0,0} E_{0,0}^* = 0$
and $E_{0,0}^m = E_{0,0} \ne 0$, so $B_n(R)$ is neither weakly proper nor generalized Rickart. -/
theorem not_isGenRickartStarRing_matrixBn_of_le_three {R : Type*} [Ring R] [StarRing R]
    [Nontrivial R] {n : ℕ} (hn2 : 2 ≤ n) (hn3 : n ≤ 3) :
    ¬ IsWeaklyProperStar (matrixBn n R) ∧ ¬ IsGenRickartStarRing (matrixBn n R) := by
  let z0 : Fin n := ⟨0, by omega⟩
  let E₀ : matrixBn n R := ⟨AntiDiagMatrix.ofMat (Matrix.single z0 z0 (1 : R)),
    mem_matrixBn_iff.mpr ⟨Matrix.blockTriangular_single le_rfl 1, fun _ _ _ _ _ _ _ h ↦ by omega⟩⟩
  have hne : z0 ≠ z0.rev := fun h ↦ by have := congrArg Fin.val h; simp [z0] at this; omega
  have hE₀_ne : E₀ ≠ 0 := fun h0 ↦ one_ne_zero (by
    have h0' := congrArg (fun b : matrixBn n R ↦ b.1.toMat z0 z0) h0
    change Matrix.single z0 z0 (1 : R) z0 z0 = 0 at h0'; rwa [Matrix.single_apply_same] at h0')
  have hE₀_idem : E₀ * E₀ = E₀ := Subtype.ext (by
    ext i j; change (Matrix.single z0 z0 (1 : R) * Matrix.single z0 z0 (1 : R)) i j =
      Matrix.single z0 z0 (1 : R) i j; rw [Matrix.single_mul_single_same, mul_one])
  have hE₀_mul : E₀ * star E₀ = 0 := Subtype.ext (by
    change AntiDiagMatrix.ofMat (Matrix.single z0 z0 (1 : R) * (star (AntiDiagMatrix.ofMat
      (Matrix.single z0 z0 (1 : R)))).toMat) = 0
    rw [AntiDiagMatrix.star_ofMat_single, star_one]; exact congrArg AntiDiagMatrix.ofMat
      (single_mul_single_eq_zero hne 1 1))
  have hnotWP : ¬ IsWeaklyProperStar (matrixBn n R) := fun hWP ↦ by
    obtain ⟨m, hm⟩ := hWP.exists_ppow_eq_zero_of_mul_star_self hE₀_mul
    exact hE₀_ne (by rwa [Semigroup.IsIdempotentElem.ppow_eq hE₀_idem m] at hm)
  exact ⟨hnotWP, fun _ ↦ hnotWP inferInstance⟩
/-- Counterexample on $B_2(\mathbb{C})$: fails weak properness and generalized Rickart. -/
theorem not_isGenRickartStarRing_matrixBn_two_complex :
    ¬ IsWeaklyProperStar (matrixBn 2 ℂ) ∧ ¬ IsGenRickartStarRing (matrixBn 2 ℂ) :=
  not_isGenRickartStarRing_matrixBn_of_le_three (R := ℂ) (by omega) (by omega)
/-- Counterexample on $B_3(\mathbb{C})$: fails weak properness and generalized Rickart. -/
theorem not_isGenRickartStarRing_matrixBn_three_complex :
    ¬ IsWeaklyProperStar (matrixBn 3 ℂ) ∧ ¬ IsGenRickartStarRing (matrixBn 3 ℂ) :=
  not_isGenRickartStarRing_matrixBn_of_le_three (R := ℂ) (by omega) (by omega)
private lemma prod_of_isGen_not_Ric {A B : Type*} [NonUnitalRing A] [StarRing A]
    [NonUnitalRing B] [StarRing B] [IsRickartStarRing A] (hG : IsGenRickartStarRing B)
    (hNR : ¬ IsRickartStarRing B) : IsGenRickartStarRing (A × B) ∧ ¬ IsRickartStarRing (A × B) :=
  let _ := hG; ⟨isGenRickartStarRing_prod_of_isRickart_left, not_isRickartStarRing_prod_right hNR⟩
/-- Product of Rickart $A$ with $S_n(\mathbb{C})$ ($2 \le n$) is gen. Rickart, not Rickart. -/
theorem isGenRickartStarRing_prod_matrixSn_complex {A : Type*} [NonUnitalRing A] [StarRing A]
    [IsRickartStarRing A] {n : ℕ} (hn : 2 ≤ n) :
    IsGenRickartStarRing (A × matrixSn n ℂ) ∧ ¬ IsRickartStarRing (A × matrixSn n ℂ) :=
  prod_of_isGen_not_Ric (isGenRickartStarRing_matrixSn hn) (not_isRickartStarRing_matrixSn hn)
/-- Product of Rickart $A$ with $V_n(\mathbb{C})$ ($2 \le n$) is gen. Rickart, not Rickart. -/
theorem isGenRickartStarRing_prod_matrixVn_complex {A : Type*} [NonUnitalRing A] [StarRing A]
    [IsRickartStarRing A] {n : ℕ} (hn : 2 ≤ n) :
    IsGenRickartStarRing (A × matrixVn n ℂ) ∧ ¬ IsRickartStarRing (A × matrixVn n ℂ) :=
  prod_of_isGen_not_Ric (isGenRickartStarRing_matrixVn hn) (not_isRickartStarRing_matrixVn hn)
/-- Product of Rickart $A$ with $A_n(\mathbb{C})$ ($2 \le n$) is gen. Rickart, not Rickart. -/
theorem isGenRickartStarRing_prod_matrixAn_complex {A : Type*} [NonUnitalRing A] [StarRing A]
    [IsRickartStarRing A] {n : ℕ} (hn : 2 ≤ n) :
    IsGenRickartStarRing (A × matrixAn n ℂ) ∧ ¬ IsRickartStarRing (A × matrixAn n ℂ) :=
  prod_of_isGen_not_Ric (isGenRickartStarRing_matrixAn hn) (not_isRickartStarRing_matrixAn hn)
/-- Product of Rickart $A$ with $U_n(\mathbb{C})$ ($2 \le n$) is gen. Rickart, not Rickart. -/
theorem isGenRickartStarRing_prod_matrixUn_complex {A : Type*} [NonUnitalRing A] [StarRing A]
    [IsRickartStarRing A] {n : ℕ} (hn : 2 ≤ n) :
    IsGenRickartStarRing (A × matrixUn n ℂ) ∧ ¬ IsRickartStarRing (A × matrixUn n ℂ) :=
  prod_of_isGen_not_Ric (isGenRickartStarRing_matrixUn hn) (not_isRickartStarRing_matrixUn hn)
/-- Product of Rickart $A$ with $B_n(\mathbb{C})$ ($4 \le n$) is gen. Rickart, not Rickart. -/
theorem isGenRickartStarRing_prod_matrixBn_complex {A : Type*} [NonUnitalRing A] [StarRing A]
    [IsRickartStarRing A] {n : ℕ} (hn : 4 ≤ n) :
    IsGenRickartStarRing (A × matrixBn n ℂ) ∧ ¬ IsRickartStarRing (A × matrixBn n ℂ) :=
  prod_of_isGen_not_Ric (isGenRickartStarRing_matrixBn hn)
    (not_isRickartStarRing_matrixBn (by omega))
end TriangularMasterAndProp23

/-! ### 3. Banach $*$-Algebras, Von Neumann Baer $*$-Rings, and Example 2.4 -/

section BanachAndVonNeumann

/-- Additive equivalence identifying `AntiDiagMatrix n A` with $\ell^1$ on `Fin n × Fin n`. -/
noncomputable def AntiDiagMatrix.toPiLp1 {n : ℕ} {A : Type*} [Ring A] :
    AntiDiagMatrix n A ≃+ PiLp 1 (fun _ : Fin n × Fin n ↦ A) where
  toFun M := WithLp.toLp 1 (fun p ↦ M.toMat p.1 p.2)
  invFun v := AntiDiagMatrix.ofMat (Matrix.of fun i j ↦ (WithLp.ofLp v) (i, j))
  left_inv M := by ext i j; rfl
  right_inv v := by ext ⟨i, j⟩; rfl
  map_add' M N := by ext ⟨i, j⟩; rfl

/-- Entrywise $\ell^1$ `NormedRing` structure on `AntiDiagMatrix n A` over any `[NormedRing A]`. -/
noncomputable instance instNormedRingAntiDiagMatrix {n : ℕ} {A : Type*} [NormedRing A] :
    NormedRing (AntiDiagMatrix n A) :=
  { instRingAntiDiagMatrix with
    norm M := ‖AntiDiagMatrix.toPiLp1 M‖
    dist M N := dist (AntiDiagMatrix.toPiLp1 M) (AntiDiagMatrix.toPiLp1 N)
    dist_self M := dist_self _
    dist_comm M N := dist_comm _ _
    dist_triangle L M N := dist_triangle _ _ _
    edist_dist M N := edist_dist (AntiDiagMatrix.toPiLp1 M) (AntiDiagMatrix.toPiLp1 N)
    eq_of_dist_eq_zero h := AntiDiagMatrix.toPiLp1.injective (eq_of_dist_eq_zero h)
    dist_eq M N := by
      change dist (AntiDiagMatrix.toPiLp1 M) (AntiDiagMatrix.toPiLp1 N) =
        ‖AntiDiagMatrix.toPiLp1 (-M + N)‖
      rw [dist_eq_norm, ← norm_neg (AntiDiagMatrix.toPiLp1 (-M + N)), ← map_neg]
      congr 2; ext ⟨i, j⟩
      change M.toMat i j - N.toMat i j = -(-M.toMat i j + N.toMat i j)
      abel
    norm_mul_le M N := by
      change ‖AntiDiagMatrix.toPiLp1 (M * N)‖ ≤
        ‖AntiDiagMatrix.toPiLp1 M‖ * ‖AntiDiagMatrix.toPiLp1 N‖
      simp only [PiLp.norm_eq_of_L1, Fintype.sum_prod_type]
      calc ∑ i : Fin n, ∑ j : Fin n, ‖(M.toMat * N.toMat) i j‖
          ≤ ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ‖M.toMat i k‖ * ‖N.toMat k j‖ :=
            Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ by
              rw [Matrix.mul_apply]
              exact (norm_sum_le Finset.univ _).trans
                (Finset.sum_le_sum fun k _ ↦ norm_mul_le (M.toMat i k) (N.toMat k j))
        _ = ∑ i : Fin n, ∑ k : Fin n, (‖M.toMat i k‖ * ∑ j : Fin n, ‖N.toMat k j‖) := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun k _ ↦ (Finset.mul_sum _ _ _).symm
        _ ≤ ∑ i : Fin n, ∑ k : Fin n,
              (‖M.toMat i k‖ * ∑ k' : Fin n, ∑ j : Fin n, ‖N.toMat k' j‖) :=
            Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left
              (Finset.single_le_sum (fun k' _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
                (Finset.mem_univ k)) (norm_nonneg _)
        _ = (∑ i : Fin n, ∑ k : Fin n, ‖M.toMat i k‖) *
              (∑ k' : Fin n, ∑ j : Fin n, ‖N.toMat k' j‖) := by
            simp_rw [← Finset.sum_mul] }

/-- Explicit $\ell^1$ norm formula `‖M‖ = ∑ i, ∑ j, ‖M.toMat i j‖` on `AntiDiagMatrix n A`. -/
theorem AntiDiagMatrix.norm_def {n : ℕ} {A : Type*} [NormedRing A] (M : AntiDiagMatrix n A) :
    ‖M‖ = ∑ i : Fin n, ∑ j : Fin n, ‖M.toMat i j‖ := by
  change ‖AntiDiagMatrix.toPiLp1 M‖ = _
  rw [PiLp.norm_eq_of_L1, Fintype.sum_prod_type]; rfl

/-- The anti-diagonal conjugate transpose is isometric on `AntiDiagMatrix n A`. -/
instance instNormedStarGroupAntiDiagMatrix {n : ℕ} {A : Type*} [NormedRing A] [StarRing A]
    [NormedStarGroup A] : NormedStarGroup (AntiDiagMatrix n A) where
  norm_star_le M := by
    rw [AntiDiagMatrix.norm_def, AntiDiagMatrix.norm_def]
    refine le_of_eq ?_
    simp only [AntiDiagMatrix.toMat_star, norm_star]
    calc ∑ i : Fin n, ∑ j : Fin n, ‖M.toMat j.rev i.rev‖
        = ∑ i : Fin n, ∑ j : Fin n, ‖M.toMat j i.rev‖ :=
          Finset.sum_congr rfl fun i _ ↦ Equiv.sum_comp Fin.revPerm fun j ↦ ‖M.toMat j i.rev‖
      _ = ∑ j : Fin n, ∑ i : Fin n, ‖M.toMat j i.rev‖ := Finset.sum_comm
      _ = ∑ j : Fin n, ∑ i : Fin n, ‖M.toMat j i‖ :=
          Finset.sum_congr rfl fun j _ ↦ Equiv.sum_comp Fin.revPerm fun i ↦ ‖M.toMat j i‖

/-- `𝕜`-algebra structure on `AntiDiagMatrix n A` over a base field `𝕜`. -/
instance instAlgebraAntiDiagMatrix {𝕜 : Type*} [Field 𝕜] {n : ℕ} {A : Type*} [Ring A]
    [Algebra 𝕜 A] : Algebra 𝕜 (AntiDiagMatrix n A) :=
  inferInstanceAs (Algebra 𝕜 (Matrix (Fin n) (Fin n) A))

/-- Compatibility of `star` on `AntiDiagMatrix n A` with `𝕜`-scalar multiplication. -/
instance instStarModuleAntiDiagMatrix {𝕜 : Type*} [Field 𝕜] [StarRing 𝕜] {n : ℕ} {A : Type*}
    [Ring A] [StarRing A] [Algebra 𝕜 A] [StarModule 𝕜 A] : StarModule 𝕜 (AntiDiagMatrix n A) where
  star_smul c M := by
    ext i j
    change star (c • M.toMat j.rev i.rev) = star c • star (M.toMat j.rev i.rev)
    exact star_smul c (M.toMat j.rev i.rev)

/-- `NormedAlgebra 𝕜` structure on `AntiDiagMatrix n A` for the $\ell^1$ matrix norm. -/
instance instNormedAlgebraAntiDiagMatrix {𝕜 : Type*} [NormedField 𝕜] {n : ℕ} {A : Type*}
    [NormedRing A] [NormedAlgebra 𝕜 A] : NormedAlgebra 𝕜 (AntiDiagMatrix n A) where
  norm_smul_le c M := by
    rw [AntiDiagMatrix.norm_def, AntiDiagMatrix.norm_def, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ ↦ norm_smul_le c (M.toMat i j)

/-- Isometric involution on any unital $*$-subring `S : StarSubalgebra ℤ (AntiDiagMatrix n A)`. -/
instance instNormedStarGroupAntiDiagSubalgebra {n : ℕ} {A : Type*} [NormedRing A] [StarRing A]
    [NormedStarGroup A] (S : StarSubalgebra ℤ (AntiDiagMatrix n A)) : NormedStarGroup S where
  norm_star_le x := NormedStarGroup.norm_star_le (x : AntiDiagMatrix n A)

/-- Predicate witnessing that `S : StarSubalgebra ℤ (AntiDiagMatrix n A)` is closed under scalar
multiplication by a base field `𝕜`. -/
class IsScalarClosedSubalgebra (𝕜 : Type*) [Field 𝕜] {n : ℕ} {A : Type*} [Ring A] [StarRing A]
    [Algebra 𝕜 A] (S : StarSubalgebra ℤ (AntiDiagMatrix n A)) : Prop where
  /-- Scalar multiples of elements of `S` remain in `S`. -/
  smul_mem : ∀ (c : 𝕜) {M : AntiDiagMatrix n A}, M ∈ S → c • M ∈ S

/-- `boundedUpperToeplitzStarSubalgebra n b A` is closed under `𝕜`-scalar multiplication. -/
instance instIsScalarClosedBoundedUpperToeplitz {𝕜 : Type*} [Field 𝕜] (n b : ℕ) (A : Type*)
    [Ring A] [StarRing A] [Algebra 𝕜 A] :
    IsScalarClosedSubalgebra 𝕜 (boundedUpperToeplitzStarSubalgebra n b A) where
  smul_mem c {M} hM := ⟨fun i j hji ↦ by
      change c • M.toMat i j = 0; rw [hM.1 hji, smul_zero],
    fun i j i' j' hij hi'j' hd hbd ↦ by
      change c • M.toMat i j = c • M.toMat i' j'
      rw [hM.2 i j i' j' hij hi'j' hd hbd]⟩

/-- `matrixSn n A` is closed under `𝕜`-scalar multiplication. -/
instance instIsScalarClosedMatrixSn {𝕜 : Type*} [Field 𝕜] (n : ℕ) (A : Type*) [Ring A]
    [StarRing A] [Algebra 𝕜 A] : IsScalarClosedSubalgebra 𝕜 (matrixSn n A) :=
  matrixSn_def n A ▸ inferInstance

/-- `matrixVn n A` is closed under `𝕜`-scalar multiplication. -/
instance instIsScalarClosedMatrixVn {𝕜 : Type*} [Field 𝕜] (n : ℕ) (A : Type*) [Ring A]
    [StarRing A] [Algebra 𝕜 A] : IsScalarClosedSubalgebra 𝕜 (matrixVn n A) :=
  matrixVn_def n A ▸ inferInstance

/-- `matrixAn n A` is closed under `𝕜`-scalar multiplication. -/
instance instIsScalarClosedMatrixAn {𝕜 : Type*} [Field 𝕜] (n : ℕ) (A : Type*) [Ring A]
    [StarRing A] [Algebra 𝕜 A] : IsScalarClosedSubalgebra 𝕜 (matrixAn n A) :=
  matrixAn_def n A ▸ inferInstance

/-- `matrixBn n A` is closed under `𝕜`-scalar multiplication. -/
instance instIsScalarClosedMatrixBn {𝕜 : Type*} [Field 𝕜] (n : ℕ) (A : Type*) [Ring A]
    [StarRing A] [Algebra 𝕜 A] : IsScalarClosedSubalgebra 𝕜 (matrixBn n A) :=
  matrixBn_def n A ▸ inferInstance

/-- `matrixUn n A` is closed under `𝕜`-scalar multiplication. -/
instance instIsScalarClosedMatrixUn {𝕜 : Type*} [Field 𝕜] (n : ℕ) (A : Type*) [Ring A]
    [StarRing A] [Algebra 𝕜 A] : IsScalarClosedSubalgebra 𝕜 (matrixUn n A) where
  smul_mem c {M} hM := ⟨fun i j ↦ by
      change c • M.toMat i i = c • M.toMat j j; rw [hM.1 i j],
    fun i j hij hnot ↦ by
      change c • M.toMat i j = 0; rw [hM.2 i j hij hnot, smul_zero]⟩

/-- `𝕜`-algebra structure on any scalar-closed `S : StarSubalgebra ℤ (AntiDiagMatrix n A)`. -/
instance instAlgebraAntiDiagSubalgebra {𝕜 : Type*} [Field 𝕜] {n : ℕ} {A : Type*} [Ring A]
    [StarRing A] [Algebra 𝕜 A] (S : StarSubalgebra ℤ (AntiDiagMatrix n A))
    [IsScalarClosedSubalgebra 𝕜 S] : Algebra 𝕜 S where
  smul c x := ⟨c • (x : AntiDiagMatrix n A), IsScalarClosedSubalgebra.smul_mem c x.2⟩
  algebraMap :=
    { toFun c := ⟨algebraMap 𝕜 (AntiDiagMatrix n A) c, by
        rw [Algebra.algebraMap_eq_smul_one]
        exact IsScalarClosedSubalgebra.smul_mem c (one_mem S)⟩
      map_one' := Subtype.ext (map_one _)
      map_mul' a b := Subtype.ext (map_mul _ a b)
      map_zero' := Subtype.ext (map_zero _)
      map_add' a b := Subtype.ext (map_add _ a b) }
  commutes' c x := Subtype.ext (Algebra.commutes c (x : AntiDiagMatrix n A))
  smul_def' c x := Subtype.ext (Algebra.smul_def c (x : AntiDiagMatrix n A))

/-- `StarModule 𝕜` structure on any scalar-closed `S : StarSubalgebra ℤ (AntiDiagMatrix n A)`. -/
instance instStarModuleAntiDiagSubalgebra {𝕜 : Type*} [Field 𝕜] [StarRing 𝕜] {n : ℕ} {A : Type*}
    [Ring A] [StarRing A] [Algebra 𝕜 A] [StarModule 𝕜 A]
    (S : StarSubalgebra ℤ (AntiDiagMatrix n A)) [IsScalarClosedSubalgebra 𝕜 S] :
    StarModule 𝕜 S where
  star_smul c x := Subtype.ext (star_smul c (x : AntiDiagMatrix n A))

/-- `NormedAlgebra 𝕜` structure on any scalar-closed `S : StarSubalgebra ℤ (AntiDiagMatrix n A)`. -/
instance instNormedAlgebraAntiDiagSubalgebra {𝕜 : Type*} [NormedField 𝕜] {n : ℕ} {A : Type*}
    [NormedRing A] [StarRing A] [NormedAlgebra 𝕜 A]
    (S : StarSubalgebra ℤ (AntiDiagMatrix n A)) [IsScalarClosedSubalgebra 𝕜 S] :
    NormedAlgebra 𝕜 S where
  norm_smul_le c x := norm_smul_le c (x : AntiDiagMatrix n A)

/-- Completeness of `AntiDiagMatrix n A` whenever `A` is a complete normed ring. -/
instance instCompleteSpaceAntiDiagMatrix {n : ℕ} {A : Type*} [NormedRing A] [CompleteSpace A] :
    CompleteSpace (AntiDiagMatrix n A) :=
  (IsometryEquiv.mk AntiDiagMatrix.toPiLp1.toEquiv
    (Isometry.of_dist_eq fun _ _ ↦ rfl)).completeSpace

private lemma continuous_toMat_apply {n : ℕ} {A : Type*} [NormedRing A] (i j : Fin n) :
    Continuous (fun M : AntiDiagMatrix n A ↦ M.toMat i j) := by
  refine continuous_iff_continuousAt.mpr fun M ↦ Metric.continuousAt_iff.mpr fun ε hε ↦ ⟨ε, hε, ?_⟩
  intro N hMN
  rw [dist_eq_norm] at hMN ⊢
  have h1 : ‖(N - M).toMat i j‖ ≤ ∑ k : Fin n, ‖(N - M).toMat i k‖ :=
    Finset.single_le_sum (fun k _ ↦ norm_nonneg ((N - M).toMat i k)) (Finset.mem_univ j)
  have h2 : ∑ k : Fin n, ‖(N - M).toMat i k‖ ≤
      ∑ r : Fin n, ∑ k : Fin n, ‖(N - M).toMat r k‖ :=
    Finset.single_le_sum (fun r _ ↦ Finset.sum_nonneg fun k _ ↦ norm_nonneg ((N - M).toMat r k))
      (Finset.mem_univ i)
  have hsub : (N - M).toMat i j = N.toMat i j - M.toMat i j := rfl
  rw [← hsub]
  exact lt_of_le_of_lt (h1.trans (h2.trans (AntiDiagMatrix.norm_def (N - M)).symm.le)) hMN

/-- Every `boundedUpperToeplitzStarSubalgebra n b A` is norm-closed in `AntiDiagMatrix n A`. -/
theorem isClosed_boundedUpperToeplitzStarSubalgebra (n b : ℕ) (A : Type*) [NormedRing A]
    [StarRing A] :
    IsClosed (boundedUpperToeplitzStarSubalgebra n b A : Set (AntiDiagMatrix n A)) := by
  change IsClosed {M : AntiDiagMatrix n A |
    (∀ i j : Fin n, j < i → M.toMat i j = 0) ∧ ∀ (i j i' j' : Fin n),
      i ≤ j → i' ≤ j' → j.1 - i.1 = j'.1 - i'.1 → j.1 - i.1 < b → M.toMat i j = M.toMat i' j'}
  simp only [Set.ofPred_and, Set.ofPred_forall]
  exact IsClosed.and
    (isClosed_iInter fun i ↦ isClosed_iInter fun j ↦ isClosed_iInter fun _ ↦
      isClosed_eq (continuous_toMat_apply i j) continuous_const)
    (isClosed_iInter fun i ↦ isClosed_iInter fun j ↦ isClosed_iInter fun i' ↦
      isClosed_iInter fun j' ↦ isClosed_iInter fun _ ↦ isClosed_iInter fun _ ↦
        isClosed_iInter fun _ ↦ isClosed_iInter fun _ ↦
          isClosed_eq (continuous_toMat_apply i j) (continuous_toMat_apply i' j'))

/-- `matrixUn n A` is norm-closed in `AntiDiagMatrix n A`. -/
theorem isClosed_matrixUn (n : ℕ) (A : Type*) [NormedRing A] [StarRing A] :
    IsClosed (matrixUn n A : Set (AntiDiagMatrix n A)) := by
  rw [matrixUn_def]
  simp only [Set.ofPred_and, Set.ofPred_forall]
  exact IsClosed.and
    (isClosed_iInter fun i ↦ isClosed_iInter fun j ↦
      isClosed_eq (continuous_toMat_apply i i) (continuous_toMat_apply j j))
    (isClosed_iInter fun i ↦ isClosed_iInter fun j ↦ isClosed_iInter fun _ ↦
      isClosed_iInter fun _ ↦ isClosed_eq (continuous_toMat_apply i j) continuous_const)

/-- Banach completeness of `matrixSn n A` over any complete normed $*$-ring `A`. -/
instance completeSpace_matrixSn (n : ℕ) (A : Type*) [NormedRing A] [StarRing A] [CompleteSpace A] :
    CompleteSpace (matrixSn n A) :=
  completeSpace_coe_iff_isComplete.mpr
    (isClosed_boundedUpperToeplitzStarSubalgebra n 1 A).isComplete

/-- Banach completeness of `matrixVn n A` over any complete normed $*$-ring `A`. -/
instance completeSpace_matrixVn (n : ℕ) (A : Type*) [NormedRing A] [StarRing A] [CompleteSpace A] :
    CompleteSpace (matrixVn n A) :=
  completeSpace_coe_iff_isComplete.mpr
    (isClosed_boundedUpperToeplitzStarSubalgebra n n A).isComplete

/-- Banach completeness of `matrixAn n A` over any complete normed $*$-ring `A`. -/
instance completeSpace_matrixAn (n : ℕ) (A : Type*) [NormedRing A] [StarRing A] [CompleteSpace A] :
    CompleteSpace (matrixAn n A) :=
  completeSpace_coe_iff_isComplete.mpr
    (isClosed_boundedUpperToeplitzStarSubalgebra n (n / 2) A).isComplete

/-- Banach completeness of `matrixBn n A` over any complete normed $*$-ring `A`. -/
instance completeSpace_matrixBn (n : ℕ) (A : Type*) [NormedRing A] [StarRing A] [CompleteSpace A] :
    CompleteSpace (matrixBn n A) :=
  completeSpace_coe_iff_isComplete.mpr
    (isClosed_boundedUpperToeplitzStarSubalgebra n (n / 2 - 1) A).isComplete

/-- Banach completeness of `matrixUn n A` over any complete normed $*$-ring `A`. -/
instance completeSpace_matrixUn (n : ℕ) (A : Type*) [NormedRing A] [StarRing A] [CompleteSpace A] :
    CompleteSpace (matrixUn n A) :=
  completeSpace_coe_iff_isComplete.mpr (isClosed_matrixUn n A).isComplete

/-- Every von Neumann algebra `M : VonNeumannAlgebra H` is a Baer $*$-ring (and hence a Rickart
$*$-ring via `IsBaerStarRing.toIsRickartStarRing`). -/
instance instIsBaerStarRingVonNeumannAlgebra {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (M : VonNeumannAlgebra H) : IsBaerStarRing M where
  exists_rightAnn_eq S := by
    let K : Submodule ℂ H := ⨅ s : S, LinearMap.ker (s.1.1 : H →L[ℂ] H).toLinearMap
    have hK_mem (v : H) : v ∈ K ↔ ∀ s : S, (s.1.1 : H →L[ℂ] H) v = 0 := Submodule.mem_iInf _
    have hK_closed : IsClosed (K : Set H) := by
      have hEq : (K : Set H) = ⋂ s : S, (s.1.1 : H →L[ℂ] H) ⁻¹' {0} := by
        ext v; simp [hK_mem]
      rw [hEq]
      exact isClosed_iInter fun s ↦ isClosed_singleton.preimage s.1.1.continuous
    let _ : CompleteSpace K := completeSpace_coe_iff_isComplete.mpr hK_closed.isComplete
    let P : H →L[ℂ] H := K.starProjection
    have hP_proj : IsStarProjection P := isStarProjection_starProjection
    have hP_mem : P ∈ M := by
      rw [VonNeumannAlgebra.IsStarProjection.mem_iff hP_proj M]
      intro y hy
      rw [Submodule.range_starProjection, Module.End.mem_invtSubmodule]
      intro v hv
      change y v ∈ K
      rw [hK_mem]
      intro s
      have hcomm := VonNeumannAlgebra.mem_commutant_iff.mp hy s.1.1 s.1.2
      change (s.1.1 * y) v = 0
      rw [hcomm]; change y (s.1.1 v) = 0; rw [(hK_mem v).mp hv s, map_zero]
    let g : M := ⟨P, hP_mem⟩
    refine ⟨g, isStarProjection_iff'.mpr
      ⟨Subtype.ext hP_proj.isIdempotentElem.eq, Subtype.ext hP_proj.isSelfAdjoint.star_eq⟩,
      Set.ext fun T ↦ ?_⟩
    rw [mem_rightAnn_iff, Set.mem_range]
    refine ⟨fun hT ↦ ⟨T, Subtype.ext <| ContinuousLinearMap.ext fun v ↦ ?_⟩, ?_⟩
    · change K.starProjection (T.1 v) = T.1 v
      exact Submodule.starProjection_eq_self_iff.mpr ((hK_mem (T.1 v)).mpr fun s ↦ by
        have h0 := hT s.1 s.2
        exact congrArg (fun x : M ↦ x.1 v) h0)
    · rintro ⟨Z, rfl⟩ s hs
      apply Subtype.ext; ext v
      change s.1 (K.starProjection (Z.1 v)) = 0
      exact (hK_mem _).mp (Submodule.starProjection_apply_mem K (Z.1 v)) ⟨s, hs⟩

/-- For any abelian group `G`, the group von Neumann algebra `groupVonNeumannAlgebra G` is
commutative. -/
theorem mul_comm_groupVonNeumannAlgebra {G : Type*} [CommGroup G]
    (x y : VonNeumannAlgebra.groupVonNeumannAlgebra G) : x * y = y * x := by
  let s : Set (lp (fun _ : G ↦ ℂ) 2 →L[ℂ] lp (fun _ : G ↦ ℂ) 2) :=
    Set.range (VonNeumannAlgebra.leftRegularCLM G)
  have hs_comm : s ⊆ ((VonNeumannAlgebra.adjoin s).commutant : Set _) := by
    rw [VonNeumannAlgebra.coe_commutant_adjoin]
    rintro _ ⟨g, rfl⟩ a ha
    rcases ha with ⟨h, rfl⟩ | ha
    · change VonNeumannAlgebra.leftRegularCLM G h * VonNeumannAlgebra.leftRegularCLM G g = _
      rw [← VonNeumannAlgebra.leftRegularCLM_mul, mul_comm h g,
        VonNeumannAlgebra.leftRegularCLM_mul]
    · obtain ⟨h, hh⟩ : ∃ h : G, VonNeumannAlgebra.leftRegularCLM G h = star a := ha
      have ha_eq : a = VonNeumannAlgebra.leftRegularCLM G h⁻¹ := by
        rw [← star_star a, ← hh, VonNeumannAlgebra.star_leftRegularCLM]
      rw [ha_eq]
      change VonNeumannAlgebra.leftRegularCLM G h⁻¹ * VonNeumannAlgebra.leftRegularCLM G g = _
      rw [← VonNeumannAlgebra.leftRegularCLM_mul, mul_comm h⁻¹ g,
        VonNeumannAlgebra.leftRegularCLM_mul]
  have hle : VonNeumannAlgebra.adjoin s ≤ (VonNeumannAlgebra.adjoin s).commutant :=
    VonNeumannAlgebra.adjoin_le_iff.mpr hs_comm
  let t : lp (fun _ : G ↦ ℂ) 2 →L[ℂ] lp (fun _ : G ↦ ℂ) 2 := x.1
  have ht : t ∈ VonNeumannAlgebra.groupVonNeumannAlgebra G := x.2
  rw [VonNeumannAlgebra.groupVonNeumannAlgebra_def] at ht
  have ht_comm : t ∈ (VonNeumannAlgebra.adjoin s).commutant := hle ht
  rw [← VonNeumannAlgebra.groupVonNeumannAlgebra_def] at ht_comm
  exact Subtype.ext (VonNeumannAlgebra.mem_commutant_iff.mp ht_comm y.1 y.2).symm

private lemma isClosed_vonNeumannAlgebra {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (M : VonNeumannAlgebra H) :
    IsClosed (M : Set (H →L[ℂ] H)) := by
  rw [← M.centralizer_centralizer]
  change IsClosed {x : H →L[ℂ] H | ∀ y ∈ Set.centralizer (M : Set (H →L[ℂ] H)), y * x = x * y}
  simp only [Set.ofPred_forall]
  exact isClosed_iInter fun y ↦ isClosed_iInter fun _ ↦
    isClosed_eq ((continuous_const : Continuous fun _ : H →L[ℂ] H ↦ y).mul continuous_id)
      (continuous_id.mul (continuous_const : Continuous fun _ : H →L[ℂ] H ↦ y))

/-- Norm completeness of any von Neumann algebra `M : VonNeumannAlgebra H`. -/
scoped instance instCompleteSpaceVonNeumannAlgebra {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (M : VonNeumannAlgebra H) : CompleteSpace M :=
  completeSpace_coe_iff_isComplete.mpr (isClosed_vonNeumannAlgebra M).isComplete

/-- Isometric involution on the max-norm product of two normed $*$-groups. -/
scoped instance instNormedStarGroupProd {E F : Type*} [SeminormedAddCommGroup E] [StarAddMonoid E]
    [NormedStarGroup E] [SeminormedAddCommGroup F] [StarAddMonoid F] [NormedStarGroup F] :
    NormedStarGroup (E × F) where
  norm_star_le x := by
    rw [Prod.norm_def, Prod.norm_def]
    exact max_le_max (norm_star x.1).le (norm_star x.2).le

private lemma not_finiteDimensional_prod_left {K M N : Type*} [DivisionRing K] [AddCommGroup M]
    [AddCommGroup N] [Module K M] [Module K N] (hM : ¬ FiniteDimensional K M) :
    ¬ FiniteDimensional K (M × N) :=
  fun hMN ↦ hM (let _ := hMN; FiniteDimensional.of_surjective (LinearMap.fst K M N)
    Prod.fst_surjective)

/-- For any von Neumann algebra `M` and $2 \le n$, $M$ is a Baer and Rickart $*$-ring, and
$M \times S_n(\mathbb{C})$ (with the canonical max norm on `Prod`) is a complete normed complex
$*$-algebra (infinite-dimensional whenever $M$ is) that is generalized Rickart and not Rickart. -/
theorem vonNeumann_prod_matrixSn_banach {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (M : VonNeumannAlgebra H) {n : ℕ} (hn : 2 ≤ n) :
    IsBaerStarRing M ∧ IsRickartStarRing M ∧ StarModule ℂ (M × matrixSn n ℂ) ∧
      CompleteSpace (M × matrixSn n ℂ) ∧ NormedStarGroup (M × matrixSn n ℂ) ∧
      (¬ FiniteDimensional ℂ M → ¬ FiniteDimensional ℂ (M × matrixSn n ℂ)) ∧
      IsGenRickartStarRing (M × matrixSn n ℂ) ∧ ¬ IsRickartStarRing (M × matrixSn n ℂ) :=
  ⟨inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    not_finiteDimensional_prod_left, (isGenRickartStarRing_prod_matrixSn_complex hn).1,
    (isGenRickartStarRing_prod_matrixSn_complex hn).2⟩

/-- Von Neumann max-norm Banach $*$-algebra direct sum $M \times V_n(\mathbb{C})$ ($2 \le n$). -/
theorem vonNeumann_prod_matrixVn_banach {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (M : VonNeumannAlgebra H) {n : ℕ} (hn : 2 ≤ n) :
    IsBaerStarRing M ∧ IsRickartStarRing M ∧ StarModule ℂ (M × matrixVn n ℂ) ∧
      CompleteSpace (M × matrixVn n ℂ) ∧ NormedStarGroup (M × matrixVn n ℂ) ∧
      (¬ FiniteDimensional ℂ M → ¬ FiniteDimensional ℂ (M × matrixVn n ℂ)) ∧
      IsGenRickartStarRing (M × matrixVn n ℂ) ∧ ¬ IsRickartStarRing (M × matrixVn n ℂ) :=
  ⟨inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    not_finiteDimensional_prod_left, (isGenRickartStarRing_prod_matrixVn_complex hn).1,
    (isGenRickartStarRing_prod_matrixVn_complex hn).2⟩

/-- Von Neumann max-norm Banach $*$-algebra direct sum $M \times A_n(\mathbb{C})$ ($2 \le n$). -/
theorem vonNeumann_prod_matrixAn_banach {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (M : VonNeumannAlgebra H) {n : ℕ} (hn : 2 ≤ n) :
    IsBaerStarRing M ∧ IsRickartStarRing M ∧ StarModule ℂ (M × matrixAn n ℂ) ∧
      CompleteSpace (M × matrixAn n ℂ) ∧ NormedStarGroup (M × matrixAn n ℂ) ∧
      (¬ FiniteDimensional ℂ M → ¬ FiniteDimensional ℂ (M × matrixAn n ℂ)) ∧
      IsGenRickartStarRing (M × matrixAn n ℂ) ∧ ¬ IsRickartStarRing (M × matrixAn n ℂ) :=
  ⟨inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    not_finiteDimensional_prod_left, (isGenRickartStarRing_prod_matrixAn_complex hn).1,
    (isGenRickartStarRing_prod_matrixAn_complex hn).2⟩

/-- Von Neumann max-norm Banach $*$-algebra direct sum $M \times U_n(\mathbb{C})$ ($2 \le n$). -/
theorem vonNeumann_prod_matrixUn_banach {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (M : VonNeumannAlgebra H) {n : ℕ} (hn : 2 ≤ n) :
    IsBaerStarRing M ∧ IsRickartStarRing M ∧ StarModule ℂ (M × matrixUn n ℂ) ∧
      CompleteSpace (M × matrixUn n ℂ) ∧ NormedStarGroup (M × matrixUn n ℂ) ∧
      (¬ FiniteDimensional ℂ M → ¬ FiniteDimensional ℂ (M × matrixUn n ℂ)) ∧
      IsGenRickartStarRing (M × matrixUn n ℂ) ∧ ¬ IsRickartStarRing (M × matrixUn n ℂ) :=
  ⟨inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    not_finiteDimensional_prod_left, (isGenRickartStarRing_prod_matrixUn_complex hn).1,
    (isGenRickartStarRing_prod_matrixUn_complex hn).2⟩

/-- Von Neumann max-norm Banach $*$-algebra direct sum $M \times B_n(\mathbb{C})$ ($4 \le n$). -/
theorem vonNeumann_prod_matrixBn_banach {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (M : VonNeumannAlgebra H) {n : ℕ} (hn : 4 ≤ n) :
    IsBaerStarRing M ∧ IsRickartStarRing M ∧ StarModule ℂ (M × matrixBn n ℂ) ∧
      CompleteSpace (M × matrixBn n ℂ) ∧ NormedStarGroup (M × matrixBn n ℂ) ∧
      (¬ FiniteDimensional ℂ M → ¬ FiniteDimensional ℂ (M × matrixBn n ℂ)) ∧
      IsGenRickartStarRing (M × matrixBn n ℂ) ∧ ¬ IsRickartStarRing (M × matrixBn n ℂ) :=
  ⟨inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    not_finiteDimensional_prod_left, (isGenRickartStarRing_prod_matrixBn_complex hn).1,
    (isGenRickartStarRing_prod_matrixBn_complex hn).2⟩

/-- The infinite-dimensional commutative group von Neumann algebra $L(\mathbb{Z})$ on
$\ell^2(\mathbb{Z})$. -/
noncomputable abbrev IntGroupVonNeumann :=
  VonNeumannAlgebra.groupVonNeumannAlgebra (Multiplicative ℤ)

/-- Concrete infinite-dimensional commutative von Neumann algebra witness `IntGroupVonNeumann` and
max-norm Banach $*$-algebra direct sum `IntGroupVonNeumann × matrixSn n ℂ` ($2 \le n$). -/
theorem groupVonNeumann_int_prod_matrixSn_witness {n : ℕ} (hn : 2 ≤ n) :
    (∀ x y : IntGroupVonNeumann, x * y = y * x) ∧
      ¬ FiniteDimensional ℂ IntGroupVonNeumann ∧
      ¬ FiniteDimensional ℂ (IntGroupVonNeumann × matrixSn n ℂ) ∧
      IsBaerStarRing IntGroupVonNeumann ∧
      IsRickartStarRing IntGroupVonNeumann ∧
      StarModule ℂ (IntGroupVonNeumann × matrixSn n ℂ) ∧
      NormedStarGroup (IntGroupVonNeumann × matrixSn n ℂ) ∧
      CompleteSpace (IntGroupVonNeumann × matrixSn n ℂ) ∧
      IsGenRickartStarRing (IntGroupVonNeumann × matrixSn n ℂ) ∧
      ¬ IsRickartStarRing (IntGroupVonNeumann × matrixSn n ℂ) := by
  have hInf : ¬ FiniteDimensional ℂ IntGroupVonNeumann :=
    VonNeumannAlgebra.not_finiteDimensional_groupVonNeumannAlgebra_of_infinite
  have h := vonNeumann_prod_matrixSn_banach IntGroupVonNeumann hn
  exact ⟨mul_comm_groupVonNeumannAlgebra, hInf, h.2.2.2.2.2.1 hInf, h.1, h.2.1, h.2.2.1,
    h.2.2.2.2.1, h.2.2.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2⟩

end BanachAndVonNeumann

end Papers.arxiv_2508_20842
