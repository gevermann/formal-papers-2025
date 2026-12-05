module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manuel Santos Gutierrez, Niccolo Zagli,
   Giulia Carigi, "Markov matrix perturbations to optimize dynamical and entropy functionals",
   arXiv:2507.14040, https://arxiv.org/abs/2507.14040. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.Vec
public import Papers.arxiv_2507_14040.DobrushinErgodicity
public import Papers.arxiv_2507_14040.EntropyOptimization
public import Papers.arxiv_2507_14040.EntropyProduction
public import Papers.arxiv_2507_14040.MarkovPerturbation
public import TauCeti.Analysis.Matrix.Frobenius

import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Constraint Subspace Projection and Equivalence of Lagrange and Projection Methods

Formalization of Appendix D (`\label{sec:projection_space}`, lines 1261–1388) of
`revised_arxiv.tex` (`arXiv:2507.14040v2`), proved under standard
Lean axioms:

1. **Column-major vectorization & commutation matrix `K`** (Lemma 2, lines 1284–1320):
   `colMajorEquiv`, `colMajorProdEquiv`, `colMajorVec`, `commutationMatrix` matching
   `Matrix.kroneckerComm` with `K *ᵥ colMajorVec P = colMajorVec Pᵀ`.
2. **Kronecker forms of `(C2)` and `(C4)`** (Lemmas 1–2, lines 1275–1320): `c2KroneckerMat`,
   `c2FinMat`, `c4KroneckerMat`, `c4FinMat`.
3. **Constraint subspace dimension** (Lemma 3, lines 1322–1333): `c2c4Subspace`, `stackedC2C4Mat`,
   lower bound `N² - 2N ≤ dim V`, and exact dimension `(N - 1)²` whenever `∃ j, u j ≠ 0`.
4. **Reduced sparsity operator `Sʳ` & support lower bounds** (lines 1339–1375): `SupportIdx`,
   `reduceVec`, `embedSupportVec`, `c2ReducedMat`, `c4ReducedMat`, `stackedReducedMat`,
   `c2c3c4Subspace`, unconditional `N ≤ #I`, `2N ≤ #I` under standing Assumption `(A3)`
   (`∀ i j, M i j < 1`, lines 283, 342, 1374), and primitive bound `N + 1 ≤ #I` (`N ≥ 2`).
5. **Method 2 projection optimality & Method 1 = Method 2 equivalence** (lines 1374–1388):
   `frobeniusEquivEuclidean`, `projOptUnscaled`, `projOptPert`, unique global optimality,
   1-row SVD specialization (`svd_constrained_optimal`), exact equivalence
   `lagrangeUnscaled C M u q = projOptUnscaled C M u`, and `Fin 2` / `Fin 3` witnesses.

## Main declarations

* `colMajorEquiv`, `colMajorProdEquiv`, `colMajorVec`, `commutationMatrix`,
  `commutationMatrix_eq_reindex_kroneckerComm`, `commutationMatrix_mulVec`
* `c2KroneckerMat`, `satisfiesC2_iff_c2KroneckerMat_mulVec`, `c2FinMat`,
  `satisfiesC2_iff_c2FinMat_mulVec`, `c4KroneckerMat`, `satisfiesC4_iff_c4KroneckerMat_mulVec`,
  `c4FinMat`, `c4FinMat_eq_reindex`, `satisfiesC4_iff_c4FinMat_mulVec`
* `c2c4Subspace`, `stackedC2C4Mat`, `ker_stackedC2C4Mat_eq_inf`, `c2c4SubspaceEquivKer`,
  `finrank_c2c4Subspace_ge`, `finrank_c2c4Subspace_eq_sq_sub_one`, `rank_stackedC2C4Mat_eq`
* `SupportIdx`, `reduceVec`, `embedSupportVec`, `c2ReducedMat`, `c4ReducedMat`,
  `stackedReducedMat`, `c2c3c4Subspace`, `finrank_c2c3c4Subspace_eq_sub_rank`,
  `card_le_card_supportIdx_of_mem_colStochastic`, `two_mul_card_le_card_supportIdx_of_lt_one`,
  `card_add_one_le_card_supportIdx_of_isPrimitive`
* `frobeniusEquivEuclidean`, `projOptUnscaled`, `projOptPert`,
  `projOptPert_is_unique_global_maximizer`, `neg_projOptPert_is_unique_global_minimizer`,
  `svd_linear_functional_eq_projOptUnscaled`, `lagrangeUnscaled_eq_projOptUnscaled`,
  `lagrangePert_eq_projOptPert`, `exists_lagrange_eq_projOptUnscaled`
* `finTwoColMajorWitness`, `finThreeMethodEquivalenceWitness`

## Source correspondence

Corresponds to `arXiv:2507.14040v2` (`revised_arxiv.tex`),
Appendix D (`\label{sec:projection_space}`, lines 1261–1388):
* Lines 1263–1320 (Lemmas 1–2, `\eqref{eq:linear_functional}`): column-major vectorization,
  commutation matrix `K`, and Kronecker formulations of `(C2)` and `(C4)`.
* Lines 1321–1333 (Lemma 3, `\eqref{eq:matrix_S}`): dimension bound `N² - 2N ≤ dim V` and sharp
  `(N - 1)²` equality for nontrivial `u`.
* Lines 1339–1375: reduced sparsity operators and support cardinality lower bounds (`2N ≤ #I`
  under Assumption `(A3)`).
* Lines 1374–1388: orthogonal projection Method 2 and algebraic Method 1 = Method 2 equivalence.
-/

public section

open scoped BigOperators InnerProductSpace Kronecker Matrix Matrix.Norms.Frobenius

namespace Papers.arxiv_2507_14040

/-! ### 1. Column-major vectorization and commutation matrix `K` -/
section ColMajorAndCommutation
/-- Column-major index bijection `Fin N × Fin N ≃ Fin (N * N)` sending `(i, j) ↦ j * N + i`. -/
def colMajorEquiv (N : ℕ) : Fin N × Fin N ≃ Fin (N * N) where
  toFun p := ⟨p.2.1 * N + p.1.1, by nlinarith [p.1.2, p.2.2]⟩
  invFun k :=
    have hN : 0 < N := Nat.pos_of_mul_pos_left (Nat.zero_lt_of_lt k.2)
    (⟨k.1 % N, Nat.mod_lt k.1 hN⟩, ⟨k.1 / N, Nat.div_lt_of_lt_mul k.2⟩)
  left_inv p := by
    ext
    · simp only [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt p.1.2]
    · dsimp only
      rw [mul_comm p.2.1 N, Nat.mul_add_div (Nat.zero_lt_of_lt p.1.2),
        Nat.div_eq_of_lt p.1.2, add_zero]
  right_inv k := by ext; exact Nat.div_add_mod' k.1 N
/-- Evaluation of `colMajorEquiv N (i, j)` in `ℕ`: `j * N + i`. -/
@[simp, grind =] theorem colMajorEquiv_apply (N : ℕ) (p : Fin N × Fin N) :
    (colMajorEquiv N p : ℕ) = p.2.1 * N + p.1.1 := by rfl
/-- First coordinate of `(colMajorEquiv N).symm k` is `k % N`. -/
@[simp, grind =] theorem colMajorEquiv_symm_fst (N : ℕ) (k : Fin (N * N)) :
    (((colMajorEquiv N).symm k).1 : ℕ) = k.1 % N := by rfl
/-- Second coordinate of `(colMajorEquiv N).symm k` is `k / N`. -/
@[simp, grind =] theorem colMajorEquiv_symm_snd (N : ℕ) (k : Fin (N * N)) :
    (((colMajorEquiv N).symm k).2 : ℕ) = k.1 / N := by rfl
/-- Explicit pair formula for `(colMajorEquiv N).symm k`. -/
theorem colMajorEquiv_symm_apply (N : ℕ) (k : Fin (N * N)) :
    (colMajorEquiv N).symm k =
      (⟨k.1 % N, Nat.mod_lt k.1 (Nat.pos_of_mul_pos_left (Nat.zero_lt_of_lt k.2))⟩,
       ⟨k.1 / N, Nat.div_lt_of_lt_mul k.2⟩) := by rfl
/-- Column-first product equivalence `(j, i) ↦ j * N + i` matching `Matrix.vec` indexing. -/
def colMajorProdEquiv (N : ℕ) : Fin N × Fin N ≃ Fin (N * N) :=
  (Equiv.prodComm (Fin N) (Fin N)).trans (colMajorEquiv N)
/-- Definitional expansion of `colMajorProdEquiv`. -/
theorem colMajorProdEquiv_def (N : ℕ) :
    colMajorProdEquiv N = (Equiv.prodComm (Fin N) (Fin N)).trans (colMajorEquiv N) := by rfl
/-- Evaluation of `colMajorProdEquiv N (j, i)` equals `colMajorEquiv N (i, j)`. -/
@[simp, grind =] theorem colMajorProdEquiv_apply (N : ℕ) (ji : Fin N × Fin N) :
    colMajorProdEquiv N ji = colMajorEquiv N ji.swap := by rfl
/-- Evaluation of `(colMajorProdEquiv N).symm k` equals `((colMajorEquiv N).symm k).swap`. -/
@[simp, grind =] theorem colMajorProdEquiv_symm_apply (N : ℕ) (k : Fin (N * N)) :
    (colMajorProdEquiv N).symm k = ((colMajorEquiv N).symm k).swap := by rfl
/-- Concrete `Fin (N * N)` column-major vectorization sending `P` to `k ↦ P (k % N) (k / N)`. -/
def colMajorVec {N : ℕ} (P : Matrix (Fin N) (Fin N) ℝ) : Fin (N * N) → ℝ :=
  P.vec ∘ (colMajorProdEquiv N).symm
/-- Definitional expansion of `colMajorVec`. -/
theorem colMajorVec_def {N : ℕ} (P : Matrix (Fin N) (Fin N) ℝ) :
    colMajorVec P = P.vec ∘ (colMajorProdEquiv N).symm := by rfl
/-- Entrywise evaluation of `colMajorVec P` at index `k : Fin (N * N)`. -/
@[simp, grind =] theorem colMajorVec_apply {N : ℕ} (P : Matrix (Fin N) (Fin N) ℝ)
    (k : Fin (N * N)) :
    colMajorVec P k = P ((colMajorEquiv N).symm k).1 ((colMajorEquiv N).symm k).2 := by rfl
/-- Evaluation of `colMajorVec P` at `colMajorEquiv N (i, j)` recovers `P.vec (j, i) = P i j`. -/
theorem colMajorVec_colMajorEquiv {N : ℕ} (P : Matrix (Fin N) (Fin N) ℝ) (i j : Fin N) :
    colMajorVec P (colMajorEquiv N (i, j)) = P.vec (j, i) ∧ P.vec (j, i) = P i j :=
  ⟨by simp [colMajorVec_apply], rfl⟩
/-- The `N² × N²` commutation matrix swapping `(i, j)` and `(j, i)` in column-major order. -/
def commutationMatrix (N : ℕ) : Matrix (Fin (N * N)) (Fin (N * N)) ℝ :=
  Matrix.of fun r c => if (colMajorEquiv N).symm r = ((colMajorEquiv N).symm c).swap then 1 else 0
/-- Definitional expansion of `commutationMatrix`. -/
theorem commutationMatrix_def (N : ℕ) : commutationMatrix N = Matrix.of fun r c =>
    if (colMajorEquiv N).symm r = ((colMajorEquiv N).symm c).swap then 1 else 0 := by rfl
/-- Entrywise formula for `commutationMatrix N`. -/
@[simp, grind =] theorem commutationMatrix_apply (N : ℕ) (r c : Fin (N * N)) :
    commutationMatrix N r c =
      if (colMajorEquiv N).symm r = ((colMajorEquiv N).symm c).swap then 1 else 0 := by rfl
/-- Explicit entry formula at column-major indices: `K (colMajorEquiv N (j, i)) (colMajorEquiv N
(i, j)) = 1`. -/
theorem commutationMatrix_colMajorEquiv_self (N : ℕ) (i j : Fin N) :
    commutationMatrix N (colMajorEquiv N (j, i)) (colMajorEquiv N (i, j)) = 1 := by simp
/-- `commutationMatrix N` is the `colMajorProdEquiv N` reindexing of `Matrix.kroneckerComm`. -/
theorem commutationMatrix_eq_reindex_kroneckerComm (N : ℕ) :
    commutationMatrix N = (Matrix.kroneckerComm ℝ (Fin N) (Fin N)).reindex
      (colMajorProdEquiv N) (colMajorProdEquiv N) := by
  ext r c; simp [commutationMatrix_apply, Matrix.reindex_apply, Matrix.kroneckerComm_apply]
/-- `commutationMatrix N` also equals the `colMajorEquiv N` reindexing of `kroneckerComm`. -/
theorem commutationMatrix_eq_reindex_colMajorEquiv (N : ℕ) :
    commutationMatrix N =
      (Matrix.kroneckerComm ℝ (Fin N) (Fin N)).reindex (colMajorEquiv N) (colMajorEquiv N) := by
  ext r c; simp [commutationMatrix_apply, Matrix.reindex_apply, Matrix.kroneckerComm_apply,
    Prod.swap_eq_iff_eq_swap]
/-- Acting by `commutationMatrix N` on `colMajorVec P` produces `colMajorVec Pᵀ`. -/
theorem commutationMatrix_mulVec {N : ℕ} (P : Matrix (Fin N) (Fin N) ℝ) :
    commutationMatrix N *ᵥ colMajorVec P = colMajorVec Pᵀ := by
  ext r; simp only [Matrix.mulVec, dotProduct, commutationMatrix_apply, colMajorVec_apply,
    Matrix.transpose_apply, ite_mul, one_mul, zero_mul]
  have huniq : ∀ c : Fin (N * N), ((colMajorEquiv N).symm r = ((colMajorEquiv N).symm c).swap) ↔
      c = colMajorEquiv N ((colMajorEquiv N).symm r).swap := fun c =>
    ⟨fun h => (colMajorEquiv N).symm.injective (by simpa using congrArg Prod.swap h.symm),
      fun hc => by subst hc; simp⟩
  simp_rw [huniq]; simp
end ColMajorAndCommutation

/-! ### 2. Kronecker matrix representations of `(C2)` and `(C4)` -/
section KroneckerConstraints
/-- Kronecker operator `I ⊗ 1ᵀ` representing `(C2)` on `ι × ι → ℝ`. -/
def c2KroneckerMat (ι : Type*) [DecidableEq ι] : Matrix ι (ι × ι) ℝ :=
  ((1 : Matrix ι ι ℝ) ⊗ₖ Matrix.of (fun (_ : Unit) (_ : ι) => (1 : ℝ))).reindex
    (Equiv.prodPUnit ι) (Equiv.refl (ι × ι))
/-- Definitional expansion of `c2KroneckerMat`. -/
theorem c2KroneckerMat_def (ι : Type*) [DecidableEq ι] : c2KroneckerMat ι =
    ((1 : Matrix ι ι ℝ) ⊗ₖ Matrix.of (fun (_ : Unit) (_ : ι) => (1 : ℝ))).reindex
      (Equiv.prodPUnit ι) (Equiv.refl (ι × ι)) := by rfl
/-- Entrywise formula for `c2KroneckerMat ι`. -/
@[simp, grind =] theorem c2KroneckerMat_apply {ι : Type*} [DecidableEq ι] (j : ι) (p : ι × ι) :
    c2KroneckerMat ι j p = if j = p.1 then 1 else 0 := by
  simp [c2KroneckerMat_def, Matrix.reindex_apply, Matrix.one_apply]
/-- `c2KroneckerMat ι *ᵥ P.vec = (1 : ι → ℝ) ᵥ* P`. -/
theorem c2KroneckerMat_mulVec_vec {ι : Type*} [Fintype ι] [DecidableEq ι] (P : Matrix ι ι ℝ) :
    c2KroneckerMat ι *ᵥ P.vec = (1 : ι → ℝ) ᵥ* P := by
  ext j; let rowOne : Matrix Unit ι ℝ := Matrix.of fun _ _ => (1 : ℝ)
  have h := congrFun (Matrix.kronecker_mulVec_vec rowOne P (1 : Matrix ι ι ℝ)) (j, ())
  simp only [Matrix.transpose_one, Matrix.mul_one] at h
  have hlhs : (c2KroneckerMat ι *ᵥ P.vec) j =
      (((1 : Matrix ι ι ℝ) ⊗ₖ rowOne) *ᵥ P.vec) (j, ()) := by
    simp [Matrix.mulVec, dotProduct, c2KroneckerMat_apply, rowOne, Matrix.one_apply]
  rw [hlhs, h]; simp [Matrix.mul_apply, rowOne, Matrix.vecMul, dotProduct]
/-- Zero-column-sum constraint `(C2)` holds iff `c2KroneckerMat ι *ᵥ P.vec = 0`. -/
theorem satisfiesC2_iff_c2KroneckerMat_mulVec {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : Matrix ι ι ℝ) : SatisfiesC2 P ↔ c2KroneckerMat ι *ᵥ P.vec = 0 := by
  rw [satisfiesC2_iff, c2KroneckerMat_mulVec_vec]
/-- Concrete `Fin N × Fin (N * N)` matrix `I_N ⊗ 1ᵀ` for `(C2)`. -/
def c2FinMat (N : ℕ) : Matrix (Fin N) (Fin (N * N)) ℝ :=
  (c2KroneckerMat (Fin N)).reindex (Equiv.refl (Fin N)) (colMajorProdEquiv N)
/-- Definitional expansion of `c2FinMat`. -/
theorem c2FinMat_def (N : ℕ) : c2FinMat N =
    (c2KroneckerMat (Fin N)).reindex (Equiv.refl (Fin N)) (colMajorProdEquiv N) := by rfl
/-- Entrywise formula for `c2FinMat N`. -/
@[simp, grind =] theorem c2FinMat_apply (N : ℕ) (j : Fin N) (k : Fin (N * N)) :
    c2FinMat N j k = if j = ((colMajorEquiv N).symm k).2 then 1 else 0 := by
  simp [c2FinMat_def, Matrix.reindex_apply]
/-- `c2FinMat N *ᵥ colMajorVec P = (1 : Fin N → ℝ) ᵥ* P`. -/
theorem c2FinMat_mulVec_colMajorVec {N : ℕ} (P : Matrix (Fin N) (Fin N) ℝ) :
    c2FinMat N *ᵥ colMajorVec P = (1 : Fin N → ℝ) ᵥ* P := by
  rw [← c2KroneckerMat_mulVec_vec]; ext j
  simp only [Matrix.mulVec, dotProduct, c2FinMat_def, Matrix.reindex_apply, Equiv.refl_symm,
    Equiv.coe_refl, id_eq, colMajorVec_def, Function.comp_apply, Matrix.submatrix_apply]
  exact Fintype.sum_equiv (colMajorProdEquiv N).symm _ _ fun _ => rfl
/-- Concrete `Fin N` equivalence `SatisfiesC2 P ↔ c2FinMat N *ᵥ colMajorVec P = 0`. -/
theorem satisfiesC2_iff_c2FinMat_mulVec {N : ℕ} (P : Matrix (Fin N) (Fin N) ℝ) :
    SatisfiesC2 P ↔ c2FinMat N *ᵥ colMajorVec P = 0 := by
  rw [satisfiesC2_iff, c2FinMat_mulVec_colMajorVec]
/-- Kronecker operator `(I ⊗ uᵀ) K` representing `(C4)` on `ι × ι → ℝ`. -/
def c4KroneckerMat {ι : Type*} [Fintype ι] [DecidableEq ι] (u : ι → ℝ) : Matrix ι (ι × ι) ℝ :=
  (((1 : Matrix ι ι ℝ) ⊗ₖ Matrix.of (fun (_ : Unit) (j : ι) => u j)).reindex
    (Equiv.prodPUnit ι) (Equiv.refl (ι × ι))) * Matrix.kroneckerComm ℝ ι ι
/-- Definitional expansion of `c4KroneckerMat`. -/
theorem c4KroneckerMat_def {ι : Type*} [Fintype ι] [DecidableEq ι] (u : ι → ℝ) :
    c4KroneckerMat u = (((1 : Matrix ι ι ℝ) ⊗ₖ Matrix.of (fun (_ : Unit) (j : ι) => u j)).reindex
      (Equiv.prodPUnit ι) (Equiv.refl (ι × ι))) * Matrix.kroneckerComm ℝ ι ι := by rfl
/-- Entrywise formula for `c4KroneckerMat u`. -/
@[simp, grind =] theorem c4KroneckerMat_apply {ι : Type*} [Fintype ι] [DecidableEq ι] (u : ι → ℝ)
    (i : ι) (p : ι × ι) : c4KroneckerMat u i p = if i = p.2 then u p.1 else 0 := by
  rw [c4KroneckerMat_def, Matrix.mul_kroneckerComm]; simp [Matrix.reindex_apply, Matrix.one_apply]
/-- `c4KroneckerMat u *ᵥ P.vec = P *ᵥ u` via `Matrix.kronecker_mulVec_vec` and
`Matrix.kroneckerComm_mulVec_vec`. -/
theorem c4KroneckerMat_mulVec_vec {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : Matrix ι ι ℝ) (u : ι → ℝ) : c4KroneckerMat u *ᵥ P.vec = P *ᵥ u := by
  let rowU : Matrix Unit ι ℝ := Matrix.of fun _ j => u j
  rw [c4KroneckerMat_def, ← Matrix.mulVec_mulVec, Matrix.kroneckerComm_mulVec_vec]; ext i
  have h := congrFun (Matrix.kronecker_mulVec_vec rowU Pᵀ (1 : Matrix ι ι ℝ)) (i, ())
  simp only [Matrix.transpose_one, Matrix.mul_one] at h
  have hlhs : ((((1 : Matrix ι ι ℝ) ⊗ₖ rowU).reindex (Equiv.prodPUnit ι)
      (Equiv.refl (ι × ι))) *ᵥ Pᵀ.vec) i = (((1 : Matrix ι ι ℝ) ⊗ₖ rowU) *ᵥ Pᵀ.vec) (i, ()) := by
    simp [Matrix.mulVec, dotProduct, Matrix.reindex_apply, Matrix.one_apply, rowU]
  rw [hlhs, h]; simp only [Matrix.vec_eq_uncurry, Function.uncurry_apply_pair, Matrix.mul_apply,
    rowU, Matrix.of_apply, Matrix.transpose_apply, Matrix.mulVec, dotProduct]
  exact Finset.sum_congr rfl fun j _ => mul_comm _ _
/-- Stationary-preservation constraint `(C4)` holds iff `c4KroneckerMat u *ᵥ P.vec = 0`. -/
theorem satisfiesC4_iff_c4KroneckerMat_mulVec {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : Matrix ι ι ℝ) (u : ι → ℝ) : SatisfiesC4 P u ↔ c4KroneckerMat u *ᵥ P.vec = 0 := by
  rw [satisfiesC4_iff, c4KroneckerMat_mulVec_vec]
/-- Concrete `Fin N × Fin (N * N)` matrix `(I_N ⊗ uᵀ) K` for `(C4)`. -/
def c4FinMat {N : ℕ} (u : Fin N → ℝ) : Matrix (Fin N) (Fin (N * N)) ℝ :=
  (((1 : Matrix (Fin N) (Fin N) ℝ) ⊗ₖ Matrix.of (fun (_ : Unit) (j : Fin N) => u j)).reindex
    (Equiv.prodPUnit (Fin N)) (colMajorProdEquiv N)) * commutationMatrix N
/-- Definitional expansion of `c4FinMat`. -/
theorem c4FinMat_def {N : ℕ} (u : Fin N → ℝ) : c4FinMat u =
    (((1 : Matrix (Fin N) (Fin N) ℝ) ⊗ₖ Matrix.of (fun (_ : Unit) (j : Fin N) => u j)).reindex
      (Equiv.prodPUnit (Fin N)) (colMajorProdEquiv N)) * commutationMatrix N := by rfl
/-- `c4FinMat u` equals the `colMajorProdEquiv N` column-reindexing of `c4KroneckerMat u`. -/
theorem c4FinMat_eq_reindex {N : ℕ} (u : Fin N → ℝ) :
    c4FinMat u = (c4KroneckerMat u).reindex (Equiv.refl (Fin N)) (colMajorProdEquiv N) := by
  ext i k; rw [c4FinMat_def, commutationMatrix_eq_reindex_kroneckerComm, Matrix.mul_apply]
  have hsum : ∑ x : Fin (N * N),
      (((1 : Matrix (Fin N) (Fin N) ℝ) ⊗ₖ Matrix.of (fun (_ : Unit) (j : Fin N) => u j)).reindex
        (Equiv.prodPUnit (Fin N)) (colMajorProdEquiv N)) i x *
      ((Matrix.kroneckerComm ℝ (Fin N) (Fin N)).reindex
        (colMajorProdEquiv N) (colMajorProdEquiv N)) x k =
      ∑ p : Fin N × Fin N,
        (((1 : Matrix (Fin N) (Fin N) ℝ) ⊗ₖ Matrix.of (fun (_ : Unit) (j : Fin N) => u j)).reindex
          (Equiv.prodPUnit (Fin N)) (Equiv.refl (Fin N × Fin N))) i p *
        Matrix.kroneckerComm ℝ (Fin N) (Fin N) p ((colMajorProdEquiv N).symm k) :=
    Fintype.sum_equiv (colMajorProdEquiv N).symm _ _ fun _ => by simp [Matrix.reindex_apply]
  rw [hsum]; simp [Matrix.reindex_apply, c4KroneckerMat_def, Matrix.mul_apply]
/-- Entrywise formula for `c4FinMat u`. -/
@[simp, grind =] theorem c4FinMat_apply {N : ℕ} (u : Fin N → ℝ) (i : Fin N) (k : Fin (N * N)) :
    c4FinMat u i k = if i = ((colMajorEquiv N).symm k).1 then u ((colMajorEquiv N).symm k).2
      else 0 := by rw [c4FinMat_eq_reindex]; simp [Matrix.reindex_apply]
/-- `c4FinMat u *ᵥ colMajorVec P = P *ᵥ u`. -/
theorem c4FinMat_mulVec_colMajorVec {N : ℕ} (P : Matrix (Fin N) (Fin N) ℝ) (u : Fin N → ℝ) :
    c4FinMat u *ᵥ colMajorVec P = P *ᵥ u := by
  rw [c4FinMat_eq_reindex, ← c4KroneckerMat_mulVec_vec P u]; ext i
  simp only [Matrix.mulVec, dotProduct, Matrix.reindex_apply, Equiv.refl_symm, Equiv.coe_refl,
    id_eq, colMajorVec_def, Function.comp_apply, Matrix.submatrix_apply]
  exact Fintype.sum_equiv (colMajorProdEquiv N).symm _ _ fun _ => rfl
/-- Concrete `Fin N` equivalence `SatisfiesC4 P u ↔ c4FinMat u *ᵥ colMajorVec P = 0`. -/
theorem satisfiesC4_iff_c4FinMat_mulVec {N : ℕ} (P : Matrix (Fin N) (Fin N) ℝ) (u : Fin N → ℝ) :
    SatisfiesC4 P u ↔ c4FinMat u *ᵥ colMajorVec P = 0 := by
  rw [satisfiesC4_iff, c4FinMat_mulVec_colMajorVec]
end KroneckerConstraints

/-! ### 3. Subspace dimension `dim V ≥ N² - 2N` and exact dimension `(N - 1)²` -/
section ConstraintSubspaceDimension
variable {ι : Type*} [Fintype ι]
/-- Linear subspace of matrices satisfying `(C2)` and `(C4)`. -/
def c2c4Subspace (u : ι → ℝ) : Submodule ℝ (Matrix ι ι ℝ) where
  carrier := {P | SatisfiesC2 P ∧ SatisfiesC4 P u}
  zero_mem' := by simp [satisfiesC2_iff, satisfiesC4_iff]
  add_mem' {P Q} hP hQ :=
    ⟨by rw [satisfiesC2_iff, Matrix.vecMul_add, (satisfiesC2_iff P).mp hP.1,
        (satisfiesC2_iff Q).mp hQ.1, add_zero],
      by rw [satisfiesC4_iff, Matrix.add_mulVec, (satisfiesC4_iff P u).mp hP.2,
        (satisfiesC4_iff Q u).mp hQ.2, add_zero]⟩
  smul_mem' c {P} hP :=
    ⟨by rw [satisfiesC2_iff, Matrix.vecMul_smul, (satisfiesC2_iff P).mp hP.1, smul_zero],
      by rw [satisfiesC4_iff, Matrix.smul_mulVec, (satisfiesC4_iff P u).mp hP.2, smul_zero]⟩
/-- Membership in `c2c4Subspace u`. -/
@[simp, grind =] theorem mem_c2c4Subspace (u : ι → ℝ) (P : Matrix ι ι ℝ) :
    P ∈ c2c4Subspace u ↔ SatisfiesC2 P ∧ SatisfiesC4 P u := Iff.rfl
/-- Stacked constraint matrix `[A; B] : Matrix (ι ⊕ ι) (ι × ι) ℝ`. -/
def stackedC2C4Mat [DecidableEq ι] (u : ι → ℝ) : Matrix (ι ⊕ ι) (ι × ι) ℝ :=
  Matrix.of (Sum.elim (c2KroneckerMat ι) (c4KroneckerMat u))
/-- Definitional expansion of `stackedC2C4Mat`. -/
theorem stackedC2C4Mat_def [DecidableEq ι] (u : ι → ℝ) :
    stackedC2C4Mat u = Matrix.of (Sum.elim (c2KroneckerMat ι) (c4KroneckerMat u)) := by rfl
/-- Left-block row evaluation of `stackedC2C4Mat u`. -/
@[simp, grind =] theorem stackedC2C4Mat_apply_inl [DecidableEq ι] (u : ι → ℝ) (j : ι)
    (p : ι × ι) : stackedC2C4Mat u (Sum.inl j) p = c2KroneckerMat ι j p := by rfl
/-- Right-block row evaluation of `stackedC2C4Mat u`. -/
@[simp, grind =] theorem stackedC2C4Mat_apply_inr [DecidableEq ι] (u : ι → ℝ) (i : ι)
    (p : ι × ι) : stackedC2C4Mat u (Sum.inr i) p = c4KroneckerMat u i p := by rfl
/-- `stackedC2C4Mat u *ᵥ v = 0 ↔ c2KroneckerMat ι *ᵥ v = 0 ∧ c4KroneckerMat u *ᵥ v = 0`. -/
theorem stackedC2C4Mat_mulVec_eq_zero_iff [DecidableEq ι] (u : ι → ℝ) (v : ι × ι → ℝ) :
    stackedC2C4Mat u *ᵥ v = 0 ↔ c2KroneckerMat ι *ᵥ v = 0 ∧ c4KroneckerMat u *ᵥ v = 0 := by
  constructor
  · intro h; exact ⟨funext fun j => by
        simpa [stackedC2C4Mat_def, Matrix.mulVec, dotProduct] using congrFun h (Sum.inl j),
      funext fun i => by
        simpa [stackedC2C4Mat_def, Matrix.mulVec, dotProduct] using congrFun h (Sum.inr i)⟩
  · rintro ⟨h1, h2⟩; ext x; cases x with
    | inl j => simpa [stackedC2C4Mat_def, Matrix.mulVec, dotProduct] using congrFun h1 j
    | inr i => simpa [stackedC2C4Mat_def, Matrix.mulVec, dotProduct] using congrFun h2 i
/-- Kernel intersection identity `ker S = ker A ⊓ ker B`. -/
theorem ker_stackedC2C4Mat_eq_inf [DecidableEq ι] (u : ι → ℝ) :
    LinearMap.ker (stackedC2C4Mat u).mulVecLin =
      LinearMap.ker (c2KroneckerMat ι).mulVecLin ⊓
        LinearMap.ker (c4KroneckerMat u).mulVecLin := by
  ext v; simp only [LinearMap.mem_ker, Submodule.mem_inf, Matrix.mulVecLin_apply]
  exact stackedC2C4Mat_mulVec_eq_zero_iff u v
/-- Linear isomorphism `c2c4Subspace u ≃ₗ[ℝ] ker (stackedC2C4Mat u).mulVecLin`. -/
def c2c4SubspaceEquivKer [DecidableEq ι] (u : ι → ℝ) :
    c2c4Subspace u ≃ₗ[ℝ] LinearMap.ker (stackedC2C4Mat u).mulVecLin where
  toFun P := ⟨P.1.vec, by
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, stackedC2C4Mat_mulVec_eq_zero_iff]
    exact ⟨(satisfiesC2_iff_c2KroneckerMat_mulVec P.1).mp P.2.1,
      (satisfiesC4_iff_c4KroneckerMat_mulVec P.1 u).mp P.2.2⟩⟩
  invFun v := ⟨(Matrix.vecLinearEquiv ℝ ι ι).symm v.1, by
    have hv : stackedC2C4Mat u *ᵥ v.1 = 0 := v.2; rw [stackedC2C4Mat_mulVec_eq_zero_iff] at hv
    have hvec : ((Matrix.vecLinearEquiv ℝ ι ι).symm v.1).vec = v.1 := by
      ext ⟨j, i⟩; exact Matrix.vecLinearEquiv_symm_apply v.1 i j
    rw [mem_c2c4Subspace, satisfiesC2_iff_c2KroneckerMat_mulVec,
      satisfiesC4_iff_c4KroneckerMat_mulVec, hvec]; exact hv⟩
  map_add' _ _ := by ext p; simp
  map_smul' _ _ := by ext p; simp
  left_inv P := by ext i j; exact Matrix.vecLinearEquiv_symm_apply P.1.vec i j
  right_inv v := by ext ⟨j, i⟩; exact Matrix.vecLinearEquiv_symm_apply v.1 i j
/-- Rank-nullity identity `dim V = N² - rank(S)`. -/
theorem finrank_c2c4Subspace_eq_sub_rank [DecidableEq ι] (u : ι → ℝ) :
    Module.finrank ℝ (c2c4Subspace u) = Fintype.card ι ^ 2 - (stackedC2C4Mat u).rank := by
  have hdim := (c2c4SubspaceEquivKer u).finrank_eq
  have hrn := LinearMap.finrank_range_add_finrank_ker (stackedC2C4Mat u).mulVecLin
  have hdom : Module.finrank ℝ (ι × ι → ℝ) = Fintype.card ι ^ 2 := by
    rw [Module.finrank_pi, Fintype.card_prod, sq]
  rw [hdim]; change Module.finrank ℝ (LinearMap.ker (stackedC2C4Mat u).mulVecLin) =
    Fintype.card ι ^ 2 - Module.finrank ℝ (LinearMap.range (stackedC2C4Mat u).mulVecLin); omega
/-- Lower bound `N² - 2N ≤ dim (c2c4Subspace u)`. -/
theorem finrank_c2c4Subspace_ge (u : ι → ℝ) :
    Fintype.card ι ^ 2 - 2 * Fintype.card ι ≤ Module.finrank ℝ (c2c4Subspace u) := by
  classical
  rw [finrank_c2c4Subspace_eq_sub_rank u]
  have hle : (stackedC2C4Mat u).rank ≤ 2 * Fintype.card ι :=
    (Submodule.finrank_le _).trans_eq (by rw [Module.finrank_pi, Fintype.card_sum]; omega)
  omega
/-- Concrete `Fin N` lower bound `N² - 2N ≤ dim (c2c4Subspace u)`. -/
theorem finrank_c2c4Subspace_fin_ge {N : ℕ} (u : Fin N → ℝ) :
    N ^ 2 - 2 * N ≤ Module.finrank ℝ (c2c4Subspace u) := by simpa using finrank_c2c4Subspace_ge u
private lemma sq_sub_one_add_two_mul_sub_one {n : ℕ} (hn : 1 ≤ n) :
    (n - 1) ^ 2 + (2 * n - 1) = n ^ 2 := by zify [hn, (by omega : 1 ≤ 2 * n)]; ring
/-- Exact dimension of `c2c4Subspace u`: whenever `∃ j, u j ≠ 0`, the left-nullspace of the
stacked operator is 1-dimensional, so `dim (c2c4Subspace u) = (N - 1)²`. -/
theorem finrank_c2c4Subspace_eq_sq_sub_one {u : ι → ℝ} (hu : ∃ j : ι, u j ≠ 0) :
    Module.finrank ℝ (c2c4Subspace u) = (Fintype.card ι - 1) ^ 2 := by
  classical
  obtain ⟨j₀, hj₀⟩ := hu
  let T : Matrix ι ι ℝ →ₗ[ℝ] (ι → ℝ) × (ι → ℝ) :=
    { toFun := fun P => ((1 : ι → ℝ) ᵥ* P, P *ᵥ u)
      map_add' := fun P Q => Prod.ext (Matrix.vecMul_add _ _ _) (Matrix.add_mulVec _ _ _)
      map_smul' := fun c P => Prod.ext (Matrix.vecMul_smul _ _ _) (Matrix.smul_mulVec _ _ _) }
  let φ : (ι → ℝ) × (ι → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun ab => (∑ i : ι, ab.2 i) - ab.1 ⬝ᵥ u
      map_add' := fun x y => by simp [Finset.sum_add_distrib, add_dotProduct]; ring
      map_smul' := fun c x => by simp [smul_eq_mul, ← Finset.mul_sum, smul_dotProduct]; ring }
  have hkerT : LinearMap.ker T = c2c4Subspace u := by
    ext P; simp only [LinearMap.mem_ker, mem_c2c4Subspace, satisfiesC2_iff, satisfiesC4_iff, T,
      LinearMap.coe_mk, AddHom.coe_mk, Prod.mk_eq_zero]
  have hrangeT : LinearMap.range T = LinearMap.ker φ := by
    ext ⟨a, b⟩
    simp only [LinearMap.mem_range, LinearMap.mem_ker, T, φ, LinearMap.coe_mk, AddHom.coe_mk]
    constructor
    · rintro ⟨P, hP⟩; obtain ⟨ha, hb⟩ := Prod.mk.inj hP; rw [← ha, ← hb, sub_eq_zero]
      simp only [Matrix.mulVec, Matrix.vecMul, dotProduct, Pi.one_apply, one_mul]
      rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun j _ => (Finset.sum_mul _ _ _).symm
    · intro hφ; have hbal : ∑ i : ι, b i = ∑ j : ι, a j * u j := sub_eq_zero.mp hφ
      let P : Matrix ι ι ℝ := Matrix.of fun i j => if j = j₀ then
          if i = j₀ then (b j₀ - ∑ k ∈ Finset.univ.erase j₀, a k * u k) / u j₀ else b i / u j₀
        else if i = j₀ then a j else 0
      refine ⟨P, Prod.ext ?_ ?_⟩
      · ext j; simp only [Matrix.vecMul, dotProduct, Pi.one_apply, one_mul, P, Matrix.of_apply]
        by_cases hj : j = j₀
        · rw [hj]; simp only [↓reduceIte]; rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₀)]
          simp only [↓reduceIte]
          have hsum_er : ∑ i ∈ Finset.univ.erase j₀, (if i = j₀ then
              (b j₀ - ∑ k ∈ Finset.univ.erase j₀, a k * u k) / u j₀ else b i / u j₀) =
              (∑ i ∈ Finset.univ.erase j₀, b i) / u j₀ := by
            rw [Finset.sum_div]
            exact Finset.sum_congr rfl fun i hi => by simp [Finset.ne_of_mem_erase hi]
          rw [hsum_er, ← add_div]
          have hb_s := Finset.add_sum_erase Finset.univ b (Finset.mem_univ j₀)
          have ha_s := Finset.add_sum_erase Finset.univ (fun k => a k * u k) (Finset.mem_univ j₀)
          rw [show b j₀ - ∑ k ∈ Finset.univ.erase j₀, a k * u k +
              ∑ i ∈ Finset.univ.erase j₀, b i = a j₀ * u j₀ by linarith,
            mul_div_cancel_right₀ _ hj₀]
        · simp [hj]
      · ext i; simp only [Matrix.mulVec, dotProduct, P, Matrix.of_apply]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₀)]; simp only [↓reduceIte]
        by_cases hi : i = j₀
        · rw [hi]; simp only [↓reduceIte, div_mul_cancel₀ _ hj₀]
          refine (congrArg _ (Finset.sum_congr rfl fun j hj => by
            simp [Finset.ne_of_mem_erase hj])).trans (sub_add_cancel _ _)
        · simp only [hi, ↓reduceIte]
          rw [Finset.sum_eq_zero fun j hj => by simp [Finset.ne_of_mem_erase hj],
            add_zero, div_mul_cancel₀ _ hj₀]
  have hsurj : Function.Surjective φ :=
    fun r => ⟨(0, Pi.single j₀ r), by simp [φ, Pi.single_apply]⟩
  have hrange_φ : Module.finrank ℝ (LinearMap.range φ) = 1 := by
    rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_self]
  have hrn_φ := LinearMap.finrank_range_add_finrank_ker φ
  have hprod_dim : Module.finrank ℝ ((ι → ℝ) × (ι → ℝ)) = 2 * Fintype.card ι := by
    rw [Module.finrank_prod, Module.finrank_pi]; omega
  have hrn_T := LinearMap.finrank_range_add_finrank_ker T
  have hmat_dim : Module.finrank ℝ (Matrix ι ι ℝ) = Fintype.card ι ^ 2 := by
    rw [Module.finrank_matrix, Module.finrank_self, mul_one, sq]
  rw [hrangeT, hkerT, hmat_dim] at hrn_T; rw [hrange_φ, hprod_dim] at hrn_φ
  have hsq := sq_sub_one_add_two_mul_sub_one (Fintype.card_pos_iff.mpr ⟨j₀⟩)
  omega
/-- Exact rank of `stackedC2C4Mat u` is `2N - 1` whenever `∃ j, u j ≠ 0`. -/
theorem rank_stackedC2C4Mat_eq [DecidableEq ι] {u : ι → ℝ} (hu : ∃ j : ι, u j ≠ 0) :
    (stackedC2C4Mat u).rank = 2 * Fintype.card ι - 1 := by
  rcases hu with ⟨j₀, hj₀⟩
  have h1 := finrank_c2c4Subspace_eq_sub_rank u
  have h2 := finrank_c2c4Subspace_eq_sq_sub_one ⟨j₀, hj₀⟩
  have hle : (stackedC2C4Mat u).rank ≤ Fintype.card ι ^ 2 :=
    (LinearMap.finrank_range_le _).trans_eq (by rw [Module.finrank_pi, Fintype.card_prod, sq])
  have hsq := sq_sub_one_add_two_mul_sub_one (Fintype.card_pos_iff.mpr ⟨j₀⟩)
  omega
end ConstraintSubspaceDimension

/-! ### 4. Reduced sparsity operator `Sʳ`, `(C2)`–`(C4)` subspace, and support lower bounds -/
section ReducedSparsityAndLemma4
variable {ι : Type*}
/-- Positive-support index subtype `{(i, j) : 0 < M i j}`. -/
abbrev SupportIdx (M : Matrix ι ι ℝ) : Type _ := {p : ι × ι // 0 < M p.1 p.2}
/-- Reduced vector obtained by restricting a matrix `C` to `SupportIdx M`. -/
def reduceVec (C M : Matrix ι ι ℝ) : SupportIdx M → ℝ := fun p => C p.1.1 p.1.2
/-- Definitional expansion of `reduceVec`. -/
theorem reduceVec_def (C M : Matrix ι ι ℝ) :
    reduceVec C M = fun p => C p.1.1 p.1.2 := by rfl
/-- Entrywise evaluation of `reduceVec`. -/
@[simp, grind =] theorem reduceVec_apply (C M : Matrix ι ι ℝ) (p : SupportIdx M) :
    reduceVec C M p = C p.1.1 p.1.2 := by rfl
/-- Linear embedding of `SupportIdx M → ℝ` into `Matrix ι ι ℝ` by zero-padding. -/
noncomputable def embedSupportVec (M : Matrix ι ι ℝ) :
    (SupportIdx M → ℝ) →ₗ[ℝ] Matrix ι ι ℝ where
  toFun v := Matrix.of fun i j => if h : 0 < M i j then v ⟨(i, j), h⟩ else 0
  map_add' _ _ := by
    ext i j; simp only [Matrix.add_apply, Matrix.of_apply, Pi.add_apply]; split_ifs <;> simp
  map_smul' _ _ := by
    ext i j; simp only [Matrix.smul_apply, smul_eq_mul, Matrix.of_apply, Pi.smul_apply,
      RingHom.id_apply]; split_ifs <;> simp
/-- Definitional expansion of `embedSupportVec`. -/
theorem embedSupportVec_def (M : Matrix ι ι ℝ) (v : SupportIdx M → ℝ) :
    embedSupportVec M v =
      Matrix.of fun i j => if h : 0 < M i j then v ⟨(i, j), h⟩ else 0 := by rfl
/-- Entrywise evaluation of `embedSupportVec M v` on the positive support. -/
@[simp, grind =] theorem embedSupportVec_apply_of_pos {M : Matrix ι ι ℝ} (v : SupportIdx M → ℝ)
    {i j : ι} (h : 0 < M i j) : embedSupportVec M v i j = v ⟨(i, j), h⟩ := by
  simp [embedSupportVec_def, h]
/-- Entrywise evaluation of `embedSupportVec M v` outside the positive support. -/
@[simp, grind =] theorem embedSupportVec_apply_of_not_pos {M : Matrix ι ι ℝ}
    (v : SupportIdx M → ℝ) {i j : ι} (h : ¬ 0 < M i j) : embedSupportVec M v i j = 0 := by
  simp [embedSupportVec_def, h]
/-- `reduceVec` is a left inverse to `embedSupportVec`. -/
@[simp, grind =] theorem reduceVec_embedSupportVec (M : Matrix ι ι ℝ) (v : SupportIdx M → ℝ) :
    reduceVec (embedSupportVec M v) M = v := by
  ext ⟨⟨i, j⟩, h⟩; exact embedSupportVec_apply_of_pos v h
/-- `embedSupportVec M v` always satisfies `(C3)`. -/
theorem satisfiesC3_embedSupportVec (M : Matrix ι ι ℝ) (v : SupportIdx M → ℝ) :
    SatisfiesC3 M (embedSupportVec M v) := by
  rw [satisfiesC3_iff]; intro i j hm; exact embedSupportVec_apply_of_not_pos v (by simp [hm])
/-- On matrices with `0 ≤ M` satisfying `(C3)`, `embedSupportVec` inverts `reduceVec`. -/
theorem embedSupportVec_reduceVec {M P : Matrix ι ι ℝ} (hM : ∀ i j : ι, 0 ≤ M i j)
    (hC3 : SatisfiesC3 M P) : embedSupportVec M (reduceVec P M) = P := by
  ext i j; by_cases h : 0 < M i j
  · simp [h]
  · rw [embedSupportVec_apply_of_not_pos _ h]
    exact ((satisfiesC3_iff M P).mp hC3 i j (le_antisymm (not_lt.mp h) (hM i j))).symm
/-- Reduced `(C2)` constraint matrix restricted to `SupportIdx M`. -/
def c2ReducedMat [DecidableEq ι] (M : Matrix ι ι ℝ) : Matrix ι (SupportIdx M) ℝ :=
  Matrix.of fun j p => c2KroneckerMat ι j (p.1.2, p.1.1)
/-- Definitional expansion of `c2ReducedMat`. -/
theorem c2ReducedMat_def [DecidableEq ι] (M : Matrix ι ι ℝ) :
    c2ReducedMat M = Matrix.of fun j p => c2KroneckerMat ι j (p.1.2, p.1.1) := by rfl
/-- Entrywise formula for `c2ReducedMat M`. -/
@[simp, grind =] theorem c2ReducedMat_apply [DecidableEq ι] (M : Matrix ι ι ℝ) (j : ι)
    (p : SupportIdx M) : c2ReducedMat M j p = if j = p.1.2 then 1 else 0 := by
  simp [c2ReducedMat_def]
variable [Fintype ι]
/-- Linear subspace `c2c3c4Subspace M u` of matrices satisfying `(C2)`, `(C3)`, and `(C4)`. -/
def c2c3c4Subspace (M : Matrix ι ι ℝ) (u : ι → ℝ) : Submodule ℝ (Matrix ι ι ℝ) where
  carrier := {P | SatisfiesC2 P ∧ SatisfiesC3 M P ∧ SatisfiesC4 P u}
  zero_mem' := by simp [satisfiesC2_iff, satisfiesC3_iff, satisfiesC4_iff]
  add_mem' {P Q} hP hQ :=
    ⟨by rw [satisfiesC2_iff, Matrix.vecMul_add, (satisfiesC2_iff P).mp hP.1,
        (satisfiesC2_iff Q).mp hQ.1, add_zero],
      by rw [satisfiesC3_iff]; intro i j hm
         simp [(satisfiesC3_iff M P).mp hP.2.1 i j hm, (satisfiesC3_iff M Q).mp hQ.2.1 i j hm],
      by rw [satisfiesC4_iff, Matrix.add_mulVec, (satisfiesC4_iff P u).mp hP.2.2,
        (satisfiesC4_iff Q u).mp hQ.2.2, add_zero]⟩
  smul_mem' c {P} hP :=
    ⟨by rw [satisfiesC2_iff, Matrix.vecMul_smul, (satisfiesC2_iff P).mp hP.1, smul_zero],
      by rw [satisfiesC3_iff]; intro i j hm; simp [(satisfiesC3_iff M P).mp hP.2.1 i j hm],
      by rw [satisfiesC4_iff, Matrix.smul_mulVec, (satisfiesC4_iff P u).mp hP.2.2, smul_zero]⟩
/-- Membership in `c2c3c4Subspace M u`. -/
@[simp, grind =] theorem mem_c2c3c4Subspace (M : Matrix ι ι ℝ) (u : ι → ℝ) (P : Matrix ι ι ℝ) :
    P ∈ c2c3c4Subspace M u ↔ SatisfiesC2 P ∧ SatisfiesC3 M P ∧ SatisfiesC4 P u := Iff.rfl
/-- Equivalence between `IsFeasibleEPPert M P u` and `SatisfiesC1 P ∧ P ∈ c2c3c4Subspace M u`. -/
theorem isFeasibleEPPert_iff_c1_mem_c2c3c4Subspace (M P : Matrix ι ι ℝ) (u : ι → ℝ) :
    IsFeasibleEPPert M P u ↔ SatisfiesC1 P ∧ P ∈ c2c3c4Subspace M u := by
  rw [isFeasibleEPPert_iff, mem_c2c3c4Subspace, satisfiesC1_iff, satisfiesC2_iff_colSum_eq_zero,
    satisfiesC3_iff, satisfiesC4_iff]
/-- Reduced `(C4)` constraint matrix restricted to `SupportIdx M`. -/
def c4ReducedMat [DecidableEq ι] (M : Matrix ι ι ℝ) (u : ι → ℝ) : Matrix ι (SupportIdx M) ℝ :=
  Matrix.of fun i p => c4KroneckerMat u i (p.1.2, p.1.1)
/-- Definitional expansion of `c4ReducedMat`. -/
theorem c4ReducedMat_def [DecidableEq ι] (M : Matrix ι ι ℝ) (u : ι → ℝ) :
    c4ReducedMat M u = Matrix.of fun i p => c4KroneckerMat u i (p.1.2, p.1.1) := by rfl
/-- Entrywise formula for `c4ReducedMat M u`. -/
@[simp, grind =] theorem c4ReducedMat_apply [DecidableEq ι] (M : Matrix ι ι ℝ) (u : ι → ℝ)
    (i : ι) (p : SupportIdx M) :
    c4ReducedMat M u i p = if i = p.1.1 then u p.1.2 else 0 := by simp [c4ReducedMat_def]
/-- Stacked reduced constraint matrix `[Aʳ; Bʳ]`. -/
def stackedReducedMat [DecidableEq ι] (M : Matrix ι ι ℝ) (u : ι → ℝ) :
    Matrix (ι ⊕ ι) (SupportIdx M) ℝ := Matrix.of (Sum.elim (c2ReducedMat M) (c4ReducedMat M u))
/-- Definitional expansion of `stackedReducedMat`. -/
theorem stackedReducedMat_def [DecidableEq ι] (M : Matrix ι ι ℝ) (u : ι → ℝ) :
    stackedReducedMat M u = Matrix.of (Sum.elim (c2ReducedMat M) (c4ReducedMat M u)) := by rfl
/-- Left-block row evaluation of `stackedReducedMat M u`. -/
@[simp, grind =] theorem stackedReducedMat_apply_inl [DecidableEq ι] (M : Matrix ι ι ℝ)
    (u : ι → ℝ) (j : ι) (p : SupportIdx M) :
    stackedReducedMat M u (Sum.inl j) p = c2ReducedMat M j p := by rfl
/-- Right-block row evaluation of `stackedReducedMat M u`. -/
@[simp, grind =] theorem stackedReducedMat_apply_inr [DecidableEq ι] (M : Matrix ι ι ℝ)
    (u : ι → ℝ) (i : ι) (p : SupportIdx M) :
    stackedReducedMat M u (Sum.inr i) p = c4ReducedMat M u i p := by rfl
private lemma sum_supportIdx_eq (M : Matrix ι ι ℝ) (f : ι → ι → ℝ) :
    (∑ p : SupportIdx M, f p.1.1 p.1.2) = ∑ i : ι, ∑ j : ι, if 0 < M i j then f i j else 0 := by
  have h1 : (∑ p : SupportIdx M, f p.1.1 p.1.2) = ∑ p ∈ posTransitionSet M, f p.1 p.2 := by
    rw [← Finset.sum_subtype (posTransitionSet M) (fun p => mem_posTransitionSet M p)
      (fun p => f p.1 p.2)]
  rw [h1, posTransitionSet_def, Finset.sum_filter, Fintype.sum_prod_type]
private lemma sum_supportIdx_mul_eq (M : Matrix ι ι ℝ) (g : ι → ι → ℝ) (v : SupportIdx M → ℝ) :
    (∑ p : SupportIdx M, g p.1.1 p.1.2 * v p) =
      ∑ i : ι, ∑ j : ι, g i j * embedSupportVec M v i j := by
  have h1 : (∑ p : SupportIdx M, g p.1.1 p.1.2 * v p) =
      ∑ p : SupportIdx M, g p.1.1 p.1.2 * embedSupportVec M v p.1.1 p.1.2 :=
    Finset.sum_congr rfl fun ⟨⟨_, _⟩, h⟩ _ => by simp [h]
  rw [h1, sum_supportIdx_eq M (fun i j => g i j * embedSupportVec M v i j)]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
    by_cases h : 0 < M i j <;> simp [h]
/-- Action of `c2ReducedMat M` on a reduced vector `v` equals `1ᵀ (embedSupportVec M v)`. -/
theorem c2ReducedMat_mulVec [DecidableEq ι] (M : Matrix ι ι ℝ) (v : SupportIdx M → ℝ) :
    c2ReducedMat M *ᵥ v = (1 : ι → ℝ) ᵥ* embedSupportVec M v := by
  ext j; simp only [Matrix.mulVec, dotProduct, c2ReducedMat_apply, Matrix.vecMul, Pi.one_apply,
    one_mul]
  rw [sum_supportIdx_mul_eq M (fun _ k => if j = k then (1 : ℝ) else 0) v]
  exact Finset.sum_congr rfl fun i _ => by simp
/-- Action of `c4ReducedMat M u` on a reduced vector `v` equals `(embedSupportVec M v) *ᵥ u`. -/
theorem c4ReducedMat_mulVec [DecidableEq ι] (M : Matrix ι ι ℝ) (u : ι → ℝ)
    (v : SupportIdx M → ℝ) : c4ReducedMat M u *ᵥ v = embedSupportVec M v *ᵥ u := by
  ext i; simp only [Matrix.mulVec, dotProduct, c4ReducedMat_apply]
  rw [sum_supportIdx_mul_eq M (fun a b => if i = a then u b else 0) v]
  simp only [ite_mul, zero_mul, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq,
    Finset.mem_univ, ↓reduceIte]
  exact Finset.sum_congr rfl fun b _ => mul_comm _ _
/-- Objective reduction identity: when `0 ≤ M` and `SatisfiesC3 M P`,
`∑ i, ∑ j, C i j * P i j = reduceVec C M ⬝ᵥ reduceVec P M`. -/
theorem sum_mul_eq_dotProduct_reduceVec {C M P : Matrix ι ι ℝ}
    (hM : ∀ i j : ι, 0 ≤ M i j) (hC3 : SatisfiesC3 M P) :
    ∑ i : ι, ∑ j : ι, C i j * P i j = reduceVec C M ⬝ᵥ reduceVec P M := by
  simp only [dotProduct, reduceVec_apply]; rw [sum_supportIdx_eq M (fun i j => C i j * P i j)]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
    by_cases h : 0 < M i j
    · simp [h]
    · simp [h, (satisfiesC3_iff M P).mp hC3 i j (le_antisymm (not_lt.mp h) (hM i j))]
/-- Rank-nullity identity for the reduced constraint operator: `dim (ker Sʳ) = #I - rank(Sʳ)`. -/
theorem finrank_ker_stackedReducedMat [DecidableEq ι] (M : Matrix ι ι ℝ) (u : ι → ℝ) :
    Module.finrank ℝ (LinearMap.ker (stackedReducedMat M u).mulVecLin) =
      Fintype.card (SupportIdx M) - (stackedReducedMat M u).rank := by
  have hrn := LinearMap.finrank_range_add_finrank_ker (stackedReducedMat M u).mulVecLin
  have hdom : Module.finrank ℝ (SupportIdx M → ℝ) = Fintype.card (SupportIdx M) :=
    Module.finrank_pi ℝ
  change Module.finrank ℝ (LinearMap.ker (stackedReducedMat M u).mulVecLin) =
    Fintype.card (SupportIdx M) -
      Module.finrank ℝ (LinearMap.range (stackedReducedMat M u).mulVecLin); omega
/-- Linear isomorphism `c2c3c4Subspace M u ≃ₗ[ℝ] ker (stackedReducedMat M u).mulVecLin`
for any nonnegative matrix `M`. -/
noncomputable def c2c3c4SubspaceEquivKerReduced [DecidableEq ι] {M : Matrix ι ι ℝ}
    (hM : ∀ i j : ι, 0 ≤ M i j) (u : ι → ℝ) :
    c2c3c4Subspace M u ≃ₗ[ℝ] LinearMap.ker (stackedReducedMat M u).mulVecLin where
  toFun P := ⟨reduceVec P.1 M, by
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]; ext x
    have hP := embedSupportVec_reduceVec hM P.2.2.1; cases x with
    | inl j =>
      have h := congrFun (c2ReducedMat_mulVec M (reduceVec P.1 M)) j; rw [hP] at h
      calc (stackedReducedMat M u *ᵥ reduceVec P.1 M) (Sum.inl j)
          = (c2ReducedMat M *ᵥ reduceVec P.1 M) j := by
              simp [Matrix.mulVec, dotProduct, stackedReducedMat_apply_inl]
        _ = 0 := h.trans (congrFun ((satisfiesC2_iff P.1).mp P.2.1) j)
    | inr i =>
      have h := congrFun (c4ReducedMat_mulVec M u (reduceVec P.1 M)) i; rw [hP] at h
      calc (stackedReducedMat M u *ᵥ reduceVec P.1 M) (Sum.inr i)
          = (c4ReducedMat M u *ᵥ reduceVec P.1 M) i := by
              simp [Matrix.mulVec, dotProduct, stackedReducedMat_apply_inr]
        _ = 0 := h.trans (congrFun ((satisfiesC4_iff P.1 u).mp P.2.2.2) i)⟩
  invFun v := ⟨embedSupportVec M v.1, by
    have hv : stackedReducedMat M u *ᵥ v.1 = 0 := v.2
    refine ⟨?_, satisfiesC3_embedSupportVec M v.1, ?_⟩
    · rw [satisfiesC2_iff, ← c2ReducedMat_mulVec]; ext j
      simpa [Matrix.mulVec, dotProduct, stackedReducedMat_apply_inl] using congrFun hv (Sum.inl j)
    · rw [satisfiesC4_iff, ← c4ReducedMat_mulVec]; ext i
      simpa [Matrix.mulVec, dotProduct, stackedReducedMat_apply_inr] using
        congrFun hv (Sum.inr i)⟩
  map_add' _ _ := by ext p; rfl
  map_smul' _ _ := by ext p; rfl
  left_inv P := Subtype.ext (embedSupportVec_reduceVec hM P.2.2.1)
  right_inv v := Subtype.ext (reduceVec_embedSupportVec M v.1)
/-- Dimension of `c2c3c4Subspace M u` equals `#I - rank(Sʳ)` when `0 ≤ M`. -/
theorem finrank_c2c3c4Subspace_eq_sub_rank [DecidableEq ι] {M : Matrix ι ι ℝ}
    (hM : ∀ i j : ι, 0 ≤ M i j) (u : ι → ℝ) :
    Module.finrank ℝ (c2c3c4Subspace M u) =
      Fintype.card (SupportIdx M) - (stackedReducedMat M u).rank := by
  rw [(c2c3c4SubspaceEquivKerReduced hM u).finrank_eq, finrank_ker_stackedReducedMat]
/-- Support cardinality `#I` equals `∑ j, (colPosSet M j).card`. -/
theorem card_supportIdx_eq_sum_colPosSet (M : Matrix ι ι ℝ) :
    Fintype.card (SupportIdx M) = ∑ j : ι, (colPosSet M j).card := by
  have h1 : Fintype.card (SupportIdx M) = (posTransitionSet M).card := by
    rw [Fintype.card_subtype, posTransitionSet_def]
  rw [h1, Finset.card_eq_sum_ones, posTransitionSet_def, Finset.sum_filter,
    Fintype.sum_prod_type, Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => by
    rw [Finset.card_eq_sum_ones, colPosSet_def, Finset.sum_filter]
/-- Unconditional support lower bound: every column-stochastic matrix has `N ≤ #I`. -/
theorem card_le_card_supportIdx_of_mem_colStochastic [DecidableEq ι] {M : Matrix ι ι ℝ}
    (hM : M ∈ Matrix.colStochastic ℝ ι) : Fintype.card ι ≤ Fintype.card (SupportIdx M) := by
  rw [card_supportIdx_eq_sum_colPosSet]
  exact (by simp : Fintype.card ι = ∑ _j : ι, 1) ▸ Finset.sum_le_sum fun j _ =>
    (colPosSet_nonempty_of_mem_colStochastic hM j).card_pos
private lemma col_eq_indicator_of_colPosSet_eq_singleton [DecidableEq ι] {M : Matrix ι ι ℝ}
    (hM : M ∈ Matrix.colStochastic ℝ ι) {j i₀ : ι} (hset : colPosSet M j = {i₀}) (i : ι) :
    M i j = if i = i₀ then 1 else 0 := by
  have hz : ∀ k : ι, k ≠ i₀ → M k j = 0 := fun k hne =>
    le_antisymm (not_lt.mp ((mem_colPosSet M j k).not.mp (by simp [hset, hne])))
      (Matrix.nonneg_of_mem_colStochastic hM)
  by_cases hi : i = i₀
  · subst hi; rw [ite_eq_left_iff.mpr fun h => absurd rfl h]
    have hsum := Matrix.sum_col_of_mem_colStochastic hM j
    rwa [Finset.sum_eq_single i (fun k _ hne => hz k hne) (fun h => absurd (Finset.mem_univ i) h)]
      at hsum
  · rw [ite_eq_right_iff.mpr fun h => absurd h hi]; exact hz i hi
/-- Repaired support lower bound: if `M` is column-stochastic with `∀ i j, M i j < 1`, then
every column has at least two positive entries and `2N ≤ #I`. -/
theorem two_mul_card_le_card_supportIdx_of_lt_one [DecidableEq ι] {M : Matrix ι ι ℝ}
    (hM : M ∈ Matrix.colStochastic ℝ ι) (hlt : ∀ i j : ι, M i j < 1) :
    (∀ j : ι, 2 ≤ (colPosSet M j).card) ∧ 2 * Fintype.card ι ≤ Fintype.card (SupportIdx M) := by
  have hcol : ∀ j : ι, 2 ≤ (colPosSet M j).card := fun j => by
    by_contra hlt2; have hpos := (colPosSet_nonempty_of_mem_colStochastic hM j).card_pos
    obtain ⟨i₀, hi₀⟩ := Finset.card_eq_one.mp (by omega : (colPosSet M j).card = 1)
    have h1 := col_eq_indicator_of_colPosSet_eq_singleton hM hi₀ i₀
    simp only [↓reduceIte] at h1; linarith [hlt i₀ j]
  refine ⟨hcol, ?_⟩; rw [card_supportIdx_eq_sum_colPosSet]
  exact (by simp [mul_comm] : 2 * Fintype.card ι = ∑ _j : ι, 2) ▸
    Finset.sum_le_sum fun j _ => hcol j
private lemma pow_eq_single_of_col_func [DecidableEq ι] {M : Matrix ι ι ℝ} (f : ι → ι)
    (hM : ∀ i j : ι, M i j = if i = f j then 1 else 0) :
    ∀ k : ℕ, ∀ i j : ι, (M ^ k) i j = if i = f^[k] j then 1 else 0 := by
  intro k; induction k with
  | zero => intro i j; by_cases hij : i = j <;> simp [hij]
  | succ k ih =>
    intro i j; rw [pow_succ', Matrix.mul_apply]; simp_rw [hM, ih]
    simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
      Function.iterate_succ_apply']
/-- Sharp primitive lower bound: if `M` is primitive and column-stochastic on `N ≥ 2` states,
then `N + 1 ≤ #I`. -/
theorem card_add_one_le_card_supportIdx_of_isPrimitive [DecidableEq ι] {M : Matrix ι ι ℝ}
    (hM : M ∈ Matrix.colStochastic ℝ ι) (hprim : M.IsPrimitive) (hN : 2 ≤ Fintype.card ι) :
    Fintype.card ι + 1 ≤ Fintype.card (SupportIdx M) := by
  by_contra hlt; have hle : Fintype.card (SupportIdx M) ≤ Fintype.card ι := by omega
  rw [card_supportIdx_eq_sum_colPosSet] at hle
  have hge1 : ∀ j : ι, 1 ≤ (colPosSet M j).card :=
    fun j => (colPosSet_nonempty_of_mem_colStochastic hM j).card_pos
  have heq1 : ∀ j : ι, (colPosSet M j).card = 1 := fun j => by
    by_contra hne1; have hgt1 : 2 ≤ (colPosSet M j).card := by have := hge1 j; omega
    have hsum : Fintype.card ι + 1 ≤ ∑ k : ι, (colPosSet M k).card := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
      have hrest : (Finset.univ.erase j).card ≤
          ∑ k ∈ Finset.univ.erase j, (colPosSet M k).card :=
        (by simp : (Finset.univ.erase j).card = ∑ _k ∈ Finset.univ.erase j, 1) ▸
          Finset.sum_le_sum fun k _ => hge1 k
      have hcard_er : (Finset.univ.erase j).card + 1 = Fintype.card ι := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ]; omega
      omega
    omega
  choose f hf using fun j : ι => Finset.card_eq_one.mp (heq1 j)
  have hM_func : ∀ i j : ι, M i j = if i = f j then 1 else 0 :=
    fun i j => col_eq_indicator_of_colPosSet_eq_singleton hM (hf j) i
  obtain ⟨_, k, _, hposk⟩ := hprim
  have : Nontrivial ι := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨j₀⟩ := (inferInstance : Nonempty ι); obtain ⟨i₀, hi₀⟩ := exists_ne (f^[k] j₀)
  have h0 : (M ^ k) i₀ j₀ = 0 := by
    rw [pow_eq_single_of_col_func f hM_func k i₀ j₀, ite_eq_right_iff.mpr fun h => absurd h hi₀]
  linarith [hposk i₀ j₀]
end ReducedSparsityAndLemma4

/-! ### 5. Orthogonal projection optimality (Method 2) and Method 1 = Method 2 equivalence -/
section OrthogonalProjectionAndMethodEquivalence
variable {ι : Type*} [Fintype ι]
/-- Linear isomorphism `Matrix ι ι ℝ ≃ₗ[ℝ] EuclideanSpace ℝ (ι × ι)` via `Matrix.vec`,
preserving the Frobenius inner product. -/
def frobeniusEquivEuclidean (ι : Type*) : Matrix ι ι ℝ ≃ₗ[ℝ] EuclideanSpace ℝ (ι × ι) :=
  (Matrix.vecLinearEquiv ℝ ι ι).trans (WithLp.linearEquiv 2 ℝ (ι × ι → ℝ)).symm
/-- Definitional expansion of `frobeniusEquivEuclidean`. -/
theorem frobeniusEquivEuclidean_def (ι : Type*) : frobeniusEquivEuclidean ι =
    (Matrix.vecLinearEquiv ℝ ι ι).trans (WithLp.linearEquiv 2 ℝ (ι × ι → ℝ)).symm := by rfl
/-- `frobeniusEquivEuclidean ι` preserves the Frobenius inner product. -/
theorem frobeniusEquivEuclidean_inner (A B : Matrix ι ι ℝ) :
    ⟪frobeniusEquivEuclidean ι A, frobeniusEquivEuclidean ι B⟫_ℝ = ⟪A, B⟫_ℝ := by
  rw [PiLp.inner_apply, Matrix.frobenius_real_inner_eq_sum_mul, Fintype.sum_prod_type,
    Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
    simp [frobeniusEquivEuclidean_def, Matrix.vecLinearEquiv_apply, mul_comm]
/-- Unscaled Method 2 perturbation: Frobenius orthogonal projection of `C` onto
`c2c3c4Subspace M u` via `Submodule.starProjection` on `EuclideanSpace ℝ (ι × ι)`. -/
noncomputable def projOptUnscaled (C M : Matrix ι ι ℝ) (u : ι → ℝ) : Matrix ι ι ℝ :=
  (frobeniusEquivEuclidean ι).symm
    (((c2c3c4Subspace M u).map (frobeniusEquivEuclidean ι).toLinearMap).starProjection
      (frobeniusEquivEuclidean ι C))
/-- Definitional expansion of `projOptUnscaled`. -/
theorem projOptUnscaled_def (C M : Matrix ι ι ℝ) (u : ι → ℝ) : projOptUnscaled C M u =
    (frobeniusEquivEuclidean ι).symm (((c2c3c4Subspace M u).map
      (frobeniusEquivEuclidean ι).toLinearMap).starProjection (frobeniusEquivEuclidean ι C)) := by
  rfl
/-- Normalized Method 2 perturbation `‖projOptUnscaled C M u‖⁻¹ • projOptUnscaled C M u`. -/
noncomputable def projOptPert (C M : Matrix ι ι ℝ) (u : ι → ℝ) : Matrix ι ι ℝ :=
  ‖projOptUnscaled C M u‖⁻¹ • projOptUnscaled C M u
/-- Definitional expansion of `projOptPert`. -/
theorem projOptPert_def (C M : Matrix ι ι ℝ) (u : ι → ℝ) :
    projOptPert C M u = ‖projOptUnscaled C M u‖⁻¹ • projOptUnscaled C M u := by rfl
/-- `projOptUnscaled C M u` lies in the constraint subspace `c2c3c4Subspace M u`. -/
theorem projOptUnscaled_mem (C M : Matrix ι ι ℝ) (u : ι → ℝ) :
    projOptUnscaled C M u ∈ c2c3c4Subspace M u := by
  let φ := frobeniusEquivEuclidean ι
  rcases Submodule.starProjection_apply_mem
    ((c2c3c4Subspace M u).map φ.toLinearMap) (φ C) with ⟨P, hP, hEq⟩
  rw [projOptUnscaled_def]
  have hsym : φ.symm (((c2c3c4Subspace M u).map φ.toLinearMap).starProjection (φ C)) = P := by
    rw [← hEq]; exact φ.symm_apply_apply P
  rwa [hsym]
/-- Frobenius inner-product projection identity on `c2c3c4Subspace M u`. -/
theorem frobenius_inner_eq_projOptUnscaled (C M : Matrix ι ι ℝ) (u : ι → ℝ)
    {P : Matrix ι ι ℝ} (hP : P ∈ c2c3c4Subspace M u) :
    ⟪C, P⟫_ℝ = ⟪projOptUnscaled C M u, P⟫_ℝ := by
  let φ := frobeniusEquivEuclidean ι
  have horth : ⟪φ C - φ (projOptUnscaled C M u), φ P⟫_ℝ = 0 := by
    rw [show φ (projOptUnscaled C M u) = ((c2c3c4Subspace M u).map φ.toLinearMap).starProjection
      (φ C) by rw [projOptUnscaled_def]; exact φ.apply_symm_apply _]
    exact Submodule.inner_left_of_mem_orthogonal (Submodule.mem_map_of_mem hP)
      (Submodule.sub_starProjection_mem_orthogonal (φ C))
  rw [inner_sub_left, frobeniusEquivEuclidean_inner, frobeniusEquivEuclidean_inner] at horth
  linarith
/-- Characterization of `projOptUnscaled`: `W ∈ V` and `C - W ⊥ V` imply `W = projOptUnscaled`. -/
theorem eq_projOptUnscaled_of_mem_of_inner_eq_zero {C M W : Matrix ι ι ℝ} {u : ι → ℝ}
    (hW : W ∈ c2c3c4Subspace M u) (horth : ∀ P ∈ c2c3c4Subspace M u, ⟪C - W, P⟫_ℝ = 0) :
    W = projOptUnscaled C M u := by
  let φ := frobeniusEquivEuclidean ι
  have hstar : ((c2c3c4Subspace M u).map φ.toLinearMap).starProjection (φ C) = φ W := by
    refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero (Submodule.mem_map_of_mem hW) ?_
    rintro _ ⟨P, hP, rfl⟩; change ⟪φ C - φ W, φ P⟫_ℝ = 0
    rw [← map_sub, frobeniusEquivEuclidean_inner]; exact horth P hP
  rw [projOptUnscaled_def, hstar, φ.symm_apply_apply]
/-- Entrywise form of the orthogonal projection identity on `c2c3c4Subspace M u`. -/
theorem sum_mul_eq_sum_projOptUnscaled_mul (C M : Matrix ι ι ℝ) (u : ι → ℝ)
    {P : Matrix ι ι ℝ} (hP : P ∈ c2c3c4Subspace M u) :
    ∑ i : ι, ∑ j : ι, C i j * P i j =
      ∑ i : ι, ∑ j : ι, projOptUnscaled C M u i j * P i j := by
  rw [← Matrix.frobenius_real_inner_eq_sum_mul, ← Matrix.frobenius_real_inner_eq_sum_mul]
  exact frobenius_inner_eq_projOptUnscaled C M u hP
/-- Unique global maximization theorem for the orthogonal projection method over `(C1)`–`(C4)`. -/
theorem projOptPert_is_unique_global_maximizer (C M : Matrix ι ι ℝ) (u : ι → ℝ)
    (hW : projOptUnscaled C M u ≠ 0) :
    let W := projOptUnscaled C M u; let Pstar := projOptPert C M u
    IsFeasibleEPPert M Pstar u ∧ ∑ i : ι, ∑ j : ι, C i j * Pstar i j = ‖W‖ ∧
      ∀ P : Matrix ι ι ℝ, IsFeasibleEPPert M P u →
        ∑ i : ι, ∑ j : ι, C i j * P i j ≤ ∑ i : ι, ∑ j : ι, C i j * Pstar i j ∧
          (∑ i : ι, ∑ j : ι, C i j * P i j = ∑ i : ι, ∑ j : ι, C i j * Pstar i j ↔
            P = Pstar) := by
  intro W Pstar
  have hW_pos : 0 < ‖W‖ := norm_pos_iff.mpr hW
  have hPstar_mem : Pstar ∈ c2c3c4Subspace M u :=
    Submodule.smul_mem _ _ (projOptUnscaled_mem C M u)
  have hPstar_norm : ‖Pstar‖ = 1 := by
    dsimp [Pstar, W]; rw [projOptPert_def, norm_smul, Real.norm_eq_abs, abs_inv,
      abs_of_pos hW_pos, inv_mul_cancel₀ hW_pos.ne']
  have hPstar_feas : IsFeasibleEPPert M Pstar u :=
    (isFeasibleEPPert_iff_c1_mem_c2c3c4Subspace M Pstar u).mpr
      ⟨(satisfiesC1_iff_frobenius_norm_eq_one Pstar).mpr hPstar_norm, hPstar_mem⟩
  have hW_smul : W = ‖W‖ • Pstar := by
    dsimp [Pstar, W]; rw [projOptPert_def, smul_smul, mul_inv_cancel₀ hW_pos.ne', one_smul]
  have hval_star : ∑ i : ι, ∑ j : ι, C i j * Pstar i j = ‖W‖ := by
    rw [sum_mul_eq_sum_projOptUnscaled_mul C M u hPstar_mem,
      ← Matrix.frobenius_real_inner_eq_sum_mul]
    calc ⟪W, Pstar⟫_ℝ = ⟪‖W‖ • Pstar, Pstar⟫_ℝ := by rw [← hW_smul]
      _ = ‖W‖ * ⟪Pstar, Pstar⟫_ℝ := by rw [Matrix.frobenius_inner_smul_left, conj_trivial]
      _ = ‖W‖ := by rw [real_inner_self_eq_norm_sq, hPstar_norm, one_pow, mul_one]
  refine ⟨hPstar_feas, hval_star, fun P hP => ?_⟩
  obtain ⟨hPC1, hPmem⟩ := (isFeasibleEPPert_iff_c1_mem_c2c3c4Subspace M P u).mp hP
  have hP_norm : ‖P‖ = 1 := (satisfiesC1_iff_frobenius_norm_eq_one P).mp hPC1
  have hval_P : ∑ i : ι, ∑ j : ι, C i j * P i j = ‖W‖ * ⟪Pstar, P⟫_ℝ := by
    rw [sum_mul_eq_sum_projOptUnscaled_mul C M u hPmem, ← Matrix.frobenius_real_inner_eq_sum_mul]
    calc ⟪W, P⟫_ℝ = ⟪‖W‖ • Pstar, P⟫_ℝ := by rw [← hW_smul]
      _ = ‖W‖ * ⟪Pstar, P⟫_ℝ := by rw [Matrix.frobenius_inner_smul_left, conj_trivial]
  have hcs : ⟪Pstar, P⟫_ℝ ≤ 1 :=
    (real_inner_le_norm Pstar P).trans_eq (by rw [hPstar_norm, hP_norm, mul_one])
  refine ⟨by rw [hval_star, hval_P]; nlinarith, ?_⟩; rw [hval_star, hval_P]
  refine ⟨fun heq => ?_, by rintro rfl; rw [real_inner_self_eq_norm_sq, hPstar_norm]; ring⟩
  have hinner1 : ⟪Pstar, P⟫_ℝ = 1 := by nlinarith
  have hdiff_sq : ‖P - Pstar‖ ^ 2 = 0 := by
    rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right,
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, real_inner_comm Pstar P,
      hP_norm, hPstar_norm, hinner1]; ring
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hdiff_sq))
/-- Unique global minimization theorem for the orthogonal projection method over `(C1)`–`(C4)`. -/
theorem neg_projOptPert_is_unique_global_minimizer (C M : Matrix ι ι ℝ) (u : ι → ℝ)
    (hW : projOptUnscaled C M u ≠ 0) :
    let W := projOptUnscaled C M u; let Pstar := -projOptPert C M u
    IsFeasibleEPPert M Pstar u ∧ ∑ i : ι, ∑ j : ι, C i j * Pstar i j = -‖W‖ ∧
      ∀ P : Matrix ι ι ℝ, IsFeasibleEPPert M P u →
        ∑ i : ι, ∑ j : ι, C i j * Pstar i j ≤ ∑ i : ι, ∑ j : ι, C i j * P i j ∧
          (∑ i : ι, ∑ j : ι, C i j * P i j = ∑ i : ι, ∑ j : ι, C i j * Pstar i j ↔
            P = Pstar) := by
  intro W Pstar
  have hneg_W : projOptUnscaled (-C) M u = -W := by
    rw [projOptUnscaled_def, map_neg, map_neg, map_neg, ← projOptUnscaled_def]
  have hneg_P : projOptPert (-C) M u = Pstar := by
    dsimp [Pstar]; rw [projOptPert_def, projOptPert_def, hneg_W, norm_neg, smul_neg]
  obtain ⟨hfeas, hval, hopt⟩ :=
    projOptPert_is_unique_global_maximizer (-C) M u (hneg_W ▸ neg_ne_zero.mpr hW)
  rw [hneg_P] at hfeas hval hopt; rw [hneg_W, norm_neg] at hval
  simp only [Matrix.neg_apply, neg_mul, Finset.sum_neg_distrib] at hval
  refine ⟨hfeas, by linarith, fun P hP => ?_⟩
  obtain ⟨hle, heq⟩ := hopt P hP
  simp only [Matrix.neg_apply, neg_mul, Finset.sum_neg_distrib] at hle heq
  exact ⟨by linarith, ⟨fun h => heq.mp (by linarith), fun h => by subst h; rfl⟩⟩
/-- Rank-one SVD specialization: maximizing `|⟪C, P⟫_ℝ|` over `(C1)`–`(C4)` via
`svd_constrained_optimal` yields top singular value `‖projOptUnscaled C M u‖`. -/
theorem svd_linear_functional_eq_projOptUnscaled [DecidableEq ι] [Nonempty ι]
    (C M : Matrix ι ι ℝ) (u : ι → ℝ) (hdim : 0 < Module.finrank ℝ (c2c3c4Subspace M u)) :
    let i₀ : ι := Classical.arbitrary ι
    let A : Matrix ι (ι × ι) ℝ := Matrix.of fun i p => if i = i₀ then C.vec p else 0
    ∃ B : Matrix (ι × ι) (Fin (Module.finrank ℝ (c2c3c4Subspace M u))) ℝ,
      B.IsOrthonormalCols ∧ (∀ P : Matrix ι ι ℝ, P ∈ c2c3c4Subspace M u ↔ ∃ z, P.vec = B *ᵥ z) ∧
      (A * B).singularValue 0 = ‖projOptUnscaled C M u‖ ∧ ∃ P_opt : Matrix ι ι ℝ,
        IsFeasibleEPPert M P_opt u ∧
        |∑ i : ι, ∑ j : ι, C i j * P_opt i j| = ‖projOptUnscaled C M u‖ ∧
        ∀ P : Matrix ι ι ℝ, IsFeasibleEPPert M P u →
          |∑ i : ι, ∑ j : ι, C i j * P i j| ≤ ‖projOptUnscaled C M u‖ := by
  intro i₀ A
  have _ : Nonempty (Fin (Module.finrank ℝ (c2c3c4Subspace M u))) := Fin.pos_iff_nonempty.mp hdim
  obtain ⟨B, hB, hspan⟩ := exists_orthonormalCols_basis_of_submodule (c2c3c4Subspace M u)
  obtain ⟨hC1_opt, hmem_opt, hatt, hbound⟩ := svd_constrained_optimal A hB
  set P_opt := svdConstrainedTopPerturbation A B
  have hnorm_A : ∀ P : Matrix ι ι ℝ,
      ‖WithLp.toLp 2 (A *ᵥ P.vec)‖ = |∑ i : ι, ∑ j : ι, C i j * P i j| := fun P => by
    have hmul : ∀ i : ι, (A *ᵥ P.vec) i =
        if i = i₀ then ∑ a : ι, ∑ b : ι, C a b * P a b else 0 := fun i => by
      simp only [Matrix.mulVec, dotProduct, A, Matrix.of_apply]
      by_cases hi : i = i₀
      · subst hi; simp only [↓reduceIte, Fintype.sum_prod_type]; rw [Finset.sum_comm]; rfl
      · simp [hi]
    rw [EuclideanSpace.norm_eq, show ∑ i : ι,
        ‖(WithLp.toLp 2 (A *ᵥ P.vec) : EuclideanSpace ℝ ι) i‖ ^ 2 =
        (∑ a : ι, ∑ b : ι, C a b * P a b) ^ 2 by simp only [Real.norm_eq_abs, sq_abs, hmul]; simp,
      Real.sqrt_sq_eq_abs]
  have hP_opt_feas : IsFeasibleEPPert M P_opt u :=
    (isFeasibleEPPert_iff_c1_mem_c2c3c4Subspace M P_opt u).mpr
      ⟨hC1_opt, (hspan P_opt).mpr hmem_opt⟩
  have hupper : ∀ P : Matrix ι ι ℝ, IsFeasibleEPPert M P u →
      |∑ i : ι, ∑ j : ι, C i j * P i j| ≤ ‖projOptUnscaled C M u‖ := fun P hP => by
    obtain ⟨hPC1, hPmem⟩ := (isFeasibleEPPert_iff_c1_mem_c2c3c4Subspace M P u).mp hP
    rw [sum_mul_eq_sum_projOptUnscaled_mul C M u hPmem, ← Matrix.frobenius_real_inner_eq_sum_mul]
    calc |⟪projOptUnscaled C M u, P⟫_ℝ| ≤ ‖projOptUnscaled C M u‖ * ‖P‖ :=
          abs_real_inner_le_norm _ _
      _ = ‖projOptUnscaled C M u‖ := by
          rw [(satisfiesC1_iff_frobenius_norm_eq_one P).mp hPC1, mul_one]
  have hsing_eq : (A * B).singularValue 0 = ‖projOptUnscaled C M u‖ := by
    apply le_antisymm
    · rw [← hatt, hnorm_A P_opt]; exact hupper P_opt hP_opt_feas
    · by_cases hW0 : projOptUnscaled C M u = 0
      · rw [hW0, norm_zero, ← hatt]; exact norm_nonneg _
      · obtain ⟨hfeas', hval', _⟩ := projOptPert_is_unique_global_maximizer C M u hW0
        obtain ⟨hC1', hmem'⟩ := (isFeasibleEPPert_iff_c1_mem_c2c3c4Subspace M _ u).mp hfeas'
        have hb := hbound (projOptPert C M u) hC1' ((hspan _).mp hmem')
        rwa [hnorm_A, hval', abs_of_nonneg (norm_nonneg _)] at hb
  exact ⟨B, hB, hspan, hsing_eq, P_opt, hP_opt_feas, by rw [← hnorm_A P_opt, hatt, hsing_eq],
    hupper⟩
/-- Exact algebraic equivalence between the Lagrange multiplier method and orthogonal projection:
for `0 ≤ M` and `L *ᵥ q = α`, `lagrangeUnscaled C M u q = projOptUnscaled C M u`. -/
theorem lagrangeUnscaled_eq_projOptUnscaled {C M : Matrix ι ι ℝ} {u q : ι → ℝ}
    (hM : ∀ i j : ι, 0 ≤ M i j) (hq : lagrangeSystemMatrix M u *ᵥ q = alphaVec C M u) :
    lagrangeUnscaled C M u q = projOptUnscaled C M u := by
  have hW_mem : lagrangeUnscaled C M u q ∈ c2c3c4Subspace M u := by
    refine ⟨?_, ?_, ?_⟩
    · rw [satisfiesC2_iff]
      exact one_vecMul_eq_zero_of_colSum_eq_zero (sum_col_lagrangeUnscaled C M u q)
    · rw [satisfiesC3_iff]; intro i j hm; simp [hm]
    · rw [satisfiesC4_iff, lagrangeUnscaled_mulVec_eq, hq, sub_self]
  have hW_orth : ∀ P ∈ c2c3c4Subspace M u, ⟪C - lagrangeUnscaled C M u q, P⟫_ℝ = 0 :=
    fun P hP => by
    rw [inner_sub_left, Matrix.frobenius_real_inner_eq_sum_mul,
      Matrix.frobenius_real_inner_eq_sum_mul,
      sum_mul_eq_sum_lagrangeUnscaled_mul q hM ((satisfiesC2_iff_colSum_eq_zero P).mp hP.1)
        ((satisfiesC3_iff M P).mp hP.2.1) ((satisfiesC4_iff P u).mp hP.2.2), sub_self]
  exact eq_projOptUnscaled_of_mem_of_inner_eq_zero hW_mem hW_orth
/-- Exact equivalence for normalized maximizers and minimizers: for `W ≠ 0`, the Lagrange
maximizer (`ν = ‖W‖ / 2`) equals `projOptPert C M u` and the minimizer equals `-projOptPert`. -/
theorem lagrangePert_eq_projOptPert {C M : Matrix ι ι ℝ} {u q : ι → ℝ}
    (hM : ∀ i j : ι, 0 ≤ M i j) (hq : lagrangeSystemMatrix M u *ᵥ q = alphaVec C M u)
    (hW : lagrangeUnscaled C M u q ≠ 0) :
    let W := lagrangeUnscaled C M u q
    lagrangePert C M u q (‖W‖ / 2) = projOptPert C M u ∧
      lagrangePert C M u q (-‖W‖ / 2) = -projOptPert C M u := by
  intro W; have heq : W = projOptUnscaled C M u := lagrangeUnscaled_eq_projOptUnscaled hM hq
  have hW_ne : ‖W‖ ≠ 0 := norm_ne_zero_iff.mpr hW
  exact ⟨by rw [lagrangePert_def, projOptPert_def, ← heq]; congr 1; field_simp [hW_ne],
    by rw [lagrangePert_def, projOptPert_def, ← heq, ← neg_smul]; congr 1; field_simp [hW_ne]⟩
/-- Unconditional existence of a Lagrange multiplier `q` matching `projOptUnscaled C M u`. -/
theorem exists_lagrange_eq_projOptUnscaled {C M : Matrix ι ι ℝ} (hM : ∀ i j : ι, 0 ≤ M i j)
    (u : ι → ℝ) : ∃ q : ι → ℝ, lagrangeSystemMatrix M u *ᵥ q = alphaVec C M u ∧
      lagrangeUnscaled C M u q = projOptUnscaled C M u := by
  obtain ⟨q, hq⟩ := exists_solution_lagrangeSystemMatrix C M u
  exact ⟨q, hq, lagrangeUnscaled_eq_projOptUnscaled hM hq⟩
end OrthogonalProjectionAndMethodEquivalence

/-! ### 6. Concrete `Fin 2` and `Fin 3` witnesses -/
section Witnesses
/-- Concrete `Fin 2` witness verifying `colMajorEquiv`, `commutationMatrix`, `c2FinMat`, and
`c4FinMat` on a non-symmetric matrix. -/
theorem finTwoColMajorWitness :
    let P : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 2], ![3, 4]]
    let u : Fin 2 → ℝ := ![1 / 2, 1 / 2]
    colMajorVec P = ![1, 3, 2, 4] ∧ commutationMatrix 2 *ᵥ colMajorVec P = ![1, 2, 3, 4] ∧
      c2FinMat 2 *ᵥ colMajorVec P = ![4, 6] ∧ c4FinMat u *ᵥ colMajorVec P = ![3 / 2, 7 / 2] := by
  intro P u; refine ⟨?_, ?_, ?_, ?_⟩
  · ext k; fin_cases k <;> norm_num [P, colMajorVec_apply, colMajorEquiv_symm_apply]
  · rw [commutationMatrix_mulVec]
    ext k; fin_cases k <;> norm_num [P, colMajorVec_apply, colMajorEquiv_symm_apply]
  · rw [c2FinMat_mulVec_colMajorVec]
    ext j; fin_cases j <;> norm_num [P, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
  · rw [c4FinMat_mulVec_colMajorVec]
    ext i; fin_cases i <;> norm_num [P, u, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
/-- Concrete `Fin 3` witness on `finThreeBiasedCycle` and `finThreeUnifDist`: `dim V = 4 ≥ 3`,
`3 + 1 ≤ #I`, and the Lagrange minimizer coincides identically with `-projOptPert`. -/
theorem finThreeMethodEquivalenceWitness :
    let C := epCost finThreeBiasedCycle finThreeUnifDist
    Module.finrank ℝ (c2c4Subspace finThreeUnifDist) = 4 ∧
      3 ^ 2 - 2 * 3 ≤ Module.finrank ℝ (c2c4Subspace finThreeUnifDist) ∧
      3 + 1 ≤ Fintype.card (SupportIdx finThreeBiasedCycle) ∧
      projOptUnscaled C finThreeBiasedCycle finThreeUnifDist ≠ 0 ∧
      ∃ q : Fin 3 → ℝ,
        lagrangeSystemMatrix finThreeBiasedCycle finThreeUnifDist *ᵥ q =
          alphaVec C finThreeBiasedCycle finThreeUnifDist ∧
        lagrangeUnscaled C finThreeBiasedCycle finThreeUnifDist q =
          projOptUnscaled C finThreeBiasedCycle finThreeUnifDist ∧
        lagrangePert C finThreeBiasedCycle finThreeUnifDist q
            (-‖projOptUnscaled C finThreeBiasedCycle finThreeUnifDist‖ / 2) =
          -projOptPert C finThreeBiasedCycle finThreeUnifDist := by
  intro C
  obtain ⟨hcol, hprim, _, _, hposU, _, _, _, q', ν', hν', hfeas', _, _⟩ :=
    finThreeIrreversibleWitness
  have hM_nn : ∀ i j : Fin 3, 0 ≤ finThreeBiasedCycle i j :=
    fun _ _ => Matrix.nonneg_of_mem_colStochastic hcol
  have hdim : Module.finrank ℝ (c2c4Subspace finThreeUnifDist) = 4 := by
    simpa using finrank_c2c4Subspace_eq_sq_sub_one ⟨(0 : Fin 3), (hposU 0).ne'⟩
  have hcard : 3 + 1 ≤ Fintype.card (SupportIdx finThreeBiasedCycle) := by
    simpa using card_add_one_le_card_supportIdx_of_isPrimitive hcol hprim (by decide)
  obtain ⟨hC1', _, _, hC4'⟩ := (isFeasibleEPPert_iff _ _ _).mp hfeas'
  have hq' :=
    (lagrangePert_mulVec_eq_zero_iff C finThreeBiasedCycle finThreeUnifDist q' hν'.ne).mp hC4'
  have heq' := lagrangeUnscaled_eq_projOptUnscaled hM_nn hq'
  have hW_ne : lagrangeUnscaled C finThreeBiasedCycle finThreeUnifDist q' ≠ 0 := fun h0 => by
    rw [show lagrangePert C finThreeBiasedCycle finThreeUnifDist q' ν' = 0 by
      rw [lagrangePert_def, h0, smul_zero]] at hC1'
    norm_num at hC1'
  have hpert := (lagrangePert_eq_projOptPert hM_nn hq' hW_ne).2; rw [heq'] at hpert
  exact ⟨hdim, by omega, hcard, heq' ▸ hW_ne, q', hq', heq', hpert⟩
end Witnesses

end Papers.arxiv_2507_14040
