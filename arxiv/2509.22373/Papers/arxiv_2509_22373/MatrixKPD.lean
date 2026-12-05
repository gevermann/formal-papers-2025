module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daizhan Cheng, "Universal Solution to
   Kronecker Product Decomposition", arXiv:2509.22373, https://arxiv.org/abs/2509.22373.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_22373.Preliminaries
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Kronecker Product Decomposition of Matrices

Formalization of Section 5 of Daizhan Cheng, *Universal Solution to Kronecker Product
Decomposition* (`arXiv:2509.22373v1`), covering:

1. **Matrix KPD definitions**: multi-factor matrix Kronecker product decomposability
   `IsMatrixKPD` and two-factor paired matrix KPD `IsPairedMatrixKPD`, together with their
   equivalence at order `d = 2` (`isMatrixKPD_fin_two_iff_paired`).
2. **Column-stacking form and column shuffle matrix**: column-major matrix vectorization
   `colStackForm` (`V_c(A)`), the orthogonal permutation matrix
   `matrixColShufflePsi` (`Ψ = I_n ⊗ W_{[m,q]} ⊗ I_p`), orthogonality (`Ψ * Ψᵀ = 1` and
   `Ψᵀ * Ψ = 1`), and the column-stacking Kronecker laws `colStackForm_kroneckerReindex` and
   `transpose_mulVec_colStackForm_kroneckerReindex`.
3. **Exact paired matrix KPD theorem and MDA recovery**: equivalence between paired matrix KPD
   and hypervector decomposability of `Ψᵀ *ᵥ V_c(N)` (`isPairedMatrixKPD_iff_vecDecomp`), bridge
   to `Matrix.isMatrixKroneckerDecomposable_iff_shuffled_vec`, constructive MDA recovery over a
   field (`isPairedMatrixKPD_iff_mda`), uniqueness of monic paired factorization, and isometric
   squared-error preservation for approximate matrix KPD.
4. **Multi-fold reduction**: recursive head splitting
   `iteratedLexKronecker_succ_eq_kroneckerReindex` and `isMatrixKPD_succ_iff` reducing
   `(d + 1)`-fold matrix KPD step-by-step to paired two-fold decompositions.
5. **Worked `4 × 6` exact, approximate, and finite-sum matrix KPD examples**: exact paired KPD
   via MDA on `exMat23`, perturbed approximate least-squares optimization on `exMat27` with exact
   7-variable error `err27` and partial derivatives `grad27`, and finite-sum residual telescoping.

## Main declarations

* Definitions (`dkd.2.1`): `IsMatrixKPD`, `IsPairedMatrixKPD`,
  `iteratedLexKronecker_fin_two_eq_kroneckerReindex`, `isMatrixKPD_fin_two_iff_paired`.
* Column stacking & `Ψ` (`kd.2.101`–`kd.2.3`): `colStackForm`, `colShuffleEquiv`,
  `matrixColShufflePsi`, `matrixColShufflePsi_mul_transpose`, `transpose_mul_matrixColShufflePsi`,
  `colStackForm_kroneckerReindex`, `transpose_mulVec_colStackForm_kroneckerReindex`.
* Exact KPD & MDA (`tkd.2.2`): `colShuffleVec`, `isPairedMatrixKPD_iff_vecDecomp`,
  `isPairedMatrixKPD_iff_shuffled_vec`, `isHypervector_colShuffle_iff_shuffled_vec`,
  `mdaMatrixLeft`, `mdaMatrixRight`, `isPairedMatrixKPD_iff_mda`,
  `existsUnique_monic_pairedMatrixKPD`, `colStackForm_sub_kroneckerReindex_dotProduct`.
* Multi-fold reduction (`rkd.2.3 (i)`): `iteratedLexKronecker_succ_eq_kroneckerReindex`,
  `isMatrixKPD_succ_iff`.
* Examples & finite-sum telescoping (`ekd.2.3`, `ekd.2.7`, `rkd.2.8`): `exMat23`, `fin_prod_46`,
  `example_matrix_kpd_exact`, `exMat27`, `exVec27`, `err27`, `grad27`, `err27_eq_dotProduct`,
  `hasDerivAt_err27`, `example_matrix_kpd_approx`, `matrixFiniteSum_telescope`.

## Source correspondence

Corresponds to `kronpd-v1.tex`, Section 5 (`arXiv:2509.22373v1`):
* `\label{dkd.2.1}`, `\label{kd.2.1}`: `IsMatrixKPD`, `IsPairedMatrixKPD`,
  `isMatrixKPD_fin_two_iff_paired`.
* `\label{kd.2.101}`, `\label{kd.2.3}`: `colStackForm`,
  `matrixColShufflePsi`, `matrixColShufflePsi_mul_transpose`,
  `transpose_mul_matrixColShufflePsi`, `colStackForm_kroneckerReindex`,
  `transpose_mulVec_colStackForm_kroneckerReindex`.
* `\label{tkd.2.2}`: `isPairedMatrixKPD_iff_vecDecomp`, `isPairedMatrixKPD_iff_shuffled_vec`,
  `isPairedMatrixKPD_iff_mda`, `existsUnique_monic_pairedMatrixKPD`.
* `\label{ekd.2.3}`: `exMat23`, `example_matrix_kpd_exact`.
* `\label{rkd.2.3}` (i): `iteratedLexKronecker_succ_eq_kroneckerReindex`, `isMatrixKPD_succ_iff`.
* `\label{ekd.2.7}`: `exMat27`, `exVec27`, `err27`, `grad27`, `err27_eq_dotProduct`,
  `hasDerivAt_err27`, `example_matrix_kpd_approx`.
* `\label{rkd.2.8}`: `colStackForm_sub_kroneckerReindex_dotProduct`, `matrixFiniteSum_telescope`.

## Formalization Notes

* In `\label{ekd.2.3}`, the printed permutation string `\d_{24}[1,2,7,8,3,4,9,10,...]` matches
  `\Psi^{\mathrm{T}} = I_2 \otimes W_{[3,2]} \otimes I_2` rather than
  `\Psi = I_2 \otimes W_{[2,3]} \otimes I_2`; the subsequent vector `V := \Psi^{\mathrm{T}} V(A)`
  uses the true `\Psi^{\mathrm{T}}`.
* In `\label{ekd.2.7}`, the printed `e(V(A)) = 7` refers to `e(\Psi^{\mathrm{T}} V_c(A)) = 7`
  (`0`-based `6`), whereas `V_c(A)` itself has `0`-based head index `2` (`1`-based `3`). Also, the
  printed `x₁ = (0, 1, -1, -1)^T` gives squared error `9/2`, whereas the true MDA factor
  `(0, 1, 1/2, 1/2)^T` reproduces the reported initial squared error `E₀ = 45/4 = 11.25`.
-/

public section

namespace Papers.arxiv_2509_22373

open Matrix

/-! ### 1. Matrix Kronecker Product Decomposability -/

section MatrixKPDDefs

/-- Matrix Kronecker product decomposability for shape profiles `m, n : Fin d → ℕ`: `N` factors
as an iterated row-major Kronecker product `Matrix.iteratedLexKronecker B`. -/
def IsMatrixKPD {d : ℕ} {R : Type*} [CommSemiring R] (m n : Fin d → ℕ)
    (N : Matrix (Fin (∏ s, m s)) (Fin (∏ s, n s)) R) : Prop :=
  Matrix.IsMatrixKroneckerDecomposable N

/-- Definitional expansion of `IsMatrixKPD`. -/
theorem isMatrixKPD_def {d : ℕ} {R : Type*} [CommSemiring R] (m n : Fin d → ℕ)
    (N : Matrix (Fin (∏ s, m s)) (Fin (∏ s, n s)) R) :
    IsMatrixKPD m n N = Matrix.IsMatrixKroneckerDecomposable N := by rfl

/-- Characterization of `IsMatrixKPD` as existence of a factor family `B`. -/
@[simp, grind =] theorem isMatrixKPD_iff {d : ℕ} {R : Type*} [CommSemiring R] {m n : Fin d → ℕ}
    {N : Matrix (Fin (∏ s, m s)) (Fin (∏ s, n s)) R} :
    IsMatrixKPD m n N ↔
      ∃ B : (s : Fin d) → Matrix (Fin (m s)) (Fin (n s)) R,
        N = Matrix.iteratedLexKronecker B :=
  Matrix.isMatrixKroneckerDecomposable_iff

/-- Two-factor paired matrix Kronecker product decomposability with respect to dimensions
`(m × n, p × q)`: `N` factors as `Matrix.kroneckerReindex A B`. -/
def IsPairedMatrixKPD {R : Type*} [Mul R] (m n p q : ℕ)
    (N : Matrix (Fin (m * p)) (Fin (n * q)) R) : Prop :=
  ∃ (A : Matrix (Fin m) (Fin n) R) (B : Matrix (Fin p) (Fin q) R),
    N = Matrix.kroneckerReindex A B

/-- Definitional expansion of `IsPairedMatrixKPD`. -/
theorem isPairedMatrixKPD_def {R : Type*} [Mul R] (m n p q : ℕ)
    (N : Matrix (Fin (m * p)) (Fin (n * q)) R) :
    IsPairedMatrixKPD m n p q N =
      ∃ (A : Matrix (Fin m) (Fin n) R) (B : Matrix (Fin p) (Fin q) R),
        N = Matrix.kroneckerReindex A B := by rfl

/-- Characterization of `IsPairedMatrixKPD` as existence of `A` and `B`. -/
@[simp, grind =] theorem isPairedMatrixKPD_iff {R : Type*} [Mul R] {m n p q : ℕ}
    {N : Matrix (Fin (m * p)) (Fin (n * q)) R} :
    IsPairedMatrixKPD m n p q N ↔
      ∃ (A : Matrix (Fin m) (Fin n) R) (B : Matrix (Fin p) (Fin q) R),
        N = Matrix.kroneckerReindex A B := by rfl

/-- Two-factor specialization of `Matrix.iteratedLexKronecker` matches `Matrix.kroneckerReindex`
up to `Fin.prod_univ_two`. -/
theorem iteratedLexKronecker_fin_two_eq_kroneckerReindex {R : Type*} [CommSemiring R]
    {m n p q : ℕ}
    (B : (s : Fin 2) → Matrix (Fin (![m, p] s)) (Fin (![n, q] s)) R) :
    Matrix.reindex (finCongr (Fin.prod_univ_two ![m, p]))
        (finCongr (Fin.prod_univ_two ![n, q])) (Matrix.iteratedLexKronecker B) =
      Matrix.kroneckerReindex (B 0) (B 1) := by
  ext i j
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.iteratedLexKronecker_fin_two,
    Matrix.kroneckerReindex_eq_submatrix_kronecker, Equiv.apply_symm_apply]

/-- Equivalence between two-factor `IsMatrixKPD` and `IsPairedMatrixKPD`. -/
theorem isMatrixKPD_fin_two_iff_paired {R : Type*} [CommSemiring R] {m n p q : ℕ}
    (N : Matrix (Fin (m * p)) (Fin (n * q)) R) :
    IsMatrixKPD ![m, p] ![n, q]
        (Matrix.reindex (finCongr (Fin.prod_univ_two ![m, p]).symm)
          (finCongr (Fin.prod_univ_two ![n, q]).symm) N) ↔
      IsPairedMatrixKPD m n p q N := by
  rw [isMatrixKPD_iff, isPairedMatrixKPD_iff]
  constructor
  · rintro ⟨B, hB⟩
    refine ⟨B 0, B 1, ?_⟩
    have h := iteratedLexKronecker_fin_two_eq_kroneckerReindex B
    rw [← hB] at h
    ext i j
    have hij := congrFun (congrFun h i) j
    exact hij
  · rintro ⟨A, B, rfl⟩
    let F : (s : Fin 2) → Matrix (Fin (![m, p] s)) (Fin (![n, q] s)) R
      | 0 => A
      | 1 => B
    refine ⟨F, ?_⟩
    have hF : Matrix.reindex (finCongr (Fin.prod_univ_two ![m, p]))
        (finCongr (Fin.prod_univ_two ![n, q])) (Matrix.iteratedLexKronecker F) =
        Matrix.kroneckerReindex A B :=
      iteratedLexKronecker_fin_two_eq_kroneckerReindex F
    rw [← hF]
    ext i j
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, finCongr_symm, finCongr_apply,
      Fin.cast_cast, Fin.cast_refl]
    rfl

end MatrixKPDDefs

/-! ### 2. Column-Stacking Form and Shuffle Matrix `Ψ` -/

section ColStackAndPsi

/-- Column-stacking vectorization `V_c(A)` of an `m × n` matrix `A`, concatenating columns
`Col_0(A), ..., Col_{n-1}(A)` into `Fin (n * m) → R`. -/
def colStackForm {m n : ℕ} {R : Type*} [Semiring R] (A : Matrix (Fin m) (Fin n) R) :
    Fin (n * m) → R :=
  Matrix.lexColMatrixEquiv m n R A

/-- Definitional expansion of `colStackForm`. -/
theorem colStackForm_def {m n : ℕ} {R : Type*} [Semiring R] (A : Matrix (Fin m) (Fin n) R) :
    colStackForm A = Matrix.lexColMatrixEquiv m n R A := by rfl

/-- Entrywise evaluation of `colStackForm`. -/
@[simp, grind =] theorem colStackForm_apply {m n : ℕ} {R : Type*} [Semiring R]
    (A : Matrix (Fin m) (Fin n) R) (k : Fin (n * m)) :
    colStackForm A k = A (finProdFinEquiv.symm k).2 (finProdFinEquiv.symm k).1 :=
  Matrix.lexColMatrixEquiv_apply m n A k

/-- Evaluation of `colStackForm A` at column-major index pair `(j, i)`. -/
@[grind =] theorem colStackForm_finProdFinEquiv {m n : ℕ} {R : Type*} [Semiring R]
    (A : Matrix (Fin m) (Fin n) R) (j : Fin n) (i : Fin m) :
    colStackForm A (finProdFinEquiv (j, i)) = A i j := by
  simp

/-- `colStackForm` is injective. -/
theorem colStackForm_injective {m n : ℕ} {R : Type*} [Semiring R] :
    Function.Injective (colStackForm (m := m) (n := n) (R := R)) :=
  (Matrix.lexColMatrixEquiv m n R).injective

/-- Linearity of `colStackForm` under subtraction. -/
theorem colStackForm_sub {m n : ℕ} {R : Type*} [Ring R]
    (A B : Matrix (Fin m) (Fin n) R) :
    colStackForm (A - B) = colStackForm A - colStackForm B :=
  (Matrix.lexColMatrixEquiv m n R).map_sub A B

/-- Linearity of `colStackForm` under scalar multiplication. -/
theorem colStackForm_smul {m n : ℕ} {R : Type*} [CommSemiring R] (c : R)
    (A : Matrix (Fin m) (Fin n) R) :
    colStackForm (c • A) = c • colStackForm A :=
  (Matrix.lexColMatrixEquiv m n R).map_smul c A

/-- Column-shuffle matrix `Ψ = I_n ⊗ W_{[m, q]} ⊗ I_p` mapping `V_c(A) ⊗ V_c(B)` to
`V_c(A ⊗ B)`. -/
def matrixColShufflePsi (m n p q : ℕ) (R : Type*) [Semiring R] :
    Matrix (Fin (n * q * m * p)) (Fin (n * m * q * p)) R :=
  Matrix.reindex
    (finCongr (congrArg (· * p) (Nat.mul_assoc n q m).symm))
    (finCongr (congrArg (· * p) (Nat.mul_assoc n m q).symm))
    (Matrix.kroneckerReindex
      (Matrix.kroneckerReindex (1 : Matrix (Fin n) (Fin n) R) (swapMatrix m q R))
      (1 : Matrix (Fin p) (Fin p) R))

/-- Definitional expansion of `matrixColShufflePsi`. -/
theorem matrixColShufflePsi_def (m n p q : ℕ) (R : Type*) [Semiring R] :
    matrixColShufflePsi m n p q R =
      Matrix.reindex
        (finCongr (congrArg (· * p) (Nat.mul_assoc n q m).symm))
        (finCongr (congrArg (· * p) (Nat.mul_assoc n m q).symm))
        (Matrix.kroneckerReindex
          (Matrix.kroneckerReindex (1 : Matrix (Fin n) (Fin n) R) (swapMatrix m q R))
          (1 : Matrix (Fin p) (Fin p) R)) := by rfl

private def row4Equiv (m n p q : ℕ) :
    Fin n × Fin q × Fin m × Fin p ≃ Fin (n * q * m * p) where
  toFun x := finProdFinEquiv (finProdFinEquiv (finProdFinEquiv (x.1, x.2.1), x.2.2.1), x.2.2.2)
  invFun k :=
    let a := finProdFinEquiv.symm k
    let b := finProdFinEquiv.symm a.1
    let c := finProdFinEquiv.symm b.1
    (c.1, c.2, b.2, a.2)
  left_inv x := by
    rcases x with ⟨j, s, i, r⟩
    dsimp only
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  right_inv k := by
    dsimp only
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply, Equiv.apply_symm_apply]

private def col4Equiv (m n p q : ℕ) :
    Fin n × Fin m × Fin q × Fin p ≃ Fin (n * m * q * p) where
  toFun x := finProdFinEquiv (finProdFinEquiv (finProdFinEquiv (x.1, x.2.1), x.2.2.1), x.2.2.2)
  invFun k :=
    let a := finProdFinEquiv.symm k
    let b := finProdFinEquiv.symm a.1
    let c := finProdFinEquiv.symm b.1
    (c.1, c.2, b.2, a.2)
  left_inv x := by
    rcases x with ⟨j, i, s, r⟩
    dsimp only
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  right_inv k := by
    dsimp only
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply, Equiv.apply_symm_apply]

/-- Underlying permutation bijection `Fin (n * q * m * p) ≃ Fin (n * m * q * p)` swapping the
middle `q` and `m` modes. -/
def colShuffleEquiv (m n p q : ℕ) : Fin (n * q * m * p) ≃ Fin (n * m * q * p) :=
  (row4Equiv m n p q).symm.trans
    ((Equiv.prodCongr (Equiv.refl (Fin n))
      { toFun := fun (s, i, r) ↦ (i, s, r)
        invFun := fun (i, s, r) ↦ (s, i, r)
        left_inv := fun ⟨_, _, _⟩ ↦ rfl
        right_inv := fun ⟨_, _, _⟩ ↦ rfl }).trans (col4Equiv m n p q))

private lemma colShuffleEquiv_row4 (m n p q : ℕ)
    (j : Fin n) (s : Fin q) (i : Fin m) (r : Fin p) :
    colShuffleEquiv m n p q (row4Equiv m n p q (j, s, i, r)) =
      col4Equiv m n p q (j, i, s, r) := by
  simp [colShuffleEquiv]

private lemma finCongr_row4_psi (m n p q : ℕ)
    (j : Fin n) (s : Fin q) (i : Fin m) (r : Fin p) :
    (finCongr (congrArg (· * p) (Nat.mul_assoc n q m).symm)).symm
        (row4Equiv m n p q (j, s, i, r)) =
      finProdFinEquiv (finProdFinEquiv (j, finProdFinEquiv (s, i)), r) := by
  ext
  simp only [finCongr_symm, finCongr_apply, Fin.val_cast, row4Equiv, Equiv.coe_fn_mk,
    finProdFinEquiv_apply_val]
  ring

private lemma finCongr_col4_psi (m n p q : ℕ)
    (j : Fin n) (i : Fin m) (s : Fin q) (r : Fin p) :
    (finCongr (congrArg (· * p) (Nat.mul_assoc n m q).symm)).symm
        (col4Equiv m n p q (j, i, s, r)) =
      finProdFinEquiv (finProdFinEquiv (j, finProdFinEquiv (i, s)), r) := by
  ext
  simp only [finCongr_symm, finCongr_apply, Fin.val_cast, col4Equiv, Equiv.coe_fn_mk,
    finProdFinEquiv_apply_val]
  ring

private lemma finCongr_row4_pair (m n p q : ℕ)
    (j : Fin n) (s : Fin q) (i : Fin m) (r : Fin p) :
    finCongr (Nat.mul_assoc (n * q) m p) (row4Equiv m n p q (j, s, i, r)) =
      finProdFinEquiv (finProdFinEquiv (j, s), finProdFinEquiv (i, r)) := by
  ext
  simp only [finCongr_apply, Fin.val_cast, row4Equiv, Equiv.coe_fn_mk, finProdFinEquiv_apply_val]
  ring

private lemma finCongr_col4_pair (m n p q : ℕ)
    (j : Fin n) (i : Fin m) (s : Fin q) (r : Fin p) :
    finCongr (Nat.mul_assoc (n * m) q p) (col4Equiv m n p q (j, i, s, r)) =
      finProdFinEquiv (finProdFinEquiv (j, i), finProdFinEquiv (s, r)) := by
  ext
  simp only [finCongr_apply, Fin.val_cast, col4Equiv, Equiv.coe_fn_mk, finProdFinEquiv_apply_val]
  ring

private lemma matrixColShufflePsi_apply_row4_col4 (m n p q : ℕ) (R : Type*) [Semiring R]
    (j j' : Fin n) (s s' : Fin q) (i i' : Fin m) (r r' : Fin p) :
    matrixColShufflePsi m n p q R (row4Equiv m n p q (j, s, i, r))
        (col4Equiv m n p q (j', i', s', r')) =
      if j = j' ∧ s = s' ∧ i = i' ∧ r = r' then 1 else 0 := by
  rw [matrixColShufflePsi_def, Matrix.reindex_apply, Matrix.submatrix_apply, finCongr_row4_psi,
    finCongr_col4_psi, Matrix.kroneckerReindex_apply_finProdFinEquiv,
    Matrix.kroneckerReindex_apply_finProdFinEquiv, Matrix.one_apply, Matrix.one_apply,
    swapMatrix_def, Matrix.stpSwapMatrix_apply_finProdFinEquiv]
  by_cases hj : j = j' <;> by_cases hs : s = s' <;>
    by_cases hi : i = i' <;> by_cases hr : r = r' <;>
    simp [hj, hs, hi, hr]

/-- Permutation characterization of `matrixColShufflePsi`. -/
@[simp, grind =] theorem matrixColShufflePsi_apply (m n p q : ℕ) (R : Type*) [Semiring R]
    (u : Fin (n * q * m * p)) (v : Fin (n * m * q * p)) :
    matrixColShufflePsi m n p q R u v = if colShuffleEquiv m n p q u = v then 1 else 0 := by
  obtain ⟨⟨j, s, i, r⟩, rfl⟩ := (row4Equiv m n p q).surjective u
  obtain ⟨⟨j', i', s', r'⟩, rfl⟩ := (col4Equiv m n p q).surjective v
  rw [matrixColShufflePsi_apply_row4_col4, colShuffleEquiv_row4]
  have hiff : col4Equiv m n p q (j, i, s, r) = col4Equiv m n p q (j', i', s', r') ↔
      j = j' ∧ s = s' ∧ i = i' ∧ r = r' := by
    rw [(col4Equiv m n p q).apply_eq_iff_eq]
    simp only [Prod.mk.injEq]
    tauto
  by_cases h : j = j' ∧ s = s' ∧ i = i' ∧ r = r'
  · exact (ite_eq_left_iff.mpr fun hne ↦ absurd h hne).trans
      (ite_eq_left_iff.mpr fun hne ↦ absurd (hiff.mpr h) hne).symm
  · exact (ite_eq_right_iff.mpr fun heq ↦ absurd heq h).trans
      (ite_eq_right_iff.mpr fun heq ↦ absurd (hiff.mp heq) h).symm

/-- Row orthogonality `Ψ * Ψᵀ = 1`. -/
@[simp, grind =] theorem matrixColShufflePsi_mul_transpose (m n p q : ℕ) (R : Type*) [Semiring R] :
    matrixColShufflePsi m n p q R * Matrix.transpose (matrixColShufflePsi m n p q R) = 1 := by
  ext u₁ u₂
  simp only [Matrix.mul_apply, Matrix.transpose_apply, matrixColShufflePsi_apply, Matrix.one_apply,
    ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  by_cases h : u₁ = u₂ <;> simp [h, eq_comm]

/-- Column orthogonality `Ψᵀ * Ψ = 1`. -/
@[simp, grind =] theorem transpose_mul_matrixColShufflePsi (m n p q : ℕ) (R : Type*) [Semiring R] :
    Matrix.transpose (matrixColShufflePsi m n p q R) * matrixColShufflePsi m n p q R = 1 := by
  ext v₁ v₂
  rw [Matrix.mul_apply, ← (colShuffleEquiv m n p q).symm.sum_comp]
  by_cases h : v₁ = v₂ <;> simp [Matrix.one_apply, h, eq_comm]

/-- Action of `Ψ` on a vector `v : Fin (n * m * q * p) → R`. -/
theorem matrixColShufflePsi_mulVec_apply {m n p q : ℕ} {R : Type*} [Semiring R]
    (v : Fin (n * m * q * p) → R) (u : Fin (n * q * m * p)) :
    (matrixColShufflePsi m n p q R *ᵥ v) u = v (colShuffleEquiv m n p q u) := by
  simp [Matrix.mulVec, dotProduct]

/-- Action of `Ψᵀ` on a vector `w : Fin (n * q * m * p) → R`. -/
theorem transpose_matrixColShufflePsi_mulVec_apply {m n p q : ℕ} {R : Type*} [Semiring R]
    (w : Fin (n * q * m * p) → R) (v : Fin (n * m * q * p)) :
    (Matrix.transpose (matrixColShufflePsi m n p q R) *ᵥ w) v =
      w ((colShuffleEquiv m n p q).symm v) := by
  rw [Matrix.mulVec, dotProduct, ← (colShuffleEquiv m n p q).symm.sum_comp]
  simp

/-- Column-stacking Kronecker product law `V_c(A ⊗ B) = Ψ *ᵥ (V_c(A) ⊗ V_c(B))`. -/
theorem colStackForm_kroneckerReindex {m n p q : ℕ} {R : Type*} [Semiring R]
    (A : Matrix (Fin m) (Fin n) R) (B : Matrix (Fin p) (Fin q) R) :
    colStackForm (Matrix.kroneckerReindex A B) =
      (matrixColShufflePsi m n p q R *ᵥ
        (Matrix.vecKronecker (colStackForm A) (colStackForm B) ∘
          finCongr (Nat.mul_assoc (n * m) q p))) ∘
        finCongr (Nat.mul_assoc (n * q) m p).symm := by
  ext k
  obtain ⟨u, rfl⟩ := (finCongr (Nat.mul_assoc (n * q) m p)).surjective k
  obtain ⟨⟨j, s, i, r⟩, rfl⟩ := (row4Equiv m n p q).surjective u
  have hcanc : finCongr (Nat.mul_assoc (n * q) m p).symm
      (finCongr (Nat.mul_assoc (n * q) m p) (row4Equiv m n p q (j, s, i, r))) =
      row4Equiv m n p q (j, s, i, r) := by simp
  rw [Function.comp_apply, hcanc, finCongr_row4_pair,
    matrixColShufflePsi_mulVec_apply, colShuffleEquiv_row4, Function.comp_apply,
    finCongr_col4_pair, colStackForm_finProdFinEquiv,
    Matrix.kroneckerReindex_apply_finProdFinEquiv, Matrix.vecKronecker_finProdFinEquiv,
    colStackForm_finProdFinEquiv, colStackForm_finProdFinEquiv]

/-- Transposed column-stacking Kronecker law `Ψᵀ *ᵥ V_c(A ⊗ B) = V_c(A) ⊗ V_c(B)`. -/
theorem transpose_mulVec_colStackForm_kroneckerReindex {m n p q : ℕ} {R : Type*} [Semiring R]
    (A : Matrix (Fin m) (Fin n) R) (B : Matrix (Fin p) (Fin q) R) :
    Matrix.transpose (matrixColShufflePsi m n p q R) *ᵥ
        (colStackForm (Matrix.kroneckerReindex A B) ∘
          finCongr (Nat.mul_assoc (n * q) m p)) =
      Matrix.vecKronecker (colStackForm A) (colStackForm B) ∘
        finCongr (Nat.mul_assoc (n * m) q p) := by
  rw [colStackForm_kroneckerReindex A B, Function.comp_assoc]
  have hid : (finCongr (Nat.mul_assoc (n * q) m p).symm ∘
      finCongr (Nat.mul_assoc (n * q) m p)) = id := by
    ext x
    simp
  rw [hid, Function.comp_id, Matrix.mulVec_mulVec, transpose_mul_matrixColShufflePsi,
    Matrix.one_mulVec]

end ColStackAndPsi

/-! ### 3. Exact Paired Matrix KPD Theorem and MDA Recovery -/

section ExactPairedKPD

private lemma iteratedSemiTensorVec_fin_two_comp_cast {R : Type*} [CommSemiring R]
    {a b : ℕ} {d : Fin 2 → ℕ} (ha : d 0 = a) (hb : d 1 = b)
    (x : (s : Fin 2) → Fin (d s) → R)
    (hprod : (∏ s : Fin 2, d s) = a * b) :
    Matrix.iteratedSemiTensorVec x =
      Matrix.vecKronecker (x 0 ∘ finCongr ha.symm) (x 1 ∘ finCongr hb.symm) ∘
        finCongr hprod := by
  ext k
  rw [Function.comp_apply, Matrix.iteratedSemiTensorVec_fin_two, Matrix.vecKronecker_apply,
    Matrix.vecKronecker_apply]
  have hidx : (finProdFinEquiv (m := d 0) (n := d 1)).symm (finCongr (Fin.prod_univ_two d) k) =
      (finCongr ha.symm (finProdFinEquiv (m := a) (n := b).symm (finCongr hprod k)).1,
       finCongr hb.symm (finProdFinEquiv (m := a) (n := b).symm (finCongr hprod k)).2) := by
    rw [Equiv.symm_apply_eq]
    ext
    simp only [finProdFinEquiv_apply_val, finCongr_apply, Fin.val_cast, hb]
    have hval : ((finProdFinEquiv (m := a) (n := b))
        ((finProdFinEquiv (m := a) (n := b)).symm (finCongr hprod k))).val =
        (finCongr hprod k).val :=
      congrArg Fin.val (Equiv.apply_symm_apply _ _)
    rw [finProdFinEquiv_apply_val, finCongr_apply, Fin.val_cast] at hval
    linarith
  rw [hidx]
  rfl

/-- Arithmetic dimension identity `∏ s, ![m * n, p * q] s = n * m * q * p`. -/
theorem psi_colShuffle_cast_eq {m n p q : ℕ} :
    (∏ s : Fin 2, (![m * n, p * q] : Fin 2 → ℕ) s) = n * m * q * p := by
  rw [Fin.prod_univ_two]
  dsimp
  ring

/-- Shuffled column-stacking vector `Ψᵀ *ᵥ V_c(N)` cast onto `Fin (∏ s, ![m * n, p * q] s)`. -/
def colShuffleVec {R : Type*} [Semiring R] (m n p q : ℕ)
    (N : Matrix (Fin (m * p)) (Fin (n * q)) R) :
    Fin (∏ s : Fin 2, (![m * n, p * q] : Fin 2 → ℕ) s) → R :=
  (Matrix.transpose (matrixColShufflePsi m n p q R) *ᵥ
    (colStackForm N ∘ finCongr (Nat.mul_assoc (n * q) m p))) ∘
    finCongr psi_colShuffle_cast_eq

/-- Definitional expansion of `colShuffleVec`. -/
theorem colShuffleVec_def {R : Type*} [Semiring R] (m n p q : ℕ)
    (N : Matrix (Fin (m * p)) (Fin (n * q)) R) :
    colShuffleVec m n p q N =
      (Matrix.transpose (matrixColShufflePsi m n p q R) *ᵥ
        (colStackForm N ∘ finCongr (Nat.mul_assoc (n * q) m p))) ∘
        finCongr psi_colShuffle_cast_eq := by rfl

/-- Entrywise evaluation of `colShuffleVec`. -/
@[simp, grind =] theorem colShuffleVec_apply {R : Type*} [Semiring R] (m n p q : ℕ)
    (N : Matrix (Fin (m * p)) (Fin (n * q)) R)
    (k : Fin (∏ s : Fin 2, (![m * n, p * q] : Fin 2 → ℕ) s)) :
    colShuffleVec m n p q N k =
      (Matrix.transpose (matrixColShufflePsi m n p q R) *ᵥ
        (colStackForm N ∘ finCongr (Nat.mul_assoc (n * q) m p)))
        (finCongr psi_colShuffle_cast_eq k) := by rfl

/-- Injectivity of `colShuffleVec`. -/
theorem colShuffleVec_injective {R : Type*} [Semiring R] {m n p q : ℕ} :
    Function.Injective (colShuffleVec (R := R) m n p q) := by
  intro N₁ N₂ h
  have h1 : Matrix.transpose (matrixColShufflePsi m n p q R) *ᵥ
      (colStackForm N₁ ∘ finCongr (Nat.mul_assoc (n * q) m p)) =
      Matrix.transpose (matrixColShufflePsi m n p q R) *ᵥ
        (colStackForm N₂ ∘ finCongr (Nat.mul_assoc (n * q) m p)) := by
    ext v
    have hv := congrFun h ((finCongr psi_colShuffle_cast_eq).symm v)
    simpa [colShuffleVec_apply] using hv
  have h2 := congrArg (matrixColShufflePsi m n p q R *ᵥ ·) h1
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, matrixColShufflePsi_mul_transpose,
    Matrix.one_mulVec, Matrix.one_mulVec] at h2
  apply colStackForm_injective
  ext u
  have hu := congrFun h2 ((finCongr (Nat.mul_assoc (n * q) m p)).symm u)
  simpa using hu

/-- Nonvanishing of `colShuffleVec` for nonzero matrices `N ≠ 0`. -/
theorem colShuffleVec_ne_zero {R : Type*} [Semiring R] {m n p q : ℕ}
    {N : Matrix (Fin (m * p)) (Fin (n * q)) R} (hN : N ≠ 0) :
    colShuffleVec m n p q N ≠ 0 := by
  intro h0
  apply hN
  apply colShuffleVec_injective
  rw [h0]
  ext k
  simp [colShuffleVec_apply, colStackForm_def]

/-- Exact paired matrix KPD equivalence: `N ∈ M_{mp × nq}` admits a paired Kronecker product
decomposition w.r.t. `(m × n, p × q)` iff `Ψᵀ *ᵥ V_c(N)` is a two-factor hypervector of shape
`![m * n, p * q]`. -/
theorem isPairedMatrixKPD_iff_vecDecomp {R : Type*} [CommSemiring R] {m n p q : ℕ}
    (N : Matrix (Fin (m * p)) (Fin (n * q)) R) :
    IsPairedMatrixKPD m n p q N ↔
      IsHypervector (n := ![m * n, p * q])
        ((Matrix.transpose (matrixColShufflePsi m n p q R) *ᵥ
          (colStackForm N ∘ finCongr (Nat.mul_assoc (n * q) m p))) ∘
          finCongr psi_colShuffle_cast_eq) := by
  rw [isPairedMatrixKPD_iff, isHypervector_iff]
  constructor
  · rintro ⟨A, B, rfl⟩
    let x : (s : Fin 2) → Fin (![m * n, p * q] s) → R
      | 0 => colStackForm A ∘ finCongr (Nat.mul_comm m n)
      | 1 => colStackForm B ∘ finCongr (Nat.mul_comm p q)
    refine ⟨x, ?_⟩
    rw [iteratedSemiTensorVec_fin_two_comp_cast (d := ![m * n, p * q])
      (show (![m * n, p * q] : Fin 2 → ℕ) 0 = n * m from Nat.mul_comm m n)
      (show (![m * n, p * q] : Fin 2 → ℕ) 1 = q * p from Nat.mul_comm p q) x
      (by rw [Fin.prod_univ_two]; dsimp; ring)]
    ext k
    dsimp only [Function.comp_apply, x]
    rw [transpose_mulVec_colStackForm_kroneckerReindex]
    simp only [Matrix.vecKronecker_apply, Function.comp_apply, finCongr_apply, Fin.cast_cast]
    rfl
  · rintro ⟨x, hx⟩
    let A : Matrix (Fin m) (Fin n) R :=
      (Matrix.lexColMatrixEquiv m n R).symm (x 0 ∘ finCongr (Nat.mul_comm n m))
    let B : Matrix (Fin p) (Fin q) R :=
      (Matrix.lexColMatrixEquiv p q R).symm (x 1 ∘ finCongr (Nat.mul_comm q p))
    refine ⟨A, B, colStackForm_injective ?_⟩
    have hA : colStackForm A = x 0 ∘ finCongr (Nat.mul_comm n m) := by
      rw [colStackForm_def, LinearEquiv.apply_symm_apply]
    have hB : colStackForm B = x 1 ∘ finCongr (Nat.mul_comm q p) := by
      rw [colStackForm_def, LinearEquiv.apply_symm_apply]
    have hx' : Matrix.vecKronecker (colStackForm A) (colStackForm B) ∘
        finCongr (Nat.mul_assoc (n * m) q p) =
        Matrix.transpose (matrixColShufflePsi m n p q R) *ᵥ
          (colStackForm N ∘ finCongr (Nat.mul_assoc (n * q) m p)) := by
      rw [hA, hB]
      have hx2 := hx
      rw [iteratedSemiTensorVec_fin_two_comp_cast (d := ![m * n, p * q])
        (show (![m * n, p * q] : Fin 2 → ℕ) 0 = n * m from Nat.mul_comm m n)
        (show (![m * n, p * q] : Fin 2 → ℕ) 1 = q * p from Nat.mul_comm p q) x
        (by rw [Fin.prod_univ_two]; dsimp; ring)] at hx2
      ext v
      have hv := congrFun hx2 ((finCongr psi_colShuffle_cast_eq).symm v)
      simp only [Function.comp_apply, Matrix.vecKronecker_apply, finCongr_apply] at hv ⊢
      exact hv.symm
    have hlhs : colStackForm (Matrix.kroneckerReindex A B) =
        (matrixColShufflePsi m n p q R *ᵥ
          ((Matrix.transpose (matrixColShufflePsi m n p q R)) *ᵥ
            (colStackForm N ∘ finCongr (Nat.mul_assoc (n * q) m p)))) ∘
          finCongr (Nat.mul_assoc (n * q) m p).symm := by
      rw [colStackForm_kroneckerReindex A B, hx']
    rw [hlhs, Matrix.mulVec_mulVec, matrixColShufflePsi_mul_transpose, Matrix.one_mulVec]
    ext u
    simp

/-- Bridge from `IsPairedMatrixKPD` to `Matrix.isMatrixKroneckerDecomposable_iff_shuffled_vec`. -/
theorem isPairedMatrixKPD_iff_shuffled_vec {R : Type*} [CommSemiring R] {m n p q : ℕ}
    (N : Matrix (Fin (m * p)) (Fin (n * q)) R) :
    IsPairedMatrixKPD m n p q N ↔
      IsHypervector (n := fun s : Fin 2 ↦ ![m, p] s * ![n, q] s)
        (Matrix.matrixShuffledVecFlatEquiv ![m, p] ![n, q] R
          (Matrix.reindex (finCongr (Fin.prod_univ_two ![m, p]).symm)
            (finCongr (Fin.prod_univ_two ![n, q]).symm) N)) := by
  rw [← isMatrixKPD_fin_two_iff_paired, isMatrixKPD_def,
    Matrix.isMatrixKroneckerDecomposable_iff_shuffled_vec, isHypervector_def]

/-- Equivalence between column-shuffled hypervector decomposability and row-shuffled
`Matrix.matrixShuffledVecFlatEquiv` hypervector decomposability. -/
theorem isHypervector_colShuffle_iff_shuffled_vec {R : Type*} [CommSemiring R] {m n p q : ℕ}
    (N : Matrix (Fin (m * p)) (Fin (n * q)) R) :
    IsHypervector (n := ![m * n, p * q]) (colShuffleVec m n p q N) ↔
      IsHypervector (n := fun s : Fin 2 ↦ ![m, p] s * ![n, q] s)
        (Matrix.matrixShuffledVecFlatEquiv ![m, p] ![n, q] R
          (Matrix.reindex (finCongr (Fin.prod_univ_two ![m, p]).symm)
            (finCongr (Fin.prod_univ_two ![n, q]).symm) N)) := by
  rw [colShuffleVec_def, ← isPairedMatrixKPD_iff_vecDecomp N, isPairedMatrixKPD_iff_shuffled_vec N]

/-- Left `m × n` matrix factor reconstructed by MDA from `colShuffleVec m n p q N`. -/
noncomputable def mdaMatrixLeft {K : Type*} [Field K] {m n p q : ℕ}
    (N : Matrix (Fin (m * p)) (Fin (n * q)) K) (hN : N ≠ 0) : Matrix (Fin m) (Fin n) K :=
  (Matrix.lexColMatrixEquiv m n K).symm
    (Matrix.mdaMonicFactors (colShuffleVec m n p q N) (colShuffleVec_ne_zero hN) 0 ∘
      finCongr (Nat.mul_comm n m))

/-- Definitional expansion of `mdaMatrixLeft`. -/
theorem mdaMatrixLeft_def {K : Type*} [Field K] {m n p q : ℕ}
    (N : Matrix (Fin (m * p)) (Fin (n * q)) K) (hN : N ≠ 0) :
    mdaMatrixLeft N hN = (Matrix.lexColMatrixEquiv m n K).symm
      (Matrix.mdaMonicFactors (colShuffleVec m n p q N) (colShuffleVec_ne_zero hN) 0 ∘
        finCongr (Nat.mul_comm n m)) := by rfl

/-- Entrywise evaluation of `mdaMatrixLeft`. -/
@[simp, grind =] theorem mdaMatrixLeft_apply {K : Type*} [Field K] {m n p q : ℕ}
    (N : Matrix (Fin (m * p)) (Fin (n * q)) K) (hN : N ≠ 0) (i : Fin m) (j : Fin n) :
    mdaMatrixLeft N hN i j =
      Matrix.mdaMonicFactors (colShuffleVec m n p q N) (colShuffleVec_ne_zero hN) 0
        (finCongr (Nat.mul_comm n m) (finProdFinEquiv (j, i))) := by
  rw [mdaMatrixLeft_def, Matrix.lexColMatrixEquiv_symm_apply]
  rfl

/-- Right `p × q` matrix factor reconstructed by MDA from `colShuffleVec m n p q N`. -/
noncomputable def mdaMatrixRight {K : Type*} [Field K] {m n p q : ℕ}
    (N : Matrix (Fin (m * p)) (Fin (n * q)) K) (hN : N ≠ 0) : Matrix (Fin p) (Fin q) K :=
  (Matrix.lexColMatrixEquiv p q K).symm
    (Matrix.mdaMonicFactors (colShuffleVec m n p q N) (colShuffleVec_ne_zero hN) 1 ∘
      finCongr (Nat.mul_comm q p))

/-- Definitional expansion of `mdaMatrixRight`. -/
theorem mdaMatrixRight_def {K : Type*} [Field K] {m n p q : ℕ}
    (N : Matrix (Fin (m * p)) (Fin (n * q)) K) (hN : N ≠ 0) :
    mdaMatrixRight N hN = (Matrix.lexColMatrixEquiv p q K).symm
      (Matrix.mdaMonicFactors (colShuffleVec m n p q N) (colShuffleVec_ne_zero hN) 1 ∘
        finCongr (Nat.mul_comm q p)) := by rfl

/-- Entrywise evaluation of `mdaMatrixRight`. -/
@[simp, grind =] theorem mdaMatrixRight_apply {K : Type*} [Field K] {m n p q : ℕ}
    (N : Matrix (Fin (m * p)) (Fin (n * q)) K) (hN : N ≠ 0) (r : Fin p) (s : Fin q) :
    mdaMatrixRight N hN r s =
      Matrix.mdaMonicFactors (colShuffleVec m n p q N) (colShuffleVec_ne_zero hN) 1
        (finCongr (Nat.mul_comm q p) (finProdFinEquiv (s, r))) := by
  rw [mdaMatrixRight_def, Matrix.lexColMatrixEquiv_symm_apply]
  rfl

private lemma colStackForm_mdaMatrixLeft {K : Type*} [Field K] {m n p q : ℕ}
    (N : Matrix (Fin (m * p)) (Fin (n * q)) K) (hN : N ≠ 0) :
    colStackForm (mdaMatrixLeft N hN) =
      Matrix.mdaMonicFactors (colShuffleVec m n p q N) (colShuffleVec_ne_zero hN) 0 ∘
        finCongr (Nat.mul_comm n m) := by
  rw [colStackForm_def, mdaMatrixLeft_def, LinearEquiv.apply_symm_apply]

private lemma colStackForm_mdaMatrixRight {K : Type*} [Field K] {m n p q : ℕ}
    (N : Matrix (Fin (m * p)) (Fin (n * q)) K) (hN : N ≠ 0) :
    colStackForm (mdaMatrixRight N hN) =
      Matrix.mdaMonicFactors (colShuffleVec m n p q N) (colShuffleVec_ne_zero hN) 1 ∘
        finCongr (Nat.mul_comm q p) := by
  rw [colStackForm_def, mdaMatrixRight_def, LinearEquiv.apply_symm_apply]

private lemma comp_finCongr_ne_zero {a b : ℕ} {K : Type*} [Zero K] (h : a = b)
    {f : Fin b → K} (hf : f ≠ 0) : f ∘ finCongr h ≠ 0 := fun h0 ↦ hf <| by
  ext u
  have hu := congrFun h0 ((finCongr h).symm u)
  simpa using hu

private lemma isMonic_comp_finCongr {a b : ℕ} {K : Type*} [Zero K] [One K] (h : a = b)
    {f : Fin b → K} {hf : f ≠ 0} (hm : IsMonic f hf) :
    ∃ hf' : f ∘ finCongr h ≠ 0, IsMonic (f ∘ finCongr h) hf' := by
  have hf' := comp_finCongr_ne_zero h hf
  have hidx : headIndex (f ∘ finCongr h) hf' =
      (finCongr h).symm (Matrix.vecHeadIndex f hf) := by
    rw [headIndex_def, Matrix.vecHeadIndex_eq_iff]
    refine ⟨?_, fun j hj ↦ ?_⟩
    · simp only [Function.comp_apply, finCongr_symm, finCongr_apply, Fin.cast_cast, Fin.cast_refl,
        id_eq, ← Matrix.vecHeadVal_def]
      exact Matrix.vecHeadVal_ne_zero hf
    · have hj' : finCongr h j < Matrix.vecHeadIndex f hf := by
        simpa [Fin.lt_def] using hj
      simpa using Matrix.eq_zero_of_lt_vecHeadIndex hf hj'
  refine ⟨hf', ?_⟩
  rw [isMonic_iff, headVal_def, hidx]
  simp only [Function.comp_apply, finCongr_symm, finCongr_apply, Fin.cast_cast, Fin.cast_refl,
    id_eq, ← Matrix.vecHeadVal_def, ← headVal_eq_vecHeadVal]
  exact (isMonic_iff hf).mp hm

/-- Column-stacking forms of `mdaMatrixLeft N hN` and `mdaMatrixRight N hN` are monic. -/
theorem mdaMatrix_colStack_monic {K : Type*} [Field K] {m n p q : ℕ}
    (N : Matrix (Fin (m * p)) (Fin (n * q)) K) (hN : N ≠ 0) :
    (∃ hA : colStackForm (mdaMatrixLeft N hN) ≠ 0,
      IsMonic (colStackForm (mdaMatrixLeft N hN)) hA) ∧
    (∃ hB : colStackForm (mdaMatrixRight N hN) ≠ 0,
      IsMonic (colStackForm (mdaMatrixRight N hN)) hB) := by
  set V := colShuffleVec m n p q N
  have hV := colShuffleVec_ne_zero hN
  have hm0 : IsMonic (Matrix.mdaMonicFactors V hV 0) (Matrix.mdaMonicFactors_ne_zero hV 0) := by
    rw [isMonic_iff, headVal_eq_vecHeadVal]; exact Matrix.vecHeadVal_mdaMonicFactors hV 0
  have hm1 : IsMonic (Matrix.mdaMonicFactors V hV 1) (Matrix.mdaMonicFactors_ne_zero hV 1) := by
    rw [isMonic_iff, headVal_eq_vecHeadVal]; exact Matrix.vecHeadVal_mdaMonicFactors hV 1
  rw [colStackForm_mdaMatrixLeft, colStackForm_mdaMatrixRight]
  exact ⟨isMonic_comp_finCongr (Nat.mul_comm n m) hm0,
    isMonic_comp_finCongr (Nat.mul_comm q p) hm1⟩

/-- Constructive MDA criterion for paired matrix KPD over a field `K` (`N ≠ 0`). -/
theorem isPairedMatrixKPD_iff_mda {K : Type*} [Field K] {m n p q : ℕ}
    {N : Matrix (Fin (m * p)) (Fin (n * q)) K} (hN : N ≠ 0) :
    IsPairedMatrixKPD m n p q N ↔
      N = headVal (colShuffleVec m n p q N) (colShuffleVec_ne_zero hN) •
        Matrix.kroneckerReindex (mdaMatrixLeft N hN) (mdaMatrixRight N hN) := by
  constructor
  · intro hdec
    have hVdec : IsHypervector (n := ![m * n, p * q]) (colShuffleVec m n p q N) :=
      (isPairedMatrixKPD_iff_vecDecomp N).mp hdec
    have hVdec' : Matrix.IsKroneckerDecomposableVec (colShuffleVec m n p q N) := by
      rwa [← isHypervector_def]
    have hmda := (Matrix.isKroneckerDecomposableVec_iff_mda (by decide : 0 < 2)
      (colShuffleVec_ne_zero hN)).mp hVdec'
    rw [← headVal_eq_vecHeadVal] at hmda
    apply colShuffleVec_injective
    have hrhs : colShuffleVec m n p q
        (headVal (colShuffleVec m n p q N) (colShuffleVec_ne_zero hN) •
          Matrix.kroneckerReindex (mdaMatrixLeft N hN) (mdaMatrixRight N hN)) =
        headVal (colShuffleVec m n p q N) (colShuffleVec_ne_zero hN) •
          Matrix.iteratedSemiTensorVec
            (Matrix.mdaMonicFactors (colShuffleVec m n p q N) (colShuffleVec_ne_zero hN)) := by
      rw [iteratedSemiTensorVec_fin_two_comp_cast (d := ![m * n, p * q])
        (show (![m * n, p * q] : Fin 2 → ℕ) 0 = n * m from Nat.mul_comm m n)
        (show (![m * n, p * q] : Fin 2 → ℕ) 1 = q * p from Nat.mul_comm p q)
        (Matrix.mdaMonicFactors (colShuffleVec m n p q N) (colShuffleVec_ne_zero hN))
        (by rw [Fin.prod_univ_two]; dsimp; ring)]
      ext k
      rw [colShuffleVec_apply, Pi.smul_apply, smul_eq_mul, Function.comp_apply, colStackForm_smul]
      change (Matrix.transpose (matrixColShufflePsi m n p q K) *ᵥ
          (headVal (colShuffleVec m n p q N) (colShuffleVec_ne_zero hN) •
            (colStackForm (Matrix.kroneckerReindex (mdaMatrixLeft N hN) (mdaMatrixRight N hN)) ∘
              finCongr (Nat.mul_assoc (n * q) m p))))
          (finCongr psi_colShuffle_cast_eq k) = _
      rw [Matrix.mulVec_smul, transpose_mulVec_colStackForm_kroneckerReindex,
        Pi.smul_apply, smul_eq_mul, Function.comp_apply, colStackForm_mdaMatrixLeft N hN,
        colStackForm_mdaMatrixRight N hN]
      simp only [Matrix.vecKronecker_apply, Function.comp_apply, finCongr_apply, Fin.cast_cast]
      rfl
    exact hmda.trans hrhs.symm
  · intro h
    rw [h, ← Matrix.smul_kroneckerReindex]
    exact ⟨_, _, rfl⟩

/-- Uniqueness of monic paired matrix KPD over a field `K`: if `N ≠ 0` is paired KPD, there is
a unique pair `(A, B)` whose column-stacking forms are monic such that
`N = headVal (colShuffleVec m n p q N) _ • Matrix.kroneckerReindex A B`. -/
theorem existsUnique_monic_pairedMatrixKPD {K : Type*} [Field K] {m n p q : ℕ}
    {N : Matrix (Fin (m * p)) (Fin (n * q)) K} (hN : N ≠ 0) (hdec : IsPairedMatrixKPD m n p q N) :
    ∃! pAB : Matrix (Fin m) (Fin n) K × Matrix (Fin p) (Fin q) K,
      (∃ hA : colStackForm pAB.1 ≠ 0, IsMonic (colStackForm pAB.1) hA) ∧
      (∃ hB : colStackForm pAB.2 ≠ 0, IsMonic (colStackForm pAB.2) hB) ∧
      N = headVal (colShuffleVec m n p q N) (colShuffleVec_ne_zero hN) •
        Matrix.kroneckerReindex pAB.1 pAB.2 := by
  have hV := colShuffleVec_ne_zero hN
  have hm := mdaMatrix_colStack_monic N hN
  refine ⟨(mdaMatrixLeft N hN, mdaMatrixRight N hN),
    ⟨hm.1, hm.2, (isPairedMatrixKPD_iff_mda hN).mp hdec⟩, ?_⟩
  rintro ⟨A, B⟩ ⟨⟨hA, hmA⟩, ⟨hB, hmB⟩, hAB⟩
  have hVdec : IsHypervector (n := ![m * n, p * q]) (colShuffleVec m n p q N) :=
    (isPairedMatrixKPD_iff_vecDecomp N).mp hdec
  obtain ⟨x, _, huniq⟩ := existsUnique_monic_decomp hV hVdec
  let y : (s : Fin 2) → Fin (![m * n, p * q] s) → K
    | 0 => colStackForm A ∘ finCongr (Nat.mul_comm m n)
    | 1 => colStackForm B ∘ finCongr (Nat.mul_comm p q)
  have hyA := isMonic_comp_finCongr (Nat.mul_comm m n) hmA
  have hyB := isMonic_comp_finCongr (Nat.mul_comm p q) hmB
  have hmon : ∀ s : Fin 2, ∃ hys : y s ≠ 0, IsMonic (y s) hys
    | 0 => hyA
    | 1 => hyB
  have hVy : colShuffleVec m n p q N =
      headVal (colShuffleVec m n p q N) hV • Matrix.iteratedSemiTensorVec y := by
    have hV' := congrArg (colShuffleVec m n p q) hAB
    rw [iteratedSemiTensorVec_fin_two_comp_cast (d := ![m * n, p * q])
      (show (![m * n, p * q] : Fin 2 → ℕ) 0 = n * m from Nat.mul_comm m n)
      (show (![m * n, p * q] : Fin 2 → ℕ) 1 = q * p from Nat.mul_comm p q) y
      (by rw [Fin.prod_univ_two]; dsimp; ring)]
    ext k
    have hk := congrFun hV' k
    dsimp only at hk
    simp only [colShuffleVec_apply, colStackForm_smul] at hk
    change _ = (Matrix.transpose (matrixColShufflePsi m n p q K) *ᵥ
        (headVal (colShuffleVec m n p q N) hV •
          (colStackForm (Matrix.kroneckerReindex A B) ∘
            finCongr (Nat.mul_assoc (n * q) m p))))
        (finCongr psi_colShuffle_cast_eq k) at hk
    rw [Matrix.mulVec_smul, transpose_mulVec_colStackForm_kroneckerReindex] at hk
    rw [colShuffleVec_apply, hk]
    simp only [y]
    rfl
  have hm_mda : ∀ s : Fin 2, ∃ hs : Matrix.mdaMonicFactors (colShuffleVec m n p q N) hV s ≠ 0,
      IsMonic (Matrix.mdaMonicFactors (colShuffleVec m n p q N) hV s) hs := fun s ↦
    ⟨Matrix.mdaMonicFactors_ne_zero hV s, by
      rw [isMonic_iff, headVal_eq_vecHeadVal]
      exact Matrix.vecHeadVal_mdaMonicFactors hV s⟩
  have hV_mda : colShuffleVec m n p q N = headVal (colShuffleVec m n p q N) hV •
      Matrix.iteratedSemiTensorVec (Matrix.mdaMonicFactors (colShuffleVec m n p q N) hV) := by
    rw [headVal_eq_vecHeadVal]
    exact (Matrix.isKroneckerDecomposableVec_iff_mda (by decide : 0 < 2) hV).mp
      (isHypervector_def (n := ![m * n, p * q]) (R := K) ▸ hVdec)
  have hyeq : y = Matrix.mdaMonicFactors (colShuffleVec m n p q N) hV :=
    (huniq y ⟨hmon, hVy⟩).trans (huniq _ ⟨hm_mda, hV_mda⟩).symm
  refine Prod.ext (colStackForm_injective ?_) (colStackForm_injective ?_)
  · rw [colStackForm_mdaMatrixLeft N hN]
    ext u
    have hu := congrFun (congrFun hyeq 0) (finCongr (Nat.mul_comm n m) u)
    change colStackForm A (Fin.cast (Nat.mul_comm m n) (Fin.cast (Nat.mul_comm n m) u)) =
      Matrix.mdaMonicFactors (colShuffleVec m n p q N) hV 0 (finCongr (Nat.mul_comm n m) u) at hu
    rw [Fin.cast_cast, Fin.cast_refl] at hu
    exact hu
  · rw [colStackForm_mdaMatrixRight N hN]
    ext u
    have hu := congrFun (congrFun hyeq 1) (finCongr (Nat.mul_comm q p) u)
    change colStackForm B (Fin.cast (Nat.mul_comm p q) (Fin.cast (Nat.mul_comm q p) u)) =
      Matrix.mdaMonicFactors (colShuffleVec m n p q N) hV 1 (finCongr (Nat.mul_comm q p) u) at hu
    rw [Fin.cast_cast, Fin.cast_refl] at hu
    exact hu

/-- Euclidean squared-error isometry under `Ψᵀ`: approximating `N` by `c • (B ⊗ C)` in
column-stacking form has identical squared Euclidean residual to approximating `Ψᵀ *ᵥ V_c(N)` by
`c • (V_c(B) ⊗ V_c(C))`. -/
theorem colStackForm_sub_kroneckerReindex_dotProduct {R : Type*} [CommRing R] {m n p q : ℕ}
    (N : Matrix (Fin (m * p)) (Fin (n * q)) R) (c : R)
    (B : Matrix (Fin m) (Fin n) R) (C : Matrix (Fin p) (Fin q) R) :
    let r := colStackForm (N - c • Matrix.kroneckerReindex B C)
    let v := Matrix.transpose (matrixColShufflePsi m n p q R) *ᵥ
        (colStackForm N ∘ finCongr (Nat.mul_assoc (n * q) m p)) -
      c • (Matrix.vecKronecker (colStackForm B) (colStackForm C) ∘
        finCongr (Nat.mul_assoc (n * m) q p))
    r ⬝ᵥ r = v ⬝ᵥ v := by
  intro r v
  have hrv : v = Matrix.transpose (matrixColShufflePsi m n p q R) *ᵥ
      (r ∘ finCongr (Nat.mul_assoc (n * q) m p)) := by
    ext j
    simp only [v, r, colStackForm_sub, colStackForm_smul, Pi.sub_apply, Pi.smul_apply,
      smul_eq_mul, Function.comp_apply]
    have hsplit : (colStackForm N - c • colStackForm (Matrix.kroneckerReindex B C)) ∘
        finCongr (Nat.mul_assoc (n * q) m p) =
        (colStackForm N ∘ finCongr (Nat.mul_assoc (n * q) m p)) -
        c • (colStackForm (Matrix.kroneckerReindex B C) ∘
          finCongr (Nat.mul_assoc (n * q) m p)) := by
      ext u; simp
    have hlin : (Matrix.transpose (matrixColShufflePsi m n p q R) *ᵥ
        ((colStackForm N - c • colStackForm (Matrix.kroneckerReindex B C)) ∘
          finCongr (Nat.mul_assoc (n * q) m p))) j =
        (Matrix.transpose (matrixColShufflePsi m n p q R) *ᵥ
          (colStackForm N ∘ finCongr (Nat.mul_assoc (n * q) m p))) j -
        c * (Matrix.transpose (matrixColShufflePsi m n p q R) *ᵥ
          (colStackForm (Matrix.kroneckerReindex B C) ∘
            finCongr (Nat.mul_assoc (n * q) m p))) j := by
      rw [hsplit, Matrix.mulVec_sub, Matrix.mulVec_smul]; rfl
    rw [hlin, transpose_mulVec_colStackForm_kroneckerReindex, Function.comp_apply]
  rw [hrv]
  have hcast : r ⬝ᵥ r =
      (r ∘ finCongr (Nat.mul_assoc (n * q) m p)) ⬝ᵥ
        (r ∘ finCongr (Nat.mul_assoc (n * q) m p)) := by
    rw [dotProduct, dotProduct]
    exact ((finCongr (Nat.mul_assoc (n * q) m p)).sum_comp fun x ↦ r x * r x).symm
  rw [hcast, dotProduct, dotProduct]
  simp only [transpose_matrixColShufflePsi_mulVec_apply]
  exact ((colShuffleEquiv m n p q).symm.sum_comp fun u ↦
    (r ∘ finCongr (Nat.mul_assoc (n * q) m p)) u *
      (r ∘ finCongr (Nat.mul_assoc (n * q) m p)) u).symm

end ExactPairedKPD

/-! ### 4. Multi-Fold Reduction to Two-Factor Matrix KPD -/

section MultiFoldReduction

/-- Head-splitting identity for `(d + 1)`-fold `Matrix.iteratedLexKronecker`:
up to `Fin.prod_univ_succ`, `iteratedLexKronecker B` equals
`kroneckerReindex (B 0) (iteratedLexKronecker (B ∘ Fin.succ))`. -/
theorem iteratedLexKronecker_succ_eq_kroneckerReindex {d : ℕ} {m n : Fin (d + 1) → ℕ}
    {R : Type*} [CommSemiring R]
    (B : (s : Fin (d + 1)) → Matrix (Fin (m s)) (Fin (n s)) R) :
    Matrix.reindex (finCongr (Fin.prod_univ_succ m)) (finCongr (Fin.prod_univ_succ n))
        (Matrix.iteratedLexKronecker B) =
      Matrix.kroneckerReindex (B 0) (Matrix.iteratedLexKronecker (fun s ↦ B s.succ)) := by
  ext r c
  obtain ⟨⟨i₀, iTail⟩, rfl⟩ := finProdFinEquiv.surjective r
  obtain ⟨⟨j₀, jTail⟩, rfl⟩ := finProdFinEquiv.surjective c
  obtain ⟨i', rfl⟩ := (Matrix.lexMultiIndexEquiv (fun s : Fin d ↦ m s.succ)).surjective iTail
  obtain ⟨j', rfl⟩ := (Matrix.lexMultiIndexEquiv (fun s : Fin d ↦ n s.succ)).surjective jTail
  have hr : (finCongr (Fin.prod_univ_succ m)).symm
      (finProdFinEquiv (i₀, Matrix.lexMultiIndexEquiv (fun s ↦ m s.succ) i')) =
      Matrix.lexMultiIndexEquiv m (Fin.cons i₀ i') := by
    rw [Equiv.symm_apply_eq, Matrix.lexMultiIndexEquiv_succ]
    simp
  have hc : (finCongr (Fin.prod_univ_succ n)).symm
      (finProdFinEquiv (j₀, Matrix.lexMultiIndexEquiv (fun s ↦ n s.succ) j')) =
      Matrix.lexMultiIndexEquiv n (Fin.cons j₀ j') := by
    rw [Equiv.symm_apply_eq, Matrix.lexMultiIndexEquiv_succ]
    simp
  rw [Matrix.reindex_apply, Matrix.submatrix_apply, hr, hc,
    Matrix.iteratedLexKronecker_apply_lex, Fin.prod_univ_succ,
    Matrix.kroneckerReindex_apply_finProdFinEquiv, Matrix.iteratedLexKronecker_apply_lex]
  rfl

/-- Step-by-step two-fold reduction of `(d + 1)`-fold exact matrix KPD. -/
theorem isMatrixKPD_succ_iff {d : ℕ} {m n : Fin (d + 1) → ℕ} {R : Type*} [CommSemiring R]
    (N : Matrix (Fin (∏ s, m s)) (Fin (∏ s, n s)) R) :
    IsMatrixKPD m n N ↔
      ∃ (B₀ : Matrix (Fin (m 0)) (Fin (n 0)) R)
        (N' : Matrix (Fin (∏ s : Fin d, m s.succ)) (Fin (∏ s : Fin d, n s.succ)) R),
        Matrix.reindex (finCongr (Fin.prod_univ_succ m)) (finCongr (Fin.prod_univ_succ n)) N =
          Matrix.kroneckerReindex B₀ N' ∧
        IsMatrixKPD (fun s ↦ m s.succ) (fun s ↦ n s.succ) N' := by
  rw [isMatrixKPD_iff]
  constructor
  · rintro ⟨B, rfl⟩
    refine ⟨B 0, Matrix.iteratedLexKronecker (fun s ↦ B s.succ),
      iteratedLexKronecker_succ_eq_kroneckerReindex B, ?_⟩
    rw [isMatrixKPD_iff]
    exact ⟨fun s ↦ B s.succ, rfl⟩
  · rintro ⟨B₀, N', hre, hN'⟩
    rw [isMatrixKPD_iff] at hN'
    rcases hN' with ⟨Btail, rfl⟩
    let B : (s : Fin (d + 1)) → Matrix (Fin (m s)) (Fin (n s)) R :=
      Fin.cases (motive := fun s ↦ Matrix (Fin (m s)) (Fin (n s)) R) B₀ Btail
    refine ⟨B, ?_⟩
    have hB := iteratedLexKronecker_succ_eq_kroneckerReindex B
    have h0 : B 0 = B₀ := Fin.cases_zero
    have hs : (fun s : Fin d ↦ B s.succ) = Btail := funext fun s ↦ Fin.cases_succ s
    rw [h0, hs] at hB
    have heq := hre.trans hB.symm
    ext r c
    have hij := congrFun (congrFun heq (finCongr (Fin.prod_univ_succ m) r))
      (finCongr (Fin.prod_univ_succ n) c)
    simpa [Matrix.reindex_apply, Matrix.submatrix_apply] using hij

end MultiFoldReduction

/-! ### 5. Concrete Matrix KPD Examples and Finite-Sum Telescoping -/

section Examples

/-- Explicit `4 × 6` rational matrix for the exact paired KPD example. -/
def exMat23 : Matrix (Fin 4) (Fin 6) ℚ :=
  Matrix.of ![
    ![ 0,  0, 0, 1, 2, -1],
    ![ 0,  0, 0, 1, 0, -2],
    ![-1, -2, 1, 1, 2, -1],
    ![-1,  0, 2, 1, 0, -2]]

/-- Definitional expansion of `exMat23`. -/
theorem exMat23_def : exMat23 = Matrix.of ![
    ![ 0,  0, 0, 1, 2, -1],
    ![ 0,  0, 0, 1, 0, -2],
    ![-1, -2, 1, 1, 2, -1],
    ![-1,  0, 2, 1, 0, -2]] := by rfl

/-- Entrywise evaluation of `exMat23`. -/
@[simp, grind =] theorem exMat23_apply (i : Fin 4) (j : Fin 6) :
    exMat23 i j =
      (![![ 0,  0, 0, 1, 2, -1],
         ![ 0,  0, 0, 1, 0, -2],
         ![-1, -2, 1, 1, 2, -1],
         ![-1,  0, 2, 1, 0, -2]] : Fin 4 → Fin 6 → ℚ) i j := by rfl

/-- Dimension identity `∏ s : Fin 2, ![4, 6] s = 24`. -/
theorem fin_prod_46 : (∏ s : Fin 2, (![4, 6] : Fin 2 → ℕ) s) = 24 := by
  rw [Fin.prod_univ_two]; rfl

private lemma finCongr_eq_of_val {a b : ℕ} (h : a = b) (k : Fin a) {m : ℕ}
    (hm : k.val = m) (hb : m < b) : finCongr h k = ⟨m, hb⟩ :=
  Fin.ext hm

/-- Exact paired matrix KPD verification on `exMat23`:
`Ψᵀ *ᵥ V_c(exMat23)` equals `[0,0,0,0,0,0,-1,-1,-2,0,1,2,1,1,2,0,-1,-2,1,1,2,0,-1,-2]`,
with head index `6` (`1`-based `7`), head value `-1`, monic MDA factors `(0,1,-1,-1)` and
`(1,1,2,0,-1,-2)`, and exact decomposition `exMat23 = (-1) • (B ⊗ C)`. -/
theorem example_matrix_kpd_exact :
    let V : Fin 24 → ℚ :=
      Matrix.transpose (matrixColShufflePsi 2 2 2 3 ℚ) *ᵥ colStackForm (m := 4) (n := 6) exMat23
    let V' : Fin (∏ s : Fin 2, (![4, 6] : Fin 2 → ℕ) s) → ℚ := V ∘ finCongr fin_prod_46
    let B : Matrix (Fin 2) (Fin 2) ℚ := Matrix.of ![![0, -1], ![1, -1]]
    let C : Matrix (Fin 2) (Fin 3) ℚ := Matrix.of ![![1, 2, -1], ![1, 0, -2]]
    V = ![0, 0, 0, 0, 0, 0, -1, -1, -2, 0, 1, 2,
          1, 1, 2, 0, -1, -2, 1, 1, 2, 0, -1, -2] ∧
    ∃ hV' : V' ≠ 0,
      (headIndex V' hV').val = 6 ∧
      headVal V' hV' = -1 ∧
      Matrix.mdaMonicFactors V' hV' 0 = ![0, 1, -1, -1] ∧
      Matrix.mdaMonicFactors V' hV' 1 = ![1, 1, 2, 0, -1, -2] ∧
      exMat23 = (-1 : ℚ) • Matrix.kroneckerReindex B C := by
  intro V V' B C
  have hV_eq : V = ![0, 0, 0, 0, 0, 0, -1, -1, -2, 0, 1, 2,
      1, 1, 2, 0, -1, -2, 1, 1, 2, 0, -1, -2] := by
    ext k
    dsimp only [V]
    rw [transpose_matrixColShufflePsi_mulVec_apply, colStackForm_apply]
    fin_cases k <;> decide
  have hV' : V' ≠ 0 := fun h ↦ by
    have h6 := congrFun h ⟨6, by rw [fin_prod_46]; decide⟩
    simp only [V', Function.comp_apply, hV_eq, Pi.zero_apply] at h6
    norm_num at h6
  have hidx : headIndex V' hV' = ⟨6, by rw [fin_prod_46]; decide⟩ := by
    rw [headIndex_def, Matrix.vecHeadIndex_eq_iff]
    refine ⟨?_, fun j hj ↦ ?_⟩
    · simp only [V', Function.comp_apply, hV_eq]
      norm_num
    · have hjv : j.val < 6 := by simpa [Fin.lt_def] using hj
      simp only [V', Function.comp_apply, hV_eq]
      rcases j with ⟨jv, hj_lt⟩
      interval_cases jv <;> norm_num
  have hval : headVal V' hV' = -1 := by
    rw [headVal_def, hidx]
    simp only [V', Function.comp_apply, hV_eq]
    norm_num
  have hmodes : Matrix.iteratedHeadModes V' hV' 0 = ⟨1, by decide⟩ ∧
      Matrix.iteratedHeadModes V' hV' 1 = ⟨0, by decide⟩ := by
    let eIdx : (s : Fin 2) → Fin (![4, 6] s)
      | 0 => ⟨1, by decide⟩
      | 1 => ⟨0, by decide⟩
    have henc : Matrix.lexMultiIndexEquiv (![4, 6] : Fin 2 → ℕ) eIdx =
        ⟨6, by rw [fin_prod_46]; decide⟩ := by
      ext
      rw [Matrix.lexMultiIndexEquiv_fin_two, finCongr_apply, Fin.val_cast,
        finProdFinEquiv_apply_val]
      simp [eIdx]
    have hpair : Matrix.iteratedHeadModes V' hV' = eIdx := by
      rw [Matrix.iteratedHeadModes_def, ← headIndex_def, hidx, ← henc, Equiv.symm_apply_apply]
    exact ⟨congrFun hpair 0, congrFun hpair 1⟩
  refine ⟨hV_eq, hV', congrArg Fin.val hidx, hval, ?_, ?_, ?_⟩
  · ext j
    rw [Matrix.mdaMonicFactors_apply, ← headVal_eq_vecHeadVal, hval]
    have hl : (Matrix.lexMultiIndexEquiv ![4, 6]
        (Function.update (Matrix.iteratedHeadModes V' hV') 0 j)).val = 6 * j.val := by
      rw [Matrix.lexMultiIndexEquiv_fin_two, finCongr_apply, Fin.val_cast,
        finProdFinEquiv_apply_val]
      simp [hmodes.2]
    rcases j with ⟨jv, hjlt⟩
    dsimp at hjlt
    interval_cases jv
    all_goals
      dsimp only [V', Function.comp_apply]
      rw [finCongr_eq_of_val fin_prod_46 _ (by simpa using hl) (by decide), hV_eq]
      simp only [Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one]
      norm_num
  · ext j
    rw [Matrix.mdaMonicFactors_apply, ← headVal_eq_vecHeadVal, hval]
    have hl : (Matrix.lexMultiIndexEquiv ![4, 6]
        (Function.update (Matrix.iteratedHeadModes V' hV') 1 j)).val = 6 + j.val := by
      rw [Matrix.lexMultiIndexEquiv_fin_two, finCongr_apply, Fin.val_cast,
        finProdFinEquiv_apply_val]
      simp [hmodes.1]
      omega
    rcases j with ⟨jv, hjlt⟩
    dsimp at hjlt
    interval_cases jv
    all_goals
      dsimp only [V', Function.comp_apply]
      rw [finCongr_eq_of_val fin_prod_46 _ (by simpa using hl) (by decide), hV_eq]
      simp only [Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one]
      norm_num
  · ext i j
    dsimp only [B, C]
    rw [Matrix.smul_apply, smul_eq_mul, Matrix.kroneckerReindex_apply]
    fin_cases i <;> fin_cases j <;>
      simp [exMat23_apply, Fin.divNat, Fin.modNat]

/-- Perturbed `4 × 6` rational matrix for the approximate paired KPD example (`exMat27 2 0 = 2`). -/
def exMat27 : Matrix (Fin 4) (Fin 6) ℚ :=
  Matrix.of ![
    ![ 0,  0, 0, 1, 2, -1],
    ![ 0,  0, 0, 1, 0, -2],
    ![ 2, -2, 1, 1, 2, -1],
    ![-1,  0, 2, 1, 0, -2]]

/-- Definitional expansion of `exMat27`. -/
theorem exMat27_def : exMat27 = Matrix.of ![
    ![ 0,  0, 0, 1, 2, -1],
    ![ 0,  0, 0, 1, 0, -2],
    ![ 2, -2, 1, 1, 2, -1],
    ![-1,  0, 2, 1, 0, -2]] := by rfl

/-- Entrywise evaluation of `exMat27`. -/
@[simp, grind =] theorem exMat27_apply (i : Fin 4) (j : Fin 6) :
    exMat27 i j =
      (![![ 0,  0, 0, 1, 2, -1],
         ![ 0,  0, 0, 1, 0, -2],
         ![ 2, -2, 1, 1, 2, -1],
         ![-1,  0, 2, 1, 0, -2]] : Fin 4 → Fin 6 → ℚ) i j := by rfl

/-- Normalized shuffled column-stacking vector `x = (1 / 2) • (Ψᵀ *ᵥ V_c(exMat27))`. -/
def exVec27 : Fin 24 → ℚ :=
  (2 : ℚ)⁻¹ •
    (Matrix.transpose (matrixColShufflePsi 2 2 2 3 ℚ) *ᵥ colStackForm (m := 4) (n := 6) exMat27)

/-- Definitional expansion of `exVec27`. -/
theorem exVec27_def :
    exVec27 =
      (2 : ℚ)⁻¹ •
        (Matrix.transpose (matrixColShufflePsi 2 2 2 3 ℚ) *ᵥ
          colStackForm (m := 4) (n := 6) exMat27) := by
  rfl

/-- Explicit rational entries of `exVec27`. -/
@[simp, grind =] theorem exVec27_eq :
    exVec27 = ![0, 0, 0, 0, 0, 0, 1, -1 / 2, -1, 0, 1 / 2, 1,
      1 / 2, 1 / 2, 1, 0, -1 / 2, -1, 1 / 2, 1 / 2, 1, 0, -1 / 2, -1] := by
  have hw : Matrix.transpose (matrixColShufflePsi 2 2 2 3 ℚ) *ᵥ
      colStackForm (m := 4) (n := 6) exMat27 =
      ![0, 0, 0, 0, 0, 0, 2, -1, -2, 0, 1, 2,
        1, 1, 2, 0, -1, -2, 1, 1, 2, 0, -1, -2] := by
    ext k
    rw [transpose_matrixColShufflePsi_mulVec_apply, colStackForm_apply]
    fin_cases k <;> decide
  ext k
  rw [exVec27_def, hw, Pi.smul_apply, smul_eq_mul]
  fin_cases k <;> norm_num

/-- Explicit 7-variable squared-error function `E(u, v, y₁, y₂, y₃, y₄, y₅)` for the approximate
monic decomposition of `exVec27`. -/
def err27 {K : Type*} [Field K] (u v y₁ y₂ y₃ y₄ y₅ : K) : K :=
  (y₁ + 1 / 2) ^ 2 + (y₂ + 1) ^ 2 + y₃ ^ 2 + (y₄ - 1 / 2) ^ 2 + (y₅ - 1) ^ 2 +
    (u - 1 / 2) ^ 2 + (u * y₁ - 1 / 2) ^ 2 + (u * y₂ - 1) ^ 2 + (u * y₃) ^ 2 +
    (u * y₄ + 1 / 2) ^ 2 + (u * y₅ + 1) ^ 2 +
    (v - 1 / 2) ^ 2 + (v * y₁ - 1 / 2) ^ 2 + (v * y₂ - 1) ^ 2 + (v * y₃) ^ 2 +
    (v * y₄ + 1 / 2) ^ 2 + (v * y₅ + 1) ^ 2

/-- Definitional expansion of `err27`. -/
theorem err27_def {K : Type*} [Field K] (u v y₁ y₂ y₃ y₄ y₅ : K) :
    err27 u v y₁ y₂ y₃ y₄ y₅ =
      (y₁ + 1 / 2) ^ 2 + (y₂ + 1) ^ 2 + y₃ ^ 2 + (y₄ - 1 / 2) ^ 2 + (y₅ - 1) ^ 2 +
        (u - 1 / 2) ^ 2 + (u * y₁ - 1 / 2) ^ 2 + (u * y₂ - 1) ^ 2 + (u * y₃) ^ 2 +
        (u * y₄ + 1 / 2) ^ 2 + (u * y₅ + 1) ^ 2 +
        (v - 1 / 2) ^ 2 + (v * y₁ - 1 / 2) ^ 2 + (v * y₂ - 1) ^ 2 + (v * y₃) ^ 2 +
        (v * y₄ + 1 / 2) ^ 2 + (v * y₅ + 1) ^ 2 := by rfl

/-- Exact equality between `err27` and the squared Euclidean residual
`‖exVec27 - (0, 1, u, v) ⊗ (1, y₁, y₂, y₃, y₄, y₅)‖₂²`. -/
theorem err27_eq_dotProduct (u v y₁ y₂ y₃ y₄ y₅ : ℚ) :
    let d := exVec27 - Matrix.vecKronecker ![0, 1, u, v] ![1, y₁, y₂, y₃, y₄, y₅]
    err27 u v y₁ y₂ y₃ y₄ y₅ = d ⬝ᵥ d := by
  intro d
  rw [err27_def, dotProduct, ← (finProdFinEquiv (m := 4) (n := 6)).sum_comp, Fintype.sum_prod_type]
  simp only [d, Pi.sub_apply, Matrix.vecKronecker_finProdFinEquiv, exVec27_eq]
  rw [Fin.sum_univ_four]
  simp only [Fin.sum_univ_six, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  norm_num [finProdFinEquiv]
  ring

/-- Analytical gradient vector `(∂E/∂u, ∂E/∂v, ∂E/∂y₁, ∂E/∂y₂, ∂E/∂y₃, ∂E/∂y₄, ∂E/∂y₅)` of
`err27`. -/
def grad27 {K : Type*} [Field K] (u v y₁ y₂ y₃ y₄ y₅ : K) : Fin 7 → K :=
  ![2 * ((u - 1 / 2) + y₁ * (u * y₁ - 1 / 2) + y₂ * (u * y₂ - 1) +
        y₃ * (u * y₃) + y₄ * (u * y₄ + 1 / 2) + y₅ * (u * y₅ + 1)),
    2 * ((v - 1 / 2) + y₁ * (v * y₁ - 1 / 2) + y₂ * (v * y₂ - 1) +
        y₃ * (v * y₃) + y₄ * (v * y₄ + 1 / 2) + y₅ * (v * y₅ + 1)),
    2 * ((y₁ + 1 / 2) + u * (u * y₁ - 1 / 2) + v * (v * y₁ - 1 / 2)),
    2 * ((y₂ + 1) + u * (u * y₂ - 1) + v * (v * y₂ - 1)),
    2 * (y₃ + u * (u * y₃) + v * (v * y₃)),
    2 * ((y₄ - 1 / 2) + u * (u * y₄ + 1 / 2) + v * (v * y₄ + 1 / 2)),
    2 * ((y₅ - 1) + u * (u * y₅ + 1) + v * (v * y₅ + 1))]

/-- Definitional expansion of `grad27`. -/
theorem grad27_def {K : Type*} [Field K] (u v y₁ y₂ y₃ y₄ y₅ : K) :
    grad27 u v y₁ y₂ y₃ y₄ y₅ =
      ![2 * ((u - 1 / 2) + y₁ * (u * y₁ - 1 / 2) + y₂ * (u * y₂ - 1) +
            y₃ * (u * y₃) + y₄ * (u * y₄ + 1 / 2) + y₅ * (u * y₅ + 1)),
        2 * ((v - 1 / 2) + y₁ * (v * y₁ - 1 / 2) + y₂ * (v * y₂ - 1) +
            y₃ * (v * y₃) + y₄ * (v * y₄ + 1 / 2) + y₅ * (v * y₅ + 1)),
        2 * ((y₁ + 1 / 2) + u * (u * y₁ - 1 / 2) + v * (v * y₁ - 1 / 2)),
        2 * ((y₂ + 1) + u * (u * y₂ - 1) + v * (v * y₂ - 1)),
        2 * (y₃ + u * (u * y₃) + v * (v * y₃)),
        2 * ((y₄ - 1 / 2) + u * (u * y₄ + 1 / 2) + v * (v * y₄ + 1 / 2)),
        2 * ((y₅ - 1) + u * (u * y₅ + 1) + v * (v * y₅ + 1))] := by rfl

private lemma hasDerivAt_sq_lin (a b x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ (a * t + b) ^ 2) (2 * a * (a * x + b)) x := by
  have hd : HasDerivAt (fun t : ℝ ↦ a * t + b) a x := by
    simpa using ((hasDerivAt_id x).const_mul a).add_const b
  have hsq : (fun t : ℝ ↦ (a * t + b) ^ 2) = (fun t ↦ a * t + b) * (fun t ↦ a * t + b) :=
    funext fun t ↦ sq _
  rw [hsq]
  exact (hd.mul hd).congr_deriv (by ring)

private lemma hasDerivAt_sq_lin_right (a b x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ (t * a + b) ^ 2) (2 * a * (x * a + b)) x := by
  have hd : HasDerivAt (fun t : ℝ ↦ t * a + b) a x := by
    simpa using ((hasDerivAt_id x).mul_const a).add_const b
  have hsq : (fun t : ℝ ↦ (t * a + b) ^ 2) = (fun t ↦ t * a + b) * (fun t ↦ t * a + b) :=
    funext fun t ↦ sq _
  rw [hsq]
  exact (hd.mul hd).congr_deriv (by ring)

private lemma hasDerivAt_quad3 (c₀ a b c u v x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ c₀ + (t + a) ^ 2 + (u * t + b) ^ 2 + (v * t + c) ^ 2)
      (2 * ((x + a) + u * (u * x + b) + v * (v * x + c))) x := by
  have h1 := (hasDerivAt_const x c₀).add (hasDerivAt_sq_lin 1 a x)
  have h2 := (h1.add (hasDerivAt_sq_lin u b x)).add (hasDerivAt_sq_lin v c x)
  refine (h2.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ ?_)).congr_deriv (by ring)
  dsimp only [Pi.add_apply]
  ring

private lemma hasDerivAt_quad6 (c₀ c₁ y₁ y₂ y₃ y₄ y₅ x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ c₀ + (t - 1 / 2) ^ 2 + (t * y₁ - 1 / 2) ^ 2 + (t * y₂ - 1) ^ 2 +
        (t * y₃) ^ 2 + (t * y₄ + 1 / 2) ^ 2 + (t * y₅ + 1) ^ 2 + c₁)
      (2 * ((x - 1 / 2) + y₁ * (x * y₁ - 1 / 2) + y₂ * (x * y₂ - 1) +
        y₃ * (x * y₃) + y₄ * (x * y₄ + 1 / 2) + y₅ * (x * y₅ + 1))) x := by
  have h0 := (hasDerivAt_const x c₀).add (hasDerivAt_sq_lin_right 1 (-1 / 2) x)
  have h1 := (h0.add (hasDerivAt_sq_lin_right y₁ (-1 / 2) x)).add
    (hasDerivAt_sq_lin_right y₂ (-1) x)
  have h2 := (h1.add (hasDerivAt_sq_lin_right y₃ 0 x)).add (hasDerivAt_sq_lin_right y₄ (1 / 2) x)
  have h3 := (h2.add (hasDerivAt_sq_lin_right y₅ 1 x)).add (hasDerivAt_const x c₁)
  refine (h3.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ ?_)).congr_deriv (by ring)
  dsimp only [Pi.add_apply]
  ring

/-- Exact partial derivative verification for all 7 coordinates of `err27` against `grad27`. -/
theorem hasDerivAt_err27 (u v y₁ y₂ y₃ y₄ y₅ : ℝ) :
    HasDerivAt (fun t ↦ err27 t v y₁ y₂ y₃ y₄ y₅) (grad27 u v y₁ y₂ y₃ y₄ y₅ 0) u ∧
    HasDerivAt (fun t ↦ err27 u t y₁ y₂ y₃ y₄ y₅) (grad27 u v y₁ y₂ y₃ y₄ y₅ 1) v ∧
    HasDerivAt (fun t ↦ err27 u v t y₂ y₃ y₄ y₅) (grad27 u v y₁ y₂ y₃ y₄ y₅ 2) y₁ ∧
    HasDerivAt (fun t ↦ err27 u v y₁ t y₃ y₄ y₅) (grad27 u v y₁ y₂ y₃ y₄ y₅ 3) y₂ ∧
    HasDerivAt (fun t ↦ err27 u v y₁ y₂ t y₄ y₅) (grad27 u v y₁ y₂ y₃ y₄ y₅ 4) y₃ ∧
    HasDerivAt (fun t ↦ err27 u v y₁ y₂ y₃ t y₅) (grad27 u v y₁ y₂ y₃ y₄ y₅ 5) y₄ ∧
    HasDerivAt (fun t ↦ err27 u v y₁ y₂ y₃ y₄ t) (grad27 u v y₁ y₂ y₃ y₄ y₅ 6) y₅ := by
  simp only [err27_def, grad27_def, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (hasDerivAt_quad6
      ((y₁ + 1 / 2) ^ 2 + (y₂ + 1) ^ 2 + y₃ ^ 2 + (y₄ - 1 / 2) ^ 2 + (y₅ - 1) ^ 2)
      ((v - 1 / 2) ^ 2 + (v * y₁ - 1 / 2) ^ 2 + (v * y₂ - 1) ^ 2 + (v * y₃) ^ 2 +
        (v * y₄ + 1 / 2) ^ 2 + (v * y₅ + 1) ^ 2)
      y₁ y₂ y₃ y₄ y₅ u).congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ by ring)
      |>.congr_deriv (by ring)
  · exact (hasDerivAt_quad6
      ((y₁ + 1 / 2) ^ 2 + (y₂ + 1) ^ 2 + y₃ ^ 2 + (y₄ - 1 / 2) ^ 2 + (y₅ - 1) ^ 2 +
        (u - 1 / 2) ^ 2 + (u * y₁ - 1 / 2) ^ 2 + (u * y₂ - 1) ^ 2 + (u * y₃) ^ 2 +
        (u * y₄ + 1 / 2) ^ 2 + (u * y₅ + 1) ^ 2)
      0 y₁ y₂ y₃ y₄ y₅ v).congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ by ring)
      |>.congr_deriv (by ring)
  · exact (hasDerivAt_quad3
      ((y₂ + 1) ^ 2 + y₃ ^ 2 + (y₄ - 1 / 2) ^ 2 + (y₅ - 1) ^ 2 +
        (u - 1 / 2) ^ 2 + (u * y₂ - 1) ^ 2 + (u * y₃) ^ 2 + (u * y₄ + 1 / 2) ^ 2 +
        (u * y₅ + 1) ^ 2 + (v - 1 / 2) ^ 2 + (v * y₂ - 1) ^ 2 + (v * y₃) ^ 2 +
        (v * y₄ + 1 / 2) ^ 2 + (v * y₅ + 1) ^ 2)
      (1 / 2) (-1 / 2) (-1 / 2) u v y₁).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun t ↦ by ring)
      |>.congr_deriv (by ring)
  · exact (hasDerivAt_quad3
      ((y₁ + 1 / 2) ^ 2 + y₃ ^ 2 + (y₄ - 1 / 2) ^ 2 + (y₅ - 1) ^ 2 +
        (u - 1 / 2) ^ 2 + (u * y₁ - 1 / 2) ^ 2 + (u * y₃) ^ 2 + (u * y₄ + 1 / 2) ^ 2 +
        (u * y₅ + 1) ^ 2 + (v - 1 / 2) ^ 2 + (v * y₁ - 1 / 2) ^ 2 + (v * y₃) ^ 2 +
        (v * y₄ + 1 / 2) ^ 2 + (v * y₅ + 1) ^ 2)
      1 (-1) (-1) u v y₂).congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ by ring)
      |>.congr_deriv (by ring)
  · exact (hasDerivAt_quad3
      ((y₁ + 1 / 2) ^ 2 + (y₂ + 1) ^ 2 + (y₄ - 1 / 2) ^ 2 + (y₅ - 1) ^ 2 +
        (u - 1 / 2) ^ 2 + (u * y₁ - 1 / 2) ^ 2 + (u * y₂ - 1) ^ 2 + (u * y₄ + 1 / 2) ^ 2 +
        (u * y₅ + 1) ^ 2 + (v - 1 / 2) ^ 2 + (v * y₁ - 1 / 2) ^ 2 + (v * y₂ - 1) ^ 2 +
        (v * y₄ + 1 / 2) ^ 2 + (v * y₅ + 1) ^ 2)
      0 0 0 u v y₃).congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ by ring)
      |>.congr_deriv (by ring)
  · exact (hasDerivAt_quad3
      ((y₁ + 1 / 2) ^ 2 + (y₂ + 1) ^ 2 + y₃ ^ 2 + (y₅ - 1) ^ 2 +
        (u - 1 / 2) ^ 2 + (u * y₁ - 1 / 2) ^ 2 + (u * y₂ - 1) ^ 2 + (u * y₃) ^ 2 +
        (u * y₅ + 1) ^ 2 + (v - 1 / 2) ^ 2 + (v * y₁ - 1 / 2) ^ 2 + (v * y₂ - 1) ^ 2 +
        (v * y₃) ^ 2 + (v * y₅ + 1) ^ 2)
      (-1 / 2) (1 / 2) (1 / 2) u v y₄).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun t ↦ by ring)
      |>.congr_deriv (by ring)
  · exact (hasDerivAt_quad3
      ((y₁ + 1 / 2) ^ 2 + (y₂ + 1) ^ 2 + y₃ ^ 2 + (y₄ - 1 / 2) ^ 2 +
        (u - 1 / 2) ^ 2 + (u * y₁ - 1 / 2) ^ 2 + (u * y₂ - 1) ^ 2 + (u * y₃) ^ 2 +
        (u * y₄ + 1 / 2) ^ 2 + (v - 1 / 2) ^ 2 + (v * y₁ - 1 / 2) ^ 2 + (v * y₂ - 1) ^ 2 +
        (v * y₃) ^ 2 + (v * y₄ + 1 / 2) ^ 2)
      (-1) 1 1 u v y₅).congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ by ring)
      |>.congr_deriv (by ring)

/-- Approximate paired matrix KPD verification on `exMat27`:
1. `V₂₇ = Ψᵀ *ᵥ V_c(exMat27)` has head index `6` (`1`-based `7`) and head value `2`.
2. Its true MDA monic factors are `(0, 1, 1/2, 1/2)` and `(1, -1/2, -1, 0, 1/2, 1)` with exact
   squared error `45 / 4` (`= 11.25`), whereas `(0, 1, -1, -1)` gives squared error `9 / 2`.
3. At `(-5223/10000, -5223/10000, -6614/10000, -13229/10000, 0, 6614/10000, 13229/10000)`,
   the squared error is strictly less than `283 / 100 < 45 / 4`, and the matrix residual
   `exMat27 - 2 • (B* ⊗ C*)` has squared Frobenius norm `4 * err27 ...`. -/
theorem example_matrix_kpd_approx :
    let V : Fin 24 → ℚ :=
      Matrix.transpose (matrixColShufflePsi 2 2 2 3 ℚ) *ᵥ colStackForm (m := 4) (n := 6) exMat27
    let V' : Fin (∏ s : Fin 2, (![4, 6] : Fin 2 → ℕ) s) → ℚ := V ∘ finCongr fin_prod_46
    let uStar : ℚ := -5223 / 10000
    let y₁Star : ℚ := -6614 / 10000
    let y₂Star : ℚ := -13229 / 10000
    let y₄Star : ℚ := 6614 / 10000
    let y₅Star : ℚ := 13229 / 10000
    let BStar : Matrix (Fin 2) (Fin 2) ℚ := Matrix.of ![![0, uStar], ![1, uStar]]
    let CStar : Matrix (Fin 2) (Fin 3) ℚ :=
      Matrix.of ![![1, y₂Star, y₄Star], ![y₁Star, 0, y₅Star]]
    (∃ hV' : V' ≠ 0,
      (headIndex V' hV').val = 6 ∧
      headVal V' hV' = 2 ∧
      Matrix.mdaMonicFactors V' hV' 0 = ![0, 1, 1 / 2, 1 / 2] ∧
      Matrix.mdaMonicFactors V' hV' 1 = ![1, -1 / 2, -1, 0, 1 / 2, 1]) ∧
    err27 (1 / 2 : ℚ) (1 / 2) (-1 / 2) (-1) 0 (1 / 2) 1 = 45 / 4 ∧
    err27 (-1 : ℚ) (-1) (-1 / 2) (-1) 0 (1 / 2) 1 = 9 / 2 ∧
    err27 uStar uStar y₁Star y₂Star 0 y₄Star y₅Star < 283 / 100 ∧
    (283 : ℚ) / 100 < 45 / 4 ∧
    colStackForm (exMat27 - (2 : ℚ) • Matrix.kroneckerReindex BStar CStar) ⬝ᵥ
      colStackForm (exMat27 - (2 : ℚ) • Matrix.kroneckerReindex BStar CStar) =
      4 * err27 uStar uStar y₁Star y₂Star 0 y₄Star y₅Star := by
  intro V V' uStar y₁Star y₂Star y₄Star y₅Star BStar CStar
  have hV_eq : V = (2 : ℚ) • exVec27 := by
    ext k
    simp only [V, exVec27_def, Pi.smul_apply, smul_eq_mul]
    ring
  have hV' : V' ≠ 0 := fun h ↦ by
    have h6 := congrFun h ⟨6, by rw [fin_prod_46]; decide⟩
    simp only [V', Function.comp_apply, hV_eq, Pi.smul_apply, smul_eq_mul, exVec27_eq,
      Pi.zero_apply] at h6
    norm_num at h6
  have hidx : headIndex V' hV' = ⟨6, by rw [fin_prod_46]; decide⟩ := by
    rw [headIndex_def, Matrix.vecHeadIndex_eq_iff]
    refine ⟨?_, fun j hj ↦ ?_⟩
    · simp only [V', Function.comp_apply, hV_eq, Pi.smul_apply, smul_eq_mul, exVec27_eq]
      norm_num
    · have hjv : j.val < 6 := by simpa [Fin.lt_def] using hj
      simp only [V', Function.comp_apply, hV_eq, Pi.smul_apply, smul_eq_mul, exVec27_eq]
      rcases j with ⟨jv, hj_lt⟩
      interval_cases jv <;> norm_num
  have hval : headVal V' hV' = 2 := by
    rw [headVal_def, hidx]
    simp only [V', Function.comp_apply, hV_eq, Pi.smul_apply, smul_eq_mul, exVec27_eq]
    norm_num
  have hmodes : Matrix.iteratedHeadModes V' hV' 0 = ⟨1, by decide⟩ ∧
      Matrix.iteratedHeadModes V' hV' 1 = ⟨0, by decide⟩ := by
    let eIdx : (s : Fin 2) → Fin (![4, 6] s)
      | 0 => ⟨1, by decide⟩
      | 1 => ⟨0, by decide⟩
    have henc : Matrix.lexMultiIndexEquiv (![4, 6] : Fin 2 → ℕ) eIdx =
        ⟨6, by rw [fin_prod_46]; decide⟩ := by
      ext
      rw [Matrix.lexMultiIndexEquiv_fin_two, finCongr_apply, Fin.val_cast,
        finProdFinEquiv_apply_val]
      simp [eIdx]
    have hpair : Matrix.iteratedHeadModes V' hV' = eIdx := by
      rw [Matrix.iteratedHeadModes_def, ← headIndex_def, hidx, ← henc, Equiv.symm_apply_apply]
    exact ⟨congrFun hpair 0, congrFun hpair 1⟩
  refine ⟨⟨hV', congrArg Fin.val hidx, hval, ?_, ?_⟩, ?_, ?_, ?_, by norm_num, ?_⟩
  · ext j
    rw [Matrix.mdaMonicFactors_apply, ← headVal_eq_vecHeadVal, hval]
    have hl : (Matrix.lexMultiIndexEquiv ![4, 6]
        (Function.update (Matrix.iteratedHeadModes V' hV') 0 j)).val = 6 * j.val := by
      rw [Matrix.lexMultiIndexEquiv_fin_two, finCongr_apply, Fin.val_cast,
        finProdFinEquiv_apply_val]
      simp [hmodes.2]
    rcases j with ⟨jv, hjlt⟩
    dsimp at hjlt
    interval_cases jv
    all_goals
      dsimp only [V', Function.comp_apply]
      rw [finCongr_eq_of_val fin_prod_46 _ (by simpa using hl) (by decide), hV_eq]
      simp only [exVec27_eq, Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one]
      norm_num
  · ext j
    rw [Matrix.mdaMonicFactors_apply, ← headVal_eq_vecHeadVal, hval]
    have hl : (Matrix.lexMultiIndexEquiv ![4, 6]
        (Function.update (Matrix.iteratedHeadModes V' hV') 1 j)).val = 6 + j.val := by
      rw [Matrix.lexMultiIndexEquiv_fin_two, finCongr_apply, Fin.val_cast,
        finProdFinEquiv_apply_val]
      simp [hmodes.1]
      omega
    rcases j with ⟨jv, hjlt⟩
    dsimp at hjlt
    interval_cases jv
    all_goals
      dsimp only [V', Function.comp_apply]
      rw [finCongr_eq_of_val fin_prod_46 _ (by simpa using hl) (by decide), hV_eq]
      simp only [exVec27_eq, Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one]
      norm_num
  · rw [err27_def]; norm_num
  · rw [err27_def]; norm_num
  · rw [err27_def]
    dsimp only [uStar, y₁Star, y₂Star, y₄Star, y₅Star]
    norm_num
  · have hiso := colStackForm_sub_kroneckerReindex_dotProduct exMat27 (2 : ℚ) BStar CStar
    dsimp only at hiso
    rw [hiso, err27_eq_dotProduct]
    have hBcol : colStackForm BStar = ![0, 1, uStar, uStar] := by
      ext k
      simp only [colStackForm_apply]
      fin_cases k <;> norm_num [BStar, finProdFinEquiv, Fin.divNat, Fin.modNat]
    have hCcol : colStackForm CStar = ![1, y₁Star, y₂Star, 0, y₄Star, y₅Star] := by
      ext k
      simp only [colStackForm_apply]
      fin_cases k <;> norm_num [CStar, finProdFinEquiv, Fin.divNat, Fin.modNat]
    have hv : (Matrix.transpose (matrixColShufflePsi 2 2 2 3 ℚ) *ᵥ
          (colStackForm (m := 4) (n := 6) exMat27 ∘ finCongr (Nat.mul_assoc (2 * 3) 2 2)) -
          (2 : ℚ) • (Matrix.vecKronecker (colStackForm BStar) (colStackForm CStar) ∘
            finCongr (Nat.mul_assoc (2 * 2) 3 2))) =
        (2 : ℚ) • (exVec27 -
          Matrix.vecKronecker ![0, 1, uStar, uStar] ![1, y₁Star, y₂Star, 0, y₄Star, y₅Star]) := by
      rw [hBcol, hCcol]
      ext k
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Function.comp_apply,
        finCongr_apply, Fin.cast_refl]
      change V k - 2 * Matrix.vecKronecker ![0, 1, uStar, uStar]
          ![1, y₁Star, y₂Star, 0, y₄Star, y₅Star] k =
        2 * (exVec27 k - Matrix.vecKronecker ![0, 1, uStar, uStar]
          ![1, y₁Star, y₂Star, 0, y₄Star, y₅Star] k)
      rw [hV_eq, Pi.smul_apply, smul_eq_mul]
      ring
    rw [hv, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul]
    ring

/-- Finite-sum matrix KPD telescoping identity: iterating residual subtraction
`R (k + 1) = R k - c k • (B k ⊗ C k)` expresses `N` as a finite sum of `r` rank-1 Kronecker
terms plus the `r`-th residual `R r`. -/
theorem matrixFiniteSum_telescope {R : Type*} [Ring R] {m n p q : ℕ}
    (N : Matrix (Fin (m * p)) (Fin (n * q)) R)
    (c : ℕ → R) (B : ℕ → Matrix (Fin m) (Fin n) R) (C : ℕ → Matrix (Fin p) (Fin q) R)
    (res : ℕ → Matrix (Fin (m * p)) (Fin (n * q)) R)
    (h0 : res 0 = N)
    (hstep : ∀ k : ℕ, res (k + 1) = res k - c k • Matrix.kroneckerReindex (B k) (C k))
    (r : ℕ) :
    N = (∑ k ∈ Finset.range r, c k • Matrix.kroneckerReindex (B k) (C k)) + res r := by
  induction r with
  | zero => simp [h0]
  | succ r ih =>
    rw [Finset.sum_range_succ, add_assoc]
    have hadd : c r • Matrix.kroneckerReindex (B r) (C r) + res (r + 1) = res r := by
      rw [hstep r, add_sub_cancel]
    rw [hadd]
    exact ih

end Examples

end Papers.arxiv_2509_22373
