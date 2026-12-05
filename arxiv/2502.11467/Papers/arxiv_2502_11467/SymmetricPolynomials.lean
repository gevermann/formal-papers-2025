module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Naoki Takeshita, Masaaki Imaizumi,
   "Approximation of Permutation Invariant Polynomials by Transformers: Efficient Construction
   in Column-Size", arXiv:2502.11467 (v1), https://arxiv.org/abs/2502.11467. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.MvPolynomial.Rename
public import Mathlib.Data.Fintype.Perm
public import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs
public import Papers.arxiv_2502_11467.Defs

/-!
# Symmetric Polynomials and Monomial Column-Symmetric Polynomials

This module formalizes vector symmetric polynomials, matrix column-symmetric polynomials,
monomial column-symmetric polynomials, worked examples, and their recursive product-expansion
identity from `arXiv:2502.11467v1` (*Approximation of Permutation Invariant Polynomials by
Transformers: Efficient Construction in Column-Size* by Naoki Takeshita and Masaaki Imaizumi),
in Lean with standard axioms.

## Main declarations

- Section 2.2 vector symmetric polynomials (Definition 3):
  - `IsPermInvariant`, `IsSymmetricPoly` (alias for `MvPolynomial.IsSymmetric`),
    `IsSymmetricDegPoly`, `isPermInvariant_eval_of_isSymmetricPoly`
  - Benchmark examples `exSymVec`, `isPermInvariant_exSymVec`, `exNonSymVec`,
    `not_isPermInvariant_exNonSymVec`
- Section 2.2 & Section 3 matrix column-symmetric polynomials (Definition 4 and positive
  coefficient norm identity):
  - `IsColPermInvariant`, `evalMatrixPoly`, `renameColPerm`, `evalMatrixPoly_renameColPerm`
  - `IsColSymmetricPoly`, `IsColSymmetricDegPoly`, `IsColSymmetricExactDegPoly`,
    `isColPermInvariant_evalMatrixPoly`
  - `HasNonnegCoeffs`, `HasPosSupportCoeffs`, `hasNonnegCoeffs_iff_hasPosSupportCoeffs`
  - `evalMatrixPoly_onesMatrix`, `evalMatrixPoly_nonneg_of_inUnitCube`,
    `evalMatrixPoly_le_onesMatrix_of_inUnitCube`,
    `abs_evalMatrixPoly_le_onesMatrix_of_inUnitCube`
- Section 4.1 monomial symmetric and monomial column-symmetric polynomials (Definitions 5 and 6,
  Examples 3 and 4):
  - `monomialSymVec`, `isPermInvariant_monomialSymVec`
  - `monomialColSym`, `vecMonomialPoly`, `monomialColSymPoly`,
    `evalMatrixPoly_vecMonomialPoly`, `evalMatrixPoly_monomialColSymPoly`,
    `isColSymmetricPoly_monomialColSymPoly`, `isColPermInvariant_monomialColSym`
  - `monomialColSym_of_gt`, `monomialColSym_zero_rank`, `monomialColSym_rank_one`,
    `monomialColSym_onesMatrix`, `monomialColSym_nonneg`, `monomialColSym_le_descFactorial`
  - `ex_monomialColSym_equal`, `ex_monomialColSym_distinct`
- Section 7 recursive expansion of rank-$(r+1)$ monomial column-symmetric polynomials
  (Lemma 6, `\label{lm6}`):
  - `monomialColSym_snoc`

## Source correspondence

- Section 2.2 (`\label{sec2.2}`), Definition 3 and Definition 4, lines 214–228 of `main.tex`.
- Section 3 (`\label{sec3}`), $L^\infty$ norm identity on $[0, 1]^{d \times n}$ for
  positive-coefficient polynomials, line 242 of `main.tex`.
- Section 4.1, Definition 5, Definition 6, and worked examples (including Figure 2),
  lines 295–349 of `main.tex`.
- Section 7 (`\label{sec5}`), Lemma 6 (`\label{lm6}`), lines 656–703 of `main.tex`.
-/

public section

noncomputable section

namespace Papers.arxiv_2502_11467

open scoped BigOperators

/-! ## Section 2.2: Vector Symmetric Polynomials -/

/-- A function $f : \mathbb{R}^n \to \alpha$ is permutation invariant if
$f(x_{\sigma(1)}, \dots, x_{\sigma(n)}) = f(x_1, \dots, x_n)$ for all $\sigma \in S_n$. -/
def IsPermInvariant {n : ℕ} {α : Type*} (f : (Fin n → ℝ) → α) : Prop :=
  ∀ (σ : Equiv.Perm (Fin n)) (x : Fin n → ℝ), f (x ∘ σ) = f x

theorem isPermInvariant_def {n : ℕ} {α : Type*} (f : (Fin n → ℝ) → α) :
    IsPermInvariant f ↔ ∀ (σ : Equiv.Perm (Fin n)) (x : Fin n → ℝ), f (x ∘ σ) = f x := by
  rfl

/-- A multivariate polynomial $P \in \mathbb{R}[x_1, \dots, x_n]$ is symmetric if it is invariant
under renaming variables by any permutation $\sigma \in S_n$ (using Mathlib's canonical
`MvPolynomial.IsSymmetric`). -/
abbrev IsSymmetricPoly {n : ℕ} (P : MvPolynomial (Fin n) ℝ) : Prop :=
  MvPolynomial.IsSymmetric P

theorem isSymmetricPoly_def {n : ℕ} (P : MvPolynomial (Fin n) ℝ) :
    IsSymmetricPoly P ↔ ∀ σ : Equiv.Perm (Fin n), MvPolynomial.rename σ P = P := by
  rfl

/-- A multivariate polynomial $P \in \mathbb{R}[x_1, \dots, x_n]$ is a symmetric degree-$s$
polynomial if it is symmetric and has total degree $s$. -/
def IsSymmetricDegPoly {n : ℕ} (s : ℕ) (P : MvPolynomial (Fin n) ℝ) : Prop :=
  IsSymmetricPoly P ∧ P.totalDegree = s

theorem isSymmetricDegPoly_def {n : ℕ} (s : ℕ) (P : MvPolynomial (Fin n) ℝ) :
    IsSymmetricDegPoly s P ↔ IsSymmetricPoly P ∧ P.totalDegree = s := by
  rfl

/-- Evaluating a symmetric polynomial $P \in \mathbb{R}[x_1, \dots, x_n]$ yields a permutation
invariant function on $\mathbb{R}^n$. -/
theorem isPermInvariant_eval_of_isSymmetricPoly {n : ℕ} {P : MvPolynomial (Fin n) ℝ}
    (hP : IsSymmetricPoly P) :
    IsPermInvariant (fun x : Fin n → ℝ ↦ MvPolynomial.eval x P) := by
  intro σ x
  calc
    MvPolynomial.eval (x ∘ σ) P
        = MvPolynomial.eval x (MvPolynomial.rename σ P) :=
          (MvPolynomial.eval_rename σ x P).symm
    _ = MvPolynomial.eval x P := by rw [hP σ]

/-- The benchmark symmetric polynomial
$x_1^2 x_2 x_3 + x_2^2 x_1 x_3 + x_3^2 x_1 x_2 + 4(x_1 + x_2 + x_3)$ on $\mathbb{R}^3$. -/
def exSymVec (x : Fin 3 → ℝ) : ℝ :=
  (x 0) ^ 2 * x 1 * x 2 + (x 1) ^ 2 * x 0 * x 2 + (x 2) ^ 2 * x 0 * x 1 +
    4 * (x 0 + x 1 + x 2)

private theorem exSymVec_eq_prod_mul_sum (x : Fin 3 → ℝ) :
    exSymVec x = (∏ i : Fin 3, x i) * (∑ i : Fin 3, x i) + 4 * (∑ i : Fin 3, x i) := by
  simp only [exSymVec, Fin.prod_univ_three, Fin.sum_univ_three]
  ring

/-- The polynomial $x_1^2 x_2 x_3 + x_2^2 x_1 x_3 + x_3^2 x_1 x_2 + 4(x_1 + x_2 + x_3)$ is
permutation invariant on $\mathbb{R}^3$. -/
theorem isPermInvariant_exSymVec : IsPermInvariant exSymVec := by
  intro σ x
  rw [exSymVec_eq_prod_mul_sum, exSymVec_eq_prod_mul_sum]
  have hprod : (∏ i : Fin 3, (x ∘ σ) i) = ∏ i : Fin 3, x i := Equiv.prod_comp σ x
  have hsum : (∑ i : Fin 3, (x ∘ σ) i) = ∑ i : Fin 3, x i := Equiv.sum_comp σ x
  rw [hprod, hsum]

/-- The benchmark non-symmetric polynomial $f(x_1, x_2, x_3) = x_1^2 + x_2 + x_3$ on
$\mathbb{R}^3$. -/
def exNonSymVec (x : Fin 3 → ℝ) : ℝ :=
  (x 0) ^ 2 + x 1 + x 2

/-- The polynomial $f(x_1, x_2, x_3) = x_1^2 + x_2 + x_3$ is not permutation invariant on
$\mathbb{R}^3$. -/
theorem not_isPermInvariant_exNonSymVec : ¬ IsPermInvariant exNonSymVec := by
  intro h
  have hswap := h (Equiv.swap 0 1) ![2, 0, 0]
  have h2 : (Equiv.swap (0 : Fin 3) 1) 2 = 2 := by decide
  norm_num [exNonSymVec, Function.comp_def, Equiv.swap_apply_left, Equiv.swap_apply_right,
    h2] at hswap

/-! ## Section 2.2 & Section 3: Matrix Column-Symmetric Polynomials -/

/-- A function $f : \mathbb{R}^{d \times n} \to \alpha$ on $d \times n$ matrices is column
permutation invariant if $f(\boldsymbol{x}_{\sigma(1)}, \dots, \boldsymbol{x}_{\sigma(n)}) =
f(\boldsymbol{x}_1, \dots, \boldsymbol{x}_n)$ for every column permutation $\sigma \in S_n$. -/
def IsColPermInvariant {d n : ℕ} {α : Type*} (f : Matrix (Fin d) (Fin n) ℝ → α) : Prop :=
  ∀ (σ : Equiv.Perm (Fin n)) (X : Matrix (Fin d) (Fin n) ℝ), f (permuteCols σ X) = f X

theorem isColPermInvariant_def {d n : ℕ} {α : Type*} (f : Matrix (Fin d) (Fin n) ℝ → α) :
    IsColPermInvariant f ↔
      ∀ (σ : Equiv.Perm (Fin n)) (X : Matrix (Fin d) (Fin n) ℝ), f (permuteCols σ X) = f X := by
  rfl

/-- Evaluation of a multivariate polynomial $P \in \mathbb{R}[x_{i, j}]_{i \in [d], j \in [n]}$ at
a matrix $\boldsymbol{X} \in \mathbb{R}^{d \times n}$. -/
def evalMatrixPoly {d n : ℕ} (P : MvPolynomial (Fin d × Fin n) ℝ)
    (X : Matrix (Fin d) (Fin n) ℝ) : ℝ :=
  MvPolynomial.eval (fun ij : Fin d × Fin n ↦ X ij.1 ij.2) P

theorem evalMatrixPoly_def {d n : ℕ} (P : MvPolynomial (Fin d × Fin n) ℝ)
    (X : Matrix (Fin d) (Fin n) ℝ) :
    evalMatrixPoly P X = MvPolynomial.eval (fun ij : Fin d × Fin n ↦ X ij.1 ij.2) P := by
  rfl

@[simp]
theorem evalMatrixPoly_C {d n : ℕ} (c : ℝ) (X : Matrix (Fin d) (Fin n) ℝ) :
    evalMatrixPoly (MvPolynomial.C c) X = c := by
  simp [evalMatrixPoly]

@[simp]
theorem evalMatrixPoly_X {d n : ℕ} (ij : Fin d × Fin n) (X : Matrix (Fin d) (Fin n) ℝ) :
    evalMatrixPoly (MvPolynomial.X ij) X = X ij.1 ij.2 := by
  simp [evalMatrixPoly]

@[simp]
theorem evalMatrixPoly_zero {d n : ℕ} (X : Matrix (Fin d) (Fin n) ℝ) :
    evalMatrixPoly 0 X = 0 := by
  simp [evalMatrixPoly]

@[simp]
theorem evalMatrixPoly_one {d n : ℕ} (X : Matrix (Fin d) (Fin n) ℝ) :
    evalMatrixPoly 1 X = 1 := by
  simp [evalMatrixPoly]

@[simp]
theorem evalMatrixPoly_add {d n : ℕ} (P Q : MvPolynomial (Fin d × Fin n) ℝ)
    (X : Matrix (Fin d) (Fin n) ℝ) :
    evalMatrixPoly (P + Q) X = evalMatrixPoly P X + evalMatrixPoly Q X := by
  simp [evalMatrixPoly]

@[simp]
theorem evalMatrixPoly_sub {d n : ℕ} (P Q : MvPolynomial (Fin d × Fin n) ℝ)
    (X : Matrix (Fin d) (Fin n) ℝ) :
    evalMatrixPoly (P - Q) X = evalMatrixPoly P X - evalMatrixPoly Q X := by
  simp [evalMatrixPoly]

@[simp]
theorem evalMatrixPoly_mul {d n : ℕ} (P Q : MvPolynomial (Fin d × Fin n) ℝ)
    (X : Matrix (Fin d) (Fin n) ℝ) :
    evalMatrixPoly (P * Q) X = evalMatrixPoly P X * evalMatrixPoly Q X := by
  simp [evalMatrixPoly]

@[simp]
theorem evalMatrixPoly_pow {d n : ℕ} (P : MvPolynomial (Fin d × Fin n) ℝ) (k : ℕ)
    (X : Matrix (Fin d) (Fin n) ℝ) :
    evalMatrixPoly (P ^ k) X = (evalMatrixPoly P X) ^ k := by
  simp [evalMatrixPoly]

@[simp]
theorem evalMatrixPoly_sum {d n : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → MvPolynomial (Fin d × Fin n) ℝ) (X : Matrix (Fin d) (Fin n) ℝ) :
    evalMatrixPoly (∑ i ∈ s, f i) X = ∑ i ∈ s, evalMatrixPoly (f i) X := by
  simp [evalMatrixPoly, map_sum]

@[simp]
theorem evalMatrixPoly_prod {d n : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → MvPolynomial (Fin d × Fin n) ℝ) (X : Matrix (Fin d) (Fin n) ℝ) :
    evalMatrixPoly (∏ i ∈ s, f i) X = ∏ i ∈ s, evalMatrixPoly (f i) X := by
  simp [evalMatrixPoly, map_prod]

/-- Action of a column permutation $\sigma \in S_n$ on a matrix polynomial
$P \in \mathbb{R}[x_{i, j}]_{i \in [d], j \in [n]}$, renaming each variable $x_{i, j}$ to
$x_{i, \sigma(j)}$. -/
def renameColPerm {d n : ℕ} (σ : Equiv.Perm (Fin n))
    (P : MvPolynomial (Fin d × Fin n) ℝ) : MvPolynomial (Fin d × Fin n) ℝ :=
  MvPolynomial.rename (Equiv.prodCongr (Equiv.refl (Fin d)) σ) P

theorem renameColPerm_def {d n : ℕ} (σ : Equiv.Perm (Fin n))
    (P : MvPolynomial (Fin d × Fin n) ℝ) :
    renameColPerm σ P = MvPolynomial.rename (Equiv.prodCongr (Equiv.refl (Fin d)) σ) P := by
  rfl

@[simp]
theorem renameColPerm_C {d n : ℕ} (σ : Equiv.Perm (Fin n)) (c : ℝ) :
    renameColPerm (d := d) σ (MvPolynomial.C c) = MvPolynomial.C c := by
  simp [renameColPerm]

@[simp]
theorem renameColPerm_X {d n : ℕ} (σ : Equiv.Perm (Fin n)) (ij : Fin d × Fin n) :
    renameColPerm σ (MvPolynomial.X ij) = MvPolynomial.X (ij.1, σ ij.2) := by
  rcases ij with ⟨i, j⟩
  simp [renameColPerm]

@[simp]
theorem renameColPerm_zero {d n : ℕ} (σ : Equiv.Perm (Fin n)) :
    renameColPerm (d := d) σ 0 = 0 := by
  simp [renameColPerm]

@[simp]
theorem renameColPerm_one {d n : ℕ} (σ : Equiv.Perm (Fin n)) :
    renameColPerm (d := d) σ 1 = 1 := by
  simp [renameColPerm]

@[simp]
theorem renameColPerm_add {d n : ℕ} (σ : Equiv.Perm (Fin n))
    (P Q : MvPolynomial (Fin d × Fin n) ℝ) :
    renameColPerm σ (P + Q) = renameColPerm σ P + renameColPerm σ Q := by
  simp [renameColPerm]

@[simp]
theorem renameColPerm_mul {d n : ℕ} (σ : Equiv.Perm (Fin n))
    (P Q : MvPolynomial (Fin d × Fin n) ℝ) :
    renameColPerm σ (P * Q) = renameColPerm σ P * renameColPerm σ Q := by
  simp [renameColPerm]

@[simp]
theorem renameColPerm_pow {d n : ℕ} (σ : Equiv.Perm (Fin n))
    (P : MvPolynomial (Fin d × Fin n) ℝ) (k : ℕ) :
    renameColPerm σ (P ^ k) = (renameColPerm σ P) ^ k := by
  simp [renameColPerm]

@[simp]
theorem renameColPerm_sum {d n : ℕ} {ι : Type*} (σ : Equiv.Perm (Fin n))
    (s : Finset ι) (f : ι → MvPolynomial (Fin d × Fin n) ℝ) :
    renameColPerm σ (∑ i ∈ s, f i) = ∑ i ∈ s, renameColPerm σ (f i) := by
  simp [renameColPerm, map_sum]

@[simp]
theorem renameColPerm_prod {d n : ℕ} {ι : Type*} (σ : Equiv.Perm (Fin n))
    (s : Finset ι) (f : ι → MvPolynomial (Fin d × Fin n) ℝ) :
    renameColPerm σ (∏ i ∈ s, f i) = ∏ i ∈ s, renameColPerm σ (f i) := by
  simp [renameColPerm, map_prod]

/-- Evaluating a column-permuted polynomial `renameColPerm σ P` at `X` coincides with evaluating
`P` at `permuteCols σ X`. -/
@[simp]
theorem evalMatrixPoly_renameColPerm {d n : ℕ} (σ : Equiv.Perm (Fin n))
    (P : MvPolynomial (Fin d × Fin n) ℝ) (X : Matrix (Fin d) (Fin n) ℝ) :
    evalMatrixPoly (renameColPerm σ P) X = evalMatrixPoly P (permuteCols σ X) := by
  simp [evalMatrixPoly, renameColPerm, MvPolynomial.eval_rename, Function.comp_def]

/-- A matrix polynomial $P \in \mathbb{R}[x_{i, j}]_{i \in [d], j \in [n]}$ is column-symmetric if
it is invariant under all column permutations $\sigma \in S_n$. -/
def IsColSymmetricPoly {d n : ℕ} (P : MvPolynomial (Fin d × Fin n) ℝ) : Prop :=
  ∀ σ : Equiv.Perm (Fin n), renameColPerm σ P = P

theorem isColSymmetricPoly_def {d n : ℕ} (P : MvPolynomial (Fin d × Fin n) ℝ) :
    IsColSymmetricPoly P ↔ ∀ σ : Equiv.Perm (Fin n), renameColPerm σ P = P := by
  rfl

/-- A matrix polynomial $P$ is a column-symmetric polynomial of degree at most $s$ if it is
column-symmetric and its total degree is at most $s$. -/
def IsColSymmetricDegPoly {d n : ℕ} (s : ℕ) (P : MvPolynomial (Fin d × Fin n) ℝ) : Prop :=
  IsColSymmetricPoly P ∧ P.totalDegree ≤ s

theorem isColSymmetricDegPoly_def {d n : ℕ} (s : ℕ) (P : MvPolynomial (Fin d × Fin n) ℝ) :
    IsColSymmetricDegPoly s P ↔ IsColSymmetricPoly P ∧ P.totalDegree ≤ s := by
  rfl

/-- A matrix polynomial $P$ is a column-symmetric polynomial of exact degree $s$ if it is
column-symmetric and its total degree equals $s$. -/
def IsColSymmetricExactDegPoly {d n : ℕ} (s : ℕ) (P : MvPolynomial (Fin d × Fin n) ℝ) : Prop :=
  IsColSymmetricPoly P ∧ P.totalDegree = s

theorem isColSymmetricExactDegPoly_def {d n : ℕ} (s : ℕ) (P : MvPolynomial (Fin d × Fin n) ℝ) :
    IsColSymmetricExactDegPoly s P ↔ IsColSymmetricPoly P ∧ P.totalDegree = s := by
  rfl

/-- Evaluating a column-symmetric polynomial yields a column-permutation-invariant function on
matrices. -/
theorem isColPermInvariant_evalMatrixPoly {d n : ℕ} {P : MvPolynomial (Fin d × Fin n) ℝ}
    (hP : IsColSymmetricPoly P) :
    IsColPermInvariant (evalMatrixPoly P) := by
  intro σ X
  rw [← evalMatrixPoly_renameColPerm, hP σ]

/-- Predicate stating that all coefficients of a multivariate polynomial $P$ are non-negative. -/
def HasNonnegCoeffs {σ : Type*} (P : MvPolynomial σ ℝ) : Prop :=
  ∀ e, 0 ≤ P.coeff e

theorem hasNonnegCoeffs_def {σ : Type*} (P : MvPolynomial σ ℝ) :
    HasNonnegCoeffs P ↔ ∀ e, 0 ≤ P.coeff e := by
  rfl

/-- Predicate stating that every monomial occurring in the support of $P$ has strictly positive
coefficient. -/
def HasPosSupportCoeffs {σ : Type*} (P : MvPolynomial σ ℝ) : Prop :=
  ∀ e ∈ P.support, 0 < P.coeff e

theorem hasPosSupportCoeffs_def {σ : Type*} (P : MvPolynomial σ ℝ) :
    HasPosSupportCoeffs P ↔ ∀ e ∈ P.support, 0 < P.coeff e := by
  rfl

/-- Having non-negative coefficients everywhere is equivalent to having strictly positive
coefficients on all terms in `P.support`. -/
theorem hasNonnegCoeffs_iff_hasPosSupportCoeffs {σ : Type*} (P : MvPolynomial σ ℝ) :
    HasNonnegCoeffs P ↔ HasPosSupportCoeffs P := by
  constructor
  · intro h e he
    have hne : P.coeff e ≠ 0 := MvPolynomial.mem_support_iff.mp he
    exact lt_of_le_of_ne (h e) (Ne.symm hne)
  · intro h e
    by_cases he : e ∈ P.support
    · exact le_of_lt (h e he)
    · have hzero : P.coeff e = 0 := MvPolynomial.notMem_support_iff.mp he
      rw [hzero]

/-- Evaluating a matrix polynomial $P$ at the all-ones matrix $\boldsymbol{1}_{d \times n}$ equals
the sum of its coefficients over `P.support`. -/
theorem evalMatrixPoly_onesMatrix {d n : ℕ} (P : MvPolynomial (Fin d × Fin n) ℝ) :
    evalMatrixPoly P (onesMatrix d n) = ∑ e ∈ P.support, P.coeff e := by
  rw [evalMatrixPoly, MvPolynomial.eval_eq]
  refine Finset.sum_congr rfl (fun e _ ↦ ?_)
  simp

/-- A matrix polynomial with non-negative coefficients takes non-negative values on the unit cube
$[0, 1]^{d \times n}$. -/
theorem evalMatrixPoly_nonneg_of_inUnitCube {d n : ℕ} {P : MvPolynomial (Fin d × Fin n) ℝ}
    (hP : HasNonnegCoeffs P) {X : Matrix (Fin d) (Fin n) ℝ} (hX : InUnitCube X) :
    0 ≤ evalMatrixPoly P X := by
  rw [inUnitCube_def] at hX
  rw [evalMatrixPoly, MvPolynomial.eval_eq]
  refine Finset.sum_nonneg (fun e _ ↦ ?_)
  refine mul_nonneg (hP e) ?_
  exact Finset.prod_nonneg (fun ij _ ↦ pow_nonneg (hX ij.1 ij.2).1 (e ij))

/-- On the unit cube $[0, 1]^{d \times n}$, any matrix polynomial with non-negative coefficients is
bounded above by its value at $\boldsymbol{1}_{d \times n}$. -/
theorem evalMatrixPoly_le_onesMatrix_of_inUnitCube {d n : ℕ} {P : MvPolynomial (Fin d × Fin n) ℝ}
    (hP : HasNonnegCoeffs P) {X : Matrix (Fin d) (Fin n) ℝ} (hX : InUnitCube X) :
    evalMatrixPoly P X ≤ evalMatrixPoly P (onesMatrix d n) := by
  rw [inUnitCube_def] at hX
  rw [evalMatrixPoly_onesMatrix, evalMatrixPoly, MvPolynomial.eval_eq]
  refine Finset.sum_le_sum (fun e _ ↦ ?_)
  have hprod : (∏ ij ∈ e.support, (X ij.1 ij.2) ^ (e ij)) ≤ 1 :=
    Finset.prod_le_one₀ (fun ij _ ↦ pow_nonneg (hX ij.1 ij.2).1 (e ij))
      (fun ij _ ↦ pow_le_one₀ (hX ij.1 ij.2).1 (hX ij.1 ij.2).2)
  calc
    P.coeff e * (∏ ij ∈ e.support, (X ij.1 ij.2) ^ (e ij))
        ≤ P.coeff e * 1 := mul_le_mul_of_nonneg_left hprod (hP e)
    _ = P.coeff e := mul_one _

/-- For a matrix polynomial with non-negative coefficients, its absolute value on
$[0, 1]^{d \times n}$ is bounded by its value at $\boldsymbol{1}_{d \times n}$. -/
theorem abs_evalMatrixPoly_le_onesMatrix_of_inUnitCube {d n : ℕ}
    {P : MvPolynomial (Fin d × Fin n) ℝ} (hP : HasNonnegCoeffs P)
    {X : Matrix (Fin d) (Fin n) ℝ} (hX : InUnitCube X) :
    |evalMatrixPoly P X| ≤ evalMatrixPoly P (onesMatrix d n) := by
  rw [abs_of_nonneg (evalMatrixPoly_nonneg_of_inUnitCube hP hX)]
  exact evalMatrixPoly_le_onesMatrix_of_inUnitCube hP hX

/-! ## Section 4.1: Monomial Column-Symmetric Polynomials -/

/-- The vector monomial symmetric polynomial
$\sum_{\sigma \in S_n} \boldsymbol{x}_{\sigma}^{\alpha}$ associated to an exponent tuple
$\alpha \in \mathbb{N}^n$. -/
def monomialSymVec {n : ℕ} (α : Fin n → ℕ) (x : Fin n → ℝ) : ℝ :=
  ∑ σ : Equiv.Perm (Fin n), vecMonomial (x ∘ σ) α

theorem monomialSymVec_def {n : ℕ} (α : Fin n → ℕ) (x : Fin n → ℝ) :
    monomialSymVec α x = ∑ σ : Equiv.Perm (Fin n), vecMonomial (x ∘ σ) α := by
  rfl

/-- Every vector monomial symmetric polynomial is permutation invariant. -/
theorem isPermInvariant_monomialSymVec {n : ℕ} (α : Fin n → ℕ) :
    IsPermInvariant (monomialSymVec α) := by
  intro τ x
  simp only [monomialSymVec]
  have hcomp : ∀ σ : Equiv.Perm (Fin n), (x ∘ τ) ∘ σ = x ∘ (τ * σ) := fun _ ↦ rfl
  simp_rw [hcomp]
  exact Equiv.sum_comp (Equiv.mulLeft τ) (fun σ ↦ vecMonomial (x ∘ σ) α)

/-- The rank-$r$ monomial column-symmetric polynomial
$m_{\boldsymbol{p}_1, \dots, \boldsymbol{p}_r}(\boldsymbol{X})$ over
$\boldsymbol{X} = (\boldsymbol{x}_1, \dots, \boldsymbol{x}_n) \in \mathbb{R}^{d \times n}$,
defined as $\sum_{\sigma \in S_n} \frac{1}{(n-r)!}
\boldsymbol{x}_{\sigma(1)}^{\boldsymbol{p}_1} \cdots \boldsymbol{x}_{\sigma(r)}^{\boldsymbol{p}_r}$
when $r \le n$ and $0$ when $r > n$. -/
def monomialColSym {d n r : ℕ} (p : Fin r → Fin d → ℕ)
    (X : Matrix (Fin d) (Fin n) ℝ) : ℝ :=
  if h : r ≤ n then
    ∑ σ : Equiv.Perm (Fin n),
      (1 / ((n - r).factorial : ℝ)) *
        ∏ k : Fin r, vecMonomial (matrixCol X (σ ⟨k.1, Nat.lt_of_lt_of_le k.2 h⟩)) (p k)
  else 0

/-- The multivariate polynomial in $\mathbb{R}[x_{i, j}]_{i \in [d], j \in [n]}$ representing the
column monomial $\boldsymbol{x}_j^{\boldsymbol{\alpha}} = \prod_{i=1}^d x_{i, j}^{\alpha_i}$. -/
def vecMonomialPoly {d n : ℕ} (j : Fin n) (α : Fin d → ℕ) :
    MvPolynomial (Fin d × Fin n) ℝ :=
  ∏ i : Fin d, (MvPolynomial.X (i, j)) ^ (α i)

/-- The multivariate polynomial in $\mathbb{R}[x_{i, j}]_{i \in [d], j \in [n]}$ representing the
rank-$r$ monomial column-symmetric polynomial $m_{\boldsymbol{p}_1, \dots, \boldsymbol{p}_r}$. -/
def monomialColSymPoly {d n r : ℕ} (p : Fin r → Fin d → ℕ) :
    MvPolynomial (Fin d × Fin n) ℝ :=
  if h : r ≤ n then
    ∑ σ : Equiv.Perm (Fin n),
      MvPolynomial.C (1 / ((n - r).factorial : ℝ)) *
        ∏ k : Fin r, vecMonomialPoly (σ ⟨k.1, Nat.lt_of_lt_of_le k.2 h⟩) (p k)
  else 0

theorem vecMonomialPoly_def {d n : ℕ} (j : Fin n) (α : Fin d → ℕ) :
    vecMonomialPoly j α = ∏ i : Fin d, (MvPolynomial.X (i, j)) ^ (α i) := by rfl

theorem monomialColSymPoly_of_le {d n r : ℕ} (p : Fin r → Fin d → ℕ) (h : r ≤ n) :
    monomialColSymPoly (n := n) p =
      ∑ σ : Equiv.Perm (Fin n),
        MvPolynomial.C (1 / ((n - r).factorial : ℝ)) *
          ∏ k : Fin r, vecMonomialPoly (σ ⟨k.1, Nat.lt_of_lt_of_le k.2 h⟩) (p k) := by
  simp [monomialColSymPoly, h]

theorem monomialColSymPoly_of_gt {d n r : ℕ} (p : Fin r → Fin d → ℕ) (h : n < r) :
    monomialColSymPoly (n := n) p = 0 := by
  have hnot : ¬ (r ≤ n) := Nat.not_le.mpr h
  simp [monomialColSymPoly, hnot]

@[simp]
theorem evalMatrixPoly_vecMonomialPoly {d n : ℕ} (j : Fin n) (α : Fin d → ℕ)
    (X : Matrix (Fin d) (Fin n) ℝ) :
    evalMatrixPoly (vecMonomialPoly j α) X = vecMonomial (matrixCol X j) α := by
  simp [vecMonomialPoly, vecMonomial_def]

@[simp]
theorem renameColPerm_vecMonomialPoly {d n : ℕ} (σ : Equiv.Perm (Fin n))
    (j : Fin n) (α : Fin d → ℕ) :
    renameColPerm σ (vecMonomialPoly j α) = vecMonomialPoly (σ j) α := by
  simp [vecMonomialPoly]

@[simp]
theorem evalMatrixPoly_monomialColSymPoly {d n r : ℕ} (p : Fin r → Fin d → ℕ)
    (X : Matrix (Fin d) (Fin n) ℝ) :
    evalMatrixPoly (monomialColSymPoly p) X = monomialColSym p X := by
  by_cases h : r ≤ n <;> simp [monomialColSymPoly, monomialColSym, h]

/-- The polynomial representation `monomialColSymPoly p` is column-symmetric. -/
theorem isColSymmetricPoly_monomialColSymPoly {d n r : ℕ} (p : Fin r → Fin d → ℕ) :
    IsColSymmetricPoly (monomialColSymPoly (n := n) p) := by
  intro τ
  by_cases h : r ≤ n
  · simp only [monomialColSymPoly, h, ↓reduceDIte, renameColPerm_sum, renameColPerm_mul,
      renameColPerm_C, renameColPerm_prod, renameColPerm_vecMonomialPoly]
    exact Equiv.sum_comp (Equiv.mulLeft τ)
      (fun σ : Equiv.Perm (Fin n) ↦
        MvPolynomial.C (1 / ((n - r).factorial : ℝ)) *
          ∏ k : Fin r, vecMonomialPoly (σ ⟨k.1, Nat.lt_of_lt_of_le k.2 h⟩) (p k))
  · simp [monomialColSymPoly, h]

/-- Every rank-$r$ monomial column-symmetric polynomial is column permutation invariant. -/
theorem isColPermInvariant_monomialColSym {d n r : ℕ} (p : Fin r → Fin d → ℕ) :
    IsColPermInvariant (monomialColSym (n := n) p) := by
  intro σ X
  rw [← evalMatrixPoly_monomialColSymPoly, ← evalMatrixPoly_monomialColSymPoly]
  exact isColPermInvariant_evalMatrixPoly (isColSymmetricPoly_monomialColSymPoly p) σ X

theorem monomialColSym_of_le {d n r : ℕ} (p : Fin r → Fin d → ℕ)
    (X : Matrix (Fin d) (Fin n) ℝ) (h : r ≤ n) :
    monomialColSym p X =
      ∑ σ : Equiv.Perm (Fin n),
        (1 / ((n - r).factorial : ℝ)) *
          ∏ k : Fin r, vecMonomial (matrixCol X (σ ⟨k.1, Nat.lt_of_lt_of_le k.2 h⟩)) (p k) := by
  simp [monomialColSym, h]

/-- When $r > n$, the rank-$r$ monomial column-symmetric polynomial vanishes identically. -/
theorem monomialColSym_of_gt {d n r : ℕ} (p : Fin r → Fin d → ℕ)
    (X : Matrix (Fin d) (Fin n) ℝ) (h : n < r) :
    monomialColSym p X = 0 := by
  have hnot : ¬ (r ≤ n) := Nat.not_le.mpr h
  simp [monomialColSym, hnot]

/-- A rank-$0$ monomial column-symmetric polynomial evaluates identically to $1$. -/
@[simp]
theorem monomialColSym_zero_rank {d n : ℕ} (p : Fin 0 → Fin d → ℕ)
    (X : Matrix (Fin d) (Fin n) ℝ) :
    monomialColSym p X = 1 := by
  have hne : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  simp [monomialColSym, Fintype.card_perm, Fintype.card_fin, hne]

private theorem sum_perm_apply_eq {n : ℕ} (f : Fin n → ℝ) (j₀ : Fin n) :
    (∑ σ : Equiv.Perm (Fin n), f (σ j₀)) =
      ((n - 1).factorial : ℝ) * ∑ j : Fin n, f j := by
  have hswap : ∀ j : Fin n,
      (∑ σ : Equiv.Perm (Fin n), f (σ j)) = ∑ σ : Equiv.Perm (Fin n), f (σ j₀) := by
    intro j
    have hcomp :=
      Equiv.sum_comp (Equiv.mulRight (Equiv.swap j₀ j)) (fun σ : Equiv.Perm (Fin n) ↦ f (σ j₀))
    simpa [Equiv.Perm.mul_apply, Equiv.swap_apply_left] using hcomp
  have hmul :
      (n : ℝ) * (∑ σ : Equiv.Perm (Fin n), f (σ j₀)) =
        (n.factorial : ℝ) * ∑ j : Fin n, f j := by
    calc
      (n : ℝ) * (∑ σ : Equiv.Perm (Fin n), f (σ j₀))
          = ∑ j : Fin n, ∑ σ : Equiv.Perm (Fin n), f (σ j₀) := by simp
      _ = ∑ j : Fin n, ∑ σ : Equiv.Perm (Fin n), f (σ j) :=
          Finset.sum_congr rfl (fun j _ ↦ (hswap j).symm)
      _ = ∑ σ : Equiv.Perm (Fin n), ∑ j : Fin n, f (σ j) := Finset.sum_comm
      _ = ∑ σ : Equiv.Perm (Fin n), ∑ j : Fin n, f j :=
          Finset.sum_congr rfl (fun σ _ ↦ Equiv.sum_comp σ f)
      _ = (n.factorial : ℝ) * ∑ j : Fin n, f j := by
          simp [Fintype.card_perm, Fintype.card_fin]
  have hn : 0 < n := Fin.pos j₀
  have hfact : (n.factorial : ℝ) = (n : ℝ) * ((n - 1).factorial : ℝ) := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
    simp [Nat.factorial_succ]
  have hne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn)
  rw [hfact, mul_assoc] at hmul
  exact mul_left_cancel₀ hne hmul

/-- A rank-$1$ monomial column-symmetric polynomial equals the column sum
$\sum_{j=1}^n \boldsymbol{x}_j^{\boldsymbol{p}_1}$. -/
theorem monomialColSym_rank_one {d n : ℕ} (p : Fin 1 → Fin d → ℕ)
    (X : Matrix (Fin d) (Fin n) ℝ) :
    monomialColSym p X = ∑ j : Fin n, vecMonomial (matrixCol X j) (p 0) := by
  by_cases h : 1 ≤ n
  · rw [monomialColSym_of_le p X h, ← Finset.mul_sum]
    have hprod :
        (∑ σ : Equiv.Perm (Fin n),
          ∏ k : Fin 1, vecMonomial (matrixCol X (σ ⟨k.1, Nat.lt_of_lt_of_le k.2 h⟩)) (p k)) =
        ∑ σ : Equiv.Perm (Fin n), vecMonomial (matrixCol X (σ ⟨0, h⟩)) (p 0) := by
      refine Finset.sum_congr rfl (fun σ _ ↦ ?_)
      simp
    rw [hprod, sum_perm_apply_eq (fun j ↦ vecMonomial (matrixCol X j) (p 0)) ⟨0, h⟩, ← mul_assoc]
    have hne : (((n - 1).factorial : ℝ)) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - 1))
    rw [one_div_mul_cancel hne, one_mul]
  · have hn0 : n = 0 := by omega
    subst hn0
    simp [monomialColSym]

/-- Evaluating a rank-$r$ monomial column-symmetric polynomial at $\boldsymbol{1}_{d \times n}$
yields the falling factorial $P(n, r) = n! / (n - r)!$. -/
@[simp]
theorem monomialColSym_onesMatrix {d n r : ℕ} (p : Fin r → Fin d → ℕ) :
    monomialColSym p (onesMatrix d n) = (Nat.descFactorial n r : ℝ) := by
  by_cases h : r ≤ n
  · simp only [monomialColSym, h, ↓reduceDIte, vecMonomial_ones, Finset.prod_const_one, mul_one,
      Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
    have hfact : ((n - r).factorial : ℝ) * (Nat.descFactorial n r : ℝ) = (n.factorial : ℝ) := by
      exact_mod_cast Nat.factorial_mul_descFactorial h
    have hne : (((n - r).factorial : ℝ)) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - r))
    rw [← hfact]
    field_simp [hne]
  · have hlt : n < r := Nat.lt_of_not_ge h
    rw [monomialColSym_of_gt p (onesMatrix d n) hlt, Nat.descFactorial_eq_zero_iff_lt.mpr hlt,
      Nat.cast_zero]

/-- On the unit cube $[0, 1]^{d \times n}$, every monomial column-symmetric polynomial is
non-negative. -/
theorem monomialColSym_nonneg {d n r : ℕ} (p : Fin r → Fin d → ℕ)
    {X : Matrix (Fin d) (Fin n) ℝ} (hX : InUnitCube X) :
    0 ≤ monomialColSym p X := by
  by_cases h : r ≤ n
  · rw [monomialColSym_of_le p X h]
    refine Finset.sum_nonneg (fun σ _ ↦ ?_)
    refine mul_nonneg (by positivity) ?_
    exact Finset.prod_nonneg (fun k _ ↦ vecMonomial_nonneg (matrixCol_inUnitCube hX _) (p k))
  · rw [monomialColSym_of_gt p X (Nat.lt_of_not_ge h)]

/-- On the unit cube $[0, 1]^{d \times n}$, every rank-$r$ monomial column-symmetric polynomial is
at most $P(n, r)$. -/
theorem monomialColSym_le_descFactorial {d n r : ℕ} (p : Fin r → Fin d → ℕ)
    {X : Matrix (Fin d) (Fin n) ℝ} (hX : InUnitCube X) :
    monomialColSym p X ≤ (Nat.descFactorial n r : ℝ) := by
  rw [← monomialColSym_onesMatrix (d := d) p]
  by_cases h : r ≤ n
  · rw [monomialColSym_of_le p X h, monomialColSym_of_le p (onesMatrix d n) h]
    refine Finset.sum_le_sum (fun σ _ ↦ ?_)
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    simp only [vecMonomial_ones, Finset.prod_const_one]
    exact Finset.prod_le_one₀ (fun k _ ↦ vecMonomial_nonneg (matrixCol_inUnitCube hX _) (p k))
      (fun k _ ↦ vecMonomial_le_one (matrixCol_inUnitCube hX _) (p k))
  · have hlt : n < r := Nat.lt_of_not_ge h
    rw [monomialColSym_of_gt p X hlt, monomialColSym_of_gt p (onesMatrix d n) hlt]

/-! ## Section 7: Recursive Expansion of Monomial Column-Symmetric Polynomials -/

private theorem prod_vecMonomial_mul_update {d n r : ℕ} (h : r ≤ n)
    (p : Fin r → Fin d → ℕ) (q : Fin d → ℕ) (X : Matrix (Fin d) (Fin n) ℝ)
    (σ : Equiv.Perm (Fin n)) (j : Fin r) :
    (∏ k : Fin r, vecMonomial (matrixCol X (σ ⟨k.1, Nat.lt_of_lt_of_le k.2 h⟩)) (p k)) *
        vecMonomial (matrixCol X (σ ⟨j.1, Nat.lt_of_lt_of_le j.2 h⟩)) q =
      ∏ k : Fin r,
        vecMonomial (matrixCol X (σ ⟨k.1, Nat.lt_of_lt_of_le k.2 h⟩))
          (Function.update p j (p j + q) k) := by
  classical
  have h1 :=
    Finset.mul_prod_erase Finset.univ
      (fun k : Fin r ↦ vecMonomial (matrixCol X (σ ⟨k.1, Nat.lt_of_lt_of_le k.2 h⟩)) (p k))
      (Finset.mem_univ j)
  have h2 :=
    Finset.mul_prod_erase Finset.univ
      (fun k : Fin r ↦
        vecMonomial (matrixCol X (σ ⟨k.1, Nat.lt_of_lt_of_le k.2 h⟩))
          (Function.update p j (p j + q) k))
      (Finset.mem_univ j)
  have herase :
      (∏ k ∈ Finset.univ.erase j,
        vecMonomial (matrixCol X (σ ⟨k.1, Nat.lt_of_lt_of_le k.2 h⟩))
          (Function.update p j (p j + q) k)) =
      ∏ k ∈ Finset.univ.erase j,
        vecMonomial (matrixCol X (σ ⟨k.1, Nat.lt_of_lt_of_le k.2 h⟩)) (p k) := by
    refine Finset.prod_congr rfl (fun k hk ↦ ?_)
    have hne : k ≠ j := (Finset.mem_erase.mp hk).1
    rw [Function.update_of_ne hne]
  rw [← h2, Function.update_self, vecMonomial_add, herase]
  calc
    (∏ k : Fin r, vecMonomial (matrixCol X (σ ⟨k.1, Nat.lt_of_lt_of_le k.2 h⟩)) (p k)) *
        vecMonomial (matrixCol X (σ ⟨j.1, Nat.lt_of_lt_of_le j.2 h⟩)) q
        = (vecMonomial (matrixCol X (σ ⟨j.1, Nat.lt_of_lt_of_le j.2 h⟩)) (p j) *
            ∏ k ∈ Finset.univ.erase j,
              vecMonomial (matrixCol X (σ ⟨k.1, Nat.lt_of_lt_of_le k.2 h⟩)) (p k)) *
            vecMonomial (matrixCol X (σ ⟨j.1, Nat.lt_of_lt_of_le j.2 h⟩)) q := by
          rw [h1]
    _ = (vecMonomial (matrixCol X (σ ⟨j.1, Nat.lt_of_lt_of_le j.2 h⟩)) (p j) *
          vecMonomial (matrixCol X (σ ⟨j.1, Nat.lt_of_lt_of_le j.2 h⟩)) q) *
          ∏ k ∈ Finset.univ.erase j,
            vecMonomial (matrixCol X (σ ⟨k.1, Nat.lt_of_lt_of_le k.2 h⟩)) (p k) := by
          ring

private theorem sum_filter_lt_eq_sum_fin {n r : ℕ} (h : r ≤ n) (f : Fin n → ℝ) :
    (∑ m ∈ Finset.univ.filter (fun m : Fin n ↦ m.1 < r), f m) =
      ∑ j : Fin r, f ⟨j.1, Nat.lt_of_lt_of_le j.2 h⟩ := by
  symm
  refine Finset.sum_bij (fun (j : Fin r) _ ↦ (⟨j.1, Nat.lt_of_lt_of_le j.2 h⟩ : Fin n))
    ?_ ?_ ?_ ?_
  · intro j _; simp [j.is_lt]
  · intro j₁ _ j₂ _ hEq
    ext; exact Fin.mk.inj_iff.mp hEq
  · intro m hm
    have hlt : m.1 < r := (Finset.mem_filter.mp hm).2
    exact ⟨⟨m.1, hlt⟩, Finset.mem_univ _, rfl⟩
  · intro j _; rfl

private theorem card_filter_not_lt_eq_sub {n r : ℕ} (h : r ≤ n) :
    (Finset.univ.filter (fun m : Fin n ↦ ¬ (m.1 < r))).card = n - r := by
  have hsum :=
    Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
      (p := fun m : Fin n ↦ m.1 < r)
  have hlt : (Finset.univ.filter (fun m : Fin n ↦ m.1 < r)).card = r := by
    have hbij :
        (Finset.univ.filter (fun m : Fin n ↦ m.1 < r)).card =
          (Finset.univ : Finset (Fin r)).card := by
      symm
      refine Finset.card_bij (fun (j : Fin r) _ ↦ (⟨j.1, Nat.lt_of_lt_of_le j.2 h⟩ : Fin n))
        ?_ ?_ ?_
      · intro j _; simp [j.is_lt]
      · intro j₁ _ j₂ _ hEq; ext; exact Fin.mk.inj_iff.mp hEq
      · intro m hm
        have hm' : m.1 < r := (Finset.mem_filter.mp hm).2
        exact ⟨⟨m.1, hm'⟩, Finset.mem_univ _, rfl⟩
    simpa using hbij
  rw [hlt, Finset.card_univ, Fintype.card_fin] at hsum
  omega

private theorem sum_perm_mul_ge_eq_snoc {d n r : ℕ} (h' : r + 1 ≤ n)
    (p : Fin r → Fin d → ℕ) (q : Fin d → ℕ) (X : Matrix (Fin d) (Fin n) ℝ)
    (m : Fin n) (hm : ¬ (m.1 < r)) :
    (∑ σ : Equiv.Perm (Fin n),
      (∏ k : Fin r,
        vecMonomial (matrixCol X (σ ⟨k.1, Nat.lt_of_lt_of_le k.2 (by omega)⟩)) (p k)) *
        vecMonomial (matrixCol X (σ m)) q) =
    ∑ σ : Equiv.Perm (Fin n),
      ∏ k : Fin (r + 1),
        vecMonomial (matrixCol X (σ ⟨k.1, Nat.lt_of_lt_of_le k.2 h'⟩))
          ((Fin.snoc p q : Fin (r + 1) → Fin d → ℕ) k) := by
  have h : r ≤ n := by omega
  let rFin : Fin n := ⟨r, h'⟩
  let τ : Equiv.Perm (Fin n) := Equiv.swap rFin m
  rw [← Equiv.sum_comp (Equiv.mulRight τ)]
  refine Finset.sum_congr rfl (fun σ _ ↦ ?_)
  rw [Fin.prod_univ_castSucc]
  have hcast :
      (∏ k : Fin r,
        vecMonomial (matrixCol X (((Equiv.mulRight τ) σ) ⟨k.1, Nat.lt_of_lt_of_le k.2 h⟩))
          (p k)) =
      ∏ k : Fin r,
        vecMonomial (matrixCol X (σ ⟨k.castSucc.1, Nat.lt_of_lt_of_le k.castSucc.2 h'⟩))
          ((Fin.snoc p q : Fin (r + 1) → Fin d → ℕ) k.castSucc) := by
    refine Finset.prod_congr rfl (fun k _ ↦ ?_)
    have hne1 : (⟨k.1, Nat.lt_of_lt_of_le k.2 h⟩ : Fin n) ≠ rFin := by
      intro hEq
      have : k.1 = r := Fin.mk.inj_iff.mp hEq
      omega
    have hne2 : (⟨k.1, Nat.lt_of_lt_of_le k.2 h⟩ : Fin n) ≠ m := by
      intro hEq
      have : k.1 = m.1 := Fin.mk.inj_iff.mp hEq
      omega
    have hτ : τ ⟨k.1, Nat.lt_of_lt_of_le k.2 h⟩ = ⟨k.1, Nat.lt_of_lt_of_le k.2 h⟩ :=
      Equiv.swap_apply_of_ne_of_ne hne1 hne2
    simp [Equiv.Perm.mul_apply, hτ, Fin.snoc_castSucc]
  have hlast :
      vecMonomial (matrixCol X (((Equiv.mulRight τ) σ) m)) q =
        vecMonomial (matrixCol X (σ ⟨(Fin.last r).1, Nat.lt_of_lt_of_le (Fin.last r).2 h'⟩))
          ((Fin.snoc p q : Fin (r + 1) → Fin d → ℕ) (Fin.last r)) := by
    have hτm : τ m = rFin := Equiv.swap_apply_right rFin m
    simp [Equiv.Perm.mul_apply, hτm, rFin, Fin.snoc_last]
  rw [hcast, hlast]

/-- Recursive identity for rank-$(r+1)$ monomial column-symmetric polynomials:
$m_{\boldsymbol{p}_1, \dots, \boldsymbol{p}_r, \boldsymbol{q}}(\boldsymbol{X}) =
m_{\boldsymbol{p}_1, \dots, \boldsymbol{p}_r}(\boldsymbol{X})
\cdot m_{\boldsymbol{q}}(\boldsymbol{X})
- \sum_{j=1}^r m_{\boldsymbol{p}_1, \dots, \boldsymbol{p}_j + \boldsymbol{q}, \dots,
\boldsymbol{p}_r}(\boldsymbol{X})$. -/
theorem monomialColSym_snoc {d n r : ℕ} (p : Fin r → Fin d → ℕ) (q : Fin d → ℕ)
    (X : Matrix (Fin d) (Fin n) ℝ) :
    monomialColSym (Fin.snoc p q) X =
      monomialColSym p X * monomialColSym (fun _ : Fin 1 ↦ q) X -
        ∑ j : Fin r, monomialColSym (Function.update p j (p j + q)) X := by
  by_cases h : r ≤ n
  · rw [monomialColSym_rank_one]
    let A : Equiv.Perm (Fin n) → ℝ := fun σ ↦
      ∏ k : Fin r, vecMonomial (matrixCol X (σ ⟨k.1, Nat.lt_of_lt_of_le k.2 h⟩)) (p k)
    have hprod :
        monomialColSym p X * (∑ l : Fin n, vecMonomial (matrixCol X l) q) =
          (∑ j : Fin r, monomialColSym (Function.update p j (p j + q)) X) +
            ∑ m ∈ Finset.univ.filter (fun m : Fin n ↦ ¬ (m.1 < r)),
              (1 / ((n - r).factorial : ℝ)) *
                ∑ σ : Equiv.Perm (Fin n), A σ * vecMonomial (matrixCol X (σ m)) q := by
      rw [monomialColSym_of_le p X h, Finset.sum_mul]
      have hsplit :
          (∑ σ : Equiv.Perm (Fin n),
            ((1 / ((n - r).factorial : ℝ)) * A σ) *
              (∑ l : Fin n, vecMonomial (matrixCol X l) q)) =
          (∑ σ : Equiv.Perm (Fin n),
            (1 / ((n - r).factorial : ℝ)) *
              (∑ j : Fin r,
                A σ * vecMonomial (matrixCol X (σ ⟨j.1, Nat.lt_of_lt_of_le j.2 h⟩)) q)) +
          (∑ σ : Equiv.Perm (Fin n),
            (1 / ((n - r).factorial : ℝ)) *
              (∑ m ∈ Finset.univ.filter (fun m : Fin n ↦ ¬ (m.1 < r)),
                A σ * vecMonomial (matrixCol X (σ m)) q)) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl (fun σ _ ↦ ?_)
        rw [← Equiv.sum_comp σ (fun l : Fin n ↦ vecMonomial (matrixCol X l) q)]
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun m : Fin n ↦ m.1 < r)
          (fun m : Fin n ↦ vecMonomial (matrixCol X (σ m)) q)]
        rw [sum_filter_lt_eq_sum_fin h (fun m : Fin n ↦ vecMonomial (matrixCol X (σ m)) q)]
        rw [mul_assoc, mul_add, Finset.mul_sum, Finset.mul_sum, mul_add]
      rw [hsplit]
      congr 1
      · simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun j _ ↦ ?_)
        rw [monomialColSym_of_le (Function.update p j (p j + q)) X h]
        refine Finset.sum_congr rfl (fun σ _ ↦ ?_)
        rw [prod_vecMonomial_mul_update h p q X σ j]
      · simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
    have hrem :
        (∑ m ∈ Finset.univ.filter (fun m : Fin n ↦ ¬ (m.1 < r)),
          (1 / ((n - r).factorial : ℝ)) *
            ∑ σ : Equiv.Perm (Fin n), A σ * vecMonomial (matrixCol X (σ m)) q) =
        monomialColSym (Fin.snoc p q) X := by
      by_cases h' : r + 1 ≤ n
      · have hconst :
            (∑ m ∈ Finset.univ.filter (fun m : Fin n ↦ ¬ (m.1 < r)),
              (1 / ((n - r).factorial : ℝ)) *
                ∑ σ : Equiv.Perm (Fin n), A σ * vecMonomial (matrixCol X (σ m)) q) =
            ((Finset.univ.filter (fun m : Fin n ↦ ¬ (m.1 < r))).card : ℝ) *
              ((1 / ((n - r).factorial : ℝ)) *
                ∑ σ : Equiv.Perm (Fin n),
                  ∏ k : Fin (r + 1),
                    vecMonomial (matrixCol X (σ ⟨k.1, Nat.lt_of_lt_of_le k.2 h'⟩))
                      ((Fin.snoc p q : Fin (r + 1) → Fin d → ℕ) k)) := by
          trans (∑ _m ∈ Finset.univ.filter (fun m : Fin n ↦ ¬ (m.1 < r)),
            (1 / ((n - r).factorial : ℝ)) *
              ∑ σ : Equiv.Perm (Fin n),
                ∏ k : Fin (r + 1),
                  vecMonomial (matrixCol X (σ ⟨k.1, Nat.lt_of_lt_of_le k.2 h'⟩))
                    ((Fin.snoc p q : Fin (r + 1) → Fin d → ℕ) k))
          · refine Finset.sum_congr rfl (fun m hm ↦ ?_)
            rw [sum_perm_mul_ge_eq_snoc h' p q X m (Finset.mem_filter.mp hm).2]
          · simp
        rw [hconst, card_filter_not_lt_eq_sub h, ← mul_assoc,
          monomialColSym_of_le (Fin.snoc p q) X h', ← Finset.mul_sum]
        congr 1
        have hsub : n - r = (n - (r + 1)) + 1 := by omega
        have hne1 : ((n - r : ℕ) : ℝ) ≠ 0 := by
          have : n - r ≠ 0 := by omega
          exact Nat.cast_ne_zero.mpr this
        have hfact : (((n - r).factorial : ℝ)) =
            ((n - r : ℕ) : ℝ) * (((n - (r + 1)).factorial : ℝ)) := by
          conv_lhs => rw [hsub, Nat.factorial_succ]
          rw [← hsub]
          push_cast
          ring
        rw [hfact]
        field_simp [hne1]
      · have hrn : r = n := by omega
        subst hrn
        rw [monomialColSym_of_gt (Fin.snoc p q) X (Nat.lt_succ_self r)]
        have hempty : Finset.univ.filter (fun m : Fin r ↦ ¬ (m.1 < r)) = ∅ := by
          ext m; simp
        rw [hempty, Finset.sum_empty]
    linarith
  · have hlt : n < r := Nat.lt_of_not_ge h
    have hlt' : n < r + 1 := by omega
    rw [monomialColSym_of_gt (Fin.snoc p q) X hlt', monomialColSym_of_gt p X hlt, zero_mul]
    have hsum0 : (∑ j : Fin r, monomialColSym (Function.update p j (p j + q)) X) = 0 :=
      Finset.sum_eq_zero (fun j _ ↦ monomialColSym_of_gt _ X hlt)
    rw [hsum0, sub_zero]

/-! ## Section 4.1 Worked Examples (Examples 3 and 4, Figure 2) -/

/-- Worked example for $d = 2, n = 3$: the rank-$2$ monomial column-symmetric polynomial
$m_{(1, 0), (1, 0)}(\boldsymbol{X})$ equals $2(x_{11}x_{12} + x_{11}x_{13} + x_{12}x_{13})$. -/
theorem ex_monomialColSym_equal (X : Matrix (Fin 2) (Fin 3) ℝ) :
    monomialColSym (fun _ : Fin 2 ↦ (![1, 0] : Fin 2 → ℕ)) X =
      2 * (X 0 0 * X 0 1 + X 0 0 * X 0 2 + X 0 1 * X 0 2) := by
  have hsnoc :
      (fun _ : Fin 2 ↦ (![1, 0] : Fin 2 → ℕ)) =
        Fin.snoc (fun _ : Fin 1 ↦ (![1, 0] : Fin 2 → ℕ)) (![1, 0] : Fin 2 → ℕ) := by
    ext k i; fin_cases k <;> rfl
  rw [hsnoc, monomialColSym_snoc]
  simp only [Fin.sum_univ_one, monomialColSym_rank_one, Fin.sum_univ_three, vecMonomial_def,
    Fin.prod_univ_two, matrixCol_apply, Function.update_self, Pi.add_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, pow_zero, pow_one, mul_one]
  ring

/-- Worked example for $d = 2, n = 3$ (illustrated in Figure 2): the rank-$2$ monomial
column-symmetric polynomial $m_{(1, 1), (1, 0)}(\boldsymbol{X})$ equals
$x_{11}x_{21}x_{12} + x_{11}x_{21}x_{13} + x_{12}x_{22}x_{11} + x_{12}x_{22}x_{13} +
x_{13}x_{23}x_{11} + x_{13}x_{23}x_{12}$. -/
theorem ex_monomialColSym_distinct (X : Matrix (Fin 2) (Fin 3) ℝ) :
    monomialColSym (![ (![1, 1] : Fin 2 → ℕ), (![1, 0] : Fin 2 → ℕ) ]) X =
      X 0 0 * X 1 0 * X 0 1 + X 0 0 * X 1 0 * X 0 2 +
        X 0 1 * X 1 1 * X 0 0 + X 0 1 * X 1 1 * X 0 2 +
        X 0 2 * X 1 2 * X 0 0 + X 0 2 * X 1 2 * X 0 1 := by
  have hsnoc :
      (![ (![1, 1] : Fin 2 → ℕ), (![1, 0] : Fin 2 → ℕ) ] : Fin 2 → Fin 2 → ℕ) =
        Fin.snoc (fun _ : Fin 1 ↦ (![1, 1] : Fin 2 → ℕ)) (![1, 0] : Fin 2 → ℕ) := by
    ext k i; fin_cases k <;> rfl
  rw [hsnoc, monomialColSym_snoc]
  simp only [Fin.sum_univ_one, monomialColSym_rank_one, Fin.sum_univ_three, vecMonomial_def,
    Fin.prod_univ_two, matrixCol_apply, Function.update_self, Pi.add_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, pow_zero, pow_one, mul_one]
  ring

end Papers.arxiv_2502_11467

end
