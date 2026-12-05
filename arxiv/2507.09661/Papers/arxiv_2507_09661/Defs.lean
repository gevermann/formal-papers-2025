module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ruben Airapetyan, "On the Method of Partial
   Fractions with Matrix Coefficients and Applications", arXiv:2507.09661,
   https://arxiv.org/abs/2507.09661. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.FieldTheory.RatFunc.AsPolynomial
public import Mathlib.LinearAlgebra.Eigenspace.Matrix
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

/-!
# Definitions for Partial Fractions with Matrix Coefficients

Core definitions for Ruben Airapetyan, *On the Method of Partial Fractions with Matrix Coefficients
and Applications* (`arXiv:2507.09661`).

## Main declarations

- `Papers.arxiv_2507_09661.charpolyFactorProd`: factored polynomial
  $\prod_{i=1}^k (X - \lambda_i)^{r_i}$.
- `Papers.arxiv_2507_09661.pfdBasisPoly`: partial-fraction cleared-denominator polynomial
  $(X - \lambda_i)^{r_i - j} \prod_{p \neq i} (X - \lambda_p)^{r_p}$.
- `Papers.arxiv_2507_09661.HasResolventPFD`: rational-function partial fraction decomposition
  $(sI - A)^{-1} = \sum_{i=1}^k \sum_{j=1}^{r_i} (s - \lambda_i)^{-j} B_{ij}$ in `RatFunc K`.
- `Papers.arxiv_2507_09661.HasResolventPolyPFD`: equivalent cleared-denominator polynomial
  identity $\sum_{i=1}^k \sum_{j=1}^{r_i} P_{ij}(s) B_{ij} = \mathrm{adj}(sI - A)$.
- `Papers.arxiv_2507_09661.HasResolventEvalPFD`: pointwise identity for all
  $s \notin \{\lambda_i\}$.
- `Papers.arxiv_2507_09661.colSpace`: column space $\mathrm{Range}(v \mapsto A *ᵥ v)$ of a matrix.
- `Papers.arxiv_2507_09661.IsGenEigenvector`, `Papers.arxiv_2507_09661.IsGenEigenvectorOfRank`,
  `Papers.arxiv_2507_09661.IsGenEigenvectorChain`: generalized eigenvectors, ranks, and chains.
- `Papers.arxiv_2507_09661.RealPFDDecomp`: real partial fraction decomposition of $(sI - A)^{-1}$
  into linear poles $(s - a)^{-(m+1)}$ and irreducible quadratic poles $(s + \alpha)^2 + \beta^2$,
  together with its inverse-Laplace matrix exponential assembly `RealPFDDecomp.evalExp`.

## Source correspondence

- `MatrixPFD3.tex` lines 97–181 (Section 2 setup and Theorem 2.1).
- `MatrixPFD3.tex` lines 273–296 (Section 3 real partial fraction
  decomposition and inverse Laplace transform representation of $e^{tA}$).
-/

@[expose] public section

namespace Papers.arxiv_2507_09661

open Matrix Polynomial

section ResolventPFD

variable {K : Type*} [CommRing K]

/-- The factored characteristic polynomial $\prod_{i=1}^k (X - C(\lambda_i))^{r_i}$. -/
noncomputable def charpolyFactorProd {k : ℕ} (lam : Fin k → K) (r : Fin k → ℕ) : K[X] :=
  ∏ i : Fin k, (X - C (lam i)) ^ (r i)

theorem charpolyFactorProd_def {k : ℕ} (lam : Fin k → K) (r : Fin k → ℕ) :
    charpolyFactorProd lam r = ∏ i : Fin k, (X - C (lam i)) ^ (r i) := by
  unfold charpolyFactorProd; rfl

/-- The cleared-denominator polynomial
$P_{ij}(X) = (X - C(\lambda_i))^{r_i - j} \prod_{p \neq i} (X - C(\lambda_p))^{r_p}$
multiplying the coefficient matrix $B_{ij}$ when $(sI - A)^{-1}$ is cleared by
`charpolyFactorProd lam r`. -/
noncomputable def pfdBasisPoly {k : ℕ} (lam : Fin k → K) (r : Fin k → ℕ)
    (i : Fin k) (j : ℕ) : K[X] :=
  (X - C (lam i)) ^ (r i - j) * ∏ p ∈ Finset.univ.erase i, (X - C (lam p)) ^ (r p)

theorem pfdBasisPoly_def {k : ℕ} (lam : Fin k → K) (r : Fin k → ℕ)
    (i : Fin k) (j : ℕ) :
    pfdBasisPoly lam r i j =
      (X - C (lam i)) ^ (r i - j) * ∏ p ∈ Finset.univ.erase i, (X - C (lam p)) ^ (r p) := by
  unfold pfdBasisPoly; rfl

/-- The resolvent matrix $sI - A$ over the rational function field $F(X)$. -/
noncomputable def resolventMatrix {n : Type*} [DecidableEq n]
    {F : Type*} [Field F] (A : Matrix n n F) : Matrix n n (RatFunc F) :=
  (RatFunc.X : RatFunc F) • (1 : Matrix n n (RatFunc F)) - A.map RatFunc.C

theorem resolventMatrix_def {n : Type*} [DecidableEq n]
    {F : Type*} [Field F] (A : Matrix n n F) :
    resolventMatrix A =
      (RatFunc.X : RatFunc F) • (1 : Matrix n n (RatFunc F)) - A.map RatFunc.C := by
  unfold resolventMatrix; rfl

/-- Partial fraction decomposition with matrix coefficients in the rational function field $F(X)$:
$$(sI - A)^{-1} = \sum_{i=1}^k \sum_{j=1}^{r_i} \frac{1}{(s - \lambda_i)^j} B_{ij}.$$ -/
def HasResolventPFD {n : Type*} [Fintype n] [DecidableEq n]
    {F : Type*} [Field F] (A : Matrix n n F) {k : ℕ} (lam : Fin k → F) (r : Fin k → ℕ)
    (B : ∀ i : Fin k, Fin (r i) → Matrix n n F) : Prop :=
  (resolventMatrix A)⁻¹ =
    ∑ i : Fin k, ∑ j : Fin (r i),
      (((RatFunc.X - RatFunc.C (lam i)) ^ (j.1 + 1))⁻¹ : RatFunc F) • (B i j).map RatFunc.C

@[simp]
theorem hasResolventPFD_iff {n : Type*} [Fintype n] [DecidableEq n]
    {F : Type*} [Field F] (A : Matrix n n F) {k : ℕ} (lam : Fin k → F) (r : Fin k → ℕ)
    (B : ∀ i : Fin k, Fin (r i) → Matrix n n F) :
    HasResolventPFD A lam r B ↔
      (resolventMatrix A)⁻¹ =
        ∑ i : Fin k, ∑ j : Fin (r i),
          (((RatFunc.X - RatFunc.C (lam i)) ^ (j.1 + 1))⁻¹ : RatFunc F) • (B i j).map RatFunc.C :=
  Iff.rfl

/-- Cleared-denominator polynomial form of the resolvent partial fraction decomposition:
$$\sum_{i=1}^k \sum_{j=1}^{r_i} P_{ij}(X) B_{ij} = \mathrm{adj}(XI - A).$$ -/
def HasResolventPolyPFD {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n K) {k : ℕ} (lam : Fin k → K) (r : Fin k → ℕ)
    (B : ∀ i : Fin k, Fin (r i) → Matrix n n K) : Prop :=
  ∑ i : Fin k, ∑ j : Fin (r i), pfdBasisPoly lam r i (j.1 + 1) • (B i j).map C =
    ((X : K[X]) • (1 : Matrix n n K[X]) - A.map C).adjugate

@[simp]
theorem hasResolventPolyPFD_iff {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n K) {k : ℕ} (lam : Fin k → K) (r : Fin k → ℕ)
    (B : ∀ i : Fin k, Fin (r i) → Matrix n n K) :
    HasResolventPolyPFD A lam r B ↔
      ∑ i : Fin k, ∑ j : Fin (r i), pfdBasisPoly lam r i (j.1 + 1) • (B i j).map C =
        ((X : K[X]) • (1 : Matrix n n K[X]) - A.map C).adjugate :=
  Iff.rfl

/-- Pointwise evaluation form of the resolvent partial fraction decomposition for all $s \in F$
distinct from every $\lambda_i$. -/
def HasResolventEvalPFD {n : Type*} [Fintype n] [DecidableEq n]
    {F : Type*} [Field F] (A : Matrix n n F) {k : ℕ} (lam : Fin k → F) (r : Fin k → ℕ)
    (B : ∀ i : Fin k, Fin (r i) → Matrix n n F) : Prop :=
  ∀ s : F, (∀ i : Fin k, s ≠ lam i) →
    (s • (1 : Matrix n n F) - A)⁻¹ =
      ∑ i : Fin k, ∑ j : Fin (r i), (((s - lam i) ^ (j.1 + 1))⁻¹) • B i j

@[simp]
theorem hasResolventEvalPFD_iff {n : Type*} [Fintype n] [DecidableEq n]
    {F : Type*} [Field F] (A : Matrix n n F) {k : ℕ} (lam : Fin k → F) (r : Fin k → ℕ)
    (B : ∀ i : Fin k, Fin (r i) → Matrix n n F) :
    HasResolventEvalPFD A lam r B ↔
      ∀ s : F, (∀ i : Fin k, s ≠ lam i) →
        (s • (1 : Matrix n n F) - A)⁻¹ =
          ∑ i : Fin k, ∑ j : Fin (r i), (((s - lam i) ^ (j.1 + 1))⁻¹) • B i j :=
  Iff.rfl

end ResolventPFD

section MatrixColumns

/-- The $m$-th column of a matrix $B$. -/
def matrixCol {n F : Type*} (B : Matrix n n F) (m : n) : n → F :=
  fun i ↦ B i m

theorem matrixCol_def {n F : Type*} (B : Matrix n n F) (m : n) :
    matrixCol B m = fun i ↦ B i m := by
  unfold matrixCol; rfl

@[simp]
theorem matrixCol_apply {n F : Type*} (B : Matrix n n F) (m i : n) :
    matrixCol B m i = B i m := by
  unfold matrixCol; rfl

end MatrixColumns

section GeneralizedEigenvectors

variable {n : Type*} [Fintype n] {F : Type*} [Field F]

/-- The column space of an $n \times n$ matrix $B$, realized as the range of $v \mapsto B *ᵥ v$. -/
noncomputable def colSpace (B : Matrix n n F) : Submodule F (n → F) :=
  LinearMap.range B.mulVecLin

@[simp]
theorem mem_colSpace_iff (B : Matrix n n F) (v : n → F) :
    v ∈ colSpace B ↔ ∃ u : n → F, B *ᵥ u = v :=
  Iff.rfl

variable [DecidableEq n]

/-- $v$ is a generalized eigenvector of $A$ corresponding to $\lambda$ if $v \neq 0$ and
$(A - \lambda I)^m *ᵥ v = 0$ for some $m \ge 1$. -/
def IsGenEigenvector (A : Matrix n n F) (lam : F) (v : n → F) : Prop :=
  v ≠ 0 ∧ ∃ m : ℕ, 1 ≤ m ∧ ((A - lam • (1 : Matrix n n F)) ^ m) *ᵥ v = 0

@[simp]
theorem isGenEigenvector_iff (A : Matrix n n F) (lam : F) (v : n → F) :
    IsGenEigenvector A lam v ↔
      v ≠ 0 ∧ ∃ m : ℕ, 1 ≤ m ∧ ((A - lam • (1 : Matrix n n F)) ^ m) *ᵥ v = 0 :=
  Iff.rfl

/-- $v$ is a generalized eigenvector of $A$ of rank $m$ ($m \ge 1$) corresponding to $\lambda$ if
$v \neq 0$, $(A - \lambda I)^m *ᵥ v = 0$, and $(A - \lambda I)^{m-1} *ᵥ v \neq 0$. -/
def IsGenEigenvectorOfRank (A : Matrix n n F) (lam : F) (m : ℕ) (v : n → F) : Prop :=
  1 ≤ m ∧ v ≠ 0 ∧
    ((A - lam • (1 : Matrix n n F)) ^ m) *ᵥ v = 0 ∧
    ((A - lam • (1 : Matrix n n F)) ^ (m - 1)) *ᵥ v ≠ 0

@[simp]
theorem isGenEigenvectorOfRank_iff (A : Matrix n n F) (lam : F) (m : ℕ) (v : n → F) :
    IsGenEigenvectorOfRank A lam m v ↔
      1 ≤ m ∧ v ≠ 0 ∧
        ((A - lam • (1 : Matrix n n F)) ^ m) *ᵥ v = 0 ∧
        ((A - lam • (1 : Matrix n n F)) ^ (m - 1)) *ᵥ v ≠ 0 :=
  Iff.rfl

/-- A finite sequence $v_0, \dots, v_{l-1}$ ($l \ge 1$) is a chain of generalized eigenvectors of
$A$ corresponding to $\lambda$ ending with an eigenvector if every $v_j \neq 0$,
$(A - \lambda I) *ᵥ v_j = v_{j+1}$ for $j + 1 < l$, and $(A - \lambda I) *ᵥ v_{l-1} = 0$. -/
def IsGenEigenvectorChain (A : Matrix n n F) (lam : F) {l : ℕ} (v : Fin l → n → F) : Prop :=
  1 ≤ l ∧ (∀ j : Fin l, v j ≠ 0) ∧
    (∀ (j : ℕ) (hj : j + 1 < l),
      (A - lam • (1 : Matrix n n F)) *ᵥ v ⟨j, Nat.lt_of_succ_lt hj⟩ = v ⟨j + 1, hj⟩) ∧
    (∀ hl : 0 < l, (A - lam • (1 : Matrix n n F)) *ᵥ v ⟨l - 1, Nat.sub_lt hl Nat.one_pos⟩ = 0)

@[simp]
theorem isGenEigenvectorChain_iff (A : Matrix n n F) (lam : F) {l : ℕ} (v : Fin l → n → F) :
    IsGenEigenvectorChain A lam v ↔
      1 ≤ l ∧ (∀ j : Fin l, v j ≠ 0) ∧
        (∀ (j : ℕ) (hj : j + 1 < l),
          (A - lam • (1 : Matrix n n F)) *ᵥ v ⟨j, Nat.lt_of_succ_lt hj⟩ = v ⟨j + 1, hj⟩) ∧
        (∀ hl : 0 < l,
          (A - lam • (1 : Matrix n n F)) *ᵥ v ⟨l - 1, Nat.sub_lt hl Nat.one_pos⟩ = 0) :=
  Iff.rfl

end GeneralizedEigenvectors

section RealPartialFractions

/-- A real partial fraction decomposition of $(sI - A)^{-1}$ over linear poles
$(s - a_p)^{-(m+1)}$ and irreducible quadratic poles $((s + \alpha_q)^2 + \beta_q^2)^{-1}$.
Here `linCoeff p m` multiplies $(s - a_p)^{-(m+1)}$, `quadCosCoeff q` multiplies
$(s + \alpha_q)/((s + \alpha_q)^2 + \beta_q^2)$, and `quadSinCoeff q` multiplies
$\beta_q/((s + \alpha_q)^2 + \beta_q^2)$. -/
structure RealPFDDecomp {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (kL kQ : ℕ) where
  /-- Real pole locations $a_1, \dots, a_{k_L}$. -/
  pole : Fin kL → ℝ
  /-- Algebraic multiplicities $r_1, \dots, r_{k_L}$ of the real poles. -/
  mult : Fin kL → ℕ
  /-- Matrix coefficient of $(s - a_p)^{-(m+1)}$. -/
  linCoeff : ∀ p : Fin kL, Fin (mult p) → Matrix n n ℝ
  /-- Real shift $\alpha_q$ in $(s + \alpha_q)^2 + \beta_q^2$. -/
  alpha : Fin kQ → ℝ
  /-- Imaginary frequency $\beta_q \neq 0$ in $(s + \alpha_q)^2 + \beta_q^2$. -/
  beta : Fin kQ → ℝ
  /-- Matrix coefficient of $(s + \alpha_q)/((s + \alpha_q)^2 + \beta_q^2)$. -/
  quadCosCoeff : Fin kQ → Matrix n n ℝ
  /-- Matrix coefficient of $\beta_q/((s + \alpha_q)^2 + \beta_q^2)$. -/
  quadSinCoeff : Fin kQ → Matrix n n ℝ
  /-- Non-degeneracy of the quadratic frequencies $\beta_q \neq 0$. -/
  beta_ne_zero : ∀ q : Fin kQ, beta q ≠ 0
  /-- Resolvent identity in `RatFunc ℝ`. -/
  resolvent_eq :
    (resolventMatrix A)⁻¹ =
      (∑ p : Fin kL, ∑ m : Fin (mult p),
        (((RatFunc.X - RatFunc.C (pole p)) ^ (m.1 + 1))⁻¹ : RatFunc ℝ) •
          (linCoeff p m).map RatFunc.C) +
      ∑ q : Fin kQ,
        ((((RatFunc.X + RatFunc.C (alpha q)) /
            ((RatFunc.X + RatFunc.C (alpha q)) ^ 2 + RatFunc.C (beta q ^ 2))) : RatFunc ℝ) •
          (quadCosCoeff q).map RatFunc.C +
         ((RatFunc.C (beta q) /
            ((RatFunc.X + RatFunc.C (alpha q)) ^ 2 + RatFunc.C (beta q ^ 2))) : RatFunc ℝ) •
          (quadSinCoeff q).map RatFunc.C)

/-- The inverse Laplace transform matrix function associated to a `RealPFDDecomp`:
$$\Phi(t) = \sum_{p=1}^{k_L} \sum_{m=0}^{r_p - 1} \frac{t^m}{m!} e^{a_p t} B_{p,m+1}
  + \sum_{q=1}^{k_Q} e^{-\alpha_q t} \bigl(\cos(\beta_q t) C_q + \sin(\beta_q t) S_q\bigr).$$ -/
noncomputable def RealPFDDecomp.evalExp {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} {kL kQ : ℕ} (D : RealPFDDecomp A kL kQ) (t : ℝ) : Matrix n n ℝ :=
  (∑ p : Fin kL, ∑ m : Fin (D.mult p),
    ((t ^ m.1 / (Nat.factorial m.1 : ℝ)) * Real.exp (D.pole p * t)) • D.linCoeff p m) +
  ∑ q : Fin kQ,
    ((Real.exp (-D.alpha q * t) * Real.cos (D.beta q * t)) • D.quadCosCoeff q +
     (Real.exp (-D.alpha q * t) * Real.sin (D.beta q * t)) • D.quadSinCoeff q)

theorem RealPFDDecomp.evalExp_def {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} {kL kQ : ℕ} (D : RealPFDDecomp A kL kQ) (t : ℝ) :
    D.evalExp t =
      (∑ p : Fin kL, ∑ m : Fin (D.mult p),
        ((t ^ m.1 / (Nat.factorial m.1 : ℝ)) * Real.exp (D.pole p * t)) • D.linCoeff p m) +
      ∑ q : Fin kQ,
        ((Real.exp (-D.alpha q * t) * Real.cos (D.beta q * t)) • D.quadCosCoeff q +
         (Real.exp (-D.alpha q * t) * Real.sin (D.beta q * t)) • D.quadSinCoeff q) := by
  unfold RealPFDDecomp.evalExp; rfl

end RealPartialFractions

end Papers.arxiv_2507_09661

end
