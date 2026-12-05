module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Prakash Kumar Das, "A Novel Approach to
   find Exact Solutions of Nonlinear ODE Systems: Applications to Coupled Non-Integrable and
   Integrable mKdV Equations", arXiv:2508.16542 (v1), https://arxiv.org/abs/2508.16542v1. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Data.Matrix.Basic
public import Mathlib.RingTheory.PowerSeries.Inverse

/-!
# Core Definitions for the Modified Method of Variation of Parameters (MMVP)

This module defines the core mathematical objects of Sections 2 and 3 of Prakash Kumar Das,
*A Novel Approach to find Exact Solutions of Nonlinear ODE Systems: Applications to Coupled
Non-Integrable and Integrable mKdV Equations* (`arXiv:2508.16542v1`):

- $n$-th order $m \times m$-matrix linear differential operators acting on vector-valued and
  matrix-valued functions (`linearMatrixODE`, `linearMatrixODEMat`);
- Adomian polynomials of a nonlinear vector operator (`adomianPoly`);
- Block Wronskian matrices of fundamental matrix solutions (`blockWronskian`);
- Formal power series multiplicative inverse recurrence coefficients (`multInvRec`) and
  geometric tail sums (`geomTailSum`).

## Main declarations

- `Papers.arxiv_2508_16542.linearMatrixODE`: the $n$-th order linear matrix differential
  operator $\hat{\mathcal{L}}[\mathbf{y}](x) =
  \sum_{j=0}^{n} \mathcal{P}_j(x)\,\mathbf{y}^{(n-j)}(x)$.
- `Papers.arxiv_2508_16542.linearMatrixODEMat`: the matrix-valued action of
  $\hat{\mathcal{L}}$ on $m \times m$ matrix functions.
- `Papers.arxiv_2508_16542.adomianPoly`: the $k$-th Adomian polynomial
  $\mathcal{A}_k(x) = \frac{1}{k!} \left[\frac{d^k}{d\bar{\epsilon}^k}
  \mathcal{N}\!\left(\sum_{l=0}^{k} \bar{\epsilon}^l \mathbf{y}_l(x)\right)\right]
  _{\bar{\epsilon}=0}$.
- `Papers.arxiv_2508_16542.blockWronskian`: the $(m n) \times (m n)$ block Wronskian matrix
  $\mathcal{W}(x)$ associated to $n$ fundamental $m \times m$ matrix solutions.
- `Papers.arxiv_2508_16542.multInvRec`: the recursive coefficients $b_k$ of the multiplicative
  inverse of a formal power series.
- `Papers.arxiv_2508_16542.geomTailSum`: closed-form sum of a series whose coefficients form a
  geometric progression from index $N$ onward.

## Source correspondence

- `\eqref{eq1p1}`, `\eqref{eq1p2}` (`mvp.tex:64-75`): `linearMatrixODE`.
- `\eqref{eq1p5}` (`mvp.tex:86-88`): `adomianPoly`.
- `\eqref{eq2p10}` (`mvp.tex:159-164`): `blockWronskian`.
- Definition 3.1 & `\eqref{mi1}` (`mvp.tex:200-208`): `multInvRec`.
- Section 3.1 (`mvp.tex:210-213`): `geomTailSum`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2508_16542

open Matrix BigOperators

/-! ### Matrix-coefficient linear differential operators -/

/-- The $n$-th order $m \times m$-matrix linear differential operator
$\hat{\mathcal{L}}[\mathbf{y}](x) = \sum_{j=0}^{n} \mathcal{P}_j(x)\,\mathbf{y}^{(n-j)}(x)$
acting on functions $\mathbf{y} : \mathbb{R} \to (\mathrm{Fin}\,m \to \mathbb{R})$. -/
noncomputable def linearMatrixODE (n m : ℕ)
    (P : Fin (n + 1) → ℝ → Matrix (Fin m) (Fin m) ℝ)
    (y : ℝ → Fin m → ℝ) (x : ℝ) : Fin m → ℝ :=
  ∑ j : Fin (n + 1), (P j x).mulVec (iteratedDeriv (n - j.val) y x)

theorem linearMatrixODE_def (n m : ℕ)
    (P : Fin (n + 1) → ℝ → Matrix (Fin m) (Fin m) ℝ) :
    linearMatrixODE n m P = fun y x ↦
      ∑ j : Fin (n + 1), (P j x).mulVec (iteratedDeriv (n - j.val) y x) := rfl

@[simp]
theorem linearMatrixODE_apply (n m : ℕ)
    (P : Fin (n + 1) → ℝ → Matrix (Fin m) (Fin m) ℝ)
    (y : ℝ → Fin m → ℝ) (x : ℝ) :
    linearMatrixODE n m P y x =
      ∑ j : Fin (n + 1), (P j x).mulVec (iteratedDeriv (n - j.val) y x) := rfl

/-- Entrywise $k$-th derivative of an $m \times m$ matrix-valued function. -/
noncomputable def matIteratedDeriv (m k : ℕ)
    (Y : ℝ → Matrix (Fin m) (Fin m) ℝ) (x : ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun i j ↦ iteratedDeriv k (fun t ↦ Y t i j) x

theorem matIteratedDeriv_def (m k : ℕ)
    (Y : ℝ → Matrix (Fin m) (Fin m) ℝ) (x : ℝ) :
    matIteratedDeriv m k Y x =
      Matrix.of fun i j ↦ iteratedDeriv k (fun t ↦ Y t i j) x := rfl

@[simp]
theorem matIteratedDeriv_apply (m k : ℕ)
    (Y : ℝ → Matrix (Fin m) (Fin m) ℝ) (x : ℝ) (i j : Fin m) :
    matIteratedDeriv m k Y x i j = iteratedDeriv k (fun t ↦ Y t i j) x := rfl

/-- The $n$-th order $m \times m$-matrix linear differential operator
$\hat{\mathcal{L}}_{\mathrm{mat}}[\tilde{\mathbf{y}}](x) =
\sum_{j=0}^{n} \mathcal{P}_j(x)\,\tilde{\mathbf{y}}^{(n-j)}(x)$
acting on $m \times m$ matrix-valued functions. -/
noncomputable def linearMatrixODEMat (n m : ℕ)
    (P : Fin (n + 1) → ℝ → Matrix (Fin m) (Fin m) ℝ)
    (Y : ℝ → Matrix (Fin m) (Fin m) ℝ) (x : ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  ∑ j : Fin (n + 1), P j x * matIteratedDeriv m (n - j.val) Y x

theorem linearMatrixODEMat_def (n m : ℕ)
    (P : Fin (n + 1) → ℝ → Matrix (Fin m) (Fin m) ℝ) :
    linearMatrixODEMat n m P = fun Y x ↦
      ∑ j : Fin (n + 1), P j x * matIteratedDeriv m (n - j.val) Y x := rfl

@[simp]
theorem linearMatrixODEMat_apply (n m : ℕ)
    (P : Fin (n + 1) → ℝ → Matrix (Fin m) (Fin m) ℝ)
    (Y : ℝ → Matrix (Fin m) (Fin m) ℝ) (x : ℝ) :
    linearMatrixODEMat n m P Y x =
      ∑ j : Fin (n + 1), P j x * matIteratedDeriv m (n - j.val) Y x := rfl

/-! ### Adomian polynomials -/

/-- The $k$-th Adomian polynomial
$\mathcal{A}_k(x) = \frac{1}{k!} \left[\frac{d^k}{d\bar{\epsilon}^k}
\mathcal{N}\!\left(\sum_{l=0}^{k} \bar{\epsilon}^l \mathbf{y}_l(x)\right)\right]_{\bar{\epsilon}=0}$
for a nonlinear operator
$\mathcal{N} : (\mathrm{Fin}\,m \to \mathbb{R}) \to (\mathrm{Fin}\,m \to \mathbb{R})$. -/
noncomputable def adomianPoly {m : ℕ}
    (N : (Fin m → ℝ) → (Fin m → ℝ))
    (y : ℕ → ℝ → Fin m → ℝ) (k : ℕ) (x : ℝ) : Fin m → ℝ :=
  ((k.factorial : ℝ)⁻¹) •
    iteratedDeriv k (fun ε : ℝ ↦ N (∑ l ∈ Finset.range (k + 1), (ε ^ l) • y l x)) 0

theorem adomianPoly_def {m : ℕ}
    (N : (Fin m → ℝ) → (Fin m → ℝ))
    (y : ℕ → ℝ → Fin m → ℝ) (k : ℕ) (x : ℝ) :
    adomianPoly N y k x =
      ((k.factorial : ℝ)⁻¹) •
        iteratedDeriv k
          (fun ε : ℝ ↦ N (∑ l ∈ Finset.range (k + 1), (ε ^ l) • y l x)) 0 := rfl

@[simp]
theorem adomianPoly_apply {m : ℕ}
    (N : (Fin m → ℝ) → (Fin m → ℝ))
    (y : ℕ → ℝ → Fin m → ℝ) (k : ℕ) (x : ℝ) (i : Fin m) :
    adomianPoly N y k x i =
      (k.factorial : ℝ)⁻¹ *
        iteratedDeriv k
          (fun ε : ℝ ↦ N (∑ l ∈ Finset.range (k + 1), (ε ^ l) • y l x)) 0 i := rfl

/-! ### Block Wronskian matrix -/

/-- The $(m n) \times (m n)$ block Wronskian matrix $\mathcal{W}(x)$ of $n$ fundamental
$m \times m$ matrix solutions $\{\tilde{\mathbf{y}}_0, \dots, \tilde{\mathbf{y}}_{n-1}\}$,
indexed by `Fin n × Fin m` so entry `(r, i), (l, j)` equals
$(\tilde{\mathbf{y}}_l^{(r)}(x))_{i, j}$. -/
noncomputable def blockWronskian (n m : ℕ)
    (Y : Fin n → ℝ → Matrix (Fin m) (Fin m) ℝ) (x : ℝ) :
    Matrix (Fin n × Fin m) (Fin n × Fin m) ℝ :=
  Matrix.of fun row col ↦ matIteratedDeriv m row.1.val (Y col.1) x row.2 col.2

theorem blockWronskian_def (n m : ℕ)
    (Y : Fin n → ℝ → Matrix (Fin m) (Fin m) ℝ) (x : ℝ) :
    blockWronskian n m Y x =
      Matrix.of fun row col ↦ matIteratedDeriv m row.1.val (Y col.1) x row.2 col.2 := rfl

@[simp]
theorem blockWronskian_apply (n m : ℕ)
    (Y : Fin n → ℝ → Matrix (Fin m) (Fin m) ℝ) (x : ℝ)
    (r l : Fin n) (i j : Fin m) :
    blockWronskian n m Y x (r, i) (l, j) =
      matIteratedDeriv m r.val (Y l) x i j := rfl

/-! ### Multiplicative inverse of power series and geometric tail summation -/

/-- Recursive coefficients $b_k$ of the multiplicative inverse of a formal power series
$A(\zeta) = \sum_{k=0}^\infty a_k \zeta^k$ over a ring $R$ with multiplicative inverse
$a_0^{-1} = u^{-1}$ (`\eqref{mi1}`): $b_0 = u^{-1}$ and
$b_k = -u^{-1} \sum_{j=1}^k a_j b_{k-j}$ for $k \ge 1$. -/
def multInvRec {R : Type*} [Ring R] (a : ℕ → R) (uInv : R) : ℕ → R
  | 0 => uInv
  | k + 1 =>
      -uInv * ∑ j ∈ Finset.range (k + 1), a (j + 1) * multInvRec a uInv (k - j)

@[simp]
theorem multInvRec_zero {R : Type*} [Ring R] (a : ℕ → R) (uInv : R) :
    multInvRec a uInv 0 = uInv :=
  multInvRec.eq_1 a uInv

@[simp]
theorem multInvRec_succ {R : Type*} [Ring R] (a : ℕ → R) (uInv : R) (k : ℕ) :
    multInvRec a uInv (k + 1) =
      -uInv * ∑ j ∈ Finset.range (k + 1), a (j + 1) * multInvRec a uInv (k - j) :=
  multInvRec.eq_2 a uInv k

/-- Closed-form rational value of a series $\sum_{n=0}^\infty b_n \zeta^n$ whose terms satisfy
$b_{n+1} \zeta^{n+1} = (r \zeta) \cdot b_n \zeta^n$ for all $n \ge N$, given by
$\sum_{n=0}^{N-1} b_n \zeta^n + \frac{b_N \zeta^N}{1 - r \zeta}$. -/
noncomputable def geomTailSum {K : Type*} [DivisionRing K]
    (b : ℕ → K) (N : ℕ) (r ζ : K) : K :=
  (∑ n ∈ Finset.range N, b n * ζ ^ n) + (b N * ζ ^ N) / (1 - r * ζ)

theorem geomTailSum_def {K : Type*} [DivisionRing K]
    (b : ℕ → K) (N : ℕ) (r ζ : K) :
    geomTailSum b N r ζ =
      (∑ n ∈ Finset.range N, b n * ζ ^ n) + (b N * ζ ^ N) / (1 - r * ζ) := rfl

@[simp]
theorem geomTailSum_apply {K : Type*} [DivisionRing K]
    (b : ℕ → K) (N : ℕ) (r ζ : K) :
    geomTailSum b N r ζ =
      (∑ n ∈ Finset.range N, b n * ζ ^ n) + (b N * ζ ^ N) / (1 - r * ζ) := rfl

end Papers.arxiv_2508_16542
