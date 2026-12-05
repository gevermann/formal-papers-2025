module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nian Shao, "A structural bound for cluster
   robustness of randomized small-block Lanczos", arXiv:2507.10144 (v2),
   https://arxiv.org/abs/2507.10144. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_10144.BlockTwoVandermonde
public import Papers.arxiv_2507_10144.GaussianMatrixTails
public import Papers.arxiv_2507_10144.MatrixPolyEval

import PaperLib.NumberTheory.ClassFieldHecke.CubicLatticeCount
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Topology.Algebra.MvPolynomial
import TauCeti.MeasureTheory.Constructions.Pi

/-!
# Block Vandermonde Matrices, Fundamental Matrix Polynomials, and Generic Nonsingularity

Block Vandermonde matrices, stacked block operators, fundamental matrix polynomials, Lagrange-type
matrix polynomial interpolation, and generic/almost-sure nonsingularity under standard Lean axioms,
from Sections 2.3, 2.4, and 3.1 of Nian Shao, *A structural bound for cluster robustness of
randomized small-block Lanczos* (`arXiv:2507.10144v2`,
`arXiv_new.tex`).

## Main declarations

- **Block Vandermonde, block-diagonal, and stacked matrix operators**:
  `blockVandermondeRect`, `blockVandermondeRect_def`, `blockVandermondeRect_apply`,
  `blockVandermonde`, `blockVandermonde_def`, `blockVandermonde_apply`,
  `blockVandermonde_finTwo_eq_blockVandermondeTwoProd`, `not_isUnit_blockVandermonde_exB1_exB2`,
  `blockStack`, `blockStack_def`, `blockStack_apply`, `blockStack_injective`, `blockStack_inj`,
  `blockUnstack`, `blockUnstack_def`, `blockUnstack_apply`, `blockVandermondeRect_mul_blockStack`,
  `blockVandermonde_mul_blockStack`, `l2OpNorm_apply_le_l2OpNorm_blockStack`,
  `l2OpNorm_blockStack_le_sqrt_sum`, `l2OpNorm_blockStack_le`, `blockDiagProd`,
  `blockDiagProd_def`, `blockDiagProd_apply`, `det_blockDiagProd`, `isUnit_blockDiagProd_iff`,
  `inv_blockDiagProd`, `l2OpNorm_blockDiagProd_le`, `blockDiagProd_mul_blockVandermondeRect`,
  `l2OpNorm_blockVandermondeRect_mul_inv_le`, `l2OpNorm_blockVandermondeRect_mul_inv_le_sqrt_mul`.
- **Fundamental matrix polynomials and interpolation**:
  `IsFundamentalPoly`, `isFundamentalPoly_iff`, `fundamentalPoly`,
  `fundamentalPoly_def`, `fundamentalPoly_apply`, `blockStack_fundamentalPoly`,
  `isFundamentalPoly_fundamentalPoly_of_isUnit`, `fundamentalPoly_eq_of_isFundamentalPoly`,
  `existsUnique_isFundamentalPoly_of_isUnit`, `eq_of_forall_leftEval_eq`,
  `coeff_eq_sum_fundamentalPoly`, `leftEval_eq_sum_fundamentalPoly`,
  `scalarEval_eq_sum_fundamentalPoly`, `l2OpNorm_scalarEval_le_sqrt_mul_blockStack`,
  `exists_nonUnique_fundamentalPoly_i_ne_j`.
- **Generic and almost-sure nonsingularity and non-vacuity witness**:
  `volume_not_isUnit_blockVandermonde_eq_zero`, `ae_isUnit_blockVandermonde_volume`,
  `ae_isUnit_blockVandermonde_pi_stdGaussianMatrix`, `exists_blockVandermonde_fin3_fin2_witness`.

## Source correspondence

- `arXiv_new.tex`:
  - Section 2.3 (`\eqref{eq:defvand}`, lines 322–331; lines 354–358): `blockVandermonde`,
    `blockVandermonde_finTwo_eq_blockVandermondeTwoProd`, `not_isUnit_blockVandermonde_exB1_exB2`.
  - Section 2.3, Definition 3 (`\label{def:fp}`, lines 334–341) and Proposition 1
    (`\label{prop:interpolation}`, lines 346–352): `IsFundamentalPoly`, `fundamentalPoly`,
    `isFundamentalPoly_fundamentalPoly_of_isUnit`, `fundamentalPoly_eq_of_isFundamentalPoly`,
    `existsUnique_isFundamentalPoly_of_isUnit`, `leftEval_eq_sum_fundamentalPoly`,
    `scalarEval_eq_sum_fundamentalPoly`.
  - Section 2.3, Proposition 2 (`\label{prop:nonsingular}`, lines 360–390):
    `volume_not_isUnit_blockVandermonde_eq_zero`, `ae_isUnit_blockVandermonde_volume`,
    `ae_isUnit_blockVandermonde_pi_stdGaussianMatrix`.
  - Section 2.5 (`\label{thm:interpolation}`, line 695) and Section 3.1
    (`\eqref{eq:pfthmmain2}`–`\eqref{eq:pfthmmain4}`, lines 834–883): `blockVandermondeRect`,
    `blockStack`, `blockVandermondeRect_mul_blockStack`, `l2OpNorm_apply_le_l2OpNorm_blockStack`,
    `l2OpNorm_blockStack_le`, `blockDiagProd`, `l2OpNorm_blockDiagProd_le`,
    `blockDiagProd_mul_blockVandermondeRect`, `l2OpNorm_blockVandermondeRect_mul_inv_le`,
    `l2OpNorm_blockVandermondeRect_mul_inv_le_sqrt_mul`,
    `l2OpNorm_scalarEval_le_sqrt_mul_blockStack`.

## Formalization Notes

- `arXiv_new.tex`, Section 2.3, Definition 3 (`\label{def:fp}`,
  line 338, `arXiv:2507.10144v2`): the defining condition prints
  $F_i(B_j) = \delta_{ij} I$ for $1 \le i \neq j \le d$ rather than $1 \le i, j \le d$ (omitting
  the diagonal normalization $i = j$, and line 340 prints $\{F_1, \dots, F_k\}$ instead of $F_d$).
  Omitting $i = j$ leaves $F_i(B_i)$ unconstrained, so uniqueness in `\label{prop:interpolation}`
  fails under the literal $i \neq j$ condition, witnessed on nonsingular $2 \times 2$ blocks at
  $d = 2$ in `exists_nonUnique_fundamentalPoly_i_ne_j`. `IsFundamentalPoly` formalizes the
  intended condition over all $j \in \mathrm{Fin}\,d$.
-/

public section

namespace Papers.arxiv_2507_10144

open MeasureTheory
open TauCeti.Probability
open scoped Matrix Matrix.Norms.L2Operator

/-! ### 1. Block Vandermonde, Block-Diagonal, and Stacked Matrix Operators -/

section BlockVandermondeAndStack

/-- Rectangular $rb \times db$ block Vandermonde matrix associated to
`B : Fin r → Matrix (Fin b) (Fin b) ℝ`, whose `(i, j)`-th $b \times b$ block is `B i ^ j.1`. -/
def blockVandermondeRect {r d b : ℕ} (B : Fin r → Matrix (Fin b) (Fin b) ℝ) :
    Matrix (Fin r × Fin b) (Fin d × Fin b) ℝ := Matrix.of fun p q ↦ (B p.1 ^ q.1.1) p.2 q.2
/-- Definitional expansion of `blockVandermondeRect`. -/
theorem blockVandermondeRect_def {r d b : ℕ} (B : Fin r → Matrix (Fin b) (Fin b) ℝ) :
    (blockVandermondeRect B : Matrix (Fin r × Fin b) (Fin d × Fin b) ℝ) =
      Matrix.of fun p q ↦ (B p.1 ^ q.1.1) p.2 q.2 := by rfl
/-- Entrywise evaluation of `blockVandermondeRect`. -/
@[grind =] theorem blockVandermondeRect_apply {r d b : ℕ}
    (B : Fin r → Matrix (Fin b) (Fin b) ℝ) (p : Fin r × Fin b) (q : Fin d × Fin b) :
    blockVandermondeRect B p q = (B p.1 ^ q.1.1) p.2 q.2 := by rfl

/-- Square $db \times db$ block Vandermonde matrix associated to
`B : Fin d → Matrix (Fin b) (Fin b) ℝ`, whose `(i, j)`-th $b \times b$ block is `B i ^ j.1`. -/
def blockVandermonde {d b : ℕ} (B : Fin d → Matrix (Fin b) (Fin b) ℝ) :
    Matrix (Fin d × Fin b) (Fin d × Fin b) ℝ := blockVandermondeRect B
/-- Definitional expansion of `blockVandermonde`. -/
theorem blockVandermonde_def {d b : ℕ} (B : Fin d → Matrix (Fin b) (Fin b) ℝ) :
    blockVandermonde B = blockVandermondeRect B := by rfl
/-- Entrywise evaluation of `blockVandermonde`. -/
@[grind =] theorem blockVandermonde_apply {d b : ℕ} (B : Fin d → Matrix (Fin b) (Fin b) ℝ)
    (p q : Fin d × Fin b) : blockVandermonde B p q = (B p.1 ^ q.1.1) p.2 q.2 := by rfl

/-- On two blocks (`d = 2`), `blockVandermonde B` coincides with
`blockVandermondeTwoProd (B 0) (B 1)`. -/
theorem blockVandermonde_finTwo_eq_blockVandermondeTwoProd {b : ℕ}
    (B : Fin 2 → Matrix (Fin b) (Fin b) ℝ) :
    blockVandermonde B = blockVandermondeTwoProd (B 0) (B 1) := by
  rw [blockVandermondeTwoProd_eq_pow]; ext ⟨i, u⟩ ⟨j, v⟩
  fin_cases i <;> simp [blockVandermonde_apply]

/-- Despite `exB1` and `exB2` having disjoint complex spectra, their square block
Vandermonde matrix `blockVandermonde ![exB1, exB2]` is singular. -/
theorem not_isUnit_blockVandermonde_exB1_exB2 : ¬ IsUnit (blockVandermonde ![exB1, exB2]) := by
  rw [blockVandermonde_finTwo_eq_blockVandermondeTwoProd]
  exact not_isUnit_blockVandermondeTwoProd_exB1_exB2

/-- Column-block stacking operator assembling `M : Fin r → Matrix (Fin b) (Fin c) ℝ` into an
$rb \times c$ matrix `[M 0ᵀ, ..., M (r - 1)ᵀ]ᵀ`. -/
def blockStack {r b c : ℕ} (M : Fin r → Matrix (Fin b) (Fin c) ℝ) :
    Matrix (Fin r × Fin b) (Fin c) ℝ := Matrix.of fun p j ↦ M p.1 p.2 j
/-- Definitional expansion of `blockStack`. -/
theorem blockStack_def {r b c : ℕ} (M : Fin r → Matrix (Fin b) (Fin c) ℝ) :
    blockStack M = Matrix.of fun p j ↦ M p.1 p.2 j := by rfl
/-- Entrywise evaluation of `blockStack`. -/
@[grind =] theorem blockStack_apply {r b c : ℕ} (M : Fin r → Matrix (Fin b) (Fin c) ℝ)
    (p : Fin r × Fin b) (j : Fin c) : blockStack M p j = M p.1 p.2 j := by rfl

/-- Block extraction operator inverse to `blockStack`, reading the `k`-th $b \times c$ row
block of `C : Matrix (Fin r × Fin b) (Fin c) ℝ`. -/
def blockUnstack {r b c : ℕ} (C : Matrix (Fin r × Fin b) (Fin c) ℝ) (k : Fin r) :
    Matrix (Fin b) (Fin c) ℝ := Matrix.of fun i j ↦ C (k, i) j
/-- Definitional expansion of `blockUnstack`. -/
theorem blockUnstack_def {r b c : ℕ} (C : Matrix (Fin r × Fin b) (Fin c) ℝ) (k : Fin r) :
    blockUnstack C k = Matrix.of fun i j ↦ C (k, i) j := by rfl
/-- Entrywise evaluation of `blockUnstack`. -/
@[grind =] theorem blockUnstack_apply {r b c : ℕ} (C : Matrix (Fin r × Fin b) (Fin c) ℝ)
    (k : Fin r) (i : Fin b) (j : Fin c) : blockUnstack C k i j = C (k, i) j := by rfl
@[simp] theorem blockUnstack_blockStack {r b c : ℕ} (M : Fin r → Matrix (Fin b) (Fin c) ℝ) :
    blockUnstack (blockStack M) = M := by funext k; ext i j; rfl
@[simp] theorem blockStack_blockUnstack {r b c : ℕ} (C : Matrix (Fin r × Fin b) (Fin c) ℝ) :
    blockStack (blockUnstack C) = C := by ext ⟨k, i⟩ j; rfl

/-- `blockStack` is injective. -/
theorem blockStack_injective {r b c : ℕ} : Function.Injective (@blockStack r b c) := fun M N h ↦ by
  rw [← blockUnstack_blockStack M, h, blockUnstack_blockStack]
/-- Two block stacks are equal if and only if their underlying block families are equal. -/
@[simp, grind =] theorem blockStack_inj {r b c : ℕ} {M N : Fin r → Matrix (Fin b) (Fin c) ℝ} :
    blockStack M = blockStack N ↔ M = N := blockStack_injective.eq_iff
@[simp] theorem blockStack_zero {r b c : ℕ} :
    blockStack (0 : Fin r → Matrix (Fin b) (Fin c) ℝ) = 0 := by ext ⟨k, i⟩ j; rfl
@[simp] theorem blockStack_add {r b c : ℕ} (M N : Fin r → Matrix (Fin b) (Fin c) ℝ) :
    blockStack (M + N) = blockStack M + blockStack N := by ext ⟨k, i⟩ j; rfl
@[simp] theorem blockStack_sub {r b c : ℕ} (M N : Fin r → Matrix (Fin b) (Fin c) ℝ) :
    blockStack (M - N) = blockStack M - blockStack N := by ext ⟨k, i⟩ j; rfl
@[simp] theorem blockStack_mul_right {r b c e : ℕ} (M : Fin r → Matrix (Fin b) (Fin c) ℝ)
    (A : Matrix (Fin c) (Fin e) ℝ) :
    blockStack (fun i ↦ M i * A) = blockStack M * A := by
  ext ⟨i, u⟩ v; simp [blockStack_apply, Matrix.mul_apply]

/-- Multiplying `blockVandermondeRect B` on the right by `blockStack Φ` evaluates `Φ`
on the left at each matrix `B i`:
`blockVandermondeRect B * blockStack Φ = blockStack fun i ↦ leftEval Φ (B i)`. -/
theorem blockVandermondeRect_mul_blockStack {r d b : ℕ}
    (B : Fin r → Matrix (Fin b) (Fin b) ℝ) (Φ : Fin d → Matrix (Fin b) (Fin b) ℝ) :
    blockVandermondeRect B * blockStack Φ = blockStack fun i ↦ leftEval Φ (B i) := by
  ext ⟨i, u⟩ v
  have hleft : leftEval Φ (B i) u v =
      ∑ k : Fin d, ∑ w : Fin b, (B i ^ (k : ℕ)) u w * Φ k w v := by
    change (∑ k : Fin d, B i ^ (k : ℕ) * Φ k) u v = _
    simp only [Matrix.sum_apply, Matrix.mul_apply]
  rw [blockStack_apply, hleft]
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, blockVandermondeRect_apply, blockStack_apply]

/-- Multiplying the square `blockVandermonde B` on the right by `blockStack Φ`
evaluates `Φ` on the left at each node `B i`. -/
theorem blockVandermonde_mul_blockStack {d b : ℕ} (B Φ : Fin d → Matrix (Fin b) (Fin b) ℝ) :
    blockVandermonde B * blockStack Φ = blockStack fun i ↦ leftEval Φ (B i) := by
  rw [blockVandermonde_def]
  exact blockVandermondeRect_mul_blockStack B Φ

private lemma l2OpNorm_eq_norm {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) : Matrix.l2OpNorm A = ‖A‖ := by
  rw [Matrix.l2OpNorm_def, Matrix.l2_opNorm_def]

/-- Every individual block `M k` has Euclidean operator norm bounded by `‖blockStack M‖`. -/
theorem l2OpNorm_apply_le_l2OpNorm_blockStack {r b c : ℕ}
    (M : Fin r → Matrix (Fin b) (Fin c) ℝ) (k : Fin r) : ‖M k‖ ≤ ‖blockStack M‖ := by
  have hsel : M k = MatrixPolynomial.blockRowSelector (𝕜 := ℝ) (n := b) k * blockStack M := by
    ext i j
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, MatrixPolynomial.blockRowSelector_apply,
      blockStack_apply, ite_mul, one_mul, zero_mul]
    rw [Finset.sum_eq_single k]
    · rw [Finset.sum_eq_single i]
      · simp
      · intro u _ hui; simp [hui]
      · intro hi; exact False.elim (hi (Finset.mem_univ i))
    · intro a _ hak; simp [hak]
    · intro hk; exact False.elim (hk (Finset.mem_univ k))
  have h1 : ‖MatrixPolynomial.blockRowSelector (𝕜 := ℝ) (n := b) k‖ ≤ 1 := by
    rw [← l2OpNorm_eq_norm]; exact MatrixPolynomial.l2OpNorm_blockRowSelector_le_one k
  calc
    ‖M k‖ = ‖MatrixPolynomial.blockRowSelector (𝕜 := ℝ) (n := b) k * blockStack M‖ := by rw [hsel]
    _ ≤ ‖MatrixPolynomial.blockRowSelector (𝕜 := ℝ) (n := b) k‖ * ‖blockStack M‖ :=
          Matrix.l2_opNorm_mul _ _
    _ ≤ 1 * ‖blockStack M‖ := mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
    _ = ‖blockStack M‖ := one_mul _

/-- Squared-sum spectral operator norm bound for `blockStack`:
`‖blockStack M‖ ≤ √(∑ k, ‖M k‖ ^ 2)`. -/
theorem l2OpNorm_blockStack_le_sqrt_sum {r b c : ℕ} (M : Fin r → Matrix (Fin b) (Fin c) ℝ) :
    ‖blockStack M‖ ≤ Real.sqrt (∑ k : Fin r, ‖M k‖ ^ 2) := by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound (Matrix.toEuclideanRectCLM (blockStack M))
    (Real.sqrt_nonneg _) fun x ↦ ?_
  set y : EuclideanSpace ℝ (Fin r × Fin b) := Matrix.toEuclideanRectCLM (blockStack M) x
  have hslice (k : Fin r) : MatrixPolynomial.blockVec y k = Matrix.toEuclideanRectCLM (M k) x := by
    apply WithLp.ofLp_injective 2; ext i
    simp [MatrixPolynomial.blockVec_ofLp, y, Matrix.mulVec, dotProduct, blockStack_apply]
  have hsq : ‖y‖ ^ 2 ≤ (Real.sqrt (∑ k : Fin r, ‖M k‖ ^ 2) * ‖x‖) ^ 2 := by
    rw [MatrixPolynomial.norm_sq_eq_sum_blockVec, mul_pow,
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _), Finset.sum_mul]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    rw [hslice k, ← mul_pow]
    refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mpr ?_
    simpa [Matrix.l2_opNorm_def] using (Matrix.toEuclideanRectCLM (M k)).le_opNorm x
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg x))).mp hsq

private lemma sqrt_sum_sq_le_sqrt_mul_sup' {r : ℕ} (hr : 1 ≤ r) (f : Fin r → ℝ)
    (hf : ∀ k : Fin r, 0 ≤ f k) :
    Real.sqrt (∑ k : Fin r, f k ^ 2) ≤
      Real.sqrt r * Finset.univ.sup' ⟨⟨0, hr⟩, Finset.mem_univ _⟩ f := by
  let S : ℝ := Finset.univ.sup' ⟨⟨0, hr⟩, Finset.mem_univ _⟩ f
  have hS0 : 0 ≤ S := (hf ⟨0, hr⟩).trans (Finset.le_sup' f (Finset.mem_univ ⟨0, hr⟩))
  have hsum : ∑ k : Fin r, f k ^ 2 ≤ (r : ℝ) * S ^ 2 :=
    (Finset.sum_le_sum fun k _ ↦
      (sq_le_sq₀ (hf k) hS0).mpr (Finset.le_sup' f (Finset.mem_univ k))).trans_eq (by simp)
  exact (Real.sqrt_le_sqrt hsum).trans_eq
    (by rw [Real.sqrt_mul (Nat.cast_nonneg r), Real.sqrt_sq hS0])

/-- Uniform-maximum spectral operator norm bound for `blockStack`: when `1 ≤ r`,
`‖blockStack M‖ ≤ √r * sup'_k ‖M k‖`. -/
theorem l2OpNorm_blockStack_le {r b c : ℕ} (hr : 1 ≤ r) (M : Fin r → Matrix (Fin b) (Fin c) ℝ) :
    ‖blockStack M‖ ≤
      Real.sqrt r * Finset.univ.sup' ⟨⟨0, hr⟩, Finset.mem_univ _⟩ (fun k : Fin r ↦ ‖M k‖) := by
  exact (l2OpNorm_blockStack_le_sqrt_sum M).trans
    (sqrt_sum_sq_le_sqrt_mul_sup' hr (fun k ↦ ‖M k‖) fun k ↦ norm_nonneg (M k))

/-! ### Block-Diagonal Operators on `Fin r × Fin b` and Section 3.1 Norm Reductions -/

/-- Block-diagonal matrix on `Fin r × Fin b` with diagonal blocks
`D : Fin r → Matrix (Fin b) (Fin b) ℝ`, placing `D i` on the `(i, i)`-th $b \times b$ block and `0`
off the block diagonal. -/
def blockDiagProd {r b : ℕ} (D : Fin r → Matrix (Fin b) (Fin b) ℝ) :
    Matrix (Fin r × Fin b) (Fin r × Fin b) ℝ :=
  Matrix.of fun p q ↦ if p.1 = q.1 then D p.1 p.2 q.2 else 0
/-- Definitional expansion of `blockDiagProd`. -/
theorem blockDiagProd_def {r b : ℕ} (D : Fin r → Matrix (Fin b) (Fin b) ℝ) :
    blockDiagProd D = Matrix.of fun p q ↦ if p.1 = q.1 then D p.1 p.2 q.2 else 0 := by rfl
/-- Entrywise evaluation of `blockDiagProd`. -/
@[grind =] theorem blockDiagProd_apply {r b : ℕ} (D : Fin r → Matrix (Fin b) (Fin b) ℝ)
    (p q : Fin r × Fin b) : blockDiagProd D p q = if p.1 = q.1 then D p.1 p.2 q.2 else 0 := by rfl

/-- `blockDiagProd D` is obtained from `Matrix.blockDiagonal D` by swapping `Fin r × Fin b`
via `Equiv.prodComm`. -/
theorem blockDiagProd_eq_submatrix_blockDiagonal {r b : ℕ} (D : Fin r → Matrix (Fin b) (Fin b) ℝ) :
    blockDiagProd D = (Matrix.blockDiagonal D).submatrix
      (Equiv.prodComm (Fin r) (Fin b)) (Equiv.prodComm (Fin r) (Fin b)) := by
  ext ⟨i, u⟩ ⟨j, v⟩; simp [blockDiagProd_apply, Matrix.blockDiagonal_apply]
/-- Determinant of `blockDiagProd`: `(blockDiagProd D).det = ∏ i, (D i).det`. -/
theorem det_blockDiagProd {r b : ℕ} (D : Fin r → Matrix (Fin b) (Fin b) ℝ) :
    (blockDiagProd D).det = ∏ i : Fin r, (D i).det := by
  rw [blockDiagProd_eq_submatrix_blockDiagonal, Matrix.det_submatrix_equiv_self,
    Matrix.det_blockDiagonal]
@[simp] theorem blockDiagProd_one {r b : ℕ} :
    blockDiagProd (fun _ : Fin r ↦ (1 : Matrix (Fin b) (Fin b) ℝ)) = 1 := by
  ext ⟨i, u⟩ ⟨j, v⟩; by_cases hij : i = j <;> simp [blockDiagProd_apply, hij, Matrix.one_apply]
@[simp] theorem blockDiagProd_mul {r b : ℕ} (D₁ D₂ : Fin r → Matrix (Fin b) (Fin b) ℝ) :
    blockDiagProd D₁ * blockDiagProd D₂ = blockDiagProd (fun i ↦ D₁ i * D₂ i) := by
  ext ⟨i, u⟩ ⟨j, v⟩; simp only [Matrix.mul_apply, Fintype.sum_prod_type, blockDiagProd_apply]
  by_cases hij : i = j
  · subst hij; rw [Finset.sum_eq_single i]
    · simp
    · intro k _ hki; simp [hki.symm]
    · intro hi; exact False.elim (hi (Finset.mem_univ i))
  · simp only [hij, ↓reduceIte]
    refine Finset.sum_eq_zero fun k _ ↦ Finset.sum_eq_zero fun w _ ↦ ?_
    by_cases hik : i = k
    · subst hik; simp [hij]
    · simp [hik]

/-- `blockDiagProd D` is invertible if and only if each diagonal block `D i` is invertible.
-/
theorem isUnit_blockDiagProd_iff {r b : ℕ} (D : Fin r → Matrix (Fin b) (Fin b) ℝ) :
    IsUnit (blockDiagProd D) ↔ ∀ i : Fin r, IsUnit (D i) := by
  simp_rw [Matrix.isUnit_iff_isUnit_det, det_blockDiagProd, isUnit_iff_ne_zero,
    Finset.prod_ne_zero_iff, Finset.mem_univ, forall_true_left]
/-- When every block `D i` is invertible, `(blockDiagProd D)⁻¹ = blockDiagProd (fun i ↦ (D i)⁻¹)`.
-/
theorem inv_blockDiagProd {r b : ℕ} {D : Fin r → Matrix (Fin b) (Fin b) ℝ}
    (hD : ∀ i : Fin r, IsUnit (D i)) : (blockDiagProd D)⁻¹ = blockDiagProd (fun i ↦ (D i)⁻¹) := by
  refine Matrix.inv_eq_right_inv ?_; rw [blockDiagProd_mul]
  have hmul : (fun i : Fin r ↦ D i * (D i)⁻¹) = fun _ ↦ 1 :=
    funext fun i ↦ Matrix.mul_nonsing_inv (D i) ((Matrix.isUnit_iff_isUnit_det _).mp (hD i))
  rw [hmul, blockDiagProd_one]

private lemma l2OpNorm_blockDiagProd_le_of_bound {r b : ℕ}
    (D : Fin r → Matrix (Fin b) (Fin b) ℝ) {S : ℝ} (hS0 : 0 ≤ S) (hD : ∀ i : Fin r, ‖D i‖ ≤ S) :
    ‖blockDiagProd D‖ ≤ S := by
  let M : Matrix (Fin r) (Fin r) (Matrix (Fin b) (Fin b) ℝ) :=
    Matrix.of fun i j ↦ if i = j then D i else 0
  have hcomp : Matrix.comp (Fin r) (Fin r) (Fin b) (Fin b) ℝ M = blockDiagProd D := by
    ext ⟨i, u⟩ ⟨j, v⟩; by_cases hij : i = j <;> simp [M, hij, blockDiagProd_apply]
  rw [← l2OpNorm_eq_norm, ← hcomp]
  refine MatrixPolynomial.l2OpNorm_comp_le_of_unique_block_per_row_col M (fun a ↦ some a)
    (fun a₁ a₂ _ h₁ h₂ ↦ Option.some.inj (h₁.trans h₂.symm))
    (fun a j hne ↦ by simp only [ne_eq, Option.some.injEq] at hne; simp [M, hne]) hS0 fun a j ↦ ?_
  by_cases haj : a = j
  · subst haj; simp only [M, Matrix.of_apply, ↓reduceIte, l2OpNorm_eq_norm]; exact hD a
  · simp [M, haj, hS0]
private lemma nonneg_and_le_sup'_univ {r : ℕ} (hr : 1 ≤ r) (f : Fin r → ℝ)
    (hf : ∀ i : Fin r, 0 ≤ f i) :
    0 ≤ Finset.univ.sup' ⟨⟨0, hr⟩, Finset.mem_univ _⟩ f ∧
      ∀ i : Fin r, f i ≤ Finset.univ.sup' ⟨⟨0, hr⟩, Finset.mem_univ _⟩ f :=
  ⟨(hf ⟨0, hr⟩).trans (Finset.le_sup' f (Finset.mem_univ ⟨0, hr⟩)),
    fun i ↦ Finset.le_sup' f (Finset.mem_univ i)⟩
/-- Spectral operator norm bound for `blockDiagProd`: when `1 ≤ r`,
`‖blockDiagProd D‖ ≤ sup'_i ‖D i‖`. -/
theorem l2OpNorm_blockDiagProd_le {r b : ℕ} (hr : 1 ≤ r) (D : Fin r → Matrix (Fin b) (Fin b) ℝ) :
    ‖blockDiagProd D‖ ≤ Finset.univ.sup' ⟨⟨0, hr⟩, Finset.mem_univ _⟩ (fun i : Fin r ↦ ‖D i‖) := by
  obtain ⟨h0, hle⟩ := nonneg_and_le_sup'_univ hr (fun i ↦ ‖D i‖) (fun i ↦ norm_nonneg (D i))
  exact l2OpNorm_blockDiagProd_le_of_bound D h0 hle

private lemma sim_pow_of_isUnit {b : ℕ} {B₀ Ω₀ Λ₀ : Matrix (Fin b) (Fin b) ℝ}
    (hΩ : IsUnit Ω₀) (hB₀ : B₀ = Ω₀⁻¹ * Λ₀ * Ω₀) (k : ℕ) : B₀ ^ k = Ω₀⁻¹ * Λ₀ ^ k * Ω₀ := by
  have hdet : IsUnit Ω₀.det := (Matrix.isUnit_iff_isUnit_det Ω₀).mp hΩ
  induction k with
  | zero => simp [Matrix.nonsing_inv_mul Ω₀ hdet]
  | succ k ih =>
    calc
      B₀ ^ (k + 1) = (Ω₀⁻¹ * Λ₀ ^ k * Ω₀) * (Ω₀⁻¹ * Λ₀ * Ω₀) := by rw [pow_succ, ih, hB₀]
      _ = Ω₀⁻¹ * Λ₀ ^ k * (Ω₀ * Ω₀⁻¹) * Λ₀ * Ω₀ := by simp only [Matrix.mul_assoc]
      _ = Ω₀⁻¹ * (Λ₀ ^ k * Λ₀) * Ω₀ := by
          rw [Matrix.mul_nonsing_inv Ω₀ hdet, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = Ω₀⁻¹ * Λ₀ ^ (k + 1) * Ω₀ := by rw [← pow_succ]

/-- Block-diagonal similarity factorization of `blockVandermondeRect`: if each `Ω i` is
invertible and `B i = (Ω i)⁻¹ * Λ i * Ω i`, then `blockDiagProd Ω * blockVandermondeRect B` has
`(i, j)`-th block `Λ i ^ j.1 * Ω i`. -/
theorem blockDiagProd_mul_blockVandermondeRect {r d b : ℕ}
    {Ω Λ B : Fin r → Matrix (Fin b) (Fin b) ℝ}
    (hΩ : ∀ i : Fin r, IsUnit (Ω i)) (hB : ∀ i : Fin r, B i = (Ω i)⁻¹ * Λ i * Ω i) :
    blockDiagProd Ω * (blockVandermondeRect B : Matrix (Fin r × Fin b) (Fin d × Fin b) ℝ) =
      Matrix.of fun p q ↦ (Λ p.1 ^ q.1.1 * Ω p.1) p.2 q.2 := by
  ext ⟨i, u⟩ ⟨j, v⟩
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, blockDiagProd_apply,
    blockVandermondeRect_apply, Matrix.of_apply]
  rw [Finset.sum_eq_single i]
  · simp only [↓reduceIte]
    have hpow := sim_pow_of_isUnit (hΩ i) (hB i) j.1
    have hdet : IsUnit (Ω i).det := (Matrix.isUnit_iff_isUnit_det _).mp (hΩ i)
    have hmul : Ω i * (B i ^ j.1) = Λ i ^ j.1 * Ω i := by
      rw [hpow, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hdet,
        Matrix.one_mul]
    exact congrFun (congrFun hmul u) v
  · intro k _ hki; exact Finset.sum_eq_zero fun w _ ↦ by simp [hki.symm]
  · intro hi; exact False.elim (hi (Finset.mem_univ i))

private lemma l2OpNorm_singleCol_eq {m : Type*} [Fintype m] {b : ℕ} (j₀ : Fin b)
    (w : EuclideanSpace ℝ m) :
    ‖(Matrix.of fun p (j : Fin b) ↦ if j = j₀ then w.ofLp p else 0)‖ = ‖w‖ := by
  set A : Matrix m (Fin b) ℝ := Matrix.of fun p j ↦ if j = j₀ then w.ofLp p else 0
  have hact (x : EuclideanSpace ℝ (Fin b)) : Matrix.toEuclideanRectCLM A x = x.ofLp j₀ • w := by
    apply WithLp.ofLp_injective 2; ext p
    change (A *ᵥ x.ofLp) p = x.ofLp j₀ * w.ofLp p
    simp only [Matrix.mulVec, dotProduct, A, Matrix.of_apply, ite_mul, zero_mul]
    rw [Finset.sum_eq_single j₀]
    · simp [mul_comm]
    · intro j _ hjj₀; simp [hjj₀]
    · intro hj₀; exact False.elim (hj₀ (Finset.mem_univ j₀))
  refine le_antisymm ?_ ?_
  · rw [Matrix.l2_opNorm_def]
    refine ContinuousLinearMap.opNorm_le_bound (Matrix.toEuclideanRectCLM A) (norm_nonneg w)
      fun x ↦ ?_
    rw [hact x, norm_smul, mul_comm]
    exact mul_le_mul_of_nonneg_left (PiLp.norm_apply_le x j₀) (norm_nonneg w)
  · let e₀ : EuclideanSpace ℝ (Fin b) := PiLp.single 2 j₀ (1 : ℝ)
    have he₀ : ‖e₀‖ = 1 := by simp [e₀, PiLp.norm_single]
    have hAe₀ : Matrix.toEuclideanRectCLM A e₀ = w := by rw [hact e₀]; simp [e₀]
    calc
      ‖w‖ = ‖Matrix.toEuclideanRectCLM A e₀‖ := by rw [hAe₀]
      _ ≤ ‖A‖ * ‖e₀‖ := by
          simpa [Matrix.l2_opNorm_def] using (Matrix.toEuclideanRectCLM A).le_opNorm e₀
      _ = ‖A‖ := by rw [he₀, mul_one]

/-- Ratio-free matrix-polynomial reduction for
`‖blockVandermondeRect B_perp * (blockVandermonde B)⁻¹‖`: if `1 ≤ b`, `blockVandermonde B` is
invertible, `0 ≤ K`, and `‖blockStack (fun j ↦ leftEval Φ (B_perp j))‖ ≤ K * ‖blockStack (fun i ↦
leftEval Φ (B i))‖` holds for every degree-`≤ d - 1` matrix polynomial `Φ`, then
`‖blockVandermondeRect B_perp * (blockVandermonde B)⁻¹‖ ≤ K`. -/
theorem l2OpNorm_blockVandermondeRect_mul_inv_le {r d b : ℕ} (hb : 1 ≤ b)
    {B : Fin d → Matrix (Fin b) (Fin b) ℝ} (hV : IsUnit (blockVandermonde B))
    (B_perp : Fin r → Matrix (Fin b) (Fin b) ℝ) {K : ℝ} (hK : 0 ≤ K)
    (h : ∀ Φ : Fin d → Matrix (Fin b) (Fin b) ℝ,
      ‖blockStack fun j ↦ leftEval Φ (B_perp j)‖ ≤
        K * ‖blockStack fun i ↦ leftEval Φ (B i)‖) :
    ‖blockVandermondeRect B_perp * (blockVandermonde B)⁻¹‖ ≤ K := by
  let j₀ : Fin b := ⟨0, hb⟩
  have hdet : IsUnit (blockVandermonde B).det := (Matrix.isUnit_iff_isUnit_det _).mp hV
  set M : Matrix (Fin r × Fin b) (Fin d × Fin b) ℝ :=
    blockVandermondeRect B_perp * (blockVandermonde B)⁻¹
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound (Matrix.toEuclideanRectCLM M) hK fun z ↦ ?_
  let y : EuclideanSpace ℝ (Fin d × Fin b) := Matrix.toEuclideanRectCLM (blockVandermonde B)⁻¹ z
  let C : Matrix (Fin d × Fin b) (Fin b) ℝ := Matrix.of fun p j ↦ if j = j₀ then y.ofLp p else 0
  let Φ : Fin d → Matrix (Fin b) (Fin b) ℝ := blockUnstack C
  have hC : blockStack Φ = C := blockStack_blockUnstack C
  have hmul_col : ∀ {α : Type} [Fintype α] (A : Matrix α (Fin d × Fin b) ℝ),
      A * C = Matrix.of fun p (j : Fin b) ↦
        if j = j₀ then (Matrix.toEuclideanRectCLM A y).ofLp p else 0 := by
    intro α _ A; ext p j
    simp only [Matrix.mul_apply, C, Matrix.of_apply, mul_ite, mul_zero]
    by_cases hj : j = j₀
    · subst hj; simp [Matrix.mulVec, dotProduct]
    · simp [hj]
  have hVy : Matrix.toEuclideanRectCLM (blockVandermonde B) y = z := by
    apply WithLp.ofLp_injective 2
    change blockVandermonde B *ᵥ ((blockVandermonde B)⁻¹ *ᵥ z.ofLp) = z.ofLp
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]
  have hMy : Matrix.toEuclideanRectCLM (blockVandermondeRect B_perp) y =
      Matrix.toEuclideanRectCLM M z := by
    apply WithLp.ofLp_injective 2
    change blockVandermondeRect B_perp *ᵥ ((blockVandermonde B)⁻¹ *ᵥ z.ofLp) = M *ᵥ z.ofLp
    rw [Matrix.mulVec_mulVec]
  have hnorm_perp : ‖blockStack fun j ↦ leftEval Φ (B_perp j)‖ =
      ‖Matrix.toEuclideanRectCLM M z‖ := by
    rw [← blockVandermondeRect_mul_blockStack, hC, hmul_col, hMy, l2OpNorm_singleCol_eq]
  have hnorm_base : ‖blockStack fun i ↦ leftEval Φ (B i)‖ = ‖z‖ := by
    rw [← blockVandermonde_mul_blockStack, hC, hmul_col, hVy, l2OpNorm_singleCol_eq]
  simpa only [hnorm_perp, hnorm_base] using h Φ

/-- Pointwise-block matrix-polynomial reduction for
`‖blockVandermondeRect B_perp * (blockVandermonde B)⁻¹‖`: if `1 ≤ r`, `1 ≤ b`,
`blockVandermonde B` is invertible, `0 ≤ K`, and
`‖leftEval Φ (B_perp j)‖ ≤ K * ‖blockStack (fun i ↦ leftEval Φ (B i))‖` holds for all `Φ` and `j`,
then `‖blockVandermondeRect B_perp * (blockVandermonde B)⁻¹‖ ≤ √r * K`. -/
theorem l2OpNorm_blockVandermondeRect_mul_inv_le_sqrt_mul {r d b : ℕ} (hr : 1 ≤ r) (hb : 1 ≤ b)
    {B : Fin d → Matrix (Fin b) (Fin b) ℝ} (hV : IsUnit (blockVandermonde B))
    (B_perp : Fin r → Matrix (Fin b) (Fin b) ℝ) {K : ℝ} (hK : 0 ≤ K)
    (h : ∀ (Φ : Fin d → Matrix (Fin b) (Fin b) ℝ) (j : Fin r),
      ‖leftEval Φ (B_perp j)‖ ≤ K * ‖blockStack fun i ↦ leftEval Φ (B i)‖) :
    ‖blockVandermondeRect B_perp * (blockVandermonde B)⁻¹‖ ≤ Real.sqrt r * K := by
  refine l2OpNorm_blockVandermondeRect_mul_inv_le hb hV B_perp (by positivity) fun Φ ↦ ?_
  calc
    ‖blockStack fun j ↦ leftEval Φ (B_perp j)‖
        ≤ Real.sqrt r * Finset.univ.sup' ⟨⟨0, hr⟩, Finset.mem_univ _⟩
            (fun j : Fin r ↦ ‖leftEval Φ (B_perp j)‖) :=
          l2OpNorm_blockStack_le hr _
    _ ≤ Real.sqrt r * (K * ‖blockStack fun i ↦ leftEval Φ (B i)‖) := by
          gcongr; exact Finset.sup'_le _ _ fun j _ ↦ h Φ j
    _ = (Real.sqrt r * K) * ‖blockStack fun i ↦ leftEval Φ (B i)‖ := by ring

end BlockVandermondeAndStack

/-! ### 2. Fundamental Matrix Polynomials and Lagrange-Type Interpolation -/

section FundamentalPoly

private lemma leftEval_sum {ι : Type*} (s : Finset ι) {m b : ℕ}
    (F : ι → Fin m → Matrix (Fin b) (Fin b) ℝ) (X : Matrix (Fin b) (Fin b) ℝ) :
    leftEval (∑ a ∈ s, F a) X = ∑ a ∈ s, leftEval (F a) X := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih => rw [Finset.sum_insert ha, leftEval_add, ih, Finset.sum_insert ha]

/-- A matrix polynomial `F : Fin d → Matrix (Fin b) (Fin b) ℝ` of degree at most `d - 1` is a `k`-th
fundamental matrix polynomial for `B : Fin d → Matrix (Fin b) (Fin b) ℝ` if
`leftEval F (B j) = if j = k then 1 else 0` for every `j : Fin d`. -/
def IsFundamentalPoly {d b : ℕ} (B : Fin d → Matrix (Fin b) (Fin b) ℝ) (k : Fin d)
    (F : Fin d → Matrix (Fin b) (Fin b) ℝ) : Prop :=
  ∀ j : Fin d, leftEval F (B j) = if j = k then 1 else 0
/-- Characterization of `IsFundamentalPoly` via left evaluation at every node. -/
@[grind =] theorem isFundamentalPoly_iff {d b : ℕ} (B : Fin d → Matrix (Fin b) (Fin b) ℝ)
    (k : Fin d) (F : Fin d → Matrix (Fin b) (Fin b) ℝ) :
    IsFundamentalPoly B k F ↔ ∀ j : Fin d, leftEval F (B j) = if j = k then 1 else 0 := by rfl
/-- A `k`-th fundamental matrix polynomial evaluates to `1` at `B k`. -/
theorem IsFundamentalPoly.leftEval_self {d b : ℕ} {B : Fin d → Matrix (Fin b) (Fin b) ℝ}
    {k : Fin d} {F : Fin d → Matrix (Fin b) (Fin b) ℝ} (hF : IsFundamentalPoly B k F) :
    leftEval F (B k) = 1 := by simpa using hF k
/-- A `k`-th fundamental matrix polynomial evaluates to `0` at `B j` whenever `j ≠ k`. -/
theorem IsFundamentalPoly.leftEval_of_ne {d b : ℕ} {B : Fin d → Matrix (Fin b) (Fin b) ℝ}
    {k j : Fin d} {F : Fin d → Matrix (Fin b) (Fin b) ℝ} (hF : IsFundamentalPoly B k F)
    (hjk : j ≠ k) : leftEval F (B j) = 0 := by simpa [hjk] using hF j

private lemma blockStack_kroneckerDelta_eq_blockColSelector {d b : ℕ} (k : Fin d) :
    blockStack (fun j : Fin d ↦ (if j = k then 1 else 0 : Matrix (Fin b) (Fin b) ℝ)) =
      MatrixPolynomial.blockColSelector (𝕜 := ℝ) (n := b) k := by
  ext ⟨j, u⟩ v; by_cases hjk : j = k <;> simp [blockStack_apply, hjk, Matrix.one_apply]
private lemma isFundamentalPoly_iff_mul_blockStack {d b : ℕ}
    (B : Fin d → Matrix (Fin b) (Fin b) ℝ) (k : Fin d) (F : Fin d → Matrix (Fin b) (Fin b) ℝ) :
    IsFundamentalPoly B k F ↔
      blockVandermonde B * blockStack F =
        MatrixPolynomial.blockColSelector (𝕜 := ℝ) (n := b) k := by
  rw [isFundamentalPoly_iff, ← funext_iff, ← blockStack_inj,
    ← blockVandermonde_mul_blockStack, blockStack_kroneckerDelta_eq_blockColSelector]

/-- Canonical `k`-th fundamental matrix polynomial associated to
`B : Fin d → Matrix (Fin b) (Fin b) ℝ`, defined by extracting the `k`-th block column of
`(blockVandermonde B)⁻¹`. -/
noncomputable def fundamentalPoly {d b : ℕ} (B : Fin d → Matrix (Fin b) (Fin b) ℝ) (k : Fin d) :
    Fin d → Matrix (Fin b) (Fin b) ℝ :=
  fun i ↦ Matrix.of fun u v ↦ (blockVandermonde B)⁻¹ (i, u) (k, v)
/-- Definitional expansion of `fundamentalPoly`. -/
theorem fundamentalPoly_def {d b : ℕ} (B : Fin d → Matrix (Fin b) (Fin b) ℝ) (k : Fin d) :
    fundamentalPoly B k =
      fun i ↦ Matrix.of fun u v ↦ (blockVandermonde B)⁻¹ (i, u) (k, v) := by rfl
/-- Entrywise evaluation of `fundamentalPoly`. -/
@[grind =] theorem fundamentalPoly_apply {d b : ℕ} (B : Fin d → Matrix (Fin b) (Fin b) ℝ)
    (k i : Fin d) (u v : Fin b) :
    fundamentalPoly B k i u v = (blockVandermonde B)⁻¹ (i, u) (k, v) := by rfl

/-- Stacking the coefficients of `fundamentalPoly B k` yields the `k`-th block
column `(blockVandermonde B)⁻¹ * MatrixPolynomial.blockColSelector k`. -/
theorem blockStack_fundamentalPoly {d b : ℕ} (B : Fin d → Matrix (Fin b) (Fin b) ℝ) (k : Fin d) :
    blockStack (fundamentalPoly B k) =
      (blockVandermonde B)⁻¹ * MatrixPolynomial.blockColSelector (𝕜 := ℝ) (n := b) k := by
  ext ⟨i, u⟩ v
  simp only [blockStack_apply, fundamentalPoly_apply, Matrix.mul_apply,
    Fintype.sum_prod_type, MatrixPolynomial.blockColSelector_apply, mul_ite, mul_one, mul_zero]
  symm
  rw [Finset.sum_eq_single k]
  · rw [Finset.sum_eq_single v]
    · simp
    · intro w _ hwv; simp [hwv]
    · intro hv; exact False.elim (hv (Finset.mem_univ v))
  · intro j _ hjk; simp [hjk]
  · intro hk; exact False.elim (hk (Finset.mem_univ k))

/-- If `blockVandermonde B` is invertible, then `fundamentalPoly B k`
satisfies `IsFundamentalPoly B k`. -/
theorem isFundamentalPoly_fundamentalPoly_of_isUnit {d b : ℕ}
    {B : Fin d → Matrix (Fin b) (Fin b) ℝ} (hV : IsUnit (blockVandermonde B)) (k : Fin d) :
    IsFundamentalPoly B k (fundamentalPoly B k) := by
  have hdet : IsUnit (blockVandermonde B).det := (Matrix.isUnit_iff_isUnit_det _).mp hV
  rw [isFundamentalPoly_iff_mul_blockStack, blockStack_fundamentalPoly, ← Matrix.mul_assoc,
    Matrix.mul_nonsing_inv _ hdet, Matrix.one_mul]

/-- Uniqueness of fundamental matrix polynomials: if `blockVandermonde B` is invertible and
`IsFundamentalPoly B k F`, then `fundamentalPoly B k = F`. -/
theorem fundamentalPoly_eq_of_isFundamentalPoly {d b : ℕ}
    {B : Fin d → Matrix (Fin b) (Fin b) ℝ} (hV : IsUnit (blockVandermonde B))
    {k : Fin d} {F : Fin d → Matrix (Fin b) (Fin b) ℝ} (hF : IsFundamentalPoly B k F) :
    fundamentalPoly B k = F := by
  have hdet : IsUnit (blockVandermonde B).det := (Matrix.isUnit_iff_isUnit_det _).mp hV
  apply blockStack_injective
  rw [blockStack_fundamentalPoly, ← (isFundamentalPoly_iff_mul_blockStack B k F).mp hF,
    ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mul]

/-- Existence and uniqueness of the `k`-th fundamental matrix polynomial when
`blockVandermonde B` is invertible. -/
theorem existsUnique_isFundamentalPoly_of_isUnit {d b : ℕ}
    {B : Fin d → Matrix (Fin b) (Fin b) ℝ} (hV : IsUnit (blockVandermonde B)) (k : Fin d) :
    ∃! F : Fin d → Matrix (Fin b) (Fin b) ℝ, IsFundamentalPoly B k F := by
  exact ⟨fundamentalPoly B k, isFundamentalPoly_fundamentalPoly_of_isUnit hV k,
    fun _ hF ↦ (fundamentalPoly_eq_of_isFundamentalPoly hV hF).symm⟩

/-- If `blockVandermonde B` is invertible, any two length-`d` matrix polynomials having equal
left evaluations at all nodes `B j` are equal. -/
theorem eq_of_forall_leftEval_eq {d b : ℕ}
    {B : Fin d → Matrix (Fin b) (Fin b) ℝ} (hV : IsUnit (blockVandermonde B))
    {Φ Ψ : Fin d → Matrix (Fin b) (Fin b) ℝ}
    (h : ∀ j : Fin d, leftEval Φ (B j) = leftEval Ψ (B j)) : Φ = Ψ := by
  have hdet : IsUnit (blockVandermonde B).det := (Matrix.isUnit_iff_isUnit_det _).mp hV
  apply blockStack_injective
  have hmul : blockVandermonde B * blockStack Φ = blockVandermonde B * blockStack Ψ := by
    rw [blockVandermonde_mul_blockStack, blockVandermonde_mul_blockStack, funext h]
  calc
    blockStack Φ
        = ((blockVandermonde B)⁻¹ * blockVandermonde B) * blockStack Φ := by
          rw [Matrix.nonsing_inv_mul _ hdet, Matrix.one_mul]
    _ = (blockVandermonde B)⁻¹ * (blockVandermonde B * blockStack Ψ) := by
          rw [Matrix.mul_assoc, hmul]
    _ = blockStack Ψ := by
          rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mul]

/-- Coefficient-level Lagrange interpolation identity: if `blockVandermonde B` is invertible,
each coefficient `Φ i` equals `∑ k, fundamentalPoly B k i * leftEval Φ (B k)`. -/
theorem coeff_eq_sum_fundamentalPoly {d b : ℕ}
    {B : Fin d → Matrix (Fin b) (Fin b) ℝ} (hV : IsUnit (blockVandermonde B))
    (Φ : Fin d → Matrix (Fin b) (Fin b) ℝ) (i : Fin d) :
    Φ i = ∑ k : Fin d, fundamentalPoly B k i * leftEval Φ (B k) := by
  let Ψ : Fin d → Matrix (Fin b) (Fin b) ℝ :=
    ∑ k : Fin d, fun m ↦ fundamentalPoly B k m * leftEval Φ (B k)
  have hΦΨ : Φ = Ψ := eq_of_forall_leftEval_eq hV fun j ↦ by
    rw [show leftEval Ψ (B j) =
        ∑ k : Fin d, leftEval (fun m ↦ fundamentalPoly B k m * leftEval Φ (B k)) (B j) from
      leftEval_sum Finset.univ _ (B j)]
    simp_rw [leftEval_mul_right]
    have hfp : ∀ k : Fin d, leftEval (fundamentalPoly B k) (B j) = if j = k then 1 else 0 :=
      fun k ↦ (isFundamentalPoly_iff _ _ _).mp (isFundamentalPoly_fundamentalPoly_of_isUnit hV k) j
    simp_rw [hfp, ite_mul, one_mul, zero_mul]
    rw [Finset.sum_eq_single j]
    · simp
    · intro k _ hkj; simp [hkj.symm]
    · intro hj; exact False.elim (hj (Finset.mem_univ j))
  calc Φ i = Ψ i := congrFun hΦΨ i
    _ = ∑ k : Fin d, fundamentalPoly B k i * leftEval Φ (B k) := by simp [Ψ]

/-- Matrix-variable Lagrange interpolation: if `blockVandermonde B` is invertible, then for
every length-`d` matrix polynomial `Φ` and every matrix `X : Matrix (Fin b) (Fin b) ℝ`,
`leftEval Φ X = ∑ k, leftEval (fundamentalPoly B k) X * leftEval Φ (B k)`. -/
theorem leftEval_eq_sum_fundamentalPoly {d b : ℕ}
    {B : Fin d → Matrix (Fin b) (Fin b) ℝ} (hV : IsUnit (blockVandermonde B))
    (Φ : Fin d → Matrix (Fin b) (Fin b) ℝ) (X : Matrix (Fin b) (Fin b) ℝ) :
    leftEval Φ X = ∑ k : Fin d, leftEval (fundamentalPoly B k) X * leftEval Φ (B k) := by
  have hΦ : Φ = ∑ k : Fin d, fun i ↦ fundamentalPoly B k i * leftEval Φ (B k) :=
    funext fun i ↦ by rw [coeff_eq_sum_fundamentalPoly hV Φ i, Finset.sum_apply]
  conv_lhs => rw [hΦ]
  rw [leftEval_sum Finset.univ _ X]
  exact Finset.sum_congr rfl fun k _ ↦ leftEval_mul_right _ _ _

/-- Lambda-matrix Lagrange interpolation: if `blockVandermonde B` is invertible, then for
every length-`d` matrix polynomial `Φ` and scalar `lam : ℝ`,
`scalarEval Φ lam = ∑ k, scalarEval (fundamentalPoly B k) lam * leftEval Φ (B k)`. -/
theorem scalarEval_eq_sum_fundamentalPoly {d b : ℕ}
    {B : Fin d → Matrix (Fin b) (Fin b) ℝ} (hV : IsUnit (blockVandermonde B))
    (Φ : Fin d → Matrix (Fin b) (Fin b) ℝ) (lam : ℝ) :
    scalarEval Φ lam = ∑ k : Fin d, scalarEval (fundamentalPoly B k) lam * leftEval Φ (B k) := by
  simpa only [leftEval_smul_one] using
    leftEval_eq_sum_fundamentalPoly hV Φ (lam • (1 : Matrix (Fin b) (Fin b) ℝ))

private lemma l2OpNorm_scalarEval_le_of_bound {d b : ℕ}
    {B : Fin d → Matrix (Fin b) (Fin b) ℝ} (hV : IsUnit (blockVandermonde B))
    (Φ : Fin d → Matrix (Fin b) (Fin b) ℝ) (lam : ℝ) {S : ℝ} (hS0 : 0 ≤ S)
    (hS : ∀ k : Fin d, ‖scalarEval (fundamentalPoly B k) lam‖ ≤ S) :
    ‖scalarEval Φ lam‖ ≤ Real.sqrt d * ‖blockStack fun k ↦ leftEval Φ (B k)‖ * S := by
  let G : Matrix (Fin b) (Fin d × Fin b) ℝ :=
    Matrix.of fun u q ↦ scalarEval (fundamentalPoly B q.1) lam u q.2
  have hfac : scalarEval Φ lam = G * blockStack (fun k ↦ leftEval Φ (B k)) := by
    rw [scalarEval_eq_sum_fundamentalPoly hV Φ lam]; ext u v
    simp [G, Matrix.mul_apply, Fintype.sum_prod_type, blockStack_apply, Matrix.sum_apply]
  have hG : ‖G‖ ≤ Real.sqrt d * S := by
    have hrow : ‖G‖ ≤ Real.sqrt (∑ k : Fin d, ‖scalarEval (fundamentalPoly B k) lam‖ ^ 2) := by
      have h1 := MatrixPolynomial.l2OpNorm_rowBlocks_le G
      have hsub : ∀ k : Fin d, G.submatrix id (fun j ↦ (k, j)) =
          scalarEval (fundamentalPoly B k) lam := fun k ↦ by ext u v; rfl
      simpa only [Matrix.l2OpNorm_def, Matrix.l2_opNorm_def, hsub] using h1
    have hsum : ∑ k : Fin d, ‖scalarEval (fundamentalPoly B k) lam‖ ^ 2 ≤ (d : ℝ) * S ^ 2 :=
      (Finset.sum_le_sum fun k _ ↦ (sq_le_sq₀ (norm_nonneg _) hS0).mpr (hS k)).trans_eq (by simp)
    exact hrow.trans ((Real.sqrt_le_sqrt hsum).trans_eq
      (by rw [Real.sqrt_mul (Nat.cast_nonneg d), Real.sqrt_sq hS0]))
  calc
    ‖scalarEval Φ lam‖ = ‖G * blockStack (fun k ↦ leftEval Φ (B k))‖ := by rw [hfac]
    _ ≤ ‖G‖ * ‖blockStack (fun k ↦ leftEval Φ (B k))‖ := Matrix.l2_opNorm_mul _ _
    _ ≤ (Real.sqrt d * S) * ‖blockStack (fun k ↦ leftEval Φ (B k))‖ :=
          mul_le_mul_of_nonneg_right hG (norm_nonneg _)
    _ = Real.sqrt d * ‖blockStack (fun k ↦ leftEval Φ (B k))‖ * S := by ring

/-- Spectral operator norm bound for interpolated lambda-matrices: if `1 ≤ d` and
`blockVandermonde B` is invertible, then
`‖scalarEval Φ lam‖ ≤ √d * ‖blockStack (fun k ↦ leftEval Φ (B k))‖ *`
`sup'_k ‖scalarEval (fundamentalPoly B k) lam‖`. -/
theorem l2OpNorm_scalarEval_le_sqrt_mul_blockStack {d b : ℕ} (hd : 1 ≤ d)
    {B : Fin d → Matrix (Fin b) (Fin b) ℝ} (hV : IsUnit (blockVandermonde B))
    (Φ : Fin d → Matrix (Fin b) (Fin b) ℝ) (lam : ℝ) :
    ‖scalarEval Φ lam‖ ≤
      Real.sqrt d * ‖blockStack fun k ↦ leftEval Φ (B k)‖ *
        Finset.univ.sup' ⟨⟨0, hd⟩, Finset.mem_univ _⟩
          (fun k : Fin d ↦ ‖scalarEval (fundamentalPoly B k) lam‖) := by
  obtain ⟨h0, hle⟩ := nonneg_and_le_sup'_univ hd
    (fun k ↦ ‖scalarEval (fundamentalPoly B k) lam‖) (fun _ ↦ norm_nonneg _)
  exact l2OpNorm_scalarEval_le_of_bound hV Φ lam h0 hle

/-- Concrete `d = 2, b = 2` witness demonstrating that restricting the Kronecker-delta condition to
`i ≠ j` (omitting `i = j`, as literally printed in `arXiv_new.tex:338`) fails to determine
fundamental matrix polynomials uniquely even when `blockVandermonde B` is invertible. -/
theorem exists_nonUnique_fundamentalPoly_i_ne_j :
    ∃ (B : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ)
      (F₁ F₂ : Fin 2 → Fin 2 → Matrix (Fin 2) (Fin 2) ℝ),
      IsUnit (blockVandermonde B) ∧ (∀ i : Fin 2, F₁ i ≠ F₂ i) ∧
        (∀ i j : Fin 2, i ≠ j → leftEval (F₁ i) (B j) = if j = i then 1 else 0) ∧
        (∀ i j : Fin 2, i ≠ j → leftEval (F₂ i) (B j) = if j = i then 1 else 0) := by
  let B : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := ![Matrix.diagonal ![1, 2], Matrix.diagonal ![3, 4]]
  have hsub : IsUnit (B 0 - B 1) := by
    have heq : B 0 - B 1 = Matrix.diagonal ![-2, -2] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [B] <;> norm_num
    rw [Matrix.isUnit_iff_isUnit_det, heq, Matrix.det_diagonal, isUnit_iff_ne_zero]; norm_num
  have hVtwo : IsUnit (blockVandermondeTwo (B 0) (B 1)) :=
    (isUnit_blockVandermondeTwo_of_isUnit_sub hsub).1
  have hV : IsUnit (blockVandermonde B) := by
    rw [blockVandermonde_finTwo_eq_blockVandermondeTwoProd,
      blockVandermondeTwoProd_eq_submatrix, Matrix.isUnit_iff_isUnit_det,
      Matrix.det_submatrix_equiv_self]
    exact (Matrix.isUnit_iff_isUnit_det _).mp hVtwo
  let F₁ : Fin 2 → Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := fun i ↦ fundamentalPoly B i
  let F₂ : Fin 2 → Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ 0
  have hF₁_full : ∀ i : Fin 2, IsFundamentalPoly B i (F₁ i) := fun i ↦
    isFundamentalPoly_fundamentalPoly_of_isUnit hV i
  have hne : ∀ i : Fin 2, F₁ i ≠ F₂ i := fun i heq ↦ by
    have hself : leftEval (F₁ i) (B i) = 1 := (hF₁_full i).leftEval_self
    have hzero : leftEval (F₂ i) (B i) = 0 := leftEval_zero (B i)
    rw [heq, hzero] at hself
    have h00 := congrFun (congrFun hself 0) 0; norm_num at h00
  refine ⟨B, F₁, F₂, hV, hne,
    fun i j _ ↦ (isFundamentalPoly_iff _ _ _).mp (hF₁_full i) j,
    fun i j hij ↦ ?_⟩
  rw [leftEval_zero, ite_eq_right hij.symm]

end FundamentalPoly

/-! ### 3. Generic and Almost-Sure Nonsingularity of Block Vandermonde Matrices -/

section GenericNonsingularity

private def matrixTupleIdxEquiv (d b : ℕ) : Fin d × (Fin b × Fin b) ≃ Fin (d * (b * b)) :=
  ((Equiv.refl (Fin d)).prodCongr finProdFinEquiv).trans finProdFinEquiv
private def coordToMatrixTuple {d b : ℕ} (x : Fin (d * (b * b)) → ℝ) :
    Fin d → Matrix (Fin b) (Fin b) ℝ :=
  fun i ↦ Matrix.of fun r s ↦ x (matrixTupleIdxEquiv d b (i, (r, s)))
private def matrixTupleToCoord {d b : ℕ} (Ω : Fin d → Matrix (Fin b) (Fin b) ℝ) :
    Fin (d * (b * b)) → ℝ :=
  fun t ↦ let p := (matrixTupleIdxEquiv d b).symm t; Ω p.1 p.2.1 p.2.2
private lemma coordToMatrixTuple_matrixTupleToCoord {d b : ℕ}
    (Ω : Fin d → Matrix (Fin b) (Fin b) ℝ) : coordToMatrixTuple (matrixTupleToCoord Ω) = Ω := by
  funext i; ext r s; simp [coordToMatrixTuple, matrixTupleToCoord]
private lemma matrixTupleToCoord_coordToMatrixTuple {d b : ℕ} (x : Fin (d * (b * b)) → ℝ) :
    matrixTupleToCoord (coordToMatrixTuple (d := d) (b := b) x) = x := by
  funext t; simp [coordToMatrixTuple, matrixTupleToCoord]
private lemma measurable_matrixTupleToCoord (d b : ℕ) :
    Measurable (matrixTupleToCoord (d := d) (b := b)) := by
  refine measurable_pi_iff.mpr fun t ↦ ?_
  change Measurable fun Ω : Fin d → Matrix (Fin b) (Fin b) ℝ ↦
    Ω ((matrixTupleIdxEquiv d b).symm t).1 ((matrixTupleIdxEquiv d b).symm t).2.1
      ((matrixTupleIdxEquiv d b).symm t).2.2
  exact (Matrix.measurable_apply
    (i := ((matrixTupleIdxEquiv d b).symm t).2.1)
    (j := ((matrixTupleIdxEquiv d b).symm t).2.2)).comp
    (measurable_pi_apply ((matrixTupleIdxEquiv d b).symm t).1)

private lemma measurePreserving_coordToMatrixTuple_volume (d b : ℕ) :
    MeasurePreserving (coordToMatrixTuple (d := d) (b := b))
      (volume : Measure (Fin (d * (b * b)) → ℝ))
      (volume : Measure (Fin d → Matrix (Fin b) (Fin b) ℝ)) := by
  let φ : (Σ _ : Fin d, (Σ _ : Fin b, Fin b)) ≃ Fin (d * (b * b)) :=
    (Equiv.sigmaEquivProd (Fin d) (Σ _ : Fin b, Fin b)).trans
      (((Equiv.refl (Fin d)).prodCongr (Equiv.sigmaEquivProd (Fin b) (Fin b))).trans
        (matrixTupleIdxEquiv d b))
  have h1 : MeasurePreserving
      (MeasurableEquiv.piCongrLeft (fun _ : Fin (d * (b * b)) ↦ ℝ) φ).symm
      (volume : Measure (Fin (d * (b * b)) → ℝ))
      (Measure.pi fun _ : (Σ _ : Fin d, (Σ _ : Fin b, Fin b)) ↦ (volume : Measure ℝ)) := by
    rw [MeasureTheory.volume_pi]
    exact (measurePreserving_piCongrLeft (fun _ : Fin (d * (b * b)) ↦ (volume : Measure ℝ)) φ).symm
      (MeasurableEquiv.piCongrLeft (fun _ : Fin (d * (b * b)) ↦ ℝ) φ)
  have h2 := TauCeti.measurePreserving_piCurry
    (fun (_ : Fin d) (_ : (Σ _ : Fin b, Fin b)) ↦ (volume : Measure ℝ))
  have hblock : MeasurePreserving
      ((MeasurableEquiv.piCurry (fun (_ : Fin b) (_ : Fin b) ↦ ℝ)).trans
        (Matrix.ofMeasurableEquiv (Fin b) (Fin b) ℝ))
      (Measure.pi fun _ : (Σ _ : Fin b, Fin b) ↦ (volume : Measure ℝ))
      (volume : Measure (Matrix (Fin b) (Fin b) ℝ)) := by
    have hb1 := TauCeti.measurePreserving_piCurry
      (fun (_ : Fin b) (_ : Fin b) ↦ (volume : Measure ℝ))
    have hb2 := Matrix.volume_preserving_ofMeasurableEquiv (Fin b) (Fin b) ℝ
    rw [MeasureTheory.volume_pi] at hb2; exact hb2.comp hb1
  have h3 : MeasurePreserving
      (fun f (i : Fin d) ↦ (Matrix.ofMeasurableEquiv (Fin b) (Fin b) ℝ)
        ((MeasurableEquiv.piCurry (fun (_ : Fin b) (_ : Fin b) ↦ ℝ)) (f i)))
      (Measure.pi fun _ : Fin d ↦ Measure.pi fun _ : (Σ _ : Fin b, Fin b) ↦ (volume : Measure ℝ))
      (volume : Measure (Fin d → Matrix (Fin b) (Fin b) ℝ)) := by
    rw [MeasureTheory.volume_pi]
    exact MeasureTheory.measurePreserving_pi _ _ fun _ ↦ hblock
  have hmeas : Measurable (coordToMatrixTuple (d := d) (b := b)) :=
    measurable_pi_iff.mpr fun i ↦ Measurable.of_eval_matrix _ fun r s ↦
      measurable_pi_apply (matrixTupleIdxEquiv d b (i, (r, s)))
  refine (h3.comp (h2.comp h1)).congr hmeas (ae_of_all _ fun x ↦ ?_)
  funext i; ext r s
  simp only [Function.comp_apply, Matrix.ofMeasurableEquiv_apply, Matrix.of_apply,
    MeasurableEquiv.piCurry_apply, Sigma.curry, coordToMatrixTuple]
  exact Equiv.piCongrLeft_symm_apply (fun _ : Fin (d * (b * b)) ↦ ℝ) φ x ⟨i, ⟨r, s⟩⟩

private def scaledVandermondeMatrix {d b : ℕ} (lam : Fin d → Fin b → ℝ)
    (Ω : Fin d → Matrix (Fin b) (Fin b) ℝ) : Matrix (Fin d × Fin b) (Fin d × Fin b) ℝ :=
  Matrix.of fun p q ↦ lam p.1 p.2 ^ q.1.1 * Ω p.1 p.2 q.2

private lemma scaledVandermondeMatrix_one_eq_blockDiagonal {d b : ℕ} (lam : Fin d → Fin b → ℝ) :
    scaledVandermondeMatrix lam (fun _ : Fin d ↦ (1 : Matrix (Fin b) (Fin b) ℝ)) =
      Matrix.blockDiagonal (fun s : Fin b ↦ Matrix.vandermonde (fun i : Fin d ↦ lam i s)) := by
  ext ⟨i, r⟩ ⟨j, s⟩
  by_cases hrs : r = s <;>
    simp [scaledVandermondeMatrix, Matrix.blockDiagonal_apply, Matrix.one_apply, hrs]

private lemma det_scaledVandermondeMatrix_one_ne_zero {d b : ℕ} {lam : Fin d → Fin b → ℝ}
    (hlam : ∀ i j : Fin d, i ≠ j → ∀ r s : Fin b, lam i r ≠ lam j s) :
    (scaledVandermondeMatrix lam (fun _ : Fin d ↦ (1 : Matrix (Fin b) (Fin b) ℝ))).det ≠ 0 := by
  rw [scaledVandermondeMatrix_one_eq_blockDiagonal, Matrix.det_blockDiagonal,
    Finset.prod_ne_zero_iff]
  intro s _; rw [Matrix.det_vandermonde_ne_zero_iff]
  intro i j hij_eq; by_contra hij_ne; exact hlam i j hij_ne s s hij_eq

/-- **Generic nonsingularity of block Vandermonde matrices in Lebesgue measure**: if the diagonal
spectra `lam : Fin d → Fin b → ℝ` are pairwise disjoint across distinct blocks (`i ≠ j →
lam i r ≠ lam j s`, allowing repeated eigenvalues within each `lam i`), then the set of matrix
tuples `Ω : Fin d → Matrix (Fin b) (Fin b) ℝ` for which either some `Ω i` is singular or
`blockVandermonde (fun i ↦ (Ω i)⁻¹ * Matrix.diagonal (lam i) * Ω i)` is singular has Lebesgue
measure zero. -/
theorem volume_not_isUnit_blockVandermonde_eq_zero {d b : ℕ} {lam : Fin d → Fin b → ℝ}
    (hlam : ∀ i j : Fin d, i ≠ j → ∀ r s : Fin b, lam i r ≠ lam j s) :
    volume
      {Ω : Fin d → Matrix (Fin b) (Fin b) ℝ |
        ¬ ((∀ i : Fin d, IsUnit (Ω i)) ∧
          IsUnit (blockVandermonde fun i ↦ (Ω i)⁻¹ * Matrix.diagonal (lam i) * Ω i))} = 0 := by
  let Ω_mv (i : Fin d) : Matrix (Fin b) (Fin b) (MvPolynomial (Fin (d * (b * b))) ℝ) :=
    Matrix.of fun r s ↦ MvPolynomial.X (matrixTupleIdxEquiv d b (i, (r, s)))
  let M_mv : Matrix (Fin d × Fin b) (Fin d × Fin b) (MvPolynomial (Fin (d * (b * b))) ℝ) :=
    Matrix.of fun p q ↦ MvPolynomial.C (lam p.1 p.2 ^ q.1.1) * Ω_mv p.1 p.2 q.2
  let P : MvPolynomial (Fin (d * (b * b))) ℝ := (∏ i : Fin d, (Ω_mv i).det) * M_mv.det
  have heval_P (x : Fin (d * (b * b)) → ℝ) :
      MvPolynomial.eval x P =
        (∏ i : Fin d, (coordToMatrixTuple x i).det) *
          (scaledVandermondeMatrix lam (coordToMatrixTuple x)).det := by
    have hmap_Ω (i : Fin d) : (MvPolynomial.eval x).mapMatrix (Ω_mv i) = coordToMatrixTuple x i :=
      by ext r s; simp [Ω_mv, coordToMatrixTuple]
    have hmap_M : (MvPolynomial.eval x).mapMatrix M_mv =
        scaledVandermondeMatrix lam (coordToMatrixTuple x) :=
      by ext ⟨i, r⟩ ⟨j, s⟩; simp [M_mv, Ω_mv, scaledVandermondeMatrix, coordToMatrixTuple]
    simp only [P, map_mul, map_prod]
    congr 1
    · exact Finset.prod_congr rfl fun i _ ↦ by rw [RingHom.map_det, hmap_Ω]
    · rw [RingHom.map_det, hmap_M]
  have hP_ne : P ≠ 0 := fun hP0 ↦ by
    let Ω₁ : Fin d → Matrix (Fin b) (Fin b) ℝ := fun _ ↦ 1
    have hval0 : MvPolynomial.eval (matrixTupleToCoord Ω₁) P = 0 := by rw [hP0, map_zero]
    rw [heval_P, coordToMatrixTuple_matrixTupleToCoord] at hval0
    have hprod1 : (∏ i : Fin d, (Ω₁ i).det) = 1 := by simp [Ω₁]
    rw [hprod1, one_mul] at hval0
    exact det_scaledVandermondeMatrix_one_ne_zero hlam hval0
  let Z : Set (Fin (d * (b * b)) → ℝ) := {x | MvPolynomial.eval x P = 0}
  have hZ_meas : MeasurableSet Z :=
    (isClosed_eq (MvPolynomial.continuous_eval (p := P)) continuous_const).measurableSet
  have hZ_vol : volume Z = 0 := TauCeti.CubicLatticeCount.volume_mvPolynomial_zeroSet_eq_zero hP_ne
  let T : Set (Fin d → Matrix (Fin b) (Fin b) ℝ) := matrixTupleToCoord ⁻¹' Z
  have hT_meas : MeasurableSet T := hZ_meas.preimage (measurable_matrixTupleToCoord d b)
  have hT_vol : volume T = 0 := by
    have hpre : coordToMatrixTuple ⁻¹' T = Z := by
      ext x; simp [T, matrixTupleToCoord_coordToMatrixTuple]
    rw [← (measurePreserving_coordToMatrixTuple_volume d b).measure_preimage
      hT_meas.nullMeasurableSet, hpre, hZ_vol]
  refine measure_mono_null (fun Ω hΩ ↦ ?_) hT_vol
  change MvPolynomial.eval (matrixTupleToCoord Ω) P = 0
  by_contra hne; apply hΩ
  rw [heval_P, coordToMatrixTuple_matrixTupleToCoord] at hne
  obtain ⟨hdet_Ω_prod, hdet_M⟩ := mul_ne_zero_iff.mp hne
  have hΩ_unit : ∀ i : Fin d, IsUnit (Ω i) := fun i ↦
    (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr
      ((Finset.prod_ne_zero_iff.mp hdet_Ω_prod) i (Finset.mem_univ i)))
  let B : Fin d → Matrix (Fin b) (Fin b) ℝ := fun i ↦ (Ω i)⁻¹ * Matrix.diagonal (lam i) * Ω i
  have hfac : blockDiagProd Ω * blockVandermonde B = scaledVandermondeMatrix lam Ω := by
    rw [blockVandermonde_def, blockDiagProd_mul_blockVandermondeRect hΩ_unit (fun _ ↦ rfl)]
    ext ⟨i, r⟩ ⟨j, s⟩; simp [scaledVandermondeMatrix, Matrix.diagonal_pow, Matrix.diagonal_mul]
  have hdet_V : (blockVandermonde B).det ≠ 0 := fun h0 ↦ by
    rw [← hfac, Matrix.det_mul, h0, mul_zero] at hdet_M; exact hdet_M rfl
  exact ⟨hΩ_unit, (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hdet_V)⟩

/-- Lebesgue-almost everywhere nonsingularity of `Ω i` and `blockVandermonde` under
pairwise disjoint block spectra. -/
theorem ae_isUnit_blockVandermonde_volume {d b : ℕ} {lam : Fin d → Fin b → ℝ}
    (hlam : ∀ i j : Fin d, i ≠ j → ∀ r s : Fin b, lam i r ≠ lam j s) :
    ∀ᵐ Ω : Fin d → Matrix (Fin b) (Fin b) ℝ ∂volume,
      (∀ i : Fin d, IsUnit (Ω i)) ∧
        IsUnit (blockVandermonde fun i ↦ (Ω i)⁻¹ * Matrix.diagonal (lam i) * Ω i) :=
  ae_iff.mpr (volume_not_isUnit_blockVandermonde_eq_zero hlam)

/-- Standard-Gaussian almost-sure nonsingularity of `Ω i` and `blockVandermonde` under
pairwise disjoint block spectra. -/
theorem ae_isUnit_blockVandermonde_pi_stdGaussianMatrix {d b : ℕ} {lam : Fin d → Fin b → ℝ}
    (hlam : ∀ i j : Fin d, i ≠ j → ∀ r s : Fin b, lam i r ≠ lam j s) :
    ∀ᵐ Ω : Fin d → Matrix (Fin b) (Fin b) ℝ
      ∂(Measure.pi fun _ : Fin d ↦ stdGaussianMatrix b b),
      (∀ i : Fin d, IsUnit (Ω i)) ∧
        IsUnit (blockVandermonde fun i ↦ (Ω i)⁻¹ * Matrix.diagonal (lam i) * Ω i) :=
  ae_of_volume_ae_pi_stdGaussianMatrix (ae_isUnit_blockVandermonde_volume hlam)

end GenericNonsingularity

/-! ### 4. Concrete `d = 3, b = 2` Non-Vacuity Witness with Repeated Block Eigenvalues -/

section NonVacuityWitness

private def witnessLam : Fin 3 → Fin 2 → ℝ := ![![1, 1], ![2, 3], ![4, 5]]
private def witnessOmega : Fin 3 → Matrix (Fin 2) (Fin 2) ℝ :=
  ![Matrix.of ![![1, 1], ![0, 1]], Matrix.of ![![1, 2], ![0, 1]], Matrix.of ![![1, 0], ![1, 1]]]
private def witnessVInvScaled : Matrix (Fin 3 × Fin 2) (Fin 3 × Fin 2) ℝ :=
  Matrix.of fun p q ↦
    (![![(44 : ℝ), 36, -48, -24, 16, -12], ![-9, 9, 18, -6, -9, 9],
       ![-39, -45, 60, 30, -21, 15], ![12, 6, -24, 6, 12, -12],
       ![7, 9, -12, -6, 5, -3], ![-3, -3, 6, 0, -3, 3]] : Fin 6 → Fin 6 → ℝ)
      (finProdFinEquiv p) (finProdFinEquiv q)

/-- Concrete `d = 3, b = 2` non-vacuity witness with non-diagonal invertible `Ω i`, repeated
eigenvalues `Λ 0 = diag(1, 1)`, pairwise disjoint spectra across `i ≠ j`, non-commuting solvents
`B 1 * B 2 ≠ B 2 * B 1`, invertible `blockVandermonde B`, fundamental matrix polynomials
`IsFundamentalPoly`, and exact lambda-matrix Lagrange interpolation. -/
theorem exists_blockVandermonde_fin3_fin2_witness :
    ∃ (lam : Fin 3 → Fin 2 → ℝ) (Ω : Fin 3 → Matrix (Fin 2) (Fin 2) ℝ),
      let B : Fin 3 → Matrix (Fin 2) (Fin 2) ℝ :=
        fun i ↦ (Ω i)⁻¹ * Matrix.diagonal (lam i) * Ω i
      lam 0 0 = 1 ∧ lam 0 1 = 1 ∧
        (∀ i j : Fin 3, i ≠ j → ∀ r s : Fin 2, lam i r ≠ lam j s) ∧
        (∀ i : Fin 3, IsUnit (Ω i) ∧ Ω i ≠ Matrix.diagonal (Matrix.diag (Ω i))) ∧
        B 1 * B 2 ≠ B 2 * B 1 ∧ IsUnit (blockVandermonde B) ∧
        (∀ k : Fin 3, IsFundamentalPoly B k (fundamentalPoly B k)) ∧
        (∀ (Φ : Fin 3 → Matrix (Fin 2) (Fin 2) ℝ) (μ : ℝ),
          scalarEval Φ μ = ∑ k : Fin 3, scalarEval (fundamentalPoly B k) μ * leftEval Φ (B k)) := by
  let Ω := witnessOmega; let lam := witnessLam
  let B : Fin 3 → Matrix (Fin 2) (Fin 2) ℝ := fun i ↦ (Ω i)⁻¹ * Matrix.diagonal (lam i) * Ω i
  have hΩ_inv0 : (Ω 0)⁻¹ = Matrix.of ![![1, -1], ![0, 1]] :=
    Matrix.inv_eq_right_inv (by ext r s; fin_cases r <;> fin_cases s <;>
      simp [Ω, witnessOmega, Matrix.mul_apply])
  have hΩ_inv1 : (Ω 1)⁻¹ = Matrix.of ![![1, -2], ![0, 1]] :=
    Matrix.inv_eq_right_inv (by ext r s; fin_cases r <;> fin_cases s <;>
      simp [Ω, witnessOmega, Matrix.mul_apply])
  have hΩ_inv2 : (Ω 2)⁻¹ = Matrix.of ![![1, 0], ![-1, 1]] :=
    Matrix.inv_eq_right_inv (by ext r s; fin_cases r <;> fin_cases s <;>
      simp [Ω, witnessOmega, Matrix.mul_apply])
  have hB0 : B 0 = Matrix.of ![![1, 0], ![0, 1]] := by
    dsimp only [B]; rw [hΩ_inv0]; ext r s; fin_cases r <;> fin_cases s <;>
      simp [Ω, witnessOmega, lam, witnessLam, Matrix.mul_apply, Matrix.vecMul, dotProduct]
  have hB1 : B 1 = Matrix.of ![![2, -2], ![0, 3]] := by
    dsimp only [B]; rw [hΩ_inv1]; ext r s; fin_cases r <;> fin_cases s <;>
      simp [Ω, witnessOmega, lam, witnessLam, Matrix.mul_apply, Matrix.vecMul, dotProduct]; norm_num
  have hB2 : B 2 = Matrix.of ![![4, 0], ![1, 5]] := by
    dsimp only [B]; rw [hΩ_inv2]; ext r s; fin_cases r <;> fin_cases s <;>
      simp [Ω, witnessOmega, lam, witnessLam, Matrix.mul_apply, Matrix.vecMul, dotProduct]; norm_num
  have hB_explicit : B = ![Matrix.of ![![1, 0], ![0, 1]],
      Matrix.of ![![2, -2], ![0, 3]], Matrix.of ![![4, 0], ![1, 5]]] := by
    funext i; fin_cases i; exacts [hB0, hB1, hB2]
  have hlam_disj : ∀ i j : Fin 3, i ≠ j → ∀ r s : Fin 2, lam i r ≠ lam j s := fun i j hij r s ↦ by
    fin_cases i <;> fin_cases j <;> (try exact absurd rfl hij) <;>
      fin_cases r <;> fin_cases s <;> simp [lam, witnessLam]
  have hΩ_props : ∀ i : Fin 3, IsUnit (Ω i) ∧ Ω i ≠ Matrix.diagonal (Matrix.diag (Ω i)) := by
    intro i; fin_cases i <;> refine ⟨(Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr
      (by simp [Ω, witnessOmega, Matrix.det_fin_two])), fun h ↦ ?_⟩
    · have h01 := congrFun (congrFun h 0) 1; simp [Ω, witnessOmega] at h01
    · have h01 := congrFun (congrFun h 0) 1; simp [Ω, witnessOmega] at h01
    · have h10 := congrFun (congrFun h 1) 0; simp [Ω, witnessOmega] at h10
  have hB_noncomm : B 1 * B 2 ≠ B 2 * B 1 := fun hcomm ↦ by
    have h00 := congrFun (congrFun hcomm 0) 0
    rw [hB1, hB2] at h00; simp [Matrix.mul_apply, Fin.sum_univ_two] at h00; norm_num at h00
  let W : Matrix (Fin 3 × Fin 2) (Fin 3 × Fin 2) ℝ := (1 / 12 : ℝ) • witnessVInvScaled
  have hVW : blockVandermonde B * W = 1 := by
    rw [hB_explicit]; ext ⟨i, r⟩ ⟨j, s⟩
    fin_cases i <;> fin_cases r <;> fin_cases j <;> fin_cases s <;>
      simp [W, witnessVInvScaled, blockVandermonde_apply, Matrix.mul_apply, Fintype.sum_prod_type,
        Fin.sum_univ_three, Fin.sum_univ_two, pow_two, finProdFinEquiv] <;> norm_num
  have hWV : W * blockVandermonde B = 1 := by
    rw [hB_explicit]; ext ⟨i, r⟩ ⟨j, s⟩
    fin_cases i <;> fin_cases r <;> fin_cases j <;> fin_cases s <;>
      simp [W, witnessVInvScaled, blockVandermonde_apply, Matrix.mul_apply, Fintype.sum_prod_type,
        Fin.sum_univ_three, Fin.sum_univ_two, pow_two, finProdFinEquiv] <;> norm_num
  have hV_unit : IsUnit (blockVandermonde B) := ⟨⟨blockVandermonde B, W, hVW, hWV⟩, rfl⟩
  exact ⟨lam, Ω, rfl, rfl, hlam_disj, hΩ_props, hB_noncomm, hV_unit,
    fun k ↦ isFundamentalPoly_fundamentalPoly_of_isUnit hV_unit k,
    fun Φ μ ↦ scalarEval_eq_sum_fundamentalPoly hV_unit Φ μ⟩

end NonVacuityWitness

end Papers.arxiv_2507_10144
