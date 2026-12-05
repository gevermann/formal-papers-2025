module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Naumann, "Derivative of the truncated
   singular value and eigen decomposition", arXiv:2511.14651, https://arxiv.org/abs/2511.14651.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.LinearAlgebra.Matrix.IsDiag

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Star

/-!
# Matrix Curve Calculus and Hadamard Sylvester Kernels

Entrywise curve calculus over `ℝ` for finite matrices equipped with the elementwise norm
(`Matrix.Norms.Elementwise`), real-to-complex diagonal embeddings, Hadamard diagonal/off-diagonal
projections, and explicit Sylvester–Hadamard inversion formulas for diagonal commutator equations,
supporting the truncated SVD and EVD derivations in `main.tex`.

## Main declarations

- **Matrix curve differentiation over `ℝ`**:
  - `hasDerivAt_matrix_apply`, `hasDerivAt_matrix_iff`,
    `hasDerivAt_matrix_mul`, `hasDerivAt_matrix_conjTranspose`,
    `hasDerivAt_matrix_transpose`, `hasDerivAt_matrix_hadamard`,
    `hasDerivAt_matrix_map_ofReal`.
  - `isDiag_deriv_of_eventually`, `conjTranspose_mul_deriv_add_eq_zero`,
    `isAntiHermitian_conjTranspose_mul_deriv`,
    `diag_re_eq_zero_of_isAntiHermitian`, `isHermitian_add_conjTranspose`.
- **Real-to-complex diagonal and inverse helpers**:
  - `map_ofReal_mul`, `map_ofReal_diagonal`, `isDiag_map_ofReal`,
    `conjTranspose_map_ofReal_of_isDiag`,
    `one_hadamard_mul_diagonal_sub_diagonal_mul`,
    `inv_map_ofReal_diagonal`, `diagonal_ofReal_inv_mul`,
    `mul_diagonal_ofReal_inv`.
- **Hadamard off-diagonal masks and Sylvester inverse-difference kernels**:
  - `offDiagMask`, `offDiagMask_def`, `offDiagMask_apply`,
    `one_add_offDiagMask`, `one_hadamard_add_offDiagMask_hadamard`,
    `one_hadamard_offDiagMask_hadamard`, `offDiagMask_hadamard_one_hadamard`,
    `offDiagMask_hadamard_self`, `offDiagMask_hadamard_diagonal`,
    `diagonal_hadamard_offDiagMask`, `offDiagMask_hadamard_eq_zero_iff`.
  - `invSqDiffKernel`, `invSqDiffKernel_def`, `invSqDiffKernel_apply`,
    `rectInvSqDiffKernel`, `rectInvSqDiffKernel_def`,
    `rectInvSqDiffKernel_apply`, `invDiffKernel`, `invDiffKernel_def`,
    `invDiffKernel_apply`.
  - `offDiagMask_hadamard_eq_invDiffKernel_hadamard`,
    `offDiagMask_hadamard_eq_invSqDiffKernel_hadamard`,
    `offDiagMask_hadamard_eq_invSqDiffKernel_hadamard_of_nonneg`,
    `eq_rectInvSqDiffKernel_hadamard`,
    `eq_rectInvSqDiffKernel_hadamard_of_nonneg`,
    `existsUnique_sylvester_diagonal`.

## Source correspondence

Correspondence with `main.tex`:
- Section 2.2 (`\label{eq:diff_prop_1}`,
  lines 187–205): differentiating unitarity and mutual orthogonality relations via
  `conjTranspose_mul_deriv_add_eq_zero` and
  `isAntiHermitian_conjTranspose_mul_deriv`; diagonality of the derivative of a diagonal
  matrix curve via `isDiag_deriv_of_eventually`.
- Section 2.3 (lines 271–326): purely imaginary diagonals of anti-Hermitian matrices
  (`diag_re_eq_zero_of_isAntiHermitian`), Hermitian symmetrization
  (`isHermitian_add_conjTranspose`), diagonal commutator cancellation
  (`one_hadamard_mul_diagonal_sub_diagonal_mul`), off-diagonal mask $\bar{\mathbb{1}}_t$
  (`offDiagMask`), and squared singular-value Sylvester kernels $F$
  (`invSqDiffKernel`, `offDiagMask_hadamard_eq_invSqDiffKernel_hadamard`,
  `offDiagMask_hadamard_eq_invSqDiffKernel_hadamard_of_nonneg`) and $G$
  (`rectInvSqDiffKernel`, `eq_rectInvSqDiffKernel_hadamard`,
  `eq_rectInvSqDiffKernel_hadamard_of_nonneg`).
- Section 2.3–2.5 (lines 305, 398, 419, 524): real-to-complex diagonal embedding and inverse
  $S^{-1}$ calculus (`hasDerivAt_matrix_map_ofReal`, `map_ofReal_mul`,
  `map_ofReal_diagonal`, `isDiag_map_ofReal`,
  `conjTranspose_map_ofReal_of_isDiag`, `inv_map_ofReal_diagonal`,
  `diagonal_ofReal_inv_mul`, `mul_diagonal_ofReal_inv`).
- Section 3.2 (`\label{eq:eig_dlambda_full}`, lines 596–625):
  eigenvalue-difference kernel $F_{i,j} = (\lambda_j - \lambda_i)^{-1}$ (`invDiffKernel`,
  `offDiagMask_hadamard_eq_invDiffKernel_hadamard`) and uniqueness of diagonal Sylvester
  solutions (`existsUnique_sylvester_diagonal`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2511_14651

open Matrix

open scoped Matrix Matrix.Norms.Elementwise
open Filter Topology

section CurveCalculus

/-- Entrywise derivative of a differentiable matrix-valued curve over `ℝ`. -/
theorem hasDerivAt_matrix_apply {m n α : Type*} [Finite m] [Finite n]
    [NormedAddCommGroup α] [NormedSpace ℝ α] {A : ℝ → Matrix m n α} {A' : Matrix m n α}
    {t₀ : ℝ} (hA : HasDerivAt A A' t₀) (i : m) (j : n) :
    HasDerivAt (fun t ↦ A t i j) (A' i j) t₀ := by
  have := Fintype.ofFinite m
  have := Fintype.ofFinite n
  exact hasDerivAt_pi.mp (hasDerivAt_pi.mp hA i) j

/-- A matrix-valued curve over `ℝ` has derivative `A'` at `t₀` if and only if each entry curve
`(fun t ↦ A t i j)` has derivative `A' i j` at `t₀`. -/
theorem hasDerivAt_matrix_iff {m n α : Type*} [Finite m] [Finite n]
    [NormedAddCommGroup α] [NormedSpace ℝ α] {A : ℝ → Matrix m n α} {A' : Matrix m n α}
    {t₀ : ℝ} :
    HasDerivAt A A' t₀ ↔ ∀ i j, HasDerivAt (fun t ↦ A t i j) (A' i j) t₀ := by
  have := Fintype.ofFinite m
  have := Fintype.ofFinite n
  exact ⟨fun hA i j ↦ (hasDerivAt_matrix_apply hA) i j,
    fun h ↦ hasDerivAt_pi.mpr fun i ↦ hasDerivAt_pi.mpr (h i)⟩

/-- Product rule for the matrix product of two differentiable curves over `ℝ`. -/
theorem hasDerivAt_matrix_mul {l m n α : Type*} [Finite l] [Fintype m] [Finite n]
    [NormedRing α] [NormedAlgebra ℝ α] {A : ℝ → Matrix l m α} {B : ℝ → Matrix m n α}
    {A' : Matrix l m α} {B' : Matrix m n α} {t₀ : ℝ}
    (hA : HasDerivAt A A' t₀) (hB : HasDerivAt B B' t₀) :
    HasDerivAt (fun t ↦ A t * B t) (A' * B t₀ + A t₀ * B') t₀ := by
  refine hasDerivAt_matrix_iff.mpr fun i j ↦ ?_
  have hsum : HasDerivAt (fun t ↦ ∑ k : m, A t i k * B t k j)
      (∑ k : m, (A' i k * B t₀ k j + A t₀ i k * B' k j)) t₀ :=
    HasDerivAt.fun_sum fun k _ ↦
      (hasDerivAt_matrix_apply hA i k).mul (hasDerivAt_matrix_apply hB k j)
  refine hsum.congr_deriv ?_
  simp [Matrix.mul_apply, Finset.sum_add_distrib]

/-- Conjugate-transpose commutes with differentiation along a curve over `ℝ`. -/
theorem hasDerivAt_matrix_conjTranspose {m n α : Type*} [Finite m] [Finite n]
    [NormedAddCommGroup α] [NormedSpace ℝ α] [StarAddMonoid α] [StarModule ℝ α]
    [ContinuousStar α] {A : ℝ → Matrix m n α} {A' : Matrix m n α} {t₀ : ℝ}
    (hA : HasDerivAt A A' t₀) :
    HasDerivAt (fun t ↦ (A t)ᴴ) A'ᴴ t₀ :=
  hasDerivAt_matrix_iff.mpr fun i j ↦ (hasDerivAt_matrix_apply hA j i).star

/-- Transpose commutes with differentiation along a curve over `ℝ`. -/
theorem hasDerivAt_matrix_transpose {m n α : Type*} [Finite m] [Finite n]
    [NormedAddCommGroup α] [NormedSpace ℝ α] {A : ℝ → Matrix m n α} {A' : Matrix m n α}
    {t₀ : ℝ} (hA : HasDerivAt A A' t₀) :
    HasDerivAt (fun t ↦ (A t)ᵀ) A'ᵀ t₀ :=
  hasDerivAt_matrix_iff.mpr fun i j ↦ (hasDerivAt_matrix_apply hA) j i

/-- Product rule for the Hadamard (entrywise) product of two differentiable matrix curves. -/
theorem hasDerivAt_matrix_hadamard {m n α : Type*} [Finite m] [Finite n]
    [NormedRing α] [NormedAlgebra ℝ α] {A B : ℝ → Matrix m n α} {A' B' : Matrix m n α}
    {t₀ : ℝ} (hA : HasDerivAt A A' t₀) (hB : HasDerivAt B B' t₀) :
    HasDerivAt (fun t ↦ A t ⊙ B t) (A' ⊙ B t₀ + A t₀ ⊙ B') t₀ :=
  hasDerivAt_matrix_iff.mpr fun i j ↦
    (hasDerivAt_matrix_apply hA i j).mul (hasDerivAt_matrix_apply hB i j)

/-- Embedding a real matrix curve into complex matrices via `Complex.ofReal` commutes with the
derivative over `ℝ`. -/
theorem hasDerivAt_matrix_map_ofReal {m n : Type*} [Finite m] [Finite n]
    {S : ℝ → Matrix m n ℝ} {S' : Matrix m n ℝ} {t₀ : ℝ} (hS : HasDerivAt S S' t₀) :
    HasDerivAt (fun t ↦ (S t).map Complex.ofReal) (S'.map Complex.ofReal) t₀ :=
  hasDerivAt_matrix_iff.mpr fun i j ↦
    HasFDerivAt.comp_hasDerivAt t₀ Complex.ofRealCLM.hasFDerivAt (hasDerivAt_matrix_apply hS i j)

/-- If a matrix curve is diagonal on a neighborhood of `t₀`, then its derivative at `t₀` is
diagonal. -/
theorem isDiag_deriv_of_eventually {n α : Type*} [Finite n]
    [NormedAddCommGroup α] [NormedSpace ℝ α] {S : ℝ → Matrix n n α} {S' : Matrix n n α}
    {t₀ : ℝ} (hdiag : ∀ᶠ t in 𝓝 t₀, (S t).IsDiag) (hS : HasDerivAt S S' t₀) :
    S'.IsDiag := by
  intro i j hij
  have hzero : (fun t ↦ S t i j) =ᶠ[𝓝 t₀] fun _ ↦ (0 : α) :=
    hdiag.mono fun _ ht ↦ ht hij
  have h0 : HasDerivAt (fun _ : ℝ ↦ (0 : α)) (S' i j) t₀ :=
    (hasDerivAt_matrix_apply hS i j).congr_of_eventuallyEq hzero.symm
  exact h0.unique (hasDerivAt_const t₀ (0 : α))

/-- Differentiating a locally constant Gram matrix `(U t)ᴴ * V t = C` yields
`U'ᴴ * V t₀ + (U t₀)ᴴ * V' = 0`. -/
theorem conjTranspose_mul_deriv_add_eq_zero {l m n α : Type*} [Finite l] [Fintype m]
    [Finite n] [NormedRing α] [NormedAlgebra ℝ α] [StarAddMonoid α] [StarModule ℝ α]
    [ContinuousStar α] {U : ℝ → Matrix m l α} {V : ℝ → Matrix m n α} {U' : Matrix m l α}
    {V' : Matrix m n α} {C : Matrix l n α} {t₀ : ℝ}
    (hUV : ∀ᶠ t in 𝓝 t₀, (U t)ᴴ * V t = C)
    (hU : HasDerivAt U U' t₀) (hV : HasDerivAt V V' t₀) :
    U'ᴴ * V t₀ + (U t₀)ᴴ * V' = 0 := by
  ext i j
  have hprod : HasDerivAt (fun t ↦ (U t)ᴴ * V t) (U'ᴴ * V t₀ + (U t₀)ᴴ * V') t₀ :=
    hasDerivAt_matrix_mul (hasDerivAt_matrix_conjTranspose hU) hV
  have hmul := hasDerivAt_matrix_apply hprod i j
  have hzero : (fun t ↦ ((U t)ᴴ * V t) i j) =ᶠ[𝓝 t₀] fun _ ↦ C i j :=
    hUV.mono fun _ ht ↦ Matrix.ext_iff.mpr ht i j
  have hc : HasDerivAt (fun _ : ℝ ↦ C i j) ((U'ᴴ * V t₀ + (U t₀)ᴴ * V') i j) t₀ :=
    hmul.congr_of_eventuallyEq hzero.symm
  exact hc.unique (hasDerivAt_const t₀ (C i j))

/-- If `U t` is semi-unitary (`(U t)ᴴ * U t = 1`) on a neighborhood of `t₀`, then
`(U t₀)ᴴ * U'` is anti-Hermitian. -/
theorem isAntiHermitian_conjTranspose_mul_deriv {m n α : Type*} [Fintype m] [Finite n]
    [DecidableEq n] [NormedRing α] [NormedAlgebra ℝ α] [StarRing α] [StarModule ℝ α]
    [ContinuousStar α] {U : ℝ → Matrix m n α} {U' : Matrix m n α} {t₀ : ℝ}
    (hU_unit : ∀ᶠ t in 𝓝 t₀, (U t)ᴴ * U t = 1) (hU : HasDerivAt U U' t₀) :
    ((U t₀)ᴴ * U')ᴴ = -((U t₀)ᴴ * U') := by
  have hsum : U'ᴴ * U t₀ + (U t₀)ᴴ * U' = 0 :=
    conjTranspose_mul_deriv_add_eq_zero hU_unit hU hU
  rw [conjTranspose_mul, conjTranspose_conjTranspose]
  exact eq_neg_of_add_eq_zero_left hsum

/-- Every diagonal entry of an anti-Hermitian complex matrix has real part zero. -/
theorem diag_re_eq_zero_of_isAntiHermitian {n : Type*} {A : Matrix n n ℂ}
    (hA : Aᴴ = -A) (i : n) : (A i i).re = 0 := by
  have h_entry : star (A i i) = -(A i i) := by
    simpa [conjTranspose_apply] using Matrix.ext_iff.mpr hA i i
  have h_re : (A i i).re = -(A i i).re := by
    simpa using congrArg Complex.re h_entry
  linarith

/-- Adding a square matrix to its conjugate transpose always produces a Hermitian matrix. -/
theorem isHermitian_add_conjTranspose {n α : Type*} [AddCommMonoid α] [StarAddMonoid α]
    (A : Matrix n n α) : (A + Aᴴ).IsHermitian :=
  isHermitian_add_transpose_self A

end CurveCalculus

section RealToComplexHelpers

/-- Matrix multiplication of real matrices commutes with entrywise embedding `Complex.ofReal`. -/
theorem map_ofReal_mul {l m n : Type*} [Fintype m] (A : Matrix l m ℝ) (B : Matrix m n ℝ) :
    (A * B).map Complex.ofReal = A.map Complex.ofReal * B.map Complex.ofReal :=
  Matrix.map_mul (f := Complex.ofRealHom)

/-- Entrywise `Complex.ofReal` embedding of a real diagonal matrix. -/
theorem map_ofReal_diagonal {n : Type*} [DecidableEq n] (d : n → ℝ) :
    (diagonal d).map Complex.ofReal = diagonal fun i ↦ (d i : ℂ) :=
  diagonal_map Complex.ofReal_zero

/-- Embedding a real diagonal matrix via `Complex.ofReal` preserves `Matrix.IsDiag`. -/
theorem isDiag_map_ofReal {n : Type*} {S : Matrix n n ℝ} (hS : S.IsDiag) :
    (S.map Complex.ofReal).IsDiag :=
  hS.map Complex.ofReal_zero

/-- A real diagonal matrix embedded into `ℂ` via `Complex.ofReal` is Hermitian. -/
theorem conjTranspose_map_ofReal_of_isDiag {n : Type*} {S : Matrix n n ℝ} (hS : S.IsDiag) :
    (S.map Complex.ofReal)ᴴ = S.map Complex.ofReal := by
  ext i j
  simp [hS.isSymm.apply i j]

/-- Diagonal projection annihilates the commutator `X * diagonal d - diagonal d * X` over any
commutative ring. -/
theorem one_hadamard_mul_diagonal_sub_diagonal_mul {n α : Type*} [Fintype n] [DecidableEq n]
    [CommRing α] (X : Matrix n n α) (d : n → α) :
    (1 : Matrix n n α) ⊙ (X * diagonal d - diagonal d * X) = 0 := by
  ext i j
  by_cases hij : i = j
  · subst hij
    simp [mul_comm]
  · simp [hij]

/-- Left multiplication by the entrywise reciprocal diagonal matrix cancels `(diagonal s).map
Complex.ofReal` when every `s i ≠ 0`. -/
theorem diagonal_ofReal_inv_mul {n : Type*} [Fintype n] [DecidableEq n] {s : n → ℝ}
    (hs : ∀ i, s i ≠ 0) :
    (diagonal fun i ↦ ((s i)⁻¹ : ℂ)) * (diagonal s).map Complex.ofReal = 1 := by
  rw [map_ofReal_diagonal, diagonal_mul_diagonal]
  ext i j
  by_cases hij : i = j
  · subst hij
    simp [hs i]
  · simp [hij]

/-- Right multiplication by the entrywise reciprocal diagonal matrix cancels `(diagonal s).map
Complex.ofReal` when every `s i ≠ 0`. -/
theorem mul_diagonal_ofReal_inv {n : Type*} [Fintype n] [DecidableEq n] {s : n → ℝ}
    (hs : ∀ i, s i ≠ 0) :
    (diagonal s).map Complex.ofReal * (diagonal fun i ↦ ((s i)⁻¹ : ℂ)) = 1 := by
  rw [map_ofReal_diagonal, diagonal_mul_diagonal]
  ext i j
  by_cases hij : i = j
  · subst hij
    simp [hs i]
  · simp [hij]

/-- Matrix inverse of `(diagonal s).map Complex.ofReal` when every `s i ≠ 0`. -/
theorem inv_map_ofReal_diagonal {n : Type*} [Fintype n] [DecidableEq n] {s : n → ℝ}
    (hs : ∀ i, s i ≠ 0) :
    ((diagonal s).map Complex.ofReal)⁻¹ = diagonal fun i ↦ ((s i)⁻¹ : ℂ) :=
  inv_eq_left_inv (diagonal_ofReal_inv_mul hs)

end RealToComplexHelpers

section HadamardMasksAndKernels

/-- Off-diagonal Hadamard mask matrix $\bar{\mathbb{1}}_\iota$ having `0` on the diagonal and
`1` off the diagonal. -/
def offDiagMask (ι α : Type*) [DecidableEq ι] [Zero α] [One α] : Matrix ι ι α :=
  Matrix.of fun i j ↦ if i = j then 0 else 1

/-- Defining formula for `offDiagMask`. -/
theorem offDiagMask_def (ι α : Type*) [DecidableEq ι] [Zero α] [One α] :
    offDiagMask ι α = Matrix.of fun i j ↦ if i = j then 0 else 1 :=
  rfl

/-- Entrywise evaluation of `offDiagMask`. -/
@[simp, grind =]
theorem offDiagMask_apply {ι α : Type*} [DecidableEq ι] [Zero α] [One α] (i j : ι) :
    offDiagMask ι α i j = if i = j then 0 else 1 :=
  rfl

/-- The identity matrix and the off-diagonal mask partition the all-ones matrix. -/
theorem one_add_offDiagMask (ι α : Type*) [DecidableEq ι] [AddZeroClass α] [One α] :
    (1 : Matrix ι ι α) + offDiagMask ι α = Matrix.of 1 := by
  ext i j
  by_cases hij : i = j
  · subst hij
    simp
  · simp [hij]

/-- Splitting a square matrix into its diagonal Hadamard projection and off-diagonal Hadamard
projection. -/
theorem one_hadamard_add_offDiagMask_hadamard {ι α : Type*} [DecidableEq ι] [NonAssocSemiring α]
    (A : Matrix ι ι α) :
    (1 : Matrix ι ι α) ⊙ A + offDiagMask ι α ⊙ A = A := by
  rw [← add_hadamard, one_add_offDiagMask, of_one_hadamard]

/-- Diagonal projection kills the off-diagonal part of a matrix. -/
theorem one_hadamard_offDiagMask_hadamard {ι α : Type*} [DecidableEq ι] [MulZeroOneClass α]
    (A : Matrix ι ι α) :
    (1 : Matrix ι ι α) ⊙ (offDiagMask ι α ⊙ A) = 0 := by
  ext i j
  by_cases hij : i = j <;> simp [hij]

/-- Off-diagonal projection kills the diagonal part of a matrix. -/
theorem offDiagMask_hadamard_one_hadamard {ι α : Type*} [DecidableEq ι] [MulZeroOneClass α]
    (A : Matrix ι ι α) :
    offDiagMask ι α ⊙ ((1 : Matrix ι ι α) ⊙ A) = 0 := by
  ext i j
  by_cases hij : i = j <;> simp [hij]

/-- Idempotence of `offDiagMask` under the Hadamard product. -/
theorem offDiagMask_hadamard_self (ι α : Type*) [DecidableEq ι] [MulZeroOneClass α] :
    offDiagMask ι α ⊙ offDiagMask ι α = offDiagMask ι α := by
  ext i j
  by_cases hij : i = j <;> simp [hij]

/-- Off-diagonal Hadamard masking annihilates any diagonal matrix on the right. -/
theorem offDiagMask_hadamard_diagonal {ι α : Type*} [DecidableEq ι] [MulZeroOneClass α]
    (w : ι → α) :
    offDiagMask ι α ⊙ diagonal w = 0 := by
  ext i j
  by_cases hij : i = j <;> simp [hij]

/-- Off-diagonal Hadamard masking annihilates any diagonal matrix on the left. -/
theorem diagonal_hadamard_offDiagMask {ι α : Type*} [DecidableEq ι] [MulZeroOneClass α]
    (w : ι → α) :
    diagonal w ⊙ offDiagMask ι α = 0 := by
  ext i j
  by_cases hij : i = j <;> simp [hij]

/-- A square matrix has vanishing off-diagonal Hadamard projection if and only if it is diagonal. -/
theorem offDiagMask_hadamard_eq_zero_iff {ι α : Type*} [DecidableEq ι] [MulZeroOneClass α]
    {A : Matrix ι ι α} :
    offDiagMask ι α ⊙ A = 0 ↔ A.IsDiag := by
  constructor
  · intro h i j hij
    simpa [hij] using Matrix.ext_iff.mpr h i j
  · intro h
    ext i j
    by_cases hij : i = j
    · subst hij
      simp
    · simp [hij, h hij]

/-- Squared singular-value inverse-difference kernel $F_{i,j} = (s_j^2 - s_i^2)^{-1}$ for
$i \neq j$ and $0$ on the diagonal. -/
noncomputable def invSqDiffKernel {τ : Type*} [DecidableEq τ] (s : τ → ℝ) : Matrix τ τ ℂ :=
  Matrix.of fun i j ↦ if i = j then 0 else (((s j) ^ 2 - (s i) ^ 2 : ℝ) : ℂ)⁻¹

/-- Defining formula for `invSqDiffKernel`. -/
theorem invSqDiffKernel_def {τ : Type*} [DecidableEq τ] (s : τ → ℝ) :
    invSqDiffKernel s = Matrix.of fun i j ↦
      if i = j then 0 else (((s j) ^ 2 - (s i) ^ 2 : ℝ) : ℂ)⁻¹ :=
  rfl

/-- Entrywise evaluation of `invSqDiffKernel`. -/
@[simp, grind =]
theorem invSqDiffKernel_apply {τ : Type*} [DecidableEq τ] (s : τ → ℝ) (i j : τ) :
    invSqDiffKernel s i j = if i = j then 0 else (((s j) ^ 2 - (s i) ^ 2 : ℝ) : ℂ)⁻¹ :=
  rfl

/-- Rectangular squared singular-value inverse-difference kernel
$G_{i,j} = (s_{2,j}^2 - s_{1,i}^2)^{-1}$. -/
noncomputable def rectInvSqDiffKernel {κ τ : Type*} (s₁ : κ → ℝ) (s₂ : τ → ℝ) :
    Matrix κ τ ℂ :=
  Matrix.of fun i j ↦ (((s₂ j) ^ 2 - (s₁ i) ^ 2 : ℝ) : ℂ)⁻¹

/-- Defining formula for `rectInvSqDiffKernel`. -/
theorem rectInvSqDiffKernel_def {κ τ : Type*} (s₁ : κ → ℝ) (s₂ : τ → ℝ) :
    rectInvSqDiffKernel s₁ s₂ = Matrix.of fun i j ↦ (((s₂ j) ^ 2 - (s₁ i) ^ 2 : ℝ) : ℂ)⁻¹ :=
  rfl

/-- Entrywise evaluation of `rectInvSqDiffKernel`. -/
@[simp, grind =]
theorem rectInvSqDiffKernel_apply {κ τ : Type*} (s₁ : κ → ℝ) (s₂ : τ → ℝ) (i : κ) (j : τ) :
    rectInvSqDiffKernel s₁ s₂ i j = (((s₂ j) ^ 2 - (s₁ i) ^ 2 : ℝ) : ℂ)⁻¹ :=
  rfl

/-- Eigenvalue inverse-difference kernel $F_{i,j} = (\lambda_j - \lambda_i)^{-1}$ for $i \neq j$
and $0$ on the diagonal. -/
noncomputable def invDiffKernel {τ : Type*} [DecidableEq τ] (lam : τ → ℂ) : Matrix τ τ ℂ :=
  Matrix.of fun i j ↦ if i = j then 0 else (lam j - lam i)⁻¹

/-- Defining formula for `invDiffKernel`. -/
theorem invDiffKernel_def {τ : Type*} [DecidableEq τ] (lam : τ → ℂ) :
    invDiffKernel lam = Matrix.of fun i j ↦ if i = j then 0 else (lam j - lam i)⁻¹ :=
  rfl

/-- Entrywise evaluation of `invDiffKernel`. -/
@[simp, grind =]
theorem invDiffKernel_apply {τ : Type*} [DecidableEq τ] (lam : τ → ℂ) (i j : τ) :
    invDiffKernel lam i j = if i = j then 0 else (lam j - lam i)⁻¹ :=
  rfl

/-- Off-diagonal Hadamard solution to the diagonal Sylvester equation
`X * diagonal d - diagonal d * X = Y` for pairwise distinct `d`. -/
theorem offDiagMask_hadamard_eq_invDiffKernel_hadamard {τ : Type*} [Fintype τ] [DecidableEq τ]
    {X Y : Matrix τ τ ℂ} {d : τ → ℂ} (hXY : X * diagonal d - diagonal d * X = Y)
    (hd : ∀ i j, i ≠ j → d i ≠ d j) :
    offDiagMask τ ℂ ⊙ X = invDiffKernel d ⊙ Y := by
  ext i j
  by_cases hij : i = j
  · subst hij
    simp
  · have h_entry : X i j * (d j - d i) = Y i j := by
      have h := Matrix.ext_iff.mpr hXY i j
      simp only [Matrix.sub_apply, mul_diagonal, diagonal_mul] at h
      calc
        X i j * (d j - d i) = X i j * d j - d i * X i j := by ring
        _ = Y i j := h
    have hne : d j - d i ≠ 0 := sub_ne_zero.mpr (hd i j hij).symm
    have h_solve : X i j = (d j - d i)⁻¹ * Y i j := by
      rw [← h_entry, mul_comm (X i j) (d j - d i), ← mul_assoc, inv_mul_cancel₀ hne, one_mul]
    simp [hij, h_solve]

/-- Off-diagonal Hadamard solution to the diagonal Sylvester equation with squared real singular
values `s j ^ 2` when `s i ^ 2 ≠ s j ^ 2` for `i ≠ j`. -/
theorem offDiagMask_hadamard_eq_invSqDiffKernel_hadamard {τ : Type*} [Fintype τ] [DecidableEq τ]
    {X Y : Matrix τ τ ℂ} {s : τ → ℝ}
    (hXY : X * diagonal (fun j ↦ ((s j ^ 2 : ℝ) : ℂ)) -
      diagonal (fun i ↦ ((s i ^ 2 : ℝ) : ℂ)) * X = Y)
    (hs : ∀ i j, i ≠ j → s i ^ 2 ≠ s j ^ 2) :
    offDiagMask τ ℂ ⊙ X = invSqDiffKernel s ⊙ Y := by
  have hd : ∀ i j, i ≠ j → ((s i ^ 2 : ℝ) : ℂ) ≠ ((s j ^ 2 : ℝ) : ℂ) :=
    fun i j hij h ↦ hs i j hij (Complex.ofReal_injective h)
  have hmain := offDiagMask_hadamard_eq_invDiffKernel_hadamard hXY hd
  refine hmain.trans ?_
  ext i j
  by_cases hij : i = j <;> simp [hij, Complex.ofReal_sub]

/-- Off-diagonal Hadamard solution to the diagonal Sylvester equation with squared real singular
values when `s` is nonnegative and pairwise distinct. -/
theorem offDiagMask_hadamard_eq_invSqDiffKernel_hadamard_of_nonneg {τ : Type*} [Fintype τ]
    [DecidableEq τ] {X Y : Matrix τ τ ℂ} {s : τ → ℝ}
    (hXY : X * diagonal (fun j ↦ ((s j ^ 2 : ℝ) : ℂ)) -
      diagonal (fun i ↦ ((s i ^ 2 : ℝ) : ℂ)) * X = Y)
    (hs_nonneg : ∀ i, 0 ≤ s i) (hs_ne : ∀ i j, i ≠ j → s i ≠ s j) :
    offDiagMask τ ℂ ⊙ X = invSqDiffKernel s ⊙ Y := by
  refine offDiagMask_hadamard_eq_invSqDiffKernel_hadamard hXY fun i j hij hsq ↦ ?_
  exact hs_ne i j hij ((sq_eq_sq₀ (hs_nonneg i) (hs_nonneg j)).mp hsq)

/-- Explicit Hadamard solution to the rectangular diagonal Sylvester equation with squared real
singular values when `s₁ i ^ 2 ≠ s₂ j ^ 2` for all `i` and `j`. -/
theorem eq_rectInvSqDiffKernel_hadamard {κ τ : Type*} [Fintype κ] [Fintype τ] [DecidableEq κ]
    [DecidableEq τ] {X Y : Matrix κ τ ℂ} {s₁ : κ → ℝ} {s₂ : τ → ℝ}
    (hXY : X * diagonal (fun j ↦ ((s₂ j ^ 2 : ℝ) : ℂ)) -
      diagonal (fun i ↦ ((s₁ i ^ 2 : ℝ) : ℂ)) * X = Y)
    (hs : ∀ i j, s₁ i ^ 2 ≠ s₂ j ^ 2) :
    X = rectInvSqDiffKernel s₁ s₂ ⊙ Y := by
  ext i j
  have h_entry : X i j * ((s₂ j ^ 2 - s₁ i ^ 2 : ℝ) : ℂ) = Y i j := by
    have h := Matrix.ext_iff.mpr hXY i j
    simp only [Matrix.sub_apply, mul_diagonal, diagonal_mul] at h
    rw [Complex.ofReal_sub]
    calc
      X i j * (((s₂ j ^ 2 : ℝ) : ℂ) - ((s₁ i ^ 2 : ℝ) : ℂ))
          = X i j * ((s₂ j ^ 2 : ℝ) : ℂ) - ((s₁ i ^ 2 : ℝ) : ℂ) * X i j := by ring
      _ = Y i j := h
  have hne : ((s₂ j ^ 2 - s₁ i ^ 2 : ℝ) : ℂ) ≠ 0 := by
    rw [Ne, Complex.ofReal_eq_zero, sub_eq_zero]
    exact (hs i j).symm
  have h_solve : X i j = (((s₂ j ^ 2 - s₁ i ^ 2 : ℝ) : ℂ))⁻¹ * Y i j := by
    rw [← h_entry, mul_comm (X i j) _, ← mul_assoc, inv_mul_cancel₀ hne, one_mul]
  simp [h_solve]

/-- Explicit Hadamard solution to the rectangular diagonal Sylvester equation when `s₁` and `s₂`
are nonnegative and disjoint (`s₁ i ≠ s₂ j` for all `i`, `j`). -/
theorem eq_rectInvSqDiffKernel_hadamard_of_nonneg {κ τ : Type*} [Fintype κ] [Fintype τ]
    [DecidableEq κ] [DecidableEq τ] {X Y : Matrix κ τ ℂ} {s₁ : κ → ℝ} {s₂ : τ → ℝ}
    (hXY : X * diagonal (fun j ↦ ((s₂ j ^ 2 : ℝ) : ℂ)) -
      diagonal (fun i ↦ ((s₁ i ^ 2 : ℝ) : ℂ)) * X = Y)
    (hs₁ : ∀ i, 0 ≤ s₁ i) (hs₂ : ∀ j, 0 ≤ s₂ j) (hs_ne : ∀ i j, s₁ i ≠ s₂ j) :
    X = rectInvSqDiffKernel s₁ s₂ ⊙ Y := by
  refine eq_rectInvSqDiffKernel_hadamard hXY fun i j hsq ↦ ?_
  exact hs_ne i j ((sq_eq_sq₀ (hs₁ i) (hs₂ j)).mp hsq)

/-- Existence and uniqueness of the solution to the rectangular diagonal Sylvester equation
`X * diagonal d₂ - diagonal d₁ * X = Y` whenever the spectra `d₁` and `d₂` are disjoint. -/
theorem existsUnique_sylvester_diagonal {κ τ : Type*} [Fintype κ] [Fintype τ] [DecidableEq κ]
    [DecidableEq τ] {d₁ : κ → ℂ} {d₂ : τ → ℂ} (hd : ∀ i j, d₁ i ≠ d₂ j)
    (Y : Matrix κ τ ℂ) :
    ∃! X : Matrix κ τ ℂ, X * diagonal d₂ - diagonal d₁ * X = Y := by
  refine ⟨Matrix.of fun i j ↦ (d₂ j - d₁ i)⁻¹ * Y i j, ?_, ?_⟩
  · ext i j
    have hne : d₂ j - d₁ i ≠ 0 := sub_ne_zero.mpr (hd i j).symm
    change ((Matrix.of fun i j ↦ (d₂ j - d₁ i)⁻¹ * Y i j) * diagonal d₂) i j -
      (diagonal d₁ * Matrix.of fun i j ↦ (d₂ j - d₁ i)⁻¹ * Y i j) i j = Y i j
    rw [mul_diagonal, diagonal_mul, of_apply]
    calc
      (d₂ j - d₁ i)⁻¹ * Y i j * d₂ j - d₁ i * ((d₂ j - d₁ i)⁻¹ * Y i j)
          = (d₂ j - d₁ i) * (d₂ j - d₁ i)⁻¹ * Y i j := by ring
      _ = Y i j := by rw [mul_inv_cancel₀ hne, one_mul]
  · intro X hX
    ext i j
    have hne : d₂ j - d₁ i ≠ 0 := sub_ne_zero.mpr (hd i j).symm
    have h_entry : X i j * (d₂ j - d₁ i) = Y i j := by
      have h := Matrix.ext_iff.mpr hX i j
      simp only [Matrix.sub_apply, mul_diagonal, diagonal_mul] at h
      calc
        X i j * (d₂ j - d₁ i) = X i j * d₂ j - d₁ i * X i j := by ring
        _ = Y i j := h
    rw [of_apply, ← h_entry, mul_comm (X i j) (d₂ j - d₁ i), ← mul_assoc, inv_mul_cancel₀ hne,
      one_mul]

end HadamardMasksAndKernels

end Papers.arxiv_2511_14651
