module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Satyajit Sahoo, Narayan Behera,
   "Generalized numerical radius inequalities for certain operator matrices",
   arXiv:2501.06995 (v1), https://arxiv.org/abs/2501.06995. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.InnerProductSpace.BlockOperator
public import PaperLib.Analysis.InnerProductSpace.NumericalRange
public import Mathlib.LinearAlgebra.UnitaryGroup
public import TauCeti.Analysis.InnerProductSpace.Amplification

import PaperLib.Analysis.InnerProductSpace.HolderMcCarthy
import PaperLib.Analysis.NormaloidOperator.Basic
import Mathlib.Analysis.InnerProductSpace.Projection.Basic

/-!
# Operator Matrices and the `q`-Numerical Radius

This module formalizes the operator-matrix constructions and `q`-numerical range / radius
definitions introduced in Section 1 of Satyajit Sahoo and Narayan Behera,
*Generalized numerical radius inequalities for certain operator matrices* (`arXiv:2501.06995v1`),
under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2501.06995».opMatrix`: bounded operator matrix `[S i j]` acting on the finite
  Hilbert direct sum `PiLp 2 (fun _ : ι ↦ H)`, together with entry extraction, algebraic laws,
  inner-product expansion, and Hilbert-space adjoint / star laws.
- `Papers.«arxiv-2501.06995».scalarOpMatrix`: Kronecker-with-identity lift `M ↦ [M i j • 1]` of a
  scalar matrix `M : Matrix ι ι ℂ` to `PiLp 2 (fun _ : ι ↦ H)`, with `⋆`-algebra homomorphic laws,
  unitary preservation, and conjugation intertwining identities for operator linear combinations.
- `Papers.«arxiv-2501.06995».blockDiagOp`: coordinatewise block-diagonal direct sum `⨁ᵢ Sᵢ` on
  `PiLp 2 E`.
- `Papers.«arxiv-2501.06995».genTridiagOp`, `Papers.«arxiv-2501.06995».tridiagOp`,
  `Papers.«arxiv-2501.06995».symTridiagOp`, `Papers.«arxiv-2501.06995».genAntiTridiagOp`,
  `Papers.«arxiv-2501.06995».antiTridiagOp`: general and Toeplitz `n × n` tridiagonal and
  anti-tridiagonal operator matrices on `PiLp 2 (fun _ : Fin n ↦ H)`.
- `Papers.«arxiv-2501.06995».twistedCirculantOp`, `Papers.«arxiv-2501.06995».circulantOp`,
  `Papers.«arxiv-2501.06995».skewCirculantOp`, `Papers.«arxiv-2501.06995».imagCirculantOp`,
  `Papers.«arxiv-2501.06995».imagSkewCirculantOp`: unified `ε`-circulant and the four named
  circulant-type `n × n` operator matrices on `PiLp 2 (fun _ : Fin n ↦ H)`.
- `Papers.«arxiv-2501.06995».piLpFinTwoEquiv`: canonical linear isometric equivalence between
  `PiLp 2 (fun _ : Fin 2 ↦ H)` and `WithLp 2 (H × H)` intertwining `2 × 2` operator matrices with
  `ContinuousLinearMap.blockOp`.
- `Papers.«arxiv-2501.06995».qNumericalRange`, `Papers.«arxiv-2501.06995».qNumericalRadius`: the
  `q`-numerical range $W_q(S)$ and `q`-numerical radius $w_q(S)$, boundedness, empty range for
  `‖q‖ > 1`, isometric conjugation invariance, classical specialization at `‖q‖ = 1` and `q = 1`,
  sharpness of $\frac{1}{2}\|S\| \le w(S) \le \|S\|$ for square-zero and normal operators, and
  Berger's numerical radius power inequality $w(S^n) \le w(S)^n$.

## Source correspondence

- `main.tex`, Section 1 (lines 99–178): operator matrices on
  $\bigoplus_{i=1}^n \mathcal{H}$, block-diagonal direct sums, tridiagonal, anti-tridiagonal,
  circulant, skew circulant, imaginary circulant, and imaginary skew circulant operator matrices.
- `main.tex`, Section 1, Eqs. `(1.1)`–`(1.4)` (`\label{p4100}`,
  `\label{powerineq}`, `\label{Eq1.3}`, `\label{EQ1.4}`, lines 179–208): positive operators,
  classical numerical radius norm equivalence, square-zero / normal sharpness, power inequality,
  `q`-numerical range $W_q(S)$, `q`-numerical radius $w_q(S)$, and reduction to $w(S)$ when
  `|q| = 1`.

-/

@[expose] public section

open scoped InnerProductSpace ComplexConjugate Matrix ENNReal

namespace Papers.arxiv_2501_06995

/-! ### Section 1.1: Operator Matrices on Finite Hilbert Direct Sums -/

section OpMatrix

variable {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Bounded operator matrix `[S i j]` on the finite Hilbert direct sum `PiLp 2 (fun _ : ι ↦ H)`,
acting by `(opMatrix S x) i = ∑ j, S i j (x j)`. -/
noncomputable def opMatrix [Fintype ι] (S : ι → ι → (H →L[ℂ] H)) :
    PiLp 2 (fun _ : ι ↦ H) →L[ℂ] PiLp 2 (fun _ : ι ↦ H) :=
  (PiLp.continuousLinearEquiv 2 ℂ (fun _ : ι ↦ H)).symm.toContinuousLinearMap ∘L
    ContinuousLinearMap.pi fun i ↦ ∑ j, S i j ∘L PiLp.proj (𝕜 := ℂ) 2 (fun _ : ι ↦ H) j

theorem opMatrix_def [Fintype ι] (S : ι → ι → (H →L[ℂ] H)) :
    opMatrix S =
      (PiLp.continuousLinearEquiv 2 ℂ (fun _ : ι ↦ H)).symm.toContinuousLinearMap ∘L
        ContinuousLinearMap.pi fun i ↦ ∑ j, S i j ∘L PiLp.proj (𝕜 := ℂ) 2 (fun _ : ι ↦ H) j :=
  rfl

/-- Coordinatewise action of `opMatrix S` on `x : PiLp 2 (fun _ : ι ↦ H)`. -/
@[simp, grind =]
theorem opMatrix_apply [Fintype ι] (S : ι → ι → (H →L[ℂ] H))
    (x : PiLp 2 (fun _ : ι ↦ H)) (i : ι) :
    opMatrix S x i = ∑ j, S i j (x j) := by
  simp [opMatrix_def]

/-- Action of `opMatrix S` on a single-coordinate vector `PiLp.single 2 j v`. -/
@[grind =]
theorem opMatrix_single [Fintype ι] [DecidableEq ι] (S : ι → ι → (H →L[ℂ] H))
    (j : ι) (v : H) (i : ι) :
    opMatrix S (PiLp.single 2 j v) i = S i j v := by
  rw [opMatrix_apply, Finset.sum_eq_single j]
  · simp
  · intro k _ hkj
    rw [PiLp.single_eq_of_ne 2 hkj, map_zero]
  · intro hj
    exact False.elim (hj (Finset.mem_univ j))

/-- Extracting the `(i, j)` block entry of `opMatrix S` recovers `S i j`. -/
@[simp, grind =]
theorem piLpEntry_opMatrix [Fintype ι] [DecidableEq ι] (S : ι → ι → (H →L[ℂ] H)) (i j : ι) :
    (opMatrix S).piLpEntry i j = S i j := by
  ext v
  rw [ContinuousLinearMap.piLpEntry_apply, opMatrix_single]

/-- Every continuous linear operator on `PiLp 2 (fun _ : ι ↦ H)` is the operator matrix of its
`piLpEntry` blocks. -/
@[simp, grind =]
theorem opMatrix_piLpEntry [Fintype ι] [DecidableEq ι]
    (T : PiLp 2 (fun _ : ι ↦ H) →L[ℂ] PiLp 2 (fun _ : ι ↦ H)) :
    opMatrix T.piLpEntry = T := by
  ext x i
  rw [opMatrix_apply, T.apply_eq_sum_piLpEntry]

/-- Two operator matrices are equal if and only if their entries agree everywhere. -/
theorem opMatrix_inj [Fintype ι] {S T : ι → ι → (H →L[ℂ] H)} :
    opMatrix S = opMatrix T ↔ S = T := by
  classical
  refine ⟨fun h ↦ funext fun i ↦ funext fun j ↦ ?_, fun h ↦ h ▸ rfl⟩
  rw [← piLpEntry_opMatrix S i j, ← piLpEntry_opMatrix T i j, h]

@[simp, grind =]
theorem opMatrix_zero [Fintype ι] :
    opMatrix (0 : ι → ι → (H →L[ℂ] H)) = 0 := by
  ext x i
  simp

theorem opMatrix_one [Fintype ι] [DecidableEq ι] :
    opMatrix (fun i j : ι ↦ if i = j then (1 : H →L[ℂ] H) else 0) = 1 := by
  ext x i
  rw [opMatrix_apply, one_apply_eq_self, Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    simp [hji.symm]
  · intro hi
    exact False.elim (hi (Finset.mem_univ i))

theorem opMatrix_add [Fintype ι] (S T : ι → ι → (H →L[ℂ] H)) :
    opMatrix (S + T) = opMatrix S + opMatrix T := by
  ext x i
  simp [Pi.add_apply, Finset.sum_add_distrib]

theorem opMatrix_add_fun [Fintype ι] (S T : ι → ι → (H →L[ℂ] H)) :
    opMatrix (fun i j ↦ S i j + T i j) = opMatrix S + opMatrix T :=
  opMatrix_add S T

theorem opMatrix_neg [Fintype ι] (S : ι → ι → (H →L[ℂ] H)) :
    opMatrix (-S) = -opMatrix S := by
  ext x i
  simp [Pi.neg_apply, Finset.sum_neg_distrib]

theorem opMatrix_sub [Fintype ι] (S T : ι → ι → (H →L[ℂ] H)) :
    opMatrix (S - T) = opMatrix S - opMatrix T := by
  ext x i
  simp [Pi.sub_apply, Finset.sum_sub_distrib]

theorem opMatrix_smul [Fintype ι] (c : ℂ) (S : ι → ι → (H →L[ℂ] H)) :
    opMatrix (c • S) = c • opMatrix S := by
  ext x i
  simp [Pi.smul_apply, Finset.smul_sum]

theorem opMatrix_finset_sum [Fintype ι] {α : Type*} (s : Finset α)
    (F : α → ι → ι → (H →L[ℂ] H)) :
    opMatrix (fun i j ↦ ∑ a ∈ s, F a i j) = ∑ a ∈ s, opMatrix (F a) := by
  ext x i
  have hsum : (∑ a ∈ s, opMatrix (F a) x) i = ∑ a ∈ s, opMatrix (F a) x i :=
    map_sum (PiLp.proj (𝕜 := ℂ) 2 (fun _ : ι ↦ H) i) (fun a ↦ opMatrix (F a) x) s
  rw [opMatrix_apply, sum_apply, hsum]
  simp only [opMatrix_apply, sum_apply]
  exact Finset.sum_comm

/-- Composition of operator matrices follows block matrix multiplication. -/
theorem opMatrix_comp [Fintype ι] (S T : ι → ι → (H →L[ℂ] H)) :
    opMatrix S ∘L opMatrix T = opMatrix (fun i k ↦ ∑ j, S i j ∘L T j k) := by
  ext x i
  simp only [ContinuousLinearMap.comp_apply, opMatrix_apply, map_sum, sum_apply]
  exact Finset.sum_comm

theorem opMatrix_mul [Fintype ι] (S T : ι → ι → (H →L[ℂ] H)) :
    opMatrix S * opMatrix T = opMatrix (fun i k ↦ ∑ j, S i j ∘L T j k) :=
  opMatrix_comp S T

/-- Inner product expansion for `⟪y, opMatrix S x⟫_ℂ` on `PiLp 2 (fun _ : ι ↦ H)`. -/
theorem inner_opMatrix_apply [Fintype ι] (S : ι → ι → (H →L[ℂ] H))
    (y x : PiLp 2 (fun _ : ι ↦ H)) :
    ⟪y, opMatrix S x⟫_ℂ = ∑ i, ∑ j, ⟪y i, S i j (x j)⟫_ℂ := by
  simp [PiLp.inner_apply, inner_sum]

/-- Hilbert-space adjoint of `opMatrix S`: conjugate-transpose of the operator entries. -/
@[simp, grind =]
theorem adjoint_opMatrix [Fintype ι] [CompleteSpace H] (S : ι → ι → (H →L[ℂ] H)) :
    (opMatrix S).adjoint = opMatrix (fun i j ↦ (S j i).adjoint) := by
  refine ((ContinuousLinearMap.eq_adjoint_iff _ _).mpr fun x y ↦ ?_).symm
  simp only [PiLp.inner_apply, opMatrix_apply, inner_sum, sum_inner,
    ContinuousLinearMap.adjoint_inner_left]
  exact Finset.sum_comm

/-- C*-algebra `star` of `opMatrix S`: star-transpose of the operator entries. -/
@[simp, grind =]
theorem star_opMatrix [Fintype ι] [CompleteSpace H] (S : ι → ι → (H →L[ℂ] H)) :
    star (opMatrix S) = opMatrix (fun i j ↦ star (S j i)) :=
  adjoint_opMatrix S

end OpMatrix

/-! ### Section 1.2: Scalar Matrix Lift (Kronecker Product with Identity) -/

section ScalarOpMatrix

variable {ι H : Type*} [Fintype ι] [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Scalar matrix lift `M ↦ [M i j • 1]` from `Matrix ι ι ℂ` to bounded operators on
`PiLp 2 (fun _ : ι ↦ H)`, representing $M \otimes I_{\mathcal{H}}$. -/
noncomputable def scalarOpMatrix (M : Matrix ι ι ℂ) :
    PiLp 2 (fun _ : ι ↦ H) →L[ℂ] PiLp 2 (fun _ : ι ↦ H) :=
  opMatrix (fun i j ↦ M i j • (1 : H →L[ℂ] H))

theorem scalarOpMatrix_def (M : Matrix ι ι ℂ) :
    scalarOpMatrix (H := H) M = opMatrix (fun i j ↦ M i j • (1 : H →L[ℂ] H)) :=
  rfl

@[simp, grind =]
theorem scalarOpMatrix_apply (M : Matrix ι ι ℂ) (x : PiLp 2 (fun _ : ι ↦ H)) (i : ι) :
    scalarOpMatrix M x i = ∑ j, M i j • x j := by
  simp [scalarOpMatrix_def]

@[simp, grind =]
theorem scalarOpMatrix_zero :
    scalarOpMatrix (0 : Matrix ι ι ℂ) =
      (0 : PiLp 2 (fun _ : ι ↦ H) →L[ℂ] PiLp 2 (fun _ : ι ↦ H)) := by
  ext x i
  simp

@[simp, grind =]
theorem scalarOpMatrix_one [DecidableEq ι] :
    scalarOpMatrix (1 : Matrix ι ι ℂ) =
      (1 : PiLp 2 (fun _ : ι ↦ H) →L[ℂ] PiLp 2 (fun _ : ι ↦ H)) := by
  ext x i
  simp [Matrix.one_apply]

theorem scalarOpMatrix_add (M N : Matrix ι ι ℂ) :
    scalarOpMatrix (H := H) (M + N) = scalarOpMatrix M + scalarOpMatrix N := by
  ext x i
  simp [add_smul, Finset.sum_add_distrib]

theorem scalarOpMatrix_neg (M : Matrix ι ι ℂ) :
    scalarOpMatrix (H := H) (-M) = -scalarOpMatrix M := by
  ext x i
  simp [neg_smul, Finset.sum_neg_distrib]

theorem scalarOpMatrix_sub (M N : Matrix ι ι ℂ) :
    scalarOpMatrix (H := H) (M - N) = scalarOpMatrix M - scalarOpMatrix N := by
  ext x i
  simp [sub_smul, Finset.sum_sub_distrib]

theorem scalarOpMatrix_smul (c : ℂ) (M : Matrix ι ι ℂ) :
    scalarOpMatrix (H := H) (c • M) = c • scalarOpMatrix M := by
  ext x i
  simp [mul_smul, Finset.smul_sum]

/-- Multiplication of scalar matrices lifts to composition of `scalarOpMatrix` operators. -/
theorem scalarOpMatrix_mul (M N : Matrix ι ι ℂ) :
    scalarOpMatrix (H := H) (M * N) = scalarOpMatrix M ∘L scalarOpMatrix N := by
  ext x i
  simp only [scalarOpMatrix_apply, ContinuousLinearMap.comp_apply, Matrix.mul_apply,
    Finset.sum_smul, Finset.smul_sum, mul_smul]
  exact Finset.sum_comm

theorem scalarOpMatrix_mul_eq_mul (M N : Matrix ι ι ℂ) :
    scalarOpMatrix (H := H) (M * N) = scalarOpMatrix M * scalarOpMatrix N :=
  scalarOpMatrix_mul M N

/-- Adjoint / `star` of `scalarOpMatrix M` is `scalarOpMatrix Mᴴ`. -/
@[simp, grind =]
theorem star_scalarOpMatrix [CompleteSpace H] (M : Matrix ι ι ℂ) :
    star (scalarOpMatrix (H := H) M) = scalarOpMatrix Mᴴ := by
  rw [scalarOpMatrix_def, star_opMatrix, scalarOpMatrix_def]
  congr 1; ext i j
  rw [star_smul, star_one, Matrix.conjTranspose_apply]

@[simp, grind =]
theorem adjoint_scalarOpMatrix [CompleteSpace H] (M : Matrix ι ι ℂ) :
    (scalarOpMatrix (H := H) M).adjoint = scalarOpMatrix Mᴴ :=
  star_scalarOpMatrix M

/-- Every unitary scalar matrix lifts to a unitary operator on `PiLp 2 (fun _ : ι ↦ H)`. -/
theorem scalarOpMatrix_mem_unitary [DecidableEq ι] [CompleteSpace H] {U : Matrix ι ι ℂ}
    (hU : U ∈ Matrix.unitaryGroup ι ℂ) :
    scalarOpMatrix (H := H) U ∈
      unitary (PiLp 2 (fun _ : ι ↦ H) →L[ℂ] PiLp 2 (fun _ : ι ↦ H)) := by
  rw [Unitary.mem_iff]
  have h1 : Uᴴ * U = 1 := by simpa [Matrix.star_eq_conjTranspose] using hU.1
  have h2 : U * Uᴴ = 1 := by simpa [Matrix.star_eq_conjTranspose] using hU.2
  refine ⟨?_, ?_⟩
  · rw [star_scalarOpMatrix, ← scalarOpMatrix_mul_eq_mul, h1, scalarOpMatrix_one]
  · rw [star_scalarOpMatrix, ← scalarOpMatrix_mul_eq_mul, h2, scalarOpMatrix_one]

/-- Left composition of `scalarOpMatrix M` with `opMatrix S`. -/
theorem scalarOpMatrix_comp_opMatrix (M : Matrix ι ι ℂ) (S : ι → ι → (H →L[ℂ] H)) :
    scalarOpMatrix M ∘L opMatrix S = opMatrix (fun i k ↦ ∑ j, M i j • S j k) := by
  ext x i
  simp only [ContinuousLinearMap.comp_apply, scalarOpMatrix_apply, opMatrix_apply,
    Finset.smul_sum, sum_apply, smul_apply]
  exact Finset.sum_comm

/-- Right composition of `opMatrix S` with `scalarOpMatrix N`. -/
theorem opMatrix_comp_scalarOpMatrix (S : ι → ι → (H →L[ℂ] H)) (N : Matrix ι ι ℂ) :
    opMatrix S ∘L scalarOpMatrix N = opMatrix (fun i k ↦ ∑ j, N j k • S i j) := by
  ext x i
  simp only [ContinuousLinearMap.comp_apply, opMatrix_apply, scalarOpMatrix_apply,
    map_sum, map_smul, sum_apply, smul_apply]
  exact Finset.sum_comm

/-- Conjugating `P ⊗ S` by `scalarOpMatrix U` transforms `P` to `U * P * Uᴴ`. -/
theorem scalarOpMatrix_conj_smul [CompleteSpace H] (U P : Matrix ι ι ℂ) (S : H →L[ℂ] H) :
    scalarOpMatrix U ∘L opMatrix (fun i j ↦ P i j • S) ∘L star (scalarOpMatrix U) =
      opMatrix (fun i j ↦ (U * P * Uᴴ) i j • S) := by
  rw [star_scalarOpMatrix, ← ContinuousLinearMap.comp_assoc, scalarOpMatrix_comp_opMatrix,
    opMatrix_comp_scalarOpMatrix]
  refine opMatrix_inj.mpr (funext fun i ↦ funext fun j ↦ ?_)
  simp only [Matrix.mul_apply, Finset.sum_smul, Finset.smul_sum, smul_smul]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [Finset.sum_mul, Finset.sum_smul]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [mul_comm (Uᴴ b j)]

/-- Adjoint-first conjugation of `P ⊗ S` by `scalarOpMatrix U` transforms `P` to `Uᴴ * P * U`. -/
theorem star_scalarOpMatrix_conj_smul [CompleteSpace H] (U P : Matrix ι ι ℂ) (S : H →L[ℂ] H) :
    star (scalarOpMatrix U) ∘L opMatrix (fun i j ↦ P i j • S) ∘L scalarOpMatrix U =
      opMatrix (fun i j ↦ (Uᴴ * P * U) i j • S) := by
  simpa [star_scalarOpMatrix] using scalarOpMatrix_conj_smul Uᴴ P S

/-- Conjugating a finite operator linear combination `∑ m ∈ s, A m ⊗ B m` by `scalarOpMatrix U`
transforms each scalar coefficient matrix `A m` to `U * A m * Uᴴ`. -/
theorem scalarOpMatrix_conj_sum_smul [CompleteSpace H] {α : Type*} (s : Finset α)
    (U : Matrix ι ι ℂ) (A : α → Matrix ι ι ℂ) (B : α → (H →L[ℂ] H)) :
    scalarOpMatrix U ∘L opMatrix (fun i j ↦ ∑ m ∈ s, (A m i j) • B m) ∘L star (scalarOpMatrix U) =
      opMatrix (fun i j ↦ ∑ m ∈ s, ((U * A m * Uᴴ) i j) • B m) := by
  have h1 : opMatrix (fun i j ↦ ∑ m ∈ s, (A m i j) • B m) =
      ∑ m ∈ s, opMatrix (fun i j ↦ (A m i j) • B m) :=
    opMatrix_finset_sum s (fun m i j ↦ (A m i j) • B m)
  have h2 : opMatrix (fun i j ↦ ∑ m ∈ s, ((U * A m * Uᴴ) i j) • B m) =
      ∑ m ∈ s, opMatrix (fun i j ↦ ((U * A m * Uᴴ) i j) • B m) :=
    opMatrix_finset_sum s (fun m i j ↦ ((U * A m * Uᴴ) i j) • B m)
  rw [h1, h2]
  ext x i
  simp only [ContinuousLinearMap.comp_apply, map_sum, sum_apply]
  have lhs_eq : (∑ m ∈ s, scalarOpMatrix U
        (opMatrix (fun a b ↦ A m a b • B m) ((star (scalarOpMatrix U)) x))) i =
      ∑ m ∈ s, (scalarOpMatrix U ∘L opMatrix (fun a b ↦ A m a b • B m) ∘L
        star (scalarOpMatrix U)) x i :=
    map_sum (PiLp.proj (𝕜 := ℂ) 2 (fun _ : ι ↦ H) i) _ s
  have rhs_eq : (∑ m ∈ s, opMatrix (fun a b ↦ (U * A m * Uᴴ) a b • B m) x) i =
      ∑ m ∈ s, opMatrix (fun a b ↦ (U * A m * Uᴴ) a b • B m) x i :=
    map_sum (PiLp.proj (𝕜 := ℂ) 2 (fun _ : ι ↦ H) i) _ s
  rw [lhs_eq, rhs_eq]
  exact Finset.sum_congr rfl fun m _ ↦ by rw [scalarOpMatrix_conj_smul]

/-- Adjoint-first conjugation of `∑ m ∈ s, A m ⊗ B m` by `scalarOpMatrix U` transforms each scalar
coefficient matrix `A m` to `Uᴴ * A m * U`. -/
theorem star_scalarOpMatrix_conj_sum_smul [CompleteSpace H] {α : Type*} (s : Finset α)
    (U : Matrix ι ι ℂ) (A : α → Matrix ι ι ℂ) (B : α → (H →L[ℂ] H)) :
    star (scalarOpMatrix U) ∘L opMatrix (fun i j ↦ ∑ m ∈ s, (A m i j) • B m) ∘L
        scalarOpMatrix U =
      opMatrix (fun i j ↦ ∑ m ∈ s, ((Uᴴ * A m * U) i j) • B m) := by
  simpa [star_scalarOpMatrix] using scalarOpMatrix_conj_sum_smul s Uᴴ A B

end ScalarOpMatrix

/-! ### Section 1.3: Finite Block-Diagonal Direct Sums -/

section BlockDiagOp

variable {ι : Type*} [Fintype ι] {E : ι → Type*}
  [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℂ (E i)]

/-- Coordinatewise block-diagonal direct sum `⨁ᵢ Sᵢ` on `PiLp 2 E`. -/
noncomputable def blockDiagOp (S : ∀ i, E i →L[ℂ] E i) : PiLp 2 E →L[ℂ] PiLp 2 E :=
  have := Classical.decEq ι
  (PiLp.continuousLinearEquiv 2 ℂ E).symm.toContinuousLinearMap ∘L
    (∑ i : ι, ContinuousLinearMap.single ℂ E i ∘L S i ∘L PiLp.proj (𝕜 := ℂ) 2 E i)

theorem blockDiagOp_def (S : ∀ i, E i →L[ℂ] E i) :
    blockDiagOp S =
      (have := Classical.decEq ι
      (PiLp.continuousLinearEquiv 2 ℂ E).symm.toContinuousLinearMap ∘L
        (∑ i : ι, ContinuousLinearMap.single ℂ E i ∘L S i ∘L PiLp.proj (𝕜 := ℂ) 2 E i)) :=
  rfl

@[simp, grind =]
theorem blockDiagOp_apply (S : ∀ i, E i →L[ℂ] E i) (x : PiLp 2 E) (i : ι) :
    blockDiagOp S x i = S i (x i) := by
  rw [blockDiagOp_def]
  let _ : DecidableEq ι := Classical.decEq ι
  simp only [ContinuousLinearMap.comp_apply, sum_apply, ContinuousLinearMap.single_apply,
    PiLp.proj_apply]
  change (∑ c : ι, Pi.single (M := E) c (S c (x c))) i = S i (x i)
  rw [Finset.sum_apply, Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    exact Pi.single_eq_of_ne' (M := E) hji _
  · intro hi
    exact False.elim (hi (Finset.mem_univ i))

@[simp, grind =]
theorem blockDiagOp_single [DecidableEq ι] (S : ∀ i, E i →L[ℂ] E i) (j : ι) (v : E j) :
    blockDiagOp S (PiLp.single 2 j v) = PiLp.single 2 j (S j v) := by
  ext i
  by_cases hij : i = j
  · subst hij; simp
  · simp [hij]

@[simp, grind =]
theorem blockDiagOp_zero :
    blockDiagOp (fun i : ι ↦ (0 : E i →L[ℂ] E i)) = 0 := by
  ext x i
  simp

@[simp, grind =]
theorem blockDiagOp_one :
    blockDiagOp (fun i : ι ↦ (1 : E i →L[ℂ] E i)) = 1 := by
  ext x i
  simp

theorem blockDiagOp_add (S T : ∀ i, E i →L[ℂ] E i) :
    blockDiagOp (fun i ↦ S i + T i) = blockDiagOp S + blockDiagOp T := by
  ext x i
  simp

theorem blockDiagOp_neg (S : ∀ i, E i →L[ℂ] E i) :
    blockDiagOp (fun i ↦ -S i) = -blockDiagOp S := by
  ext x i
  simp

theorem blockDiagOp_sub (S T : ∀ i, E i →L[ℂ] E i) :
    blockDiagOp (fun i ↦ S i - T i) = blockDiagOp S - blockDiagOp T := by
  ext x i
  simp

theorem blockDiagOp_smul (c : ℂ) (S : ∀ i, E i →L[ℂ] E i) :
    blockDiagOp (fun i ↦ c • S i) = c • blockDiagOp S := by
  ext x i
  simp

theorem blockDiagOp_comp (S T : ∀ i, E i →L[ℂ] E i) :
    blockDiagOp S ∘L blockDiagOp T = blockDiagOp (fun i ↦ S i ∘L T i) := by
  ext x i
  simp

@[simp, grind =]
theorem adjoint_blockDiagOp [∀ i, CompleteSpace (E i)] (S : ∀ i, E i →L[ℂ] E i) :
    (blockDiagOp S).adjoint = blockDiagOp (fun i ↦ (S i).adjoint) := by
  refine ((ContinuousLinearMap.eq_adjoint_iff _ _).mpr fun x y ↦ ?_).symm
  simp [PiLp.inner_apply, ContinuousLinearMap.adjoint_inner_left]

@[simp, grind =]
theorem star_blockDiagOp [∀ i, CompleteSpace (E i)] (S : ∀ i, E i →L[ℂ] E i) :
    star (blockDiagOp S) = blockDiagOp (fun i ↦ star (S i)) :=
  adjoint_blockDiagOp S

/-- On a homogeneous direct sum `PiLp 2 (fun _ : ι ↦ H)`, a diagonal `opMatrix` coincides with
`blockDiagOp`. -/
theorem opMatrix_diagonal_eq_blockDiagOp {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [DecidableEq ι] (D : ι → (H →L[ℂ] H)) :
    opMatrix (fun i j ↦ if i = j then D i else 0) = blockDiagOp D := by
  ext x i
  rw [opMatrix_apply, blockDiagOp_apply, Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    simp [hji.symm]
  · intro hi
    exact False.elim (hi (Finset.mem_univ i))

/-- A scalar diagonal matrix lifts via `scalarOpMatrix` to a coordinatewise scalar `blockDiagOp`. -/
theorem scalarOpMatrix_diagonal {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [DecidableEq ι] (d : ι → ℂ) :
    scalarOpMatrix (H := H) (Matrix.diagonal d) =
      blockDiagOp (fun i ↦ d i • (1 : H →L[ℂ] H)) := by
  ext x i
  simp [Matrix.diagonal_apply]

end BlockDiagOp

/-! ### Section 1.4: Special `n × n` Operator Matrices (Tridiagonal, Anti-Tridiagonal, Circulant) -/

section SpecialOperatorMatrices

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- General `n × n` tridiagonal operator matrix $\mathbb{S}_{\mathrm{tri}}$ retaining entries on
the superdiagonal (`i.1 + 1 = j.1`), main diagonal (`i = j`), and subdiagonal (`j.1 + 1 = i.1`). -/
noncomputable def genTridiagOp {n : ℕ} (S : Fin n → Fin n → (H →L[ℂ] H)) :
    PiLp 2 (fun _ : Fin n ↦ H) →L[ℂ] PiLp 2 (fun _ : Fin n ↦ H) :=
  opMatrix fun i j ↦ if i.1 + 1 = j.1 ∨ i = j ∨ j.1 + 1 = i.1 then S i j else 0

theorem genTridiagOp_def {n : ℕ} (S : Fin n → Fin n → (H →L[ℂ] H)) :
    genTridiagOp S =
      opMatrix fun i j ↦ if i.1 + 1 = j.1 ∨ i = j ∨ j.1 + 1 = i.1 then S i j else 0 :=
  rfl

@[simp, grind =]
theorem piLpEntry_genTridiagOp {n : ℕ} (S : Fin n → Fin n → (H →L[ℂ] H)) (i j : Fin n) :
    (genTridiagOp S).piLpEntry i j =
      if i.1 + 1 = j.1 ∨ i = j ∨ j.1 + 1 = i.1 then S i j else 0 := by
  rw [genTridiagOp_def, piLpEntry_opMatrix]

/-- Toeplitz `n × n` tridiagonal operator matrix with `T` on the main diagonal, `A` on the
superdiagonal (`i.1 + 1 = j.1`), `B` on the subdiagonal (`j.1 + 1 = i.1`), and `0` elsewhere. -/
noncomputable def tridiagOp (n : ℕ) (T A B : H →L[ℂ] H) :
    PiLp 2 (fun _ : Fin n ↦ H) →L[ℂ] PiLp 2 (fun _ : Fin n ↦ H) :=
  opMatrix fun i j : Fin n ↦
    if i = j then T else if i.1 + 1 = j.1 then A else if j.1 + 1 = i.1 then B else 0

theorem tridiagOp_def (n : ℕ) (T A B : H →L[ℂ] H) :
    tridiagOp n T A B = opMatrix fun i j : Fin n ↦
      if i = j then T else if i.1 + 1 = j.1 then A else if j.1 + 1 = i.1 then B else 0 :=
  rfl

@[simp, grind =]
theorem piLpEntry_tridiagOp (n : ℕ) (T A B : H →L[ℂ] H) (i j : Fin n) :
    (tridiagOp n T A B).piLpEntry i j =
      if i = j then T else if i.1 + 1 = j.1 then A else if j.1 + 1 = i.1 then B else 0 := by
  rw [tridiagOp_def, piLpEntry_opMatrix]

/-- Decomposition of `tridiagOp n T A B` into main-diagonal (`blockDiagOp`), superdiagonal, and
subdiagonal summands. -/
theorem tridiagOp_eq_add (n : ℕ) (T A B : H →L[ℂ] H) :
    tridiagOp n T A B =
      blockDiagOp (fun _ : Fin n ↦ T) +
        opMatrix (fun i j : Fin n ↦ (if i.1 + 1 = j.1 then (1 : ℂ) else 0) • A) +
        opMatrix (fun i j : Fin n ↦ (if j.1 + 1 = i.1 then (1 : ℂ) else 0) • B) := by
  rw [← opMatrix_diagonal_eq_blockDiagOp, ← opMatrix_add_fun, ← opMatrix_add_fun, tridiagOp_def]
  congr 1; ext i j
  by_cases hij : i = j
  · subst hij; simp
  · by_cases hsup : i.1 + 1 = j.1
    · have hsub : ¬ (j.1 + 1 = i.1) := by omega
      simp [hij, hsup, hsub]
    · by_cases hsub : j.1 + 1 = i.1
      · simp [hij, hsup, hsub]
      · simp [hij, hsup, hsub]

/-- Symmetric `n × n` Toeplitz tridiagonal operator matrix with `T` on the main diagonal and `S` on
both the superdiagonal and subdiagonal. -/
noncomputable def symTridiagOp (n : ℕ) (T S : H →L[ℂ] H) :
    PiLp 2 (fun _ : Fin n ↦ H) →L[ℂ] PiLp 2 (fun _ : Fin n ↦ H) :=
  tridiagOp n T S S

theorem symTridiagOp_def (n : ℕ) (T S : H →L[ℂ] H) :
    symTridiagOp n T S = tridiagOp n T S S :=
  rfl

@[simp, grind =]
theorem piLpEntry_symTridiagOp (n : ℕ) (T S : H →L[ℂ] H) (i j : Fin n) :
    (symTridiagOp n T S).piLpEntry i j =
      if i = j then T else if i.1 + 1 = j.1 ∨ j.1 + 1 = i.1 then S else 0 := by
  rw [symTridiagOp_def, piLpEntry_tridiagOp]
  split_ifs <;> tauto

/-- General `n × n` anti-tridiagonal operator matrix $\mathbb{S}_{\mathrm{atri}}$ retaining entries
on the main anti-diagonal (`i.1 + j.1 + 1 = n`) and the two adjacent anti-diagonals
(`i.1 + j.1 + 2 = n` and `i.1 + j.1 = n`). -/
noncomputable def genAntiTridiagOp {n : ℕ} (S : Fin n → Fin n → (H →L[ℂ] H)) :
    PiLp 2 (fun _ : Fin n ↦ H) →L[ℂ] PiLp 2 (fun _ : Fin n ↦ H) :=
  opMatrix fun i j ↦
    if i.1 + j.1 + 1 = n ∨ i.1 + j.1 + 2 = n ∨ i.1 + j.1 = n then S i j else 0

theorem genAntiTridiagOp_def {n : ℕ} (S : Fin n → Fin n → (H →L[ℂ] H)) :
    genAntiTridiagOp S = opMatrix fun i j ↦
      if i.1 + j.1 + 1 = n ∨ i.1 + j.1 + 2 = n ∨ i.1 + j.1 = n then S i j else 0 :=
  rfl

@[simp, grind =]
theorem piLpEntry_genAntiTridiagOp {n : ℕ} (S : Fin n → Fin n → (H →L[ℂ] H)) (i j : Fin n) :
    (genAntiTridiagOp S).piLpEntry i j =
      if i.1 + j.1 + 1 = n ∨ i.1 + j.1 + 2 = n ∨ i.1 + j.1 = n then S i j else 0 := by
  rw [genAntiTridiagOp_def, piLpEntry_opMatrix]

/-- Structured `n × n` anti-tridiagonal operator matrix with `T` on the main anti-diagonal
(`i.1 + j.1 + 1 = n`), `S` on the two adjacent anti-diagonals (`i.1 + j.1 + 2 = n` and
`i.1 + j.1 = n`), and `0` elsewhere. -/
noncomputable def antiTridiagOp (n : ℕ) (T S : H →L[ℂ] H) :
    PiLp 2 (fun _ : Fin n ↦ H) →L[ℂ] PiLp 2 (fun _ : Fin n ↦ H) :=
  opMatrix fun i j : Fin n ↦
    if i.1 + j.1 + 1 = n then T else if i.1 + j.1 + 2 = n ∨ i.1 + j.1 = n then S else 0

theorem antiTridiagOp_def (n : ℕ) (T S : H →L[ℂ] H) :
    antiTridiagOp n T S = opMatrix fun i j : Fin n ↦
      if i.1 + j.1 + 1 = n then T else if i.1 + j.1 + 2 = n ∨ i.1 + j.1 = n then S else 0 :=
  rfl

@[simp, grind =]
theorem piLpEntry_antiTridiagOp (n : ℕ) (T S : H →L[ℂ] H) (i j : Fin n) :
    (antiTridiagOp n T S).piLpEntry i j =
      if i.1 + j.1 + 1 = n then T else if i.1 + j.1 + 2 = n ∨ i.1 + j.1 = n then S else 0 := by
  rw [antiTridiagOp_def, piLpEntry_opMatrix]

/-- Decomposition of `antiTridiagOp n T S` into main-anti-diagonal and adjacent-anti-diagonal
scalar-tensor summands. -/
theorem antiTridiagOp_eq_add (n : ℕ) (T S : H →L[ℂ] H) :
    antiTridiagOp n T S =
      opMatrix (fun i j : Fin n ↦ (if i.1 + j.1 + 1 = n then (1 : ℂ) else 0) • T) +
        opMatrix (fun i j : Fin n ↦
          (if i.1 + j.1 + 2 = n ∨ i.1 + j.1 = n then (1 : ℂ) else 0) • S) := by
  rw [← opMatrix_add_fun, antiTridiagOp_def]
  congr 1; ext i j
  by_cases hmain : i.1 + j.1 + 1 = n
  · have hadj : ¬ (i.1 + j.1 + 2 = n ∨ i.1 + j.1 = n) := by omega
    simp [hmain, hadj]
  · by_cases hadj : i.1 + j.1 + 2 = n ∨ i.1 + j.1 = n
    · simp [hmain, hadj]
    · simp [hmain, hadj]

/-- Unified `ε`-twisted circulant `n × n` operator matrix with `(i, j)`-entry `S (j - i)` for
`i ≤ j` and `ε • S (j - i)` strictly below the main diagonal (`j < i`). -/
noncomputable def twistedCirculantOp {n : ℕ} (ε : ℂ) (S : Fin n → (H →L[ℂ] H)) :
    PiLp 2 (fun _ : Fin n ↦ H) →L[ℂ] PiLp 2 (fun _ : Fin n ↦ H) :=
  opMatrix fun i j : Fin n ↦ if i ≤ j then S (j - i) else ε • S (j - i)

theorem twistedCirculantOp_def {n : ℕ} (ε : ℂ) (S : Fin n → (H →L[ℂ] H)) :
    twistedCirculantOp ε S =
      opMatrix fun i j : Fin n ↦ if i ≤ j then S (j - i) else ε • S (j - i) :=
  rfl

@[simp, grind =]
theorem piLpEntry_twistedCirculantOp {n : ℕ} (ε : ℂ) (S : Fin n → (H →L[ℂ] H)) (i j : Fin n) :
    (twistedCirculantOp ε S).piLpEntry i j = if i ≤ j then S (j - i) else ε • S (j - i) := by
  rw [twistedCirculantOp_def, piLpEntry_opMatrix]

/-- Expansion of `twistedCirculantOp ε S` as a `Fin n`-indexed sum of scalar shift matrices
tensored with `S m`, ready for `scalarOpMatrix_conj_sum_smul`. -/
theorem twistedCirculantOp_eq_sum {n : ℕ} (ε : ℂ) (S : Fin n → (H →L[ℂ] H)) :
    twistedCirculantOp ε S =
      opMatrix (fun i j : Fin n ↦
        ∑ m : Fin n, (if j - i = m then (if i ≤ j then (1 : ℂ) else ε) else 0) • S m) := by
  rw [twistedCirculantOp_def]
  congr 1; ext i j
  rw [Finset.sum_eq_single (j - i)]
  · simp only [↓reduceIte]
    by_cases hij : i ≤ j <;> simp [hij]
  · intro m _ hm
    simp [hm.symm]
  · intro hmem
    exact False.elim (hmem (Finset.mem_univ _))

/-- Circulant `n × n` operator matrix $\mathbb{S}_{\mathrm{circ}} = \mathrm{circ}(S_0, \dots,
S_{n-1})$ with `(i, j)`-entry `S (j - i)`. -/
noncomputable def circulantOp {n : ℕ} (S : Fin n → (H →L[ℂ] H)) :
    PiLp 2 (fun _ : Fin n ↦ H) →L[ℂ] PiLp 2 (fun _ : Fin n ↦ H) :=
  opMatrix fun i j : Fin n ↦ S (j - i)

theorem circulantOp_def {n : ℕ} (S : Fin n → (H →L[ℂ] H)) :
    circulantOp S = opMatrix fun i j : Fin n ↦ S (j - i) :=
  rfl

@[simp, grind =]
theorem piLpEntry_circulantOp {n : ℕ} (S : Fin n → (H →L[ℂ] H)) (i j : Fin n) :
    (circulantOp S).piLpEntry i j = S (j - i) := by
  rw [circulantOp_def, piLpEntry_opMatrix]

@[simp, grind =]
theorem twistedCirculantOp_one {n : ℕ} (S : Fin n → (H →L[ℂ] H)) :
    twistedCirculantOp 1 S = circulantOp S := by
  rw [twistedCirculantOp_def, circulantOp_def]
  congr 1; ext i j
  split_ifs <;> simp

/-- Skew-circulant `n × n` operator matrix $\mathbb{S}_{\mathrm{scirc}}$, obtained from
`circulantOp S` by negating all entries strictly below the main diagonal (`ε = -1`). -/
noncomputable def skewCirculantOp {n : ℕ} (S : Fin n → (H →L[ℂ] H)) :
    PiLp 2 (fun _ : Fin n ↦ H) →L[ℂ] PiLp 2 (fun _ : Fin n ↦ H) :=
  twistedCirculantOp (-1) S

theorem skewCirculantOp_def {n : ℕ} (S : Fin n → (H →L[ℂ] H)) :
    skewCirculantOp S = twistedCirculantOp (-1) S :=
  rfl

@[simp, grind =]
theorem piLpEntry_skewCirculantOp {n : ℕ} (S : Fin n → (H →L[ℂ] H)) (i j : Fin n) :
    (skewCirculantOp S).piLpEntry i j = if i ≤ j then S (j - i) else -S (j - i) := by
  simp [skewCirculantOp_def]

/-- Imaginary circulant `n × n` operator matrix $\mathbb{S}_{\mathrm{circ}_i}$, obtained from
`circulantOp S` by multiplying all entries strictly below the main diagonal by `Complex.I`. -/
noncomputable def imagCirculantOp {n : ℕ} (S : Fin n → (H →L[ℂ] H)) :
    PiLp 2 (fun _ : Fin n ↦ H) →L[ℂ] PiLp 2 (fun _ : Fin n ↦ H) :=
  twistedCirculantOp Complex.I S

theorem imagCirculantOp_def {n : ℕ} (S : Fin n → (H →L[ℂ] H)) :
    imagCirculantOp S = twistedCirculantOp Complex.I S :=
  rfl

@[simp, grind =]
theorem piLpEntry_imagCirculantOp {n : ℕ} (S : Fin n → (H →L[ℂ] H)) (i j : Fin n) :
    (imagCirculantOp S).piLpEntry i j = if i ≤ j then S (j - i) else Complex.I • S (j - i) := by
  simp [imagCirculantOp_def]

/-- Imaginary skew-circulant `n × n` operator matrix $\mathbb{S}_{\mathrm{scirc}_i}$, obtained from
`circulantOp S` by multiplying all entries strictly below the main diagonal by `-Complex.I`. -/
noncomputable def imagSkewCirculantOp {n : ℕ} (S : Fin n → (H →L[ℂ] H)) :
    PiLp 2 (fun _ : Fin n ↦ H) →L[ℂ] PiLp 2 (fun _ : Fin n ↦ H) :=
  twistedCirculantOp (-Complex.I) S

theorem imagSkewCirculantOp_def {n : ℕ} (S : Fin n → (H →L[ℂ] H)) :
    imagSkewCirculantOp S = twistedCirculantOp (-Complex.I) S :=
  rfl

@[simp, grind =]
theorem piLpEntry_imagSkewCirculantOp {n : ℕ} (S : Fin n → (H →L[ℂ] H)) (i j : Fin n) :
    (imagSkewCirculantOp S).piLpEntry i j =
      if i ≤ j then S (j - i) else (-Complex.I) • S (j - i) := by
  simp [imagSkewCirculantOp_def]

end SpecialOperatorMatrices

/-! ### Section 1.5: Isometric Bridge Between `Fin 2` Operator Matrices and `blockOp` -/

section FinTwoBridge

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

variable (H) in
/-- Canonical linear isometric equivalence `x ↦ (x 0, x 1)` between `PiLp 2 (fun _ : Fin 2 ↦ H)`
and `WithLp 2 (H × H)`. -/
noncomputable def piLpFinTwoEquiv :
    PiLp 2 (fun _ : Fin 2 ↦ H) ≃ₗᵢ[ℂ] WithLp 2 (H × H) where
  toFun x := WithLp.toLp 2 (x 0, x 1)
  invFun y := WithLp.toLp 2 ![y.fst, y.snd]
  map_add' x y := WithLp.ofLp_injective 2 <| Prod.ext rfl rfl
  map_smul' c x := WithLp.ofLp_injective 2 <| Prod.ext rfl rfl
  left_inv x := by
    ext i
    fin_cases i <;> rfl
  right_inv y := WithLp.ofLp_injective 2 <| Prod.ext rfl rfl
  norm_map' x := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [WithLp.prod_norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
    rfl

@[simp, grind =]
theorem piLpFinTwoEquiv_apply (x : PiLp 2 (fun _ : Fin 2 ↦ H)) :
    piLpFinTwoEquiv H x = WithLp.toLp 2 (x 0, x 1) :=
  rfl

@[simp, grind =]
theorem piLpFinTwoEquiv_symm_apply (y : WithLp 2 (H × H)) :
    (piLpFinTwoEquiv H).symm y = WithLp.toLp 2 ![y.fst, y.snd] :=
  rfl

/-- Conjugating a `2 × 2` `opMatrix` by `piLpFinTwoEquiv H` yields `ContinuousLinearMap.blockOp`
of its four entries. -/
theorem piLpFinTwoEquiv_conj_opMatrix (S : Fin 2 → Fin 2 → (H →L[ℂ] H)) :
    ((piLpFinTwoEquiv H : PiLp 2 (fun _ : Fin 2 ↦ H) →L[ℂ] WithLp 2 (H × H)) ∘L
        opMatrix S ∘L
        ((piLpFinTwoEquiv H).symm : WithLp 2 (H × H) →L[ℂ] PiLp 2 (fun _ : Fin 2 ↦ H))) =
      ContinuousLinearMap.blockOp (S 0 0) (S 0 1) (S 1 0) (S 1 1) := by
  ext y
  refine WithLp.ofLp_injective 2 <| Prod.ext ?_ ?_ <;>
    simp [Fin.sum_univ_two]

/-- Conjugating `blockDiagOp D` on `Fin 2` by `piLpFinTwoEquiv H` yields a diagonal `blockOp`. -/
theorem piLpFinTwoEquiv_conj_blockDiagOp (D : Fin 2 → (H →L[ℂ] H)) :
    ((piLpFinTwoEquiv H : PiLp 2 (fun _ : Fin 2 ↦ H) →L[ℂ] WithLp 2 (H × H)) ∘L
        blockDiagOp D ∘L
        ((piLpFinTwoEquiv H).symm : WithLp 2 (H × H) →L[ℂ] PiLp 2 (fun _ : Fin 2 ↦ H))) =
      ContinuousLinearMap.blockOp (D 0) 0 0 (D 1) := by
  rw [← opMatrix_diagonal_eq_blockDiagOp, piLpFinTwoEquiv_conj_opMatrix]
  simp

theorem piLpFinTwoEquiv_conj_tridiagOp (T A B : H →L[ℂ] H) :
    ((piLpFinTwoEquiv H : PiLp 2 (fun _ : Fin 2 ↦ H) →L[ℂ] WithLp 2 (H × H)) ∘L
        tridiagOp 2 T A B ∘L
        ((piLpFinTwoEquiv H).symm : WithLp 2 (H × H) →L[ℂ] PiLp 2 (fun _ : Fin 2 ↦ H))) =
      ContinuousLinearMap.blockOp T A B T := by
  rw [tridiagOp_def, piLpFinTwoEquiv_conj_opMatrix]
  rfl

theorem piLpFinTwoEquiv_conj_symTridiagOp (T S : H →L[ℂ] H) :
    ((piLpFinTwoEquiv H : PiLp 2 (fun _ : Fin 2 ↦ H) →L[ℂ] WithLp 2 (H × H)) ∘L
        symTridiagOp 2 T S ∘L
        ((piLpFinTwoEquiv H).symm : WithLp 2 (H × H) →L[ℂ] PiLp 2 (fun _ : Fin 2 ↦ H))) =
      ContinuousLinearMap.blockOp T S S T :=
  piLpFinTwoEquiv_conj_tridiagOp T S S

theorem piLpFinTwoEquiv_conj_antiTridiagOp (T S : H →L[ℂ] H) :
    ((piLpFinTwoEquiv H : PiLp 2 (fun _ : Fin 2 ↦ H) →L[ℂ] WithLp 2 (H × H)) ∘L
        antiTridiagOp 2 T S ∘L
        ((piLpFinTwoEquiv H).symm : WithLp 2 (H × H) →L[ℂ] PiLp 2 (fun _ : Fin 2 ↦ H))) =
      ContinuousLinearMap.blockOp S T T S := by
  rw [antiTridiagOp_def, piLpFinTwoEquiv_conj_opMatrix]
  rfl

theorem piLpFinTwoEquiv_conj_twistedCirculantOp (ε : ℂ) (S₁ S₂ : H →L[ℂ] H) :
    ((piLpFinTwoEquiv H : PiLp 2 (fun _ : Fin 2 ↦ H) →L[ℂ] WithLp 2 (H × H)) ∘L
        twistedCirculantOp ε ![S₁, S₂] ∘L
        ((piLpFinTwoEquiv H).symm : WithLp 2 (H × H) →L[ℂ] PiLp 2 (fun _ : Fin 2 ↦ H))) =
      ContinuousLinearMap.blockOp S₁ S₂ (ε • S₂) S₁ := by
  rw [twistedCirculantOp_def, piLpFinTwoEquiv_conj_opMatrix]
  simp [show ¬ ((1 : Fin 2) ≤ 0) by decide, show ((0 : Fin 2) - 1) = 1 by decide]

theorem piLpFinTwoEquiv_conj_circulantOp (T S : H →L[ℂ] H) :
    ((piLpFinTwoEquiv H : PiLp 2 (fun _ : Fin 2 ↦ H) →L[ℂ] WithLp 2 (H × H)) ∘L
        circulantOp ![T, S] ∘L
        ((piLpFinTwoEquiv H).symm : WithLp 2 (H × H) →L[ℂ] PiLp 2 (fun _ : Fin 2 ↦ H))) =
      ContinuousLinearMap.blockOp T S S T := by
  simpa using piLpFinTwoEquiv_conj_twistedCirculantOp 1 T S

theorem piLpFinTwoEquiv_conj_skewCirculantOp (T S : H →L[ℂ] H) :
    ((piLpFinTwoEquiv H : PiLp 2 (fun _ : Fin 2 ↦ H) →L[ℂ] WithLp 2 (H × H)) ∘L
        skewCirculantOp ![T, S] ∘L
        ((piLpFinTwoEquiv H).symm : WithLp 2 (H × H) →L[ℂ] PiLp 2 (fun _ : Fin 2 ↦ H))) =
      ContinuousLinearMap.blockOp T S (-S) T := by
  simpa [skewCirculantOp_def] using piLpFinTwoEquiv_conj_twistedCirculantOp (-1) T S

theorem piLpFinTwoEquiv_conj_imagCirculantOp (S₁ S₂ : H →L[ℂ] H) :
    ((piLpFinTwoEquiv H : PiLp 2 (fun _ : Fin 2 ↦ H) →L[ℂ] WithLp 2 (H × H)) ∘L
        imagCirculantOp ![S₁, S₂] ∘L
        ((piLpFinTwoEquiv H).symm : WithLp 2 (H × H) →L[ℂ] PiLp 2 (fun _ : Fin 2 ↦ H))) =
      ContinuousLinearMap.blockOp S₁ S₂ (Complex.I • S₂) S₁ :=
  piLpFinTwoEquiv_conj_twistedCirculantOp Complex.I S₁ S₂

theorem piLpFinTwoEquiv_conj_imagSkewCirculantOp (S₁ S₂ : H →L[ℂ] H) :
    ((piLpFinTwoEquiv H : PiLp 2 (fun _ : Fin 2 ↦ H) →L[ℂ] WithLp 2 (H × H)) ∘L
        imagSkewCirculantOp ![S₁, S₂] ∘L
        ((piLpFinTwoEquiv H).symm : WithLp 2 (H × H) →L[ℂ] PiLp 2 (fun _ : Fin 2 ↦ H))) =
      ContinuousLinearMap.blockOp S₁ S₂ ((-Complex.I) • S₂) S₁ :=
  piLpFinTwoEquiv_conj_twistedCirculantOp (-Complex.I) S₁ S₂

end FinTwoBridge

/-! ### Section 1.6: Positive Operators, Classical Numerical Radius, and `q`-Numerical Radius -/

section QNumericalRangeAndRadius

section Seminormed

variable {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- The *`q`-numerical range* $W_q(S)$ of `S : E →L[ℂ] E`, consisting of all inner products
`⟪y, S x⟫_ℂ` (matching the paper's $\langle S x, y \rangle$, linear in the first slot) over unit
vectors `x, y : E` with `⟪y, x⟫_ℂ = q` ($\langle x, y \rangle = q$). -/
def qNumericalRange (q : ℂ) (S : E →L[ℂ] E) : Set ℂ :=
  {z | ∃ x y : E, ‖x‖ = 1 ∧ ‖y‖ = 1 ∧ ⟪y, x⟫_ℂ = q ∧ ⟪y, S x⟫_ℂ = z}

theorem qNumericalRange_def (q : ℂ) (S : E →L[ℂ] E) :
    qNumericalRange q S =
      {z | ∃ x y : E, ‖x‖ = 1 ∧ ‖y‖ = 1 ∧ ⟪y, x⟫_ℂ = q ∧ ⟪y, S x⟫_ℂ = z} :=
  rfl

@[simp, grind =]
theorem mem_qNumericalRange_iff {q : ℂ} {S : E →L[ℂ] E} {z : ℂ} :
    z ∈ qNumericalRange q S ↔
      ∃ x y : E, ‖x‖ = 1 ∧ ‖y‖ = 1 ∧ ⟪y, x⟫_ℂ = q ∧ ⟪y, S x⟫_ℂ = z :=
  Iff.rfl

theorem inner_mem_qNumericalRange {q : ℂ} (S : E →L[ℂ] E) {x y : E}
    (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hxy : ⟪y, x⟫_ℂ = q) :
    ⟪y, S x⟫_ℂ ∈ qNumericalRange q S :=
  ⟨x, y, hx, hy, hxy, rfl⟩

/-- The *`q`-numerical radius* $w_q(S) = \sup \{|z| : z \in W_q(S)\}$ of `S : E →L[ℂ] E`. -/
noncomputable def qNumericalRadius (q : ℂ) (S : E →L[ℂ] E) : ℝ :=
  sSup (norm '' qNumericalRange q S)

theorem qNumericalRadius_def (q : ℂ) (S : E →L[ℂ] E) :
    qNumericalRadius q S = sSup (norm '' qNumericalRange q S) :=
  rfl

/-- Every element of `qNumericalRange q S` has modulus at most `‖S‖`. -/
theorem norm_le_opNorm_of_mem_qNumericalRange {q : ℂ} {S : E →L[ℂ] E} {z : ℂ}
    (hz : z ∈ qNumericalRange q S) : ‖z‖ ≤ ‖S‖ := by
  obtain ⟨x, y, hx, hy, -, rfl⟩ := hz
  calc ‖⟪y, S x⟫_ℂ‖ ≤ ‖y‖ * ‖S x‖ := norm_inner_le_norm y (S x)
    _ ≤ 1 * (‖S‖ * 1) := by
        rw [hy]
        exact mul_le_mul_of_nonneg_left
          ((S.le_opNorm x).trans (by rw [hx])) zero_le_one
    _ = ‖S‖ := by ring

/-- The set of norms of elements in `qNumericalRange q S` is bounded above by `‖S‖`. -/
theorem bddAbove_norm_image_qNumericalRange (q : ℂ) (S : E →L[ℂ] E) :
    BddAbove (norm '' qNumericalRange q S) :=
  ⟨‖S‖, by rintro _ ⟨z, hz, rfl⟩; exact norm_le_opNorm_of_mem_qNumericalRange hz⟩

/-- Every element of `qNumericalRange q S` has norm bounded above by `qNumericalRadius q S`. -/
theorem norm_le_qNumericalRadius_of_mem {q : ℂ} {S : E →L[ℂ] E} {z : ℂ}
    (hz : z ∈ qNumericalRange q S) : ‖z‖ ≤ qNumericalRadius q S :=
  le_csSup (bddAbove_norm_image_qNumericalRange q S) ⟨z, hz, rfl⟩

theorem norm_inner_le_qNumericalRadius {q : ℂ} (S : E →L[ℂ] E) {x y : E}
    (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hxy : ⟪y, x⟫_ℂ = q) :
    ‖⟪y, S x⟫_ℂ‖ ≤ qNumericalRadius q S :=
  norm_le_qNumericalRadius_of_mem (inner_mem_qNumericalRange S hx hy hxy)

/-- The `q`-numerical radius is always nonnegative. -/
theorem qNumericalRadius_nonneg (q : ℂ) (S : E →L[ℂ] E) : 0 ≤ qNumericalRadius q S :=
  Real.sSup_nonneg (by rintro _ ⟨z, -, rfl⟩; exact norm_nonneg z)

/-- The `q`-numerical radius is bounded above by the operator norm `‖S‖`. -/
theorem qNumericalRadius_le_opNorm (q : ℂ) (S : E →L[ℂ] E) : qNumericalRadius q S ≤ ‖S‖ :=
  Real.sSup_le (by rintro _ ⟨z, hz, rfl⟩; exact norm_le_opNorm_of_mem_qNumericalRange hz)
    (ContinuousLinearMap.opNorm_nonneg S)

/-- Characterization of upper bounds `qNumericalRadius q S ≤ c` for `0 ≤ c`. -/
theorem qNumericalRadius_le_iff {q : ℂ} {S : E →L[ℂ] E} {c : ℝ} (hc : 0 ≤ c) :
    qNumericalRadius q S ≤ c ↔
      ∀ x y : E, ‖x‖ = 1 → ‖y‖ = 1 → ⟪y, x⟫_ℂ = q → ‖⟪y, S x⟫_ℂ‖ ≤ c := by
  refine ⟨fun h x y hx hy hxy ↦ (norm_inner_le_qNumericalRadius S hx hy hxy).trans h,
    fun h ↦ Real.sSup_le ?_ hc⟩
  rintro _ ⟨z, ⟨x, y, hx, hy, hxy, rfl⟩, rfl⟩
  exact h x y hx hy hxy

/-- By Cauchy–Schwarz, `qNumericalRange q S` is empty whenever `1 < ‖q‖`. -/
theorem qNumericalRange_eq_empty_of_one_lt_norm {q : ℂ} (hq : 1 < ‖q‖) (S : E →L[ℂ] E) :
    qNumericalRange q S = ∅ := by
  ext z
  simp only [mem_qNumericalRange_iff, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
  intro x y hx hy hxy _
  have hcs : ‖q‖ ≤ 1 := by
    calc ‖q‖ = ‖⟪y, x⟫_ℂ‖ := by rw [hxy]
      _ ≤ ‖y‖ * ‖x‖ := norm_inner_le_norm y x
      _ = 1 := by rw [hx, hy, mul_one]
  linarith

/-- Whenever `1 < ‖q‖`, `qNumericalRadius q S = 0`. -/
theorem qNumericalRadius_of_one_lt_norm {q : ℂ} (hq : 1 < ‖q‖) (S : E →L[ℂ] E) :
    qNumericalRadius q S = 0 := by
  rw [qNumericalRadius_def, qNumericalRange_eq_empty_of_one_lt_norm hq, Set.image_empty,
    Real.sSup_empty]

/-- When `qNumericalRange q (0 : E →L[ℂ] E)` is nonempty, it equals `{0}`. -/
theorem qNumericalRange_zero {q : ℂ}
    (hne : (qNumericalRange q (0 : E →L[ℂ] E)).Nonempty) :
    qNumericalRange q (0 : E →L[ℂ] E) = {0} :=
  Set.eq_singleton_iff_nonempty_unique_mem.mpr ⟨hne, by
    rintro z ⟨x, y, -, -, -, rfl⟩
    simp⟩

/-- The zero operator unconditionally has `q`-numerical radius `0`. -/
@[simp, grind =]
theorem qNumericalRadius_zero (q : ℂ) : qNumericalRadius q (0 : E →L[ℂ] E) = 0 :=
  le_antisymm ((qNumericalRadius_le_opNorm q 0).trans (by simp)) (qNumericalRadius_nonneg q 0)

/-- When `qNumericalRange q (1 : E →L[ℂ] E)` is nonempty, it equals `{q}`. -/
theorem qNumericalRange_one_op_of_nonempty {q : ℂ}
    (hne : (qNumericalRange q (1 : E →L[ℂ] E)).Nonempty) :
    qNumericalRange q (1 : E →L[ℂ] E) = {q} :=
  Set.eq_singleton_iff_nonempty_unique_mem.mpr ⟨hne, by
    rintro z ⟨x, y, -, -, hxy, rfl⟩
    simpa using hxy⟩

end Seminormed

section IsometricInvariance

variable {E F : Type*}
  [SeminormedAddCommGroup E] [InnerProductSpace ℂ E]
  [SeminormedAddCommGroup F] [InnerProductSpace ℂ F]

/-- Conjugating `S : E →L[ℂ] E` by a linear isometric equivalence `U : E ≃ₗᵢ[ℂ] F` preserves
`qNumericalRange`. -/
@[simp, grind =]
theorem qNumericalRange_toContinuousLinearEquiv_conj (q : ℂ) (U : E ≃ₗᵢ[ℂ] F) (S : E →L[ℂ] E) :
    qNumericalRange q
        ((U.toContinuousLinearEquiv : E →L[ℂ] F) ∘L S ∘L
          (U.toContinuousLinearEquiv.symm : F →L[ℂ] E)) =
      qNumericalRange q S := by
  ext z
  simp only [mem_qNumericalRange_iff, ContinuousLinearMap.comp_apply,
    ← LinearIsometryEquiv.toContinuousLinearEquiv_symm, LinearIsometryEquiv.coe_coe'']
  refine ⟨fun ⟨x, y, hx, hy, hxy, hz⟩ ↦ ⟨U.symm x, U.symm y,
      (U.symm.norm_map x).trans hx, (U.symm.norm_map y).trans hy,
      by rw [U.symm.inner_map_map, hxy],
      by rw [← hz, ← U.inner_map_map, U.apply_symm_apply]⟩,
    fun ⟨x, y, hx, hy, hxy, hz⟩ ↦ ⟨U x, U y,
      (U.norm_map x).trans hx, (U.norm_map y).trans hy,
      by rw [U.inner_map_map, hxy],
      by rw [← hz, U.symm_apply_apply, U.inner_map_map]⟩⟩

/-- Conjugating `S : E →L[ℂ] E` by `U : E ≃ₗᵢ[ℂ] F` preserves `qNumericalRange`. -/
theorem qNumericalRange_linearIsometryEquiv_conj (q : ℂ) (U : E ≃ₗᵢ[ℂ] F) (S : E →L[ℂ] E) :
    qNumericalRange q ((U : E →L[ℂ] F) ∘L S ∘L (U.symm : F →L[ℂ] E)) = qNumericalRange q S := by
  simp

/-- Conjugating `S : E →L[ℂ] E` by a linear isometric equivalence `U : E ≃ₗᵢ[ℂ] F` preserves
`qNumericalRadius`. -/
@[simp, grind =]
theorem qNumericalRadius_toContinuousLinearEquiv_conj (q : ℂ) (U : E ≃ₗᵢ[ℂ] F) (S : E →L[ℂ] E) :
    qNumericalRadius q
        ((U.toContinuousLinearEquiv : E →L[ℂ] F) ∘L S ∘L
          (U.toContinuousLinearEquiv.symm : F →L[ℂ] E)) =
      qNumericalRadius q S := by
  rw [qNumericalRadius_def, qNumericalRange_toContinuousLinearEquiv_conj, ← qNumericalRadius_def]

/-- Conjugating `S : E →L[ℂ] E` by `U : E ≃ₗᵢ[ℂ] F` preserves `qNumericalRadius`. -/
theorem qNumericalRadius_linearIsometryEquiv_conj (q : ℂ) (U : E ≃ₗᵢ[ℂ] F) (S : E →L[ℂ] E) :
    qNumericalRadius q ((U : E →L[ℂ] F) ∘L S ∘L (U.symm : F →L[ℂ] E)) = qNumericalRadius q S := by
  simp

end IsometricInvariance

section NormedBridges

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- Cauchy–Schwarz equality rigidity on the unit sphere: if `‖x‖ = 1`, `‖y‖ = 1`, `‖q‖ = 1`, and
`⟪y, x⟫_ℂ = q`, then `y = star q • x`. -/
theorem eq_smul_of_norm_eq_one_of_inner_eq {x y : E} {q : ℂ}
    (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hq : ‖q‖ = 1) (hxy : ⟪y, x⟫_ℂ = q) :
    y = star q • x := by
  have hsq : ‖y - star q • x‖ ^ 2 = 0 := by
    apply Complex.ofReal_injective
    rw [Complex.ofReal_zero]
    have hnorm : ((‖y - star q • x‖ ^ 2 : ℝ) : ℂ) = ⟪y - star q • x, y - star q • x⟫_ℂ := by
      simp [inner_self_eq_norm_sq_to_K]
    have hxy' : ⟪x, y⟫_ℂ = star q := by
      rw [← inner_conj_symm, hxy]; rfl
    have hqq : star q * q = 1 := by
      rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, hq, one_pow,
        Complex.ofReal_one]
    rw [hnorm, inner_sub_left, inner_sub_right, inner_sub_right,
      inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
      inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K, hx, hy, hxy, hxy']
    simp only [RCLike.ofReal_one, one_pow, mul_one, ← Complex.star_def, star_star, hqq]
    ring
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq))

/-- When `‖q‖ = 1`, `qNumericalRange q S` is the rotation `(q * ·) '' S.numericalRange`. -/
theorem qNumericalRange_of_norm_eq_one {q : ℂ} (hq : ‖q‖ = 1) (S : E →L[ℂ] E) :
    qNumericalRange q S = (q * ·) '' S.numericalRange := by
  ext z
  simp only [mem_qNumericalRange_iff, ContinuousLinearMap.mem_numericalRange_iff, Set.mem_image]
  refine ⟨fun ⟨x, y, hx, hy, hxy, hz⟩ ↦ ?_, fun ⟨w, ⟨x, hx, hw⟩, hz⟩ ↦ ?_⟩
  · have hyx := eq_smul_of_norm_eq_one_of_inner_eq hx hy hq hxy
    refine ⟨⟪x, S x⟫_ℂ, ⟨x, hx, rfl⟩, ?_⟩
    rw [← hz, hyx, inner_smul_left, Complex.star_def, RingHomCompTriple.comp_apply,
      RingHom.id_apply]
  · refine ⟨x, star q • x, hx, ?_, ?_, ?_⟩
    · rw [norm_smul, norm_star, hq, one_mul, hx]
    · rw [inner_smul_left, inner_self_eq_norm_sq_to_K, hx, RCLike.ofReal_one, one_pow, mul_one,
        Complex.star_def, RingHomCompTriple.comp_apply, RingHom.id_apply]
    · rw [inner_smul_left, Complex.star_def, RingHomCompTriple.comp_apply, RingHom.id_apply,
        hw, hz]

/-- At `q = 1`, `qNumericalRange 1 S` coincides with the classical numerical range
`S.numericalRange`. -/
@[simp, grind =]
theorem qNumericalRange_one (S : E →L[ℂ] E) :
    qNumericalRange 1 S = S.numericalRange := by
  simpa using qNumericalRange_of_norm_eq_one norm_one S

/-- Whenever `‖q‖ = 1`, `qNumericalRadius q S` coincides with the classical numerical radius
`S.numericalRadius`. -/
theorem qNumericalRadius_of_norm_eq_one {q : ℂ} (hq : ‖q‖ = 1) (S : E →L[ℂ] E) :
    qNumericalRadius q S = S.numericalRadius := by
  rw [qNumericalRadius_def, qNumericalRange_of_norm_eq_one hq]
  have himg : norm '' ((q * ·) '' S.numericalRange) = norm '' S.numericalRange := by
    ext r
    simp [hq]
  rw [himg, ← ContinuousLinearMap.numericalRadius_def]

/-- At `q = 1`, `qNumericalRadius 1 S` coincides with `S.numericalRadius`. -/
@[simp, grind =]
theorem qNumericalRadius_one (S : E →L[ℂ] E) :
    qNumericalRadius 1 S = S.numericalRadius :=
  qNumericalRadius_of_norm_eq_one norm_one S

/-- Two-sided norm equivalence $\frac{1}{2}\|S\| \le w(S) \le \|S\|$ for the classical numerical
radius on a complex normed inner product space. -/
theorem half_opNorm_le_numericalRadius_and_le_opNorm (S : E →L[ℂ] E) :
    ‖S‖ / 2 ≤ S.numericalRadius ∧ S.numericalRadius ≤ ‖S‖ :=
  ⟨S.half_opNorm_le_numericalRadius, S.numericalRadius_le_opNorm⟩

/-- Every square-zero bounded operator `S` on a complex Hilbert space attains the lower bound
`S.numericalRadius = ‖S‖ / 2`. -/
theorem numericalRadius_eq_half_opNorm_of_sq_eq_zero [CompleteSpace E] {S : E →L[ℂ] E}
    (hS : S ^ 2 = 0) : S.numericalRadius = ‖S‖ / 2 := by
  refine le_antisymm ?_ S.half_opNorm_le_numericalRadius
  rw [ContinuousLinearMap.numericalRadius_le_iff (div_nonneg S.opNorm_nonneg zero_le_two)]
  intro x hx
  let K : Submodule ℂ E := LinearMap.ker S.toLinearMap
  have hK_cl : IsClosed (K : Set E) := S.isClosed_ker
  have : CompleteSpace K := hK_cl.completeSpace_coe
  let u : E := K.starProjection x
  let v : E := x - u
  have hu : u ∈ K := K.starProjection_apply_mem x
  have hv : v ∈ Kᗮ := K.sub_starProjection_mem_orthogonal x
  have hSu : S u = 0 := hu
  have hSx_eq : S x = S v := by
    rw [show x = u + v by simp [v], map_add, hSu, zero_add]
  have hSv_ker : S v ∈ K := by
    change S (S v) = 0
    rw [← hSx_eq]
    exact DFunLike.congr_fun (by simpa [sq] using hS) x
  have hv_inner : ⟪v, S v⟫_ℂ = 0 := by
    rw [← inner_conj_symm, hv (S v) hSv_ker, map_zero]
  have huv_orth : ⟪u, v⟫_ℂ = 0 := hv u hu
  have hpyth : ‖u‖ ^ 2 + ‖v‖ ^ 2 = 1 := by
    have h1 := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero u v huv_orth
    rw [show u + v = x by simp [v], hx, mul_one] at h1
    linarith [sq ‖u‖, sq ‖v‖]
  rw [hSx_eq, show x = u + v by simp [v], inner_add_left, hv_inner, add_zero]
  calc ‖⟪u, S v⟫_ℂ‖ ≤ ‖u‖ * ‖S v‖ := norm_inner_le_norm u (S v)
    _ ≤ ‖u‖ * (‖S‖ * ‖v‖) :=
        mul_le_mul_of_nonneg_left (S.le_opNorm v) (norm_nonneg u)
    _ = (‖u‖ * ‖v‖) * ‖S‖ := by ring
    _ ≤ ((‖u‖ ^ 2 + ‖v‖ ^ 2) / 2) * ‖S‖ := by
        refine mul_le_mul_of_nonneg_right ?_ S.opNorm_nonneg
        nlinarith [sq_nonneg (‖u‖ - ‖v‖)]
    _ = ‖S‖ / 2 := by rw [hpyth]; ring

/-- Every normal bounded operator `S` on a complex Hilbert space attains the upper bound
`S.numericalRadius = ‖S‖`. -/
theorem numericalRadius_eq_opNorm_of_isStarNormal [CompleteSpace E] (S : E →L[ℂ] E)
    [hS : IsStarNormal S] : S.numericalRadius = ‖S‖ :=
  (S.isNormaloid_iff_numericalRadius_eq_norm).mp
    (hS.isQuasinormal.isHyponormal.isParanormal.isKParanormal le_rfl).isNormaloid

/-- Berger's numerical radius power inequality `(S ^ n).numericalRadius ≤ S.numericalRadius ^ n`
for every `n : ℕ`. -/
theorem numericalRadius_pow_le_pow (S : E →L[ℂ] E) (n : ℕ) :
    (S ^ n).numericalRadius ≤ S.numericalRadius ^ n :=
  S.numericalRadius_pow_le n

/-- Complex inner-product characterization of positive operators: `S.IsPositive` holds if and only
if `⟪x, S x⟫_ℂ` is real and nonnegative for every `x : E`. -/
theorem isPositive_iff_im_eq_zero_and_re_nonneg (S : E →L[ℂ] E) :
    S.IsPositive ↔ ∀ x : E, (⟪x, S x⟫_ℂ).im = 0 ∧ 0 ≤ (⟪x, S x⟫_ℂ).re := by
  rw [S.isPositive_iff_complex]
  refine forall_congr' fun x ↦ ?_
  have hre : RCLike.re ⟪S x, x⟫_ℂ = (⟪x, S x⟫_ℂ).re := by
    rw [inner_re_symm, RCLike.re_to_complex]
  have him : (⟪S x, x⟫_ℂ).im = -(⟪x, S x⟫_ℂ).im := by
    conv_lhs => rw [← inner_conj_symm (S x) x]
    exact Complex.conj_im _
  rw [hre]
  refine and_congr_left fun _ ↦ ?_
  constructor
  · intro h
    have h1 : (⟪S x, x⟫_ℂ).im = 0 := by
      simpa using (congrArg Complex.im h).symm
    linarith
  · intro h0
    exact Complex.ext (by rw [Complex.ofReal_re, ← hre, RCLike.re_to_complex]) (by simp [him, h0])

end NormedBridges

end QNumericalRangeAndRadius

end Papers.arxiv_2501_06995
