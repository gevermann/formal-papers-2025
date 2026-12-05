module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: R. T. Cavalcanti, J. M. Hoff da Silva, "A
   unified approach to spinor duals via Clifford algebras and $G_Ω$ groups", arXiv:2512.00238
   (v1), https://arxiv.org/abs/2512.00238v1. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.CliffordAlgebra.Basic
public import Mathlib.RingTheory.TensorProduct.Basic
public import TauCeti.LinearAlgebra.CliffordAlgebra.RealForm.Basic
public import TauCeti.LinearAlgebra.Matrix.Pauli
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.RingTheory.Flat.Basic

/-!
# Weyl Dirac Matrices and the Complexified Clifford Isomorphism

Formalization of Equation (2) and the complexified algebra isomorphism
`ℂ ⊗[ℝ] Cl(1,3) ≃ₐ[ℂ] M_4(ℂ)` of Section 2 of Cavalcanti and
Hoff da Silva (`arXiv:2512.00238v1`).

## Main declarations

* `Papers.arxiv_2512_00238.matTwo` and `Papers.arxiv_2512_00238.blockFour`: `2 × 2` and
  `2 × 2`-block `4 × 4` matrix constructors with complete `@[simp]` coordinate APIs.
* `Papers.arxiv_2512_00238.pauliOne`, `pauliTwo`, `pauliThree`, `pauliSigma`,
  `pauliBarSigma`: the Pauli matrices and four-vectors `σ^μ = (I, σ⃗)`, `σ̄^μ = (I, -σ⃗)`.
* `Papers.arxiv_2512_00238.weylGamma` and `Papers.arxiv_2512_00238.weylGammaFive`: the
  chiral (Weyl) Dirac matrices `γ^μ` (`μ = 0, 1, 2, 3`) and `γ_5` in `M_4(ℂ)` (Equation (2)).
* `Papers.arxiv_2512_00238.weylGamma_anticomm`: Clifford relations
  `γ^μ γ^ν + γ^ν γ^μ = 2 η^{μν} I_4`.
* `Papers.arxiv_2512_00238.weylGamma_ordered_prod_eq_I_smul_weylGammaFive`:
  `γ^0 γ^1 γ^2 γ^3 = i γ_5`.
* `Papers.arxiv_2512_00238.weylCliffordRealHom` and
  `Papers.arxiv_2512_00238.weylCliffordRealHom_injective`: injective real Clifford
  representation `Cl(1,3) →ₐ[ℝ] M_4(ℂ)`.
* `Papers.arxiv_2512_00238.complexCliffordOneThreeEquivMatrixFour`: the complexified Dirac
  algebra isomorphism `ℂ ⊗[ℝ] Cl(1,3) ≃ₐ[ℂ] M_4(ℂ)`.

## Source correspondence

* Section 2, Equation (2): `pauliOne`, `pauliTwo`, `pauliThree`,
  `pauliSigma`, `pauliBarSigma`, `weylGamma`, `weylGammaFive`, `weylGamma_anticomm`,
  `weylGamma_ordered_prod_eq_I_smul_weylGammaFive`,
  `complexCliffordOneThreeEquivMatrixFour`.

## Formalization notes

See `Papers/arxiv_2512_00238/README.md` (`## Formalization Notes`) regarding the factor of
`i` in `γ^0 γ^1 γ^2 γ^3 = i γ_5` (Equation (2) vs line 344).
-/

public section

namespace Papers.arxiv_2512_00238

open Complex Matrix TauCeti
open scoped Matrix TensorProduct

/-! ### Block Matrix Constructors -/

/-- Helper constructor for `2 × 2` matrices without nested `!![...]` syntax. -/
def matTwo {α : Type*} (a b c d : α) : Matrix (Fin 2) (Fin 2) α :=
  Matrix.of fun i j =>
    match i, j with
    | 0, 0 => a
    | 0, 1 => b
    | 1, 0 => c
    | 1, 1 => d

/-- Definition of `matTwo`. -/
theorem matTwo_def {α : Type*} (a b c d : α) :
    matTwo a b c d = Matrix.of fun i j =>
      match i, j with
      | 0, 0 => a
      | 0, 1 => b
      | 1, 0 => c
      | 1, 1 => d := by rfl

@[simp]
theorem matTwo_apply_zero_zero {α : Type*} (a b c d : α) : matTwo a b c d 0 0 = a := by rfl

@[simp]
theorem matTwo_apply_zero_one {α : Type*} (a b c d : α) : matTwo a b c d 0 1 = b := by rfl

@[simp]
theorem matTwo_apply_one_zero {α : Type*} (a b c d : α) : matTwo a b c d 1 0 = c := by rfl

@[simp]
theorem matTwo_apply_one_one {α : Type*} (a b c d : α) : matTwo a b c d 1 1 = d := by rfl

/-- Helper constructor for `4 × 4` matrices from four `2 × 2` blocks. -/
def blockFour {α : Type*} (A B C D : Matrix (Fin 2) (Fin 2) α) : Matrix (Fin 4) (Fin 4) α :=
  Matrix.of fun i j =>
    match i, j with
    | 0, 0 => A 0 0
    | 0, 1 => A 0 1
    | 0, 2 => B 0 0
    | 0, 3 => B 0 1
    | 1, 0 => A 1 0
    | 1, 1 => A 1 1
    | 1, 2 => B 1 0
    | 1, 3 => B 1 1
    | 2, 0 => C 0 0
    | 2, 1 => C 0 1
    | 2, 2 => D 0 0
    | 2, 3 => D 0 1
    | 3, 0 => C 1 0
    | 3, 1 => C 1 1
    | 3, 2 => D 1 0
    | 3, 3 => D 1 1

/-- Definition of `blockFour`. -/
theorem blockFour_def {α : Type*} (A B C D : Matrix (Fin 2) (Fin 2) α) :
    blockFour A B C D = Matrix.of fun i j =>
      match i, j with
      | 0, 0 => A 0 0 | 0, 1 => A 0 1 | 0, 2 => B 0 0 | 0, 3 => B 0 1
      | 1, 0 => A 1 0 | 1, 1 => A 1 1 | 1, 2 => B 1 0 | 1, 3 => B 1 1
      | 2, 0 => C 0 0 | 2, 1 => C 0 1 | 2, 2 => D 0 0 | 2, 3 => D 0 1
      | 3, 0 => C 1 0 | 3, 1 => C 1 1 | 3, 2 => D 1 0 | 3, 3 => D 1 1 := by rfl

@[simp] theorem blockFour_apply_0_0 {α : Type*} (A B C D : Matrix (Fin 2) (Fin 2) α) :
    blockFour A B C D 0 0 = A 0 0 := by rfl
@[simp] theorem blockFour_apply_0_1 {α : Type*} (A B C D : Matrix (Fin 2) (Fin 2) α) :
    blockFour A B C D 0 1 = A 0 1 := by rfl
@[simp] theorem blockFour_apply_0_2 {α : Type*} (A B C D : Matrix (Fin 2) (Fin 2) α) :
    blockFour A B C D 0 2 = B 0 0 := by rfl
@[simp] theorem blockFour_apply_0_3 {α : Type*} (A B C D : Matrix (Fin 2) (Fin 2) α) :
    blockFour A B C D 0 3 = B 0 1 := by rfl
@[simp] theorem blockFour_apply_1_0 {α : Type*} (A B C D : Matrix (Fin 2) (Fin 2) α) :
    blockFour A B C D 1 0 = A 1 0 := by rfl
@[simp] theorem blockFour_apply_1_1 {α : Type*} (A B C D : Matrix (Fin 2) (Fin 2) α) :
    blockFour A B C D 1 1 = A 1 1 := by rfl
@[simp] theorem blockFour_apply_1_2 {α : Type*} (A B C D : Matrix (Fin 2) (Fin 2) α) :
    blockFour A B C D 1 2 = B 1 0 := by rfl
@[simp] theorem blockFour_apply_1_3 {α : Type*} (A B C D : Matrix (Fin 2) (Fin 2) α) :
    blockFour A B C D 1 3 = B 1 1 := by rfl
@[simp] theorem blockFour_apply_2_0 {α : Type*} (A B C D : Matrix (Fin 2) (Fin 2) α) :
    blockFour A B C D 2 0 = C 0 0 := by rfl
@[simp] theorem blockFour_apply_2_1 {α : Type*} (A B C D : Matrix (Fin 2) (Fin 2) α) :
    blockFour A B C D 2 1 = C 0 1 := by rfl
@[simp] theorem blockFour_apply_2_2 {α : Type*} (A B C D : Matrix (Fin 2) (Fin 2) α) :
    blockFour A B C D 2 2 = D 0 0 := by rfl
@[simp] theorem blockFour_apply_2_3 {α : Type*} (A B C D : Matrix (Fin 2) (Fin 2) α) :
    blockFour A B C D 2 3 = D 0 1 := by rfl
@[simp] theorem blockFour_apply_3_0 {α : Type*} (A B C D : Matrix (Fin 2) (Fin 2) α) :
    blockFour A B C D 3 0 = C 1 0 := by rfl
@[simp] theorem blockFour_apply_3_1 {α : Type*} (A B C D : Matrix (Fin 2) (Fin 2) α) :
    blockFour A B C D 3 1 = C 1 1 := by rfl
@[simp] theorem blockFour_apply_3_2 {α : Type*} (A B C D : Matrix (Fin 2) (Fin 2) α) :
    blockFour A B C D 3 2 = D 1 0 := by rfl
@[simp] theorem blockFour_apply_3_3 {α : Type*} (A B C D : Matrix (Fin 2) (Fin 2) α) :
    blockFour A B C D 3 3 = D 1 1 := by rfl

/-- Multiplication of `blockFour` matrices distributes blockwise. -/
theorem blockFour_mul {α : Type*} [NonUnitalNonAssocSemiring α]
    (A₁ B₁ C₁ D₁ A₂ B₂ C₂ D₂ : Matrix (Fin 2) (Fin 2) α) :
    blockFour A₁ B₁ C₁ D₁ * blockFour A₂ B₂ C₂ D₂ =
      blockFour (A₁ * A₂ + B₁ * C₂) (A₁ * B₂ + B₁ * D₂)
        (C₁ * A₂ + D₁ * C₂) (C₁ * B₂ + D₁ * D₂) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    (simp only [blockFour, Matrix.mul_apply, Fin.sum_univ_four, Fin.sum_univ_two,
      Matrix.of_apply, Matrix.add_apply];
     simp only [add_assoc, add_left_comm, add_comm])

/-- Conjugate transpose of a `blockFour` matrix. -/
theorem blockFour_conjTranspose {α : Type*} [Star α]
    (A B C D : Matrix (Fin 2) (Fin 2) α) :
    (blockFour A B C D)ᴴ = blockFour Aᴴ Cᴴ Bᴴ Dᴴ := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

/-- Addition of `blockFour` matrices distributes blockwise. -/
theorem blockFour_add {α : Type*} [Add α]
    (A₁ B₁ C₁ D₁ A₂ B₂ C₂ D₂ : Matrix (Fin 2) (Fin 2) α) :
    blockFour A₁ B₁ C₁ D₁ + blockFour A₂ B₂ C₂ D₂ =
      blockFour (A₁ + A₂) (B₁ + B₂) (C₁ + C₂) (D₁ + D₂) := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

/-- Subtraction of `blockFour` matrices distributes blockwise. -/
theorem blockFour_sub {α : Type*} [Sub α]
    (A₁ B₁ C₁ D₁ A₂ B₂ C₂ D₂ : Matrix (Fin 2) (Fin 2) α) :
    blockFour A₁ B₁ C₁ D₁ - blockFour A₂ B₂ C₂ D₂ =
      blockFour (A₁ - A₂) (B₁ - B₂) (C₁ - C₂) (D₁ - D₂) := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

/-- Negation of a `blockFour` matrix distributes blockwise. -/
theorem blockFour_neg {α : Type*} [Neg α] (A B C D : Matrix (Fin 2) (Fin 2) α) :
    -(blockFour A B C D) = blockFour (-A) (-B) (-C) (-D) := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

/-- Scalar multiplication of a `blockFour` matrix distributes blockwise. -/
theorem smul_blockFour {R α : Type*} [SMul R α] (r : R)
    (A B C D : Matrix (Fin 2) (Fin 2) α) :
    r • blockFour A B C D = blockFour (r • A) (r • B) (r • C) (r • D) := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

/-- Identity `4 × 4` matrix in `blockFour` form. -/
theorem blockFour_one {α : Type*} [Zero α] [One α] :
    (1 : Matrix (Fin 4) (Fin 4) α) = blockFour 1 0 0 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

/-- Zero `4 × 4` matrix in `blockFour` form. -/
theorem blockFour_zero {α : Type*} [Zero α] :
    (0 : Matrix (Fin 4) (Fin 4) α) = blockFour 0 0 0 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

/-! ### Pauli Matrices and Weyl Dirac Matrices (Equation (2)) -/

/-- Pauli matrix `σ¹ = [[0, 1], [1, 0]]`. -/
def pauliOne : Matrix (Fin 2) (Fin 2) ℂ :=
  matTwo 0 1 1 0

/-- Definition of `pauliOne`. -/
theorem pauliOne_def : pauliOne = matTwo 0 1 1 0 := by rfl

/-- Pauli matrix `σ² = [[0, -i], [i, 0]]`. -/
def pauliTwo : Matrix (Fin 2) (Fin 2) ℂ :=
  matTwo 0 (-I) I 0

/-- Definition of `pauliTwo`. -/
theorem pauliTwo_def : pauliTwo = matTwo 0 (-I) I 0 := by rfl

/-- Pauli matrix `σ³ = [[1, 0], [0, -1]]`. -/
def pauliThree : Matrix (Fin 2) (Fin 2) ℂ :=
  matTwo 1 0 0 (-1)

/-- Definition of `pauliThree`. -/
theorem pauliThree_def : pauliThree = matTwo 1 0 0 (-1) := by rfl

/-- `pauliOne` coincides with `TauCeti.pauli ![1, 0, 0]`. -/
theorem pauliOne_eq_TauCeti_pauli : pauliOne = TauCeti.pauli ![1, 0, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pauliOne, TauCeti.pauli_apply]

/-- `pauliTwo` coincides with `TauCeti.pauli ![0, 1, 0]`. -/
theorem pauliTwo_eq_TauCeti_pauli : pauliTwo = TauCeti.pauli ![0, 1, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pauliTwo, TauCeti.pauli_apply]

/-- `pauliThree` coincides with `TauCeti.pauli ![0, 0, 1]`. -/
theorem pauliThree_eq_TauCeti_pauli : pauliThree = TauCeti.pauli ![0, 0, 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pauliThree, TauCeti.pauli_apply]

/-- The four-vector of Pauli matrices `σ^μ = (I, σ¹, σ², σ³)`. -/
def pauliSigma : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ
  | 0 => 1
  | 1 => pauliOne
  | 2 => pauliTwo
  | 3 => pauliThree

@[simp] theorem pauliSigma_zero : pauliSigma 0 = 1 := by rfl
@[simp] theorem pauliSigma_one : pauliSigma 1 = pauliOne := by rfl
@[simp] theorem pauliSigma_two : pauliSigma 2 = pauliTwo := by rfl
@[simp] theorem pauliSigma_three : pauliSigma 3 = pauliThree := by rfl

/-- The conjugate four-vector of Pauli matrices `σ̄^μ = (I, -σ¹, -σ², -σ³)`. -/
def pauliBarSigma : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ
  | 0 => 1
  | 1 => -pauliOne
  | 2 => -pauliTwo
  | 3 => -pauliThree

@[simp] theorem pauliBarSigma_zero : pauliBarSigma 0 = 1 := by rfl
@[simp] theorem pauliBarSigma_one : pauliBarSigma 1 = -pauliOne := by rfl
@[simp] theorem pauliBarSigma_two : pauliBarSigma 2 = -pauliTwo := by rfl
@[simp] theorem pauliBarSigma_three : pauliBarSigma 3 = -pauliThree := by rfl

/-- Every `σ^μ` is Hermitian. -/
@[simp]
theorem pauliSigma_conjTranspose (μ : Fin 4) : (pauliSigma μ)ᴴ = pauliSigma μ := by
  fin_cases μ <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [pauliOne, pauliTwo, pauliThree]

/-- Every `σ̄^μ` is Hermitian. -/
@[simp]
theorem pauliBarSigma_conjTranspose (μ : Fin 4) : (pauliBarSigma μ)ᴴ = pauliBarSigma μ := by
  fin_cases μ <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [pauliOne, pauliTwo, pauliThree]

private lemma matTwo_mul {α : Type*} [NonUnitalNonAssocSemiring α]
    (a b c d e f g h : α) :
    matTwo a b c d * matTwo e f g h =
      matTwo (a * e + b * g) (a * f + b * h) (c * e + d * g) (c * f + d * h) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [matTwo, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply]

private lemma matTwo_add {α : Type*} [Add α] (a b c d e f g h : α) :
    matTwo a b c d + matTwo e f g h = matTwo (a + e) (b + f) (c + g) (d + h) := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

private lemma matTwo_neg {α : Type*} [Neg α] (a b c d : α) :
    -matTwo a b c d = matTwo (-a) (-b) (-c) (-d) := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

private lemma matTwo_one {α : Type*} [Zero α] [One α] :
    (1 : Matrix (Fin 2) (Fin 2) α) = matTwo 1 0 0 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

private lemma smul_matTwo {R α : Type*} [SMul R α] (r : R) (a b c d : α) :
    r • matTwo a b c d = matTwo (r • a) (r • b) (r • c) (r • d) := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

/-- Pauli anticommutation relation `σ̄^μ σ^ν + σ̄^ν σ^μ = 2 η^{μν} I_2`. -/
theorem pauliBarSigma_mul_pauliSigma_add (μ ν : Fin 4) :
    pauliBarSigma μ * pauliSigma ν + pauliBarSigma ν * pauliSigma μ =
      (if μ = ν then 2 * (realCliffordWeight 1 3 μ : ℂ) else 0) •
        (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  fin_cases μ <;> fin_cases ν <;>
    (simp only [pauliBarSigma, pauliSigma, pauliOne, pauliTwo, pauliThree,
      realCliffordWeight_of_lt, realCliffordWeight_of_le, matTwo_one, matTwo_neg, matTwo_mul,
      matTwo_add, smul_matTwo, smul_zero, ↓reduceIte, Nat.zero_lt_succ,
      Nat.one_le_ofNat];
     norm_num)

/-- Pauli anticommutation relation `σ^μ σ̄^ν + σ^ν σ̄^μ = 2 η^{μν} I_2`. -/
theorem pauliSigma_mul_pauliBarSigma_add (μ ν : Fin 4) :
    pauliSigma μ * pauliBarSigma ν + pauliSigma ν * pauliBarSigma μ =
      (if μ = ν then 2 * (realCliffordWeight 1 3 μ : ℂ) else 0) •
        (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  fin_cases μ <;> fin_cases ν <;>
    (simp only [pauliBarSigma, pauliSigma, pauliOne, pauliTwo, pauliThree,
      realCliffordWeight_of_lt, realCliffordWeight_of_le, matTwo_one, matTwo_neg, matTwo_mul,
      matTwo_add, smul_matTwo, smul_zero, ↓reduceIte, Nat.zero_lt_succ,
      Nat.one_le_ofNat];
     norm_num)

/-- The Weyl (chiral) Dirac matrices `γ^μ = [[0, σ̄^μ], [σ^μ, 0]]` (`μ = 0, 1, 2, 3`,
Equation (2)). -/
def weylGamma (μ : Fin 4) : Matrix (Fin 4) (Fin 4) ℂ :=
  blockFour 0 (pauliBarSigma μ) (pauliSigma μ) 0

/-- Definition of `weylGamma`. -/
theorem weylGamma_def (μ : Fin 4) :
    weylGamma μ = blockFour 0 (pauliBarSigma μ) (pauliSigma μ) 0 := by rfl

/-- The chiral matrix `γ_5 = [[-I_2, 0], [0, I_2]]` in the Weyl representation (Equation (2)). -/
def weylGammaFive : Matrix (Fin 4) (Fin 4) ℂ :=
  blockFour (-1) 0 0 1

/-- Definition of `weylGammaFive`. -/
theorem weylGammaFive_def : weylGammaFive = blockFour (-1) 0 0 1 := by rfl

/-- Explicit block form of `γ^0 = [[0, I_2], [I_2, 0]]`. -/
theorem weylGamma_zero_eq : weylGamma 0 = blockFour 0 1 1 0 := by rfl

/-- `(γ^0)^2 = I_4`. -/
@[simp]
theorem weylGamma_zero_mul_self : weylGamma 0 * weylGamma 0 = 1 := by
  rw [weylGamma_zero_eq, blockFour_mul, blockFour_one]
  simp

/-- `(γ^0)ᴴ = γ^0`. -/
@[simp]
theorem weylGamma_zero_conjTranspose : (weylGamma 0)ᴴ = weylGamma 0 := by
  rw [weylGamma_zero_eq, blockFour_conjTranspose]
  simp

/-- The Dirac Clifford anticommutation relations `{γ^μ, γ^ν} = 2 η^{μν} I_4` in signature
`(+,-,-,-)`. -/
theorem weylGamma_anticomm (μ ν : Fin 4) :
    weylGamma μ * weylGamma ν + weylGamma ν * weylGamma μ =
      (if μ = ν then 2 * (realCliffordWeight 1 3 μ : ℂ) else 0) •
        (1 : Matrix (Fin 4) (Fin 4) ℂ) := by
  simp only [weylGamma, blockFour_mul, blockFour_add, zero_mul, mul_zero, zero_add, add_zero,
    pauliBarSigma_mul_pauliSigma_add, pauliSigma_mul_pauliBarSigma_add, blockFour_one,
    smul_blockFour, smul_zero]

/-- Dirac-adjoint Hermiticity `γ^0 (γ^μ)ᴴ γ^0 = γ^μ`. -/
@[simp]
theorem weylGammaZero_mul_conjTranspose_mul_weylGammaZero (μ : Fin 4) :
    weylGamma 0 * (weylGamma μ)ᴴ * weylGamma 0 = weylGamma μ := by
  simp only [weylGamma, blockFour_conjTranspose, blockFour_mul,
    pauliSigma_conjTranspose, pauliBarSigma_conjTranspose, zero_mul, mul_zero, zero_add, add_zero]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- `γ_5^2 = I_4`. -/
@[simp]
theorem weylGammaFive_mul_self : weylGammaFive * weylGammaFive = 1 := by
  simp [weylGammaFive, blockFour_mul, blockFour_one]

/-- `{γ_5, γ^μ} = 0`. -/
theorem weylGammaFive_anticomm (μ : Fin 4) :
    weylGammaFive * weylGamma μ + weylGamma μ * weylGammaFive = 0 := by
  simp [weylGammaFive, weylGamma, blockFour_mul, blockFour_add, blockFour_zero]

/-- In the Weyl convention of Equation (2), `γ^0 γ^1 γ^2 γ^3 = i γ_5`. -/
theorem weylGamma_ordered_prod_eq_I_smul_weylGammaFive :
    weylGamma 0 * weylGamma 1 * weylGamma 2 * weylGamma 3 = I • weylGammaFive := by
  simp only [weylGamma, weylGammaFive, blockFour_mul, smul_blockFour, zero_mul, mul_zero,
    zero_add, add_zero, smul_zero]
  congr 1
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [pauliOne, pauliTwo, pauliThree, Matrix.mul_apply, Fin.sum_univ_two]
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [pauliOne, pauliTwo, pauliThree, Matrix.mul_apply, Fin.sum_univ_two]

/-! ### Real and Complexified Weyl Clifford Representations (`ℂ ⊗[ℝ] Cl(1,3) ≃ₐ[ℂ] M_4(ℂ)`) -/

/-- The real Clifford representation `Cl(1,3) →ₐ[ℝ] M_4(ℂ)` sending `e_μ ↦ γ^μ`. -/
noncomputable def weylCliffordRealHom :
    CliffordAlgebra (realCliffordForm 1 3) →ₐ[ℝ] Matrix (Fin 4) (Fin 4) ℂ :=
  CliffordAlgebra.lift (realCliffordForm 1 3)
    ⟨{
      toFun := fun v => ∑ μ : Fin 4, (v μ : ℂ) • weylGamma μ
      map_add' := fun v w => by
        simp only [Pi.add_apply, Complex.ofReal_add, add_smul, Finset.sum_add_distrib]
      map_smul' := fun r v => by
        simp only [Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul, RingHom.id_apply,
          Finset.smul_sum]
        refine Finset.sum_congr rfl fun μ _ => ?_
        rw [mul_smul, Complex.coe_smul]
    }, fun v => by
      have hsq : ∀ μ ν : Fin 4,
          ((v μ : ℂ) • weylGamma μ) * ((v ν : ℂ) • weylGamma ν) +
            ((v ν : ℂ) • weylGamma ν) * ((v μ : ℂ) • weylGamma μ) =
          (if μ = ν then 2 * (realCliffordWeight 1 3 μ : ℂ) * (v μ : ℂ) ^ 2 else 0) •
            (1 : Matrix (Fin 4) (Fin 4) ℂ) := by
        intro μ ν
        rw [smul_mul_smul_comm, smul_mul_smul_comm, mul_comm (v ν : ℂ), ← smul_add,
          weylGamma_anticomm, smul_smul]
        split_ifs with h
        · subst h
          congr 1
          ring
        · simp
      have hdouble :
          (∑ μ : Fin 4, (v μ : ℂ) • weylGamma μ) * (∑ ν : Fin 4, (v ν : ℂ) • weylGamma ν) +
            (∑ ν : Fin 4, (v ν : ℂ) • weylGamma ν) * (∑ μ : Fin 4, (v μ : ℂ) • weylGamma μ) =
          (2 : ℂ) • ((realCliffordForm 1 3 v : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ)) := by
        rw [Finset.sum_mul_sum]
        conv_lhs =>
          arg 2
          rw [Finset.sum_comm]
        rw [← Finset.sum_add_distrib]
        have hinner : ∀ μ ∈ (Finset.univ : Finset (Fin 4)),
            (∑ ν ∈ (Finset.univ : Finset (Fin 4)),
              (((v μ : ℂ) • weylGamma μ) * ((v ν : ℂ) • weylGamma ν) +
                ((v ν : ℂ) • weylGamma ν) * ((v μ : ℂ) • weylGamma μ))) =
            (2 * (realCliffordWeight 1 3 μ : ℂ) * (v μ : ℂ) ^ 2) •
              (1 : Matrix (Fin 4) (Fin 4) ℂ) := by
          intro μ _
          simp only [hsq]
          fin_cases μ <;> simp
        simp only [← Finset.sum_add_distrib]
        rw [Finset.sum_congr rfl hinner, ← Finset.sum_smul, realCliffordForm_apply, smul_smul]
        congr 1
        simp [Fin.sum_univ_four]
        ring
      have h2 : (2 : ℂ) ≠ 0 := two_ne_zero
      apply smul_right_injective (Matrix (Fin 4) (Fin 4) ℂ) h2
      calc
        (2 : ℂ) • ((∑ μ : Fin 4, (v μ : ℂ) • weylGamma μ) *
            (∑ ν : Fin 4, (v ν : ℂ) • weylGamma ν))
            = (∑ μ : Fin 4, (v μ : ℂ) • weylGamma μ) * (∑ ν : Fin 4, (v ν : ℂ) • weylGamma ν) +
                (∑ ν : Fin 4, (v ν : ℂ) • weylGamma ν) *
                  (∑ μ : Fin 4, (v μ : ℂ) • weylGamma μ) := two_smul _ _
        _ = (2 : ℂ) • ((realCliffordForm 1 3 v : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ)) := hdouble
        _ = (2 : ℂ) • algebraMap ℝ (Matrix (Fin 4) (Fin 4) ℂ) (realCliffordForm 1 3 v) := by
            rw [Algebra.algebraMap_eq_smul_one, Complex.coe_smul]⟩

/-- `weylCliffordRealHom` sends the coordinate basis vector `e_μ` to `γ^μ`. -/
@[simp]
theorem weylCliffordRealHom_ι_single (μ : Fin 4) :
    weylCliffordRealHom (CliffordAlgebra.ι (realCliffordForm 1 3) (Pi.single μ 1)) =
      weylGamma μ := by
  rw [weylCliffordRealHom, CliffordAlgebra.lift_ι_apply]
  simp

/-- The complexified Dirac representation `ℂ ⊗[ℝ] Cl(1,3) →ₐ[ℂ] M_4(ℂ)`. -/
noncomputable def complexCliffordOneThreeToMatrixFour :
    ℂ ⊗[ℝ] CliffordAlgebra (realCliffordForm 1 3) →ₐ[ℂ] Matrix (Fin 4) (Fin 4) ℂ :=
  Algebra.TensorProduct.lift (Algebra.ofId ℂ (Matrix (Fin 4) (Fin 4) ℂ))
    weylCliffordRealHom
    (show ∀ (z : ℂ) (x : CliffordAlgebra (realCliffordForm 1 3)),
        Commute ((Algebra.ofId ℂ (Matrix (Fin 4) (Fin 4) ℂ)) z) (weylCliffordRealHom x) from
      fun z x => Algebra.commutes z (weylCliffordRealHom x))

@[simp]
theorem complexCliffordOneThreeToMatrixFour_tmul (z : ℂ)
    (x : CliffordAlgebra (realCliffordForm 1 3)) :
    complexCliffordOneThreeToMatrixFour (z ⊗ₜ[ℝ] x) = z • weylCliffordRealHom x := by
  rw [complexCliffordOneThreeToMatrixFour, Algebra.TensorProduct.lift_tmul]
  exact (Algebra.smul_def z (weylCliffordRealHom x)).symm

private lemma blockFour_matTwo_eq_single (a b : Fin 2) :
    blockFour (Matrix.single a b (1 : ℂ)) 0 0 0 =
      Matrix.single (Fin.castAdd 2 a) (Fin.castAdd 2 b) (1 : ℂ) := by
  ext i j
  fin_cases a <;> fin_cases b <;> fin_cases i <;> fin_cases j <;>
    simp [blockFour]

private lemma single_castAdd_mul_weylGammaZero (r b : Fin 2) :
    Matrix.single (Fin.castAdd 2 r) (Fin.castAdd 2 b) (1 : ℂ) * weylGamma 0 =
      Matrix.single (Fin.castAdd 2 r) (Fin.natAdd 2 b) (1 : ℂ) := by
  ext i j
  rw [Matrix.mul_apply, Finset.sum_eq_single (Fin.castAdd 2 b)]
  · fin_cases b <;> fin_cases j <;>
      simp [weylGamma_zero_eq, blockFour, Matrix.single_apply]
  · intro x _ hx
    simp [hx.symm]
  · intro h
    exact absurd (Finset.mem_univ _) h

private lemma weylGammaZero_mul_single_castAdd (a c : Fin 2) :
    weylGamma 0 * Matrix.single (Fin.castAdd 2 a) (Fin.castAdd 2 c) (1 : ℂ) =
      Matrix.single (Fin.natAdd 2 a) (Fin.castAdd 2 c) (1 : ℂ) := by
  ext i j
  rw [Matrix.mul_apply, Finset.sum_eq_single (Fin.castAdd 2 a)]
  · fin_cases a <;> fin_cases i <;>
      simp [weylGamma_zero_eq, blockFour, Matrix.single_apply]
  · intro x _ hx
    simp [hx.symm]
  · intro h
    exact absurd (Finset.mem_univ _) h

private lemma weylGammaZero_mul_single_castAdd_mul_weylGammaZero (a b : Fin 2) :
    weylGamma 0 * Matrix.single (Fin.castAdd 2 a) (Fin.castAdd 2 b) (1 : ℂ) * weylGamma 0 =
      Matrix.single (Fin.natAdd 2 a) (Fin.natAdd 2 b) (1 : ℂ) := by
  rw [Matrix.mul_assoc, single_castAdd_mul_weylGammaZero]
  ext i j
  rw [Matrix.mul_apply, Finset.sum_eq_single (Fin.castAdd 2 a)]
  · fin_cases a <;> fin_cases i <;>
      simp [weylGamma_zero_eq, blockFour, Matrix.single_apply]
  · intro x _ hx
    simp [hx.symm]
  · intro h
    exact absurd (Finset.mem_univ _) h

private lemma blockFour_proj_eq_P0 :
    blockFour (1 : Matrix (Fin 2) (Fin 2) ℂ) 0 0 0 = (1 / 2 : ℂ) • (1 - weylGammaFive) := by
  simp only [weylGammaFive, blockFour_one, blockFour_sub, smul_blockFour]
  congr 1 <;> ext i j <;> fin_cases i <;> fin_cases j <;> simp <;> norm_num

private lemma single_00_eq_proj :
    Matrix.single (Fin.castAdd 2 0) (Fin.castAdd 2 0) (1 : ℂ) =
      blockFour (1 : Matrix (Fin 2) (Fin 2) ℂ) 0 0 0 *
        ((1 / 2 : ℂ) • (1 + weylGamma 0 * weylGamma 3)) := by
  rw [← blockFour_matTwo_eq_single 0 0, mul_smul_comm]
  simp only [weylGamma, pauliBarSigma, pauliSigma, blockFour_one, blockFour_mul,
    blockFour_add, smul_blockFour, mul_zero, zero_mul, add_zero, zero_add, one_mul,
    smul_zero]
  congr 1
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pauliThree, matTwo]; norm_num

private lemma single_01_eq_proj :
    Matrix.single (Fin.castAdd 2 0) (Fin.castAdd 2 1) (1 : ℂ) =
      blockFour (1 : Matrix (Fin 2) (Fin 2) ℂ) 0 0 0 *
        ((1 / 2 : ℂ) • (weylGamma 0 * weylGamma 1 + I • (weylGamma 0 * weylGamma 2))) := by
  rw [← blockFour_matTwo_eq_single 0 1, mul_smul_comm]
  simp only [weylGamma, pauliBarSigma, pauliSigma, blockFour_mul, blockFour_add,
    smul_blockFour, mul_zero, zero_mul, add_zero, zero_add, one_mul, smul_zero]
  congr 1
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pauliOne, pauliTwo, matTwo]; norm_num

private lemma single_10_eq_proj :
    Matrix.single (Fin.castAdd 2 1) (Fin.castAdd 2 0) (1 : ℂ) =
      blockFour (1 : Matrix (Fin 2) (Fin 2) ℂ) 0 0 0 *
        ((1 / 2 : ℂ) • (weylGamma 0 * weylGamma 1 - I • (weylGamma 0 * weylGamma 2))) := by
  rw [← blockFour_matTwo_eq_single 1 0, mul_smul_comm]
  simp only [weylGamma, pauliBarSigma, pauliSigma, blockFour_mul, blockFour_sub,
    smul_blockFour, mul_zero, zero_mul, add_zero, zero_add, one_mul, sub_zero, smul_zero]
  congr 1
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pauliOne, pauliTwo, matTwo]; norm_num

private lemma single_11_eq_proj :
    Matrix.single (Fin.castAdd 2 1) (Fin.castAdd 2 1) (1 : ℂ) =
      blockFour (1 : Matrix (Fin 2) (Fin 2) ℂ) 0 0 0 *
        ((1 / 2 : ℂ) • (1 - weylGamma 0 * weylGamma 3)) := by
  rw [← blockFour_matTwo_eq_single 1 1, mul_smul_comm]
  simp only [weylGamma, pauliBarSigma, pauliSigma, blockFour_one, blockFour_mul,
    blockFour_sub, smul_blockFour, mul_zero, zero_mul, add_zero, zero_add, one_mul,
    sub_zero, smul_zero]
  congr 1
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pauliThree, matTwo]; norm_num

/-- The complexified Dirac representation `ℂ ⊗[ℝ] Cl(1,3) →ₐ[ℂ] M_4(ℂ)` is surjective. -/
theorem complexCliffordOneThreeToMatrixFour_surjective :
    Function.Surjective complexCliffordOneThreeToMatrixFour := by
  let R := complexCliffordOneThreeToMatrixFour.range
  have hγ : ∀ μ : Fin 4, weylGamma μ ∈ R := fun μ =>
    ⟨1 ⊗ₜ[ℝ] CliffordAlgebra.ι (realCliffordForm 1 3) (Pi.single μ 1), by simp⟩
  have hγ5 : weylGammaFive ∈ R := by
    have hEq : weylGammaFive =
        (-I) • (weylGamma 0 * weylGamma 1 * weylGamma 2 * weylGamma 3) := by
      rw [weylGamma_ordered_prod_eq_I_smul_weylGammaFive, smul_smul, neg_mul, I_mul_I, neg_neg,
        one_smul]
    rw [hEq]
    exact R.smul_mem (R.mul_mem (R.mul_mem (R.mul_mem (hγ 0) (hγ 1)) (hγ 2)) (hγ 3)) _
  let P₀ : Matrix (Fin 4) (Fin 4) ℂ := blockFour 1 0 0 0
  have hP₀ : P₀ ∈ R := by
    change blockFour (1 : Matrix (Fin 2) (Fin 2) ℂ) 0 0 0 ∈ R
    rw [blockFour_proj_eq_P0]
    exact R.smul_mem (R.sub_mem R.one_mem hγ5) _
  have h00 : Matrix.single (Fin.castAdd 2 0) (Fin.castAdd 2 0) (1 : ℂ) ∈ R := by
    rw [single_00_eq_proj]
    exact R.mul_mem hP₀ (R.smul_mem (R.add_mem R.one_mem (R.mul_mem (hγ 0) (hγ 3))) _)
  have h01 : Matrix.single (Fin.castAdd 2 0) (Fin.castAdd 2 1) (1 : ℂ) ∈ R := by
    rw [single_01_eq_proj]
    exact R.mul_mem hP₀ (R.smul_mem (R.add_mem (R.mul_mem (hγ 0) (hγ 1))
      (R.smul_mem (R.mul_mem (hγ 0) (hγ 2)) _)) _)
  have h10 : Matrix.single (Fin.castAdd 2 1) (Fin.castAdd 2 0) (1 : ℂ) ∈ R := by
    rw [single_10_eq_proj]
    exact R.mul_mem hP₀ (R.smul_mem (R.sub_mem (R.mul_mem (hγ 0) (hγ 1))
      (R.smul_mem (R.mul_mem (hγ 0) (hγ 2)) _)) _)
  have h11 : Matrix.single (Fin.castAdd 2 1) (Fin.castAdd 2 1) (1 : ℂ) ∈ R := by
    rw [single_11_eq_proj]
    exact R.mul_mem hP₀ (R.smul_mem (R.sub_mem R.one_mem (R.mul_mem (hγ 0) (hγ 3))) _)
  have hsingle0 : ∀ a b : Fin 2,
      Matrix.single (Fin.castAdd 2 a) (Fin.castAdd 2 b) (1 : ℂ) ∈ R := by
    intro a b
    fin_cases a <;> fin_cases b
    · exact h00
    · exact h01
    · exact h10
    · exact h11
  have hUR_mem : ∀ a b : Fin 2,
      Matrix.single (Fin.castAdd 2 a) (Fin.natAdd 2 b) (1 : ℂ) ∈ R := fun a b => by
    rw [← single_castAdd_mul_weylGammaZero]
    exact R.mul_mem (hsingle0 a b) (hγ 0)
  have hLL_mem : ∀ a b : Fin 2,
      Matrix.single (Fin.natAdd 2 a) (Fin.castAdd 2 b) (1 : ℂ) ∈ R := fun a b => by
    rw [← weylGammaZero_mul_single_castAdd]
    exact R.mul_mem (hγ 0) (hsingle0 a b)
  have hLR_mem : ∀ a b : Fin 2,
      Matrix.single (Fin.natAdd 2 a) (Fin.natAdd 2 b) (1 : ℂ) ∈ R := fun a b => by
    rw [← weylGammaZero_mul_single_castAdd_mul_weylGammaZero]
    exact R.mul_mem (R.mul_mem (hγ 0) (hsingle0 a b)) (hγ 0)
  have hsingle : ∀ r c : Fin 4, Matrix.single r c (1 : ℂ) ∈ R := by
    intro r c
    fin_cases r <;> fin_cases c
    · exact hsingle0 0 0
    · exact hsingle0 0 1
    · exact hUR_mem 0 0
    · exact hUR_mem 0 1
    · exact hsingle0 1 0
    · exact hsingle0 1 1
    · exact hUR_mem 1 0
    · exact hUR_mem 1 1
    · exact hLL_mem 0 0
    · exact hLL_mem 0 1
    · exact hLR_mem 0 0
    · exact hLR_mem 0 1
    · exact hLL_mem 1 0
    · exact hLL_mem 1 1
    · exact hLR_mem 1 0
    · exact hLR_mem 1 1
  rw [← AlgHom.range_eq_top]
  rw [eq_top_iff]
  intro M _
  have hM : M = ∑ r : Fin 4, ∑ c : Fin 4, M r c • Matrix.single r c (1 : ℂ) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Fin.sum_univ_four]
  rw [hM]
  exact R.sum_mem fun r _ => R.sum_mem fun c _ => R.smul_mem (hsingle r c) (M r c)

/-- The complexified Dirac algebra isomorphism `ℂ ⊗[ℝ] Cl(1,3) ≃ₐ[ℂ] M_4(ℂ)` (Equation (2)). -/
noncomputable def complexCliffordOneThreeEquivMatrixFour :
    ℂ ⊗[ℝ] CliffordAlgebra (realCliffordForm 1 3) ≃ₐ[ℂ] Matrix (Fin 4) (Fin 4) ℂ :=
  AlgEquiv.ofBijective complexCliffordOneThreeToMatrixFour
    (show Function.Bijective complexCliffordOneThreeToMatrixFour from
      ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank
        (by
          rw [Module.finrank_baseChange, TauCeti.finrank_cliffordAlgebra_realCliffordForm,
            Module.finrank_matrix, Fintype.card_fin, Module.finrank_self]
          norm_num)).mpr complexCliffordOneThreeToMatrixFour_surjective,
       complexCliffordOneThreeToMatrixFour_surjective⟩)

@[simp]
theorem complexCliffordOneThreeEquivMatrixFour_apply
    (x : ℂ ⊗[ℝ] CliffordAlgebra (realCliffordForm 1 3)) :
    complexCliffordOneThreeEquivMatrixFour x = complexCliffordOneThreeToMatrixFour x := by
  rw [complexCliffordOneThreeEquivMatrixFour, AlgEquiv.ofBijective_apply]

/-- The real Clifford representation `weylCliffordRealHom : Cl(1,3) →ₐ[ℝ] M_4(ℂ)` is
injective. -/
theorem weylCliffordRealHom_injective : Function.Injective weylCliffordRealHom := by
  have hinj_right :
      Function.Injective
        (Algebra.TensorProduct.includeRight :
          CliffordAlgebra (realCliffordForm 1 3) →ₐ[ℝ]
            ℂ ⊗[ℝ] CliffordAlgebra (realCliffordForm 1 3)) :=
    Algebra.TensorProduct.includeRight_injective Complex.ofReal_injective
  have hcomp :
      (complexCliffordOneThreeEquivMatrixFour.toAlgHom.restrictScalars ℝ).comp
        (Algebra.TensorProduct.includeRight :
          CliffordAlgebra (realCliffordForm 1 3) →ₐ[ℝ]
            ℂ ⊗[ℝ] CliffordAlgebra (realCliffordForm 1 3)) = weylCliffordRealHom := by
    ext x
    simp
  rw [← hcomp]
  exact complexCliffordOneThreeEquivMatrixFour.injective.comp hinj_right

end Papers.arxiv_2512_00238
