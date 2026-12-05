module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Selime Beyza Özçevik and Abdullah Dertli, "Cartan Horadam Spinors", arXiv:2512.07837 (v1),
   https://arxiv.org/abs/2512.07837v1. Original paper copyright (c) 2025 Selime Beyza Özçevik and
   Abdullah Dertli, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md. -/

public import PaperLib.Algebra.Quaternion.CartanNumber
public import Mathlib.Algebra.Quaternion
public import Mathlib.LinearAlgebra.UnitaryGroup

import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# The Algebra of Cartan Numbers, Matrix Representations, and Spinor Correspondences

This module recalls the four-dimensional non-commutative Cartan number algebra
`QuaternionAlgebra.CartanNumber` from `PaperLib.Algebra.Quaternion.CartanNumber` as
`CartanNumber` and formalizes Cartan's complex isotropic cone parametrization of spinors in `ℂ²`,
the Cartan spinor conjugate and Castillo–Barrales spinor mate, Vivarelli's quaternion-to-spinor
linear injection, and Özçevik's Cartan-to-spinor correspondence together with its associated
`2 × 2` complex spinor matrices.

## Main declarations

- `CartanNumber`: recall of `QuaternionAlgebra.CartanNumber` (`q = re + imI · i + imJ · j +
  imK · k` over `R` with `AddCommGroup`, `Ring`, `Algebra`, `StarRing`, `StarModule`,
  `Module.Free`, and `Module.Finite` instances), together with recalls of `CartanNumber.scalarPart`,
  `CartanNumber.vectorPart`, `CartanNumber.i`, `CartanNumber.j`, `CartanNumber.k`,
  `CartanNumber.eq_algebraMap_scalarPart_add_vectorPart`,
  `CartanNumber.star_eq_algebraMap_scalarPart_sub_vectorPart`, `CartanNumber.star_add_eq`, and
  `CartanNumber.equivTuple : CartanNumber R ≃ₗ[R] (Fin 4 → R)`.
- `CartanNumber.map`, `CartanNumber.ofReal`: recalls of the functorial ring homomorphism along
  `R →+* S` and the canonical `ℝ`-algebra embedding `CartanNumber ℝ →ₐ[ℝ] CartanNumber ℂ`.
- `CartanNumber.character`: recall of the multiplicative quadratic character
  `C(q) = q.re ^ 2 - q.imI ^ 2 - 2 * q.imJ * q.imK` satisfying `q * star q = star q * q = C(q)`.
- `CartanNumber.toMatrixAlgEquiv`, `CartanNumber.toMatrixField`: recalls of the `2 × 2` matrix
  algebra isomorphisms over `[CommRing R] [Invertible (2 : R)]` and `[Field K] [NeZero (2 : K)]`,
  intertwining `character` with `Matrix.det` and `star` with `Matrix.adjugate`, together with
  `CartanNumber.toMatrixAlgEquiv_one`, `CartanNumber.toMatrixAlgEquiv_i`,
  `CartanNumber.toMatrixAlgEquiv_j`, and `CartanNumber.toMatrixAlgEquiv_k`.
- `CartanNumber.isotropicVec`, `CartanNumber.sum_sq_isotropicVec`,
  `CartanNumber.exists_isotropicVec_eq`, `CartanNumber.isotropicVec_unit_witness`: Cartan's spinor
  parametrization of the complex null cone.
- `CartanNumber.spinorC`, `CartanNumber.spinorConj`, `CartanNumber.spinorMate`,
  `CartanNumber.vivarelliToSpinor`: spinor conjugation, spinor mate, and Vivarelli's injection.
- `CartanNumber.toSpinor`, `CartanNumber.toSpinorComplex`, `CartanNumber.spinorMatrix`,
  `CartanNumber.toSpinorMatrix`, `CartanNumber.spinorMatrix_mem_unitaryGroup_iff`,
  `CartanNumber.toSpinorMatrix_i_mem_unitaryGroup`: Özçevik's Cartan-spinor correspondence,
  complex `2 × 2` spinor matrices, and unitarity characterization.

## Source correspondence

- Section 1 (`cartan_horadam.tex`, lines 122–153): `CartanNumber.isotropicVec`,
  `CartanNumber.sum_sq_isotropicVec`, `CartanNumber.exists_isotropicVec_eq`,
  `CartanNumber.isotropicVec_unit_witness`, `CartanNumber.spinorC`, `CartanNumber.spinorConj`,
  `CartanNumber.spinorMate`, `CartanNumber.vivarelliToSpinor`,
  `CartanNumber.vivarelliToSpinor_injective`.
- Section 1 & Section 2 (`cartan_horadam.tex`, lines 155–215, 411–437): `CartanNumber`,
  `CartanNumber.i`, `CartanNumber.j`, `CartanNumber.k`, `CartanNumber.scalarPart`,
  `CartanNumber.vectorPart`, `CartanNumber.eq_algebraMap_scalarPart_add_vectorPart`,
  `CartanNumber.star_eq_algebraMap_scalarPart_sub_vectorPart`, `CartanNumber.star_add_eq`,
  `CartanNumber.character`, `CartanNumber.mul_star_self`, `CartanNumber.star_mul_self`.
- Section 1 & Definition 2.9 (`cartan_horadam.tex`, lines 160–181, 439–500):
  `CartanNumber.toMatrixAlgEquiv`, `CartanNumber.toMatrixAlgEquiv_one`,
  `CartanNumber.toMatrixAlgEquiv_i`, `CartanNumber.toMatrixAlgEquiv_j`,
  `CartanNumber.toMatrixAlgEquiv_k`, `CartanNumber.toMatrixField`,
  `CartanNumber.det_toMatrixAlgEquiv`, `CartanNumber.toMatrixAlgEquiv_star`.
- Section 1 & Definitions 2.13–2.14 (`cartan_horadam.tex`, lines 217–227, 696–957):
  `CartanNumber.toSpinor`, `CartanNumber.toSpinorComplex`, `CartanNumber.spinorMatrix`,
  `CartanNumber.toSpinorMatrix`, `CartanNumber.conjTranspose_mul_spinorMatrix`,
  `CartanNumber.spinorMatrix_mem_unitaryGroup_iff`.

## Formalization notes

- `CartanNumber` and its Section 1 algebraic operations, character, and `2 × 2` matrix
  isomorphisms are recalled from `QuaternionAlgebra.CartanNumber`
  (`PaperLib.Algebra.Quaternion.CartanNumber`).
- Section 1 (`cartan_horadam.tex`, line 221) typesets `\varepsilon : \mathbb{C} \longrightarrow S`;
  lines 222–225 define an `ℝ`-linear bijection from real Cartan numbers to spinors in `ℂ²`
  (`CartanNumber.toSpinor : CartanNumber ℝ ≃ₗ[ℝ] (Fin 2 → ℂ)`).
- Definition 2.14 (`cartan_horadam.tex`, lines 734–742) refers to `\hat{Q}` as unitary; in general
  `(spinorMatrix φ)ᴴ * spinorMatrix φ = (Complex.normSq (φ 0) + Complex.normSq (φ 1)) • 1`, so
  `spinorMatrix φ ∈ Matrix.unitaryGroup (Fin 2) ℂ` if and only if
  `Complex.normSq (φ 0) + Complex.normSq (φ 1) = 1`
  (`CartanNumber.spinorMatrix_mem_unitaryGroup_iff`).
- Section 2 (`cartan_horadam.tex`, lines 856–912) writes the matrix-vector product
  `i C \overline{SCW_n}` accurately on lines 858–861, while the expanded right-hand side on line
  862 (and lines 875, 886, 899, 910) flips the signs of the real parts when simplifying `i · (-i)`
  and `(-i) · (-i)`; see `CartanNumber.spinorConj_toSpinor_apply_zero` and
  `CartanNumber.spinorConj_toSpinor_apply_one`.
-/

public section

namespace Papers.arxiv_2512_07837

open scoped Matrix Quaternion

/-- Recall of `QuaternionAlgebra.CartanNumber`: a Cartan number
`q = re + imI · i + imJ · j + imK · k` over `R`. -/
public abbrev CartanNumber := QuaternionAlgebra.CartanNumber

namespace CartanNumber

section Recall

/-- Recall of `QuaternionAlgebra.CartanNumber.cartanScalarPart`. -/
public abbrev scalarPart {R : Type*} (q : CartanNumber R) : R :=
  QuaternionAlgebra.CartanNumber.cartanScalarPart q

/-- Recall of `QuaternionAlgebra.CartanNumber.vectorPart`. -/
public abbrev vectorPart {R : Type*} [Zero R] (q : CartanNumber R) : CartanNumber R :=
  QuaternionAlgebra.CartanNumber.vectorPart q

/-- Recall of `QuaternionAlgebra.CartanNumber.cartanI`. -/
public abbrev i {R : Type*} [Zero R] [One R] : CartanNumber R :=
  QuaternionAlgebra.CartanNumber.cartanI

/-- Recall of `QuaternionAlgebra.CartanNumber.cartanJ`. -/
public abbrev j {R : Type*} [Zero R] [One R] : CartanNumber R :=
  QuaternionAlgebra.CartanNumber.cartanJ

/-- Recall of `QuaternionAlgebra.CartanNumber.cartanK`. -/
public abbrev k {R : Type*} [Zero R] [One R] : CartanNumber R :=
  QuaternionAlgebra.CartanNumber.cartanK

/-- Recall of `QuaternionAlgebra.CartanNumber.cartanEquivTuple`. -/
public abbrev equivTuple (R : Type*) [CommRing R] : CartanNumber R ≃ₗ[R] (Fin 4 → R) :=
  QuaternionAlgebra.CartanNumber.cartanEquivTuple R

/-- Recall of `QuaternionAlgebra.CartanNumber.cartanNumberMap`. -/
public abbrev map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) :
    CartanNumber R →+* CartanNumber S :=
  QuaternionAlgebra.CartanNumber.cartanNumberMap f

/-- Recall of `QuaternionAlgebra.CartanNumber.cartanOfReal`. -/
public abbrev ofReal : CartanNumber ℝ →ₐ[ℝ] CartanNumber ℂ :=
  QuaternionAlgebra.CartanNumber.cartanOfReal

/-- Recall of `QuaternionAlgebra.CartanNumber.cartanCharacter`. -/
public abbrev character {R : Type*} [CommRing R] (q : CartanNumber R) : R :=
  QuaternionAlgebra.CartanNumber.cartanCharacter q

/-- Recall of `QuaternionAlgebra.CartanNumber.cartanToMatrixAlgEquiv`. -/
public abbrev toMatrixAlgEquiv {R : Type*} [CommRing R] [Invertible (2 : R)] :
    CartanNumber R ≃ₐ[R] Matrix (Fin 2) (Fin 2) R :=
  QuaternionAlgebra.CartanNumber.cartanToMatrixAlgEquiv

/-- Recall of `QuaternionAlgebra.CartanNumber.toMatrixField`. -/
public abbrev toMatrixField {K : Type*} [Field K] [NeZero (2 : K)] :
    CartanNumber K ≃ₐ[K] Matrix (Fin 2) (Fin 2) K :=
  QuaternionAlgebra.CartanNumber.toMatrixField

section CommRingRecall
variable {R : Type*} [CommRing R]

theorem finrank_eq_four [StrongRankCondition R] : Module.finrank R (CartanNumber R) = 4 :=
  QuaternionAlgebra.CartanNumber.cartan_finrank_eq_four

theorem i_mul_i : (i : CartanNumber R) * i = 1 := QuaternionAlgebra.CartanNumber.cartanI_mul_i
theorem j_mul_j : (j : CartanNumber R) * j = 0 := QuaternionAlgebra.CartanNumber.cartanJ_mul_j
theorem k_mul_k : (k : CartanNumber R) * k = 0 := QuaternionAlgebra.CartanNumber.cartanK_mul_k
theorem i_mul_j : (i : CartanNumber R) * j = j := QuaternionAlgebra.CartanNumber.cartanI_mul_j
theorem j_mul_i : (j : CartanNumber R) * i = -j := QuaternionAlgebra.CartanNumber.cartanJ_mul_i
theorem i_mul_k : (i : CartanNumber R) * k = -k := QuaternionAlgebra.CartanNumber.cartanI_mul_k
theorem k_mul_i : (k : CartanNumber R) * i = k := QuaternionAlgebra.CartanNumber.cartanK_mul_i
theorem j_mul_k : (j : CartanNumber R) * k = 1 + i := QuaternionAlgebra.CartanNumber.cartanJ_mul_k
theorem k_mul_j : (k : CartanNumber R) * j = 1 - i := QuaternionAlgebra.CartanNumber.cartanK_mul_j

theorem i_mul_j_ne_j_mul_i (h2 : (2 : R) ≠ 0) : (i : CartanNumber R) * j ≠ j * i :=
  QuaternionAlgebra.CartanNumber.i_mul_j_ne_j_mul_i h2

theorem eq_algebraMap_scalarPart_add_vectorPart (q : CartanNumber R) :
    q = algebraMap R (CartanNumber R) (scalarPart q) + vectorPart q :=
  QuaternionAlgebra.CartanNumber.eq_algebraMap_scalarPart_add_vectorPart q

theorem star_eq_algebraMap_scalarPart_sub_vectorPart (q : CartanNumber R) :
    star q = algebraMap R (CartanNumber R) (scalarPart q) - vectorPart q :=
  QuaternionAlgebra.CartanNumber.star_eq_algebraMap_scalarPart_sub_vectorPart q

theorem star_add_eq (q p : CartanNumber R) : star (q + p) = star q + star p :=
  StarAddMonoid.star_add q p

theorem mul_star_self (q : CartanNumber R) :
    q * star q = algebraMap R (CartanNumber R) (character q) :=
  QuaternionAlgebra.CartanNumber.cartan_mul_star_self q

theorem star_mul_self (q : CartanNumber R) :
    star q * q = algebraMap R (CartanNumber R) (character q) :=
  QuaternionAlgebra.CartanNumber.cartan_star_mul_self q

theorem mul_star_comm (q : CartanNumber R) : q * star q = star q * q :=
  QuaternionAlgebra.CartanNumber.cartan_mul_star_comm q

theorem character_mul (q p : CartanNumber R) :
    character (q * p) = character q * character p :=
  QuaternionAlgebra.CartanNumber.cartanCharacter_mul q p

theorem character_map {S : Type*} [CommRing S] (f : R →+* S) (q : CartanNumber R) :
    character (map f q) = f (character q) :=
  QuaternionAlgebra.CartanNumber.cartanCharacter_map f q

end CommRingRecall

theorem ofReal_injective : Function.Injective ofReal :=
  QuaternionAlgebra.CartanNumber.cartanOfReal_injective

theorem character_ofReal (q : CartanNumber ℝ) :
    character (ofReal q) = ((character q : ℝ) : ℂ) :=
  QuaternionAlgebra.CartanNumber.cartanCharacter_ofReal q

section MatrixRecall

theorem toMatrixField_eq_toMatrixAlgEquiv {K : Type*} [Field K] [NeZero (2 : K)]
    [Invertible (2 : K)] (q : CartanNumber K) :
    toMatrixField q = toMatrixAlgEquiv q :=
  QuaternionAlgebra.CartanNumber.toMatrixField_eq_toMatrixAlgEquiv q

theorem toMatrixAlgEquiv_one {R : Type*} [CommRing R] [Invertible (2 : R)] :
    toMatrixAlgEquiv (1 : CartanNumber R) = 1 :=
  QuaternionAlgebra.CartanNumber.cartanToMatrixAlgEquiv_one

theorem toMatrixAlgEquiv_i {R : Type*} [CommRing R] [Invertible (2 : R)] :
    toMatrixAlgEquiv (i : CartanNumber R) = Matrix.of ![![0, 1], ![1, 0]] :=
  QuaternionAlgebra.CartanNumber.cartanToMatrixAlgEquiv_i

theorem toMatrixAlgEquiv_j {R : Type*} [CommRing R] [Invertible (2 : R)] :
    toMatrixAlgEquiv (j : CartanNumber R) = Matrix.of ![![1, -1], ![1, -1]] :=
  QuaternionAlgebra.CartanNumber.cartanToMatrixAlgEquiv_j

theorem toMatrixAlgEquiv_k {R : Type*} [CommRing R] [Invertible (2 : R)] :
    toMatrixAlgEquiv (k : CartanNumber R) = ⅟(2 : R) • Matrix.of ![![1, 1], ![-1, -1]] :=
  QuaternionAlgebra.CartanNumber.cartanToMatrixAlgEquiv_k

theorem det_toMatrixAlgEquiv {R : Type*} [CommRing R] [Invertible (2 : R)] (q : CartanNumber R) :
    (toMatrixAlgEquiv q).det = character q :=
  QuaternionAlgebra.CartanNumber.det_cartanToMatrixAlgEquiv q

theorem trace_toMatrixAlgEquiv {R : Type*} [CommRing R] [Invertible (2 : R)]
    (q : CartanNumber R) :
    (toMatrixAlgEquiv q).trace = 2 * q.re :=
  QuaternionAlgebra.CartanNumber.trace_cartanToMatrixAlgEquiv q

theorem toMatrixAlgEquiv_star {R : Type*} [CommRing R] [Invertible (2 : R)] (q : CartanNumber R) :
    toMatrixAlgEquiv (star q) = (toMatrixAlgEquiv q).adjugate :=
  QuaternionAlgebra.CartanNumber.cartanToMatrixAlgEquiv_star q

theorem det_toMatrixField {K : Type*} [Field K] [NeZero (2 : K)] (q : CartanNumber K) :
    (toMatrixField q).det = character q :=
  QuaternionAlgebra.CartanNumber.det_toMatrixField q

theorem trace_toMatrixField {K : Type*} [Field K] [NeZero (2 : K)] (q : CartanNumber K) :
    (toMatrixField q).trace = 2 * q.re :=
  QuaternionAlgebra.CartanNumber.trace_toMatrixField q

theorem toMatrixField_star {K : Type*} [Field K] [NeZero (2 : K)] (q : CartanNumber K) :
    toMatrixField (star q) = (toMatrixField q).adjugate :=
  QuaternionAlgebra.CartanNumber.toMatrixField_star q

end MatrixRecall

end Recall

section Spinor

/-- Cartan's quadratic parametrization `ℂ² → ℂ³` of the complex isotropic cone, sending a spinor
`φ = (φ₀, φ₁)` to `(φ₀² - φ₁², i (φ₀² + φ₁²), -2 φ₀ φ₁)`. -/
def isotropicVec (φ : Fin 2 → ℂ) : Fin 3 → ℂ :=
  ![φ 0 ^ 2 - φ 1 ^ 2, Complex.I * (φ 0 ^ 2 + φ 1 ^ 2), -2 * φ 0 * φ 1]

theorem isotropicVec_def (φ : Fin 2 → ℂ) :
    isotropicVec φ = ![φ 0 ^ 2 - φ 1 ^ 2, Complex.I * (φ 0 ^ 2 + φ 1 ^ 2), -2 * φ 0 * φ 1] := by rfl
@[simp, grind =] theorem isotropicVec_apply_zero (φ : Fin 2 → ℂ) :
    isotropicVec φ 0 = φ 0 ^ 2 - φ 1 ^ 2 := by rfl
@[simp, grind =] theorem isotropicVec_apply_one (φ : Fin 2 → ℂ) :
    isotropicVec φ 1 = Complex.I * (φ 0 ^ 2 + φ 1 ^ 2) := by rfl
@[simp, grind =] theorem isotropicVec_apply_two (φ : Fin 2 → ℂ) :
    isotropicVec φ 2 = -2 * φ 0 * φ 1 := by rfl

/-- Every vector in the image of `isotropicVec` lies on the complex null cone
`α₀² + α₁² + α₂² = 0`. -/
theorem sum_sq_isotropicVec (φ : Fin 2 → ℂ) :
    isotropicVec φ 0 ^ 2 + isotropicVec φ 1 ^ 2 + isotropicVec φ 2 ^ 2 = 0 := by
  simp only [isotropicVec_apply_zero, isotropicVec_apply_one, isotropicVec_apply_two]
  linear_combination (φ 0 ^ 2 + φ 1 ^ 2) ^ 2 * Complex.I_sq

/-- Surjectivity of Cartan's spinor parametrization onto `{α ∈ ℂ³ | α₀² + α₁² + α₂² = 0}`. -/
theorem exists_isotropicVec_eq {α : Fin 3 → ℂ} (hα : α 0 ^ 2 + α 1 ^ 2 + α 2 ^ 2 = 0) :
    ∃ φ : Fin 2 → ℂ, isotropicVec φ = α := by
  by_cases h0 : α 0 - Complex.I * α 1 = 0
  · obtain ⟨v, hv⟩ := IsAlgClosed.exists_pow_nat_eq (-α 0) zero_lt_two
    have hα0 : α 0 = Complex.I * α 1 := sub_eq_zero.mp h0
    have hα2 : α 2 = 0 := pow_eq_zero_iff two_ne_zero |>.mp <| by
      linear_combination hα - α 1 ^ 2 * Complex.I_sq - (α 0 + Complex.I * α 1) * h0
    refine ⟨![0, v], ?_⟩
    ext idx; fin_cases idx
    · simp [hv]
    · simp only [Fin.mk_one, isotropicVec_apply_one, Matrix.cons_val_zero, Matrix.cons_val_one,
        ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add, hv, hα0]
      linear_combination -α 1 * Complex.I_sq
    · simp [hα2]
  · obtain ⟨u, hu⟩ := IsAlgClosed.exists_pow_nat_eq ((α 0 - Complex.I * α 1) / 2) zero_lt_two
    have hu_ne : u ≠ 0 := fun hu0 ↦
      h0 (by rw [hu0, zero_pow two_ne_zero] at hu; linear_combination -2 * hu)
    let v : ℂ := -α 2 / (2 * u)
    have huv : 2 * u * v = -α 2 := mul_div_cancel₀ (-α 2) (mul_ne_zero two_ne_zero hu_ne)
    have hv : v ^ 2 = -(α 0 + Complex.I * α 1) / 2 := by
      have hprod : (α 0 - Complex.I * α 1) * (2 * v ^ 2 + (α 0 + Complex.I * α 1)) = 0 := by
        linear_combination
          hα - α 1 ^ 2 * Complex.I_sq + (2 * u * v - α 2) * huv - 4 * v ^ 2 * hu
      exact (mul_eq_zero.mp hprod).elim (fun hc ↦ False.elim (h0 hc)) fun hc ↦ by
        linear_combination hc / 2
    refine ⟨![u, v], ?_⟩
    ext idx; fin_cases idx
    · simp only [Fin.zero_eta, isotropicVec_apply_zero, Matrix.cons_val_zero, Matrix.cons_val_one,
        hu, hv]; ring
    · simp only [Fin.mk_one, isotropicVec_apply_one, Matrix.cons_val_zero, Matrix.cons_val_one,
        hu, hv]; linear_combination -α 1 * Complex.I_sq
    · simp only [Fin.reduceFinMk, isotropicVec_apply_two, Matrix.cons_val_zero,
        Matrix.cons_val_one]; linear_combination -huv

/-- Non-trivial witness on the complex null cone: `(1, i, 0)` is the image of `(1, 0)` under
`isotropicVec` and satisfies `α₀² + α₁² + α₂² = 0`. -/
theorem isotropicVec_unit_witness :
    isotropicVec ![1, 0] = ![1, Complex.I, 0] ∧
      isotropicVec ![1, 0] 0 ^ 2 + isotropicVec ![1, 0] 1 ^ 2 +
        isotropicVec ![1, 0] 2 ^ 2 = 0 := by
  refine ⟨?_, sum_sq_isotropicVec ![1, 0]⟩
  ext idx; fin_cases idx <;> simp

/-- The symplectic `2 × 2` matrix `C = [[0, 1], [-1, 0]]` used in spinor conjugation. -/
def spinorC : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![0, 1], ![-1, 0]]

theorem spinorC_def : spinorC = Matrix.of ![![0, 1], ![-1, 0]] := by rfl
@[simp, grind =] theorem spinorC_apply_zero_zero : spinorC 0 0 = 0 := by rfl
@[simp, grind =] theorem spinorC_apply_zero_one : spinorC 0 1 = 1 := by rfl
@[simp, grind =] theorem spinorC_apply_one_zero : spinorC 1 0 = -1 := by rfl
@[simp, grind =] theorem spinorC_apply_one_one : spinorC 1 1 = 0 := by rfl
@[simp, grind =] theorem spinorC_sq : spinorC ^ 2 = -1 := by
  ext a b; fin_cases a <;> fin_cases b <;> simp [sq, Matrix.mul_apply, Fin.sum_univ_two]
@[simp, grind =] theorem det_spinorC : spinorC.det = 1 := by simp [Matrix.det_fin_two]

/-- Cartan's spinor conjugate `φ̃ = i C φ̄` on `ℂ²`. -/
def spinorConj (φ : Fin 2 → ℂ) : Fin 2 → ℂ := Complex.I • spinorC.mulVec (star φ)
/-- The Castillo–Barrales spinor mate `φ̂ = -C φ̄` on `ℂ²`. -/
def spinorMate (φ : Fin 2 → ℂ) : Fin 2 → ℂ := -spinorC.mulVec (star φ)

theorem spinorConj_def (φ : Fin 2 → ℂ) : spinorConj φ = Complex.I • spinorC.mulVec (star φ) := by
  rfl
theorem spinorMate_def (φ : Fin 2 → ℂ) : spinorMate φ = -spinorC.mulVec (star φ) := by rfl
@[simp, grind =] theorem spinorConj_apply_zero (φ : Fin 2 → ℂ) :
    spinorConj φ 0 = Complex.I * star (φ 1) := by
  simp [spinorConj_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
@[simp, grind =] theorem spinorConj_apply_one (φ : Fin 2 → ℂ) :
    spinorConj φ 1 = -Complex.I * star (φ 0) := by
  simp only [spinorConj_def, Pi.smul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
    Fin.isValue, spinorC_apply_one_zero, Pi.star_apply, neg_mul, one_mul, spinorC_apply_one_one,
    zero_mul, add_zero, smul_eq_mul]; ring
@[simp, grind =] theorem spinorMate_apply_zero (φ : Fin 2 → ℂ) :
    spinorMate φ 0 = -star (φ 1) := by
  simp [spinorMate_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
@[simp, grind =] theorem spinorMate_apply_one (φ : Fin 2 → ℂ) :
    spinorMate φ 1 = star (φ 0) := by
  simp [spinorMate_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
@[simp, grind =] theorem spinorConj_zero : spinorConj 0 = 0 := by ext a; fin_cases a <;> simp
@[simp, grind =] theorem spinorMate_zero : spinorMate 0 = 0 := by ext a; fin_cases a <;> simp

theorem spinorConj_add (φ ψ : Fin 2 → ℂ) : spinorConj (φ + ψ) = spinorConj φ + spinorConj ψ := by
  ext a; fin_cases a <;> simp [mul_add]
theorem spinorMate_add (φ ψ : Fin 2 → ℂ) : spinorMate (φ + ψ) = spinorMate φ + spinorMate ψ := by
  ext a; fin_cases a <;> simp [add_comm]
/-- Applying Cartan's spinor conjugation twice negates the spinor (`φ̃̃ = -φ`). -/
@[simp, grind =] theorem spinorConj_spinorConj (φ : Fin 2 → ℂ) :
    spinorConj (spinorConj φ) = -φ := by ext a; fin_cases a <;> simp [← mul_assoc]
/-- Applying the Castillo–Barrales spinor mate operation twice negates the spinor (`φ̂̂ = -φ`). -/
@[simp, grind =] theorem spinorMate_spinorMate (φ : Fin 2 → ℂ) :
    spinorMate (spinorMate φ) = -φ := by ext a; fin_cases a <;> simp
/-- Relation `φ̃ = -i φ̂` between Cartan's spinor conjugate and the Castillo–Barrales mate. -/
theorem spinorConj_eq_neg_I_smul_spinorMate (φ : Fin 2 → ℂ) :
    spinorConj φ = (-Complex.I) • spinorMate φ := by ext a; fin_cases a <;> simp
/-- Relation `φ̂ = i φ̃` between the Castillo–Barrales spinor mate and Cartan's spinor conjugate. -/
theorem spinorMate_eq_I_smul_spinorConj (φ : Fin 2 → ℂ) :
    spinorMate φ = Complex.I • spinorConj φ := by
  ext a; fin_cases a <;>
    simp only [Fin.zero_eta, Fin.mk_one, spinorMate_apply_zero, spinorMate_apply_one,
      Pi.smul_apply, spinorConj_apply_zero, spinorConj_apply_one, smul_eq_mul]
  · linear_combination -star (φ 1) * Complex.I_sq
  · linear_combination star (φ 0) * Complex.I_sq
/-- Vivarelli's `ℝ`-linear map `ℍ[ℝ] →ₗ[ℝ] (Fin 2 → ℂ)` sending a real quaternion
`q = q₀ + q₁ i + q₂ j + q₃ k` to the spinor `(q₃ + i q₀, q₁ + i q₂)`. -/
def vivarelliToSpinor : ℍ[ℝ] →ₗ[ℝ] (Fin 2 → ℂ) where
  toFun q := ![(q.imK : ℂ) + (q.re : ℂ) * Complex.I, (q.imI : ℂ) + (q.imJ : ℂ) * Complex.I]
  map_add' _ _ := by ext a; fin_cases a <;> simp <;> ring
  map_smul' _ _ := by ext a; fin_cases a <;> simp [Complex.real_smul] <;> ring
theorem vivarelliToSpinor_def (q : ℍ[ℝ]) :
    vivarelliToSpinor q =
      ![(q.imK : ℂ) + (q.re : ℂ) * Complex.I, (q.imI : ℂ) + (q.imJ : ℂ) * Complex.I] := by rfl
@[simp, grind =] theorem vivarelliToSpinor_apply_zero (q : ℍ[ℝ]) :
    vivarelliToSpinor q 0 = (q.imK : ℂ) + (q.re : ℂ) * Complex.I := by rfl
@[simp, grind =] theorem vivarelliToSpinor_apply_one (q : ℍ[ℝ]) :
    vivarelliToSpinor q 1 = (q.imI : ℂ) + (q.imJ : ℂ) * Complex.I := by rfl
/-- Vivarelli's quaternion-to-spinor map is injective. -/
theorem vivarelliToSpinor_injective : Function.Injective vivarelliToSpinor := by
  intro q p h
  have h0 := congrFun h 0; have h1 := congrFun h 1
  simp only [vivarelliToSpinor_apply_zero, vivarelliToSpinor_apply_one] at h0 h1
  exact QuaternionAlgebra.ext (by simpa using congrArg Complex.im h0)
    (by simpa using congrArg Complex.re h1) (by simpa using congrArg Complex.im h1)
    (by simpa using congrArg Complex.re h0)
/-- Özçevik's Cartan-spinor `ℝ`-linear equivalence `CartanNumber ℝ ≃ₗ[ℝ] (Fin 2 → ℂ)` sending
`q = a + b i + c j + d k` to `(a + (c + d / 2) i, (c - d / 2) + b i)`. -/
noncomputable def toSpinor : CartanNumber ℝ ≃ₗ[ℝ] (Fin 2 → ℂ) where
  toFun q := ![(q.re : ℂ) + ((q.imJ + q.imK / 2 : ℝ) : ℂ) * Complex.I,
    ((q.imJ - q.imK / 2 : ℝ) : ℂ) + (q.imI : ℂ) * Complex.I]
  invFun φ := ⟨(φ 0).re, (φ 1).im, ((φ 0).im + (φ 1).re) / 2, (φ 0).im - (φ 1).re⟩
  left_inv q := by
    let φ : Fin 2 → ℂ := ![(q.re : ℂ) + ((q.imJ + q.imK / 2 : ℝ) : ℂ) * Complex.I,
      ((q.imJ - q.imK / 2 : ℝ) : ℂ) + (q.imI : ℂ) * Complex.I]
    have h0re : (φ 0).re = q.re := by simp [φ]
    have h0im : (φ 0).im = q.imJ + q.imK / 2 := by simp [φ]
    have h1re : (φ 1).re = q.imJ - q.imK / 2 := by simp [φ]
    have h1im : (φ 1).im = q.imI := by simp [φ]
    change (⟨(φ 0).re, (φ 1).im, ((φ 0).im + (φ 1).re) / 2, (φ 0).im - (φ 1).re⟩ :
      CartanNumber ℝ) = q
    rw [h0re, h0im, h1re, h1im]; ext <;> ring
  right_inv φ := by
    have hz0 : ((φ 0).im + (φ 1).re) / 2 + ((φ 0).im - (φ 1).re) / 2 = (φ 0).im := by ring
    have hz1 : ((φ 0).im + (φ 1).re) / 2 - ((φ 0).im - (φ 1).re) / 2 = (φ 1).re := by ring
    ext a; fin_cases a <;> simp [hz0, hz1]
  map_add' _ _ := by ext a; fin_cases a <;> simp <;> ring
  map_smul' _ _ := by ext a; fin_cases a <;> simp [Complex.real_smul] <;> ring
theorem toSpinor_def (q : CartanNumber ℝ) :
    toSpinor q = ![(q.re : ℂ) + ((q.imJ + q.imK / 2 : ℝ) : ℂ) * Complex.I,
      ((q.imJ - q.imK / 2 : ℝ) : ℂ) + (q.imI : ℂ) * Complex.I] := by rfl
@[simp, grind =] theorem toSpinor_apply_zero (q : CartanNumber ℝ) :
    toSpinor q 0 = (q.re : ℂ) + ((q.imJ + q.imK / 2 : ℝ) : ℂ) * Complex.I := by rfl
@[simp, grind =] theorem toSpinor_apply_one (q : CartanNumber ℝ) :
    toSpinor q 1 = ((q.imJ - q.imK / 2 : ℝ) : ℂ) + (q.imI : ℂ) * Complex.I := by rfl
@[simp, grind =] theorem toSpinor_symm_apply (φ : Fin 2 → ℂ) :
    toSpinor.symm φ = ⟨(φ 0).re, (φ 1).im, ((φ 0).im + (φ 1).re) / 2, (φ 0).im - (φ 1).re⟩ := by rfl

theorem toSpinor_star_apply_zero (q : CartanNumber ℝ) :
    toSpinor (star q) 0 = (q.re : ℂ) - ((q.imJ + q.imK / 2 : ℝ) : ℂ) * Complex.I := by
  simp only [toSpinor_apply_zero, QuaternionAlgebra.CartanNumber.re_cartanStar,
    QuaternionAlgebra.CartanNumber.imJ_cartanStar,
    QuaternionAlgebra.CartanNumber.imK_cartanStar]
  push_cast; ring
theorem toSpinor_star_apply_one (q : CartanNumber ℝ) :
    toSpinor (star q) 1 = ((-q.imJ + q.imK / 2 : ℝ) : ℂ) - (q.imI : ℂ) * Complex.I := by
  simp only [toSpinor_apply_one, QuaternionAlgebra.CartanNumber.imJ_cartanStar,
    QuaternionAlgebra.CartanNumber.imK_cartanStar,
    QuaternionAlgebra.CartanNumber.imI_cartanStar]
  push_cast; ring
theorem star_toSpinor_apply_zero (q : CartanNumber ℝ) :
    star (toSpinor q) 0 = (q.re : ℂ) - ((q.imJ + q.imK / 2 : ℝ) : ℂ) * Complex.I := by
  simp [sub_eq_add_neg]
theorem star_toSpinor_apply_one (q : CartanNumber ℝ) :
    star (toSpinor q) 1 = ((q.imJ - q.imK / 2 : ℝ) : ℂ) - (q.imI : ℂ) * Complex.I := by
  simp [sub_eq_add_neg]
theorem spinorConj_toSpinor_apply_zero (q : CartanNumber ℝ) :
    spinorConj (toSpinor q) 0 = (q.imI : ℂ) + ((q.imJ - q.imK / 2 : ℝ) : ℂ) * Complex.I := by
  simp only [spinorConj_apply_zero, toSpinor_apply_one, Complex.star_def, map_add,
    Complex.conj_ofReal, map_mul, Complex.conj_I]
  linear_combination -(q.imI : ℂ) * Complex.I_sq
theorem spinorConj_toSpinor_apply_one (q : CartanNumber ℝ) :
    spinorConj (toSpinor q) 1 = -((q.imJ + q.imK / 2 : ℝ) : ℂ) - (q.re : ℂ) * Complex.I := by
  simp only [spinorConj_apply_one, toSpinor_apply_zero, Complex.star_def, map_add,
    Complex.conj_ofReal, map_mul, Complex.conj_I]
  linear_combination ((q.imJ + q.imK / 2 : ℝ) : ℂ) * Complex.I_sq
theorem spinorMate_toSpinor_apply_zero (q : CartanNumber ℝ) :
    spinorMate (toSpinor q) 0 = ((-q.imJ + q.imK / 2 : ℝ) : ℂ) + (q.imI : ℂ) * Complex.I := by
  simp only [spinorMate_apply_zero, toSpinor_apply_one, Complex.star_def, map_add,
    Complex.conj_ofReal, map_mul, Complex.conj_I]; push_cast; ring
theorem spinorMate_toSpinor_apply_one (q : CartanNumber ℝ) :
    spinorMate (toSpinor q) 1 = (q.re : ℂ) - ((q.imJ + q.imK / 2 : ℝ) : ℂ) * Complex.I := by
  simp [sub_eq_add_neg]

/-- Complex-linear extension `CartanNumber ℂ →ₗ[ℂ] (Fin 2 → ℂ)` of Özçevik's Cartan-spinor map,
used to transport complex Binet decompositions to spinor sequences. -/
noncomputable def toSpinorComplex : CartanNumber ℂ →ₗ[ℂ] (Fin 2 → ℂ) where
  toFun q := ![q.re + (q.imJ + q.imK / 2) * Complex.I, (q.imJ - q.imK / 2) + q.imI * Complex.I]
  map_add' _ _ := by ext a; fin_cases a <;> simp <;> ring
  map_smul' _ _ := by ext a; fin_cases a <;> simp <;> ring

theorem toSpinorComplex_def (q : CartanNumber ℂ) :
    toSpinorComplex q =
      ![q.re + (q.imJ + q.imK / 2) * Complex.I, (q.imJ - q.imK / 2) + q.imI * Complex.I] := by rfl
@[simp, grind =] theorem toSpinorComplex_apply_zero (q : CartanNumber ℂ) :
    toSpinorComplex q 0 = q.re + (q.imJ + q.imK / 2) * Complex.I := by rfl
@[simp, grind =] theorem toSpinorComplex_apply_one (q : CartanNumber ℂ) :
    toSpinorComplex q 1 = (q.imJ - q.imK / 2) + q.imI * Complex.I := by rfl
/-- `toSpinorComplex` restricts along `ofReal` to the real Cartan-spinor equivalence `toSpinor`. -/
@[simp, grind =] theorem toSpinorComplex_ofReal (q : CartanNumber ℝ) :
    toSpinorComplex (ofReal q) = toSpinor q := by ext a; fin_cases a <;> simp
/-- `toSpinorComplex` is surjective onto `Fin 2 → ℂ`. -/
theorem toSpinorComplex_surjective : Function.Surjective toSpinorComplex := fun φ ↦
  ⟨ofReal (toSpinor.symm φ), (toSpinorComplex_ofReal _).trans (toSpinor.apply_symm_apply φ)⟩
/-- The `2 × 2` complex matrix `[[φ₀, -φ̄₁], [φ₁, φ̄₀]]` with columns `(φ, spinorMate φ)`
associated to a spinor `φ ∈ ℂ²`. -/
def spinorMatrix (φ : Fin 2 → ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of ![![φ 0, spinorMate φ 0], ![φ 1, spinorMate φ 1]]
theorem spinorMatrix_def (φ : Fin 2 → ℂ) :
    spinorMatrix φ = Matrix.of ![![φ 0, spinorMate φ 0], ![φ 1, spinorMate φ 1]] := by rfl
@[simp, grind =] theorem spinorMatrix_apply_zero_zero (φ : Fin 2 → ℂ) :
    spinorMatrix φ 0 0 = φ 0 := by rfl
@[simp, grind =] theorem spinorMatrix_apply_zero_one (φ : Fin 2 → ℂ) :
    spinorMatrix φ 0 1 = -star (φ 1) := by simp [spinorMatrix_def]
@[simp, grind =] theorem spinorMatrix_apply_one_zero (φ : Fin 2 → ℂ) :
    spinorMatrix φ 1 0 = φ 1 := by rfl
@[simp, grind =] theorem spinorMatrix_apply_one_one (φ : Fin 2 → ℂ) :
    spinorMatrix φ 1 1 = star (φ 0) := by simp [spinorMatrix_def]
/-- Hermitian product `(spinorMatrix φ)ᴴ * spinorMatrix φ = (‖φ₀‖² + ‖φ₁‖²) • 1`. -/
theorem conjTranspose_mul_spinorMatrix (φ : Fin 2 → ℂ) :
    (spinorMatrix φ)ᴴ * spinorMatrix φ =
      ((Complex.normSq (φ 0) + Complex.normSq (φ 1) : ℝ) : ℂ) • 1 := by
  ext a b; fin_cases a <;> fin_cases b <;>
    simp only [Fin.zero_eta, Fin.mk_one, Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue,
      Matrix.conjTranspose_apply, spinorMatrix_apply_zero_zero, spinorMatrix_apply_zero_one,
      spinorMatrix_apply_one_zero, spinorMatrix_apply_one_one, star_neg, star_star,
      Matrix.smul_apply, Matrix.one_apply_eq, Matrix.one_apply_ne, ne_eq, zero_ne_one, one_ne_zero,
      not_false_eq_true, smul_eq_mul, mul_one, mul_zero]
  · rw [Complex.star_def, mul_comm (_ : ℂ) (φ 0), mul_comm (_ : ℂ) (φ 1), Complex.mul_conj,
      Complex.mul_conj, Complex.ofReal_add]
  · ring
  · ring
  · rw [neg_mul_neg, Complex.star_def, Complex.mul_conj, Complex.mul_conj, Complex.ofReal_add,
      add_comm]
/-- Hermitian product `spinorMatrix φ * (spinorMatrix φ)ᴴ = (‖φ₀‖² + ‖φ₁‖²) • 1`. -/
theorem spinorMatrix_mul_conjTranspose (φ : Fin 2 → ℂ) :
    spinorMatrix φ * (spinorMatrix φ)ᴴ =
      ((Complex.normSq (φ 0) + Complex.normSq (φ 1) : ℝ) : ℂ) • 1 := by
  ext a b; fin_cases a <;> fin_cases b <;>
    simp only [Fin.zero_eta, Fin.mk_one, Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue,
      Matrix.conjTranspose_apply, spinorMatrix_apply_zero_zero, spinorMatrix_apply_zero_one,
      spinorMatrix_apply_one_zero, spinorMatrix_apply_one_one, star_neg, star_star,
      Matrix.smul_apply, Matrix.one_apply_eq, Matrix.one_apply_ne, ne_eq, zero_ne_one, one_ne_zero,
      not_false_eq_true, smul_eq_mul, mul_one, mul_zero]
  · rw [neg_mul_neg, Complex.star_def, mul_comm (_ : ℂ) (φ 1), Complex.mul_conj, Complex.mul_conj,
      Complex.ofReal_add]
  · ring
  · ring
  · rw [Complex.star_def, mul_comm (_ : ℂ) (φ 0), Complex.mul_conj, Complex.mul_conj,
      Complex.ofReal_add, add_comm]
/-- Determinant `(spinorMatrix φ).det = ‖φ₀‖² + ‖φ₁‖²`. -/
@[simp, grind =] theorem det_spinorMatrix (φ : Fin 2 → ℂ) :
    (spinorMatrix φ).det = ((Complex.normSq (φ 0) + Complex.normSq (φ 1) : ℝ) : ℂ) := by
  rw [Matrix.det_fin_two]
  simp only [spinorMatrix_apply_zero_zero, spinorMatrix_apply_zero_one,
    spinorMatrix_apply_one_zero, spinorMatrix_apply_one_one, neg_mul, sub_neg_eq_add]
  rw [Complex.star_def, mul_comm (_ : ℂ) (φ 1), Complex.mul_conj, Complex.mul_conj,
    Complex.ofReal_add]
/-- `spinorMatrix φ` belongs to the `2 × 2` complex unitary group `U(2)` if and only if
`Complex.normSq (φ 0) + Complex.normSq (φ 1) = 1`. -/
theorem spinorMatrix_mem_unitaryGroup_iff (φ : Fin 2 → ℂ) :
    spinorMatrix φ ∈ Matrix.unitaryGroup (Fin 2) ℂ ↔
      Complex.normSq (φ 0) + Complex.normSq (φ 1) = 1 := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, spinorMatrix_mul_conjTranspose]
  exact ⟨fun h ↦ by simpa using congrArg (fun M ↦ (M 0 0).re) h,
    fun h ↦ by rw [h, Complex.ofReal_one, one_smul]⟩
/-- The `2 × 2` complex matrix `\hat{Q}` associated to a real Cartan number `q` via Özçevik's
spinor correspondence `toSpinor`. -/
noncomputable def toSpinorMatrix (q : CartanNumber ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  spinorMatrix (toSpinor q)
theorem toSpinorMatrix_def (q : CartanNumber ℝ) :
    toSpinorMatrix q = spinorMatrix (toSpinor q) := by rfl
@[simp, grind =] theorem toSpinorMatrix_apply_zero_zero (q : CartanNumber ℝ) :
    toSpinorMatrix q 0 0 = (q.re : ℂ) + ((q.imJ + q.imK / 2 : ℝ) : ℂ) * Complex.I := by rfl
@[simp, grind =] theorem toSpinorMatrix_apply_zero_one (q : CartanNumber ℝ) :
    toSpinorMatrix q 0 1 = ((q.imK / 2 - q.imJ : ℝ) : ℂ) + (q.imI : ℂ) * Complex.I := by
  simp only [toSpinorMatrix_def, spinorMatrix_apply_zero_one, toSpinor_apply_one,
    Complex.star_def, map_add, Complex.conj_ofReal, map_mul, Complex.conj_I]
  push_cast; ring
@[simp, grind =] theorem toSpinorMatrix_apply_one_zero (q : CartanNumber ℝ) :
    toSpinorMatrix q 1 0 = ((q.imJ - q.imK / 2 : ℝ) : ℂ) + (q.imI : ℂ) * Complex.I := by rfl
@[simp, grind =] theorem toSpinorMatrix_apply_one_one (q : CartanNumber ℝ) :
    toSpinorMatrix q 1 1 = (q.re : ℂ) - ((q.imJ + q.imK / 2 : ℝ) : ℂ) * Complex.I := by
  simp [toSpinorMatrix_def, sub_eq_add_neg]
private lemma normSq_toSpinor_sum (q : CartanNumber ℝ) :
    Complex.normSq (toSpinor q 0) + Complex.normSq (toSpinor q 1) =
      q.re ^ 2 + q.imI ^ 2 + 2 * q.imJ ^ 2 + q.imK ^ 2 / 2 := by
  have hre0 : (toSpinor q 0).re = q.re := by simp
  have him0 : (toSpinor q 0).im = q.imJ + q.imK / 2 := by simp
  have hre1 : (toSpinor q 1).re = q.imJ - q.imK / 2 := by simp
  have him1 : (toSpinor q 1).im = q.imI := by simp
  rw [Complex.normSq_apply (toSpinor q 0), Complex.normSq_apply (toSpinor q 1),
    hre0, him0, hre1, him1]; ring
/-- Determinant of `toSpinorMatrix q` in terms of the real coordinates of `q`. -/
@[simp, grind =] theorem det_toSpinorMatrix (q : CartanNumber ℝ) :
    (toSpinorMatrix q).det =
      ((q.re ^ 2 + q.imI ^ 2 + 2 * q.imJ ^ 2 + q.imK ^ 2 / 2 : ℝ) : ℂ) := by
  rw [toSpinorMatrix_def, det_spinorMatrix, normSq_toSpinor_sum]
/-- `toSpinorMatrix q` is unitary if and only if
`q.re ^ 2 + q.imI ^ 2 + 2 * q.imJ ^ 2 + q.imK ^ 2 / 2 = 1`. -/
theorem toSpinorMatrix_mem_unitaryGroup_iff (q : CartanNumber ℝ) :
    toSpinorMatrix q ∈ Matrix.unitaryGroup (Fin 2) ℂ ↔
      q.re ^ 2 + q.imI ^ 2 + 2 * q.imJ ^ 2 + q.imK ^ 2 / 2 = 1 := by
  rw [toSpinorMatrix_def, spinorMatrix_mem_unitaryGroup_iff, normSq_toSpinor_sum]
/-- Non-trivial unitarity witness: `toSpinorMatrix ⟨0, 1, 0, 0⟩` belongs to `U(2)`. -/
theorem toSpinorMatrix_i_mem_unitaryGroup :
    toSpinorMatrix ⟨0, 1, 0, 0⟩ ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  rw [toSpinorMatrix_mem_unitaryGroup_iff]
  norm_num
end Spinor
end CartanNumber

end Papers.arxiv_2512_07837
