module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anti Maria Aader, Viktor Abramov, Olga
   Liivapuu, "Associative ternary algebras and ternary Lie algebras at cube roots of unity",
   arXiv:2510.23433, https://arxiv.org/abs/2510.23433v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.BilinearMap
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Papers.arxiv_2510_23433.OmegaCommutator
public import Papers.arxiv_2510_23433.SemiheapConstructions
public import Papers.arxiv_2510_23433.StructureConstants
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Basis.Fin
import Mathlib.LinearAlgebra.QuadraticForm.Basic

/-!
# Vector Ternary Algebras `(ℂⁿ, α)` and `(ℂⁿ, h)` and Proposition 3

Formalization of vector ternary algebras and vector ternary `ω`-Lie algebras from
`arXiv:2510.23433v1`, Section 5A (lines 548–586), under standard Lean axioms on canonical
`Mathlib` and `PaperLib` carriers:
- Bilinear form `vecAlpha` (`α(X, Y) = ∑ i, X i * Y i`) and Hermitian form `vecHermitian`
  (`h(X, Y) = ∑ i, X i * star (Y i)`), products `vecMul` and `vecConjMul`, row-matrix
  equivalences `rowMatrixEquivVec{,Ternar,ConjTernar}`, and carriers `VecTernaryAlgebra` and
  `VecConjTernaryAlgebra`.
- Reduced `ω`-commutator `vecOmegaBracket`, `VecOmegaLie ω n`, `BilinVecOmegaLie ω B`,
  `bilinComplexTernaryOmegaLie`, and `bilinVecOmegaLieEquiv` for nondegenerate symmetric `B`.
- Canonical basis `vecStdBasis ω n`, `structureConstants_vecStdBasis`, and Proposition 3
  (`vecOmegaLie_br_stdBasis_*`, `vecPairSubalgebra`, `vecPairSubalgebraEquivTypeII`,
  `vecSubseqSubalgebra`, `vecSubseqSubalgebraEquiv`).

## Source correspondence
`preprint.tex` (`arXiv:2510.23433v1`), Section 5A, lines 548–586.
-/

public section

namespace Papers.arxiv_2510_23433

open Complex BigOperators

/-! ### Part 1: Forms `α`, `h`, Row-Matrix Identification, and Vector Ternary Algebras -/

/-- Complex bilinear form `α(X, Y) = ∑ i, X i * Y i` on `ℂⁿ` (`arXiv:2510.23433v1`, Eq. 35). -/
def vecAlpha {n : ℕ} (X Y : Fin n → ℂ) : ℂ := ∑ i, X i * Y i

/-- Unapplied definitional form of `vecAlpha`. -/
theorem vecAlpha_def {n : ℕ} : (vecAlpha (n := n)) = fun X Y ↦ ∑ i, X i * Y i := by rfl

@[simp] theorem vecAlpha_apply {n : ℕ} (X Y : Fin n → ℂ) :
    vecAlpha X Y = ∑ i, X i * Y i := by rfl

/-- Standard Hermitian form `h(X, Y) = ∑ i, X i * star (Y i)` on `ℂⁿ`. -/
def vecHermitian {n : ℕ} (X Y : Fin n → ℂ) : ℂ := ∑ i, X i * star (Y i)

/-- Unapplied definitional form of `vecHermitian`. -/
theorem vecHermitian_def {n : ℕ} :
    (vecHermitian (n := n)) = fun X Y ↦ ∑ i, X i * star (Y i) := by rfl

@[simp] theorem vecHermitian_apply {n : ℕ} (X Y : Fin n → ℂ) :
    vecHermitian X Y = ∑ i, X i * star (Y i) := by rfl

/-- Complex-trilinear ternary product `X · Y · Z = α(X, Y) • Z` on `ℂⁿ`. -/
def vecMul {n : ℕ} (X Y Z : Fin n → ℂ) : Fin n → ℂ := vecAlpha X Y • Z

/-- Unapplied definitional form of `vecMul`. -/
theorem vecMul_def {n : ℕ} : (vecMul (n := n)) = fun X Y Z ↦ vecAlpha X Y • Z := by rfl

@[simp] theorem vecMul_apply {n : ℕ} (X Y Z : Fin n → ℂ) :
    vecMul X Y Z = vecAlpha X Y • Z := by rfl

/-- Conjugate-linear ternary product `X · Y · Z = h(X, Y) • Z` on `ℂⁿ`. -/
def vecConjMul {n : ℕ} (X Y Z : Fin n → ℂ) : Fin n → ℂ := vecHermitian X Y • Z

/-- Unapplied definitional form of `vecConjMul`. -/
theorem vecConjMul_def {n : ℕ} :
    (vecConjMul (n := n)) = fun X Y Z ↦ vecHermitian X Y • Z := by rfl

@[simp] theorem vecConjMul_apply {n : ℕ} (X Y Z : Fin n → ℂ) :
    vecConjMul X Y Z = vecHermitian X Y • Z := by rfl

/-- `ℂ`-linear equivalence identifying `1 × n` row matrices `Matrix (Fin 1) (Fin n) ℂ` with
vectors `Fin n → ℂ`. -/
def rowMatrixEquivVec (n : ℕ) : Matrix (Fin 1) (Fin n) ℂ ≃ₗ[ℂ] (Fin n → ℂ) where
  toFun A j := A 0 j
  invFun x := Matrix.of fun _ j ↦ x j
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv A := Matrix.ext fun i j ↦ by fin_cases i; rfl
  right_inv _ := rfl

@[simp] theorem rowMatrixEquivVec_apply {n : ℕ} (A : Matrix (Fin 1) (Fin n) ℂ) (j : Fin n) :
    rowMatrixEquivVec n A j = A 0 j := by rfl

@[simp] theorem rowMatrixEquivVec_symm_apply {n : ℕ} (x : Fin n → ℂ) (i : Fin 1) (j : Fin n) :
    (rowMatrixEquivVec n).symm x i j = x j := by rfl

/-- Under `rowMatrixEquivVec`, the `m = 1` rectangular matrix multiplication `rectMatrixMul`
transports to `vecMul`. -/
theorem rowMatrixEquivVec_rectMatrixMul {n : ℕ} (X Y Z : Matrix (Fin 1) (Fin n) ℂ) :
    rowMatrixEquivVec n (rectMatrixMul X Y Z) =
      vecMul (rowMatrixEquivVec n X) (rowMatrixEquivVec n Y) (rowMatrixEquivVec n Z) := by
  ext j
  simp [rectMatrixMul_apply, Matrix.mul_apply, vecMul_apply, vecAlpha_apply, mul_comm]

/-- Under `rowMatrixEquivVec`, the `m = 1` conjugate-linear rectangular multiplication
`rectMatrixConjMul` transports to `vecConjMul`. -/
theorem rowMatrixEquivVec_rectMatrixConjMul {n : ℕ} (X Y Z : Matrix (Fin 1) (Fin n) ℂ) :
    rowMatrixEquivVec n (rectMatrixConjMul X Y Z) =
      vecConjMul (rowMatrixEquivVec n X) (rowMatrixEquivVec n Y) (rowMatrixEquivVec n Z) := by
  ext j
  simp [rectMatrixConjMul_apply, Matrix.mul_apply, vecConjMul_apply, vecHermitian_apply, mul_comm]

/-- Carrier for the vector ternary algebra `(ℂⁿ, α)` without `Ternar` diamond on `Fin n → ℂ`. -/
structure VecTernaryAlgebra (n : ℕ) : Type where
  /-- Wraps a vector `Fin n → ℂ` into `VecTernaryAlgebra n`. -/
  ofVec ::
  /-- Underlying coordinate vector `Fin n → ℂ`. -/
  raw : Fin n → ℂ

/-- Coordinate function coercion `(x : VecTernaryAlgebra n) : Fin n → ℂ`. -/
instance instCoeFunVecTernaryAlgebra (n : ℕ) :
    CoeFun (VecTernaryAlgebra n) (fun _ ↦ Fin n → ℂ) := ⟨fun x ↦ x.raw⟩

namespace VecTernaryAlgebra
variable {n : ℕ}

@[simp] theorem ofVec_apply (v : Fin n → ℂ) (i : Fin n) :
    (ofVec v : VecTernaryAlgebra n) i = v i := by rfl

@[ext] theorem ext {x y : VecTernaryAlgebra n} (h : ∀ i, x i = y i) : x = y := by
  rcases x with ⟨x⟩; rcases y with ⟨y⟩; congr; exact funext h

/-- Additive abelian group structure on `VecTernaryAlgebra n`. -/
instance instAddCommGroup : AddCommGroup (VecTernaryAlgebra n) where
  add x y := ⟨x.raw + y.raw⟩; zero := ⟨0⟩; neg x := ⟨-x.raw⟩; sub x y := ⟨x.raw - y.raw⟩
  nsmul k x := ⟨k • x.raw⟩; zsmul k x := ⟨k • x.raw⟩
  add_assoc _ _ _ := congrArg ofVec (add_assoc _ _ _)
  zero_add _ := congrArg ofVec (zero_add _); add_zero _ := congrArg ofVec (add_zero _)
  nsmul_zero _ := congrArg ofVec (zero_nsmul _); nsmul_succ _ _ := congrArg ofVec (succ_nsmul _ _)
  sub_eq_add_neg _ _ := congrArg ofVec (sub_eq_add_neg _ _)
  zsmul_zero' _ := congrArg ofVec (zero_zsmul _)
  zsmul_succ' _ _ := congrArg ofVec (SubNegMonoid.zsmul_succ' _ _)
  zsmul_neg' _ _ := congrArg ofVec (SubNegMonoid.zsmul_neg' _ _)
  neg_add_cancel _ := congrArg ofVec (neg_add_cancel _)
  add_comm _ _ := congrArg ofVec (add_comm _ _)

/-- Complex vector space structure on `VecTernaryAlgebra n`. -/
instance instModuleComplex : Module ℂ (VecTernaryAlgebra n) where
  smul c x := ⟨c • x.raw⟩; one_smul _ := congrArg ofVec (one_smul _ _)
  mul_smul _ _ _ := congrArg ofVec (mul_assoc _ _ _); smul_zero _ := congrArg ofVec (smul_zero _)
  smul_add _ _ _ := congrArg ofVec (smul_add _ _ _)
  add_smul _ _ _ := congrArg ofVec (add_smul _ _ _); zero_smul _ := congrArg ofVec (zero_smul _ _)

@[simp] theorem zero_apply (i : Fin n) : (0 : VecTernaryAlgebra n) i = 0 := rfl
@[simp] theorem add_apply (x y : VecTernaryAlgebra n) (i : Fin n) : (x + y) i = x i + y i := rfl
@[simp] theorem smul_apply (c : ℂ) (x : VecTernaryAlgebra n) (i : Fin n) :
    (c • x) i = c * x i := rfl

/-- Ternary product `x · y · z = α(x, y) • z` on `VecTernaryAlgebra n`. -/
instance instTernar : Ternar (VecTernaryAlgebra n) where
  br x y z := ⟨vecMul x.raw y.raw z.raw⟩

@[simp] theorem br_apply (x y z : VecTernaryAlgebra n) (i : Fin n) :
    Ternar.br x y z i = vecMul x.raw y.raw z.raw i := rfl

private lemma br_raw (x y z : VecTernaryAlgebra n) :
    (Ternar.br x y z).raw = vecMul x.raw y.raw z.raw := rfl

private lemma vecAlpha_comm (x y : Fin n → ℂ) : vecAlpha x y = vecAlpha y x := by
  simp [vecAlpha_apply, mul_comm]

private lemma vecAlpha_smul_left (c : ℂ) (x y : Fin n → ℂ) :
    vecAlpha (c • x) y = c * vecAlpha x y := by
  simp [vecAlpha_apply, Finset.mul_sum, mul_assoc]

private lemma vecAlpha_smul_right (c : ℂ) (x y : Fin n → ℂ) :
    vecAlpha x (c • y) = c * vecAlpha x y := by
  simp [vecAlpha_apply, Finset.mul_sum, mul_left_comm]

/-- `ComplexTernaryAlgebra` structure on `VecTernaryAlgebra n`. -/
instance instComplexTernaryAlgebra : ComplexTernaryAlgebra (VecTernaryAlgebra n) where
  mul_add_left _ _ _ _ := ext fun _ ↦ by
    simp [vecMul_apply, vecAlpha_apply, add_mul, Finset.sum_add_distrib]
  mul_add_mid _ _ _ _ := ext fun _ ↦ by
    simp [vecMul_apply, vecAlpha_apply, mul_add, Finset.sum_add_distrib, add_mul]
  mul_add_right _ _ _ _ := ext fun _ ↦ by simp [vecMul_apply, mul_add]
  mul_smul_left c x _ _ := ext fun _ ↦ by
    simp only [smul_apply, br_apply, vecMul_apply, Pi.smul_apply, smul_eq_mul]
    rw [show (c • x).raw = c • x.raw from rfl, vecAlpha_smul_left]; ring
  mul_smul_mid c _ y _ := ext fun _ ↦ by
    simp only [smul_apply, br_apply, vecMul_apply, Pi.smul_apply, smul_eq_mul]
    rw [show (c • y).raw = c • y.raw from rfl, vecAlpha_smul_right]; ring
  mul_smul_right _ _ _ _ := ext fun _ ↦ by simp [vecMul_apply]; ring

/-- Second-kind associative `Semiheap` structure on `VecTernaryAlgebra n`. -/
instance instSemiheap : Semiheap (VecTernaryAlgebra n) where
  br_assoc_left _ _ z s _ := ext fun _ ↦ by
    simp only [br_apply, br_raw, vecMul_apply, Pi.smul_apply, smul_eq_mul,
      vecAlpha_smul_left, vecAlpha_smul_right]
    rw [vecAlpha_comm s.raw z.raw]; ring
  br_assoc_right _ _ _ _ _ := ext fun _ ↦ by
    simp only [br_apply, br_raw, vecMul_apply, Pi.smul_apply, smul_eq_mul, vecAlpha_smul_left]
    ring

/-- Left-commutativity `x · y · z = y · x · z` of `VecTernaryAlgebra n`. -/
instance instIsLeftTernaryCommutative : IsLeftTernaryCommutative (VecTernaryAlgebra n) where
  br_left_comm x y _ := ext fun _ ↦ by
    simp only [br_apply, vecMul_apply, Pi.smul_apply, smul_eq_mul, vecAlpha_comm x.raw y.raw]

end VecTernaryAlgebra

/-- `TernarEquiv` identifying `1 × n` rectangular matrices under `rectMatrixTernar (Fin 1) (Fin n)`
with the vector ternary algebra `VecTernaryAlgebra n`. -/
def rowMatrixEquivVecTernar (n : ℕ) :
    @TernarEquiv (Matrix (Fin 1) (Fin n) ℂ) (VecTernaryAlgebra n)
      (rectMatrixTernar (Fin 1) (Fin n)) VecTernaryAlgebra.instTernar :=
  @TernarEquiv.mk (Matrix (Fin 1) (Fin n) ℂ) (VecTernaryAlgebra n)
    (rectMatrixTernar (Fin 1) (Fin n)) VecTernaryAlgebra.instTernar
    { toFun := fun A ↦ VecTernaryAlgebra.ofVec (rowMatrixEquivVec n A)
      invFun := fun x ↦ (rowMatrixEquivVec n).symm x.raw
      left_inv := fun A ↦ (rowMatrixEquivVec n).left_inv A, right_inv := fun _ ↦ rfl }
    fun X Y Z ↦ VecTernaryAlgebra.ext fun j ↦ by
      rw [VecTernaryAlgebra.ofVec_apply, VecTernaryAlgebra.br_apply,
        rectMatrixTernar_br (m := Fin 1) (n := Fin n), ← rectMatrixMul_apply]
      exact congrFun (rowMatrixEquivVec_rectMatrixMul X Y Z) j

/-- Forward evaluation of `rowMatrixEquivVecTernar`. -/
theorem rowMatrixEquivVecTernar_apply (n : ℕ) (A : Matrix (Fin 1) (Fin n) ℂ) (j : Fin n) :
    (@TernarEquiv.toEquiv _ _ (rectMatrixTernar (Fin 1) (Fin n)) _
      (rowMatrixEquivVecTernar n)) A j = A 0 j := by rfl

/-- Inverse evaluation of `rowMatrixEquivVecTernar`. -/
theorem rowMatrixEquivVecTernar_symm_apply (n : ℕ) (x : VecTernaryAlgebra n)
    (i : Fin 1) (j : Fin n) :
    (@TernarEquiv.toEquiv _ _ (rectMatrixTernar (Fin 1) (Fin n)) _
      (rowMatrixEquivVecTernar n)).symm x i j = x j := by rfl

/-- Carrier for the Hermitian vector ternary algebra `(ℂⁿ, h)` without `Ternar` diamond. -/
structure VecConjTernaryAlgebra (n : ℕ) : Type where
  /-- Wraps a vector `Fin n → ℂ` into `VecConjTernaryAlgebra n`. -/
  ofVec ::
  /-- Underlying coordinate vector `Fin n → ℂ`. -/
  raw : Fin n → ℂ

/-- Coordinate function coercion `(x : VecConjTernaryAlgebra n) : Fin n → ℂ`. -/
instance instCoeFunVecConjTernaryAlgebra (n : ℕ) :
    CoeFun (VecConjTernaryAlgebra n) (fun _ ↦ Fin n → ℂ) := ⟨fun x ↦ x.raw⟩

namespace VecConjTernaryAlgebra
variable {n : ℕ}

@[simp] theorem ofVec_apply (v : Fin n → ℂ) (i : Fin n) :
    (ofVec v : VecConjTernaryAlgebra n) i = v i := by rfl

@[ext] theorem ext {x y : VecConjTernaryAlgebra n} (h : ∀ i, x i = y i) : x = y := by
  rcases x with ⟨x⟩; rcases y with ⟨y⟩; congr; exact funext h

/-- Additive abelian group structure on `VecConjTernaryAlgebra n`. -/
instance instAddCommGroup : AddCommGroup (VecConjTernaryAlgebra n) where
  add x y := ⟨x.raw + y.raw⟩; zero := ⟨0⟩; neg x := ⟨-x.raw⟩; sub x y := ⟨x.raw - y.raw⟩
  nsmul k x := ⟨k • x.raw⟩; zsmul k x := ⟨k • x.raw⟩
  add_assoc _ _ _ := congrArg ofVec (add_assoc _ _ _)
  zero_add _ := congrArg ofVec (zero_add _); add_zero _ := congrArg ofVec (add_zero _)
  nsmul_zero _ := congrArg ofVec (zero_nsmul _); nsmul_succ _ _ := congrArg ofVec (succ_nsmul _ _)
  sub_eq_add_neg _ _ := congrArg ofVec (sub_eq_add_neg _ _)
  zsmul_zero' _ := congrArg ofVec (zero_zsmul _)
  zsmul_succ' _ _ := congrArg ofVec (SubNegMonoid.zsmul_succ' _ _)
  zsmul_neg' _ _ := congrArg ofVec (SubNegMonoid.zsmul_neg' _ _)
  neg_add_cancel _ := congrArg ofVec (neg_add_cancel _)
  add_comm _ _ := congrArg ofVec (add_comm _ _)

/-- Complex vector space structure on `VecConjTernaryAlgebra n`. -/
instance instModuleComplex : Module ℂ (VecConjTernaryAlgebra n) where
  smul c x := ⟨c • x.raw⟩; one_smul _ := congrArg ofVec (one_smul _ _)
  mul_smul _ _ _ := congrArg ofVec (mul_assoc _ _ _); smul_zero _ := congrArg ofVec (smul_zero _)
  smul_add _ _ _ := congrArg ofVec (smul_add _ _ _)
  add_smul _ _ _ := congrArg ofVec (add_smul _ _ _); zero_smul _ := congrArg ofVec (zero_smul _ _)

@[simp] theorem zero_apply (i : Fin n) : (0 : VecConjTernaryAlgebra n) i = 0 := rfl
@[simp] theorem add_apply (x y : VecConjTernaryAlgebra n) (i : Fin n) : (x + y) i = x i + y i := rfl
@[simp] theorem smul_apply (c : ℂ) (x : VecConjTernaryAlgebra n) (i : Fin n) :
    (c • x) i = c * x i := rfl

/-- Ternary product `x · y · z = h(x, y) • z` on `VecConjTernaryAlgebra n`. -/
instance instTernar : Ternar (VecConjTernaryAlgebra n) where
  br x y z := ⟨vecConjMul x.raw y.raw z.raw⟩

@[simp] theorem br_apply (x y z : VecConjTernaryAlgebra n) (i : Fin n) :
    Ternar.br x y z i = vecConjMul x.raw y.raw z.raw i := rfl

private lemma br_raw (x y z : VecConjTernaryAlgebra n) :
    (Ternar.br x y z).raw = vecConjMul x.raw y.raw z.raw := rfl

private lemma star_vecHermitian (x y : Fin n → ℂ) :
    star (vecHermitian x y) = vecHermitian y x := by simp [vecHermitian_apply, mul_comm]

private lemma vecHermitian_smul_left (c : ℂ) (x y : Fin n → ℂ) :
    vecHermitian (c • x) y = c * vecHermitian x y := by
  simp [vecHermitian_apply, Finset.mul_sum, mul_assoc]

private lemma vecHermitian_smul_right (c : ℂ) (x y : Fin n → ℂ) :
    vecHermitian x (c • y) = star c * vecHermitian x y := by
  simp [vecHermitian_apply, Finset.mul_sum, mul_left_comm]

/-- `ConjLinearTernaryAlgebra` structure on `VecConjTernaryAlgebra n`. -/
instance instConjLinearTernaryAlgebra :
    ConjLinearTernaryAlgebra (VecConjTernaryAlgebra n) where
  mul_add_left _ _ _ _ := ext fun _ ↦ by
    simp [vecConjMul_apply, vecHermitian_apply, add_mul, Finset.sum_add_distrib]
  mul_add_mid _ _ _ _ := ext fun _ ↦ by
    simp [vecConjMul_apply, vecHermitian_apply, mul_add, Finset.sum_add_distrib, add_mul]
  mul_add_right _ _ _ _ := ext fun _ ↦ by simp [vecConjMul_apply, mul_add]
  mul_smul_left c x _ _ := ext fun _ ↦ by
    simp only [smul_apply, br_apply, vecConjMul_apply, Pi.smul_apply, smul_eq_mul]
    rw [show (c • x).raw = c • x.raw from rfl, vecHermitian_smul_left]; ring
  mul_smul_mid c _ y _ := ext fun _ ↦ by
    simp only [smul_apply, br_apply, vecConjMul_apply, Pi.smul_apply, smul_eq_mul]
    rw [show (c • y).raw = c • y.raw from rfl, vecHermitian_smul_right]; ring
  mul_smul_right _ _ _ _ := ext fun _ ↦ by simp [vecConjMul_apply]; ring

/-- Second-kind associative `Semiheap` structure on `VecConjTernaryAlgebra n`. -/
instance instSemiheap : Semiheap (VecConjTernaryAlgebra n) where
  br_assoc_left _ _ _ _ _ := ext fun _ ↦ by
    simp only [br_apply, br_raw, vecConjMul_apply, Pi.smul_apply, smul_eq_mul,
      vecHermitian_smul_left, vecHermitian_smul_right, star_vecHermitian]; ring
  br_assoc_right _ _ _ _ _ := ext fun _ ↦ by
    simp only [br_apply, br_raw, vecConjMul_apply, Pi.smul_apply, smul_eq_mul,
      vecHermitian_smul_left]; ring

end VecConjTernaryAlgebra

/-- `TernarEquiv` identifying `1 × n` rectangular matrices under
`rectMatrixConjTernar (Fin 1) (Fin n)` with the Hermitian vector ternary algebra
`VecConjTernaryAlgebra n`. -/
def rowMatrixEquivVecConjTernar (n : ℕ) :
    @TernarEquiv (Matrix (Fin 1) (Fin n) ℂ) (VecConjTernaryAlgebra n)
      (rectMatrixConjTernar (Fin 1) (Fin n)) VecConjTernaryAlgebra.instTernar :=
  @TernarEquiv.mk (Matrix (Fin 1) (Fin n) ℂ) (VecConjTernaryAlgebra n)
    (rectMatrixConjTernar (Fin 1) (Fin n)) VecConjTernaryAlgebra.instTernar
    { toFun := fun A ↦ VecConjTernaryAlgebra.ofVec (rowMatrixEquivVec n A)
      invFun := fun x ↦ (rowMatrixEquivVec n).symm x.raw
      left_inv := fun A ↦ (rowMatrixEquivVec n).left_inv A, right_inv := fun _ ↦ rfl }
    fun X Y Z ↦ VecConjTernaryAlgebra.ext fun j ↦ by
      rw [VecConjTernaryAlgebra.ofVec_apply, VecConjTernaryAlgebra.br_apply,
        rectMatrixConjTernar_br (m := Fin 1) (n := Fin n), ← rectMatrixConjMul_apply]
      exact congrFun (rowMatrixEquivVec_rectMatrixConjMul X Y Z) j

/-- Forward evaluation of `rowMatrixEquivVecConjTernar`. -/
theorem rowMatrixEquivVecConjTernar_apply (n : ℕ) (A : Matrix (Fin 1) (Fin n) ℂ) (j : Fin n) :
    (@TernarEquiv.toEquiv _ _ (rectMatrixConjTernar (Fin 1) (Fin n)) _
      (rowMatrixEquivVecConjTernar n)) A j = A 0 j := by rfl

/-- Inverse evaluation of `rowMatrixEquivVecConjTernar`. -/
theorem rowMatrixEquivVecConjTernar_symm_apply (n : ℕ) (x : VecConjTernaryAlgebra n)
    (i : Fin 1) (j : Fin n) :
    (@TernarEquiv.toEquiv _ _ (rectMatrixConjTernar (Fin 1) (Fin n)) _
      (rowMatrixEquivVecConjTernar n)).symm x i j = x j := by rfl

/-! ### Part 2: Reduced `ω`-Commutator `VecOmegaLie` and Bilinear Form Uniqueness -/

/-- Reduced ternary `ω`-commutator bracket on `ℂⁿ` (`arXiv:2510.23433v1`, Eq. 37):
`[X, Y, Z] = α(Z, X) • Y + ω • α(X, Y) • Z + star ω • α(Y, Z) • X`. -/
def vecOmegaBracket {n : ℕ} (ω : ℂ) (X Y Z : Fin n → ℂ) : Fin n → ℂ :=
  vecAlpha Z X • Y + ω • (vecAlpha X Y • Z) + star ω • (vecAlpha Y Z • X)

/-- Unapplied definitional form of `vecOmegaBracket`. -/
theorem vecOmegaBracket_def {n : ℕ} (ω : ℂ) :
    (vecOmegaBracket (n := n) ω) =
      fun X Y Z ↦ vecAlpha Z X • Y + ω • (vecAlpha X Y • Z) + star ω • (vecAlpha Y Z • X) := by
  rfl

@[simp] theorem vecOmegaBracket_apply {n : ℕ} (ω : ℂ) (X Y Z : Fin n → ℂ) :
    vecOmegaBracket ω X Y Z =
      vecAlpha Z X • Y + ω • (vecAlpha X Y • Z) + star ω • (vecAlpha Y Z • X) := by
  rfl

/-- Carrier for the vector ternary `ω`-Lie algebra `VecOmegaLie ω n` (`ℂⁿ` with Eq. 37). -/
structure VecOmegaLie (ω : ℂ) (n : ℕ) : Type where
  /-- Wraps a vector `Fin n → ℂ` into `VecOmegaLie ω n`. -/
  ofVec ::
  /-- Underlying coordinate vector `Fin n → ℂ`. -/
  raw : Fin n → ℂ

/-- Coordinate function coercion `(x : VecOmegaLie ω n) : Fin n → ℂ`. -/
instance instCoeFunVecOmegaLie (ω : ℂ) (n : ℕ) :
    CoeFun (VecOmegaLie ω n) (fun _ ↦ Fin n → ℂ) := ⟨fun x ↦ x.raw⟩

namespace VecOmegaLie
variable {ω : ℂ} {n : ℕ}

@[simp] theorem ofVec_apply (v : Fin n → ℂ) (i : Fin n) :
    (ofVec v : VecOmegaLie ω n) i = v i := by rfl

@[ext] theorem ext {x y : VecOmegaLie ω n} (h : ∀ i, x i = y i) : x = y := by
  rcases x with ⟨x⟩; rcases y with ⟨y⟩; congr; exact funext h

/-- Additive abelian group structure on `VecOmegaLie ω n`. -/
instance instAddCommGroup : AddCommGroup (VecOmegaLie ω n) where
  add x y := ⟨x.raw + y.raw⟩; zero := ⟨0⟩; neg x := ⟨-x.raw⟩; sub x y := ⟨x.raw - y.raw⟩
  nsmul k x := ⟨k • x.raw⟩; zsmul k x := ⟨k • x.raw⟩
  add_assoc _ _ _ := congrArg ofVec (add_assoc _ _ _)
  zero_add _ := congrArg ofVec (zero_add _); add_zero _ := congrArg ofVec (add_zero _)
  nsmul_zero _ := congrArg ofVec (zero_nsmul _); nsmul_succ _ _ := congrArg ofVec (succ_nsmul _ _)
  sub_eq_add_neg _ _ := congrArg ofVec (sub_eq_add_neg _ _)
  zsmul_zero' _ := congrArg ofVec (zero_zsmul _)
  zsmul_succ' _ _ := congrArg ofVec (SubNegMonoid.zsmul_succ' _ _)
  zsmul_neg' _ _ := congrArg ofVec (SubNegMonoid.zsmul_neg' _ _)
  neg_add_cancel _ := congrArg ofVec (neg_add_cancel _)
  add_comm _ _ := congrArg ofVec (add_comm _ _)

/-- Complex vector space structure on `VecOmegaLie ω n`. -/
instance instModuleComplex : Module ℂ (VecOmegaLie ω n) where
  smul c x := ⟨c • x.raw⟩; one_smul _ := congrArg ofVec (one_smul _ _)
  mul_smul _ _ _ := congrArg ofVec (mul_assoc _ _ _); smul_zero _ := congrArg ofVec (smul_zero _)
  smul_add _ _ _ := congrArg ofVec (smul_add _ _ _)
  add_smul _ _ _ := congrArg ofVec (add_smul _ _ _); zero_smul _ := congrArg ofVec (zero_smul _ _)

@[simp] theorem zero_apply (i : Fin n) : (0 : VecOmegaLie ω n) i = 0 := rfl
@[simp] theorem add_apply (x y : VecOmegaLie ω n) (i : Fin n) : (x + y) i = x i + y i := rfl
@[simp] theorem smul_apply (c : ℂ) (x : VecOmegaLie ω n) (i : Fin n) :
    (c • x) i = c * x i := rfl

@[simp] theorem sum_apply {ι : Type*} (s : Finset ι) (f : ι → VecOmegaLie ω n)
    (i : Fin n) : (∑ a ∈ s, f a) i = ∑ a ∈ s, f a i := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert _ _ ha ih => simp [Finset.sum_insert ha, ih]

/-- Finite-dimensionality of `VecOmegaLie ω n` over `ℂ`. -/
instance instFiniteDimensional : FiniteDimensional ℂ (VecOmegaLie ω n) :=
  Module.Finite.equiv (M := Fin n → ℂ) (N := VecOmegaLie ω n)
    { toFun := ofVec, invFun := fun x ↦ x.raw, map_add' := fun _ _ ↦ rfl,
      map_smul' := fun _ _ ↦ rfl, left_inv := fun _ ↦ rfl, right_inv := fun ⟨_⟩ ↦ rfl }

/-- Reduced ternary `ω`-commutator bracket on `VecOmegaLie ω n`. -/
instance instTernar : Ternar (VecOmegaLie ω n) where
  br x y z := ⟨vecOmegaBracket ω x.raw y.raw z.raw⟩

@[simp] theorem br_apply (x y z : VecOmegaLie ω n) (i : Fin n) :
    Ternar.br x y z i = vecOmegaBracket ω x.raw y.raw z.raw i := rfl

end VecOmegaLie

/-- `vecOmegaBracket` equals `truncatedOmegaCommutator ω` on `VecTernaryAlgebra n`. -/
theorem vecOmegaBracket_eq_truncatedOmegaCommutator {n : ℕ} (ω : ℂ) (X Y Z : Fin n → ℂ) :
    (⟨vecOmegaBracket ω X Y Z⟩ : VecTernaryAlgebra n) =
      truncatedOmegaCommutator ω ⟨X⟩ ⟨Y⟩ ⟨Z⟩ := by
  rw [truncatedOmegaCommutator_apply]; ext i; simp [vecOmegaBracket_apply, vecMul_apply]

@[instance_reducible]
private noncomputable def omegaLieOfLeftCommEquiv {ω : ℂ} {L A : Type*}
    [AddCommGroup L] [Module ℂ L] [Ternar L] [AddCommGroup A] [Module ℂ A]
    [instC : ComplexTernaryAlgebra A] [instSec : IsSecondKindAssoc A]
    [instLeft : IsLeftTernaryCommutative A] (hω : IsPrimitiveRoot ω 3) (e : L ≃ₗ[ℂ] A)
    (hbr : ∀ x y z : L, e (Ternar.br x y z) = truncatedOmegaCommutator ω (e x) (e y) (e z)) :
    ComplexTernaryOmegaLieAlgebra ω L :=
  let instT : TernaryAlgebra A := @instTernaryAlgebraOfComplex A _ _ instC
  let hneg := truncatedOmegaCommutator_eq_neg_omegaCommutator (A := A) hω
  { isPrimitiveRoot_omega := hω
    br_add_left _ _ _ _ := e.injective <| by
      simp only [map_add, hbr, hneg, omegaCommutator_add_left, neg_add]
    br_add_mid _ _ _ _ := e.injective <| by
      simp only [map_add, hbr, hneg, omegaCommutator_add_mid, neg_add]
    br_add_right _ _ _ _ := e.injective <| by
      simp only [map_add, hbr, hneg, omegaCommutator_add_right, neg_add]
    br_real_smul_left _ _ _ _ := e.injective <| by
      simp only [map_smul, hbr, hneg, omegaCommutator_real_smul_left, smul_neg]
    br_real_smul_mid _ _ _ _ := e.injective <| by
      simp only [map_smul, hbr, hneg, omegaCommutator_real_smul_mid, smul_neg]
    br_real_smul_right _ _ _ _ := e.injective <| by
      simp only [map_smul, hbr, hneg, omegaCommutator_real_smul_right, smul_neg]
    br_omega_symm _ _ _ := e.injective <| by
      simp only [map_smul, hbr]; exact truncatedOmegaCommutator_omega_symm hω _ _ _
    br_omega_conj_symm _ _ _ := e.injective <| by
      simp only [map_smul, hbr]; exact truncatedOmegaCommutator_omega_conj_symm hω _ _ _
    ga15_identity a b c d e' := e.injective <| by
      have hga : e (ga15Sum Ternar.br a b c d e') =
          ga15Sum (truncatedOmegaCommutator ω) (e a) (e b) (e c) (e d) (e e') := by
        simp only [ga15Sum_apply, ga15FourSum_apply, map_add, hbr]
      rw [hga, map_zero]
      exact @ga15Sum_truncatedOmegaCommutator_eq_zero_of_isSecondKindAssoc ω A _ _ instT instLeft
        instSec hω (e a) (e b) (e c) (e d) (e e')
    br_smul_left _ _ _ _ := e.injective <| by
      simp only [map_smul, hbr, hneg, omegaCommutator_smul_left, smul_neg]
    br_smul_mid _ _ _ _ := e.injective <| by
      simp only [map_smul, hbr, hneg, omegaCommutator_smul_mid, smul_neg]
    br_smul_right _ _ _ _ := e.injective <| by
      simp only [map_smul, hbr, hneg, omegaCommutator_smul_right, smul_neg] }

/-- Vector ternary `ω`-Lie algebra structure on `VecOmegaLie ω n` induced by `VecTernaryAlgebra n`
and `truncatedOmegaCommutator`. -/
@[instance_reducible]
noncomputable def vecComplexTernaryOmegaLie {ω : ℂ} (hω : IsPrimitiveRoot ω 3) (n : ℕ) :
    ComplexTernaryOmegaLieAlgebra ω (VecOmegaLie ω n) :=
  omegaLieOfLeftCommEquiv hω
    { toFun := fun x : VecOmegaLie ω n ↦ (⟨x.raw⟩ : VecTernaryAlgebra n)
      invFun := fun y ↦ ⟨y.raw⟩, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl,
      left_inv := fun ⟨_⟩ ↦ rfl, right_inv := fun ⟨_⟩ ↦ rfl }
    fun x y z ↦ vecOmegaBracket_eq_truncatedOmegaCommutator ω x.raw y.raw z.raw

/-- Carrier for `ℂⁿ` equipped with the reduced ternary `ω`-commutator associated with an
arbitrary bilinear form `B : LinearMap.BilinForm ℂ (Fin n → ℂ)`. -/
structure BilinVecOmegaLie (ω : ℂ) {n : ℕ} (B : LinearMap.BilinForm ℂ (Fin n → ℂ)) : Type where
  /-- Wraps a vector `Fin n → ℂ` into `BilinVecOmegaLie ω B`. -/
  ofVec ::
  /-- Underlying coordinate vector `Fin n → ℂ`. -/
  raw : Fin n → ℂ

/-- Coordinate function coercion `(x : BilinVecOmegaLie ω B) : Fin n → ℂ`. -/
instance instCoeFunBilinVecOmegaLie (ω : ℂ) {n : ℕ} (B : LinearMap.BilinForm ℂ (Fin n → ℂ)) :
    CoeFun (BilinVecOmegaLie ω B) (fun _ ↦ Fin n → ℂ) := ⟨fun x ↦ x.raw⟩

namespace BilinVecOmegaLie
variable {ω : ℂ} {n : ℕ} {B : LinearMap.BilinForm ℂ (Fin n → ℂ)}

@[simp] theorem ofVec_apply (v : Fin n → ℂ) (i : Fin n) :
    (ofVec v : BilinVecOmegaLie ω B) i = v i := by rfl

@[ext] theorem ext {x y : BilinVecOmegaLie ω B} (h : ∀ i, x i = y i) : x = y := by
  rcases x with ⟨x⟩; rcases y with ⟨y⟩; congr; exact funext h

/-- Additive abelian group structure on `BilinVecOmegaLie ω B`. -/
instance instAddCommGroup : AddCommGroup (BilinVecOmegaLie ω B) where
  add x y := ⟨x.raw + y.raw⟩; zero := ⟨0⟩; neg x := ⟨-x.raw⟩; sub x y := ⟨x.raw - y.raw⟩
  nsmul k x := ⟨k • x.raw⟩; zsmul k x := ⟨k • x.raw⟩
  add_assoc _ _ _ := congrArg ofVec (add_assoc _ _ _)
  zero_add _ := congrArg ofVec (zero_add _); add_zero _ := congrArg ofVec (add_zero _)
  nsmul_zero _ := congrArg ofVec (zero_nsmul _); nsmul_succ _ _ := congrArg ofVec (succ_nsmul _ _)
  sub_eq_add_neg _ _ := congrArg ofVec (sub_eq_add_neg _ _)
  zsmul_zero' _ := congrArg ofVec (zero_zsmul _)
  zsmul_succ' _ _ := congrArg ofVec (SubNegMonoid.zsmul_succ' _ _)
  zsmul_neg' _ _ := congrArg ofVec (SubNegMonoid.zsmul_neg' _ _)
  neg_add_cancel _ := congrArg ofVec (neg_add_cancel _)
  add_comm _ _ := congrArg ofVec (add_comm _ _)

/-- Complex vector space structure on `BilinVecOmegaLie ω B`. -/
instance instModuleComplex : Module ℂ (BilinVecOmegaLie ω B) where
  smul c x := ⟨c • x.raw⟩; one_smul _ := congrArg ofVec (one_smul _ _)
  mul_smul _ _ _ := congrArg ofVec (mul_assoc _ _ _); smul_zero _ := congrArg ofVec (smul_zero _)
  smul_add _ _ _ := congrArg ofVec (smul_add _ _ _)
  add_smul _ _ _ := congrArg ofVec (add_smul _ _ _); zero_smul _ := congrArg ofVec (zero_smul _ _)

@[simp] theorem zero_apply (i : Fin n) : (0 : BilinVecOmegaLie ω B) i = 0 := rfl
@[simp] theorem add_apply (x y : BilinVecOmegaLie ω B) (i : Fin n) : (x + y) i = x i + y i := rfl
@[simp] theorem smul_apply (c : ℂ) (x : BilinVecOmegaLie ω B) (i : Fin n) :
    (c • x) i = c * x i := rfl

/-- Reduced ternary `ω`-commutator bracket on `BilinVecOmegaLie ω B`. -/
instance instTernar : Ternar (BilinVecOmegaLie ω B) where
  br x y z :=
    ⟨B z.raw x.raw • y.raw + ω • (B x.raw y.raw • z.raw) + star ω • (B y.raw z.raw • x.raw)⟩

@[simp] theorem br_apply (x y z : BilinVecOmegaLie ω B) (i : Fin n) :
    Ternar.br x y z i =
      B z.raw x.raw * y i + ω * (B x.raw y.raw * z i) + star ω * (B y.raw z.raw * x i) := rfl

end BilinVecOmegaLie

/-- `ComplexTernaryOmegaLieAlgebra` structure on `BilinVecOmegaLie ω B` for any symmetric
bilinear form `B` on `ℂⁿ`. -/
@[instance_reducible]
noncomputable def bilinComplexTernaryOmegaLie {ω : ℂ} (hω : IsPrimitiveRoot ω 3) {n : ℕ}
    (B : LinearMap.BilinForm ℂ (Fin n → ℂ)) (hsym : ∀ x y : Fin n → ℂ, B x y = B y x) :
    ComplexTernaryOmegaLieAlgebra ω (BilinVecOmegaLie ω B) :=
  let instAlg : ComplexTernaryAlgebra (Fin n → ℂ) :=
    { br := fun x y z ↦ B x y • z
      mul_add_left x₁ x₂ y z := by
        change B (x₁ + x₂) y • z = B x₁ y • z + B x₂ y • z
        rw [map_add, LinearMap.add_apply, add_smul]
      mul_add_mid x y₁ y₂ z := by
        change B x (y₁ + y₂) • z = B x y₁ • z + B x y₂ • z; rw [map_add, add_smul]
      mul_add_right x y z₁ z₂ := by
        change B x y • (z₁ + z₂) = B x y • z₁ + B x y • z₂; rw [smul_add]
      mul_smul_left c x y z := by
        change B (c • x) y • z = c • (B x y • z)
        rw [map_smul, LinearMap.smul_apply, smul_eq_mul, smul_smul]
      mul_smul_mid c x y z := by
        change B x (c • y) • z = c • (B x y • z); rw [map_smul, smul_eq_mul, smul_smul]
      mul_smul_right c x y z := by
        change B x y • (c • z) = c • (B x y • z); rw [smul_comm] }
  let instSec : @IsSecondKindAssoc (Fin n → ℂ) instAlg.toTernar :=
    @IsSecondKindAssoc.mk (Fin n → ℂ) instAlg.toTernar
      (fun x y z s t ↦ by
        change B (B x y • z) s • t = B x (B s z • y) • t
        simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]; rw [hsym s z, mul_comm (B z s)])
      (fun x y z s t ↦ by
        change B (B x y • z) s • t = B x y • (B z s • t)
        simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, smul_smul])
  let instLeft : @IsLeftTernaryCommutative (Fin n → ℂ) instAlg.toTernar :=
    @IsLeftTernaryCommutative.mk (Fin n → ℂ) instAlg.toTernar fun x y z ↦ by
      change B x y • z = B y x • z; rw [hsym x y]
  @omegaLieOfLeftCommEquiv ω (BilinVecOmegaLie ω B) (Fin n → ℂ) _ _ _ _ _ instAlg instSec
    instLeft hω
    { toFun := fun x ↦ x.raw, invFun := BilinVecOmegaLie.ofVec, map_add' := fun _ _ ↦ rfl,
      map_smul' := fun _ _ ↦ rfl, left_inv := fun ⟨_⟩ ↦ rfl, right_inv := fun _ ↦ rfl }
    fun x y z ↦ by rw [truncatedOmegaCommutator_apply]; rfl

private lemma vecAlpha_eq_of_orthonormal {n : ℕ} (v : Module.Basis (Fin n) ℂ (Fin n → ℂ))
    (B : LinearMap.BilinForm ℂ (Fin n → ℂ)) (hdiag : ∀ i, B (v i) (v i) = 1)
    (horth : ∀ i j, i ≠ j → B (v i) (v j) = 0) (x y : Fin n → ℂ) :
    B x y = vecAlpha (fun i ↦ v.repr x i) (fun i ↦ v.repr y i) := by
  calc B x y
    _ = B (∑ i, v.repr x i • v i) y := by conv_lhs => rw [← v.sum_repr x]
    _ = ∑ i, v.repr x i * B (v i) y := by
        simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
    _ = ∑ i, v.repr x i * ∑ j, v.repr y j * B (v i) (v j) := Finset.sum_congr rfl fun i _ ↦ by
        conv_lhs => rw [← v.sum_repr y]; simp only [map_sum, map_smul, smul_eq_mul]
    _ = vecAlpha (fun i ↦ v.repr x i) (fun i ↦ v.repr y i) := Finset.sum_congr rfl fun i _ ↦ by
        rw [Finset.sum_eq_single i (fun j _ hji ↦ by rw [horth i j hji.symm, mul_zero])
          (fun hi ↦ absurd (Finset.mem_univ i) hi), hdiag i, mul_one]

/-- **Uniqueness under Nondegenerate Symmetric Bilinear Forms (`preprint.tex:572–574`)**:
For any symmetric nondegenerate complex bilinear form `B` on `ℂⁿ`, the reduced ternary
`ω`-commutator algebra `BilinVecOmegaLie ω B` is `ComplexTernaryOmegaLieEquiv` to
`VecOmegaLie ω n`. -/
noncomputable def bilinVecOmegaLieEquiv (ω : ℂ) {n : ℕ}
    (B : LinearMap.BilinForm ℂ (Fin n → ℂ)) (hsym : ∀ x y : Fin n → ℂ, B x y = B y x)
    (hnd : ∀ x : Fin n → ℂ, (∀ y : Fin n → ℂ, B x y = 0) → x = 0) :
    ComplexTernaryOmegaLieEquiv (BilinVecOmegaLie ω B) (VecOmegaLie ω n) := by
  have hBsym : LinearMap.IsSymm B := LinearMap.IsSymm.mk fun x y ↦ hsym x y
  let hEx := LinearMap.BilinForm.exists_orthogonal_basis hBsym
  let v₀ := Classical.choose hEx
  have hv₀ := Classical.choose_spec hEx
  let v₁ : Module.Basis (Fin n) ℂ (Fin n → ℂ) := v₀.reindex (finCongr (Module.finrank_fin_fun ℂ))
  have horth₁ : ∀ i j : Fin n, i ≠ j → B (v₁ i) (v₁ j) = 0 := fun i j hij ↦ by
    dsimp only [v₁]; rw [Module.Basis.reindex_apply, Module.Basis.reindex_apply]
    exact hv₀ ((finCongr (Module.finrank_fin_fun ℂ)).symm.injective.ne hij)
  have hBnd : B.Nondegenerate := (LinearMap.BilinForm.nondegenerate_iff_ker_eq_bot).mpr
    ((LinearMap.ker_eq_bot').mpr fun x hx ↦ hnd x fun y ↦ congrFun (congrArg DFunLike.coe hx) y)
  have hdet : ((LinearMap.BilinForm.toMatrix v₁) B).det ≠ 0 :=
    (LinearMap.BilinForm.nondegenerate_iff_det_ne_zero v₁).mp hBnd
  have hmat : LinearMap.BilinForm.toMatrix v₁ B = Matrix.diagonal fun i ↦ B (v₁ i) (v₁ i) := by
    ext i j; rw [LinearMap.BilinForm.toMatrix_apply, Matrix.diagonal_apply]
    split_ifs with hij <;> [rw [hij]; exact horth₁ i j hij]
  rw [hmat, Matrix.det_diagonal] at hdet
  have hdiag_ne : ∀ i : Fin n, B (v₁ i) (v₁ i) ≠ 0 := fun i hi ↦
    hdet (Finset.prod_eq_zero (Finset.mem_univ i) hi)
  have hsq : ∀ i : Fin n, ∃ s : ℂ, (B (v₁ i) (v₁ i))⁻¹ = s * s := fun i ↦
    IsAlgClosed.isSquare (k := ℂ) (B (v₁ i) (v₁ i))⁻¹
  let w : Fin n → ℂˣ := fun i ↦ Units.mk0 (Classical.choose (hsq i)) fun hs0 ↦
    inv_ne_zero (hdiag_ne i) (by have h := Classical.choose_spec (hsq i); rwa [hs0, mul_zero] at h)
  let v : Module.Basis (Fin n) ℂ (Fin n → ℂ) := v₁.unitsSMul w
  have hv_diag : ∀ i : Fin n, B (v i) (v i) = 1 := fun i ↦ by
    have hsp := Classical.choose_spec (hsq i)
    simp only [v, Module.Basis.unitsSMul_apply, Units.smul_def, w, Units.val_mk0,
      map_smul, LinearMap.smul_apply, smul_eq_mul]
    rw [← mul_assoc, ← hsp, inv_mul_cancel₀ (hdiag_ne i)]
  have hv_orth : ∀ i j : Fin n, i ≠ j → B (v i) (v j) = 0 := fun i j hij ↦ by
    simp only [v, Module.Basis.unitsSMul_apply, Units.smul_def, map_smul,
      LinearMap.smul_apply, smul_eq_mul, horth₁ i j hij, mul_zero]
  let eL : BilinVecOmegaLie ω B ≃ₗ[ℂ] VecOmegaLie ω n :=
    { toFun := fun x ↦ ⟨fun i ↦ v.repr x.raw i⟩, invFun := fun y ↦ ⟨∑ i, y.raw i • v i⟩
      map_add' := fun x₁ x₂ ↦ VecOmegaLie.ext fun i ↦ by
        change v.repr (x₁.raw + x₂.raw) i = _; simp
      map_smul' := fun c x ↦ VecOmegaLie.ext fun i ↦ by
        change v.repr (c • x.raw) i = _; simp
      left_inv := fun x ↦ BilinVecOmegaLie.ext fun j ↦ congrFun (v.sum_repr x.raw) j
      right_inv := fun y ↦ VecOmegaLie.ext fun i ↦ by
        change v.repr (∑ j, y.raw j • v j) i = y.raw i
        simp [map_sum, map_smul, Module.Basis.repr_self, Finsupp.single_apply] }
  refine { eL with map_br' := fun x y z ↦ VecOmegaLie.ext fun i ↦ ?_ }
  have hBxy : B x.raw y.raw = vecAlpha (fun j ↦ v.repr x.raw j) (fun j ↦ v.repr y.raw j) :=
    vecAlpha_eq_of_orthonormal v B hv_diag hv_orth x.raw y.raw
  have hByz : B y.raw z.raw = vecAlpha (fun j ↦ v.repr y.raw j) (fun j ↦ v.repr z.raw j) :=
    vecAlpha_eq_of_orthonormal v B hv_diag hv_orth y.raw z.raw
  have hBzx : B z.raw x.raw = vecAlpha (fun j ↦ v.repr z.raw j) (fun j ↦ v.repr x.raw j) :=
    vecAlpha_eq_of_orthonormal v B hv_diag hv_orth z.raw x.raw
  change v.repr (B z.raw x.raw • y.raw + ω • (B x.raw y.raw • z.raw) +
    star ω • (B y.raw z.raw • x.raw)) i = _
  simp only [map_add, map_smul, Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, VecOmegaLie.br_apply, vecOmegaBracket_apply, hBxy, hByz, hBzx]; rfl

/-! ### Part 3: Canonical Basis, Structure Constants, and Proposition 3 -/

/-- Canonical basis `e₀, …, e_{n-1}` of `VecOmegaLie ω n` (`e_i = Pi.single i 1`). -/
noncomputable def vecStdBasis (ω : ℂ) (n : ℕ) : Module.Basis (Fin n) ℂ (VecOmegaLie ω n) :=
  (Pi.basisFun ℂ (Fin n)).map
    { toFun := VecOmegaLie.ofVec, invFun := fun x ↦ x.raw, map_add' := fun _ _ ↦ rfl,
      map_smul' := fun _ _ ↦ rfl, left_inv := fun _ ↦ rfl, right_inv := fun ⟨_⟩ ↦ rfl }

@[simp] theorem vecStdBasis_apply (ω : ℂ) (n : ℕ) (i j : Fin n) :
    vecStdBasis ω n i j = if j = i then 1 else 0 := by
  rw [vecStdBasis, Module.Basis.map_apply, Pi.basisFun_apply]; exact Pi.single_apply i (1 : ℂ) j

@[simp] theorem vecStdBasis_repr_apply (ω : ℂ) {n : ℕ} (x : VecOmegaLie ω n) (i : Fin n) :
    (vecStdBasis ω n).repr x i = x i := by rw [vecStdBasis, Module.Basis.map_repr]; rfl

/-- Orthonormality `α(e_i, e_j) = δ_{ij}` of the canonical basis under `vecAlpha`. -/
theorem vecAlpha_stdBasis (ω : ℂ) (n : ℕ) (i j : Fin n) :
    vecAlpha (vecStdBasis ω n i).raw (vecStdBasis ω n j).raw = if i = j then 1 else 0 := by
  simp only [vecAlpha_apply]
  change ∑ k : Fin n, vecStdBasis ω n i k * vecStdBasis ω n j k = _
  rw [Finset.sum_eq_single i (fun k _ hki ↦ by simp [vecStdBasis_apply, hki])
    (fun hi ↦ absurd (Finset.mem_univ i) hi)]
  by_cases hij : i = j <;> simp [hij]

/-- Canonical structure constants `C^m_{ijk}` of `VecOmegaLie ω n` (`arXiv:2510.23433v1`,
Eq. 38): `C^m_{ijk} = δ_{ik} δ^m_j + ω δ_{ij} δ^m_k + star ω δ_{jk} δ^m_i`. -/
theorem structureConstants_vecStdBasis (ω : ℂ) (n : ℕ) (i j k m : Fin n) :
    structureConstants (vecStdBasis ω n) i j k m =
      (if i = k ∧ j = m then 1 else 0) + ω * (if i = j ∧ k = m then 1 else 0) +
        star ω * (if j = k ∧ i = m then 1 else 0) := by
  rw [structureConstants_apply, vecStdBasis_repr_apply, VecOmegaLie.br_apply, vecOmegaBracket_apply]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, vecAlpha_stdBasis, vecStdBasis_apply]
  have h1 : ∀ a b c d : Fin n, (if a = b then (1 : ℂ) else 0) * (if c = d then 1 else 0) =
      if b = a ∧ d = c then 1 else 0 := fun a b c d ↦ by
    by_cases hab : a = b <;> by_cases hcd : c = d
    · subst hab hcd; simp
    · simp [hab, hcd, Ne.symm hcd]
    · simp [hab, hcd, Ne.symm hab]
    · simp [hab, hcd, Ne.symm hab, Ne.symm hcd]
  have h2 : ∀ a b c d : Fin n, (if a = b then (1 : ℂ) else 0) * (if c = d then 1 else 0) =
      if a = b ∧ d = c then 1 else 0 := fun a b c d ↦ by
    by_cases hab : a = b <;> by_cases hcd : c = d
    · subst hab hcd; simp
    · simp [hab, hcd, Ne.symm hcd]
    · simp [hab, hcd]
    · simp [hab, hcd]
  rw [h1 k i m j, h2 i j m k, h2 j k m i]

/-- Proposition 3 (first bracket): `[e_i, e_j, e_i] = e_j` for `i ≠ j` in `VecOmegaLie ω n`. -/
theorem vecOmegaLie_br_stdBasis_iki {ω : ℂ} {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    Ternar.br (vecStdBasis ω n i) (vecStdBasis ω n j) (vecStdBasis ω n i) =
      vecStdBasis ω n j := by
  ext m; rw [VecOmegaLie.br_apply, vecOmegaBracket_apply]; simp [hij, hij.symm]

/-- Proposition 3 (second bracket): `[e_j, e_i, e_j] = e_i` for `i ≠ j` in `VecOmegaLie ω n`. -/
theorem vecOmegaLie_br_stdBasis_jij {ω : ℂ} {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    Ternar.br (vecStdBasis ω n j) (vecStdBasis ω n i) (vecStdBasis ω n j) =
      vecStdBasis ω n i := vecOmegaLie_br_stdBasis_iki hij.symm

/-- Proposition 3 (vanishing triple): `[e_i, e_j, e_k] = 0` for pairwise distinct `i, j, k`. -/
theorem vecOmegaLie_br_stdBasis_distinct {ω : ℂ} {n : ℕ} {i j k : Fin n}
    (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) :
    Ternar.br (vecStdBasis ω n i) (vecStdBasis ω n j) (vecStdBasis ω n k) = 0 := by
  ext m; rw [VecOmegaLie.br_apply, vecOmegaBracket_apply, VecOmegaLie.zero_apply]
  simp [hik, hij.symm, hjk.symm]

private lemma vecOmegaLie_br_span_mem {ω : ℂ} {n : ℕ} {S : Set (Fin n)} (x y z : VecOmegaLie ω n)
    (hx : x ∈ Submodule.span ℂ ((fun i ↦ vecStdBasis ω n i) '' S))
    (hy : y ∈ Submodule.span ℂ ((fun i ↦ vecStdBasis ω n i) '' S))
    (hz : z ∈ Submodule.span ℂ ((fun i ↦ vecStdBasis ω n i) '' S)) :
    Ternar.br x y z ∈ Submodule.span ℂ ((fun i ↦ vecStdBasis ω n i) '' S) := by
  have hmem : Ternar.br x y z = vecAlpha z.raw x.raw • y +
      ω • (vecAlpha x.raw y.raw • z) + star ω • (vecAlpha y.raw z.raw • x) :=
    VecOmegaLie.ext fun i ↦ by rw [VecOmegaLie.br_apply, vecOmegaBracket_apply]; simp
  rw [hmem]
  exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.smul_mem _ _ hy)
    (Submodule.smul_mem _ _ (Submodule.smul_mem _ _ hz)))
    (Submodule.smul_mem _ _ (Submodule.smul_mem _ _ hx))

/-- Proposition 3: for any `i ≠ j`, `span {e_i, e_j}` is a 2-dimensional subalgebra of
`VecOmegaLie ω n`. -/
noncomputable def vecPairSubalgebra (ω : ℂ) {n : ℕ} {i j : Fin n} (_hij : i ≠ j) :
    TernaryOmegaLieSubalgebra ω (VecOmegaLie ω n) :=
  TernaryOmegaLieSubalgebra.ofSubmodule
    (Submodule.span ℂ {vecStdBasis ω n i, vecStdBasis ω n j})
    ((isTernarySubalgebra_iff _).mpr fun {x y z} hx hy hz ↦ by
      have hset : ({vecStdBasis ω n i, vecStdBasis ω n j} : Set (VecOmegaLie ω n)) =
          (fun k ↦ vecStdBasis ω n k) '' {i, j} := by ext u; simp
      rw [hset] at hx hy hz ⊢; exact vecOmegaLie_br_span_mem x y z hx hy hz)

/-- Proposition 3: for any primitive cube root of unity `ω` and `i ≠ j`, `vecPairSubalgebra ω hij`
is `ComplexTernaryOmegaLieEquiv` to `TwoDimTypeII ω`. -/
noncomputable def vecPairSubalgebraEquivTypeII {ω : ℂ} (hω : IsPrimitiveRoot ω 3) {n : ℕ}
    {i j : Fin n} (hij : i ≠ j) :
    ComplexTernaryOmegaLieEquiv (vecPairSubalgebra ω hij) (TwoDimTypeII ω) := by
  let _ : ComplexTernaryOmegaLieAlgebra ω (VecOmegaLie ω n) := vecComplexTernaryOmegaLie hω n
  let v : Fin 2 → VecOmegaLie ω n := ⇑(vecStdBasis ω n) ∘ ![i, j]
  have hv_ind : LinearIndependent ℂ v := (vecStdBasis ω n).linearIndependent.comp ![i, j]
    fun a b hab ↦ by fin_cases a <;> fin_cases b <;> simp_all
  have hrange : Submodule.span ℂ (Set.range v) =
      Submodule.span ℂ {vecStdBasis ω n i, vecStdBasis ω n j} := by
    congr 1; ext x; simp [v, eq_comm]
  let eSub : Submodule.span ℂ (Set.range v) ≃ₗ[ℂ] vecPairSubalgebra ω hij :=
    (LinearEquiv.ofEq _ _ hrange).trans
      { toFun := fun ⟨x, hx⟩ ↦ ⟨x, (TernaryOmegaLieSubalgebra.mem_ofSubmodule).mpr hx⟩
        invFun := fun ⟨x, hx⟩ ↦ ⟨x, (TernaryOmegaLieSubalgebra.mem_ofSubmodule).mp hx⟩
        map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl
        left_inv := fun ⟨_, _⟩ ↦ rfl, right_inv := fun ⟨_, _⟩ ↦ rfl }
  let b : Module.Basis (Fin 2) ℂ (vecPairSubalgebra ω hij) := (Module.Basis.span hv_ind).map eSub
  have hb0 : (b 0 : VecOmegaLie ω n) = vecStdBasis ω n i := by
    change ((eSub (Module.Basis.span hv_ind 0) : vecPairSubalgebra ω hij) : VecOmegaLie ω n) = _
    rw [Module.Basis.span_apply hv_ind]; rfl
  have hb1 : (b 1 : VecOmegaLie ω n) = vecStdBasis ω n j := by
    change ((eSub (Module.Basis.span hv_ind 1) : vecPairSubalgebra ω hij) : VecOmegaLie ω n) = _
    rw [Module.Basis.span_apply hv_ind]; rfl
  refine equivTwoDimTypeIIOfBasis b ?_ ?_
  · apply Subtype.ext; rw [TernaryOmegaLieSubalgebra.coe_br, hb0, hb1]
    exact vecOmegaLie_br_stdBasis_iki hij
  · apply Subtype.ext; rw [TernaryOmegaLieSubalgebra.coe_br, hb0, hb1]
    exact vecOmegaLie_br_stdBasis_jij hij

/-- Proposition 3: for any strictly increasing index sequence `f : Fin r → Fin n`,
`span (range (e ∘ f))` is a subalgebra of `VecOmegaLie ω n`. -/
noncomputable def vecSubseqSubalgebra (ω : ℂ) {r n : ℕ} (f : Fin r → Fin n) :
    TernaryOmegaLieSubalgebra ω (VecOmegaLie ω n) :=
  TernaryOmegaLieSubalgebra.ofSubmodule (Submodule.span ℂ (Set.range (vecStdBasis ω n ∘ f)))
    ((isTernarySubalgebra_iff _).mpr fun {x y z} hx hy hz ↦ by
      have hset : Set.range (vecStdBasis ω n ∘ f) = (fun k ↦ vecStdBasis ω n k) '' Set.range f := by
        ext u; simp [Set.mem_range]
      rw [hset] at hx hy hz ⊢; exact vecOmegaLie_br_span_mem x y z hx hy hz)

/-- Proposition 3: for `StrictMono f : Fin r → Fin n`, `vecSubseqSubalgebra ω f` is
`ComplexTernaryOmegaLieEquiv` to `VecOmegaLie ω r`. -/
noncomputable def vecSubseqSubalgebraEquiv {ω : ℂ} {r n : ℕ} (f : Fin r → Fin n)
    (hf : StrictMono f) :
    ComplexTernaryOmegaLieEquiv (vecSubseqSubalgebra ω f) (VecOmegaLie ω r) := by
  have hli : LinearIndependent ℂ (⇑(vecStdBasis ω n) ∘ f) :=
    (vecStdBasis ω n).linearIndependent.comp f hf.injective
  let eSub : Submodule.span ℂ (Set.range (⇑(vecStdBasis ω n) ∘ f)) ≃ₗ[ℂ]
      vecSubseqSubalgebra ω f :=
    { toFun := fun ⟨x, hx⟩ ↦ ⟨x, (TernaryOmegaLieSubalgebra.mem_ofSubmodule).mpr hx⟩
      invFun := fun ⟨x, hx⟩ ↦ ⟨x, (TernaryOmegaLieSubalgebra.mem_ofSubmodule).mp hx⟩
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl
      left_inv := fun ⟨_, _⟩ ↦ rfl, right_inv := fun ⟨_, _⟩ ↦ rfl }
  let bSub : Module.Basis (Fin r) ℂ (vecSubseqSubalgebra ω f) := (Module.Basis.span hli).map eSub
  let eL : vecSubseqSubalgebra ω f ≃ₗ[ℂ] VecOmegaLie ω r :=
    bSub.equiv (vecStdBasis ω r) (Equiv.refl (Fin r))
  have hbSub : ∀ k : Fin r,
      ((bSub k : vecSubseqSubalgebra ω f) : VecOmegaLie ω n) = vecStdBasis ω n (f k) := fun k ↦ by
    change ((eSub (Module.Basis.span hli k) : vecSubseqSubalgebra ω f) : VecOmegaLie ω n) = _
    rw [Module.Basis.span_apply hli]; rfl
  have heL_apply : ∀ (u : vecSubseqSubalgebra ω f) (k : Fin r), (eL u) k = bSub.repr u k := by
    intro u k
    have hmap : eL u = ∑ j, bSub.repr u j • vecStdBasis ω r j := by
      conv_lhs => rw [← bSub.sum_repr u, map_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by
        rw [map_smul]; congr 1; exact Module.Basis.equiv_apply _ _ _ _
    rw [hmap]; simp only [VecOmegaLie.sum_apply, VecOmegaLie.smul_apply, vecStdBasis_apply]
    rw [Finset.sum_eq_single k (fun j _ hjk ↦ by simp [hjk.symm])
      (fun hk ↦ absurd (Finset.mem_univ k) hk)]; simp
  have hu_coord : ∀ (u : vecSubseqSubalgebra ω f) (m : Fin n),
      (u : VecOmegaLie ω n) m = ∑ k : Fin r, bSub.repr u k * vecStdBasis ω n (f k) m := by
    intro u m
    have hu : (u : VecOmegaLie ω n) = ∑ k, bSub.repr u k • (bSub k : VecOmegaLie ω n) := by
      conv_lhs => rw [← bSub.sum_repr u]
      change (vecSubseqSubalgebra ω f).toSubmodule.subtype _ = _
      simp only [map_sum, map_smul]; rfl
    rw [hu]; simp only [VecOmegaLie.sum_apply, VecOmegaLie.smul_apply, hbSub]
  have halpha : ∀ u v : vecSubseqSubalgebra ω f,
      vecAlpha (u : VecOmegaLie ω n).raw (v : VecOmegaLie ω n).raw =
        vecAlpha (eL u).raw (eL v).raw := fun u v ↦ by
    simp only [vecAlpha_apply]
    calc ∑ m : Fin n, (u : VecOmegaLie ω n) m * (v : VecOmegaLie ω n) m
      _ = ∑ m : Fin n, ∑ j : Fin r, ∑ k : Fin r, bSub.repr u j * bSub.repr v k *
            (vecStdBasis ω n (f j) m * vecStdBasis ω n (f k) m) :=
          Finset.sum_congr rfl fun m _ ↦ by
            rw [hu_coord u m, hu_coord v m, Finset.sum_mul]
            refine Finset.sum_congr rfl fun j _ ↦ by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by ring
      _ = ∑ j : Fin r, ∑ k : Fin r, bSub.repr u j * bSub.repr v k *
            ∑ m : Fin n, vecStdBasis ω n (f j) m * vecStdBasis ω n (f k) m := by
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ ↦ by
            rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun k _ ↦ by rw [Finset.mul_sum]
      _ = ∑ j : Fin r, bSub.repr u j * bSub.repr v j := Finset.sum_congr rfl fun j _ ↦ by
          rw [Finset.sum_eq_single j (fun k _ hkj ↦ by
            have h0 := vecAlpha_stdBasis ω n (f j) (f k)
            rw [vecAlpha_apply, ite_eq_right_iff.mpr fun heq ↦
              absurd (hf.injective heq) (Ne.symm hkj)] at h0; rw [h0, mul_zero])
            (fun hj ↦ absurd (Finset.mem_univ j) hj)]
          have h1 := vecAlpha_stdBasis ω n (f j) (f j)
          rw [vecAlpha_apply, ite_eq_left_iff.mpr fun hne ↦ absurd rfl hne] at h1; rw [h1, mul_one]
      _ = ∑ k : Fin r, (eL u) k * (eL v) k :=
          Finset.sum_congr rfl fun k _ ↦ by rw [heL_apply u k, heL_apply v k]
  refine { eL with map_br' := fun x y z ↦ VecOmegaLie.ext fun k ↦ ?_ }
  change eL (Ternar.br x y z) k = _; rw [heL_apply]
  have hbr : Ternar.br x y z =
      vecAlpha (z : VecOmegaLie ω n).raw (x : VecOmegaLie ω n).raw • y +
      ω • (vecAlpha (x : VecOmegaLie ω n).raw (y : VecOmegaLie ω n).raw • z) +
      star ω • (vecAlpha (y : VecOmegaLie ω n).raw (z : VecOmegaLie ω n).raw • x) :=
    Subtype.ext <| VecOmegaLie.ext fun i ↦ by
      rw [TernaryOmegaLieSubalgebra.coe_br, VecOmegaLie.br_apply, vecOmegaBracket_apply]; rfl
  rw [hbr, map_add, map_add, map_smul, map_smul, map_smul, map_smul, map_smul]
  simp only [Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    halpha, ← heL_apply]
  simp [VecOmegaLie.br_apply, vecOmegaBracket_apply]

end Papers.arxiv_2510_23433
