module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stanislav Semenov, "Stratified Algebra",
   arXiv:2505.18863 (v1), https://arxiv.org/abs/2505.18863. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Module.Pi
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Matrix.Mul

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Matrix and Tensor Formulations of Linear Stratified Algebras

This module formalizes the linear matrix-generated multiplication, its structure-tensor
representation, the associativity criterion, and the explicit 3-dimensional associative
noncommutative matrix-tensor model from Stanislav Semenov, *Stratified Algebra*
(`arXiv:2505.18863v1`). The general formulations and associativity criterion are proved over any
commutative semiring `K`, and the signed 3-dimensional model over any commutative ring `K`.

## Main declarations

* `matrixOfFunctionals`, `matrixMul`: matrix-generated multiplication determined by fixed matrices
  `E` and linear functionals `lam`.
* `tensorMul`, `tensorOfMatrix`: structure-tensor bilinear multiplication and the structure tensor
  induced by a matrix formulation.
* `matrixMul_eq_tensorMul`, `exists_matrixMul_eq_tensorMul`: equivalence between the matrix and
  structure-tensor formulations.
* `TensorAssocCond`, `tensorMul_assoc_iff`: necessary and sufficient structure-tensor criterion
  for associativity.
* `simpleE0`, `simpleE1`, `simpleE2`, `simpleBasis`, `simpleMatrix`, `simpleMul`,
  `simpleTensor`: the explicit 3-dimensional linear matrix-tensor model.
* `simpleMul_assoc`, `simpleTensor_assoc`, `simpleMul_identity`, `simpleMul_noncomm`: global
  associativity, two-sided identity, and noncommutativity (when `2 ≠ 0`) of the 3-dimensional model.

## Source correspondence

* Section 2.1 (Matrix and Tensor Formulations): `matrixOfFunctionals`, `matrixMul`, `tensorMul`,
  `tensorOfMatrix`, `matrixMul_eq_tensorMul`, `exists_matrixMul_eq_tensorMul`.
* Section 2.1 (Custom Matrix Structure): `simpleE0`, `simpleE1`, `simpleE2`, `simpleBasis`,
  `simpleMatrix`, `simpleMatrix_eq_matrixOfFunctionals`.
* Section 2.2 (Associativity Criterion): `TensorAssocCond`, `tensorMul_assoc_iff`.
* Section 2.2 & Appendix A (3D Matrix-Tensor Model): `simpleMul`, `simpleTensor`,
  `simpleMul_eq_tensorMul`, `simpleMul_assoc`, `simpleTensor_assoc`, `simpleMul_identity`,
  `simpleMul_noncomm`.
-/

@[expose] public section

namespace Papers.arxiv_2505_18863

private lemma pi_eq_sum_single {K : Type*} [Semiring K] {n : ℕ} (a : Fin n → K) :
    a = ∑ i : Fin n, a i • Pi.single i (1 : K) := by
  ext j
  simp [Finset.sum_apply, Pi.single_apply]

/-! ### Section 2.1: Matrix and Tensor Formulations -/

/-- The matrix `∑ j, lam j a • E j` associated to `a : Fin n → K` by a family of basis matrices
`E` and linear functionals `lam`. -/
def matrixOfFunctionals {K : Type*} [CommSemiring K] {n r : ℕ}
    (E : Fin r → Matrix (Fin n) (Fin n) K) (lam : Fin r → (Fin n → K) →ₗ[K] K)
    (a : Fin n → K) : Matrix (Fin n) (Fin n) K :=
  ∑ j : Fin r, lam j a • E j

theorem matrixOfFunctionals_def {K : Type*} [CommSemiring K] {n r : ℕ}
    (E : Fin r → Matrix (Fin n) (Fin n) K) (lam : Fin r → (Fin n → K) →ₗ[K] K)
    (a : Fin n → K) :
    matrixOfFunctionals E lam a = ∑ j : Fin r, lam j a • E j :=
  rfl

@[simp]
theorem matrixOfFunctionals_apply {K : Type*} [CommSemiring K] {n r : ℕ}
    (E : Fin r → Matrix (Fin n) (Fin n) K) (lam : Fin r → (Fin n → K) →ₗ[K] K)
    (a : Fin n → K) (i j : Fin n) :
    matrixOfFunctionals E lam a i j = ∑ s : Fin r, lam s a * E s i j := by
  rw [matrixOfFunctionals]
  induction (Finset.univ : Finset (Fin r)) using Finset.induction_on with
  | empty => simp
  | insert s S hs ih => simp [Finset.sum_insert hs, ih]

@[simp]
theorem matrixOfFunctionals_zero {K : Type*} [CommSemiring K] {n r : ℕ}
    (E : Fin r → Matrix (Fin n) (Fin n) K) (lam : Fin r → (Fin n → K) →ₗ[K] K) :
    matrixOfFunctionals E lam 0 = 0 := by
  simp [matrixOfFunctionals]

theorem matrixOfFunctionals_add {K : Type*} [CommSemiring K] {n r : ℕ}
    (E : Fin r → Matrix (Fin n) (Fin n) K) (lam : Fin r → (Fin n → K) →ₗ[K] K)
    (a₁ a₂ : Fin n → K) :
    matrixOfFunctionals E lam (a₁ + a₂) =
      matrixOfFunctionals E lam a₁ + matrixOfFunctionals E lam a₂ := by
  simp [matrixOfFunctionals, add_smul, Finset.sum_add_distrib]

theorem matrixOfFunctionals_smul {K : Type*} [CommSemiring K] {n r : ℕ}
    (E : Fin r → Matrix (Fin n) (Fin n) K) (lam : Fin r → (Fin n → K) →ₗ[K] K)
    (c : K) (a : Fin n → K) :
    matrixOfFunctionals E lam (c • a) = c • matrixOfFunctionals E lam a := by
  simp [matrixOfFunctionals, Finset.smul_sum, smul_smul]

/-- The matrix-generated multiplication `a * b = (matrixOfFunctionals E lam a) *ᵥ b` on
`Fin n → K`. -/
def matrixMul {K : Type*} [CommSemiring K] {n r : ℕ}
    (E : Fin r → Matrix (Fin n) (Fin n) K) (lam : Fin r → (Fin n → K) →ₗ[K] K)
    (a b : Fin n → K) : Fin n → K :=
  (matrixOfFunctionals E lam a).mulVec b

theorem matrixMul_def {K : Type*} [CommSemiring K] {n r : ℕ}
    (E : Fin r → Matrix (Fin n) (Fin n) K) (lam : Fin r → (Fin n → K) →ₗ[K] K)
    (a b : Fin n → K) :
    matrixMul E lam a b = (matrixOfFunctionals E lam a).mulVec b :=
  rfl

theorem matrixMul_apply {K : Type*} [CommSemiring K] {n r : ℕ}
    (E : Fin r → Matrix (Fin n) (Fin n) K) (lam : Fin r → (Fin n → K) →ₗ[K] K)
    (a b : Fin n → K) (k : Fin n) :
    matrixMul E lam a b k = ∑ j : Fin n, (∑ s : Fin r, lam s a * E s k j) * b j := by
  simp [matrixMul, Matrix.mulVec_apply_eq_sum]

@[simp]
theorem matrixMul_zero_left {K : Type*} [CommSemiring K] {n r : ℕ}
    (E : Fin r → Matrix (Fin n) (Fin n) K) (lam : Fin r → (Fin n → K) →ₗ[K] K)
    (b : Fin n → K) :
    matrixMul E lam 0 b = 0 := by
  simp [matrixMul]

@[simp]
theorem matrixMul_zero_right {K : Type*} [CommSemiring K] {n r : ℕ}
    (E : Fin r → Matrix (Fin n) (Fin n) K) (lam : Fin r → (Fin n → K) →ₗ[K] K)
    (a : Fin n → K) :
    matrixMul E lam a 0 = 0 := by
  simp [matrixMul]

theorem matrixMul_add_left {K : Type*} [CommSemiring K] {n r : ℕ}
    (E : Fin r → Matrix (Fin n) (Fin n) K) (lam : Fin r → (Fin n → K) →ₗ[K] K)
    (a₁ a₂ b : Fin n → K) :
    matrixMul E lam (a₁ + a₂) b = matrixMul E lam a₁ b + matrixMul E lam a₂ b := by
  simp [matrixMul, matrixOfFunctionals_add, Matrix.add_mulVec]

theorem matrixMul_add_right {K : Type*} [CommSemiring K] {n r : ℕ}
    (E : Fin r → Matrix (Fin n) (Fin n) K) (lam : Fin r → (Fin n → K) →ₗ[K] K)
    (a b₁ b₂ : Fin n → K) :
    matrixMul E lam a (b₁ + b₂) = matrixMul E lam a b₁ + matrixMul E lam a b₂ := by
  simp [matrixMul, Matrix.mulVec_add]

theorem matrixMul_smul_left {K : Type*} [CommSemiring K] {n r : ℕ}
    (E : Fin r → Matrix (Fin n) (Fin n) K) (lam : Fin r → (Fin n → K) →ₗ[K] K)
    (c : K) (a b : Fin n → K) :
    matrixMul E lam (c • a) b = c • matrixMul E lam a b := by
  simp [matrixMul, matrixOfFunctionals_smul, Matrix.smul_mulVec]

theorem matrixMul_smul_right {K : Type*} [CommSemiring K] {n r : ℕ}
    (E : Fin r → Matrix (Fin n) (Fin n) K) (lam : Fin r → (Fin n → K) →ₗ[K] K)
    (c : K) (a b : Fin n → K) :
    matrixMul E lam a (c • b) = c • matrixMul E lam a b := by
  simp [matrixMul, Matrix.mulVec_smul]

/-- The bilinear multiplication on `Fin n → K` defined by a structure tensor `α`. -/
def tensorMul {K : Type*} [CommSemiring K] {n : ℕ}
    (α : Fin n → Fin n → Fin n → K) (a b : Fin n → K) : Fin n → K :=
  fun k ↦ ∑ i : Fin n, ∑ j : Fin n, α i j k * a i * b j

theorem tensorMul_def {K : Type*} [CommSemiring K] {n : ℕ}
    (α : Fin n → Fin n → Fin n → K) (a b : Fin n → K) :
    tensorMul α a b = fun k ↦ ∑ i : Fin n, ∑ j : Fin n, α i j k * a i * b j :=
  rfl

@[simp]
theorem tensorMul_apply {K : Type*} [CommSemiring K] {n : ℕ}
    (α : Fin n → Fin n → Fin n → K) (a b : Fin n → K) (k : Fin n) :
    tensorMul α a b k = ∑ i : Fin n, ∑ j : Fin n, α i j k * a i * b j :=
  rfl

@[simp]
theorem tensorMul_zero_left {K : Type*} [CommSemiring K] {n : ℕ}
    (α : Fin n → Fin n → Fin n → K) (b : Fin n → K) :
    tensorMul α 0 b = 0 := by
  ext k
  simp

@[simp]
theorem tensorMul_zero_right {K : Type*} [CommSemiring K] {n : ℕ}
    (α : Fin n → Fin n → Fin n → K) (a : Fin n → K) :
    tensorMul α a 0 = 0 := by
  ext k
  simp

theorem tensorMul_add_left {K : Type*} [CommSemiring K] {n : ℕ}
    (α : Fin n → Fin n → Fin n → K) (a₁ a₂ b : Fin n → K) :
    tensorMul α (a₁ + a₂) b = tensorMul α a₁ b + tensorMul α a₂ b := by
  ext k
  simp [mul_add, add_mul, Finset.sum_add_distrib]

theorem tensorMul_add_right {K : Type*} [CommSemiring K] {n : ℕ}
    (α : Fin n → Fin n → Fin n → K) (a b₁ b₂ : Fin n → K) :
    tensorMul α a (b₁ + b₂) = tensorMul α a b₁ + tensorMul α a b₂ := by
  ext k
  simp [mul_add, Finset.sum_add_distrib]

theorem tensorMul_smul_left {K : Type*} [CommSemiring K] {n : ℕ}
    (α : Fin n → Fin n → Fin n → K) (c : K) (a b : Fin n → K) :
    tensorMul α (c • a) b = c • tensorMul α a b := by
  ext k
  simp only [tensorMul_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

theorem tensorMul_smul_right {K : Type*} [CommSemiring K] {n : ℕ}
    (α : Fin n → Fin n → Fin n → K) (c : K) (a b : Fin n → K) :
    tensorMul α a (c • b) = c • tensorMul α a b := by
  ext k
  simp only [tensorMul_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

theorem tensorMul_single_single {K : Type*} [CommSemiring K] {n : ℕ}
    (α : Fin n → Fin n → Fin n → K) (i j k : Fin n) :
    tensorMul α (Pi.single i (1 : K)) (Pi.single j (1 : K)) k = α i j k := by
  rw [tensorMul_apply, Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single j]
    · simp
    · intro j' _ hj'
      simp [hj']
    · intro hj
      exact absurd (Finset.mem_univ j) hj
  · intro i' _ hi'
    simp [hi']
  · intro hi
    exact absurd (Finset.mem_univ i) hi

/-- The structure tensor induced by basis matrices `E` and linear functionals `lam`. -/
def tensorOfMatrix {K : Type*} [CommSemiring K] {n r : ℕ}
    (E : Fin r → Matrix (Fin n) (Fin n) K) (lam : Fin r → (Fin n → K) →ₗ[K] K) :
    Fin n → Fin n → Fin n → K :=
  fun i j k ↦ ∑ s : Fin r, lam s (Pi.single i 1) * E s k j

theorem tensorOfMatrix_def {K : Type*} [CommSemiring K] {n r : ℕ}
    (E : Fin r → Matrix (Fin n) (Fin n) K) (lam : Fin r → (Fin n → K) →ₗ[K] K) :
    tensorOfMatrix E lam = fun i j k ↦ ∑ s : Fin r, lam s (Pi.single i 1) * E s k j :=
  rfl

@[simp]
theorem tensorOfMatrix_apply {K : Type*} [CommSemiring K] {n r : ℕ}
    (E : Fin r → Matrix (Fin n) (Fin n) K) (lam : Fin r → (Fin n → K) →ₗ[K] K)
    (i j k : Fin n) :
    tensorOfMatrix E lam i j k = ∑ s : Fin r, lam s (Pi.single i 1) * E s k j :=
  rfl

/-- Every matrix-generated multiplication equals the tensor multiplication for its induced
structure tensor. -/
theorem matrixMul_eq_tensorMul {K : Type*} [CommSemiring K] {n r : ℕ}
    (E : Fin r → Matrix (Fin n) (Fin n) K) (lam : Fin r → (Fin n → K) →ₗ[K] K)
    (a b : Fin n → K) :
    matrixMul E lam a b = tensorMul (tensorOfMatrix E lam) a b := by
  ext k
  rw [matrixMul_apply, tensorMul_apply]
  have hlam : ∀ s : Fin r, lam s a = ∑ i : Fin n, a i * lam s (Pi.single i 1) := by
    intro s
    conv_lhs => rw [pi_eq_sum_single a]
    simp [map_sum, map_smul, smul_eq_mul]
  have hstep1 : ∑ j : Fin n, (∑ s : Fin r, lam s a * E s k j) * b j =
      ∑ j : Fin n, ∑ s : Fin r, ∑ i : Fin n, a i * lam s (Pi.single i 1) * E s k j * b j := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [hlam, Finset.sum_mul]
  rw [hstep1]
  simp only [tensorOfMatrix_apply]
  calc
    ∑ j : Fin n, ∑ s : Fin r, ∑ i : Fin n, a i * lam s (Pi.single i 1) * E s k j * b j
        = ∑ j : Fin n, ∑ i : Fin n, ∑ s : Fin r,
            lam s (Pi.single i 1) * E s k j * a i * b j := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
          ring
    _ = ∑ i : Fin n, ∑ j : Fin n,
          (∑ s : Fin r, lam s (Pi.single i 1) * E s k j) * a i * b j := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
          simp only [Finset.sum_mul]

/-- Conversely, every structure-tensor multiplication arises from a matrix formulation via
coordinate projections and slices of the tensor. -/
theorem exists_matrixMul_eq_tensorMul {K : Type*} [CommSemiring K] {n : ℕ}
    (α : Fin n → Fin n → Fin n → K) :
    ∃ (r : ℕ) (E : Fin r → Matrix (Fin n) (Fin n) K)
      (lam : Fin r → (Fin n → K) →ₗ[K] K),
      matrixMul E lam = tensorMul α ∧ tensorOfMatrix E lam = α := by
  refine ⟨n, fun s ↦ Matrix.of fun k j ↦ α s j k, fun s ↦ LinearMap.proj s, ?_, ?_⟩
  · funext a b
    rw [matrixMul_eq_tensorMul]
    have hα : tensorOfMatrix (fun s ↦ Matrix.of fun k j ↦ α s j k)
        (fun s ↦ LinearMap.proj s) = α := by
      ext i j k
      rw [tensorOfMatrix_apply, Finset.sum_eq_single i]
      · simp
      · intro s _ hs
        simp [LinearMap.proj_apply, hs]
      · intro hi
        exact absurd (Finset.mem_univ i) hi
    rw [hα]
  · ext i j k
    rw [tensorOfMatrix_apply, Finset.sum_eq_single i]
    · simp
    · intro s _ hs
      simp [LinearMap.proj_apply, hs]
    · intro hi
      exact absurd (Finset.mem_univ i) hi

/-! ### Section 2.2: Associativity Criterion via Structure Tensor -/

/-- The quadratic structure-tensor identity characterizing associativity of `tensorMul α`. -/
def TensorAssocCond {K : Type*} [CommSemiring K] {n : ℕ}
    (α : Fin n → Fin n → Fin n → K) : Prop :=
  ∀ i j k l : Fin n,
    ∑ r : Fin n, α i j r * α r k l = ∑ s : Fin n, α j k s * α i s l

theorem tensorAssocCond_iff {K : Type*} [CommSemiring K] {n : ℕ}
    (α : Fin n → Fin n → Fin n → K) :
    TensorAssocCond α ↔
      ∀ i j k l : Fin n,
        ∑ r : Fin n, α i j r * α r k l = ∑ s : Fin n, α j k s * α i s l :=
  Iff.rfl

/-- Bilinear multiplication defined by a structure tensor `α` is associative if and only if
`α` satisfies `TensorAssocCond α`. -/
theorem tensorMul_assoc_iff {K : Type*} [CommSemiring K] {n : ℕ}
    (α : Fin n → Fin n → Fin n → K) :
    (∀ a b c : Fin n → K, tensorMul α (tensorMul α a b) c = tensorMul α a (tensorMul α b c)) ↔
      TensorAssocCond α := by
  constructor
  · intro hassoc i j k l
    have hl := congr_fun
      (hassoc (Pi.single i (1 : K)) (Pi.single j (1 : K)) (Pi.single k (1 : K))) l
    have hL : tensorMul α (tensorMul α (Pi.single i (1 : K)) (Pi.single j (1 : K)))
        (Pi.single k (1 : K)) l = ∑ r : Fin n, α i j r * α r k l := by
      have h0 : tensorMul α (tensorMul α (Pi.single i (1 : K)) (Pi.single j (1 : K)))
          (Pi.single k (1 : K)) l =
          ∑ r : Fin n, ∑ k' : Fin n,
            α r k' l * tensorMul α (Pi.single i (1 : K)) (Pi.single j (1 : K)) r *
              Pi.single (M := fun _ : Fin n ↦ K) k (1 : K) k' := rfl
      rw [h0]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [Finset.sum_eq_single k]
      · simp only [Pi.single_eq_same, mul_one, tensorMul_single_single, mul_comm]
      · intro k' _ hk'
        simp [hk']
      · intro hk
        exact absurd (Finset.mem_univ k) hk
    have hR : tensorMul α (Pi.single i (1 : K))
        (tensorMul α (Pi.single j (1 : K)) (Pi.single k (1 : K))) l =
        ∑ s : Fin n, α j k s * α i s l := by
      have h0 : tensorMul α (Pi.single i (1 : K))
          (tensorMul α (Pi.single j (1 : K)) (Pi.single k (1 : K))) l =
          ∑ i' : Fin n, ∑ s : Fin n,
            α i' s l * Pi.single (M := fun _ : Fin n ↦ K) i (1 : K) i' *
              tensorMul α (Pi.single j (1 : K)) (Pi.single k (1 : K)) s := rfl
      rw [h0, Finset.sum_eq_single i]
      · refine Finset.sum_congr rfl fun s _ ↦ ?_
        simp only [Pi.single_eq_same, mul_one, tensorMul_single_single, mul_comm]
      · intro i' _ hi'
        simp [hi']
      · intro hi
        exact absurd (Finset.mem_univ i) hi
    rwa [hL, hR] at hl
  · intro hcond a b c
    ext l
    have hL0 : tensorMul α (tensorMul α a b) c l =
        ∑ k : Fin n, ∑ r : Fin n, ∑ i : Fin n, ∑ j : Fin n,
          α r k l * (α i j r * a i * b j) * c k := by
      have h1 : tensorMul α (tensorMul α a b) c l =
          ∑ r : Fin n, ∑ k : Fin n,
            α r k l * (∑ i : Fin n, ∑ j : Fin n, α i j r * a i * b j) * c k := rfl
      rw [h1, Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun r _ ↦ ?_
      simp only [Finset.sum_mul, Finset.mul_sum]
    have hL : tensorMul α (tensorMul α a b) c l =
        ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
          (∑ r : Fin n, α i j r * α r k l) * (a i * b j * c k) := by
      rw [hL0]
      calc
        ∑ k : Fin n, ∑ r : Fin n, ∑ i : Fin n, ∑ j : Fin n,
            α r k l * (α i j r * a i * b j) * c k
            = ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ r : Fin n,
                α i j r * α r k l * (a i * b j * c k) := by
              calc
                ∑ k : Fin n, ∑ r : Fin n, ∑ i : Fin n, ∑ j : Fin n,
                    α r k l * (α i j r * a i * b j) * c k
                    = ∑ k : Fin n, ∑ i : Fin n, ∑ j : Fin n, ∑ r : Fin n,
                        α i j r * α r k l * (a i * b j * c k) := by
                      refine Finset.sum_congr rfl fun k _ ↦ ?_
                      rw [Finset.sum_comm]
                      refine Finset.sum_congr rfl fun i _ ↦ ?_
                      rw [Finset.sum_comm]
                      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun r _ ↦ ?_
                      ring
                _ = ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ r : Fin n,
                        α i j r * α r k l * (a i * b j * c k) := by
                      rw [Finset.sum_comm]
                      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
        _ = ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
              (∑ r : Fin n, α i j r * α r k l) * (a i * b j * c k) := by
            refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
              Finset.sum_congr rfl fun k _ ↦ ?_
            rw [Finset.sum_mul]
    have hR0 : tensorMul α a (tensorMul α b c) l =
        ∑ i : Fin n, ∑ s : Fin n, ∑ j : Fin n, ∑ k : Fin n,
          α i s l * a i * (α j k s * b j * c k) := by
      have h1 : tensorMul α a (tensorMul α b c) l =
          ∑ i : Fin n, ∑ s : Fin n,
            α i s l * a i * (∑ j : Fin n, ∑ k : Fin n, α j k s * b j * c k) := rfl
      rw [h1]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
      simp only [Finset.mul_sum]
    have hR : tensorMul α a (tensorMul α b c) l =
        ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
          (∑ s : Fin n, α j k s * α i s l) * (a i * b j * c k) := by
      rw [hR0]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      ring
    rw [hL, hR]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
      Finset.sum_congr rfl fun k _ ↦ ?_
    rw [hcond i j k l]

/-- A matrix-generated multiplication is associative if and only if its induced structure tensor
satisfies `TensorAssocCond`. -/
theorem matrixMul_assoc_iff {K : Type*} [CommSemiring K] {n r : ℕ}
    (E : Fin r → Matrix (Fin n) (Fin n) K) (lam : Fin r → (Fin n → K) →ₗ[K] K) :
    (∀ a b c : Fin n → K,
        matrixMul E lam (matrixMul E lam a b) c = matrixMul E lam a (matrixMul E lam b c)) ↔
      TensorAssocCond (tensorOfMatrix E lam) := by
  simp only [matrixMul_eq_tensorMul, tensorMul_assoc_iff]

/-! ### Sections 2.1–2.2 & Appendix A: The 3-Dimensional Matrix-Tensor Model -/

/-- The first basis matrix `E⁽⁰⁾ = I₃` for the 3-dimensional matrix-generated algebra. -/
def simpleE0 (K : Type*) [CommRing K] : Matrix (Fin 3) (Fin 3) K :=
  Matrix.of ![![1, 0, 0], ![0, 1, 0], ![0, 0, 1]]

/-- The second basis matrix `E⁽¹⁾` for the 3-dimensional matrix-generated algebra. -/
def simpleE1 (K : Type*) [CommRing K] : Matrix (Fin 3) (Fin 3) K :=
  Matrix.of ![![0, 1, 1], ![1, 0, -1], ![0, 0, 1]]

/-- The third basis matrix `E⁽²⁾` for the 3-dimensional matrix-generated algebra. -/
def simpleE2 (K : Type*) [CommRing K] : Matrix (Fin 3) (Fin 3) K :=
  Matrix.of ![![0, 1, 1], ![0, 1, 0], ![1, -1, 0]]

theorem simpleE0_eq_one (K : Type*) [CommRing K] : simpleE0 K = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [simpleE0]

/-- The 3-element family of basis matrices `![simpleE0 K, simpleE1 K, simpleE2 K]`. -/
def simpleBasis (K : Type*) [CommRing K] : Fin 3 → Matrix (Fin 3) (Fin 3) K :=
  ![simpleE0 K, simpleE1 K, simpleE2 K]

@[simp]
theorem simpleBasis_zero (K : Type*) [CommRing K] : simpleBasis K 0 = simpleE0 K :=
  rfl

@[simp]
theorem simpleBasis_one (K : Type*) [CommRing K] : simpleBasis K 1 = simpleE1 K :=
  rfl

@[simp]
theorem simpleBasis_two (K : Type*) [CommRing K] : simpleBasis K 2 = simpleE2 K :=
  rfl

/-- The explicit `3 × 3` matrix `M_a` for the 3-dimensional linear matrix model. -/
def simpleMatrix (K : Type*) [CommRing K] (a : Fin 3 → K) : Matrix (Fin 3) (Fin 3) K :=
  Matrix.of ![![a 0, a 1 + a 2, a 1 + a 2], ![a 1, a 0 + a 2, -a 1], ![a 2, -a 2, a 0 + a 1]]

theorem simpleMatrix_def (K : Type*) [CommRing K] (a : Fin 3 → K) :
    simpleMatrix K a =
      Matrix.of ![![a 0, a 1 + a 2, a 1 + a 2], ![a 1, a 0 + a 2, -a 1], ![a 2, -a 2, a 0 + a 1]] :=
  rfl

theorem simpleMatrix_eq_sum (K : Type*) [CommRing K] (a : Fin 3 → K) :
    simpleMatrix K a = a 0 • simpleE0 K + a 1 • simpleE1 K + a 2 • simpleE2 K := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [simpleMatrix, simpleE0, simpleE1, simpleE2]

theorem simpleMatrix_eq_matrixOfFunctionals (K : Type*) [CommRing K] (a : Fin 3 → K) :
    simpleMatrix K a = matrixOfFunctionals (simpleBasis K) LinearMap.proj a := by
  rw [simpleMatrix_eq_sum, matrixOfFunctionals, Fin.sum_univ_three]
  simp [LinearMap.proj_apply]

/-- The matrix-defined product `a * b = (simpleMatrix K a) *ᵥ b` on `Fin 3 → K`. -/
def simpleMul {K : Type*} [CommRing K] (a b : Fin 3 → K) : Fin 3 → K :=
  (simpleMatrix K a).mulVec b

theorem simpleMul_def {K : Type*} [CommRing K] (a b : Fin 3 → K) :
    simpleMul a b = (simpleMatrix K a).mulVec b :=
  rfl

@[simp]
theorem simpleMul_zero {K : Type*} [CommRing K] (a b : Fin 3 → K) :
    simpleMul a b 0 = a 0 * b 0 + (a 1 + a 2) * (b 1 + b 2) := by
  simp [simpleMul, simpleMatrix, Matrix.mulVec_apply_eq_sum, Fin.sum_univ_three]
  ring

@[simp]
theorem simpleMul_one {K : Type*} [CommRing K] (a b : Fin 3 → K) :
    simpleMul a b 1 = a 1 * b 0 + (a 0 + a 2) * b 1 - a 1 * b 2 := by
  simp [simpleMul, simpleMatrix, Matrix.mulVec_apply_eq_sum, Fin.sum_univ_three]
  ring

@[simp]
theorem simpleMul_two {K : Type*} [CommRing K] (a b : Fin 3 → K) :
    simpleMul a b 2 = a 2 * b 0 - a 2 * b 1 + (a 0 + a 1) * b 2 := by
  simp [simpleMul, simpleMatrix, Matrix.mulVec_apply_eq_sum, Fin.sum_univ_three]
  ring

theorem simpleMul_add_left {K : Type*} [CommRing K] (a₁ a₂ b : Fin 3 → K) :
    simpleMul (a₁ + a₂) b = simpleMul a₁ b + simpleMul a₂ b := by
  ext k
  fin_cases k <;> simp <;> ring

theorem simpleMul_add_right {K : Type*} [CommRing K] (a b₁ b₂ : Fin 3 → K) :
    simpleMul a (b₁ + b₂) = simpleMul a b₁ + simpleMul a b₂ := by
  ext k
  fin_cases k <;> simp <;> ring

theorem simpleMul_smul_left {K : Type*} [CommRing K] (c : K) (a b : Fin 3 → K) :
    simpleMul (c • a) b = c • simpleMul a b := by
  ext k
  fin_cases k <;> simp <;> ring

theorem simpleMul_smul_right {K : Type*} [CommRing K] (c : K) (a b : Fin 3 → K) :
    simpleMul a (c • b) = c • simpleMul a b := by
  ext k
  fin_cases k <;> simp <;> ring

/-- The structure tensor `α_{ijk}` for the 3-dimensional matrix-defined multiplication. -/
def simpleTensor (K : Type*) [CommRing K] : Fin 3 → Fin 3 → Fin 3 → K :=
  ![![![1, 0, 0], ![0, 1, 0], ![0, 0, 1]],
    ![![0, 1, 0], ![1, 0, 0], ![1, -1, 1]],
    ![![0, 0, 1], ![1, 1, -1], ![1, 0, 0]]]

theorem simpleTensor_eq_tensorOfMatrix (K : Type*) [CommRing K] :
    simpleTensor K = tensorOfMatrix (simpleBasis K) LinearMap.proj := by
  ext i j k
  rw [tensorOfMatrix_apply, Fin.sum_univ_three]
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    simp [simpleTensor, simpleBasis, simpleE0, simpleE1, simpleE2, LinearMap.proj_apply]

/-- Explicit nonzero entries of `simpleTensor K` from Section 2.2 (Example 2.2). -/
theorem simpleTensor_nonzero_entries (K : Type*) [CommRing K] :
    simpleTensor K 0 0 0 = 1 ∧
    simpleTensor K 1 1 0 = 1 ∧ simpleTensor K 1 2 0 = 1 ∧
    simpleTensor K 2 1 0 = 1 ∧ simpleTensor K 2 2 0 = 1 ∧
    simpleTensor K 1 0 1 = 1 ∧ simpleTensor K 0 1 1 = 1 ∧
    simpleTensor K 2 1 1 = 1 ∧ simpleTensor K 1 2 1 = -1 ∧
    simpleTensor K 2 0 2 = 1 ∧ simpleTensor K 0 2 2 = 1 ∧
    simpleTensor K 1 2 2 = 1 ∧ simpleTensor K 2 1 2 = -1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [simpleTensor]

/-- The explicit 3-dimensional product `simpleMul` coincides with `tensorMul (simpleTensor K)`. -/
theorem simpleMul_eq_tensorMul {K : Type*} [CommRing K] (a b : Fin 3 → K) :
    simpleMul a b = tensorMul (simpleTensor K) a b := by
  rw [simpleMul, simpleMatrix_eq_matrixOfFunctionals, ← matrixMul_def,
    matrixMul_eq_tensorMul, ← simpleTensor_eq_tensorOfMatrix]

/-- The 3-dimensional matrix-defined multiplication `simpleMul` is globally associative. -/
theorem simpleMul_assoc {K : Type*} [CommRing K] (a b c : Fin 3 → K) :
    simpleMul (simpleMul a b) c = simpleMul a (simpleMul b c) := by
  ext k
  fin_cases k <;> simp <;> ring

/-- The structure tensor `simpleTensor K` satisfies the associativity criterion. -/
theorem simpleTensor_assoc (K : Type*) [CommRing K] :
    TensorAssocCond (simpleTensor K) := by
  rw [← tensorMul_assoc_iff]
  intro a b c
  simp only [← simpleMul_eq_tensorMul]
  exact simpleMul_assoc a b c

@[simp]
theorem simpleMul_one_left {K : Type*} [CommRing K] (a : Fin 3 → K) :
    simpleMul ![1, 0, 0] a = a := by
  ext k
  fin_cases k <;> simp

@[simp]
theorem simpleMul_one_right {K : Type*} [CommRing K] (a : Fin 3 → K) :
    simpleMul a ![1, 0, 0] = a := by
  ext k
  fin_cases k <;> simp

/-- The vector `![1, 0, 0]` is a two-sided identity for `simpleMul`. -/
theorem simpleMul_identity {K : Type*} [CommRing K] (a : Fin 3 → K) :
    simpleMul ![1, 0, 0] a = a ∧ simpleMul a ![1, 0, 0] = a :=
  ⟨simpleMul_one_left a, simpleMul_one_right a⟩

/-- Over any commutative ring `K` with `2 ≠ 0`, `simpleMul` is noncommutative. -/
theorem simpleMul_noncomm {K : Type*} [CommRing K] (h2 : (2 : K) ≠ 0) :
    simpleMul (![0, 1, 0] : Fin 3 → K) ![0, 0, 1] ≠ simpleMul ![0, 0, 1] ![0, 1, 0] := by
  intro h
  have h1 := congr_fun h 1
  simp only [simpleMul_one, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons] at h1
  apply h2
  have h01 : (-1 : K) = 1 := by simpa using h1
  calc
    (2 : K) = 1 + 1 := one_add_one_eq_two.symm
    _ = (-1 : K) + 1 := by conv_lhs => lhs; rw [← h01]
    _ = 0 := neg_add_cancel 1

end Papers.arxiv_2505_18863
