module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: İsmail Burak Ateş, Şengül Kuru, Javier
   Negro, "SUSY hierarchies of Jaynes-Cummings Hamiltonians with different detuning parameters",
   arXiv:2504.19943v2, https://arxiv.org/abs/2504.19943v2, DOI:
   https://doi.org/10.1088/1402-4896/adf5fd. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2504_19943.HermiteStates
public import TauCeti.LinearAlgebra.Matrix.Pauli

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.UnitaryGroup

/-!
# Two-Component Spinors, Pauli Algebra, and General Matrix Darboux Transformations

This module builds the two-component matrix-operator and Darboux-intertwining framework for
Section 3 of `arXiv:2504.19943v2`.

## Main declarations

* `mat2`, `sigma0`, `sigmaX`,
  `sigmaY`, `sigmaZ`, `sigmaPlus`,
  `sigmaMinus`, `gammaMat`: explicit `2 × 2` complex Pauli
  matrices and `γ = i σ_y`, connected to `TauCeti.pauli` and `Matrix.unitaryGroup (Fin 2) ℂ`.
* `SpinorSmooth`, `SpinorSchwartz`, `SpinorLp`:
  two-component spinor spaces on `SmoothMap Ω ℂ`, Schwartz space `𝓢(ℝ, ℂ)`, and the Hilbert
  space `L²(ℝ; ℂ)²` (`PiLp 2`), with embeddings `toSpinorSmoothTopCLM`, `toSpinorLpCLM`,
  unitary transformations `liftConstMatLpCLM`, and `2 × 2` operator matrices `matOpCLM`.
* `SmoothMat2`, `matDeriv`, `smoothMatInv`,
  `mulSmoothMatOp`, `opActMat`: smooth `2 × 2` matrix functions on
  `Ω : Opens ℝ`, their differentiation, inversion when `det M(x) ≠ 0`, and columnwise operator
  action.
* `darbouxBaseHamiltonian`, `darbouxIntertwiner`,
  `darbouxSuperpotential`, `darbouxPotentialShift`,
  `darboux_intertwine`: the Section 3 matrix Darboux intertwining theorem
  `L H = H̃ L` for `H = -(1/2) ∂ₓ² + β γ ∂ₓ + V(x)` and `L = (1/√2)(∂ₓ - W(x))`.

## Source correspondence

* Section 2 (`25_JC_13august_arxiv_V2.tex`, lines 115–146): spinor notation `SpinorSmooth`,
  `SpinorSchwartz`, `SpinorLp`, Pauli matrices `sigmaX`, `sigmaY`, `sigmaZ`, `sigmaPlus`,
  `sigmaMinus`.
* Section 3 (`25_JC_13august_arxiv_V2.tex`, lines 443–513):
  * Eqs (3.2)–(3.3): `gammaMat`, `darbouxBaseHamiltonian`.
  * Eqs (3.4)–(3.11): `darbouxIntertwiner`, `opActMat_darbouxIntertwiner_eq_zero_iff`,
    `darbouxSuperpotential`, `darbouxPotentialShift`, `darboux_intertwine`.

## Formalization Notes

None.
-/

@[expose] public noncomputable section

open Complex MeasureTheory Matrix SchwartzMap SmoothMap TopologicalSpace
open scoped ComplexConjugate ContDiff InnerProductSpace

namespace Papers.arxiv_2504_19943

/-! ### 1. Explicit `2 × 2` Matrices and Pauli Algebra -/

section Matrices

/-- Construct a `2 × 2` matrix from its four entries `(a, b; c, d)` without nested `!![...]`
array notation. -/
def mat2 {α : Type*} (a b c d : α) : Matrix (Fin 2) (Fin 2) α :=
  Matrix.of fun i j ↦
    if i = 0 then (if j = 0 then a else b) else (if j = 0 then c else d)

theorem mat2_def {α : Type*} (a b c d : α) :
    mat2 a b c d =
      Matrix.of fun i j ↦
        if i = 0 then (if j = 0 then a else b) else (if j = 0 then c else d) :=
  rfl

@[simp, grind =] theorem mat2_00 {α : Type*} (a b c d : α) : mat2 a b c d 0 0 = a := rfl
@[simp, grind =] theorem mat2_01 {α : Type*} (a b c d : α) : mat2 a b c d 0 1 = b := rfl
@[simp, grind =] theorem mat2_10 {α : Type*} (a b c d : α) : mat2 a b c d 1 0 = c := rfl
@[simp, grind =] theorem mat2_11 {α : Type*} (a b c d : α) : mat2 a b c d 1 1 = d := rfl

/-- Any `2 × 2` matrix equals `mat2` of its four entries. -/
theorem eq_mat2 {α : Type*} (A : Matrix (Fin 2) (Fin 2) α) :
    A = mat2 (A 0 0) (A 0 1) (A 1 0) (A 1 1) := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

/-- Componentwise extensionality for `2 × 2` matrices. -/
theorem mat2_ext {α : Type*} {A B : Matrix (Fin 2) (Fin 2) α}
    (h00 : A 0 0 = B 0 0) (h01 : A 0 1 = B 0 1)
    (h10 : A 1 0 = B 1 0) (h11 : A 1 1 = B 1 1) : A = B := by
  ext i j; fin_cases i <;> fin_cases j <;> assumption

@[simp]
theorem mat2_zero_eq {α : Type*} [Zero α] : mat2 (0 : α) 0 0 0 = 0 := by
  apply mat2_ext <;> simp

@[simp]
theorem mat2_one_eq {α : Type*} [Zero α] [One α] : mat2 (1 : α) 0 0 1 = 1 := by
  apply mat2_ext <;> simp

@[simp]
theorem mat2_add {α : Type*} [Add α] (a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ : α) :
    mat2 a₁ b₁ c₁ d₁ + mat2 a₂ b₂ c₂ d₂ = mat2 (a₁ + a₂) (b₁ + b₂) (c₁ + c₂) (d₁ + d₂) := by
  apply mat2_ext <;> simp

@[simp]
theorem mat2_sub {α : Type*} [Sub α] (a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ : α) :
    mat2 a₁ b₁ c₁ d₁ - mat2 a₂ b₂ c₂ d₂ = mat2 (a₁ - a₂) (b₁ - b₂) (c₁ - c₂) (d₁ - d₂) := by
  apply mat2_ext <;> simp

@[simp]
theorem mat2_neg {α : Type*} [Neg α] (a b c d : α) :
    -mat2 a b c d = mat2 (-a) (-b) (-c) (-d) := by
  apply mat2_ext <;> simp

@[simp]
theorem mat2_smul {R α : Type*} [SMul R α] (r : R) (a b c d : α) :
    r • mat2 a b c d = mat2 (r • a) (r • b) (r • c) (r • d) := by
  apply mat2_ext <;> simp

@[simp]
theorem mat2_mul {α : Type*} [NonUnitalNonAssocSemiring α]
    (a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ : α) :
    mat2 a₁ b₁ c₁ d₁ * mat2 a₂ b₂ c₂ d₂ =
      mat2 (a₁ * a₂ + b₁ * c₂) (a₁ * b₂ + b₁ * d₂)
        (c₁ * a₂ + d₁ * c₂) (c₁ * b₂ + d₁ * d₂) := by
  apply mat2_ext <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

@[simp]
theorem det_mat2 {R : Type*} [CommRing R] (a b c d : R) :
    (mat2 a b c d).det = a * d - b * c := by
  simp [Matrix.det_fin_two]

@[simp]
theorem mat2_conjTranspose {α : Type*} [Star α] (a b c d : α) :
    (mat2 a b c d)ᴴ = mat2 (star a) (star c) (star b) (star d) := by
  apply mat2_ext <;> simp

/-- The `2 × 2` complex identity matrix `σ₀`. -/
def sigma0 : Matrix (Fin 2) (Fin 2) ℂ := mat2 1 0 0 1

/-- The Pauli matrix `σₓ = (0, 1; 1, 0)`. -/
def sigmaX : Matrix (Fin 2) (Fin 2) ℂ := mat2 0 1 1 0

/-- The Pauli matrix `σ_y = (0, -i; i, 0)`. -/
def sigmaY : Matrix (Fin 2) (Fin 2) ℂ := mat2 0 (-Complex.I) Complex.I 0

/-- The Pauli matrix `σ_z = (1, 0; 0, -1)`. -/
def sigmaZ : Matrix (Fin 2) (Fin 2) ℂ := mat2 1 0 0 (-1)

/-- The atomic raising matrix `σ₊ = (0, 1; 0, 0) = |e⟩⟨g|`. -/
def sigmaPlus : Matrix (Fin 2) (Fin 2) ℂ := mat2 0 1 0 0

/-- The atomic lowering matrix `σ₋ = (0, 0; 1, 0) = |g⟩⟨e|`. -/
def sigmaMinus : Matrix (Fin 2) (Fin 2) ℂ := mat2 0 0 1 0

/-- The antisymmetric `2 × 2` matrix `γ = (0, 1; -1, 0) = i σ_y`. -/
def gammaMat : Matrix (Fin 2) (Fin 2) ℂ := mat2 0 1 (-1) 0

theorem sigma0_def : sigma0 = mat2 1 0 0 1 := rfl
theorem sigmaX_def : sigmaX = mat2 0 1 1 0 := rfl
theorem sigmaY_def : sigmaY = mat2 0 (-Complex.I) Complex.I 0 := rfl
theorem sigmaZ_def : sigmaZ = mat2 1 0 0 (-1) := rfl
theorem sigmaPlus_def : sigmaPlus = mat2 0 1 0 0 := rfl
theorem sigmaMinus_def : sigmaMinus = mat2 0 0 1 0 := rfl
theorem gammaMat_def : gammaMat = mat2 0 1 (-1) 0 := rfl

@[simp] theorem sigma0_eq_one : sigma0 = 1 := by simp [sigma0_def]

/-- `sigmaX` agrees with `TauCeti.pauli ![1, 0, 0]`. -/
theorem sigmaX_eq_pauli : sigmaX = TauCeti.pauli ![1, 0, 0] := by
  apply mat2_ext <;> simp [sigmaX_def, TauCeti.pauli_apply]

/-- `sigmaY` agrees with `TauCeti.pauli ![0, 1, 0]`. -/
theorem sigmaY_eq_pauli : sigmaY = TauCeti.pauli ![0, 1, 0] := by
  apply mat2_ext <;> simp [sigmaY_def, TauCeti.pauli_apply]

/-- `sigmaZ` agrees with `TauCeti.pauli ![0, 0, 1]`. -/
theorem sigmaZ_eq_pauli : sigmaZ = TauCeti.pauli ![0, 0, 1] := by
  apply mat2_ext <;> simp [sigmaZ_def, TauCeti.pauli_apply]

/-- `gammaMat = i σ_y`. -/
theorem gammaMat_eq_I_smul_sigmaY : gammaMat = Complex.I • sigmaY := by
  apply mat2_ext <;> simp [gammaMat_def, sigmaY_def]

@[simp] theorem sigmaX_sq : sigmaX * sigmaX = 1 := by
  apply mat2_ext <;> simp [sigmaX_def]

@[simp] theorem sigmaY_sq : sigmaY * sigmaY = 1 := by
  apply mat2_ext <;> simp [sigmaY_def]

@[simp] theorem sigmaZ_sq : sigmaZ * sigmaZ = 1 := by
  apply mat2_ext <;> simp [sigmaZ_def]

@[simp] theorem gammaMat_sq : gammaMat * gammaMat = -1 := by
  apply mat2_ext <;> simp [gammaMat_def]

/-- The Pauli matrix `σₓ` is Hermitian. -/
theorem sigmaX_isHermitian : sigmaX.IsHermitian := by
  rw [sigmaX_eq_pauli]; exact TauCeti.isHermitian_pauli _

/-- The Pauli matrix `σ_y` is Hermitian. -/
theorem sigmaY_isHermitian : sigmaY.IsHermitian := by
  rw [sigmaY_eq_pauli]; exact TauCeti.isHermitian_pauli _

/-- The Pauli matrix `σ_z` is Hermitian. -/
theorem sigmaZ_isHermitian : sigmaZ.IsHermitian := by
  rw [sigmaZ_eq_pauli]; exact TauCeti.isHermitian_pauli _

/-- The Pauli matrix `σₓ` belongs to the unitary group `U(2)`. -/
theorem sigmaX_mem_unitaryGroup : sigmaX ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, star_eq_conjTranspose, sigmaX_isHermitian.eq, sigmaX_sq]

/-- The Pauli matrix `σ_y` belongs to the unitary group `U(2)`. -/
theorem sigmaY_mem_unitaryGroup : sigmaY ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, star_eq_conjTranspose, sigmaY_isHermitian.eq, sigmaY_sq]

/-- The Pauli matrix `σ_z` belongs to the unitary group `U(2)`. -/
theorem sigmaZ_mem_unitaryGroup : sigmaZ ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, star_eq_conjTranspose, sigmaZ_isHermitian.eq, sigmaZ_sq]

/-- The antisymmetric matrix `γ = (0, 1; -1, 0)` belongs to the unitary group `U(2)`. -/
theorem gammaMat_mem_unitaryGroup : gammaMat ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, star_eq_conjTranspose, gammaMat_def]
  apply mat2_ext <;> simp

end Matrices

/-! ### 2. Two-Component Spinors and `2 × 2` Operator Matrices -/

section Spinors

/-- Two-component smooth spinors `Ω → ℂ²` on an open subset `Ω ⊆ ℝ`. -/
abbrev SpinorSmooth (Ω : Opens ℝ) := Fin 2 → SmoothMap Ω ℂ

/-- Two-component Schwartz spinors `𝓢(ℝ, ℂ)²`. -/
abbrev SpinorSchwartz := Fin 2 → 𝓢(ℝ, ℂ)

/-- Two-component square-integrable spinors `L²(ℝ; ℂ)²` with genuine `L²` inner product. -/
abbrev SpinorLp := PiLp 2 (fun _ : Fin 2 ↦ Lp ℂ 2 (volume : Measure ℝ))

/-- Construct a two-component vector `Fin 2 → V` from top and bottom components `(u₀, u₁)`. -/
def spinorVec {V : Type*} (u₀ u₁ : V) : Fin 2 → V :=
  fun i ↦ if i = 0 then u₀ else u₁

theorem spinorVec_def {V : Type*} (u₀ u₁ : V) :
    spinorVec u₀ u₁ = fun i ↦ if i = 0 then u₀ else u₁ :=
  rfl

@[simp, grind =] theorem spinorVec_zero {V : Type*} (u₀ u₁ : V) : spinorVec u₀ u₁ 0 = u₀ := rfl
@[simp, grind =] theorem spinorVec_one {V : Type*} (u₀ u₁ : V) : spinorVec u₀ u₁ 1 = u₁ := rfl

/-- Construct a square-integrable two-component spinor in `SpinorLp` from its components. -/
def spinorLpVec (u₀ u₁ : Lp ℂ 2 (volume : Measure ℝ)) : SpinorLp :=
  WithLp.toLp 2 (spinorVec u₀ u₁)

theorem spinorLpVec_def (u₀ u₁ : Lp ℂ 2 (volume : Measure ℝ)) :
    spinorLpVec u₀ u₁ = WithLp.toLp 2 (spinorVec u₀ u₁) :=
  rfl

@[simp, grind =]
theorem spinorLpVec_apply (u₀ u₁ : Lp ℂ 2 (volume : Measure ℝ)) (i : Fin 2) :
    spinorLpVec u₀ u₁ i = spinorVec u₀ u₁ i :=
  rfl

/-- Canonical continuous `ℂ`-linear inclusion `𝓢(ℝ, ℂ)² →L[ℂ] C^∞(ℝ, ℂ)²`. -/
def toSpinorSmoothTopCLM : SpinorSchwartz →L[ℂ] SpinorSmooth ⊤ :=
  { toFun := fun u i ↦ SchwartzMap.toSmoothMapTopCLM ℂ (u i)
    map_add' := fun u v ↦ funext fun i ↦ by simp
    map_smul' := fun c u ↦ funext fun i ↦ by simp
    cont := continuous_pi fun i ↦
      (SchwartzMap.toSmoothMapTopCLM ℂ).continuous.comp (continuous_apply i) }

theorem toSpinorSmoothTopCLM_def :
    (toSpinorSmoothTopCLM : SpinorSchwartz → SpinorSmooth ⊤) =
      fun u i ↦ SchwartzMap.toSmoothMapTopCLM ℂ (u i) :=
  rfl

@[simp, grind =]
theorem toSpinorSmoothTopCLM_apply (u : SpinorSchwartz) (i : Fin 2) :
    toSpinorSmoothTopCLM u i = SchwartzMap.toSmoothMapTopCLM ℂ (u i) :=
  rfl

/-- `toSpinorSmoothTopCLM` is injective. -/
theorem toSpinorSmoothTopCLM_injective : Function.Injective toSpinorSmoothTopCLM := by
  intro u v h
  exact funext fun i ↦ SchwartzMap.toSmoothMapTopCLM_injective ℂ (congrFun h i)

/-- Canonical continuous `ℂ`-linear embedding `𝓢(ℝ, ℂ)² →L[ℂ] L²(ℝ; ℂ)²`. -/
def toSpinorLpCLM : SpinorSchwartz →L[ℂ] SpinorLp :=
  { toFun := fun u ↦ WithLp.toLp 2 (fun i ↦ SchwartzMap.toLpCLM ℂ ℂ 2 volume (u i))
    map_add' := fun u v ↦ PiLp.ext fun i ↦
      map_add (SchwartzMap.toLpCLM ℂ ℂ 2 volume) (u i) (v i)
    map_smul' := fun c u ↦ PiLp.ext fun i ↦
      map_smul (SchwartzMap.toLpCLM ℂ ℂ 2 volume) c (u i)
    cont :=
      let eqv :=
        PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin 2 ↦ Lp ℂ 2 (volume : Measure ℝ))
      eqv.symm.continuous.comp
        (continuous_pi fun i ↦
          (SchwartzMap.toLpCLM ℂ ℂ 2 volume).continuous.comp (continuous_apply i)) }

theorem toSpinorLpCLM_def :
    (toSpinorLpCLM : SpinorSchwartz → SpinorLp) =
      fun u ↦ WithLp.toLp 2 (fun i ↦ SchwartzMap.toLpCLM ℂ ℂ 2 volume (u i)) :=
  rfl

@[simp, grind =]
theorem toSpinorLpCLM_apply (u : SpinorSchwartz) (i : Fin 2) :
    toSpinorLpCLM u i = SchwartzMap.toLpCLM ℂ ℂ 2 volume (u i) :=
  rfl

/-- `toSpinorLpCLM` is injective. -/
theorem toSpinorLpCLM_injective : Function.Injective toSpinorLpCLM := by
  intro u v h
  refine funext fun i ↦ SchwartzMap.injective_toLp 2 (volume : Measure ℝ) ?_
  have hi := congrArg (fun w : SpinorLp ↦ w i) h
  simpa only [toSpinorLpCLM_apply, SchwartzMap.toLpCLM_apply] using hi

/-- Inner product of two spinors in `SpinorLp` expands as the sum of component `L²` inner
products. -/
theorem inner_spinorLp (u v : SpinorLp) :
    inner ℂ u v = inner ℂ (u 0) (v 0) + inner ℂ (u 1) (v 1) := by
  rw [PiLp.inner_apply, Fin.sum_univ_two, add_comm]

/-- Left multiplication by a constant `2 × 2` complex matrix on `SpinorLp`. -/
def liftConstMatLpCLM (A : Matrix (Fin 2) (Fin 2) ℂ) : SpinorLp →L[ℂ] SpinorLp :=
  { toFun := fun u ↦ WithLp.toLp 2 (fun i ↦ ∑ j : Fin 2, A i j • u j)
    map_add' := fun u v ↦ PiLp.ext fun i ↦ by
      change (∑ j : Fin 2, A i j • (u + v) j) =
        (∑ j : Fin 2, A i j • u j) + ∑ j : Fin 2, A i j • v j
      simp only [Fin.sum_univ_two, PiLp.add_apply, smul_add]
      abel
    map_smul' := fun c u ↦ PiLp.ext fun i ↦ by
      change (∑ j : Fin 2, A i j • (c • u) j) = c • ∑ j : Fin 2, A i j • u j
      simp only [Fin.sum_univ_two, PiLp.smul_apply, smul_add, smul_smul, mul_comm]
    cont := by
      let eqv :=
        PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin 2 ↦ Lp ℂ 2 (volume : Measure ℝ))
      refine eqv.symm.continuous.comp (continuous_pi fun i ↦ ?_)
      have hsum : (fun u : SpinorLp ↦ ∑ j : Fin 2, A i j • u j) =
          fun u ↦ A i 0 • eqv u 0 + A i 1 • eqv u 1 := funext fun u ↦ Fin.sum_univ_two _
      rw [hsum]
      exact (((continuous_apply 0).comp eqv.continuous).const_smul (A i 0)).add
        (((continuous_apply 1).comp eqv.continuous).const_smul (A i 1)) }

@[simp, grind =]
theorem liftConstMatLpCLM_apply (A : Matrix (Fin 2) (Fin 2) ℂ) (u : SpinorLp) (i : Fin 2) :
    liftConstMatLpCLM A u i = ∑ j : Fin 2, A i j • u j :=
  rfl

@[simp]
theorem liftConstMatLpCLM_one :
    liftConstMatLpCLM (1 : Matrix (Fin 2) (Fin 2) ℂ) = ContinuousLinearMap.id ℂ SpinorLp := by
  ext1 u
  refine PiLp.ext fun i ↦ ?_
  change (∑ j : Fin 2, (1 : Matrix (Fin 2) (Fin 2) ℂ) i j • u j) = u i
  rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;> simp [Fin.sum_univ_two]

/-- Lifting constant `2 × 2` matrices to `SpinorLp` respects matrix multiplication. -/
theorem liftConstMatLpCLM_mul (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    (liftConstMatLpCLM A).comp (liftConstMatLpCLM B) = liftConstMatLpCLM (A * B) := by
  ext1 u
  refine PiLp.ext fun i ↦ ?_
  change (∑ x : Fin 2, A i x • ∑ y : Fin 2, B x y • u y) =
    ∑ j : Fin 2, (A * B) i j • u j
  simp only [Fin.sum_univ_two, Matrix.mul_apply, smul_add, add_smul, smul_smul]
  abel

/-- Adjoint identity for constant `2 × 2` matrices acting on `SpinorLp`. -/
theorem inner_liftConstMatLpCLM_eq_conjTranspose (A : Matrix (Fin 2) (Fin 2) ℂ)
    (u v : SpinorLp) :
    inner ℂ u (liftConstMatLpCLM A v) = inner ℂ (liftConstMatLpCLM Aᴴ u) v := by
  simp only [PiLp.inner_apply, liftConstMatLpCLM_apply, inner_sum, inner_smul_right, sum_inner,
    inner_smul_left, Matrix.conjTranspose_apply, star_def, Complex.conj_conj]
  rw [Finset.sum_comm]

/-- Action of a unitary `2 × 2` matrix preserves the Hilbert inner product on `SpinorLp`. -/
theorem inner_liftConstMatLpCLM_of_mem_unitaryGroup {U : Matrix (Fin 2) (Fin 2) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin 2) ℂ) (u v : SpinorLp) :
    inner ℂ (liftConstMatLpCLM U u) (liftConstMatLpCLM U v) = inner ℂ u v := by
  rw [inner_liftConstMatLpCLM_eq_conjTranspose]
  have h1 : (liftConstMatLpCLM Uᴴ).comp (liftConstMatLpCLM U) =
      ContinuousLinearMap.id ℂ SpinorLp := by
    rw [liftConstMatLpCLM_mul, show Uᴴ * U = 1 from by simpa [star_eq_conjTranspose] using hU.1,
      liftConstMatLpCLM_one]
  exact congrArg (fun w ↦ inner ℂ w v)
    (ContinuousLinearMap.ext_iff.mp h1 u)

/-- Action of a `2 × 2` matrix of continuous `ℂ`-linear operators on `Fin 2 → V`. -/
def matOpCLM {V : Type*} [TopologicalSpace V] [AddCommGroup V] [IsTopologicalAddGroup V]
    [Module ℂ V]
    (M : Matrix (Fin 2) (Fin 2) (V →L[ℂ] V)) : (Fin 2 → V) →L[ℂ] (Fin 2 → V) :=
  { toFun := fun u i ↦ ∑ j : Fin 2, M i j (u j)
    map_add' := fun u v ↦ funext fun i ↦ by
      simp [map_add, Finset.sum_add_distrib]
    map_smul' := fun c u ↦ funext fun i ↦ by
      simp [Fin.sum_univ_two, map_smul, smul_add]
    cont := by
      refine continuous_pi fun i ↦ ?_
      have hsum : (fun u : Fin 2 → V ↦ ∑ j : Fin 2, M i j (u j)) =
          fun u ↦ M i 0 (u 0) + M i 1 (u 1) := funext fun u ↦ Fin.sum_univ_two _
      rw [hsum]
      exact ((M i 0).continuous.comp (continuous_apply 0)).add
        ((M i 1).continuous.comp (continuous_apply 1)) }

section MatOpCLM

variable {V : Type*} [TopologicalSpace V] [AddCommGroup V] [IsTopologicalAddGroup V]
  [Module ℂ V]

@[simp, grind =]
theorem matOpCLM_apply (M : Matrix (Fin 2) (Fin 2) (V →L[ℂ] V)) (u : Fin 2 → V) (i : Fin 2) :
    matOpCLM M u i = ∑ j : Fin 2, M i j (u j) :=
  rfl

@[simp]
theorem matOpCLM_zero :
    matOpCLM (0 : Matrix (Fin 2) (Fin 2) (V →L[ℂ] V)) = 0 := by
  ext1 u
  refine funext fun i ↦ ?_
  simp

@[simp]
theorem matOpCLM_one :
    matOpCLM (1 : Matrix (Fin 2) (Fin 2) (V →L[ℂ] V)) = ContinuousLinearMap.id ℂ (Fin 2 → V) := by
  ext1 u
  refine funext fun i ↦ ?_
  rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;> simp [Fin.sum_univ_two]

@[simp]
theorem matOpCLM_add (M N : Matrix (Fin 2) (Fin 2) (V →L[ℂ] V)) :
    matOpCLM (M + N) = matOpCLM M + matOpCLM N := by
  ext1 u
  refine funext fun i ↦ ?_
  simp [Finset.sum_add_distrib]

@[simp]
theorem matOpCLM_sub (M N : Matrix (Fin 2) (Fin 2) (V →L[ℂ] V)) :
    matOpCLM (M - N) = matOpCLM M - matOpCLM N := by
  ext1 u
  refine funext fun i ↦ ?_
  simp [Finset.sum_sub_distrib]

@[simp]
theorem matOpCLM_neg (M : Matrix (Fin 2) (Fin 2) (V →L[ℂ] V)) :
    matOpCLM (-M) = -matOpCLM M := by
  ext1 u
  refine funext fun i ↦ ?_
  simp

@[simp]
theorem matOpCLM_smul [ContinuousConstSMul ℂ V] (c : ℂ)
    (M : Matrix (Fin 2) (Fin 2) (V →L[ℂ] V)) :
    matOpCLM (c • M) = c • matOpCLM M := by
  ext1 u
  refine funext fun i ↦ ?_
  simp

/-- Composition of `matOpCLM` corresponds to matrix multiplication of operator matrices. -/
theorem matOpCLM_mul (M N : Matrix (Fin 2) (Fin 2) (V →L[ℂ] V)) :
    (matOpCLM M).comp (matOpCLM N) = matOpCLM (M * N) := by
  ext1 u
  refine funext fun i ↦ ?_
  simp only [ContinuousLinearMap.comp_apply, matOpCLM_apply, map_sum, Matrix.mul_apply,
    sum_apply, mul_apply_eq_comp]
  exact Finset.sum_comm

end MatOpCLM

section LiftConstMatOp

variable {V : Type*} [TopologicalSpace V] [AddCommGroup V] [Module ℂ V]
  [ContinuousConstSMul ℂ V]

/-- Lift a scalar `2 × 2` complex matrix into a `2 × 2` matrix of scalar multiples of `id`. -/
def liftConstMatOp (C : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix (Fin 2) (Fin 2) (V →L[ℂ] V) :=
  Matrix.of fun i j ↦ C i j • ContinuousLinearMap.id ℂ V

@[simp, grind =]
theorem liftConstMatOp_apply (C : Matrix (Fin 2) (Fin 2) ℂ) (i j : Fin 2) :
    liftConstMatOp (V := V) C i j = C i j • ContinuousLinearMap.id ℂ V :=
  rfl

@[simp]
theorem liftConstMatOp_one :
    liftConstMatOp (V := V) (1 : Matrix (Fin 2) (Fin 2) ℂ) = 1 := by
  ext i j v
  fin_cases i <;> fin_cases j <;> simp

/-- Lifting constant `2 × 2` matrices to operator matrices respects matrix multiplication. -/
theorem liftConstMatOp_mul [IsTopologicalAddGroup V] (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    liftConstMatOp (V := V) (A * B) = liftConstMatOp A * liftConstMatOp B := by
  ext i j v
  simp only [liftConstMatOp_apply, Matrix.mul_apply, sum_apply, smul_apply,
    ContinuousLinearMap.id_apply, mul_apply_eq_comp, Finset.sum_smul, smul_smul]

end LiftConstMatOp

/-- Schwartz-to-smooth intertwining for `2 × 2` matrices of operators. -/
theorem matOpCLM_toSpinorSmoothTopCLM
    (MS : Matrix (Fin 2) (Fin 2) (𝓢(ℝ, ℂ) →L[ℂ] 𝓢(ℝ, ℂ)))
    (MC : Matrix (Fin 2) (Fin 2) (SmoothMap (⊤ : Opens ℝ) ℂ →L[ℂ] SmoothMap (⊤ : Opens ℝ) ℂ))
    (h : ∀ i j f, SchwartzMap.toSmoothMapTopCLM ℂ (MS i j f) =
      MC i j (SchwartzMap.toSmoothMapTopCLM ℂ f))
    (u : SpinorSchwartz) :
    toSpinorSmoothTopCLM (matOpCLM MS u) = matOpCLM MC (toSpinorSmoothTopCLM u) := by
  refine funext fun i ↦ ?_
  simp only [toSpinorSmoothTopCLM_apply, matOpCLM_apply, map_sum, h]

/-- `toSpinorLpCLM` intertwines `liftConstMatOp A` with `liftConstMatLpCLM A`. -/
theorem toSpinorLpCLM_liftConstMatOp (A : Matrix (Fin 2) (Fin 2) ℂ) (u : SpinorSchwartz) :
    toSpinorLpCLM (matOpCLM (liftConstMatOp A) u) = liftConstMatLpCLM A (toSpinorLpCLM u) := by
  refine PiLp.ext fun i ↦ ?_
  change (∑ j : Fin 2, (SchwartzMap.toLpCLM ℂ ℂ 2 volume) (A i j • u j)) =
    ∑ j : Fin 2, A i j • SchwartzMap.toLpCLM ℂ ℂ 2 volume (u j)
  rw [Fin.sum_univ_two, Fin.sum_univ_two, map_smul, map_smul]

/-- General `L²(ℝ; ℂ)²` formal adjoint criterion for `2 × 2` matrices of Schwartz operators. -/
theorem inner_toSpinorLp_matOpCLM
    (M Mdag : Matrix (Fin 2) (Fin 2) (𝓢(ℝ, ℂ) →L[ℂ] 𝓢(ℝ, ℂ)))
    (hadj : ∀ i j (f g : 𝓢(ℝ, ℂ)),
      inner ℂ (SchwartzMap.toLpCLM ℂ ℂ 2 volume f) (SchwartzMap.toLpCLM ℂ ℂ 2 volume (M i j g)) =
        inner ℂ (SchwartzMap.toLpCLM ℂ ℂ 2 volume (Mdag j i f))
          (SchwartzMap.toLpCLM ℂ ℂ 2 volume g))
    (u v : SpinorSchwartz) :
    inner ℂ (toSpinorLpCLM u) (toSpinorLpCLM (matOpCLM M v)) =
      inner ℂ (toSpinorLpCLM (matOpCLM Mdag u)) (toSpinorLpCLM v) := by
  simp only [PiLp.inner_apply, toSpinorLpCLM_apply, matOpCLM_apply, map_sum, inner_sum, sum_inner]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ hadj i j (u i) (v j)

end Spinors

/-! ### 3. Smooth `2 × 2` Matrix Functions and Section 3 General Darboux Theorem -/

section SmoothMatrices

/-- `2 × 2` matrices with entries in `SmoothMap Ω ℂ`. -/
abbrev SmoothMat2 (Ω : Opens ℝ) := Matrix (Fin 2) (Fin 2) (SmoothMap Ω ℂ)

variable {Ω : Opens ℝ}

/-- Constant `2 × 2` complex matrix viewed in `SmoothMat2 Ω`. -/
def constSmoothMat (Ω : Opens ℝ) (C : Matrix (Fin 2) (Fin 2) ℂ) : SmoothMat2 Ω :=
  Matrix.of fun i j ↦ SmoothMap.const (C i j)

@[simp, grind =]
theorem constSmoothMat_apply (C : Matrix (Fin 2) (Fin 2) ℂ) (i j : Fin 2) (x : Ω) :
    constSmoothMat Ω C i j x = C i j :=
  rfl

@[simp]
theorem constSmoothMat_zero : constSmoothMat Ω 0 = 0 := by
  ext i j x; simp

@[simp]
theorem constSmoothMat_one : constSmoothMat Ω 1 = 1 := by
  ext i j x
  fin_cases i <;> fin_cases j <;> simp

@[simp]
theorem constSmoothMat_add (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    constSmoothMat Ω (A + B) = constSmoothMat Ω A + constSmoothMat Ω B := by
  ext i j x; simp

@[simp]
theorem constSmoothMat_sub (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    constSmoothMat Ω (A - B) = constSmoothMat Ω A - constSmoothMat Ω B := by
  ext i j x; simp

@[simp]
theorem constSmoothMat_smul (c : ℂ) (A : Matrix (Fin 2) (Fin 2) ℂ) :
    constSmoothMat Ω (c • A) = c • constSmoothMat Ω A := by
  ext i j x; simp

@[simp]
theorem constSmoothMat_mul (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    constSmoothMat Ω (A * B) = constSmoothMat Ω A * constSmoothMat Ω B := by
  ext i j x
  simp [Matrix.mul_apply]

private lemma derivSmoothCLM_mulLeftCLM (g f : SmoothMap Ω ℂ) :
    derivSmoothCLM Ω (SmoothMap.mulLeftCLM g f) =
      SmoothMap.mulLeftCLM (derivSmoothCLM Ω g) f +
        SmoothMap.mulLeftCLM g (derivSmoothCLM Ω f) := by
  rw [derivSmoothCLM_def, SmoothMap.lineDerivCLM_mulLeftCLM]

private lemma derivSmoothCLM_mul (g f : SmoothMap Ω ℂ) :
    derivSmoothCLM Ω (g * f) = derivSmoothCLM Ω g * f + g * derivSmoothCLM Ω f := by
  have hg : g * f = SmoothMap.mulLeftCLM g f := by
    ext x
    simp [smul_eq_mul]
  rw [hg, derivSmoothCLM_mulLeftCLM]
  ext x
  simp [smul_eq_mul]

/-- Entrywise `x`-derivative `M_x` of a smooth `2 × 2` matrix function `M : SmoothMat2 Ω`. -/
def matDeriv (Ω : Opens ℝ) (A : SmoothMat2 Ω) : SmoothMat2 Ω :=
  Matrix.of fun i j ↦ derivSmoothCLM Ω (A i j)

@[simp, grind =]
theorem matDeriv_apply (A : SmoothMat2 Ω) (i j : Fin 2) :
    matDeriv Ω A i j = derivSmoothCLM Ω (A i j) :=
  rfl

@[simp]
theorem matDeriv_constSmoothMat (C : Matrix (Fin 2) (Fin 2) ℂ) :
    matDeriv Ω (constSmoothMat Ω C) = 0 := by
  ext i j x
  change derivSmoothCLM Ω (SmoothMap.const (C i j)) x = 0
  rw [derivSmoothCLM_def, SmoothMap.lineDerivCLM_const]; rfl

@[simp]
theorem matDeriv_add (A B : SmoothMat2 Ω) :
    matDeriv Ω (A + B) = matDeriv Ω A + matDeriv Ω B := by
  ext i j x; simp [map_add]

@[simp]
theorem matDeriv_sub (A B : SmoothMat2 Ω) :
    matDeriv Ω (A - B) = matDeriv Ω A - matDeriv Ω B := by
  ext i j x; simp [map_sub]

@[simp]
theorem matDeriv_neg (A : SmoothMat2 Ω) :
    matDeriv Ω (-A) = -matDeriv Ω A := by
  ext i j x; simp

@[simp]
theorem matDeriv_smul (c : ℂ) (A : SmoothMat2 Ω) :
    matDeriv Ω (c • A) = c • matDeriv Ω A := by
  ext i j x; simp

/-- Leibniz rule for the derivative of a product of smooth `2 × 2` matrices:
`(A * B)_x = A_x * B + A * B_x`. -/
theorem matDeriv_mul (A B : SmoothMat2 Ω) :
    matDeriv Ω (A * B) = matDeriv Ω A * B + A * matDeriv Ω B := by
  ext i j x
  rw [matDeriv_apply, Matrix.mul_apply, Fin.sum_univ_two, map_add,
    derivSmoothCLM_mul, derivSmoothCLM_mul]
  simp only [_root_.add_apply, _root_.mul_apply, Matrix.add_apply, Matrix.mul_apply,
    Fin.sum_univ_two, matDeriv_apply]
  ring

/-- Pointwise multiplicative inverse of a nonvanishing `d : SmoothMap Ω ℂ`. -/
def smoothInv (d : SmoothMap Ω ℂ) (hd : ∀ x : Ω, d x ≠ 0) : SmoothMap Ω ℂ :=
  SmoothMap.ofContDiffOn (fun t ↦ (d.extend t)⁻¹) <|
    d.contDiffOn_extend.inv fun t ht ↦ by
      rw [d.extend_apply_of_mem ht]
      exact hd ⟨t, ht⟩

@[simp, grind =]
theorem smoothInv_apply (d : SmoothMap Ω ℂ) (hd : ∀ x : Ω, d x ≠ 0) (x : Ω) :
    smoothInv d hd x = (d x)⁻¹ := by
  change (d.extend x.1)⁻¹ = (d x)⁻¹
  rw [d.extend_coe]

/-- Pointwise right-inverse identity `d * smoothInv d hd = 1` on `SmoothMap Ω ℂ`. -/
theorem mul_smoothInv (d : SmoothMap Ω ℂ) (hd : ∀ x : Ω, d x ≠ 0) :
    d * smoothInv d hd = 1 := by
  ext x
  simp [mul_inv_cancel₀ (hd x)]

/-- Pointwise left-inverse identity `smoothInv d hd * d = 1` on `SmoothMap Ω ℂ`. -/
theorem smoothInv_mul (d : SmoothMap Ω ℂ) (hd : ∀ x : Ω, d x ≠ 0) :
    smoothInv d hd * d = 1 := by
  ext x
  simp [inv_mul_cancel₀ (hd x)]

/-- Smooth inverse `M⁻¹` of a `2 × 2` smooth matrix whose determinant is nowhere zero on `Ω`. -/
def smoothMatInv (M : SmoothMat2 Ω) (hdet : ∀ x : Ω, (M.det) x ≠ 0) : SmoothMat2 Ω :=
  smoothInv M.det hdet • M.adjugate

theorem smoothMatInv_def (M : SmoothMat2 Ω) (hdet : ∀ x : Ω, (M.det) x ≠ 0) :
    smoothMatInv M hdet = smoothInv M.det hdet • M.adjugate :=
  rfl

/-- Right-inverse identity `M * smoothMatInv M hdet = 1` for smooth `2 × 2` matrices. -/
theorem mul_smoothMatInv (M : SmoothMat2 Ω) (hdet : ∀ x : Ω, (M.det) x ≠ 0) :
    M * smoothMatInv M hdet = 1 := by
  rw [smoothMatInv_def, Matrix.mul_smul, Matrix.mul_adjugate, smul_smul,
    mul_comm (smoothInv M.det hdet), mul_smoothInv, one_smul]

/-- Left-inverse identity `smoothMatInv M hdet * M = 1` for smooth `2 × 2` matrices. -/
theorem smoothMatInv_mul (M : SmoothMat2 Ω) (hdet : ∀ x : Ω, (M.det) x ≠ 0) :
    smoothMatInv M hdet * M = 1 := by
  rw [smoothMatInv_def, Matrix.smul_mul, Matrix.adjugate_mul, smul_smul,
    smoothInv_mul, one_smul]

end SmoothMatrices

section DarbouxTheorem

variable {Ω : Opens ℝ}

/-- Left multiplication operator on `SpinorSmooth Ω` induced by `A : SmoothMat2 Ω`. -/
def mulSmoothMatOp (Ω : Opens ℝ) (A : SmoothMat2 Ω) :
    SpinorSmooth Ω →L[ℂ] SpinorSmooth Ω :=
  matOpCLM (Matrix.of fun i j ↦ SmoothMap.mulLeftCLM (A i j))

@[simp, grind =]
theorem mulSmoothMatOp_apply (A : SmoothMat2 Ω) (u : SpinorSmooth Ω) (i : Fin 2) :
    mulSmoothMatOp Ω A u i = ∑ j : Fin 2, SmoothMap.mulLeftCLM (A i j) (u j) :=
  rfl

@[simp]
theorem mulSmoothMatOp_zero : mulSmoothMatOp Ω 0 = 0 := by
  ext1 u
  refine funext fun i ↦ ?_
  ext x
  simp [Fin.sum_univ_two]

@[simp]
theorem mulSmoothMatOp_one :
    mulSmoothMatOp Ω 1 = ContinuousLinearMap.id ℂ (SpinorSmooth Ω) := by
  ext1 u
  refine funext fun i ↦ ?_
  ext x
  rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;>
    simp [Fin.sum_univ_two, smul_eq_mul]

@[simp]
theorem mulSmoothMatOp_add (A B : SmoothMat2 Ω) :
    mulSmoothMatOp Ω (A + B) = mulSmoothMatOp Ω A + mulSmoothMatOp Ω B := by
  ext1 u
  refine funext fun i ↦ ?_
  ext x
  simp only [mulSmoothMatOp_apply, Fin.sum_univ_two, Matrix.add_apply,
    SmoothMap.mulLeftCLM_apply, smul_eq_mul, add_apply, Pi.add_apply, _root_.add_apply]
  ring

@[simp]
theorem mulSmoothMatOp_sub (A B : SmoothMat2 Ω) :
    mulSmoothMatOp Ω (A - B) = mulSmoothMatOp Ω A - mulSmoothMatOp Ω B := by
  ext1 u
  refine funext fun i ↦ ?_
  ext x
  simp only [mulSmoothMatOp_apply, Fin.sum_univ_two, Matrix.sub_apply,
    SmoothMap.mulLeftCLM_apply, smul_eq_mul, sub_apply, Pi.sub_apply, _root_.add_apply,
    _root_.sub_apply]
  ring

@[simp]
theorem mulSmoothMatOp_neg (A : SmoothMat2 Ω) :
    mulSmoothMatOp Ω (-A) = -mulSmoothMatOp Ω A := by
  ext1 u
  refine funext fun i ↦ ?_
  ext x
  simp only [mulSmoothMatOp_apply, Fin.sum_univ_two, Matrix.neg_apply,
    SmoothMap.mulLeftCLM_apply, smul_eq_mul, neg_apply, Pi.neg_apply, _root_.add_apply,
    _root_.neg_apply]
  ring

@[simp]
theorem mulSmoothMatOp_smul (c : ℂ) (A : SmoothMat2 Ω) :
    mulSmoothMatOp Ω (c • A) = c • mulSmoothMatOp Ω A := by
  ext1 u
  refine funext fun i ↦ ?_
  ext x
  simp only [mulSmoothMatOp_apply, Fin.sum_univ_two, Matrix.smul_apply,
    SmoothMap.mulLeftCLM_apply, smul_eq_mul, smul_apply, Pi.smul_apply, _root_.add_apply,
    _root_.smul_apply]
  ring

/-- Composition of smooth matrix multiplication operators matches matrix multiplication. -/
theorem mulSmoothMatOp_mul (A B : SmoothMat2 Ω) :
    (mulSmoothMatOp Ω A).comp (mulSmoothMatOp Ω B) = mulSmoothMatOp Ω (A * B) := by
  ext1 u
  refine funext fun i ↦ ?_
  ext x
  simp only [ContinuousLinearMap.comp_apply, mulSmoothMatOp_apply, Fin.sum_univ_two, map_add,
    SmoothMap.mulLeftCLM_apply, smul_eq_mul, _root_.add_apply, Matrix.mul_apply, _root_.mul_apply]
  ring

/-- `mulSmoothMatOp Ω (constSmoothMat Ω C)` equals `matOpCLM (liftConstMatOp C)`. -/
theorem mulSmoothMatOp_constSmoothMat (C : Matrix (Fin 2) (Fin 2) ℂ) :
    mulSmoothMatOp Ω (constSmoothMat Ω C) = matOpCLM (liftConstMatOp C) := by
  ext1 u
  refine funext fun i ↦ ?_
  ext x
  simp [Fin.sum_univ_two, smul_eq_mul]

/-- Componentwise differentiation operator `∂ₓ` on `SpinorSmooth Ω`. -/
def diagDerivOp (Ω : Opens ℝ) : SpinorSmooth Ω →L[ℂ] SpinorSmooth Ω :=
  matOpCLM (Matrix.of fun i j ↦ if i = j then derivSmoothCLM Ω else 0)

@[simp, grind =]
theorem diagDerivOp_apply (u : SpinorSmooth Ω) (i : Fin 2) :
    diagDerivOp Ω u i = derivSmoothCLM Ω (u i) := by
  rw [diagDerivOp, matOpCLM_apply, Fin.sum_univ_two]
  rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;> simp

/-- Matrix Leibniz rule `(∂ₓ ∘ A) = A_x + A ∘ ∂ₓ` on `SpinorSmooth Ω`. -/
theorem diagDerivOp_comp_mulSmoothMatOp (A : SmoothMat2 Ω) :
    (diagDerivOp Ω).comp (mulSmoothMatOp Ω A) =
      mulSmoothMatOp Ω (matDeriv Ω A) + (mulSmoothMatOp Ω A).comp (diagDerivOp Ω) := by
  ext1 u
  refine funext fun i ↦ ?_
  ext x
  simp only [ContinuousLinearMap.comp_apply, diagDerivOp_apply, mulSmoothMatOp_apply,
    Fin.sum_univ_two, map_add, derivSmoothCLM_mulLeftCLM, _root_.add_apply, matDeriv_apply,
    add_apply, Pi.add_apply]
  ring

/-- Iterated Leibniz rule `(∂ₓ² ∘ A) = A_{xx} + 2 A_x ∘ ∂ₓ + A ∘ ∂ₓ²` on `SpinorSmooth Ω`. -/
theorem diagDerivOp_sq_comp_mulSmoothMatOp (A : SmoothMat2 Ω) :
    (diagDerivOp Ω ^ 2).comp (mulSmoothMatOp Ω A) =
      mulSmoothMatOp Ω (matDeriv Ω (matDeriv Ω A)) +
        (2 : ℂ) • (mulSmoothMatOp Ω (matDeriv Ω A)).comp (diagDerivOp Ω) +
        (mulSmoothMatOp Ω A).comp (diagDerivOp Ω ^ 2) := by
  have hsq : (diagDerivOp Ω ^ 2 : SpinorSmooth Ω →L[ℂ] SpinorSmooth Ω) =
      (diagDerivOp Ω).comp (diagDerivOp Ω) := rfl
  rw [hsq, ContinuousLinearMap.comp_assoc, diagDerivOp_comp_mulSmoothMatOp,
    ContinuousLinearMap.comp_add, diagDerivOp_comp_mulSmoothMatOp,
    ← ContinuousLinearMap.comp_assoc, diagDerivOp_comp_mulSmoothMatOp]
  ext1 u
  refine funext fun i ↦ ?_
  ext x
  simp only [add_apply, ContinuousLinearMap.comp_apply, smul_apply, Pi.add_apply, Pi.smul_apply,
    _root_.add_apply, _root_.smul_apply, smul_eq_mul]
  ring

/-- Constant matrix multipliers commute with `diagDerivOp Ω`. -/
theorem diagDerivOp_comp_constSmoothMat (C : Matrix (Fin 2) (Fin 2) ℂ) :
    (diagDerivOp Ω).comp (mulSmoothMatOp Ω (constSmoothMat Ω C)) =
      (mulSmoothMatOp Ω (constSmoothMat Ω C)).comp (diagDerivOp Ω) := by
  rw [diagDerivOp_comp_mulSmoothMatOp, matDeriv_constSmoothMat, mulSmoothMatOp_zero, zero_add]

/-- Action of a spinor operator `T` columnwise on a smooth `2 × 2` matrix `M`. -/
def opActMat (T : SpinorSmooth Ω →L[ℂ] SpinorSmooth Ω) (M : SmoothMat2 Ω) : SmoothMat2 Ω :=
  Matrix.of fun i k ↦ T (fun j ↦ M j k) i

@[simp, grind =]
theorem opActMat_apply (T : SpinorSmooth Ω →L[ℂ] SpinorSmooth Ω)
    (M : SmoothMat2 Ω) (i k : Fin 2) :
    opActMat T M i k = T (fun j ↦ M j k) i :=
  rfl

@[simp]
theorem opActMat_zero (T : SpinorSmooth Ω →L[ℂ] SpinorSmooth Ω) :
    opActMat T 0 = 0 := by
  ext i k x
  change T (0 : SpinorSmooth Ω) i x = 0
  simp

/-- Columnwise operator action `opActMat` is additive in the operator. -/
theorem opActMat_add (T₁ T₂ : SpinorSmooth Ω →L[ℂ] SpinorSmooth Ω) (M : SmoothMat2 Ω) :
    opActMat (T₁ + T₂) M = opActMat T₁ M + opActMat T₂ M := by
  ext i k x; rfl

/-- Columnwise operator action `opActMat` preserves operator subtraction. -/
theorem opActMat_sub (T₁ T₂ : SpinorSmooth Ω →L[ℂ] SpinorSmooth Ω) (M : SmoothMat2 Ω) :
    opActMat (T₁ - T₂) M = opActMat T₁ M - opActMat T₂ M := by
  ext i k x; rfl

/-- Columnwise operator action `opActMat` converts operator composition into iterated action. -/
theorem opActMat_comp (T₁ T₂ : SpinorSmooth Ω →L[ℂ] SpinorSmooth Ω) (M : SmoothMat2 Ω) :
    opActMat (T₁.comp T₂) M = opActMat T₁ (opActMat T₂ M) := by
  ext i k x; rfl

@[simp]
theorem opActMat_mulSmoothMatOp (A M : SmoothMat2 Ω) :
    opActMat (mulSmoothMatOp Ω A) M = A * M := by
  ext i k x
  simp [Matrix.mul_apply]

@[simp]
theorem opActMat_diagDerivOp (M : SmoothMat2 Ω) :
    opActMat (diagDerivOp Ω) M = matDeriv Ω M := by
  ext i k x
  rw [opActMat_apply, diagDerivOp_apply, matDeriv_apply]

/-- Right multiplication by a constant matrix `E` commutes with `opActMat T`. -/
theorem opActMat_rightMul_const (T : SpinorSmooth Ω →L[ℂ] SpinorSmooth Ω)
    (M : SmoothMat2 Ω) (E : Matrix (Fin 2) (Fin 2) ℂ) :
    opActMat T (M * constSmoothMat Ω E) = opActMat T M * constSmoothMat Ω E := by
  ext i k x
  have hcol : (fun j ↦ (M * constSmoothMat Ω E) j k) =
      E 0 k • (fun j ↦ M j 0) + E 1 k • (fun j ↦ M j 1) := by
    ext j y
    simp only [Matrix.mul_apply, Fin.sum_univ_two, constSmoothMat_apply, Pi.add_apply,
      Pi.smul_apply, _root_.add_apply, _root_.mul_apply, _root_.smul_apply, smul_eq_mul]
    ring
  rw [opActMat_apply, hcol, map_add, map_smul, map_smul]
  simp only [Pi.add_apply, Pi.smul_apply, _root_.add_apply, _root_.smul_apply, smul_eq_mul,
    Matrix.mul_apply, Fin.sum_univ_two, constSmoothMat_apply, opActMat_apply, _root_.mul_apply]
  ring

/-- General second-order `2 × 2` matrix differential Hamiltonian
`H = -(1/2) ∂ₓ² + β γ ∂ₓ + V(x)` on `SpinorSmooth Ω`. -/
def darbouxBaseHamiltonian (Ω : Opens ℝ) (β : ℂ) (V : SmoothMat2 Ω) :
    SpinorSmooth Ω →L[ℂ] SpinorSmooth Ω :=
  (-(1 / 2 : ℂ)) • (diagDerivOp Ω ^ 2) +
    β • (mulSmoothMatOp Ω (constSmoothMat Ω gammaMat)).comp (diagDerivOp Ω) +
    mulSmoothMatOp Ω V

theorem darbouxBaseHamiltonian_def (Ω : Opens ℝ) (β : ℂ) (V : SmoothMat2 Ω) :
    darbouxBaseHamiltonian Ω β V =
      (-(1 / 2 : ℂ)) • (diagDerivOp Ω ^ 2) +
        β • (mulSmoothMatOp Ω (constSmoothMat Ω gammaMat)).comp (diagDerivOp Ω) +
        mulSmoothMatOp Ω V :=
  rfl

/-- General first-order `2 × 2` matrix intertwining operator `L = (1/√2)(∂ₓ - W(x))` on
`SpinorSmooth Ω`. -/
def darbouxIntertwiner (Ω : Opens ℝ) (W : SmoothMat2 Ω) :
    SpinorSmooth Ω →L[ℂ] SpinorSmooth Ω :=
  (1 / (Real.sqrt 2 : ℂ)) • (diagDerivOp Ω - mulSmoothMatOp Ω W)

theorem darbouxIntertwiner_def (Ω : Opens ℝ) (W : SmoothMat2 Ω) :
    darbouxIntertwiner Ω W = (1 / (Real.sqrt 2 : ℂ)) • (diagDerivOp Ω - mulSmoothMatOp Ω W) :=
  rfl

/-- Characterization of seed annihilation `L M = 0` via the matrix differential equation
`M_x = W M`. -/
theorem opActMat_darbouxIntertwiner_eq_zero_iff (W M : SmoothMat2 Ω) :
    opActMat (darbouxIntertwiner Ω W) M = 0 ↔ matDeriv Ω M = W * M := by
  have hs2 : (1 / (Real.sqrt 2 : ℂ)) ≠ 0 := by
    refine div_ne_zero one_ne_zero ?_
    exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
  have hact : opActMat (darbouxIntertwiner Ω W) M =
      (1 / (Real.sqrt 2 : ℂ)) • (matDeriv Ω M - W * M) := by
    ext i k x
    rw [opActMat_apply, darbouxIntertwiner_def, smul_apply, sub_apply, Pi.smul_apply,
      Pi.sub_apply, diagDerivOp_apply, mulSmoothMatOp_apply, Fin.sum_univ_two]
    simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_two,
      _root_.smul_apply, _root_.sub_apply, _root_.add_apply, _root_.mul_apply,
      SmoothMap.mulLeftCLM_apply, smul_eq_mul, matDeriv_apply]
  rw [hact, smul_eq_zero, or_iff_right hs2, sub_eq_zero]

/-- Matrix superpotential `W = M_x M⁻¹` constructed from a smooth `2 × 2` seed matrix `M`
with nowhere-vanishing determinant on `Ω`. -/
def darbouxSuperpotential (Ω : Opens ℝ) (M : SmoothMat2 Ω)
    (hdet : ∀ x : Ω, (M.det) x ≠ 0) : SmoothMat2 Ω :=
  matDeriv Ω M * smoothMatInv M hdet

theorem darbouxSuperpotential_def (M : SmoothMat2 Ω) (hdet : ∀ x : Ω, (M.det) x ≠ 0) :
    darbouxSuperpotential Ω M hdet = matDeriv Ω M * smoothMatInv M hdet :=
  rfl

/-- `L M = 0` holds identically when `W = M_x M⁻¹`. -/
theorem opActMat_darbouxSuperpotential (M : SmoothMat2 Ω)
    (hdet : ∀ x : Ω, (M.det) x ≠ 0) :
    opActMat (darbouxIntertwiner Ω (darbouxSuperpotential Ω M hdet)) M = 0 := by
  rw [opActMat_darbouxIntertwiner_eq_zero_iff, darbouxSuperpotential_def, Matrix.mul_assoc,
    smoothMatInv_mul, Matrix.mul_one]

/-- Matrix potential shift `ΔV = -W_x - β [W, γ]` induced by a superpotential `W`. -/
def darbouxPotentialShift (Ω : Opens ℝ) (β : ℂ) (W : SmoothMat2 Ω) : SmoothMat2 Ω :=
  -matDeriv Ω W -
    β • (W * constSmoothMat Ω gammaMat - constSmoothMat Ω gammaMat * W)

theorem darbouxPotentialShift_def (β : ℂ) (W : SmoothMat2 Ω) :
    darbouxPotentialShift Ω β W =
      -matDeriv Ω W -
        β • (W * constSmoothMat Ω gammaMat - constSmoothMat Ω gammaMat * W) :=
  rfl

private lemma darboux_commutator_residual (β : ℂ) (V W : SmoothMat2 Ω) :
    let H := darbouxBaseHamiltonian Ω β V
    let Ht := darbouxBaseHamiltonian Ω β (V + darbouxPotentialShift Ω β W)
    let L := darbouxIntertwiner Ω W
    let R := (1 / (Real.sqrt 2 : ℂ)) •
      (matDeriv Ω V - W * V - (1 / 2 : ℂ) • matDeriv Ω (matDeriv Ω W) +
        β • (constSmoothMat Ω gammaMat * matDeriv Ω W) +
        (V + darbouxPotentialShift Ω β W) * W)
    L.comp H - Ht.comp L = mulSmoothMatOp Ω R := by
  intro H Ht L R
  let D := diagDerivOp Ω
  let G := mulSmoothMatOp Ω (constSmoothMat Ω gammaMat)
  let MW := mulSmoothMatOp Ω W
  let MV := mulSmoothMatOp Ω V
  let MdV := mulSmoothMatOp Ω (darbouxPotentialShift Ω β W)
  have hDG : D.comp G = G.comp D := diagDerivOp_comp_constSmoothMat gammaMat
  have hDW : D.comp MW = mulSmoothMatOp Ω (matDeriv Ω W) + MW.comp D :=
    diagDerivOp_comp_mulSmoothMatOp W
  have hD2W : (D ^ 2).comp MW = mulSmoothMatOp Ω (matDeriv Ω (matDeriv Ω W)) +
      (2 : ℂ) • (mulSmoothMatOp Ω (matDeriv Ω W)).comp D + MW.comp (D ^ 2) :=
    diagDerivOp_sq_comp_mulSmoothMatOp W
  have hDV : D.comp MV = mulSmoothMatOp Ω (matDeriv Ω V) + MV.comp D :=
    diagDerivOp_comp_mulSmoothMatOp V
  have hD3 : D.comp (D ^ 2) = (D ^ 2).comp D := by
    rw [pow_two, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_assoc]
  have hGdW : G.comp (mulSmoothMatOp Ω (matDeriv Ω W)) =
      mulSmoothMatOp Ω (constSmoothMat Ω gammaMat * matDeriv Ω W) :=
    mulSmoothMatOp_mul _ _
  have hGW : G.comp MW = mulSmoothMatOp Ω (constSmoothMat Ω gammaMat * W) :=
    mulSmoothMatOp_mul _ _
  have hWG : MW.comp G = mulSmoothMatOp Ω (W * constSmoothMat Ω gammaMat) :=
    mulSmoothMatOp_mul _ _
  have hWV : MW.comp MV = mulSmoothMatOp Ω (W * V) := mulSmoothMatOp_mul _ _
  have hVW : MV.comp MW = mulSmoothMatOp Ω (V * W) := mulSmoothMatOp_mul _ _
  have hdVW : MdV.comp MW = mulSmoothMatOp Ω (darbouxPotentialShift Ω β W * W) :=
    mulSmoothMatOp_mul _ _
  have hDcompG : D.comp (G.comp D) = (G.comp D).comp D := by
    rw [← ContinuousLinearMap.comp_assoc, hDG, ContinuousLinearMap.comp_assoc]
  have hGDW : (G.comp D).comp MW =
      mulSmoothMatOp Ω (constSmoothMat Ω gammaMat * matDeriv Ω W) +
        (mulSmoothMatOp Ω (constSmoothMat Ω gammaMat * W)).comp D := by
    rw [ContinuousLinearMap.comp_assoc, hDW, ContinuousLinearMap.comp_add, hGdW,
      ← ContinuousLinearMap.comp_assoc, hGW]
  have hWG_D : MW.comp (G.comp D) =
      (mulSmoothMatOp Ω (W * constSmoothMat Ω gammaMat)).comp D := by
    rw [← ContinuousLinearMap.comp_assoc, hWG]
  have hdiff : (D - MW).comp H - Ht.comp (D - MW) =
      mulSmoothMatOp Ω (matDeriv Ω V - W * V - (1 / 2 : ℂ) • matDeriv Ω (matDeriv Ω W) +
        β • (constSmoothMat Ω gammaMat * matDeriv Ω W) +
        (V + darbouxPotentialShift Ω β W) * W) := by
    dsimp only [H, Ht]
    rw [darbouxBaseHamiltonian_def, darbouxBaseHamiltonian_def, mulSmoothMatOp_add]
    change (D - MW).comp ((-(1 / 2 : ℂ)) • (D ^ 2) + β • (G.comp D) + MV) -
        ((-(1 / 2 : ℂ)) • (D ^ 2) + β • (G.comp D) + (MV + MdV)).comp (D - MW) = _
    simp only [ContinuousLinearMap.sub_comp, ContinuousLinearMap.comp_sub,
      ContinuousLinearMap.comp_add, ContinuousLinearMap.add_comp,
      ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul]
    rw [hD3, hDcompG, hDV, hD2W, hGDW, hWG_D, hWV, hVW, hdVW]
    have h1st : (mulSmoothMatOp Ω (matDeriv Ω W)).comp D + MdV.comp D +
        (β • (mulSmoothMatOp Ω (W * constSmoothMat Ω gammaMat)).comp D -
          β • (mulSmoothMatOp Ω (constSmoothMat Ω gammaMat * W)).comp D) = 0 := by
      rw [← ContinuousLinearMap.smul_comp, ← ContinuousLinearMap.smul_comp,
        ← ContinuousLinearMap.sub_comp, ← mulSmoothMatOp_smul, ← mulSmoothMatOp_smul,
        ← mulSmoothMatOp_sub, ← ContinuousLinearMap.add_comp, ← ContinuousLinearMap.add_comp,
        ← mulSmoothMatOp_add, ← mulSmoothMatOp_add]
      have hzero : matDeriv Ω W + darbouxPotentialShift Ω β W +
          (β • (W * constSmoothMat Ω gammaMat) -
            β • (constSmoothMat Ω gammaMat * W)) = 0 := by
        rw [darbouxPotentialShift_def, smul_sub]
        abel
      rw [hzero, mulSmoothMatOp_zero, ContinuousLinearMap.zero_comp]
    simp only [Matrix.add_mul, mulSmoothMatOp_add, mulSmoothMatOp_sub, mulSmoothMatOp_smul]
    ext1 u
    refine funext fun i ↦ ?_
    ext x
    have h1x := congrArg (fun T : SpinorSmooth Ω →L[ℂ] SpinorSmooth Ω ↦ T u i x) h1st
    simp only [add_apply, sub_apply, smul_apply, ContinuousLinearMap.comp_apply, zero_apply,
      Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.zero_apply, _root_.add_apply, _root_.sub_apply,
      _root_.smul_apply, smul_eq_mul] at h1x ⊢
    linear_combination -h1x
  dsimp only [L, darbouxIntertwiner_def, R]
  rw [ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul, ← smul_sub, hdiff,
    mulSmoothMatOp_smul]

/-- **Matrix Darboux Intertwining Theorem**: if a smooth `2 × 2` seed matrix `M` has
nowhere-vanishing determinant on `Ω` and satisfies `H M = M E` for a constant `2 × 2` matrix `E`,
then `W = M_x M⁻¹` defines an intertwiner `L = (1/√2)(∂ₓ - W)` annihilating `M` and satisfying
`L H = H̃ L` with `Ṽ = V - W_x - β [W, γ]` across all of `SpinorSmooth Ω`. -/
theorem darboux_intertwine (β : ℂ) (V M : SmoothMat2 Ω) (E : Matrix (Fin 2) (Fin 2) ℂ)
    (hdet : ∀ x : Ω, (M.det) x ≠ 0)
    (hseed : opActMat (darbouxBaseHamiltonian Ω β V) M = M * constSmoothMat Ω E) :
    let W := darbouxSuperpotential Ω M hdet
    let V' := V + darbouxPotentialShift Ω β W
    opActMat (darbouxIntertwiner Ω W) M = 0 ∧
      (darbouxIntertwiner Ω W).comp (darbouxBaseHamiltonian Ω β V) =
        (darbouxBaseHamiltonian Ω β V').comp (darbouxIntertwiner Ω W) := by
  intro W V'
  refine ⟨opActMat_darbouxSuperpotential M hdet, ?_⟩
  set R := (1 / (Real.sqrt 2 : ℂ)) •
    (matDeriv Ω V - W * V - (1 / 2 : ℂ) • matDeriv Ω (matDeriv Ω W) +
      β • (constSmoothMat Ω gammaMat * matDeriv Ω W) + V' * W)
  have hres : (darbouxIntertwiner Ω W).comp (darbouxBaseHamiltonian Ω β V) -
      (darbouxBaseHamiltonian Ω β V').comp (darbouxIntertwiner Ω W) =
      mulSmoothMatOp Ω R :=
    darboux_commutator_residual β V W
  have hact0 : opActMat ((darbouxIntertwiner Ω W).comp (darbouxBaseHamiltonian Ω β V) -
      (darbouxBaseHamiltonian Ω β V').comp (darbouxIntertwiner Ω W)) M = 0 := by
    rw [opActMat_sub, opActMat_comp, hseed, opActMat_rightMul_const,
      opActMat_darbouxSuperpotential M hdet, Matrix.zero_mul, opActMat_comp,
      opActMat_darbouxSuperpotential M hdet, opActMat_zero, sub_self]
  have hRM : R * M = 0 := by
    simpa only [hres, opActMat_mulSmoothMatOp] using hact0
  have hR0 : R = 0 := by
    calc
      R = R * 1 := (Matrix.mul_one R).symm
      _ = R * (M * smoothMatInv M hdet) := by rw [mul_smoothMatInv M hdet]
      _ = (R * M) * smoothMatInv M hdet := (Matrix.mul_assoc R M _).symm
      _ = 0 := by rw [hRM, Matrix.zero_mul]
  rw [hR0, mulSmoothMatOp_zero, sub_eq_zero] at hres
  exact hres

end DarbouxTheorem

end Papers.arxiv_2504_19943
