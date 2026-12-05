module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francisco Chicano, Zakaria Abdelmoiz Dahi,
   Gabriel Luque, "The Quantum Approximate Optimization Algorithm Can Require Exponential Time
   to Optimize Linear Functions", arXiv:2505.06404, https://arxiv.org/abs/2505.06404, DOI:
   https://doi.org/10.1145/3712255.3734319. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Circuit.Quantum.Basic
public import CslibFrontier.Foundations.Quantum.Pauli
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential

import CslibFrontier.Computability.Circuit.Quantum.GateMatrix
import CslibFrontier.Foundations.LinearAlgebra.Matrix.UnitaryGroup
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Tactic.Ring

/-!
# Single-Qubit Basis States and Rotation Gates

Formalizes the mathematical preliminaries (Section 2.1, `main.tex:90-109`) and single-qubit gates
and basis states (Section 2.2, `main.tex:110-190`) of Chicano, Dahi, and Luque
(`arXiv:2505.06404`).

Single-qubit states live in `EuclideanSpace ℂ Bool` with computational basis `ket false` (`|0⟩`)
and `ket true` (`|1⟩`) from `CslibFrontier.Foundations.Quantum.Measurement`, and the Pauli and
Hadamard matrices are reused directly from `CslibFrontier.Foundations.Quantum.Pauli` and
`CslibFrontier.Computability.Circuit.Quantum.Basic`. The rotation gates `rxGate` (`RX(θ)`) and
`rzGate` (`RZ(θ)`) are defined genuinely as matrix exponentials `e^{-i (θ/2) X}` and
`e^{-i (θ/2) Z}` via `NormedSpace.exp`.

## Main definitions

* `Papers.arxiv_2505_06404.ketPlus`, `Papers.arxiv_2505_06404.ketMinus`: the `|+⟩` and `|-⟩`
  eigenstates of Pauli `X`.
* `Papers.arxiv_2505_06404.rxGate`, `Papers.arxiv_2505_06404.rzGate`: the single-qubit
  rotation gates `RX(θ) = exp(-i (θ/2) X)` and `RZ(θ) = exp(-i (θ/2) Z)`.

## Main results

* `Papers.arxiv_2505_06404.exp_neg_I_smul_mem_unitaryGroup`: for any Hermitian matrix `H`,
  `exp(-i • H)` is unitary.
* `Papers.arxiv_2505_06404.rzGate_apply`, `Papers.arxiv_2505_06404.rxGate_apply`: explicit
  closed-form matrix entries of `RZ(θ)` and `RX(θ)`.
* `Papers.arxiv_2505_06404.rxGate_mul`, `Papers.arxiv_2505_06404.rzGate_mul`: additivity,
  commutativity, adjoints, and unitarity of rotation gates.
* `Papers.arxiv_2505_06404.rxGate_mulVec_ketPlus`,
  `Papers.arxiv_2505_06404.rxGate_mulVec_ketMinus`,
  `Papers.arxiv_2505_06404.pauliX_mul_rzGate`: action on `|±⟩` and conjugation relations.
-/

public section

namespace Papers.arxiv_2505_06404

open Matrix Cslib.Quantum Cslib.Quantum.Gate NormedSpace
open scoped ComplexOrder

/-! ### Matrix exponential of Hermitian operators (Section 2.1) -/

/-- If `H` is a Hermitian complex matrix, then `exp ((-I) • H)` is unitary (Section 2.1,
`main.tex:103`). -/
theorem exp_neg_I_smul_mem_unitaryGroup {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℂ} (hH : H.IsHermitian) :
    exp ((-Complex.I) • H) ∈ Matrix.unitaryGroup ι ℂ := by
  have hstar : ((-Complex.I) • H)ᴴ = -((-Complex.I) • H) := by
    rw [Matrix.conjTranspose_smul, hH.eq, star_neg, Complex.star_def, Complex.conj_I, neg_neg,
      neg_smul, neg_neg]
  have hcomm : Commute ((-Complex.I) • H) (-((-Complex.I) • H)) := Commute.neg_right rfl
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, ← Matrix.exp_conjTranspose,
    hstar, ← Matrix.exp_add_of_commute _ _ hcomm.symm, neg_add_cancel, NormedSpace.exp_zero]

/-- For a Hermitian matrix `H` and real angle `θ`, `exp ((-I * θ) • H)` is unitary. -/
theorem exp_neg_I_mul_real_smul_mem_unitaryGroup {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (θ : ℝ) :
    exp ((-Complex.I * (θ : ℂ)) • H) ∈ Matrix.unitaryGroup ι ℂ := by
  have hθH : ((θ : ℂ) • H).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, hH.eq, Complex.star_def, Complex.conj_ofReal]
  have heq : (-Complex.I * (θ : ℂ)) • H = (-Complex.I) • ((θ : ℂ) • H) := by
    rw [smul_smul]
  rw [heq]
  exact exp_neg_I_smul_mem_unitaryGroup hθH

/-! ### Single-qubit basis states `|0⟩`, `|1⟩`, `|+⟩`, `|-⟩` (Section 2.2) -/

/-- The single-qubit Hadamard eigenstate `|+⟩ = (|0⟩ + |1⟩) / √2`. -/
noncomputable def ketPlus : EuclideanSpace ℂ Bool :=
  WithLp.toLp 2 fun _ => (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)

/-- The single-qubit Hadamard eigenstate `|-⟩ = (|0⟩ - |1⟩) / √2`. -/
noncomputable def ketMinus : EuclideanSpace ℂ Bool :=
  WithLp.toLp 2 fun b => (if b then -1 else 1) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)

@[simp] theorem ketPlus_apply (b : Bool) :
    ketPlus.ofLp b = (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) := by
  rfl

@[simp] theorem ketMinus_apply (b : Bool) :
    ketMinus.ofLp b = (if b then -1 else 1) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) := by
  rfl

/-- `|+⟩` is a unit vector. -/
@[simp] theorem norm_ketPlus : ‖ketPlus‖ = 1 := by
  have h2 : (0 : ℝ) ≤ 2 := by positivity
  rw [EuclideanSpace.norm_eq]
  simp only [ketPlus_apply, Fintype.sum_bool, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg 2)), inv_pow, Real.sq_sqrt h2]
  norm_num

/-- `|-⟩` is a unit vector. -/
@[simp] theorem norm_ketMinus : ‖ketMinus‖ = 1 := by
  have h2 : (0 : ℝ) ≤ 2 := by positivity
  rw [EuclideanSpace.norm_eq]
  simp only [Fintype.sum_bool, ketMinus_apply, ↓reduceIte, Bool.false_eq_true,
    neg_one_mul, one_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg 2)), inv_pow, Real.sq_sqrt h2]
  norm_num

/-- `⟨0 | +⟩ = 1 / √2`. -/
@[simp] theorem inner_ket_false_ketPlus :
    inner ℂ (ket false) ketPlus = (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) := by
  simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, ket_apply]

/-- `⟨0 | -⟩ = 1 / √2`. -/
@[simp] theorem inner_ket_false_ketMinus :
    inner ℂ (ket false) ketMinus = (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) := by
  simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, ket_apply]

/-- `H * H = I` for the single-qubit Hadamard matrix. -/
theorem hadamardMatrix_mul_self : hadamardMatrix * hadamardMatrix = 1 := by
  have h := hadamardMatrix_mem_unitaryGroup
  rw [Matrix.mem_unitaryGroup_iff, star_hadamardMatrix] at h
  exact h

/-- `H |0⟩ = |+⟩` (Section 2.2, `main.tex:187`). -/
theorem hadamardMatrix_mulVec_ket_false :
    hadamardMatrix *ᵥ (ket false).ofLp = ketPlus.ofLp := by
  ext b
  cases b <;> simp [hadamardMatrix_mulVec, ket_apply]

/-- `H |1⟩ = |-⟩` (Section 2.2, `main.tex:187`). -/
theorem hadamardMatrix_mulVec_ket_true :
    hadamardMatrix *ᵥ (ket true).ofLp = ketMinus.ofLp := by
  ext b
  cases b <;> simp [hadamardMatrix_mulVec, ket_apply]

/-- `Z |0⟩ = |0⟩` (Section 2.2, `main.tex:187`). -/
theorem pauliZ_mulVec_ket_false : pauliZ *ᵥ (ket false).ofLp = (ket false).ofLp := by
  ext b
  cases b <;> simp [pauliZ_mulVec, ket_apply]

/-- `Z |1⟩ = -|1⟩` (Section 2.2, `main.tex:187`). -/
theorem pauliZ_mulVec_ket_true : pauliZ *ᵥ (ket true).ofLp = -(ket true).ofLp := by
  ext b
  cases b <;> simp [pauliZ_mulVec, ket_apply]

/-- `X |+⟩ = |+⟩` (Section 2.2, `main.tex:187`). -/
theorem pauliX_mulVec_ketPlus : pauliX *ᵥ ketPlus.ofLp = ketPlus.ofLp := by
  ext b
  cases b <;> simp [pauliX_mulVec]

/-- `X |-⟩ = -|-⟩` (Section 2.2, `main.tex:187`). -/
theorem pauliX_mulVec_ketMinus : pauliX *ᵥ ketMinus.ofLp = -ketMinus.ofLp := by
  ext b
  cases b <;> simp [pauliX_mulVec]

/-- `Z |+⟩ = |-⟩`. -/
theorem pauliZ_mulVec_ketPlus : pauliZ *ᵥ ketPlus.ofLp = ketMinus.ofLp := by
  ext b
  cases b <;> simp [pauliZ_mulVec]

private theorem inv_sqrt_two_sq : ((Real.sqrt 2 : ℂ)⁻¹) ^ 2 = (2 : ℂ)⁻¹ := by
  rw [inv_pow, ← Complex.ofReal_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 2)]
  simp

/-- Conjugating Pauli `Z` by Hadamard gives Pauli `X`: `H Z H = X`. -/
theorem hadamardMatrix_mul_pauliZ_mul_hadamardMatrix :
    hadamardMatrix * pauliZ * hadamardMatrix = pauliX := by
  have hsq := inv_sqrt_two_sq
  ext b c
  cases b <;> cases c <;>
    simp [Matrix.mul_apply, hadamardMatrix, pauliZ_apply, pauliX_apply]
  · linear_combination 2 * hsq
  · linear_combination 2 * hsq

/-! ### Rotation gates `RX(θ)` and `RZ(θ)` (Section 2.2, Eqs. (2)-(3)) -/

/-- The single-qubit `X`-rotation gate `RX(θ) = exp(-i (θ / 2) X)` (`main.tex:122`). -/
noncomputable def rxGate (θ : ℝ) : Matrix Bool Bool ℂ :=
  exp ((-Complex.I * ((θ / 2 : ℝ) : ℂ)) • pauliX)

/-- The single-qubit `Z`-rotation gate `RZ(θ) = exp(-i (θ / 2) Z)` (`main.tex:123`). -/
noncomputable def rzGate (θ : ℝ) : Matrix Bool Bool ℂ :=
  exp ((-Complex.I * ((θ / 2 : ℝ) : ℂ)) • pauliZ)

/-- Explicit diagonal entries of `RZ(θ)`: `diag(e^{-i θ/2}, e^{i θ/2})` (`main.tex:123`). -/
theorem rzGate_eq_diagonal (θ : ℝ) :
    rzGate θ = Matrix.diagonal fun b =>
      Complex.exp (if b then Complex.I * ((θ / 2 : ℝ) : ℂ)
        else -(Complex.I * ((θ / 2 : ℝ) : ℂ))) := by
  have hZ : ((-Complex.I * ((θ / 2 : ℝ) : ℂ)) • pauliZ) = Matrix.diagonal fun b : Bool =>
      if b then Complex.I * ((θ / 2 : ℝ) : ℂ) else -(Complex.I * ((θ / 2 : ℝ) : ℂ)) := by
    ext b c
    cases b <;> cases c <;> simp [pauliZ_apply]
  rw [rzGate, hZ, Matrix.exp_diagonal]
  congr 1
  ext b
  cases b <;> simp [Complex.exp_eq_exp_ℂ]

/-- Entrywise formula for `RZ(θ)` (`main.tex:123`). -/
@[simp] theorem rzGate_apply (θ : ℝ) (b c : Bool) :
    rzGate θ b c = if b = c then
      Complex.exp (if b then Complex.I * ((θ / 2 : ℝ) : ℂ)
        else -(Complex.I * ((θ / 2 : ℝ) : ℂ)))
    else 0 := by
  rw [rzGate_eq_diagonal, Matrix.diagonal_apply]

/-- Conjugating `RZ(θ)` by Hadamard gives `RX(θ)`: `H RZ(θ) H = RX(θ)`. -/
theorem hadamardMatrix_mul_rzGate_mul_hadamardMatrix (θ : ℝ) :
    hadamardMatrix * rzGate θ * hadamardMatrix = rxGate θ := by
  have hH_unit : IsUnit hadamardMatrix :=
    isUnit_iff_exists_inv.mpr ⟨hadamardMatrix, hadamardMatrix_mul_self⟩
  have hH_inv : hadamardMatrix⁻¹ = hadamardMatrix :=
    Matrix.inv_eq_right_inv hadamardMatrix_mul_self
  have hconj := Matrix.exp_conj hadamardMatrix ((-Complex.I * ((θ / 2 : ℝ) : ℂ)) • pauliZ) hH_unit
  rw [hH_inv, Matrix.mul_smul, Matrix.smul_mul,
    hadamardMatrix_mul_pauliZ_mul_hadamardMatrix] at hconj
  exact hconj.symm

/-- Entrywise formula for `RX(θ)`: diagonal entries `cos(θ/2)`, off-diagonal `-i sin(θ/2)`
(`main.tex:122`). -/
@[simp] theorem rxGate_apply (θ : ℝ) (b c : Bool) :
    rxGate θ b c =
      if b = c then (Real.cos (θ / 2) : ℂ) else -Complex.I * (Real.sin (θ / 2) : ℂ) := by
  rw [← hadamardMatrix_mul_rzGate_mul_hadamardMatrix]
  have hsq := inv_sqrt_two_sq
  have hcos : (Real.cos (θ / 2) : ℂ) =
      (Complex.exp (Complex.I * ((θ / 2 : ℝ) : ℂ)) +
        Complex.exp (-(Complex.I * ((θ / 2 : ℝ) : ℂ)))) / 2 := by
    rw [Complex.ofReal_cos, Complex.cos,
      show ((θ / 2 : ℝ) : ℂ) * Complex.I = Complex.I * ((θ / 2 : ℝ) : ℂ) by ring,
      show -((θ / 2 : ℝ) : ℂ) * Complex.I = -(Complex.I * ((θ / 2 : ℝ) : ℂ)) by ring]
  have hsin : -Complex.I * Complex.sin ((θ : ℂ) / 2) =
      (Complex.exp (-(Complex.I * ((θ : ℂ) / 2))) -
        Complex.exp (Complex.I * ((θ : ℂ) / 2))) / 2 := by
    rw [Complex.sin,
      show ((θ : ℂ) / 2) * Complex.I = Complex.I * ((θ : ℂ) / 2) by ring,
      show -((θ : ℂ) / 2) * Complex.I = -(Complex.I * ((θ : ℂ) / 2)) by ring]
    have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
    linear_combination
      -(Complex.exp (-(Complex.I * ((θ : ℂ) / 2))) -
        Complex.exp (Complex.I * ((θ : ℂ) / 2))) / 2 * hI2
  cases b <;> cases c
  · simp [Matrix.mul_apply, hadamardMatrix, rzGate_apply, hcos]
    linear_combination
      (Complex.exp (Complex.I * ((θ : ℂ) / 2)) +
        Complex.exp (-(Complex.I * ((θ : ℂ) / 2)))) * hsq
  · simp [Matrix.mul_apply, hadamardMatrix, rzGate_apply]
    linear_combination
      (Complex.exp (-(Complex.I * ((θ : ℂ) / 2))) -
        Complex.exp (Complex.I * ((θ : ℂ) / 2))) * hsq - hsin
  · simp [Matrix.mul_apply, hadamardMatrix, rzGate_apply]
    linear_combination
      (Complex.exp (-(Complex.I * ((θ : ℂ) / 2))) -
        Complex.exp (Complex.I * ((θ : ℂ) / 2))) * hsq - hsin
  · simp [Matrix.mul_apply, hadamardMatrix, rzGate_apply, hcos]
    linear_combination
      (Complex.exp (Complex.I * ((θ : ℂ) / 2)) +
        Complex.exp (-(Complex.I * ((θ : ℂ) / 2)))) * hsq

/-- `RX(θ)` is unitary. -/
theorem rxGate_mem_unitaryGroup (θ : ℝ) : rxGate θ ∈ Matrix.unitaryGroup Bool ℂ :=
  exp_neg_I_mul_real_smul_mem_unitaryGroup pauliX_isHermitian (θ / 2)

/-- `RZ(θ)` is unitary. -/
theorem rzGate_mem_unitaryGroup (θ : ℝ) : rzGate θ ∈ Matrix.unitaryGroup Bool ℂ :=
  exp_neg_I_mul_real_smul_mem_unitaryGroup pauliZ_isHermitian (θ / 2)

/-- `RX(θ₁) RX(θ₂) = RX(θ₁ + θ₂)` (Section 2.2, `main.tex:187`). -/
theorem rxGate_mul (θ₁ θ₂ : ℝ) : rxGate θ₁ * rxGate θ₂ = rxGate (θ₁ + θ₂) := by
  have hcomm : Commute ((-Complex.I * ((θ₁ / 2 : ℝ) : ℂ)) • pauliX)
      ((-Complex.I * ((θ₂ / 2 : ℝ) : ℂ)) • pauliX) :=
    (Commute.refl pauliX).smul_left _ |>.smul_right _
  rw [rxGate, rxGate, rxGate, ← Matrix.exp_add_of_commute _ _ hcomm, ← add_smul]
  congr 2
  push_cast
  ring

/-- `RZ(θ₁) RZ(θ₂) = RZ(θ₁ + θ₂)` (Section 2.2, `main.tex:187`). -/
theorem rzGate_mul (θ₁ θ₂ : ℝ) : rzGate θ₁ * rzGate θ₂ = rzGate (θ₁ + θ₂) := by
  have hcomm : Commute ((-Complex.I * ((θ₁ / 2 : ℝ) : ℂ)) • pauliZ)
      ((-Complex.I * ((θ₂ / 2 : ℝ) : ℂ)) • pauliZ) :=
    (Commute.refl pauliZ).smul_left _ |>.smul_right _
  rw [rzGate, rzGate, rzGate, ← Matrix.exp_add_of_commute _ _ hcomm, ← add_smul]
  congr 2
  push_cast
  ring

/-- `RX(0) = I`. -/
@[simp] theorem rxGate_zero : rxGate 0 = 1 := by
  simp [rxGate]

/-- `RZ(0) = I`. -/
@[simp] theorem rzGate_zero : rzGate 0 = 1 := by
  simp [rzGate]

/-- Adjoint of `RX(θ)` is `RX(-θ)`. -/
@[simp] theorem rxGate_conjTranspose (θ : ℝ) : (rxGate θ)ᴴ = rxGate (-θ) := by
  rw [rxGate, rxGate, ← Matrix.exp_conjTranspose, Matrix.conjTranspose_smul, pauliX_isHermitian.eq]
  congr 2
  simp only [star_mul', star_neg, Complex.star_def, Complex.conj_I, Complex.conj_ofReal]
  push_cast
  ring

/-- Adjoint of `RZ(θ)` is `RZ(-θ)`. -/
@[simp] theorem rzGate_conjTranspose (θ : ℝ) : (rzGate θ)ᴴ = rzGate (-θ) := by
  rw [rzGate, rzGate, ← Matrix.exp_conjTranspose, Matrix.conjTranspose_smul, pauliZ_isHermitian.eq]
  congr 2
  simp only [star_mul', star_neg, Complex.star_def, Complex.conj_I, Complex.conj_ofReal]
  push_cast
  ring

/-- `RX(θ)` gates commute with each other (Section 2.2, `main.tex:187`). -/
theorem rxGate_commute (θ₁ θ₂ : ℝ) : Commute (rxGate θ₁) (rxGate θ₂) := by
  simp [Commute, SemiconjBy, rxGate_mul, add_comm]

/-- `RZ(θ)` gates commute with each other (Section 2.2, `main.tex:187`). -/
theorem rzGate_commute (θ₁ θ₂ : ℝ) : Commute (rzGate θ₁) (rzGate θ₂) := by
  simp [Commute, SemiconjBy, rzGate_mul, add_comm]

/-- `RX(θ) * RX(-θ) = I` (Section 2.2, `main.tex:187`). -/
theorem rxGate_mul_neg (θ : ℝ) : rxGate θ * rxGate (-θ) = 1 := by
  rw [rxGate_mul, add_neg_cancel, rxGate_zero]

/-- `RZ(θ) * RZ(-θ) = I` (Section 2.2, `main.tex:187`). -/
theorem rzGate_mul_neg (θ : ℝ) : rzGate θ * rzGate (-θ) = 1 := by
  rw [rzGate_mul, add_neg_cancel, rzGate_zero]

/-- Action of `RZ(θ)` on a single-qubit state vector. -/
theorem rzGate_mulVec (θ : ℝ) (v : Bool → ℂ) (b : Bool) :
    (rzGate θ *ᵥ v) b =
      Complex.exp (if b then Complex.I * ((θ / 2 : ℝ) : ℂ)
        else -(Complex.I * ((θ / 2 : ℝ) : ℂ))) * v b := by
  cases b <;> simp [Matrix.mulVec, dotProduct]

/-- Action of `RX(θ)` on a single-qubit state vector. -/
theorem rxGate_mulVec (θ : ℝ) (v : Bool → ℂ) (b : Bool) :
    (rxGate θ *ᵥ v) b =
      (Real.cos (θ / 2) : ℂ) * v b - Complex.I * (Real.sin (θ / 2) : ℂ) * v (!b) := by
  cases b <;> simp [Matrix.mulVec, dotProduct] <;> ring

/-- `RX(2β) |+⟩ = e^{-i β} |+⟩` (`main.tex:374`). -/
theorem rxGate_mulVec_ketPlus (β : ℝ) :
    rxGate (2 * β) *ᵥ ketPlus.ofLp = Complex.exp (-(Complex.I * (β : ℂ))) • ketPlus.ofLp := by
  have hexp : Complex.exp (-(Complex.I * (β : ℂ))) =
      (Real.cos β : ℂ) - Complex.I * (Real.sin β : ℂ) := by
    rw [show -(Complex.I * (β : ℂ)) = ((-β : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_mul_I, Complex.ofReal_neg, Complex.cos_neg, Complex.sin_neg,
      Complex.ofReal_cos, Complex.ofReal_sin]
    ring
  ext b
  simp only [rxGate_mulVec, ketPlus_apply, Pi.smul_apply, smul_eq_mul, hexp,
    show 2 * β / 2 = β by ring]
  ring

/-- `RX(2β) |-⟩ = e^{i β} |-⟩` (`main.tex:428`). -/
theorem rxGate_mulVec_ketMinus (β : ℝ) :
    rxGate (2 * β) *ᵥ ketMinus.ofLp = Complex.exp (Complex.I * (β : ℂ)) • ketMinus.ofLp := by
  have hexp : Complex.exp (Complex.I * (β : ℂ)) =
      (Real.cos β : ℂ) + Complex.I * (Real.sin β : ℂ) := by
    rw [mul_comm Complex.I (β : ℂ), Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
    ring
  ext b
  cases b <;>
    simp only [rxGate_mulVec, ketMinus_apply, Pi.smul_apply, smul_eq_mul, hexp,
      Bool.not_true, Bool.not_false, ↓reduceIte, Bool.false_eq_true,
      show 2 * β / 2 = β by ring] <;>
    ring

/-- `RZ(2 k π) = (-1)^k • I` for any integer `k` (`main.tex:373`). -/
theorem rzGate_two_mul_pi_int (k : ℤ) :
    rzGate (2 * (k : ℝ) * Real.pi) = ((-1 : ℂ) ^ k) • (1 : Matrix Bool Bool ℂ) := by
  have hexp_pos : Complex.exp (Complex.I * (2 * (k : ℂ) * (Real.pi : ℂ) / 2)) = (-1 : ℂ) ^ k := by
    rw [show Complex.I * (2 * (k : ℂ) * (Real.pi : ℂ) / 2) =
      (k : ℂ) * ((Real.pi : ℂ) * Complex.I) by ring,
      Complex.exp_int_mul, Complex.exp_pi_mul_I]
  have hexp_neg : Complex.exp (-(Complex.I * (2 * (k : ℂ) * (Real.pi : ℂ) / 2))) =
      (-1 : ℂ) ^ k := by
    rw [Complex.exp_neg, hexp_pos]
    apply inv_eq_of_mul_eq_one_right
    rw [← zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0), show k + k = 2 * k by ring, _root_.zpow_mul]
    norm_num
  ext b c
  cases b <;> cases c
  · simp [rzGate_apply, hexp_neg]
  · simp [rzGate_apply]
  · simp [rzGate_apply]
  · simp [rzGate_apply, hexp_pos]

/-- `RX(2 k π) = (-1)^k • I` for any integer `k`. -/
theorem rxGate_two_mul_pi_int (k : ℤ) :
    rxGate (2 * (k : ℝ) * Real.pi) = ((-1 : ℂ) ^ k) • (1 : Matrix Bool Bool ℂ) := by
  rw [← hadamardMatrix_mul_rzGate_mul_hadamardMatrix, rzGate_two_mul_pi_int,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hadamardMatrix_mul_self]

/-- `RX((2 k + 1) π) = (-i) (-1)^k • X` for any integer `k`. -/
theorem rxGate_odd_pi_int (k : ℤ) :
    rxGate ((2 * (k : ℝ) + 1) * Real.pi) = (-Complex.I * (-1 : ℂ) ^ k) • pauliX := by
  have hsplit : (2 * (k : ℝ) + 1) * Real.pi = 2 * (k : ℝ) * Real.pi + Real.pi := by ring
  rw [hsplit, ← rxGate_mul, rxGate_two_mul_pi_int, Matrix.smul_mul, Matrix.one_mul]
  have hpi : rxGate Real.pi = (-Complex.I) • pauliX := by
    ext b c
    cases b <;> cases c <;> simp [rxGate_apply, pauliX_apply, Real.cos_pi_div_two,
      Real.sin_pi_div_two]
  rw [hpi, smul_smul, mul_comm]

/-- `RZ((2 k + 1) π) = (-i) (-1)^k • Z` for any integer `k`. -/
theorem rzGate_odd_pi_int (k : ℤ) :
    rzGate ((2 * (k : ℝ) + 1) * Real.pi) = (-Complex.I * (-1 : ℂ) ^ k) • pauliZ := by
  have hsplit : (2 * (k : ℝ) + 1) * Real.pi = 2 * (k : ℝ) * Real.pi + Real.pi := by ring
  rw [hsplit, ← rzGate_mul, rzGate_two_mul_pi_int, Matrix.smul_mul, Matrix.one_mul]
  have hpi : rzGate Real.pi = (-Complex.I) • pauliZ := by
    ext b c
    cases b <;> cases c <;>
      simp [rzGate_apply, pauliZ_apply, Complex.exp_neg, mul_comm Complex.I,
        Complex.exp_pi_div_two_mul_I]
  rw [hpi, smul_smul, mul_comm]

/-- `X RZ(θ) = RZ(-θ) X`, expressing conjugation of `Z`-rotations by Pauli `X`. -/
theorem pauliX_mul_rzGate (θ : ℝ) : pauliX * rzGate θ = rzGate (-θ) * pauliX := by
  ext b c
  cases b <;> cases c <;>
    simp [Matrix.mul_apply, pauliX_apply, rzGate_apply, neg_div]

end Papers.arxiv_2505_06404
