module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabian Wiesner, Jens Eisert, Anna Pappa,
   "Unifying communication paradigms in measurement-based delegated quantum computing",
   arXiv:2506.21988, https://arxiv.org/abs/2506.21988, DOI: https://doi.org/10.1145/3800578.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Data.BitString.Sign
public import CslibFrontier.Foundations.Quantum.Pauli
public import CslibFrontier.Foundations.Quantum.DensityMatrix
public import CslibFrontier.Foundations.Quantum.Bell
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import CslibFrontier.Foundations.LinearAlgebra.Matrix.UnitaryGroup
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Single-Qubit MBQC Primitives, Pauli Algebra, EPR Trace, and Trap Averages

This module provides single-qubit Pauli operators (`pauliY`, `SinglePauli`, `singlePauliMat`,
`pauliXBit`, `pauliZBit`), phase rotations (`zRot`), XY-plane states (`ketPlus`, `ketPlusProj`),
Pauli eigenprojectors (`pauliEigProj`), the exact EPR partial trace identity
(`partialTraceLeft_bell`), and single-qubit trap averages (`singleQubit_resourceTrap_avg`,
`singleQubit_inputTrap_avg`) for Wiesner, Eisert, and Pappa (`arXiv:2506.21988`).
-/

public section

namespace Papers.arxiv_2506_21988

open Matrix Finset Cslib.Quantum Cslib.BitString
open scoped Kronecker ComplexOrder

/-! ### Complex exponential helpers -/

private theorem exp_I_mul_pi : Complex.exp (Complex.I * (Real.pi : ℂ)) = -1 := by
  rw [mul_comm]; exact Complex.exp_pi_mul_I

private theorem exp_neg_I_mul_pi : Complex.exp (-(Complex.I * (Real.pi : ℂ))) = -1 := by
  rw [Complex.exp_neg, exp_I_mul_pi, inv_neg, inv_one]

private theorem exp_I_mul_two_pi : Complex.exp (Complex.I * (2 * (Real.pi : ℂ))) = 1 := by
  have : Complex.I * (2 * (Real.pi : ℂ)) = 2 * Real.pi * Complex.I := by ring
  rw [this, Complex.exp_two_pi_mul_I]

private theorem exp_neg_I_mul_two_pi : Complex.exp (-(Complex.I * (2 * (Real.pi : ℂ)))) = 1 := by
  rw [Complex.exp_neg, exp_I_mul_two_pi, inv_one]

private theorem exp_I_mul_pi_div_two :
    Complex.exp (Complex.I * ((Real.pi : ℂ) / 2)) = Complex.I := by
  rw [mul_comm]; exact Complex.exp_pi_div_two_mul_I

private theorem exp_neg_I_mul_pi_div_two :
    Complex.exp (-(Complex.I * ((Real.pi : ℂ) / 2))) = -Complex.I := by
  rw [Complex.exp_neg, exp_I_mul_pi_div_two, Complex.inv_I]

private theorem star_exp_I_mul (θ : ℝ) :
    star (Complex.exp (Complex.I * (θ : ℂ))) = Complex.exp (-(Complex.I * (θ : ℂ))) := by
  rw [Complex.star_def, ← Complex.exp_conj]
  simp only [map_mul, Complex.conj_I, Complex.conj_ofReal, neg_mul]

private theorem exp_I_mul_mul_neg (θ : ℝ) :
    Complex.exp (Complex.I * (θ : ℂ)) * Complex.exp (-(Complex.I * (θ : ℂ))) = 1 := by
  rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]

private theorem inv_sqrt_two_mul_self :
    (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = (2⁻¹ : ℂ) := by
  rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num)]
  norm_num

/-! ### Single-qubit Pauli matrices and phase rotations -/

/-- The single-qubit Pauli matrix `Y = [[0, -i], [i, 0]]` on `Bool`. -/
noncomputable def pauliY : Matrix Bool Bool ℂ :=
  fun b c => if b = !c then (if b then Complex.I else -Complex.I) else 0

@[simp] theorem pauliY_apply (b c : Bool) :
    pauliY b c = if b = !c then (if b then Complex.I else -Complex.I) else 0 := by
  rfl

theorem pauliY_isHermitian : pauliY.IsHermitian := by
  ext b c
  cases b <;> cases c <;> simp [Matrix.conjTranspose_apply]

theorem pauliY_mul_self : pauliY * pauliY = 1 := by
  ext b c
  cases b <;> cases c <;> simp [Matrix.mul_apply]

theorem pauliY_mem_unitaryGroup : pauliY ∈ unitaryGroup Bool ℂ :=
  pauliY_isHermitian.mem_unitaryGroup_of_mul_self pauliY_mul_self

theorem pauliX_mul_pauliZ : pauliX * pauliZ = -Complex.I • pauliY := by
  ext b c
  cases b <;> cases c <;> simp [Matrix.mul_apply]

theorem pauliZ_mul_pauliY : pauliZ * pauliY = -(pauliY * pauliZ) := by
  ext b c
  cases b <;> cases c <;> simp [Matrix.mul_apply]

theorem pauliX_mul_pauliY : pauliX * pauliY = -(pauliY * pauliX) := by
  ext b c
  cases b <;> cases c <;> simp [Matrix.mul_apply]

@[simp] theorem pauliX_trace : pauliX.trace = 0 := by
  simp [Matrix.trace]

@[simp] theorem pauliY_trace : pauliY.trace = 0 := by
  simp [Matrix.trace]

@[simp] theorem pauliZ_trace : pauliZ.trace = 0 := by
  simp [Matrix.trace]

@[simp] theorem pauliX_transpose : pauliXᵀ = pauliX := by
  ext b c; cases b <;> cases c <;> simp

@[simp] theorem pauliZ_transpose : pauliZᵀ = pauliZ := by
  ext b c; cases b <;> cases c <;> simp

@[simp] theorem pauliY_transpose : pauliYᵀ = -pauliY := by
  ext b c; cases b <;> cases c <;> simp

/-- Single-qubit Pauli power `X^b` (`1` for `false`, `X` for `true`). -/
noncomputable def pauliXBit (b : Bool) : Matrix Bool Bool ℂ :=
  if b then pauliX else 1

/-- Single-qubit Pauli power `Z^b` (`1` for `false`, `Z` for `true`). -/
noncomputable def pauliZBit (b : Bool) : Matrix Bool Bool ℂ :=
  if b then pauliZ else 1

@[simp] theorem pauliXBit_false : pauliXBit false = 1 := by rfl
@[simp] theorem pauliXBit_true : pauliXBit true = pauliX := by rfl
@[simp] theorem pauliZBit_false : pauliZBit false = 1 := by rfl
@[simp] theorem pauliZBit_true : pauliZBit true = pauliZ := by rfl

theorem pauliXBit_isHermitian (b : Bool) : (pauliXBit b).IsHermitian := by
  cases b <;> simp [isHermitian_one, pauliX_isHermitian]

theorem pauliZBit_isHermitian (b : Bool) : (pauliZBit b).IsHermitian := by
  cases b <;> simp [isHermitian_one, pauliZ_isHermitian]

theorem pauliXBit_mul_self (b : Bool) : pauliXBit b * pauliXBit b = 1 := by
  cases b <;> simp [pauliX_mul_self]

theorem pauliZBit_mul_self (b : Bool) : pauliZBit b * pauliZBit b = 1 := by
  cases b <;> simp [pauliZ_mul_self]

theorem pauliXBit_mul (a b : Bool) : pauliXBit a * pauliXBit b = pauliXBit (a ^^ b) := by
  cases a <;> cases b <;> simp [pauliX_mul_self]

theorem pauliZBit_mul (a b : Bool) : pauliZBit a * pauliZBit b = pauliZBit (a ^^ b) := by
  cases a <;> cases b <;> simp [pauliZ_mul_self]

theorem pauliXBit_mem_unitaryGroup (b : Bool) : pauliXBit b ∈ unitaryGroup Bool ℂ :=
  (pauliXBit_isHermitian b).mem_unitaryGroup_of_mul_self (pauliXBit_mul_self b)

theorem pauliZBit_mem_unitaryGroup (b : Bool) : pauliZBit b ∈ unitaryGroup Bool ℂ :=
  (pauliZBit_isHermitian b).mem_unitaryGroup_of_mul_self (pauliZBit_mul_self b)

/-- The four single-qubit Pauli labels `I, X, Y, Z`. -/
inductive SinglePauli : Type
  | I : SinglePauli
  | X : SinglePauli
  | Y : SinglePauli
  | Z : SinglePauli
  deriving DecidableEq

/-- Equivalence between `SinglePauli` and `Fin 4`. -/
def singlePauliEquivFin4 : SinglePauli ≃ Fin 4 where
  toFun
    | .I => 0
    | .X => 1
    | .Y => 2
    | .Z => 3
  invFun
    | ⟨0, _⟩ => .I
    | ⟨1, _⟩ => .X
    | ⟨2, _⟩ => .Y
    | ⟨3, _⟩ => .Z
  left_inv p := by cases p <;> rfl
  right_inv i := by fin_cases i <;> rfl

instance instFintypeSinglePauli : Fintype SinglePauli :=
  Fintype.ofEquiv (Fin 4) singlePauliEquivFin4.symm

/-- Sum over the four single-qubit Pauli labels `I, X, Y, Z`. -/
theorem sum_singlePauli {M : Type*} [AddCommMonoid M] (f : SinglePauli → M) :
    ∑ p : SinglePauli, f p = f .I + f .X + f .Y + f .Z := by
  rw [← Equiv.sum_comp singlePauliEquivFin4.symm, Fin.sum_univ_four]
  simp [singlePauliEquivFin4, add_assoc]

/-- The `2 × 2` complex matrix of a single-qubit Pauli operator. -/
noncomputable def singlePauliMat : SinglePauli → Matrix Bool Bool ℂ
  | .I => 1
  | .X => pauliX
  | .Y => pauliY
  | .Z => pauliZ

@[simp] theorem singlePauliMat_I : singlePauliMat .I = 1 := by rfl
@[simp] theorem singlePauliMat_X : singlePauliMat .X = pauliX := by rfl
@[simp] theorem singlePauliMat_Y : singlePauliMat .Y = pauliY := by rfl
@[simp] theorem singlePauliMat_Z : singlePauliMat .Z = pauliZ := by rfl

theorem singlePauliMat_isHermitian (p : SinglePauli) : (singlePauliMat p).IsHermitian := by
  cases p
  · exact isHermitian_one
  · exact pauliX_isHermitian
  · exact pauliY_isHermitian
  · exact pauliZ_isHermitian

theorem singlePauliMat_mul_self (p : SinglePauli) : singlePauliMat p * singlePauliMat p = 1 := by
  cases p
  · exact Matrix.one_mul 1
  · exact pauliX_mul_self
  · exact pauliY_mul_self
  · exact pauliZ_mul_self

theorem singlePauliMat_mem_unitaryGroup (p : SinglePauli) :
    singlePauliMat p ∈ unitaryGroup Bool ℂ :=
  (singlePauliMat_isHermitian p).mem_unitaryGroup_of_mul_self (singlePauliMat_mul_self p)

/-- Hilbert–Schmidt orthogonality of the four single-qubit Pauli matrices:
`Tr(σ_p σ_q) = 2 δ_{p, q}`. -/
theorem trace_singlePauliMat_mul (p q : SinglePauli) :
    (singlePauliMat p * singlePauliMat q).trace = if p = q then 2 else 0 := by
  cases p <;> cases q <;>
    simp [Matrix.trace, Matrix.mul_apply, singlePauliMat] <;> norm_num

/-- The single-qubit phase rotation gate `Z^θ = diag(1, e^{iθ})`. -/
noncomputable def zRot (θ : ℝ) : Matrix Bool Bool ℂ :=
  Matrix.diagonal fun b => if b then Complex.exp (Complex.I * θ) else 1

@[simp] theorem zRot_apply (θ : ℝ) (b c : Bool) :
    zRot θ b c = if b = c then (if b then Complex.exp (Complex.I * θ) else 1) else 0 := by
  simp [zRot, Matrix.diagonal_apply]

@[simp] theorem zRot_zero : zRot 0 = 1 := by
  ext b c; cases b <;> cases c <;> simp

theorem zRot_pi : zRot Real.pi = pauliZ := by
  ext b c; cases b <;> cases c <;> simp [exp_I_mul_pi]

theorem zRot_add (θ φ : ℝ) : zRot (θ + φ) = zRot θ * zRot φ := by
  ext b c
  cases b <;> cases c <;> simp [Matrix.mul_apply, ← Complex.exp_add]
  ring_nf

theorem zRot_conjTranspose (θ : ℝ) : (zRot θ)ᴴ = zRot (-θ) := by
  ext b c
  cases b <;> cases c <;> simp [Matrix.conjTranspose_apply, ← Complex.exp_conj]

theorem zRot_mem_unitaryGroup (θ : ℝ) : zRot θ ∈ unitaryGroup Bool ℂ := by
  rw [Matrix.mem_unitaryGroup_iff']
  change (zRot θ)ᴴ * zRot θ = 1
  rw [zRot_conjTranspose, ← zRot_add, neg_add_cancel, zRot_zero]

theorem zRot_add_two_pi (θ : ℝ) : zRot (θ + 2 * Real.pi) = zRot θ := by
  ext b c
  cases b <;> cases c
  · simp
  · simp
  · simp
  · simp only [zRot_apply, ↓reduceIte, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_ofNat]
    rw [mul_add, Complex.exp_add, exp_I_mul_two_pi, mul_one]

theorem zRot_sub_pi (θ : ℝ) : zRot (θ - Real.pi) = zRot (θ + Real.pi) := by
  have h : θ + Real.pi = (θ - Real.pi) + 2 * Real.pi := by ring
  rw [h, zRot_add_two_pi]

theorem zRot_mul_pauliZ (θ : ℝ) : zRot θ * pauliZ = zRot (θ + Real.pi) := by
  rw [← zRot_pi, ← zRot_add]

theorem zRot_mul_pauliZBit (θ : ℝ) (b : Bool) :
    zRot θ * pauliZBit b = zRot (θ + if b then Real.pi else 0) := by
  cases b
  · simp
  · simp [zRot_mul_pauliZ]

/-- Key commutation law used in Section 3.2 (`main.tex:575`):
`X Z^{-θ} = e^{-iθ} Z^θ X`. -/
theorem pauliX_mul_zRot_neg (θ : ℝ) :
    pauliX * zRot (-θ) = Complex.exp (-(Complex.I * θ)) • (zRot θ * pauliX) := by
  ext b c
  cases b <;> cases c <;> simp [Matrix.mul_apply, ← Complex.exp_add]

/-- Density-matrix form of `X^b Z^{(-1)^b θ} = e^{-ibθ} Z^θ X^b`: conjugation by
`X^b Z^{(-1)^b θ}` equals conjugation by `Z^θ X^b`. -/
theorem conj_pauliXBit_zRot (b : Bool) (θ : ℝ) (ρ : Matrix Bool Bool ℂ) :
    (pauliXBit b * zRot (signVal b * θ)) * ρ * (pauliXBit b * zRot (signVal b * θ))ᴴ =
      (zRot θ * pauliXBit b) * ρ * (zRot θ * pauliXBit b)ᴴ := by
  cases b
  · simp [signVal_false]
  · simp only [pauliXBit_true, signVal_true, neg_one_mul]
    rw [pauliX_mul_zRot_neg]
    have hc : Complex.exp (-(Complex.I * ↑θ)) * star (Complex.exp (-(Complex.I * ↑θ))) = 1 := by
      rw [Complex.star_def, ← Complex.exp_conj]
      simp only [map_neg, map_mul, Complex.conj_I, Complex.conj_ofReal, neg_mul, neg_neg,
        ← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
    rw [conjTranspose_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      hc, one_smul]

/-! ### XY-plane states and Pauli eigenprojectors -/

/-- The XY-plane state `|+^θ⟩ = (|0⟩ + e^{iθ} |1⟩) / √2`. -/
noncomputable def ketPlus (θ : ℝ) : EuclideanSpace ℂ Bool :=
  WithLp.toLp 2 fun b =>
    (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * if b then Complex.exp (Complex.I * θ) else 1

@[simp] theorem ketPlus_apply (θ : ℝ) (b : Bool) :
    (ketPlus θ).ofLp b =
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * if b then Complex.exp (Complex.I * θ) else 1 := by
  rfl

theorem norm_ketPlus (θ : ℝ) : ‖ketPlus θ‖ = 1 := by
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow, EuclideanSpace.norm_sq_eq,
    Fintype.sum_bool]
  have h1 : ‖Complex.exp (Complex.I * ↑θ)‖ = 1 := by
    rw [mul_comm]
    exact Complex.norm_exp_ofReal_mul_I θ
  have h2 : ‖(((Real.sqrt 2)⁻¹ : ℝ) : ℂ)‖ ^ 2 = (2 : ℝ)⁻¹ := by
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, inv_pow, Real.sq_sqrt (by norm_num)]
  simp only [ketPlus_apply, ↓reduceIte, Bool.false_eq_true, mul_one, norm_mul, h1, h2]
  norm_num

/-- The rank-1 density matrix `|+^θ⟩⟨+^θ|`. -/
noncomputable def ketPlusProj (θ : ℝ) : Matrix Bool Bool ℂ :=
  pureState (ketPlus θ)

theorem isDensityMatrix_ketPlusProj (θ : ℝ) : IsDensityMatrix (ketPlusProj θ) :=
  isDensityMatrix_pureState (norm_ketPlus θ)

theorem ketPlusProj_apply (θ : ℝ) (b c : Bool) :
    ketPlusProj θ b c = (2⁻¹ : ℂ) *
      (if b then Complex.exp (Complex.I * θ) else 1) *
      (if c then Complex.exp (-(Complex.I * θ)) else 1) := by
  simp only [ketPlusProj, pureState_apply, ketPlus_apply, star_mul']
  have hstar : star (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) := by simp
  have hexp : star (if c then Complex.exp (Complex.I * ↑θ) else 1) =
      if c then Complex.exp (-(Complex.I * ↑θ)) else 1 := by
    cases c
    · simp
    · simp [star_exp_I_mul]
  rw [hstar, hexp]
  have hm := inv_sqrt_two_mul_self
  linear_combination
    ((if b then Complex.exp (Complex.I * ↑θ) else 1) *
      (if c then Complex.exp (-(Complex.I * ↑θ)) else 1)) * hm

theorem ketPlusProj_add_two_pi (θ : ℝ) : ketPlusProj (θ + 2 * Real.pi) = ketPlusProj θ := by
  have h1 : Complex.exp (Complex.I * ↑(θ + 2 * Real.pi)) = Complex.exp (Complex.I * ↑θ) := by
    push_cast
    rw [mul_add, Complex.exp_add, exp_I_mul_two_pi, mul_one]
  have h2 : Complex.exp (-(Complex.I * ↑(θ + 2 * Real.pi))) =
      Complex.exp (-(Complex.I * ↑θ)) := by
    push_cast
    rw [mul_add, neg_add, Complex.exp_add, exp_neg_I_mul_two_pi, mul_one]
  ext b c
  simp only [ketPlusProj_apply, h1, h2]

theorem ketPlusProj_sub_pi (θ : ℝ) : ketPlusProj (θ - Real.pi) = ketPlusProj (θ + Real.pi) := by
  have h : θ + Real.pi = (θ - Real.pi) + 2 * Real.pi := by ring
  rw [h, ketPlusProj_add_two_pi]

theorem zRot_mul_ketPlusProj (φ θ : ℝ) :
    zRot φ * ketPlusProj θ * (zRot φ)ᴴ = ketPlusProj (θ + φ) := by
  ext b c
  rw [zRot_conjTranspose]
  cases b <;> cases c
  · simp [Matrix.mul_apply, ketPlusProj_apply]
  · simp only [Matrix.mul_apply, Fintype.sum_bool, zRot_apply, ketPlusProj_apply,
      ↓reduceIte, Bool.false_eq_true, mul_zero, zero_mul, add_zero, zero_add,
      mul_one, one_mul, Complex.ofReal_neg, Complex.ofReal_add]
    rw [mul_assoc, ← Complex.exp_add]
    congr 2; ring
  · simp only [Matrix.mul_apply, Fintype.sum_bool, zRot_apply, ketPlusProj_apply,
      ↓reduceIte, Bool.false_eq_true, Bool.true_eq_false, mul_zero, zero_mul, add_zero, zero_add,
      mul_one, Complex.ofReal_add]
    rw [mul_left_comm (Complex.exp _), ← Complex.exp_add]
    congr 2; ring
  · simp only [Matrix.mul_apply, Fintype.sum_bool, zRot_apply, ketPlusProj_apply,
      ↓reduceIte, Bool.false_eq_true, Bool.true_eq_false, mul_zero, zero_mul, add_zero,
      mul_one, Complex.ofReal_neg, Complex.ofReal_add]
    have hL : Complex.exp (Complex.I * ↑φ) *
        (2⁻¹ * Complex.exp (Complex.I * ↑θ) * Complex.exp (-(Complex.I * ↑θ))) *
        Complex.exp (Complex.I * -↑φ) = 2⁻¹ := by
      have he : Complex.exp (Complex.I * -↑φ) = Complex.exp (-(Complex.I * ↑φ)) := by
        congr 1; ring
      rw [he, mul_assoc (2⁻¹ : ℂ), exp_I_mul_mul_neg]
      calc Complex.exp (Complex.I * ↑φ) * (2⁻¹ * 1) * Complex.exp (-(Complex.I * ↑φ))
          = 2⁻¹ * (Complex.exp (Complex.I * ↑φ) * Complex.exp (-(Complex.I * ↑φ))) := by ring
        _ = 2⁻¹ := by rw [exp_I_mul_mul_neg, mul_one]
    have hR : (2⁻¹ : ℂ) * Complex.exp (Complex.I * (↑θ + ↑φ)) *
        Complex.exp (-(Complex.I * (↑θ + ↑φ))) = 2⁻¹ := by
      rw [mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, mul_one]
    rw [hL, hR]

theorem pauliZ_mul_ketPlusProj (θ : ℝ) :
    pauliZ * ketPlusProj θ * pauliZ = ketPlusProj (θ + Real.pi) := by
  have h := zRot_mul_ketPlusProj Real.pi θ
  rw [zRot_pi, pauliZ_isHermitian.eq] at h
  exact h

theorem pauliZBit_mul_ketPlusProj (r : Bool) (θ : ℝ) :
    pauliZBit r * ketPlusProj θ * pauliZBit r = ketPlusProj (θ + if r then Real.pi else 0) := by
  cases r
  · simp
  · simpa using pauliZ_mul_ketPlusProj θ

theorem ketPlusProj_add_ketPlusProj_pi (θ : ℝ) :
    ketPlusProj θ + ketPlusProj (θ + Real.pi) = 1 := by
  have h1 : Complex.exp (Complex.I * ((θ : ℂ) + (Real.pi : ℂ))) =
      -Complex.exp (Complex.I * (θ : ℂ)) := by
    rw [mul_add, Complex.exp_add, exp_I_mul_pi]; ring
  have h2 : Complex.exp (-(Complex.I * ((θ : ℂ) + (Real.pi : ℂ)))) =
      -Complex.exp (-(Complex.I * (θ : ℂ))) := by
    rw [mul_add, neg_add, Complex.exp_add, exp_neg_I_mul_pi]; ring
  ext b c
  cases b <;> cases c
  · simp only [Matrix.add_apply, ketPlusProj_apply, Matrix.one_apply_eq,
      Bool.false_eq_true, ↓reduceIte, mul_one]
    norm_num
  · simp only [Matrix.add_apply, ketPlusProj_apply, Matrix.one_apply_ne (by decide : false ≠ true),
      Bool.false_eq_true, ↓reduceIte, mul_one, Complex.ofReal_add, h2]
    ring
  · simp only [Matrix.add_apply, ketPlusProj_apply, Matrix.one_apply_ne (by decide : true ≠ false),
      Bool.false_eq_true, ↓reduceIte, mul_one, Complex.ofReal_add, h1]
    ring
  · simp only [Matrix.add_apply, ketPlusProj_apply, Matrix.one_apply_eq, ↓reduceIte,
      Complex.ofReal_add, h1, h2]
    calc 2⁻¹ * Complex.exp (Complex.I * ↑θ) * Complex.exp (-(Complex.I * ↑θ)) +
          2⁻¹ * -Complex.exp (Complex.I * ↑θ) * -Complex.exp (-(Complex.I * ↑θ))
        = (Complex.exp (Complex.I * ↑θ) * Complex.exp (-(Complex.I * ↑θ))) := by ring
      _ = 1 := exp_I_mul_mul_neg θ

/-- Projector `|σ(r)⟩⟨σ(r)|` onto the `(-1)^r` eigenspace of `σ ∈ {X, Y, Z}` (and `1` for `I`). -/
noncomputable def pauliEigProj (p : SinglePauli) (r : Bool) : Matrix Bool Bool ℂ :=
  match p with
  | .I => 1
  | .X => ketPlusProj (if r then Real.pi else 0)
  | .Y => ketPlusProj (Real.pi / 2 + if r then Real.pi else 0)
  | .Z => pureState (ket r)

@[simp] theorem pauliEigProj_I (r : Bool) : pauliEigProj .I r = 1 := by rfl

@[simp] theorem pauliEigProj_X (r : Bool) :
    pauliEigProj .X r = ketPlusProj (if r then Real.pi else 0) := by rfl

@[simp] theorem pauliEigProj_Y (r : Bool) :
    pauliEigProj .Y r = ketPlusProj (Real.pi / 2 + if r then Real.pi else 0) := by rfl

@[simp] theorem pauliEigProj_Z (r : Bool) : pauliEigProj .Z r = pureState (ket r) := by rfl

theorem pauliEigProj_eq_half_one_add {p : SinglePauli} (hp : p ≠ .I) (r : Bool) :
    pauliEigProj p r = (2⁻¹ : ℂ) • (1 + (signVal r : ℂ) • singlePauliMat p) := by
  have h3 : Complex.exp (Complex.I * ((Real.pi : ℂ) / 2 + (Real.pi : ℂ))) = -Complex.I := by
    rw [mul_add, Complex.exp_add, exp_I_mul_pi_div_two, exp_I_mul_pi]; ring
  have h3' : Complex.exp (-(Complex.I * ((Real.pi : ℂ) / 2 + (Real.pi : ℂ)))) = Complex.I := by
    rw [mul_add, neg_add, Complex.exp_add, exp_neg_I_mul_pi_div_two, exp_neg_I_mul_pi]; ring
  cases p
  · exact absurd rfl hp
  · ext b c
    cases r <;> cases b <;> cases c <;>
      simp [pauliEigProj, ketPlusProj_apply, exp_I_mul_pi, exp_neg_I_mul_pi]
  · ext b c
    cases r <;> cases b <;> cases c <;>
      simp [pauliEigProj, ketPlusProj_apply, exp_I_mul_pi_div_two, exp_neg_I_mul_pi_div_two,
        h3, h3', mul_assoc, Complex.I_mul_I]
  · ext b c
    cases r <;> cases b <;> cases c <;> simp [pauliEigProj, pureState_apply] <;> norm_num

theorem pauliEigProj_sum {p : SinglePauli} (hp : p ≠ .I) :
    pauliEigProj p false + pauliEigProj p true = 1 := by
  rw [pauliEigProj_eq_half_one_add hp false, pauliEigProj_eq_half_one_add hp true]
  ext b c; simp; ring

theorem pauliEigProj_sub {p : SinglePauli} (hp : p ≠ .I) :
    pauliEigProj p false - pauliEigProj p true = singlePauliMat p := by
  rw [pauliEigProj_eq_half_one_add hp false, pauliEigProj_eq_half_one_add hp true]
  ext b c; simp; ring

theorem pauliEigProj_isHermitian (p : SinglePauli) (r : Bool) :
    (pauliEigProj p r).IsHermitian := by
  cases p
  · exact isHermitian_one
  · exact (isDensityMatrix_ketPlusProj _).posSemidef.isHermitian
  · exact (isDensityMatrix_ketPlusProj _).posSemidef.isHermitian
  · exact (posSemidef_pureState _).isHermitian

theorem pauliEigProj_conj_pauliZ {p : SinglePauli} (r : Bool) :
    pauliZ * pauliEigProj p r * pauliZ =
      pauliEigProj p (if p = .X ∨ p = .Y then !r else r) := by
  cases p
  · simp [pauliEigProj, pauliZ_mul_self]
  · simp only [pauliEigProj_eq_half_one_add (by decide : SinglePauli.X ≠ .I),
      Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul,
      Matrix.mul_one, pauliZ_mul_self, singlePauliMat_X]
    have hzx : pauliZ * pauliX * pauliZ = -pauliX := by
      rw [pauliZ_mul_pauliX, neg_mul, Matrix.mul_assoc, pauliZ_mul_self, Matrix.mul_one]
    simp [hzx]
  · simp only [pauliEigProj_eq_half_one_add (by decide : SinglePauli.Y ≠ .I),
      Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul,
      Matrix.mul_one, pauliZ_mul_self, singlePauliMat_Y]
    have hzy : pauliZ * pauliY * pauliZ = -pauliY := by
      rw [pauliZ_mul_pauliY, neg_mul, Matrix.mul_assoc, pauliZ_mul_self, Matrix.mul_one]
    simp [hzy]
  · simp only [pauliEigProj_eq_half_one_add (by decide : SinglePauli.Z ≠ .I),
      Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul,
      Matrix.mul_one, pauliZ_mul_self, singlePauliMat_Z]
    simp

theorem pauliEigProj_Z_conj_pauliX (r : Bool) :
    pauliX * pauliEigProj .Z r * pauliX = pauliEigProj .Z (!r) := by
  simp only [pauliEigProj_eq_half_one_add (by decide : SinglePauli.Z ≠ .I),
    Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul,
    Matrix.mul_one, pauliX_mul_self, singlePauliMat_Z]
  have hxz : pauliX * pauliZ * pauliX = -pauliZ := by
    have : pauliX * pauliZ = -(pauliZ * pauliX) := by rw [pauliZ_mul_pauliX, neg_neg]
    rw [this, neg_mul, Matrix.mul_assoc, pauliX_mul_self, Matrix.mul_one]
  simp [hxz]

theorem zRot_conj_pauliEigProj_Z (θ : ℝ) (r : Bool) :
    zRot θ * pauliEigProj .Z r * (zRot θ)ᴴ = pauliEigProj .Z r := by
  rw [zRot_conjTranspose]
  ext b c
  cases r <;> cases b <;> cases c <;>
    simp [pauliEigProj, pureState_apply, Matrix.mul_apply, ← Complex.exp_add]

theorem pauliEigProj_transpose (p : SinglePauli) (r : Bool) :
    (pauliEigProj p r)ᵀ = pauliEigProj p (if p = .Y then !r else r) := by
  cases p
  · simp [pauliEigProj]
  · rw [pauliEigProj_eq_half_one_add (by decide), pauliEigProj_eq_half_one_add (by decide)]
    simp [singlePauliMat_X]
  · rw [pauliEigProj_eq_half_one_add (by decide), pauliEigProj_eq_half_one_add (by decide)]
    simp [singlePauliMat_Y]
  · rw [pauliEigProj_eq_half_one_add (by decide), pauliEigProj_eq_half_one_add (by decide)]
    simp [singlePauliMat_Z]

/-! ### Exact EPR partial trace identity (used in Appendix B) -/

/-- Exact EPR partial trace identity: for any `2 × 2` matrices `A, B, C`,
`Tr_1((A ⊗ B) |Φ⁺⟩⟨Φ⁺| (1 ⊗ C)) = (1/2) B Aᵀ C`. -/
theorem partialTraceLeft_bell (A B C : Matrix Bool Bool ℂ) :
    partialTraceLeft
        ((A ⊗ₖ B) * pureState bell * ((1 : Matrix Bool Bool ℂ) ⊗ₖ C)) =
      (2⁻¹ : ℂ) • (B * Aᵀ * C) := by
  ext i j
  have h2 := inv_sqrt_two_mul_self
  have hstar : star (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) := by simp
  simp only [partialTraceLeft_apply, Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply,
    pureState_apply, bell_apply, Matrix.one_apply, Matrix.smul_apply, transpose_apply, smul_eq_mul,
    Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true, Bool.true_eq_false, mul_zero, zero_mul,
    add_zero, zero_add, one_mul, star_zero, hstar]
  linear_combination
    (B i false * A false false * C false j + B i true * A false true * C false j +
      B i false * A true false * C true j + B i true * A true true * C true j) * h2

/-! ### Single-qubit trap averages (used in Appendix A) -/

/-- Standard 8-angle MBQC set `A_BFK = {ℓπ/4 | 0 ≤ ℓ < 8}`. -/
noncomputable def bfkAngle (ℓ : Fin 8) : ℝ :=
  (ℓ.val : ℝ) * Real.pi / 4

theorem bfkAngle_eq (ℓ : Fin 8) : bfkAngle ℓ = (ℓ.val : ℝ) * Real.pi / 4 := by rfl

/-- The half-circle 8-angle set `A = {ℓπ/8 | 0 ≤ ℓ < 8}` written in Protocol 3 (`main.tex:556`). -/
noncomputable def halfAngle (ℓ : Fin 8) : ℝ :=
  (ℓ.val : ℝ) * Real.pi / 8

theorem halfAngle_eq (ℓ : Fin 8) : halfAngle ℓ = (ℓ.val : ℝ) * Real.pi / 8 := by rfl

@[simp] theorem halfAngle_zero : halfAngle 0 = 0 := by simp [halfAngle]

/-- Closed-form trace `Tr(|+^θ⟩⟨+^θ| σ_p |+^θ⟩⟨+^θ| σ_q)` for any angle `θ` and Paulis `p, q`. -/
theorem trace_ketPlusProj_pauli_ketPlusProj_pauli (θ : ℝ) (p q : SinglePauli) :
    (ketPlusProj θ * singlePauliMat p * ketPlusProj θ * singlePauliMat q).trace =
      (ketPlusProj θ * singlePauliMat p).trace * (ketPlusProj θ * singlePauliMat q).trace := by
  have hrank1 (M : Matrix Bool Bool ℂ) :
      ketPlusProj θ * M * ketPlusProj θ = (ketPlusProj θ * M).trace • ketPlusProj θ := by
    ext b c
    have hm : ∀ x y, ketPlusProj θ x y = (ketPlus θ).ofLp x * star ((ketPlus θ).ofLp y) :=
      fun x y => pureState_apply (ketPlus θ) x y
    simp only [Matrix.mul_apply, Matrix.smul_apply, Matrix.trace, Matrix.diag_apply, smul_eq_mul,
      hm, Fintype.sum_bool]
    ring
  rw [hrank1, Matrix.smul_mul, trace_smul, smul_eq_mul]

/-- Expectation value `Tr(|+^θ⟩⟨+^θ| σ_p)` for each single-qubit Pauli `p`. -/
theorem trace_ketPlusProj_singlePauliMat (θ : ℝ) (p : SinglePauli) :
    (ketPlusProj θ * singlePauliMat p).trace =
      match p with
      | .I => 1
      | .X => (Real.cos θ : ℂ)
      | .Y => (Real.sin θ : ℂ)
      | .Z => 0 := by
  have hcos : (Real.cos θ : ℂ) =
      (Complex.exp (Complex.I * ↑θ) + Complex.exp (-(Complex.I * ↑θ))) / 2 := by
    rw [Complex.ofReal_cos, Complex.cos]
    congr 1; ring_nf
  have hsin : (Real.sin θ : ℂ) =
      (Complex.exp (Complex.I * ↑θ) - Complex.exp (-(Complex.I * ↑θ))) / (2 * Complex.I) := by
    rw [Complex.ofReal_sin, Complex.sin]
    have h1 : (θ : ℂ) * Complex.I = Complex.I * ↑θ := mul_comm _ _
    rw [h1]
    field_simp [Complex.I_ne_zero]
    ring_nf
    simp only [Complex.I_sq]
    ring
  cases p
  · simp only [singlePauliMat_I, Matrix.trace, Matrix.diag_apply, Fintype.sum_bool,
      ketPlusProj_apply, ↓reduceIte, Bool.false_eq_true, mul_one, mul_assoc, exp_I_mul_mul_neg]
    norm_num
  · simp [Matrix.trace, Matrix.mul_apply, ketPlusProj_apply, hcos]; ring
  · simp [Matrix.trace, Matrix.mul_apply, ketPlusProj_apply, hsin]
    field_simp [Complex.I_ne_zero]
    ring_nf
    simp only [Complex.I_sq]
    ring
  · simp only [singlePauliMat_Z, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
      Fintype.sum_bool, ketPlusProj_apply, pauliZ_apply, ↓reduceIte, Bool.false_eq_true,
      Bool.true_eq_false, mul_zero, zero_add, add_zero, mul_one, mul_neg,
      mul_assoc, exp_I_mul_mul_neg]
    norm_num

/-- Non-input trap average over `r ∈ Bool` (`θ = 0`): cross terms vanish, `I` and `X` give `1`,
and `Y` and `Z` give `0`. -/
theorem singleQubit_resourceTrap_avg (p q : SinglePauli) :
    (2⁻¹ : ℂ) * ∑ r : Bool,
        (ketPlusProj (if r then Real.pi else 0) * singlePauliMat p *
          ketPlusProj (if r then Real.pi else 0) * singlePauliMat q).trace =
      if p = q then (if p = .I ∨ p = .X then 1 else 0) else 0 := by
  simp only [trace_ketPlusProj_pauli_ketPlusProj_pauli, trace_ketPlusProj_singlePauliMat,
    Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true, Real.cos_pi, Real.cos_zero,
    Real.sin_pi, Real.sin_zero]
  cases p <;> cases q <;> norm_num

private theorem sum_cos_sq_bfkAngle : ∑ ℓ : Fin 8, (Real.cos (bfkAngle ℓ)) ^ 2 = 4 := by
  have h4 : Real.cos (Real.pi / 4) = Real.sqrt 2 / 2 := Real.cos_pi_div_four
  have h34 : Real.cos (3 * Real.pi / 4) = -(Real.sqrt 2 / 2) := by
    rw [show (3 * Real.pi / 4 : ℝ) = Real.pi - Real.pi / 4 by ring, Real.cos_pi_sub, h4]
  have h54 : Real.cos (5 * Real.pi / 4) = -(Real.sqrt 2 / 2) := by
    rw [show (5 * Real.pi / 4 : ℝ) = Real.pi / 4 + Real.pi by ring, Real.cos_add_pi, h4]
  have h74 : Real.cos (7 * Real.pi / 4) = Real.sqrt 2 / 2 := by
    rw [show (7 * Real.pi / 4 : ℝ) = 2 * Real.pi - Real.pi / 4 by ring,
      Real.cos_two_pi_sub, h4]
  have h32 : Real.cos (3 * Real.pi / 2) = 0 := by
    rw [show (3 * Real.pi / 2 : ℝ) = Real.pi / 2 + Real.pi by ring, Real.cos_add_pi,
      Real.cos_pi_div_two, neg_zero]
  have hsq : (Real.sqrt 2 / 2) ^ 2 = 1 / 2 := by
    rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  rw [Fin.sum_univ_eight]
  have h0 : bfkAngle 0 = 0 := by simp [bfkAngle]
  have h1 : bfkAngle 1 = Real.pi / 4 := by simp [bfkAngle]
  have h2 : bfkAngle 2 = Real.pi / 2 := by simp [bfkAngle]; ring
  have h3 : bfkAngle 3 = 3 * Real.pi / 4 := by simp [bfkAngle]
  have h4' : bfkAngle 4 = Real.pi := by simp [bfkAngle]
  have h5 : bfkAngle 5 = 5 * Real.pi / 4 := by simp [bfkAngle]
  have h6 : bfkAngle 6 = 3 * Real.pi / 2 := by simp [bfkAngle]; ring
  have h7 : bfkAngle 7 = 7 * Real.pi / 4 := by simp [bfkAngle]
  simp only [h0, h1, h2, h3, h4', h5, h6, h7,
    Real.cos_zero, Real.cos_pi_div_two, Real.cos_pi, h4, h34, h54, h74, h32]
  rw [neg_sq, hsq]
  norm_num

private theorem sum_cos_mul_sin_bfkAngle :
    ∑ ℓ : Fin 8, Real.cos (bfkAngle ℓ) * Real.sin (bfkAngle ℓ) = 0 := by
  have hc4 : Real.cos (Real.pi / 4) = Real.sqrt 2 / 2 := Real.cos_pi_div_four
  have hs4 : Real.sin (Real.pi / 4) = Real.sqrt 2 / 2 := Real.sin_pi_div_four
  have hc34 : Real.cos (3 * Real.pi / 4) = -(Real.sqrt 2 / 2) := by
    rw [show (3 * Real.pi / 4 : ℝ) = Real.pi - Real.pi / 4 by ring, Real.cos_pi_sub, hc4]
  have hs34 : Real.sin (3 * Real.pi / 4) = Real.sqrt 2 / 2 := by
    rw [show (3 * Real.pi / 4 : ℝ) = Real.pi - Real.pi / 4 by ring, Real.sin_pi_sub, hs4]
  have hc54 : Real.cos (5 * Real.pi / 4) = -(Real.sqrt 2 / 2) := by
    rw [show (5 * Real.pi / 4 : ℝ) = Real.pi / 4 + Real.pi by ring, Real.cos_add_pi, hc4]
  have hs54 : Real.sin (5 * Real.pi / 4) = -(Real.sqrt 2 / 2) := by
    rw [show (5 * Real.pi / 4 : ℝ) = Real.pi / 4 + Real.pi by ring, Real.sin_add_pi, hs4]
  have hc74 : Real.cos (7 * Real.pi / 4) = Real.sqrt 2 / 2 := by
    rw [show (7 * Real.pi / 4 : ℝ) = 2 * Real.pi - Real.pi / 4 by ring,
      Real.cos_two_pi_sub, hc4]
  have hs74 : Real.sin (7 * Real.pi / 4) = -(Real.sqrt 2 / 2) := by
    rw [show (7 * Real.pi / 4 : ℝ) = 2 * Real.pi - Real.pi / 4 by ring,
      Real.sin_two_pi_sub, hs4]
  have hc32 : Real.cos (3 * Real.pi / 2) = 0 := by
    rw [show (3 * Real.pi / 2 : ℝ) = Real.pi / 2 + Real.pi by ring, Real.cos_add_pi,
      Real.cos_pi_div_two, neg_zero]
  rw [Fin.sum_univ_eight]
  have h0 : bfkAngle 0 = 0 := by simp [bfkAngle]
  have h1 : bfkAngle 1 = Real.pi / 4 := by simp [bfkAngle]
  have h2 : bfkAngle 2 = Real.pi / 2 := by simp [bfkAngle]; ring
  have h3 : bfkAngle 3 = 3 * Real.pi / 4 := by simp [bfkAngle]
  have h4' : bfkAngle 4 = Real.pi := by simp [bfkAngle]
  have h5 : bfkAngle 5 = 5 * Real.pi / 4 := by simp [bfkAngle]
  have h6 : bfkAngle 6 = 3 * Real.pi / 2 := by simp [bfkAngle]; ring
  have h7 : bfkAngle 7 = 7 * Real.pi / 4 := by simp [bfkAngle]
  simp only [h0, h1, h2, h3, h4', h5, h6, h7,
    Real.cos_zero, Real.sin_zero, Real.cos_pi_div_two, Real.sin_pi_div_two,
    Real.cos_pi, Real.sin_pi, hc4, hs4, hc34, hs34, hc54, hs54, hc74, hs74, hc32]
  ring

/-- Input trap average over `r ∈ Bool` and `ℓ ∈ Fin 8` (`θ_ℓ = ℓπ/4`, eqs. 694 & 698):
cross terms vanish, `I` gives `1`, `X` and `Y` give `1/2`, and `Z` gives `0`. -/
theorem singleQubit_inputTrap_avg (p q : SinglePauli) :
    (16⁻¹ : ℂ) * ∑ r : Bool, ∑ ℓ : Fin 8,
        (ketPlusProj (bfkAngle ℓ + if r then Real.pi else 0) * singlePauliMat p *
          ketPlusProj (bfkAngle ℓ + if r then Real.pi else 0) * singlePauliMat q).trace =
      if p = q then (match p with | .I => 1 | .X => 2⁻¹ | .Y => 2⁻¹ | .Z => 0) else 0 := by
  simp only [trace_ketPlusProj_pauli_ketPlusProj_pauli, trace_ketPlusProj_singlePauliMat,
    Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true, add_zero, Real.cos_add_pi, Real.sin_add_pi]
  have hcos2 : ∑ ℓ : Fin 8, (Real.cos (bfkAngle ℓ) : ℂ) * (Real.cos (bfkAngle ℓ) : ℂ) = 4 := by
    have hr : ∑ ℓ : Fin 8, Real.cos (bfkAngle ℓ) * Real.cos (bfkAngle ℓ) = 4 := by
      simpa only [sq] using sum_cos_sq_bfkAngle
    exact_mod_cast hr
  have hsin2 : ∑ ℓ : Fin 8, (Real.sin (bfkAngle ℓ) : ℂ) * (Real.sin (bfkAngle ℓ) : ℂ) = 4 := by
    have hr : ∑ ℓ : Fin 8, Real.sin (bfkAngle ℓ) * Real.sin (bfkAngle ℓ) = 4 := by
      have hsum : ∑ ℓ : Fin 8,
          ((Real.cos (bfkAngle ℓ)) ^ 2 + (Real.sin (bfkAngle ℓ)) ^ 2) = 8 := by
        simp [Real.cos_sq_add_sin_sq]
      rw [Finset.sum_add_distrib, sum_cos_sq_bfkAngle] at hsum
      have hsq : ∑ ℓ : Fin 8, (Real.sin (bfkAngle ℓ)) ^ 2 = 4 := by linarith
      simpa only [sq] using hsq
    exact_mod_cast hr
  have hcs : ∑ ℓ : Fin 8, (Real.cos (bfkAngle ℓ) : ℂ) * (Real.sin (bfkAngle ℓ) : ℂ) = 0 := by
    exact_mod_cast sum_cos_mul_sin_bfkAngle
  have hsc : ∑ ℓ : Fin 8, (Real.sin (bfkAngle ℓ) : ℂ) * (Real.cos (bfkAngle ℓ) : ℂ) = 0 := by
    simpa [mul_comm] using hcs
  cases p <;> cases q
  all_goals
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Complex.ofReal_neg, neg_mul, mul_neg, neg_neg, Finset.sum_neg_distrib, mul_zero, zero_mul,
      mul_one, one_mul, hcos2, hsin2, hcs, hsc]
    norm_num

end Papers.arxiv_2506_21988
