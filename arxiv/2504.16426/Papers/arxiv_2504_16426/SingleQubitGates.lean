module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ahmad Hazazi Ahmad Sumadi, Nurisya Mohd
   Shah, Umair Abdul Halim, Hishamuddin Zainuddin, "Qubit Geometry through Holomorphic
   Quantization", arXiv:2504.16426 (v1), https://arxiv.org/abs/2504.16426v1, DOI:
   https://doi.org/10.2478/qic-2025-0022. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Basic.Real.Basic
public import PaperLib.AlgebraicTopology.Sphere.HairyBall
public import PaperLib.LinearAlgebra.QuantumInformation.BosonicLadder
public import PaperLib.LinearAlgebra.QuantumInformation.Defs
public import Papers.arxiv_2504_16426.RiemannSphere
public import Papers.arxiv_2504_16426.RiemannSphereSymmetry
public import Papers.arxiv_2504_16426.HopfLineBundle
public import Papers.arxiv_2504_16426.SpinRepresentation

import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Single-Qubit Gates in the Holomorphic Formalism

Formalization of the Section 2 polarization obstruction (`main.tex:254`) and Section 4, Figure
1, and Table `\label{REPTAB}` of `arXiv:2504.16426v1` under standard Lean axioms:
standard single-qubit gates (`I, X, Y, Z, H, S, T, R_X, R_Y, R_Z`), `SU(2)` representatives,
holomorphic representations, Möbius fixed points and eigenvector
correspondences, Hadamard conjugation identities, and the six Section 4 / Figure 1 / Table
`\label{REPTAB}` discrepancy witnesses.
-/

public section

namespace Papers.arxiv_2504_16426

open Complex Matrix Metric Polynomial TauCeti ComplexConjugate
open scoped EuclideanSpace Real

noncomputable section

/-! ### 1. Section 2 polarization obstruction on `S²` (`main.tex:254`) -/

/-- `S² ⊂ ℝ³` admits no nowhere-vanishing continuous tangent vector field (the Euler-class
obstruction preventing a global polarization on `S²`, `main.tex:254`). -/
theorem sphere_lacks_nowhere_vanishing_tangent_field :
    ¬ ∃ V : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → EuclideanSpace ℝ (Fin 3),
      TauCeti.IsNowhereVanishingSphereTangentField V :=
  TauCeti.not_exists_isNowhereVanishingSphereTangentField_fin_three

/-- Every continuous tangent vector field on `S² ⊂ ℝ³` vanishes at some point. -/
theorem sphere_tangent_field_has_zero
    {V : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → EuclideanSpace ℝ (Fin 3)}
    (hV : TauCeti.IsSphereTangentField V) :
    ∃ x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, V x = 0 :=
  TauCeti.exists_eq_zero_of_isSphereTangentField_fin_three hV

/-! ### 2. Gate matrices and `SU(2)` representatives (Section 4 & Table `\label{REPTAB}`) -/

/-- Single-qubit identity gate `I`. -/
def gateI : Matrix (Fin 2) (Fin 2) ℂ := 1
theorem gateI_def : gateI = 1 := by rfl

/-- Single-qubit Pauli-`X` gate from `QuantumInformation.pauliXMat`. -/
def gateX : Matrix (Fin 2) (Fin 2) ℂ := QuantumInformation.pauliXMat.map Complex.ofReal
theorem gateX_def : gateX = QuantumInformation.pauliXMat.map Complex.ofReal := by rfl

/-- Single-qubit Pauli-`Y` gate from `QuantumInformation.pauliYMat`. -/
def gateY : Matrix (Fin 2) (Fin 2) ℂ := QuantumInformation.pauliYMat
theorem gateY_def : gateY = QuantumInformation.pauliYMat := by rfl

/-- Single-qubit Pauli-`Z` gate from `QuantumInformation.pauliZMat`. -/
def gateZ : Matrix (Fin 2) (Fin 2) ℂ := QuantumInformation.pauliZMat.map Complex.ofReal
theorem gateZ_def : gateZ = QuantumInformation.pauliZMat.map Complex.ofReal := by rfl

/-- Single-qubit Hadamard gate from `QuantumInformation.hadamardMat`. -/
def gateH : Matrix (Fin 2) (Fin 2) ℂ := QuantumInformation.hadamardMat
theorem gateH_def : gateH = QuantumInformation.hadamardMat := by rfl

/-- Single-qubit phase gate `S = diag(1, i)`. -/
def gateS : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, Complex.I]
theorem gateS_def : gateS = !![1, 0; 0, Complex.I] := by rfl

/-- Single-qubit `π/8` gate `T = diag(1, e^{iπ/4})`. -/
def gateT : Matrix (Fin 2) (Fin 2) ℂ :=
  !![1, 0; 0, Complex.exp ((Real.pi / 4 : ℝ) * Complex.I)]
theorem gateT_def : gateT = !![1, 0; 0, Complex.exp ((Real.pi / 4 : ℝ) * Complex.I)] := by rfl

/-- Single-qubit `X`-rotation gate `R_X(θ) = exp(-i θ σ₁ / 2) = su2Exp1 (-θ)`. -/
def gateRX (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ := (su2Exp1 (-θ) : Matrix (Fin 2) (Fin 2) ℂ)
theorem gateRX_def (θ : ℝ) : gateRX θ = (su2Exp1 (-θ) : Matrix (Fin 2) (Fin 2) ℂ) := by rfl

/-- Single-qubit `Y`-rotation gate `R_Y(θ) = exp(-i θ σ₂ / 2) = su2Exp2 (-θ)`. -/
def gateRY (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ := (su2Exp2 (-θ) : Matrix (Fin 2) (Fin 2) ℂ)
theorem gateRY_def (θ : ℝ) : gateRY θ = (su2Exp2 (-θ) : Matrix (Fin 2) (Fin 2) ℂ) := by rfl

/-- Single-qubit `Z`-rotation gate `R_Z(θ) = exp(-i θ σ₃ / 2) = su2Exp3 (-θ)`. -/
def gateRZ (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ := (su2Exp3 (-θ) : Matrix (Fin 2) (Fin 2) ℂ)
theorem gateRZ_def (θ : ℝ) : gateRZ θ = (su2Exp3 (-θ) : Matrix (Fin 2) (Fin 2) ℂ) := by rfl

theorem gateI_eq : gateI = !![1, 0; 0, 1] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [gateI_def]

theorem gateX_eq : gateX = !![0, 1; 1, 0] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [gateX_def,
    QuantumInformation.pauliXMat_apply_zero_zero, QuantumInformation.pauliXMat_apply_zero_one,
    QuantumInformation.pauliXMat_apply_one_zero, QuantumInformation.pauliXMat_apply_one_one]

theorem gateY_eq : gateY = !![0, -Complex.I; Complex.I, 0] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [gateY_def,
    QuantumInformation.pauliYMat_apply_zero_zero, QuantumInformation.pauliYMat_apply_zero_one,
    QuantumInformation.pauliYMat_apply_one_zero, QuantumInformation.pauliYMat_apply_one_one]

theorem gateZ_eq : gateZ = !![1, 0; 0, -1] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [gateZ_def,
    QuantumInformation.pauliZMat_apply_zero_zero, QuantumInformation.pauliZMat_apply_zero_one,
    QuantumInformation.pauliZMat_apply_one_zero, QuantumInformation.pauliZMat_apply_one_one]

theorem gateH_eq : gateH = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ • !![(1 : ℂ), 1; 1, -1] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [gateH_def, QuantumInformation.hadamardMat_apply]

theorem gateX_eq_pauliMat : gateX = pauliMat 0 := by rw [gateX_eq, pauliMat_zero]
theorem gateY_eq_pauliMat : gateY = pauliMat 1 := by rw [gateY_eq, pauliMat_one]
theorem gateZ_eq_pauliMat : gateZ = pauliMat 2 := by rw [gateZ_eq, pauliMat_two]

theorem gateRX_eq (θ : ℝ) : gateRX θ =
    !![(Real.cos (θ / 2) : ℂ), -Complex.I * Real.sin (θ / 2);
       -Complex.I * Real.sin (θ / 2), Real.cos (θ / 2)] := by
  rw [gateRX_def, coe_su2Exp1, neg_div, Real.cos_neg, Real.sin_neg]
  ext i j; fin_cases i <;> fin_cases j <;> simp

theorem gateRY_eq (θ : ℝ) : gateRY θ =
    !![(Real.cos (θ / 2) : ℂ), -(Real.sin (θ / 2) : ℂ);
       (Real.sin (θ / 2) : ℂ), (Real.cos (θ / 2) : ℂ)] := by
  rw [gateRY_def, coe_su2Exp2, neg_div, Real.cos_neg, Real.sin_neg]
  ext i j; fin_cases i <;> fin_cases j <;> simp

theorem gateRZ_eq (θ : ℝ) : gateRZ θ =
    !![Complex.exp (-((θ / 2 : ℝ) * Complex.I)), 0;
       0, Complex.exp ((θ / 2 : ℝ) * Complex.I)] := by
  rw [gateRZ_def, coe_su2Exp3]
  ext i j; fin_cases i <;> fin_cases j <;> simp [neg_div]

theorem gateRX_eq_exp_pauli (θ : ℝ) :
    gateRX θ = NormedSpace.exp (-((θ / 2 : ℝ) * Complex.I) • pauliMat 0) := by
  rw [gateRX_def, coe_su2Exp1_eq_exp_pauli]; congr 1; simp [neg_div]

theorem gateRY_eq_exp_pauli (θ : ℝ) :
    gateRY θ = NormedSpace.exp (-((θ / 2 : ℝ) * Complex.I) • pauliMat 1) := by
  rw [gateRY_def, coe_su2Exp2_eq_exp_pauli]; congr 1; simp [neg_div]

theorem gateRZ_eq_exp_pauli (θ : ℝ) :
    gateRZ θ = NormedSpace.exp (-((θ / 2 : ℝ) * Complex.I) • pauliMat 2) := by
  rw [gateRZ_def, coe_su2Exp3_eq_exp_pauli]; congr 1; simp [neg_div]

/-- Two-parameter Hadamard-type generator `su2Exp2 θ₂ * su2Exp1 θ₁`. -/
def su2HadamardGen (θ₂ θ₁ : ℝ) : TauCeti.SU2 := su2Exp2 θ₂ * su2Exp1 θ₁
theorem su2HadamardGen_def (θ₂ θ₁ : ℝ) : su2HadamardGen θ₂ θ₁ = su2Exp2 θ₂ * su2Exp1 θ₁ := by rfl

theorem su2Alpha_su2HadamardGen (θ₂ θ₁ : ℝ) :
    su2Alpha (su2HadamardGen θ₂ θ₁) =
      (Real.cos (θ₂ / 2) : ℂ) * Real.cos (θ₁ / 2) +
        Complex.I * ((Real.sin (θ₂ / 2) : ℂ) * Real.sin (θ₁ / 2)) := by
  rw [su2HadamardGen_def, su2Alpha_mul]
  simp only [su2Alpha_su2Exp2, su2Alpha_su2Exp1, su2Beta_su2Exp2, su2Beta_su2Exp1, star_mul,
    Complex.star_def, Complex.conj_I, Complex.conj_ofReal]
  ring

theorem su2Beta_su2HadamardGen (θ₂ θ₁ : ℝ) :
    su2Beta (su2HadamardGen θ₂ θ₁) =
      Complex.I * ((Real.cos (θ₂ / 2) : ℂ) * Real.sin (θ₁ / 2)) +
        (Real.sin (θ₂ / 2) : ℂ) * Real.cos (θ₁ / 2) := by
  rw [su2HadamardGen_def, su2Beta_mul]
  simp only [su2Alpha_su2Exp2, su2Alpha_su2Exp1, su2Beta_su2Exp2, su2Beta_su2Exp1,
    Complex.star_def, Complex.conj_ofReal]
  ring

theorem coe_su2HadamardGen (θ₂ θ₁ : ℝ) :
    (su2HadamardGen θ₂ θ₁ : Matrix (Fin 2) (Fin 2) ℂ) =
      !![(Real.cos (θ₂ / 2) : ℂ) * Real.cos (θ₁ / 2) +
          Complex.I * ((Real.sin (θ₂ / 2) : ℂ) * Real.sin (θ₁ / 2)),
        Complex.I * ((Real.cos (θ₂ / 2) : ℂ) * Real.sin (θ₁ / 2)) +
          (Real.sin (θ₂ / 2) : ℂ) * Real.cos (θ₁ / 2);
        -((Real.sin (θ₂ / 2) : ℂ) * Real.cos (θ₁ / 2)) +
          Complex.I * ((Real.cos (θ₂ / 2) : ℂ) * Real.sin (θ₁ / 2)),
        -(Complex.I * ((Real.sin (θ₂ / 2) : ℂ) * Real.sin (θ₁ / 2))) +
          (Real.cos (θ₂ / 2) : ℂ) * Real.cos (θ₁ / 2)] := by
  rw [coe_su2_eq, su2Alpha_su2HadamardGen, su2Beta_su2HadamardGen]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp only [Matrix.of_apply, star_add, star_mul, Complex.star_def, Complex.conj_I,
      Complex.conj_ofReal] <;> ring

/-- `SU(2)` representative `su2H := su2HadamardGen (π / 2) π` of the Hadamard gate. -/
def su2H : TauCeti.SU2 := su2HadamardGen (Real.pi / 2) Real.pi
theorem su2H_def : su2H = su2HadamardGen (Real.pi / 2) Real.pi := by rfl

/-- `SU(2)` representative `su2X := su2Exp1 π` of `gateX`. -/
def su2X : TauCeti.SU2 := su2Exp1 Real.pi
theorem su2X_def : su2X = su2Exp1 Real.pi := by rfl

/-- `SU(2)` representative `su2Y := su2Exp2 π` of `gateY`. -/
def su2Y : TauCeti.SU2 := su2Exp2 Real.pi
theorem su2Y_def : su2Y = su2Exp2 Real.pi := by rfl

/-- `SU(2)` representative `su2Z := su2Exp3 π` of `gateZ`. -/
def su2Z : TauCeti.SU2 := su2Exp3 Real.pi
theorem su2Z_def : su2Z = su2Exp3 Real.pi := by rfl

/-- `SU(2)` representative `su2S := su2Exp3 (-π / 2)` of `gateS`. -/
def su2S : TauCeti.SU2 := su2Exp3 (-Real.pi / 2)
theorem su2S_def : su2S = su2Exp3 (-Real.pi / 2) := by rfl

/-- `SU(2)` representative `su2T := su2Exp3 (-π / 4)` of `gateT`. -/
def su2T : TauCeti.SU2 := su2Exp3 (-Real.pi / 4)
theorem su2T_def : su2T = su2Exp3 (-Real.pi / 4) := by rfl

private lemma inv_sqrt_two_eq_sqrt_two_div_two :
    (Real.sqrt 2 : ℝ)⁻¹ = Real.sqrt 2 / 2 := by
  have h := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  have hs : Real.sqrt 2 ≠ 0 := by positivity
  field_simp; linarith

theorem su2Alpha_su2H : su2Alpha su2H = Complex.I / Real.sqrt 2 := by
  rw [su2H_def, su2Alpha_su2HadamardGen, show Real.pi / 2 / 2 = Real.pi / 4 by ring]
  simp only [Real.cos_pi_div_two, Real.sin_pi_div_two, Real.sin_pi_div_four,
    ← inv_sqrt_two_eq_sqrt_two_div_two]
  simp [div_eq_mul_inv, mul_comm]

theorem su2Beta_su2H : su2Beta su2H = Complex.I / Real.sqrt 2 := by
  rw [su2H_def, su2Beta_su2HadamardGen, show Real.pi / 2 / 2 = Real.pi / 4 by ring]
  simp only [Real.cos_pi_div_two, Real.sin_pi_div_two, Real.cos_pi_div_four,
    ← inv_sqrt_two_eq_sqrt_two_div_two]
  simp [div_eq_mul_inv, mul_comm]

theorem coe_su2H : (su2H : Matrix (Fin 2) (Fin 2) ℂ) = Complex.I • gateH := by
  rw [coe_su2_eq, su2Alpha_su2H, su2Beta_su2H, gateH_eq]
  ext i j; fin_cases i <;> fin_cases j <;> simp [div_eq_mul_inv, Complex.conj_ofReal]

theorem coe_su2X : (su2X : Matrix (Fin 2) (Fin 2) ℂ) = Complex.I • gateX := by
  rw [su2X_def, coe_su2Exp1, gateX_eq]
  ext i j; fin_cases i <;> fin_cases j <;> simp

theorem coe_su2Y : (su2Y : Matrix (Fin 2) (Fin 2) ℂ) = Complex.I • gateY := by
  rw [su2Y_def, coe_su2Exp2, gateY_eq]
  ext i j; fin_cases i <;> fin_cases j <;> simp

theorem coe_su2Z : (su2Z : Matrix (Fin 2) (Fin 2) ℂ) = Complex.I • gateZ := by
  rw [su2Z_def, coe_su2Exp3, gateZ_eq]
  have hp : Complex.exp ((Real.pi : ℂ) / 2 * Complex.I) = Complex.I :=
    Complex.exp_pi_div_two_mul_I
  have hm : Complex.exp (-((Real.pi : ℂ) / 2 * Complex.I)) = -Complex.I := by
    rw [Complex.exp_neg, hp, inv_I]
  ext i j; fin_cases i <;> fin_cases j <;> simp [hm]

theorem coe_su2S :
    (su2S : Matrix (Fin 2) (Fin 2) ℂ) =
      Complex.exp (-((Real.pi / 4 : ℝ) * Complex.I)) • gateS := by
  rw [su2S_def, coe_su2Exp3, gateS_def]
  have h0 : Complex.exp (-(Real.pi : ℂ) / 2 / 2 * Complex.I) =
      Complex.exp (-((Real.pi : ℂ) / 4 * Complex.I)) := by congr 1; ring
  have h1 : Complex.exp (-(-(Real.pi : ℂ) / 2 / 2 * Complex.I)) =
      Complex.exp (-((Real.pi : ℂ) / 4 * Complex.I)) * Complex.I := by
    rw [show -(-(Real.pi : ℂ) / 2 / 2 * Complex.I) =
      -((Real.pi : ℂ) / 4 * Complex.I) + (Real.pi : ℂ) / 2 * Complex.I by ring,
      Complex.exp_add, Complex.exp_pi_div_two_mul_I]
  ext i j; fin_cases i <;> fin_cases j
  · simp [h0]
  · simp
  · simp
  · simp [h1]

theorem coe_su2Exp3_pi_div_two :
    (su2Exp3 (Real.pi / 2) : Matrix (Fin 2) (Fin 2) ℂ) =
      Complex.exp ((Real.pi / 4 : ℝ) * Complex.I) • !![1, 0; 0, -Complex.I] := by
  rw [coe_su2Exp3]
  have h0 : Complex.exp ((Real.pi : ℂ) / 2 / 2 * Complex.I) =
      Complex.exp ((Real.pi : ℂ) / 4 * Complex.I) := by congr 1; ring
  have h1 : Complex.exp (-((Real.pi : ℂ) / 2 / 2 * Complex.I)) =
      -(Complex.exp ((Real.pi : ℂ) / 4 * Complex.I) * Complex.I) := by
    rw [show -((Real.pi : ℂ) / 2 / 2 * Complex.I) =
      ((Real.pi : ℂ) / 4 * Complex.I) + -((Real.pi : ℂ) / 2 * Complex.I) by ring,
      Complex.exp_add, Complex.exp_neg, Complex.exp_pi_div_two_mul_I, inv_I]; ring
  ext i j; fin_cases i <;> fin_cases j
  · simp [h0]
  · simp
  · simp
  · simp [h1]

theorem coe_su2T :
    (su2T : Matrix (Fin 2) (Fin 2) ℂ) =
      Complex.exp (-((Real.pi / 8 : ℝ) * Complex.I)) • gateT := by
  rw [su2T_def, coe_su2Exp3, gateT_def]
  have h0 : Complex.exp (-(Real.pi : ℂ) / 4 / 2 * Complex.I) =
      Complex.exp (-((Real.pi : ℂ) / 8 * Complex.I)) := by congr 1; ring
  have h1 : Complex.exp (-(-(Real.pi : ℂ) / 4 / 2 * Complex.I)) =
      Complex.exp (-((Real.pi : ℂ) / 8 * Complex.I)) *
        Complex.exp ((Real.pi : ℂ) / 4 * Complex.I) := by
    rw [← Complex.exp_add]; congr 1; ring
  ext i j; fin_cases i <;> fin_cases j
  · simp [h0]
  · simp
  · simp
  · simp [h1]

/-! ### 3. Holomorphic `spinRep 1`, basis states, Möbius fixed points, and conjugations -/

/-- Exact Hadamard holomorphic representation `\label{UIRHad}` including the `i / √2` prefactor. -/
theorem spinRep_one_su2H_eval (ψ : SpinSpace 1) {z : ℂ} (hz : z ≠ 1) :
    (spinRep 1 su2H ψ).1.eval z =
      (Complex.I / Real.sqrt 2) * (z - 1) * ψ.1.eval ((z + 1) / (z - 1)) := by
  have hsqrt : (Real.sqrt 2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  have hden : su2Beta su2H * z + star (su2Alpha su2H) = (Complex.I / Real.sqrt 2) * (z - 1) := by
    rw [su2Beta_su2H, su2Alpha_su2H]
    simp only [star_div₀, Complex.star_def, Complex.conj_I, Complex.conj_ofReal]
    ring
  have hden_ne : su2Beta su2H * z + star (su2Alpha su2H) ≠ 0 := by
    rw [hden]; exact mul_ne_zero (div_ne_zero Complex.I_ne_zero hsqrt) (sub_ne_zero.mpr hz)
  have hnum : su2Alpha su2H * z - star (su2Beta su2H) = (Complex.I / Real.sqrt 2) * (z + 1) := by
    rw [su2Alpha_su2H, su2Beta_su2H]
    simp only [star_div₀, Complex.star_def, Complex.conj_I, Complex.conj_ofReal]
    ring
  rw [spinRep_one_eval su2H ψ hden_ne, hden, hnum,
    mul_div_mul_left _ _ (div_ne_zero Complex.I_ne_zero hsqrt)]

theorem spinRep_one_su2X_eval (ψ : SpinSpace 1) {z : ℂ} (hz : z ≠ 0) :
    (spinRep 1 su2X ψ).1.eval z = (Complex.I * z) * ψ.1.eval z⁻¹ := by
  have h : Complex.I * Real.sin (Real.pi / 2) * z + Real.cos (Real.pi / 2) ≠ 0 := by
    simpa using mul_ne_zero Complex.I_ne_zero hz
  rw [su2X_def, spinRep_su2Exp1_eval 1 Real.pi ψ h]
  simp only [Real.sin_pi_div_two, Real.cos_pi_div_two, Complex.ofReal_one, Complex.ofReal_zero,
    mul_one, zero_mul, add_zero, zero_add, pow_one]
  congr 2; field_simp [hz]

theorem spinRep_one_su2Y_eval (ψ : SpinSpace 1) {z : ℂ} (hz : z ≠ 0) :
    (spinRep 1 su2Y ψ).1.eval z = z * ψ.1.eval (-z⁻¹) := by
  have h : (Real.sin (Real.pi / 2) : ℂ) * z + Real.cos (Real.pi / 2) ≠ 0 := by simpa using hz
  rw [su2Y_def, spinRep_su2Exp2_eval 1 Real.pi ψ h]
  simp only [Real.sin_pi_div_two, Real.cos_pi_div_two, Complex.ofReal_one, Complex.ofReal_zero,
    one_mul, add_zero, zero_mul, zero_sub, pow_one]
  congr 2; field_simp [hz]

theorem spinRep_one_su2Z_eval (ψ : SpinSpace 1) (z : ℂ) :
    (spinRep 1 su2Z ψ).1.eval z = -Complex.I * ψ.1.eval (-z) := by
  rw [su2Z_def, spinRep_su2Exp3_eval]
  have h1 : Complex.exp (-(Complex.I * (1 : ℕ) * Real.pi / 2)) = -Complex.I := by
    rw [show -(Complex.I * (1 : ℕ) * Real.pi / 2) = -((Real.pi / 2 : ℂ) * Complex.I) by
      push_cast; ring, Complex.exp_neg, Complex.exp_pi_div_two_mul_I, inv_I]
  rw [h1, show (Complex.I * (Real.pi : ℂ)) = (Real.pi : ℂ) * Complex.I by ring,
    Complex.exp_pi_mul_I]; ring

theorem spinRep_one_su2S_eval (ψ : SpinSpace 1) (z : ℂ) :
    (spinRep 1 su2S ψ).1.eval z =
      Complex.exp ((Real.pi / 4 : ℝ) * Complex.I) * ψ.1.eval (-Complex.I * z) := by
  rw [su2S_def, spinRep_su2Exp3_eval]
  have h1 : -(Complex.I * (1 : ℕ) * ((-Real.pi / 2 : ℝ) : ℂ) / 2) =
      (Real.pi / 4 : ℝ) * Complex.I := by push_cast; ring
  have h2 : Complex.exp (Complex.I * ((-Real.pi / 2 : ℝ) : ℂ)) = -Complex.I := by
    rw [show Complex.I * ((-Real.pi / 2 : ℝ) : ℂ) = -((Real.pi / 2 : ℂ) * Complex.I) by
      push_cast; ring, Complex.exp_neg, Complex.exp_pi_div_two_mul_I, inv_I]
  rw [h1, h2]

theorem spinRep_one_su2Exp3_pi_div_two_eval (ψ : SpinSpace 1) (z : ℂ) :
    (spinRep 1 (su2Exp3 (Real.pi / 2)) ψ).1.eval z =
      Complex.exp (-((Real.pi / 4 : ℝ) * Complex.I)) * ψ.1.eval (Complex.I * z) := by
  rw [spinRep_su2Exp3_eval]
  have h1 : -(Complex.I * (1 : ℕ) * ((Real.pi / 2 : ℝ) : ℂ) / 2) =
      -((Real.pi / 4 : ℝ) * Complex.I) := by push_cast; ring
  have h2 : Complex.exp (Complex.I * ((Real.pi / 2 : ℝ) : ℂ)) = Complex.I := by
    rw [show Complex.I * ((Real.pi / 2 : ℝ) : ℂ) = (Real.pi / 2 : ℂ) * Complex.I by
      push_cast; ring, Complex.exp_pi_div_two_mul_I]
  rw [h1, h2]

theorem spinRep_one_su2T_eval (ψ : SpinSpace 1) (z : ℂ) :
    (spinRep 1 su2T ψ).1.eval z =
      Complex.exp ((Real.pi / 8 : ℝ) * Complex.I) *
        ψ.1.eval (Complex.exp (-((Real.pi / 4 : ℝ) * Complex.I)) * z) := by
  rw [su2T_def, spinRep_su2Exp3_eval]
  congr 2 <;> [push_cast; (congr 2; push_cast)] <;> ring

theorem spinRep_one_su2Exp3_pi_div_four_eval (ψ : SpinSpace 1) (z : ℂ) :
    (spinRep 1 (su2Exp3 (Real.pi / 4)) ψ).1.eval z =
      Complex.exp (-((Real.pi / 8 : ℝ) * Complex.I)) *
        ψ.1.eval (Complex.exp ((Real.pi / 4 : ℝ) * Complex.I) * z) := by
  rw [spinRep_su2Exp3_eval]
  congr 2 <;> [push_cast; (congr 2; push_cast)] <;> ring

/-! #### Möbius actions and fixed points for all 10 gates -/

theorem su2MobiusAction_one (x : OnePoint ℂ) : su2MobiusAction 1 x = x := by
  rw [su2MobiusAction_def, map_one, one_smul]

theorem su2MobiusAction_su2X_coe (z : ℂ) :
    su2MobiusAction su2X (z : OnePoint ℂ) =
      if z = 0 then OnePoint.infty else ((z⁻¹ : ℂ) : OnePoint ℂ) := by
  have ha : (su2X : Matrix (Fin 2) (Fin 2) ℂ) 0 0 = 0 := by rw [coe_su2X, gateX_eq]; simp
  have hb : (su2X : Matrix (Fin 2) (Fin 2) ℂ) 0 1 = Complex.I := by rw [coe_su2X, gateX_eq]; simp
  rw [su2MobiusAction_coe, ha, hb]
  by_cases hz : z = 0 <;> simp [hz, Complex.I_ne_zero]
  field_simp [hz]

theorem su2MobiusAction_su2X_infty :
    su2MobiusAction su2X (OnePoint.infty : OnePoint ℂ) = ((0 : ℂ) : OnePoint ℂ) := by
  have ha : (su2X : Matrix (Fin 2) (Fin 2) ℂ) 0 0 = 0 := by rw [coe_su2X, gateX_eq]; simp
  have hb : (su2X : Matrix (Fin 2) (Fin 2) ℂ) 0 1 = Complex.I := by rw [coe_su2X, gateX_eq]; simp
  rw [su2MobiusAction_infty, ha, hb]; simp

theorem su2MobiusAction_su2X_eq_self_iff (x : OnePoint ℂ) :
    su2MobiusAction su2X x = x ↔
      x = ((1 : ℂ) : OnePoint ℂ) ∨ x = ((-1 : ℂ) : OnePoint ℂ) := by
  induction x using OnePoint.rec with
  | infty => rw [su2MobiusAction_su2X_infty]; simp
  | coe z =>
    rw [su2MobiusAction_su2X_coe]; split_ifs with hz
    · subst hz; simp
    · simp only [OnePoint.coe_eq_coe]
      exact ⟨fun h ↦ sq_eq_one_iff.mp (by linear_combination -z * h + mul_inv_cancel₀ hz),
        by rintro (rfl | rfl) <;> norm_num⟩

theorem su2MobiusAction_su2Y_coe (z : ℂ) :
    su2MobiusAction su2Y (z : OnePoint ℂ) =
      if z = 0 then OnePoint.infty else ((-z⁻¹ : ℂ) : OnePoint ℂ) := by
  have ha : (su2Y : Matrix (Fin 2) (Fin 2) ℂ) 0 0 = 0 := by rw [coe_su2Y, gateY_eq]; simp
  have hb : (su2Y : Matrix (Fin 2) (Fin 2) ℂ) 0 1 = 1 := by rw [coe_su2Y, gateY_eq]; simp
  rw [su2MobiusAction_coe, ha, hb]; simp [div_eq_mul_inv]

theorem su2MobiusAction_su2Y_infty :
    su2MobiusAction su2Y (OnePoint.infty : OnePoint ℂ) = ((0 : ℂ) : OnePoint ℂ) := by
  have ha : (su2Y : Matrix (Fin 2) (Fin 2) ℂ) 0 0 = 0 := by rw [coe_su2Y, gateY_eq]; simp
  have hb : (su2Y : Matrix (Fin 2) (Fin 2) ℂ) 0 1 = 1 := by rw [coe_su2Y, gateY_eq]; simp
  rw [su2MobiusAction_infty, ha, hb]; simp

theorem su2MobiusAction_su2Y_eq_self_iff (x : OnePoint ℂ) :
    su2MobiusAction su2Y x = x ↔
      x = (Complex.I : OnePoint ℂ) ∨ x = ((-Complex.I : ℂ) : OnePoint ℂ) := by
  induction x using OnePoint.rec with
  | infty => rw [su2MobiusAction_su2Y_infty]; simp
  | coe z =>
    rw [su2MobiusAction_su2Y_coe]; split_ifs with hz
    · subst hz; simp [Complex.I_ne_zero.symm]
    · simp only [OnePoint.coe_eq_coe]
      exact ⟨fun h ↦ sq_eq_sq_iff_eq_or_eq_neg.mp
          (by rw [Complex.I_sq]; linear_combination -z * h - mul_inv_cancel₀ hz),
        by rintro (rfl | rfl) <;> simp [inv_I]⟩

theorem su2MobiusAction_su2Z_coe (z : ℂ) :
    su2MobiusAction su2Z (z : OnePoint ℂ) = ((-z : ℂ) : OnePoint ℂ) := by
  have ha : (su2Z : Matrix (Fin 2) (Fin 2) ℂ) 0 0 = Complex.I := by rw [coe_su2Z, gateZ_eq]; simp
  have hb : (su2Z : Matrix (Fin 2) (Fin 2) ℂ) 0 1 = 0 := by rw [coe_su2Z, gateZ_eq]; simp
  rw [su2MobiusAction_coe, ha, hb]
  simp only [map_zero, neg_zero, zero_mul, zero_add, add_zero, Complex.conj_I, neg_eq_zero,
    Complex.I_ne_zero, ↓reduceIte, OnePoint.coe_eq_coe]
  field_simp [Complex.I_ne_zero]

theorem su2MobiusAction_su2Z_infty :
    su2MobiusAction su2Z (OnePoint.infty : OnePoint ℂ) = OnePoint.infty := by
  have hb : (su2Z : Matrix (Fin 2) (Fin 2) ℂ) 0 1 = 0 := by rw [coe_su2Z, gateZ_eq]; simp
  rw [su2MobiusAction_infty, hb]; simp

theorem su2MobiusAction_su2Z_eq_self_iff (x : OnePoint ℂ) :
    su2MobiusAction su2Z x = x ↔ x = ((0 : ℂ) : OnePoint ℂ) ∨ x = OnePoint.infty := by
  induction x using OnePoint.rec with
  | infty => rw [su2MobiusAction_su2Z_infty]; simp
  | coe z =>
    rw [su2MobiusAction_su2Z_coe]; simp only [OnePoint.coe_eq_coe, OnePoint.coe_ne_infty,
      or_false]
    exact ⟨fun h ↦ by linear_combination -h / 2, by rintro rfl; simp⟩

theorem su2MobiusAction_su2H_coe (z : ℂ) :
    su2MobiusAction su2H (z : OnePoint ℂ) =
      if z = 1 then OnePoint.infty else (((z + 1) / (z - 1) : ℂ) : OnePoint ℂ) := by
  have hsqrt : (Real.sqrt 2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  have hc : (Complex.I / Real.sqrt 2 : ℂ) ≠ 0 := div_ne_zero Complex.I_ne_zero hsqrt
  have ha : (su2H : Matrix (Fin 2) (Fin 2) ℂ) 0 0 = Complex.I / Real.sqrt 2 := by
    rw [← su2Alpha_def, su2Alpha_su2H]
  have hb : (su2H : Matrix (Fin 2) (Fin 2) ℂ) 0 1 = Complex.I / Real.sqrt 2 := by
    rw [← su2Beta_def, su2Beta_su2H]
  rw [su2MobiusAction_coe, ha, hb]
  have hden : -conj (Complex.I / Real.sqrt 2) * z + conj (Complex.I / Real.sqrt 2) =
      (Complex.I / Real.sqrt 2) * (z - 1) := by
    simp only [map_div₀, Complex.conj_I, Complex.conj_ofReal]; ring
  have hnum : (Complex.I / Real.sqrt 2) * z + Complex.I / Real.sqrt 2 =
      (Complex.I / Real.sqrt 2) * (z + 1) := by ring
  rw [hden, hnum]
  by_cases hz : z = 1
  · simp [hz]
  · have hdz : (Complex.I / Real.sqrt 2) * (z - 1) ≠ 0 := mul_ne_zero hc (sub_ne_zero.mpr hz)
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hdz), ite_eq_right_iff.mpr (fun h ↦ absurd h hz),
      OnePoint.coe_eq_coe, mul_div_mul_left _ _ hc]

theorem su2MobiusAction_su2H_infty :
    su2MobiusAction su2H (OnePoint.infty : OnePoint ℂ) = ((1 : ℂ) : OnePoint ℂ) := by
  have hsqrt : (Real.sqrt 2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  have hc : (Complex.I / Real.sqrt 2 : ℂ) ≠ 0 := div_ne_zero Complex.I_ne_zero hsqrt
  have ha : (su2H : Matrix (Fin 2) (Fin 2) ℂ) 0 0 = Complex.I / Real.sqrt 2 := by
    rw [← su2Alpha_def, su2Alpha_su2H]
  have hb : (su2H : Matrix (Fin 2) (Fin 2) ℂ) 0 1 = Complex.I / Real.sqrt 2 := by
    rw [← su2Beta_def, su2Beta_su2H]
  rw [su2MobiusAction_infty, ha, hb]
  have hden : -conj (Complex.I / Real.sqrt 2) = Complex.I / Real.sqrt 2 := by
    simp only [map_div₀, Complex.conj_I, Complex.conj_ofReal]; ring
  rw [hden, ite_eq_right_iff.mpr (fun h ↦ absurd h hc), div_self hc]

theorem su2MobiusAction_su2H_zero :
    su2MobiusAction su2H ((0 : ℂ) : OnePoint ℂ) = ((-1 : ℂ) : OnePoint ℂ) := by
  rw [su2MobiusAction_su2H_coe]; norm_num

theorem su2MobiusAction_su2H_eq_self_iff (x : OnePoint ℂ) :
    su2MobiusAction su2H x = x ↔
      x = (((1 + Real.sqrt 2 : ℝ) : ℂ) : OnePoint ℂ) ∨
        x = (((1 - Real.sqrt 2 : ℝ) : ℂ) : OnePoint ℂ) := by
  have hs : (Real.sqrt 2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  have hsq : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by norm_cast; norm_num
  induction x using OnePoint.rec with
  | infty => rw [su2MobiusAction_su2H_infty]; simp
  | coe z =>
    rw [su2MobiusAction_su2H_coe]; split_ifs with hz
    · subst hz; simp only [OnePoint.infty_ne_coe, false_iff, not_or]
      constructor
      · intro h; have h' := congrArg Complex.re (OnePoint.coe_eq_coe.mp h); simp at h'
      · intro h; have h' := congrArg Complex.re (OnePoint.coe_eq_coe.mp h); simp at h'
        linarith [Real.sqrt_pos.mpr (show (0 : ℝ) < 2 by norm_num)]
    · simp only [OnePoint.coe_eq_coe]
      have hsub : z - 1 ≠ 0 := sub_ne_zero.mpr hz
      constructor
      · intro h
        have hmul : z + 1 = z * (z - 1) := (div_eq_iff hsub).mp h
        have hsqz : (z - 1) ^ 2 = (Real.sqrt 2 : ℂ) ^ 2 := by rw [hsq]; linear_combination -hmul
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsqz with h1 | h2
        · left; push_cast; linear_combination h1
        · right; push_cast; linear_combination h2
      · rintro (rfl | rfl) <;> [push_cast; push_cast] <;>
          (field_simp [hs]; ring_nf; rw [hsq]; ring)

private lemma su2MobiusAction_su2Exp3_coe (θ : ℝ) (z : ℂ) :
    su2MobiusAction (su2Exp3 θ) (z : OnePoint ℂ) =
      ((Complex.exp ((θ : ℂ) * Complex.I) * z : ℂ) : OnePoint ℂ) := by
  have ha : (su2Exp3 θ : Matrix (Fin 2) (Fin 2) ℂ) 0 0 =
      Complex.exp ((θ / 2 : ℝ) * Complex.I) := by rw [← su2Alpha_def, su2Alpha_su2Exp3]
  have hb : (su2Exp3 θ : Matrix (Fin 2) (Fin 2) ℂ) 0 1 = 0 := by
    rw [← su2Beta_def, su2Beta_su2Exp3]
  have hc : conj (Complex.exp ((θ / 2 : ℝ) * Complex.I)) =
      Complex.exp (-((θ / 2 : ℝ) * Complex.I)) := by
    rw [← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal]; ring_nf
  rw [su2MobiusAction_coe, ha, hb, hc]
  simp only [map_zero, neg_zero, zero_mul, zero_add, add_zero, Complex.exp_ne_zero, ↓reduceIte,
    OnePoint.coe_eq_coe]
  rw [div_eq_mul_inv, ← Complex.exp_neg, neg_neg, mul_assoc, mul_comm z, ← mul_assoc,
    ← Complex.exp_add]
  congr 2; push_cast; ring

private lemma su2MobiusAction_su2Exp3_infty (θ : ℝ) :
    su2MobiusAction (su2Exp3 θ) (OnePoint.infty : OnePoint ℂ) = OnePoint.infty := by
  have hb : (su2Exp3 θ : Matrix (Fin 2) (Fin 2) ℂ) 0 1 = 0 := by
    rw [← su2Beta_def, su2Beta_su2Exp3]
  rw [su2MobiusAction_infty, hb]; simp

private lemma su2MobiusAction_su2Exp3_eq_self_iff {θ : ℝ}
    (hθ : Complex.exp ((θ : ℂ) * Complex.I) ≠ 1) (x : OnePoint ℂ) :
    su2MobiusAction (su2Exp3 θ) x = x ↔
      x = ((0 : ℂ) : OnePoint ℂ) ∨ x = OnePoint.infty := by
  induction x using OnePoint.rec with
  | infty => rw [su2MobiusAction_su2Exp3_infty]; simp
  | coe z =>
    rw [su2MobiusAction_su2Exp3_coe]
    simp only [OnePoint.coe_eq_coe, OnePoint.coe_ne_infty, or_false]
    exact ⟨fun h ↦ (mul_eq_zero.mp (by linear_combination h :
      (Complex.exp ((θ : ℂ) * Complex.I) - 1) * z = 0)).resolve_left (sub_ne_zero.mpr hθ),
      by rintro rfl; simp⟩

theorem su2MobiusAction_su2S_coe (z : ℂ) :
    su2MobiusAction su2S (z : OnePoint ℂ) = ((-Complex.I * z : ℂ) : OnePoint ℂ) := by
  rw [su2S_def, su2MobiusAction_su2Exp3_coe]
  congr 2; rw [show ((-Real.pi / 2 : ℝ) : ℂ) * Complex.I = -((Real.pi / 2 : ℂ) * Complex.I) by
    push_cast; ring, Complex.exp_neg, Complex.exp_pi_div_two_mul_I, inv_I]

theorem su2MobiusAction_su2S_infty :
    su2MobiusAction su2S (OnePoint.infty : OnePoint ℂ) = OnePoint.infty :=
  su2MobiusAction_su2Exp3_infty (-Real.pi / 2)

theorem su2MobiusAction_su2S_eq_self_iff (x : OnePoint ℂ) :
    su2MobiusAction su2S x = x ↔ x = ((0 : ℂ) : OnePoint ℂ) ∨ x = OnePoint.infty := by
  rw [su2S_def]; refine su2MobiusAction_su2Exp3_eq_self_iff ?_ x
  rw [show ((-Real.pi / 2 : ℝ) : ℂ) * Complex.I = -((Real.pi / 2 : ℂ) * Complex.I) by
    push_cast; ring, Complex.exp_neg, Complex.exp_pi_div_two_mul_I, inv_I]
  intro h; have := congrArg Complex.im h; simp at this

theorem su2MobiusAction_su2Exp3_pi_div_two_coe (z : ℂ) :
    su2MobiusAction (su2Exp3 (Real.pi / 2)) (z : OnePoint ℂ) =
      ((Complex.I * z : ℂ) : OnePoint ℂ) := by
  rw [su2MobiusAction_su2Exp3_coe]
  congr 2; push_cast; exact Complex.exp_pi_div_two_mul_I

theorem su2MobiusAction_su2Exp3_pi_div_two_infty :
    su2MobiusAction (su2Exp3 (Real.pi / 2)) (OnePoint.infty : OnePoint ℂ) = OnePoint.infty :=
  su2MobiusAction_su2Exp3_infty (Real.pi / 2)

theorem su2MobiusAction_su2Exp3_pi_div_two_eq_self_iff (x : OnePoint ℂ) :
    su2MobiusAction (su2Exp3 (Real.pi / 2)) x = x ↔
      x = ((0 : ℂ) : OnePoint ℂ) ∨ x = OnePoint.infty := by
  refine su2MobiusAction_su2Exp3_eq_self_iff ?_ x
  rw [show ((Real.pi / 2 : ℝ) : ℂ) * Complex.I = (Real.pi / 2 : ℂ) * Complex.I by push_cast; ring,
    Complex.exp_pi_div_two_mul_I]
  intro h; have := congrArg Complex.im h; simp at this

private lemma exp_pi_div_four_mul_I_ne_one :
    Complex.exp ((Real.pi / 4 : ℝ) * Complex.I) ≠ 1 := by
  intro h; have hi := congrArg Complex.im h
  rw [show (Real.pi / 4 : ℝ) * Complex.I = ((Real.pi / 4 : ℝ) : ℂ) * Complex.I by rfl,
    Complex.exp_ofReal_mul_I_im, Real.sin_pi_div_four] at hi
  simp at hi

private lemma exp_neg_pi_div_four_mul_I_ne_one :
    Complex.exp (-((Real.pi / 4 : ℝ) * Complex.I)) ≠ 1 := by
  intro h; have hi := congrArg Complex.im h
  rw [show -((Real.pi / 4 : ℝ) * Complex.I) = ((-(Real.pi / 4) : ℝ) : ℂ) * Complex.I by
    push_cast; ring, Complex.exp_ofReal_mul_I_im, Real.sin_neg, Real.sin_pi_div_four] at hi
  simp at hi

theorem su2MobiusAction_su2T_coe (z : ℂ) :
    su2MobiusAction su2T (z : OnePoint ℂ) =
      ((Complex.exp (-((Real.pi / 4 : ℝ) * Complex.I)) * z : ℂ) : OnePoint ℂ) := by
  rw [su2T_def, su2MobiusAction_su2Exp3_coe]; congr 3; push_cast; ring

theorem su2MobiusAction_su2T_infty :
    su2MobiusAction su2T (OnePoint.infty : OnePoint ℂ) = OnePoint.infty :=
  su2MobiusAction_su2Exp3_infty (-Real.pi / 4)

theorem su2MobiusAction_su2T_eq_self_iff (x : OnePoint ℂ) :
    su2MobiusAction su2T x = x ↔ x = ((0 : ℂ) : OnePoint ℂ) ∨ x = OnePoint.infty := by
  rw [su2T_def]; refine su2MobiusAction_su2Exp3_eq_self_iff ?_ x
  rw [show ((-Real.pi / 4 : ℝ) : ℂ) * Complex.I = -((Real.pi / 4 : ℝ) * Complex.I) by
    push_cast; ring]
  exact exp_neg_pi_div_four_mul_I_ne_one

theorem su2MobiusAction_su2Exp3_pi_div_four_coe (z : ℂ) :
    su2MobiusAction (su2Exp3 (Real.pi / 4)) (z : OnePoint ℂ) =
      ((Complex.exp ((Real.pi / 4 : ℝ) * Complex.I) * z : ℂ) : OnePoint ℂ) :=
  su2MobiusAction_su2Exp3_coe (Real.pi / 4) z

theorem su2MobiusAction_su2Exp3_pi_div_four_infty :
    su2MobiusAction (su2Exp3 (Real.pi / 4)) (OnePoint.infty : OnePoint ℂ) = OnePoint.infty :=
  su2MobiusAction_su2Exp3_infty (Real.pi / 4)

theorem su2MobiusAction_su2Exp3_pi_div_four_eq_self_iff (x : OnePoint ℂ) :
    su2MobiusAction (su2Exp3 (Real.pi / 4)) x = x ↔
      x = ((0 : ℂ) : OnePoint ℂ) ∨ x = OnePoint.infty :=
  su2MobiusAction_su2Exp3_eq_self_iff exp_pi_div_four_mul_I_ne_one x

theorem su2MobiusAction_su2Exp1_coe (θ : ℝ) (z : ℂ) :
    su2MobiusAction (su2Exp1 θ) (z : OnePoint ℂ) =
      if Complex.I * Real.sin (θ / 2) * z + Real.cos (θ / 2) = 0 then OnePoint.infty
      else (((Real.cos (θ / 2) * z + Complex.I * Real.sin (θ / 2)) /
        (Complex.I * Real.sin (θ / 2) * z + Real.cos (θ / 2)) : ℂ) : OnePoint ℂ) := by
  have ha : (su2Exp1 θ : Matrix (Fin 2) (Fin 2) ℂ) 0 0 = Real.cos (θ / 2) := by
    rw [← su2Alpha_def, su2Alpha_su2Exp1]
  have hb : (su2Exp1 θ : Matrix (Fin 2) (Fin 2) ℂ) 0 1 = Complex.I * Real.sin (θ / 2) := by
    rw [← su2Beta_def, su2Beta_su2Exp1]
  rw [su2MobiusAction_coe, ha, hb]
  simp only [map_mul, Complex.conj_I, Complex.conj_ofReal, neg_mul, neg_neg]

theorem su2MobiusAction_su2Exp1_infty (θ : ℝ) :
    su2MobiusAction (su2Exp1 θ) (OnePoint.infty : OnePoint ℂ) =
      if Real.sin (θ / 2) = 0 then OnePoint.infty
      else (((Real.cos (θ / 2) / (Complex.I * Real.sin (θ / 2)) : ℂ)) : OnePoint ℂ) := by
  have ha : (su2Exp1 θ : Matrix (Fin 2) (Fin 2) ℂ) 0 0 = Real.cos (θ / 2) := by
    rw [← su2Alpha_def, su2Alpha_su2Exp1]
  have hb : (su2Exp1 θ : Matrix (Fin 2) (Fin 2) ℂ) 0 1 = Complex.I * Real.sin (θ / 2) := by
    rw [← su2Beta_def, su2Beta_su2Exp1]
  rw [su2MobiusAction_infty, ha, hb]
  simp only [map_mul, Complex.conj_I, Complex.conj_ofReal, neg_mul, neg_neg, mul_eq_zero,
    Complex.I_ne_zero, Complex.ofReal_eq_zero, false_or]

private lemma im_I_mul_add (a b : ℝ) : (Complex.I * (a : ℂ) * 1 + (b : ℂ)).im = a := by
  simp [Complex.mul_im]

private lemma im_I_mul_neg_add (a b : ℝ) : (Complex.I * (a : ℂ) * (-1) + (b : ℂ)).im = -a := by
  simp [Complex.mul_im]

private lemma im_neg_mul_I_add (a b : ℝ) : (-(a : ℂ) * Complex.I + (b : ℂ)).im = -a := by
  simp [Complex.mul_im]

private lemma im_neg_mul_neg_I_add (a b : ℝ) :
    (-(a : ℂ) * (-Complex.I) + (b : ℂ)).im = a := by
  simp [Complex.mul_im]

private lemma re_I_mul_add (a b : ℝ) : (Complex.I * (a : ℂ) * 1 + (b : ℂ)).re = b := by
  simp [Complex.mul_re]

private lemma re_neg_mul_neg_I_add (a b : ℝ) :
    (-(a : ℂ) * (-Complex.I) + (b : ℂ)).re = b := by
  simp [Complex.mul_re]

theorem su2MobiusAction_su2Exp1_eq_self_iff {θ : ℝ} (hsin : Real.sin (θ / 2) ≠ 0)
    (x : OnePoint ℂ) :
    su2MobiusAction (su2Exp1 θ) x = x ↔
      x = ((1 : ℂ) : OnePoint ℂ) ∨ x = ((-1 : ℂ) : OnePoint ℂ) := by
  have hI : Complex.I * Real.sin (θ / 2) ≠ 0 :=
    mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hsin)
  induction x using OnePoint.rec with
  | infty =>
    rw [su2MobiusAction_su2Exp1_infty, ite_eq_right_iff.mpr (fun h ↦ absurd h hsin)]; simp
  | coe z =>
    rw [su2MobiusAction_su2Exp1_coe]; split_ifs with hd
    · simp only [OnePoint.infty_ne_coe, false_iff, not_or]
      constructor
      · intro h; rw [OnePoint.coe_eq_coe.mp h] at hd
        have him := congrArg Complex.im hd
        rw [im_I_mul_add, Complex.zero_im] at him; exact hsin him
      · intro h; rw [OnePoint.coe_eq_coe.mp h] at hd
        have him := congrArg Complex.im hd
        rw [im_I_mul_neg_add, Complex.zero_im] at him; exact hsin (neg_eq_zero.mp him)
    · simp only [OnePoint.coe_eq_coe]
      constructor
      · intro h
        have hm := (div_eq_iff hd).mp h
        have hsq : Complex.I * Real.sin (θ / 2) * (z ^ 2 - 1) = 0 := by linear_combination -hm
        exact sq_eq_one_iff.mp (sub_eq_zero.mp ((mul_eq_zero.mp hsq).resolve_left hI))
      · rintro (rfl | rfl) <;> (rw [div_eq_iff hd]; ring)

theorem su2MobiusAction_su2Exp2_coe (θ : ℝ) (z : ℂ) :
    su2MobiusAction (su2Exp2 θ) (z : OnePoint ℂ) =
      if -(Real.sin (θ / 2) : ℂ) * z + Real.cos (θ / 2) = 0 then OnePoint.infty
      else (((Real.cos (θ / 2) * z + Real.sin (θ / 2)) /
        (-(Real.sin (θ / 2) : ℂ) * z + Real.cos (θ / 2)) : ℂ) : OnePoint ℂ) := by
  have ha : (su2Exp2 θ : Matrix (Fin 2) (Fin 2) ℂ) 0 0 = Real.cos (θ / 2) := by
    rw [← su2Alpha_def, su2Alpha_su2Exp2]
  have hb : (su2Exp2 θ : Matrix (Fin 2) (Fin 2) ℂ) 0 1 = Real.sin (θ / 2) := by
    rw [← su2Beta_def, su2Beta_su2Exp2]
  rw [su2MobiusAction_coe, ha, hb]
  simp only [Complex.conj_ofReal]

theorem su2MobiusAction_su2Exp2_infty (θ : ℝ) :
    su2MobiusAction (su2Exp2 θ) (OnePoint.infty : OnePoint ℂ) =
      if Real.sin (θ / 2) = 0 then OnePoint.infty
      else (((-(Real.cos (θ / 2) / Real.sin (θ / 2)) : ℝ) : ℂ) : OnePoint ℂ) := by
  have ha : (su2Exp2 θ : Matrix (Fin 2) (Fin 2) ℂ) 0 0 = Real.cos (θ / 2) := by
    rw [← su2Alpha_def, su2Alpha_su2Exp2]
  have hb : (su2Exp2 θ : Matrix (Fin 2) (Fin 2) ℂ) 0 1 = Real.sin (θ / 2) := by
    rw [← su2Beta_def, su2Beta_su2Exp2]
  rw [su2MobiusAction_infty, ha, hb]
  simp only [Complex.conj_ofReal, neg_eq_zero, Complex.ofReal_eq_zero]
  split_ifs with hs <;> [rfl; (congr 1; push_cast; ring)]

theorem su2MobiusAction_su2Exp2_eq_self_iff {θ : ℝ} (hsin : Real.sin (θ / 2) ≠ 0)
    (x : OnePoint ℂ) :
    su2MobiusAction (su2Exp2 θ) x = x ↔
      x = (Complex.I : OnePoint ℂ) ∨ x = ((-Complex.I : ℂ) : OnePoint ℂ) := by
  have hsinC : (Real.sin (θ / 2) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsin
  induction x using OnePoint.rec with
  | infty =>
    rw [su2MobiusAction_su2Exp2_infty, ite_eq_right_iff.mpr (fun h ↦ absurd h hsin)]; simp
  | coe z =>
    rw [su2MobiusAction_su2Exp2_coe]; split_ifs with hd
    · simp only [OnePoint.infty_ne_coe, false_iff, not_or]
      constructor
      · intro h; rw [OnePoint.coe_eq_coe.mp h] at hd
        have him := congrArg Complex.im hd
        rw [im_neg_mul_I_add, Complex.zero_im] at him; exact hsin (neg_eq_zero.mp him)
      · intro h; rw [OnePoint.coe_eq_coe.mp h] at hd
        have him := congrArg Complex.im hd
        rw [im_neg_mul_neg_I_add, Complex.zero_im] at him; exact hsin him
    · simp only [OnePoint.coe_eq_coe]
      constructor
      · intro h
        have hm := (div_eq_iff hd).mp h
        have hsq : -(Real.sin (θ / 2) : ℂ) * (z ^ 2 + 1) = 0 := by linear_combination -hm
        have h1 : z ^ 2 = -1 := by
          linear_combination (mul_eq_zero.mp hsq).resolve_left (neg_ne_zero.mpr hsinC)
        exact sq_eq_sq_iff_eq_or_eq_neg.mp (by rw [h1, Complex.I_sq])
      · rintro (rfl | rfl)
        · rw [div_eq_iff hd]; linear_combination (Real.sin (θ / 2) : ℂ) * Complex.I_sq
        · rw [div_eq_iff hd]; linear_combination (Real.sin (θ / 2) : ℂ) * Complex.I_sq

theorem su2MobiusAction_gateRX_eq_self_iff {θ : ℝ} (hsin : Real.sin (θ / 2) ≠ 0)
    (x : OnePoint ℂ) :
    su2MobiusAction (su2Exp1 (-θ)) x = x ↔
      x = ((1 : ℂ) : OnePoint ℂ) ∨ x = ((-1 : ℂ) : OnePoint ℂ) :=
  su2MobiusAction_su2Exp1_eq_self_iff (by rw [neg_div, Real.sin_neg]; exact neg_ne_zero.mpr hsin) x

theorem su2MobiusAction_gateRY_eq_self_iff {θ : ℝ} (hsin : Real.sin (θ / 2) ≠ 0)
    (x : OnePoint ℂ) :
    su2MobiusAction (su2Exp2 (-θ)) x = x ↔
      x = (Complex.I : OnePoint ℂ) ∨ x = ((-Complex.I : ℂ) : OnePoint ℂ) :=
  su2MobiusAction_su2Exp2_eq_self_iff (by rw [neg_div, Real.sin_neg]; exact neg_ne_zero.mpr hsin) x

theorem su2MobiusAction_gateRZ_coe (θ : ℝ) (z : ℂ) :
    su2MobiusAction (su2Exp3 (-θ)) (z : OnePoint ℂ) =
      ((Complex.exp (-((θ : ℂ) * Complex.I)) * z : ℂ) : OnePoint ℂ) := by
  rw [su2MobiusAction_su2Exp3_coe]; congr 3; push_cast; ring

theorem su2MobiusAction_gateRZ_eq_self_iff {θ : ℝ}
    (hθ : Complex.exp (-((θ : ℂ) * Complex.I)) ≠ 1) (x : OnePoint ℂ) :
    su2MobiusAction (su2Exp3 (-θ)) x = x ↔
      x = ((0 : ℂ) : OnePoint ℂ) ∨ x = OnePoint.infty :=
  su2MobiusAction_su2Exp3_eq_self_iff (by push_cast; simpa [neg_mul] using hθ) x

/-! #### Gate eigenvector identities for all 10 gates -/

theorem gate_eigenvectors_pauli_clifford :
    (∀ v : Fin 2 → ℂ, gateI *ᵥ v = (1 : ℂ) • v) ∧
    (gateX *ᵥ ![1, 1] = (1 : ℂ) • ![1, 1] ∧ gateX *ᵥ ![1, -1] = (-1 : ℂ) • ![1, -1]) ∧
    (gateY *ᵥ ![1, Complex.I] = (1 : ℂ) • ![1, Complex.I] ∧
      gateY *ᵥ ![1, -Complex.I] = (-1 : ℂ) • ![1, -Complex.I]) ∧
    (gateZ *ᵥ ![1, 0] = (1 : ℂ) • ![1, 0] ∧ gateZ *ᵥ ![0, 1] = (-1 : ℂ) • ![0, 1]) ∧
    (gateH *ᵥ ![((1 + Real.sqrt 2 : ℝ) : ℂ), 1] =
        (1 : ℂ) • ![((1 + Real.sqrt 2 : ℝ) : ℂ), 1] ∧
      gateH *ᵥ ![((1 - Real.sqrt 2 : ℝ) : ℂ), 1] =
        (-1 : ℂ) • ![((1 - Real.sqrt 2 : ℝ) : ℂ), 1]) ∧
    (gateS *ᵥ ![1, 0] = (1 : ℂ) • ![1, 0] ∧ gateS *ᵥ ![0, 1] = Complex.I • ![0, 1]) ∧
    (gateT *ᵥ ![1, 0] = (1 : ℂ) • ![1, 0] ∧
      gateT *ᵥ ![0, 1] = Complex.exp ((Real.pi / 4 : ℝ) * Complex.I) • ![0, 1]) := by
  have hs : (Real.sqrt 2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  have hsq : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by norm_cast; norm_num
  refine ⟨fun v ↦ by rw [gateI_def, one_mulVec, one_smul], ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩,
    ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · ext i; fin_cases i <;> simp [gateX_eq]
  · ext i; fin_cases i <;> simp [gateX_eq]
  · ext i; fin_cases i <;> simp [gateY_eq]
  · ext i; fin_cases i <;> simp [gateY_eq]
  · ext i; fin_cases i <;> simp [gateZ_eq]
  · ext i; fin_cases i <;> simp [gateZ_eq]
  · ext i; fin_cases i
    · simp [gateH_eq]; field_simp [hs]; ring_nf; rw [hsq]; ring
    · simp [gateH_eq]; field_simp [hs]; ring
  · ext i; fin_cases i
    · simp [gateH_eq]; field_simp [hs]; ring_nf; rw [hsq]; ring
    · simp [gateH_eq]; field_simp [hs]; ring
  · ext i; fin_cases i <;> simp [gateS_def]
  · ext i; fin_cases i <;> simp [gateS_def]
  · ext i; fin_cases i <;> simp [gateT_def]
  · ext i; fin_cases i <;> simp [gateT_def]

theorem gate_eigenvectors_rotations (θ : ℝ) :
    (gateRX θ *ᵥ ![1, 1] = Complex.exp (-((θ / 2 : ℝ) * Complex.I)) • ![1, 1] ∧
      gateRX θ *ᵥ ![1, -1] = Complex.exp ((θ / 2 : ℝ) * Complex.I) • ![1, -1]) ∧
    (gateRY θ *ᵥ ![1, Complex.I] = Complex.exp (-((θ / 2 : ℝ) * Complex.I)) • ![1, Complex.I] ∧
      gateRY θ *ᵥ ![1, -Complex.I] = Complex.exp ((θ / 2 : ℝ) * Complex.I) • ![1, -Complex.I]) ∧
    (gateRZ θ *ᵥ ![1, 0] = Complex.exp (-((θ / 2 : ℝ) * Complex.I)) • ![1, 0] ∧
      gateRZ θ *ᵥ ![0, 1] = Complex.exp ((θ / 2 : ℝ) * Complex.I) • ![0, 1]) := by
  have hp : Complex.exp ((θ / 2 : ℝ) * Complex.I) =
      (Real.cos (θ / 2) : ℂ) + (Real.sin (θ / 2) : ℂ) * Complex.I := by
    simpa using Complex.exp_mul_I (θ / 2)
  have hm : Complex.exp (-((θ / 2 : ℝ) * Complex.I)) =
      (Real.cos (θ / 2) : ℂ) - (Real.sin (θ / 2) : ℂ) * Complex.I := by
    rw [show -((θ / 2 : ℝ) * Complex.I) = ((-(θ / 2) : ℝ) : ℂ) * Complex.I by push_cast; ring]
    simpa [Real.cos_neg, Real.sin_neg, sub_eq_add_neg] using Complex.exp_mul_I (-(θ / 2))
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · ext i; fin_cases i <;> (dsimp; simp only [gateRX_eq, Matrix.mulVec_fin_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue]; rw [hm]; ring)
  · ext i; fin_cases i <;> (dsimp; simp only [gateRX_eq, Matrix.mulVec_fin_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue]; rw [hp]; ring)
  · ext i; fin_cases i <;> (dsimp; simp only [gateRY_eq, Matrix.mulVec_fin_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue]; rw [hm])
    · ring
    · linear_combination (Real.sin (θ / 2) : ℂ) * Complex.I_sq
  · ext i; fin_cases i <;> (dsimp; simp only [gateRY_eq, Matrix.mulVec_fin_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue]; rw [hp])
    · ring
    · linear_combination (Real.sin (θ / 2) : ℂ) * Complex.I_sq
  · ext i; fin_cases i <;> simp [gateRZ_eq]
  · ext i; fin_cases i <;> simp [gateRZ_eq]

/-! #### `hopfToOnePoint` basis actions and eigenvector correspondences for all 10 gates -/

private lemma unitPairC2_ne_zero (a b : ℂ) (hab : a ≠ 0 ∨ b ≠ 0) :
    (!₂[a, b] : EuclideanSpace ℂ (Fin 2)) ≠ 0 := by
  intro h
  rcases hab with ha | hb
  · exact ha (congrArg (fun u : EuclideanSpace ℂ (Fin 2) ↦ u 0) h)
  · exact hb (congrArg (fun u : EuclideanSpace ℂ (Fin 2) ↦ u 1) h)

/-- Normalized unit state in `S(ℂ²) ⊂ EuclideanSpace ℂ (Fin 2)` for `(a, b) ≠ (0, 0)`. -/
def unitStateC2 (a b : ℂ) (hab : a ≠ 0 ∨ b ≠ 0) : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 :=
  ⟨NormedSpace.normalize !₂[a, b],
    mem_sphere_zero_iff_norm.mpr (NormedSpace.norm_normalize (unitPairC2_ne_zero a b hab))⟩

theorem unitStateC2_def (a b : ℂ) (hab : a ≠ 0 ∨ b ≠ 0) :
    (unitStateC2 a b hab : EuclideanSpace ℂ (Fin 2)) = NormedSpace.normalize !₂[a, b] := by rfl

/-- Normalized Hadamard `+1`-eigenstate `|ψ₊⟩ = (4 + 2√2)^{-1/2} [1 + √2, 1]ᵀ`
(`main.tex:518`). -/
def hadamardEigenstatePlus : EuclideanSpace ℂ (Fin 2) :=
  (((Real.sqrt (4 + 2 * Real.sqrt 2))⁻¹ : ℝ) : ℂ) • !₂[((1 + Real.sqrt 2 : ℝ) : ℂ), 1]

/-- Definitional formula for `hadamardEigenstatePlus`. -/
theorem hadamardEigenstatePlus_def :
    hadamardEigenstatePlus =
      (((Real.sqrt (4 + 2 * Real.sqrt 2))⁻¹ : ℝ) : ℂ) •
        !₂[((1 + Real.sqrt 2 : ℝ) : ℂ), 1] := by rfl

/-- Normalized Hadamard `-1`-eigenstate `|ψ₋⟩ = (4 - 2√2)^{-1/2} [1 - √2, 1]ᵀ`
(`main.tex:519`). -/
def hadamardEigenstateMinus : EuclideanSpace ℂ (Fin 2) :=
  (((Real.sqrt (4 - 2 * Real.sqrt 2))⁻¹ : ℝ) : ℂ) • !₂[((1 - Real.sqrt 2 : ℝ) : ℂ), 1]

/-- Definitional formula for `hadamardEigenstateMinus`. -/
theorem hadamardEigenstateMinus_def :
    hadamardEigenstateMinus =
      (((Real.sqrt (4 - 2 * Real.sqrt 2))⁻¹ : ℝ) : ℂ) •
        !₂[((1 - Real.sqrt 2 : ℝ) : ℂ), 1] := by rfl

/-- Normalization (`‖|ψ_±⟩‖ = 1`), explicit eigenvector property `H |ψ_±⟩ = ± |ψ_±⟩`, and
unit-sphere correspondence with `unitStateC2 (1 ± √2) 1` (`main.tex:516-520`). -/
theorem gateH_normalized_eigenstates :
    ‖hadamardEigenstatePlus‖ = 1 ∧
      ‖hadamardEigenstateMinus‖ = 1 ∧
      gateH *ᵥ hadamardEigenstatePlus.ofLp = (1 : ℂ) • hadamardEigenstatePlus.ofLp ∧
      gateH *ᵥ hadamardEigenstateMinus.ofLp = (-1 : ℂ) • hadamardEigenstateMinus.ofLp ∧
      (⟨hadamardEigenstatePlus, mem_sphere_zero_iff_norm.mpr (by
        have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
        have hpos : 0 < 4 + 2 * Real.sqrt 2 := by positivity
        rw [hadamardEigenstatePlus_def, norm_smul, Complex.norm_real,
          Real.norm_of_nonneg (by positivity)]
        have hn : ‖(!₂[((1 + Real.sqrt 2 : ℝ) : ℂ), 1] : EuclideanSpace ℂ (Fin 2))‖ =
            Real.sqrt (4 + 2 * Real.sqrt 2) := by
          rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Complex.norm_real, Real.norm_eq_abs,
            sq_abs, norm_one, one_pow]
          congr 1; linarith
        rw [hn, inv_mul_cancel₀ (Real.sqrt_pos.mpr hpos).ne'])⟩ :
          sphere (0 : EuclideanSpace ℂ (Fin 2)) 1) =
        unitStateC2 ((1 + Real.sqrt 2 : ℝ) : ℂ) 1 (Or.inr one_ne_zero) ∧
      (⟨hadamardEigenstateMinus, mem_sphere_zero_iff_norm.mpr (by
        have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
        have hlt : Real.sqrt 2 < 2 := by nlinarith [Real.sqrt_nonneg 2]
        have hpos : 0 < 4 - 2 * Real.sqrt 2 := by linarith
        rw [hadamardEigenstateMinus_def, norm_smul, Complex.norm_real,
          Real.norm_of_nonneg (by positivity)]
        have hn : ‖(!₂[((1 - Real.sqrt 2 : ℝ) : ℂ), 1] : EuclideanSpace ℂ (Fin 2))‖ =
            Real.sqrt (4 - 2 * Real.sqrt 2) := by
          rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Complex.norm_real, Real.norm_eq_abs,
            sq_abs, norm_one, one_pow]
          congr 1; linarith
        rw [hn, inv_mul_cancel₀ (Real.sqrt_pos.mpr hpos).ne'])⟩ :
          sphere (0 : EuclideanSpace ℂ (Fin 2)) 1) =
        unitStateC2 ((1 - Real.sqrt 2 : ℝ) : ℂ) 1 (Or.inr one_ne_zero) := by
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hlt : Real.sqrt 2 < 2 := by nlinarith [Real.sqrt_nonneg 2]
  have hp_pos : 0 < 4 + 2 * Real.sqrt 2 := by positivity
  have hm_pos : 0 < 4 - 2 * Real.sqrt 2 := by linarith
  have hnp : ‖(!₂[((1 + Real.sqrt 2 : ℝ) : ℂ), 1] : EuclideanSpace ℂ (Fin 2))‖ =
      Real.sqrt (4 + 2 * Real.sqrt 2) := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Complex.norm_real, Real.norm_eq_abs,
      sq_abs, norm_one, one_pow]
    congr 1; linarith
  have hnm : ‖(!₂[((1 - Real.sqrt 2 : ℝ) : ℂ), 1] : EuclideanSpace ℂ (Fin 2))‖ =
      Real.sqrt (4 - 2 * Real.sqrt 2) := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Complex.norm_real, Real.norm_eq_abs,
      sq_abs, norm_one, one_pow]
    congr 1; linarith
  have hp1 : ‖hadamardEigenstatePlus‖ = 1 := by
    rw [hadamardEigenstatePlus_def, norm_smul, Complex.norm_real,
      Real.norm_of_nonneg (by positivity), hnp, inv_mul_cancel₀ (Real.sqrt_pos.mpr hp_pos).ne']
  have hm1 : ‖hadamardEigenstateMinus‖ = 1 := by
    rw [hadamardEigenstateMinus_def, norm_smul, Complex.norm_real,
      Real.norm_of_nonneg (by positivity), hnm, inv_mul_cancel₀ (Real.sqrt_pos.mpr hm_pos).ne']
  refine ⟨hp1, hm1, ?_, ?_, ?_, ?_⟩
  · change gateH *ᵥ ((((Real.sqrt (4 + 2 * Real.sqrt 2))⁻¹ : ℝ) : ℂ) •
        ![((1 + Real.sqrt 2 : ℝ) : ℂ), 1]) = _
    rw [Matrix.mulVec_smul, gate_eigenvectors_pauli_clifford.2.2.2.2.1.1, smul_comm]; rfl
  · change gateH *ᵥ ((((Real.sqrt (4 - 2 * Real.sqrt 2))⁻¹ : ℝ) : ℂ) •
        ![((1 - Real.sqrt 2 : ℝ) : ℂ), 1]) = _
    rw [Matrix.mulVec_smul, gate_eigenvectors_pauli_clifford.2.2.2.2.1.2, smul_comm]; rfl
  · apply Subtype.ext
    dsimp only
    rw [unitStateC2_def, NormedSpace.normalize, hnp, hadamardEigenstatePlus_def]
    ext i; simp
  · apply Subtype.ext
    dsimp only
    rw [unitStateC2_def, NormedSpace.normalize, hnm, hadamardEigenstateMinus_def]
    ext i; simp

@[simp] theorem hopfToOnePoint_unitStateC2_of_ne_zero {a b : ℂ} (hab : a ≠ 0 ∨ b ≠ 0)
    (hb : b ≠ 0) :
    hopfToOnePoint (unitStateC2 a b hab) = ((a / b : ℂ) : OnePoint ℂ) := by
  have hn : ‖(!₂[a, b] : EuclideanSpace ℂ (Fin 2))‖ ≠ 0 :=
    norm_ne_zero_iff.mpr (unitPairC2_ne_zero a b hab)
  have hc : ((‖(!₂[a, b] : EuclideanSpace ℂ (Fin 2))‖⁻¹ : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (inv_ne_zero hn)
  have h0 : (unitStateC2 a b hab).1 0 =
      ((‖(!₂[a, b] : EuclideanSpace ℂ (Fin 2))‖⁻¹ : ℝ) : ℂ) * a := by
    simp [unitStateC2_def, NormedSpace.normalize, Complex.real_smul]
  have h1_eq : (unitStateC2 a b hab).1 1 =
      ((‖(!₂[a, b] : EuclideanSpace ℂ (Fin 2))‖⁻¹ : ℝ) : ℂ) * b := by
    simp [unitStateC2_def, NormedSpace.normalize, Complex.real_smul]
  have h1 : (unitStateC2 a b hab).1 1 ≠ 0 := by
    rw [h1_eq]; exact mul_ne_zero hc hb
  rw [hopfToOnePoint_of_ne_zero h1, h0, h1_eq]
  congr 1; exact mul_div_mul_left a b hc

@[simp] theorem hopfToOnePoint_unitStateC2_of_eq_zero {a b : ℂ} (hab : a ≠ 0 ∨ b ≠ 0)
    (hb : b = 0) :
    hopfToOnePoint (unitStateC2 a b hab) = OnePoint.infty := by
  have h1 : (unitStateC2 a b hab).1 1 = 0 := by
    simp [unitStateC2_def, NormedSpace.normalize, hb]
  exact hopfToOnePoint_of_eq_zero h1

/-- Computational basis & Hadamard-basis correspondences under `hopfToOnePoint`
(`main.tex:503-507`): `|0⟩ ↔ ∞`, `|1⟩ ↔ 0`, `|+⟩ ↔ 1`, `|-⟩ ↔ -1`, and `su2H` carries
`|0⟩` to `|+⟩` and `|1⟩` to `|-⟩`. -/
theorem hopfToOnePoint_basis_hadamard :
    hopfToOnePoint (unitStateC2 1 0 (Or.inl one_ne_zero)) = OnePoint.infty ∧
      hopfToOnePoint (unitStateC2 0 1 (Or.inr one_ne_zero)) = ((0 : ℂ) : OnePoint ℂ) ∧
      hopfToOnePoint (unitStateC2 1 1 (Or.inl one_ne_zero)) = ((1 : ℂ) : OnePoint ℂ) ∧
      hopfToOnePoint (unitStateC2 1 (-1) (Or.inl one_ne_zero)) = ((-1 : ℂ) : OnePoint ℂ) ∧
      hopfToOnePoint (su2MulVecSphere su2H (unitStateC2 1 0 (Or.inl one_ne_zero))) =
        ((1 : ℂ) : OnePoint ℂ) ∧
      hopfToOnePoint (su2MulVecSphere su2H (unitStateC2 0 1 (Or.inr one_ne_zero))) =
        ((-1 : ℂ) : OnePoint ℂ) := by
  have h0 : hopfToOnePoint (unitStateC2 1 0 (Or.inl one_ne_zero)) = OnePoint.infty :=
    hopfToOnePoint_unitStateC2_of_eq_zero _ rfl
  have h1 : hopfToOnePoint (unitStateC2 0 1 (Or.inr one_ne_zero)) = ((0 : ℂ) : OnePoint ℂ) := by
    rw [hopfToOnePoint_unitStateC2_of_ne_zero _ one_ne_zero, zero_div]
  have hp : hopfToOnePoint (unitStateC2 1 1 (Or.inl one_ne_zero)) = ((1 : ℂ) : OnePoint ℂ) := by
    rw [hopfToOnePoint_unitStateC2_of_ne_zero _ one_ne_zero, div_one]
  have hm : hopfToOnePoint (unitStateC2 1 (-1) (Or.inl one_ne_zero)) =
      ((-1 : ℂ) : OnePoint ℂ) := by
    rw [hopfToOnePoint_unitStateC2_of_ne_zero _ (neg_ne_zero.mpr one_ne_zero), div_neg, div_one]
  have hH0 : hopfToOnePoint (su2MulVecSphere su2H (unitStateC2 1 0 (Or.inl one_ne_zero))) =
      ((1 : ℂ) : OnePoint ℂ) := by
    have hL := hopfLineProj_hopfLineLift su2H
      (hopfLineMk (unitStateC2 1 0 (Or.inl one_ne_zero)) 1)
    rw [hopfLineLift_mk, hopfLineProj_mk, hopfLineProj_mk, h0, su2MobiusAction_su2H_infty] at hL
    exact hL
  have hH1 : hopfToOnePoint (su2MulVecSphere su2H (unitStateC2 0 1 (Or.inr one_ne_zero))) =
      ((-1 : ℂ) : OnePoint ℂ) := by
    have hL := hopfLineProj_hopfLineLift su2H
      (hopfLineMk (unitStateC2 0 1 (Or.inr one_ne_zero)) 1)
    rw [hopfLineLift_mk, hopfLineProj_mk, hopfLineProj_mk, h1, su2MobiusAction_su2H_zero] at hL
    exact hL
  exact ⟨h0, h1, hp, hm, hH0, hH1⟩

/-- `hopfToOnePoint` eigenvector correspondences for all 10 Table `\label{REPTAB}` gates:
normalized eigenvectors map to the corresponding Möbius fixed points on `OnePoint ℂ`. -/
theorem hopfToOnePoint_gate_eigenvectors (θ : ℝ) :
    (∀ w : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1,
      su2MobiusAction 1 (hopfToOnePoint w) = hopfToOnePoint w) ∧
    (hopfToOnePoint (unitStateC2 1 1 (Or.inl one_ne_zero)) = ((1 : ℂ) : OnePoint ℂ) ∧
      hopfToOnePoint (unitStateC2 1 (-1) (Or.inl one_ne_zero)) = ((-1 : ℂ) : OnePoint ℂ) ∧
      su2MobiusAction su2X (hopfToOnePoint (unitStateC2 1 1 (Or.inl one_ne_zero))) =
        hopfToOnePoint (unitStateC2 1 1 (Or.inl one_ne_zero)) ∧
      su2MobiusAction (su2Exp1 (-θ)) (hopfToOnePoint (unitStateC2 1 1 (Or.inl one_ne_zero))) =
        hopfToOnePoint (unitStateC2 1 1 (Or.inl one_ne_zero))) ∧
    (hopfToOnePoint (unitStateC2 1 Complex.I (Or.inl one_ne_zero)) =
        ((-Complex.I : ℂ) : OnePoint ℂ) ∧
      hopfToOnePoint (unitStateC2 1 (-Complex.I) (Or.inl one_ne_zero)) =
        ((Complex.I : ℂ) : OnePoint ℂ) ∧
      su2MobiusAction su2Y (hopfToOnePoint (unitStateC2 1 Complex.I (Or.inl one_ne_zero))) =
        hopfToOnePoint (unitStateC2 1 Complex.I (Or.inl one_ne_zero)) ∧
      su2MobiusAction (su2Exp2 (-θ))
          (hopfToOnePoint (unitStateC2 1 Complex.I (Or.inl one_ne_zero))) =
        hopfToOnePoint (unitStateC2 1 Complex.I (Or.inl one_ne_zero))) ∧
    (hopfToOnePoint (unitStateC2 1 0 (Or.inl one_ne_zero)) = OnePoint.infty ∧
      hopfToOnePoint (unitStateC2 0 1 (Or.inr one_ne_zero)) = ((0 : ℂ) : OnePoint ℂ) ∧
      su2MobiusAction su2Z (hopfToOnePoint (unitStateC2 1 0 (Or.inl one_ne_zero))) =
        hopfToOnePoint (unitStateC2 1 0 (Or.inl one_ne_zero)) ∧
      su2MobiusAction su2S (hopfToOnePoint (unitStateC2 1 0 (Or.inl one_ne_zero))) =
        hopfToOnePoint (unitStateC2 1 0 (Or.inl one_ne_zero)) ∧
      su2MobiusAction su2T (hopfToOnePoint (unitStateC2 1 0 (Or.inl one_ne_zero))) =
        hopfToOnePoint (unitStateC2 1 0 (Or.inl one_ne_zero)) ∧
      su2MobiusAction (su2Exp3 (-θ)) (hopfToOnePoint (unitStateC2 1 0 (Or.inl one_ne_zero))) =
        hopfToOnePoint (unitStateC2 1 0 (Or.inl one_ne_zero))) ∧
    (hopfToOnePoint (unitStateC2 ((1 + Real.sqrt 2 : ℝ) : ℂ) 1 (Or.inr one_ne_zero)) =
        (((1 + Real.sqrt 2 : ℝ) : ℂ) : OnePoint ℂ) ∧
      hopfToOnePoint (unitStateC2 ((1 - Real.sqrt 2 : ℝ) : ℂ) 1 (Or.inr one_ne_zero)) =
        (((1 - Real.sqrt 2 : ℝ) : ℂ) : OnePoint ℂ) ∧
      su2MobiusAction su2H
          (hopfToOnePoint (unitStateC2 ((1 + Real.sqrt 2 : ℝ) : ℂ) 1 (Or.inr one_ne_zero))) =
        hopfToOnePoint (unitStateC2 ((1 + Real.sqrt 2 : ℝ) : ℂ) 1 (Or.inr one_ne_zero)) ∧
      su2MobiusAction su2H
          (hopfToOnePoint (unitStateC2 ((1 - Real.sqrt 2 : ℝ) : ℂ) 1 (Or.inr one_ne_zero))) =
        hopfToOnePoint (unitStateC2 ((1 - Real.sqrt 2 : ℝ) : ℂ) 1 (Or.inr one_ne_zero))) := by
  have hp : hopfToOnePoint (unitStateC2 1 1 (Or.inl one_ne_zero)) = ((1 : ℂ) : OnePoint ℂ) :=
    hopfToOnePoint_basis_hadamard.2.2.1
  have hm : hopfToOnePoint (unitStateC2 1 (-1) (Or.inl one_ne_zero)) =
      ((-1 : ℂ) : OnePoint ℂ) := hopfToOnePoint_basis_hadamard.2.2.2.1
  have hy1 : hopfToOnePoint (unitStateC2 1 Complex.I (Or.inl one_ne_zero)) =
      ((-Complex.I : ℂ) : OnePoint ℂ) := by
    rw [hopfToOnePoint_unitStateC2_of_ne_zero _ Complex.I_ne_zero, one_div, inv_I]
  have hy2 : hopfToOnePoint (unitStateC2 1 (-Complex.I) (Or.inl one_ne_zero)) =
      ((Complex.I : ℂ) : OnePoint ℂ) := by
    rw [hopfToOnePoint_unitStateC2_of_ne_zero _ (neg_ne_zero.mpr Complex.I_ne_zero), div_neg,
      one_div, inv_I, neg_neg]
  have hz0 : hopfToOnePoint (unitStateC2 1 0 (Or.inl one_ne_zero)) = OnePoint.infty :=
    hopfToOnePoint_basis_hadamard.1
  have hz1 : hopfToOnePoint (unitStateC2 0 1 (Or.inr one_ne_zero)) = ((0 : ℂ) : OnePoint ℂ) :=
    hopfToOnePoint_basis_hadamard.2.1
  have hh1 : hopfToOnePoint (unitStateC2 ((1 + Real.sqrt 2 : ℝ) : ℂ) 1 (Or.inr one_ne_zero)) =
      (((1 + Real.sqrt 2 : ℝ) : ℂ) : OnePoint ℂ) := by
    rw [hopfToOnePoint_unitStateC2_of_ne_zero _ one_ne_zero, div_one]
  have hh2 : hopfToOnePoint (unitStateC2 ((1 - Real.sqrt 2 : ℝ) : ℂ) 1 (Or.inr one_ne_zero)) =
      (((1 - Real.sqrt 2 : ℝ) : ℂ) : OnePoint ℂ) := by
    rw [hopfToOnePoint_unitStateC2_of_ne_zero _ one_ne_zero, div_one]
  refine ⟨fun w ↦ su2MobiusAction_one _, ⟨hp, hm, ?_, ?_⟩, ⟨hy1, hy2, ?_, ?_⟩,
    ⟨hz0, hz1, ?_, ?_, ?_, ?_⟩, ⟨hh1, hh2, ?_, ?_⟩⟩
  · rw [hp]; exact (su2MobiusAction_su2X_eq_self_iff _).mpr (Or.inl rfl)
  · rw [hp, su2MobiusAction_su2Exp1_coe]; split_ifs with h
    · exfalso
      have hre : Real.cos (-θ / 2) = 0 := by
        have := congrArg Complex.re h; rwa [re_I_mul_add, Complex.zero_re] at this
      have him : Real.sin (-θ / 2) = 0 := by
        have := congrArg Complex.im h; rwa [im_I_mul_add, Complex.zero_im] at this
      have hsq : Real.sin (-θ / 2) ^ 2 + Real.cos (-θ / 2) ^ 2 = 1 :=
        Real.sin_sq_add_cos_sq (-θ / 2)
      rw [hre, him] at hsq; norm_num at hsq
    · congr 1
      have hnum : (Real.cos (-θ / 2) : ℂ) * 1 + Complex.I * Real.sin (-θ / 2) =
          Complex.I * Real.sin (-θ / 2) * 1 + Real.cos (-θ / 2) := by ring
      rw [hnum, div_self h]
  · rw [hy1]; exact (su2MobiusAction_su2Y_eq_self_iff _).mpr (Or.inr rfl)
  · rw [hy1, su2MobiusAction_su2Exp2_coe]; split_ifs with h
    · exfalso
      have hre : Real.cos (-θ / 2) = 0 := by
        have := congrArg Complex.re h; rwa [re_neg_mul_neg_I_add, Complex.zero_re] at this
      have him : Real.sin (-θ / 2) = 0 := by
        have := congrArg Complex.im h; rwa [im_neg_mul_neg_I_add, Complex.zero_im] at this
      have hsq : Real.sin (-θ / 2) ^ 2 + Real.cos (-θ / 2) ^ 2 = 1 :=
        Real.sin_sq_add_cos_sq (-θ / 2)
      rw [hre, him] at hsq; norm_num at hsq
    · congr 1; rw [div_eq_iff h]; linear_combination (Real.sin (-θ / 2) : ℂ) * Complex.I_sq
  · rw [hz0]; exact su2MobiusAction_su2Z_infty
  · rw [hz0]; exact su2MobiusAction_su2S_infty
  · rw [hz0]; exact su2MobiusAction_su2T_infty
  · rw [hz0]; exact su2MobiusAction_su2Exp3_infty (-θ)
  · rw [hh1]; exact (su2MobiusAction_su2H_eq_self_iff _).mpr (Or.inl rfl)
  · rw [hh2]; exact (su2MobiusAction_su2H_eq_self_iff _).mpr (Or.inr rfl)

/-! #### Gate and `spinRep` conjugation identities -/

theorem gateH_mul_gateH : gateH * gateH = gateI :=
  QuantumInformation.hadamardMat_mul_self

theorem gateH_mul_gateX_mul_gateH : gateH * gateX * gateH = gateZ :=
  QuantumInformation.hadamardMat_mul_pauliXMat_mul_hadamardMat

theorem gateH_mul_gateZ_mul_gateH : gateH * gateZ * gateH = gateX :=
  QuantumInformation.hadamardMat_mul_pauliZMat_mul_hadamardMat

theorem gateH_mul_gateY_mul_gateH : gateH * gateY * gateH = -gateY := by
  have hsq : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by norm_cast; norm_num
  have hinv : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ = (2 : ℂ)⁻¹ := by
    rw [← mul_inv, ← sq, hsq]
  rw [gateH_eq, gateY_eq]
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, hinv]
  ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring

/-- Central element `-I₂ ∈ SU(2)` realized as `su2Z * su2Z`. -/
def su2NegOne : TauCeti.SU2 := su2Z * su2Z
theorem su2NegOne_def : su2NegOne = su2Z * su2Z := by rfl

theorem coe_su2NegOne : (su2NegOne : Matrix (Fin 2) (Fin 2) ℂ) = -1 := by
  rw [su2NegOne_def, Submonoid.coe_mul, coe_su2Z, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    Complex.I_mul_I, neg_one_smul, gateZ_eq]
  ext i j; fin_cases i <;> fin_cases j <;> simp

theorem su2H_mul_su2H : su2H * su2H = su2NegOne := by
  apply Subtype.ext
  rw [Submonoid.coe_mul, coe_su2H, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    Complex.I_mul_I, gateH_mul_gateH, gateI_def, neg_one_smul, coe_su2NegOne]

theorem su2NegOne_mul_su2NegOne : su2NegOne * su2NegOne = 1 := by
  apply Subtype.ext; rw [Submonoid.coe_mul, coe_su2NegOne]; simp

private lemma su2NegOne_comm (g : TauCeti.SU2) : su2NegOne * g = g * su2NegOne := by
  apply Subtype.ext; rw [Submonoid.coe_mul, Submonoid.coe_mul, coe_su2NegOne]; simp

theorem su2H_inv : su2H⁻¹ = su2NegOne * su2H :=
  inv_eq_of_mul_eq_one_left (by rw [mul_assoc, su2H_mul_su2H, su2NegOne_mul_su2NegOne])

theorem su2H_conj_su2X : su2H * su2X * su2H⁻¹ = su2Z := by
  apply Subtype.ext
  rw [su2H_inv, Submonoid.coe_mul, Submonoid.coe_mul, Submonoid.coe_mul, coe_su2NegOne,
    coe_su2H, coe_su2X, coe_su2Z]
  simp only [Matrix.neg_mul, Matrix.one_mul, Matrix.mul_neg, Matrix.smul_mul, Matrix.mul_smul,
    smul_smul, Complex.I_mul_I, neg_one_smul, neg_neg, gateH_mul_gateX_mul_gateH]

theorem su2H_conj_su2Z : su2H * su2Z * su2H⁻¹ = su2X := by
  apply Subtype.ext
  rw [su2H_inv, Submonoid.coe_mul, Submonoid.coe_mul, Submonoid.coe_mul, coe_su2NegOne,
    coe_su2H, coe_su2Z, coe_su2X]
  simp only [Matrix.neg_mul, Matrix.one_mul, Matrix.mul_neg, Matrix.smul_mul, Matrix.mul_smul,
    smul_smul, Complex.I_mul_I, neg_one_smul, neg_neg, gateH_mul_gateZ_mul_gateH]

theorem su2H_conj_su2Y : su2H * su2Y * su2H⁻¹ = su2NegOne * su2Y := by
  apply Subtype.ext
  rw [su2H_inv, Submonoid.coe_mul, Submonoid.coe_mul, Submonoid.coe_mul, Submonoid.coe_mul,
    coe_su2NegOne, coe_su2H, coe_su2Y]
  simp only [Matrix.neg_mul, Matrix.one_mul, Matrix.mul_neg, Matrix.smul_mul, Matrix.mul_smul,
    smul_smul, Complex.I_mul_I, neg_one_smul, neg_neg, gateH_mul_gateY_mul_gateH, smul_neg]

theorem spinRep_su2H_conj_su2X (d : ℕ) (ψ : SpinSpace d) :
    spinRep d su2H (spinRep d su2X (spinRep d su2H⁻¹ ψ)) = spinRep d su2Z ψ := by
  rw [← spinRep_mul, ← spinRep_mul, su2H_conj_su2X]

theorem spinRep_su2H_conj_su2Z (d : ℕ) (ψ : SpinSpace d) :
    spinRep d su2H (spinRep d su2Z (spinRep d su2H⁻¹ ψ)) = spinRep d su2X ψ := by
  rw [← spinRep_mul, ← spinRep_mul, su2H_conj_su2Z]

theorem spinRep_su2H_conj_su2Y (d : ℕ) (ψ : SpinSpace d) :
    spinRep d su2H (spinRep d su2Y (spinRep d su2H⁻¹ ψ)) = spinRep d (su2NegOne * su2Y) ψ := by
  rw [← spinRep_mul, ← spinRep_mul, su2H_conj_su2Y]

theorem spinRep_one_su2NegOne (ψ : SpinSpace 1) : spinRep 1 su2NegOne ψ = -ψ := by
  rw [su2NegOne_def, spinRep_mul]
  apply Subtype.ext; refine Polynomial.funext fun z ↦ ?_
  change (spinRep 1 su2Z (spinRep 1 su2Z ψ)).1.eval z = (-ψ.1).eval z
  rw [eval_neg, spinRep_one_su2Z_eval, spinRep_one_su2Z_eval]
  ring_nf; simp [Complex.I_sq]

theorem spinRep_one_su2H_mul_su2Z_mul_su2H (ψ : SpinSpace 1) :
    spinRep 1 su2H (spinRep 1 su2Z (spinRep 1 su2H ψ)) = -spinRep 1 su2X ψ := by
  have hgrp : su2H * (su2Z * su2H) = su2NegOne * su2X := by
    calc su2H * (su2Z * su2H)
        = (su2H * su2Z * su2H⁻¹) * (su2H * su2H) := by group
      _ = su2X * su2NegOne := by rw [su2H_conj_su2Z, su2H_mul_su2H]
      _ = su2NegOne * su2X := (su2NegOne_comm su2X).symm
  rw [← spinRep_mul, ← spinRep_mul, mul_assoc, hgrp, spinRep_mul, spinRep_one_su2NegOne]

/-! ### 4. Section 4, Figure 1, and Table `\label{REPTAB}` discrepancy witnesses -/

/-- Discrepancy witness (`\label{UIRHad}`, `main.tex:501`): the Hadamard holomorphic formula omits
the prefactor `i / √2` (witnessed on `ψ = 1` at `z = 0`). -/
theorem erratum_hadamard_prefactor :
    let ψ : SpinSpace 1 := degreeLT.basis ℂ 2 0
    (spinRep 1 su2H ψ).1.eval 0 = -(Complex.I / Real.sqrt 2) ∧
      (spinRep 1 su2H ψ).1.eval 0 ≠ (0 - 1 : ℂ) * ψ.1.eval ((0 + 1) / (0 - 1)) ∧
      (spinRep 1 su2H ψ).1.eval 0 ≠ ψ.1.eval ((0 + 1) / (0 - 1)) := by
  intro ψ
  have hψ : ψ.1 = 1 := by simp [ψ, degreeLT.basis_val]
  have hval : (spinRep 1 su2H ψ).1.eval 0 = -(Complex.I / Real.sqrt 2) := by
    rw [spinRep_one_su2H_eval ψ (by norm_num), hψ, eval_one]; ring
  refine ⟨hval, ?_, ?_⟩ <;>
    · rw [hval, hψ, eval_one]; intro h; have hi := congrArg Complex.im h
      simp [div_eq_mul_inv] at hi

/-- Discrepancy witness for `S`-gate (`main.tex:523, 535, 537, 543, 632`): `θ₃ = π` in `su2Exp3`
yields `Z` (`-i ψ(-z)`), NOT `ψ(i z)` (which corresponds to `su2Exp3 (π / 2)` up to `e^{-iπ/4}`,
while `gateS` lifts to `su2S = su2Exp3 (-π / 2)`, a `π / 2` Bloch rotation rather than the `π`
radian rotation stated at `main.tex:537`), AND `z ↦ i z` fixes BOTH `0` and `∞`, not `{0}`. -/
theorem erratum_s_gate_parameter_and_fixed_points :
    let ψ : SpinSpace 1 := degreeLT.basis ℂ 2 0
    (spinRep 1 (su2Exp3 Real.pi) ψ).1.eval 1 ≠ ψ.1.eval (Complex.I * 1) ∧
      (spinRep 1 (su2Exp3 (-Real.pi)) ψ).1.eval 1 ≠ ψ.1.eval (Complex.I * 1) ∧
      (su2Exp3 Real.pi : Matrix (Fin 2) (Fin 2) ℂ) ≠ gateS ∧
      su2MobiusAction (su2Exp3 (Real.pi / 2)) OnePoint.infty = OnePoint.infty ∧
      su2MobiusAction su2S OnePoint.infty = OnePoint.infty := by
  intro ψ
  have hψ : ψ.1 = 1 := by simp [ψ, degreeLT.basis_val]
  refine ⟨?_, ?_, ?_, su2MobiusAction_su2Exp3_pi_div_two_infty, su2MobiusAction_su2S_infty⟩
  · rw [← su2Z_def, spinRep_one_su2Z_eval, hψ, eval_one, eval_one]
    intro h; have hi := congrArg Complex.im h; simp at hi
  · rw [spinRep_su2Exp3_eval, hψ, eval_one, eval_one]
    have h1 : -(Complex.I * (1 : ℕ) * ((-Real.pi : ℝ) : ℂ) / 2) =
        (Real.pi / 2 : ℂ) * Complex.I := by push_cast; ring
    rw [h1, Complex.exp_pi_div_two_mul_I]
    intro h; have hi := congrArg Complex.im h; simp at hi
  · rw [← su2Z_def, coe_su2Z, gateZ_eq, gateS_def]
    intro h; have h00 := congrArg Complex.im (congrFun (congrFun h 0) 0); simp at h00

/-- Discrepancy witness (`main.tex:537-540, 642`): `(1 / √2) ψ(z + i z)` is NOT the `T`-gate
holomorphic representation (for either `su2T` or `su2Exp3 (π / 4)`), and `T` fixes BOTH `0` and
`∞`. -/
theorem erratum_t_gate_formula_and_fixed_points :
    let ψ : SpinSpace 1 := degreeLT.basis ℂ 2 0
    (spinRep 1 su2T ψ).1.eval 0 ≠ (1 / Real.sqrt 2 : ℂ) * ψ.1.eval (0 + Complex.I * 0) ∧
      (spinRep 1 (su2Exp3 (Real.pi / 4)) ψ).1.eval 0 ≠
        (1 / Real.sqrt 2 : ℂ) * ψ.1.eval (0 + Complex.I * 0) ∧
      su2MobiusAction su2T OnePoint.infty = OnePoint.infty ∧
      su2MobiusAction (su2Exp3 (Real.pi / 4)) OnePoint.infty = OnePoint.infty := by
  intro ψ
  have hψ : ψ.1 = 1 := by simp [ψ, degreeLT.basis_val]
  have hsin : Real.sin (Real.pi / 8) ≠ 0 := by
    have h0 : (0 : ℝ) < Real.pi / 8 := by positivity
    have hpi : Real.pi / 8 < Real.pi := by linarith [Real.pi_pos]
    exact (Real.sin_pos_of_pos_of_lt_pi h0 hpi).ne'
  refine ⟨?_, ?_, su2MobiusAction_su2T_infty, su2MobiusAction_su2Exp3_pi_div_four_infty⟩
  · rw [spinRep_one_su2T_eval, hψ, eval_one, eval_one, mul_one, mul_one]
    intro h; have hi := congrArg Complex.im h
    rw [show (Real.pi / 8 : ℝ) * Complex.I = ((Real.pi / 8 : ℝ) : ℂ) * Complex.I by rfl,
      Complex.exp_ofReal_mul_I_im, one_div, ← Complex.ofReal_inv, Complex.ofReal_im] at hi
    exact hsin hi
  · rw [spinRep_one_su2Exp3_pi_div_four_eval, hψ, eval_one, eval_one, mul_one, mul_one]
    intro h; have hi := congrArg Complex.im h
    rw [show -((Real.pi / 8 : ℝ) * Complex.I) = ((-(Real.pi / 8) : ℝ) : ℂ) * Complex.I by
      push_cast; ring, Complex.exp_ofReal_mul_I_im, Real.sin_neg, one_div,
      ← Complex.ofReal_inv, Complex.ofReal_im] at hi
    exact hsin (neg_eq_zero.mp hi)

/-- Discrepancy witness (`main.tex:605-611`): `(0, i)ᵀ` and `(-i, 0)ᵀ` (which map under
`hopfToOnePoint` to `0` and `∞`) are NOT eigenvectors of `gateY`; the true eigenvectors are
`(1, i)ᵀ` (mapping to `-i`) and `(1, -i)ᵀ` (mapping to `+i`). -/
theorem erratum_y_gate_table_eigenstates :
    (¬ ∃ μ : ℂ, gateY *ᵥ ![0, Complex.I] = μ • ![0, Complex.I]) ∧
      (¬ ∃ μ : ℂ, gateY *ᵥ ![-Complex.I, 0] = μ • ![-Complex.I, 0]) ∧
      hopfToOnePoint (unitStateC2 0 Complex.I (Or.inr Complex.I_ne_zero)) =
        ((0 : ℂ) : OnePoint ℂ) ∧
      hopfToOnePoint (unitStateC2 (-Complex.I) 0 (Or.inl (neg_ne_zero.mpr Complex.I_ne_zero))) =
        OnePoint.infty ∧
      gateY *ᵥ ![1, Complex.I] = (1 : ℂ) • ![1, Complex.I] ∧
      gateY *ᵥ ![1, -Complex.I] = (-1 : ℂ) • ![1, -Complex.I] ∧
      hopfToOnePoint (unitStateC2 1 Complex.I (Or.inl one_ne_zero)) =
        ((-Complex.I : ℂ) : OnePoint ℂ) ∧
      hopfToOnePoint (unitStateC2 1 (-Complex.I) (Or.inl one_ne_zero)) =
        ((Complex.I : ℂ) : OnePoint ℂ) := by
  refine ⟨?_, ?_, ?_, ?_, gate_eigenvectors_pauli_clifford.2.2.1.1,
    gate_eigenvectors_pauli_clifford.2.2.1.2,
    (hopfToOnePoint_gate_eigenvectors 0).2.2.1.1,
    (hopfToOnePoint_gate_eigenvectors 0).2.2.1.2.1⟩
  · rintro ⟨μ, h⟩; have h0 := congrFun h 0; simp [gateY_eq] at h0
  · rintro ⟨μ, h⟩; have h1 := congrFun h 1; simp [gateY_eq] at h1
  · rw [hopfToOnePoint_unitStateC2_of_ne_zero _ Complex.I_ne_zero, zero_div]
  · exact hopfToOnePoint_unitStateC2_of_eq_zero _ rfl

/-- Discrepancy witness (`main.tex:650-660`): Table `\label{REPTAB}` `R_X, R_Y, R_Z` gate matrices
equal `su2Exp_j (-θ)`, while the Table's Möbius arguments match `su2Exp_j (+θ)` (opposite sign of
`θ`, witnessed at `θ = π / 2` and `z = 0` or `z = 1`). -/
theorem erratum_rotation_gates_table_signs :
    su2MobiusAction (su2Exp1 (-(Real.pi / 2))) ((0 : ℂ) : OnePoint ℂ) =
        ((-Complex.I : ℂ) : OnePoint ℂ) ∧
      su2MobiusAction (su2Exp1 (Real.pi / 2)) ((0 : ℂ) : OnePoint ℂ) =
        ((Complex.I : ℂ) : OnePoint ℂ) ∧
      su2MobiusAction (su2Exp2 (-(Real.pi / 2))) ((0 : ℂ) : OnePoint ℂ) =
        ((-1 : ℂ) : OnePoint ℂ) ∧
      su2MobiusAction (su2Exp2 (Real.pi / 2)) ((0 : ℂ) : OnePoint ℂ) =
        ((1 : ℂ) : OnePoint ℂ) ∧
      su2MobiusAction (su2Exp3 (-(Real.pi / 2))) ((1 : ℂ) : OnePoint ℂ) =
        ((-Complex.I : ℂ) : OnePoint ℂ) ∧
      su2MobiusAction (su2Exp3 (Real.pi / 2)) ((1 : ℂ) : OnePoint ℂ) =
        ((Complex.I : ℂ) : OnePoint ℂ) := by
  have hpi4 : -(Real.pi / 2) / 2 = -(Real.pi / 4) := by ring
  have hpi4' : Real.pi / 2 / 2 = Real.pi / 4 := by ring
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [su2MobiusAction_su2Exp1_coe, hpi4]; simp [Real.sin_pi_div_four, Real.cos_pi_div_four]
    field_simp [Complex.ofReal_ne_zero.mpr (by positivity : Real.sqrt 2 ≠ 0)]
  · rw [su2MobiusAction_su2Exp1_coe, hpi4']; simp [Real.sin_pi_div_four, Real.cos_pi_div_four]
  · rw [su2MobiusAction_su2Exp2_coe, hpi4]; simp [Real.sin_pi_div_four, Real.cos_pi_div_four]
  · rw [su2MobiusAction_su2Exp2_coe, hpi4']; simp [Real.sin_pi_div_four, Real.cos_pi_div_four]
  · rw [su2MobiusAction_su2Exp3_coe, mul_one,
      show ((-(Real.pi / 2) : ℝ) : ℂ) * Complex.I = -((Real.pi / 2 : ℂ) * Complex.I) by
        push_cast; ring, Complex.exp_neg, Complex.exp_pi_div_two_mul_I, inv_I]
  · rw [su2MobiusAction_su2Exp3_coe, mul_one,
      show ((Real.pi / 2 : ℝ) : ℂ) * Complex.I = (Real.pi / 2 : ℂ) * Complex.I by
        push_cast; ring, Complex.exp_pi_div_two_mul_I]

/-- Discrepancy witness (`main.tex:566-567` & `503`): `1 - √2` lies in the lower hemisphere
(`x₃ < 0`, polar angle `3π/4 > π/2`, NOT `π/4`) while `1 + √2` lies in the upper hemisphere
(`x₃ > 0`). -/
theorem erratum_fig1_hadamard_hemispheres :
    cp1Obs 2 (((1 - Real.sqrt 2 : ℝ) : ℂ) : OnePoint ℂ) = -(Real.sqrt 2)⁻¹ ∧
      cp1Obs 2 (((1 - Real.sqrt 2 : ℝ) : ℂ) : OnePoint ℂ) < 0 ∧
      0 < cp1Obs 2 (((1 + Real.sqrt 2 : ℝ) : ℂ) : OnePoint ℂ) ∧
      cp1Obs 2 (((1 + Real.sqrt 2 : ℝ) : ℂ) : OnePoint ℂ) = (Real.sqrt 2)⁻¹ ∧
      (∀ θ ∈ Set.Ioc (0 : ℝ) Real.pi, ∀ φ : ℝ,
        stereoDiffeomorph (((Real.cos (θ / 2) / Real.sin (θ / 2) : ℝ) : ℂ) *
          Complex.exp ((φ : ℂ) * Complex.I)) =
            stereoDiffeomorph (((1 - Real.sqrt 2 : ℝ) : ℂ) : OnePoint ℂ) →
        Real.pi / 2 < θ ∧ θ = 3 * Real.pi / 4) := by
  have hs : Real.sqrt 2 ≠ 0 := by positivity
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hm_eq : cp1Obs 2 (((1 - Real.sqrt 2 : ℝ) : ℂ) : OnePoint ℂ) = -(Real.sqrt 2)⁻¹ := by
    rw [cp1Obs_coe]; simp only [Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
      Complex.ofReal_re, Complex.ofReal_im]
    have hden : 1 + (1 - Real.sqrt 2) ^ 2 + 0 ^ 2 ≠ 0 := by positivity
    field_simp [hs, hden]; ring_nf
    rw [show Real.sqrt 2 ^ 3 = Real.sqrt 2 * Real.sqrt 2 ^ 2 by ring, hsq]; ring
  have hp_eq : cp1Obs 2 (((1 + Real.sqrt 2 : ℝ) : ℂ) : OnePoint ℂ) = (Real.sqrt 2)⁻¹ := by
    rw [cp1Obs_coe]; simp only [Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
      Complex.ofReal_re, Complex.ofReal_im]
    have hden : 1 + (1 + Real.sqrt 2) ^ 2 + 0 ^ 2 ≠ 0 := by positivity
    field_simp [hs, hden]; ring_nf
    rw [show Real.sqrt 2 ^ 3 = Real.sqrt 2 * Real.sqrt 2 ^ 2 by ring, hsq]; ring
  refine ⟨hm_eq, by rw [hm_eq]; exact neg_lt_zero.mpr (by positivity),
    by rw [hp_eq]; positivity, hp_eq, ?_⟩
  intro θ ⟨hθ0, hθpi⟩ φ hst
  have hcos : Real.cos θ = -(Real.sqrt 2)⁻¹ := by
    have h2 := congrArg (fun p : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
      (p : EuclideanSpace ℝ (Fin 3)) 2) hst
    rw [stereoDiffeomorph_spherical hθ0 hθpi, ← cp1Obs_def, hm_eq] at h2
    exact h2
  have hlt0 : Real.cos θ < 0 := by rw [hcos]; exact neg_lt_zero.mpr (by positivity)
  have hgt : Real.pi / 2 < θ := by
    by_contra hle
    have hnonneg := Real.cos_nonneg_of_mem_Icc ⟨by linarith, le_of_not_gt hle⟩
    linarith
  have h34 : Real.cos (3 * Real.pi / 4) = -(Real.sqrt 2)⁻¹ := by
    rw [show 3 * Real.pi / 4 = Real.pi - Real.pi / 4 by ring, Real.cos_pi_sub,
      Real.cos_pi_div_four, ← inv_sqrt_two_eq_sqrt_two_div_two]
  have heq : θ = 3 * Real.pi / 4 :=
    Real.strictAntiOn_cos.injOn ⟨hθ0.le, hθpi⟩ ⟨by linarith [Real.pi_pos],
      by linarith [Real.pi_pos]⟩
      (hcos.trans h34.symm)
  exact ⟨hgt, heq⟩

end

end Papers.arxiv_2504_16426
