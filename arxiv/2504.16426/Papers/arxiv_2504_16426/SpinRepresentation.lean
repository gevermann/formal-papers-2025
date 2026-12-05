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

public import Mathlib.Basic.Real.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.RepresentationTheory.Irreducible
public import Mathlib.RingTheory.Polynomial.DegreeLT
public import TauCeti.Geometry.Manifold.Instances.OnePoint.LineBundle
public import TauCeti.LinearAlgebra.Matrix.Pauli
public import TauCeti.RepresentationTheory.SU2.Basic
public import TauCeti.RepresentationTheory.SU2.SymmetricPower

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Geometry.Manifold.Algebra.Monoid
import Mathlib.Geometry.Manifold.Algebra.SMul
import TauCeti.RepresentationTheory.SU2.Irreducible
import TauCeti.RepresentationTheory.SU2.Weight

/-!
# Spin-$l$ Holomorphic Representations and Angular Momentum Operators

Formalization of Section 3.2 Part 1 of `arXiv:2504.16426v1` under standard Lean axioms:
`SU(2)` coordinates and one-parameter subgroups `su2Exp1/2/3`; the spin-`l` (`d = 2l`)
representation `spinRep d` on `SpinSpace d`, Möbius evaluation, `OnePoint.twistCore` section
embedding, equivalence with `TauCeti.SU2.symPower d`, and irreducibility; spin and ladder
operators `spinOp1/2/3`, `spinRaise`, `spinLower`, Casimir and `𝔰𝔲(2)` identities, infinitesimal
derivatives at `0`, orthonormal basis `spinBasis`, and `OPS` sign counterexamples.
-/

public section

namespace Papers.arxiv_2504_16426

open Polynomial Matrix TauCeti TauCeti.SU2
open scoped TensorProduct Manifold ContDiff Topology

/-! ### `SU(2)` entry helpers and constructor -/

/-- Upper-left matrix entry `α` of an element of `SU(2)`. -/
noncomputable def su2Alpha (g : TauCeti.SU2) : ℂ := (g : Matrix (Fin 2) (Fin 2) ℂ) 0 0
theorem su2Alpha_def (g : TauCeti.SU2) : su2Alpha g = (g : Matrix (Fin 2) (Fin 2) ℂ) 0 0 := (rfl)
/-- Upper-right matrix entry `β` of an element of `SU(2)`. -/
noncomputable def su2Beta (g : TauCeti.SU2) : ℂ := (g : Matrix (Fin 2) (Fin 2) ℂ) 0 1
theorem su2Beta_def (g : TauCeti.SU2) : su2Beta g = (g : Matrix (Fin 2) (Fin 2) ℂ) 0 1 := (rfl)

theorem coe_su2_apply_one_zero (g : TauCeti.SU2) :
    (g : Matrix (Fin 2) (Fin 2) ℂ) 1 0 = -star (su2Beta g) := by
  simpa [su2Beta_def, Matrix.adjugate_fin_two] using
    congrArg star (congrFun (congrFun (Matrix.specialUnitaryGroup.star_eq_adjugate g) 0) 1)
theorem coe_su2_apply_one_one (g : TauCeti.SU2) :
    (g : Matrix (Fin 2) (Fin 2) ℂ) 1 1 = star (su2Alpha g) := by
  simpa [su2Alpha_def, Matrix.adjugate_fin_two] using
    (congrFun (congrFun (Matrix.specialUnitaryGroup.star_eq_adjugate g) 0) 0).symm
theorem coe_su2_eq (g : TauCeti.SU2) : (g : Matrix (Fin 2) (Fin 2) ℂ) =
    !![su2Alpha g, su2Beta g; -star (su2Beta g), star (su2Alpha g)] := by
  ext i j; fin_cases i <;> fin_cases j
  exacts [(su2Alpha_def g).symm, (su2Beta_def g).symm, coe_su2_apply_one_zero g,
    coe_su2_apply_one_one g]
theorem normSq_su2Alpha_add_su2Beta (g : TauCeti.SU2) :
    Complex.normSq (su2Alpha g) + Complex.normSq (su2Beta g) = 1 := by
  have hd := (Matrix.mem_specialUnitaryGroup_iff.mp g.2).2
  rw [coe_su2_eq, Matrix.det_fin_two_of] at hd
  have hC : su2Alpha g * star (su2Alpha g) + su2Beta g * star (su2Beta g) = 1 := by
    linear_combination hd
  simp only [Complex.star_def, Complex.mul_conj, ← Complex.ofReal_add] at hC; exact_mod_cast hC
theorem norm_sq_su2Alpha_add_su2Beta (g : TauCeti.SU2) :
    ‖su2Alpha g‖ ^ 2 + ‖su2Beta g‖ ^ 2 = 1 := by
  simpa [Complex.normSq_eq_norm_sq] using normSq_su2Alpha_add_su2Beta g

@[simp] theorem su2Alpha_one : su2Alpha 1 = 1 := by simp [su2Alpha_def]
@[simp] theorem su2Beta_one : su2Beta 1 = 0 := by simp [su2Beta_def]
theorem su2Alpha_mul (g h : TauCeti.SU2) :
    su2Alpha (g * h) = su2Alpha g * su2Alpha h - su2Beta g * star (su2Beta h) := by
  rw [su2Alpha_def, Submonoid.coe_mul, Matrix.mul_apply, Fin.sum_univ_two, ← su2Alpha_def,
    ← su2Beta_def, ← su2Alpha_def, coe_su2_apply_one_zero]; ring
theorem su2Beta_mul (g h : TauCeti.SU2) :
    su2Beta (g * h) = su2Alpha g * su2Beta h + su2Beta g * star (su2Alpha h) := by
  rw [su2Beta_def, Submonoid.coe_mul, Matrix.mul_apply, Fin.sum_univ_two, ← su2Alpha_def,
    ← su2Beta_def, ← su2Beta_def, coe_su2_apply_one_one]
@[simp] theorem su2Alpha_inv (g : TauCeti.SU2) : su2Alpha g⁻¹ = star (su2Alpha g) := by
  rw [su2Alpha_def, ← Matrix.star_eq_inv, Matrix.specialUnitaryGroup.coe_star,
    Matrix.star_apply, ← su2Alpha_def]
@[simp] theorem su2Beta_inv (g : TauCeti.SU2) : su2Beta g⁻¹ = -su2Beta g := by
  rw [su2Beta_def, ← Matrix.star_eq_inv, Matrix.specialUnitaryGroup.coe_star,
    Matrix.star_apply, coe_su2_apply_one_zero, star_neg, star_star]
theorem su2Ext {g h : TauCeti.SU2} (hα : su2Alpha g = su2Alpha h)
    (hβ : su2Beta g = su2Beta h) : g = h :=
  Subtype.ext (by rw [coe_su2_eq, coe_su2_eq, hα, hβ])

private theorem su2Matrix_mem_specialUnitary (α β : ℂ)
    (h : Complex.normSq α + Complex.normSq β = 1) :
    !![α, β; -star β, star α] ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ := by
  have hC : α * star α + β * star β = 1 := by
    rw [Complex.star_def, Complex.mul_conj, Complex.mul_conj, ← Complex.ofReal_add, h]; rfl
  refine Matrix.mem_specialUnitaryGroup_iff.mpr ⟨Matrix.mem_unitaryGroup_iff.mpr ?_, ?_⟩
  · ext i j; revert i j; simp only [Fin.forall_fin_two, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.star_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Matrix.one_apply_eq, Matrix.one_apply_ne, ne_eq, zero_ne_one,
      one_ne_zero, not_false_eq_true, Fin.isValue, star_neg, star_star]
    exact ⟨⟨hC, by ring⟩, ⟨by ring, by linear_combination hC⟩⟩
  · rw [Matrix.det_fin_two_of]; linear_combination hC

/-- Construct an element of `SU(2)` from `(α, β)` with `normSq α + normSq β = 1`. -/
noncomputable def su2Mk (α β : ℂ) (h : Complex.normSq α + Complex.normSq β = 1) : TauCeti.SU2 :=
  ⟨!![α, β; -star β, star α], su2Matrix_mem_specialUnitary α β h⟩
theorem coe_su2Mk (α β : ℂ) (h : Complex.normSq α + Complex.normSq β = 1) :
    (su2Mk α β h : Matrix (Fin 2) (Fin 2) ℂ) = !![α, β; -star β, star α] := (rfl)
@[simp] theorem su2Alpha_su2Mk (α β : ℂ) (h : Complex.normSq α + Complex.normSq β = 1) :
    su2Alpha (su2Mk α β h) = α := by simp [su2Alpha_def, coe_su2Mk]
@[simp] theorem su2Beta_su2Mk (α β : ℂ) (h : Complex.normSq α + Complex.normSq β = 1) :
    su2Beta (su2Mk α β h) = β := by simp [su2Beta_def, coe_su2Mk]
theorem su2Mk_su2Alpha_su2Beta (g : TauCeti.SU2) :
    su2Mk (su2Alpha g) (su2Beta g) (normSq_su2Alpha_add_su2Beta g) = g :=
  su2Ext (su2Alpha_su2Mk _ _ _) (su2Beta_su2Mk _ _ _)

/-! ### One-parameter subgroups and Pauli generators -/

/-- First one-parameter subgroup `exp(+i θ σ₁ / 2)` in `SU(2)`. -/
noncomputable def su2Exp1 (θ : ℝ) : TauCeti.SU2 :=
  su2Mk (Real.cos (θ / 2)) (Complex.I * Real.sin (θ / 2)) (by
    rw [Complex.normSq_ofReal, Complex.normSq_mul, Complex.normSq_I, one_mul,
      Complex.normSq_ofReal]; simpa [sq] using Real.cos_sq_add_sin_sq (θ / 2))
theorem su2Exp1_def (θ : ℝ) :
    su2Exp1 θ = su2Mk (Real.cos (θ / 2)) (Complex.I * Real.sin (θ / 2)) (by
      rw [Complex.normSq_ofReal, Complex.normSq_mul, Complex.normSq_I, one_mul,
        Complex.normSq_ofReal]; simpa [sq] using Real.cos_sq_add_sin_sq (θ / 2)) := (rfl)
/-- Second one-parameter subgroup `exp(+i θ σ₂ / 2)` in `SU(2)`. -/
noncomputable def su2Exp2 (θ : ℝ) : TauCeti.SU2 :=
  su2Mk (Real.cos (θ / 2)) (Real.sin (θ / 2)) (by
    rw [Complex.normSq_ofReal, Complex.normSq_ofReal]
    simpa [sq] using Real.cos_sq_add_sin_sq (θ / 2))
theorem su2Exp2_def (θ : ℝ) : su2Exp2 θ = su2Mk (Real.cos (θ / 2)) (Real.sin (θ / 2)) (by
    rw [Complex.normSq_ofReal, Complex.normSq_ofReal]
    simpa [sq] using Real.cos_sq_add_sin_sq (θ / 2)) := (rfl)
/-- Third one-parameter subgroup `exp(+i θ σ₃ / 2)` in `SU(2)` via `torusExp`. -/
noncomputable def su2Exp3 (θ : ℝ) : TauCeti.SU2 := TauCeti.SU2.torusExp (θ / 2)
theorem su2Exp3_def (θ : ℝ) : su2Exp3 θ = TauCeti.SU2.torusExp (θ / 2) := (rfl)

@[simp] theorem su2Alpha_su2Exp1 (θ : ℝ) : su2Alpha (su2Exp1 θ) = Real.cos (θ / 2) :=
  su2Alpha_su2Mk _ _ _
@[simp] theorem su2Beta_su2Exp1 (θ : ℝ) :
    su2Beta (su2Exp1 θ) = Complex.I * Real.sin (θ / 2) := su2Beta_su2Mk _ _ _
@[simp] theorem su2Alpha_su2Exp2 (θ : ℝ) : su2Alpha (su2Exp2 θ) = Real.cos (θ / 2) :=
  su2Alpha_su2Mk _ _ _
@[simp] theorem su2Beta_su2Exp2 (θ : ℝ) : su2Beta (su2Exp2 θ) = Real.sin (θ / 2) :=
  su2Beta_su2Mk _ _ _
@[simp] theorem su2Alpha_su2Exp3 (θ : ℝ) :
    su2Alpha (su2Exp3 θ) = Complex.exp ((θ / 2 : ℝ) * Complex.I) := by
  rw [su2Alpha_def, su2Exp3_def, TauCeti.SU2.coe_torusExp]; simp
@[simp] theorem su2Beta_su2Exp3 (θ : ℝ) : su2Beta (su2Exp3 θ) = 0 := by
  rw [su2Beta_def, su2Exp3_def, TauCeti.SU2.coe_torusExp]; simp

theorem coe_su2Exp1 (θ : ℝ) : (su2Exp1 θ : Matrix (Fin 2) (Fin 2) ℂ) =
    !![(Real.cos (θ / 2) : ℂ), Complex.I * Real.sin (θ / 2);
       Complex.I * Real.sin (θ / 2), Real.cos (θ / 2)] := by
  ext i j; revert i j; simp only [Fin.forall_fin_two, coe_su2_eq, su2Alpha_su2Exp1,
    su2Beta_su2Exp1, star_mul, Complex.star_def, Complex.conj_I, Complex.conj_ofReal,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    Fin.isValue, true_and, and_true]; ring
theorem coe_su2Exp2 (θ : ℝ) : (su2Exp2 θ : Matrix (Fin 2) (Fin 2) ℂ) =
    !![(Real.cos (θ / 2) : ℂ), (Real.sin (θ / 2) : ℂ);
       -(Real.sin (θ / 2) : ℂ), (Real.cos (θ / 2) : ℂ)] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp only [coe_su2_eq, su2Alpha_su2Exp2,
    su2Beta_su2Exp2, Complex.conj_ofReal, Complex.star_def, Matrix.of_apply]
theorem coe_su2Exp3 (θ : ℝ) : (su2Exp3 θ : Matrix (Fin 2) (Fin 2) ℂ) = Matrix.diagonal
    ![Complex.exp ((θ / 2 : ℝ) * Complex.I), Complex.exp (-((θ / 2 : ℝ) * Complex.I))] :=
  TauCeti.SU2.coe_torusExp (θ / 2)

theorem su2Exp1_add (θ φ : ℝ) : su2Exp1 (θ + φ) = su2Exp1 θ * su2Exp1 φ := by
  apply su2Ext
  · simp only [su2Alpha_su2Exp1, su2Alpha_mul, su2Beta_su2Exp1, add_div, Real.cos_add, star_mul,
      Complex.star_def, Complex.conj_I, Complex.conj_ofReal]
    push_cast; ring_nf; simp only [Complex.I_sq]; ring
  · simp only [su2Beta_su2Exp1, su2Beta_mul, su2Alpha_su2Exp1, add_div, Real.sin_add,
      Complex.star_def, Complex.conj_ofReal]; push_cast; ring
theorem su2Exp2_add (θ φ : ℝ) : su2Exp2 (θ + φ) = su2Exp2 θ * su2Exp2 φ := by
  apply su2Ext <;> simp only [su2Alpha_su2Exp2, su2Beta_su2Exp2, su2Alpha_mul, su2Beta_mul,
    add_div, Real.cos_add, Real.sin_add, Complex.star_def, Complex.conj_ofReal] <;>
    (push_cast; ring)
theorem su2Exp3_add (θ φ : ℝ) : su2Exp3 (θ + φ) = su2Exp3 θ * su2Exp3 φ := by
  rw [su2Exp3_def, add_div, TauCeti.SU2.torusExp_add, ← su2Exp3_def, ← su2Exp3_def]
@[simp] theorem su2Exp1_zero : su2Exp1 0 = 1 := by apply su2Ext <;> simp
@[simp] theorem su2Exp2_zero : su2Exp2 0 = 1 := by apply su2Ext <;> simp
@[simp] theorem su2Exp3_zero : su2Exp3 0 = 1 := by simp [su2Exp3_def]
theorem su2Exp1_neg (θ : ℝ) : su2Exp1 (-θ) = (su2Exp1 θ)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← su2Exp1_add, neg_add_cancel, su2Exp1_zero])
theorem su2Exp2_neg (θ : ℝ) : su2Exp2 (-θ) = (su2Exp2 θ)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← su2Exp2_add, neg_add_cancel, su2Exp2_zero])
theorem su2Exp3_neg (θ : ℝ) : su2Exp3 (-θ) = (su2Exp3 θ)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← su2Exp3_add, neg_add_cancel, su2Exp3_zero])

/-- The `j`-th Pauli matrix via `TauCeti.pauli`. -/
noncomputable def pauliMat (j : Fin 3) : Matrix (Fin 2) (Fin 2) ℂ := TauCeti.pauli (Pi.single j 1)
theorem pauliMat_def (j : Fin 3) : pauliMat j = TauCeti.pauli (Pi.single j 1) := (rfl)
theorem pauliMat_zero : pauliMat 0 = !![0, 1; 1, 0] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pauliMat_def, TauCeti.pauli_apply]
theorem pauliMat_one : pauliMat 1 = !![0, -Complex.I; Complex.I, 0] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pauliMat_def, TauCeti.pauli_apply]
theorem pauliMat_two : pauliMat 2 = !![1, 0; 0, -1] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pauliMat_def, TauCeti.pauli_apply]

theorem coe_su2Exp3_eq_exp_pauli (θ : ℝ) : (su2Exp3 θ : Matrix (Fin 2) (Fin 2) ℂ) =
    NormedSpace.exp (((θ / 2 : ℝ) * Complex.I) • pauliMat 2) := by
  have hdiag : ((θ / 2 : ℝ) * Complex.I) • pauliMat 2 = Matrix.diagonal
      ![((θ / 2 : ℝ) : ℂ) * Complex.I, -(((θ / 2 : ℝ) : ℂ) * Complex.I)] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [pauliMat_two]
  rw [hdiag, Matrix.exp_diagonal, coe_su2Exp3]; congr 1; ext i; fin_cases i <;>
    simp [Complex.exp_eq_exp_ℂ]

private theorem coe_su2Exp_of_conj (θ : ℝ) (g : TauCeti.SU2) (j : Fin 3)
    (U V : Matrix (Fin 2) (Fin 2) ℂ) (hUV : U * V = 1) (hP : U * pauliMat 2 * V = pauliMat j)
    (hG : (g : Matrix (Fin 2) (Fin 2) ℂ) = U * (su2Exp3 θ : Matrix (Fin 2) (Fin 2) ℂ) * V) :
    (g : Matrix (Fin 2) (Fin 2) ℂ) =
      NormedSpace.exp (((θ / 2 : ℝ) * Complex.I) • pauliMat j) := by
  let u : (Matrix (Fin 2) (Fin 2) ℂ)ˣ := ⟨U, V, hUV, mul_eq_one_comm.mp hUV⟩
  have hc : (u : Matrix (Fin 2) (Fin 2) ℂ) * (((θ / 2 : ℝ) * Complex.I) • pauliMat 2) *
      ((u⁻¹ : (Matrix (Fin 2) (Fin 2) ℂ)ˣ) : Matrix (Fin 2) (Fin 2) ℂ) =
      ((θ / 2 : ℝ) * Complex.I) • pauliMat j := by
    change U * _ * V = _; rw [Matrix.mul_smul, Matrix.smul_mul, hP]
  rw [← hc, Matrix.exp_units_conj, ← coe_su2Exp3_eq_exp_pauli, hG]; rfl
private theorem exp_half_I_pm (θ : ℝ) :
    Complex.exp ((θ / 2 : ℝ) * Complex.I) = Real.cos (θ / 2) + Real.sin (θ / 2) * Complex.I ∧
    Complex.exp (-((θ / 2 : ℝ) * Complex.I)) = Real.cos (θ / 2) - Real.sin (θ / 2) * Complex.I :=
  ⟨by simpa using Complex.exp_mul_I (θ / 2), by
    rw [show -((θ / 2 : ℝ) * Complex.I) = ((-(θ / 2) : ℝ) : ℂ) * Complex.I by push_cast; ring]
    simpa [Real.cos_neg, Real.sin_neg, sub_eq_add_neg] using Complex.exp_mul_I (-(θ / 2))⟩

theorem coe_su2Exp1_eq_exp_pauli (θ : ℝ) : (su2Exp1 θ : Matrix (Fin 2) (Fin 2) ℂ) =
    NormedSpace.exp (((θ / 2 : ℝ) * Complex.I) • pauliMat 0) := by
  obtain ⟨hp, hm⟩ := exp_half_I_pm θ
  refine coe_su2Exp_of_conj θ (su2Exp1 θ) 0 !![1, 1; 1, -1] ((2⁻¹ : ℂ) • !![1, 1; 1, -1]) ?_ ?_ ?_
  · ext i j; revert i j; simp [Matrix.mul_apply, Fin.sum_univ_two]; norm_num
  · ext i j; revert i j; simp [pauliMat_two, pauliMat_zero, Matrix.mul_apply, Fin.sum_univ_two]
    norm_num
  · ext i j; revert i j; simp only [Fin.forall_fin_two, coe_su2Exp1, coe_su2Exp3,
      Matrix.mul_apply, Fin.sum_univ_two, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Matrix.diagonal_apply,
      Fin.isValue, ↓reduceIte, Fin.reduceEq, hp, hm]
    exact ⟨⟨by ring, by ring⟩, ⟨by ring, by ring⟩⟩
theorem coe_su2Exp2_eq_exp_pauli (θ : ℝ) : (su2Exp2 θ : Matrix (Fin 2) (Fin 2) ℂ) =
    NormedSpace.exp (((θ / 2 : ℝ) * Complex.I) • pauliMat 1) := by
  obtain ⟨hp, hm⟩ := exp_half_I_pm θ
  refine coe_su2Exp_of_conj θ (su2Exp2 θ) 1 !![1, 1; Complex.I, -Complex.I]
    ((2⁻¹ : ℂ) • !![1, -Complex.I; 1, Complex.I]) ?_ ?_ ?_
  · ext i j; revert i j; simp only [Fin.forall_fin_two, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.smul_apply, smul_eq_mul, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Matrix.one_apply_eq, Matrix.one_apply_ne, ne_eq, zero_ne_one,
      one_ne_zero, not_false_eq_true, Fin.isValue]
    exact ⟨⟨by ring, by ring⟩, ⟨by ring, by ring_nf; rw [Complex.I_sq]; ring⟩⟩
  · ext i j; revert i j; simp only [Fin.forall_fin_two, pauliMat_two, pauliMat_one,
      Matrix.mul_apply, Fin.sum_univ_two, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Fin.isValue]
    exact ⟨⟨by ring, by ring⟩, ⟨by ring, by ring⟩⟩
  · ext i j; revert i j; simp only [Fin.forall_fin_two, coe_su2Exp2, coe_su2Exp3,
      Matrix.mul_apply, Fin.sum_univ_two, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Matrix.diagonal_apply,
      Fin.isValue, ↓reduceIte, Fin.reduceEq, hp, hm]
    refine ⟨⟨by ring, ?_⟩, ⟨?_, ?_⟩⟩ <;> (ring_nf; rw [Complex.I_sq]; ring)

private theorem hasDerivAt_half_cos_zero :
    HasDerivAt (fun θ : ℝ ↦ (Real.cos (θ / 2) : ℂ)) 0 0 := by
  convert ((Real.hasDerivAt_cos (0 / 2)).comp 0 ((hasDerivAt_id (0 : ℝ)).div_const 2)).ofReal_comp
    using 1 <;> [ext θ; skip] <;> simp
private theorem hasDerivAt_half_sin_zero :
    HasDerivAt (fun θ : ℝ ↦ (Real.sin (θ / 2) : ℂ)) (2⁻¹ : ℂ) 0 := by
  convert ((Real.hasDerivAt_sin (0 / 2)).comp 0 ((hasDerivAt_id (0 : ℝ)).div_const 2)).ofReal_comp
    using 1 <;> [ext θ; skip] <;> simp [div_eq_mul_inv]

theorem deriv_coe_su2Exp1_entry (a b : Fin 2) :
    deriv (fun θ : ℝ ↦ (su2Exp1 θ : Matrix (Fin 2) (Fin 2) ℂ) a b) 0 =
      ((Complex.I / 2) • pauliMat 0) a b := HasDerivAt.deriv <| match a, b with
  | 0, 0 => by simpa [coe_su2Exp1, pauliMat_zero] using hasDerivAt_half_cos_zero
  | 0, 1 => by simpa [coe_su2Exp1, pauliMat_zero, div_eq_mul_inv] using
      hasDerivAt_half_sin_zero.const_mul Complex.I
  | 1, 0 => by simpa [coe_su2Exp1, pauliMat_zero, div_eq_mul_inv] using
      hasDerivAt_half_sin_zero.const_mul Complex.I
  | 1, 1 => by simpa [coe_su2Exp1, pauliMat_zero] using hasDerivAt_half_cos_zero
theorem deriv_coe_su2Exp2_entry (a b : Fin 2) :
    deriv (fun θ : ℝ ↦ (su2Exp2 θ : Matrix (Fin 2) (Fin 2) ℂ) a b) 0 =
      ((Complex.I / 2) • pauliMat 1) a b := HasDerivAt.deriv <| match a, b with
  | 0, 0 => by simpa [coe_su2Exp2, pauliMat_one] using hasDerivAt_half_cos_zero
  | 0, 1 => by
      convert hasDerivAt_half_sin_zero using 1 <;>
        [ext θ; (simp [pauliMat_one, div_eq_mul_inv]; ring_nf; simp [Complex.I_sq]; norm_num)]
      simp [coe_su2Exp2]
  | 1, 0 => by
      convert hasDerivAt_half_sin_zero.neg using 1 <;>
        [ext θ; (simp [pauliMat_one, div_eq_mul_inv]; ring_nf; simp [Complex.I_sq]; norm_num)]
      simp [coe_su2Exp2]
  | 1, 1 => by simpa [coe_su2Exp2, pauliMat_one] using hasDerivAt_half_cos_zero
theorem deriv_coe_su2Exp3_entry (a b : Fin 2) :
    deriv (fun θ : ℝ ↦ (su2Exp3 θ : Matrix (Fin 2) (Fin 2) ℂ) a b) 0 =
      ((Complex.I / 2) • pauliMat 2) a b := by
  have h0 : HasDerivAt (fun θ : ℝ ↦ ((θ / 2 : ℝ) : ℂ) * Complex.I) (Complex.I / 2) 0 := by
    convert (((hasDerivAt_id (0 : ℝ)).div_const 2).ofReal_comp).mul_const Complex.I using 1 <;>
      [ext θ; (push_cast; ring)]; simp
  exact HasDerivAt.deriv <| match a, b with
    | 0, 0 => by simpa [coe_su2Exp3, pauliMat_two] using h0.cexp
    | 0, 1 => by simpa [coe_su2Exp3, pauliMat_two] using hasDerivAt_const (0 : ℝ) (0 : ℂ)
    | 1, 0 => by simpa [coe_su2Exp3, pauliMat_two] using hasDerivAt_const (0 : ℝ) (0 : ℂ)
    | 1, 1 => by simpa [coe_su2Exp3, pauliMat_two] using h0.neg.cexp

/-! ### Spin-$l$ representation space and Möbius action -/

/-- Spin-`l` (`d = 2l`) representation space of polynomials of degree `< d + 1`. -/
abbrev SpinSpace (d : ℕ) : Type := degreeLT ℂ (d + 1)

private theorem natDegree_lt_of_mem_degreeLT {n : ℕ} {p : ℂ[X]} (hp : p ∈ degreeLT ℂ (n + 1)) :
    p.natDegree < n + 1 := by
  by_cases hp0 : p = 0
  · simp [hp0]
  · exact (natDegree_lt_iff_degree_lt hp0).mpr (by simpa using mem_degreeLT.mp hp)
private theorem spinRep_term_mem_degreeLT (d : ℕ) (g : TauCeti.SU2) {k : ℕ} (hk : k ≤ d)
    (c : ℂ) : C c * (C (su2Alpha g) * X - C (star (su2Beta g))) ^ k *
      (C (su2Beta g) * X + C (star (su2Alpha g))) ^ (d - k) ∈ degreeLT ℂ (d + 1) := by
  have hlin (a b : ℂ) : (C a * X + C b).degree ≤ (1 : WithBot ℕ) :=
    (degree_add_le _ _).trans (max_le ((degree_mul_le _ _).trans (by
      simpa using add_le_add (degree_C_le : (C a).degree ≤ 0)
        (degree_X_le : (X : ℂ[X]).degree ≤ 1)))
      ((degree_C_le : (C b).degree ≤ 0).trans (WithBot.coe_le_coe.mpr zero_le_one)))
  have hpow (a b : ℂ) (n : ℕ) : ((C a * X + C b) ^ n).degree ≤ (n : WithBot ℕ) :=
    (degree_pow_le _ n).trans (by simpa using nsmul_le_nsmul_right (hlin a b) n)
  rw [mem_degreeLT, sub_eq_add_neg, ← map_neg]
  exact ((degree_mul_le _ _).trans (add_le_add ((degree_mul_le _ _).trans
    (add_le_add degree_C_le (hpow _ _ k))) (hpow _ _ (d - k)))).trans_lt (by norm_cast; omega)

/-- Linear operator of the spin-`l` (`d = 2l`) representation on `SpinSpace d`. -/
noncomputable def spinRepLinear (d : ℕ) (g : TauCeti.SU2) : SpinSpace d →ₗ[ℂ] SpinSpace d where
  toFun ψ := ⟨∑ k ∈ Finset.range (d + 1), C (ψ.1.coeff k) *
      (C (su2Alpha g) * X - C (star (su2Beta g))) ^ k *
      (C (su2Beta g) * X + C (star (su2Alpha g))) ^ (d - k),
    Submodule.sum_mem _ fun _ hk ↦
      spinRep_term_mem_degreeLT d g (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)) _⟩
  map_add' _ _ := Subtype.ext (by
    simp only [Submodule.coe_add, coeff_add, map_add, add_mul, Finset.sum_add_distrib])
  map_smul' _ _ := Subtype.ext (by
    simp only [RingHom.id_apply, SetLike.val_smul, smul_eq_C_mul, coeff_C_mul, map_mul, mul_assoc,
      Finset.mul_sum])
theorem spinRepLinear_def (d : ℕ) (g : TauCeti.SU2) (ψ : SpinSpace d) :
    (spinRepLinear d g ψ : ℂ[X]) = ∑ k ∈ Finset.range (d + 1), C (ψ.1.coeff k) *
      (C (su2Alpha g) * X - C (star (su2Beta g))) ^ k *
      (C (su2Beta g) * X + C (star (su2Alpha g))) ^ (d - k) := (rfl)
@[simp] theorem coe_spinRepLinear_apply (d : ℕ) (g : TauCeti.SU2) (ψ : SpinSpace d) :
    (spinRepLinear d g ψ : ℂ[X]) = ∑ k ∈ Finset.range (d + 1), C (ψ.1.coeff k) *
      (C (su2Alpha g) * X - C (star (su2Beta g))) ^ k *
      (C (su2Beta g) * X + C (star (su2Alpha g))) ^ (d - k) := (rfl)
theorem coe_spinRepLinear_basis (d : ℕ) (g : TauCeti.SU2) (k : Fin (d + 1)) :
    (spinRepLinear d g (degreeLT.basis ℂ (d + 1) k) : ℂ[X]) =
      (C (su2Alpha g) * X - C (star (su2Beta g))) ^ (k : ℕ) *
        (C (su2Beta g) * X + C (star (su2Alpha g))) ^ (d - (k : ℕ)) := by
  rw [coe_spinRepLinear_apply, degreeLT.basis_val]
  exact (Finset.sum_eq_single (k : ℕ) (fun j _ hjk ↦ by simp [coeff_X_pow, hjk])
    (fun hk ↦ absurd (Finset.mem_range.mpr k.isLt) hk)).trans (by simp)

private noncomputable def linFactor : (Fin 2 → ℂ) →ₗ[ℂ] ℂ[X] where
  toFun v := C (v 0) * X + C (v 1)
  map_add' _ _ := by simp only [Pi.add_apply, map_add]; ring
  map_smul' _ _ := by
    simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul, map_mul, smul_eq_C_mul]; ring
private noncomputable def symToPolyRaw (d : ℕ) : Sym[ℂ]^d(Fin 2 → ℂ) →ₗ[ℂ] ℂ[X] :=
  SymmetricPower.lift
    ((MultilinearMap.mkPiAlgebra ℂ (Fin d) ℂ[X]).compLinearMap fun _ ↦ linFactor)
    fun e ↦ MultilinearMap.ext fun v ↦ by
      simp only [MultilinearMap.domDomCongr_apply, MultilinearMap.compLinearMap_apply,
        MultilinearMap.mkPiAlgebra_apply]; exact Equiv.prod_comp e fun j ↦ linFactor (v j)
private theorem exists_fin_two_of_weightBasis (d : ℕ) (k : Fin (d + 1)) :
    ∃ f : Fin d → Fin 2,
      (TauCeti.SU2.weightBasis d k = ⨂ₛ[ℂ] j, Pi.basisFun ℂ (Fin 2) (f j)) ∧
      (Finset.univ.filter fun j ↦ f j = 0).card = (k : ℕ) ∧
      (Finset.univ.filter fun j ↦ ¬f j = 0).card = d - (k : ℕ) := by
  obtain ⟨f, hf⟩ := Sym.ofFn_surjective ((TauCeti.symFinTwoEquiv d).symm k)
  have hc0 : (Finset.univ.filter fun j ↦ f j = 0).card = (k : ℕ) := by
    rw [← Sym.count_coe_ofFn, hf, TauCeti.coe_symFinTwoEquiv_symm_apply]
    simp [Multiset.count_replicate]
  have hc1 : (Finset.univ.filter fun j ↦ ¬f j = 0).card = d - (k : ℕ) := by
    have hadd := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin d)))
      (p := fun j ↦ f j = 0); rw [hc0, Finset.card_fin] at hadd; omega
  exact ⟨f, by rw [TauCeti.SU2.weightBasis_apply, ← hf, Module.Basis.symmetricPower_apply,
    SymmetricPower.tprodOfSym_ofFn], hc0, hc1⟩
private theorem prod_fin_two_split {d : ℕ} {f : Fin d → Fin 2} {k : ℕ}
    (hc0 : (Finset.univ.filter fun j ↦ f j = 0).card = k)
    (hc1 : (Finset.univ.filter fun j ↦ ¬f j = 0).card = d - k) (g : Fin 2 → ℂ[X]) :
    (∏ j : Fin d, g (f j)) = g 0 ^ k * g 1 ^ (d - k) := by
  rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun j ↦ f j = 0)]; congr 1
  · rw [← hc0, ← Finset.prod_const]
    exact Finset.prod_congr rfl fun j hj ↦ by rw [(Finset.mem_filter.mp hj).2]
  · rw [← hc1, ← Finset.prod_const]
    exact Finset.prod_congr rfl fun j hj ↦ by
      rw [show f j = 1 from Fin.ext (by
        have := (f j).isLt; have := (Finset.mem_filter.mp hj).2; omega)]
private noncomputable def symPowerEquivSpinSpace (d : ℕ) :
    Sym[ℂ]^d(Fin 2 → ℂ) ≃ₗ[ℂ] SpinSpace d :=
  (TauCeti.SU2.weightBasis d).equiv (degreeLT.basis ℂ (d + 1)) (Equiv.refl _)
private theorem symPowerEquivSpinSpace_intertwines (d : ℕ) (g : TauCeti.SU2)
    (v : Sym[ℂ]^d(Fin 2 → ℂ)) : symPowerEquivSpinSpace d (TauCeti.SU2.symPower d g v) =
      spinRepLinear d g (symPowerEquivSpinSpace d v) := by
  have hcoe : ∀ w, (symPowerEquivSpinSpace d w : ℂ[X]) = symToPolyRaw d w := fun w ↦
    LinearMap.congr_fun ((TauCeti.SU2.weightBasis d).ext
      (f₁ := (Submodule.subtype _).comp (symPowerEquivSpinSpace d).toLinearMap)
      (f₂ := symToPolyRaw d) fun k ↦ by
      obtain ⟨f, hw, hc0, hc1⟩ := exists_fin_two_of_weightBasis d k
      have hraw : symToPolyRaw d (TauCeti.SU2.weightBasis d k) = X ^ (k : ℕ) := by
        rw [hw, symToPolyRaw, SymmetricPower.lift_tprod]
        dsimp only [MultilinearMap.compLinearMap_apply, MultilinearMap.mkPiAlgebra_apply]
        rw [prod_fin_two_split hc0 hc1 (fun i ↦ linFactor (Pi.basisFun ℂ (Fin 2) i))]
        simp [linFactor]
      dsimp only [LinearMap.comp_apply, Submodule.coe_subtype, LinearEquiv.coe_coe]
      simp [symPowerEquivSpinSpace, hraw, degreeLT.basis_val]) w
  have heq : (symPowerEquivSpinSpace d).toLinearMap.comp (TauCeti.SU2.symPower d g) =
      (spinRepLinear d g).comp (symPowerEquivSpinSpace d).toLinearMap :=
    (TauCeti.SU2.weightBasis d).ext fun k ↦ by
      apply Subtype.ext
      have hwb : symPowerEquivSpinSpace d (TauCeti.SU2.weightBasis d k) =
          degreeLT.basis ℂ (d + 1) k := by simp [symPowerEquivSpinSpace]
      dsimp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
      rw [hcoe, hwb, coe_spinRepLinear_basis]
      obtain ⟨f, hw, hc0, hc1⟩ := exists_fin_two_of_weightBasis d k
      rw [hw, TauCeti.SU2.symPower_apply_tprod, symToPolyRaw, SymmetricPower.lift_tprod]
      dsimp only [MultilinearMap.compLinearMap_apply, MultilinearMap.mkPiAlgebra_apply]
      rw [prod_fin_two_split hc0 hc1 (fun i ↦
        linFactor ((g : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ Pi.basisFun ℂ (Fin 2) i))]
      dsimp only [linFactor, LinearMap.coe_mk, AddHom.coe_mk]
      congr 2
      · rw [Pi.basisFun_apply, Matrix.mulVec_single_one, Matrix.col_apply, Matrix.col_apply,
          ← su2Alpha_def g, coe_su2_apply_one_zero g, map_neg, sub_eq_add_neg]
      · rw [Pi.basisFun_apply, Matrix.mulVec_single_one, Matrix.col_apply, Matrix.col_apply,
          ← su2Beta_def g, coe_su2_apply_one_one g]
  exact congrArg (fun f ↦ f v) heq

/-- Spin-`l` (`d = 2l`) holomorphic polynomial representation of `SU(2)`. -/
noncomputable def spinRep (d : ℕ) : Representation ℂ TauCeti.SU2 (SpinSpace d) where
  toFun := spinRepLinear d
  map_one' := LinearMap.ext fun ψ ↦ by
    have h := symPowerEquivSpinSpace_intertwines d 1 ((symPowerEquivSpinSpace d).symm ψ)
    simp only [map_one, one_apply_eq_self, LinearEquiv.apply_symm_apply] at h; exact h.symm
  map_mul' g h := LinearMap.ext fun ψ ↦ by
    have hgh := symPowerEquivSpinSpace_intertwines d (g * h) ((symPowerEquivSpinSpace d).symm ψ)
    have hg := symPowerEquivSpinSpace_intertwines d g
      (TauCeti.SU2.symPower d h ((symPowerEquivSpinSpace d).symm ψ))
    have hh := symPowerEquivSpinSpace_intertwines d h ((symPowerEquivSpinSpace d).symm ψ)
    simp only [map_mul, mul_apply_eq_comp, LinearEquiv.apply_symm_apply] at hgh hg hh
    rw [← hgh, hg, hh]; rfl
theorem spinRep_def (d : ℕ) (g : TauCeti.SU2) : spinRep d g = spinRepLinear d g := (rfl)
@[simp] theorem spinRep_apply (d : ℕ) (g : TauCeti.SU2) (ψ : SpinSpace d) :
    spinRep d g ψ = spinRepLinear d g ψ := (rfl)
theorem spinRep_one (d : ℕ) (ψ : SpinSpace d) : spinRep d 1 ψ = ψ := by simp
theorem spinRep_mul (d : ℕ) (g h : TauCeti.SU2) (ψ : SpinSpace d) :
    spinRep d (g * h) ψ = spinRep d g (spinRep d h ψ) := by simp

/-- Rational Möbius formula for `spinRep d` away from the pole `β z + conj α = 0`. -/
theorem spinRep_eval (d : ℕ) (g : TauCeti.SU2) (ψ : SpinSpace d) {z : ℂ}
    (hz : su2Beta g * z + star (su2Alpha g) ≠ 0) :
    (spinRep d g ψ).1.eval z = (su2Beta g * z + star (su2Alpha g)) ^ d *
      ψ.1.eval ((su2Alpha g * z - star (su2Beta g)) / (su2Beta g * z + star (su2Alpha g))) := by
  have hz' : z * su2Beta g + star (su2Alpha g) ≠ 0 := by simpa [mul_comm] using hz
  rw [spinRep_apply, coe_spinRepLinear_apply, ← coe_evalRingHom, map_sum,
    eval_eq_sum_range' (natDegree_lt_of_mem_degreeLT ψ.2), Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkd : k ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  simp only [coe_evalRingHom, eval_mul, eval_pow, eval_sub, eval_add, eval_C, eval_X, div_pow]
  rw [show (su2Beta g * z + star (su2Alpha g)) ^ d = (su2Beta g * z + star (su2Alpha g)) ^ k *
    (su2Beta g * z + star (su2Alpha g)) ^ (d - k) by rw [← pow_add, Nat.add_sub_of_le hkd]]
  field_simp [hz, hz']
theorem spinRep_one_eval (g : TauCeti.SU2) (ψ : SpinSpace 1) {z : ℂ}
    (hz : su2Beta g * z + star (su2Alpha g) ≠ 0) :
    (spinRep 1 g ψ).1.eval z = (su2Beta g * z + star (su2Alpha g)) *
      ψ.1.eval ((su2Alpha g * z - star (su2Beta g)) / (su2Beta g * z + star (su2Alpha g))) := by
  simpa using spinRep_eval 1 g ψ hz
theorem spinRep_su2Exp1_eval (d : ℕ) (θ : ℝ) (ψ : SpinSpace d) {z : ℂ}
    (hz : Complex.I * Real.sin (θ / 2) * z + Real.cos (θ / 2) ≠ 0) :
    (spinRep d (su2Exp1 θ) ψ).1.eval z =
      (Complex.I * Real.sin (θ / 2) * z + Real.cos (θ / 2)) ^ d *
        ψ.1.eval ((Real.cos (θ / 2) * z + Complex.I * Real.sin (θ / 2)) /
          (Complex.I * Real.sin (θ / 2) * z + Real.cos (θ / 2))) := by
  simpa only [su2Beta_su2Exp1, su2Alpha_su2Exp1, star_mul, Complex.star_def, Complex.conj_I,
    Complex.conj_ofReal, mul_neg, sub_neg_eq_add, mul_comm _ Complex.I] using
    spinRep_eval d (su2Exp1 θ) ψ (by simpa only [su2Beta_su2Exp1, su2Alpha_su2Exp1,
      Complex.star_def, Complex.conj_ofReal] using hz)
theorem spinRep_su2Exp2_eval (d : ℕ) (θ : ℝ) (ψ : SpinSpace d) {z : ℂ}
    (hz : (Real.sin (θ / 2) : ℂ) * z + Real.cos (θ / 2) ≠ 0) :
    (spinRep d (su2Exp2 θ) ψ).1.eval z =
      ((Real.sin (θ / 2) : ℂ) * z + Real.cos (θ / 2)) ^ d *
        ψ.1.eval (((Real.cos (θ / 2) : ℂ) * z - Real.sin (θ / 2)) /
          ((Real.sin (θ / 2) : ℂ) * z + Real.cos (θ / 2))) := by
  simpa only [su2Beta_su2Exp2, su2Alpha_su2Exp2, Complex.star_def, Complex.conj_ofReal] using
    spinRep_eval d (su2Exp2 θ) ψ (by simpa only [su2Beta_su2Exp2, su2Alpha_su2Exp2,
      Complex.star_def, Complex.conj_ofReal] using hz)
theorem spinRep_su2Exp3_eval (d : ℕ) (θ : ℝ) (ψ : SpinSpace d) (z : ℂ) :
    (spinRep d (su2Exp3 θ) ψ).1.eval z = Complex.exp (-(Complex.I * (d : ℂ) * θ / 2)) *
      ψ.1.eval (Complex.exp (Complex.I * θ) * z) := by
  have hstar : star (su2Alpha (su2Exp3 θ)) = Complex.exp (-((θ / 2 : ℝ) * Complex.I)) := by
    rw [su2Alpha_su2Exp3, Complex.star_def, ← Complex.exp_conj]
    simp [mul_comm, Complex.conj_ofReal, map_ofNat]
  have hz : su2Beta (su2Exp3 θ) * z + star (su2Alpha (su2Exp3 θ)) ≠ 0 := by
    rw [su2Beta_su2Exp3, zero_mul, zero_add, hstar]; exact Complex.exp_ne_zero _
  rw [spinRep_eval d (su2Exp3 θ) ψ hz, su2Beta_su2Exp3, zero_mul, zero_add, hstar,
    su2Alpha_su2Exp3, ← Complex.exp_nat_mul]
  have harg : (Complex.exp ((θ / 2 : ℝ) * Complex.I) * z - star (0 : ℂ)) /
      Complex.exp (-((θ / 2 : ℝ) * Complex.I)) = Complex.exp (Complex.I * θ) * z := by
    rw [star_zero, sub_zero, div_eq_mul_inv, ← Complex.exp_neg, neg_neg,
      mul_assoc (Complex.exp _) z _, mul_comm z _, ← mul_assoc, ← Complex.exp_add]
    congr 2; push_cast; ring
  rw [harg, show (d : ℂ) * -((θ / 2 : ℝ) * Complex.I) = -(Complex.I * (d : ℂ) * θ / 2) by
    push_cast; ring]
theorem coe_spinRep_su2Exp3 (d : ℕ) (θ : ℝ) (ψ : SpinSpace d) :
    (spinRep d (su2Exp3 θ) ψ).1 = C (Complex.exp (-(Complex.I * (d : ℂ) * θ / 2))) *
      ψ.1.comp (C (Complex.exp (Complex.I * θ)) * X) :=
  funext fun z ↦ by
    rw [spinRep_su2Exp3_eval, eval_mul, eval_C, eval_comp, eval_mul, eval_C, eval_X]

/-- Counterexample showing `exp(-i (π / 2) σ_j / 2)` differs from the stated `OPS` signs. -/
theorem erratum_ops_sign_counterexample :
    let ψ : SpinSpace 1 := degreeLT.basis ℂ 2 1
    (su2Exp3 (-(Real.pi / 2)) : Matrix (Fin 2) (Fin 2) ℂ) =
        NormedSpace.exp (-(((Real.pi / 2) / 2 : ℝ) * Complex.I) • pauliMat 2) ∧
      (spinRep 1 (su2Exp3 (-(Real.pi / 2))) ψ).1.eval 1 ≠ Complex.exp (-(Complex.I *
        (Real.pi / 2) / 2)) * ψ.1.eval (Complex.exp (Complex.I * (Real.pi / 2)) * 1) ∧
      (spinRep 1 (su2Exp1 (-(Real.pi / 2))) ψ).1.eval 0 ≠
        Complex.I * Real.sin ((Real.pi / 2) / 2) ∧
      (spinRep 1 (su2Exp2 (-(Real.pi / 2))) ψ).1.eval 0 ≠
        -(Real.sin ((Real.pi / 2) / 2) : ℂ) := by
  intro ψ
  have hψ : ψ.1 = X := by simp [ψ, degreeLT.basis_val]
  have hcos : (Real.cos (-(Real.pi / 2) / 2) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by
    rw [show -(Real.pi / 2) / 2 = -(Real.pi / 4) by ring, Real.cos_neg, Real.cos_pi_div_four]
    positivity)
  have hsqrt : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  refine ⟨by rw [coe_su2Exp3_eq_exp_pauli]; congr 1; simp [neg_div], ?_, ?_, ?_⟩
  · rw [spinRep_su2Exp3_eval, hψ, eval_X, eval_X]; intro h; have hi := congrArg Complex.im h
    rw [mul_one, mul_one, ← Complex.exp_add, ← Complex.exp_add,
      show -(Complex.I * (1 : ℕ) * ↑(-(Real.pi / 2)) / 2) + Complex.I * ↑(-(Real.pi / 2)) =
        (-(Real.pi / 4) : ℝ) * Complex.I by push_cast; ring,
      show -(Complex.I * (Real.pi / 2 : ℂ) / 2) + Complex.I * (Real.pi / 2 : ℂ) =
        (Real.pi / 4 : ℝ) * Complex.I by push_cast; ring] at hi
    simp only [Complex.exp_ofReal_mul_I_im, Real.sin_neg, Real.sin_pi_div_four] at hi; linarith
  · rw [spinRep_su2Exp1_eval _ _ _ (by simpa using hcos), hψ, eval_X]
    simp only [mul_zero, zero_add, pow_one, mul_div_cancel₀ _ hcos]
    intro h; have hi := congrArg Complex.im h
    simp only [neg_div, Real.sin_neg, show Real.pi / 2 / 2 = Real.pi / 4 by ring,
      Real.sin_pi_div_four, Complex.ofReal_neg, mul_neg, Complex.neg_im, Complex.ofReal_re,
      Complex.I_mul_im] at hi; linarith
  · rw [spinRep_su2Exp2_eval _ _ _ (by simpa using hcos), hψ, eval_X]
    simp only [mul_zero, zero_add, pow_one, mul_div_cancel₀ _ hcos]
    intro h; have hr := congrArg Complex.re h
    simp only [zero_sub, Complex.neg_re, neg_div, Real.sin_neg,
      show Real.pi / 2 / 2 = Real.pi / 4 by ring, Real.sin_pi_div_four, Complex.ofReal_neg,
      Complex.ofReal_re, neg_neg] at hr; linarith

/-! ### Global analytic sections, `symPower` equivalence, and irreducibility -/

/-- Embedding `SpinSpace d` into sections of the analytic line bundle `OnePoint.twistCore d`. -/
noncomputable def spinToSection (d : ℕ) : SpinSpace d →ₗ[ℂ] (OnePoint ℂ → ℂ) where
  toFun ψ p := ∑ k ∈ Finset.range (d + 1), ψ.1.coeff k * OnePoint.monomialSection d k p
  map_add' _ _ := by ext p; simp [add_mul, Finset.sum_add_distrib]
  map_smul' _ _ := by ext p; simp [mul_assoc, Finset.mul_sum]
theorem spinToSection_def (d : ℕ) (ψ : SpinSpace d) (p : OnePoint ℂ) :
    spinToSection d ψ p =
      ∑ k ∈ Finset.range (d + 1), ψ.1.coeff k * OnePoint.monomialSection d k p := (rfl)
@[simp] theorem spinToSection_coe (d : ℕ) (ψ : SpinSpace d) (z : ℂ) :
    spinToSection d ψ (z : OnePoint ℂ) = ψ.1.eval z := by
  rw [spinToSection_def]; simp only [OnePoint.monomialSection_coe]
  rw [← eval_eq_sum_range' (natDegree_lt_of_mem_degreeLT ψ.2)]
@[simp] theorem spinToSection_infty (d : ℕ) (ψ : SpinSpace d) :
    spinToSection d ψ (OnePoint.infty : OnePoint ℂ) = ψ.1.coeff d := by
  rw [spinToSection_def]
  exact (Finset.sum_eq_single d (fun k _ hkd ↦ by simp [OnePoint.monomialSection_infty, hkd])
    (fun hd ↦ absurd (Finset.mem_range.mpr (Nat.lt_succ_self d)) hd)).trans
    (by simp [OnePoint.monomialSection_infty])
theorem spinToSection_injective (d : ℕ) : Function.Injective (spinToSection d) := fun _ _ h ↦
  Subtype.ext (funext fun z ↦ by simpa using congrFun h (z : OnePoint ℂ))

theorem contMDiff_spinToSection (d : ℕ) (ψ : SpinSpace d) :
    ContMDiff 𝓘(ℂ) (𝓘(ℂ).prod 𝓘(ℂ)) ω
      (fun p ↦ Bundle.TotalSpace.mk' ℂ (E := (OnePoint.twistCore (𝕜 := ℂ) (d : ℤ)).Fiber) p
        (spinToSection d ψ p)) := by
  rw [OnePoint.contMDiff_section_twistCore_iff]
  have hmono (k : ℕ) (hk : k ∈ Finset.range (d + 1)) :=
    (OnePoint.contMDiff_section_twistCore_iff (𝕜 := ℂ) (d : ℤ)
      (OnePoint.monomialSection (𝕜 := ℂ) d k)).mp
      (OnePoint.contMDiff_monomialSection (𝕜 := ℂ) (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)))
  refine ⟨(contMDiffOn_finsetSum fun k hk ↦
    (contMDiffOn_const (I := 𝓘(ℂ)) (I' := 𝓘(ℂ)) (c := ψ.1.coeff k)).smul (hmono k hk).1).congr
      fun p _ ↦ by simp [spinToSection_def],
    (contMDiffOn_finsetSum fun k hk ↦
      (contMDiffOn_const (I := 𝓘(ℂ)) (I' := 𝓘(ℂ)) (c := ψ.1.coeff k)).smul (hmono k hk).2).congr
      fun p _ ↦ by simp only [spinToSection_def, Finset.mul_sum, smul_eq_mul, Pi.mul_apply]
                   exact Finset.sum_congr rfl fun k _ ↦ by ring⟩

/-- `SU(2)`-equivariant equivalence between `spinRep d` and `TauCeti.SU2.symPower d`. -/
noncomputable def spinRepEquivSymPower (d : ℕ) : (spinRep d).Equiv (TauCeti.SU2.symPower d) :=
  let φ : (TauCeti.SU2.symPower d).IntertwiningMap (spinRep d) :=
    ⟨(symPowerEquivSpinSpace d).toLinearMap, fun g ↦ LinearMap.ext fun v ↦ by
      rw [LinearMap.comp_apply, LinearMap.comp_apply, spinRep_apply]
      exact symPowerEquivSpinSpace_intertwines d g v⟩
  (Representation.Equiv.mk' φ (symPowerEquivSpinSpace d).symm
    (symPowerEquivSpinSpace d).symm_apply_apply (symPowerEquivSpinSpace d).apply_symm_apply).symm

/-- Irreducibility of `spinRep d` for every `d : ℕ`. -/
theorem isIrreducible_spinRep (d : ℕ) : Representation.IsIrreducible (spinRep d) :=
  Representation.isIrreducible_of_linearEquiv (symPowerEquivSpinSpace d)
    (fun g v ↦ symPowerEquivSpinSpace_intertwines d g v) (TauCeti.SU2.isIrreducible_symPower d)

/-! ### Spin angular momentum operators, Casimir, and ladder algebra -/

private noncomputable def diffOp (a1 a0 b2 b1 b0 : ℂ) : ℂ[X] →ₗ[ℂ] ℂ[X] where
  toFun p := (C a1 * X + C a0) * p + (C b2 * X ^ 2 + C b1 * X + C b0) * p.derivative
  map_add' _ _ := by simp only [derivative_add]; ring
  map_smul' _ _ := by simp only [RingHom.id_apply, smul_eq_C_mul, derivative_C_mul]; ring
private theorem eval_diffOp (a1 a0 b2 b1 b0 : ℂ) (p : ℂ[X]) (z : ℂ) :
    (diffOp a1 a0 b2 b1 b0 p).eval z =
      (a1 * z + a0) * p.eval z + (b2 * z ^ 2 + b1 * z + b0) * p.derivative.eval z := by
  simp [diffOp]
private theorem eval_deriv_diffOp (a1 a0 b2 b1 b0 : ℂ) (p : ℂ[X]) (z : ℂ) :
    (diffOp a1 a0 b2 b1 b0 p).derivative.eval z = a1 * p.eval z +
      (a1 * z + a0 + (2 * b2 * z + b1)) * p.derivative.eval z +
      (b2 * z ^ 2 + b1 * z + b0) * p.derivative.derivative.eval z := by
  simp only [diffOp, LinearMap.coe_mk, AddHom.coe_mk, derivative_add, derivative_mul,
    derivative_C, derivative_X, derivative_pow, eval_add, eval_mul, eval_pow, eval_one, eval_C,
    eval_X, eval_zero, Nat.cast_ofNat]; ring
private theorem linMap_poly_ext {S T : ℂ[X] →ₗ[ℂ] ℂ[X]}
    (h : ∀ p z, (S p).eval z = (T p).eval z) : S = T :=
  LinearMap.ext fun p ↦ funext fun z ↦ h p z
private theorem eval_lie_poly (S T : ℂ[X] →ₗ[ℂ] ℂ[X]) (p : ℂ[X]) (z : ℂ) :
    (⁅S, T⁆ p).eval z = (S (T p)).eval z - (T (S p)).eval z := by
  change (S (T p) - T (S p)).eval z = _; exact eval_sub _ _ z

/-- First spin angular momentum operator `l z + (1 / 2) (1 - z^2) ∂_z` on `ℂ[X]`. -/
noncomputable def spinOp1 (l : ℂ) : ℂ[X] →ₗ[ℂ] ℂ[X] := diffOp l 0 (-2⁻¹) 0 (2⁻¹)
theorem spinOp1_def (l : ℂ) (p : ℂ[X]) :
    spinOp1 l p = C l * X * p + C (2⁻¹ : ℂ) * (1 - X ^ 2) * p.derivative := by
  simp only [spinOp1, diffOp, LinearMap.coe_mk, AddHom.coe_mk, map_zero, map_neg]; ring
@[simp] theorem spinOp1_apply (l : ℂ) (p : ℂ[X]) :
    spinOp1 l p = C l * X * p + C (2⁻¹ : ℂ) * (1 - X ^ 2) * p.derivative := spinOp1_def l p

/-- Second spin angular momentum operator `-i l z + (i / 2) (1 + z^2) ∂_z` on `ℂ[X]`. -/
noncomputable def spinOp2 (l : ℂ) : ℂ[X] →ₗ[ℂ] ℂ[X] :=
  diffOp (-(Complex.I * l)) 0 (Complex.I / 2) 0 (Complex.I / 2)
theorem spinOp2_def (l : ℂ) (p : ℂ[X]) : spinOp2 l p =
    -(C (Complex.I * l) * X * p) + C (Complex.I / 2) * (1 + X ^ 2) * p.derivative := by
  simp only [spinOp2, diffOp, LinearMap.coe_mk, AddHom.coe_mk, map_zero, map_neg]; ring
@[simp] theorem spinOp2_apply (l : ℂ) (p : ℂ[X]) : spinOp2 l p =
    -(C (Complex.I * l) * X * p) + C (Complex.I / 2) * (1 + X ^ 2) * p.derivative :=
  spinOp2_def l p

/-- Third spin angular momentum operator `-l + z ∂_z` on `ℂ[X]`. -/
noncomputable def spinOp3 (l : ℂ) : ℂ[X] →ₗ[ℂ] ℂ[X] := diffOp 0 (-l) 0 1 0
theorem spinOp3_def (l : ℂ) (p : ℂ[X]) : spinOp3 l p = -(C l * p) + X * p.derivative := by
  simp only [spinOp3, diffOp, LinearMap.coe_mk, AddHom.coe_mk, map_zero, map_neg, map_one]; ring
@[simp] theorem spinOp3_apply (l : ℂ) (p : ℂ[X]) :
    spinOp3 l p = -(C l * p) + X * p.derivative := spinOp3_def l p

/-- Raising operator `2 l z - z^2 ∂_z` on `ℂ[X]`. -/
noncomputable def spinRaise (l : ℂ) : ℂ[X] →ₗ[ℂ] ℂ[X] := diffOp (2 * l) 0 (-1) 0 0
theorem spinRaise_def (l : ℂ) (p : ℂ[X]) :
    spinRaise l p = (2 : ℂ[X]) * C l * X * p - X ^ 2 * p.derivative := by
  simp only [spinRaise, diffOp, LinearMap.coe_mk, AddHom.coe_mk, map_zero, map_neg, map_one,
    map_mul, map_ofNat]; ring
@[simp] theorem spinRaise_apply (l : ℂ) (p : ℂ[X]) :
    spinRaise l p = (2 : ℂ[X]) * C l * X * p - X ^ 2 * p.derivative := spinRaise_def l p

/-- Lowering operator `∂_z` on `ℂ[X]`. -/
noncomputable def spinLower : ℂ[X] →ₗ[ℂ] ℂ[X] := diffOp 0 0 0 0 1
theorem spinLower_def (p : ℂ[X]) : spinLower p = p.derivative := by
  simp only [spinLower, diffOp, LinearMap.coe_mk, AddHom.coe_mk, map_zero, map_one]; ring
@[simp] theorem spinLower_apply (p : ℂ[X]) : spinLower p = p.derivative := spinLower_def p

theorem spinOp1_add_I_smul_spinOp2 (l : ℂ) :
    spinOp1 l + Complex.I • spinOp2 l = spinRaise l := linMap_poly_ext fun p z ↦ by
  simp only [LinearMap.add_apply, LinearMap.smul_apply, eval_add, eval_smul, smul_eq_mul,
    spinOp1, spinOp2, spinRaise, eval_diffOp]; ring_nf; simp only [Complex.I_sq]; ring
theorem spinOp1_sub_I_smul_spinOp2 (l : ℂ) :
    spinOp1 l - Complex.I • spinOp2 l = spinLower := linMap_poly_ext fun p z ↦ by
  simp only [LinearMap.sub_apply, LinearMap.smul_apply, eval_sub, eval_smul, smul_eq_mul,
    spinOp1, spinOp2, spinLower, eval_diffOp]; ring_nf; simp only [Complex.I_sq]; ring
theorem lie_spinOp1_spinOp2 (l : ℂ) : ⁅spinOp1 l, spinOp2 l⁆ = Complex.I • spinOp3 l :=
  linMap_poly_ext fun p z ↦ by
    rw [eval_lie_poly]; simp only [LinearMap.smul_apply, eval_smul, smul_eq_mul, spinOp1,
      spinOp2, spinOp3, eval_diffOp, eval_deriv_diffOp]; ring
theorem lie_spinOp2_spinOp3 (l : ℂ) : ⁅spinOp2 l, spinOp3 l⁆ = Complex.I • spinOp1 l :=
  linMap_poly_ext fun p z ↦ by
    rw [eval_lie_poly]; simp only [LinearMap.smul_apply, eval_smul, smul_eq_mul, spinOp1,
      spinOp2, spinOp3, eval_diffOp, eval_deriv_diffOp]; ring
theorem lie_spinOp3_spinOp1 (l : ℂ) : ⁅spinOp3 l, spinOp1 l⁆ = Complex.I • spinOp2 l :=
  linMap_poly_ext fun p z ↦ by
    rw [eval_lie_poly]; simp only [LinearMap.smul_apply, eval_smul, smul_eq_mul, spinOp1,
      spinOp2, spinOp3, eval_diffOp, eval_deriv_diffOp]; ring_nf; simp only [Complex.I_sq]; ring
theorem lie_spinRaise_spinLower (l : ℂ) : ⁅spinRaise l, spinLower⁆ = (2 : ℂ) • spinOp3 l :=
  linMap_poly_ext fun p z ↦ by
    rw [eval_lie_poly]; simp only [LinearMap.smul_apply, eval_smul, smul_eq_mul, spinRaise,
      spinLower, spinOp3, eval_diffOp, eval_deriv_diffOp]; ring
theorem lie_spinOp3_spinRaise (l : ℂ) : ⁅spinOp3 l, spinRaise l⁆ = spinRaise l :=
  linMap_poly_ext fun p z ↦ by
    rw [eval_lie_poly]; simp only [spinOp3, spinRaise, eval_diffOp, eval_deriv_diffOp]; ring
theorem lie_spinOp3_spinLower (l : ℂ) : ⁅spinOp3 l, spinLower⁆ = -spinLower :=
  linMap_poly_ext fun p z ↦ by
    rw [eval_lie_poly]; simp only [LinearMap.neg_apply, eval_neg, spinOp3, spinLower,
      eval_diffOp, eval_deriv_diffOp]; ring
theorem spinCasimir_eq (l : ℂ) :
    spinOp1 l ^ 2 + spinOp2 l ^ 2 + spinOp3 l ^ 2 = (l * (l + 1)) • 1 :=
  linMap_poly_ext fun p z ↦ by
    change (spinOp1 l (spinOp1 l p) + spinOp2 l (spinOp2 l p) + spinOp3 l (spinOp3 l p)).eval z =
      ((l * (l + 1)) • p).eval z
    simp only [spinOp1, spinOp2, spinOp3, eval_add, eval_smul, smul_eq_mul, eval_diffOp,
      eval_deriv_diffOp]; ring_nf; simp only [Complex.I_sq]; ring

/-! ### Restriction to `SpinSpace d` and infinitesimal generators -/

private theorem spinRaise_X_pow (l : ℂ) (k : ℕ) :
    spinRaise l (X ^ k) = C (2 * l - k) * X ^ (k + 1) := by
  simp only [spinRaise_apply, derivative_X_pow, map_sub, map_mul, map_natCast, map_ofNat]
  cases k with | zero => simp | succ k => simp; ring
private theorem spinLower_X_pow (k : ℕ) : spinLower (X ^ k) = (k : ℂ) • X ^ (k - 1) := by
  simp [spinLower_apply, derivative_X_pow, smul_eq_C_mul]
private theorem spinOp3_X_pow (l : ℂ) (k : ℕ) : spinOp3 l (X ^ k) = ((k : ℂ) - l) • X ^ k := by
  cases k with
  | zero => simp [spinOp3_apply, smul_eq_C_mul, sub_eq_neg_add]
  | succ k =>
    simp only [spinOp3_apply, derivative_X_pow, smul_eq_C_mul]
    push_cast; rw [map_sub, map_add, map_natCast, map_one]; ring
private theorem mem_degreeLT_of_span {d : ℕ} (T : ℂ[X] →ₗ[ℂ] ℂ[X])
    (hT : ∀ k < d + 1, T (X ^ k) ∈ degreeLT ℂ (d + 1)) {ψ : ℂ[X]}
    (hψ : ψ ∈ degreeLT ℂ (d + 1)) : T ψ ∈ degreeLT ℂ (d + 1) := by
  rw [degreeLT_eq_span_X_pow] at hψ
  refine Submodule.span_induction (p := fun p _ ↦ T p ∈ degreeLT ℂ (d + 1)) (fun p hp ↦ ?_)
    (by simp) (fun _ _ _ _ hx hy ↦ by rw [map_add]; exact Submodule.add_mem _ hx hy)
    (fun c _ _ hx ↦ by rw [map_smul]; exact Submodule.smul_mem _ _ hx) hψ
  simp only [Finset.mem_coe, Finset.mem_image, Finset.mem_range] at hp
  rcases hp with ⟨k, hk, rfl⟩; exact hT k hk

theorem spinRaise_mem_spinSpace (d : ℕ) {ψ : ℂ[X]} (hψ : ψ ∈ degreeLT ℂ (d + 1)) :
    spinRaise ((d : ℂ) / 2) ψ ∈ degreeLT ℂ (d + 1) :=
  mem_degreeLT_of_span _ (fun k hk ↦ by
    rw [spinRaise_X_pow]
    rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hk) with rfl | hlt
    · simp [show (2 : ℂ) * ((k : ℂ) / 2) - (k : ℂ) = 0 by ring]
    · have hC : (C (2 * ((d : ℂ) / 2) - (k : ℂ)) * X ^ (k + 1)).degree ≤
          ((k + 1 : ℕ) : WithBot ℕ) :=
        (degree_mul_le _ _).trans ((add_le_add (degree_C_le : (C _).degree ≤ 0)
          (degree_X_pow_le (k + 1))).trans (by simp))
      exact mem_degreeLT.mpr (hC.trans_lt (by exact_mod_cast Nat.succ_lt_succ hlt))) hψ
theorem spinLower_mem_spinSpace (d : ℕ) {ψ : ℂ[X]} (hψ : ψ ∈ degreeLT ℂ (d + 1)) :
    spinLower ψ ∈ degreeLT ℂ (d + 1) :=
  mem_degreeLT_of_span _ (fun k hk ↦ by
    rw [spinLower_X_pow]; exact Submodule.smul_mem _ _ (mem_degreeLT.mpr
      ((degree_X_pow_le (k - 1)).trans_lt
        (by exact_mod_cast Nat.lt_of_le_of_lt (Nat.sub_le k 1) hk)))) hψ
theorem spinOp1_mem_spinSpace (d : ℕ) {ψ : ℂ[X]} (hψ : ψ ∈ degreeLT ℂ (d + 1)) :
    spinOp1 ((d : ℂ) / 2) ψ ∈ degreeLT ℂ (d + 1) := by
  have h : spinOp1 ((d : ℂ) / 2) = (2⁻¹ : ℂ) • (spinRaise ((d : ℂ) / 2) + spinLower) := by
    rw [← spinOp1_add_I_smul_spinOp2 ((d : ℂ) / 2), ← spinOp1_sub_I_smul_spinOp2 ((d : ℂ) / 2)]
    module
  rw [h]; exact Submodule.smul_mem _ _ (Submodule.add_mem _ (spinRaise_mem_spinSpace d hψ)
    (spinLower_mem_spinSpace d hψ))
theorem spinOp2_mem_spinSpace (d : ℕ) {ψ : ℂ[X]} (hψ : ψ ∈ degreeLT ℂ (d + 1)) :
    spinOp2 ((d : ℂ) / 2) ψ ∈ degreeLT ℂ (d + 1) := by
  have hc : -(Complex.I / 2) * (2 * Complex.I) = 1 := by linear_combination -Complex.I_sq
  have h : spinOp2 ((d : ℂ) / 2) =
      (-(Complex.I / 2)) • (spinRaise ((d : ℂ) / 2) - spinLower) := by
    rw [← spinOp1_add_I_smul_spinOp2 ((d : ℂ) / 2), ← spinOp1_sub_I_smul_spinOp2 ((d : ℂ) / 2)]
    calc spinOp2 _ = (-(Complex.I / 2)) • ((2 * Complex.I) • spinOp2 ((d : ℂ) / 2)) := by
          rw [smul_smul, hc, one_smul]
      _ = _ := by congr 1; module
  rw [h]; exact Submodule.smul_mem _ _ (Submodule.sub_mem _ (spinRaise_mem_spinSpace d hψ)
    (spinLower_mem_spinSpace d hψ))
theorem spinOp3_mem_spinSpace (d : ℕ) {ψ : ℂ[X]} (hψ : ψ ∈ degreeLT ℂ (d + 1)) :
    spinOp3 ((d : ℂ) / 2) ψ ∈ degreeLT ℂ (d + 1) :=
  mem_degreeLT_of_span _ (fun k hk ↦ by
    rw [spinOp3_X_pow]; exact Submodule.smul_mem _ _
      (mem_degreeLT.mpr ((degree_X_pow_le k).trans_lt (by exact_mod_cast hk)))) hψ

/-- Restriction of `spinOp1 ((d : ℂ) / 2)` to `SpinSpace d`. -/
noncomputable def spinSpaceOp1 (d : ℕ) : SpinSpace d →ₗ[ℂ] SpinSpace d :=
  (spinOp1 ((d : ℂ) / 2)).restrict fun _ h ↦ spinOp1_mem_spinSpace d h
/-- Restriction of `spinOp2 ((d : ℂ) / 2)` to `SpinSpace d`. -/
noncomputable def spinSpaceOp2 (d : ℕ) : SpinSpace d →ₗ[ℂ] SpinSpace d :=
  (spinOp2 ((d : ℂ) / 2)).restrict fun _ h ↦ spinOp2_mem_spinSpace d h
/-- Restriction of `spinOp3 ((d : ℂ) / 2)` to `SpinSpace d`. -/
noncomputable def spinSpaceOp3 (d : ℕ) : SpinSpace d →ₗ[ℂ] SpinSpace d :=
  (spinOp3 ((d : ℂ) / 2)).restrict fun _ h ↦ spinOp3_mem_spinSpace d h
/-- Restriction of `spinRaise ((d : ℂ) / 2)` to `SpinSpace d`. -/
noncomputable def spinSpaceRaise (d : ℕ) : SpinSpace d →ₗ[ℂ] SpinSpace d :=
  (spinRaise ((d : ℂ) / 2)).restrict fun _ h ↦ spinRaise_mem_spinSpace d h
/-- Restriction of `spinLower` to `SpinSpace d`. -/
noncomputable def spinSpaceLower (d : ℕ) : SpinSpace d →ₗ[ℂ] SpinSpace d :=
  spinLower.restrict fun _ h ↦ spinLower_mem_spinSpace d h
@[simp] theorem coe_spinSpaceOp1_apply (d : ℕ) (ψ : SpinSpace d) :
    (spinSpaceOp1 d ψ : ℂ[X]) = spinOp1 ((d : ℂ) / 2) ψ.1 := (rfl)
@[simp] theorem coe_spinSpaceOp2_apply (d : ℕ) (ψ : SpinSpace d) :
    (spinSpaceOp2 d ψ : ℂ[X]) = spinOp2 ((d : ℂ) / 2) ψ.1 := (rfl)
@[simp] theorem coe_spinSpaceOp3_apply (d : ℕ) (ψ : SpinSpace d) :
    (spinSpaceOp3 d ψ : ℂ[X]) = spinOp3 ((d : ℂ) / 2) ψ.1 := (rfl)
@[simp] theorem coe_spinSpaceRaise_apply (d : ℕ) (ψ : SpinSpace d) :
    (spinSpaceRaise d ψ : ℂ[X]) = spinRaise ((d : ℂ) / 2) ψ.1 := (rfl)
@[simp] theorem coe_spinSpaceLower_apply (d : ℕ) (ψ : SpinSpace d) :
    (spinSpaceLower d ψ : ℂ[X]) = spinLower ψ.1 := (rfl)

private theorem hasDerivAt_poly_comp (p : ℂ[X]) {w : ℝ → ℂ} {w' z : ℂ}
    (hw : HasDerivAt w w' 0) (hz : w 0 = z) :
    HasDerivAt (fun θ : ℝ ↦ p.eval (w θ)) (w' * p.derivative.eval z) 0 := by
  simpa [Function.comp_def, smul_eq_mul, hz] using (p.hasDerivAt (w 0)).scomp 0 hw
private theorem hasDerivAt_spinRep_trig_eval (d : ℕ) (ψ : SpinSpace d) (z b : ℂ)
    (g : ℝ → TauCeti.SU2) (hα : ∀ θ, su2Alpha (g θ) = Real.cos (θ / 2))
    (hβ : ∀ θ, su2Beta (g θ) = b * Real.sin (θ / 2)) :
    HasDerivAt (fun θ : ℝ ↦ (spinRep d (g θ) ψ).1.eval z)
      ((d : ℂ) * (b * 2⁻¹ * z) * ψ.1.eval z +
        (-(star b * 2⁻¹) - z * (b * 2⁻¹ * z)) * ψ.1.derivative.eval z) 0 := by
  let N : ℝ → ℂ := fun θ ↦ (Real.cos (θ / 2) : ℂ) * z - star b * Real.sin (θ / 2)
  let D : ℝ → ℂ := fun θ ↦ b * Real.sin (θ / 2) * z + Real.cos (θ / 2)
  have hN : HasDerivAt N (-(star b * 2⁻¹)) 0 := by
    simpa [N] using (hasDerivAt_half_cos_zero.mul_const z).fun_sub
      (hasDerivAt_half_sin_zero.const_mul (star b))
  have hD : HasDerivAt D (b * 2⁻¹ * z) 0 := by
    simpa [D] using ((hasDerivAt_half_sin_zero.const_mul b).mul_const z).fun_add
      hasDerivAt_half_cos_zero
  have hw : HasDerivAt (fun θ : ℝ ↦ N θ / D θ) (-(star b * 2⁻¹) - z * (b * 2⁻¹ * z)) 0 := by
    convert hN.div hD (by simp [D]) using 1; simp [N, D]
  have hDd : HasDerivAt (fun θ : ℝ ↦ D θ ^ d) ((d : ℂ) * (b * 2⁻¹ * z)) 0 := by
    convert hD.pow d using 1; cases d <;> simp [D]
  have hDc : Continuous D := by dsimp [D]; fun_prop
  have hloc : (fun θ : ℝ ↦ (spinRep d (g θ) ψ).1.eval z) =ᶠ[nhds 0]
      fun θ ↦ D θ ^ d * ψ.1.eval (N θ / D θ) :=
    ((hDc.continuousAt (x := 0)).eventually_ne (y := (0 : ℂ)) (by simp [D])).mono fun θ hθ ↦ by
      have he := spinRep_eval d (g θ) ψ (by
        simpa only [hα, hβ, D, Complex.star_def, Complex.conj_ofReal] using hθ)
      dsimp only
      rw [he, hα, hβ]
      simp only [N, D, Complex.star_def, Complex.conj_ofReal, star_mul]
      rw [mul_comm (↑(Real.sin (θ / 2)) : ℂ)]
  refine ((hDd.mul (hasDerivAt_poly_comp ψ.1 (z := z) hw (by simp [N, D]))).congr_of_eventuallyEq
    hloc).congr_deriv ?_
  simp [N, D]

private theorem hasDerivAt_spinRep_su2Exp1_eval (d : ℕ) (ψ : SpinSpace d) (z : ℂ) :
    HasDerivAt (fun θ : ℝ ↦ (spinRep d (su2Exp1 θ) ψ).1.eval z)
      (Complex.I * (spinSpaceOp1 d ψ).1.eval z) 0 := by
  refine (hasDerivAt_spinRep_trig_eval d ψ z Complex.I su2Exp1 su2Alpha_su2Exp1
    su2Beta_su2Exp1).congr_deriv ?_
  simp only [coe_spinSpaceOp1_apply, spinOp1, eval_diffOp, Complex.star_def, Complex.conj_I]
  ring
private theorem hasDerivAt_spinRep_su2Exp2_eval (d : ℕ) (ψ : SpinSpace d) (z : ℂ) :
    HasDerivAt (fun θ : ℝ ↦ (spinRep d (su2Exp2 θ) ψ).1.eval z)
      (Complex.I * (spinSpaceOp2 d ψ).1.eval z) 0 := by
  refine (hasDerivAt_spinRep_trig_eval d ψ z 1 su2Exp2 su2Alpha_su2Exp2
    (fun θ ↦ by simp)).congr_deriv ?_
  simp only [coe_spinSpaceOp2_apply, spinOp2, eval_diffOp, star_one, one_mul]
  ring_nf; simp only [Complex.I_sq]; ring
private theorem hasDerivAt_spinRep_su2Exp3_eval (d : ℕ) (ψ : SpinSpace d) (z : ℂ) :
    HasDerivAt (fun θ : ℝ ↦ (spinRep d (su2Exp3 θ) ψ).1.eval z)
      (Complex.I * (spinSpaceOp3 d ψ).1.eval z) 0 := by
  have hp : HasDerivAt (fun θ : ℝ ↦ Complex.exp (-(Complex.I * (d : ℂ) * θ / 2)))
      (-(Complex.I * (d : ℂ) / 2)) 0 := by
    convert (((hasDerivAt_id (0 : ℝ)).ofReal_comp.const_mul
      (Complex.I * (d : ℂ))).div_const 2).neg.cexp using 1 <;> [ext θ; skip] <;> simp
  have ha : HasDerivAt (fun θ : ℝ ↦ Complex.exp (Complex.I * (θ : ℂ)) * z) (Complex.I * z) 0 := by
    convert ((hasDerivAt_id (0 : ℝ)).ofReal_comp.const_mul Complex.I).cexp.mul_const z using 1 <;>
      simp
  refine ((hp.mul (hasDerivAt_poly_comp ψ.1 (z := z) ha (by simp))).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun θ ↦ spinRep_su2Exp3_eval d θ ψ z)).congr_deriv ?_
  simp only [coe_spinSpaceOp3_apply, spinOp3, eval_diffOp, Complex.ofReal_zero,
    mul_zero, zero_div, neg_zero, Complex.exp_zero, one_mul]; ring

private noncomputable def evalNatCoordsEquiv (d : ℕ) :
    (Fin (d + 1) → ℂ) ≃ₗ[ℂ] (Fin (d + 1) → ℂ) :=
  let L0 : SpinSpace d →ₗ[ℂ] (Fin (d + 1) → ℂ) :=
    { toFun := fun ψ i ↦ ψ.1.eval (i : ℂ), map_add' := fun _ _ ↦ by ext; simp,
      map_smul' := fun _ _ ↦ by ext; simp }
  have hinj0 : Function.Injective L0 := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]; intro ψ hψ; by_contra hne
    have hnat : ψ.1.natDegree ≤ d := Nat.lt_succ_iff.mp (natDegree_lt_of_mem_degreeLT ψ.2)
    let s : Finset ℂ := Finset.univ.image (fun i : Fin (d + 1) ↦ (i : ℂ))
    have hsub : s.val ≤ ψ.1.roots := (Multiset.le_iff_subset s.nodup).mpr fun z hz ↦ by
      rcases Finset.mem_image.mp (Finset.mem_def.mpr hz) with ⟨i, _, rfl⟩
      exact (mem_roots (Subtype.coe_ne_coe.mpr hne)).mpr (congrFun hψ i)
    have hcard : s.card = d + 1 := by
      rw [Finset.card_image_of_injective _ fun i j hij ↦ Fin.ext (by exact_mod_cast hij),
        Finset.card_fin]
    have hle := (hcard.symm.trans_le (Multiset.card_le_card hsub)).trans (card_roots' _)
    omega
  let L := L0.comp (degreeLTEquiv ℂ (d + 1)).symm.toLinearMap
  have hinj : Function.Injective L := hinj0.comp (degreeLTEquiv ℂ (d + 1)).symm.injective
  LinearEquiv.ofBijective L ⟨hinj, L.injective_iff_surjective.mp hinj⟩

private theorem hasDerivAt_degreeLTEquiv_su2Exp {d : ℕ} (g : ℝ → TauCeti.SU2) (V ψ : SpinSpace d)
    (h : ∀ z : ℂ, HasDerivAt (fun θ : ℝ ↦ (spinRep d (g θ) ψ).1.eval z)
      (Complex.I * V.1.eval z) 0) :
    HasDerivAt (fun θ : ℝ ↦ degreeLTEquiv ℂ (d + 1) (spinRep d (g θ) ψ))
      (Complex.I • degreeLTEquiv ℂ (d + 1) V) 0 := by
  rw [← map_smul]; let E := ((evalNatCoordsEquiv d).restrictScalars ℝ).toContinuousLinearEquiv
  have hpi : HasDerivAt (fun θ : ℝ ↦ E (degreeLTEquiv ℂ (d + 1) (spinRep d (g θ) ψ)))
      (E (degreeLTEquiv ℂ (d + 1) (Complex.I • V))) 0 := hasDerivAt_pi.mpr fun i ↦ by
    have ha : ∀ v : SpinSpace d, evalNatCoordsEquiv d (degreeLTEquiv ℂ (d + 1) v) i =
        v.1.eval (i : ℂ) :=
      fun v ↦ congrArg (fun x ↦ x.1.eval (i : ℂ)) ((degreeLTEquiv ℂ (d + 1)).symm_apply_apply v)
    change HasDerivAt (fun θ ↦ evalNatCoordsEquiv d _ i) (evalNatCoordsEquiv d _ i) 0
    simpa only [ha, SetLike.val_smul, eval_smul, smul_eq_mul] using h (i : ℂ)
  simpa [Function.comp_def] using E.symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0 hpi

private theorem neg_I_smul_deriv_degreeLTEquiv_of_hasDerivAt {d : ℕ} (F : ℝ → SpinSpace d)
    (V : SpinSpace d)
    (h : HasDerivAt (fun θ : ℝ ↦ degreeLTEquiv ℂ (d + 1) (F θ))
      (Complex.I • degreeLTEquiv ℂ (d + 1) V) 0) :
    (-Complex.I) • (degreeLTEquiv ℂ (d + 1)).symm
      (deriv (fun θ : ℝ ↦ degreeLTEquiv ℂ (d + 1) (F θ)) 0) = V := by
  rw [h.deriv, map_smul, smul_smul]; simp

theorem hasDerivAt_degreeLTEquiv_spinRep_su2Exp1 (d : ℕ) (ψ : SpinSpace d) :
    HasDerivAt (fun θ : ℝ ↦ degreeLTEquiv ℂ (d + 1) (spinRep d (su2Exp1 θ) ψ))
      (Complex.I • degreeLTEquiv ℂ (d + 1) (spinSpaceOp1 d ψ)) 0 :=
  hasDerivAt_degreeLTEquiv_su2Exp su2Exp1 _ ψ (hasDerivAt_spinRep_su2Exp1_eval d ψ)
theorem hasDerivAt_degreeLTEquiv_spinRep_su2Exp2 (d : ℕ) (ψ : SpinSpace d) :
    HasDerivAt (fun θ : ℝ ↦ degreeLTEquiv ℂ (d + 1) (spinRep d (su2Exp2 θ) ψ))
      (Complex.I • degreeLTEquiv ℂ (d + 1) (spinSpaceOp2 d ψ)) 0 :=
  hasDerivAt_degreeLTEquiv_su2Exp su2Exp2 _ ψ (hasDerivAt_spinRep_su2Exp2_eval d ψ)
theorem hasDerivAt_degreeLTEquiv_spinRep_su2Exp3 (d : ℕ) (ψ : SpinSpace d) :
    HasDerivAt (fun θ : ℝ ↦ degreeLTEquiv ℂ (d + 1) (spinRep d (su2Exp3 θ) ψ))
      (Complex.I • degreeLTEquiv ℂ (d + 1) (spinSpaceOp3 d ψ)) 0 :=
  hasDerivAt_degreeLTEquiv_su2Exp su2Exp3 _ ψ (hasDerivAt_spinRep_su2Exp3_eval d ψ)
theorem neg_I_smul_deriv_degreeLTEquiv_spinRep_su2Exp1 (d : ℕ) (ψ : SpinSpace d) :
    (-Complex.I) • (degreeLTEquiv ℂ (d + 1)).symm
      (deriv (fun θ : ℝ ↦ degreeLTEquiv ℂ (d + 1) (spinRep d (su2Exp1 θ) ψ)) 0) =
      spinSpaceOp1 d ψ :=
  neg_I_smul_deriv_degreeLTEquiv_of_hasDerivAt _ _ (hasDerivAt_degreeLTEquiv_spinRep_su2Exp1 d ψ)
theorem neg_I_smul_deriv_degreeLTEquiv_spinRep_su2Exp2 (d : ℕ) (ψ : SpinSpace d) :
    (-Complex.I) • (degreeLTEquiv ℂ (d + 1)).symm
      (deriv (fun θ : ℝ ↦ degreeLTEquiv ℂ (d + 1) (spinRep d (su2Exp2 θ) ψ)) 0) =
      spinSpaceOp2 d ψ :=
  neg_I_smul_deriv_degreeLTEquiv_of_hasDerivAt _ _ (hasDerivAt_degreeLTEquiv_spinRep_su2Exp2 d ψ)
theorem neg_I_smul_deriv_degreeLTEquiv_spinRep_su2Exp3 (d : ℕ) (ψ : SpinSpace d) :
    (-Complex.I) • (degreeLTEquiv ℂ (d + 1)).symm
      (deriv (fun θ : ℝ ↦ degreeLTEquiv ℂ (d + 1) (spinRep d (su2Exp3 θ) ψ)) 0) =
      spinSpaceOp3 d ψ :=
  neg_I_smul_deriv_degreeLTEquiv_of_hasDerivAt _ _ (hasDerivAt_degreeLTEquiv_spinRep_su2Exp3 d ψ)

/-! ### Orthonormal basis and ladder matrix elements -/

/-- Normalized monomial basis `z^{l+j} / √((l+j)!(l-j)!)` (`k = l + j`) of `SpinSpace d`. -/
noncomputable def spinBasis (d : ℕ) : Module.Basis (Fin (d + 1)) ℂ (SpinSpace d) :=
  (degreeLT.basis ℂ (d + 1)).unitsSMul fun k ↦
    Units.mk0 ((Real.sqrt (((k : ℕ).factorial * (d - (k : ℕ)).factorial : ℕ) : ℝ))⁻¹ : ℂ)
      (inv_ne_zero (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr
        (Nat.cast_pos.mpr (Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)))).ne'))
theorem spinBasis_def (d : ℕ) (k : Fin (d + 1)) :
    spinBasis d k = ((Real.sqrt (((k : ℕ).factorial *
      (d - (k : ℕ)).factorial : ℕ) : ℝ))⁻¹ : ℂ) • degreeLT.basis ℂ (d + 1) k := by
  rw [spinBasis, Module.Basis.unitsSMul_apply]; rfl
@[simp] theorem spinBasis_val (d : ℕ) (k : Fin (d + 1)) :
    (spinBasis d k : ℂ[X]) = ((Real.sqrt (((k : ℕ).factorial *
      (d - (k : ℕ)).factorial : ℕ) : ℝ))⁻¹ : ℂ) • X ^ (k : ℕ) := by
  rw [spinBasis_def, SetLike.val_smul, degreeLT.basis_val]
theorem spinBasis_repr_apply (d : ℕ) (ψ : SpinSpace d) (k : Fin (d + 1)) :
    (spinBasis d).repr ψ k =
      (Real.sqrt (((k : ℕ).factorial * (d - (k : ℕ)).factorial : ℕ) : ℝ) : ℂ) * ψ.1.coeff k := by
  rw [spinBasis, Module.Basis.repr_unitsSMul, degreeLT.basis_repr, Units.smul_def]; simp

theorem spinSpaceOp3_spinBasis (d : ℕ) (k : Fin (d + 1)) :
    spinSpaceOp3 d (spinBasis d k) = ((k : ℂ) - (d : ℂ) / 2) • spinBasis d k := by
  apply Subtype.ext; rw [coe_spinSpaceOp3_apply, spinBasis_val, map_smul, spinOp3_X_pow,
    SetLike.val_smul, spinBasis_val, smul_comm]
theorem spinSpaceRaise_spinBasis_last (d : ℕ) :
    spinSpaceRaise d (spinBasis d (Fin.last d)) = 0 := by
  apply Subtype.ext; rw [coe_spinSpaceRaise_apply, spinBasis_val, map_smul, spinRaise_X_pow]
  simp [show (2 : ℂ) * ((d : ℂ) / 2) - (d : ℂ) = 0 by ring]
theorem spinSpaceLower_spinBasis_zero (d : ℕ) : spinSpaceLower d (spinBasis d 0) = 0 := by
  apply Subtype.ext; rw [coe_spinSpaceLower_apply, spinBasis_val, map_smul, spinLower_X_pow]; simp

private theorem spinBasis_ladder_poly_eq {a b c d' m : ℕ} (hb : 0 < b) (hd' : 0 < d')
    (hnat : a * b = c ^ 2 * d') :
    ((Real.sqrt (b : ℝ))⁻¹ : ℂ) • ((c : ℂ) • (X ^ m : ℂ[X])) =
      (Real.sqrt (a : ℝ) : ℂ) • (((Real.sqrt (d' : ℝ))⁻¹ : ℂ) • (X ^ m : ℂ[X])) := by
  have hsq : Real.sqrt (a : ℝ) * Real.sqrt (b : ℝ) = (c : ℝ) * Real.sqrt (d' : ℝ) := by
    rw [← Real.sqrt_mul (Nat.cast_nonneg _)]
    conv_rhs => rw [← Real.sqrt_sq (Nat.cast_nonneg _), ← Real.sqrt_mul (sq_nonneg _)]
    congr 1; exact_mod_cast hnat
  have ha0 : Real.sqrt (b : ℝ) ≠ 0 := Real.sqrt_ne_zero'.mpr (Nat.cast_pos.mpr hb)
  have hd0 : Real.sqrt (d' : ℝ) ≠ 0 := Real.sqrt_ne_zero'.mpr (Nat.cast_pos.mpr hd')
  have hR : (Real.sqrt (b : ℝ))⁻¹ * (c : ℝ) = Real.sqrt (a : ℝ) * (Real.sqrt (d' : ℝ))⁻¹ := by
    field_simp [ha0, hd0]; linarith [hsq]
  rw [smul_eq_C_mul, smul_eq_C_mul, smul_eq_C_mul, smul_eq_C_mul, ← mul_assoc, ← mul_assoc,
    ← map_mul, ← map_mul]; congr 2; exact_mod_cast hR

theorem spinSpaceRaise_spinBasis_of_lt (d : ℕ) {k : Fin (d + 1)} (hk : (k : ℕ) < d) :
    spinSpaceRaise d (spinBasis d k) =
      (Real.sqrt ((((k : ℕ) + 1) * (d - (k : ℕ)) : ℕ) : ℝ) : ℂ) •
        spinBasis d ⟨(k : ℕ) + 1, Nat.succ_lt_succ hk⟩ := by
  apply Subtype.ext; rw [coe_spinSpaceRaise_apply, spinBasis_val, map_smul, spinRaise_X_pow,
    SetLike.val_smul, spinBasis_val]; dsimp only
  rw [show (2 : ℂ) * ((d : ℂ) / 2) - (k : ℂ) = ((d - (k : ℕ) : ℕ) : ℂ) by
    rw [Nat.cast_sub hk.le]; ring, ← smul_eq_C_mul]
  refine spinBasis_ladder_poly_eq (Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _))
    (Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)) ?_
  have h1 : d - (k : ℕ) = (d - ((k : ℕ) + 1)) + 1 := by omega
  have hfac : (d - (k : ℕ)).factorial = (d - (k : ℕ)) * (d - ((k : ℕ) + 1)).factorial := by
    conv_lhs => rw [h1, Nat.factorial_succ, ← h1]
  rw [Nat.factorial_succ (k : ℕ), hfac]; ring

theorem spinSpaceLower_spinBasis_of_pos (d : ℕ) {k : Fin (d + 1)} (hk : 0 < (k : ℕ)) :
    spinSpaceLower d (spinBasis d k) =
      (Real.sqrt (((d - (k : ℕ) + 1) * (k : ℕ) : ℕ) : ℝ) : ℂ) •
        spinBasis d ⟨(k : ℕ) - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) k.isLt⟩ := by
  apply Subtype.ext; rw [coe_spinSpaceLower_apply, spinBasis_val, map_smul, spinLower_X_pow,
    SetLike.val_smul, spinBasis_val]; dsimp only
  refine spinBasis_ladder_poly_eq (Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _))
    (Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)) ?_
  have h1 : (k : ℕ) = ((k : ℕ) - 1) + 1 := by omega
  have h2 : d - ((k : ℕ) - 1) = (d - (k : ℕ)) + 1 := by omega
  have hfac1 : (k : ℕ).factorial = (k : ℕ) * ((k : ℕ) - 1).factorial := by
    conv_lhs => rw [h1, Nat.factorial_succ, ← h1]
  have hfac2 : (d - ((k : ℕ) - 1)).factorial = (d - (k : ℕ) + 1) * (d - (k : ℕ)).factorial := by
    rw [h2, Nat.factorial_succ]
  rw [hfac1, hfac2]; ring

end Papers.arxiv_2504_16426
