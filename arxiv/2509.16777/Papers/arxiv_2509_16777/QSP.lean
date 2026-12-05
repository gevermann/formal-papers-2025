module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seonggeun Park, "Explicit Quantum Circuits
   for Simulating Linear Differential Equations via Dilation", arXiv:2509.16777,
   https://arxiv.org/abs/2509.16777. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Circuit.Quantum.GateMatrix
public import CslibFrontier.Foundations.Quantum.Pauli
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Complex.Arg
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Single-Qubit Gates and Complex `SU(2)` Quantum Signal Processing (Section 4.1)

Formalization of standard single-qubit rotation and phase gates (`rzGate`, `ryGate`, `phaseGate`),
complex `SU(2)` Quantum Signal Processing (`qsp_complex_exists`), and exact phase conversion to
reflection-convention QSVT (`qspSeqW_to_qsvtSeqR`) used in Section 4 of `arXiv:2509.16777`.
-/

public section

open Matrix Polynomial
open scoped BigOperators

namespace Papers.arxiv_2509_16777

section SingleQubitGates

/-- Single-qubit Pauli-`Z` rotation `R_Z(θ) = exp(-i (θ/2) Z) = diag(e^{-iθ/2}, e^{iθ/2})`. -/
noncomputable def rzGate (θ : ℝ) : Matrix Bool Bool ℂ :=
  Matrix.diagonal fun b ↦ Complex.exp (Complex.I * ((if b then θ / 2 else -(θ / 2) : ℝ) : ℂ))

/-- Entrywise formula for `rzGate`. -/
theorem rzGate_apply (θ : ℝ) (a b : Bool) :
    rzGate θ a b =
      if a = b then Complex.exp (Complex.I * ((if a then θ / 2 else -(θ / 2) : ℝ) : ℂ)) else 0 := by
  by_cases hab : a = b
  · subst hab; simp [rzGate]
  · simp [rzGate, hab]

/-- `R_Z(θ)` is unitary for every `θ : ℝ`. -/
theorem rzGate_mem_unitaryGroup (θ : ℝ) : rzGate θ ∈ Matrix.unitaryGroup Bool ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  ext a b
  cases a <;> cases b <;>
    simp only [rzGate_apply, Matrix.mul_apply, Fintype.sum_bool, Matrix.star_apply,
      Matrix.one_apply, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte, map_zero, mul_zero,
      zero_mul, add_zero, zero_add, Complex.star_def, ← Complex.exp_conj, map_mul, Complex.conj_I,
      Complex.conj_ofReal, ← Complex.exp_add]
  · have : Complex.I * ((-(θ / 2) : ℝ) : ℂ) + -Complex.I * ((-(θ / 2) : ℝ) : ℂ) = 0 := by ring
    rw [this, Complex.exp_zero]
  · have : Complex.I * ((θ / 2 : ℝ) : ℂ) + -Complex.I * ((θ / 2 : ℝ) : ℂ) = 0 := by ring
    rw [this, Complex.exp_zero]

/-- Conjugating `R_Z(θ)` by `X` flips the rotation angle: `X R_Z(θ) X = R_Z(-θ)`. -/
theorem pauliX_mul_rzGate_mul_pauliX (θ : ℝ) :
    Cslib.Quantum.pauliX * rzGate θ * Cslib.Quantum.pauliX = rzGate (-θ) := by
  ext a b
  cases a <;> cases b <;>
    simp [Matrix.mul_apply, Cslib.Quantum.pauliX_apply, rzGate_apply, neg_div]

/-- `R_Z(θ₁) * R_Z(θ₂) = R_Z(θ₁ + θ₂)`. -/
theorem rzGate_mul_rzGate (θ₁ θ₂ : ℝ) : rzGate θ₁ * rzGate θ₂ = rzGate (θ₁ + θ₂) := by
  ext a b
  cases a <;> cases b <;>
    simp [Matrix.mul_apply, rzGate_apply, ← Complex.exp_add] <;>
    congr 1 <;> ring

/-- Single-qubit Pauli-`Y` rotation `R_Y(θ) = [[cos(θ/2), -sin(θ/2)], [sin(θ/2), cos(θ/2)]]`. -/
noncomputable def ryGate (θ : ℝ) : Matrix Bool Bool ℂ :=
  Matrix.of fun a b ↦ match a, b with
    | false, false => (Real.cos (θ / 2) : ℂ)
    | false, true  => (-(Real.sin (θ / 2)) : ℂ)
    | true,  false => (Real.sin (θ / 2) : ℂ)
    | true,  true  => (Real.cos (θ / 2) : ℂ)

/-- Entrywise formulas for `ryGate`. -/
theorem ryGate_false_false (θ : ℝ) : ryGate θ false false = (Real.cos (θ / 2) : ℂ) := by
  unfold ryGate; rfl

theorem ryGate_false_true (θ : ℝ) : ryGate θ false true = (-(Real.sin (θ / 2)) : ℂ) := by
  unfold ryGate; rfl

theorem ryGate_true_false (θ : ℝ) : ryGate θ true false = (Real.sin (θ / 2) : ℂ) := by
  unfold ryGate; rfl

theorem ryGate_true_true (θ : ℝ) : ryGate θ true true = (Real.cos (θ / 2) : ℂ) := by
  unfold ryGate; rfl

/-- `R_Y(θ)` is unitary for every `θ : ℝ`. -/
theorem ryGate_mem_unitaryGroup (θ : ℝ) : ryGate θ ∈ Matrix.unitaryGroup Bool ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  ext a b
  have hsc : (Real.cos (θ / 2) : ℂ) * (Real.cos (θ / 2) : ℂ) +
      (Real.sin (θ / 2) : ℂ) * (Real.sin (θ / 2) : ℂ) = 1 := by
    exact_mod_cast (by rw [← sq, ← sq, Real.cos_sq_add_sin_sq] :
      Real.cos (θ / 2) * Real.cos (θ / 2) + Real.sin (θ / 2) * Real.sin (θ / 2) = 1)
  cases a <;> cases b <;>
    simp only [Matrix.mul_apply, Fintype.sum_bool, Matrix.star_apply, Matrix.one_apply,
      ryGate, Matrix.of_apply, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte,
      Complex.star_def, map_neg, Complex.conj_ofReal]
  · linear_combination hsc
  · ring
  · ring
  · linear_combination hsc

/-- Single-qubit phase gate `P(θ) = diag(1, e^{iθ})`. -/
noncomputable def phaseGate (θ : ℝ) : Matrix Bool Bool ℂ :=
  Matrix.diagonal fun b ↦ if b then Complex.exp (Complex.I * (θ : ℂ)) else 1

/-- Entrywise formula for `phaseGate`. -/
theorem phaseGate_apply (θ : ℝ) (a b : Bool) :
    phaseGate θ a b =
      if a = b then (if a then Complex.exp (Complex.I * (θ : ℂ)) else 1) else 0 := by
  by_cases hab : a = b
  · subst hab; simp [phaseGate]
  · simp [phaseGate, hab]

/-- `P(θ)` is unitary for every `θ : ℝ`. -/
theorem phaseGate_mem_unitaryGroup (θ : ℝ) : phaseGate θ ∈ Matrix.unitaryGroup Bool ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  ext a b
  cases a <;> cases b <;>
    simp [phaseGate_apply, Matrix.mul_apply, ← Complex.exp_conj, ← Complex.exp_add]

/-- Relation between `R_Z(θ)` and `P(θ)`: `R_Z(θ) = e^{-iθ/2} P(θ)`. -/
theorem rzGate_eq_phase_smul_phaseGate (θ : ℝ) :
    rzGate θ = Complex.exp (-Complex.I * ((θ / 2 : ℝ) : ℂ)) • phaseGate θ := by
  ext a b
  cases a <;> cases b <;>
    simp [rzGate_apply, phaseGate_apply, ← Complex.exp_add]
  congr 1; ring

/-- `Cslib.Quantum.Gate.hadamardMatrix` is unitary on `Bool`. -/
theorem hadamardMatrix_mem_unitaryGroup :
    Cslib.Quantum.Gate.hadamardMatrix ∈ Matrix.unitaryGroup Bool ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  ext a b
  have hsq : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = (2 : ℂ)⁻¹ := by
    have h : ((Real.sqrt 2)⁻¹ : ℝ) * (Real.sqrt 2)⁻¹ = (2 : ℝ)⁻¹ := by
      rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]
    have hc := congrArg Complex.ofReal h
    simpa using hc
  cases a <;> cases b <;>
    simp only [Matrix.mul_apply, Fintype.sum_bool, Matrix.star_apply, Matrix.one_apply,
      Cslib.Quantum.Gate.hadamardMatrix, Bool.false_eq_true, Bool.true_eq_false,
      Bool.and_self, Bool.and_false, Bool.false_and, ↓reduceIte,
      Complex.star_def, map_mul, map_neg, map_one, Complex.conj_ofReal]
  · linear_combination 2 * hsq
  · ring
  · ring
  · linear_combination 2 * hsq

end SingleQubitGates

/-! ### Complex `SU(2)` QSP and reflection-convention QSVT -/

section ComplexQSP

/-- Standard `W(x)` QSP signal operator `[[x, i√(1-x²)], [i√(1-x²), x]]`. -/
noncomputable def qspSignalW (x : ℝ) : Matrix Bool Bool ℂ :=
  Matrix.of fun a b ↦ match a, b with
    | false, false => (x : ℂ)
    | false, true  => Complex.I * (Real.sqrt (1 - x ^ 2) : ℂ)
    | true,  false => Complex.I * (Real.sqrt (1 - x ^ 2) : ℂ)
    | true,  true  => (x : ℂ)

/-- Reflection-convention QSVT signal operator `R(x) = [[x, √(1-x²)], [√(1-x²), -x]]`. -/
noncomputable def qspSignalR (x : ℝ) : Matrix Bool Bool ℂ :=
  Matrix.of fun a b ↦ match a, b with
    | false, false => (x : ℂ)
    | false, true  => (Real.sqrt (1 - x ^ 2) : ℂ)
    | true,  false => (Real.sqrt (1 - x ^ 2) : ℂ)
    | true,  true  => (-(x : ℂ))

/-- Entrywise formulas for `qspSignalR`. -/
theorem qspSignalR_false_false (x : ℝ) : qspSignalR x false false = (x : ℂ) := by
  unfold qspSignalR; rfl

theorem qspSignalR_false_true (x : ℝ) :
    qspSignalR x false true = (Real.sqrt (1 - x ^ 2) : ℂ) := by
  unfold qspSignalR; rfl

theorem qspSignalR_true_false (x : ℝ) :
    qspSignalR x true false = (Real.sqrt (1 - x ^ 2) : ℂ) := by
  unfold qspSignalR; rfl

theorem qspSignalR_true_true (x : ℝ) : qspSignalR x true true = (-(x : ℂ)) := by
  unfold qspSignalR; rfl

/-- `R(x)` is Hermitian for every `x : ℝ`. -/
theorem qspSignalR_isHermitian (x : ℝ) : (qspSignalR x).IsHermitian := by
  ext a b
  cases a <;> cases b <;>
    simp [Matrix.conjTranspose_apply, qspSignalR_false_false, qspSignalR_false_true,
      qspSignalR_true_false, qspSignalR_true_true]

/-- `W(x)` is unitary for `x ∈ [-1, 1]`. -/
theorem qspSignalW_mem_unitaryGroup {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    qspSignalW x ∈ Matrix.unitaryGroup Bool ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  have h1 : 0 ≤ 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
  have hsq : (Real.sqrt (1 - x ^ 2) : ℂ) * (Real.sqrt (1 - x ^ 2) : ℂ) = 1 - (x : ℂ) ^ 2 := by
    have hc := congrArg Complex.ofReal (Real.mul_self_sqrt h1)
    simpa using hc
  ext a b
  cases a <;> cases b <;>
    simp only [Matrix.mul_apply, Fintype.sum_bool, Matrix.star_apply, Matrix.one_apply,
      qspSignalW, Matrix.of_apply, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte,
      Complex.star_def, map_mul, Complex.conj_I, Complex.conj_ofReal]
  · linear_combination hsq - (Real.sqrt (1 - x ^ 2) : ℂ) ^ 2 * Complex.I_sq
  · ring
  · ring
  · linear_combination hsq - (Real.sqrt (1 - x ^ 2) : ℂ) ^ 2 * Complex.I_sq

/-- `R(x)` is unitary for `x ∈ [-1, 1]`. -/
theorem qspSignalR_mem_unitaryGroup {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    qspSignalR x ∈ Matrix.unitaryGroup Bool ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  have h1 : 0 ≤ 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
  have hsq : (Real.sqrt (1 - x ^ 2) : ℂ) * (Real.sqrt (1 - x ^ 2) : ℂ) = 1 - (x : ℂ) ^ 2 := by
    have hc := congrArg Complex.ofReal (Real.mul_self_sqrt h1)
    simpa using hc
  ext a b
  cases a <;> cases b <;>
    simp only [Matrix.mul_apply, Fintype.sum_bool, Matrix.star_apply, Matrix.one_apply,
      qspSignalR, Matrix.of_apply, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte,
      Complex.star_def, map_neg, Complex.conj_ofReal]
  · linear_combination hsq
  · ring
  · ring
  · linear_combination hsq

/-- `R(x)` equals `(-i) · e^{i(π/4) Z} W(x) e^{i(π/4) Z}`. -/
theorem qspSignalR_eq_mul_qspSignalW (x : ℝ) :
    qspSignalR x =
      (-Complex.I) • (rzGate (-(Real.pi / 2)) * qspSignalW x * rzGate (-(Real.pi / 2))) := by
  have hpi : Complex.exp (Complex.I * ((Real.pi / 4 : ℝ) : ℂ)) *
      Complex.exp (Complex.I * ((Real.pi / 4 : ℝ) : ℂ)) = Complex.I := by
    rw [← Complex.exp_add]
    have harg : Complex.I * ((Real.pi / 4 : ℝ) : ℂ) + Complex.I * ((Real.pi / 4 : ℝ) : ℂ) =
        (Real.pi : ℂ) / 2 * Complex.I := by push_cast; ring
    rw [harg, Complex.exp_pi_div_two_mul_I]
  have hnpi : Complex.exp (Complex.I * ((-(Real.pi / 4) : ℝ) : ℂ)) *
      Complex.exp (Complex.I * ((-(Real.pi / 4) : ℝ) : ℂ)) = -Complex.I := by
    rw [← Complex.exp_add]
    have harg : Complex.I * ((-(Real.pi / 4) : ℝ) : ℂ) + Complex.I * ((-(Real.pi / 4) : ℝ) : ℂ) =
        -((Real.pi : ℂ) / 2 * Complex.I) := by push_cast; ring
    rw [harg, Complex.exp_neg, Complex.exp_pi_div_two_mul_I, Complex.inv_I]
  have hcancel : Complex.exp (Complex.I * ((Real.pi / 4 : ℝ) : ℂ)) *
      Complex.exp (Complex.I * ((-(Real.pi / 4) : ℝ) : ℂ)) = 1 := by
    rw [← Complex.exp_add]
    have harg : Complex.I * ((Real.pi / 4 : ℝ) : ℂ) +
        Complex.I * ((-(Real.pi / 4) : ℝ) : ℂ) = 0 := by
      push_cast; ring
    rw [harg, Complex.exp_zero]
  have ha1 : -(Real.pi / 2) / 2 = -(Real.pi / 4) := by ring
  have ha2 : -(-(Real.pi / 2) / 2) = Real.pi / 4 := by ring
  ext a b
  cases a <;> cases b <;>
    simp only [qspSignalR, qspSignalW, Matrix.smul_apply, Matrix.mul_apply, rzGate_apply,
      Matrix.of_apply, Fintype.sum_bool, smul_eq_mul, Bool.false_eq_true, Bool.true_eq_false,
      ↓reduceIte, mul_zero, zero_mul, add_zero, zero_add]
  · rw [ha2]
    calc (x : ℂ) = (-Complex.I) * (Complex.I * (x : ℂ)) := by
          rw [neg_mul, ← mul_assoc, Complex.I_mul_I]; ring
      _ = (-Complex.I) * (Complex.exp (Complex.I * ((Real.pi / 4 : ℝ) : ℂ)) *
            (x : ℂ) * Complex.exp (Complex.I * ((Real.pi / 4 : ℝ) : ℂ))) := by
          linear_combination -(-Complex.I) * (x : ℂ) * hpi
  · rw [ha2, ha1]
    calc (Real.sqrt (1 - x ^ 2) : ℂ)
        = (-Complex.I) * (Complex.I * (Real.sqrt (1 - x ^ 2) : ℂ) * 1) := by
          rw [mul_one, neg_mul, ← mul_assoc, Complex.I_mul_I]; ring
      _ = (-Complex.I) * (Complex.exp (Complex.I * ((Real.pi / 4 : ℝ) : ℂ)) *
            (Complex.I * (Real.sqrt (1 - x ^ 2) : ℂ)) *
            Complex.exp (Complex.I * ((-(Real.pi / 4) : ℝ) : ℂ))) := by
          linear_combination -(-Complex.I) * (Complex.I * (Real.sqrt (1 - x ^ 2) : ℂ)) * hcancel
  · rw [ha2, ha1]
    calc (Real.sqrt (1 - x ^ 2) : ℂ)
        = (-Complex.I) * (Complex.I * (Real.sqrt (1 - x ^ 2) : ℂ) * 1) := by
          rw [mul_one, neg_mul, ← mul_assoc, Complex.I_mul_I]; ring
      _ = (-Complex.I) * (Complex.exp (Complex.I * ((-(Real.pi / 4) : ℝ) : ℂ)) *
            (Complex.I * (Real.sqrt (1 - x ^ 2) : ℂ)) *
            Complex.exp (Complex.I * ((Real.pi / 4 : ℝ) : ℂ))) := by
          linear_combination -(-Complex.I) * (Complex.I * (Real.sqrt (1 - x ^ 2) : ℂ)) * hcancel
  · rw [ha1]
    calc (-(x : ℂ)) = (-Complex.I) * ((-Complex.I) * (x : ℂ)) := by
          rw [neg_mul, neg_mul, mul_neg, neg_neg, ← mul_assoc, Complex.I_mul_I]; ring
      _ = (-Complex.I) * (Complex.exp (Complex.I * ((-(Real.pi / 4) : ℝ) : ℂ)) *
            (x : ℂ) * Complex.exp (Complex.I * ((-(Real.pi / 4) : ℝ) : ℂ))) := by
          linear_combination -(-Complex.I) * (x : ℂ) * hnpi

/-- `W(x)`-convention QSP matrix product `e^{i Φ₀ Z} ∏_{j=1}^d (W(x) e^{i Φⱼ Z})`. -/
noncomputable def qspSeqW : ∀ {d : ℕ}, (Fin (d + 1) → ℝ) → ℝ → Matrix Bool Bool ℂ
  | 0, Φ, _ => rzGate (-2 * Φ 0)
  | d + 1, Φ, x =>
      qspSeqW (fun j ↦ Φ j.castSucc) x * qspSignalW x * rzGate (-2 * Φ (Fin.last (d + 1)))

/-- Reflection-convention QSVT matrix product `e^{i Φ₀ Z} R(x) ⋯ e^{i Φ_{d-1} Z} R(x)`. -/
noncomputable def qsvtSeqR : ∀ {d : ℕ}, (Fin d → ℝ) → ℝ → Matrix Bool Bool ℂ
  | 0, _, _ => 1
  | _ + 1, Φ, x => rzGate (-2 * Φ 0) * qspSignalR x * qsvtSeqR (fun j ↦ Φ j.succ) x

/-- Explicit base/step lemmas for `qspSeqW` and `qsvtSeqR`. -/
theorem qspSeqW_zero (Φ : Fin 1 → ℝ) (x : ℝ) : qspSeqW Φ x = rzGate (-2 * Φ 0) := by
  conv_lhs => unfold qspSeqW

theorem qspSeqW_succ {d : ℕ} (Φ : Fin (d + 2) → ℝ) (x : ℝ) :
    qspSeqW Φ x =
      qspSeqW (fun j ↦ Φ j.castSucc) x * qspSignalW x * rzGate (-2 * Φ (Fin.last (d + 1))) := by
  conv_lhs => unfold qspSeqW

theorem qsvtSeqR_zero (Φ : Fin 0 → ℝ) (x : ℝ) : qsvtSeqR Φ x = 1 := by
  conv_lhs => unfold qsvtSeqR

theorem qsvtSeqR_succ {d : ℕ} (Φ : Fin (d + 1) → ℝ) (x : ℝ) :
    qsvtSeqR Φ x = rzGate (-2 * Φ 0) * qspSignalR x * qsvtSeqR (fun j ↦ Φ j.succ) x := by
  conv_lhs => unfold qsvtSeqR

/-- Complex conjugation of `qsvtSeqR Φ x` equals `qsvtSeqR (-Φ) x`. -/
theorem qsvtSeqR_neg_phases {d : ℕ} (Φ : Fin d → ℝ) (x : ℝ) (a b : Bool) :
    qsvtSeqR (fun j ↦ -Φ j) x a b = star (qsvtSeqR Φ x a b) := by
  induction d generalizing a b with
  | zero =>
    cases a <;> cases b <;> simp [qsvtSeqR_zero]
  | succ d ih =>
    rw [qsvtSeqR_succ, qsvtSeqR_succ]
    simp only [Matrix.mul_apply, star_sum, star_mul']
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [ih (fun j ↦ Φ j.succ) c b]
    congr 1
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    congr 1
    · cases a <;> cases e <;>
        simp only [rzGate_apply, ↓reduceIte, Bool.false_eq_true, Bool.true_eq_false, star_zero,
          Complex.star_def, ← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal]
      · congr 1; push_cast; ring
      · congr 1; push_cast; ring
    · cases e <;> cases c <;> simp [qspSignalR]

/-- Definite-parity predicate on polynomials: all coefficients of the opposite parity vanish. -/
def HasParity {R : Type*} [Semiring R] (p : ℕ) (P : Polynomial R) : Prop :=
  ∀ k : ℕ, k % 2 ≠ p % 2 → P.coeff k = 0

/-- Unfolding characterization of `HasParity`. -/
theorem hasParity_iff {R : Type*} [Semiring R] {p : ℕ} {P : Polynomial R} :
    HasParity p P ↔ ∀ k : ℕ, k % 2 ≠ p % 2 → P.coeff k = 0 := by
  unfold HasParity; rfl

private lemma poly_eq_of_eval_Icc {P Q : Polynomial ℂ}
    (h : ∀ x : ℝ, x ∈ Set.Icc (-1 : ℝ) 1 → P.eval (x : ℂ) = Q.eval (x : ℂ)) : P = Q := by
  by_contra hne
  set D : Polynomial ℂ := P - Q
  have hD0 : D ≠ 0 := sub_ne_zero.mpr hne
  let f : ℕ → ℂ := fun k ↦ Complex.ofReal ((k : ℝ) / ((D.natDegree + 1 : ℕ) : ℝ))
  have hf_inj : Function.Injective f := fun i j hij ↦ by
    dsimp only [f] at hij
    have hreal : (i : ℝ) / ((D.natDegree + 1 : ℕ) : ℝ) = (j : ℝ) / ((D.natDegree + 1 : ℕ) : ℝ) :=
      Complex.ofReal_injective hij
    have hpos : (0 : ℝ) < ((D.natDegree + 1 : ℕ) : ℝ) := by positivity
    have hEq : (i : ℝ) = (j : ℝ) := (div_left_inj₀ hpos.ne').mp hreal
    exact_mod_cast hEq
  let S : Finset ℂ := (Finset.range (D.natDegree + 1)).image f
  have hcard : S.card = D.natDegree + 1 := by
    rw [Finset.card_image_of_injective _ hf_inj, Finset.card_range]
  have hsub : S ⊆ D.roots.toFinset := by
    intro z hz
    rcases Finset.mem_image.mp hz with ⟨k, hk, rfl⟩
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hD0, Polynomial.IsRoot.def]
    have hk_le : (k : ℝ) ≤ ((D.natDegree + 1 : ℕ) : ℝ) := by
      exact_mod_cast (Nat.le_of_lt (Finset.mem_range.mp hk))
    have hpos : (0 : ℝ) < ((D.natDegree + 1 : ℕ) : ℝ) := by positivity
    have hx : (k : ℝ) / ((D.natDegree + 1 : ℕ) : ℝ) ∈ Set.Icc (-1 : ℝ) 1 :=
      ⟨by linarith [div_nonneg (Nat.cast_nonneg k) hpos.le], (div_le_one hpos).mpr hk_le⟩
    dsimp only [D, f]
    rw [Polynomial.eval_sub, h _ hx, sub_self]
  have hle : S.card ≤ D.natDegree :=
    le_trans (Finset.card_le_card hsub)
      (le_trans (Multiset.toFinset_card_le _) (Polynomial.card_roots' D))
  omega

private lemma conjPoly_eval_real (P : Polynomial ℂ) (x : ℝ) :
    (P.map (starRingEnd ℂ)).eval (x : ℂ) = star (P.eval (x : ℂ)) := by
  rw [Polynomial.eval_map, Polynomial.eval₂_eq_sum_range, Polynomial.eval_eq_sum_range, star_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp

private lemma coeff_conjPoly (P : Polynomial ℂ) (k : ℕ) :
    (P.map (starRingEnd ℂ)).coeff k = star (P.coeff k) := by
  simp [Polynomial.coeff_map]

/-- **Complex `SU(2)` QSP theorem** (Gilyén–Su–Low–Wiebe, Theorem 3):
For any `d : ℕ` and definite-parity polynomials `P, Q ∈ ℂ[X]` with `deg P ≤ d`,
`deg Q ≤ d - 1` (`Q = 0` for `d = 0`), and `‖P(x)‖² + (1 - x²) ‖Q(x)‖² = 1` on `[-1, 1]`,
there exist real phases `Φ : Fin (d + 1) → ℝ` realizing `(P, Q)` in `qspSeqW Φ x`. -/
theorem qsp_complex_exists :
    ∀ (d : ℕ) (P Q : Polynomial ℂ),
      P.natDegree ≤ d →
      (d = 0 → Q = 0) →
      (0 < d → Q.natDegree ≤ d - 1) →
      HasParity d P →
      HasParity (d + 1) Q →
      (∀ x : ℝ, x ∈ Set.Icc (-1 : ℝ) 1 →
        ‖P.eval (x : ℂ)‖ ^ 2 + (1 - x ^ 2) * ‖Q.eval (x : ℂ)‖ ^ 2 = 1) →
      ∃ Φ : Fin (d + 1) → ℝ, ∀ x : ℝ, x ∈ Set.Icc (-1 : ℝ) 1 →
        qspSeqW Φ x false false = P.eval (x : ℂ) ∧
        qspSeqW Φ x false true = Complex.I * (Real.sqrt (1 - x ^ 2) : ℂ) * Q.eval (x : ℂ) ∧
        qspSeqW Φ x true false =
          Complex.I * (Real.sqrt (1 - x ^ 2) : ℂ) * star (Q.eval (x : ℂ)) ∧
        qspSeqW Φ x true true = star (P.eval (x : ℂ)) := by
  intro d
  induction d with
  | zero =>
    intro P Q hdegP hQ0 _ _ _ hnorm
    have hQ : Q = 0 := hQ0 rfl
    subst hQ
    have hP_const : P = Polynomial.C (P.coeff 0) :=
      Polynomial.eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hdegP)
    set a : ℂ := P.coeff 0
    have hPa : P = Polynomial.C a := hP_const
    have ha_norm : ‖a‖ = 1 := by
      have h0 := hnorm 0 ⟨by norm_num, by norm_num⟩
      rw [hPa] at h0
      simp only [Polynomial.eval_C, Polynomial.eval_zero, norm_zero, sq, mul_zero, add_zero] at h0
      nlinarith [norm_nonneg a]
    refine ⟨fun _ ↦ Complex.arg a, fun x _ ↦ ?_⟩
    have hexp : Complex.exp (Complex.I * (Complex.arg a : ℂ)) = a := by
      have h := Complex.norm_mul_exp_arg_mul_I a
      rw [ha_norm, Complex.ofReal_one, one_mul, mul_comm] at h
      exact h
    have hexp' : Complex.exp (Complex.I * (-(Complex.arg a : ℂ))) = star a := by
      conv_rhs => rw [← hexp]
      rw [Complex.star_def, ← Complex.exp_conj]
      congr 1; simp
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hPa, Polynomial.eval_C, qspSeqW_zero, rzGate_apply]
      simp only [↓reduceIte, Bool.false_eq_true]
      convert hexp using 2; push_cast; ring
    · simp [qspSeqW_zero, rzGate_apply]
    · simp [qspSeqW_zero, rzGate_apply]
    · rw [hPa, Polynomial.eval_C, qspSeqW_zero, rzGate_apply]
      simp only [↓reduceIte]
      convert hexp' using 2; push_cast; ring
  | succ d ih =>
    intro P Q hdegP _ hdegQ hparP hparQ hnorm
    -- Polynomial identity `P P* + (1 - X²) Q Q* = 1`
    have hpoly_id :
        P * P.map (starRingEnd ℂ) + (1 - Polynomial.X ^ 2) * (Q * Q.map (starRingEnd ℂ)) = 1 := by
      refine poly_eq_of_eval_Icc fun x hx ↦ ?_
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_one,
        Polynomial.eval_pow, Polynomial.eval_X, conjPoly_eval_real]
      have h1 : P.eval (x : ℂ) * star (P.eval (x : ℂ)) = (‖P.eval (x : ℂ)‖ : ℂ) ^ 2 := by
        rw [mul_comm, Complex.star_def, Complex.conj_mul']
      have h2 : Q.eval (x : ℂ) * star (Q.eval (x : ℂ)) = (‖Q.eval (x : ℂ)‖ : ℂ) ^ 2 := by
        rw [mul_comm, Complex.star_def, Complex.conj_mul']
      rw [h1, h2]
      have hn := congrArg Complex.ofReal (hnorm x hx)
      push_cast at hn
      exact hn
    -- Leading-coefficient equality `‖P.coeff (d+1)‖ = ‖Q.coeff d‖`
    set p : ℂ := P.coeff (d + 1)
    set q : ℂ := Q.coeff d
    have hdegQ' : Q.natDegree ≤ d := by simpa using hdegQ (Nat.succ_pos d)
    have hP_gt : ∀ k, d + 1 < k → P.coeff k = 0 := fun k hk ↦
      Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hdegP hk)
    have hQ_gt : ∀ k, d < k → Q.coeff k = 0 := fun k hk ↦
      Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hdegQ' hk)
    have hcoeff_PP : (P * P.map (starRingEnd ℂ)).coeff (2 * d + 2) = p * star p := by
      rw [Polynomial.coeff_mul, Finset.sum_eq_single (d + 1, d + 1)]
      · simp [p]
      · intro ⟨i, j⟩ hij hne
        have hsum : i + j = 2 * d + 2 := Finset.mem_antidiagonal.mp hij
        by_cases hi : d + 1 < i
        · simp [hP_gt i hi]
        · have hj : d + 1 < j := by
            by_contra hle; exact hne (Prod.ext (by omega) (by omega))
          simp [hP_gt j hj]
      · intro h; exact absurd (Finset.mem_antidiagonal.mpr (by omega)) h
    have hcoeff_QQ : (Q * Q.map (starRingEnd ℂ)).coeff (2 * d) = q * star q := by
      rw [Polynomial.coeff_mul, Finset.sum_eq_single (d, d)]
      · simp [q]
      · intro ⟨i, j⟩ hij hne
        have hsum : i + j = 2 * d := Finset.mem_antidiagonal.mp hij
        by_cases hi : d < i
        · simp [hQ_gt i hi]
        · have hj : d < j := by
            by_contra hle; exact hne (Prod.ext (by omega) (by omega))
          simp [hQ_gt j hj]
      · intro h; exact absurd (Finset.mem_antidiagonal.mpr (by omega)) h
    have hcoeff_QQ_top : (Q * Q.map (starRingEnd ℂ)).coeff (2 * d + 2) = 0 := by
      refine Polynomial.coeff_eq_zero_of_natDegree_lt ?_
      have hdeg_conj : (Q.map (starRingEnd ℂ)).natDegree ≤ d :=
        le_trans Polynomial.natDegree_map_le hdegQ'
      exact lt_of_le_of_lt Polynomial.natDegree_mul_le (by omega)
    have hpq_sq : p * star p = q * star q := by
      have hc := congrArg (fun R : Polynomial ℂ ↦ R.coeff (2 * d + 2)) hpoly_id
      rw [Polynomial.coeff_add, Polynomial.coeff_one, ite_eq_right (by omega),
        sub_mul, one_mul, Polynomial.coeff_sub, Polynomial.coeff_X_pow_mul,
        hcoeff_PP, hcoeff_QQ_top, hcoeff_QQ] at hc
      linear_combination hc
    have hpq_norm : ‖p‖ = ‖q‖ := by
      have h1 : p * star p = ((‖p‖ ^ 2 : ℝ) : ℂ) := by
        rw [mul_comm, Complex.star_def, Complex.conj_mul']; norm_cast
      have h2 : q * star q = ((‖q‖ ^ 2 : ℝ) : ℂ) := by
        rw [mul_comm, Complex.star_def, Complex.conj_mul']; norm_cast
      rw [h1, h2] at hpq_sq
      have hreal : ‖p‖ ^ 2 = ‖q‖ ^ 2 := by exact_mod_cast hpq_sq
      nlinarith [norm_nonneg p, norm_nonneg q]
    -- Choose `φ : ℝ` such that `e^{-iφ} p = e^{iφ} q`
    have hex_phi : ∃ φ : ℝ,
        Complex.exp (Complex.I * (-(φ : ℂ))) * p = Complex.exp (Complex.I * (φ : ℂ)) * q := by
      by_cases hq0 : q = 0
      · have hp0 : p = 0 := norm_eq_zero.mp (by rw [hpq_norm, hq0, norm_zero])
        exact ⟨0, by simp [hp0, hq0]⟩
      · set u : ℂ := p / q
        have hu_norm : ‖u‖ = 1 := by
          rw [norm_div, hpq_norm, div_self (norm_ne_zero_iff.mpr hq0)]
        refine ⟨Complex.arg u / 2, ?_⟩
        have he2 : Complex.exp (Complex.I * (Complex.arg u : ℂ)) = u := by
          have h := Complex.norm_mul_exp_arg_mul_I u
          rw [hu_norm, Complex.ofReal_one, one_mul, mul_comm] at h; exact h
        have hmul : Complex.exp (Complex.I * (((Complex.arg u / 2 : ℝ) : ℂ))) *
            Complex.exp (Complex.I * (((Complex.arg u / 2 : ℝ) : ℂ))) = p / q := by
          rw [← Complex.exp_add]
          have harg : Complex.I * (((Complex.arg u / 2 : ℝ) : ℂ)) +
              Complex.I * (((Complex.arg u / 2 : ℝ) : ℂ)) =
              Complex.I * (Complex.arg u : ℂ) := by push_cast; ring
          rw [harg, he2]
        have he_ne : Complex.exp (Complex.I * (((Complex.arg u / 2 : ℝ) : ℂ))) ≠ 0 :=
          Complex.exp_ne_zero _
        have hinv : Complex.exp (Complex.I * (-(((Complex.arg u / 2 : ℝ) : ℂ)))) *
            Complex.exp (Complex.I * (((Complex.arg u / 2 : ℝ) : ℂ))) = 1 := by
          rw [← Complex.exp_add]; simp
        have hp_eq : p = Complex.exp (Complex.I * (((Complex.arg u / 2 : ℝ) : ℂ))) *
            Complex.exp (Complex.I * (((Complex.arg u / 2 : ℝ) : ℂ))) * q := by
          rw [hmul, div_mul_cancel₀ _ hq0]
        rw [hp_eq, ← mul_assoc, ← mul_assoc, hinv, one_mul]
    rcases hex_phi with ⟨φ, hφ⟩
    -- Degree-reduced polynomials `P', Q'`
    set eNeg : ℂ := Complex.exp (Complex.I * (-(φ : ℂ)))
    set ePos : ℂ := Complex.exp (Complex.I * (φ : ℂ))
    set P' : Polynomial ℂ := Polynomial.C eNeg * Polynomial.X * P +
      Polynomial.C ePos * (1 - Polynomial.X ^ 2) * Q
    set Q' : Polynomial ℂ := -(Polynomial.C eNeg * P) + Polynomial.C ePos * Polynomial.X * Q
    have hparP' : HasParity d P' := by
      intro k hk
      simp only [P', mul_assoc, Polynomial.coeff_add, Polynomial.coeff_C_mul,
        sub_mul, one_mul, Polynomial.coeff_sub]
      cases k with
      | zero =>
        have hQ0 : Q.coeff 0 = 0 := hparQ 0 (by omega)
        simp [hQ0]
      | succ m =>
        have hPm : P.coeff m = 0 := hparP m (by omega)
        have hQm : Q.coeff (m + 1) = 0 := hparQ (m + 1) (by omega)
        cases m with
        | zero => simp [hPm, hQm, Polynomial.coeff_X_pow_mul']
        | succ r =>
          have hQr : Q.coeff r = 0 := hparQ r (by omega)
          rw [Polynomial.coeff_X_mul, Polynomial.coeff_X_pow_mul]
          simp [hPm, hQm, hQr]
    have hparQ' : HasParity (d + 1) Q' := by
      intro k hk
      simp only [Q', mul_assoc, Polynomial.coeff_add, Polynomial.coeff_neg,
        Polynomial.coeff_C_mul]
      have hPk : P.coeff k = 0 := hparP k (by omega)
      cases k with
      | zero => simp [hPk]
      | succ m =>
        have hQm : Q.coeff m = 0 := hparQ m (by omega)
        simp [hPk, hQm]
    have hdegP' : P'.natDegree ≤ d := by
      refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ ?_
      by_cases hk2 : k = d + 2
      · rw [hk2]
        simp only [P', mul_assoc, Polynomial.coeff_add, Polynomial.coeff_C_mul,
          Polynomial.coeff_X_mul, sub_mul, one_mul, Polynomial.coeff_sub,
          Polynomial.coeff_X_pow_mul]
        have hQ2 : Q.coeff (d + 2) = 0 := hQ_gt (d + 2) (by omega)
        rw [hQ2, zero_sub, mul_neg]
        change eNeg * p + -(ePos * q) = 0
        linear_combination hφ
      · by_cases hk1 : k = d + 1
        · rw [hk1]; exact hparP' (d + 1) (by omega)
        · have hk3 : d + 2 < k := by omega
          simp only [P', mul_assoc, Polynomial.coeff_add, Polynomial.coeff_C_mul,
            sub_mul, one_mul, Polynomial.coeff_sub]
          have h1 : (Polynomial.X * P).coeff k = 0 := by
            cases k with
            | zero => omega
            | succ m => rw [Polynomial.coeff_X_mul]; exact hP_gt m (by omega)
          have h2 : Q.coeff k = 0 := hQ_gt k (by omega)
          have h3 : (Polynomial.X ^ 2 * Q).coeff k = 0 := by
            obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
            rw [Polynomial.coeff_X_pow_mul]
            exact hQ_gt m (by omega)
          simp [h1, h2, h3]
    have hQ'_top : ∀ k, d ≤ k → Q'.coeff k = 0 := by
      intro k hk
      by_cases hk1 : k = d + 1
      · rw [hk1]
        simp only [Q', mul_assoc, Polynomial.coeff_add, Polynomial.coeff_neg,
          Polynomial.coeff_C_mul, Polynomial.coeff_X_mul]
        change -(eNeg * p) + ePos * q = 0
        linear_combination -hφ
      · by_cases hk0 : k = d
        · rw [hk0]; exact hparQ' d (by omega)
        · have hk2 : d + 1 < k := by omega
          simp only [Q', mul_assoc, Polynomial.coeff_add, Polynomial.coeff_neg,
            Polynomial.coeff_C_mul]
          have h1 : P.coeff k = 0 := hP_gt k (by omega)
          have h2 : (Polynomial.X * Q).coeff k = 0 := by
            cases k with
            | zero => omega
            | succ m => rw [Polynomial.coeff_X_mul]; exact hQ_gt m (by omega)
          simp [h1, h2]
    have hQ'_zero : d = 0 → Q' = 0 := fun hd0 ↦ by
      ext k; exact hQ'_top k (by omega)
    have hdegQ' : 0 < d → Q'.natDegree ≤ d - 1 := fun hdpos ↦
      Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ hQ'_top k (by omega)
    -- Normalization of `(P', Q')`
    have hnorm' : ∀ x : ℝ, x ∈ Set.Icc (-1 : ℝ) 1 →
        ‖P'.eval (x : ℂ)‖ ^ 2 + (1 - x ^ 2) * ‖Q'.eval (x : ℂ)‖ ^ 2 = 1 := by
      intro x hx
      have h1x : 0 ≤ 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
      have heNeg_star : star eNeg = ePos := by
        simp [eNeg, ePos, ← Complex.exp_conj]
      have hePos_star : star ePos = eNeg := by
        simp [eNeg, ePos, ← Complex.exp_conj]
      have he_mul : eNeg * ePos = 1 := by
        simp only [eNeg, ePos, ← Complex.exp_add]; simp
      have hP'x : P'.eval (x : ℂ) =
          eNeg * (x : ℂ) * P.eval (x : ℂ) + ePos * (1 - (x : ℂ) ^ 2) * Q.eval (x : ℂ) := by
        simp [P', mul_assoc]
      have hQ'x : Q'.eval (x : ℂ) =
          -(eNeg * P.eval (x : ℂ)) + ePos * (x : ℂ) * Q.eval (x : ℂ) := by
        simp [Q', mul_assoc]
      have hcomplex : ((‖P'.eval (x : ℂ)‖ ^ 2 + (1 - x ^ 2) * ‖Q'.eval (x : ℂ)‖ ^ 2 : ℝ) : ℂ) =
          ((‖P.eval (x : ℂ)‖ ^ 2 + (1 - x ^ 2) * ‖Q.eval (x : ℂ)‖ ^ 2 : ℝ) : ℂ) := by
        have hns : ∀ z : ℂ, (‖z‖ : ℂ) ^ 2 = star z * z := fun z ↦ by
          rw [Complex.star_def, Complex.conj_mul']
        have hxs : star (x : ℂ) = (x : ℂ) := by simp
        push_cast
        rw [hns (P'.eval _), hns (Q'.eval _), hns (P.eval _), hns (Q.eval _), hP'x, hQ'x]
        simp only [star_add, star_mul', star_neg, star_sub, star_one, star_pow,
          hxs, heNeg_star, hePos_star]
        linear_combination
          (star (P.eval (x : ℂ)) * P.eval (x : ℂ) +
            (1 - (x : ℂ) ^ 2) * (star (Q.eval (x : ℂ)) * Q.eval (x : ℂ))) * he_mul
      have hreal : ‖P'.eval (x : ℂ)‖ ^ 2 + (1 - x ^ 2) * ‖Q'.eval (x : ℂ)‖ ^ 2 =
          ‖P.eval (x : ℂ)‖ ^ 2 + (1 - x ^ 2) * ‖Q.eval (x : ℂ)‖ ^ 2 := by
        exact_mod_cast hcomplex
      rw [hreal, hnorm x hx]
    -- Apply IH to `(P', Q')` and append phase `φ`
    obtain ⟨Φ', hΦ'⟩ := ih P' Q' hdegP' hQ'_zero hdegQ' hparP' hparQ' hnorm'
    refine ⟨Fin.snoc (α := fun _ ↦ ℝ) Φ' φ, fun x hx ↦ ?_⟩
    obtain ⟨h00, h01, h10, h11⟩ := hΦ' x hx
    have h1x : 0 ≤ 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
    have hsqrt_sq : (Real.sqrt (1 - x ^ 2) : ℂ) * (Real.sqrt (1 - x ^ 2) : ℂ) =
        1 - (x : ℂ) ^ 2 := by
      have : Real.sqrt (1 - x ^ 2) * Real.sqrt (1 - x ^ 2) = 1 - x ^ 2 := Real.mul_self_sqrt h1x
      exact_mod_cast this
    have he_mul : eNeg * ePos = 1 := by simp only [eNeg, ePos, ← Complex.exp_add]; simp
    have heNeg_star : star eNeg = ePos := by simp [eNeg, ePos, ← Complex.exp_conj]
    have hePos_star : star ePos = eNeg := by simp [eNeg, ePos, ← Complex.exp_conj]
    have hxs : star (x : ℂ) = (x : ℂ) := by simp
    have hP'x : P'.eval (x : ℂ) =
        eNeg * (x : ℂ) * P.eval (x : ℂ) + ePos * (1 - (x : ℂ) ^ 2) * Q.eval (x : ℂ) := by
      simp [P', mul_assoc]
    have hQ'x : Q'.eval (x : ℂ) =
        -(eNeg * P.eval (x : ℂ)) + ePos * (x : ℂ) * Q.eval (x : ℂ) := by
      simp [Q', mul_assoc]
    have hcast : (fun j : Fin (d + 1) ↦ Fin.snoc (α := fun _ ↦ ℝ) Φ' φ j.castSucc) = Φ' := by
      ext j; simp [Fin.snoc_castSucc]
    have hlast : Fin.snoc (α := fun _ ↦ ℝ) Φ' φ (Fin.last (d + 1)) = φ := Fin.snoc_last _ _
    have hrzF : rzGate (-2 * φ) false false = ePos := by
      simp only [rzGate_apply, ↓reduceIte, Bool.false_eq_true, ePos]; congr 1; push_cast; ring
    have hrzT : rzGate (-2 * φ) true true = eNeg := by
      simp only [rzGate_apply, ↓reduceIte, eNeg]; congr 1; push_cast; ring
    have hrzFT : rzGate (-2 * φ) false true = 0 := by simp [rzGate_apply]
    have hrzTF : rzGate (-2 * φ) true false = 0 := by simp [rzGate_apply]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [qspSeqW_succ, hcast, hlast]
      simp only [Matrix.mul_apply, Fintype.sum_bool, hrzF, hrzTF, mul_zero,
        zero_add, qspSignalW, Matrix.of_apply, h00, h01, hP'x, hQ'x]
      linear_combination
        ((x : ℂ) ^ 2 * P.eval (x : ℂ) + (1 - (x : ℂ) ^ 2) * P.eval (x : ℂ)) * he_mul -
        (ePos * (-(eNeg * P.eval (x : ℂ)) + ePos * (x : ℂ) * Q.eval (x : ℂ))) * hsqrt_sq +
        (ePos * (Real.sqrt (1 - x ^ 2) : ℂ) ^ 2 *
          (-(eNeg * P.eval (x : ℂ)) + ePos * (x : ℂ) * Q.eval (x : ℂ))) * Complex.I_sq
    · rw [qspSeqW_succ, hcast, hlast]
      simp only [Matrix.mul_apply, Fintype.sum_bool, hrzFT, hrzT, mul_zero, add_zero,
        qspSignalW, Matrix.of_apply, h00, h01, hP'x, hQ'x]
      linear_combination
        (Complex.I * (Real.sqrt (1 - x ^ 2) : ℂ) * Q.eval (x : ℂ)) * he_mul
    · rw [qspSeqW_succ, hcast, hlast]
      simp only [Matrix.mul_apply, Fintype.sum_bool, hrzF, hrzTF, mul_zero,
        zero_add, qspSignalW, Matrix.of_apply, h10, h11, hP'x, hQ'x, star_add, star_mul', star_neg,
        star_sub, star_one, star_pow, hxs, heNeg_star, hePos_star]
      linear_combination
        (Complex.I * (Real.sqrt (1 - x ^ 2) : ℂ) * star (Q.eval (x : ℂ))) * he_mul
    · rw [qspSeqW_succ, hcast, hlast]
      simp only [Matrix.mul_apply, Fintype.sum_bool, hrzFT, hrzT, mul_zero, add_zero,
        qspSignalW, Matrix.of_apply, h10, h11, hP'x, hQ'x, star_add, star_mul', star_neg,
        star_sub, star_one, star_pow, hxs, heNeg_star, hePos_star]
      linear_combination
        (star (P.eval (x : ℂ))) * he_mul -
        (eNeg * (-(ePos * star (P.eval (x : ℂ))) + eNeg * (x : ℂ) * star (Q.eval (x : ℂ)))) *
          hsqrt_sq +
        (eNeg * (Real.sqrt (1 - x ^ 2) : ℂ) ^ 2 *
          (-(ePos * star (P.eval (x : ℂ))) + eNeg * (x : ℂ) * star (Q.eval (x : ℂ)))) *
          Complex.I_sq

/-- Conversion from `(d + 1)`-phase `W(x)`-QSP to `d`-phase reflection `R(x)`-QSVT
preserving the `(false, false)` entry identically for all `x ∈ ℝ` (`d ≥ 1`). -/
theorem qspSeqW_to_qsvtSeqR {d : ℕ} (hd : 1 ≤ d) (Φw : Fin (d + 1) → ℝ) :
    ∃ Φr : Fin d → ℝ, ∀ x : ℝ, qsvtSeqR Φr x false false = qspSeqW Φw x false false := by
  -- Helper expressing `qsvtSeqR` in terms of `qspSeqW`
  have hconv : ∀ (k : ℕ) (Ψ : Fin (k + 1) → ℝ) (x : ℝ),
      qsvtSeqR Ψ x =
        ((-Complex.I) ^ (k + 1)) •
          (qspSeqW (fun j : Fin (k + 2) ↦
            if h0 : j.val = 0 then Ψ 0 + Real.pi / 4
            else if hlast : j.val = k + 1 then Real.pi / 4
            else Ψ ⟨j.val, by omega⟩ + Real.pi / 2) x) := by
    intro k
    induction k with
    | zero =>
      intro Ψ x
      rw [qsvtSeqR_succ, qsvtSeqR_zero, Matrix.mul_one, qspSignalR_eq_mul_qspSignalW,
        qspSeqW_succ, qspSeqW_zero, pow_one]
      simp only [Matrix.mul_smul, ← Matrix.mul_assoc]
      congr 1
      have h1 : rzGate (-2 * Ψ 0) * rzGate (-(Real.pi / 2)) =
          rzGate (-2 * (Ψ 0 + Real.pi / 4)) := by
        rw [rzGate_mul_rzGate]; congr 1; ring
      have h2 : rzGate (-(Real.pi / 2)) = rzGate (-2 * (Real.pi / 4)) := by congr 1; ring
      rw [h1, h2]
      simp
    | succ k ih =>
      intro Ψ x
      rw [qsvtSeqR_succ, ih (fun j ↦ Ψ j.succ) x, qspSignalR_eq_mul_qspSignalW]
      simp only [Matrix.mul_smul, Matrix.smul_mul, smul_smul]
      have hpow : (-Complex.I) ^ (k + 1) * (-Complex.I) = (-Complex.I) ^ (k + 2) := by ring
      rw [hpow]
      congr 1
      -- Strip the leftmost factor of `qspSeqW` on both sides
      have hshift : ∀ (m : ℕ) (α β : ℝ) (Θ : Fin (m + 1) → ℝ),
          rzGate (-2 * α) * qspSignalW x *
            qspSeqW (Fin.cons β (fun j : Fin m ↦ Θ j.succ)) x =
          qspSeqW (Fin.cons α (Fin.cons β (fun j : Fin m ↦ Θ j.succ))) x := by
        intro m
        induction m with
        | zero =>
          intro α β Θ
          simp [qspSeqW_succ, qspSeqW_zero]
        | succ m ihm =>
          intro α β Θ
          rw [qspSeqW_succ, qspSeqW_succ, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
          have h1 := ihm α β (fun j ↦ Θ j.castSucc)
          have hc1 : (fun j : Fin (m + 1) ↦
              (Fin.cons β (fun i : Fin (m + 1) ↦ Θ i.succ) : Fin (m + 2) → ℝ) j.castSucc) =
              Fin.cons β (fun i : Fin m ↦ (fun r ↦ Θ r.castSucc) i.succ) := by
            ext j; cases j using Fin.cases <;> simp
          have hc2 : (fun j : Fin (m + 2) ↦
              (Fin.cons α (Fin.cons β (fun i : Fin (m + 1) ↦ Θ i.succ)) : Fin (m + 3) → ℝ)
                j.castSucc) =
              Fin.cons α (Fin.cons β (fun i : Fin m ↦ (fun r ↦ Θ r.castSucc) i.succ)) := by
            ext j; cases j using Fin.cases with
            | zero => simp
            | succ j => cases j using Fin.cases <;> simp
          have hl1 : (Fin.cons β (fun i : Fin (m + 1) ↦ Θ i.succ) : Fin (m + 2) → ℝ)
              (Fin.last (m + 1)) = Θ (Fin.last (m + 1)) := by
            rw [← Fin.succ_last, Fin.cons_succ]
          have hl2 : (Fin.cons α (Fin.cons β (fun i : Fin (m + 1) ↦ Θ i.succ)) :
              Fin (m + 3) → ℝ) (Fin.last (m + 2)) = Θ (Fin.last (m + 1)) := by
            rw [← Fin.succ_last, Fin.cons_succ, ← Fin.succ_last, Fin.cons_succ]
          rw [hc1, hc2, hl1, hl2, h1]
      have hleft_rz : ∀ (m : ℕ) (γ : ℝ) (Θ : Fin (m + 1) → ℝ),
          rzGate (-2 * γ) * qspSeqW Θ x =
            qspSeqW (fun j ↦ if j.val = 0 then γ + Θ 0 else Θ j) x := by
        intro m
        induction m with
        | zero =>
          intro γ Θ
          simp only [qspSeqW_zero, rzGate_mul_rzGate]
          congr 1; simp; ring
        | succ m ihm =>
          intro γ Θ
          rw [qspSeqW_succ, qspSeqW_succ, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ihm]
          congr 2
      have hmerge : rzGate (-2 * Ψ 0) * (rzGate (-(Real.pi / 2)) * qspSignalW x) *
          rzGate (-(Real.pi / 2)) =
          rzGate (-2 * (Ψ 0 + Real.pi / 4)) * qspSignalW x * rzGate (-2 * (Real.pi / 4)) := by
        simp only [← Matrix.mul_assoc, rzGate_mul_rzGate]
        congr 2
        · congr 1; ring
        · ring
      rw [← Matrix.mul_assoc, hmerge, Matrix.mul_assoc (rzGate _ * qspSignalW x), hleft_rz]
      set Θ0 : Fin (k + 2) → ℝ := fun j ↦
        if h0 : j.val = 0 then Real.pi / 4 + (Ψ 1 + Real.pi / 4)
        else if hlast : j.val = k + 1 then Real.pi / 4
        else Ψ ⟨j.val + 1, by omega⟩ + Real.pi / 2
      rw [show (fun j : Fin (k + 2) ↦
            if j.val = 0 then Real.pi / 4 + _ else _) = Θ0 from by
          ext j
          cases j using Fin.cases with
          | zero => simp [Θ0]
          | succ j =>
            by_cases hjl : j.val = k
            · simp [Θ0, hjl]
            · simp [Θ0, hjl]]
      have hcons : Θ0 = Fin.cons (Ψ 1 + Real.pi / 2) (fun j : Fin (k + 1) ↦ Θ0 j.succ) := by
        ext j; cases j using Fin.cases with
        | zero => simp [Θ0]; ring
        | succ j => simp
      rw [hcons, hshift (k + 1) (Ψ 0 + Real.pi / 4) (Ψ 1 + Real.pi / 2) Θ0]
      congr 1; ext j
      cases j using Fin.cases with
      | zero => simp
      | succ j =>
        cases j using Fin.cases with
        | zero => simp
        | succ j =>
          simp only [Fin.cons_succ, Fin.val_succ, Θ0]
          by_cases hjl : j.val = k
          · simp [hjl]
          · simp [hjl]
  -- Now choose `Φr` for `d = k + 1`
  obtain ⟨k, rfl⟩ : ∃ k, d = k + 1 := ⟨d - 1, by omega⟩
  let Φr : Fin (k + 1) → ℝ := fun j ↦
    if h0 : j.val = 0 then Φw 0 + Φw (Fin.last (k + 1)) + (k : ℝ) * (Real.pi / 2)
    else Φw ⟨j.val, by omega⟩ - Real.pi / 2
  refine ⟨Φr, fun x ↦ ?_⟩
  rw [hconv k Φr x]
  -- Moving a scalar phase `γ` from the last slot to the first slot preserves `(false, false)`
  have hswap_last : ∀ (m : ℕ) (Θ : Fin (m + 2) → ℝ) (γ : ℝ),
      qspSeqW (fun j : Fin (m + 2) ↦
        if j.val = 0 then Θ 0 + γ
        else if j.val = m + 1 then Θ (Fin.last (m + 1)) - γ
        else Θ j) x false false =
      qspSeqW Θ x false false := by
    intro m Θ γ
    have hL : ∀ (n : ℕ) (Ξ : Fin (n + 1) → ℝ),
        qspSeqW (fun j ↦ if j.val = 0 then Ξ 0 + γ else Ξ j) x =
          rzGate (-2 * γ) * qspSeqW Ξ x := by
      intro n
      induction n with
      | zero =>
        intro Ξ; simp only [qspSeqW_zero, rzGate_mul_rzGate]; congr 1; simp; ring
      | succ n ihn =>
        intro Ξ
        rw [qspSeqW_succ, qspSeqW_succ, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← ihn]
        congr 2
    rw [qspSeqW_succ, qspSeqW_succ]
    have hsplit : (fun j : Fin (m + 1) ↦
        (if j.castSucc.val = 0 then Θ 0 + γ
        else if j.castSucc.val = m + 1 then Θ (Fin.last (m + 1)) - γ
        else Θ j.castSucc)) =
        fun j : Fin (m + 1) ↦ if j.val = 0 then Θ (Fin.castSucc 0) + γ else Θ j.castSucc := by
      ext j
      have hne : j.val ≠ m + 1 := by omega
      by_cases h0 : j.val = 0
      · simp [h0]
      · simp [h0, hne]
    rw [hsplit, hL m (fun j ↦ Θ j.castSucc)]
    have hlast_eq : (if (Fin.last (m + 1)).val = 0 then Θ 0 + γ
        else if (Fin.last (m + 1)).val = m + 1 then Θ (Fin.last (m + 1)) - γ
        else Θ (Fin.last (m + 1))) = Θ (Fin.last (m + 1)) - γ := by simp
    rw [hlast_eq]
    have hrz_split : rzGate (-2 * (Θ (Fin.last (m + 1)) - γ)) =
        rzGate (-2 * Θ (Fin.last (m + 1))) * rzGate (2 * γ) := by
      rw [rzGate_mul_rzGate]; congr 1; ring
    rw [hrz_split]
    have hconj00 : ∀ (M : Matrix Bool Bool ℂ),
        (rzGate (-2 * γ) * M * rzGate (2 * γ)) false false = M false false := by
      intro M
      simp only [Matrix.mul_apply, Fintype.sum_bool, rzGate_apply, ↓reduceIte, Bool.false_eq_true,
        Bool.true_eq_false, mul_zero, zero_mul, zero_add]
      have hcancel : Complex.exp (Complex.I * ((-(-2 * γ / 2) : ℝ) : ℂ)) *
          Complex.exp (Complex.I * ((-(2 * γ / 2) : ℝ) : ℂ)) = 1 := by
        rw [← Complex.exp_add]
        have : Complex.I * ((-(-2 * γ / 2) : ℝ) : ℂ) +
            Complex.I * ((-(2 * γ / 2) : ℝ) : ℂ) = 0 := by push_cast; ring
        rw [this, Complex.exp_zero]
      calc Complex.exp (Complex.I * ((-(-2 * γ / 2) : ℝ) : ℂ)) * M false false *
            Complex.exp (Complex.I * ((-(2 * γ / 2) : ℝ) : ℂ))
          = (Complex.exp (Complex.I * ((-(-2 * γ / 2) : ℝ) : ℂ)) *
              Complex.exp (Complex.I * ((-(2 * γ / 2) : ℝ) : ℂ))) * M false false := by ring
        _ = M false false := by rw [hcancel, one_mul]
    have hassoc : rzGate (-2 * γ) * qspSeqW (fun j ↦ Θ j.castSucc) x * qspSignalW x *
        (rzGate (-2 * Θ (Fin.last (m + 1))) * rzGate (2 * γ)) =
        rzGate (-2 * γ) * (qspSeqW (fun j ↦ Θ j.castSucc) x * qspSignalW x *
          rzGate (-2 * Θ (Fin.last (m + 1)))) * rzGate (2 * γ) := by
      simp only [Matrix.mul_assoc]
    rw [hassoc]
    exact hconj00 _
  -- Move `Φw (Fin.last (k + 1)) - π/4` and absorb `(-i)^{k+1}` into the first phase
  have hfirst_scalar : ∀ (n : ℕ) (α : ℝ) (Ξ : Fin (n + 1) → ℝ),
      qspSeqW (fun j ↦ if j.val = 0 then Ξ 0 + α else Ξ j) x false false =
        Complex.exp (Complex.I * (α : ℂ)) * qspSeqW Ξ x false false := by
    intro n α Ξ
    have hL : qspSeqW (fun j ↦ if j.val = 0 then Ξ 0 + α else Ξ j) x =
        rzGate (-2 * α) * qspSeqW Ξ x := by
      induction n with
      | zero => simp only [qspSeqW_zero, rzGate_mul_rzGate]; congr 1; simp; ring
      | succ n ihn =>
        rw [qspSeqW_succ, qspSeqW_succ, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← ihn]
        congr 2
    rw [hL]
    simp only [Matrix.mul_apply, Fintype.sum_bool, rzGate_apply, ↓reduceIte, Bool.false_eq_true,
      zero_mul, zero_add]
    congr 2; push_cast; ring
  have hnegI_pow : (-Complex.I) ^ (k + 1) =
      Complex.exp (Complex.I * ((-((k + 1 : ℕ) : ℝ) * (Real.pi / 2) : ℝ) : ℂ)) := by
    have h1 : -Complex.I = Complex.exp (Complex.I * ((-(Real.pi / 2) : ℝ) : ℂ)) := by
      have : Complex.I * ((-(Real.pi / 2) : ℝ) : ℂ) = -((Real.pi : ℂ) / 2 * Complex.I) := by
        push_cast; ring
      rw [this, Complex.exp_neg, Complex.exp_pi_div_two_mul_I, Complex.inv_I]
    rw [h1, ← Complex.exp_nat_mul]
    congr 1; push_cast; ring
  simp only [Matrix.smul_apply, smul_eq_mul]
  set Θ1 : Fin (k + 2) → ℝ := fun j ↦
    if j.val = 0 then Φw 0 + Φw (Fin.last (k + 1)) - Real.pi / 4
    else if j.val = k + 1 then Real.pi / 4
    else Φw j
  have hvec_eq : (fun j : Fin (k + 2) ↦
      if h0 : j.val = 0 then Φr 0 + Real.pi / 4
      else if hlast : j.val = k + 1 then Real.pi / 4
      else Φr ⟨j.val, by omega⟩ + Real.pi / 2) =
      fun j : Fin (k + 2) ↦
        if j.val = 0 then Θ1 0 + ((k + 1 : ℕ) : ℝ) * (Real.pi / 2) else Θ1 j := by
    ext j
    by_cases h0 : j.val = 0
    · simp only [h0, ↓reduceDIte, ↓reduceIte, Φr, Θ1, Fin.val_zero, Nat.cast_add, Nat.cast_one]
      ring
    · have hj0 : j ≠ 0 := fun h ↦ h0 (by simp [h])
      by_cases hl : j.val = k + 1
      · simp [hj0, hl, Θ1]
      · simp [hj0, h0, hl, Φr, Θ1]
  rw [hvec_eq, hfirst_scalar (k + 1) (((k + 1 : ℕ) : ℝ) * (Real.pi / 2)) Θ1, hnegI_pow,
    ← mul_assoc, ← Complex.exp_add]
  have hzero : Complex.I * ((-((k + 1 : ℕ) : ℝ) * (Real.pi / 2) : ℝ) : ℂ) +
      Complex.I * ((((k + 1 : ℕ) : ℝ) * (Real.pi / 2) : ℝ) : ℂ) = 0 := by
    push_cast; ring
  rw [hzero, Complex.exp_zero, one_mul]
  have hΘ1_eq : Θ1 = fun j : Fin (k + 2) ↦
      if j.val = 0 then Φw 0 + (Φw (Fin.last (k + 1)) - Real.pi / 4)
      else if j.val = k + 1 then Φw (Fin.last (k + 1)) - (Φw (Fin.last (k + 1)) - Real.pi / 4)
      else Φw j := by
    ext j
    dsimp only [Θ1]
    split_ifs <;> ring
  rw [hΘ1_eq]
  exact hswap_last k Φw (Φw (Fin.last (k + 1)) - Real.pi / 4)

end ComplexQSP

end Papers.arxiv_2509_16777
