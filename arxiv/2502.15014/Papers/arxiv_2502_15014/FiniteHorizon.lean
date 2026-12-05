module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Victor Geadah, Juncal Arbelaiz, Harrison
   Ritz, Nathaniel D. Daw, Jonathan D. Cohen, Jonathan W. Pillow, "Inferring System and Optimal
   Control Parameters of Closed-Loop Systems from Partial Observations", arXiv:2502.15014,
   https://arxiv.org/abs/2502.15014. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_15014.Defs
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Finite-Horizon Closed-Loop LQR Parameter Recovery

This module formalizes Section 4 of Geadah et al. (`arXiv:2502.15014`), establishing the
coupled finite-horizon Riccati and feedback-gain identities linking the time-varying
closed-loop matrices `F_t` to the underlying LQR parameters `(A, B, Q, R)`:

- **Positivity and single-step identities**:
  `finiteHorizonRiccati_posSemidef`, `finiteHorizon_sylvester_general`,
  `finiteHorizon_linear_general`.
- **Proposition 3** (`prop3_finite_horizon_recovery`): the coupled Sylvester-type recursion
  `P_t - Aᵀ P_{t+1} F_t = Q`, linear gain identity `B R⁻¹ Bᵀ P_{t+1} F_t = A - F_t`, and
  terminal condition `P_T = Q` under the standing assumption `Q_T = Q`.
- **Terminal-step identity** (`terminal_condition_eq`):
  `B R⁻¹ Bᵀ Q F_{T-1} = A - F_{T-1}` and `A = (B R⁻¹ Bᵀ Q + I) F_{T-1}`.
- **Joint `(A, Q)` recovery equation** (`finite_horizon_AQ_recovery_unit_BR`): for `B = I` and
  `R = I` with invertible `F_{T-1}` and `F_{T-2}`, explicit recovery of `Q` from `(A, F_{T-1})`
  and the nonlinear equation in `A` alone determined by `(F_{T-1}, F_{T-2})`.

All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2502_15014

open Matrix
open scoped Matrix

section SingleStep

variable {n m : Type*} [Fintype n] [Fintype m] [DecidableEq m]

/-- Single-step Riccati identity: `riccatiStep A B Q R P - Aᵀ P F = Q` for `F = A - B K`. -/
private lemma riccatiStep_sub_transpose_mul_closedLoop
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (Q : Matrix n n ℝ) (R : Matrix m m ℝ)
    (P : Matrix n n ℝ) :
    Matrix.riccatiStep A B Q R P - Aᵀ * P * lqrClosedLoop A B R P = Q := by
  rw [Matrix.riccatiStep_def, lqrClosedLoop_def, Matrix.lqrGain_def, Matrix.mul_sub]
  simp only [Matrix.mul_assoc]
  abel

/-- Single-step feedback-gain linear identity: `B R⁻¹ Bᵀ P F = A - F` for `R ≻ 0` and
`P ≽ 0`, obtained directly from `(R + Bᵀ P B) K = Bᵀ P A` without matrix inversion of `P`. -/
private lemma mul_inv_transpose_mul_closedLoop
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) {R : Matrix m m ℝ} {P : Matrix n n ℝ}
    (hR : R.PosDef) (hP : P.PosSemidef) :
    B * R⁻¹ * Bᵀ * P * lqrClosedLoop A B R P = A - lqrClosedLoop A B R P := by
  set K : Matrix m n ℝ := Matrix.lqrGain A B R P
  have hS : IsUnit (Matrix.lqrControlHessian B R P) := Matrix.isUnit_lqrControlHessian B hR hP
  have hSK : Matrix.lqrControlHessian B R P * K = Bᵀ * P * A :=
    Matrix.lqrControlHessian_mul_lqrGain A B hS
  rw [Matrix.lqrControlHessian_def, Matrix.add_mul] at hSK
  have hRK : R * K = Bᵀ * P * (A - B * K) := by
    rw [Matrix.mul_sub]
    calc
      R * K = (R * K + Bᵀ * P * B * K) - Bᵀ * P * B * K := by abel
      _ = Bᵀ * P * A - Bᵀ * P * B * K := by rw [hSK]
      _ = Bᵀ * P * A - Bᵀ * P * (B * K) := by simp only [Matrix.mul_assoc]
  have hRdet : IsUnit R.det := isUnit_iff_ne_zero.mpr hR.det_pos.ne'
  have hRinv : R⁻¹ * R = 1 := Matrix.nonsing_inv_mul R hRdet
  have hK : K = R⁻¹ * Bᵀ * P * (A - B * K) := by
    calc
      K = (1 : Matrix m m ℝ) * K := (Matrix.one_mul K).symm
      _ = (R⁻¹ * R) * K := by rw [hRinv]
      _ = R⁻¹ * (R * K) := Matrix.mul_assoc _ _ _
      _ = R⁻¹ * (Bᵀ * P * (A - B * K)) := by rw [hRK]
      _ = R⁻¹ * Bᵀ * P * (A - B * K) := by simp only [Matrix.mul_assoc]
  have hAF : A - lqrClosedLoop A B R P = B * K := by
    rw [lqrClosedLoop_def]
    abel
  rw [hAF, lqrClosedLoop_def]
  calc
    B * R⁻¹ * Bᵀ * P * (A - B * K) = B * (R⁻¹ * Bᵀ * P * (A - B * K)) := by
      simp only [Matrix.mul_assoc]
    _ = B * K := by rw [← hK]

end SingleStep

section FiniteHorizonResults

variable {n m : Type*} [Fintype n] [Fintype m] [DecidableEq m]

/-- Each backward Riccati iterate `P_t` is symmetric positive semidefinite whenever `Q ≽ 0`,
`R ≻ 0`, and the terminal cost satisfies `Q_T ≽ 0`. -/
theorem finiteHorizonRiccati_posSemidef
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) {Q : Matrix n n ℝ} {R : Matrix m m ℝ}
    {Q_T : Matrix n n ℝ} (hQ : Q.PosSemidef) (hR : R.PosDef) (hQT : Q_T.PosSemidef)
    (T t : ℕ) :
    (finiteHorizonRiccati A B Q R Q_T T t).PosSemidef := by
  rw [finiteHorizonRiccati_def]
  exact Matrix.posSemidef_riccatiIter A B hQ hR hQT (T - t)

/-- General finite-horizon Sylvester-type Riccati identity `P_t - Aᵀ P_{t+1} F_t = Q` for any
terminal cost `Q_T` and time index `t < T`. -/
theorem finiteHorizon_sylvester_general
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (Q : Matrix n n ℝ) (R : Matrix m m ℝ)
    (Q_T : Matrix n n ℝ) {T t : ℕ} (ht : t < T) :
    finiteHorizonRiccati A B Q R Q_T T t -
      Aᵀ * finiteHorizonRiccati A B Q R Q_T T (t + 1) *
        finiteHorizonClosedLoop A B Q R Q_T T t = Q := by
  rw [finiteHorizonRiccati_step A B Q R Q_T ht, finiteHorizonClosedLoop_def]
  exact riccatiStep_sub_transpose_mul_closedLoop A B Q R
    (finiteHorizonRiccati A B Q R Q_T T (t + 1))

/-- General finite-horizon linear gain identity `B R⁻¹ Bᵀ P_{t+1} F_t = A - F_t` for any
positive semidefinite terminal cost `Q_T` and time index `t`. -/
theorem finiteHorizon_linear_general
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) {Q : Matrix n n ℝ} {R : Matrix m m ℝ}
    {Q_T : Matrix n n ℝ} (hQ : Q.PosSemidef) (hR : R.PosDef) (hQT : Q_T.PosSemidef)
    (T t : ℕ) :
    B * R⁻¹ * Bᵀ * finiteHorizonRiccati A B Q R Q_T T (t + 1) *
      finiteHorizonClosedLoop A B Q R Q_T T t =
        A - finiteHorizonClosedLoop A B Q R Q_T T t := by
  rw [finiteHorizonClosedLoop_def]
  exact mul_inv_transpose_mul_closedLoop A B hR
    (finiteHorizonRiccati_posSemidef A B hQ hR hQT T (t + 1))

/-- Finite-horizon closed-loop recovery system (Proposition 3): under terminal cost `Q_T = Q`
with `Q ≽ 0` and `R ≻ 0`, the backward Riccati sequence `P_t` and closed-loop matrices `F_t`
satisfy the coupled Sylvester recursion `P_t - Aᵀ P_{t+1} F_t = Q`, the linear relation
`B R⁻¹ Bᵀ P_{t+1} F_t = A - F_t` for all `t < T`, and the terminal condition `P_T = Q`. -/
theorem prop3_finite_horizon_recovery
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) {Q : Matrix n n ℝ} {R : Matrix m m ℝ}
    (hQ : Q.PosSemidef) (hR : R.PosDef) (T : ℕ) :
    (∀ t, t < T →
      finiteHorizonRiccati A B Q R Q T t -
        Aᵀ * finiteHorizonRiccati A B Q R Q T (t + 1) *
          finiteHorizonClosedLoop A B Q R Q T t = Q) ∧
    (∀ t, t < T →
      B * R⁻¹ * Bᵀ * finiteHorizonRiccati A B Q R Q T (t + 1) *
        finiteHorizonClosedLoop A B Q R Q T t =
          A - finiteHorizonClosedLoop A B Q R Q T t) ∧
    finiteHorizonRiccati A B Q R Q T T = Q := by
  refine ⟨fun t ht ↦ ?_, fun t _ ↦ ?_, ?_⟩
  · exact finiteHorizon_sylvester_general A B Q R Q ht
  · exact finiteHorizon_linear_general A B hQ hR hQ T t
  · exact finiteHorizonRiccati_terminal A B Q R Q T

/-- Terminal-step link between `(A, B, Q, R)` and the final closed-loop matrix `F_{T-1}`:
for `1 ≤ T`, `B R⁻¹ Bᵀ Q F_{T-1} = A - F_{T-1}` and equivalently
`A = (B R⁻¹ Bᵀ Q + I) F_{T-1}`. -/
theorem terminal_condition_eq
    [DecidableEq n] (A : Matrix n n ℝ) (B : Matrix n m ℝ) {Q : Matrix n n ℝ} {R : Matrix m m ℝ}
    (hQ : Q.PosSemidef) (hR : R.PosDef) {T : ℕ} (hT : 1 ≤ T) :
    B * R⁻¹ * Bᵀ * Q * finiteHorizonClosedLoop A B Q R Q T (T - 1) =
      A - finiteHorizonClosedLoop A B Q R Q T (T - 1) ∧
    A = (B * R⁻¹ * Bᵀ * Q + 1) * finiteHorizonClosedLoop A B Q R Q T (T - 1) := by
  have hsucc : T - 1 + 1 = T := by omega
  have hlin := finiteHorizon_linear_general A B hQ hR hQ T (T - 1)
  rw [hsucc, finiteHorizonRiccati_terminal] at hlin
  refine ⟨hlin, ?_⟩
  rw [Matrix.add_mul, Matrix.one_mul, hlin]
  abel

/-- Joint `(A, Q)` recovery equations in the unit-actuation case `B = I`, `R = I`:
for `2 ≤ T` and invertible final closed-loop matrices `F_{T-1}` and `F_{T-2}`, the cost
matrix `Q` is explicitly determined by `(A, F_{T-1})` via `Q = (A - F_{T-1}) F_{T-1}⁻¹`,
and `A` satisfies the closed algebraic equation
`(A - F_{T-1}) F_{T-1}⁻¹ = (A - F_{T-2}) F_{T-2}⁻¹ - Aᵀ (A - F_{T-1})`. -/
theorem finite_horizon_AQ_recovery_unit_BR
    [DecidableEq n] (A : Matrix n n ℝ) {Q : Matrix n n ℝ}
    (hQ : Q.PosSemidef) {T : ℕ} (hT : 2 ≤ T)
    (hF1 : IsUnit (finiteHorizonClosedLoop A (1 : Matrix n n ℝ) Q 1 Q T (T - 1)))
    (hF2 : IsUnit (finiteHorizonClosedLoop A (1 : Matrix n n ℝ) Q 1 Q T (T - 2))) :
    Q = (A - finiteHorizonClosedLoop A (1 : Matrix n n ℝ) Q 1 Q T (T - 1)) *
          (finiteHorizonClosedLoop A (1 : Matrix n n ℝ) Q 1 Q T (T - 1))⁻¹ ∧
    (A - finiteHorizonClosedLoop A (1 : Matrix n n ℝ) Q 1 Q T (T - 1)) *
      (finiteHorizonClosedLoop A (1 : Matrix n n ℝ) Q 1 Q T (T - 1))⁻¹ =
        (A - finiteHorizonClosedLoop A (1 : Matrix n n ℝ) Q 1 Q T (T - 2)) *
          (finiteHorizonClosedLoop A (1 : Matrix n n ℝ) Q 1 Q T (T - 2))⁻¹ -
            Aᵀ * (A - finiteHorizonClosedLoop A (1 : Matrix n n ℝ) Q 1 Q T (T - 1)) := by
  set F1 := finiteHorizonClosedLoop A (1 : Matrix n n ℝ) Q 1 Q T (T - 1)
  set F2 := finiteHorizonClosedLoop A (1 : Matrix n n ℝ) Q 1 Q T (T - 2)
  set P1 := finiteHorizonRiccati A (1 : Matrix n n ℝ) Q 1 Q T (T - 1)
  have hR : (1 : Matrix n n ℝ).PosDef := Matrix.PosDef.one
  have hT1 : 1 ≤ T := by omega
  have ht1 : T - 1 < T := by omega
  have hsucc1 : T - 1 + 1 = T := by omega
  have hsucc2 : T - 2 + 1 = T - 1 := by omega
  have hterm : Q * F1 = A - F1 := by
    have h := (terminal_condition_eq A (1 : Matrix n n ℝ) hQ hR hT1).1
    simpa [F1] using h
  have hF1_inv : F1 * F1⁻¹ = 1 :=
    Matrix.mul_nonsing_inv F1 ((Matrix.isUnit_iff_isUnit_det F1).mp hF1)
  have hF2_inv : F2 * F2⁻¹ = 1 :=
    Matrix.mul_nonsing_inv F2 ((Matrix.isUnit_iff_isUnit_det F2).mp hF2)
  have hQeq : Q = (A - F1) * F1⁻¹ := by
    calc
      Q = Q * 1 := (Matrix.mul_one Q).symm
      _ = Q * (F1 * F1⁻¹) := by rw [hF1_inv]
      _ = (Q * F1) * F1⁻¹ := (Matrix.mul_assoc Q F1 F1⁻¹).symm
      _ = (A - F1) * F1⁻¹ := by rw [hterm]
  have hlin2 : P1 * F2 = A - F2 := by
    have h := finiteHorizon_linear_general A (1 : Matrix n n ℝ) hQ hR hQ T (T - 2)
    rw [hsucc2] at h
    simpa [P1, F2] using h
  have hP1 : P1 = (A - F2) * F2⁻¹ := by
    calc
      P1 = P1 * 1 := (Matrix.mul_one P1).symm
      _ = P1 * (F2 * F2⁻¹) := by rw [hF2_inv]
      _ = (P1 * F2) * F2⁻¹ := (Matrix.mul_assoc P1 F2 F2⁻¹).symm
      _ = (A - F2) * F2⁻¹ := by rw [hlin2]
  have hsylv1 : P1 - Aᵀ * Q * F1 = Q := by
    have h := finiteHorizon_sylvester_general A (1 : Matrix n n ℝ) Q 1 Q ht1
    rw [hsucc1, finiteHorizonRiccati_terminal] at h
    exact h
  refine ⟨hQeq, ?_⟩
  calc
    (A - F1) * F1⁻¹ = Q := hQeq.symm
    _ = P1 - Aᵀ * Q * F1 := hsylv1.symm
    _ = (A - F2) * F2⁻¹ - Aᵀ * (Q * F1) := by rw [hP1, Matrix.mul_assoc]
    _ = (A - F2) * F2⁻¹ - Aᵀ * (A - F1) := by rw [hterm]

end FiniteHorizonResults

end Papers.arxiv_2502_15014
