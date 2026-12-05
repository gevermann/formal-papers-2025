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
public import TauCeti.Analysis.Matrix.Sqrt
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Infinite-Horizon LQR Identifiability Analysis

This module formalizes Section 3 of Geadah et al. (`arXiv:2502.15014`), proved entirely under
standard Lean axioms:

1. **Woodbury and DARE-to-Sylvester identities**:
   `woodbury_closedLoop_mul_eq_one`, `lqrClosedLoop_eq_mul_left`,
   `one_add_mul_lqrClosedLoop_eq`, `lqr_linear_recovery_eq`, `riccatiStep_eq_add_mul_lqrClosedLoop`,
   and `lqr_sylvester_eq_of_dare`.
2. **Proposition 1 (counterexamples and sharp repairs)**:
   - Sharp repairs: `prop1_dare_solution_satisfies` and `prop1_unique_of_sylvester_injective`.
   - Counterexample to Sylvester uniqueness under stabilizability/controllability:
     `prop1_sylvester_not_unique_counterexample`.
   - Counterexample to the sign remark on shared eigenvalues of `F⁻¹` and `-Aᵀ`:
     `prop1_sign_remark_counterexample`.
3. **Proposition 2 (formal disproofs of the iterative recovery claim)**:
   - Non-identifiability of `A` from `(B, R, Q, F_ss)`: `prop2_A_not_identifiable_from_BRQF`.
   - Standing-hypothesis non-vacuity: `prop2_standing_hypotheses_nonvacuous`.
   - Disproof of monotonicity, lower bound, and convergence to `A`:
     `prop2_disproof_monotone_and_limit`.
   - Disproof of existence and positive-definiteness of `P₀` under the eigenvalue condition:
     `prop2_disproof_no_solution_and_not_posDef`.
   - Two-dimensional counterexample with invertible `F_ss` and `A₀ = I` yielding non-symmetric `P₀`:
     `prop2_disproof_nonsymmetric_fin_two`.
4. **Inline parameter-recovery and invariance derivations**:
   - Quadratic equation for `A` when `B = R = I`: `solving_for_A_unit_BR_iff`.
   - Orthogonal transformation invariance of `B R⁻¹ Bᵀ`, the Riccati operator, and closed-loop
     dynamics: `orthogonal_transform_B_preserves_control_gramian` and
     `orthogonal_transform_B_preserves_riccati_and_closedLoop`.
   - Recovery of `P` and `Q` when `B R⁻¹ Bᵀ` and `F` are invertible: `solving_for_Q_of_isUnit`.
-/

public section

namespace Papers.arxiv_2502_15014

open Matrix Filter
open scoped Matrix Topology MatrixOrder

/-! ### Part 1: Core LQR Woodbury and DARE-to-Sylvester Identities -/

section WoodburyAndSylvester

variable {n m : Type*} [Fintype n] [Fintype m] [DecidableEq m]

/-- Woodbury matrix identity for the discrete-time LQR closed-loop factor: for positive definite
`R` and positive semidefinite `P`, `(I + B R⁻¹ Bᵀ P)(I - B (R + Bᵀ P B)⁻¹ Bᵀ P) = I`. -/
theorem woodbury_closedLoop_mul_eq_one [DecidableEq n] (B : Matrix n m ℝ) {R : Matrix m m ℝ}
    {P : Matrix n n ℝ} (hR : R.PosDef) (hP : P.PosSemidef) :
    (1 + B * R⁻¹ * Bᵀ * P) * (1 - B * (Matrix.lqrControlHessian B R P)⁻¹ * Bᵀ * P) = 1 := by
  set S : Matrix m m ℝ := Matrix.lqrControlHessian B R P
  have hS : IsUnit S := Matrix.isUnit_lqrControlHessian B hR hP
  have hR_inv : R⁻¹ * R = 1 :=
    Matrix.nonsing_inv_mul R ((Matrix.isUnit_iff_isUnit_det R).mp hR.isUnit)
  have hS_inv : S * S⁻¹ = 1 :=
    Matrix.mul_nonsing_inv S ((Matrix.isUnit_iff_isUnit_det S).mp hS)
  have hcancel :
      B * S⁻¹ * Bᵀ * P + B * R⁻¹ * Bᵀ * P * (B * S⁻¹ * Bᵀ * P) = B * R⁻¹ * Bᵀ * P := by
    calc
      B * S⁻¹ * Bᵀ * P + B * R⁻¹ * Bᵀ * P * (B * S⁻¹ * Bᵀ * P)
          = B * (1 * S⁻¹) * Bᵀ * P + B * (R⁻¹ * (Bᵀ * P * B) * S⁻¹) * Bᵀ * P := by
            simp only [one_mul, Matrix.mul_assoc]
      _ = B * ((R⁻¹ * R) * S⁻¹) * Bᵀ * P + B * (R⁻¹ * (Bᵀ * P * B) * S⁻¹) * Bᵀ * P := by
            rw [hR_inv]
      _ = B * (R⁻¹ * (R + Bᵀ * P * B) * S⁻¹) * Bᵀ * P := by
            simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
      _ = B * (R⁻¹ * (S * S⁻¹)) * Bᵀ * P := by
            rw [← Matrix.lqrControlHessian_def B R P, Matrix.mul_assoc R⁻¹ S S⁻¹]
      _ = B * R⁻¹ * Bᵀ * P := by
            rw [hS_inv, mul_one, Matrix.mul_assoc, Matrix.mul_assoc]
  calc
    (1 + B * R⁻¹ * Bᵀ * P) * (1 - B * S⁻¹ * Bᵀ * P)
        = 1 + B * R⁻¹ * Bᵀ * P -
            (B * S⁻¹ * Bᵀ * P + B * R⁻¹ * Bᵀ * P * (B * S⁻¹ * Bᵀ * P)) := by
          simp only [Matrix.mul_sub, Matrix.add_mul, one_mul, mul_one]
    _ = 1 := by rw [hcancel, add_sub_cancel_right]

/-- The LQR closed-loop matrix factors on the left as
`F = (I - B (R + Bᵀ P B)⁻¹ Bᵀ P) A`. -/
theorem lqrClosedLoop_eq_mul_left [DecidableEq n] (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (R : Matrix m m ℝ) (P : Matrix n n ℝ) :
    lqrClosedLoop A B R P =
      (1 - B * (Matrix.lqrControlHessian B R P)⁻¹ * Bᵀ * P) * A := by
  rw [lqrClosedLoop_def, Matrix.lqrGain_def, Matrix.sub_mul, one_mul]
  simp only [Matrix.mul_assoc]

/-- Woodbury relation recovering the open-loop dynamics from the closed-loop dynamics:
`(I + B R⁻¹ Bᵀ P) F = A`. -/
theorem one_add_mul_lqrClosedLoop_eq [DecidableEq n] (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    {R : Matrix m m ℝ} {P : Matrix n n ℝ} (hR : R.PosDef) (hP : P.PosSemidef) :
    (1 + B * R⁻¹ * Bᵀ * P) * lqrClosedLoop A B R P = A := by
  rw [lqrClosedLoop_eq_mul_left, ← Matrix.mul_assoc, woodbury_closedLoop_mul_eq_one B hR hP,
    one_mul]

/-- Linear parameter-recovery matrix equation `B R⁻¹ Bᵀ P F = A - F` for the LQR closed-loop
dynamics `F = lqrClosedLoop A B R P`. -/
theorem lqr_linear_recovery_eq (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    {R : Matrix m m ℝ} {P : Matrix n n ℝ} (hR : R.PosDef) (hP : P.PosSemidef) :
    B * R⁻¹ * Bᵀ * P * lqrClosedLoop A B R P = A - lqrClosedLoop A B R P := by
  classical
  have h := one_add_mul_lqrClosedLoop_eq A B hR hP
  rw [Matrix.add_mul, one_mul] at h
  exact eq_sub_of_add_eq' h

/-- The discrete Riccati step expresses directly in terms of the closed-loop matrix as
`riccatiStep A B Q R P = Q + Aᵀ P F`. -/
theorem riccatiStep_eq_add_mul_lqrClosedLoop (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (Q : Matrix n n ℝ) (R : Matrix m m ℝ) (P : Matrix n n ℝ) :
    Matrix.riccatiStep A B Q R P = Q + Aᵀ * P * lqrClosedLoop A B R P := by
  rw [Matrix.riccatiStep_def, lqrClosedLoop_def, Matrix.lqrGain_def, Matrix.mul_sub]
  simp only [Matrix.mul_assoc]
  abel

/-- Any fixed point `P` of the discrete algebraic Riccati equation satisfies the Sylvester
equation `P - Aᵀ P F = Q` with `F = lqrClosedLoop A B R P`. -/
theorem lqr_sylvester_eq_of_dare {A Q P : Matrix n n ℝ} {B : Matrix n m ℝ} {R : Matrix m m ℝ}
    (hdare : Matrix.riccatiStep A B Q R P = P) :
    sylvesterMap A (lqrClosedLoop A B R P) P = Q := by
  rw [sylvesterMap_apply]
  have h : Q + Aᵀ * P * lqrClosedLoop A B R P = P := by
    rw [← riccatiStep_eq_add_mul_lqrClosedLoop, hdare]
  exact sub_eq_of_eq_add h.symm

end WoodburyAndSylvester

/-! ### Part 2: Proposition 1 — Sharp Repairs and Counterexamples -/

section Prop1Repairs

variable {n m : Type*} [Fintype n] [Fintype m] [DecidableEq m]

/-- Any positive semidefinite DARE solution `P` simultaneously satisfies the Sylvester equation
`P - Aᵀ P F = Q` and the linear recovery equation `B R⁻¹ Bᵀ P F = A - F`. -/
theorem prop1_dare_solution_satisfies {A Q P : Matrix n n ℝ} {B : Matrix n m ℝ}
    {R : Matrix m m ℝ} (hR : R.PosDef) (hP : P.PosSemidef)
    (hdare : Matrix.riccatiStep A B Q R P = P) :
    sylvesterMap A (lqrClosedLoop A B R P) P = Q ∧
      B * R⁻¹ * Bᵀ * P * lqrClosedLoop A B R P = A - lqrClosedLoop A B R P :=
  ⟨lqr_sylvester_eq_of_dare hdare, lqr_linear_recovery_eq A B hR hP⟩

/-- Sharp repair of the uniqueness and recovery claim: when the Sylvester operator
`P' ↦ P' - Aᵀ P' F` is injective, the DARE solution `P` is the unique solution of
`sylvesterMap A F P' = Q`, and every solution `P'` satisfies `B R⁻¹ Bᵀ P' F = A - F`. -/
theorem prop1_unique_of_sylvester_injective {A Q P : Matrix n n ℝ} {B : Matrix n m ℝ}
    {R : Matrix m m ℝ} (hR : R.PosDef) (hP : P.PosSemidef)
    (hdare : Matrix.riccatiStep A B Q R P = P)
    (hinj : Function.Injective (sylvesterMap A (lqrClosedLoop A B R P))) :
    (∃! P' : Matrix n n ℝ, sylvesterMap A (lqrClosedLoop A B R P) P' = Q) ∧
      ∀ P' : Matrix n n ℝ, sylvesterMap A (lqrClosedLoop A B R P) P' = Q →
        P' = P ∧ B * R⁻¹ * Bᵀ * P' * lqrClosedLoop A B R P = A - lqrClosedLoop A B R P := by
  have ⟨hsylv, hlin⟩ := prop1_dare_solution_satisfies hR hP hdare
  have huniq : ∀ P' : Matrix n n ℝ, sylvesterMap A (lqrClosedLoop A B R P) P' = Q → P' = P :=
    fun P' hP' ↦ hinj (hP'.trans hsylv.symm)
  refine ⟨⟨P, hsylv, huniq⟩, fun P' hP' ↦ ?_⟩
  have heq : P' = P := huniq P' hP'
  exact ⟨heq, heq ▸ hlin⟩

end Prop1Repairs

/-! #### Private Matrix Helpers for Concrete Witnesses -/

section ConcreteHelpers

private lemma isControllable_one {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) : Matrix.IsControllable A (1 : Matrix n n ℝ) := by
  rw [Matrix.isControllable_iff, Submodule.eq_top_iff']
  intro x
  simpa using Matrix.mulVec_mem_reachableSubmodule A (1 : Matrix n n ℝ) x

private lemma isObservable_one {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) : Matrix.IsObservable A (1 : Matrix n n ℝ) := by
  rw [Matrix.isObservable_iff_forall_eq_zero]
  intro x hx
  have h0 := hx 0
  simpa using h0

private lemma isSchurStable_diagonal {n : Type*} [Fintype n] [DecidableEq n]
    {d : n → ℝ} (hd : ∀ i, |d i| < 1) : (Matrix.diagonal d).IsSchurStable := by
  rw [Matrix.isSchurStable_iff]
  refine tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ ?_
  simp only [Matrix.diagonal_pow, Matrix.diagonal_apply, Matrix.zero_apply]
  by_cases hij : i = j
  · subst hij
    simpa using tendsto_pow_atTop_nhds_zero_of_abs_lt_one (hd i)
  · simp [hij]

private lemma inv_diagonal_of_ne_zero {n : Type*} [Fintype n] [DecidableEq n]
    {d : n → ℝ} (hd : ∀ i, d i ≠ 0) :
    (Matrix.diagonal d)⁻¹ = Matrix.diagonal (fun i ↦ (d i)⁻¹) := by
  apply Matrix.inv_eq_right_inv
  rw [Matrix.diagonal_mul_diagonal]
  ext i j
  by_cases hij : i = j
  · subst hij
    simp [mul_inv_cancel₀ (hd i)]
  · simp [hij]

private lemma isUnit_diagonal_of_ne_zero {n : Type*} [Fintype n] [DecidableEq n]
    {d : n → ℝ} (hd : ∀ i, d i ≠ 0) : IsUnit (Matrix.diagonal d) := by
  rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_diagonal]
  exact isUnit_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun i _ ↦ hd i)

private lemma posDef_diagonal_fin_two {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (Matrix.diagonal ![a, b]).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> simp
  · intro x hx
    have hne : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
      by_contra h
      push Not at h
      exact hx (funext fun i ↦ by fin_cases i <;> tauto)
    have hval : star x ⬝ᵥ Matrix.diagonal ![a, b] *ᵥ x = a * (x 0) ^ 2 + b * (x 1) ^ 2 := by
      simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two]
      ring
    rw [hval]
    rcases hne with h0 | h1
    · positivity
    · positivity

private lemma isUnit_fin_one_of_ne_zero {c : ℝ} (hc : c ≠ 0) :
    IsUnit (!![c] : Matrix (Fin 1) (Fin 1) ℝ) := by
  rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_fin_one]
  simpa using hc

private lemma inv_fin_one_of_ne_zero {c : ℝ} (hc : c ≠ 0) :
    (!![c] : Matrix (Fin 1) (Fin 1) ℝ)⁻¹ = !![c⁻¹] := by
  apply Matrix.inv_eq_right_inv
  ext i j; fin_cases i; fin_cases j
  simp [mul_inv_cancel₀ hc]

private lemma posDef_fin_one_of_pos {c : ℝ} (hc : 0 < c) :
    (!![c] : Matrix (Fin 1) (Fin 1) ℝ).PosDef := by
  have heq : (!![c] : Matrix (Fin 1) (Fin 1) ℝ) = c • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    ext i j; fin_cases i; fin_cases j; simp
  rw [heq]
  exact Matrix.PosDef.one.smul hc

private lemma not_posSemidef_fin_one_of_neg {c : ℝ} (hc : c < 0) :
    ¬ (!![c] : Matrix (Fin 1) (Fin 1) ℝ).PosSemidef := by
  intro hpsd
  have h := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hpsd).2 (fun _ : Fin 1 ↦ (1 : ℝ))
  simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_one, Pi.star_apply, star_trivial,
    Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_fin_one, one_mul, mul_one] at h
  linarith

private lemma isSchurStable_fin_one {c : ℝ} (hc : |c| < 1) :
    (!![c] : Matrix (Fin 1) (Fin 1) ℝ).IsSchurStable := by
  have heq : (!![c] : Matrix (Fin 1) (Fin 1) ℝ) = c • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    ext i j; fin_cases i; fin_cases j; simp
  rw [heq]
  exact Matrix.isSchurStable_smul_one hc

private lemma diagTwoLQR_closedLoop_aux (a₀ : ℝ) :
    lqrClosedLoop (Matrix.diagonal ![a₀, 1]) (1 : Matrix (Fin 2) (Fin 2) ℝ) 1
      (Matrix.diagonal ![(9 : ℝ), (2 : ℝ)]) = Matrix.diagonal ![a₀ / 10, (1 / 3 : ℝ)] := by
  have hH : Matrix.lqrControlHessian (1 : Matrix (Fin 2) (Fin 2) ℝ) 1
      (Matrix.diagonal ![(9 : ℝ), (2 : ℝ)]) = Matrix.diagonal ![(10 : ℝ), (3 : ℝ)] := by
    rw [Matrix.lqrControlHessian_def]
    ext i j; fin_cases i <;> fin_cases j <;> simp <;> norm_num
  have hHinv : (Matrix.lqrControlHessian (1 : Matrix (Fin 2) (Fin 2) ℝ) 1
      (Matrix.diagonal ![(9 : ℝ), (2 : ℝ)]))⁻¹ =
      Matrix.diagonal ![(1 / 10 : ℝ), (1 / 3 : ℝ)] := by
    rw [hH, inv_diagonal_of_ne_zero]
    · ext i j; fin_cases i <;> fin_cases j <;> simp
    · intro i; fin_cases i <;> norm_num
  rw [lqrClosedLoop_def, Matrix.lqrGain_def, hHinv]
  ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring

/-- Helper constructing a diagonal `2 × 2` infinite-horizon LQR system with `B = C = R = I₂`,
`Q = diag(9/10, 4/3)`, `P = diag(9, 2)`, and `A = diag(a₀, 1)` where `a₀² = 9`. -/
private noncomputable def diagTwoLQR (a₀ : ℝ) (ha₀ : a₀ ^ 2 = 9) (ha₀_abs : |a₀ / 10| < 1) :
    InfHorizonLQRParams (Fin 2) (Fin 2) (Fin 2) where
  A := Matrix.diagonal ![a₀, 1]
  B := 1
  Q := Matrix.diagonal ![(9 / 10 : ℝ), (4 / 3 : ℝ)]
  R := 1
  C := 1
  W₀ := 1
  W := 1
  V := 1
  P := Matrix.diagonal ![(9 : ℝ), (2 : ℝ)]
  hQ := (posDef_diagonal_fin_two (by norm_num) (by norm_num)).posSemidef
  hR := Matrix.PosDef.one
  hCtrl := isControllable_one (Matrix.diagonal ![a₀, 1])
  hObs := isObservable_one (Matrix.diagonal ![a₀, 1])
  hW₀ := Matrix.PosDef.one
  hW := Matrix.PosDef.one
  hV := Matrix.PosDef.one
  hP := by
    rw [Matrix.isStabilizingDARE_iff]
    refine ⟨(posDef_diagonal_fin_two (by norm_num) (by norm_num)).posSemidef, ?_, ?_⟩
    · rw [riccatiStep_eq_add_mul_lqrClosedLoop, diagTwoLQR_closedLoop_aux]
      ext i j; fin_cases i <;> fin_cases j <;> simp
      · nlinarith [ha₀]
      · norm_num
    · rw [← lqrClosedLoop_def, diagTwoLQR_closedLoop_aux]
      apply isSchurStable_diagonal
      intro i; fin_cases i
      · exact ha₀_abs
      · norm_num

private lemma diagTwoLQR_closedLoop (a₀ : ℝ) (ha₀ : a₀ ^ 2 = 9) (ha₀_abs : |a₀ / 10| < 1) :
    (diagTwoLQR a₀ ha₀ ha₀_abs).closedLoop = Matrix.diagonal ![a₀ / 10, (1 / 3 : ℝ)] := by
  rw [InfHorizonLQRParams.closedLoop_def]
  exact diagTwoLQR_closedLoop_aux a₀

end ConcreteHelpers

section Prop1Counterexamples

/-- Counterexample showing that stabilizability (even controllability and full-rank `Q, P, F_ss`)
does not imply uniqueness of the Sylvester equation `P' - Aᵀ P' F_ss = Q`, nor that every
solution `P'` satisfies `B R⁻¹ Bᵀ P' F_ss = A - F_ss`. -/
theorem prop1_sylvester_not_unique_counterexample :
    ∃ θ : InfHorizonLQRParams (Fin 2) (Fin 2) (Fin 2),
      θ.Q.PosDef ∧ θ.P.PosDef ∧ IsUnit θ.closedLoop ∧
      ∃ P' : Matrix (Fin 2) (Fin 2) ℝ,
        P' ≠ θ.P ∧
        sylvesterMap θ.A θ.closedLoop P' = θ.Q ∧
        θ.B * θ.R⁻¹ * θ.Bᵀ * P' * θ.closedLoop ≠ θ.A - θ.closedLoop := by
  let θ := diagTwoLQR 3 (by norm_num) (by norm_num)
  have hF : θ.closedLoop = Matrix.diagonal ![(3 / 10 : ℝ), (1 / 3 : ℝ)] :=
    diagTwoLQR_closedLoop 3 (by norm_num) (by norm_num)
  have hQ : θ.Q.PosDef := posDef_diagonal_fin_two (by norm_num) (by norm_num)
  have hP : θ.P.PosDef := posDef_diagonal_fin_two (by norm_num) (by norm_num)
  have hFunit : IsUnit θ.closedLoop := by
    rw [hF]
    apply isUnit_diagonal_of_ne_zero
    intro i; fin_cases i <;> norm_num
  let P' : Matrix (Fin 2) (Fin 2) ℝ := !![9, 1; 0, 2]
  refine ⟨θ, hQ, hP, hFunit, P', ?_, ?_, ?_⟩
  · intro heq
    have h01 := congr_fun (congr_fun heq 0) 1
    simp [P', θ, diagTwoLQR] at h01
  · rw [sylvesterMap_apply, hF]
    ext i j; fin_cases i <;> fin_cases j <;> simp [P', θ, diagTwoLQR] <;> norm_num
  · intro hlin
    rw [hF] at hlin
    have h01 := congr_fun (congr_fun hlin 0) 1
    simp [P', θ, diagTwoLQR] at h01

/-- Counterexample showing that under all standing assumptions (and even when the Sylvester
operator `P' ↦ P' - Aᵀ P' F_ss` is injective), `F_ss⁻¹` and `-Aᵀ` can still share an eigenvalue
(`λ = 3`). -/
theorem prop1_sign_remark_counterexample :
    ∃ θ : InfHorizonLQRParams (Fin 2) (Fin 2) (Fin 2),
      θ.Q.PosDef ∧ θ.P.PosDef ∧ IsUnit θ.closedLoop ∧
      Function.Injective (sylvesterMap θ.A θ.closedLoop) ∧
      ∃ (lam : ℝ) (v w : Fin 2 → ℝ),
        v ≠ 0 ∧ w ≠ 0 ∧
        θ.closedLoop⁻¹ *ᵥ v = lam • v ∧ (-θ.Aᵀ) *ᵥ w = lam • w := by
  let θ := diagTwoLQR (-3) (by norm_num) (by norm_num)
  have hF : θ.closedLoop = Matrix.diagonal ![(-3 / 10 : ℝ), (1 / 3 : ℝ)] :=
    diagTwoLQR_closedLoop (-3) (by norm_num) (by norm_num)
  have hQ : θ.Q.PosDef := posDef_diagonal_fin_two (by norm_num) (by norm_num)
  have hP : θ.P.PosDef := posDef_diagonal_fin_two (by norm_num) (by norm_num)
  have hFunit : IsUnit θ.closedLoop := by
    rw [hF]
    apply isUnit_diagonal_of_ne_zero
    intro i; fin_cases i <;> norm_num
  have hFinv : θ.closedLoop⁻¹ = Matrix.diagonal ![(-10 / 3 : ℝ), (3 : ℝ)] := by
    rw [hF, inv_diagonal_of_ne_zero]
    · ext i j; fin_cases i <;> fin_cases j <;> simp; norm_num
    · intro i; fin_cases i <;> norm_num
  have hinj : Function.Injective (sylvesterMap θ.A θ.closedLoop) := by
    intro X Y hXY
    rw [sylvesterMap_apply, sylvesterMap_apply, hF] at hXY
    ext i j
    have hij := congr_fun (congr_fun hXY i) j
    fin_cases i <;> fin_cases j <;> simp [θ, diagTwoLQR] at hij ⊢ <;> linarith
  refine ⟨θ, hQ, hP, hFunit, hinj, 3, ![0, 1], ![1, 0], ?_, ?_, ?_, ?_⟩
  · intro hv; have := congr_fun hv 1; norm_num at this
  · intro hw; have := congr_fun hw 0; norm_num at this
  · rw [hFinv]
    ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct]
  · ext i; fin_cases i <;> simp [θ, diagTwoLQR, Matrix.mulVec, dotProduct]

end Prop1Counterexamples

/-! ### Part 3: Proposition 2 — Disproof of Iterative Recovery and Non-Vacuity -/

section Prop2Disproof

private noncomputable def fScalar : ℝ := (3 - √5) / 2

private lemma sqrt5_sq : (√5 : ℝ) ^ 2 = 5 := Real.sq_sqrt (by norm_num)

private lemma two_lt_sqrt5 : (2 : ℝ) < √5 := by
  have h : (2 : ℝ) ^ 2 < (√5) ^ 2 := by rw [sqrt5_sq]; norm_num
  nlinarith [Real.sqrt_nonneg 5]

private lemma sqrt5_lt_three : √5 < (3 : ℝ) := by
  have h : (√5) ^ 2 < (3 : ℝ) ^ 2 := by rw [sqrt5_sq]; norm_num
  nlinarith [Real.sqrt_nonneg 5]

private lemma fScalar_pos : 0 < fScalar := by
  dsimp [fScalar]; linarith [sqrt5_lt_three]

private lemma fScalar_lt_one : fScalar < 1 := by
  dsimp [fScalar]; linarith [two_lt_sqrt5]

private lemma fScalar_abs_lt_one : |fScalar| < 1 :=
  abs_lt.mpr ⟨by linarith [fScalar_pos], fScalar_lt_one⟩

private lemma fScalar_sq : fScalar ^ 2 = 3 * fScalar - 1 := by
  dsimp [fScalar]
  nlinarith [sqrt5_sq]

private lemma scalarLQR1_closedLoop_aux :
    lqrClosedLoop (!![1] : Matrix (Fin 1) (Fin 1) ℝ) (1 : Matrix (Fin 1) (Fin 1) ℝ) 1
      !![(1 + √5) / 2] = !![fScalar] := by
  have hden : (3 + √5) / 2 ≠ 0 := by linarith [two_lt_sqrt5]
  have hH : Matrix.lqrControlHessian (1 : Matrix (Fin 1) (Fin 1) ℝ) 1 !![(1 + √5) / 2] =
      !![(3 + √5) / 2] := by
    rw [Matrix.lqrControlHessian_def]
    ext i j; fin_cases i; fin_cases j; simp; ring
  have hHinv : (Matrix.lqrControlHessian (1 : Matrix (Fin 1) (Fin 1) ℝ) 1 !![(1 + √5) / 2])⁻¹ =
      !![fScalar] := by
    rw [hH, inv_fin_one_of_ne_zero hden]
    have hprod : ((3 + √5) / 2 : ℝ) * fScalar = 1 := by dsimp [fScalar]; nlinarith [sqrt5_sq]
    rw [inv_eq_of_mul_eq_one_right hprod]
  rw [lqrClosedLoop_def, Matrix.lqrGain_def, hHinv]
  ext i j; fin_cases i; fin_cases j
  simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_one,
    Matrix.transpose_apply, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_fin_one,
    ite_true, one_mul, mul_one]
  dsimp [fScalar]; nlinarith [sqrt5_sq]

private lemma scalarLQR2_closedLoop_aux :
    lqrClosedLoop (!![2] : Matrix (Fin 1) (Fin 1) ℝ) (1 : Matrix (Fin 1) (Fin 1) ℝ) 1
      !![2 + √5] = !![fScalar] := by
  have hden : (3 + √5 : ℝ) ≠ 0 := by linarith [two_lt_sqrt5]
  have hH : Matrix.lqrControlHessian (1 : Matrix (Fin 1) (Fin 1) ℝ) 1 !![2 + √5] =
      !![3 + √5] := by
    rw [Matrix.lqrControlHessian_def]
    ext i j; fin_cases i; fin_cases j; simp; ring
  have hHinv : (Matrix.lqrControlHessian (1 : Matrix (Fin 1) (Fin 1) ℝ) 1 !![2 + √5])⁻¹ =
      !![fScalar / 2] := by
    rw [hH, inv_fin_one_of_ne_zero hden]
    have hprod : (3 + √5 : ℝ) * (fScalar / 2) = 1 := by dsimp [fScalar]; nlinarith [sqrt5_sq]
    rw [inv_eq_of_mul_eq_one_right hprod]
  rw [lqrClosedLoop_def, Matrix.lqrGain_def, hHinv]
  ext i j; fin_cases i; fin_cases j
  simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_one,
    Matrix.transpose_apply, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_fin_one,
    ite_true, one_mul]
  dsimp [fScalar]; nlinarith [sqrt5_sq]

/-- Scalar `1 × 1` infinite-horizon LQR system with `A = !![1]`, `B = Q = R = C = 1`,
`P = !![(1 + √5) / 2]`, and `F_ss = !![fScalar]`. -/
private noncomputable def scalarLQR1 : InfHorizonLQRParams (Fin 1) (Fin 1) (Fin 1) where
  A := !![1]
  B := 1
  Q := 1
  R := 1
  C := 1
  W₀ := 1
  W := 1
  V := 1
  P := !![(1 + √5) / 2]
  hQ := Matrix.PosDef.one.posSemidef
  hR := Matrix.PosDef.one
  hCtrl := isControllable_one !![1]
  hObs := isObservable_one !![1]
  hW₀ := Matrix.PosDef.one
  hW := Matrix.PosDef.one
  hV := Matrix.PosDef.one
  hP := by
    rw [Matrix.isStabilizingDARE_iff]
    refine ⟨(posDef_fin_one_of_pos (by linarith [two_lt_sqrt5])).posSemidef, ?_, ?_⟩
    · rw [riccatiStep_eq_add_mul_lqrClosedLoop, scalarLQR1_closedLoop_aux]
      ext i j; fin_cases i; fin_cases j
      simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_one,
        Matrix.transpose_apply, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_fin_one,
        ite_true, one_mul]
      dsimp [fScalar]; nlinarith [sqrt5_sq]
    · rw [← lqrClosedLoop_def, scalarLQR1_closedLoop_aux]
      exact isSchurStable_fin_one fScalar_abs_lt_one

/-- Scalar `1 × 1` infinite-horizon LQR system with `A = !![2]`, `B = Q = R = C = 1`,
`P = !![2 + √5]`, and the same closed-loop matrix `F_ss = !![fScalar]`. -/
private noncomputable def scalarLQR2 : InfHorizonLQRParams (Fin 1) (Fin 1) (Fin 1) where
  A := !![2]
  B := 1
  Q := 1
  R := 1
  C := 1
  W₀ := 1
  W := 1
  V := 1
  P := !![2 + √5]
  hQ := Matrix.PosDef.one.posSemidef
  hR := Matrix.PosDef.one
  hCtrl := isControllable_one !![2]
  hObs := isObservable_one !![2]
  hW₀ := Matrix.PosDef.one
  hW := Matrix.PosDef.one
  hV := Matrix.PosDef.one
  hP := by
    rw [Matrix.isStabilizingDARE_iff]
    refine ⟨(posDef_fin_one_of_pos (by linarith [two_lt_sqrt5])).posSemidef, ?_, ?_⟩
    · rw [riccatiStep_eq_add_mul_lqrClosedLoop, scalarLQR2_closedLoop_aux]
      ext i j; fin_cases i; fin_cases j
      simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_one,
        Matrix.transpose_apply, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_fin_one,
        ite_true]
      dsimp [fScalar]; nlinarith [sqrt5_sq]
    · rw [← lqrClosedLoop_def, scalarLQR2_closedLoop_aux]
      exact isSchurStable_fin_one fScalar_abs_lt_one

private lemma scalarLQR1_closedLoop : scalarLQR1.closedLoop = !![fScalar] := by
  rw [InfHorizonLQRParams.closedLoop_def]
  exact scalarLQR1_closedLoop_aux

private lemma scalarLQR2_closedLoop : scalarLQR2.closedLoop = !![fScalar] := by
  rw [InfHorizonLQRParams.closedLoop_def]
  exact scalarLQR2_closedLoop_aux

/-- Open-loop dynamics `A` is not uniquely identifiable from `(B, R, Q, F_ss)`: the two distinct
`1 × 1` infinite-horizon LQR systems `A₁ = !![1]` and `A₂ = !![2]` share identical `B, R, Q, C`,
noise covariances, and closed-loop matrix `F_ss = !![(3 - √5) / 2]`. -/
theorem prop2_A_not_identifiable_from_BRQF :
    ∃ θ₁ θ₂ : InfHorizonLQRParams (Fin 1) (Fin 1) (Fin 1),
      θ₁.Q.PosDef ∧ θ₂.Q.PosDef ∧
      θ₁.B = 1 ∧ θ₂.B = 1 ∧ θ₁.R = 1 ∧ θ₂.R = 1 ∧
      θ₁.Q = 1 ∧ θ₂.Q = 1 ∧ θ₁.C = 1 ∧ θ₂.C = 1 ∧
      θ₁.A = !![1] ∧ θ₂.A = !![2] ∧ θ₁.A ≠ θ₂.A ∧
      θ₁.P = !![(1 + √5) / 2] ∧ θ₂.P = !![2 + √5] ∧
      θ₁.closedLoop = !![(3 - √5) / 2] ∧ θ₂.closedLoop = !![(3 - √5) / 2] := by
  refine ⟨scalarLQR1, scalarLQR2, Matrix.PosDef.one, Matrix.PosDef.one,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, rfl, rfl,
    scalarLQR1_closedLoop, scalarLQR2_closedLoop⟩
  intro h
  have h0 := congr_fun (congr_fun h 0) 0
  simp [scalarLQR1, scalarLQR2] at h0

/-- Scalar recurrence `a_{j+1} = (1 + 1 / (1 - f a_j)) f` starting at `a_0 = 0`. -/
private noncomputable def iterAScalar : ℕ → ℝ
  | 0 => 0
  | j + 1 => (1 + (1 - iterAScalar j * fScalar)⁻¹) * fScalar

private noncomputable def iterPScalar (j : ℕ) : ℝ :=
  (1 - iterAScalar j * fScalar)⁻¹

private lemma iterAScalar_bounds (j : ℕ) :
    0 ≤ iterAScalar j ∧ iterAScalar j ≤ 1 ∧ 1 - iterAScalar j ≤ fScalar ^ j := by
  induction j with
  | zero =>
    simp [iterAScalar]
  | succ k ih =>
    rcases ih with ⟨h0, h1, hpow⟩
    have hf0 : 0 < fScalar := fScalar_pos
    have hf1 : fScalar < 1 := fScalar_lt_one
    have hden_ge : 1 - fScalar ≤ 1 - iterAScalar k * fScalar := by nlinarith
    have hden_pos : 0 < 1 - iterAScalar k * fScalar := by linarith
    have hden_ne : 1 - iterAScalar k * fScalar ≠ 0 := ne_of_gt hden_pos
    have hstep_nonneg : 0 ≤ iterAScalar (k + 1) := by
      dsimp [iterAScalar]
      positivity
    have hsub_eq :
        1 - iterAScalar (k + 1) =
          fScalar * (1 - fScalar) * (1 - iterAScalar k) / (1 - iterAScalar k * fScalar) := by
      dsimp [iterAScalar]
      field_simp [hden_ne]
      nlinarith [fScalar_sq]
    have hsub_nonneg : 0 ≤ 1 - iterAScalar (k + 1) := by
      rw [hsub_eq]
      have hnum : 0 ≤ fScalar * (1 - fScalar) * (1 - iterAScalar k) := by
        have : 0 ≤ 1 - fScalar := by linarith
        have : 0 ≤ 1 - iterAScalar k := by linarith
        positivity
      exact div_nonneg hnum hden_pos.le
    have hsub_le : 1 - iterAScalar (k + 1) ≤ fScalar * (1 - iterAScalar k) := by
      rw [hsub_eq, div_le_iff₀ hden_pos]
      have hmul : 0 ≤ fScalar * (1 - iterAScalar k) := by
        have : 0 ≤ 1 - iterAScalar k := by linarith
        positivity
      nlinarith [hden_ge, hmul]
    refine ⟨hstep_nonneg, by linarith, ?_⟩
    calc
      1 - iterAScalar (k + 1) ≤ fScalar * (1 - iterAScalar k) := hsub_le
      _ ≤ fScalar * fScalar ^ k := by nlinarith [hpow]
      _ = fScalar ^ (k + 1) := by rw [pow_succ']

/-- Standard-Lean-axioms disproof of the iterative recovery proposition: on the genuine `1 × 1`
LQR system `A = !![2]`, `B = Q = R = C = 1`, `P_ss = !![2 + √5]` initialized at `A₀ = 0`
(which shares no eigenvalue with `-F_ss⁻¹`), the iteration produces unique positive definite
solutions `P_j` at every step, yet violates `P_ss ≦ P₁`, violates `P₂ ≦ P₁` (in fact
`P₁ < P₂`), and converges to `!![1] ≠ θ.A`. -/
theorem prop2_disproof_monotone_and_limit :
    ∃ (θ : InfHorizonLQRParams (Fin 1) (Fin 1) (Fin 1))
      (A_seq P_seq : ℕ → Matrix (Fin 1) (Fin 1) ℝ),
      θ.A = !![2] ∧ θ.B = 1 ∧ θ.Q = 1 ∧ θ.R = 1 ∧ θ.C = 1 ∧ θ.P = !![2 + √5] ∧
      θ.Q.PosDef ∧ θ.P.PosDef ∧ IsUnit θ.closedLoop ∧
      A_seq 0 = 0 ∧
      (¬ ∃ (lam : ℝ) (v w : Fin 1 → ℝ),
        v ≠ 0 ∧ w ≠ 0 ∧ A_seq 0 *ᵥ v = lam • v ∧ (-θ.closedLoop⁻¹) *ᵥ w = lam • w) ∧
      (∀ j, sylvesterMap (A_seq j) θ.closedLoop (P_seq j) = θ.Q) ∧
      (∀ j P', sylvesterMap (A_seq j) θ.closedLoop P' = θ.Q → P' = P_seq j) ∧
      (∀ j, A_seq (j + 1) = (1 + θ.B * θ.R⁻¹ * θ.Bᵀ * P_seq j) * θ.closedLoop) ∧
      (∀ j, (P_seq j).PosDef) ∧
      ¬ (P_seq 1 - θ.P).PosSemidef ∧
      ¬ (P_seq 1 - P_seq 2).PosSemidef ∧
      Tendsto A_seq atTop (𝓝 !![1]) ∧
      ¬ Tendsto A_seq atTop (𝓝 θ.A) := by
  let A_seq : ℕ → Matrix (Fin 1) (Fin 1) ℝ := fun j ↦ !![iterAScalar j]
  let P_seq : ℕ → Matrix (Fin 1) (Fin 1) ℝ := fun j ↦ !![iterPScalar j]
  have hden_pos : ∀ j, 0 < 1 - iterAScalar j * fScalar := fun j ↦ by
    have ⟨_, h1, _⟩ := iterAScalar_bounds j
    nlinarith [fScalar_pos, fScalar_lt_one]
  have hPpos : ∀ j, 0 < iterPScalar j := fun j ↦ inv_pos.mpr (hden_pos j)
  have hno_eig : ¬ ∃ (lam : ℝ) (v w : Fin 1 → ℝ),
      v ≠ 0 ∧ w ≠ 0 ∧ A_seq 0 *ᵥ v = lam • v ∧ (-scalarLQR2.closedLoop⁻¹) *ᵥ w = lam • w := by
    rintro ⟨lam, v, w, hv, hw, hAv, hFw⟩
    have hv0 : v 0 ≠ 0 := fun h ↦ hv (funext fun i ↦ by fin_cases i; exact h)
    have hw0 : w 0 ≠ 0 := fun h ↦ hw (funext fun i ↦ by fin_cases i; exact h)
    have hA0 : A_seq 0 = 0 := by ext i j; fin_cases i; fin_cases j; simp [A_seq, iterAScalar]
    rw [hA0] at hAv
    have hlam : lam = 0 := by
      have h0 := congr_fun hAv 0
      simp only [Matrix.zero_mulVec, Pi.zero_apply, Pi.smul_apply, smul_eq_mul] at h0
      exact (mul_eq_zero.mp h0.symm).resolve_right hv0
    rw [scalarLQR2_closedLoop, inv_fin_one_of_ne_zero (ne_of_gt fScalar_pos), hlam] at hFw
    have h0 := congr_fun hFw 0
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_one, Matrix.neg_apply, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_fin_one, Pi.smul_apply, smul_eq_mul, zero_mul] at h0
    have hfne : -fScalar⁻¹ ≠ 0 := neg_ne_zero.mpr (inv_ne_zero (ne_of_gt fScalar_pos))
    exact hw0 ((mul_eq_zero.mp h0).resolve_left hfne)
  have hsylv : ∀ j, sylvesterMap (A_seq j) scalarLQR2.closedLoop (P_seq j) = scalarLQR2.Q := by
    intro j
    rw [sylvesterMap_apply, scalarLQR2_closedLoop]
    ext i k; fin_cases i; fin_cases k
    simp only [A_seq, P_seq, scalarLQR2, Matrix.sub_apply, Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.one_apply, Fin.sum_univ_one, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_fin_one, ite_true]
    dsimp [iterPScalar]
    have hne : 1 - iterAScalar j * fScalar ≠ 0 := ne_of_gt (hden_pos j)
    field_simp [hne]
  have huniq : ∀ j P',
      sylvesterMap (A_seq j) scalarLQR2.closedLoop P' = scalarLQR2.Q → P' = P_seq j := by
    intro j P' hP'
    rw [sylvesterMap_apply, scalarLQR2_closedLoop] at hP'
    have h0 := congr_fun (congr_fun hP' 0) 0
    simp only [A_seq, scalarLQR2, Matrix.sub_apply, Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.one_apply, Fin.sum_univ_one, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_fin_one, ite_true] at h0
    have hval : P' 0 0 = iterPScalar j := by
      dsimp [iterPScalar]
      exact eq_inv_of_mul_eq_one_left (by linarith)
    ext i k; fin_cases i; fin_cases k
    simpa [P_seq] using hval
  have hrec : ∀ j, A_seq (j + 1) =
      (1 + scalarLQR2.B * scalarLQR2.R⁻¹ * scalarLQR2.Bᵀ * P_seq j) * scalarLQR2.closedLoop := by
    intro j
    rw [scalarLQR2_closedLoop]
    ext i k; fin_cases i; fin_cases k
    simp [A_seq, P_seq, scalarLQR2, iterAScalar, iterPScalar, Matrix.mul_apply]
  have ha1 : iterAScalar 1 = 2 * fScalar := by
    dsimp [iterAScalar]
    ring
  have hp1_lt_Pss : iterPScalar 1 < 2 + √5 := by
    dsimp [iterPScalar]
    rw [ha1]
    have hden1 : 1 - 2 * fScalar * fScalar = 3 * (√5 - 2) := by
      dsimp [fScalar]; nlinarith [sqrt5_sq]
    have hpos1 : 0 < 3 * (√5 - 2) := by linarith [two_lt_sqrt5]
    rw [hden1, inv_lt_iff_one_lt_mul₀ hpos1]
    nlinarith [sqrt5_sq]
  have hnot_ge_Pss : ¬ (P_seq 1 - scalarLQR2.P).PosSemidef := by
    have heq : P_seq 1 - scalarLQR2.P = !![iterPScalar 1 - (2 + √5)] := by
      ext i k; fin_cases i; fin_cases k; simp [P_seq, scalarLQR2]
    rw [heq]
    exact not_posSemidef_fin_one_of_neg (by linarith)
  have ha1_lt_a2 : iterAScalar 1 < iterAScalar 2 := by
    have h1 : iterAScalar 1 = 2 * fScalar := ha1
    have hp1_gt1 : 1 < iterPScalar 1 := by
      dsimp [iterPScalar]
      rw [h1, one_lt_inv_iff₀]
      refine ⟨?_, ?_⟩
      · nlinarith [fScalar_sq, two_lt_sqrt5, fScalar_pos, fScalar_lt_one]
      · nlinarith [fScalar_pos]
    have h2 : iterAScalar 2 = (1 + iterPScalar 1) * fScalar := rfl
    nlinarith [fScalar_pos]
  have hp1_lt_p2 : iterPScalar 1 < iterPScalar 2 := by
    dsimp [iterPScalar]
    rw [inv_lt_inv₀ (hden_pos 1) (hden_pos 2)]
    nlinarith [fScalar_pos]
  have hnot_mono : ¬ (P_seq 1 - P_seq 2).PosSemidef := by
    have heq : P_seq 1 - P_seq 2 = !![iterPScalar 1 - iterPScalar 2] := by
      ext i k; fin_cases i; fin_cases k; simp [P_seq]
    rw [heq]
    exact not_posSemidef_fin_one_of_neg (by linarith)
  have htend_scalar : Tendsto iterAScalar atTop (𝓝 1) := by
    have hsub : Tendsto (fun j ↦ 1 - iterAScalar j) atTop (𝓝 0) :=
      squeeze_zero (fun j ↦ by linarith [(iterAScalar_bounds j).2.1])
        (fun j ↦ (iterAScalar_bounds j).2.2)
        (tendsto_pow_atTop_nhds_zero_of_lt_one fScalar_pos.le fScalar_lt_one)
    have h1 : Tendsto (fun j ↦ (1 : ℝ) - (1 - iterAScalar j)) atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub hsub
    simpa using h1
  have htend_mat : Tendsto A_seq atTop (𝓝 !![1]) := by
    refine tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun k ↦ ?_
    fin_cases i; fin_cases k
    simpa [A_seq] using htend_scalar
  have hnot_tend : ¬ Tendsto A_seq atTop (𝓝 scalarLQR2.A) := by
    intro hA
    have heq : (!![1] : Matrix (Fin 1) (Fin 1) ℝ) = scalarLQR2.A :=
      tendsto_nhds_unique htend_mat hA
    have h0 := congr_fun (congr_fun heq 0) 0
    simp [scalarLQR2] at h0
  refine ⟨scalarLQR2, A_seq, P_seq, rfl, rfl, rfl, rfl, rfl, rfl, Matrix.PosDef.one,
    posDef_fin_one_of_pos (by linarith [two_lt_sqrt5]), ?_, ?_, hno_eig, hsylv, huniq, hrec,
    fun j ↦ posDef_fin_one_of_pos (hPpos j), hnot_ge_Pss, hnot_mono, htend_mat, hnot_tend⟩
  · rw [scalarLQR2_closedLoop]
    exact isUnit_fin_one_of_ne_zero (ne_of_gt fScalar_pos)
  · ext i k; fin_cases i; fin_cases k; simp [A_seq, iterAScalar]

/-- Further disproof of Proposition 2 on the same genuine `1 × 1` system:
(a) `A₀ = F_ss⁻¹` shares no eigenvalue with `-F_ss⁻¹`, yet the initial Sylvester equation has no
solution;
(b) `A₀ = !![3]` shares no eigenvalue with `-F_ss⁻¹`, yet the unique solution `P₀` of the initial
Sylvester equation is strictly negative (hence not positive definite). -/
theorem prop2_disproof_no_solution_and_not_posDef :
    ∃ θ : InfHorizonLQRParams (Fin 1) (Fin 1) (Fin 1),
      θ.A = !![2] ∧ θ.B = 1 ∧ θ.Q = 1 ∧ θ.R = 1 ∧ θ.C = 1 ∧ θ.P = !![2 + √5] ∧
      θ.Q.PosDef ∧ θ.P.PosDef ∧ IsUnit θ.closedLoop ∧
      (¬ ∃ (lam : ℝ) (v w : Fin 1 → ℝ),
        v ≠ 0 ∧ w ≠ 0 ∧ θ.closedLoop⁻¹ *ᵥ v = lam • v ∧ (-θ.closedLoop⁻¹) *ᵥ w = lam • w) ∧
      (∀ P : Matrix (Fin 1) (Fin 1) ℝ, sylvesterMap θ.closedLoop⁻¹ θ.closedLoop P ≠ θ.Q) ∧
      (¬ ∃ (lam : ℝ) (v w : Fin 1 → ℝ),
        v ≠ 0 ∧ w ≠ 0 ∧ (!![3] : Matrix (Fin 1) (Fin 1) ℝ) *ᵥ v = lam • v ∧
        (-θ.closedLoop⁻¹) *ᵥ w = lam • w) ∧
      ∃ P₀ : Matrix (Fin 1) (Fin 1) ℝ,
        sylvesterMap !![3] θ.closedLoop P₀ = θ.Q ∧
        (∀ P' : Matrix (Fin 1) (Fin 1) ℝ, sylvesterMap !![3] θ.closedLoop P' = θ.Q → P' = P₀) ∧
        P₀ 0 0 < 0 ∧ ¬ P₀.PosDef := by
  have hF : scalarLQR2.closedLoop = !![fScalar] := scalarLQR2_closedLoop
  have hFinv : scalarLQR2.closedLoop⁻¹ = !![fScalar⁻¹] := by
    rw [hF, inv_fin_one_of_ne_zero (ne_of_gt fScalar_pos)]
  have hno_eig_inv : ¬ ∃ (lam : ℝ) (v w : Fin 1 → ℝ),
      v ≠ 0 ∧ w ≠ 0 ∧ scalarLQR2.closedLoop⁻¹ *ᵥ v = lam • v ∧
      (-scalarLQR2.closedLoop⁻¹) *ᵥ w = lam • w := by
    rintro ⟨lam, v, w, hv, hw, hAv, hFw⟩
    have hv0 : v 0 ≠ 0 := fun h ↦ hv (funext fun i ↦ by fin_cases i; exact h)
    have hw0 : w 0 ≠ 0 := fun h ↦ hw (funext fun i ↦ by fin_cases i; exact h)
    rw [hFinv] at hAv hFw
    have h1 := congr_fun hAv 0
    have h2 := congr_fun hFw 0
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_one, Matrix.neg_apply, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_fin_one, Pi.smul_apply, smul_eq_mul] at h1 h2
    have hlam1 : lam = fScalar⁻¹ := mul_right_cancel₀ hv0 (by linarith)
    have hlam2 : lam = -fScalar⁻¹ := mul_right_cancel₀ hw0 (by linarith)
    have hpos : 0 < fScalar⁻¹ := inv_pos.mpr fScalar_pos
    linarith
  have hno_sol : ∀ P : Matrix (Fin 1) (Fin 1) ℝ,
      sylvesterMap scalarLQR2.closedLoop⁻¹ scalarLQR2.closedLoop P ≠ scalarLQR2.Q := by
    intro P hP
    rw [sylvesterMap_apply, hFinv, hF] at hP
    have h0 := congr_fun (congr_fun hP 0) 0
    simp only [scalarLQR2, Matrix.sub_apply, Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.one_apply, Fin.sum_univ_one, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_fin_one, ite_true] at h0
    have hcancel : fScalar⁻¹ * P 0 0 * fScalar = P 0 0 := by
      rw [mul_comm (fScalar⁻¹) (P 0 0), mul_assoc, inv_mul_cancel₀ (ne_of_gt fScalar_pos),
        mul_one]
    linarith
  have hno_eig_3 : ¬ ∃ (lam : ℝ) (v w : Fin 1 → ℝ),
      v ≠ 0 ∧ w ≠ 0 ∧ (!![3] : Matrix (Fin 1) (Fin 1) ℝ) *ᵥ v = lam • v ∧
      (-scalarLQR2.closedLoop⁻¹) *ᵥ w = lam • w := by
    rintro ⟨lam, v, w, hv, hw, hAv, hFw⟩
    have hv0 : v 0 ≠ 0 := fun h ↦ hv (funext fun i ↦ by fin_cases i; exact h)
    have hw0 : w 0 ≠ 0 := fun h ↦ hw (funext fun i ↦ by fin_cases i; exact h)
    rw [hFinv] at hFw
    have h1 := congr_fun hAv 0
    have h2 := congr_fun hFw 0
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_one, Matrix.neg_apply, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_fin_one, Pi.smul_apply, smul_eq_mul] at h1 h2
    have hlam1 : lam = 3 := mul_right_cancel₀ hv0 (by linarith)
    have hlam2 : lam = -fScalar⁻¹ := mul_right_cancel₀ hw0 (by linarith)
    have hpos : 0 < fScalar⁻¹ := inv_pos.mpr fScalar_pos
    linarith
  have hden3_neg : 1 - 3 * fScalar < 0 := by
    dsimp [fScalar]
    have hlt : 3 * √5 < 7 := by
      have : (3 * √5 : ℝ) ^ 2 < 7 ^ 2 := by nlinarith [sqrt5_sq]
      nlinarith [Real.sqrt_nonneg 5]
    linarith
  have hden3_ne : 1 - 3 * fScalar ≠ 0 := ne_of_lt hden3_neg
  let P₀ : Matrix (Fin 1) (Fin 1) ℝ := !![(1 - 3 * fScalar)⁻¹]
  refine ⟨scalarLQR2, rfl, rfl, rfl, rfl, rfl, rfl, Matrix.PosDef.one,
    posDef_fin_one_of_pos (by linarith [two_lt_sqrt5]), ?_, hno_eig_inv, hno_sol, hno_eig_3,
    P₀, ?_, ?_, ?_, ?_⟩
  · rw [hF]
    exact isUnit_fin_one_of_ne_zero (ne_of_gt fScalar_pos)
  · rw [sylvesterMap_apply, hF]
    ext i k; fin_cases i; fin_cases k
    simp only [P₀, scalarLQR2, Matrix.sub_apply, Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.one_apply, Fin.sum_univ_one, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_fin_one, ite_true]
    field_simp [hden3_ne]
  · intro P' hP'
    rw [sylvesterMap_apply, hF] at hP'
    have h0 := congr_fun (congr_fun hP' 0) 0
    simp only [scalarLQR2, Matrix.sub_apply, Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.one_apply, Fin.sum_univ_one, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_fin_one, ite_true] at h0
    have hval : P' 0 0 = (1 - 3 * fScalar)⁻¹ :=
      eq_inv_of_mul_eq_one_left (by linarith)
    ext i k; fin_cases i; fin_cases k
    simpa [P₀] using hval
  · simp only [P₀, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_fin_one]
    exact inv_neg''.mpr hden3_neg
  · intro hpd
    exact not_posSemidef_fin_one_of_neg (inv_neg''.mpr hden3_neg) hpd.posSemidef

private lemma upperTriPow (k : ℕ) :
    (!![(1 / 4 : ℝ), (1 / 4 : ℝ); (0 : ℝ), (1 / 4 : ℝ)]) ^ k =
      !![(1 / 4 : ℝ) ^ k, (k : ℝ) * (1 / 4 : ℝ) ^ k; 0, (1 / 4 : ℝ) ^ k] := by
  induction k with
  | zero =>
    ext i j; fin_cases i <;> fin_cases j <;> simp
  | succ m ih =>
    rw [pow_succ, ih]
    ext i j; fin_cases i <;> fin_cases j <;> simp [pow_succ]; ring

private lemma isSchurStable_upperTri :
    (!![(1 / 4 : ℝ), (1 / 4 : ℝ); (0 : ℝ), (1 / 4 : ℝ)]).IsSchurStable := by
  rw [Matrix.isSchurStable_iff]
  refine tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ ?_
  simp only [upperTriPow, Matrix.zero_apply]
  have hpow4 : Tendsto (fun k : ℕ ↦ (1 / 4 : ℝ) ^ k) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hpow2 : Tendsto (fun k : ℕ ↦ (1 / 2 : ℝ) ^ k) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hmid : Tendsto (fun k : ℕ ↦ (k : ℝ) * (1 / 4 : ℝ) ^ k) atTop (𝓝 0) := by
    refine squeeze_zero (fun k ↦ by positivity) (fun k ↦ ?_) hpow2
    have hlt : (k : ℝ) ≤ (2 : ℝ) ^ k := by
      exact_mod_cast (Nat.lt_two_pow_self (n := k)).le
    calc
      (k : ℝ) * (1 / 4 : ℝ) ^ k ≤ (2 : ℝ) ^ k * (1 / 4 : ℝ) ^ k := by gcongr
      _ = (1 / 2 : ℝ) ^ k := by rw [← mul_pow]; norm_num
  fin_cases i <;> fin_cases j
  · simpa using hpow4
  · simpa using hmid
  · simp
  · simpa using hpow4

/-- Two-dimensional counterexample to Proposition 2 with strictly positive definite `Q, P`,
invertible non-symmetric closed-loop matrix `F_ss = !![1/4, 1/4; 0, 1/4]`, and the paper's
recommended initialization `A₀ = I₂` (which shares no eigenvalue with `-F_ss⁻¹`): the unique
solution `P₀` of `P₀ - A₀ᵀ P₀ F_ss = Q` is not symmetric, and hence not positive definite. -/
theorem prop2_disproof_nonsymmetric_fin_two :
    ∃ θ : InfHorizonLQRParams (Fin 2) (Fin 2) (Fin 2),
      θ.Q.PosDef ∧ θ.P.PosDef ∧ IsUnit θ.closedLoop ∧
      (¬ ∃ (lam : ℝ) (v w : Fin 2 → ℝ),
        v ≠ 0 ∧ w ≠ 0 ∧ (1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ v = lam • v ∧
        (-θ.closedLoop⁻¹) *ᵥ w = lam • w) ∧
      ∃ P₀ : Matrix (Fin 2) (Fin 2) ℝ,
        sylvesterMap 1 θ.closedLoop P₀ = θ.Q ∧
        (∀ P' : Matrix (Fin 2) (Fin 2) ℝ, sylvesterMap 1 θ.closedLoop P' = θ.Q → P' = P₀) ∧
        ¬ P₀.IsSymm ∧ ¬ P₀.PosDef := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := !![(1 / 2 : ℝ), (1 / 2 : ℝ); 0, (1 / 2 : ℝ)]
  let Q : Matrix (Fin 2) (Fin 2) ℝ := !![(7 / 8 : ℝ), (-1 / 8 : ℝ); (-1 / 8 : ℝ), (3 / 4 : ℝ)]
  let F : Matrix (Fin 2) (Fin 2) ℝ := !![(1 / 4 : ℝ), (1 / 4 : ℝ); 0, (1 / 4 : ℝ)]
  have hI : (1 : Matrix (Fin 2) (Fin 2) ℝ).PosDef := Matrix.PosDef.one
  have hQ : Q.PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨?_, ?_⟩
    · ext i j; fin_cases i <;> fin_cases j <;> simp [Q]
    · intro x hx
      have hne : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
        by_contra h
        push Not at h
        exact hx (funext fun i ↦ by fin_cases i <;> tauto)
      have hval : star x ⬝ᵥ Q *ᵥ x =
          (7 / 8 : ℝ) * (x 0 - (1 / 7 : ℝ) * x 1) ^ 2 + (41 / 56 : ℝ) * x 1 ^ 2 := by
        simp [Q, dotProduct, Matrix.mulVec, Fin.sum_univ_two]
        ring
      rw [hval]
      rcases hne with hx0 | hx1
      · by_cases hx1' : x 1 = 0
        · rw [hx1']; simp only [mul_zero, sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
            zero_pow, add_zero]
          positivity
        · positivity
      · positivity
  have hH : Matrix.lqrControlHessian (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 1 =
      (2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    rw [Matrix.lqrControlHessian_def]
    ext i j; fin_cases i <;> fin_cases j <;> simp <;> norm_num
  have hHinv : (Matrix.lqrControlHessian (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 1)⁻¹ =
      (1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    rw [hH]
    apply Matrix.inv_eq_right_inv
    ext i j; fin_cases i <;> fin_cases j <;> simp
  have hF : lqrClosedLoop A (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 1 = F := by
    rw [lqrClosedLoop_def, Matrix.lqrGain_def, hHinv]
    ext i j; fin_cases i <;> fin_cases j <;> simp [A, F] <;> norm_num
  have hdare : Matrix.riccatiStep A (1 : Matrix (Fin 2) (Fin 2) ℝ) Q 1 1 = 1 := by
    rw [riccatiStep_eq_add_mul_lqrClosedLoop, hF]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [A, Q, F, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  have hstab :
      (A - (1 : Matrix (Fin 2) (Fin 2) ℝ) *
        Matrix.lqrGain A (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 1).IsSchurStable := by
    rw [← lqrClosedLoop_def, hF]
    exact isSchurStable_upperTri
  let θ : InfHorizonLQRParams (Fin 2) (Fin 2) (Fin 2) :=
    { A := A, B := 1, Q := Q, R := 1, C := 1, W₀ := 1, W := 1, V := 1, P := 1,
      hQ := hQ.posSemidef, hR := hI, hCtrl := isControllable_one A, hObs := isObservable_one A,
      hW₀ := hI, hW := hI, hV := hI,
      hP := (Matrix.isStabilizingDARE_iff).mpr ⟨hI.posSemidef, hdare, hstab⟩ }
  have hθF : θ.closedLoop = F := by
    rw [InfHorizonLQRParams.closedLoop_def]
    exact hF
  have hFmul : F * !![(4 : ℝ), (-4 : ℝ); 0, (4 : ℝ)] = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [F]
  have hFinv : θ.closedLoop⁻¹ = !![(4 : ℝ), (-4 : ℝ); 0, (4 : ℝ)] := by
    rw [hθF]
    exact Matrix.inv_eq_right_inv hFmul
  have hFunit : IsUnit θ.closedLoop := by
    rw [hθF, Matrix.isUnit_iff_isUnit_det]
    have hdet : F.det = 1 / 16 := by simp [F, Matrix.det_fin_two]; norm_num
    rw [hdet]
    norm_num
  have hno_eig : ¬ ∃ (lam : ℝ) (v w : Fin 2 → ℝ),
      v ≠ 0 ∧ w ≠ 0 ∧ (1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ v = lam • v ∧
      (-θ.closedLoop⁻¹) *ᵥ w = lam • w := by
    rintro ⟨lam, v, w, hv, hw, hAv, hFw⟩
    have hlam : lam = 1 := by
      have hv_ne : v 0 ≠ 0 ∨ v 1 ≠ 0 := by
        by_contra h; push Not at h; exact hv (funext fun i ↦ by fin_cases i <;> tauto)
      rcases hv_ne with h0 | h1
      · have := congr_fun hAv 0; simp at this; exact mul_right_cancel₀ h0 (by linarith)
      · have := congr_fun hAv 1; simp at this; exact mul_right_cancel₀ h1 (by linarith)
    rw [hFinv, hlam] at hFw
    have h0 := congr_fun hFw 0
    have h1 := congr_fun hFw 1
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h0 h1
    have hw1 : w 1 = 0 := by linarith
    have hw0 : w 0 = 0 := by linarith
    exact hw (funext fun i ↦ by fin_cases i <;> assumption)
  let P₀ : Matrix (Fin 2) (Fin 2) ℝ :=
    !![(7 / 6 : ℝ), (2 / 9 : ℝ); (-1 / 6 : ℝ), (17 / 18 : ℝ)]
  refine ⟨θ, hQ, hI, hFunit, hno_eig, P₀, ?_, ?_, ?_, ?_⟩
  · rw [sylvesterMap_apply, hθF]
    ext i j; fin_cases i <;> fin_cases j <;> simp [P₀, F, θ, Q] <;> norm_num
  · intro P' hP'
    rw [sylvesterMap_apply, hθF] at hP'
    have h00 := congr_fun (congr_fun hP' 0) 0
    have h01 := congr_fun (congr_fun hP' 0) 1
    have h10 := congr_fun (congr_fun hP' 1) 0
    have h11 := congr_fun (congr_fun hP' 1) 1
    simp [F, θ, Q, Matrix.mul_apply, Fin.sum_univ_two] at h00 h01 h10 h11
    ext i j; fin_cases i <;> fin_cases j <;> simp [P₀] <;> linarith
  · intro hsymm
    have h01 := congr_fun (congr_fun hsymm.eq 0) 1
    simp [P₀] at h01
    norm_num at h01
  · intro hpd
    have hsymm : P₀.IsSymm := hpd.isHermitian
    have h01 := congr_fun (congr_fun hsymm.eq 0) 1
    simp [P₀] at h01
    norm_num at h01

/-- Non-vacuity witness showing that all standing hypotheses of Proposition 2
(`InfHorizonLQRParams`, strictly positive definite `Q` and `P`, invertible closed-loop matrix
`F_ss`, and an initial matrix `A₀` sharing no eigenvalue with `-F_ss⁻¹`) are jointly inhabited on
a genuine non-diagonal `2 × 2` system with `A₀ = I₂`. -/
theorem prop2_standing_hypotheses_nonvacuous :
    ∃ (θ : InfHorizonLQRParams (Fin 2) (Fin 2) (Fin 2)) (A₀ : Matrix (Fin 2) (Fin 2) ℝ),
      θ.Q.PosDef ∧ θ.P.PosDef ∧ IsUnit θ.closedLoop ∧
      ¬ ∃ (lam : ℝ) (v w : Fin 2 → ℝ),
        v ≠ 0 ∧ w ≠ 0 ∧ A₀ *ᵥ v = lam • v ∧ (-θ.closedLoop⁻¹) *ᵥ w = lam • w := by
  obtain ⟨θ, hQ, hP, hFunit, hno_eig, _⟩ := prop2_disproof_nonsymmetric_fin_two
  exact ⟨θ, 1, hQ, hP, hFunit, hno_eig⟩

end Prop2Disproof

/-! ### Part 4: Inline Derivations for Solving `A`, `(B, R)`, and `Q` -/

section InlineDerivations

/-- In the unit-control-cost case `B = R = I` with invertible `F`, there exists `P` satisfying
both `P - Aᵀ P F = Q` and `P F = A - F` if and only if
`Q = (A - F) F⁻¹ - Aᵀ (A - F)`. -/
theorem solving_for_A_unit_BR_iff {n : Type*} [Fintype n] [DecidableEq n]
    (A Q F : Matrix n n ℝ) (hF : IsUnit F) :
    (∃ P : Matrix n n ℝ, sylvesterMap A F P = Q ∧ P * F = A - F) ↔
      Q = (A - F) * F⁻¹ - Aᵀ * (A - F) := by
  have hFdet : IsUnit F.det := (Matrix.isUnit_iff_isUnit_det F).mp hF
  have hFF : F * F⁻¹ = 1 := Matrix.mul_nonsing_inv F hFdet
  have hF'F : F⁻¹ * F = 1 := Matrix.nonsing_inv_mul F hFdet
  constructor
  · rintro ⟨P, hsylv, hlin⟩
    have hP : P = (A - F) * F⁻¹ := by
      calc
        P = P * (F * F⁻¹) := by rw [hFF, mul_one]
        _ = (P * F) * F⁻¹ := by rw [Matrix.mul_assoc]
        _ = (A - F) * F⁻¹ := by rw [hlin]
    rw [← hsylv, sylvesterMap_apply, Matrix.mul_assoc, hlin, hP]
  · intro hQ
    refine ⟨(A - F) * F⁻¹, ?_, ?_⟩
    · rw [sylvesterMap_apply, Matrix.mul_assoc, Matrix.mul_assoc (A - F), hF'F, mul_one, hQ]
    · rw [Matrix.mul_assoc, hF'F, mul_one]

/-- Orthogonal transformation invariance of the control Gramian `B R⁻¹ Bᵀ`: for positive
definite `R` and orthogonal `U` (`U Uᵀ = I`), setting `S = √R` and `B̂ = B S⁻¹ U S` yields
`B̂ R⁻¹ B̂ᵀ = B R⁻¹ Bᵀ`. -/
theorem orthogonal_transform_B_preserves_control_gramian {n m : Type*} [Fintype m] [DecidableEq m]
    (B : Matrix n m ℝ) {R : Matrix m m ℝ} (hR : R.PosDef) {U : Matrix m m ℝ} (hU : U * Uᵀ = 1) :
    let S := CFC.sqrt R
    let Bhat := B * S⁻¹ * U * S
    Bhat * R⁻¹ * Bhatᵀ = B * R⁻¹ * Bᵀ := by
  intro S Bhat
  have hS_symm : Sᵀ = S := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg R)).isHermitian.eq
  have hS_sq : S * S = R := CFC.sqrt_mul_sqrt_self R hR.posSemidef.nonneg
  have hS_unit : IsUnit S := isUnit_of_mul_isUnit_left (hS_sq.symm ▸ hR.isUnit)
  have hS_det : IsUnit S.det := (Matrix.isUnit_iff_isUnit_det S).mp hS_unit
  have hSSinv : S * S⁻¹ = 1 := Matrix.mul_nonsing_inv S hS_det
  have hSinvS : S⁻¹ * S = 1 := Matrix.nonsing_inv_mul S hS_det
  have hRinv : R⁻¹ = S⁻¹ * S⁻¹ := by
    apply Matrix.inv_eq_right_inv
    rw [← hS_sq, Matrix.mul_assoc S S (S⁻¹ * S⁻¹), ← Matrix.mul_assoc S S⁻¹ S⁻¹,
      hSSinv, one_mul, hSSinv]
  have hSinv_symm : (S⁻¹)ᵀ = S⁻¹ := by
    rw [Matrix.transpose_nonsing_inv, hS_symm]
  have hBhatT : Bhatᵀ = S * Uᵀ * S⁻¹ * Bᵀ := by
    dsimp [Bhat]
    simp only [Matrix.transpose_mul, hS_symm, hSinv_symm, Matrix.mul_assoc]
  calc
    Bhat * R⁻¹ * Bhatᵀ
        = (B * S⁻¹ * U * S) * (S⁻¹ * S⁻¹) * (S * Uᵀ * S⁻¹ * Bᵀ) := by rw [hRinv, hBhatT]
    _ = B * S⁻¹ * U * ((S * S⁻¹) * (S⁻¹ * S)) * Uᵀ * S⁻¹ * Bᵀ := by
          simp only [Matrix.mul_assoc]
    _ = B * S⁻¹ * (U * Uᵀ) * S⁻¹ * Bᵀ := by
          rw [hSSinv, hSinvS, mul_one, Matrix.mul_one]
          simp only [Matrix.mul_assoc]
    _ = B * (S⁻¹ * S⁻¹) * Bᵀ := by
          rw [hU, Matrix.mul_one]
          simp only [Matrix.mul_assoc]
    _ = B * R⁻¹ * Bᵀ := by rw [← hRinv]

/-- The orthogonal transformation `B̂ = B R⁻¹/² U R¹/²` leaves both the discrete Riccati step and
the LQR closed-loop dynamics invariant. -/
theorem orthogonal_transform_B_preserves_riccati_and_closedLoop {n m : Type*}
    [Fintype n] [Fintype m] [DecidableEq m]
    (A Q : Matrix n n ℝ) (B : Matrix n m ℝ) {R : Matrix m m ℝ} {P : Matrix n n ℝ}
    {U : Matrix m m ℝ} (hR : R.PosDef) (hP : P.PosSemidef) (hU : U * Uᵀ = 1) :
    let S := CFC.sqrt R
    let Bhat := B * S⁻¹ * U * S
    Matrix.riccatiStep A Bhat Q R P = Matrix.riccatiStep A B Q R P ∧
      lqrClosedLoop A Bhat R P = lqrClosedLoop A B R P := by
  classical
  intro S Bhat
  have hgram : Bhat * R⁻¹ * Bhatᵀ = B * R⁻¹ * Bᵀ :=
    orthogonal_transform_B_preserves_control_gramian B hR hU
  let M : Matrix n n ℝ := 1 + B * R⁻¹ * Bᵀ * P
  let N : Matrix n n ℝ := 1 - B * (Matrix.lqrControlHessian B R P)⁻¹ * Bᵀ * P
  have hMN : M * N = 1 := woodbury_closedLoop_mul_eq_one B hR hP
  have hMdet : IsUnit M.det :=
    isUnit_iff_ne_zero.mpr
      (left_ne_zero_of_mul_eq_one (by rw [← Matrix.det_mul, hMN, Matrix.det_one]))
  have hMinvM : M⁻¹ * M = 1 := Matrix.nonsing_inv_mul M hMdet
  have hcl_B : M * lqrClosedLoop A B R P = A := one_add_mul_lqrClosedLoop_eq A B hR hP
  have hcl_Bhat : M * lqrClosedLoop A Bhat R P = A := by
    have h := one_add_mul_lqrClosedLoop_eq A Bhat hR hP
    simpa only [M, hgram] using h
  have hcl_eq : lqrClosedLoop A Bhat R P = lqrClosedLoop A B R P := by
    calc
      lqrClosedLoop A Bhat R P = (M⁻¹ * M) * lqrClosedLoop A Bhat R P := by rw [hMinvM, one_mul]
      _ = M⁻¹ * (M * lqrClosedLoop A Bhat R P) := by rw [Matrix.mul_assoc]
      _ = M⁻¹ * (M * lqrClosedLoop A B R P) := by rw [hcl_Bhat, hcl_B]
      _ = (M⁻¹ * M) * lqrClosedLoop A B R P := by rw [← Matrix.mul_assoc]
      _ = lqrClosedLoop A B R P := by rw [hMinvM, one_mul]
  refine ⟨?_, hcl_eq⟩
  rw [riccatiStep_eq_add_mul_lqrClosedLoop, riccatiStep_eq_add_mul_lqrClosedLoop, hcl_eq]

/-- Direct recovery of `P` and `Q` from `(A, B, R, F)` when both `B R⁻¹ Bᵀ` and `F` are
invertible: `P = (B R⁻¹ Bᵀ)⁻¹ (A - F) F⁻¹` and
`Q = (B R⁻¹ Bᵀ)⁻¹ (A - F) F⁻¹ - Aᵀ (B R⁻¹ Bᵀ)⁻¹ (A - F)`. -/
theorem solving_for_Q_of_isUnit {n m : Type*} [Fintype n] [Fintype m] [DecidableEq n]
    [DecidableEq m] {A Q F P : Matrix n n ℝ} {B : Matrix n m ℝ} {R : Matrix m m ℝ}
    (hS : IsUnit (B * R⁻¹ * Bᵀ)) (hF : IsUnit F)
    (hsylv : sylvesterMap A F P = Q) (hlin : B * R⁻¹ * Bᵀ * P * F = A - F) :
    P = (B * R⁻¹ * Bᵀ)⁻¹ * (A - F) * F⁻¹ ∧
      Q = (B * R⁻¹ * Bᵀ)⁻¹ * (A - F) * F⁻¹ - Aᵀ * (B * R⁻¹ * Bᵀ)⁻¹ * (A - F) := by
  set G : Matrix n n ℝ := B * R⁻¹ * Bᵀ
  have hGinvG : G⁻¹ * G = 1 :=
    Matrix.nonsing_inv_mul G ((Matrix.isUnit_iff_isUnit_det G).mp hS)
  have hFFinv : F * F⁻¹ = 1 :=
    Matrix.mul_nonsing_inv F ((Matrix.isUnit_iff_isUnit_det F).mp hF)
  have hPF : P * F = G⁻¹ * (A - F) := by
    calc
      P * F = (G⁻¹ * G) * (P * F) := by rw [hGinvG, one_mul]
      _ = G⁻¹ * (G * P * F) := by simp only [Matrix.mul_assoc]
      _ = G⁻¹ * (A - F) := by rw [hlin]
  have hP : P = G⁻¹ * (A - F) * F⁻¹ := by
    calc
      P = (P * F) * F⁻¹ := by rw [Matrix.mul_assoc, hFFinv, mul_one]
      _ = G⁻¹ * (A - F) * F⁻¹ := by rw [hPF]
  refine ⟨hP, ?_⟩
  rw [← hsylv, sylvesterMap_apply, Matrix.mul_assoc Aᵀ P F, hPF, hP, ← Matrix.mul_assoc Aᵀ G⁻¹]

end InlineDerivations

end Papers.arxiv_2502_15014
