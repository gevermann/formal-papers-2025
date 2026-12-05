module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leonardo Bohac, "Closed-Form Optimal
   Quantum Circuits for Single-Query Identification of Boolean Functions", arXiv:2512.15901,
   https://arxiv.org/abs/2512.15901. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Circuit.Frontier.Quantum.WireNetwork.ActiveSplit
public import CslibFrontier.Computability.Circuit.Quantum.Basic
public import CslibFrontier.Foundations.Quantum.Bipartite
public import Papers.arxiv_2512_15901.Defs
public import Papers.arxiv_2512_15901.Optimality

import CslibFrontier.Computability.Circuit.Quantum.GateMatrix
import CslibFrontier.Foundations.LinearAlgebra.Matrix.UnitaryGroup
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Explicit Optimal Separable Probe, Closed-Form Measurement Unitary, and Two-CNOT Circuit

This module formalizes Section 4 (`main.tex:172–270`) of Leonardo Bohac, *Closed-Form Optimal
Quantum Circuits for Single-Query Identification of Boolean Functions* (`arXiv:2512.15901`).

## Main definitions

* `Papers.arxiv_2512_15901.ryMatrix`, `ryGate`: the single-qubit rotation `R_y(θ)`.
* `Papers.arxiv_2512_15901.probeA`, `probeB`, `optimalProbe`: the separable optimal probe state
  `|φ⟩ = a|00⟩ + b|01⟩ + a|10⟩ + b|11⟩` (`eq:phi_opt`, `main.tex:178–185`).
* `Papers.arxiv_2512_15901.theta0`, `prepUnitary`: `U₀ = H ⊗ R_y(θ₀)` (`eq:U0`,
  `main.tex:194–200`).
* `Papers.arxiv_2512_15901.measGamma`, `measAlpha`, `measBeta`, `measMatrix4`, `measUnitary`:
  the closed-form measurement unitary `U₁` (`eq:U1_matrix`, `main.tex:204–223`).
* `Papers.arxiv_2512_15901.theta1`, `theta2`, `theta3`, `theta4`: rotation angles for the
  two-CNOT decomposition (`eq:U1_decomp`, `main.tex:228–245`).
* `Papers.arxiv_2512_15901.prepCircuit`, `measCircuit`, `fullCircuit`: explicit
  `Cslib.Quantum.Circuit 2` realizations (`main.tex:247–269`).

## Main results

* `Papers.arxiv_2512_15901.optimalProbe_eq_prodState`: `|φ⟩` is a product state
  `(|0⟩ + |1⟩)/√2 ⊗ (√2 a |0⟩ + √2 b |1⟩)`.
* `Papers.arxiv_2512_15901.prepUnitary_apply_zero`: `U₀ |00⟩ = |φ⟩`.
* `Papers.arxiv_2512_15901.gram_postOracleState_optimalProbe`: the post-oracle Gram matrix
  equals `optimalGram` (`G⋆`, `eq:gram_opt`).
* `Papers.arxiv_2512_15901.measUnitary_oracle_prob`, `unitarySuccessProb_optimal`: every oracle
  is identified with probability `3 / 4`, giving average success probability `3 / 4`.
* `Papers.arxiv_2512_15901.measurementPOVM_measUnitary_eq_squareRootPOVM`: `U₁` followed by
  computational-basis readout reproduces the exact square-root measurement distribution on all four
  post-oracle states.
* `Papers.arxiv_2512_15901.measUnitary_decomp`: exact verification of `eq:U1_decomp`.
* `Papers.arxiv_2512_15901.prepCircuit_matrix`, `measCircuit_matrix`, `fullCircuit_measureProb`,
  `twoQubitCount_prepCircuit`, `twoQubitCount_measCircuit`, `twoQubitCount_nonOracle`: end-to-end
  circuit correctness and gate-count accounting (`main.tex:247–269`).
-/

public section

namespace Papers.arxiv_2512_15901

open Matrix Finset
open scoped InnerProductSpace Kronecker

/-! ### Single-qubit `R_y(θ)` gate and Kronecker two-qubit layers -/

/-- Single-qubit `Y`-rotation matrix `R_y(θ) = [[cos(θ/2), -sin(θ/2)], [sin(θ/2), cos(θ/2)]]`. -/
noncomputable def ryMatrix (θ : ℝ) : Matrix Bool Bool ℂ :=
  fun y x ↦ match y, x with
    | false, false => (Real.cos (θ / 2) : ℂ)
    | false, true => -(Real.sin (θ / 2) : ℂ)
    | true, false => (Real.sin (θ / 2) : ℂ)
    | true, true => (Real.cos (θ / 2) : ℂ)

/-- Entry evaluation lemmas for `ryMatrix`. -/
@[simp] theorem ryMatrix_false_false (θ : ℝ) :
    ryMatrix θ false false = (Real.cos (θ / 2) : ℂ) := by rfl

@[simp] theorem ryMatrix_false_true (θ : ℝ) :
    ryMatrix θ false true = -(Real.sin (θ / 2) : ℂ) := by rfl

@[simp] theorem ryMatrix_true_false (θ : ℝ) :
    ryMatrix θ true false = (Real.sin (θ / 2) : ℂ) := by rfl

@[simp] theorem ryMatrix_true_true (θ : ℝ) :
    ryMatrix θ true true = (Real.cos (θ / 2) : ℂ) := by rfl

/-- `R_y(θ)` is unitary for every angle `θ : ℝ`. -/
theorem ryMatrix_mem_unitaryGroup (θ : ℝ) : ryMatrix θ ∈ unitaryGroup Bool ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  have hcs : (Real.cos (θ / 2) : ℂ) * (Real.cos (θ / 2) : ℂ) +
      (Real.sin (θ / 2) : ℂ) * (Real.sin (θ / 2) : ℂ) = 1 := by
    have h := congrArg Complex.ofReal (Real.cos_sq_add_sin_sq (θ / 2))
    rw [Complex.ofReal_add, Complex.ofReal_pow, Complex.ofReal_pow, Complex.ofReal_one] at h
    linear_combination h
  ext y x
  cases y <;> cases x <;>
    simp only [Matrix.mul_apply, Fintype.sum_bool, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_apply, ryMatrix_false_false, ryMatrix_false_true, ryMatrix_true_false,
      ryMatrix_true_true, Matrix.one_apply, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte,
      Complex.star_def, map_neg, Complex.conj_ofReal] <;>
    first | linear_combination hcs | ring

/-- The single-qubit rotation gate `R_y(θ) : Cslib.Quantum.Gate 1`. -/
noncomputable def ryGate (θ : ℝ) : Cslib.Quantum.Gate 1 :=
  ⟨(ryMatrix θ).submatrix (Equiv.funUnique (Fin 1) Bool) (Equiv.funUnique (Fin 1) Bool),
    Matrix.submatrix_equiv_mem_unitary.mpr (ryMatrix_mem_unitaryGroup θ)⟩

/-- Entries of the register gate `ryGate θ`. -/
theorem ryGate_apply (θ : ℝ) (y x : Fin 1 → Bool) :
    (ryGate θ : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) y x = ryMatrix θ (y 0) (x 0) := by
  rfl

/-- Two-qubit product gate `A ⊗ B` constructed from two single-qubit unitaries `A, B ∈ U(2)`. -/
noncomputable def kronGate (A B : Matrix Bool Bool ℂ)
    (hA : A ∈ unitaryGroup Bool ℂ) (hB : B ∈ unitaryGroup Bool ℂ) : Cslib.Quantum.Gate 2 :=
  ⟨(A ⊗ₖ B).submatrix (finTwoArrowEquiv Bool) (finTwoArrowEquiv Bool),
    Matrix.submatrix_equiv_mem_unitary.mpr (Matrix.kronecker_mem_unitary hA hB)⟩

/-- Entry formula for `kronGate A B`. -/
theorem kronGate_apply (A B : Matrix Bool Bool ℂ)
    (hA : A ∈ unitaryGroup Bool ℂ) (hB : B ∈ unitaryGroup Bool ℂ) (y x : Fin 2 → Bool) :
    (kronGate A B hA hB : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ) y x =
      A (y 0) (x 0) * B (y 1) (x 1) := by
  rfl

/-- Placing a single-qubit gate `g` on qubit `q₀` (`wire0`) equals `g ⊗ I`. -/
theorem place_wire0_eq_kronGate (A : Matrix Bool Bool ℂ) (hA : A ∈ unitaryGroup Bool ℂ) :
    Cslib.Quantum.place wire0
      ⟨A.submatrix (Equiv.funUnique (Fin 1) Bool) (Equiv.funUnique (Fin 1) Bool),
        Matrix.submatrix_equiv_mem_unitary.mpr hA⟩ =
      kronGate A 1 hA (one_mem _) := by
  apply Subtype.ext
  ext y x
  rw [Cslib.Quantum.place_apply, kronGate_apply]
  have hcond : (∀ j : Fin 2, (¬∃ i : Fin 1, wire0 i = j) → y j = x j) ↔ y 1 = x 1 := by
    constructor
    · intro h
      refine h 1 fun ⟨i, hi⟩ ↦ ?_
      rw [wire0_apply] at hi
      exact zero_ne_one hi
    · intro h j hj
      fin_cases j
      · exact False.elim (hj ⟨0, wire0_apply 0⟩)
      · exact h
  rw [if_congr hcond rfl rfl, Matrix.one_apply]
  simp only [Matrix.submatrix_apply, Equiv.funUnique_apply, Function.comp_apply, wire0_apply]
  split_ifs <;> simp

/-- Placing a single-qubit gate `g` on qubit `q₁` (`wire1`) equals `I ⊗ g`. -/
theorem place_wire1_eq_kronGate (B : Matrix Bool Bool ℂ) (hB : B ∈ unitaryGroup Bool ℂ) :
    Cslib.Quantum.place wire1
      ⟨B.submatrix (Equiv.funUnique (Fin 1) Bool) (Equiv.funUnique (Fin 1) Bool),
        Matrix.submatrix_equiv_mem_unitary.mpr hB⟩ =
      kronGate 1 B (one_mem _) hB := by
  apply Subtype.ext
  ext y x
  rw [Cslib.Quantum.place_apply, kronGate_apply]
  have hcond : (∀ j : Fin 2, (¬∃ i : Fin 1, wire1 i = j) → y j = x j) ↔ y 0 = x 0 := by
    constructor
    · intro h
      refine h 0 fun ⟨i, hi⟩ ↦ ?_
      rw [wire1_apply] at hi
      exact one_ne_zero hi
    · intro h j hj
      fin_cases j
      · exact h
      · exact False.elim (hj ⟨0, wire1_apply 0⟩)
  rw [if_congr hcond rfl rfl, Matrix.one_apply]
  simp only [Matrix.submatrix_apply, Equiv.funUnique_apply, Function.comp_apply, wire1_apply]
  split_ifs <;> simp

/-- Multiplying two Kronecker product gates multiplies each tensor factor independently. -/
theorem kronGate_mul (A₁ B₁ A₂ B₂ : Matrix Bool Bool ℂ)
    (hA₁ : A₁ ∈ unitaryGroup Bool ℂ) (hB₁ : B₁ ∈ unitaryGroup Bool ℂ)
    (hA₂ : A₂ ∈ unitaryGroup Bool ℂ) (hB₂ : B₂ ∈ unitaryGroup Bool ℂ) :
    kronGate A₁ B₁ hA₁ hB₁ * kronGate A₂ B₂ hA₂ hB₂ =
      kronGate (A₁ * A₂) (B₁ * B₂) (mul_mem hA₁ hA₂) (mul_mem hB₁ hB₂) := by
  apply Subtype.ext
  change (A₁ ⊗ₖ B₁).submatrix (finTwoArrowEquiv Bool) (finTwoArrowEquiv Bool) *
      (A₂ ⊗ₖ B₂).submatrix (finTwoArrowEquiv Bool) (finTwoArrowEquiv Bool) =
    ((A₁ * A₂) ⊗ₖ (B₁ * B₂)).submatrix (finTwoArrowEquiv Bool) (finTwoArrowEquiv Bool)
  rw [Matrix.submatrix_mul_equiv, ← Matrix.mul_kronecker_mul]

/-- Placing `B` on `q₁` after `A` on `q₀` yields the tensor product `A ⊗ B`. -/
theorem place_wire1_mul_place_wire0 (A B : Matrix Bool Bool ℂ)
    (hA : A ∈ unitaryGroup Bool ℂ) (hB : B ∈ unitaryGroup Bool ℂ) :
    Cslib.Quantum.place wire1
        ⟨B.submatrix (Equiv.funUnique (Fin 1) Bool) (Equiv.funUnique (Fin 1) Bool),
          Matrix.submatrix_equiv_mem_unitary.mpr hB⟩ *
      Cslib.Quantum.place wire0
        ⟨A.submatrix (Equiv.funUnique (Fin 1) Bool) (Equiv.funUnique (Fin 1) Bool),
          Matrix.submatrix_equiv_mem_unitary.mpr hA⟩ =
      kronGate A B hA hB := by
  rw [place_wire1_eq_kronGate B hB, place_wire0_eq_kronGate A hA, kronGate_mul]
  apply Subtype.ext
  change ((1 * A) ⊗ₖ (B * 1)).submatrix (finTwoArrowEquiv Bool) (finTwoArrowEquiv Bool) =
    (A ⊗ₖ B).submatrix (finTwoArrowEquiv Bool) (finTwoArrowEquiv Bool)
  rw [Matrix.one_mul, Matrix.mul_one]

/-! ### Separable optimal probe state `|φ⟩` and preparation unitary `U₀` (Section 4.1) -/

/-- Amplitude `a = (1 + √2) / (2 √3)` of the optimal probe state (`eq:phi_opt`,
`main.tex:181`). -/
noncomputable def probeA : ℝ := (1 + Real.sqrt 2) / (2 * Real.sqrt 3)

/-- Amplitude `b = (1 - √2) / (2 √3)` of the optimal probe state (`eq:phi_opt`,
`main.tex:183`). -/
noncomputable def probeB : ℝ := (1 - Real.sqrt 2) / (2 * Real.sqrt 3)

theorem probeA_sq_add_probeB_sq : probeA ^ 2 + probeB ^ 2 = 1 / 2 := by
  unfold probeA probeB
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h3ne : Real.sqrt 3 ≠ 0 := by positivity
  field_simp [h3ne]
  ring_nf
  rw [h2, h3]
  norm_num

theorem two_mul_probeA_mul_probeB : 2 * probeA * probeB = -(1 / 6) := by
  unfold probeA probeB
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h3ne : Real.sqrt 3 ≠ 0 := by positivity
  field_simp [h3ne]
  ring_nf
  rw [h2, h3]
  norm_num

/-- The separable optimal probe state `|φ⟩ = a|00⟩ + b|01⟩ + a|10⟩ + b|11⟩` (`eq:phi_opt`,
`main.tex:178–185`). -/
noncomputable def optimalProbe : Cslib.Quantum.Qubits 2 :=
  WithLp.toLp 2 fun x ↦ if x 1 then (probeB : ℂ) else (probeA : ℂ)

/-- Amplitude formula for `optimalProbe`. -/
theorem optimalProbe_apply (x : Fin 2 → Bool) :
    optimalProbe.ofLp x = if x 1 then (probeB : ℂ) else (probeA : ℂ) := by rfl

/-- Explicit expansion `|φ⟩ = a|00⟩ + b|01⟩ + a|10⟩ + b|11⟩` (`eq:phi_opt`). -/
theorem optimalProbe_eq_linear_comb :
    optimalProbe =
      (probeA : ℂ) • Cslib.Quantum.ket (basisEquiv 0) +
      (probeB : ℂ) • Cslib.Quantum.ket (basisEquiv 1) +
      (probeA : ℂ) • Cslib.Quantum.ket (basisEquiv 2) +
      (probeB : ℂ) • Cslib.Quantum.ket (basisEquiv 3) := by
  ext x
  have hx : x = ![x 0, x 1] := by funext i; fin_cases i <;> rfl
  rw [hx]
  cases x 0 <;> cases x 1 <;>
    simp [optimalProbe_apply, Cslib.Quantum.ket_apply]

/-- The optimal probe state is normalized: `‖|φ⟩‖ = 1`. -/
theorem norm_optimalProbe : ‖optimalProbe‖ = 1 := by
  have hsq : ‖optimalProbe‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, ← Equiv.sum_comp basisEquiv, Fin.sum_univ_four]
    simp only [optimalProbe_apply, basisEquiv_zero, basisEquiv_one, basisEquiv_two,
      basisEquiv_three, Matrix.cons_val_one, Matrix.cons_val_fin_one, Bool.false_eq_true,
      ↓reduceIte, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    linarith [probeA_sq_add_probeB_sq]
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by simpa using hsq)

/-- Single-qubit state `|+⟩ = (|0⟩ + |1⟩) / √2` on the first register (`main.tex:189`). -/
noncomputable def plusState : EuclideanSpace ℂ Bool :=
  WithLp.toLp 2 fun _ ↦ (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)

/-- Single-qubit state `√2 a |0⟩ + √2 b |1⟩` on the second register (`main.tex:191`). -/
noncomputable def probeSecondQubit : EuclideanSpace ℂ Bool :=
  WithLp.toLp 2 fun b ↦
    if b then ((Real.sqrt 2 * probeB : ℝ) : ℂ) else ((Real.sqrt 2 * probeA : ℝ) : ℂ)

/-- `|+⟩` is a unit vector. -/
theorem norm_plusState : ‖plusState‖ = 1 := by
  have hsq : ‖plusState‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, Fintype.sum_bool]
    simp only [plusState, Complex.norm_real, Real.norm_eq_abs, sq_abs, inv_pow,
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by simpa using hsq)

/-- `√2 a |0⟩ + √2 b |1⟩` is a unit vector. -/
theorem norm_probeSecondQubit : ‖probeSecondQubit‖ = 1 := by
  have hsq : ‖probeSecondQubit‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, Fintype.sum_bool]
    simp only [probeSecondQubit, ↓reduceIte, Bool.false_eq_true, Complex.norm_real,
      Real.norm_eq_abs, sq_abs, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    linarith [probeA_sq_add_probeB_sq]
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by simpa using hsq)

/-- **Product (separable) structure of `|φ⟩`** (`main.tex:186–192`):
`|φ⟩ = (|0⟩ + |1⟩)/√2 ⊗ (√2 a |0⟩ + √2 b |1⟩)`. -/
theorem optimalProbe_eq_prodState (x : Fin 2 → Bool) :
    optimalProbe.ofLp x =
      (Cslib.Quantum.prodState plusState probeSecondQubit).ofLp (finTwoArrowEquiv Bool x) := by
  rw [optimalProbe_apply, Cslib.Quantum.prodState_apply]
  have hs2 : Real.sqrt 2 ≠ 0 := by positivity
  change (if x 1 then (probeB : ℂ) else (probeA : ℂ)) =
    (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
      if x 1 then ((Real.sqrt 2 * probeB : ℝ) : ℂ) else ((Real.sqrt 2 * probeA : ℝ) : ℂ)
  cases x 1 <;> simp only [↓reduceIte, Bool.false_eq_true] <;>
    exact_mod_cast (by field_simp [hs2] : _ = (Real.sqrt 2)⁻¹ * (Real.sqrt 2 * _))

/-- Rotation angle `θ₀ = 2 arcsin((√2 - 2) / (2 √3))` for probe preparation (`eq:U0`,
`main.tex:197`). -/
noncomputable def theta0 : ℝ :=
  2 * Real.arcsin ((Real.sqrt 2 - 2) / (2 * Real.sqrt 3))

private theorem theta0_arg_eq : (Real.sqrt 2 - 2) / (2 * Real.sqrt 3) = Real.sqrt 2 * probeB := by
  unfold probeB
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h3 : Real.sqrt 3 ≠ 0 := by positivity
  field_simp [h3]
  ring_nf
  rw [h2]
  ring

private theorem theta0_arg_abs_le_one :
    -1 ≤ (Real.sqrt 2 - 2) / (2 * Real.sqrt 3) ∧ (Real.sqrt 2 - 2) / (2 * Real.sqrt 3) ≤ 1 := by
  have hsq : ((Real.sqrt 2 - 2) / (2 * Real.sqrt 3)) ^ 2 ≤ 1 ^ 2 := by
    rw [one_pow, theta0_arg_eq, mul_pow, Real.sq_sqrt (by norm_num)]
    have hnonneg : 0 ≤ probeA ^ 2 := sq_nonneg _
    linarith [probeA_sq_add_probeB_sq]
  have habs : |(Real.sqrt 2 - 2) / (2 * Real.sqrt 3)| ≤ 1 :=
    le_of_sq_le_sq (by simpa only [sq_abs] using hsq) zero_le_one
  exact abs_le.mp habs

/-- `sin(θ₀ / 2) = √2 b`. -/
theorem sin_theta0_div_two : Real.sin (theta0 / 2) = Real.sqrt 2 * probeB := by
  have hhalf : theta0 / 2 = Real.arcsin ((Real.sqrt 2 - 2) / (2 * Real.sqrt 3)) := by
    unfold theta0; ring
  rw [hhalf, Real.sin_arcsin theta0_arg_abs_le_one.1 theta0_arg_abs_le_one.2, theta0_arg_eq]

/-- `cos(θ₀ / 2) = √2 a`. -/
theorem cos_theta0_div_two : Real.cos (theta0 / 2) = Real.sqrt 2 * probeA := by
  have hhalf : theta0 / 2 = Real.arcsin ((Real.sqrt 2 - 2) / (2 * Real.sqrt 3)) := by
    unfold theta0; ring
  rw [hhalf, Real.cos_arcsin, theta0_arg_eq]
  have hpos : 0 ≤ Real.sqrt 2 * probeA := by
    unfold probeA; positivity
  have hsq : 1 - (Real.sqrt 2 * probeB) ^ 2 = (Real.sqrt 2 * probeA) ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num)]
    linarith [probeA_sq_add_probeB_sq]
  rw [hsq, Real.sqrt_sq hpos]

/-- Separable probe preparation unitary `U₀ = H ⊗ R_y(θ₀)` (`eq:U0`, `main.tex:195`). -/
noncomputable def prepUnitary : Cslib.Quantum.Gate 2 :=
  kronGate Cslib.Quantum.Gate.hadamardMatrix (ryMatrix theta0)
    Cslib.Quantum.Gate.hadamardMatrix_mem_unitaryGroup (ryMatrix_mem_unitaryGroup theta0)

/-- `U₀ |00⟩ = |φ⟩` (`eq:U0`, `main.tex:200`). -/
theorem prepUnitary_apply_zero :
    Cslib.Quantum.unitaryEquiv prepUnitary (Cslib.Quantum.ket zeroBits) = optimalProbe := by
  ext y
  rw [Cslib.Quantum.unitaryEquiv_apply, optimalProbe_apply]
  simp only [Matrix.mulVec, dotProduct, Cslib.Quantum.ket_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, prepUnitary, kronGate_apply, zeroBits_apply,
    Cslib.Quantum.Gate.hadamardMatrix, Bool.and_false, Bool.false_eq_true, one_mul]
  have hs2 : Real.sqrt 2 ≠ 0 := by positivity
  cases hy1 : y 1
  · simp only [ryMatrix_false_false, cos_theta0_div_two, Bool.false_eq_true, ↓reduceIte]
    exact_mod_cast (by field_simp [hs2] : (Real.sqrt 2)⁻¹ * (Real.sqrt 2 * probeA) = probeA)
  · simp only [ryMatrix_true_false, sin_theta0_div_two, ↓reduceIte]
    exact_mod_cast (by field_simp [hs2] : (Real.sqrt 2)⁻¹ * (Real.sqrt 2 * probeB) = probeB)

private theorem postOracleState_optimalProbe_apply (m : Fin 4) (z : Fin 2 → Bool) :
    (postOracleState optimalProbe m).ofLp z =
      if xor (z 1) (boolFun m (z 0)) then (probeB : ℂ) else (probeA : ℂ) := by
  rw [postOracleState_eq, oracleEval_apply, optimalProbe_apply]
  simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one]

/-- **The post-oracle Gram matrix of `|φ⟩` equals `G⋆`** (`eq:gram_opt`, `main.tex:151–162`). -/
theorem gram_postOracleState_optimalProbe :
    Matrix.gram ℂ (postOracleState optimalProbe) = optimalGram := by
  ext i j
  rw [Matrix.gram_apply, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
    ← Equiv.sum_comp basisEquiv, Fin.sum_univ_four]
  simp only [Pi.star_apply, postOracleState_optimalProbe_apply]
  have hab : (probeA : ℂ) ^ 2 + (probeB : ℂ) ^ 2 = 1 / 2 := by
    have h := congrArg Complex.ofReal probeA_sq_add_probeB_sq
    push_cast at h
    exact h
  have h2ab : 2 * (probeA : ℂ) * (probeB : ℂ) = -(1 / 6) := by
    have h := congrArg Complex.ofReal two_mul_probeA_mul_probeB
    push_cast at h
    exact h
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, basisEquiv_zero,
      basisEquiv_one, basisEquiv_two, basisEquiv_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, boolFun_zero, boolFun_one, boolFun_two, boolFun_three,
      Bool.xor_false, Bool.xor_true, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
      RCLike.star_def, Complex.conj_ofReal, optimalGram_apply, Fin.reduceEq, and_self, and_false,
      false_and, or_self, or_true, or_false] <;>
    first
    | linear_combination 2 * hab
    | linear_combination 2 * h2ab
    | linear_combination hab + h2ab

/-! ### Closed-form measurement unitary `U₁` and two-CNOT decomposition (Section 4.2) -/

/-- Entry constant `γ = 1 / (2 √2)` of `U₁` (`main.tex:206`). -/
noncomputable def measGamma : ℝ := 1 / (2 * Real.sqrt 2)

/-- Entry constant `α = 1/2 + γ` of `U₁` (`main.tex:208`). -/
noncomputable def measAlpha : ℝ := 1 / 2 + measGamma

/-- Entry constant `β = 1/2 - γ` of `U₁` (`main.tex:210`). -/
noncomputable def measBeta : ℝ := 1 / 2 - measGamma

private theorem measGamma_sq : measGamma ^ 2 = 1 / 8 := by
  unfold measGamma
  rw [div_pow, one_pow, mul_pow, Real.sq_sqrt (by norm_num)]
  norm_num

/-- Explicit `4 × 4` closed-form measurement matrix `U₁` in the basis ordering
`|0⟩ = |00⟩, |1⟩ = |01⟩, |2⟩ = |10⟩, |3⟩ = |11⟩` (`eq:U1_matrix`, `main.tex:215–223`). -/
noncomputable def measMatrix4 : Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => (measGamma : ℂ)  | 0, 1 => -(measGamma : ℂ)
    | 0, 2 => (measAlpha : ℂ)  | 0, 3 => (measBeta : ℂ)
    | 1, 0 => -(measGamma : ℂ) | 1, 1 => (measGamma : ℂ)
    | 1, 2 => (measBeta : ℂ)   | 1, 3 => (measAlpha : ℂ)
    | 2, 0 => (measAlpha : ℂ)  | 2, 1 => (measBeta : ℂ)
    | 2, 2 => -(measGamma : ℂ) | 2, 3 => (measGamma : ℂ)
    | 3, 0 => (measBeta : ℂ)   | 3, 1 => (measAlpha : ℂ)
    | 3, 2 => (measGamma : ℂ)  | 3, 3 => -(measGamma : ℂ)

/-- `U₁` is Hermitian (real symmetric). -/
theorem measMatrix4_isHermitian : measMatrix4.IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [measMatrix4, Matrix.conjTranspose_apply, Complex.conj_ofReal]

/-- `U₁` is involutive: `U₁² = I`. -/
theorem measMatrix4_mul_self : measMatrix4 * measMatrix4 = 1 := by
  have hg : (measGamma : ℂ) ^ 2 = 1 / 8 := by
    have h := congrArg Complex.ofReal measGamma_sq
    push_cast at h
    exact h
  have ha : (measAlpha : ℂ) = 1 / 2 + (measGamma : ℂ) := by
    unfold measAlpha; push_cast; rfl
  have hb : (measBeta : ℂ) = 1 / 2 - (measGamma : ℂ) := by
    unfold measBeta; push_cast; rfl
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Matrix.mul_apply,
      Fin.sum_univ_four, measMatrix4, Matrix.of_apply, Matrix.one_apply, Fin.reduceEq, ↓reduceIte,
      ha, hb] <;>
    first | linear_combination 4 * hg | linear_combination -4 * hg | ring

/-- `U₁` is unitary. -/
theorem measMatrix4_mem_unitaryGroup : measMatrix4 ∈ unitaryGroup (Fin 4) ℂ :=
  measMatrix4_isHermitian.mem_unitaryGroup_of_mul_self measMatrix4_mul_self

/-- The closed-form measurement unitary `U₁ : Cslib.Quantum.Gate 2` on `Fin 2 → Bool`
(`eq:U1_matrix`, `main.tex:215–223`). -/
noncomputable def measUnitary : Cslib.Quantum.Gate 2 :=
  ⟨measMatrix4.submatrix basisEquiv.symm basisEquiv.symm,
    Matrix.submatrix_equiv_mem_unitary.mpr measMatrix4_mem_unitaryGroup⟩

/-- Matrix entries of `measUnitary` in the computational basis `basisEquiv`. -/
theorem measUnitary_apply_basisEquiv (i j : Fin 4) :
    (measUnitary : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ) (basisEquiv i) (basisEquiv j) =
      measMatrix4 i j := by
  change measMatrix4 (basisEquiv.symm (basisEquiv i)) (basisEquiv.symm (basisEquiv j)) = _
  simp only [Equiv.symm_apply_apply]

/-- Exact overlap matrix `⟨m | U₁ O_{f_k} |φ⟩ = (√3 / 2) (G⋆)_{m, k}` for all `m, k ∈ Fin 4`. -/
theorem measUnitary_postOracleState_inner (m k : Fin 4) :
    inner ℂ (Cslib.Quantum.ket (basisEquiv m))
        (Cslib.Quantum.unitaryEquiv measUnitary (postOracleState optimalProbe k)) =
      ((Real.sqrt 3 / 2 : ℝ) : ℂ) * optimalGram m k := by
  have hinner : inner ℂ (Cslib.Quantum.ket (basisEquiv m))
      (Cslib.Quantum.unitaryEquiv measUnitary (postOracleState optimalProbe k)) =
      (Cslib.Quantum.unitaryEquiv measUnitary (postOracleState optimalProbe k)).ofLp
        (basisEquiv m) := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
      Finset.sum_eq_single (basisEquiv m)]
    · simp [Cslib.Quantum.ket_apply]
    · intro b _ hb; simp [Cslib.Quantum.ket_apply, hb]
    · intro h; exact False.elim (h (Finset.mem_univ _))
  rw [hinner, Cslib.Quantum.unitaryEquiv_apply, Matrix.mulVec, dotProduct,
    ← Equiv.sum_comp basisEquiv, Fin.sum_univ_four]
  simp_rw [measUnitary_apply_basisEquiv, postOracleState_optimalProbe_apply]
  have h_diag : (measAlpha : ℂ) * (probeA : ℂ) + (measBeta : ℂ) * (probeB : ℂ) +
      (measGamma : ℂ) * (probeA : ℂ) - (measGamma : ℂ) * (probeB : ℂ) =
      ((Real.sqrt 3 / 2 : ℝ) : ℂ) := by
    have hr : measAlpha * probeA + measBeta * probeB + measGamma * probeA - measGamma * probeB =
        Real.sqrt 3 / 2 := by
      unfold measAlpha measBeta measGamma probeA probeB
      have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
      have h2ne : Real.sqrt 2 ≠ 0 := by positivity
      have h3ne : Real.sqrt 3 ≠ 0 := by positivity
      field_simp [h2ne, h3ne]
      ring_nf
      rw [h3]
      ring
    have hc := congrArg Complex.ofReal hr
    simp only [Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_mul] at hc
    exact hc
  have h_neg : (measAlpha : ℂ) * (probeB : ℂ) + (measBeta : ℂ) * (probeA : ℂ) -
      (measGamma : ℂ) * (probeA : ℂ) + (measGamma : ℂ) * (probeB : ℂ) =
      -((Real.sqrt 3 / 6 : ℝ) : ℂ) := by
    have hr : measAlpha * probeB + measBeta * probeA - measGamma * probeA + measGamma * probeB =
        -(Real.sqrt 3 / 6) := by
      unfold measAlpha measBeta measGamma probeA probeB
      have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
      have h2ne : Real.sqrt 2 ≠ 0 := by positivity
      have h3ne : Real.sqrt 3 ≠ 0 := by positivity
      field_simp [h2ne, h3ne]
      ring_nf
      rw [h3]
      ring
    have hc := congrArg Complex.ofReal hr
    simp only [Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_neg] at hc
    exact hc
  have h_pos : (measAlpha : ℂ) * (probeA : ℂ) + (measBeta : ℂ) * (probeB : ℂ) -
      (measGamma : ℂ) * (probeA : ℂ) + (measGamma : ℂ) * (probeB : ℂ) =
      ((Real.sqrt 3 / 6 : ℝ) : ℂ) := by
    have hr : measAlpha * probeA + measBeta * probeB - measGamma * probeA + measGamma * probeB =
        Real.sqrt 3 / 6 := by
      unfold measAlpha measBeta measGamma probeA probeB
      have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
      have h2ne : Real.sqrt 2 ≠ 0 := by positivity
      have h3ne : Real.sqrt 3 ≠ 0 := by positivity
      field_simp [h2ne, h3ne]
      ring_nf
      rw [h3]
      ring
    have hc := congrArg Complex.ofReal hr
    simp only [Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_mul] at hc
    exact hc
  have h_pos2 : (measAlpha : ℂ) * (probeB : ℂ) + (measBeta : ℂ) * (probeA : ℂ) +
      (measGamma : ℂ) * (probeA : ℂ) - (measGamma : ℂ) * (probeB : ℂ) =
      ((Real.sqrt 3 / 6 : ℝ) : ℂ) := by
    have hr : measAlpha * probeB + measBeta * probeA + measGamma * probeA - measGamma * probeB =
        Real.sqrt 3 / 6 := by
      unfold measAlpha measBeta measGamma probeA probeB
      have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
      have h2ne : Real.sqrt 2 ≠ 0 := by positivity
      have h3ne : Real.sqrt 3 ≠ 0 := by positivity
      field_simp [h2ne, h3ne]
      ring_nf
      rw [h3]
      ring
    have hc := congrArg Complex.ofReal hr
    simp only [Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_mul] at hc
    exact hc
  have hs3 : ((Real.sqrt 3 / 6 : ℝ) : ℂ) = ((Real.sqrt 3 / 2 : ℝ) : ℂ) * (1 / 3 : ℂ) := by
    have hr : Real.sqrt 3 / 6 = (Real.sqrt 3 / 2) * (1 / 3) := by ring
    have hc := congrArg Complex.ofReal hr
    rw [Complex.ofReal_mul] at hc
    have h13 : ((1 / 3 : ℝ) : ℂ) = (1 / 3 : ℂ) := by push_cast; rfl
    rwa [h13] at hc
  fin_cases m <;> fin_cases k <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, basisEquiv_zero,
      basisEquiv_one, basisEquiv_two, basisEquiv_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, boolFun_zero, boolFun_one, boolFun_two, boolFun_three,
      Bool.xor_false, Bool.xor_true, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
      measMatrix4, Matrix.of_apply, optimalGram_apply, Fin.reduceEq, and_self, and_false,
      false_and, or_self, or_true, or_false] <;>
    first
    | linear_combination h_diag
    | linear_combination h_neg - hs3
    | linear_combination h_pos + hs3
    | linear_combination h_pos2 + hs3

/-- Every one of the four oracles `f_m` is identified by `(U₀, U₁)` with exact probability `3 / 4`
(`main.tex:224–227`). -/
theorem measUnitary_oracle_prob (m : Fin 4) :
    ‖inner ℂ (Cslib.Quantum.ket (basisEquiv m))
      (Cslib.Quantum.unitaryEquiv measUnitary (postOracleState optimalProbe m))‖ ^ 2 = 3 / 4 := by
  rw [measUnitary_postOracleState_inner]
  have hdiag : optimalGram m m = 1 := by simp [optimalGram_apply]
  rw [hdiag, mul_one, Complex.norm_real, Real.norm_eq_abs, sq_abs, div_pow,
    Real.sq_sqrt (by norm_num)]
  norm_num

/-- **Attainment of `P⋆ = 3 / 4`** (`main.tex:224–227`):
the explicit protocol `(U₀, U₁)` achieves average success probability `3 / 4`. -/
theorem unitarySuccessProb_optimal :
    unitarySuccessProb prepUnitary measUnitary = 3 / 4 := by
  rw [unitarySuccessProb_eq, prepUnitary_apply_zero]
  simp_rw [measUnitary_oracle_prob]
  rw [Finset.sum_const, Finset.card_fin]
  norm_num

/-- **Exact realization of the square-root measurement**: on every post-oracle state `|ψ_k⟩`,
computational-basis readout after `U₁` (`measurementPOVM measUnitary`) has the exact same outcome
probabilities as the canonical square-root measurement (`squareRootPOVM`). -/
theorem measurementPOVM_measUnitary_eq_squareRootPOVM (m k : Fin 4) :
    (measurementPOVM measUnitary).prob (postOracleState optimalProbe k) m =
      (squareRootPOVM (postOracleState optimalProbe)).prob (postOracleState optimalProbe k) m := by
  rw [measurementPOVM_prob, measUnitary_postOracleState_inner]
  have hS_eq : frameOp (postOracleState optimalProbe) =
      optimalGram.submatrix basisEquiv.symm basisEquiv.symm := by
    have hab : (probeA : ℂ) ^ 2 + (probeB : ℂ) ^ 2 = 1 / 2 := by
      have h := congrArg Complex.ofReal probeA_sq_add_probeB_sq
      push_cast at h
      exact h
    have h2ab : 2 * (probeA : ℂ) * (probeB : ℂ) = -(1 / 6) := by
      have h := congrArg Complex.ofReal two_mul_probeA_mul_probeB
      push_cast at h
      exact h
    ext y x
    obtain ⟨i, rfl⟩ := basisEquiv.surjective y
    obtain ⟨j, rfl⟩ := basisEquiv.surjective x
    rw [frameOp_apply, Fin.sum_univ_four, Matrix.submatrix_apply, Equiv.symm_apply_apply,
      Equiv.symm_apply_apply]
    simp_rw [postOracleState_optimalProbe_apply]
    fin_cases i <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, basisEquiv_zero,
        basisEquiv_one, basisEquiv_two, basisEquiv_three, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, boolFun_zero, boolFun_one, boolFun_two, boolFun_three,
        Bool.xor_false, Bool.xor_true, Bool.not_false, Bool.not_true, Bool.false_eq_true,
        ↓reduceIte, RCLike.star_def, Complex.conj_ofReal, optimalGram_apply, Fin.reduceEq,
        and_self, and_false, false_and, or_self, or_true, or_false] <;>
      first
      | linear_combination 2 * hab
      | linear_combination 2 * h2ab
      | linear_combination hab + h2ab
  have hS_sq : frameOp (postOracleState optimalProbe) * frameOp (postOracleState optimalProbe) =
      (((4 / 3 : ℝ) : ℂ)) • frameOp (postOracleState optimalProbe) := by
    rw [hS_eq, Matrix.submatrix_mul_equiv, optimalGram_mul_self, Matrix.submatrix_smul]
    push_cast
    rfl
  rw [squareRootPOVM_prob_of_frameOp_sq (postOracleState optimalProbe) (c := 4 / 3) (by norm_num)
    hS_sq m k]
  have hg : inner ℂ (postOracleState optimalProbe m) (postOracleState optimalProbe k) =
      optimalGram m k := by
    rw [← gram_postOracleState_optimalProbe, Matrix.gram_apply]
  rw [hg, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, div_pow,
    Real.sq_sqrt (by norm_num)]
  norm_num

/-! ### Exact two-CNOT gate decomposition of `U₁` (`eq:U1_decomp`, `main.tex:228–245`) -/

/-- First `R_y` rotation angle `θ₁ = -3π / 4` (`main.tex:241`). -/
noncomputable def theta1 : ℝ := -(3 * Real.pi / 4)

/-- Second `R_y` rotation angle `θ₂ = -π / 2` (`main.tex:242`). -/
noncomputable def theta2 : ℝ := -(Real.pi / 2)

/-- Third `R_y` rotation angle `θ₃ = π / 4` (`main.tex:243`). -/
noncomputable def theta3 : ℝ := Real.pi / 4

/-- Fourth `R_y` rotation angle `θ₄ = π / 2` (`main.tex:244`). -/
noncomputable def theta4 : ℝ := Real.pi / 2

/-- Two-qubit layer `I ⊗ H` (`eq:U1_decomp`). -/
noncomputable def idKronH : Cslib.Quantum.Gate 2 :=
  kronGate 1 Cslib.Quantum.Gate.hadamardMatrix (one_mem _)
    Cslib.Quantum.Gate.hadamardMatrix_mem_unitaryGroup

/-- Two-qubit layer `R_y(φ₀) ⊗ R_y(φ₁)` (`eq:U1_decomp`). -/
noncomputable def ryLayer (φ₀ φ₁ : ℝ) : Cslib.Quantum.Gate 2 :=
  kronGate (ryMatrix φ₀) (ryMatrix φ₁) (ryMatrix_mem_unitaryGroup φ₀)
    (ryMatrix_mem_unitaryGroup φ₁)

private theorem sin_pi_div_eight_mul_cos :
    Real.sin (Real.pi / 8) * Real.cos (Real.pi / 8) = measGamma := by
  have h2 := Real.sin_two_mul (Real.pi / 8)
  have harg : 2 * (Real.pi / 8) = Real.pi / 4 := by ring
  rw [harg, Real.sin_pi_div_four] at h2
  unfold measGamma
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hne : Real.sqrt 2 ≠ 0 := by positivity
  field_simp [hne]
  linear_combination -Real.sqrt 2 * h2 + (1 / 2) * hsq

private theorem cos_sq_pi_div_eight :
    Real.cos (Real.pi / 8) ^ 2 = measAlpha := by
  have h2 := Real.cos_two_mul (Real.pi / 8)
  have harg : 2 * (Real.pi / 8) = Real.pi / 4 := by ring
  rw [harg, Real.cos_pi_div_four] at h2
  unfold measAlpha measGamma
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hne : Real.sqrt 2 ≠ 0 := by positivity
  field_simp [hne]
  linear_combination -Real.sqrt 2 * h2 + (1 / 2) * hsq

private theorem sin_sq_pi_div_eight :
    Real.sin (Real.pi / 8) ^ 2 = measBeta := by
  have h := Real.cos_sq_add_sin_sq (Real.pi / 8)
  rw [cos_sq_pi_div_eight] at h
  unfold measAlpha at h
  unfold measBeta
  linarith

private theorem cos_theta1_div_two : Real.cos (theta1 / 2) = Real.sin (Real.pi / 8) := by
  have harg : theta1 / 2 = Real.pi / 8 - Real.pi / 2 := by unfold theta1; ring
  rw [harg, Real.cos_sub_pi_div_two]

private theorem sin_theta1_div_two : Real.sin (theta1 / 2) = -Real.cos (Real.pi / 8) := by
  have harg : theta1 / 2 = Real.pi / 8 - Real.pi / 2 := by unfold theta1; ring
  rw [harg, Real.sin_sub_pi_div_two]

private theorem cos_theta2_div_two : Real.cos (theta2 / 2) = Real.sqrt 2 / 2 := by
  have harg : theta2 / 2 = -(Real.pi / 4) := by unfold theta2; ring
  rw [harg, Real.cos_neg, Real.cos_pi_div_four]

private theorem sin_theta2_div_two : Real.sin (theta2 / 2) = -(Real.sqrt 2 / 2) := by
  have harg : theta2 / 2 = -(Real.pi / 4) := by unfold theta2; ring
  rw [harg, Real.sin_neg, Real.sin_pi_div_four]

private theorem cos_theta3_div_two : Real.cos (theta3 / 2) = Real.cos (Real.pi / 8) := by
  have harg : theta3 / 2 = Real.pi / 8 := by unfold theta3; ring
  rw [harg]

private theorem sin_theta3_div_two : Real.sin (theta3 / 2) = Real.sin (Real.pi / 8) := by
  have harg : theta3 / 2 = Real.pi / 8 := by unfold theta3; ring
  rw [harg]

private theorem cos_theta4_div_two : Real.cos (theta4 / 2) = Real.sqrt 2 / 2 := by
  have harg : theta4 / 2 = Real.pi / 4 := by unfold theta4; ring
  rw [harg, Real.cos_pi_div_four]

private theorem sin_theta4_div_two : Real.sin (theta4 / 2) = Real.sqrt 2 / 2 := by
  have harg : theta4 / 2 = Real.pi / 4 := by unfold theta4; ring
  rw [harg, Real.sin_pi_div_four]

/-- **Exact gate decomposition of `U₁`** (`eq:U1_decomp`, `main.tex:228–245`):
`U₁ = (I ⊗ H) (R_y(θ₃) ⊗ R_y(θ₄)) CNOT₀₁ (R_y(θ₁) ⊗ R_y(θ₂)) CNOT₁₀ (I ⊗ H)`. -/
theorem measUnitary_decomp :
    measUnitary =
      idKronH * ryLayer theta3 theta4 * cnot01 * ryLayer theta1 theta2 * cnot10 * idKronH := by
  apply Subtype.ext
  suffices h4 : ∀ i j : Fin 4,
      (measUnitary : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ) (basisEquiv i) (basisEquiv j) =
      ((idKronH * ryLayer theta3 theta4 * cnot01 * ryLayer theta1 theta2 * cnot10 * idKronH :
        Cslib.Quantum.Gate 2) : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ)
        (basisEquiv i) (basisEquiv j) by
    ext y x
    obtain ⟨i, rfl⟩ := basisEquiv.surjective y
    obtain ⟨j, rfl⟩ := basisEquiv.surjective x
    exact h4 i j
  have hinv_s2 : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * ((Real.sqrt 2 / 2 : ℝ) : ℂ) = 1 / 2 := by
    have hr : (Real.sqrt 2)⁻¹ * (Real.sqrt 2 / 2) = 1 / 2 := by
      have hne : Real.sqrt 2 ≠ 0 := by positivity
      field_simp [hne]
    have hc := congrArg Complex.ofReal hr
    rw [Complex.ofReal_mul] at hc
    have h12 : ((1 / 2 : ℝ) : ℂ) = (1 / 2 : ℂ) := by push_cast; rfl
    rwa [h12] at hc
  have hc2 : (Real.cos (Real.pi / 8) : ℂ) ^ 2 = (measAlpha : ℂ) := by
    have h := congrArg Complex.ofReal cos_sq_pi_div_eight
    rw [Complex.ofReal_pow] at h
    exact h
  have hs2 : (Real.sin (Real.pi / 8) : ℂ) ^ 2 = (measBeta : ℂ) := by
    have h := congrArg Complex.ofReal sin_sq_pi_div_eight
    rw [Complex.ofReal_pow] at h
    exact h
  have hsc : (Real.sin (Real.pi / 8) : ℂ) * (Real.cos (Real.pi / 8) : ℂ) = (measGamma : ℂ) := by
    have h := congrArg Complex.ofReal sin_pi_div_eight_mul_cos
    rw [Complex.ofReal_mul] at h
    exact h
  have ha : (measAlpha : ℂ) = 1 / 2 + (measGamma : ℂ) := by
    unfold measAlpha; push_cast; rfl
  have hb : (measBeta : ℂ) = 1 / 2 - (measGamma : ℂ) := by
    unfold measBeta; push_cast; rfl
  have hL : idKronH * ryLayer theta3 theta4 =
      kronGate (ryMatrix theta3) (Cslib.Quantum.Gate.hadamardMatrix * ryMatrix theta4)
        (ryMatrix_mem_unitaryGroup theta3)
        (mul_mem Cslib.Quantum.Gate.hadamardMatrix_mem_unitaryGroup
          (ryMatrix_mem_unitaryGroup theta4)) := by
    rw [idKronH, ryLayer, kronGate_mul]
    apply Subtype.ext
    change ((1 * ryMatrix theta3) ⊗ₖ _).submatrix (finTwoArrowEquiv Bool) (finTwoArrowEquiv Bool) =
      (ryMatrix theta3 ⊗ₖ _).submatrix (finTwoArrowEquiv Bool) (finTwoArrowEquiv Bool)
    rw [Matrix.one_mul]
  have hHR4 : ∀ b c : Bool,
      (Cslib.Quantum.Gate.hadamardMatrix * ryMatrix theta4) b c =
        match b, c with
        | false, false => 1 | false, true => 0
        | true, false => 0 | true, true => -1 := by
    intro b c
    cases b <;> cases c <;>
      simp only [Matrix.mul_apply, Fintype.sum_bool, Cslib.Quantum.Gate.hadamardMatrix,
        ryMatrix_false_false, ryMatrix_false_true, ryMatrix_true_false, ryMatrix_true_true,
        cos_theta4_div_two, sin_theta4_div_two, Bool.and_self, Bool.and_false, Bool.false_and,
        Bool.false_eq_true, ↓reduceIte, one_mul, neg_one_mul] <;>
      first | linear_combination 2 * hinv_s2 | linear_combination -2 * hinv_s2 | ring
  have hA_ent : ∀ i k : Fin 4,
      ((idKronH * ryLayer theta3 theta4 * cnot01 : Cslib.Quantum.Gate 2) :
        Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ) (basisEquiv i) (basisEquiv k) =
        let c := (Real.cos (Real.pi / 8) : ℂ)
        let s := (Real.sin (Real.pi / 8) : ℂ)
        match i, k with
        | 0, 0 => c | 0, 1 => 0  | 0, 2 => 0  | 0, 3 => -s
        | 1, 0 => 0 | 1, 1 => -c | 1, 2 => s  | 1, 3 => 0
        | 2, 0 => s | 2, 1 => 0  | 2, 2 => 0  | 2, 3 => c
        | 3, 0 => 0 | 3, 1 => -s | 3, 2 => -c | 3, 3 => 0 := by
    intro i k
    rw [hL, Submonoid.coe_mul, Matrix.mul_apply, ← Equiv.sum_comp basisEquiv, Fin.sum_univ_four]
    simp_rw [kronGate_apply, cnot01_apply, hHR4]
    fin_cases i <;> fin_cases k <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, basisEquiv_zero,
        basisEquiv_one, basisEquiv_two, basisEquiv_three, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, Bool.xor_false, Bool.xor_true, Bool.not_false, Bool.not_true,
        Bool.false_eq_true, Bool.true_eq_false, and_self, and_false, false_and, ↓reduceIte,
        ryMatrix_false_false, ryMatrix_false_true, ryMatrix_true_false, ryMatrix_true_true,
        cos_theta3_div_two, sin_theta3_div_two, mul_zero, mul_one, mul_neg, neg_neg, add_zero,
        zero_add]
  have hB_ent : ∀ k j : Fin 4,
      ((ryLayer theta1 theta2 * (cnot10 * idKronH) : Cslib.Quantum.Gate 2) :
        Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ) (basisEquiv k) (basisEquiv j) =
        let p := ((Real.cos (Real.pi / 8) : ℂ) + (Real.sin (Real.pi / 8) : ℂ)) / 2
        let q := ((Real.cos (Real.pi / 8) : ℂ) - (Real.sin (Real.pi / 8) : ℂ)) / 2
        match k, j with
        | 0, 0 => p  | 0, 1 => -q | 0, 2 => p  | 0, 3 => q
        | 1, 0 => q  | 1, 1 => -p | 1, 2 => -q | 1, 3 => -p
        | 2, 0 => -q | 2, 1 => -p | 2, 2 => -q | 2, 3 => p
        | 3, 0 => p  | 3, 1 => q  | 3, 2 => -p | 3, 3 => q := by
    intro k j
    have hCIH : ∀ r j' : Fin 4,
        ((cnot10 * idKronH : Cslib.Quantum.Gate 2) :
          Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ) (basisEquiv r) (basisEquiv j') =
          (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
            match r, j' with
            | 0, 0 => 1 | 0, 1 => 1  | 0, 2 => 0 | 0, 3 => 0
            | 1, 0 => 0 | 1, 1 => 0  | 1, 2 => 1 | 1, 3 => -1
            | 2, 0 => 0 | 2, 1 => 0  | 2, 2 => 1 | 2, 3 => 1
            | 3, 0 => 1 | 3, 1 => -1 | 3, 2 => 0 | 3, 3 => 0 := by
      intro r j'
      rw [Submonoid.coe_mul, Matrix.mul_apply, ← Equiv.sum_comp basisEquiv, Fin.sum_univ_four]
      simp_rw [cnot10_apply, idKronH, kronGate_apply]
      fin_cases r <;> fin_cases j' <;>
        simp [Cslib.Quantum.Gate.hadamardMatrix, basisEquiv_zero, basisEquiv_one, basisEquiv_two,
          basisEquiv_three, Matrix.one_apply]
    rw [Submonoid.coe_mul, Matrix.mul_apply, ← Equiv.sum_comp basisEquiv, Fin.sum_univ_four]
    simp_rw [ryLayer, kronGate_apply, hCIH]
    fin_cases k <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, basisEquiv_zero,
        basisEquiv_one, basisEquiv_two, basisEquiv_three, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, ryMatrix_false_false, ryMatrix_false_true, ryMatrix_true_false,
        ryMatrix_true_true, cos_theta1_div_two, sin_theta1_div_two, cos_theta2_div_two,
        sin_theta2_div_two, Complex.ofReal_neg, mul_zero, mul_one, mul_neg, neg_mul, neg_neg,
        add_zero, zero_add] <;>
      first
      | linear_combination
          ((Real.cos (Real.pi / 8) : ℂ) + (Real.sin (Real.pi / 8) : ℂ)) * hinv_s2
      | linear_combination
          -((Real.cos (Real.pi / 8) : ℂ) + (Real.sin (Real.pi / 8) : ℂ)) * hinv_s2
      | linear_combination
          ((Real.cos (Real.pi / 8) : ℂ) - (Real.sin (Real.pi / 8) : ℂ)) * hinv_s2
      | linear_combination
          -((Real.cos (Real.pi / 8) : ℂ) - (Real.sin (Real.pi / 8) : ℂ)) * hinv_s2
  intro i j
  have hassoc : idKronH * ryLayer theta3 theta4 * cnot01 * ryLayer theta1 theta2 * cnot10 *
      idKronH =
      (idKronH * ryLayer theta3 theta4 * cnot01) *
        (ryLayer theta1 theta2 * (cnot10 * idKronH)) := by
    simp only [mul_assoc]
  rw [measUnitary_apply_basisEquiv, hassoc, Submonoid.coe_mul, Matrix.mul_apply,
    ← Equiv.sum_comp basisEquiv, Fin.sum_univ_four]
  simp_rw [hA_ent, hB_ent]
  have hc2' : (Real.cos (Real.pi / 8) : ℂ) ^ 2 = 1 / 2 + (measGamma : ℂ) := hc2.trans ha
  have hs2' : (Real.sin (Real.pi / 8) : ℂ) ^ 2 = 1 / 2 - (measGamma : ℂ) := hs2.trans hb
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, measMatrix4,
      Matrix.of_apply, ha, hb, zero_mul, add_zero, zero_add, mul_neg, neg_mul, neg_neg] <;>
    first
    | linear_combination -(1 / 2 : ℂ) * hc2' + (1 / 2 : ℂ) * hs2'
    | linear_combination (1 / 2 : ℂ) * hc2' - (1 / 2 : ℂ) * hs2'
    | linear_combination -(1 / 2 : ℂ) * hc2' - (1 / 2 : ℂ) * hs2' - hsc
    | linear_combination -(1 / 2 : ℂ) * hc2' - (1 / 2 : ℂ) * hs2' + hsc

/-! ### End-to-end quantum circuit and gate-count accounting (Section 4.3) -/

/-- Probe preparation circuit (`main.tex:251–263`): `H` on `q₀` and `R_y(θ₀)` on `q₁`. -/
noncomputable def prepCircuit : Cslib.Quantum.Circuit 2 :=
  [ ⟨1, Cslib.Quantum.Gate.hadamard, wire0⟩,
    ⟨1, ryGate theta0, wire1⟩ ]

/-- Measurement preprocessing circuit (`main.tex:251–265`):
`2 CNOT + 2 Hadamard + 4 R_y` gates applied in left-to-right circuit order. -/
noncomputable def measCircuit : Cslib.Quantum.Circuit 2 :=
  [ ⟨1, Cslib.Quantum.Gate.hadamard, wire1⟩,
    ⟨2, Cslib.Quantum.Gate.cnot, wires10⟩,
    ⟨1, ryGate theta1, wire0⟩,
    ⟨1, ryGate theta2, wire1⟩,
    ⟨2, Cslib.Quantum.Gate.cnot, wires01⟩,
    ⟨1, ryGate theta3, wire0⟩,
    ⟨1, ryGate theta4, wire1⟩,
    ⟨1, Cslib.Quantum.Gate.hadamard, wire1⟩ ]

/-- End-to-end one-query discrimination circuit for an unknown oracle `f : Bool → Bool`
(`main.tex:251–256`). -/
noncomputable def fullCircuit (f : Bool → Bool) : Cslib.Quantum.Circuit 2 :=
  prepCircuit ++ [oraclePlacedGate f] ++ measCircuit

/-- The unitary of `prepCircuit` is `U₀ = H ⊗ R_y(θ₀)`. -/
theorem prepCircuit_matrix : prepCircuit.matrix = prepUnitary := by
  simp only [prepCircuit, Cslib.Quantum.Circuit.matrix_cons, Cslib.Quantum.Circuit.matrix_nil,
    one_mul, Cslib.Quantum.PlacedGate.matrix]
  exact place_wire1_mul_place_wire0 Cslib.Quantum.Gate.hadamardMatrix (ryMatrix theta0)
    Cslib.Quantum.Gate.hadamardMatrix_mem_unitaryGroup (ryMatrix_mem_unitaryGroup theta0)

/-- Running `prepCircuit` on `|00⟩` prepares the separable optimal probe `|φ⟩`. -/
theorem prepCircuit_run_zero : prepCircuit.run zeroBits = optimalProbe := by
  rw [Cslib.Quantum.Circuit.run, Cslib.Quantum.Circuit.eval, prepCircuit_matrix]
  exact prepUnitary_apply_zero

/-- The unitary of `measCircuit` is the closed-form measurement unitary `U₁`. -/
theorem measCircuit_matrix : measCircuit.matrix = measUnitary := by
  simp only [measCircuit, Cslib.Quantum.Circuit.matrix_cons, Cslib.Quantum.Circuit.matrix_nil,
    one_mul, Cslib.Quantum.PlacedGate.matrix]
  have hH1 : Cslib.Quantum.place wire1 Cslib.Quantum.Gate.hadamard = idKronH :=
    place_wire1_eq_kronGate Cslib.Quantum.Gate.hadamardMatrix
      Cslib.Quantum.Gate.hadamardMatrix_mem_unitaryGroup
  have hR34 : Cslib.Quantum.place wire1 (ryGate theta4) *
      Cslib.Quantum.place wire0 (ryGate theta3) = ryLayer theta3 theta4 :=
    place_wire1_mul_place_wire0 (ryMatrix theta3) (ryMatrix theta4)
      (ryMatrix_mem_unitaryGroup theta3) (ryMatrix_mem_unitaryGroup theta4)
  have hR12 : Cslib.Quantum.place wire1 (ryGate theta2) *
      Cslib.Quantum.place wire0 (ryGate theta1) = ryLayer theta1 theta2 :=
    place_wire1_mul_place_wire0 (ryMatrix theta1) (ryMatrix theta2)
      (ryMatrix_mem_unitaryGroup theta1) (ryMatrix_mem_unitaryGroup theta2)
  have hC01 : Cslib.Quantum.place wires01 Cslib.Quantum.Gate.cnot = cnot01 := by
    apply Subtype.ext
    ext y x
    rw [Cslib.Quantum.place_apply, cnot01_apply, Cslib.Quantum.Gate.cnot_apply]
    have hall : ∀ j : Fin 2, (¬∃ i : Fin 2, wires01 i = j) → y j = x j := fun j hj ↦
      False.elim (hj ⟨j, wires01_apply j⟩)
    rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h hall)]
    have hiff : (y ∘ wires01 = Function.update (x ∘ wires01) 1
        (xor ((x ∘ wires01) 1) ((x ∘ wires01) 0))) ↔ (y 0 = x 0 ∧ y 1 = xor (x 1) (x 0)) := by
      simp only [funext_iff, Fin.forall_fin_two, Function.comp_apply, Function.update_apply,
        wires01_apply, Fin.isValue, zero_ne_one, ↓reduceIte]
    exact if_congr hiff rfl rfl
  have hC10 : Cslib.Quantum.place wires10 Cslib.Quantum.Gate.cnot = cnot10 := by
    apply Subtype.ext
    ext y x
    rw [cnot10_apply, Cslib.Quantum.place_apply]
    have hall : ∀ j : Fin 2, (¬∃ i : Fin 2, wires10 i = j) → y j = x j := by
      intro j hj
      fin_cases j
      · exact False.elim (hj ⟨1, wires10_one⟩)
      · exact False.elim (hj ⟨0, wires10_zero⟩)
    rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h hall), Cslib.Quantum.Gate.cnot_apply]
    have hiff : (y ∘ wires10 = Function.update (x ∘ wires10) 1
        (xor ((x ∘ wires10) 1) ((x ∘ wires10) 0))) ↔ (y 0 = xor (x 0) (x 1) ∧ y 1 = x 1) := by
      simp only [funext_iff, Fin.forall_fin_two, Function.comp_apply, Function.update_apply,
        wires10_zero, wires10_one, Fin.isValue, zero_ne_one, ↓reduceIte, and_comm]
    exact if_congr hiff rfl rfl
  rw [measUnitary_decomp]
  calc Cslib.Quantum.place wire1 Cslib.Quantum.Gate.hadamard *
        Cslib.Quantum.place wire1 (ryGate theta4) *
        Cslib.Quantum.place wire0 (ryGate theta3) *
        Cslib.Quantum.place wires01 Cslib.Quantum.Gate.cnot *
        Cslib.Quantum.place wire1 (ryGate theta2) *
        Cslib.Quantum.place wire0 (ryGate theta1) *
        Cslib.Quantum.place wires10 Cslib.Quantum.Gate.cnot *
        Cslib.Quantum.place wire1 Cslib.Quantum.Gate.hadamard
      = idKronH * (Cslib.Quantum.place wire1 (ryGate theta4) *
          Cslib.Quantum.place wire0 (ryGate theta3)) * cnot01 *
          (Cslib.Quantum.place wire1 (ryGate theta2) *
          Cslib.Quantum.place wire0 (ryGate theta1)) * cnot10 * idKronH := by
        rw [hH1, hC01, hC10]
        simp only [mul_assoc]
    _ = idKronH * ryLayer theta3 theta4 * cnot01 * ryLayer theta1 theta2 * cnot10 * idKronH := by
        rw [hR34, hR12]

/-- Running `fullCircuit (boolFun m)` on `|00⟩` produces `U₁ O_{f_m} |φ⟩`. -/
theorem fullCircuit_run_zero (m : Fin 4) :
    (fullCircuit (boolFun m)).run zeroBits =
      Cslib.Quantum.unitaryEquiv measUnitary (postOracleState optimalProbe m) := by
  rw [fullCircuit, Cslib.Quantum.Circuit.run, Cslib.Quantum.Circuit.eval_append,
    Cslib.Quantum.Circuit.eval_append, ← Cslib.Quantum.Circuit.run, prepCircuit_run_zero,
    Cslib.Quantum.Circuit.eval_cons, Cslib.Quantum.Circuit.eval_nil]
  rw [Cslib.Quantum.Circuit.eval, measCircuit_matrix, oraclePlacedGate_eval, ← postOracleState_eq]

/-- Measuring the end-to-end circuit for oracle `f_m` in the computational basis yields the
correct label `m` with exact probability `3 / 4` (`main.tex:224–227, 247–256`). -/
theorem fullCircuit_measureProb (m : Fin 4) :
    Cslib.Quantum.measureProb ((fullCircuit (boolFun m)).run zeroBits) {basisEquiv m} = 3 / 4 := by
  rw [Cslib.Quantum.measureProb, Finset.sum_singleton, fullCircuit_run_zero,
    ← norm_inner_ket_sq_eq_ofLp]
  exact measUnitary_oracle_prob m

/-- PMF readout probability of the end-to-end circuit for oracle `f_m` equals
`ENNReal.ofReal (3 / 4)`. -/
theorem fullCircuit_measure (m : Fin 4) :
    (fullCircuit (boolFun m)).measure zeroBits (basisEquiv m) = ENNReal.ofReal (3 / 4) := by
  rw [Cslib.Quantum.Circuit.measure_apply, fullCircuit_run_zero, ← norm_inner_ket_sq_eq_ofLp,
    measUnitary_oracle_prob m]

/-- Average computational-basis readout success probability of `fullCircuit` over the four uniform
oracles is `3 / 4`. -/
theorem fullCircuit_avg_success :
    (1 / 4 : ℝ) * ∑ m : Fin 4,
      Cslib.Quantum.measureProb ((fullCircuit (boolFun m)).run zeroBits) {basisEquiv m} =
      3 / 4 := by
  simp_rw [fullCircuit_measureProb]
  rw [Finset.sum_const, Finset.card_fin]
  norm_num

/-! ### Fixed gate set and exact gate-count table (`main.tex:258–269`) -/

/-- The fixed elementary gate set `{H, CNOT} ∪ {R_y(θ) | θ ∈ ℝ}` used outside the oracle. -/
noncomputable def fixedGateSet : Set (Σ k, Cslib.Quantum.Gate k) :=
  {⟨1, Cslib.Quantum.Gate.hadamard⟩, ⟨2, Cslib.Quantum.Gate.cnot⟩} ∪
    Set.range fun θ : ℝ ↦ ⟨1, ryGate θ⟩

/-- `prepCircuit` uses only gates from `fixedGateSet`. -/
theorem prepCircuit_isOver : prepCircuit.IsOver fixedGateSet := by
  intro g hg
  simp only [prepCircuit, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl
  · left; simp
  · right; exact ⟨theta0, rfl⟩

/-- `measCircuit` uses only gates from `fixedGateSet`. -/
theorem measCircuit_isOver : measCircuit.IsOver fixedGateSet := by
  intro g hg
  simp only [measCircuit, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · left; simp
  · left; simp
  · right; exact ⟨theta1, rfl⟩
  · right; exact ⟨theta2, rfl⟩
  · left; simp
  · right; exact ⟨theta3, rfl⟩
  · right; exact ⟨theta4, rfl⟩
  · left; simp

/-- Probe preparation uses `0` two-qubit entangling gates (`main.tex:75, 193, 263`). -/
theorem twoQubitCount_prepCircuit :
    Cslib.Circuits.Frontier.twoQubitCount prepCircuit = 0 := by
  simp [prepCircuit]

/-- Measurement preprocessing uses `2` two-qubit (CNOT) gates (`main.tex:77, 264`). -/
theorem twoQubitCount_measCircuit :
    Cslib.Circuits.Frontier.twoQubitCount measCircuit = 2 := by
  simp [measCircuit]

/-- Total two-qubit gates excluding the oracle is `2` (`main.tex:249, 266`). -/
theorem twoQubitCount_nonOracle :
    Cslib.Circuits.Frontier.twoQubitCount (prepCircuit ++ measCircuit) = 2 := by
  rw [Cslib.Circuits.Frontier.twoQubitCount_append, twoQubitCount_prepCircuit,
    twoQubitCount_measCircuit]

/-- Total gate count of `prepCircuit` is `2` (`1 H + 1 R_y`, `main.tex:263`). -/
theorem prepCircuit_length : prepCircuit.length = 2 := by rfl

/-- Total gate count of `measCircuit` is `8` (`2 CNOT + 2 H + 4 R_y`, `main.tex:264`). -/
theorem measCircuit_length : measCircuit.length = 8 := by rfl

/-- Exact breakdown of `measCircuit`: `2` two-qubit (`CNOT`) gates and `6` single-qubit gates
(`2` Hadamard + `4` `R_y` rotations, `main.tex:264`). -/
theorem measCircuit_singleQubit_count :
    (measCircuit.filter fun g ↦ decide (g.arity = 1)).length = 6 := by
  simp [measCircuit]

end Papers.arxiv_2512_15901
