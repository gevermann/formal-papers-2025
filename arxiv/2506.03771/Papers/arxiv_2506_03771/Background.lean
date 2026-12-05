module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tatpong Katanyukul, "Toward Entailment
   Checking: Explore Eigenmarking Search", arXiv:2506.03771, https://arxiv.org/abs/2506.03771.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_03771.Defs
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Background: Entailment Checking and Quantum Computation (Section 2)

Formalization of Section 2 (*Background*, `main.tex:150-242`) of Tatpong Katanyukul,
*"Toward Entailment Checking: Explore Eigenmarking Search"* (`arXiv:2506.03771`):

- Propositional entailment `α ⊨ β` is equivalent to unsatisfiability of `α ∧ ¬β`
  (`main.tex:171-172`), and on `n` propositional symbols to the absence of any winning state
  for the search oracle `entailmentViolation α β` (`main.tex:140-142`).
- Unitarity, Hermiticity, and involutivity of the NOT (`X`) and Hadamard (`H`) gates
  (`main.tex:208-212`), directly referencing `Cslib.Quantum.pauliX` and
  `Cslib.Quantum.Gate.hadamardMatrix`.
- Born-rule measurement of the equal superposition `(1/√2)|0⟩ + (1/√2)|1⟩` yielding probability
  `1/2` for each standard basis state (`main.tex:228-237`).
-/

public section

namespace Papers.arxiv_2506_03771

open Complex Finset Matrix Cslib.Quantum Cslib.Logic.PL

/-! ### Propositional Entailment and Reduction to No-Winner Search (`main.tex:152-173`) -/

/-- **Entailment via unsatisfiability** (`main.tex:171-172`): `α ⊨ β` holds if and only if
`α ∧ ¬β` is unsatisfiable. -/
theorem entails_iff_not_satisfiable_and_not {Atom : Type*} (α β : Proposition Atom) :
    Entails α β ↔ ¬ Satisfiable (.and α β.neg) := by
  rw [entails_iff, satisfiable_iff]
  constructor
  · intro h ⟨v, hv⟩
    simp only [evalProp_and, evalProp_neg, Bool.and_eq_true, Bool.not_eq_true'] at hv
    have hβ := h v hv.1
    rw [hv.2] at hβ
    cases hβ
  · intro h v hα
    by_contra hβ
    have hβf : evalProp v β = false := Bool.eq_false_iff.mpr hβ
    exact h ⟨v, by simp [hα, hβf]⟩

/-- **Entailment as a no-winner search problem** (`main.tex:140-142, 169-172`): on `n` logical
symbols, `α ⊨ β` holds if and only if the violation oracle `entailmentViolation α β` has no
winning input (`∀ x, f x = false`). -/
theorem entails_iff_no_winner {n : ℕ} (α β : Proposition (Fin n)) :
    Entails α β ↔ ∀ x : Fin n → Bool, entailmentViolation α β x = false := by
  rw [entails_iff_not_satisfiable_and_not, satisfiable_iff]
  constructor
  · intro h x
    by_contra hne
    have ht : entailmentViolation α β x = true := Bool.eq_true_of_not_eq_false hne
    rw [entailmentViolation_eq_evalProp] at ht
    exact h ⟨x, ht⟩
  · intro h ⟨x, hx⟩
    have hf := h x
    rw [entailmentViolation_eq_evalProp] at hf
    rw [hf] at hx
    cases hx

/-- Concrete non-degenerate witness of entailment on two symbols: `(p₀ ∧ p₁) ⊨ (p₀ ∨ p₁)` has
no entailment-violating assignment. -/
theorem entails_witness_and_or :
    Entails (Atom := Fin 2)
      (.and (.atom 0) (.atom 1))
      (.or (.atom 0) (.atom 1)) := by
  rw [entails_iff]
  intro v hv
  simp only [evalProp_and, evalProp_atom, Bool.and_eq_true] at hv
  simp [hv.1]

/-- Concrete non-degenerate witness of non-entailment on two symbols: `(p₀ ∨ p₁) ⊭ (p₀ ∧ p₁)`
has entailment-violating assignments (e.g., `p₀ = true, p₁ = false`). -/
theorem not_entails_witness_or_and :
    ¬ Entails (Atom := Fin 2)
      (.or (.atom 0) (.atom 1))
      (.and (.atom 0) (.atom 1)) := by
  rw [entails_iff]
  intro h
  have hv := h (fun i => i == 0) (by simp)
  simp at hv

/-! ### Common Single-Qubit Unitary Gates (`main.tex:208-212`) -/

/-- The NOT operator `X` is unitary (`main.tex:209-210`). -/
theorem notMatrix_mem_unitaryGroup : notMatrix ∈ Matrix.unitaryGroup Bool ℂ :=
  Cslib.Quantum.pauliX_mem_unitaryGroup

/-- The NOT operator `X` is Hermitian and involutive (`X² = I`). -/
theorem notMatrix_mul_self : notMatrix * notMatrix = 1 :=
  Cslib.Quantum.pauliX_mul_self

/-- The Hadamard operator `H` is unitary (`main.tex:211-212`). -/
theorem hadamardMatrix_mem_unitaryGroup : hadamardMatrix ∈ Matrix.unitaryGroup Bool ℂ :=
  Cslib.Quantum.Gate.hadamardMatrix_mem_unitaryGroup

/-- The Hadamard operator `H` is self-adjoint (`H† = H`). -/
theorem star_hadamardMatrix : star hadamardMatrix = hadamardMatrix :=
  Cslib.Quantum.Gate.star_hadamardMatrix

/-- The Hadamard operator `H` is involutive (`H² = I`). -/
theorem hadamardMatrix_mul_self : hadamardMatrix * hadamardMatrix = 1 := by
  have h := hadamardMatrix_mem_unitaryGroup.2
  rwa [star_hadamardMatrix] at h

/-! ### Measurement Example (`main.tex:228-237`) -/

/-- The equal one-qubit superposition `|ψ⟩ = (1/√2)|0⟩ + (1/√2)|1⟩` (`main.tex:232`). -/
noncomputable def plusState : EuclideanSpace ℂ Bool :=
  (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • ket false + (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • ket true

/-- `|ψ⟩ = (1/√2)|0⟩ + (1/√2)|1⟩` is a unit state. -/
theorem norm_plusState : ‖plusState‖ = 1 := by
  have hsq : ‖plusState‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, Fintype.sum_bool]
    simp only [plusState, WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply,
      ket_apply, smul_eq_mul, Bool.true_eq_false, ite_true, ite_false, mul_one, mul_zero,
      zero_add, Complex.norm_real, Real.norm_eq_abs, sq_abs, inv_pow,
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  nlinarith [norm_nonneg plusState]

/-- Measurement example (`main.tex:232-237`): measuring `|ψ⟩ = (1/√2)|0⟩ + (1/√2)|1⟩` in the
standard basis yields `|0⟩` with probability `1/2` and `|1⟩` with probability `1/2`. -/
theorem measureProb_plusState (b : Bool) :
    measureProb plusState {b} = (1 / 2 : ℝ) := by
  cases b
  · simp only [measureProb, Finset.sum_singleton, plusState, WithLp.ofLp_add, WithLp.ofLp_smul,
      Pi.add_apply, Pi.smul_apply, ket_apply, smul_eq_mul, Bool.false_eq_true, ite_true,
      ite_false, mul_one, mul_zero, add_zero, Complex.norm_real, Real.norm_eq_abs, sq_abs,
      inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  · simp only [measureProb, Finset.sum_singleton, plusState, WithLp.ofLp_add, WithLp.ofLp_smul,
      Pi.add_apply, Pi.smul_apply, ket_apply, smul_eq_mul, Bool.true_eq_false, ite_true,
      ite_false, mul_one, mul_zero, zero_add, Complex.norm_real, Real.norm_eq_abs, sq_abs,
      inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num

/-- Equivalent PMF formulation via `Cslib.Quantum.measure` (`main.tex:232-237`). -/
theorem measure_plusState (b : Bool) :
    Cslib.Quantum.measure plusState norm_plusState b = ENNReal.ofReal (1 / 2) := by
  rw [Cslib.Quantum.measure_apply]
  have h := measureProb_plusState b
  simp only [measureProb, Finset.sum_singleton] at h
  rw [h]

end Papers.arxiv_2506_03771
