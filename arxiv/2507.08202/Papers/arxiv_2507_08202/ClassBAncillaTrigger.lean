module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sounak Bhowmik, Travis S. Humble, Himanshu
   Thapliyal, "Quantum Properties Trojans (QuPTs) for Attacking Quantum Neural Networks",
   arXiv:2507.08202, https://arxiv.org/abs/2507.08202. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2507_08202.Defs
public import Papers.arxiv_2507_08202.ClassANoiseInjector
public import CslibFrontier.Foundations.Quantum.Bipartite
public import CslibFrontier.Foundations.Quantum.Pauli
import Mathlib.Tactic.FinCases

/-!
# Class-B QuPT: Ancilla-Controlled Attack Trigger and Trojan-Shield Analysis

This module formalizes Section III (`main.tex:131-139`) and Section IV-B (`main.tex:184-198`,
Fig. 4) of Bhowmik, Humble, and Thapliyal, *Quantum Properties Trojans (QuPTs) for Attacking
Quantum Neural Networks* (`arXiv:2507.08202`).

## Main definitions

* `Papers.arxiv_2507_08202.controlledUnitary`: ancilla-controlled multi-qubit unitary
  `|0⟩⟨0| ⊗ I + |1⟩⟨1| ⊗ A` on `Bool × (Fin n → Bool)`.
* `Papers.arxiv_2507_08202.ancillaTriggerOp`: Pauli-`X` trigger `X ⊗ I` injected on the
  ancilla line via a compromised configuration file (`main.tex:136, 185`).
* `Papers.arxiv_2507_08202.ancillaToQubitCNOT` and `qubitToAncillaCNOT`: CNOT gates coupling
  the ancilla qubit with any QNN wire `i : Fin n` (`main.tex:187`).

## Main results

* `Papers.arxiv_2507_08202.controlledUnitary_prodState_false` and
  `expectationVal_controlledUnitary_benign`: exact benign stealthiness when the ancilla stays in
  `|0⟩`.
* `Papers.arxiv_2507_08202.classB_triggered_eval` and `expectationVal_classB_triggered`:
  injecting Pauli-`X` on the ancilla activates `A` on the QNN register.
* `Papers.arxiv_2507_08202.classB_noiseless_eq_one`: noiseless Class-B noise injector equals
  the identity even when triggered (`main.tex:303`).
* `Papers.arxiv_2507_08202.ancillaToQubitCNOT_mul_self`,
  `qubitToAncillaCNOT_mul_self`: same-direction CNOT pairs cancel to exact identity in both
  benign and malicious cases.
* `Papers.arxiv_2507_08202.alternatingCNOT_aq_qa_ket`,
  `alternatingCNOT_qa_aq_ket`, `expectationVal_alternatingCNOT_aq_qa_malicious_flips_Z`,
  `expectationVal_alternatingCNOT_qa_aq_benign_alters_Z`: exact action and non-identity
  characterization of alternating-direction (cross-connected) CNOT pairs.
-/

public section

namespace Papers.arxiv_2507_08202

open Cslib.Quantum Matrix Finset
open scoped Kronecker

/-! ### Ancilla-controlled unitary and Pauli-`X` trigger (`main.tex:136, 185`) -/

/-- Multi-qubit ancilla-controlled unitary `C(A) = |0⟩⟨0| ⊗ I + |1⟩⟨1| ⊗ A` on
`Bool × (Fin n → Bool)` (`main.tex:185, 193, 217`). -/
noncomputable def controlledUnitary {n : ℕ} (A : unitaryGroup (Fin n → Bool) ℂ) :
    unitaryGroup (Bool × (Fin n → Bool)) ℂ :=
  ⟨Matrix.of fun p q ↦
      if p.1 = q.1 then
        if q.1 then (A : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) p.2 q.2
        else if p.2 = q.2 then 1 else 0
      else 0, by
    rw [Matrix.mem_unitaryGroup_iff]
    have hA : (A : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) *
        star (A : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) = 1 :=
      Matrix.mem_unitaryGroup_iff.mp A.2
    ext p q
    rw [Matrix.mul_apply, Matrix.one_apply, Fintype.sum_prod_type]
    simp only [Matrix.star_apply, Matrix.of_apply]
    rw [Fintype.sum_bool]
    cases hp : p.1 <;> cases hq : q.1
    · simp only [Bool.false_eq_true, ite_false, ite_true, zero_mul, Finset.sum_const_zero,
        zero_add]
      rw [Finset.sum_eq_single q.2]
      · have hpq : (p = q) ↔ (p.2 = q.2) := by
          constructor
          · intro h; exact congrArg Prod.snd h
          · intro h; exact Prod.ext (hp.trans hq.symm) h
        by_cases h2 : p.2 = q.2
        · simp [hpq.mpr h2]
        · simp [h2, mt hpq.mp h2]
      · intro z _ hz; simp [hz.symm]
      · intro h; exact absurd (Finset.mem_univ _) h
    · simp only [Bool.false_eq_true, Bool.true_eq_false, ite_false, ite_true, zero_mul,
        Finset.sum_const_zero]
      have hne : p ≠ q := fun h ↦ by
        have := congrArg Prod.fst h
        simp [hp, hq] at this
      simp [hne]
    · simp only [Bool.false_eq_true, Bool.true_eq_false, ite_false, ite_true, zero_mul,
        Finset.sum_const_zero, add_zero]
      have hne : p ≠ q := fun h ↦ by
        have := congrArg Prod.fst h
        simp [hp, hq] at this
      simp [hne]
    · simp only [Bool.true_eq_false, ite_false, ite_true, zero_mul, Finset.sum_const_zero,
        add_zero]
      have hentry := congrFun (congrFun hA p.2) q.2
      rw [Matrix.mul_apply, Matrix.one_apply] at hentry
      simp only [Matrix.star_apply] at hentry
      have hpq : (p = q) ↔ (p.2 = q.2) := by
        constructor
        · intro h; exact congrArg Prod.snd h
        · intro h; exact Prod.ext (hp.trans hq.symm) h
      rw [if_congr hpq rfl rfl]
      exact hentry⟩

/-- Entry evaluation of `controlledUnitary A`. -/
theorem controlledUnitary_apply {n : ℕ} (A : unitaryGroup (Fin n → Bool) ℂ)
    (p q : Bool × (Fin n → Bool)) :
    (controlledUnitary A : Matrix (Bool × (Fin n → Bool)) (Bool × (Fin n → Bool)) ℂ) p q =
      if p.1 = q.1 then
        if q.1 then (A : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) p.2 q.2
        else if p.2 = q.2 then 1 else 0
      else 0 := by
  rfl

/-- Controlled identity equals the identity operator on the ancilla-extended register. -/
@[simp]
theorem controlledUnitary_one {n : ℕ} :
    controlledUnitary (1 : unitaryGroup (Fin n → Bool) ℂ) = 1 := by
  apply Subtype.ext
  ext p q
  rw [controlledUnitary_apply, Submonoid.coe_one, Matrix.one_apply]
  cases hp : p.1 <;> cases hq : q.1
  · have hpq : (p = q) ↔ (p.2 = q.2) :=
      ⟨congrArg Prod.snd, fun h ↦ Prod.ext (hp.trans hq.symm) h⟩
    simp [hpq, Matrix.one_apply]
  · have hne : p ≠ q := fun h ↦ by have := congrArg Prod.fst h; simp [hp, hq] at this
    simp [hne]
  · have hne : p ≠ q := fun h ↦ by have := congrArg Prod.fst h; simp [hp, hq] at this
    simp [hne]
  · have hpq : (p = q) ↔ (p.2 = q.2) :=
      ⟨congrArg Prod.snd, fun h ↦ Prod.ext (hp.trans hq.symm) h⟩
    simp [hpq, Matrix.one_apply]

/-- Pauli-`X` trigger gate `X ⊗ I` acting on the ancilla qubit (`main.tex:136, 185`). -/
noncomputable def ancillaTriggerOp (n : ℕ) : unitaryGroup (Bool × (Fin n → Bool)) ℂ :=
  ⟨pauliX ⊗ₖ (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ), by
    rw [Matrix.mem_unitaryGroup_iff]
    change (pauliX ⊗ₖ (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)) *
        (pauliX ⊗ₖ (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ))ᴴ = 1
    rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, pauliX_isHermitian.eq,
      ← Matrix.mul_kronecker_mul, pauliX_mul_self, mul_one, Matrix.one_kronecker_one]⟩

/-- Action of the Pauli-`X` ancilla trigger on a product state `|a⟩ ⊗ |ψ⟩`: flips the ancilla to
`|!a⟩` and leaves `|ψ⟩` untouched. -/
theorem ancillaTriggerOp_prodState {n : ℕ} (a : Bool) (ψ : Qubits n) :
    unitaryEquiv (ancillaTriggerOp n) (prodState (ket a) ψ) = prodState (ket (!a)) ψ := by
  apply PiLp.ext
  intro p
  rw [unitaryEquiv_apply]
  change ((pauliX ⊗ₖ (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)) *ᵥ
      (prodState (ket a) ψ).ofLp) p = _
  rw [kronecker_mulVec_prodState, Matrix.one_mulVec]
  dsimp only
  rw [pauliX_mulVec, prodState_apply, ket_apply, ket_apply]
  have hb : ((!p.1) = a) ↔ (p.1 = !a) := by cases p.1 <;> cases a <;> decide
  rw [if_congr hb rfl rfl]

/-- **Benign stealthiness (`main.tex:185`)**: when the ancilla is at `|0⟩`, `C(A)` leaves
`|0⟩ ⊗ |ψ⟩` identically unchanged for any attack unitary `A`. -/
theorem controlledUnitary_prodState_false {n : ℕ} (A : unitaryGroup (Fin n → Bool) ℂ)
    (ψ : Qubits n) :
    unitaryEquiv (controlledUnitary A) (prodState (ket false) ψ) = prodState (ket false) ψ := by
  apply PiLp.ext
  intro p
  rw [unitaryEquiv_apply, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fintype.sum_bool]
  simp only [controlledUnitary_apply, prodState_apply, ket_apply, Bool.true_eq_false, ite_false,
    zero_mul, ite_true, one_mul]
  cases hp : p.1
  · simp only [ite_true, Bool.false_eq_true, ite_false]
    rw [Finset.sum_eq_single p.2]
    · simp
    · intro x _ hx; simp
    · intro h; exact absurd (Finset.mem_univ _) h
  · simp

/-- **Malicious activation (`main.tex:185, 193`)**: when the ancilla is at `|1⟩`, `C(A)` applies
`A` to the QNN register: `C(A)(|1⟩ ⊗ |ψ⟩) = |1⟩ ⊗ (A |ψ⟩)`. -/
theorem controlledUnitary_prodState_true {n : ℕ} (A : unitaryGroup (Fin n → Bool) ℂ)
    (ψ : Qubits n) :
    unitaryEquiv (controlledUnitary A) (prodState (ket true) ψ) =
      prodState (ket true) (unitaryEquiv A ψ) := by
  apply PiLp.ext
  intro p
  rw [unitaryEquiv_apply, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fintype.sum_bool]
  simp only [controlledUnitary_apply, prodState_apply, ket_apply, Bool.false_eq_true, ite_false,
    zero_mul, ite_true, one_mul]
  cases hp : p.1
  · simp
  · simp [unitaryEquiv_apply, Matrix.mulVec, dotProduct]

/-- Full triggered execution (`main.tex:136, 185`): injecting the Pauli-`X` trigger on the ancilla
followed by `C(A)` maps `|0⟩ ⊗ |ψ⟩` to `|1⟩ ⊗ (A |ψ⟩)`. -/
theorem classB_triggered_eval {n : ℕ} (A : unitaryGroup (Fin n → Bool) ℂ) (ψ : Qubits n) :
    unitaryEquiv (controlledUnitary A * ancillaTriggerOp n) (prodState (ket false) ψ) =
      prodState (ket true) (unitaryEquiv A ψ) := by
  rw [unitaryEquiv_mul, ancillaTriggerOp_prodState]
  exact controlledUnitary_prodState_true A ψ

/-- Reduced QNN density matrix for a product state `|a⟩ ⊗ |ψ⟩` after tracing out the ancilla
equals `|ψ⟩⟨ψ|`. -/
theorem partialTraceLeft_pureState_prodState_ket {n : ℕ} (a : Bool) (ψ : Qubits n) :
    partialTraceLeft (pureState (prodState (ket a) ψ)) = pureState ψ := by
  ext x y
  rw [partialTraceLeft_apply, Fintype.sum_bool]
  simp only [pureState_apply, prodState_apply, ket_apply]
  cases a <;> simp

/-- In benign mode, tracing out the ancilla recovers the exact unperturbed QNN pure state. -/
theorem partialTraceLeft_controlledUnitary_benign {n : ℕ}
    (A : unitaryGroup (Fin n → Bool) ℂ) (ψ : Qubits n) :
    partialTraceLeft (pureState (unitaryEquiv (controlledUnitary A) (prodState (ket false) ψ))) =
      pureState ψ := by
  rw [controlledUnitary_prodState_false, partialTraceLeft_pureState_prodState_ket]

/-- In malicious mode (after the Pauli-`X` trigger), tracing out the ancilla yields the attacked
QNN pure state `A |ψ⟩⟨ψ| A†`. -/
theorem partialTraceLeft_classB_triggered {n : ℕ}
    (A : unitaryGroup (Fin n → Bool) ℂ) (ψ : Qubits n) :
    partialTraceLeft
        (pureState
          (unitaryEquiv (controlledUnitary A * ancillaTriggerOp n) (prodState (ket false) ψ))) =
      pureState (unitaryEquiv A ψ) := by
  rw [classB_triggered_eval, partialTraceLeft_pureState_prodState_ket]

/-- Expectation of a QNN observable `I ⊗ M` on a product state `|a⟩ ⊗ |ψ⟩` equals `⟨ψ | M | ψ⟩`. -/
theorem expectationVal_one_kronecker_prodState_ket {n : ℕ} (a : Bool)
    (M : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) (ψ : Qubits n) :
    expectationVal ((1 : Matrix Bool Bool ℂ) ⊗ₖ M) (prodState (ket a) ψ) =
      expectationVal M ψ := by
  rw [expectationVal_eq_sum, expectationVal_eq_sum, Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type]
  rw [Fintype.sum_bool]
  simp only [prodState_apply, ket_apply, Matrix.kroneckerMap_apply, Matrix.one_apply]
  cases a
  · simp only [Bool.true_eq_false, ite_false, zero_mul, star_zero, Finset.sum_const_zero, zero_add,
      ite_true, one_mul, Fintype.sum_bool, Bool.false_eq_true]
    simp
  · simp only [Bool.false_eq_true, ite_false, zero_mul, star_zero, Finset.sum_const_zero, add_zero,
      ite_true, one_mul, Fintype.sum_bool, Bool.true_eq_false]
    simp

/-- In benign mode, every QNN observable expectation `⟨I ⊗ M⟩` is strictly unaffected by `C(A)`. -/
theorem expectationVal_controlledUnitary_benign {n : ℕ}
    (A : unitaryGroup (Fin n → Bool) ℂ)
    (M : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) (ψ : Qubits n) :
    expectationVal ((1 : Matrix Bool Bool ℂ) ⊗ₖ M)
        (unitaryEquiv (controlledUnitary A) (prodState (ket false) ψ)) =
      expectationVal M ψ := by
  rw [controlledUnitary_prodState_false, expectationVal_one_kronecker_prodState_ket]

/-- In malicious mode (triggered by Pauli-`X` on ancilla), `⟨I ⊗ M⟩` becomes `⟨A ψ | M | A ψ⟩`. -/
theorem expectationVal_classB_triggered {n : ℕ}
    (A : unitaryGroup (Fin n → Bool) ℂ)
    (M : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) (ψ : Qubits n) :
    expectationVal ((1 : Matrix Bool Bool ℂ) ⊗ₖ M)
        (unitaryEquiv (controlledUnitary A * ancillaTriggerOp n) (prodState (ket false) ψ)) =
      expectationVal M (unitaryEquiv A ψ) := by
  rw [classB_triggered_eval, expectationVal_one_kronecker_prodState_ket]

/-- Noiseless Class-B noise injector (`A = ∏ U_i† U_i`) equals the identity even when triggered
(`main.tex:303, 339`). -/
theorem classB_noiseless_eq_one {n : ℕ} (Us : List (unitaryGroup (Fin n → Bool) ℂ)) :
    controlledUnitary (classAOperator Us) = 1 := by
  rw [classAOperator_eq_one, controlledUnitary_one]

/-- Reduced QNN density-matrix evolution under a Class-B noisy injector with trigger flag
`triggered : Bool`: untouched if benign (`false`), and identical to the Class-A noisy injector if
triggered (`true`), reflecting Section VI-A (`main.tex:339`). -/
noncomputable def classBNoisyChannel (n : ℕ) (p : ℝ)
    (Us : List (unitaryGroup (Fin n → Bool) ℂ)) (triggered : Bool)
    (ρ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  if triggered then noisyClassA n p Us ρ else ρ

/-- Benign Class-B noisy channel leaves the QNN state invariant even on noisy hardware. -/
@[simp]
theorem classBNoisyChannel_benign (n : ℕ) (p : ℝ)
    (Us : List (unitaryGroup (Fin n → Bool) ℂ))
    (ρ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    classBNoisyChannel n p Us false ρ = ρ := by
  rfl

/-- Triggered Class-B noisy channel coincides identically with the Class-A noisy channel
(`main.tex:339`). -/
@[simp]
theorem classBNoisyChannel_triggered (n : ℕ) (p : ℝ)
    (Us : List (unitaryGroup (Fin n → Bool) ℂ))
    (ρ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    classBNoisyChannel n p Us true ρ = noisyClassA n p Us ρ := by
  rfl

/-! ### Trojan-shield CNOT pair analysis (`main.tex:187`, Fig. 4) -/

/-- Helper building a permutation unitary on `ι` from an involution `f : ι → ι`. -/
private noncomputable def involutionUnitary {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : ι → ι) (hf : Function.Involutive f) : unitaryGroup ι ℂ :=
  ⟨Matrix.of fun y x ↦ if y = f x then 1 else 0, by
    rw [Matrix.mem_unitaryGroup_iff]
    ext y x
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [Matrix.star_apply, Matrix.of_apply]
    rw [Finset.sum_eq_single (f y)]
    · have hfy : y = f (f y) := (hf y).symm
      by_cases h : y = x
      · subst h; rw [ite_eq_left rfl, ite_eq_left hfy, star_one, mul_one]
      · have h' : x ≠ f (f y) := fun heq ↦ h (heq.trans hfy.symm).symm
        rw [ite_eq_right h, ite_eq_left hfy, ite_eq_right h', star_zero, mul_zero]
    · intro z _ hz
      have hne : y ≠ f z := fun heq ↦ hz (by rw [heq, hf z])
      rw [ite_eq_right hne, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h⟩

private theorem involutionUnitary_mul_self {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : ι → ι) (hf : Function.Involutive f) :
    involutionUnitary f hf * involutionUnitary f hf = 1 := by
  apply Subtype.ext
  ext y x
  simp only [Submonoid.coe_mul, Submonoid.coe_one, Matrix.mul_apply, Matrix.one_apply]
  change (∑ z : ι, (if y = f z then (1 : ℂ) else 0) * (if z = f x then 1 else 0)) = _
  rw [Finset.sum_eq_single (f x)]
  · rw [hf x, ite_eq_left rfl, mul_one]
  · intro z _ hz; rw [ite_eq_right hz, mul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

private theorem involutionUnitary_ket {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : ι → ι) (hf : Function.Involutive f) (x : ι) :
    unitaryEquiv (involutionUnitary f hf) (ket x) = ket (f x) := by
  apply PiLp.ext
  intro y
  rw [unitaryEquiv_apply, Matrix.mulVec, dotProduct, ket_apply]
  rw [Finset.sum_eq_single x]
  · simp [involutionUnitary, ket_apply]
  · intro z _ hz; simp [ket_apply, hz]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- CNOT gate controlled by the ancilla qubit targeting QNN wire `i` (`main.tex:187`). -/
noncomputable def ancillaToQubitCNOT (n : ℕ) (i : Fin n) :
    unitaryGroup (Bool × (Fin n → Bool)) ℂ :=
  involutionUnitary (fun p ↦ (p.1, Function.update p.2 i (p.2 i ^^ p.1))) (by
    rintro ⟨a, x⟩
    ext
    · rfl
    · rename_i j
      by_cases hj : j = i
      · subst hj; simp
      · simp [hj])

/-- CNOT gate controlled by QNN wire `i` targeting the ancilla qubit (`main.tex:187`). -/
noncomputable def qubitToAncillaCNOT (n : ℕ) (i : Fin n) :
    unitaryGroup (Bool × (Fin n → Bool)) ℂ :=
  involutionUnitary (fun p ↦ (p.1 ^^ p.2 i, p.2)) (by
    rintro ⟨a, x⟩
    ext <;> simp)

/-- Action of `ancillaToQubitCNOT n i` on computational basis states. -/
theorem ancillaToQubitCNOT_ket (n : ℕ) (i : Fin n) (a : Bool) (x : Fin n → Bool) :
    unitaryEquiv (ancillaToQubitCNOT n i) (ket (a, x)) =
      ket (a, Function.update x i (x i ^^ a)) :=
  involutionUnitary_ket _ _ (a, x)

/-- Action of `qubitToAncillaCNOT n i` on computational basis states. -/
theorem qubitToAncillaCNOT_ket (n : ℕ) (i : Fin n) (a : Bool) (x : Fin n → Bool) :
    unitaryEquiv (qubitToAncillaCNOT n i) (ket (a, x)) = ket (a ^^ x i, x) :=
  involutionUnitary_ket _ _ (a, x)

/-- A same-direction pair `CNOT_{a→i} ∘ CNOT_{a→i}` equals exact identity in both benign and
malicious regimes (`main.tex:187`). -/
@[simp]
theorem ancillaToQubitCNOT_mul_self (n : ℕ) (i : Fin n) :
    ancillaToQubitCNOT n i * ancillaToQubitCNOT n i = 1 :=
  involutionUnitary_mul_self _ _

/-- A same-direction pair `CNOT_{i→a} ∘ CNOT_{i→a}` equals exact identity in both benign and
malicious regimes (`main.tex:187`). -/
@[simp]
theorem qubitToAncillaCNOT_mul_self (n : ℕ) (i : Fin n) :
    qubitToAncillaCNOT n i * qubitToAncillaCNOT n i = 1 :=
  involutionUnitary_mul_self _ _

/-- Action of the alternating-direction pair `CNOT_{i→a} ∘ CNOT_{a→i}` on `|a, x⟩`:
moves `x_i` to the ancilla and XORs `a` into wire `i`. -/
theorem alternatingCNOT_aq_qa_ket (n : ℕ) (i : Fin n) (a : Bool) (x : Fin n → Bool) :
    unitaryEquiv (qubitToAncillaCNOT n i * ancillaToQubitCNOT n i) (ket (a, x)) =
      ket (x i, Function.update x i (x i ^^ a)) := by
  rw [unitaryEquiv_mul, ancillaToQubitCNOT_ket, qubitToAncillaCNOT_ket, Function.update_self]
  have hxor : (a ^^ (x i ^^ a)) = x i := by cases a <;> cases x i <;> rfl
  rw [hxor]

/-- Action of the alternating-direction pair `CNOT_{a→i} ∘ CNOT_{i→a}` on `|a, x⟩`:
sets wire `i` to `a` and sets the ancilla to `a ^^ x_i`. -/
theorem alternatingCNOT_qa_aq_ket (n : ℕ) (i : Fin n) (a : Bool) (x : Fin n → Bool) :
    unitaryEquiv (ancillaToQubitCNOT n i * qubitToAncillaCNOT n i) (ket (a, x)) =
      ket (a ^^ x i, Function.update x i a) := by
  rw [unitaryEquiv_mul, qubitToAncillaCNOT_ket, ancillaToQubitCNOT_ket]
  have hxor : (x i ^^ (a ^^ x i)) = a := by cases a <;> cases x i <;> rfl
  rw [hxor]

/-- Unlike a same-direction CNOT pair, the alternating pair `CNOT_{i→a} ∘ CNOT_{a→i}` is not the
identity: in malicious mode (`a = true`) on `|0^{⊗ n}⟩`, it flips the Pauli-`Z` expectation on
wire `i` from `+1` to `-1`. -/
theorem expectationVal_alternatingCNOT_aq_qa_malicious_flips_Z (n : ℕ) (i : Fin n) :
    expectationVal ((1 : Matrix Bool Bool ℂ) ⊗ₖ wirePauliZ n i)
        (unitaryEquiv (qubitToAncillaCNOT n i * ancillaToQubitCNOT n i)
          (prodState (ket true) (groundState n))) = -1 ∧
    expectationVal (wirePauliZ n i) (groundState n) = 1 := by
  refine ⟨?_, ?_⟩
  · rw [groundState_eq_ket, prodState_ket, alternatingCNOT_aq_qa_ket, ← prodState_ket,
      expectationVal_one_kronecker_prodState_ket, expectationVal_wirePauliZ_ket]
    simp
  · rw [groundState_eq_ket, expectationVal_wirePauliZ_ket]
    simp

/-- Unlike a same-direction CNOT pair, the alternating pair `CNOT_{a→i} ∘ CNOT_{i→a}` is not the
identity: in benign mode (`a = false`) on `|1^{⊗ n}⟩`, it alters the Pauli-`Z` expectation on
wire `i` from `-1` to `+1`. -/
theorem expectationVal_alternatingCNOT_qa_aq_benign_alters_Z (n : ℕ) (i : Fin n) :
    expectationVal ((1 : Matrix Bool Bool ℂ) ⊗ₖ wirePauliZ n i)
        (unitaryEquiv (ancillaToQubitCNOT n i * qubitToAncillaCNOT n i)
          (prodState (ket false) (ket (fun _ : Fin n ↦ true)))) = 1 ∧
    expectationVal (wirePauliZ n i) (ket (fun _ : Fin n ↦ true)) = -1 := by
  refine ⟨?_, ?_⟩
  · rw [prodState_ket, alternatingCNOT_qa_aq_ket, ← prodState_ket,
      expectationVal_one_kronecker_prodState_ket, expectationVal_wirePauliZ_ket]
    simp
  · rw [expectationVal_wirePauliZ_ket]
    simp

end Papers.arxiv_2507_08202
