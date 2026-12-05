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

public import CslibFrontier.Computability.Circuit.Quantum.Basic
public import CslibFrontier.Computability.Circuit.Quantum.PhaseGates
public import CslibFrontier.Foundations.Quantum.Clifford
public import CslibFrontier.Foundations.Quantum.DensityMatrix
public import CslibFrontier.Foundations.Quantum.PauliTwirl
import CslibFrontier.Foundations.Data.BitString.Sign
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Quantum Neural Network Architecture, Observables, and Gate Primitives

This module formalizes the foundational mathematical objects from
Bhowmik, Humble, and Thapliyal, *Quantum Properties Trojans (QuPTs) for Attacking Quantum
Neural Networks* (`arXiv:2507.08202`, Sections II-A, IV-A, and V-A, `main.tex:104-116, 144, 171,
278`), built directly on the canonical quantum circuit and density-matrix carriers of
`CslibFrontier` and `Mathlib`.

## Main definitions

* `Papers.arxiv_2507_08202.groundState`: the initialized `n`-qubit ground state `|0^{⊗ n}⟩`.
* `Papers.arxiv_2507_08202.expectationVal` and
  `Papers.arxiv_2507_08202.densityExpectation`: pure-state expectation `⟨ψ|M|ψ⟩` and
  density-matrix expectation `Tr(M ρ)`.
* `Papers.arxiv_2507_08202.wirePauliX` and `Papers.arxiv_2507_08202.wirePauliZ`:
  single-wire Pauli-`X` and Pauli-`Z` observables on `n` qubits via `Cslib.Quantum.pauliXPow` /
  `pauliZPow`.
* `Papers.arxiv_2507_08202.QNN`: a quantum neural network comprising an encoder `𝔼(x)`, a
  variational quantum circuit `𝕌(θ)`, and a Hermitian measurement observable `M`.
* `Papers.arxiv_2507_08202.circuitDagger`: formal circuit adjoint `C†` of a
  `Cslib.Quantum.Circuit n`.
* `Papers.arxiv_2507_08202.swapGate`, `rzGate`, `crzGate`, `isingXXGate`, `isingYYGate`,
  `isingZZGate`: unitary gate primitives used in the Class-A attack circuit (Fig. 3(b),
  `main.tex:171`) and the quantum pooling layer (Section V-A, `main.tex:278`).
* `Papers.arxiv_2507_08202.ConfusionMatrix`: binary-classification confusion matrix counts
  `(TP, FP, FN, TN)` (`main.tex:323-331`).

## Main results

* `Papers.arxiv_2507_08202.densityExpectation_pureState`: `Tr(M |ψ⟩⟨ψ|) = ⟨ψ|M|ψ⟩`.
* `Papers.arxiv_2507_08202.expectationVal_unitaryEquiv`: Heisenberg-picture unitary pull-back.
* `Papers.arxiv_2507_08202.trace_wirePauliZ`: Pauli-`Z` on any wire is traceless (`n ≥ 1`).
* `Papers.arxiv_2507_08202.circuitDagger_matrix` and
  `Papers.arxiv_2507_08202.circuit_append_dagger_eval`: `C†` realizes `C.matrix⁻¹` and
  `C ++ C†` evaluates to the identity on `Qubits n`.
-/

public section

namespace Papers.arxiv_2507_08202

open Cslib.Quantum Cslib.BitString Matrix Finset Complex Real
open scoped ComplexConjugate

/-! ### Ground state and expectation values -/

/-- The initialized `n`-qubit ground state `|0^{⊗ n}⟩` (`main.tex:112, 114`). -/
noncomputable def groundState (n : ℕ) : Qubits n :=
  ket (fun _ : Fin n ↦ false)

/-- Characterization of the ground state as the all-zero computational basis ket. -/
theorem groundState_eq_ket (n : ℕ) : groundState n = ket (fun _ : Fin n ↦ false) := by
  rfl

/-- Coordinate evaluation of the `n`-qubit ground state `|0^{⊗ n}⟩`. -/
theorem groundState_apply (n : ℕ) (x : Fin n → Bool) :
    (groundState n).ofLp x = if x = fun _ ↦ false then 1 else 0 :=
  ket_apply (fun _ : Fin n ↦ false) x

/-- The `n`-qubit ground state is a unit vector. -/
@[simp]
theorem norm_groundState (n : ℕ) : ‖groundState n‖ = 1 :=
  norm_ket (fun _ : Fin n ↦ false)

/-- Pure-state expectation value `⟨ψ | M | ψ⟩` of an operator `M` (`main.tex:114`). -/
noncomputable def expectationVal {ι : Type*} [Fintype ι] (M : Matrix ι ι ℂ)
    (ψ : EuclideanSpace ℂ ι) : ℂ :=
  inner ℂ ψ (WithLp.toLp 2 (M *ᵥ ψ.ofLp))

/-- Explicit double-sum expansion of `⟨ψ | M | ψ⟩`. -/
theorem expectationVal_eq_sum {ι : Type*} [Fintype ι] (M : Matrix ι ι ℂ)
    (ψ : EuclideanSpace ℂ ι) :
    expectationVal M ψ = ∑ i : ι, ∑ j : ι, star (ψ.ofLp i) * M i j * ψ.ofLp j := by
  simp only [expectationVal, PiLp.inner_apply, RCLike.inner_apply, Matrix.mulVec, dotProduct,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [RCLike.star_def, mul_comm, mul_left_comm, mul_assoc]

/-- Density-matrix expectation value `Tr(M ρ)` of an observable `M`. -/
noncomputable def densityExpectation {ι : Type*} [Fintype ι] (M ρ : Matrix ι ι ℂ) : ℂ :=
  (M * ρ).trace

/-- Linearity of density-matrix expectation in the state `ρ` under addition. -/
theorem densityExpectation_add {ι : Type*} [Fintype ι] (M ρ₁ ρ₂ : Matrix ι ι ℂ) :
    densityExpectation M (ρ₁ + ρ₂) = densityExpectation M ρ₁ + densityExpectation M ρ₂ := by
  simp [densityExpectation, mul_add, Matrix.trace_add]

/-- Homogeneity of density-matrix expectation in the state `ρ`. -/
theorem densityExpectation_smul {ι : Type*} [Fintype ι] (M : Matrix ι ι ℂ) (c : ℂ)
    (ρ : Matrix ι ι ℂ) :
    densityExpectation M (c • ρ) = c * densityExpectation M ρ := by
  simp [densityExpectation, Matrix.mul_smul, Matrix.trace_smul]

/-- Density-matrix expectation on the identity matrix is the trace of the observable. -/
@[simp]
theorem densityExpectation_one {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℂ) :
    densityExpectation M 1 = M.trace := by
  simp [densityExpectation]

/-- Compatibility of `densityExpectation` with `expectationVal` on pure states:
`Tr(M |ψ⟩⟨ψ|) = ⟨ψ | M | ψ⟩`. -/
theorem densityExpectation_pureState {ι : Type*} [Fintype ι] (M : Matrix ι ι ℂ)
    (ψ : EuclideanSpace ℂ ι) :
    densityExpectation M (pureState ψ) = expectationVal M ψ := by
  rw [densityExpectation, Matrix.trace, expectationVal_eq_sum]
  simp only [Matrix.diag_apply, Matrix.mul_apply, pureState_apply]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- Expectation value of `M` in a computational basis state `|x⟩` is the diagonal entry `M x x`. -/
@[simp]
theorem expectationVal_ket {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℂ) (x : ι) :
    expectationVal M (ket x) = M x x := by
  rw [expectationVal_eq_sum]
  rw [Finset.sum_eq_single x]
  · rw [Finset.sum_eq_single x]
    · simp [ket_apply]
    · intro j _ hj; simp [ket_apply, hj]
    · intro h; exact absurd (Finset.mem_univ x) h
  · intro i _ hi
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    simp [ket_apply, hi]
  · intro h; exact absurd (Finset.mem_univ x) h

/-- Heisenberg-picture unitary pull-back: `⟨U ψ | M | U ψ⟩ = ⟨ψ | U† M U | ψ⟩`. -/
theorem expectationVal_unitaryEquiv {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℂ) (U : unitaryGroup ι ℂ) (ψ : EuclideanSpace ℂ ι) :
    expectationVal M (unitaryEquiv U ψ) =
      expectationVal ((U : Matrix ι ι ℂ)ᴴ * M * (U : Matrix ι ι ℂ)) ψ := by
  rw [expectationVal_eq_sum, expectationVal_eq_sum]
  simp only [unitaryEquiv_apply, Matrix.mulVec, dotProduct, star_sum, star_mul',
    Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.sum_mul, Finset.mul_sum]
  let f : ι → ι → ι → ι → ℂ := fun a b i j ↦
    star (ψ.ofLp a) * star ((U : Matrix ι ι ℂ) i a) * M i j * (U : Matrix ι ι ℂ) j b * ψ.ofLp b
  have hlhs : (∑ i : ι, ∑ j : ι, ∑ b : ι, ∑ a : ι,
      star ((U : Matrix ι ι ℂ) i a) * star (ψ.ofLp a) * M i j *
        ((U : Matrix ι ι ℂ) j b * ψ.ofLp b)) =
      ∑ a : ι, ∑ b : ι, ∑ i : ι, ∑ j : ι, f a b i j := by
    calc
      (∑ i : ι, ∑ j : ι, ∑ b : ι, ∑ a : ι,
          star ((U : Matrix ι ι ℂ) i a) * star (ψ.ofLp a) * M i j *
            ((U : Matrix ι ι ℂ) j b * ψ.ofLp b))
          = ∑ i : ι, ∑ j : ι, ∑ a : ι, ∑ b : ι, f a b i j := by
            refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
            simp only [f]; ring
      _ = ∑ i : ι, ∑ a : ι, ∑ j : ι, ∑ b : ι, f a b i j := by
            refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
      _ = ∑ a : ι, ∑ i : ι, ∑ j : ι, ∑ b : ι, f a b i j := Finset.sum_comm
      _ = ∑ a : ι, ∑ i : ι, ∑ b : ι, ∑ j : ι, f a b i j := by
            refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
      _ = ∑ a : ι, ∑ b : ι, ∑ i : ι, ∑ j : ι, f a b i j := by
            refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_comm
  rw [hlhs]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [f]
  ring

/-- The expectation value of a Hermitian observable is real (zero imaginary part). -/
theorem expectationVal_im_eq_zero_of_isHermitian {ι : Type*} [Fintype ι] {M : Matrix ι ι ℂ}
    (hM : M.IsHermitian) (ψ : EuclideanSpace ℂ ι) :
    (expectationVal M ψ).im = 0 := by
  have hconj : star (expectationVal M ψ) = expectationVal M ψ := by
    rw [expectationVal_eq_sum, star_sum]
    conv_lhs =>
      arg 2; ext i
      rw [star_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    have hij : star (M i j) = M j i := by
      have := congrFun (congrFun hM j) i
      simpa [Matrix.conjTranspose_apply] using this
    simp only [star_mul', star_star, hij]
    ring
  have hre : (star (expectationVal M ψ)).im = (expectationVal M ψ).im :=
    congrArg Complex.im hconj
  simp only [Complex.star_def, Complex.conj_im] at hre
  linarith

/-! ### Single-wire Pauli observables on `n` qubits -/

/-- Single-bit indicator vector selecting wire `i : Fin n`. -/
def wireMask {n : ℕ} (i : Fin n) : Fin n → Bool :=
  fun j ↦ decide (j = i)

/-- Evaluation of `wireMask i` on `j`. -/
@[simp]
theorem wireMask_apply {n : ℕ} (i j : Fin n) : wireMask i j = decide (j = i) := by
  rfl

/-- Dot product with `wireMask i` extracts bit `i`. -/
@[simp]
theorem wireMask_dotProduct {n : ℕ} (i : Fin n) (x : Fin n → Bool) :
    wireMask i ⬝ᵥ x = x i := by
  rw [dotProduct, Finset.sum_eq_single i]
  · simp only [wireMask_apply, decide_true]
    cases x i <;> rfl
  · intro j _ hj
    simp only [wireMask_apply, decide_eq_false_iff_not.mpr hj]
    cases x j <;> rfl
  · intro h; exact absurd (Finset.mem_univ i) h

/-- Pauli-`X` operator acting on wire `i` of an `n`-qubit register (`main.tex:109`). -/
def wirePauliX (n : ℕ) (i : Fin n) : Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  pauliXPow (wireMask i)

/-- Pauli-`Z` operator acting on wire `i` of an `n`-qubit register (`main.tex:109, 114, 278`). -/
noncomputable def wirePauliZ (n : ℕ) (i : Fin n) : Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  pauliZPow (wireMask i)

/-- Matrix entries of `wirePauliX n i`. -/
theorem wirePauliX_apply (n : ℕ) (i : Fin n) (y x : Fin n → Bool) :
    wirePauliX n i y x = if x = y + wireMask i then 1 else 0 :=
  pauliXPow_apply (wireMask i) y x

/-- Matrix entries of `wirePauliZ n i`. -/
theorem wirePauliZ_apply (n : ℕ) (i : Fin n) (y x : Fin n → Bool) :
    wirePauliZ n i y x = if y = x then (if x i then -1 else 1) else 0 := by
  rw [wirePauliZ, pauliZPow_apply, wireMask_dotProduct]
  cases h : x i <;> simp [signVal_false, signVal_true]

/-- `wirePauliX n i` is Hermitian. -/
theorem wirePauliX_isHermitian (n : ℕ) (i : Fin n) : (wirePauliX n i).IsHermitian :=
  pauliXPow_isHermitian (wireMask i)

/-- `wirePauliZ n i` is Hermitian. -/
theorem wirePauliZ_isHermitian (n : ℕ) (i : Fin n) : (wirePauliZ n i).IsHermitian :=
  pauliZPow_isHermitian (wireMask i)

/-- `wirePauliX n i` is involutive. -/
@[simp]
theorem wirePauliX_mul_self (n : ℕ) (i : Fin n) : wirePauliX n i * wirePauliX n i = 1 :=
  pauliXPow_mul_self (wireMask i)

/-- `wirePauliZ n i` is involutive. -/
@[simp]
theorem wirePauliZ_mul_self (n : ℕ) (i : Fin n) : wirePauliZ n i * wirePauliZ n i = 1 :=
  pauliZPow_mul_self (wireMask i)

/-- `wirePauliX n i` is unitary. -/
theorem wirePauliX_mem_unitaryGroup (n : ℕ) (i : Fin n) :
    wirePauliX n i ∈ unitaryGroup (Fin n → Bool) ℂ :=
  pauliXPow_mem_unitaryGroup (wireMask i)

/-- `wirePauliZ n i` is unitary. -/
theorem wirePauliZ_mem_unitaryGroup (n : ℕ) (i : Fin n) :
    wirePauliZ n i ∈ unitaryGroup (Fin n → Bool) ℂ :=
  pauliZPow_mem_unitaryGroup (wireMask i)

/-- `wirePauliZ n i` has zero trace on any `n`-qubit register (`i : Fin n`). -/
@[simp]
theorem trace_wirePauliZ (n : ℕ) (i : Fin n) : (wirePauliZ n i).trace = 0 := by
  rw [Matrix.trace]
  simp only [Matrix.diag_apply, wirePauliZ_apply, ite_true]
  let flip : (Fin n → Bool) ≃ (Fin n → Bool) :=
    { toFun := fun x ↦ Function.update x i (!x i)
      invFun := fun x ↦ Function.update x i (!x i)
      left_inv := fun x ↦ by
        ext j
        by_cases hj : j = i
        · subst hj; simp
        · simp [hj]
      right_inv := fun x ↦ by
        ext j
        by_cases hj : j = i
        · subst hj; simp
        · simp [hj] }
  have hsum : (∑ x : Fin n → Bool, (if x i then (-1 : ℂ) else 1)) =
      ∑ x : Fin n → Bool, (if (flip x) i then (-1 : ℂ) else 1) :=
    (Fintype.sum_equiv flip _ _ (fun _ ↦ rfl)).symm
  have hneg : ∀ x : Fin n → Bool,
      (if (flip x) i then (-1 : ℂ) else 1) = -(if x i then (-1 : ℂ) else 1) := by
    intro x
    simp only [flip, Equiv.coe_fn_mk, Function.update_self]
    cases x i <;> simp
  simp_rw [hneg, Finset.sum_neg_distrib] at hsum
  have h2 : (2 : ℂ) * (∑ x : Fin n → Bool, (if x i then (-1 : ℂ) else 1)) = 0 := by
    linear_combination hsum
  exact (mul_eq_zero.mp h2).resolve_left two_ne_zero

/-- Pauli-`Z` expectation on a computational basis state `|x⟩` is `(-1)^{x_i}`. -/
theorem expectationVal_wirePauliZ_ket (n : ℕ) (i : Fin n) (x : Fin n → Bool) :
    expectationVal (wirePauliZ n i) (ket x) = if x i then -1 else 1 := by
  rw [expectationVal_ket, wirePauliZ_apply, ite_eq_left rfl]

/-- Pauli-`X` expectation on a computational basis state `|x⟩` is `0`. -/
theorem expectationVal_wirePauliX_ket (n : ℕ) (i : Fin n) (x : Fin n → Bool) :
    expectationVal (wirePauliX n i) (ket x) = 0 := by
  rw [expectationVal_ket, wirePauliX_apply]
  have hne : x ≠ x + wireMask i := by
    intro h
    have hi := congrFun h i
    simp [Pi.add_apply, wireMask] at hi
  exact ite_eq_right hne

/-! ### Quantum Neural Network (QNN) model (Section II-A, `main.tex:104-116`) -/

/-- A Quantum Neural Network on `n` qubits (`main.tex:105-116`), consisting of:
1. an encoder unitary `𝔼(x)`,
2. a parameterized Variational Quantum Circuit (VQC) unitary `𝕌(θ)`, and
3. a Hermitian measurement observable `M` (for example Pauli-`Z` on the first qubit). -/
@[ext]
structure QNN (n : ℕ) (Data Param : Type*) where
  /-- Classical-to-quantum data encoder unitary `𝔼(x)`. -/
  encoder : Data → unitaryGroup (Fin n → Bool) ℂ
  /-- Parameterized Variational Quantum Circuit unitary `𝕌(θ)`. -/
  vqc : Param → unitaryGroup (Fin n → Bool) ℂ
  /-- Measurement observable `M` (typically Pauli-`Z` on wire `0`). -/
  observable : Matrix (Fin n → Bool) (Fin n → Bool) ℂ
  /-- The measurement observable is Hermitian so expectation values are real. -/
  observable_isHermitian : observable.IsHermitian

namespace QNN

variable {n : ℕ} {Data Param : Type*}

/-- Encoded quantum state `|ψ_enc(x)⟩ = 𝔼(x)|0^{⊗ n}⟩` (`main.tex:205`). -/
noncomputable def encodedState (q : QNN n Data Param) (x : Data) : Qubits n :=
  unitaryEquiv (q.encoder x) (groundState n)

/-- Processed QNN state `|ψ(x, θ)⟩ = 𝕌(θ) 𝔼(x) |0^{⊗ n}⟩` (`main.tex:114`). -/
noncomputable def state (q : QNN n Data Param) (x : Data) (θ : Param) : Qubits n :=
  unitaryEquiv (q.vqc θ) (q.encodedState x)

/-- Classical measurement output `m(x, θ) = ⟨ψ(x, θ) | M | ψ(x, θ)⟩` (`main.tex:114-116`). -/
noncomputable def output (q : QNN n Data Param) (x : Data) (θ : Param) : ℂ :=
  expectationVal q.observable (q.state x θ)

/-- Action of the encoder on the ground state. -/
theorem encodedState_eq_unitaryEquiv (q : QNN n Data Param) (x : Data) :
    q.encodedState x = unitaryEquiv (q.encoder x) (groundState n) := by
  rfl

/-- Action of the VQC on the encoded state. -/
theorem state_eq_unitaryEquiv (q : QNN n Data Param) (x : Data) (θ : Param) :
    q.state x θ = unitaryEquiv (q.vqc θ) (q.encodedState x) := by
  rfl

/-- Expectation-value formula for the QNN output (`main.tex:114`). -/
theorem output_eq_expectationVal (q : QNN n Data Param) (x : Data) (θ : Param) :
    q.output x θ = expectationVal q.observable (q.state x θ) := by
  rfl

/-- QNN state with a unitary Trojan `T` inserted between encoder and VQC (`main.tex:205, 209`). -/
noncomputable def stateWithTrojan (q : QNN n Data Param)
    (T : unitaryGroup (Fin n → Bool) ℂ) (x : Data) (θ : Param) : Qubits n :=
  unitaryEquiv (q.vqc θ) (unitaryEquiv T (q.encodedState x))

/-- QNN output under a unitary Trojan `T` inserted between encoder and VQC. -/
noncomputable def outputWithTrojan (q : QNN n Data Param)
    (T : unitaryGroup (Fin n → Bool) ℂ) (x : Data) (θ : Param) : ℂ :=
  expectationVal q.observable (q.stateWithTrojan T x θ)

/-- The encoded state has unit norm. -/
@[simp]
theorem norm_encodedState (q : QNN n Data Param) (x : Data) : ‖q.encodedState x‖ = 1 := by
  simp [encodedState]

/-- The final QNN state has unit norm. -/
@[simp]
theorem norm_state (q : QNN n Data Param) (x : Data) (θ : Param) : ‖q.state x θ‖ = 1 := by
  simp [state]

/-- The Trojan-perturbed QNN state remains normalized. -/
@[simp]
theorem norm_stateWithTrojan (q : QNN n Data Param) (T : unitaryGroup (Fin n → Bool) ℂ)
    (x : Data) (θ : Param) : ‖q.stateWithTrojan T x θ‖ = 1 := by
  simp [stateWithTrojan]

/-- Inserting the identity Trojan `1` leaves the QNN state invariant. -/
@[simp]
theorem stateWithTrojan_one (q : QNN n Data Param) (x : Data) (θ : Param) :
    q.stateWithTrojan 1 x θ = q.state x θ := by
  simp [stateWithTrojan, state, unitaryEquiv_one]

/-- Inserting the identity Trojan `1` leaves the QNN output invariant. -/
@[simp]
theorem outputWithTrojan_one (q : QNN n Data Param) (x : Data) (θ : Param) :
    q.outputWithTrojan 1 x θ = q.output x θ := by
  simp [outputWithTrojan, output]

/-- The QNN output is real (zero imaginary part). -/
theorem output_im_eq_zero (q : QNN n Data Param) (x : Data) (θ : Param) :
    (q.output x θ).im = 0 :=
  expectationVal_im_eq_zero_of_isHermitian q.observable_isHermitian (q.state x θ)

/-- Density-matrix form of the QNN output. -/
theorem output_eq_densityExpectation (q : QNN n Data Param) (x : Data) (θ : Param) :
    q.output x θ = densityExpectation q.observable (pureState (q.state x θ)) :=
  (densityExpectation_pureState q.observable (q.state x θ)).symm

end QNN

/-! ### Circuit adjoint `C†` (`main.tex:144`) -/

/-- Adjoint (inverse) of a placed gate: replaces `g.gate` by `g.gate⁻¹` on the same wires. -/
noncomputable def placedGateDagger {n : ℕ} (g : PlacedGate n) : PlacedGate n :=
  ⟨g.arity, g.gate⁻¹, g.wires⟩

/-- The matrix of `placedGateDagger g` is the inverse of `g.matrix`. -/
@[simp]
theorem placedGateDagger_matrix {n : ℕ} (g : PlacedGate n) :
    (placedGateDagger g).matrix = g.matrix⁻¹ := by
  rw [placedGateDagger, PlacedGate.matrix, PlacedGate.matrix, map_inv]

/-- Adjoint (reverse-inverse) of a quantum circuit `C : Circuit n`, implementing `C†`. -/
noncomputable def circuitDagger {n : ℕ} (C : Circuit n) : Circuit n :=
  (C.map placedGateDagger).reverse

/-- Adjoint of the empty circuit is empty. -/
@[simp]
theorem circuitDagger_nil {n : ℕ} : circuitDagger ([] : Circuit n) = [] := by
  rfl

/-- Adjoint reverses concatenation order: `(C ++ D)† = D† ++ C†`. -/
theorem circuitDagger_append {n : ℕ} (C D : Circuit n) :
    circuitDagger (C ++ D) = circuitDagger D ++ circuitDagger C := by
  simp [circuitDagger]

/-- The unitary matrix of `circuitDagger C` is `C.matrix⁻¹` (`U†`). -/
@[simp]
theorem circuitDagger_matrix {n : ℕ} (C : Circuit n) :
    (circuitDagger C).matrix = C.matrix⁻¹ := by
  induction C with
  | nil => simp
  | cons g rest ih =>
    rw [circuitDagger, List.map_cons, List.reverse_cons, Circuit.matrix_append,
      Circuit.matrix_cons, Circuit.matrix_nil, one_mul, placedGateDagger_matrix,
      show (rest.map placedGateDagger).reverse = circuitDagger rest from rfl, ih,
      Circuit.matrix_cons, _root_.mul_inv_rev]

/-- Appending `circuitDagger C` after `C` has matrix `1` (`U† U = I`, `main.tex:144`). -/
theorem circuit_append_dagger_matrix {n : ℕ} (C : Circuit n) :
    (C ++ circuitDagger C).matrix = 1 := by
  rw [Circuit.matrix_append, circuitDagger_matrix, inv_mul_cancel]

/-- Evaluating `C ++ circuitDagger C` leaves every `n`-qubit state invariant (`main.tex:144`). -/
@[simp]
theorem circuit_append_dagger_eval {n : ℕ} (C : Circuit n) (ψ : Qubits n) :
    (C ++ circuitDagger C).eval ψ = ψ := by
  rw [Circuit.eval, circuit_append_dagger_matrix, unitaryEquiv_one]

/-! ### Unitary gate primitives for Fig. 3(b) and Section V-A (`main.tex:171, 278`) -/

/-- Two-qubit SWAP gate (`|a, b⟩ ↦ |b, a⟩`, `main.tex:171`). -/
noncomputable def swapGate : Gate 2 :=
  Gate.ofInvolutive (fun x i ↦ x (if i = 0 then 1 else 0)) (by
    intro x; ext i; fin_cases i <;> rfl)

/-- Matrix entries of `swapGate`. -/
theorem swapGate_apply (y x : Fin 2 → Bool) :
    (swapGate : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ) y x =
      if y = (fun i ↦ x (if i = 0 then 1 else 0)) then 1 else 0 :=
  Gate.ofPerm_apply _ y x

/-- `swapGate` is involutive (`SWAP * SWAP = I`). -/
@[simp]
theorem swapGate_mul_self : swapGate * swapGate = 1 := by
  apply Subtype.ext
  ext y x
  simp only [Submonoid.coe_mul, Submonoid.coe_one, Matrix.mul_apply, Matrix.one_apply,
    swapGate_apply]
  let f : (Fin 2 → Bool) → (Fin 2 → Bool) := fun z i ↦ z (if i = 0 then 1 else 0)
  have hf : Function.Involutive f := fun z ↦ by ext i; fin_cases i <;> rfl
  rw [Finset.sum_eq_single (f y)]
  · have hfy : y = f (f y) := (hf y).symm
    by_cases h : y = x
    · subst h; simp only [ite_true]; rw [ite_eq_left hfy, ite_eq_left rfl, mul_one]
    · have h' : f y ≠ f x := fun heq ↦ h (hf.injective heq)
      simp only [h, ite_false]
      rw [ite_eq_left hfy, ite_eq_right h', mul_zero]
  · intro z _ hz
    have : y ≠ f z := fun heq ↦ hz (by rw [heq, hf z])
    rw [ite_eq_right this, zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Single-qubit `R_Z(θ) = diag(e^{-iθ/2}, e^{iθ/2})` rotation gate (`main.tex:278`). -/
noncomputable def rzGate (θ : ℝ) : Gate 1 :=
  ⟨Matrix.diagonal (fun x : Fin 1 → Bool ↦
      if x 0 then Complex.exp (Complex.I * ((θ / 2 : ℝ) : ℂ))
      else Complex.exp (-(Complex.I * ((θ / 2 : ℝ) : ℂ)))), by
    rw [Matrix.mem_unitaryGroup_iff]
    ext y x
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [Matrix.star_apply, Matrix.diagonal_apply]
    rw [Finset.sum_eq_single x]
    · by_cases hyx : y = x
      · subst hyx
        simp only [ite_true]
        set t : ℂ := ((θ / 2 : ℝ) : ℂ)
        have ht : starRingEnd ℂ t = t := Complex.conj_ofReal _
        cases hy : y 0
        · simp only [Bool.false_eq_true, ite_false]
          rw [Complex.star_def, ← Complex.exp_conj]
          simp [ht, ← Complex.exp_add]
        · simp only [ite_true]
          rw [Complex.star_def, ← Complex.exp_conj]
          simp [ht, ← Complex.exp_add]
      · simp [hyx]
    · intro z _ hz
      rw [ite_eq_right hz.symm, star_zero, mul_zero]
    · intro h; exact absurd (Finset.mem_univ x) h⟩

/-- Matrix entries of `rzGate θ`. -/
theorem rzGate_apply (θ : ℝ) (y x : Fin 1 → Bool) :
    (rzGate θ : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) y x =
      if y = x then
        if x 0 then Complex.exp (Complex.I * ((θ / 2 : ℝ) : ℂ))
        else Complex.exp (-(Complex.I * ((θ / 2 : ℝ) : ℂ)))
      else 0 := by
  change Matrix.diagonal _ y x = _
  rw [Matrix.diagonal_apply]
  by_cases h : y = x
  · subst h; simp
  · simp [h]

/-- Controlled-`R_Z(θ)` two-qubit gate built via `Cslib.Quantum.Gate.controlled`
(`main.tex:278`). -/
noncomputable def crzGate (θ : ℝ) : Gate 2 :=
  Gate.controlled (rzGate θ)

/-- Matrix entries of `crzGate θ`: acts as identity when control wire `0` is `false`,
and applies `R_Z(θ)` to target wire `1` when control wire `0` is `true`. -/
theorem crzGate_apply (θ : ℝ) (y x : Fin 2 → Bool) :
    (crzGate θ : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ) y x =
      if y = x then
        if x 0 then
          if x 1 then Complex.exp (Complex.I * ((θ / 2 : ℝ) : ℂ))
          else Complex.exp (-(Complex.I * ((θ / 2 : ℝ) : ℂ)))
        else 1
      else 0 := by
  rw [crzGate, Gate.controlled_apply, rzGate_apply]
  by_cases hyx : y = x
  · subst hyx
    cases hx0 : y 0 <;> simp
  · simp only [hyx, ite_false]
    by_cases h0 : y 0 = x 0
    · simp only [h0, ite_true]
      have h1 : y 1 ≠ x 1 := by
        intro h1
        apply hyx
        ext i; fin_cases i <;> assumption
      have hfun : (fun _ : Fin 1 ↦ y 1) ≠ (fun _ : Fin 1 ↦ x 1) :=
        fun h ↦ h1 (congrFun h 0)
      cases hx0 : x 0 <;> simp [h1, hfun]
    · simp [h0]

/-- Helper constructing the unitary rotation `cos(θ/2) I - i sin(θ/2) P` from any Hermitian
involutive matrix `P` (`Pᴴ = P`, `P² = 1`). -/
private noncomputable def involutionRot {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : Matrix ι ι ℂ) (hH : P.IsHermitian) (hP2 : P * P = 1) (θ : ℝ) :
    unitaryGroup ι ℂ :=
  ⟨((Real.cos (θ / 2) : ℝ) : ℂ) • (1 : Matrix ι ι ℂ) +
      (-Complex.I * ((Real.sin (θ / 2) : ℝ) : ℂ)) • P, by
    rw [Matrix.mem_unitaryGroup_iff]
    set c : ℂ := ((Real.cos (θ / 2) : ℝ) : ℂ)
    set s : ℂ := ((Real.sin (θ / 2) : ℝ) : ℂ)
    have hc : star c = c := Complex.conj_ofReal _
    have hs : star s = s := Complex.conj_ofReal _
    have hPstar : star P = P := hH
    have h1 : star (c • (1 : Matrix ι ι ℂ) + (-Complex.I * s) • P) =
        c • (1 : Matrix ι ι ℂ) + (Complex.I * s) • P := by
      rw [star_add, star_smul, star_smul, star_one, hPstar, hc, star_mul', hs, star_neg]
      simp
    rw [h1]
    have htrig : c * c + s * s = 1 := by
      have h := Real.cos_sq_add_sin_sq (θ / 2)
      have h' : ((Real.cos (θ / 2) ^ 2 + Real.sin (θ / 2) ^ 2 : ℝ) : ℂ) = 1 := by
        exact_mod_cast h
      simpa [c, s, sq] using h'
    calc
      (c • (1 : Matrix ι ι ℂ) + (-Complex.I * s) • P) *
          (c • (1 : Matrix ι ι ℂ) + (Complex.I * s) • P)
          = (c * c) • (1 : Matrix ι ι ℂ) +
              ((c * (Complex.I * s) + (-Complex.I * s) * c) • P +
                ((-Complex.I * s) * (Complex.I * s)) • (P * P)) := by
            rw [add_mul, mul_add, mul_add]
            simp only [Matrix.smul_mul, Matrix.mul_smul, one_mul, mul_one, smul_smul, add_smul,
              add_assoc]
            ext i j
            simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
            ring
      _ = (c * c + s * s) • (1 : Matrix ι ι ℂ) := by
            rw [hP2]
            have hmid : c * (Complex.I * s) + (-Complex.I * s) * c = 0 := by ring
            have hlast : (-Complex.I * s) * (Complex.I * s) = s * s := by
              calc
                (-Complex.I * s) * (Complex.I * s) = -(Complex.I * Complex.I) * (s * s) := by ring
                _ = -(-1) * (s * s) := by rw [Complex.I_mul_I]
                _ = s * s := by ring
            rw [hmid, hlast, zero_smul, zero_add, ← add_smul]
      _ = 1 := by rw [htrig, one_smul]⟩

/-- Two-qubit Ising `XX(θ) = exp(-i (θ/2) X⊗X)` coupling gate (`main.tex:171`). -/
noncomputable def isingXXGate (θ : ℝ) : Gate 2 :=
  involutionRot (pauliXPow (fun _ : Fin 2 ↦ true))
    (pauliXPow_isHermitian _) (pauliXPow_mul_self _) θ

/-- Two-qubit Ising `ZZ(θ) = exp(-i (θ/2) Z⊗Z)` coupling gate (`main.tex:171`). -/
noncomputable def isingZZGate (θ : ℝ) : Gate 2 :=
  involutionRot (pauliZPow (fun _ : Fin 2 ↦ true))
    (pauliZPow_isHermitian _) (pauliZPow_mul_self _) θ

/-- Two-qubit `Y ⊗ Y` matrix on `Fin 2 → Bool`, constructed as `- (X⊗X)(Z⊗Z)`. -/
private noncomputable def pauliYYTwo : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ :=
  -(pauliXPow (fun _ : Fin 2 ↦ true) * pauliZPow (fun _ : Fin 2 ↦ true))

private theorem pauliYYTwo_isHermitian : pauliYYTwo.IsHermitian := by
  have hcomm : pauliZPow (fun _ : Fin 2 ↦ true) * pauliXPow (fun _ : Fin 2 ↦ true) =
      pauliXPow (fun _ : Fin 2 ↦ true) * pauliZPow (fun _ : Fin 2 ↦ true) := by
    rw [pauliZPow_mul_pauliXPow]
    have hdot : (fun _ : Fin 2 ↦ true) ⬝ᵥ (fun _ : Fin 2 ↦ true) = false := by
      decide
    rw [hdot, signVal_false, Complex.ofReal_one, one_smul]
  rw [Matrix.IsHermitian, pauliYYTwo, Matrix.conjTranspose_neg, Matrix.conjTranspose_mul,
    (pauliZPow_isHermitian _).eq, (pauliXPow_isHermitian _).eq, hcomm]

private theorem pauliYYTwo_mul_self : pauliYYTwo * pauliYYTwo = 1 := by
  have hcomm : pauliZPow (fun _ : Fin 2 ↦ true) * pauliXPow (fun _ : Fin 2 ↦ true) =
      pauliXPow (fun _ : Fin 2 ↦ true) * pauliZPow (fun _ : Fin 2 ↦ true) := by
    rw [pauliZPow_mul_pauliXPow]
    have hdot : (fun _ : Fin 2 ↦ true) ⬝ᵥ (fun _ : Fin 2 ↦ true) = false := by
      decide
    rw [hdot, signVal_false, Complex.ofReal_one, one_smul]
  calc
    pauliYYTwo * pauliYYTwo
        = pauliXPow (fun _ : Fin 2 ↦ true) *
            (pauliZPow (fun _ : Fin 2 ↦ true) * pauliXPow (fun _ : Fin 2 ↦ true)) *
            pauliZPow (fun _ : Fin 2 ↦ true) := by
          simp only [pauliYYTwo, neg_mul, mul_neg, neg_neg, Matrix.mul_assoc]
    _ = (pauliXPow (fun _ : Fin 2 ↦ true) * pauliXPow (fun _ : Fin 2 ↦ true)) *
          (pauliZPow (fun _ : Fin 2 ↦ true) * pauliZPow (fun _ : Fin 2 ↦ true)) := by
          rw [hcomm]; simp only [Matrix.mul_assoc]
    _ = 1 := by rw [pauliXPow_mul_self, pauliZPow_mul_self, one_mul]

/-- Two-qubit Ising `YY(θ) = exp(-i (θ/2) Y⊗Y)` coupling gate (`main.tex:171`). -/
noncomputable def isingYYGate (θ : ℝ) : Gate 2 :=
  involutionRot pauliYYTwo pauliYYTwo_isHermitian pauliYYTwo_mul_self θ

/-- Explicit expansion of `isingXXGate θ` as `cos(θ/2) I - i sin(θ/2) (X⊗X)`. -/
theorem isingXXGate_coe (θ : ℝ) :
    (isingXXGate θ : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ) =
      ((Real.cos (θ / 2) : ℝ) : ℂ) • (1 : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ) +
        (-Complex.I * ((Real.sin (θ / 2) : ℝ) : ℂ)) • pauliXPow (fun _ : Fin 2 ↦ true) := by
  rfl

/-- Explicit expansion of `isingZZGate θ` as `cos(θ/2) I - i sin(θ/2) (Z⊗Z)`. -/
theorem isingZZGate_coe (θ : ℝ) :
    (isingZZGate θ : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ) =
      ((Real.cos (θ / 2) : ℝ) : ℂ) • (1 : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ) +
        (-Complex.I * ((Real.sin (θ / 2) : ℝ) : ℂ)) • pauliZPow (fun _ : Fin 2 ↦ true) := by
  rfl

/-- Explicit expansion of `isingYYGate θ` as `cos(θ/2) I + i sin(θ/2) (X⊗X)(Z⊗Z)`. -/
theorem isingYYGate_coe (θ : ℝ) :
    (isingYYGate θ : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ) =
      ((Real.cos (θ / 2) : ℝ) : ℂ) • (1 : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ) +
        (Complex.I * ((Real.sin (θ / 2) : ℝ) : ℂ)) •
          (pauliXPow (fun _ : Fin 2 ↦ true) * pauliZPow (fun _ : Fin 2 ↦ true)) := by
  change ((Real.cos (θ / 2) : ℝ) : ℂ) • (1 : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ) +
      (-Complex.I * ((Real.sin (θ / 2) : ℝ) : ℂ)) •
        (-(pauliXPow (fun _ : Fin 2 ↦ true) * pauliZPow (fun _ : Fin 2 ↦ true))) = _
  simp [smul_neg, neg_mul]

/-- Setting angle `θ = 0` yields the identity gate for `isingXXGate`, `isingYYGate`,
`isingZZGate`, and `rzGate`. -/
@[simp]
theorem isingXXGate_zero : isingXXGate 0 = 1 := by
  apply Subtype.ext; simp [isingXXGate_coe]

/-- Setting angle `θ = 0` yields the identity gate for `isingYYGate`. -/
@[simp]
theorem isingYYGate_zero : isingYYGate 0 = 1 := by
  apply Subtype.ext; simp [isingYYGate_coe]

/-- Setting angle `θ = 0` yields the identity gate for `isingZZGate`. -/
@[simp]
theorem isingZZGate_zero : isingZZGate 0 = 1 := by
  apply Subtype.ext; simp [isingZZGate_coe]

/-- Setting angle `θ = 0` yields the identity gate for `rzGate`. -/
@[simp]
theorem rzGate_zero : rzGate 0 = 1 := by
  apply Subtype.ext
  ext y x
  rw [rzGate_apply]
  by_cases h : y = x
  · subst h; simp
  · simp [h]

/-! ### Binary classification confusion matrix (`main.tex:323-331`) -/

/-- Confusion matrix counts `(TP, FP, FN, TN)` for a binary classifier (`main.tex:323-331`). -/
@[ext]
structure ConfusionMatrix where
  /-- True positives (`TP`). -/
  tp : ℕ
  /-- False positives (`FP`). -/
  fp : ℕ
  /-- False negatives (`FN`). -/
  fn : ℕ
  /-- True negatives (`TN`). -/
  tn : ℕ

end Papers.arxiv_2507_08202
