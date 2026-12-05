module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francisco Chicano, Zakaria Abdelmoiz Dahi,
   Gabriel Luque, "The Quantum Approximate Optimization Algorithm Can Require Exponential Time
   to Optimize Linear Functions", arXiv:2505.06404, https://arxiv.org/abs/2505.06404, DOI:
   https://doi.org/10.1145/3712255.3734319. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Data.BitString.Sign
public import CslibFrontier.Foundations.Quantum.PauliTwirl
public import Papers.arxiv_2505_06404.Gates

import CslibFrontier.Foundations.LinearAlgebra.Matrix.UnitaryGroup
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Monoid

/-!
# Multi-Qubit QAOA Ansatz and Linear Ising Factorization

Formalizes the QAOA ansatz (Section 2.3, `main.tex:191-235`) and its exact tensor-product
factorization on linear Ising models (Section 3, `main.tex:250-294`) from Chicano, Dahi, and
Luque (`arXiv:2505.06404`).

An `n`-qubit quantum state lives in `Cslib.Quantum.Qubits n = EuclideanSpace ℂ (Fin n → Bool)`.
The mixer Hamiltonian `H_M = ∑ j, X_j` (`mixerHamiltonian`) and linear Ising problem Hamiltonian
`H_P = ∑ j, a_j Z_j` (`linearIsingHamiltonian`) are built from `Cslib.Quantum.pauliXPow` and
`Cslib.Quantum.pauliZPow`, and the QAOA evolution unitaries `U(H_P, γ_j) = exp(-i γ_j H_P)` and
`U(H_M, β_j) = exp(-i β_j H_M)` are defined genuinely via `NormedSpace.exp`. We then prove that
on a linear Ising model the `n`-qubit QAOA state factorizes into an `n`-fold tensor product of
single-qubit states, yielding Eq. (`eqn:prob_opt`) (`main.tex:291`), along with the geometric
distribution expected sample count, single-layer closed form, continuity, and periodicity.

## Main definitions

* `Papers.arxiv_2505_06404.tensorState`, `Papers.arxiv_2505_06404.tensorOp`: `n`-qubit
  product states and tensor-product operators on `Fin n → Bool`.
* `Papers.arxiv_2505_06404.linearIsingObjective`, `Papers.arxiv_2505_06404.optSpinBit`:
  classical linear Ising objective `H_P(s) = ∑ a_ℓ s_ℓ` and its sign-optimal assignment.
* `Papers.arxiv_2505_06404.mixerHamiltonian`,
  `Papers.arxiv_2505_06404.linearIsingHamiltonian`: quantum Hamiltonians `H_M` and `H_P`.
* `Papers.arxiv_2505_06404.qaoaProblemUnitary`, `Papers.arxiv_2505_06404.qaoaMixerUnitary`,
  `Papers.arxiv_2505_06404.qaoaState`, `Papers.arxiv_2505_06404.qaoaExpectedValue`:
  general QAOA ansatz (Eqs. (4)-(5), `eq:psi`, `eq:ev`).
* `Papers.arxiv_2505_06404.linearQaoaState`, `Papers.arxiv_2505_06404.qaoaOptProb`,
  `Papers.arxiv_2505_06404.singleQubitState`, `Papers.arxiv_2505_06404.singleQubitOptProb`:
  QAOA state and optimal-measurement probability for linear Ising models.

## Main results

* `Papers.arxiv_2505_06404.linearIsingObjective_le_opt`,
  `Papers.arxiv_2505_06404.linearIsingObjective_eq_opt_iff`: global optimality of
  `s_ℓ = sign(a_ℓ)` (Eq. `eqn:solution-linear`).
* `Papers.arxiv_2505_06404.linearQaoaState_eq_tensorState`: factorization of the `n`-qubit QAOA
  state (`main.tex:282`).
* `Papers.arxiv_2505_06404.qaoaOptProb_eq_prod`: product formula for `Pr_opt(a, γ, β)`
  (Eq. `eqn:prob_opt`, `main.tex:291`).
* `Papers.arxiv_2505_06404.singleQubitOptProb_one_eq`: closed-form 1-layer probability
  `(1 + sin(2β) sin(2γα)) / 2`.
* `Papers.arxiv_2505_06404.geometric_expected_samples`: expected sample count `1 / q` of the
  geometric distribution.
-/

public section

namespace Papers.arxiv_2505_06404

open Matrix Finset Cslib.Quantum Cslib.Quantum.Gate Cslib.BitString NormedSpace

/-! ### `n`-qubit product states and tensor-product operators (Section 2.1) -/

/-- The `n`-qubit product state `⨂_i |φ_i⟩` in `Cslib.Quantum.Qubits n`. -/
noncomputable def tensorState {n : ℕ} (φ : Fin n → EuclideanSpace ℂ Bool) : Qubits n :=
  WithLp.toLp 2 fun x => ∏ i : Fin n, (φ i).ofLp (x i)

/-- The `n`-qubit tensor-product operator `⨂_i A_i` acting on `Fin n → Bool`. -/
noncomputable def tensorOp {n : ℕ} (A : Fin n → Matrix Bool Bool ℂ) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  fun y x => ∏ i : Fin n, A i (y i) (x i)

@[simp] theorem tensorState_apply {n : ℕ} (φ : Fin n → EuclideanSpace ℂ Bool) (x : Fin n → Bool) :
    (tensorState φ).ofLp x = ∏ i : Fin n, (φ i).ofLp (x i) := by
  rfl

@[simp] theorem tensorOp_apply {n : ℕ} (A : Fin n → Matrix Bool Bool ℂ) (y x : Fin n → Bool) :
    tensorOp A y x = ∏ i : Fin n, A i (y i) (x i) := by
  rfl

/-- Tensor product of identity matrices is the identity matrix. -/
theorem tensorOp_one (n : ℕ) :
    tensorOp (fun _ : Fin n => (1 : Matrix Bool Bool ℂ)) = 1 := by
  ext y x
  by_cases h : y = x
  · subst h
    simp [tensorOp_apply]
  · simp only [tensorOp_apply, Matrix.one_apply, h, ↓reduceIte]
    obtain ⟨i, hi⟩ := Function.ne_iff.mp h
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

/-- Multiplicativity of tensor-product operators: `(⨂ A_i) (⨂ B_i) = ⨂ (A_i B_i)`
(Section 2.1, `main.tex:108`). -/
theorem tensorOp_mul {n : ℕ} (A B : Fin n → Matrix Bool Bool ℂ) :
    tensorOp A * tensorOp B = tensorOp fun i => A i * B i := by
  ext y x
  simp only [Matrix.mul_apply, tensorOp_apply]
  trans ∑ z : Fin n → Bool, ∏ i : Fin n, (A i (y i) (z i) * B i (z i) (x i))
  · refine Finset.sum_congr rfl fun z _ => ?_
    rw [Finset.prod_mul_distrib]
  · exact (Fintype.prod_sum fun i z => A i (y i) z * B i z (x i)).symm

/-- Action of a tensor-product operator on a product state:
`(⨂ A_i) (⨂ |φ_i⟩) = ⨂ (A_i |φ_i⟩)` (Section 2.1, `main.tex:108`). -/
theorem tensorOp_mulVec_tensorState {n : ℕ} (A : Fin n → Matrix Bool Bool ℂ)
    (φ : Fin n → EuclideanSpace ℂ Bool) :
    tensorOp A *ᵥ (tensorState φ).ofLp =
      (tensorState fun i => WithLp.toLp 2 (A i *ᵥ (φ i).ofLp)).ofLp := by
  ext y
  simp only [Matrix.mulVec, dotProduct, tensorOp_apply, tensorState_apply]
  trans ∑ x : Fin n → Bool, ∏ i : Fin n, (A i (y i) (x i) * (φ i).ofLp (x i))
  · refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.prod_mul_distrib]
  · exact (Fintype.prod_sum fun i b => A i (y i) b * (φ i).ofLp b).symm

/-- Tensor product of `|0⟩` across `n` qubits equals the computational basis state `|0…0⟩`. -/
theorem tensorState_ket_false (n : ℕ) :
    tensorState (fun _ : Fin n => ket false) = ket (fun _ : Fin n => false) := by
  ext x
  by_cases h : x = fun _ => false
  · subst h
    simp [tensorState_apply, ket_apply]
  · simp only [tensorState_apply, ket_apply, h, ↓reduceIte]
    obtain ⟨i, hi⟩ := Function.ne_iff.mp h
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

/-- Conjugate transpose commutes with `tensorOp`. -/
theorem tensorOp_conjTranspose {n : ℕ} (A : Fin n → Matrix Bool Bool ℂ) :
    (tensorOp A)ᴴ = tensorOp fun i => (A i)ᴴ := by
  ext y x
  simp [Matrix.conjTranspose_apply, tensorOp_apply]

/-- Tensor product of diagonal matrices is diagonal. -/
theorem tensorOp_diagonal {n : ℕ} (d : Fin n → Bool → ℂ) :
    tensorOp (fun i => Matrix.diagonal (d i)) =
      Matrix.diagonal fun x => ∏ i : Fin n, d i (x i) := by
  ext y x
  by_cases h : y = x
  · subst h
    simp [tensorOp_apply]
  · simp only [tensorOp_apply, Matrix.diagonal_apply, h, ↓reduceIte]
    obtain ⟨i, hi⟩ := Function.ne_iff.mp h
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

/-! ### Single-site Pauli operators on `n` qubits -/

/-- Pauli `X` acting on qubit `j` of an `n`-qubit register (`X_j`). -/
noncomputable def pauliXAt {n : ℕ} (j : Fin n) : Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  pauliXPow (Pi.single j true)

/-- Pauli `Z` acting on qubit `j` of an `n`-qubit register (`Z_j`). -/
noncomputable def pauliZAt {n : ℕ} (j : Fin n) : Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  pauliZPow (Pi.single j true)

/-- `pauliXAt j` is the tensor product with `X` at site `j` and `I` elsewhere. -/
theorem pauliXAt_eq_tensorOp {n : ℕ} (j : Fin n) :
    pauliXAt j = tensorOp fun i => if i = j then pauliX else 1 := by
  ext y x
  rw [pauliXAt, pauliXPow_apply, tensorOp_apply]
  have hbool_add_true (b : Bool) : b + true = !b := by cases b <;> rfl
  have hbool_add_false (b : Bool) : b + false = b := by cases b <;> rfl
  have hcoord : x = y + Pi.single j true ↔ ∀ i : Fin n, x i = if i = j then !(y i) else y i := by
    constructor
    · intro h i
      have hi := congr_fun h i
      by_cases hij : i = j
      · subst hij
        simpa [Pi.add_apply, Pi.single_eq_same, hbool_add_true] using hi
      · simp only [hij, ↓reduceIte]
        simpa [Pi.add_apply, Pi.single_eq_of_ne hij, hbool_add_false] using hi
    · intro h
      funext i
      have hi := h i
      by_cases hij : i = j
      · subst hij
        simpa [Pi.add_apply, Pi.single_eq_same, hbool_add_true] using hi
      · simp only [hij, ↓reduceIte] at hi
        simpa [Pi.add_apply, Pi.single_eq_of_ne hij, hbool_add_false] using hi
  by_cases h : x = y + Pi.single j true
  · simp only [h, ↓reduceIte]
    refine (Finset.prod_eq_one fun i _ => ?_).symm
    by_cases hij : i = j
    · subst hij
      simp [pauliX_apply]
    · simp [hij, Matrix.one_apply]
  · simp only [h, ↓reduceIte]
    have hnot : ∃ i : Fin n, x i ≠ if i = j then !(y i) else y i := by
      by_contra hall
      push Not at hall
      exact h (hcoord.mpr hall)
    obtain ⟨i, hi⟩ := hnot
    symm
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte] at hi
      have hne : y i ≠ !(x i) := by
        intro heq
        apply hi
        rw [heq, Bool.not_not]
      simp [pauliX_apply, hne]
    · simp only [hij, ↓reduceIte] at hi
      simp [hij, hi.symm]

/-- `pauliZAt j` is diagonal with entries `signVal (x j)`. -/
theorem pauliZAt_eq_diagonal {n : ℕ} (j : Fin n) :
    pauliZAt j = Matrix.diagonal fun x : Fin n → Bool => (signVal (x j) : ℂ) := by
  ext y x
  rw [pauliZAt, pauliZPow_apply, Matrix.diagonal_apply]
  have hdot : (Pi.single j true : Fin n → Bool) ⬝ᵥ x = x j := by
    simp only [dotProduct]
    rw [Finset.sum_eq_single j]
    · simp only [Pi.single_eq_same]
      cases x j <;> rfl
    · intro i _ hij
      simp [Pi.single_eq_of_ne hij]
    · intro h
      exact absurd (Finset.mem_univ j) h
  by_cases h : y = x
  · subst h
    simp [hdot]
  · simp [h]

/-- `pauliZAt j` is the tensor product with `Z` at site `j` and `I` elsewhere. -/
theorem pauliZAt_eq_tensorOp {n : ℕ} (j : Fin n) :
    pauliZAt j = tensorOp fun i => if i = j then pauliZ else 1 := by
  rw [pauliZAt_eq_diagonal]
  have hdiag : (fun i : Fin n => if i = j then pauliZ else 1) =
      fun i : Fin n => Matrix.diagonal fun b : Bool => if i = j then (signVal b : ℂ) else 1 := by
    ext i b c
    by_cases hij : i = j <;> cases b <;> cases c <;>
      simp [hij, pauliZ_apply, signVal]
  rw [hdiag, tensorOp_diagonal]
  congr 1
  ext x
  simp

/-- Single-site `X` operators pairwise commute. -/
theorem pauliXAt_commute {n : ℕ} (j k : Fin n) : Commute (pauliXAt j) (pauliXAt k) := by
  simp [Commute, SemiconjBy, pauliXAt, pauliXPow_mul, add_comm]

/-- Single-site `Z` operators pairwise commute. -/
theorem pauliZAt_commute {n : ℕ} (j k : Fin n) : Commute (pauliZAt j) (pauliZAt k) := by
  simp [Commute, SemiconjBy, pauliZAt, pauliZPow_mul, add_comm]

/-- Conjugating `Z_j` by `H^{⊗ n}` gives `X_j`. -/
theorem hadamardTensor_mul_pauliZAt_mul_hadamardTensor {n : ℕ} (j : Fin n) :
    tensorOp (fun _ : Fin n => hadamardMatrix) * pauliZAt j *
      tensorOp (fun _ : Fin n => hadamardMatrix) = pauliXAt j := by
  rw [pauliZAt_eq_tensorOp, pauliXAt_eq_tensorOp, tensorOp_mul, tensorOp_mul]
  congr 1
  funext i
  by_cases hij : i = j
  · subst hij
    simpa using hadamardMatrix_mul_pauliZ_mul_hadamardMatrix
  · simp [hij, hadamardMatrix_mul_self]

/-! ### Linear Ising model and optimal spin assignment (Section 3, Eqs. (6)-(7)) -/

/-- Classical linear Ising objective `H_P(s) = ∑_ℓ a_ℓ s_ℓ` (`eqn:linear-ising`, `main.tex:257`),
with bitstring `x : Fin n → Bool` encoding spins `s_ℓ = signVal (x ℓ) ∈ {-1, 1}`. -/
def linearIsingObjective {n : ℕ} (a : Fin n → ℝ) (x : Fin n → Bool) : ℝ :=
  ∑ j : Fin n, a j * signVal (x j)

/-- The optimal bit assignment `x_ℓ = decide (a_ℓ < 0)`, encoding `s_ℓ = sign(a_ℓ)`
(`eqn:solution-linear`, `main.tex:262`). -/
noncomputable def optSpinBit {n : ℕ} (a : Fin n → ℝ) : Fin n → Bool :=
  fun j => decide (a j < 0)

/-- At `optSpinBit a`, each term `a_j * signVal (optSpinBit a j)` equals `|a_j|`. -/
theorem mul_signVal_optSpinBit {n : ℕ} (a : Fin n → ℝ) (j : Fin n) :
    a j * signVal (optSpinBit a j) = |a j| := by
  unfold optSpinBit signVal
  by_cases h : a j < 0
  · simp [h, abs_of_neg h]
  · simp [h, abs_of_nonneg (not_lt.mp h)]

/-- `optSpinBit a` maximizes `linearIsingObjective a` over all spin configurations
(`eqn:solution-linear`, `main.tex:262`). -/
theorem linearIsingObjective_le_opt {n : ℕ} (a : Fin n → ℝ) (x : Fin n → Bool) :
    linearIsingObjective a x ≤ linearIsingObjective a (optSpinBit a) := by
  unfold linearIsingObjective
  refine Finset.sum_le_sum fun j _ => ?_
  rw [mul_signVal_optSpinBit]
  cases x j
  · simp [signVal, le_abs_self]
  · simp [signVal, neg_le_abs]

/-- When all coefficients `a_j` are nonzero, `optSpinBit a` is the unique global maximizer of
`linearIsingObjective a` (`eqn:solution-linear`, `main.tex:262`). -/
theorem linearIsingObjective_eq_opt_iff {n : ℕ} {a : Fin n → ℝ} (ha : ∀ j, a j ≠ 0)
    (x : Fin n → Bool) :
    linearIsingObjective a x = linearIsingObjective a (optSpinBit a) ↔ x = optSpinBit a := by
  constructor
  · intro heq
    have hle : ∀ j ∈ (Finset.univ : Finset (Fin n)),
        a j * signVal (x j) ≤ a j * signVal (optSpinBit a j) := fun j _ => by
      rw [mul_signVal_optSpinBit]
      cases x j
      · simp [signVal, le_abs_self]
      · simp [signVal, neg_le_abs]
    have hpt := (Finset.sum_eq_sum_iff_of_le hle).mp heq
    funext j
    have hj := hpt j (Finset.mem_univ j)
    rw [mul_signVal_optSpinBit] at hj
    have hne := ha j
    unfold optSpinBit
    cases hx : x j
    · rw [hx] at hj
      simp only [signVal, Bool.false_eq_true, ↓reduceIte, mul_one] at hj
      have hnonneg : 0 ≤ a j := by
        by_contra hlt
        push Not at hlt
        rw [abs_of_neg hlt] at hj
        linarith
      simp [not_lt.mpr hnonneg]
    · rw [hx] at hj
      simp only [signVal, ↓reduceIte, mul_neg, mul_one] at hj
      have hneg : a j < 0 := by
        by_contra hge
        push Not at hge
        rw [abs_of_nonneg hge] at hj
        exact hne (by linarith)
      simp [hneg]
  · intro h
    rw [h]

/-- When all coefficients `a_j` are positive, the unique optimal computational basis state is
`|0…0⟩` (`fun _ => false`) (`main.tex:285`). -/
theorem optSpinBit_of_pos {n : ℕ} {a : Fin n → ℝ} (ha : ∀ j, 0 < a j) :
    optSpinBit a = fun _ => false := by
  funext j
  unfold optSpinBit
  simp [not_lt.mpr (le_of_lt (ha j))]

/-! ### Quantum QAOA Hamiltonians, unitaries, and state (Section 2.3 & Section 3) -/

/-- The `n`-qubit QAOA mixer Hamiltonian `H_M = ∑_{j=1}^n X_j` (`main.tex:213`). -/
noncomputable def mixerHamiltonian (n : ℕ) : Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  ∑ j : Fin n, pauliXAt j

/-- The `n`-qubit linear Ising problem Hamiltonian `H_P = ∑_{j=1}^n a_j Z_j`
(`main.tex:275`). -/
noncomputable def linearIsingHamiltonian {n : ℕ} (a : Fin n → ℝ) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  ∑ j : Fin n, (a j : ℂ) • pauliZAt j

/-- The mixer Hamiltonian `H_M` is Hermitian. -/
theorem mixerHamiltonian_isHermitian (n : ℕ) : (mixerHamiltonian n).IsHermitian := by
  rw [mixerHamiltonian, Matrix.IsHermitian, Matrix.conjTranspose_sum]
  exact Finset.sum_congr rfl fun j _ => (pauliXPow_isHermitian (Pi.single j true)).eq

/-- The linear Ising Hamiltonian `H_P` is Hermitian. -/
theorem linearIsingHamiltonian_isHermitian {n : ℕ} (a : Fin n → ℝ) :
    (linearIsingHamiltonian a).IsHermitian := by
  rw [linearIsingHamiltonian, Matrix.IsHermitian, Matrix.conjTranspose_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [pauliZAt, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
    (pauliZPow_isHermitian (Pi.single j true)).eq]

/-- `linearIsingHamiltonian a` is diagonal with entries `linearIsingObjective a x`. -/
theorem linearIsingHamiltonian_eq_diagonal {n : ℕ} (a : Fin n → ℝ) :
    linearIsingHamiltonian a = Matrix.diagonal fun x => (linearIsingObjective a x : ℂ) := by
  ext y x
  simp only [linearIsingHamiltonian, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    pauliZAt_eq_diagonal, Matrix.diagonal_apply, linearIsingObjective, Complex.ofReal_sum,
    Complex.ofReal_mul]
  by_cases h : y = x
  · subst h
    simp
  · simp [h]

/-- QAOA problem unitary `U(H_P, γ) = exp(-i γ H_P)` (`main.tex:208`). -/
noncomputable def qaoaProblemUnitary {n : ℕ} (H_P : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)
    (γ : ℝ) : Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  exp ((-Complex.I * (γ : ℂ)) • H_P)

/-- QAOA mixer unitary `U(H_M, β) = exp(-i β H_M)` (`main.tex:209`). -/
noncomputable def qaoaMixerUnitary (n : ℕ) (β : ℝ) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  exp ((-Complex.I * (β : ℂ)) • mixerHamiltonian n)

/-- Ordered `p`-layer QAOA unitary product `∏_{j=p}^1 U(H_M, β_j) U(H_P, γ_j)`
(`eq:psi`, `main.tex:227`), where layer `0` acts first (rightmost) and layer `p - 1` acts last
(leftmost). -/
noncomputable def qaoaLayerProduct {n : ℕ} (H_P : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    {p : ℕ} → (Fin p → ℝ) → (Fin p → ℝ) → Matrix (Fin n → Bool) (Fin n → Bool) ℂ
  | 0, _, _ => 1
  | p + 1, γ, β =>
      qaoaMixerUnitary n (β (Fin.last p)) * qaoaProblemUnitary H_P (γ (Fin.last p)) *
        qaoaLayerProduct H_P (γ ∘ Fin.castSucc) (β ∘ Fin.castSucc)

/-- Initial uniform superposition state `H^{⊗ n} |0…0⟩` (`main.tex:227`). -/
noncomputable def qaoaInitialState (n : ℕ) : Qubits n :=
  WithLp.toLp 2 (tensorOp (fun _ : Fin n => hadamardMatrix) *ᵥ (ket (fun _ : Fin n => false)).ofLp)

/-- `H^{⊗ n} |0…0⟩ = ⨂_{ℓ=1}^n |+⟩` (`main.tex:275`). -/
theorem qaoaInitialState_eq_tensorState (n : ℕ) :
    qaoaInitialState n = tensorState fun _ : Fin n => ketPlus := by
  ext x
  change (tensorOp (fun _ : Fin n => hadamardMatrix) *ᵥ (ket (fun _ : Fin n => false)).ofLp) x = _
  rw [← tensorState_ket_false, tensorOp_mulVec_tensorState]
  simp only [tensorState_apply]
  refine Finset.prod_congr rfl fun i _ => ?_
  exact congr_fun hadamardMatrix_mulVec_ket_false (x i)

/-- The `n`-qubit QAOA state `|ψ(γ, β)⟩` after `p` layers (`eq:psi`, `main.tex:227`). -/
noncomputable def qaoaState {n p : ℕ} (H_P : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)
    (γ β : Fin p → ℝ) : Qubits n :=
  WithLp.toLp 2 (qaoaLayerProduct H_P γ β *ᵥ (qaoaInitialState n).ofLp)

/-- Expected value `E(γ, β) = ⟨ψ(γ, β) | H_P | ψ(γ, β)⟩` (`eq:ev`, `main.tex:233`). -/
noncomputable def qaoaExpectedValue {n p : ℕ} (H_P : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)
    (γ β : Fin p → ℝ) : ℂ :=
  inner ℂ (qaoaState H_P γ β) (WithLp.toLp 2 (H_P *ᵥ (qaoaState H_P γ β).ofLp))

/-- The QAOA state for the linear Ising model with coefficient vector `a`. -/
noncomputable def linearQaoaState {n p : ℕ} (a : Fin n → ℝ) (γ β : Fin p → ℝ) : Qubits n :=
  qaoaState (linearIsingHamiltonian a) γ β

/-- Probability `Pr_opt(a, γ, β) = |⟨0…0 | ψ(γ, β)⟩|²` of measuring the all-zero optimal state
(`eqn:prob_opt`, `main.tex:287`), defined via `Cslib.Quantum.measureProb`. -/
noncomputable def qaoaOptProb {n p : ℕ} (a : Fin n → ℝ) (γ β : Fin p → ℝ) : ℝ :=
  measureProb (linearQaoaState a γ β) {fun _ : Fin n => false}

/-- `Pr_opt(a, γ, β)` equals `|⟨0…0 | ψ(γ, β)⟩|²` (`main.tex:287`). -/
theorem qaoaOptProb_eq_norm_inner_sq {n p : ℕ} (a : Fin n → ℝ) (γ β : Fin p → ℝ) :
    qaoaOptProb a γ β = ‖inner ℂ (ket (fun _ : Fin n => false)) (linearQaoaState a γ β)‖ ^ 2 := by
  have hinner :
      inner ℂ (ket (fun _ : Fin n => false)) (linearQaoaState a γ β) =
        (linearQaoaState a γ β).ofLp (fun _ : Fin n => false) := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
    rw [Finset.sum_eq_single (fun _ : Fin n => false)]
    · simp [ket_apply]
    · intro x _ hx
      simp [ket_apply, hx]
    · intro h
      exact absurd (Finset.mem_univ _) h
  rw [hinner, qaoaOptProb, measureProb, Finset.sum_singleton]

/-! ### Factorization of the linear-Ising QAOA unitaries and state (`main.tex:271-293`) -/

/-- `U(H_P, γ) = ⨂_{ℓ=1}^n RZ(2 γ a_ℓ)` for the linear Ising Hamiltonian (`main.tex:276-277`). -/
theorem qaoaProblemUnitary_linearIsing_eq_tensorOp {n : ℕ} (a : Fin n → ℝ) (γ : ℝ) :
    qaoaProblemUnitary (linearIsingHamiltonian a) γ =
      tensorOp fun j => rzGate (2 * γ * a j) := by
  rw [qaoaProblemUnitary, linearIsingHamiltonian_eq_diagonal]
  have hsmul : ((-Complex.I * (γ : ℂ)) •
      Matrix.diagonal fun x : Fin n → Bool => (linearIsingObjective a x : ℂ)) =
      Matrix.diagonal fun x : Fin n → Bool =>
        (-Complex.I * (γ : ℂ)) * (linearIsingObjective a x : ℂ) := by
    ext y x
    by_cases h : y = x <;> simp [h]
  rw [hsmul, Matrix.exp_diagonal]
  have hrz : (fun j : Fin n => rzGate (2 * γ * a j)) = fun j : Fin n =>
      Matrix.diagonal fun b : Bool =>
        Complex.exp (if b then Complex.I * (((2 * γ * a j) / 2 : ℝ) : ℂ)
          else -(Complex.I * (((2 * γ * a j) / 2 : ℝ) : ℂ))) := by
    funext j
    exact rzGate_eq_diagonal (2 * γ * a j)
  rw [hrz, tensorOp_diagonal]
  congr 1
  ext x
  rw [Pi.exp_def, ← Complex.exp_eq_exp_ℂ]
  simp only [linearIsingObjective, Complex.ofReal_sum, Finset.mul_sum, Complex.exp_sum]
  refine Finset.prod_congr rfl fun j _ => ?_
  cases x j
  · simp only [signVal, Bool.false_eq_true, ↓reduceIte, mul_one]
    congr 1
    push_cast
    ring
  · simp only [signVal, ↓reduceIte, mul_neg, mul_one]
    congr 1
    push_cast
    ring

/-- `U(H_M, β) = ⨂_{ℓ=1}^n RX(2 β)` (`main.tex:276-277`). -/
theorem qaoaMixerUnitary_eq_tensorOp (n : ℕ) (β : ℝ) :
    qaoaMixerUnitary n β = tensorOp fun _ : Fin n => rxGate (2 * β) := by
  have hH_self :
      tensorOp (fun _ : Fin n => hadamardMatrix) *
        tensorOp (fun _ : Fin n => hadamardMatrix) = 1 := by
    rw [tensorOp_mul]
    simpa [hadamardMatrix_mul_self] using tensorOp_one n
  have hH_unit : IsUnit (tensorOp fun _ : Fin n => hadamardMatrix) :=
    isUnit_iff_exists_inv.mpr ⟨_, hH_self⟩
  have hH_inv : (tensorOp fun _ : Fin n => hadamardMatrix)⁻¹ =
      tensorOp fun _ : Fin n => hadamardMatrix :=
    Matrix.inv_eq_right_inv hH_self
  have hconj_H :
      tensorOp (fun _ : Fin n => hadamardMatrix) *
          linearIsingHamiltonian (fun _ : Fin n => (1 : ℝ)) *
          tensorOp (fun _ : Fin n => hadamardMatrix) =
        mixerHamiltonian n := by
    rw [linearIsingHamiltonian, mixerHamiltonian, Matrix.mul_sum, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Complex.ofReal_one, one_smul]
    exact hadamardTensor_mul_pauliZAt_mul_hadamardTensor j
  have hexp := Matrix.exp_conj (tensorOp fun _ : Fin n => hadamardMatrix)
    ((-Complex.I * (β : ℂ)) • linearIsingHamiltonian (fun _ : Fin n => (1 : ℝ))) hH_unit
  rw [hH_inv, Matrix.mul_smul, Matrix.smul_mul, hconj_H] at hexp
  change exp ((-Complex.I * (β : ℂ)) • mixerHamiltonian n) = _
  rw [hexp]
  have hz := qaoaProblemUnitary_linearIsing_eq_tensorOp (fun _ : Fin n => (1 : ℝ)) β
  rw [qaoaProblemUnitary] at hz
  rw [hz, tensorOp_mul, tensorOp_mul]
  congr 1
  funext i
  simpa [mul_one] using hadamardMatrix_mul_rzGate_mul_hadamardMatrix (2 * β)

/-! ### Single-qubit QAOA evolution and product formula (`main.tex:282-293`) -/

/-- Single-qubit `p`-layer QAOA matrix `∏_{j=p}^1 RX(2 β_j) RZ(2 γ_j α)` for coefficient `α`. -/
noncomputable def singleQubitLayerProduct (α : ℝ) :
    {p : ℕ} → (Fin p → ℝ) → (Fin p → ℝ) → Matrix Bool Bool ℂ
  | 0, _, _ => 1
  | p + 1, γ, β =>
      rxGate (2 * β (Fin.last p)) * rzGate (2 * γ (Fin.last p) * α) *
        singleQubitLayerProduct α (γ ∘ Fin.castSucc) (β ∘ Fin.castSucc)

/-- Single-qubit `p`-layer QAOA state `|ψ_1(α, γ, β)⟩ = (∏_{j=p}^1 RX(2 β_j) RZ(2 γ_j α)) |+⟩`. -/
noncomputable def singleQubitState (α : ℝ) {p : ℕ} (γ β : Fin p → ℝ) : EuclideanSpace ℂ Bool :=
  WithLp.toLp 2 (singleQubitLayerProduct α γ β *ᵥ ketPlus.ofLp)

/-- Single-qubit optimal-measurement probability `|⟨0 | ψ_1(α, γ, β)⟩|²`. -/
noncomputable def singleQubitOptProb (α : ℝ) {p : ℕ} (γ β : Fin p → ℝ) : ℝ :=
  ‖inner ℂ (ket false) (singleQubitState α γ β)‖ ^ 2

/-- `singleQubitLayerProduct` is unitary. -/
theorem singleQubitLayerProduct_mem_unitaryGroup (α : ℝ) :
    ∀ {p : ℕ} (γ β : Fin p → ℝ), singleQubitLayerProduct α γ β ∈ Matrix.unitaryGroup Bool ℂ
  | 0, _, _ => one_mem _
  | _ + 1, γ, β =>
      mul_mem
        (mul_mem (rxGate_mem_unitaryGroup _) (rzGate_mem_unitaryGroup _))
        (singleQubitLayerProduct_mem_unitaryGroup α (γ ∘ Fin.castSucc) (β ∘ Fin.castSucc))

/-- For `p = 0`, `singleQubitState α γ β = |+⟩`. -/
theorem singleQubitState_zero (α : ℝ) (γ β : Fin 0 → ℝ) :
    singleQubitState α γ β = ketPlus := by
  ext b
  simp [singleQubitState, singleQubitLayerProduct]

/-- Inductive step for `singleQubitState` at depth `p + 1`. -/
theorem singleQubitState_succ (α : ℝ) {p : ℕ} (γ β : Fin (p + 1) → ℝ) :
    singleQubitState α γ β =
      WithLp.toLp 2 ((rxGate (2 * β (Fin.last p)) * rzGate (2 * γ (Fin.last p) * α)) *ᵥ
        (singleQubitState α (γ ∘ Fin.castSucc) (β ∘ Fin.castSucc)).ofLp) := by
  ext b
  simp [singleQubitState, singleQubitLayerProduct, Matrix.mulVec_mulVec]

/-- Explicit 1-layer formula for `singleQubitState`. -/
theorem singleQubitState_one (α : ℝ) (γ β : Fin 1 → ℝ) :
    singleQubitState α γ β =
      WithLp.toLp 2 ((rxGate (2 * β 0) * rzGate (2 * γ 0 * α)) *ᵥ ketPlus.ofLp) := by
  rw [singleQubitState_succ, singleQubitState_zero]
  rfl

/-- Explicit 2-layer formula for `singleQubitState` in terms of its 1-layer state. -/
theorem singleQubitState_two (α : ℝ) (γ β : Fin 2 → ℝ) :
    singleQubitState α γ β =
      WithLp.toLp 2 ((rxGate (2 * β 1) * rzGate (2 * γ 1 * α)) *ᵥ
        (singleQubitState α (fun _ : Fin 1 => γ 0) (fun _ : Fin 1 => β 0)).ofLp) := by
  rw [singleQubitState_succ]
  have hγ : (γ ∘ Fin.castSucc) = (fun _ : Fin 1 => γ 0) := by
    ext i; fin_cases i; rfl
  have hβ : (β ∘ Fin.castSucc) = (fun _ : Fin 1 => β 0) := by
    ext i; fin_cases i; rfl
  rw [hγ, hβ]
  rfl

/-- Every single-qubit QAOA state has unit norm. -/
@[simp] theorem norm_singleQubitState (α : ℝ) {p : ℕ} (γ β : Fin p → ℝ) :
    ‖singleQubitState α γ β‖ = 1 := by
  let U : Matrix.unitaryGroup Bool ℂ :=
    ⟨singleQubitLayerProduct α γ β, singleQubitLayerProduct_mem_unitaryGroup α γ β⟩
  have heq : singleQubitState α γ β = unitaryEquiv U ketPlus := by
    ext b
    rfl
  rw [heq, LinearIsometryEquiv.norm_map, norm_ketPlus]

/-- `singleQubitOptProb α γ β = |(singleQubitState α γ β).ofLp false|²`. -/
theorem singleQubitOptProb_eq_norm_apply_sq (α : ℝ) {p : ℕ} (γ β : Fin p → ℝ) :
    singleQubitOptProb α γ β = ‖(singleQubitState α γ β).ofLp false‖ ^ 2 := by
  rw [singleQubitOptProb]
  have hinner :
      inner ℂ (ket false) (singleQubitState α γ β) = (singleQubitState α γ β).ofLp false := by
    simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, ket_apply]
  rw [hinner]

/-- `0 ≤ singleQubitOptProb α γ β`. -/
theorem singleQubitOptProb_nonneg (α : ℝ) {p : ℕ} (γ β : Fin p → ℝ) :
    0 ≤ singleQubitOptProb α γ β := by
  unfold singleQubitOptProb
  positivity

/-- `singleQubitOptProb α γ β ≤ 1`. -/
theorem singleQubitOptProb_le_one (α : ℝ) {p : ℕ} (γ β : Fin p → ℝ) :
    singleQubitOptProb α γ β ≤ 1 := by
  rw [singleQubitOptProb]
  have hcs := norm_inner_le_norm (𝕜 := ℂ) (ket false) (singleQubitState α γ β)
  rw [norm_ket, norm_singleQubitState, mul_one] at hcs
  nlinarith [norm_nonneg (inner ℂ (ket false) (singleQubitState α γ β))]

/-- The `n`-qubit linear-Ising QAOA layer product factorizes as a tensor product of single-qubit
layer products (`main.tex:276-282`). -/
theorem qaoaLayerProduct_linearIsing_eq_tensorOp {n : ℕ} (a : Fin n → ℝ) :
    ∀ {p : ℕ} (γ β : Fin p → ℝ),
      qaoaLayerProduct (linearIsingHamiltonian a) γ β =
        tensorOp fun j => singleQubitLayerProduct (a j) γ β
  | 0, _, _ => by
      simp [qaoaLayerProduct, singleQubitLayerProduct, tensorOp_one]
  | p + 1, γ, β => by
      simp only [qaoaLayerProduct, singleQubitLayerProduct]
      rw [qaoaMixerUnitary_eq_tensorOp, qaoaProblemUnitary_linearIsing_eq_tensorOp,
        qaoaLayerProduct_linearIsing_eq_tensorOp a (γ ∘ Fin.castSucc) (β ∘ Fin.castSucc),
        tensorOp_mul, tensorOp_mul]

/-- The `n`-qubit linear-Ising QAOA state factorizes as a product state (`main.tex:282`). -/
theorem linearQaoaState_eq_tensorState {n p : ℕ} (a : Fin n → ℝ) (γ β : Fin p → ℝ) :
    linearQaoaState a γ β = tensorState fun j => singleQubitState (a j) γ β := by
  ext x
  change (qaoaLayerProduct (linearIsingHamiltonian a) γ β *ᵥ (qaoaInitialState n).ofLp) x = _
  rw [qaoaLayerProduct_linearIsing_eq_tensorOp, qaoaInitialState_eq_tensorState,
    tensorOp_mulVec_tensorState]
  rfl

/-- Product formula for the optimal measurement probability (`eqn:prob_opt`, `main.tex:291`):
`Pr_opt(a, γ, β) = ∏_{ℓ=1}^n |⟨0 | (∏_{j=p}^1 RX(2 β_j) RZ(2 γ_j a_ℓ)) |+⟩|²`. -/
theorem qaoaOptProb_eq_prod {n p : ℕ} (a : Fin n → ℝ) (γ β : Fin p → ℝ) :
    qaoaOptProb a γ β = ∏ j : Fin n, singleQubitOptProb (a j) γ β := by
  rw [qaoaOptProb_eq_norm_inner_sq]
  have hinner :
      inner ℂ (ket (fun _ : Fin n => false)) (linearQaoaState a γ β) =
        (linearQaoaState a γ β).ofLp (fun _ : Fin n => false) := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
    rw [Finset.sum_eq_single (fun _ : Fin n => false)]
    · simp [ket_apply]
    · intro x _ hx
      simp [ket_apply, hx]
    · intro h
      exact absurd (Finset.mem_univ _) h
  rw [hinner, linearQaoaState_eq_tensorState, tensorState_apply, norm_prod, ← Finset.prod_pow]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [singleQubitOptProb_eq_norm_apply_sq]

/-- `0 ≤ qaoaOptProb a γ β`. -/
theorem qaoaOptProb_nonneg {n p : ℕ} (a : Fin n → ℝ) (γ β : Fin p → ℝ) :
    0 ≤ qaoaOptProb a γ β := by
  rw [qaoaOptProb_eq_prod]
  exact Finset.prod_nonneg fun j _ => singleQubitOptProb_nonneg (a j) γ β

/-- `qaoaOptProb a γ β ≤ 1`. -/
theorem qaoaOptProb_le_one {n p : ℕ} (a : Fin n → ℝ) (γ β : Fin p → ℝ) :
    qaoaOptProb a γ β ≤ 1 := by
  rw [qaoaOptProb_eq_prod]
  exact Finset.prod_le_one₀ (fun j _ => singleQubitOptProb_nonneg (a j) γ β)
    (fun j _ => singleQubitOptProb_le_one (a j) γ β)

/-- If `qaoaOptProb a γ β = 1`, then every single-qubit probability equals `1`
(`main.tex:353, 400`). -/
theorem singleQubitOptProb_eq_one_of_qaoaOptProb_eq_one {n p : ℕ} {a : Fin n → ℝ}
    {γ β : Fin p → ℝ} (h : qaoaOptProb a γ β = 1) (j : Fin n) :
    singleQubitOptProb (a j) γ β = 1 := by
  rw [qaoaOptProb_eq_prod] at h
  have hle : singleQubitOptProb (a j) γ β ≤ 1 := singleQubitOptProb_le_one (a j) γ β
  have hge : 1 ≤ singleQubitOptProb (a j) γ β := by
    have hrest : ∏ i ∈ Finset.univ.erase j, singleQubitOptProb (a i) γ β ≤ 1 :=
      Finset.prod_le_one₀ (fun i _ => singleQubitOptProb_nonneg (a i) γ β)
        (fun i _ => singleQubitOptProb_le_one (a i) γ β)
    have hsplit : singleQubitOptProb (a j) γ β *
        ∏ i ∈ Finset.univ.erase j, singleQubitOptProb (a i) γ β = 1 := by
      rw [Finset.mul_prod_erase Finset.univ (fun i => singleQubitOptProb (a i) γ β)
        (Finset.mem_univ j), h]
    nlinarith [singleQubitOptProb_nonneg (a j) γ β]
  exact le_antisymm hle hge

/-! ### Closed-form 1-layer probability (`main.tex:343, 421`) -/

/-- Exact 1-layer single-qubit amplitude formula:
`⟨0 | RX(2 β) RZ(2 θ) |+⟩ = (cos(θ - β) - i sin(θ + β)) / √2`. -/
theorem inner_ket_false_rx_rz_ketPlus (θ β : ℝ) :
    ((rxGate (2 * β) * rzGate (2 * θ)) *ᵥ ketPlus.ofLp) false =
      (((Real.cos (θ - β) : ℂ) - Complex.I * (Real.sin (θ + β) : ℂ)) *
        (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) := by
  have hexp_neg : Complex.exp (-(Complex.I * (θ : ℂ))) =
      (Real.cos θ : ℂ) - Complex.I * (Real.sin θ : ℂ) := by
    rw [show -(Complex.I * (θ : ℂ)) = ((-θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_mul_I, Complex.ofReal_neg, Complex.cos_neg, Complex.sin_neg,
      Complex.ofReal_cos, Complex.ofReal_sin]
    ring
  have hexp_pos : Complex.exp (Complex.I * (θ : ℂ)) =
      (Real.cos θ : ℂ) + Complex.I * (Real.sin θ : ℂ) := by
    rw [mul_comm Complex.I (θ : ℂ), Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
    ring
  rw [← Matrix.mulVec_mulVec, rxGate_mulVec, rzGate_mulVec, rzGate_mulVec]
  simp only [ketPlus_apply, Bool.not_false, Bool.false_eq_true, ↓reduceIte,
    show 2 * β / 2 = β by ring, show 2 * θ / 2 = θ by ring, hexp_neg, hexp_pos,
    Real.cos_sub, Real.sin_add]
  push_cast
  have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
  linear_combination -Complex.sin (β : ℂ) * Complex.sin (θ : ℂ) * ((Real.sqrt 2 : ℂ)⁻¹) * hI2

/-- Exact 1-layer single-qubit probability:
`|⟨0 | RX(2 β) RZ(2 θ) |+⟩|² = (1 + sin(2 β) sin(2 θ)) / 2`. -/
theorem norm_sq_rx_rz_ketPlus (θ β : ℝ) :
    ‖((rxGate (2 * β) * rzGate (2 * θ)) *ᵥ ketPlus.ofLp) false‖ ^ 2 =
      (1 + Real.sin (2 * β) * Real.sin (2 * θ)) / 2 := by
  rw [inner_ket_false_rx_rz_ketPlus, norm_mul, mul_pow]
  have hsqrt : ‖(((Real.sqrt 2)⁻¹ : ℝ) : ℂ)‖ ^ 2 = 1 / 2 := by
    rw [Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg 2)), inv_pow,
      Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 2), one_div]
  have hnorm : ‖(Real.cos (θ - β) : ℂ) - Complex.I * (Real.sin (θ + β) : ℂ)‖ ^ 2 =
      Real.cos (θ - β) ^ 2 + Real.sin (θ + β) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
    ring
  rw [hsqrt, hnorm]
  have htrig : Real.cos (θ - β) ^ 2 + Real.sin (θ + β) ^ 2 =
      1 + Real.sin (2 * β) * Real.sin (2 * θ) := by
    rw [Real.cos_sub, Real.sin_add, Real.sin_two_mul, Real.sin_two_mul]
    have h1 := Real.sin_sq_add_cos_sq θ
    have h2 := Real.sin_sq_add_cos_sq β
    nlinarith [sq_nonneg (Real.sin θ), sq_nonneg (Real.cos θ),
      sq_nonneg (Real.sin β), sq_nonneg (Real.cos β)]
  rw [htrig]
  ring

/-- For `p = 1`, `singleQubitOptProb α γ β = (1 + sin(2 β_0) sin(2 γ_0 α)) / 2`. -/
theorem singleQubitOptProb_one_eq (α : ℝ) (γ β : Fin 1 → ℝ) :
    singleQubitOptProb α γ β = (1 + Real.sin (2 * β 0) * Real.sin (2 * γ 0 * α)) / 2 := by
  rw [singleQubitOptProb_eq_norm_apply_sq]
  have hstate : (singleQubitState α γ β).ofLp false =
      ((rxGate (2 * β 0) * rzGate (2 * (γ 0 * α))) *ᵥ ketPlus.ofLp) false := by
    simp only [singleQubitState, singleQubitLayerProduct, Fin.last_zero, Matrix.mul_one, mul_assoc]
  rw [hstate, norm_sq_rx_rz_ketPlus]
  ring_nf

/-! ### Continuity and periodicity of `qaoaOptProb` -/

/-- Entrywise continuity of `rxGate`. -/
private theorem continuous_rxGate_apply (b c : Bool) : Continuous fun θ : ℝ => rxGate θ b c := by
  simp only [rxGate_apply]
  by_cases h : b = c
  · simp only [h, ↓reduceIte]
    exact Complex.continuous_ofReal.comp (Real.continuous_cos.comp (continuous_id.div_const 2))
  · simp only [h, ↓reduceIte]
    exact continuous_const.mul
      (Complex.continuous_ofReal.comp (Real.continuous_sin.comp (continuous_id.div_const 2)))

/-- Entrywise continuity of `rzGate`. -/
private theorem continuous_rzGate_apply (b c : Bool) : Continuous fun θ : ℝ => rzGate θ b c := by
  simp only [rzGate_apply]
  by_cases h : b = c
  · subst h
    cases b
    · simp only [↓reduceIte, Bool.false_eq_true]
      exact Complex.continuous_exp.comp
        ((continuous_const.mul
          (Complex.continuous_ofReal.comp (continuous_id.div_const 2))).neg)
    · simp only [↓reduceIte]
      exact Complex.continuous_exp.comp
        (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_id.div_const 2)))
  · simp only [h, ↓reduceIte]
    exact continuous_const

/-- Entrywise continuity of `singleQubitLayerProduct α` in `(γ, β)`. -/
private theorem continuous_singleQubitLayerProduct_apply (α : ℝ) :
    ∀ {p : ℕ} (b c : Bool),
      Continuous fun x : (Fin p → ℝ) × (Fin p → ℝ) => singleQubitLayerProduct α x.1 x.2 b c
  | 0, _, _ => continuous_const
  | p + 1, b, c => by
      simp only [singleQubitLayerProduct, Matrix.mul_apply]
      refine continuous_finsetSum _ fun d _ => Continuous.mul ?_ ?_
      · refine continuous_finsetSum _ fun e _ => Continuous.mul ?_ ?_
        · exact (continuous_rxGate_apply b e).comp
            (continuous_const.mul ((continuous_apply (Fin.last p)).comp continuous_snd))
        · exact (continuous_rzGate_apply e d).comp
            ((continuous_const.mul ((continuous_apply (Fin.last p)).comp continuous_fst)).mul
              continuous_const)
      · exact (continuous_singleQubitLayerProduct_apply α d c).comp
          (Continuous.prodMk
            (continuous_pi fun i => (continuous_apply (Fin.castSucc i)).comp continuous_fst)
            (continuous_pi fun i => (continuous_apply (Fin.castSucc i)).comp continuous_snd))

/-- `singleQubitOptProb α` is continuous in `(γ, β)`. -/
@[fun_prop]
theorem continuous_singleQubitOptProb (α : ℝ) (p : ℕ) :
    Continuous fun x : (Fin p → ℝ) × (Fin p → ℝ) => singleQubitOptProb α x.1 x.2 := by
  have heq : (fun x : (Fin p → ℝ) × (Fin p → ℝ) => singleQubitOptProb α x.1 x.2) =
      fun x => ‖∑ c : Bool, singleQubitLayerProduct α x.1 x.2 false c * ketPlus.ofLp c‖ ^ 2 := by
    ext x
    rw [singleQubitOptProb_eq_norm_apply_sq]
    rfl
  rw [heq]
  exact ((continuous_finsetSum _ fun c _ =>
    (continuous_singleQubitLayerProduct_apply α false c).mul continuous_const).norm).pow 2

/-- `qaoaOptProb a` is continuous in `(γ, β)`. -/
@[fun_prop]
theorem continuous_qaoaOptProb {n : ℕ} (a : Fin n → ℝ) (p : ℕ) :
    Continuous fun x : (Fin p → ℝ) × (Fin p → ℝ) => qaoaOptProb a x.1 x.2 := by
  have heq : (fun x : (Fin p → ℝ) × (Fin p → ℝ) => qaoaOptProb a x.1 x.2) =
      fun x => ∏ j : Fin n, singleQubitOptProb (a j) x.1 x.2 := by
    ext x
    exact qaoaOptProb_eq_prod a x.1 x.2
  rw [heq]
  exact continuous_finsetProd _ fun j _ => continuous_singleQubitOptProb (a j) p

/-- Shifting `β` by integer multiples of `π` only multiplies `singleQubitLayerProduct` by `±1`. -/
private theorem singleQubitLayerProduct_shift_beta (α : ℝ) :
    ∀ {p : ℕ} (γ β : Fin p → ℝ) (k : Fin p → ℤ),
      ∃ s : ℤ, singleQubitLayerProduct α γ (fun j => β j + (k j : ℝ) * Real.pi) =
        ((-1 : ℂ) ^ s) • singleQubitLayerProduct α γ β
  | 0, _, _, _ => ⟨0, by simp [singleQubitLayerProduct]⟩
  | p + 1, γ, β, k => by
      obtain ⟨s, hs⟩ := singleQubitLayerProduct_shift_beta α
        (γ ∘ Fin.castSucc) (β ∘ Fin.castSucc) (k ∘ Fin.castSucc)
      refine ⟨k (Fin.last p) + s, ?_⟩
      simp only [singleQubitLayerProduct]
      have hcomp : ((fun j => β j + (k j : ℝ) * Real.pi) ∘ Fin.castSucc) =
          fun j => (β ∘ Fin.castSucc) j + ((k ∘ Fin.castSucc) j : ℝ) * Real.pi := rfl
      rw [hcomp, hs]
      have hrx : rxGate (2 * (β (Fin.last p) + (k (Fin.last p) : ℝ) * Real.pi)) =
          ((-1 : ℂ) ^ (k (Fin.last p))) • rxGate (2 * β (Fin.last p)) := by
        rw [show 2 * (β (Fin.last p) + (k (Fin.last p) : ℝ) * Real.pi) =
          2 * (k (Fin.last p) : ℝ) * Real.pi + 2 * β (Fin.last p) by ring,
          ← rxGate_mul, rxGate_two_mul_pi_int, Matrix.smul_mul, Matrix.one_mul]
      rw [hrx, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
        zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0)]

/-- Shifting `γ` by integer multiples of `π / c` when `α = r * c` only multiplies
`singleQubitLayerProduct` by `±1`. -/
private theorem singleQubitLayerProduct_shift_gamma {α c : ℝ} {r : ℤ} (hc : c ≠ 0)
    (hα : α = (r : ℝ) * c) :
    ∀ {p : ℕ} (γ β : Fin p → ℝ) (k : Fin p → ℤ),
      ∃ s : ℤ, singleQubitLayerProduct α (fun j => γ j + (k j : ℝ) * (Real.pi / c)) β =
        ((-1 : ℂ) ^ s) • singleQubitLayerProduct α γ β
  | 0, _, _, _ => ⟨0, by simp [singleQubitLayerProduct]⟩
  | p + 1, γ, β, k => by
      obtain ⟨s, hs⟩ := singleQubitLayerProduct_shift_gamma hc hα
        (γ ∘ Fin.castSucc) (β ∘ Fin.castSucc) (k ∘ Fin.castSucc)
      refine ⟨s + k (Fin.last p) * r, ?_⟩
      simp only [singleQubitLayerProduct]
      have hcomp : ((fun j => γ j + (k j : ℝ) * (Real.pi / c)) ∘ Fin.castSucc) =
          fun j => (γ ∘ Fin.castSucc) j + ((k ∘ Fin.castSucc) j : ℝ) * (Real.pi / c) := rfl
      rw [hcomp, hs]
      have hrz : rzGate (2 * (γ (Fin.last p) + (k (Fin.last p) : ℝ) * (Real.pi / c)) * α) =
          ((-1 : ℂ) ^ (k (Fin.last p) * r)) • rzGate (2 * γ (Fin.last p) * α) := by
        have hang : 2 * (γ (Fin.last p) + (k (Fin.last p) : ℝ) * (Real.pi / c)) * α =
            2 * ((k (Fin.last p) * r : ℤ) : ℝ) * Real.pi + 2 * γ (Fin.last p) * α := by
          rw [hα]
          push_cast
          field_simp [hc]
          ring
        rw [hang, ← rzGate_mul, rzGate_two_mul_pi_int, Matrix.smul_mul, Matrix.one_mul]
      rw [hrz, Matrix.mul_smul, Matrix.mul_smul, Matrix.smul_mul, smul_smul,
        zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0)]

/-- `singleQubitOptProb` is `π`-periodic in every `β` coordinate. -/
theorem singleQubitOptProb_shift_beta (α : ℝ) {p : ℕ} (γ β : Fin p → ℝ) (k : Fin p → ℤ) :
    singleQubitOptProb α γ (fun j => β j + (k j : ℝ) * Real.pi) = singleQubitOptProb α γ β := by
  obtain ⟨s, hs⟩ := singleQubitLayerProduct_shift_beta α γ β k
  rw [singleQubitOptProb_eq_norm_apply_sq, singleQubitOptProb_eq_norm_apply_sq]
  change ‖(singleQubitLayerProduct α γ (fun j => β j + (k j : ℝ) * Real.pi) *ᵥ ketPlus.ofLp)
      false‖ ^ 2 =
    ‖(singleQubitLayerProduct α γ β *ᵥ ketPlus.ofLp) false‖ ^ 2
  rw [hs, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul, norm_mul, norm_zpow, norm_neg,
    norm_one, _root_.one_zpow, one_mul]

/-- If `α = r * c` with `r : ℤ` and `c ≠ 0`, then `singleQubitOptProb α` is `(π / c)`-periodic in
every `γ` coordinate. -/
theorem singleQubitOptProb_shift_gamma {α c : ℝ} {r : ℤ} (hc : c ≠ 0) (hα : α = (r : ℝ) * c)
    {p : ℕ} (γ β : Fin p → ℝ) (k : Fin p → ℤ) :
    singleQubitOptProb α (fun j => γ j + (k j : ℝ) * (Real.pi / c)) β =
      singleQubitOptProb α γ β := by
  obtain ⟨s, hs⟩ := singleQubitLayerProduct_shift_gamma hc hα γ β k
  rw [singleQubitOptProb_eq_norm_apply_sq, singleQubitOptProb_eq_norm_apply_sq]
  change ‖(singleQubitLayerProduct α (fun j => γ j + (k j : ℝ) * (Real.pi / c)) β *ᵥ ketPlus.ofLp)
      false‖ ^ 2 =
    ‖(singleQubitLayerProduct α γ β *ᵥ ketPlus.ofLp) false‖ ^ 2
  rw [hs, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul, norm_mul, norm_zpow, norm_neg,
    norm_one, _root_.one_zpow, one_mul]

/-! ### Geometric distribution expected sample count (`main.tex:269, 319-322`) -/

/-- For a geometric random variable counting independent trials (each succeeding with probability
`q ∈ (0, 1]`) until the first success, the expected number of trials is `q⁻¹`
(`main.tex:269, 319-322`). -/
theorem geometric_expected_samples {q : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1) :
    HasSum (fun k : ℕ => ((k + 1 : ℕ) : ℝ) * (1 - q) ^ k * q) q⁻¹ := by
  have hr0 : 0 ≤ 1 - q := sub_nonneg.mpr hq1
  have hr1 : 1 - q < 1 := by linarith
  have hnorm : ‖(1 - q : ℝ)‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg hr0]
    exact hr1
  have h1 : HasSum (fun k : ℕ => (k : ℝ) * (1 - q) ^ k) ((1 - q) / (1 - (1 - q)) ^ 2) :=
    hasSum_coe_mul_geometric_of_norm_lt_one hnorm
  have h2 : HasSum (fun k : ℕ => (1 - q) ^ k) (1 - (1 - q))⁻¹ :=
    hasSum_geometric_of_lt_one hr0 hr1
  have hsum := (h1.add h2).mul_right q
  have heq : (fun k : ℕ => ((k : ℝ) * (1 - q) ^ k + (1 - q) ^ k) * q) =
      fun k : ℕ => ((k + 1 : ℕ) : ℝ) * (1 - q) ^ k * q := by
    ext k
    push_cast
    ring
  have hval : ((1 - q) / (1 - (1 - q)) ^ 2 + (1 - (1 - q))⁻¹) * q = q⁻¹ := by
    have hqne : q ≠ 0 := ne_of_gt hq0
    field_simp [hqne]
    ring
  rwa [heq, hval] at hsum

/-- `tsum` form of `geometric_expected_samples`. -/
theorem tsum_geometric_expected_samples {q : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1) :
    ∑' k : ℕ, ((k + 1 : ℕ) : ℝ) * (1 - q) ^ k * q = q⁻¹ :=
  (geometric_expected_samples hq0 hq1).tsum_eq

end Papers.arxiv_2505_06404
