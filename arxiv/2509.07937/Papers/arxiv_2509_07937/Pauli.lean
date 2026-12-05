module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Savar D. Sinha, Yu Tong, "Improved
   Hamiltonian learning and sparsity testing through Bell sampling", arXiv:2509.07937,
   https://arxiv.org/abs/2509.07937. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Data.BitString.Basic
public import CslibFrontier.Foundations.Data.BitString.Sign
public import CslibFrontier.Foundations.Quantum.Bell
public import CslibFrontier.Foundations.Quantum.Measurement
public import CslibFrontier.Foundations.Quantum.PauliTwirl
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.Spectrum
import CslibFrontier.Foundations.BooleanAnalysis.HadamardRectangles
import CslibFrontier.Foundations.LinearAlgebra.Matrix.UnitaryGroup
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Basic.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Matrix.Frobenius

/-!
# Pauli Basis, Normalized Frobenius Norm, Spectral Norm, and Bell Sampling

This module formalizes the notations and Section 2 basic facts (`Fact 1` / `fact:bell_sampling`
and `Fact 2` / `fact:bell_norm`) of S. D. Sinha and Y. Tong, *Improved Hamiltonian learning and
sparsity testing through Bell sampling* (`arXiv:2509.07937`, `main.tex:186-234`).

## Main definitions

* `Papers.arxiv_2509_07937.PauliIdx`: 2-bit-string index `(a, b)` for `n`-qubit Pauli strings.
* `Papers.arxiv_2509_07937.pauliOp`: Hermitian `n`-qubit Pauli operator
  `σ_{a, b} = ⨂_j i^{a_j b_j} X^{a_j} Z^{b_j}`.
* `Papers.arxiv_2509_07937.pauliCoeff`, `pauliSupport`, `IsMSparse`: Pauli decomposition
  coefficients, Pauli support, and `M`-sparsity predicate.
* `Papers.arxiv_2509_07937.normFrob`: normalized Frobenius norm `‖A‖_F = √(Tr(Aᴴ A) / 2ⁿ)`.
* `Papers.arxiv_2509_07937.specNorm`: spectral (`ℓ²` operator) norm `‖A‖₂`.
* `Papers.arxiv_2509_07937.bellOrthonormalBasis`, `bellSamplingPMF`: the `n`-qubit Bell
  orthonormal basis and Born-rule Bell-sampling distribution of `(U ⊗ I) |Φ⟩`.

## Main results

* `Papers.arxiv_2509_07937.pauli_decomposition`: every `n`-qubit operator expands uniquely as
  `A = ∑ x, pauliCoeff A x • pauliOp x`.
* `Papers.arxiv_2509_07937.normFrob_eq_sqrt_sum_pauliCoeff`:
  `‖A‖_F = √(∑ x, ‖pauliCoeff A x‖ ^ 2)`.
* `Papers.arxiv_2509_07937.specNorm_eq_sup_abs_eigenvalues`:
  for Hermitian `H`, `‖H‖₂ = max_i |λ_i|`.
* `Papers.arxiv_2509_07937.fact_bell_sampling`: Fact 1 (`fact:bell_sampling`), Bell sampling
  on a unitary `U` returns `x` with probability `|U_x|²`.
* `Papers.arxiv_2509_07937.fact_bell_norm`: Fact 2 (`fact:bell_norm`),
  `‖(A ⊗ I) |Φ⟩‖ = ‖A‖_F`.
-/

public section

namespace Papers.arxiv_2509_07937

open Matrix Finset Cslib.Quantum Cslib.BitString
open scoped Kronecker ComplexOrder

/-! ### Pauli indices and Hermitian Pauli operators -/

/-- Index set `{0, 1}ⁿ × {0, 1}ⁿ` for `n`-qubit Pauli operators `σ_{a, b}`. -/
abbrev PauliIdx (n : ℕ) := (Fin n → Bool) × (Fin n → Bool)

/-- Number of qubits where both `a` and `b` are `true` (contributing a factor `i` to `σ_{a, b}`). -/
def pauliWeight {n : ℕ} (a b : Fin n → Bool) : ℕ :=
  (Finset.univ.filter fun j : Fin n ↦ a j && b j).card

/-- Phase factor `i^{∑_j a_j b_j}` making `σ_{a, b}` Hermitian. -/
noncomputable def pauliPhase {n : ℕ} (a b : Fin n → Bool) : ℂ :=
  Complex.I ^ pauliWeight a b

/-- The Hermitian `n`-qubit Pauli operator `σ_{a, b} = i^{wt(a ∧ b)} X^a Z^b`. -/
noncomputable def pauliOp {n : ℕ} (x : PauliIdx n) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  pauliPhase x.1 x.2 • pauliString x.1 x.2

/-- The binary symplectic inner product `a₁ · b₂ ⊕ b₁ · a₂` governing Pauli commutation. -/
def pauliSymp {n : ℕ} (x y : PauliIdx n) : Bool :=
  (x.1 ⬝ᵥ y.2) ^^ (x.2 ⬝ᵥ y.1)

theorem pauliSymp_eq {n : ℕ} (x y : PauliIdx n) :
    pauliSymp x y = ((x.1 ⬝ᵥ y.2) ^^ (x.2 ⬝ᵥ y.1)) := by
  rw [pauliSymp]

theorem pauliOp_eq_smul_pauliString {n : ℕ} (x : PauliIdx n) :
    pauliOp x = pauliPhase x.1 x.2 • pauliString x.1 x.2 := by
  rw [pauliOp]

theorem pauliPhase_eq {n : ℕ} (a b : Fin n → Bool) :
    pauliPhase a b = Complex.I ^ pauliWeight a b := by
  rw [pauliPhase]

theorem pauliWeight_zero_right {n : ℕ} (a : Fin n → Bool) :
    pauliWeight a 0 = 0 := by
  simp [pauliWeight]

theorem pauliWeight_zero_left {n : ℕ} (b : Fin n → Bool) :
    pauliWeight 0 b = 0 := by
  simp [pauliWeight]

private theorem dotProduct_eq_decide_odd_pauliWeight {n : ℕ} (a b : Fin n → Bool) :
    a ⬝ᵥ b = decide (Odd (pauliWeight a b)) := by
  have h : ∀ s : Finset (Fin n),
      (∑ j ∈ s, a j * b j) = decide (Odd (s.filter fun j ↦ a j && b j).card) := by
    intro s
    induction s using Finset.cons_induction with
    | empty =>
      simp only [Finset.sum_empty, Finset.filter_empty, Finset.card_empty, Nat.not_odd_zero,
        decide_false]
      rfl
    | cons k s hk ih =>
      rw [Finset.sum_cons, ih, Finset.filter_cons]
      have hmul : a k * b k = (a k && b k) := rfl
      rw [hmul]
      by_cases hkab : (a k && b k) = true
      · simp only [hkab, ↓reduceIte, Finset.card_cons]
        change (true ^^ decide (Odd _)) = decide (Odd (_ + 1))
        set m := (s.filter fun j ↦ a j && b j).card
        by_cases hodd : Odd m
        · have heven : ¬ Odd (m + 1) := by rw [Nat.odd_add_one]; exact not_not.mpr hodd
          rw [decide_eq_true hodd, decide_eq_false heven]; rfl
        · have hodd' : Odd (m + 1) := by rw [Nat.odd_add_one]; exact hodd
          rw [decide_eq_false hodd, decide_eq_true hodd']; rfl
      · simp only [hkab, Bool.false_eq_true, ↓reduceIte]
        change (false ^^ decide (Odd _)) = decide (Odd _)
        simp
  exact h Finset.univ

private theorem signVal_dotProduct_eq_neg_one_pow_pauliWeight {n : ℕ} (a b : Fin n → Bool) :
    (signVal (a ⬝ᵥ b) : ℂ) = (-1 : ℂ) ^ pauliWeight a b := by
  rw [dotProduct_eq_decide_odd_pauliWeight]
  by_cases h : Odd (pauliWeight a b)
  · simp [h, signVal_true, h.neg_one_pow]
  · have hev : Even (pauliWeight a b) := Nat.not_odd_iff_even.mp h
    simp [h, signVal_false, hev.neg_one_pow]

/-- The phase factor `pauliPhase a b` has unit norm. -/
@[simp]
theorem norm_pauliPhase {n : ℕ} (a b : Fin n → Bool) : ‖pauliPhase a b‖ = 1 := by
  simp [pauliPhase]

/-- `pauliPhase 0 0 = 1`. -/
@[simp]
theorem pauliPhase_zero {n : ℕ} : pauliPhase (0 : Fin n → Bool) (0 : Fin n → Bool) = 1 := by
  have hw : pauliWeight (0 : Fin n → Bool) 0 = 0 := by
    simp [pauliWeight]
  simp [pauliPhase, hw]

/-- `pauliOp (0, 0)` is the identity matrix. -/
@[simp]
theorem pauliOp_zero {n : ℕ} :
    pauliOp (0 : PauliIdx n) = (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) := by
  change pauliPhase (0 : Fin n → Bool) 0 • pauliString 0 0 = 1
  rw [pauliPhase_zero, one_smul, pauliString, pauliXPow_zero, pauliZPow_zero, mul_one]

/-- Every Pauli operator `σ_{a, b}` is Hermitian. -/
theorem pauliOp_isHermitian {n : ℕ} (x : PauliIdx n) : (pauliOp x).IsHermitian := by
  rcases x with ⟨a, b⟩
  rw [Matrix.IsHermitian, pauliOp, conjTranspose_smul, pauliString, conjTranspose_mul,
    (pauliXPow_isHermitian a).eq, (pauliZPow_isHermitian b).eq, pauliZPow_mul_pauliXPow,
    smul_smul, Complex.star_def, pauliPhase, map_pow, Complex.conj_I,
    signVal_dotProduct_eq_neg_one_pow_pauliWeight, ← mul_pow]
  simp

/-- Every Pauli operator squares to the identity: `σ_{a, b}^2 = I`. -/
theorem pauliOp_mul_self {n : ℕ} (x : PauliIdx n) : pauliOp x * pauliOp x = 1 := by
  rcases x with ⟨a, b⟩
  rw [pauliOp, smul_mul_smul_comm, pauliString]
  have hmul :
      (pauliXPow a * pauliZPow b) * (pauliXPow a * pauliZPow b) =
        (signVal (a ⬝ᵥ b) : ℂ) • (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) := by
    calc (pauliXPow a * pauliZPow b) * (pauliXPow a * pauliZPow b)
        = pauliXPow a * (pauliZPow b * pauliXPow a) * pauliZPow b := by simp [Matrix.mul_assoc]
      _ = pauliXPow a * ((signVal (a ⬝ᵥ b) : ℂ) • (pauliXPow a * pauliZPow b)) * pauliZPow b := by
          rw [pauliZPow_mul_pauliXPow]
      _ = (signVal (a ⬝ᵥ b) : ℂ) •
            ((pauliXPow a * pauliXPow a) * (pauliZPow b * pauliZPow b)) := by
          simp [Matrix.mul_assoc]
      _ = (signVal (a ⬝ᵥ b) : ℂ) • 1 := by
          rw [pauliXPow_mul_self, pauliZPow_mul_self, mul_one]
  rw [hmul, smul_smul, signVal_dotProduct_eq_neg_one_pow_pauliWeight, pauliPhase,
    ← mul_pow, ← mul_pow]
  have hI : Complex.I * Complex.I * (-1 : ℂ) = 1 := by
    rw [Complex.I_mul_I]; norm_num
  rw [hI, one_pow, one_smul]

/-- Every Pauli operator is unitary. -/
theorem pauliOp_mem_unitaryGroup {n : ℕ} (x : PauliIdx n) :
    pauliOp x ∈ Matrix.unitaryGroup (Fin n → Bool) ℂ :=
  (pauliOp_isHermitian x).mem_unitaryGroup_of_mul_self (pauliOp_mul_self x)

/-- Product of two Pauli strings `pauliString a₁ b₁ * pauliString a₂ b₂`. -/
private theorem pauliString_mul {n : ℕ} (a₁ b₁ a₂ b₂ : Fin n → Bool) :
    pauliString a₁ b₁ * pauliString a₂ b₂ =
      (signVal (a₂ ⬝ᵥ b₁) : ℂ) • pauliString (a₁ + a₂) (b₁ + b₂) := by
  calc pauliString a₁ b₁ * pauliString a₂ b₂
      = pauliXPow a₁ * (pauliZPow b₁ * pauliXPow a₂) * pauliZPow b₂ := by
        simp [pauliString, Matrix.mul_assoc]
    _ = pauliXPow a₁ * ((signVal (a₂ ⬝ᵥ b₁) : ℂ) • (pauliXPow a₂ * pauliZPow b₁)) *
          pauliZPow b₂ := by
        rw [pauliZPow_mul_pauliXPow]
    _ = (signVal (a₂ ⬝ᵥ b₁) : ℂ) •
          ((pauliXPow a₁ * pauliXPow a₂) * (pauliZPow b₁ * pauliZPow b₂)) := by
        simp [Matrix.mul_assoc]
    _ = (signVal (a₂ ⬝ᵥ b₁) : ℂ) • pauliString (a₁ + a₂) (b₁ + b₂) := by
        rw [pauliXPow_mul, pauliZPow_mul, pauliString]

/-- Product of two Pauli operators equals a unit-modulus phase times `pauliOp (x + y)`. -/
theorem pauliOp_mul_eq_phase_smul {n : ℕ} (x y : PauliIdx n) :
    ∃ φ : ℂ, ‖φ‖ = 1 ∧ pauliOp x * pauliOp y = φ • pauliOp (x + y) := by
  rcases x with ⟨a₁, b₁⟩
  rcases y with ⟨a₂, b₂⟩
  refine ⟨pauliPhase a₁ b₁ * pauliPhase a₂ b₂ * (signVal (a₂ ⬝ᵥ b₁) : ℂ) *
      (pauliPhase (a₁ + a₂) (b₁ + b₂))⁻¹, ?_, ?_⟩
  · simp [norm_inv, Complex.norm_real, abs_signVal]
  · rw [pauliOp, pauliOp, pauliOp, smul_mul_smul_comm, pauliString_mul, smul_smul, smul_smul]
    congr 1
    have hne : pauliPhase (a₁ + a₂) (b₁ + b₂) ≠ 0 := by
      intro h0
      have := norm_pauliPhase (a₁ + a₂) (b₁ + b₂)
      simp [h0] at this
    simp only [Prod.fst_add, Prod.snd_add]
    field_simp [hne]

/-- Pauli commutation / anticommutation relation governed by `pauliSymp`. -/
theorem pauliOp_comm_sign {n : ℕ} (x y : PauliIdx n) :
    pauliOp x * pauliOp y = (signVal (pauliSymp x y) : ℂ) • (pauliOp y * pauliOp x) := by
  rcases x with ⟨a₁, b₁⟩
  rcases y with ⟨a₂, b₂⟩
  rw [pauliOp, pauliOp, smul_mul_smul_comm, smul_mul_smul_comm, pauliString_mul, pauliString_mul,
    smul_smul, smul_smul, smul_smul, add_comm a₂ a₁, add_comm b₂ b₁]
  congr 1
  have hxor : (signVal (pauliSymp (a₁, b₁) (a₂, b₂)) : ℂ) =
      (signVal (a₁ ⬝ᵥ b₂) : ℂ) * (signVal (b₁ ⬝ᵥ a₂) : ℂ) := by
    rw [pauliSymp, signVal_xor]; push_cast; rfl
  have hsq : (signVal (a₁ ⬝ᵥ b₂) : ℂ) * (signVal (a₁ ⬝ᵥ b₂) : ℂ) = 1 := by
    exact_mod_cast signVal_mul_self (a₁ ⬝ᵥ b₂)
  rw [hxor, dotProduct_comm b₁ a₂]
  linear_combination (pauliPhase a₁ b₁ * pauliPhase a₂ b₂ * (signVal (a₂ ⬝ᵥ b₁) : ℂ)) * hsq.symm

/-- Trace of `pauliString a b`: equals `2ⁿ` iff `(a, b) = (0, 0)`, and `0` otherwise. -/
private theorem trace_pauliString {n : ℕ} (a b : Fin n → Bool) :
    (pauliString a b).trace = if a = 0 ∧ b = 0 then (2 : ℂ) ^ n else 0 := by
  rw [Matrix.trace]
  simp only [Matrix.diag, pauliString_apply]
  by_cases ha : a = 0
  · subst ha
    simp only [add_zero, ↓reduceIte, true_and]
    by_cases hb : b = 0
    · subst hb
      have h0 : signVal (0 : Bool) = 1 := signVal_false
      simp [zero_dotProduct, h0, Fintype.card_pi, Fintype.card_bool]
    · simp only [hb, ↓reduceIte]
      have h0 := Cslib.BitString.sum_signVal_dotProduct_mul_signVal_dotProduct b 0
      have hsf : signVal (0 : Bool) = 1 := signVal_false
      simp only [zero_dotProduct, hsf, mul_one, hb, ↓reduceIte] at h0
      have hcast : (∑ z : Fin n → Bool, (signVal (b ⬝ᵥ z) : ℂ)) =
          ((∑ z : Fin n → Bool, signVal (b ⬝ᵥ z) : ℝ) : ℂ) := by push_cast; rfl
      rw [hcast, h0, Complex.ofReal_zero]
  · simp only [ha, false_and, ↓reduceIte]
    refine Finset.sum_eq_zero fun z _ ↦ ?_
    have hne : z ≠ z + a := by
      intro heq
      have : a = 0 := by
        have h1 : z + z = z + (z + a) := congrArg (z + ·) heq
        rw [Cslib.BitString.add_self, ← add_assoc, Cslib.BitString.add_self, zero_add] at h1
        exact h1.symm
      exact ha this
    simp [hne]

/-- Trace of a Pauli operator: `Tr(σ_x) = 2ⁿ` if `x = 0` and `0` otherwise. -/
theorem trace_pauliOp {n : ℕ} (x : PauliIdx n) :
    (pauliOp x).trace = if x = 0 then (2 : ℂ) ^ n else 0 := by
  rcases x with ⟨a, b⟩
  rw [pauliOp, trace_smul, trace_pauliString]
  by_cases h : a = 0 ∧ b = 0
  · rcases h with ⟨rfl, rfl⟩
    simp
  · have hne : (a, b) ≠ (0 : PauliIdx n) := by
      intro heq
      exact h ⟨congrArg Prod.fst heq, congrArg Prod.snd heq⟩
    simp [h, hne]

/-- Hilbert-Schmidt orthogonality of Pauli operators: `Tr(σ_x σ_y) = 2ⁿ δ_{x, y}`. -/
theorem trace_pauliOp_mul_pauliOp {n : ℕ} (x y : PauliIdx n) :
    (pauliOp x * pauliOp y).trace = if x = y then (2 : ℂ) ^ n else 0 := by
  by_cases hxy : x = y
  · subst hxy
    simp [pauliOp_mul_self, Matrix.trace_one, Fintype.card_pi, Fintype.card_bool]
  · obtain ⟨φ, _, hmul⟩ := pauliOp_mul_eq_phase_smul x y
    rw [hmul, trace_smul, trace_pauliOp]
    have hne : x + y ≠ 0 := by
      intro h0
      apply hxy
      rcases x with ⟨a₁, b₁⟩
      rcases y with ⟨a₂, b₂⟩
      have ha : a₁ + a₂ = 0 := congrArg Prod.fst h0
      have hb : b₁ + b₂ = 0 := congrArg Prod.snd h0
      have ha' : a₁ = a₂ := by
        have := congrArg (· + a₂) ha
        simpa [add_assoc, Cslib.BitString.add_self] using this
      have hb' : b₁ = b₂ := by
        have := congrArg (· + b₂) hb
        simpa [add_assoc, Cslib.BitString.add_self] using this
      exact Prod.ext ha' hb'
    simp [hxy, hne]

/-! ### Pauli decomposition, support, and sparsity -/

/-- The Pauli coefficient `μ_x = 2⁻ⁿ Tr(σ_x A)` of an `n`-qubit operator `A`. -/
noncomputable def pauliCoeff {n : ℕ}
    (A : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) (x : PauliIdx n) : ℂ :=
  ((2 : ℂ) ^ n)⁻¹ * (pauliOp x * A).trace

/-- The Pauli support `{x | pauliCoeff A x ≠ 0}` of an `n`-qubit operator `A`. -/
noncomputable def pauliSupport {n : ℕ}
    (A : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) : Finset (PauliIdx n) :=
  by
    classical
    exact Finset.univ.filter fun x ↦ pauliCoeff A x ≠ 0

/-- An `n`-qubit operator `A` is `M`-sparse if it has at most `M` nonzero Pauli coefficients. -/
def IsMSparse {n : ℕ} (M : ℕ) (A : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) : Prop :=
  (pauliSupport A).card ≤ M

/-- Unfolding characterization of `IsMSparse`. -/
theorem isMSparse_iff {n : ℕ} {M : ℕ} {A : Matrix (Fin n → Bool) (Fin n → Bool) ℂ} :
    IsMSparse M A ↔ (pauliSupport A).card ≤ M := by
  rw [IsMSparse]

/-- Membership in `pauliSupport A` means `pauliCoeff A x ≠ 0`. -/
theorem mem_pauliSupport_iff {n : ℕ}
    (A : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) (x : PauliIdx n) :
    x ∈ pauliSupport A ↔ pauliCoeff A x ≠ 0 := by
  classical
  simp [pauliSupport]

/-- `pauliCoeff` is linear in `A`. -/
theorem pauliCoeff_add {n : ℕ}
    (A B : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) (x : PauliIdx n) :
    pauliCoeff (A + B) x = pauliCoeff A x + pauliCoeff B x := by
  simp [pauliCoeff, mul_add, trace_add]

theorem pauliCoeff_sub {n : ℕ}
    (A B : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) (x : PauliIdx n) :
    pauliCoeff (A - B) x = pauliCoeff A x - pauliCoeff B x := by
  simp [pauliCoeff, mul_sub, trace_sub]

theorem pauliCoeff_smul {n : ℕ} (c : ℂ)
    (A : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) (x : PauliIdx n) :
    pauliCoeff (c • A) x = c * pauliCoeff A x := by
  simp only [pauliCoeff, Matrix.mul_smul, trace_smul, smul_eq_mul]
  ring

@[simp]
theorem pauliCoeff_zero {n : ℕ} (x : PauliIdx n) :
    pauliCoeff (0 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) x = 0 := by
  simp [pauliCoeff]

theorem pauliCoeff_sum {n : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → Matrix (Fin n → Bool) (Fin n → Bool) ℂ) (x : PauliIdx n) :
    pauliCoeff (∑ i ∈ s, f i) x = ∑ i ∈ s, pauliCoeff (f i) x := by
  simp [pauliCoeff, Finset.mul_sum, trace_sum, Finset.mul_sum]

/-- Pauli coefficient of `pauliOp y` is `1` at `y` and `0` elsewhere. -/
theorem pauliCoeff_pauliOp {n : ℕ} (x y : PauliIdx n) :
    pauliCoeff (pauliOp y) x = if x = y then 1 else 0 := by
  rw [pauliCoeff, trace_pauliOp_mul_pauliOp]
  split_ifs
  · exact inv_mul_cancel₀ (pow_ne_zero n (by norm_num))
  · simp

/-- Identity Pauli coefficient `pauliCoeff A 0 = 2⁻ⁿ Tr(A)`. -/
theorem pauliCoeff_zero_idx {n : ℕ} (A : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    pauliCoeff A 0 = ((2 : ℂ) ^ n)⁻¹ * A.trace := by
  rw [pauliCoeff, pauliOp_zero, one_mul]

/-- Traceless operators have zero identity Pauli coefficient. -/
theorem pauliCoeff_zero_idx_of_trace_zero {n : ℕ}
    {A : Matrix (Fin n → Bool) (Fin n → Bool) ℂ} (hTr : A.trace = 0) :
    pauliCoeff A 0 = 0 := by
  rw [pauliCoeff_zero_idx, hTr, mul_zero]

/-- Pauli coefficient of a linear combination `∑ y, c y • σ_y` recovers `c x`. -/
theorem pauliCoeff_sum_smul_pauliOp {n : ℕ} (c : PauliIdx n → ℂ) (x : PauliIdx n) :
    pauliCoeff (∑ y : PauliIdx n, c y • pauliOp y) x = c x := by
  rw [pauliCoeff, Finset.mul_sum, trace_sum]
  have hterm : ∀ y : PauliIdx n,
      (pauliOp x * (c y • pauliOp y)).trace = if y = x then c x * (2 : ℂ) ^ n else 0 := by
    intro y
    rw [Matrix.mul_smul, trace_smul, trace_pauliOp_mul_pauliOp, smul_eq_mul]
    by_cases hyx : y = x
    · subst hyx; simp
    · simp [hyx, Ne.symm hyx]
  simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have h2 : (2 : ℂ) ^ n ≠ 0 := pow_ne_zero n (by norm_num)
  field_simp [h2]

/-- Every `n`-qubit matrix admits a Pauli decomposition `A = ∑ x, pauliCoeff A x • pauliOp x`. -/
theorem pauli_decomposition {n : ℕ} (A : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    A = ∑ x : PauliIdx n, pauliCoeff A x • pauliOp x := by
  ext u v
  rw [Matrix.sum_apply]
  have hterm (x : PauliIdx n) :
      (pauliCoeff A x • pauliOp x) u v =
        ((2 : ℂ) ^ n)⁻¹ * ((pauliString x.1 x.2)ᴴ * A).trace * (pauliString x.1 x.2) u v := by
    have hcoeff : pauliCoeff A x =
        ((2 : ℂ) ^ n)⁻¹ * star (pauliPhase x.1 x.2) * ((pauliString x.1 x.2)ᴴ * A).trace := by
      rw [pauliCoeff, (pauliOp_isHermitian x).eq.symm, pauliOp, conjTranspose_smul,
        Matrix.smul_mul, trace_smul, smul_eq_mul]
      ring
    rw [Matrix.smul_apply, smul_eq_mul, hcoeff, pauliOp, Matrix.smul_apply, smul_eq_mul]
    have hph : star (pauliPhase x.1 x.2) * pauliPhase x.1 x.2 = 1 := by
      rw [Complex.star_def, Complex.conj_mul']
      simp [norm_pauliPhase]
    calc ((2 : ℂ) ^ n)⁻¹ * star (pauliPhase x.1 x.2) * ((pauliString x.1 x.2)ᴴ * A).trace *
          (pauliPhase x.1 x.2 * pauliString x.1 x.2 u v)
        = (star (pauliPhase x.1 x.2) * pauliPhase x.1 x.2) *
          (((2 : ℂ) ^ n)⁻¹ * ((pauliString x.1 x.2)ᴴ * A).trace * pauliString x.1 x.2 u v) := by
            ring
      _ = ((2 : ℂ) ^ n)⁻¹ * ((pauliString x.1 x.2)ᴴ * A).trace * pauliString x.1 x.2 u v := by
            rw [hph, one_mul]
  simp_rw [hterm]
  rw [Fintype.sum_prod_type]
  have htr (a b : Fin n → Bool) :
      ((pauliString a b)ᴴ * A).trace =
        ∑ y : Fin n → Bool, (signVal (b ⬝ᵥ y) : ℂ) * A (y + a) y := by
    rw [Matrix.trace]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [Matrix.diag, Matrix.mul_apply]
    rw [Finset.sum_eq_single (y + a) (fun w _ hw ↦ by
      rw [conjTranspose_pauliString_apply]
      have hne : y ≠ w + a := by
        intro heq
        apply hw
        have := congrArg (· + a) heq
        simpa [add_assoc, Cslib.BitString.add_self] using this.symm
      simp [hne]) (by simp)]
    rw [conjTranspose_pauliString_apply]
    have heq : y = y + a + a := by simp [add_assoc, Cslib.BitString.add_self]
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd heq h)]
  simp_rw [htr, pauliString_apply]
  have ha_eq : ∀ a : Fin n → Bool, (v = u + a) ↔ (a = u + v) := by
    intro a
    constructor
    · rintro rfl; simp [← add_assoc, Cslib.BitString.add_self]
    · rintro rfl; simp [← add_assoc, Cslib.BitString.add_self]
  simp_rw [ha_eq]
  rw [Finset.sum_eq_single (u + v) (fun a _ ha ↦ by
    refine Finset.sum_eq_zero fun b _ ↦ ?_
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h ha), mul_zero]) (by simp)]
  simp only [↓reduceIte]
  have hrewrite :
      ∑ b : Fin n → Bool,
        ((2 : ℂ) ^ n)⁻¹ * (∑ y : Fin n → Bool, (signVal (b ⬝ᵥ y) : ℂ) * A (y + (u + v)) y) *
          (signVal (b ⬝ᵥ v) : ℂ) =
      ((2 : ℂ) ^ n)⁻¹ * ∑ y : Fin n → Bool,
        ∑ b : Fin n → Bool,
          (signVal (b ⬝ᵥ y) : ℂ) * A (y + (u + v)) y * (signVal (b ⬝ᵥ v) : ℂ) := by
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [mul_assoc, Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
  rw [hrewrite]
  have hinner (y : Fin n → Bool) :
      ∑ b : Fin n → Bool, (signVal (b ⬝ᵥ y) : ℂ) * A (y + (u + v)) y * (signVal (b ⬝ᵥ v) : ℂ) =
        if y = v then (2 : ℂ) ^ n * A u v else 0 := by
    have h := Cslib.BitString.sum_signVal_dotProduct_mul_signVal_dotProduct y v
    simp only [dotProduct_comm y, dotProduct_comm v] at h
    calc ∑ b : Fin n → Bool,
          (signVal (b ⬝ᵥ y) : ℂ) * A (y + (u + v)) y * (signVal (b ⬝ᵥ v) : ℂ)
        = ((∑ b : Fin n → Bool, signVal (b ⬝ᵥ y) * signVal (b ⬝ᵥ v) : ℝ) : ℂ) *
            A (y + (u + v)) y := by
          push_cast; rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun b _ ↦ by ring
      _ = (if y = v then (2 : ℂ) ^ n else 0) * A (y + (u + v)) y := by
          rw [h]; split_ifs <;> simp [Fintype.card_fin]
      _ = if y = v then (2 : ℂ) ^ n * A u v else 0 := by
          split_ifs with hyv
          · subst hyv
            have huv : y + (u + y) = u := by
              rw [add_comm u y, ← add_assoc, Cslib.BitString.add_self, zero_add]
            rw [huv]
          · simp
  simp_rw [hinner]
  rw [Finset.sum_ite_eq' Finset.univ v]
  simp only [Finset.mem_univ, ↓reduceIte]
  have h2 : (2 : ℂ) ^ n ≠ 0 := pow_ne_zero n (by norm_num)
  field_simp [h2]

/-- Hermitian matrices have real Pauli coefficients (`(pauliCoeff H x).im = 0`). -/
theorem pauliCoeff_conj_of_isHermitian {n : ℕ}
    {H : Matrix (Fin n → Bool) (Fin n → Bool) ℂ} (hH : H.IsHermitian) (x : PauliIdx n) :
    star (pauliCoeff H x) = pauliCoeff H x := by
  rw [pauliCoeff, star_mul', star_inv₀, star_pow, Complex.star_def, map_ofNat,
    ← Complex.star_def, ← trace_conjTranspose, conjTranspose_mul, hH.eq,
    (pauliOp_isHermitian x).eq, trace_mul_comm]

theorem pauliCoeff_im_of_isHermitian {n : ℕ}
    {H : Matrix (Fin n → Bool) (Fin n → Bool) ℂ} (hH : H.IsHermitian) (x : PauliIdx n) :
    (pauliCoeff H x).im = 0 := by
  have h := pauliCoeff_conj_of_isHermitian hH x
  rw [Complex.star_def, Complex.conj_eq_iff_im] at h
  exact h

/-- For Hermitian `H`, `pauliCoeff H x = ((pauliCoeff H x).re : ℂ)`. -/
theorem pauliCoeff_eq_ofReal_re_of_isHermitian {n : ℕ}
    {H : Matrix (Fin n → Bool) (Fin n → Bool) ℂ} (hH : H.IsHermitian) (x : PauliIdx n) :
    pauliCoeff H x = ((pauliCoeff H x).re : ℂ) := by
  exact (Complex.conj_eq_iff_re.mp (pauliCoeff_conj_of_isHermitian hH x)).symm

/-- For Hermitian `H`, `|(pauliCoeff H x).re| = ‖pauliCoeff H x‖`. -/
theorem abs_re_pauliCoeff_eq_norm_of_isHermitian {n : ℕ}
    {H : Matrix (Fin n → Bool) (Fin n → Bool) ℂ} (hH : H.IsHermitian) (x : PauliIdx n) :
    |(pauliCoeff H x).re| = ‖pauliCoeff H x‖ := by
  conv_rhs => rw [pauliCoeff_eq_ofReal_re_of_isHermitian hH x]
  rw [Complex.norm_real, Real.norm_eq_abs]

/-- Reconstructing an `n`-qubit Hermitian matrix from real Pauli coefficients. -/
noncomputable def ofRealPauli {n : ℕ} (μ : PauliIdx n → ℝ) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  ∑ x : PauliIdx n, (μ x : ℂ) • pauliOp x

theorem ofRealPauli_isHermitian {n : ℕ} (μ : PauliIdx n → ℝ) :
    (ofRealPauli μ).IsHermitian := by
  rw [Matrix.IsHermitian, ofRealPauli, conjTranspose_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [conjTranspose_smul, (pauliOp_isHermitian x).eq, Complex.star_def, Complex.conj_ofReal]

theorem trace_ofRealPauli {n : ℕ} (μ : PauliIdx n → ℝ) :
    (ofRealPauli μ).trace = (μ 0 : ℂ) * (2 : ℂ) ^ n := by
  rw [ofRealPauli, trace_sum]
  have hterm : ∀ x : PauliIdx n, ((μ x : ℂ) • pauliOp x).trace =
      if x = 0 then (μ 0 : ℂ) * (2 : ℂ) ^ n else 0 := by
    intro x
    rw [trace_smul, trace_pauliOp, smul_eq_mul]
    split_ifs with hx
    · subst hx; rfl
    · simp
  simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

theorem pauliCoeff_ofRealPauli {n : ℕ} (μ : PauliIdx n → ℝ) (x : PauliIdx n) :
    pauliCoeff (ofRealPauli μ) x = (μ x : ℂ) :=
  pauliCoeff_sum_smul_pauliOp (fun y ↦ (μ y : ℂ)) x

/-! ### Normalized Frobenius norm and spectral norm -/

/-- The normalized Frobenius norm `‖A‖_F = √(Tr(Aᴴ A) / 2ⁿ)` (main.tex:201). -/
noncomputable def normFrob {n : ℕ} (A : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) : ℝ :=
  Real.sqrt (((Aᴴ * A).trace).re / (2 : ℝ) ^ n)

/-- The spectral norm (`ℓ²` operator norm) `‖A‖₂` (main.tex:203). -/
noncomputable def specNorm {n : ℕ} (A : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) : ℝ :=
  ‖Matrix.toEuclideanCLM (𝕜 := ℂ) A‖

/-- `Re(Tr(Aᴴ A)) = ∑ i, ∑ j, ‖A i j‖ ^ 2`. -/
theorem re_trace_conjTranspose_mul_self {n : ℕ}
    (A : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    ((Aᴴ * A).trace).re = ∑ i, ∑ j, ‖A i j‖ ^ 2 := by
  rw [Matrix.trace_mul_comm]
  simpa using Matrix.re_trace_mul_conjTranspose_self (𝕜 := ℂ) A

/-- `Tr(Aᴴ A) = 2ⁿ ∑ x, ‖pauliCoeff A x‖ ^ 2` (Parseval identity in the Pauli basis). -/
theorem trace_conjTranspose_mul_self_eq_sum_pauliCoeff {n : ℕ}
    (A : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    (Aᴴ * A).trace = (2 : ℂ) ^ n * ∑ x : PauliIdx n, ((‖pauliCoeff A x‖ ^ 2 : ℝ) : ℂ) := by
  conv_lhs => rw [pauli_decomposition A]
  rw [conjTranspose_sum, Finset.sum_mul, trace_sum]
  have hterm (x : PauliIdx n) :
      ((pauliCoeff A x • pauliOp x)ᴴ * ∑ y : PauliIdx n, pauliCoeff A y • pauliOp y).trace =
        (2 : ℂ) ^ n * ((‖pauliCoeff A x‖ ^ 2 : ℝ) : ℂ) := by
    rw [conjTranspose_smul, (pauliOp_isHermitian x).eq, Finset.mul_sum, trace_sum]
    have hinner (y : PauliIdx n) :
        ((star (pauliCoeff A x) • pauliOp x) * (pauliCoeff A y • pauliOp y)).trace =
          if y = x then (2 : ℂ) ^ n * ((‖pauliCoeff A x‖ ^ 2 : ℝ) : ℂ) else 0 := by
      rw [smul_mul_smul_comm, trace_smul, trace_pauliOp_mul_pauliOp, smul_eq_mul]
      by_cases hyx : y = x
      · subst hyx
        simp only [↓reduceIte, Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
        ring
      · simp [hyx, Ne.symm hyx]
    simp only [hinner, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  simp only [hterm, ← Finset.mul_sum]

@[simp]
theorem normFrob_nonneg {n : ℕ} (A : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    0 ≤ normFrob A :=
  Real.sqrt_nonneg _

/-- `‖A‖_F² = Re(Tr(Aᴴ A)) / 2ⁿ`. -/
theorem normFrob_sq {n : ℕ} (A : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    normFrob A ^ 2 = ((Aᴴ * A).trace).re / (2 : ℝ) ^ n := by
  rw [normFrob, Real.sq_sqrt]
  rw [re_trace_conjTranspose_mul_self]
  positivity

/-- `‖A‖_F² = (∑ i, ∑ j, ‖A i j‖²) / 2ⁿ`. -/
theorem normFrob_sq_eq_sum_entries {n : ℕ} (A : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    normFrob A ^ 2 = (∑ i, ∑ j, ‖A i j‖ ^ 2) / (2 : ℝ) ^ n := by
  rw [normFrob_sq, re_trace_conjTranspose_mul_self]

/-- `‖A‖_F² = ∑ x, ‖pauliCoeff A x‖²`. -/
theorem normFrob_sq_eq_sum_pauliCoeff {n : ℕ} (A : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    normFrob A ^ 2 = ∑ x : PauliIdx n, ‖pauliCoeff A x‖ ^ 2 := by
  rw [normFrob_sq, trace_conjTranspose_mul_self_eq_sum_pauliCoeff]
  have hre : ((2 : ℂ) ^ n * ∑ x : PauliIdx n, ((‖pauliCoeff A x‖ ^ 2 : ℝ) : ℂ)).re =
      (2 : ℝ) ^ n * ∑ x : PauliIdx n, ‖pauliCoeff A x‖ ^ 2 := by
    have h1 : ((2 : ℂ) ^ n) = (((2 : ℝ) ^ n : ℝ) : ℂ) := by push_cast; rfl
    have h2 : (∑ x : PauliIdx n, ((‖pauliCoeff A x‖ ^ 2 : ℝ) : ℂ)) =
        ((∑ x : PauliIdx n, ‖pauliCoeff A x‖ ^ 2 : ℝ) : ℂ) := by push_cast; rfl
    rw [h1, h2, ← Complex.ofReal_mul, Complex.ofReal_re]
  rw [hre]
  have h2 : (2 : ℝ) ^ n ≠ 0 := by positivity
  field_simp [h2]

/-- `‖A‖_F = √(∑ x, ‖pauliCoeff A x‖²)` (main.tex:201). -/
theorem normFrob_eq_sqrt_sum_pauliCoeff {n : ℕ} (A : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    normFrob A = Real.sqrt (∑ x : PauliIdx n, ‖pauliCoeff A x‖ ^ 2) := by
  rw [← Real.sqrt_sq (normFrob_nonneg A), normFrob_sq_eq_sum_pauliCoeff]

/-- Each Pauli coefficient is bounded in magnitude by `‖A‖_F`. -/
theorem norm_pauliCoeff_le_normFrob {n : ℕ}
    (A : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) (x : PauliIdx n) :
    ‖pauliCoeff A x‖ ≤ normFrob A := by
  rw [← Real.sqrt_sq (norm_nonneg _), normFrob_eq_sqrt_sum_pauliCoeff]
  exact Real.sqrt_le_sqrt
    (Finset.single_le_sum (f := fun y ↦ ‖pauliCoeff A y‖ ^ 2) (fun y _ ↦ sq_nonneg _)
      (Finset.mem_univ x))

@[simp]
theorem normFrob_zero {n : ℕ} :
    normFrob (0 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) = 0 := by
  simp [normFrob]

@[simp]
theorem normFrob_one {n : ℕ} :
    normFrob (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) = 1 := by
  rw [normFrob]
  have htr : (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ).trace = (((2 : ℝ) ^ n : ℝ) : ℂ) := by
    simp [Matrix.trace_one, Fintype.card_pi, Fintype.card_bool]
  rw [conjTranspose_one, one_mul, htr, Complex.ofReal_re, div_self (by positivity), Real.sqrt_one]

@[simp]
theorem normFrob_neg {n : ℕ} (A : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    normFrob (-A) = normFrob A := by
  simp [normFrob]

theorem normFrob_smul {n : ℕ} (c : ℂ) (A : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    normFrob (c • A) = ‖c‖ * normFrob A := by
  rw [← Real.sqrt_sq (normFrob_nonneg (c • A)),
    ← Real.sqrt_sq (mul_nonneg (norm_nonneg c) (normFrob_nonneg A)), mul_pow,
    normFrob_sq_eq_sum_entries, normFrob_sq_eq_sum_entries]
  congr 1
  simp only [Matrix.smul_apply, smul_eq_mul, norm_mul, mul_pow, ← Finset.mul_sum]
  ring

theorem normFrob_conjTranspose {n : ℕ} (A : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    normFrob Aᴴ = normFrob A := by
  rw [normFrob, normFrob, conjTranspose_conjTranspose, Matrix.trace_mul_comm]

theorem normFrob_eq_zero_iff {n : ℕ} (A : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    normFrob A = 0 ↔ A = 0 := by
  constructor
  · intro h
    have hsq : normFrob A ^ 2 = 0 := by rw [h]; norm_num
    rw [normFrob_sq_eq_sum_entries, div_eq_zero_iff] at hsq
    have hsum : ∑ i : Fin n → Bool, ∑ j : Fin n → Bool, ‖A i j‖ ^ 2 = 0 :=
      hsq.resolve_right (by positivity)
    ext i j
    have hi : ∑ j' : Fin n → Bool, ‖A i j'‖ ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦
        Finset.sum_nonneg fun l _ ↦ sq_nonneg _).mp hsum i (Finset.mem_univ i)
    have hij : ‖A i j‖ ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun l _ ↦ sq_nonneg _).mp hi j (Finset.mem_univ j)
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hij)
  · rintro rfl; exact normFrob_zero

/-- Triangle inequality for the normalized Frobenius norm. -/
theorem normFrob_add_le {n : ℕ} (A B : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    normFrob (A + B) ≤ normFrob A + normFrob B := by
  let _ := Matrix.frobeniusNormedAddCommGroup (m := Fin n → Bool) (n := Fin n → Bool) (α := ℂ)
  have hrel (X : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
      normFrob X = ‖X‖ / Real.sqrt ((2 : ℝ) ^ n) := by
    rw [← sq_eq_sq₀ (normFrob_nonneg X) (by positivity), div_pow,
      Real.sq_sqrt (by positivity), normFrob_sq_eq_sum_entries,
      Matrix.frobenius_norm_sq_eq_sum_normSq]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Complex.normSq_eq_norm_sq]
  rw [hrel (A + B), hrel A, hrel B, ← add_div]
  exact div_le_div_of_nonneg_right (norm_add_le A B) (Real.sqrt_nonneg _)

theorem normFrob_sub_le {n : ℕ} (A B : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    normFrob (A - B) ≤ normFrob A + normFrob B := by
  rw [sub_eq_add_neg]
  simpa [normFrob_neg] using normFrob_add_le A (-B)

/-- Left unitary invariance of `normFrob`: `‖U A‖_F = ‖A‖_F` for unitary `U`. -/
theorem normFrob_mul_unitary_left {n : ℕ}
    {U : Matrix (Fin n → Bool) (Fin n → Bool) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin n → Bool) ℂ)
    (A : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    normFrob (U * A) = normFrob A := by
  have hUU : Uᴴ * U = 1 := by
    rw [← Matrix.star_eq_conjTranspose]
    exact Matrix.mem_unitaryGroup_iff'.mp hU
  rw [normFrob, normFrob, conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Uᴴ U A,
    hUU, one_mul]

/-- Right unitary invariance of `normFrob`: `‖A U‖_F = ‖A‖_F` for unitary `U`. -/
theorem normFrob_mul_unitary_right {n : ℕ}
    (A : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)
    {U : Matrix (Fin n → Bool) (Fin n → Bool) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin n → Bool) ℂ) :
    normFrob (A * U) = normFrob A := by
  have hUstar : Uᴴ ∈ Matrix.unitaryGroup (Fin n → Bool) ℂ := by
    rw [← Matrix.star_eq_conjTranspose]
    exact Unitary.star_mem hU
  rw [← normFrob_conjTranspose (A * U), conjTranspose_mul,
    normFrob_mul_unitary_left hUstar, normFrob_conjTranspose]

/-- Every unitary matrix has normalized Frobenius norm `1`. -/
theorem normFrob_of_unitary {n : ℕ}
    {U : Matrix (Fin n → Bool) (Fin n → Bool) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin n → Bool) ℂ) :
    normFrob U = 1 := by
  rw [← mul_one U, normFrob_mul_unitary_left hU, normFrob_one]

/-- Spectral norm is nonnegative. -/
@[simp]
theorem specNorm_nonneg {n : ℕ} (A : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    0 ≤ specNorm A :=
  norm_nonneg _

/-- Relation between `specNorm` and the operator norm of `Matrix.toEuclideanCLM`. -/
theorem norm_toEuclideanCLM_eq_specNorm {n : ℕ}
    (A : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℂ) A‖ = specNorm A := by
  rw [specNorm]

theorem specNorm_sum_le {n : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    specNorm (∑ i ∈ s, f i) ≤ ∑ i ∈ s, specNorm (f i) := by
  rw [specNorm, map_sum]
  exact norm_sum_le _ _

theorem norm_toEuclideanCLM_apply_le {n : ℕ}
    (A : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) (v : EuclideanSpace ℂ (Fin n → Bool)) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℂ) A v‖ ≤ specNorm A * ‖v‖ := by
  rw [← norm_toEuclideanCLM_eq_specNorm]
  exact ContinuousLinearMap.le_opNorm _ v

theorem norm_toEuclideanCLM_unitary {n : ℕ}
    {U : Matrix (Fin n → Bool) (Fin n → Bool) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin n → Bool) ℂ) (v : EuclideanSpace ℂ (Fin n → Bool)) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℂ) U v‖ = ‖v‖ :=
  (Matrix.mem_unitaryGroup_iff_forall_norm_toEuclideanCLM U).mp hU v

@[simp]
theorem specNorm_zero {n : ℕ} :
    specNorm (0 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) = 0 := by
  simp [specNorm]

@[simp]
theorem specNorm_neg {n : ℕ} (A : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    specNorm (-A) = specNorm A := by
  simp [specNorm]

theorem specNorm_add_le {n : ℕ} (A B : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    specNorm (A + B) ≤ specNorm A + specNorm B := by
  simpa [specNorm, map_add] using
    norm_add_le (Matrix.toEuclideanCLM (𝕜 := ℂ) A) (Matrix.toEuclideanCLM (𝕜 := ℂ) B)

theorem specNorm_sub_le {n : ℕ} (A B : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    specNorm (A - B) ≤ specNorm A + specNorm B := by
  rw [sub_eq_add_neg]
  simpa [specNorm_neg] using specNorm_add_le A (-B)

theorem specNorm_smul {n : ℕ} (c : ℂ) (A : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    specNorm (c • A) = ‖c‖ * specNorm A := by
  simp [specNorm, map_smul, norm_smul]

theorem specNorm_mul_le {n : ℕ} (A B : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    specNorm (A * B) ≤ specNorm A * specNorm B := by
  simpa [specNorm, map_mul] using
    norm_mul_le (Matrix.toEuclideanCLM (𝕜 := ℂ) A) (Matrix.toEuclideanCLM (𝕜 := ℂ) B)

theorem specNorm_conjTranspose {n : ℕ} (A : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    specNorm Aᴴ = specNorm A := by
  let _ := Matrix.instL2OpNormedAddCommGroup (m := Fin n → Bool) (n := Fin n → Bool) (𝕜 := ℂ)
  simpa [specNorm, Matrix.cstar_norm_def] using Matrix.l2_opNorm_conjTranspose A

/-- Every unitary matrix has spectral norm `1`. -/
theorem specNorm_of_unitary {n : ℕ} {U : Matrix (Fin n → Bool) (Fin n → Bool) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin n → Bool) ℂ) : specNorm U = 1 := by
  rw [specNorm]
  have hiso := (Matrix.mem_unitaryGroup_iff_forall_norm_toEuclideanCLM U).mp hU
  apply le_antisymm
  · exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by rw [hiso, one_mul]
  · have hv : ‖(Cslib.Quantum.ket (0 : Fin n → Bool) : EuclideanSpace ℂ (Fin n → Bool))‖ = 1 :=
      Cslib.Quantum.norm_ket 0
    have h1 := ContinuousLinearMap.le_opNorm (Matrix.toEuclideanCLM (𝕜 := ℂ) U)
      (Cslib.Quantum.ket (0 : Fin n → Bool))
    rw [hiso, hv, mul_one] at h1
    exact h1

/-- Every Pauli operator has spectral norm `1`. -/
@[simp]
theorem specNorm_pauliOp {n : ℕ} (x : PauliIdx n) : specNorm (pauliOp x) = 1 :=
  specNorm_of_unitary (pauliOp_mem_unitaryGroup x)

/-- Spectral norm is bounded by the `ℓ¹` norm of Pauli coefficients: `‖A‖₂ ≤ ∑ x, ‖μ_x‖`. -/
theorem specNorm_le_sum_norm_pauliCoeff {n : ℕ}
    (A : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    specNorm A ≤ ∑ x : PauliIdx n, ‖pauliCoeff A x‖ := by
  conv_lhs => rw [pauli_decomposition A]
  rw [specNorm, map_sum]
  calc ‖∑ x : PauliIdx n, Matrix.toEuclideanCLM (𝕜 := ℂ) (pauliCoeff A x • pauliOp x)‖
      ≤ ∑ x : PauliIdx n, ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (pauliCoeff A x • pauliOp x)‖ :=
        norm_sum_le _ _
    _ = ∑ x : PauliIdx n, ‖pauliCoeff A x‖ := by
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        change specNorm (pauliCoeff A x • pauliOp x) = ‖pauliCoeff A x‖
        rw [specNorm_smul, specNorm_pauliOp, mul_one]

/-- Left submultiplicativity between spectral and normalized Frobenius norms:
`‖A B‖_F ≤ ‖A‖₂ ‖B‖_F`. -/
theorem normFrob_mul_le_spec_mul_frob {n : ℕ}
    (A B : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    normFrob (A * B) ≤ specNorm A * normFrob B := by
  rw [← sq_le_sq₀ (normFrob_nonneg _) (mul_nonneg (specNorm_nonneg _) (normFrob_nonneg _)),
    mul_pow, normFrob_sq_eq_sum_entries, normFrob_sq_eq_sum_entries, ← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [Finset.sum_comm, Finset.sum_comm (f := fun i j ↦ ‖B i j‖ ^ 2), Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  let col : EuclideanSpace ℂ (Fin n → Bool) := WithLp.toLp 2 (fun i ↦ B i j)
  have hcol : ‖col‖ ^ 2 = ∑ i, ‖B i j‖ ^ 2 := EuclideanSpace.norm_sq_eq col
  have hAcol : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) A col‖ ^ 2 = ∑ i, ‖(A * B) i j‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Matrix.ofLp_toEuclideanCLM]
    change ‖(A *ᵥ fun k ↦ B k j) i‖ ^ 2 = ‖(A * B) i j‖ ^ 2
    rfl
  rw [← hAcol, ← hcol, ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _)
    (ContinuousLinearMap.le_opNorm (Matrix.toEuclideanCLM (𝕜 := ℂ) A) col) 2

/-- Right submultiplicativity between normalized Frobenius and spectral norms:
`‖A B‖_F ≤ ‖A‖_F ‖B‖₂`. -/
theorem normFrob_mul_le_frob_mul_spec {n : ℕ}
    (A B : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    normFrob (A * B) ≤ normFrob A * specNorm B := by
  calc normFrob (A * B)
      = normFrob (A * B)ᴴ := (normFrob_conjTranspose _).symm
    _ = normFrob (Bᴴ * Aᴴ) := by rw [conjTranspose_mul]
    _ ≤ specNorm Bᴴ * normFrob Aᴴ := normFrob_mul_le_spec_mul_frob Bᴴ Aᴴ
    _ = normFrob A * specNorm B := by rw [specNorm_conjTranspose, normFrob_conjTranspose, mul_comm]

/-- Normalized Frobenius norm is always bounded by spectral norm: `‖A‖_F ≤ ‖A‖₂`. -/
theorem normFrob_le_specNorm {n : ℕ} (A : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    normFrob A ≤ specNorm A := by
  simpa [mul_one, normFrob_one] using normFrob_mul_le_spec_mul_frob A 1

/-- Every eigenvalue of a Hermitian matrix satisfies `|λ_i| ≤ ‖H‖₂`. -/
theorem abs_eigenvalue_le_specNorm {n : ℕ}
    {H : Matrix (Fin n → Bool) (Fin n → Bool) ℂ} (hH : H.IsHermitian) (i : Fin n → Bool) :
    |hH.eigenvalues i| ≤ specNorm H := by
  let v := hH.eigenvectorBasis i
  have hv_norm : ‖v‖ = 1 := hH.eigenvectorBasis.orthonormal.1 i
  have hmul : Matrix.toEuclideanCLM (𝕜 := ℂ) H v = (hH.eigenvalues i : ℂ) • v := by
    apply WithLp.ofLp_injective
    rw [Matrix.ofLp_toEuclideanCLM, WithLp.ofLp_smul]
    exact hH.mulVec_eigenvectorBasis i
  have hle := ContinuousLinearMap.le_opNorm (Matrix.toEuclideanCLM (𝕜 := ℂ) H) v
  rw [hmul, norm_smul, hv_norm, mul_one, mul_one, Complex.norm_real, Real.norm_eq_abs] at hle
  exact hle

/-- For Hermitian `H`, `‖H‖₂ = sup_i |λ_i|` (main.tex:203). -/
theorem specNorm_eq_sup_abs_eigenvalues {n : ℕ}
    {H : Matrix (Fin n → Bool) (Fin n → Bool) ℂ} (hH : H.IsHermitian) :
    specNorm H = (Finset.univ.sup' Finset.univ_nonempty fun i ↦ |hH.eigenvalues i|) := by
  apply le_antisymm
  · refine ContinuousLinearMap.opNorm_le_bound _
      (le_trans (abs_nonneg _) (Finset.le_sup' (fun i ↦ |hH.eigenvalues i|) (Finset.mem_univ 0)))
      fun v ↦ ?_
    set M := Finset.univ.sup' Finset.univ_nonempty fun i ↦ |hH.eigenvalues i|
    have hM : 0 ≤ M :=
      le_trans (abs_nonneg _) (Finset.le_sup' (fun i ↦ |hH.eigenvalues i|) (Finset.mem_univ 0))
    rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg hM (norm_nonneg _)), mul_pow]
    have hrepr_Hv : ∀ i, hH.eigenvectorBasis.repr (Matrix.toEuclideanCLM (𝕜 := ℂ) H v) i =
        (hH.eigenvalues i : ℂ) * hH.eigenvectorBasis.repr v i := by
      intro i
      rw [OrthonormalBasis.repr_apply_apply, OrthonormalBasis.repr_apply_apply]
      have hsym : inner ℂ (hH.eigenvectorBasis i) (Matrix.toEuclideanCLM (𝕜 := ℂ) H v) =
          inner ℂ (Matrix.toEuclideanCLM (𝕜 := ℂ) H (hH.eigenvectorBasis i)) v := by
        have hadj := Matrix.toEuclideanLin_conjTranspose_eq_adjoint H
        have hlin : ∀ w, Matrix.toEuclideanCLM (𝕜 := ℂ) H w = H.toEuclideanLin w := fun w ↦ by
          have := congrArg (fun f : EuclideanSpace ℂ (Fin n → Bool) →ₗ[ℂ] _ ↦ f w)
            (Matrix.coe_toEuclideanCLM_eq_toEuclideanLin (𝕜 := ℂ) H)
          exact this
        rw [hlin v, hlin (hH.eigenvectorBasis i)]
        have h1 := LinearMap.adjoint_inner_right (A := H.toEuclideanLin) (hH.eigenvectorBasis i) v
        rw [← hadj, hH.eq] at h1
        exact h1
      have heig : Matrix.toEuclideanCLM (𝕜 := ℂ) H (hH.eigenvectorBasis i) =
          (hH.eigenvalues i : ℂ) • hH.eigenvectorBasis i := by
        apply WithLp.ofLp_injective
        rw [Matrix.ofLp_toEuclideanCLM, WithLp.ofLp_smul]
        exact hH.mulVec_eigenvectorBasis i
      rw [hsym, heig, inner_smul_left, Complex.conj_ofReal]
    rw [← hH.eigenvectorBasis.repr.norm_map (Matrix.toEuclideanCLM (𝕜 := ℂ) H v),
      ← hH.eigenvectorBasis.repr.norm_map v, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
      Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [hrepr_Hv i, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs]
    have hi : |hH.eigenvalues i| ≤ M :=
      Finset.le_sup' (fun j ↦ |hH.eigenvalues j|) (Finset.mem_univ i)
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hi 2) (sq_nonneg _)
  · exact Finset.sup'_le _ _ fun i _ ↦ abs_eigenvalue_le_specNorm hH i

/-- For Hermitian `H`, `∑ i, λ_i² = 2ⁿ ‖H‖_F²` (main.tex:256). -/
theorem sum_eigenvalues_sq_eq_normFrob_sq {n : ℕ}
    {H : Matrix (Fin n → Bool) (Fin n → Bool) ℂ} (hH : H.IsHermitian) :
    ∑ i : Fin n → Bool, hH.eigenvalues i ^ 2 = (2 : ℝ) ^ n * normFrob H ^ 2 := by
  let U : Matrix (Fin n → Bool) (Fin n → Bool) ℂ := hH.eigenvectorUnitary
  have hu : star U * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hH.eigenvectorUnitary.prop
  have hsq : H * H =
      U * diagonal (fun i ↦ ((hH.eigenvalues i ^ 2 : ℝ) : ℂ)) * star U := by
    have hspec : H = U * diagonal (RCLike.ofReal ∘ hH.eigenvalues) * star U :=
      hH.spectral_theorem
    calc H * H
        = (U * diagonal (RCLike.ofReal ∘ hH.eigenvalues) * star U) *
          (U * diagonal (RCLike.ofReal ∘ hH.eigenvalues) * star U) := by
            conv_lhs => rw [hspec]
      _ = U * diagonal (RCLike.ofReal ∘ hH.eigenvalues) * (star U * U) *
            diagonal (RCLike.ofReal ∘ hH.eigenvalues) * star U := by simp [Matrix.mul_assoc]
      _ = U * (diagonal (RCLike.ofReal ∘ hH.eigenvalues) *
            diagonal (RCLike.ofReal ∘ hH.eigenvalues)) * star U := by
            rw [hu, mul_one]; simp [Matrix.mul_assoc]
      _ = _ := by
            rw [diagonal_mul_diagonal]
            congr 2; ext i j
            simp [diagonal, sq]
  have htr : (Hᴴ * H).trace = ∑ i : Fin n → Bool, ((hH.eigenvalues i ^ 2 : ℝ) : ℂ) := by
    rw [hH.eq, hsq, Matrix.trace_mul_cycle, hu, one_mul, trace_diagonal]
  rw [normFrob_sq, htr]
  have hre : (∑ i : Fin n → Bool, ((hH.eigenvalues i ^ 2 : ℝ) : ℂ)).re =
      ∑ i : Fin n → Bool, hH.eigenvalues i ^ 2 := by
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Complex.ofReal_re (hH.eigenvalues i ^ 2)
  rw [hre]
  have h2 : (2 : ℝ) ^ n ≠ 0 := by positivity
  field_simp [h2]

/-! ### Bell states, Bell basis, and Facts 1 & 2 -/

/-- The `n`-qubit maximally entangled state `|Φ⟩ = |Φ⁺⟩^{⊗ n}` (main.tex:196), directly reusing
`Cslib.Quantum.maxEntangled`. -/
noncomputable abbrev maxEntangledState (n : ℕ) :
    EuclideanSpace ℂ ((Fin n → Bool) × (Fin n → Bool)) :=
  Cslib.Quantum.maxEntangled (Fin n → Bool)

/-- Single-qubit Bell state `|Φ⁺⟩ = (|00⟩ + |11⟩)/√2` (`Cslib.Quantum.bell`). -/
noncomputable abbrev bellPhiPlus : EuclideanSpace ℂ (Bool × Bool) := Cslib.Quantum.bell

/-- Single-qubit Bell state `|Φ⁻⟩ = (|00⟩ - |11⟩)/√2` (main.tex:193). -/
noncomputable def bellPhiMinus : EuclideanSpace ℂ (Bool × Bool) :=
  (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • (ket (false, false) - ket (true, true))

/-- Single-qubit Bell state `|Ψ⁺⟩ = (|01⟩ + |10⟩)/√2` (main.tex:194). -/
noncomputable def bellPsiPlus : EuclideanSpace ℂ (Bool × Bool) :=
  (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • (ket (false, true) + ket (true, false))

/-- Single-qubit Bell state `|Ψ⁻⟩ = (|01⟩ - |10⟩)/√2` (main.tex:194). -/
noncomputable def bellPsiMinus : EuclideanSpace ℂ (Bool × Bool) :=
  (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • (ket (false, true) - ket (true, false))

/-- The `n`-qubit Bell basis vector `(σ_x ⊗ I) |Φ⟩` associated to Pauli index `x`. -/
noncomputable def bellBasisVec {n : ℕ} (x : PauliIdx n) :
    EuclideanSpace ℂ ((Fin n → Bool) × (Fin n → Bool)) :=
  Matrix.toEuclideanCLM (𝕜 := ℂ)
    (pauliOp x ⊗ₖ (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)) (maxEntangledState n)

/-- Inner product of `(A ⊗ I) |Φ⟩` with `(B ⊗ I) |Φ⟩` equals `Tr(Aᴴ B) / 2ⁿ`. -/
theorem inner_kronecker_one_maxEntangled {n : ℕ}
    (A B : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    inner ℂ
      (Matrix.toEuclideanCLM (𝕜 := ℂ)
        (A ⊗ₖ (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)) (maxEntangledState n))
      (Matrix.toEuclideanCLM (𝕜 := ℂ)
        (B ⊗ₖ (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)) (maxEntangledState n)) =
      (Aᴴ * B).trace / (2 : ℂ) ^ n := by
  have h1 : inner ℂ
      (Matrix.toEuclideanCLM (𝕜 := ℂ)
        (A ⊗ₖ (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)) (maxEntangledState n))
      (Matrix.toEuclideanCLM (𝕜 := ℂ)
        (B ⊗ₖ (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)) (maxEntangledState n)) =
      star (maxEntangledState n).ofLp ⬝ᵥ
        (((Aᴴ * B) ⊗ₖ (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)) *ᵥ
          (maxEntangledState n).ofLp) := by
    let M₁ := A ⊗ₖ (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)
    let M₂ := B ⊗ₖ (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)
    have hkr : M₁ᴴ * M₂ = (Aᴴ * B) ⊗ₖ (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) := by
      simp only [M₁, M₂, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
        ← Matrix.mul_kronecker_mul, mul_one]
    rw [EuclideanSpace.inner_eq_star_dotProduct, Matrix.ofLp_toEuclideanCLM,
      Matrix.ofLp_toEuclideanCLM, dotProduct_comm, Matrix.star_mulVec,
      dotProduct_mulVec, Matrix.vecMul_vecMul, hkr, ← Matrix.dotProduct_mulVec]
  rw [h1, Cslib.Quantum.star_maxEntangled_dotProduct_kronecker_mulVec_eq_trace, mul_one,
    Matrix.trace_transpose]
  simp [Fintype.card_pi, Fintype.card_bool]

/-- **Fact 2** (`fact:bell_norm`, `main.tex:224-227`): for any `n`-qubit operator `A`,
`‖(A ⊗ I_{2ⁿ}) |Φ⟩‖ = ‖A‖_F`. -/
theorem fact_bell_norm {n : ℕ} (A : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℂ)
      (A ⊗ₖ (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)) (maxEntangledState n)‖ =
      normFrob A := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (normFrob_nonneg _), normFrob_sq]
  have hinner := inner_kronecker_one_maxEntangled A A
  have hnorm : ((‖Matrix.toEuclideanCLM (𝕜 := ℂ)
      (A ⊗ₖ (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)) (maxEntangledState n)‖ ^ 2 : ℝ) : ℂ) =
      inner ℂ
        (Matrix.toEuclideanCLM (𝕜 := ℂ)
          (A ⊗ₖ (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)) (maxEntangledState n))
        (Matrix.toEuclideanCLM (𝕜 := ℂ)
          (A ⊗ₖ (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)) (maxEntangledState n)) := by
    rw [inner_self_eq_norm_sq_to_K]; push_cast; rfl
  have hre := congrArg Complex.re (hnorm.trans hinner)
  rw [Complex.ofReal_re] at hre
  rw [hre]
  have h2 : (2 : ℂ) ^ n = (((2 : ℝ) ^ n : ℝ) : ℂ) := by push_cast; rfl
  rw [h2, Complex.div_ofReal_re]

/-- The `4ⁿ` Bell states `(σ_x ⊗ I) |Φ⟩` are orthonormal. -/
theorem orthonormal_bellBasisVec (n : ℕ) : Orthonormal ℂ (bellBasisVec (n := n)) := by
  rw [orthonormal_iff_ite]
  intro x y
  rw [bellBasisVec, bellBasisVec, inner_kronecker_one_maxEntangled,
    (pauliOp_isHermitian x).eq, trace_pauliOp_mul_pauliOp]
  split_ifs
  · exact div_self (pow_ne_zero n (by norm_num))
  · simp

/-- The `n`-qubit Bell orthonormal basis `{(σ_x ⊗ I) |Φ⟩}`. -/
noncomputable def bellOrthonormalBasis (n : ℕ) :
    OrthonormalBasis (PauliIdx n) ℂ
      (EuclideanSpace ℂ ((Fin n → Bool) × (Fin n → Bool))) :=
  (basisOfLinearIndependentOfCardEqFinrank (orthonormal_bellBasisVec n).linearIndependent (by
    rw [finrank_euclideanSpace])).toOrthonormalBasis (by
    convert orthonormal_bellBasisVec n
    ext x
    simp [coe_basisOfLinearIndependentOfCardEqFinrank])

@[simp]
theorem bellOrthonormalBasis_apply {n : ℕ} (x : PauliIdx n) :
    bellOrthonormalBasis n x = bellBasisVec x := by
  simp [bellOrthonormalBasis]

/-- Amplitude of `(A ⊗ I) |Φ⟩` along Bell basis vector `x` equals `pauliCoeff A x`. -/
theorem inner_bellBasisVec_kronecker_one {n : ℕ}
    (A : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) (x : PauliIdx n) :
    inner ℂ (bellBasisVec x)
      (Matrix.toEuclideanCLM (𝕜 := ℂ)
        (A ⊗ₖ (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)) (maxEntangledState n)) =
      pauliCoeff A x := by
  rw [bellBasisVec, inner_kronecker_one_maxEntangled, (pauliOp_isHermitian x).eq,
    pauliCoeff, div_eq_inv_mul]

/-- For a unitary `U`, `(U ⊗ I) |Φ⟩` has unit norm. -/
theorem norm_kronecker_one_maxEntangled_unitary {n : ℕ}
    {U : Matrix (Fin n → Bool) (Fin n → Bool) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin n → Bool) ℂ) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℂ)
      (U ⊗ₖ (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)) (maxEntangledState n)‖ = 1 := by
  rw [fact_bell_norm, ← mul_one U, normFrob_mul_unitary_left hU, normFrob_one]

/-- The Bell-sampling probability distribution obtained by preparing `(U ⊗ I) |Φ⟩` and measuring
in the Bell orthonormal basis `bellOrthonormalBasis n`. -/
noncomputable def bellSamplingPMF {n : ℕ}
    (U : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)
    (hU : U ∈ Matrix.unitaryGroup (Fin n → Bool) ℂ) : PMF (PauliIdx n) :=
  Cslib.Quantum.measure
    ((bellOrthonormalBasis n).repr
      (Matrix.toEuclideanCLM (𝕜 := ℂ)
        (U ⊗ₖ (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)) (maxEntangledState n)))
    (by
      rw [(bellOrthonormalBasis n).repr.norm_map]
      exact norm_kronecker_one_maxEntangled_unitary hU)

/-- **Fact 1** (`fact:bell_sampling`, `main.tex:208-210`): Bell sampling on an `n`-qubit unitary
`U = ∑ x, U_x σ_x` outputs Pauli index `x` with probability `|U_x|²`. -/
theorem fact_bell_sampling {n : ℕ}
    (U : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)
    (hU : U ∈ Matrix.unitaryGroup (Fin n → Bool) ℂ) (x : PauliIdx n) :
    bellSamplingPMF U hU x = ENNReal.ofReal (‖pauliCoeff U x‖ ^ 2) := by
  rw [bellSamplingPMF, Cslib.Quantum.measure_apply]
  change ENNReal.ofReal (‖(bellOrthonormalBasis n).repr _ x‖ ^ 2) = _
  rw [OrthonormalBasis.repr_apply_apply, bellOrthonormalBasis_apply,
    inner_bellBasisVec_kronecker_one]

/-- Real-valued Bell sampling probability of Pauli `x`. -/
theorem bellSamplingPMF_toReal {n : ℕ}
    (U : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)
    (hU : U ∈ Matrix.unitaryGroup (Fin n → Bool) ℂ) (x : PauliIdx n) :
    (bellSamplingPMF U hU x).toReal = ‖pauliCoeff U x‖ ^ 2 := by
  rw [fact_bell_sampling, ENNReal.toReal_ofReal (sq_nonneg _)]

/-- Probability of sampling the identity Pauli `I` equals `|Tr(U)|² / 4ⁿ` (main.tex:252). -/
theorem bellSampling_id_prob_eq_trace {n : ℕ}
    (U : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)
    (hU : U ∈ Matrix.unitaryGroup (Fin n → Bool) ℂ) :
    (bellSamplingPMF U hU 0).toReal = ‖U.trace‖ ^ 2 / (4 : ℝ) ^ n := by
  rw [bellSamplingPMF_toReal, pauliCoeff_zero_idx, norm_mul, norm_inv, norm_pow,
    mul_pow, inv_pow, ← pow_mul, mul_comm n 2, pow_mul]
  norm_num
  ring

/-- Probability of sampling a non-identity Pauli equals `1 - ‖U_I‖²`. -/
theorem bellSampling_nonId_prob {n : ℕ}
    (U : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)
    (hU : U ∈ Matrix.unitaryGroup (Fin n → Bool) ℂ) :
    ((bellSamplingPMF U hU).toOuterMeasure {x : PauliIdx n | x ≠ 0}).toReal =
      1 - (bellSamplingPMF U hU 0).toReal := by
  have hsum : ∑ x : PauliIdx n, (bellSamplingPMF U hU x).toReal = 1 := by
    have h1 := (bellSamplingPMF U hU).tsum_coe
    rw [tsum_fintype] at h1
    have hne : ∀ x : PauliIdx n, bellSamplingPMF U hU x ≠ ⊤ := fun x ↦ by
      rw [fact_bell_sampling]; exact ENNReal.ofReal_ne_top
    have h2 := congrArg ENNReal.toReal h1
    rw [ENNReal.toReal_sum (fun x _ ↦ hne x), ENNReal.toReal_one] at h2
    exact h2
  have houter : (bellSamplingPMF U hU).toOuterMeasure {x : PauliIdx n | x ≠ 0} =
      ∑ x ∈ Finset.univ.erase (0 : PauliIdx n), bellSamplingPMF U hU x := by
    rw [PMF.toOuterMeasure_apply_fintype]
    simp only [Set.indicator_apply, Set.mem_ofPred_eq, ← Finset.sum_filter]
    congr 1
    ext x
    simp
  rw [houter, ENNReal.toReal_sum (fun x _ ↦ by
    rw [fact_bell_sampling]; exact ENNReal.ofReal_ne_top)]
  have herase := Finset.add_sum_erase Finset.univ (fun x ↦ (bellSamplingPMF U hU x).toReal)
    (Finset.mem_univ (0 : PauliIdx n))
  linarith

end Papers.arxiv_2509_07937
