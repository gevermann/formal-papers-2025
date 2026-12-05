module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrii Kurkin, Kevin Shen, Susanne Pielawa,
   Hao Wang, Vedran Dunjko, "Note on the Universality of Parameterized IQP Circuits with Hidden
   Units for Generating Probability Distributions", arXiv:2504.05997,
   https://arxiv.org/abs/2504.05997. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Circuit.Quantum.Basic
public import CslibFrontier.Foundations.Data.BitString.Basic
public import CslibFrontier.Foundations.Data.BitString.Sign
public import CslibFrontier.Foundations.Quantum.DensityMatrix
public import CslibFrontier.Foundations.Quantum.POVM.Density
public import CslibFrontier.Foundations.Quantum.PauliTwirl
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Data.Set.Card

import CslibFrontier.Foundations.BooleanAnalysis.HadamardRectangles
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Parameterized IQP Circuits with Hidden Units: Definitions and Model Equivalence

This module formalizes Section 2 (`Preliminaries`, `main.tex`,
`arXiv:2504.05997`) together with the structural circuit and state definitions used throughout
the paper:

* **Definition 1** (`main.tex:97-105`): parameterized IQP circuits built from Pauli-`X`
  exponential gates `exp(i θ_j X_j)` (`iqpPauliXCircuit`) and the equivalent three-layer
  Hadamard–diagonal–Hadamard representation `H^{⊗ n} D(θ) H^{⊗ n}` (`iqpThreeLayerCircuit`),
  together with complete bidirectional equivalence theorems (`iqpPauliXCircuit_matrix_eq_threeLayer`
  and `exists_iqpPauliXCircuit_eq_threeLayer`).
* **Definition 2** (`main.tex:110-112`): parameterized IQP circuits with hidden units obtained by
  tracing out a subset of qubits (`iqpSubsetMarginal`, `iqpHiddenMarginal`,
  `iqpHiddenReducedDensity`, `iqpPreHadamardReducedDensity`), proved equivalent to measuring the
  partial-traced reduced density matrix in the computational basis.
* **Definition 3** (`main.tex:115-120`): `k`-sparse probability distributions (`IsKSparse`) and
  `k`-sparse probability vectors (`IsProbVec`, `IsKSparseVec`).
* **Uniform-magnitude (UMA) states** (`main.tex:191, 208, 215`): Pauli-`X` basis states
  `pauliXBasisKet`, phase-parameterized states `umaState`, and the uniform-magnitude predicate
  `IsUMA`.
-/

public section

namespace Papers.arxiv_2504_05997

open Cslib.Quantum Cslib.BitString Matrix Finset
open scoped Kronecker ComplexOrder

/-! ### Bitstring splitting and Hadamard layer -/

/-- Canonical equivalence splitting an `(m + n)`-bit string into its `m`-bit hidden prefix and
`n`-bit visible suffix. -/
def bitSplitEquiv (m n : ℕ) :
    (Fin (m + n) → Bool) ≃ (Fin m → Bool) × (Fin n → Bool) where
  toFun z := (fstBits z, sndBits z)
  invFun p := Fin.append p.1 p.2
  left_inv z := append_fstBits_sndBits z
  right_inv p := Prod.ext (fstBits_append p.1 p.2) (sndBits_append p.1 p.2)

@[simp]
theorem bitSplitEquiv_apply (m n : ℕ) (z : Fin (m + n) → Bool) :
    bitSplitEquiv m n z = (fstBits z, sndBits z) := by
  rfl

@[simp]
theorem bitSplitEquiv_symm_apply (m n : ℕ) (x : Fin m → Bool) (y : Fin n → Bool) :
    (bitSplitEquiv m n).symm (x, y) = Fin.append x y := by
  rfl

/-- Combine phase parameters `θ : (Fin m → Bool) → (Fin n → Bool) → ℝ` on hidden and visible
registers into a phase function on `Fin (m + n) → Bool`. -/
def combinePhases {m n : ℕ} (θ : (Fin m → Bool) → (Fin n → Bool) → ℝ) :
    (Fin (m + n) → Bool) → ℝ :=
  fun z ↦ θ (fstBits z) (sndBits z)

@[simp]
theorem combinePhases_append {m n : ℕ} (θ : (Fin m → Bool) → (Fin n → Bool) → ℝ)
    (x : Fin m → Bool) (y : Fin n → Bool) :
    combinePhases θ (Fin.append x y) = θ x y := by
  simp [combinePhases, fstBits_append, sndBits_append]

/-- Embedding a single wire `i : Fin n` as a 1-qubit wire map `Fin 1 ↪ Fin n`. -/
def singleWire {n : ℕ} (i : Fin n) : Fin 1 ↪ Fin n :=
  ⟨fun _ ↦ i, fun a b _ ↦ Subsingleton.elim a b⟩

@[simp]
theorem singleWire_apply {n : ℕ} (i : Fin n) (a : Fin 1) : singleWire i a = i := by
  rfl

/-- A gate acting on all `n` qubits in order. -/
def fullPlacedGate {n : ℕ} (U : Gate n) : PlacedGate n :=
  ⟨n, U, Function.Embedding.refl (Fin n)⟩

@[simp]
theorem fullPlacedGate_matrix {n : ℕ} (U : Gate n) :
    (fullPlacedGate U).matrix = U := by
  apply Subtype.ext
  ext y x
  rw [PlacedGate.matrix_apply]
  split_ifs with h
  · rfl
  · exfalso
    apply h
    intro j hj
    exact (hj ⟨j, rfl⟩).elim

/-- The single-qubit Hadamard gate placed on wire `i`. -/
noncomputable def hadamardAt {n : ℕ} (i : Fin n) : PlacedGate n :=
  ⟨1, Gate.hadamard, singleWire i⟩

private theorem hadamardAt_matrix_apply {n : ℕ} (i : Fin n) (y x : Fin n → Bool) :
    (hadamardAt i).matrix.val y x =
      if ∀ j, j ≠ i → y j = x j then
        (signVal (y i && x i) : ℂ) * ((Real.sqrt 2)⁻¹ : ℝ)
      else 0 := by
  classical
  rw [PlacedGate.matrix_apply]
  split_ifs with h1 h2 h3
  · change (Gate.hadamard : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ)
        (y ∘ singleWire i) (x ∘ singleWire i) = _
    rw [Gate.hadamard_apply]
    simp only [Function.comp_apply, singleWire_apply]
    cases y i <;> cases x i <;> simp [signVal_false, signVal_true]
  · exfalso
    exact h2 fun j hj ↦ h1 j fun ⟨a, ha⟩ ↦ hj ha.symm
  · exfalso
    exact h1 fun j hj ↦ h3 j fun hji ↦ hj ⟨(0 : Fin 1), hji.symm⟩
  · rfl

/-- The `n`-qubit Hadamard layer `H^{⊗ n}` realized as a `Cslib.Quantum.Circuit n` applying one
single-qubit Hadamard gate to each wire. -/
noncomputable def hadamardLayer (n : ℕ) : Circuit n :=
  (List.finRange n).map hadamardAt

private theorem hadamardSublayer_matrix_apply {n : ℕ} (l : List (Fin n)) (hl : l.Nodup)
    (y x : Fin n → Bool) :
    (Circuit.matrix (l.map hadamardAt)).val y x =
      if ∀ j, j ∉ l → y j = x j then
        (∏ i ∈ l.toFinset, (signVal (y i && x i) : ℂ)) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ l.length
      else 0 := by
  classical
  induction l generalizing y x with
  | nil =>
    simp only [List.map_nil, Circuit.matrix_nil, Submonoid.coe_one, Matrix.one_apply,
      List.not_mem_nil, not_false_eq_true, forall_const, List.toFinset_nil, Finset.prod_empty,
      List.length_nil, pow_zero, mul_one]
    exact if_congr funext_iff rfl rfl
  | cons i l ih =>
    rw [List.nodup_cons] at hl
    rcases hl with ⟨hi, hnodup⟩
    simp only [List.map_cons, Circuit.matrix_cons, Submonoid.coe_mul, Matrix.mul_apply]
    let z₀ : Fin n → Bool := Function.update x i (y i)
    have hsum :
        (∑ z : Fin n → Bool,
          (Circuit.matrix (l.map hadamardAt)).val y z * (hadamardAt i).matrix.val z x) =
          (Circuit.matrix (l.map hadamardAt)).val y z₀ * (hadamardAt i).matrix.val z₀ x := by
      refine Finset.sum_eq_single z₀ ?_ (by simp)
      intro z _ hz
      by_cases hagree : ∀ j, j ≠ i → z j = x j
      · have hzi : z i ≠ y i := by
          intro hEq
          apply hz
          funext j
          by_cases hji : j = i
          · subst hji; simp [z₀, hEq]
          · simp [z₀, hji, hagree j hji]
        have hl0 : (Circuit.matrix (l.map hadamardAt)).val y z = 0 := by
          rw [ih hnodup y z, ite_eq_right]
          intro hall
          exact (hzi (hall i hi).symm).elim
        rw [hl0, zero_mul]
      · rw [hadamardAt_matrix_apply, ite_eq_right (fun h ↦ (hagree h).elim), mul_zero]
    rw [hsum, ih hnodup y z₀, hadamardAt_matrix_apply]
    have hz₀_off : ∀ j, j ≠ i → z₀ j = x j := fun j hj ↦ by simp [z₀, hj]
    rw [ite_eq_left_of_eq_true _ _ (eq_true hz₀_off)]
    have hcond : (∀ j, j ∉ l → y j = z₀ j) ↔ (∀ j, j ∉ i :: l → y j = x j) := by
      constructor
      · intro h j hj
        have hji : j ≠ i := fun hEq ↦ hj (by simp [hEq])
        have hjl : j ∉ l := fun hmem ↦ hj (by simp [hmem])
        simpa [z₀, hji] using h j hjl
      · intro h j hjl
        by_cases hji : j = i
        · subst hji; simp [z₀]
        · simpa [z₀, hji] using h j (by simp [hji, hjl])
    rw [if_congr hcond rfl rfl]
    split_ifs with h
    · have hprod : ∏ k ∈ l.toFinset, (signVal (y k && z₀ k) : ℂ) =
          ∏ k ∈ l.toFinset, (signVal (y k && x k) : ℂ) := by
        refine Finset.prod_congr rfl fun k hk ↦ ?_
        have hki : k ≠ i := fun hEq ↦ hi (hEq ▸ List.mem_toFinset.mp hk)
        simp [z₀, hki]
      rw [hprod, List.toFinset_cons, Finset.prod_insert (by simpa using hi), List.length_cons,
        pow_succ]
      simp only [z₀, Function.update_self]
      ring
    · rw [zero_mul]

private theorem prod_signVal_and_eq_signVal_dotProduct {n : ℕ} (y x : Fin n → Bool) :
    ∏ i : Fin n, (signVal (y i && x i) : ℂ) = (signVal (y ⬝ᵥ x) : ℂ) := by
  have hreal : ∏ i : Fin n, signVal (y i && x i) = signVal (y ⬝ᵥ x) := by
    change ∏ i : Fin n, signVal (y i && x i) = signVal (∑ i : Fin n, y i * x i)
    have hmul : ∀ a b : Bool, a * b = (a && b) := fun a b ↦ rfl
    have hadd : ∀ a b : Bool, a + b = (a ^^ b) := fun a b ↦ rfl
    suffices ∀ s : Finset (Fin n),
        ∏ i ∈ s, signVal (y i && x i) = signVal (∑ i ∈ s, y i * x i) from this Finset.univ
    intro s
    induction s using Finset.cons_induction with
    | empty =>
      rw [Finset.prod_empty, Finset.sum_empty]
      change (1 : ℝ) = signVal false
      rw [signVal_false]
    | cons a s ha ih =>
      rw [Finset.prod_cons, Finset.sum_cons, hadd, signVal_xor, ih, hmul]
  exact_mod_cast hreal

/-- Explicit Walsh–Hadamard matrix entries of the `n`-qubit Hadamard layer:
`(H^{⊗ n})_{y, x} = 2^{-n/2} (-1)^{y · x}`. -/
theorem hadamardLayer_matrix_apply (n : ℕ) (y x : Fin n → Bool) :
    (hadamardLayer n).matrix.val y x =
      (((Real.sqrt (2 ^ n))⁻¹ : ℝ) : ℂ) * (signVal (y ⬝ᵥ x) : ℂ) := by
  rw [hadamardLayer, hadamardSublayer_matrix_apply (List.finRange n) (List.nodup_finRange n)]
  have hmem : ∀ j : Fin n, j ∉ List.finRange n → y j = x j := fun j hj ↦
    (hj (List.mem_finRange j)).elim
  rw [ite_eq_left_of_eq_true _ _ (eq_true hmem), List.toFinset_finRange, List.length_finRange,
    prod_signVal_and_eq_signVal_dotProduct]
  have hsqrt_pow : Real.sqrt 2 ^ n = Real.sqrt (2 ^ n) := by
    symm
    rw [Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity), ← pow_mul, mul_comm n 2, pow_mul,
      Real.sq_sqrt (by norm_num)]
  have hpow : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ n = (((Real.sqrt (2 ^ n))⁻¹ : ℝ) : ℂ) := by
    rw [← Complex.ofReal_pow, inv_pow, hsqrt_pow]
  rw [hpow, mul_comm]

/-- The Hadamard layer matrix is Hermitian: `(H^{⊗ n})ᴴ = H^{⊗ n}`. -/
theorem hadamardLayer_matrix_isHermitian (n : ℕ) :
    (hadamardLayer n).matrix.val.IsHermitian := by
  ext y x
  rw [conjTranspose_apply, hadamardLayer_matrix_apply, hadamardLayer_matrix_apply]
  simp [Complex.conj_ofReal, dotProduct_comm]

/-- The Hadamard layer is involutive: `H^{⊗ n} * H^{⊗ n} = 1`. -/
@[simp]
theorem hadamardLayer_matrix_mul_self (n : ℕ) :
    (hadamardLayer n).matrix * (hadamardLayer n).matrix = 1 := by
  apply Subtype.ext
  have hmem := (hadamardLayer n).matrix.2
  rw [Matrix.mem_unitaryGroup_iff] at hmem
  simpa [star_eq_conjTranspose, (hadamardLayer_matrix_isHermitian n).eq] using hmem

/-- Reindexed `(m + n)`-qubit Hadamard layer factors as the Kronecker product
`H^{⊗ m} ⊗ H^{⊗ n}`. -/
theorem hadamardLayer_add_submatrix (m n : ℕ) :
    (hadamardLayer (m + n)).matrix.val.submatrix
        (bitSplitEquiv m n).symm (bitSplitEquiv m n).symm =
      (hadamardLayer m).matrix.val ⊗ₖ (hadamardLayer n).matrix.val := by
  ext ⟨x, y⟩ ⟨x', y'⟩
  simp only [submatrix_apply, bitSplitEquiv_symm_apply, kroneckerMap_apply,
    hadamardLayer_matrix_apply]
  have hdot : Fin.append x y ⬝ᵥ Fin.append x' y' = (x ⬝ᵥ x' ^^ y ⬝ᵥ y') := by
    change ∑ i : Fin (m + n), Fin.append x y i * Fin.append x' y' i =
      (∑ i : Fin m, x i * x' i) + (∑ j : Fin n, y j * y' j)
    rw [Fin.sum_univ_add]
    congr 1
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [Fin.append_left]
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp [Fin.append_right]
  have hsqrt : (Real.sqrt (2 ^ (m + n)))⁻¹ = (Real.sqrt (2 ^ m))⁻¹ * (Real.sqrt (2 ^ n))⁻¹ := by
    rw [pow_add, Real.sqrt_mul (by positivity), mul_inv]
  rw [hdot, signVal_xor, hsqrt]
  push_cast
  ring

/-- The Hadamard layer conjugates `Z^a` to `X^a`: `H^{⊗ n} Z^a H^{⊗ n} = X^a`. -/
theorem hadamardLayer_conj_pauliZPow (n : ℕ) (a : Fin n → Bool) :
    (hadamardLayer n).matrix.val * pauliZPow a * (hadamardLayer n).matrix.val = pauliXPow a := by
  ext y x
  rw [Matrix.mul_apply]
  have hinner : ∀ z : Fin n → Bool,
      ((hadamardLayer n).matrix.val * pauliZPow a) y z =
        (hadamardLayer n).matrix.val y z * (signVal (a ⬝ᵥ z) : ℂ) := by
    intro z
    rw [Matrix.mul_apply, Finset.sum_eq_single z
      (fun w _ hw ↦ by rw [pauliZPow_apply, ite_eq_right (fun h ↦ (hw h).elim), mul_zero])
      (by simp)]
    rw [pauliZPow_apply]
    simp only [↓reduceIte]
  simp_rw [hinner, hadamardLayer_matrix_apply]
  have hscale :
      (((Real.sqrt (2 ^ n))⁻¹ : ℝ) : ℂ) * (((Real.sqrt (2 ^ n))⁻¹ : ℝ) : ℂ) =
        ((2 ^ n : ℝ) : ℂ)⁻¹ := by
    rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by positivity), Complex.ofReal_inv]
  have hterm : ∀ z : Fin n → Bool,
      (((Real.sqrt (2 ^ n))⁻¹ : ℝ) : ℂ) * (signVal (y ⬝ᵥ z) : ℂ) * (signVal (a ⬝ᵥ z) : ℂ) *
        ((((Real.sqrt (2 ^ n))⁻¹ : ℝ) : ℂ) * (signVal (z ⬝ᵥ x) : ℂ)) =
      ((2 ^ n : ℝ) : ℂ)⁻¹ *
        ((signVal ((y + a) ⬝ᵥ z) : ℂ) * (signVal (x ⬝ᵥ z) : ℂ)) := by
    intro z
    have hya : (signVal ((y + a) ⬝ᵥ z) : ℂ) =
        (signVal (y ⬝ᵥ z) : ℂ) * (signVal (a ⬝ᵥ z) : ℂ) := by
      rw [add_dotProduct]
      exact_mod_cast signVal_xor (y ⬝ᵥ z) (a ⬝ᵥ z)
    rw [hya, dotProduct_comm z x, ← hscale]
    ring
  simp_rw [hterm, ← Finset.mul_sum]
  have horth := sum_signVal_dotProduct_mul_signVal_dotProduct (y + a) x
  have horthC :
      (∑ z : Fin n → Bool, (signVal ((y + a) ⬝ᵥ z) : ℂ) * (signVal (x ⬝ᵥ z) : ℂ)) =
        if y + a = x then ((2 ^ n : ℝ) : ℂ) else 0 := by
    have hcast :
        (∑ z : Fin n → Bool, (signVal ((y + a) ⬝ᵥ z) : ℂ) * (signVal (x ⬝ᵥ z) : ℂ)) =
          ((∑ z : Fin n → Bool, signVal ((y + a) ⬝ᵥ z) * signVal (x ⬝ᵥ z) : ℝ) : ℂ) := by
      push_cast; rfl
    rw [hcast, horth, Fintype.card_fin]
    split_ifs <;> simp
  rw [horthC, pauliXPow_apply]
  by_cases h : x = y + a
  · subst h
    simp
  · have h' : y + a ≠ x := Ne.symm h
    simp [h, h']

/-- The Hadamard layer conjugates `X^a` to `Z^a`: `H^{⊗ n} X^a H^{⊗ n} = Z^a`. -/
theorem hadamardLayer_conj_pauliXPow (n : ℕ) (a : Fin n → Bool) :
    (hadamardLayer n).matrix.val * pauliXPow a * (hadamardLayer n).matrix.val = pauliZPow a := by
  have hHH : (hadamardLayer n).matrix.val * (hadamardLayer n).matrix.val = 1 :=
    congrArg Subtype.val (hadamardLayer_matrix_mul_self n)
  rw [← hadamardLayer_conj_pauliZPow n a]
  calc
    (hadamardLayer n).matrix.val *
        ((hadamardLayer n).matrix.val * pauliZPow a * (hadamardLayer n).matrix.val) *
        (hadamardLayer n).matrix.val
      = ((hadamardLayer n).matrix.val * (hadamardLayer n).matrix.val) *
          pauliZPow a *
          ((hadamardLayer n).matrix.val * (hadamardLayer n).matrix.val) := by
          simp only [Matrix.mul_assoc]
    _ = pauliZPow a := by rw [hHH, Matrix.one_mul, Matrix.mul_one]

/-! ### Definition 1: Parameterized IQP circuits and three-layer equivalence -/

/-- Diagonal phase unitary `D(θ) = diag(e^{i θ_z})` on `n` qubits. -/
noncomputable def diagonalPhaseGate {n : ℕ} (θ : (Fin n → Bool) → ℝ) : Gate n :=
  ⟨Matrix.diagonal fun z ↦ Complex.exp (Complex.I * (θ z : ℂ)), by
    rw [Matrix.mem_unitaryGroup_iff]
    ext y x
    rw [star_eq_conjTranspose, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal,
      Matrix.diagonal_apply, Matrix.one_apply]
    split_ifs with h
    · rw [Pi.star_apply, Complex.star_def, ← Complex.exp_conj]
      simp [Complex.conj_ofReal, ← Complex.exp_add]
    · rfl⟩

@[simp]
theorem diagonalPhaseGate_apply {n : ℕ} (θ : (Fin n → Bool) → ℝ) (y x : Fin n → Bool) :
    (diagonalPhaseGate θ).val y x =
      if y = x then Complex.exp (Complex.I * (θ x : ℂ)) else 0 := by
  change Matrix.diagonal (fun z ↦ Complex.exp (Complex.I * (θ z : ℂ))) y x = _
  rw [Matrix.diagonal_apply]
  split_ifs with h <;> simp [h]

theorem diagonalPhaseGate_mul {n : ℕ} (θ φ : (Fin n → Bool) → ℝ) :
    diagonalPhaseGate θ * diagonalPhaseGate φ = diagonalPhaseGate (fun z ↦ θ z + φ z) := by
  apply Subtype.ext
  ext y x
  simp only [Submonoid.coe_mul]
  change (Matrix.diagonal (fun z ↦ Complex.exp (Complex.I * (θ z : ℂ))) *
      Matrix.diagonal (fun z ↦ Complex.exp (Complex.I * (φ z : ℂ)))) y x =
    Matrix.diagonal (fun z ↦ Complex.exp (Complex.I * ((θ z + φ z : ℝ) : ℂ))) y x
  rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply, Matrix.diagonal_apply]
  split_ifs with h
  · push_cast
    rw [mul_add, Complex.exp_add]
  · rfl

private theorem exp_pauliXPow_eq_conj_diagonal {n : ℕ} (a : Fin n → Bool) (θ : ℝ) :
    NormedSpace.exp ((Complex.I * (θ : ℂ)) • pauliXPow a) =
      (hadamardLayer n).matrix.val *
        (diagonalPhaseGate (fun z ↦ θ * signVal (a ⬝ᵥ z))).val *
        (hadamardLayer n).matrix.val := by
  have hHH : (hadamardLayer n).matrix.val * (hadamardLayer n).matrix.val = 1 :=
    congrArg Subtype.val (hadamardLayer_matrix_mul_self n)
  have hunit : IsUnit (hadamardLayer n).matrix.val :=
    isUnit_iff_exists_inv.mpr ⟨_, hHH⟩
  have hinv : (hadamardLayer n).matrix.val⁻¹ = (hadamardLayer n).matrix.val :=
    Matrix.inv_eq_right_inv hHH
  have hconj : (Complex.I * (θ : ℂ)) • pauliXPow a =
      (hadamardLayer n).matrix.val *
        ((Complex.I * (θ : ℂ)) • pauliZPow a) *
        (hadamardLayer n).matrix.val⁻¹ := by
    rw [hinv, Matrix.mul_smul, Matrix.smul_mul, hadamardLayer_conj_pauliZPow]
  rw [hconj, Matrix.exp_conj _ _ hunit, hinv]
  congr 2
  have hdiag : (Complex.I * (θ : ℂ)) • pauliZPow a =
      Matrix.diagonal fun z ↦ Complex.I * ((θ * signVal (a ⬝ᵥ z) : ℝ) : ℂ) := by
    ext y x
    rw [Matrix.smul_apply, pauliZPow_apply, Matrix.diagonal_apply, smul_eq_mul]
    split_ifs with h
    · subst h; push_cast; ring
    · simp
  rw [hdiag, Matrix.exp_diagonal]
  ext y x
  simp only [Matrix.diagonal_apply, diagonalPhaseGate_apply]
  split_ifs with h
  · subst h
    rw [Pi.exp_def, Complex.exp_eq_exp_ℂ]
  · rfl

/-- Single parameterized IQP Pauli-`X` gate `exp(i θ X^a)` on `n` qubits (Definition 1,
`main.tex:102`), where `X^a = pauliXPow a` is the tensor product of Pauli `X` operators on the
subset `{i | a i = true}`. -/
noncomputable def iqpPauliXGate {n : ℕ} (a : Fin n → Bool) (θ : ℝ) : Gate n :=
  ⟨NormedSpace.exp ((Complex.I * (θ : ℂ)) • pauliXPow a), by
    rw [exp_pauliXPow_eq_conj_diagonal]
    exact (unitaryGroup (Fin n → Bool) ℂ).mul_mem
      ((unitaryGroup (Fin n → Bool) ℂ).mul_mem (hadamardLayer n).matrix.2
        (diagonalPhaseGate (fun z ↦ θ * signVal (a ⬝ᵥ z))).2) (hadamardLayer n).matrix.2⟩

/-- Conjugation formula for a single Pauli-`X` IQP gate:
`exp(i θ X^a) = H^{⊗ n} D(z ↦ θ (-1)^{a · z}) H^{⊗ n}`. -/
theorem iqpPauliXGate_eq_conj_diagonal {n : ℕ} (a : Fin n → Bool) (θ : ℝ) :
    iqpPauliXGate a θ =
      (hadamardLayer n).matrix * diagonalPhaseGate (fun z ↦ θ * signVal (a ⬝ᵥ z)) *
        (hadamardLayer n).matrix := by
  apply Subtype.ext
  exact exp_pauliXPow_eq_conj_diagonal a θ

/-- **Definition 1** (`main.tex:97-105`): a parameterized IQP circuit on `n` qubits specified by a
finite sequence of gates `exp(i θ_j X^{a_j})`. -/
noncomputable def iqpPauliXCircuit {n : ℕ} (gates : List ((Fin n → Bool) × ℝ)) : Circuit n :=
  gates.map fun g ↦ fullPlacedGate (iqpPauliXGate g.1 g.2)

/-- Three-layer Hadamard–diagonal–Hadamard IQP circuit `H^{⊗ n} D(θ) H^{⊗ n}`
(`main.tex:107-108`). -/
noncomputable def iqpThreeLayerCircuit {n : ℕ} (θ : (Fin n → Bool) → ℝ) : Circuit n :=
  hadamardLayer n ++ [fullPlacedGate (diagonalPhaseGate θ)] ++ hadamardLayer n

/-- Matrix of `iqpThreeLayerCircuit θ` equals `H^{⊗ n} D(θ) H^{⊗ n}`. -/
theorem iqpThreeLayerCircuit_matrix {n : ℕ} (θ : (Fin n → Bool) → ℝ) :
    (iqpThreeLayerCircuit θ).matrix =
      (hadamardLayer n).matrix * diagonalPhaseGate θ * (hadamardLayer n).matrix := by
  simp [iqpThreeLayerCircuit, Circuit.matrix_append, mul_assoc]

/-- Forward direction of the Definition 1 equivalence (`main.tex:107-108`): every sequence of
parameterized Pauli-`X` gates `exp(i θ_j X^{a_j})` has the same unitary matrix as a three-layer
IQP circuit `H^{⊗ n} D(φ) H^{⊗ n}` with `φ(z) = ∑_j θ_j (-1)^{a_j · z}`. -/
theorem iqpPauliXCircuit_matrix_eq_threeLayer {n : ℕ} (gates : List ((Fin n → Bool) × ℝ)) :
    (iqpPauliXCircuit gates).matrix =
      (iqpThreeLayerCircuit (fun z ↦ (gates.map fun g ↦ g.2 * signVal (g.1 ⬝ᵥ z)).sum)).matrix := by
  rw [iqpThreeLayerCircuit_matrix]
  induction gates with
  | nil =>
    have hdiag0 : diagonalPhaseGate (fun _ : Fin n → Bool ↦ (0 : ℝ)) = 1 := by
      apply Subtype.ext
      ext y x
      simp [diagonalPhaseGate_apply, Matrix.one_apply]
    simp [iqpPauliXCircuit, hdiag0, hadamardLayer_matrix_mul_self]
  | cons g gs ih =>
    have hcons : (iqpPauliXCircuit (g :: gs)).matrix =
        (iqpPauliXCircuit gs).matrix * iqpPauliXGate g.1 g.2 := by
      simp [iqpPauliXCircuit, Circuit.matrix_cons, fullPlacedGate_matrix]
    rw [hcons, ih, iqpPauliXGate_eq_conj_diagonal]
    simp only [List.map_cons, List.sum_cons]
    calc
      (hadamardLayer n).matrix *
          diagonalPhaseGate (fun z ↦ (List.map (fun g ↦ g.2 * signVal (g.1 ⬝ᵥ z)) gs).sum) *
          (hadamardLayer n).matrix *
          ((hadamardLayer n).matrix * diagonalPhaseGate (fun z ↦ g.2 * signVal (g.1 ⬝ᵥ z)) *
            (hadamardLayer n).matrix)
        = (hadamardLayer n).matrix *
            diagonalPhaseGate (fun z ↦ (List.map (fun g ↦ g.2 * signVal (g.1 ⬝ᵥ z)) gs).sum) *
            ((hadamardLayer n).matrix * (hadamardLayer n).matrix) *
            diagonalPhaseGate (fun z ↦ g.2 * signVal (g.1 ⬝ᵥ z)) *
            (hadamardLayer n).matrix := by simp only [mul_assoc]
      _ = (hadamardLayer n).matrix *
            (diagonalPhaseGate (fun z ↦ (List.map (fun g ↦ g.2 * signVal (g.1 ⬝ᵥ z)) gs).sum) *
              diagonalPhaseGate (fun z ↦ g.2 * signVal (g.1 ⬝ᵥ z))) *
            (hadamardLayer n).matrix := by
            rw [hadamardLayer_matrix_mul_self, mul_one]; simp only [mul_assoc]
      _ = (hadamardLayer n).matrix *
            diagonalPhaseGate
              (fun z ↦ g.2 * signVal (g.1 ⬝ᵥ z) +
                (List.map (fun g ↦ g.2 * signVal (g.1 ⬝ᵥ z)) gs).sum) *
            (hadamardLayer n).matrix := by
            rw [diagonalPhaseGate_mul]
            have hfn :
                (fun z ↦ (List.map (fun g ↦ g.2 * signVal (g.1 ⬝ᵥ z)) gs).sum +
                  g.2 * signVal (g.1 ⬝ᵥ z)) =
                (fun z ↦ g.2 * signVal (g.1 ⬝ᵥ z) +
                  (List.map (fun g ↦ g.2 * signVal (g.1 ⬝ᵥ z)) gs).sum) :=
              funext fun z ↦ add_comm _ _
            rw [hfn]

private lemma list_sum_map_toList {α : Type*} (s : Finset α) (f : α → ℝ) :
    (s.toList.map f).sum = ∑ a ∈ s, f a := by
  change (Multiset.map f (s.toList : Multiset α)).sum = ∑ a ∈ s, f a
  rw [Finset.coe_toList]
  rfl

/-- Converse direction of the Definition 1 equivalence (`main.tex:107-108`): every three-layer IQP
circuit `H^{⊗ n} D(θ) H^{⊗ n}` is realized identically by a finite sequence of Pauli-`X`
exponential gates `exp(i α_a X^a)` via the inverse Walsh–Hadamard transform
`α_a = 2^{-n} ∑_z θ(z) (-1)^{a · z}`. -/
theorem exists_iqpPauliXCircuit_eq_threeLayer {n : ℕ} (θ : (Fin n → Bool) → ℝ) :
    ∃ gates : List ((Fin n → Bool) × ℝ),
      (iqpPauliXCircuit gates).matrix = (iqpThreeLayerCircuit θ).matrix := by
  let α : (Fin n → Bool) → ℝ :=
    fun a ↦ (2 ^ n : ℝ)⁻¹ * ∑ z : Fin n → Bool, θ z * signVal (a ⬝ᵥ z)
  let gates : List ((Fin n → Bool) × ℝ) := (Finset.univ.toList).map fun a ↦ (a, α a)
  refine ⟨gates, ?_⟩
  rw [iqpPauliXCircuit_matrix_eq_threeLayer]
  congr 2
  funext z
  have hsum :
      (gates.map fun g ↦ g.2 * signVal (g.1 ⬝ᵥ z)).sum =
        ∑ a : Fin n → Bool, α a * signVal (a ⬝ᵥ z) := by
    simp only [gates, List.map_map, Function.comp_def]
    exact list_sum_map_toList Finset.univ (fun a ↦ α a * signVal (a ⬝ᵥ z))
  rw [hsum]
  calc
    ∑ a : Fin n → Bool, α a * signVal (a ⬝ᵥ z)
      = (2 ^ n : ℝ)⁻¹ * ∑ a : Fin n → Bool, ∑ w : Fin n → Bool,
          θ w * (signVal (w ⬝ᵥ a) * signVal (z ⬝ᵥ a)) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          simp only [α, Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun w _ ↦ ?_
          rw [dotProduct_comm a w, dotProduct_comm a z]
          ring
    _ = (2 ^ n : ℝ)⁻¹ * ∑ w : Fin n → Bool,
          θ w * ∑ a : Fin n → Bool, signVal (w ⬝ᵥ a) * signVal (z ⬝ᵥ a) := by
          rw [Finset.sum_comm]
          congr 1
          refine Finset.sum_congr rfl fun w _ ↦ (Finset.mul_sum _ _ _).symm
    _ = (2 ^ n : ℝ)⁻¹ * ∑ w : Fin n → Bool, θ w * (if w = z then (2 : ℝ) ^ n else 0) := by
          congr 1
          refine Finset.sum_congr rfl fun w _ ↦ ?_
          rw [sum_signVal_dotProduct_mul_signVal_dotProduct, Fintype.card_fin]
    _ = θ z := by
          simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
          have h2ne : ((2 : ℝ) ^ n) ≠ 0 := by positivity
          field_simp [h2ne]

/-- Nonempty-subset refinement of the Definition 1 equivalence: restricting the Pauli-`X`
generators to strictly nonempty subsets `a ≠ 0` reproduces the exact same measurement distribution
(differing only by a global phase `e^{i α_0}`). -/
theorem exists_iqpPauliXCircuit_nonempty_measure_eq {n : ℕ} (θ : (Fin n → Bool) → ℝ) :
    ∃ gates : List ((Fin n → Bool) × ℝ),
      (∀ g ∈ gates, g.1 ≠ 0) ∧
      (iqpPauliXCircuit gates).measure (fun _ ↦ false) =
        (iqpThreeLayerCircuit θ).measure (fun _ ↦ false) := by
  let α : (Fin n → Bool) → ℝ :=
    fun a ↦ (2 ^ n : ℝ)⁻¹ * ∑ z : Fin n → Bool, θ z * signVal (a ⬝ᵥ z)
  let S : Finset (Fin n → Bool) := Finset.univ.erase 0
  let gates : List ((Fin n → Bool) × ℝ) := S.toList.map fun a ↦ (a, α a)
  refine ⟨gates, ?_, ?_⟩
  · intro g hg
    rcases List.mem_map.mp hg with ⟨a, ha, rfl⟩
    exact (Finset.mem_erase.mp (Finset.mem_toList.mp ha)).1
  · have hphase : ∀ z : Fin n → Bool,
        (gates.map fun g ↦ g.2 * signVal (g.1 ⬝ᵥ z)).sum = θ z - α 0 := by
      intro z
      have hfull : ∑ a : Fin n → Bool, α a * signVal (a ⬝ᵥ z) = θ z := by
        calc
          ∑ a : Fin n → Bool, α a * signVal (a ⬝ᵥ z)
            = (2 ^ n : ℝ)⁻¹ * ∑ w : Fin n → Bool,
                θ w * ∑ a : Fin n → Bool, signVal (w ⬝ᵥ a) * signVal (z ⬝ᵥ a) := by
                trans ∑ a : Fin n → Bool, (2 ^ n : ℝ)⁻¹ *
                    ∑ w : Fin n → Bool, θ w * (signVal (w ⬝ᵥ a) * signVal (z ⬝ᵥ a))
                · refine Finset.sum_congr rfl fun a _ ↦ ?_
                  simp only [α, Finset.sum_mul, Finset.mul_sum]
                  refine Finset.sum_congr rfl fun w _ ↦ ?_
                  rw [dotProduct_comm a w, dotProduct_comm a z]
                  ring
                · rw [← Finset.mul_sum, Finset.sum_comm]
                  congr 1
                  refine Finset.sum_congr rfl fun w _ ↦ (Finset.mul_sum _ _ _).symm
          _ = θ z := by
                have h2ne : ((2 : ℝ) ^ n) ≠ 0 := by positivity
                have horth : ∀ w : Fin n → Bool,
                    ∑ a : Fin n → Bool, signVal (w ⬝ᵥ a) * signVal (z ⬝ᵥ a) =
                      if w = z then (2 : ℝ) ^ n else 0 := fun w ↦ by
                  simpa [Fintype.card_fin] using
                    sum_signVal_dotProduct_mul_signVal_dotProduct w z
                simp_rw [horth]
                simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
                field_simp [h2ne]
      have hlist :
          (gates.map fun g ↦ g.2 * signVal (g.1 ⬝ᵥ z)).sum =
            ∑ a ∈ S, α a * signVal (a ⬝ᵥ z) := by
        simp only [gates, List.map_map, Function.comp_def]
        exact list_sum_map_toList S (fun a ↦ α a * signVal (a ⬝ᵥ z))
      have h0 : signVal ((0 : Fin n → Bool) ⬝ᵥ z) = 1 := by
        rw [zero_dotProduct]
        exact signVal_false
      have hsplit : α 0 * signVal ((0 : Fin n → Bool) ⬝ᵥ z) + ∑ a ∈ S, α a * signVal (a ⬝ᵥ z) =
          ∑ a : Fin n → Bool, α a * signVal (a ⬝ᵥ z) :=
        Finset.add_sum_erase Finset.univ (fun a ↦ α a * signVal (a ⬝ᵥ z)) (Finset.mem_univ 0)
      rw [h0, mul_one] at hsplit
      rw [hlist]
      linarith [hfull, hsplit]
    have hdiag :
        (diagonalPhaseGate (fun z ↦ (gates.map fun g ↦ g.2 * signVal (g.1 ⬝ᵥ z)).sum)).val =
          Complex.exp (Complex.I * (-α 0 : ℝ)) • (diagonalPhaseGate θ).val := by
      ext y x
      simp only [diagonalPhaseGate_apply, Matrix.smul_apply, smul_eq_mul, hphase]
      split_ifs with h
      · push_cast
        rw [← Complex.exp_add]
        congr 1
        ring
      · simp
    have hmat :
        (iqpPauliXCircuit gates).matrix.val =
          Complex.exp (Complex.I * (-α 0 : ℝ)) • (iqpThreeLayerCircuit θ).matrix.val := by
      rw [iqpPauliXCircuit_matrix_eq_threeLayer, iqpThreeLayerCircuit_matrix,
        iqpThreeLayerCircuit_matrix]
      simp only [Submonoid.coe_mul, hdiag, Matrix.mul_smul, Matrix.smul_mul]
    ext y
    simp only [Circuit.measure_apply, Circuit.run, Circuit.eval, unitaryEquiv_apply, hmat,
      Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul, norm_mul, Complex.norm_exp_I_mul_ofReal,
      one_mul]

/-! ### States, reduced density matrices, and Definition 2 (hidden units) -/

/-- The `n`-qubit Pauli-`X` computational basis state `|s̃⟩ = H^{⊗ n} |s⟩` (`main.tex:208, 340`). -/
noncomputable def pauliXBasisKet {n : ℕ} (s : Fin n → Bool) : Qubits n :=
  (hadamardLayer n).eval (ket s)

/-- Explicit computational-basis amplitudes of `|s̃⟩ = H^{⊗ n} |s⟩`:
`⟨y | s̃⟩ = 2^{-n/2} (-1)^{y · s}`. -/
@[simp]
theorem pauliXBasisKet_apply {n : ℕ} (s y : Fin n → Bool) :
    (pauliXBasisKet s).ofLp y = (((Real.sqrt (2 ^ n))⁻¹ : ℝ) : ℂ) * (signVal (y ⬝ᵥ s) : ℂ) := by
  simp only [pauliXBasisKet, Circuit.eval, unitaryEquiv_apply, Matrix.mulVec, dotProduct,
    ket_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  exact hadamardLayer_matrix_apply n y s

/-- The Pauli-`X` basis states `|s̃⟩` are normalized. -/
theorem norm_pauliXBasisKet {n : ℕ} (s : Fin n → Bool) : ‖pauliXBasisKet s‖ = 1 := by
  rw [pauliXBasisKet, Circuit.norm_eval, norm_ket]

/-- The phase-parameterized `n`-qubit UMA state
`|ψ_θ⟩ = 2^{-n/2} ∑_y e^{i θ_y} |y⟩ = D(θ) H^{⊗ n} |0^{⊗ n}⟩` (`main.tex:191`, Eq. (6)). -/
noncomputable def umaState {n : ℕ} (θ : (Fin n → Bool) → ℝ) : Qubits n :=
  (hadamardLayer n ++ [fullPlacedGate (diagonalPhaseGate θ)]).eval (ket (fun _ ↦ false))

/-- Explicit computational-basis amplitudes of `|ψ_θ⟩`:
`⟨y | ψ_θ⟩ = 2^{-n/2} e^{i θ_y}`. -/
@[simp]
theorem umaState_apply {n : ℕ} (θ : (Fin n → Bool) → ℝ) (y : Fin n → Bool) :
    (umaState θ).ofLp y =
      (((Real.sqrt (2 ^ n))⁻¹ : ℝ) : ℂ) * Complex.exp (Complex.I * (θ y : ℂ)) := by
  rw [umaState, Circuit.eval_append, Circuit.eval_cons, Circuit.eval_nil]
  simp only [PlacedGate.eval, fullPlacedGate_matrix, Circuit.eval, unitaryEquiv_apply,
    Matrix.mulVec, dotProduct, diagonalPhaseGate_apply, ite_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true, ket_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq']
  rw [hadamardLayer_matrix_apply]
  have hzero : y ⬝ᵥ (fun _ : Fin n ↦ false) = false := by
    change y ⬝ᵥ (0 : Fin n → Bool) = 0
    exact dotProduct_zero y
  rw [hzero, signVal_false, Complex.ofReal_one, mul_one, mul_comm]

/-- Every `umaState θ` is a unit vector in `Qubits n`. -/
theorem norm_umaState {n : ℕ} (θ : (Fin n → Bool) → ℝ) : ‖umaState θ‖ = 1 := by
  rw [umaState, Circuit.norm_eval, norm_ket]

/-- The final state `H^{⊗ n} |ψ_θ⟩` produced by `iqpThreeLayerCircuit θ` on `|0^{⊗ n}⟩`. -/
theorem iqpThreeLayerCircuit_run_eq_hadamard_umaState {n : ℕ} (θ : (Fin n → Bool) → ℝ) :
    (iqpThreeLayerCircuit θ).run (fun _ ↦ false) = (hadamardLayer n).eval (umaState θ) := by
  rw [Circuit.run, iqpThreeLayerCircuit, Circuit.eval_append, umaState]

/-- Measurement probability of outcome `b` in the Pauli-`X` basis `|b̃⟩ = H^{⊗ n} |b⟩` equals
the computational-basis amplitude of `H^{⊗ n} |ψ⟩` at `b`. -/
theorem inner_pauliXBasisKet_eq_hadamard_apply {n : ℕ} (b : Fin n → Bool) (ψ : Qubits n) :
    @inner ℂ _ _ (pauliXBasisKet b) ψ = ((hadamardLayer n).eval ψ).ofLp b := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  change ∑ y : Fin n → Bool, ψ.ofLp y * star ((pauliXBasisKet b).ofLp y) =
    ∑ y : Fin n → Bool, (hadamardLayer n).matrix.val b y * ψ.ofLp y
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [pauliXBasisKet_apply, hadamardLayer_matrix_apply, star_mul', Complex.star_def,
    Complex.conj_ofReal, Complex.conj_ofReal, dotProduct_comm y b]
  ring

/-- A normalized `n`-qubit quantum state is **uniform-magnitude (UMA)** (`main.tex:215`) if all
its computational-basis amplitudes have the same absolute value `2^{-n/2}`. -/
def IsUMA {n : ℕ} (ψ : Qubits n) : Prop :=
  ∀ y : Fin n → Bool, ‖ψ.ofLp y‖ = (Real.sqrt (2 ^ n))⁻¹

/-- Amplitude-magnitude characterization of `IsUMA`. -/
theorem isUMA_iff {n : ℕ} {ψ : Qubits n} :
    IsUMA ψ ↔ ∀ y : Fin n → Bool, ‖ψ.ofLp y‖ = (Real.sqrt (2 ^ n))⁻¹ :=
  Iff.rfl

/-- Every UMA state has unit norm. -/
theorem IsUMA.norm_eq_one {n : ℕ} {ψ : Qubits n} (hψ : IsUMA ψ) : ‖ψ‖ = 1 := by
  have hsq : ‖ψ‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    calc
      ∑ y : Fin n → Bool, ‖ψ.ofLp y‖ ^ 2
        = ∑ _y : Fin n → Bool, ((Real.sqrt (2 ^ n))⁻¹) ^ 2 := by
            refine Finset.sum_congr rfl fun y _ ↦ by rw [hψ y]
      _ = (2 ^ n : ℝ) * ((Real.sqrt (2 ^ n))⁻¹) ^ 2 := by
            simp [Finset.sum_const, Fintype.card_fin]
      _ = 1 := by
            rw [inv_pow, Real.sq_sqrt (by positivity)]
            have h2 : (2 : ℝ) ^ n ≠ 0 := by positivity
            field_simp [h2]
  nlinarith [norm_nonneg ψ]

/-- Every `umaState θ` is UMA. -/
theorem isUMA_umaState {n : ℕ} (θ : (Fin n → Bool) → ℝ) : IsUMA (umaState θ) := by
  intro y
  rw [umaState_apply, norm_mul, Complex.norm_real, Complex.norm_exp_I_mul_ofReal, mul_one,
    Real.norm_eq_abs, abs_of_nonneg (by positivity)]

/-- Conversely, every UMA state `ψ` equals `umaState θ` for some phase vector `θ`. -/
theorem exists_umaState_eq_of_isUMA {n : ℕ} {ψ : Qubits n} (hψ : IsUMA ψ) :
    ∃ θ : (Fin n → Bool) → ℝ, umaState θ = ψ := by
  refine ⟨fun y ↦ Complex.arg (ψ.ofLp y), ?_⟩
  ext y
  rw [umaState_apply, ← hψ y]
  conv_rhs => rw [← Complex.norm_mul_exp_arg_mul_I (ψ.ofLp y)]
  congr 1
  rw [mul_comm]

/-- Output distribution of an `n`-qubit three-layer IQP circuit (`main.tex:97-108`). -/
noncomputable def iqpOutputDist (n : ℕ) (θ : (Fin n → Bool) → ℝ) : PMF (Fin n → Bool) :=
  (iqpThreeLayerCircuit θ).measure (fun _ ↦ false)

/-- Explicit outcome probabilities of `iqpOutputDist n θ`:
`P(b) = |⟨b | H^{⊗ n} | ψ_θ⟩|²`. -/
theorem iqpOutputDist_apply (n : ℕ) (θ : (Fin n → Bool) → ℝ) (b : Fin n → Bool) :
    iqpOutputDist n θ b = ENNReal.ofReal (‖((hadamardLayer n).eval (umaState θ)).ofLp b‖ ^ 2) := by
  rw [iqpOutputDist, Circuit.measure_apply, iqpThreeLayerCircuit_run_eq_hadamard_umaState]

/-- **Definition 2** (`main.tex:110-112`, general subset form): marginal output distribution of a
quantum circuit on `N` qubits when only the visible subset of qubits `e : Fin n ↪ Fin N` is
measured (equivalently, all qubits outside the range of `e` are traced out). -/
noncomputable def iqpSubsetMarginal {N n : ℕ} (C : Circuit N) (e : Fin n ↪ Fin N) :
    PMF (Fin n → Bool) :=
  (C.measure (fun _ ↦ false)).map fun z ↦ z ∘ e

/-- Two circuits with identical full computational-basis measurement distributions have identical
marginals on every visible subset of qubits. -/
theorem iqpSubsetMarginal_congr_measure {N n : ℕ} {C₁ C₂ : Circuit N} (e : Fin n ↪ Fin N)
    (h : C₁.measure (fun _ ↦ false) = C₂.measure (fun _ ↦ false)) :
    iqpSubsetMarginal C₁ e = iqpSubsetMarginal C₂ e := by
  rw [iqpSubsetMarginal, iqpSubsetMarginal, h]

/-- **Definition 2** (`main.tex:88-89, 110-112, 126, 334`): marginal output distribution on the
final `n` visible qubits of an `(m + n)`-qubit parameterized IQP circuit with `m` hidden qubits
traced out. -/
noncomputable def iqpHiddenMarginal (m n : ℕ) (θ : (Fin m → Bool) → (Fin n → Bool) → ℝ) :
    PMF (Fin n → Bool) :=
  iqpSubsetMarginal (iqpThreeLayerCircuit (combinePhases θ))
    ⟨Fin.natAdd m, Fin.natAdd_injective n m⟩

/-- Express `iqpHiddenMarginal` as `iqpSubsetMarginal` on the final `n` wires. -/
theorem iqpHiddenMarginal_eq_subsetMarginal (m n : ℕ)
    (θ : (Fin m → Bool) → (Fin n → Bool) → ℝ) :
    iqpHiddenMarginal m n θ =
      iqpSubsetMarginal (iqpThreeLayerCircuit (combinePhases θ))
        ⟨Fin.natAdd m, Fin.natAdd_injective n m⟩ := by
  rfl

/-- The `(m + n)`-qubit state prepared by `D(θ) H^{⊗ (m+n)} |0^{⊗ (m+n)}⟩` before the final
layer of Hadamard gates (`main.tex:136, 185`). -/
noncomputable def iqpPreHadamardState (m n : ℕ) (θ : (Fin m → Bool) → (Fin n → Bool) → ℝ) :
    Qubits (m + n) :=
  umaState (combinePhases θ)

/-- Explicit amplitudes of `iqpPreHadamardState m n θ` on appended hidden/visible bitstrings. -/
theorem iqpPreHadamardState_apply_append (m n : ℕ) (θ : (Fin m → Bool) → (Fin n → Bool) → ℝ)
    (x : Fin m → Bool) (y : Fin n → Bool) :
    (iqpPreHadamardState m n θ).ofLp (Fin.append x y) =
      (((Real.sqrt (2 ^ (m + n)))⁻¹ : ℝ) : ℂ) * Complex.exp (Complex.I * (θ x y : ℂ)) := by
  rw [iqpPreHadamardState, umaState_apply, combinePhases_append]

/-- Full `(m + n)`-qubit density matrix before the final layer of Hadamard gates, reindexed to
`(Fin m → Bool) × (Fin n → Bool)` (`main.tex:198`). -/
noncomputable def iqpPreHadamardDensity (m n : ℕ) (θ : (Fin m → Bool) → (Fin n → Bool) → ℝ) :
    Matrix ((Fin m → Bool) × (Fin n → Bool)) ((Fin m → Bool) × (Fin n → Bool)) ℂ :=
  (pureState (iqpPreHadamardState m n θ)).submatrix
    (bitSplitEquiv m n).symm (bitSplitEquiv m n).symm

/-- Entrywise evaluation of `iqpPreHadamardDensity`. -/
theorem iqpPreHadamardDensity_apply (m n : ℕ) (θ : (Fin m → Bool) → (Fin n → Bool) → ℝ)
    (p q : (Fin m → Bool) × (Fin n → Bool)) :
    iqpPreHadamardDensity m n θ p q =
      pureState (iqpPreHadamardState m n θ) (Fin.append p.1 p.2) (Fin.append q.1 q.2) := by
  rfl

/-- Reduced density matrix `ρ₂` on the final `n` qubits after tracing out the first `m` hidden
qubits prior to the final Hadamard layer (`main.tex:185-188`). -/
noncomputable def iqpPreHadamardReducedDensity (m n : ℕ)
    (θ : (Fin m → Bool) → (Fin n → Bool) → ℝ) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  partialTraceLeft (iqpPreHadamardDensity m n θ)

/-- Entrywise evaluation of `iqpPreHadamardReducedDensity`. -/
theorem iqpPreHadamardReducedDensity_apply (m n : ℕ) (θ : (Fin m → Bool) → (Fin n → Bool) → ℝ)
    (y y' : Fin n → Bool) :
    iqpPreHadamardReducedDensity m n θ y y' =
      ∑ k : Fin m → Bool, iqpPreHadamardDensity m n θ (k, y) (k, y') := by
  rw [iqpPreHadamardReducedDensity, partialTraceLeft_apply]

/-- Full `(m + n)`-qubit density matrix after the complete IQP circuit
`H^{⊗ (m+n)} D(θ) H^{⊗ (m+n)}`, reindexed to `(Fin m → Bool) × (Fin n → Bool)`. -/
noncomputable def iqpFullDensity (m n : ℕ) (θ : (Fin m → Bool) → (Fin n → Bool) → ℝ) :
    Matrix ((Fin m → Bool) × (Fin n → Bool)) ((Fin m → Bool) × (Fin n → Bool)) ℂ :=
  (pureState ((iqpThreeLayerCircuit (combinePhases θ)).run (fun _ ↦ false))).submatrix
    (bitSplitEquiv m n).symm (bitSplitEquiv m n).symm

/-- Entrywise evaluation of `iqpFullDensity`. -/
theorem iqpFullDensity_apply (m n : ℕ) (θ : (Fin m → Bool) → (Fin n → Bool) → ℝ)
    (p q : (Fin m → Bool) × (Fin n → Bool)) :
    iqpFullDensity m n θ p q =
      pureState ((iqpThreeLayerCircuit (combinePhases θ)).run (fun _ ↦ false))
        (Fin.append p.1 p.2) (Fin.append q.1 q.2) := by
  rfl

/-- Applying the Hadamard layer conjugates a pure state density matrix by `H^{⊗ n}`. -/
theorem pureState_hadamard_eq_conj {n : ℕ} (ψ : Qubits n) :
    pureState ((hadamardLayer n).eval ψ) =
      (hadamardLayer n).matrix.val * pureState ψ * (hadamardLayer n).matrix.valᴴ := by
  ext y y'
  simp only [pureState_apply, Circuit.eval, unitaryEquiv_apply, Matrix.mul_apply,
    Matrix.mulVec, dotProduct, conjTranspose_apply, star_sum, star_mul', Finset.sum_mul,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  ring

/-- The full density matrix after the final Hadamard layer equals the Kronecker conjugation of
`iqpPreHadamardDensity` by `H^{⊗ m} ⊗ H^{⊗ n}`. -/
theorem iqpFullDensity_eq_conj (m n : ℕ) (θ : (Fin m → Bool) → (Fin n → Bool) → ℝ) :
    iqpFullDensity m n θ =
      ((hadamardLayer m).matrix.val ⊗ₖ (hadamardLayer n).matrix.val) *
        iqpPreHadamardDensity m n θ *
        ((hadamardLayer m).matrix.val ⊗ₖ (hadamardLayer n).matrix.val)ᴴ := by
  rw [← hadamardLayer_add_submatrix]
  have hrun := iqpThreeLayerCircuit_run_eq_hadamard_umaState (combinePhases θ)
  have hpure : pureState ((iqpThreeLayerCircuit (combinePhases θ)).run (fun _ ↦ false)) =
      (hadamardLayer (m + n)).matrix.val *
        pureState (iqpPreHadamardState m n θ) *
        (hadamardLayer (m + n)).matrix.valᴴ := by
    rw [hrun, iqpPreHadamardState]
    exact pureState_hadamard_eq_conj _
  rw [iqpFullDensity, iqpPreHadamardDensity, hpure,
    ← Matrix.submatrix_mul_equiv _ _ _ (bitSplitEquiv m n).symm,
    ← Matrix.submatrix_mul_equiv _ _ _ (bitSplitEquiv m n).symm]
  rfl

/-- Reduced density matrix on the final `n` visible qubits after the complete `(m + n)`-qubit IQP
circuit (`main.tex:110-112, 337-338`). -/
noncomputable def iqpHiddenReducedDensity (m n : ℕ) (θ : (Fin m → Bool) → (Fin n → Bool) → ℝ) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  partialTraceLeft (iqpFullDensity m n θ)

/-- Partial-trace identity for `iqpHiddenReducedDensity`. -/
theorem iqpHiddenReducedDensity_eq_partialTraceLeft (m n : ℕ)
    (θ : (Fin m → Bool) → (Fin n → Bool) → ℝ) :
    iqpHiddenReducedDensity m n θ = partialTraceLeft (iqpFullDensity m n θ) := by
  rfl

/-- Entrywise evaluation of `iqpHiddenReducedDensity`. -/
theorem iqpHiddenReducedDensity_apply (m n : ℕ) (θ : (Fin m → Bool) → (Fin n → Bool) → ℝ)
    (y y' : Fin n → Bool) :
    iqpHiddenReducedDensity m n θ y y' =
      ∑ k : Fin m → Bool, iqpFullDensity m n θ (k, y) (k, y') := by
  rw [iqpHiddenReducedDensity, partialTraceLeft_apply]

/-- The reduced density matrix `iqpHiddenReducedDensity m n θ` is a valid density matrix. -/
theorem isDensityMatrix_iqpHiddenReducedDensity (m n : ℕ)
    (θ : (Fin m → Bool) → (Fin n → Bool) → ℝ) :
    IsDensityMatrix (iqpHiddenReducedDensity m n θ) := by
  have hfull : IsDensityMatrix (iqpFullDensity m n θ) := by
    have hp : IsDensityMatrix
        (pureState ((iqpThreeLayerCircuit (combinePhases θ)).run (fun _ ↦ false))) :=
      isDensityMatrix_pureState (Circuit.norm_run _ _)
    refine ⟨hp.posSemidef.submatrix _, ?_⟩
    have htr : (iqpFullDensity m n θ).trace =
        (pureState ((iqpThreeLayerCircuit (combinePhases θ)).run (fun _ ↦ false))).trace := by
      change ∑ p : (Fin m → Bool) × (Fin n → Bool), iqpFullDensity m n θ p p =
        ∑ z : Fin (m + n) → Bool,
          pureState ((iqpThreeLayerCircuit (combinePhases θ)).run (fun _ ↦ false)) z z
      exact Equiv.sum_comp (bitSplitEquiv m n).symm fun z ↦
        pureState ((iqpThreeLayerCircuit (combinePhases θ)).run (fun _ ↦ false)) z z
    exact htr.trans hp.trace_eq_one
  exact ⟨posSemidef_partialTraceLeft hfull.posSemidef,
    by rw [iqpHiddenReducedDensity, trace_partialTraceLeft, hfull.trace_eq_one]⟩

/-- Equivalence between marginalizing the computational-basis measurement of all `m + n` qubits
and measuring the reduced density matrix `iqpHiddenReducedDensity m n θ` in the computational
basis (`POVM.basis`). -/
theorem iqpHiddenMarginal_eq_measureDensity_reduced (m n : ℕ)
    (θ : (Fin m → Bool) → (Fin n → Bool) → ℝ) :
    iqpHiddenMarginal m n θ =
      POVM.basis.measureDensity (iqpHiddenReducedDensity m n θ)
        (isDensityMatrix_iqpHiddenReducedDensity m n θ) := by
  let ψ := (iqpThreeLayerCircuit (combinePhases θ)).run (fun _ ↦ false)
  ext b
  rw [iqpHiddenMarginal, iqpSubsetMarginal, PMF.map_apply, POVM.measureDensity_apply,
    POVM.densityProb_basis, iqpHiddenReducedDensity, partialTraceLeft_apply]
  dsimp only [Function.Embedding.coeFn_mk]
  have htsum :
      (∑' z : Fin (m + n) → Bool,
          if b = z ∘ Fin.natAdd m then
            (iqpThreeLayerCircuit (combinePhases θ)).measure (fun _ ↦ false) z
          else 0) =
        ∑ x : Fin m → Bool, ENNReal.ofReal (‖ψ.ofLp (Fin.append x b)‖ ^ 2) := by
    rw [tsum_fintype, ← Equiv.sum_comp (bitSplitEquiv m n).symm, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Finset.sum_eq_single b]
    · have hcomp : Fin.append x b ∘ Fin.natAdd m = b :=
        funext fun i ↦ Fin.append_right x b i
      simp only [bitSplitEquiv_symm_apply, hcomp, ↓reduceIte, Circuit.measure_apply, ψ]
    · intro y _ hyb
      have hcomp : Fin.append x y ∘ Fin.natAdd m = y :=
        funext fun i ↦ Fin.append_right x y i
      simp only [bitSplitEquiv_symm_apply, hcomp]
      exact ite_eq_right fun hEq ↦ (hyb hEq.symm).elim
    · simp
  trans ∑ x : Fin m → Bool, ENNReal.ofReal (‖ψ.ofLp (Fin.append x b)‖ ^ 2)
  · convert htsum
  · rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ by positivity]
    congr 1
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    simp only [iqpFullDensity, Matrix.submatrix_apply, bitSplitEquiv_symm_apply, pureState_apply,
      Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re, ψ]

/-! ### Definition 3: `k`-sparse probability distributions and probability vectors -/

/-- **Definition 3** (`main.tex:115-120`): a probability distribution `p : PMF α` on a discrete
sample space `α` is `k`-sparse if at most `k` outcomes have nonzero probability mass. -/
def IsKSparse {α : Type*} (k : ℕ) (p : PMF α) : Prop :=
  p.support.encard ≤ k

/-- On a finite sample space, `IsKSparse k p` is equivalent to
`|{x | 0 < p x}| ≤ k`. -/
theorem isKSparse_iff_card_filter_pos {α : Type*} [Fintype α]
    (k : ℕ) (p : PMF α) :
    IsKSparse k p ↔ (Finset.univ.filter fun x ↦ (0 : ENNReal) < p x).card ≤ k := by
  classical
  have hset : p.support = ((Finset.univ.filter fun x ↦ (0 : ENNReal) < p x) : Set α) := by
    ext x
    simp [PMF.mem_support_iff, pos_iff_ne_zero]
  rw [IsKSparse, hset, Set.encard_coe_eq_coe_finsetCard, Nat.cast_le]

/-- Monotonicity of `IsKSparse` in the sparsity bound `k`. -/
theorem IsKSparse.mono {α : Type*} {k₁ k₂ : ℕ} {p : PMF α} (h : IsKSparse k₁ p) (hle : k₁ ≤ k₂) :
    IsKSparse k₂ p :=
  h.trans (Nat.cast_le.mpr hle)

/-- A real vector `p : Fin N → ℝ` is a probability vector if its entries are nonnegative and sum
to `1` (`main.tex:272`). -/
structure IsProbVec {N : ℕ} (p : Fin N → ℝ) : Prop where
  /-- Every entry is nonnegative. -/
  nonneg : ∀ j, 0 ≤ p j
  /-- The entries sum to `1`. -/
  sum_eq_one : ∑ j, p j = 1

/-- A real vector `p : Fin N → ℝ` is `k`-sparse if at most `k` of its entries are nonzero
(`main.tex:273`). -/
def IsKSparseVec {N : ℕ} (k : ℕ) (p : Fin N → ℝ) : Prop :=
  (Finset.univ.filter fun j : Fin N ↦ p j ≠ 0).card ≤ k

/-- Characterization of `IsKSparseVec` by nonzero support cardinality. -/
theorem isKSparseVec_iff {N : ℕ} (k : ℕ) (p : Fin N → ℝ) :
    IsKSparseVec k p ↔ (Finset.univ.filter fun j : Fin N ↦ p j ≠ 0).card ≤ k :=
  Iff.rfl

/-- Convert a real probability vector `p : Fin N → ℝ` into a `PMF (Fin N)`. -/
noncomputable def pmfOfProbVec {N : ℕ} (p : Fin N → ℝ) (hp : IsProbVec p) : PMF (Fin N) :=
  PMF.ofFintype (fun j ↦ ENNReal.ofReal (p j)) <| by
    rw [← ENNReal.ofReal_sum_of_nonneg fun j _ ↦ hp.1 j, hp.2, ENNReal.ofReal_one]

@[simp]
theorem pmfOfProbVec_apply {N : ℕ} (p : Fin N → ℝ) (hp : IsProbVec p) (j : Fin N) :
    pmfOfProbVec p hp j = ENNReal.ofReal (p j) := by
  rfl

/-- Convert a `PMF (Fin N)` into a real probability vector `Fin N → ℝ`. -/
noncomputable def probVecOfPMF {N : ℕ} (p : PMF (Fin N)) : Fin N → ℝ :=
  fun j ↦ (p j).toReal

@[simp]
theorem probVecOfPMF_apply {N : ℕ} (p : PMF (Fin N)) (j : Fin N) :
    probVecOfPMF p j = (p j).toReal := by
  rfl

theorem isProbVec_probVecOfPMF {N : ℕ} (p : PMF (Fin N)) : IsProbVec (probVecOfPMF p) := by
  refine ⟨fun _ ↦ ENNReal.toReal_nonneg, ?_⟩
  have hsum : ∑ j : Fin N, p j = 1 := by
    simpa [tsum_fintype] using p.tsum_coe
  have hne : ∀ j : Fin N, p j ≠ ⊤ := fun j ↦ p.apply_ne_top j
  simp_rw [probVecOfPMF_apply]
  rw [← ENNReal.toReal_sum fun j _ ↦ hne j, hsum, ENNReal.toReal_one]

theorem isKSparseVec_probVecOfPMF_iff {N : ℕ} (k : ℕ) (p : PMF (Fin N)) :
    IsKSparseVec k (probVecOfPMF p) ↔ IsKSparse k p := by
  rw [isKSparse_iff_card_filter_pos, IsKSparseVec]
  have hfilter : (Finset.univ.filter fun j : Fin N ↦ probVecOfPMF p j ≠ 0) =
      Finset.univ.filter fun j : Fin N ↦ (0 : ENNReal) < p j := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, probVecOfPMF_apply]
    constructor
    · intro h
      by_contra h0
      have hp0 : p j = 0 := nonpos_iff_eq_zero.mp (not_lt.mp h0)
      simp [hp0] at h
    · intro h
      exact (ENNReal.toReal_pos h.ne' (p.apply_ne_top j)).ne'
  rw [hfilter]

theorem isKSparse_pmfOfProbVec_iff {N : ℕ} (k : ℕ) (p : Fin N → ℝ) (hp : IsProbVec p) :
    IsKSparse k (pmfOfProbVec p hp) ↔ IsKSparseVec k p := by
  rw [isKSparse_iff_card_filter_pos, IsKSparseVec]
  have hfilter : (Finset.univ.filter fun j : Fin N ↦ (0 : ENNReal) < pmfOfProbVec p hp j) =
      Finset.univ.filter fun j : Fin N ↦ p j ≠ 0 := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, pmfOfProbVec_apply,
      ENNReal.ofReal_pos]
    exact ⟨ne_of_gt, fun h ↦ lt_of_le_of_ne (hp.1 j) h.symm⟩
  rw [hfilter]

end Papers.arxiv_2504_05997
