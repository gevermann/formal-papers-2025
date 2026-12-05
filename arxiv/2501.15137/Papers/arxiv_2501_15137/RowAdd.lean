module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yu-Hang Liu, Yuan-Hong Tao, jing-Run Lan,
   Shao-Ming Fei, "Quantum Algorithms for Matrix Operations Based on Unitary Transformations and
   Ancillary State Measurements", arXiv:2501.15137, https://arxiv.org/abs/2501.15137. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_15137.CircuitCompiler
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 2.1: Quantum Algorithm for Adding One Row of a Matrix to Another Row

Formalization of Section 2.1 (`main.tex:124-274`) of `arXiv:2501.15137`: adding the `(k+1)`-th
row of an `N × M` normalized matrix `A` (`N = 2^n`, `M = 2^m`) to the `(l+1)`-th row (`k ≠ l`)
via seven steps (initial state preparation, projector-controlled Pauli-`X` labeling, C-SWAP,
ancilla labeling, Hadamard superposition `H^{⊗ 2}`, and measurement of `B₁ B₂ B₃` in `|000⟩`).

## Main definitions

* `rowAdd`, `rowAddNorm`: classical elementary row addition `A.updateRow l (A l + A k)` and
  its normalization factor `G`.
* `rowAddAuxState`, `rowAddPhi0` .. `rowAddPhi5`: the exact intermediate quantum states
  `|Ψ₂⟩, |Φ₀⟩, …, |Φ₅⟩`.
* `rowAddW1` .. `rowAddW5`: the five explicit unitary operators in `Matrix.unitaryGroup`.
* `rowAddCodes`, `rowAddCircuitInit`: elementary `{H, NOT, CNOT, Toffoli}` circuit realizing the
  full algorithm with `≤ 11 * n + 17` gates (`O(n)`).

## Main results

* `rowAddNorm_pos`: `0 < G` (in fact `1 / 3 ≤ G ^ 2`) for any normalized matrix `A` and `k ≠ l`.
* `norm_rowAddPhi0`, `rowAddPhi1_apply` .. `rowAdd_condState`: exact amplitudes at every
  intermediate step matching `main.tex:149-249`.
* `rowAdd_measureProb`, `rowAdd_measure_map_snd`: exact success probability `G ^ 2 / 8`.
* `rowAdd_postMeasure`, `norm_rowAdd_postMeasure`: exact unit-norm post-measurement state
  `|Φ₆⟩ = |Ψ_out⟩ ⊗ |k⟩_{R₂}`.
* `rowAddCodes_wellFormed`, `rowAdd_circuit_complexity`, `rowAdd_circuit_correct`: full
  `{H, NOT, CNOT, Toffoli}` realization with `O(n)` gate complexity and identical output state
  and success probability `G ^ 2 / 8`.
-/

public section

namespace Papers.arxiv_2501_15137

open Cslib Cslib.Quantum Cslib.Quantum.GateCode Matrix Finset

/-! ### Classical elementary row addition and normalization factor `G` -/

/-- Elementary row addition adding row `k` of `A` into row `l`. -/
def rowAdd {n m : ℕ} (A : Matrix (Fin (2 ^ n)) (Fin (2 ^ m)) ℂ)
    (k l : Fin (2 ^ n)) : Matrix (Fin (2 ^ n)) (Fin (2 ^ m)) ℂ :=
  A.updateRow l (A l + A k)

@[simp] theorem rowAdd_apply {n m : ℕ} (A : Matrix (Fin (2 ^ n)) (Fin (2 ^ m)) ℂ)
    (k l i : Fin (2 ^ n)) (j : Fin (2 ^ m)) :
    rowAdd A k l i j = if i = l then A l j + A k j else A i j := by
  by_cases hi : i = l
  · subst hi; simp [rowAdd]
  · simp [rowAdd, hi]

/-- The normalization factor
`G = (∑_{i ≠ l} ∑_j |a_{ij}|^2 + ∑_j |a_{kj} + a_{lj}|^2)^{1/2}` (`main.tex:268`). -/
noncomputable def rowAddNorm {n m : ℕ} (A : Matrix (Fin (2 ^ n)) (Fin (2 ^ m)) ℂ)
    (k l : Fin (2 ^ n)) : ℝ :=
  Real.sqrt ((∑ i ∈ univ.filter (· ≠ l), ∑ j, ‖A i j‖ ^ 2) + ∑ j, ‖A k j + A l j‖ ^ 2)

/-- `rowAddNorm A k l` is nonnegative. -/
theorem rowAddNorm_nonneg {n m : ℕ} (A : Matrix (Fin (2 ^ n)) (Fin (2 ^ m)) ℂ)
    (k l : Fin (2 ^ n)) : 0 ≤ rowAddNorm A k l :=
  Real.sqrt_nonneg _

/-- `G^2` equals the squared norm of `encodeMatrix (rowAdd A k l)`. -/
theorem rowAddNorm_sq_eq_norm_sq {n m : ℕ} (A : Matrix (Fin (2 ^ n)) (Fin (2 ^ m)) ℂ)
    (k l : Fin (2 ^ n)) :
    (rowAddNorm A k l) ^ 2 = ‖encodeMatrix (rowAdd A k l)‖ ^ 2 := by
  have hnonneg :
      0 ≤ (∑ i ∈ univ.filter (· ≠ l), ∑ j, ‖A i j‖ ^ 2) + ∑ j, ‖A k j + A l j‖ ^ 2 := by
    positivity
  rw [rowAddNorm, Real.sq_sqrt hnonneg, norm_sq_encodeMatrix]
  rw [← Finset.sum_filter_add_sum_filter_not (s := univ) (p := fun i ↦ i ≠ l)]
  have h1 :
      (∑ i ∈ univ.filter (· ≠ l), ∑ j, ‖rowAdd A k l i j‖ ^ 2) =
        ∑ i ∈ univ.filter (· ≠ l), ∑ j, ‖A i j‖ ^ 2 := by
    refine Finset.sum_congr rfl fun i hi ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    simp [(Finset.mem_filter.mp hi).2]
  have h2 :
      (∑ i ∈ univ.filter (fun i ↦ ¬ i ≠ l), ∑ j, ‖rowAdd A k l i j‖ ^ 2) =
        ∑ j, ‖A k j + A l j‖ ^ 2 := by
    have hfilt : univ.filter (fun i : Fin (2 ^ n) ↦ ¬ i ≠ l) = {l} := by
      ext i; simp
    rw [hfilt, Finset.sum_singleton]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [add_comm]
  rw [h1, h2]

/-- `G` equals the Euclidean norm `‖encodeMatrix (rowAdd A k l)‖`. -/
theorem rowAddNorm_eq_norm {n m : ℕ} (A : Matrix (Fin (2 ^ n)) (Fin (2 ^ m)) ℂ)
    (k l : Fin (2 ^ n)) :
    rowAddNorm A k l = ‖encodeMatrix (rowAdd A k l)‖ :=
  (sq_eq_sq₀ (rowAddNorm_nonneg A k l) (norm_nonneg _)).mp (rowAddNorm_sq_eq_norm_sq A k l)

/-- Uniform positive lower bound `1 / 3 ≤ G^2` for any normalized matrix `A` and distinct
rows `k ≠ l`, guaranteeing `G > 0` unconditionally (zero division is impossible). -/
theorem one_div_three_le_rowAddNorm_sq {n m : ℕ} {A : Matrix (Fin (2 ^ n)) (Fin (2 ^ m)) ℂ}
    (hA : IsNormalizedMatrix A) {k l : Fin (2 ^ n)} (hkl : k ≠ l) :
    (1 : ℝ) / 3 ≤ (rowAddNorm A k l) ^ 2 := by
  have hnonneg :
      0 ≤ (∑ i ∈ univ.filter (· ≠ l), ∑ j, ‖A i j‖ ^ 2) + ∑ j, ‖A k j + A l j‖ ^ 2 := by
    positivity
  rw [rowAddNorm, Real.sq_sqrt hnonneg]
  have hAsum : ∑ i, ∑ j, ‖A i j‖ ^ 2 = 1 := (isNormalizedMatrix_iff A).mp hA
  have hdecomp :
      (1 : ℝ) = (∑ i ∈ univ.filter (· ≠ l), ∑ j, ‖A i j‖ ^ 2) + ∑ j, ‖A l j‖ ^ 2 := by
    rw [← hAsum, ← Finset.sum_filter_add_sum_filter_not (s := univ) (p := fun i ↦ i ≠ l)]
    have hfilt : univ.filter (fun i : Fin (2 ^ n) ↦ ¬ i ≠ l) = {l} := by ext i; simp
    rw [hfilt, Finset.sum_singleton]
  have hrow_l :
      (∑ j, ‖A l j‖ ^ 2) ≤ 2 * (∑ j, ‖A k j + A l j‖ ^ 2) + 2 * (∑ j, ‖A k j‖ ^ 2) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    have htri : ‖A l j‖ ≤ ‖A k j + A l j‖ + ‖A k j‖ := by
      have h := norm_sub_le (A k j + A l j) (A k j)
      simpa using h
    have hsq : ‖A l j‖ ^ 2 ≤ (‖A k j + A l j‖ + ‖A k j‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) htri 2
    have hpar : (‖A k j + A l j‖ + ‖A k j‖) ^ 2 ≤ 2 * ‖A k j + A l j‖ ^ 2 + 2 * ‖A k j‖ ^ 2 := by
      nlinarith [sq_nonneg (‖A k j + A l j‖ - ‖A k j‖)]
    linarith
  have hrow_k :
      (∑ j, ‖A k j‖ ^ 2) ≤ ∑ i ∈ univ.filter (· ≠ l), ∑ j, ‖A i j‖ ^ 2 :=
    Finset.single_le_sum (f := fun i ↦ ∑ j, ‖A i j‖ ^ 2) (fun _ _ ↦ by positivity)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hkl⟩)
  have hsum_add : 0 ≤ ∑ j, ‖A k j + A l j‖ ^ 2 := by positivity
  linarith

/-- Whenever `A` is normalized and `k ≠ l`, the normalization factor `G` is strictly positive. -/
theorem rowAddNorm_pos {n m : ℕ} {A : Matrix (Fin (2 ^ n)) (Fin (2 ^ m)) ℂ}
    (hA : IsNormalizedMatrix A) {k l : Fin (2 ^ n)} (hkl : k ≠ l) :
    0 < rowAddNorm A k l := by
  have hsq := one_div_three_le_rowAddNorm_sq hA hkl
  have hne : rowAddNorm A k l ≠ 0 := by
    intro h0
    rw [h0] at hsq
    norm_num at hsq
  exact lt_of_le_of_ne (rowAddNorm_nonneg A k l) hne.symm

/-! ### Unitary operator state-space formulation (Steps 1–7, `main.tex:135-270`) -/

/-- Register basis `((R₁, C₁), R₂)` of the system before adjoining `B₁, B₂, B₃`. -/
abbrev RowAddSys (n m : ℕ) := (BitString n × BitString m) × BitString n

/-- Intermediate register basis `((R₁, C₁), (R₂, B₁)) × B₂` for Steps 3–4 (balanced product
depth so `DecidableEq` synthesizes directly). -/
abbrev RowAddMid (n m : ℕ) := ((BitString n × BitString m) × (BitString n × Bool)) × Bool

/-- Full register basis `(((R₁, C₁), R₂), (B₁B₂, B₃))` separating the primary system from the
three-qubit ancillary register `B₁B₂B₃` (`BitString 2 × Bool`). -/
abbrev RowAddFull (n m : ℕ) := RowAddSys n m × (BitString 2 × Bool)

/-- Step 1 auxiliary pure state `|Ψ₂⟩ = (|k⟩_{R₂} + |l⟩_{R₂}) / √2` (`main.tex:145`). -/
noncomputable def rowAddAuxState {n : ℕ} (k l : Fin (2 ^ n)) : Qubits n :=
  (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) •
    (ket ((BitString.equivFin n).symm k) + ket ((BitString.equivFin n).symm l))

/-- When `k ≠ l`, the auxiliary state `|Ψ₂⟩` is a unit vector. -/
theorem norm_rowAddAuxState {n : ℕ} {k l : Fin (2 ^ n)} (hkl : k ≠ l) :
    ‖rowAddAuxState k l‖ = 1 := by
  have hne : (BitString.equivFin n).symm k ≠ (BitString.equivFin n).symm l :=
    fun h ↦ hkl ((BitString.equivFin n).symm.injective h)
  have hsq : ‖rowAddAuxState k l‖ ^ 2 = 1 ^ 2 := by
    rw [rowAddAuxState, norm_smul, mul_pow, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg 2)), inv_pow,
      Real.sq_sqrt (by norm_num), EuclideanSpace.norm_sq_eq]
    have hsum :
        (∑ r : BitString n,
          ‖(ket ((BitString.equivFin n).symm k) + ket ((BitString.equivFin n).symm l)).ofLp r‖ ^ 2)
          = 2 := by
      rw [Finset.sum_eq_add ((BitString.equivFin n).symm k) ((BitString.equivFin n).symm l) hne]
      · simp [hne, Ne.symm hne]
        norm_num
      · intro r _ hr
        simp [hr.1, hr.2]
      · simp
      · simp
    rw [hsum]
    norm_num
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp hsq

/-- Step 1 initial state `|Φ₀⟩ = |Ψ₁⟩ ⊗ |Ψ₂⟩` (`main.tex:149-154`). -/
noncomputable def rowAddPhi0 {n m : ℕ} (A : Matrix (Fin (2 ^ n)) (Fin (2 ^ m)) ℂ)
    (k l : Fin (2 ^ n)) : EuclideanSpace ℂ (RowAddSys n m) :=
  prodState (encodeMatrix A) (rowAddAuxState k l)

/-- Step 1: `|Φ₀⟩` is a unit vector when `A` is normalized and `k ≠ l`. -/
theorem norm_rowAddPhi0 {n m : ℕ} {A : Matrix (Fin (2 ^ n)) (Fin (2 ^ m)) ℂ}
    (hA : IsNormalizedMatrix A) {k l : Fin (2 ^ n)} (hkl : k ≠ l) :
    ‖rowAddPhi0 A k l‖ = 1 := by
  rw [rowAddPhi0, norm_prodState, norm_encodeMatrix_eq_one hA, norm_rowAddAuxState hkl, mul_one]

/-- Step 2 unitary `W^{(1)}_{R₂ B₁} = P_{R₂} ⊗ σ_x + (I - P_{R₂}) ⊗ I` (`main.tex:163`). -/
noncomputable def rowAddW1 {n m : ℕ} (k : Fin (2 ^ n)) :
    Matrix.unitaryGroup (RowAddSys n m × Bool) ℂ :=
  projCtrlNot fun s : RowAddSys n m ↦ s.2 = (BitString.equivFin n).symm k

/-- Step 2 state `|Φ₁⟩ = W^{(1)}_{R₂ B₁} (|Φ₀⟩ ⊗ |0⟩_{B₁})` (`main.tex:167`). -/
noncomputable def rowAddPhi1 {n m : ℕ} (A : Matrix (Fin (2 ^ n)) (Fin (2 ^ m)) ℂ)
    (k l : Fin (2 ^ n)) : EuclideanSpace ℂ (RowAddSys n m × Bool) :=
  unitaryEquiv (rowAddW1 k) (prodState (rowAddPhi0 A k l) (ket false))

/-- Step 2 exact amplitude formula (`main.tex:166-171`). -/
theorem rowAddPhi1_apply {n m : ℕ} (A : Matrix (Fin (2 ^ n)) (Fin (2 ^ m)) ℂ)
    {k l : Fin (2 ^ n)} (hkl : k ≠ l) (r₁ : BitString n) (c₁ : BitString m)
    (r₂ : BitString n) (b₁ : Bool) :
    (rowAddPhi1 A k l).ofLp (((r₁, c₁), r₂), b₁) =
      if r₂ = (BitString.equivFin n).symm k ∧ b₁ = true then
        (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * A (BitString.equivFin n r₁) (BitString.equivFin m c₁)
      else if r₂ = (BitString.equivFin n).symm l ∧ b₁ = false then
        (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * A (BitString.equivFin n r₁) (BitString.equivFin m c₁)
      else 0 := by
  have hne : (BitString.equivFin n).symm k ≠ (BitString.equivFin n).symm l :=
    fun h ↦ hkl ((BitString.equivFin n).symm.injective h)
  rw [rowAddPhi1, rowAddW1, unitaryEquiv_projCtrlNot_apply]
  simp only [prodState_apply, rowAddPhi0, encodeMatrix_apply, rowAddAuxState,
    WithLp.ofLp_smul, WithLp.ofLp_add, Pi.smul_apply, Pi.add_apply, smul_eq_mul, ket_apply]
  by_cases hrk : r₂ = (BitString.equivFin n).symm k
  · subst hrk
    cases b₁ <;> simp [hne, mul_comm]
  · by_cases hrl : r₂ = (BitString.equivFin n).symm l
    · subst hrl
      cases b₁ <;> simp [hne.symm, mul_comm]
    · cases b₁ <;> simp [hrk, hrl]

/-- Equivalence reassociating `RowAddSys n m × Bool` into
`(BitString n × BitString m) × (BitString n × Bool)`. -/
private def rowAddStep2ToMidLeft (n m : ℕ) :
    (RowAddSys n m × Bool) ≃ ((BitString n × BitString m) × (BitString n × Bool)) where
  toFun x := (x.1.1, (x.1.2, x.2))
  invFun y := ((y.1, y.2.1), y.2.2)
  left_inv _ := rfl
  right_inv _ := rfl

/-- Step 3 unitary `W^{(2)}_{R₁ B₁ B₂} = P_{R₁ B₁} ⊗ σ_x + (I - P_{R₁ B₁}) ⊗ I`
(`main.tex:186`). -/
noncomputable def rowAddW2 {n m : ℕ} (k : Fin (2 ^ n)) :
    Matrix.unitaryGroup (RowAddMid n m) ℂ :=
  projCtrlNot fun s : (BitString n × BitString m) × (BitString n × Bool) ↦
    s.1.1 = (BitString.equivFin n).symm k ∧ s.2.2 = false

/-- Step 3 state `|Φ₂⟩ = W^{(2)}_{R₁ B₁ B₂} (|Φ₁⟩ ⊗ |0⟩_{B₂})` (`main.tex:192`). -/
noncomputable def rowAddPhi2 {n m : ℕ} (A : Matrix (Fin (2 ^ n)) (Fin (2 ^ m)) ℂ)
    (k l : Fin (2 ^ n)) : EuclideanSpace ℂ (RowAddMid n m) :=
  unitaryEquiv (rowAddW2 k)
    (prodState (stateEquiv (rowAddStep2ToMidLeft n m) (rowAddPhi1 A k l)) (ket false))

/-- Step 3 exact amplitude formula (`main.tex:191-196`), separating the two useful branches
`B₁ B₂ = |10⟩, |01⟩` from the redundant branch `|g₁⟩ |00⟩_{B₁ B₂}`. -/
theorem rowAddPhi2_apply {n m : ℕ} (A : Matrix (Fin (2 ^ n)) (Fin (2 ^ m)) ℂ)
    {k l : Fin (2 ^ n)} (hkl : k ≠ l) (r₁ : BitString n) (c₁ : BitString m)
    (r₂ : BitString n) (b₁ b₂ : Bool) :
    (rowAddPhi2 A k l).ofLp (((r₁, c₁), (r₂, b₁)), b₂) =
      if r₂ = (BitString.equivFin n).symm k ∧ b₁ = true ∧ b₂ = false then
        (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * A (BitString.equivFin n r₁) (BitString.equivFin m c₁)
      else if r₁ = (BitString.equivFin n).symm k ∧ r₂ = (BitString.equivFin n).symm l ∧
          b₁ = false ∧ b₂ = true then
        (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * A k (BitString.equivFin m c₁)
      else if r₁ ≠ (BitString.equivFin n).symm k ∧ r₂ = (BitString.equivFin n).symm l ∧
          b₁ = false ∧ b₂ = false then
        (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * A (BitString.equivFin n r₁) (BitString.equivFin m c₁)
      else 0 := by
  have hne : (BitString.equivFin n).symm k ≠ (BitString.equivFin n).symm l :=
    fun h ↦ hkl ((BitString.equivFin n).symm.injective h)
  rw [rowAddPhi2, rowAddW2, unitaryEquiv_projCtrlNot_apply]
  simp only [prodState_apply, stateEquiv_apply, ket_apply]
  change (rowAddPhi1 A k l).ofLp (((r₁, c₁), r₂), b₁) *
      (if (if r₁ = (BitString.equivFin n).symm k ∧ b₁ = false then !b₂ else b₂) = false
        then 1 else 0) = _
  rw [rowAddPhi1_apply A hkl]
  by_cases h1 : r₁ = (BitString.equivFin n).symm k <;>
    by_cases h2 : r₂ = (BitString.equivFin n).symm k <;>
    by_cases h3 : r₂ = (BitString.equivFin n).symm l <;>
    cases b₁ <;> cases b₂ <;> simp_all

/-- Reindexing equivalence bringing `((R₁, R₂), B₂)` together for the Step 4 C-SWAP gate. -/
private def rowAddCswapEquiv (n m : ℕ) :
    RowAddMid n m ≃ ((BitString n × BitString n) × Bool) × (BitString m × Bool) where
  toFun x := (((x.1.1.1, x.1.2.1), x.2), (x.1.1.2, x.1.2.2))
  invFun y := (((y.1.1.1, y.2.1), (y.1.1.2, y.2.2)), y.1.2)
  left_inv _ := rfl
  right_inv _ := rfl

/-- Step 4 unitary `W^{(3)}_{R₁ R₂ B₂} = SWAP_{R₁, R₂} ⊗ |1⟩⟨1| + I ⊗ |0⟩⟨0|` (`main.tex:205`). -/
noncomputable def rowAddW3 (n m : ℕ) : Matrix.unitaryGroup (RowAddMid n m) ℂ :=
  reindexUnitary (rowAddCswapEquiv n m)
    (kronUnitary (cswapRegUnitary (BitString n)) (1 : Matrix.unitaryGroup (BitString m × Bool) ℂ))

/-- Step 4 state `|Φ₃⟩ = W^{(3)}_{R₁ R₂ B₂} |Φ₂⟩` (`main.tex:210`). -/
noncomputable def rowAddPhi3 {n m : ℕ} (A : Matrix (Fin (2 ^ n)) (Fin (2 ^ m)) ℂ)
    (k l : Fin (2 ^ n)) : EuclideanSpace ℂ (RowAddMid n m) :=
  unitaryEquiv (rowAddW3 n m) (rowAddPhi2 A k l)

/-- Action of `rowAddW3` swaps `R₁` and `R₂` precisely when `B₂ = true`. -/
theorem rowAddW3_apply {n m : ℕ} (ψ : EuclideanSpace ℂ (RowAddMid n m))
    (r₁ : BitString n) (c₁ : BitString m) (r₂ : BitString n) (b₁ b₂ : Bool) :
    (unitaryEquiv (rowAddW3 n m) ψ).ofLp (((r₁, c₁), (r₂, b₁)), b₂) =
      ψ.ofLp (((if b₂ then r₂ else r₁, c₁), (if b₂ then r₁ else r₂, b₁)), b₂) := by
  rw [rowAddW3, unitaryEquiv_reindexUnitary_apply, unitaryEquiv_kronOne_apply]
  have h := unitaryEquiv_cswapRegUnitary_apply
    (WithLp.toLp 2 fun q : (BitString n × BitString n) × Bool ↦
      (stateEquiv (rowAddCswapEquiv n m) ψ).ofLp (q, (c₁, b₁))) (r₁, r₂) b₂
  change (unitaryEquiv (cswapRegUnitary (BitString n))
    (WithLp.toLp 2 fun q : (BitString n × BitString n) × Bool ↦
      (stateEquiv (rowAddCswapEquiv n m) ψ).ofLp (q, (c₁, b₁)))).ofLp ((r₁, r₂), b₂) = _
  rw [h]
  cases b₂ <;> simp [rowAddCswapEquiv]

/-- Step 4 exact amplitude formula (`main.tex:209-216`). -/
theorem rowAddPhi3_apply {n m : ℕ} (A : Matrix (Fin (2 ^ n)) (Fin (2 ^ m)) ℂ)
    {k l : Fin (2 ^ n)} (hkl : k ≠ l) (r₁ : BitString n) (c₁ : BitString m)
    (r₂ : BitString n) (b₁ b₂ : Bool) :
    (rowAddPhi3 A k l).ofLp (((r₁, c₁), (r₂, b₁)), b₂) =
      if r₂ = (BitString.equivFin n).symm k ∧ b₁ = true ∧ b₂ = false then
        (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * A (BitString.equivFin n r₁) (BitString.equivFin m c₁)
      else if r₁ = (BitString.equivFin n).symm l ∧ r₂ = (BitString.equivFin n).symm k ∧
          b₁ = false ∧ b₂ = true then
        (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * A k (BitString.equivFin m c₁)
      else if r₁ ≠ (BitString.equivFin n).symm k ∧ r₂ = (BitString.equivFin n).symm l ∧
          b₁ = false ∧ b₂ = false then
        (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * A (BitString.equivFin n r₁) (BitString.equivFin m c₁)
      else 0 := by
  rw [rowAddPhi3, rowAddW3_apply, rowAddPhi2_apply A hkl]
  cases b₂ <;> simp [and_left_comm]

/-- Equivalence packing `RowAddMid n m × Bool` into `RowAddFull n m`. -/
private def rowAddPackEquiv (n m : ℕ) : (RowAddMid n m × Bool) ≃ RowAddFull n m where
  toFun x := ((x.1.1.1, x.1.1.2.1), (![x.1.1.2.2, x.1.2], x.2))
  invFun y := (((y.1.1, (y.1.2, y.2.1 0)), y.2.1 1), y.2.2)
  left_inv _ := rfl
  right_inv y := by
    rcases y with ⟨s, ⟨b12, b3⟩⟩
    refine Prod.ext rfl (Prod.ext ?_ rfl)
    funext i
    fin_cases i <;> rfl

/-- Step 5 unitary `W^{(4)}_{B₁ B₂ B₃} = I_{R₁ C₁ R₂} ⊗ (P_{B₁ B₂} ⊗ σ_x + (I - P_{B₁ B₂}) ⊗ I)`
with `P_{B₁ B₂} = |00⟩⟨00|` (`main.tex:224`). -/
noncomputable def rowAddW4 (n m : ℕ) : Matrix.unitaryGroup (RowAddFull n m) ℂ :=
  kronUnitary (1 : Matrix.unitaryGroup (RowAddSys n m) ℂ)
    (projCtrlNot fun b12 : BitString 2 ↦ b12 = allZeros 2)

/-- Step 5 state `|Φ₄⟩ = W^{(4)}_{B₁ B₂ B₃} (|Φ₃⟩ ⊗ |0⟩_{B₃})` (`main.tex:228`). -/
noncomputable def rowAddPhi4 {n m : ℕ} (A : Matrix (Fin (2 ^ n)) (Fin (2 ^ m)) ℂ)
    (k l : Fin (2 ^ n)) : EuclideanSpace ℂ (RowAddFull n m) :=
  unitaryEquiv (rowAddW4 n m)
    (stateEquiv (rowAddPackEquiv n m) (prodState (rowAddPhi3 A k l) (ket false)))

/-- Step 5 exact amplitude formula (`main.tex:227-234`): useful terms carry `|0⟩_{B₃}` and
redundant terms carry `|1⟩_{B₃}`. -/
theorem rowAddPhi4_apply {n m : ℕ} (A : Matrix (Fin (2 ^ n)) (Fin (2 ^ m)) ℂ)
    {k l : Fin (2 ^ n)} (hkl : k ≠ l) (r₁ : BitString n) (c₁ : BitString m)
    (r₂ : BitString n) (b12 : BitString 2) (b₃ : Bool) :
    (rowAddPhi4 A k l).ofLp (((r₁, c₁), r₂), (b12, b₃)) =
      if r₂ = (BitString.equivFin n).symm k ∧ b12 0 = true ∧ b12 1 = false ∧ b₃ = false then
        (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * A (BitString.equivFin n r₁) (BitString.equivFin m c₁)
      else if r₁ = (BitString.equivFin n).symm l ∧ r₂ = (BitString.equivFin n).symm k ∧
          b12 0 = false ∧ b12 1 = true ∧ b₃ = false then
        (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * A k (BitString.equivFin m c₁)
      else if r₁ ≠ (BitString.equivFin n).symm k ∧ r₂ = (BitString.equivFin n).symm l ∧
          b12 0 = false ∧ b12 1 = false ∧ b₃ = true then
        (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * A (BitString.equivFin n r₁) (BitString.equivFin m c₁)
      else 0 := by
  rw [rowAddPhi4, rowAddW4, unitaryEquiv_oneKron_apply]
  have hact := unitaryEquiv_projCtrlNot_apply (fun b : BitString 2 ↦ b = allZeros 2)
    (WithLp.toLp 2 fun x : BitString 2 × Bool ↦
      (stateEquiv (rowAddPackEquiv n m) (prodState (rowAddPhi3 A k l) (ket false))).ofLp
        (((r₁, c₁), r₂), x)) b12 b₃
  change (unitaryEquiv (projCtrlNot fun b : BitString 2 ↦ b = allZeros 2)
    (WithLp.toLp 2 fun x : BitString 2 × Bool ↦
      (stateEquiv (rowAddPackEquiv n m) (prodState (rowAddPhi3 A k l) (ket false))).ofLp
        (((r₁, c₁), r₂), x))).ofLp (b12, b₃) = _
  rw [hact]
  simp only [stateEquiv_apply, prodState_apply, ket_apply]
  change (rowAddPhi3 A k l).ofLp (((r₁, c₁), (r₂, b12 0)), b12 1) *
      (if (if b12 = allZeros 2 then !b₃ else b₃) = false then 1 else 0) = _
  rw [rowAddPhi3_apply A hkl]
  have hall : b12 = allZeros 2 ↔ b12 0 = false ∧ b12 1 = false := by
    constructor
    · intro h; rw [h]; simp
    · rintro ⟨h0, h1⟩; funext i; fin_cases i <;> simp [h0, h1]
  by_cases h0 : b12 0 = true <;> by_cases h1 : b12 1 = true <;> cases b₃ <;> simp_all

/-- Step 6 unitary `W^{(5)}_{B₁ B₂} = I_{R₁ C₁ R₂} ⊗ H^{⊗ 2}_{B₁ B₂} ⊗ I_{B₃}` (`main.tex:242`). -/
noncomputable def rowAddW5 (n m : ℕ) : Matrix.unitaryGroup (RowAddFull n m) ℂ :=
  kronUnitary (1 : Matrix.unitaryGroup (RowAddSys n m) ℂ)
    (kronUnitary (hadamardTensorUnitary 2) (1 : Matrix.unitaryGroup Bool ℂ))

/-- Step 6 state `|Φ₅⟩ = W^{(5)}_{B₁ B₂} |Φ₄⟩` (`main.tex:244`). -/
noncomputable def rowAddPhi5 {n m : ℕ} (A : Matrix (Fin (2 ^ n)) (Fin (2 ^ m)) ℂ)
    (k l : Fin (2 ^ n)) : EuclideanSpace ℂ (RowAddFull n m) :=
  unitaryEquiv (rowAddW5 n m) (rowAddPhi4 A k l)

/-- Step 6: `|Φ₅⟩` is a unit vector when `A` is normalized and `k ≠ l`. -/
theorem norm_rowAddPhi5 {n m : ℕ} {A : Matrix (Fin (2 ^ n)) (Fin (2 ^ m)) ℂ}
    (hA : IsNormalizedMatrix A) {k l : Fin (2 ^ n)} (hkl : k ≠ l) :
    ‖rowAddPhi5 A k l‖ = 1 := by
  simp only [rowAddPhi5, rowAddPhi4, rowAddPhi3, rowAddPhi2, rowAddPhi1,
    LinearIsometryEquiv.norm_map, norm_prodState, norm_ket, mul_one, norm_rowAddPhi0 hA hkl]

/-- Step 6 exact `|000⟩_{B₁ B₂ B₃}` conditional state (`main.tex:244-249`):
`(⟨000|_{B₁ B₂ B₃} ⊗ I) |Φ₅⟩ = (1 / (√2)^3) (|Ψ(rowAdd A k l)⟩ ⊗ |k⟩_{R₂})`. -/
theorem rowAdd_condState {n m : ℕ} (A : Matrix (Fin (2 ^ n)) (Fin (2 ^ m)) ℂ)
    {k l : Fin (2 ^ n)} (hkl : k ≠ l) :
    ancillaCondState (allZeros 2, false) (rowAddPhi5 A k l) =
      ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ 3) •
        prodState (encodeMatrix (rowAdd A k l)) (ket ((BitString.equivFin n).symm k)) := by
  ext ⟨⟨r₁, c₁⟩, r₂⟩
  rw [ancillaCondState_apply, rowAddPhi5, rowAddW5, unitaryEquiv_oneKron_apply]
  have hhad := unitaryEquiv_hadamardTensor_kronOne_apply_allZeros (β := Bool) 2
    (WithLp.toLp 2 fun x : BitString 2 × Bool ↦ (rowAddPhi4 A k l).ofLp (((r₁, c₁), r₂), x)) false
  change (unitaryEquiv (kronUnitary (hadamardTensorUnitary 2) 1)
    (WithLp.toLp 2 fun x : BitString 2 × Bool ↦ (rowAddPhi4 A k l).ofLp (((r₁, c₁), r₂), x))).ofLp
      (allZeros 2, false) = _
  rw [hhad]
  have hsum :
      (∑ x : BitString 2, (rowAddPhi4 A k l).ofLp (((r₁, c₁), r₂), (x, false))) =
        (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
          (if r₂ = (BitString.equivFin n).symm k then
            rowAdd A k l (BitString.equivFin n r₁) (BitString.equivFin m c₁)
          else 0) := by
    have h4 : ∀ x : BitString 2,
        (rowAddPhi4 A k l).ofLp (((r₁, c₁), r₂), (x, false)) =
          (if x = ![true, false] ∧ r₂ = (BitString.equivFin n).symm k then
            (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * A (BitString.equivFin n r₁) (BitString.equivFin m c₁)
          else 0) +
          (if x = ![false, true] ∧ r₁ = (BitString.equivFin n).symm l ∧
              r₂ = (BitString.equivFin n).symm k then
            (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * A k (BitString.equivFin m c₁)
          else 0) := fun x ↦ by
      rw [rowAddPhi4_apply A hkl]
      have hx1 : x = ![true, false] ↔ x 0 = true ∧ x 1 = false := by
        constructor
        · intro h; rw [h]; simp
        · rintro ⟨h0, h1⟩; funext i; fin_cases i <;> simp [h0, h1]
      have hx2 : x = ![false, true] ↔ x 0 = false ∧ x 1 = true := by
        constructor
        · intro h; rw [h]; simp
        · rintro ⟨h0, h1⟩; funext i; fin_cases i <;> simp [h0, h1]
      simp only [hx1, hx2]
      by_cases h0 : x 0 = true <;> by_cases h1 : x 1 = true <;>
        by_cases hr2 : r₂ = (BitString.equivFin n).symm k <;>
        by_cases hr1 : r₁ = (BitString.equivFin n).symm l <;> simp_all
    simp_rw [h4, Finset.sum_add_distrib]
    have hs1 :
        (∑ x : BitString 2,
          if x = ![true, false] ∧ r₂ = (BitString.equivFin n).symm k then
            (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * A (BitString.equivFin n r₁) (BitString.equivFin m c₁)
          else 0) =
          if r₂ = (BitString.equivFin n).symm k then
            (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * A (BitString.equivFin n r₁) (BitString.equivFin m c₁)
          else 0 := by
      rw [Finset.sum_eq_single ![true, false]]
      · simp
      · intro x _ hx; simp [hx]
      · simp
    have hs2 :
        (∑ x : BitString 2,
          if x = ![false, true] ∧ r₁ = (BitString.equivFin n).symm l ∧
              r₂ = (BitString.equivFin n).symm k then
            (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * A k (BitString.equivFin m c₁)
          else 0) =
          if r₁ = (BitString.equivFin n).symm l ∧ r₂ = (BitString.equivFin n).symm k then
            (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * A k (BitString.equivFin m c₁)
          else 0 := by
      rw [Finset.sum_eq_single ![false, true]]
      · simp
      · intro x _ hx; simp [hx]
      · simp
    rw [hs1, hs2]
    by_cases hr2 : r₂ = (BitString.equivFin n).symm k
    · have hiff : r₁ = (BitString.equivFin n).symm l ↔ BitString.equivFin n r₁ = l :=
        Equiv.eq_symm_apply (BitString.equivFin n)
      by_cases hr1 : r₁ = (BitString.equivFin n).symm l
      · simp [hr2, hr1, mul_add]
      · have hfin : BitString.equivFin n r₁ ≠ l := fun h ↦ hr1 (hiff.mpr h)
        simp [hr2, hr1, hfin]
    · simp [hr2]
  change (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ 2 *
      (∑ x : BitString 2, (rowAddPhi4 A k l).ofLp (((r₁, c₁), r₂), (x, false))) = _
  rw [hsum]
  simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, prodState_apply, encodeMatrix_apply,
    ket_apply]
  by_cases hr2 : r₂ = (BitString.equivFin n).symm k
  · simp only [hr2, ↓reduceIte, mul_one]; ring
  · simp [hr2]

/-- Step 7: exact measurement success probability `G^2 / 8` for observing `|000⟩_{B₁ B₂ B₃}`
(`main.tex:270`). -/
theorem rowAdd_measureProb {n m : ℕ} (A : Matrix (Fin (2 ^ n)) (Fin (2 ^ m)) ℂ)
    {k l : Fin (2 ^ n)} (hkl : k ≠ l) :
    ancillaMeasureProb (allZeros 2, false) (rowAddPhi5 A k l) = (rowAddNorm A k l) ^ 2 / 8 := by
  rw [ancillaMeasureProb_eq_norm_sq, rowAdd_condState A hkl, norm_smul, norm_prodState, norm_ket,
    mul_one, mul_pow, norm_pow, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg 2)), ← rowAddNorm_sq_eq_norm_sq]
  have h8 : (((Real.sqrt 2)⁻¹) ^ 3) ^ 2 = (1 : ℝ) / 8 := by
    rw [inv_pow, inv_pow, ← pow_mul, show (3 * 2 : ℕ) = 2 * 3 by norm_num, pow_mul,
      Real.sq_sqrt (by norm_num)]
    norm_num
  rw [h8]
  ring

/-- Step 7: PMF marginal measurement probability on `B₁ B₂ B₃` via `Cslib.Quantum.measure`. -/
theorem rowAdd_measure_map_snd {n m : ℕ} {A : Matrix (Fin (2 ^ n)) (Fin (2 ^ m)) ℂ}
    (hA : IsNormalizedMatrix A) {k l : Fin (2 ^ n)} (hkl : k ≠ l) :
    (Cslib.Quantum.measure (rowAddPhi5 A k l) (norm_rowAddPhi5 hA hkl)).map Prod.snd
        (allZeros 2, false) =
      ENNReal.ofReal ((rowAddNorm A k l) ^ 2 / 8) := by
  rw [measure_map_snd_apply, rowAdd_measureProb A hkl]

/-- Step 7: exact post-measurement state `|Φ₆⟩ = |Ψ_out⟩ ⊗ |k⟩_{R₂}` with
`|Ψ_out⟩ = (1 / G) |Ψ(rowAdd A k l)⟩` (`main.tex:258-268`). -/
theorem rowAdd_postMeasure {n m : ℕ} (A : Matrix (Fin (2 ^ n)) (Fin (2 ^ m)) ℂ)
    {k l : Fin (2 ^ n)} (hkl : k ≠ l) :
    ancillaPostMeasure (allZeros 2, false) (rowAddPhi5 A k l) =
      prodState ((((rowAddNorm A k l)⁻¹ : ℝ) : ℂ) • encodeMatrix (rowAdd A k l))
        (ket ((BitString.equivFin n).symm k)) := by
  rw [ancillaPostMeasure_eq, rowAdd_condState A hkl, norm_smul, norm_prodState, norm_ket, mul_one,
    norm_pow, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg 2)), ← rowAddNorm_eq_norm, smul_smul,
    prodState_smul_left]
  congr 1
  have hpos : (0 : ℝ) < (Real.sqrt 2)⁻¹ ^ 3 := by positivity
  rw [mul_inv, Complex.ofReal_mul, mul_assoc]
  have hcancel : ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ 3 * ((((Real.sqrt 2)⁻¹ ^ 3)⁻¹ : ℝ) : ℂ)) = 1 := by
    have h1 : ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ 3) = ((((Real.sqrt 2)⁻¹ ^ 3 : ℝ) : ℂ)) := by
      push_cast; rfl
    rw [h1, ← Complex.ofReal_mul, mul_inv_cancel₀ (ne_of_gt hpos), Complex.ofReal_one]
  rw [mul_comm ((((Real.sqrt 2)⁻¹ ^ 3)⁻¹ : ℝ) : ℂ), mul_assoc, hcancel, mul_one]

/-- Step 7: the post-measurement state `|Φ₆⟩` has unit norm for every normalized matrix `A` and
distinct rows `k ≠ l`. -/
theorem norm_rowAdd_postMeasure {n m : ℕ} {A : Matrix (Fin (2 ^ n)) (Fin (2 ^ m)) ℂ}
    (hA : IsNormalizedMatrix A) {k l : Fin (2 ^ n)} (hkl : k ≠ l) :
    ‖ancillaPostMeasure (allZeros 2, false) (rowAddPhi5 A k l)‖ = 1 := by
  refine norm_ancillaPostMeasure _ _ ?_
  intro h0
  have hprob := rowAdd_measureProb A hkl
  rw [ancillaMeasureProb_eq_norm_sq, h0, norm_zero, zero_pow two_ne_zero] at hprob
  have hpos := rowAddNorm_pos hA hkl
  nlinarith

/-! ### Explicit `{H, NOT, CNOT, Toffoli}` quantum circuit and `O(n)` complexity (`main.tex:272`) -/

/-- Total qubit count for the elementary `{H, NOT, CNOT, Toffoli}` row-addition circuit:
`R₁` (`n`), `C₁` (`m`), `R₂` (`n`), `B₁, B₂, B₃` (`3`), and `n` clean Kitaev scratch ancillas. -/
abbrev rowAddWidth (n m : ℕ) : ℕ := 3 * n + m + 3

/-- Wire list of the `n` clean scratch ancillas `[2*n + m + 3, 3*n + m + 3)`. -/
def rowAddScratchWires (n m : ℕ) : List ℕ :=
  (List.range n).map fun j ↦ 2 * n + m + 3 + j

/-- Classical portion (`W^{(1)}` through `W^{(4)}`) of the elementary row-addition circuit. -/
def rowAddClassicalCodes (n m : ℕ) (k : Fin (2 ^ n)) : List GateCode :=
  let kBits := (BitString.equivFin n).symm k
  let b1 := 2 * n + m
  let b2 := 2 * n + m + 1
  let b3 := 2 * n + m + 2
  let sc := rowAddScratchWires n m
  mcxCodes (regCtrlList (n + m) kBits) b1 sc ++
  mcxCodes (regCtrlList 0 kBits ++ [(b1, false)]) b2 sc ++
  cswapRegCodes b2 0 (n + m) n ++
  mcxCodes [(b1, false), (b2, false)] b3 []

/-- Complete elementary `{H, NOT, CNOT, Toffoli}` gate-code circuit for Section 2.1. -/
def rowAddCodes (n m : ℕ) (k : Fin (2 ^ n)) : List GateCode :=
  rowAddClassicalCodes n m k ++ hadamardCodes (2 * n + m) 2

/-- Linear gate-count complexity `O(n)` (`≤ 11 * n + 17`), independent of `m` (`main.tex:272`). -/
theorem rowAddCodes_length_le (n m : ℕ) (k : Fin (2 ^ n)) :
    (rowAddCodes n m k).length ≤ 11 * n + 17 := by
  simp only [rowAddCodes, rowAddClassicalCodes, List.length_append, length_hadamardCodes,
    length_cswapRegCodes]
  have h1 := length_mcxCodes_le (regCtrlList (n + m) ((BitString.equivFin n).symm k))
    (2 * n + m) (rowAddScratchWires n m)
  have h2 := length_mcxCodes_le
    (regCtrlList 0 ((BitString.equivFin n).symm k) ++ [(2 * n + m, false)])
    (2 * n + m + 1) (rowAddScratchWires n m)
  have h4 := length_mcxCodes_le [(2 * n + m, false), (2 * n + m + 1, false)]
    (2 * n + m + 2) []
  simp only [List.length_append, List.length_cons, List.length_nil, length_regCtrlList] at h1 h2 h4
  omega

private lemma nodup_map_add (o k : ℕ) : ((List.range k).map fun j ↦ o + j).Nodup :=
  List.Nodup.map (fun _ _ h ↦ by omega) List.nodup_range

private lemma mem_map_range_iff {o k w : ℕ} :
    w ∈ (List.range k).map (fun j ↦ o + j) ↔ o ≤ w ∧ w < o + k := by
  simp only [List.mem_map, List.mem_range]
  constructor
  · rintro ⟨j, hj, rfl⟩; omega
  · intro ⟨h1, h2⟩; exact ⟨w - o, by omega, by omega⟩

/-- Classicality and well-formedness of `rowAddClassicalCodes`. -/
theorem isClassical_rowAddClassicalCodes (n m : ℕ) (k : Fin (2 ^ n)) :
    IsClassical (rowAddWidth n m) (rowAddClassicalCodes n m k) := by
  simp only [rowAddClassicalCodes, IsClassical.append]
  have hsc_len : (rowAddScratchWires n m).length = n := by simp [rowAddScratchWires]
  have hsc_nd : (rowAddScratchWires n m).Nodup := nodup_map_add (2 * n + m + 3) n
  have h1 : IsClassical (rowAddWidth n m)
      (mcxCodes (regCtrlList (n + m) ((BitString.equivFin n).symm k)) (2 * n + m)
        (rowAddScratchWires n m)) := by
    refine isClassical_mcxCodes _ _ _ (by simp [hsc_len]) ?_ ?_
    · rw [map_fst_regCtrlList, List.cons_append, List.nodup_cons, List.nodup_append]
      refine ⟨?_, nodup_map_add (n + m) n, hsc_nd, ?_⟩
      · simp only [List.mem_append, rowAddScratchWires, mem_map_range_iff]
        omega
      · intro a ha b hb
        simp only [rowAddScratchWires, mem_map_range_iff] at ha hb
        omega
    · intro w hw
      simp only [map_fst_regCtrlList, rowAddScratchWires, List.mem_append, List.mem_cons,
        mem_map_range_iff] at hw
      dsimp only [rowAddWidth]; omega
  have h2 : IsClassical (rowAddWidth n m)
      (mcxCodes (regCtrlList 0 ((BitString.equivFin n).symm k) ++ [(2 * n + m, false)])
        (2 * n + m + 1) (rowAddScratchWires n m)) := by
    refine isClassical_mcxCodes _ _ _ (by simp [hsc_len]) ?_ ?_
    · rw [List.map_append, map_fst_regCtrlList, List.map_cons, List.map_nil, List.cons_append,
        List.nodup_cons, List.nodup_append, List.nodup_append]
      refine ⟨?_, ⟨nodup_map_add 0 n, by simp, ?_⟩, hsc_nd, ?_⟩
      · simp only [List.mem_append, List.mem_singleton, rowAddScratchWires, mem_map_range_iff]
        omega
      · intro a ha b hb
        simp only [List.mem_singleton, mem_map_range_iff] at ha hb
        omega
      · intro a ha b hb
        simp only [List.mem_append, List.mem_singleton, rowAddScratchWires,
          mem_map_range_iff] at ha hb
        omega
    · intro w hw
      simp only [List.map_append, map_fst_regCtrlList, List.map_cons, List.map_nil,
        rowAddScratchWires, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
        mem_map_range_iff] at hw
      dsimp only [rowAddWidth]; omega
  have h3 : IsClassical (rowAddWidth n m) (cswapRegCodes (2 * n + m + 1) 0 (n + m) n) :=
    isClassical_cswapRegCodes _ _ _ _ (Or.inl (by omega)) (Or.inr (by omega)) (Or.inr (by omega))
      (by dsimp only [rowAddWidth]; omega) (by dsimp only [rowAddWidth]; omega)
      (by dsimp only [rowAddWidth]; omega)
  have h4 : IsClassical (rowAddWidth n m)
      (mcxCodes [(2 * n + m, false), (2 * n + m + 1, false)] (2 * n + m + 2) []) := by
    refine isClassical_mcxCodes _ _ _ (by simp) ?_ ?_
    · simp only [List.map_cons, List.map_nil, List.append_nil, List.nodup_cons, List.mem_cons,
        List.not_mem_nil, or_false, List.nodup_nil, and_true, not_or, not_false_eq_true]
      omega
    · intro w hw
      simp only [List.map_cons, List.map_nil, List.append_nil, List.mem_cons, List.not_mem_nil,
        or_false] at hw
      dsimp only [rowAddWidth] at hw ⊢
      omega
  exact ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩

/-- Every gate code in `rowAddCodes n m k` is well formed on `rowAddWidth n m` qubits. -/
theorem rowAddCodes_wellFormed (n m : ℕ) (k : Fin (2 ^ n)) :
    ∀ g ∈ rowAddCodes n m k, g.WellFormed (rowAddWidth n m) := by
  intro g hg
  rcases List.mem_append.mp hg with hc | hh
  · exact (isClassical_rowAddClassicalCodes n m k g hc).2
  · exact wellFormed_hadamardCodes (W := rowAddWidth n m) (by dsimp only [rowAddWidth]; omega) g hh

/-- The compiled quantum circuit `Circuit.ofCodes (rowAddWidth n m) (rowAddCodes n m k)` uses
exclusively gates from `elementaryGateSet` and has `≤ 11 * n + 17` gates (`O(n)`). -/
theorem rowAdd_circuit_complexity (n m : ℕ) (k : Fin (2 ^ n)) :
    (Circuit.ofCodes (rowAddWidth n m) (rowAddCodes n m k)).IsOver elementaryGateSet ∧
    (Circuit.ofCodes (rowAddWidth n m) (rowAddCodes n m k)).length ≤ 11 * n + 17 :=
  ⟨isOver_ofCodes _ _, (length_ofCodes_le _ _).trans (rowAddCodes_length_le n m k)⟩

/-- Wire-layout equivalence packing `RowAddFull n m × BitString n` (primary registers, ancillas
`B₁, B₂, B₃`, and `n` clean scratch qubits) onto `BitString (rowAddWidth n m)`. -/
def rowAddWireEquiv (n m : ℕ) :
    (RowAddFull n m × BitString n) ≃ BitString (rowAddWidth n m) where
  toFun s q :=
    if h1 : q.val < n then s.1.1.1.1 ⟨q.val, h1⟩
    else if h2 : q.val < n + m then s.1.1.1.2 ⟨q.val - n, by omega⟩
    else if h3 : q.val < 2 * n + m then s.1.1.2 ⟨q.val - (n + m), by omega⟩
    else if h4 : q.val = 2 * n + m then s.1.2.1 0
    else if h5 : q.val = 2 * n + m + 1 then s.1.2.1 1
    else if h6 : q.val = 2 * n + m + 2 then s.1.2.2
    else s.2 ⟨q.val - (2 * n + m + 3), by
      have hq : q.val < 3 * n + m + 3 := q.isLt
      omega⟩
  invFun x :=
    ((((fun i ↦ x ⟨i.val, by dsimp only [rowAddWidth]; omega⟩,
        fun j ↦ x ⟨n + j.val, by dsimp only [rowAddWidth]; omega⟩),
       fun i ↦ x ⟨n + m + i.val, by dsimp only [rowAddWidth]; omega⟩),
      (![x ⟨2 * n + m, by dsimp only [rowAddWidth]; omega⟩,
         x ⟨2 * n + m + 1, by dsimp only [rowAddWidth]; omega⟩],
       x ⟨2 * n + m + 2, by dsimp only [rowAddWidth]; omega⟩)),
     fun i ↦ x ⟨2 * n + m + 3 + i.val, by dsimp only [rowAddWidth]; omega⟩)
  left_inv s := by
    rcases s with ⟨⟨⟨⟨r₁, c₁⟩, r₂⟩, ⟨b12, b₃⟩⟩, sc⟩
    refine Prod.ext (Prod.ext (Prod.ext (Prod.ext ?_ ?_) ?_) (Prod.ext ?_ ?_)) ?_
    · funext i; simp [i.isLt]
    · funext j; have := j.isLt; dsimp
      split_ifs <;> first | (congr 1; apply Fin.ext; dsimp; omega) | omega
    · funext i; have := i.isLt; dsimp
      split_ifs <;> first | (congr 1; apply Fin.ext; dsimp; omega) | omega
    · funext i; fin_cases i <;> (dsimp; split_ifs <;> first | rfl | omega)
    · dsimp; split_ifs <;> first | rfl | omega
    · funext i; have := i.isLt; dsimp
      split_ifs <;> first | (congr 1; apply Fin.ext; dsimp; omega) | omega
  right_inv x := by
    funext q
    dsimp
    split_ifs <;> first | rfl | (congr 1; apply Fin.ext; dsimp; omega)

/-- Initial flat qubit state for the elementary row-addition circuit:
`|Φ₀⟩ ⊗ |000⟩_{B₁ B₂ B₃} ⊗ |0^n⟩_{scratch}`. -/
noncomputable def rowAddCircuitInit {n m : ℕ} (A : Matrix (Fin (2 ^ n)) (Fin (2 ^ m)) ℂ)
    (k l : Fin (2 ^ n)) : Qubits (rowAddWidth n m) :=
  stateEquiv (rowAddWireEquiv n m)
    (prodState (prodState (rowAddPhi0 A k l) (ket (allZeros 2, false))) (ket (allZeros n)))

private lemma eval_classical_apply_add {W : ℕ} {gs : List GateCode} (hcl : IsClassical W gs)
    (ψ : Qubits W) (y : BitString W) :
    (Circuit.eval (Circuit.ofCodes W gs) ψ).ofLp y =
      ∑ x : BitString W, if y = classicalRun gs x then ψ.ofLp x else 0 := by
  conv_lhs => rw [(sum_smul_ket ψ).symm]
  simp only [map_sum, map_smul, Circuit.eval_ofCodes_ket hcl, WithLp.ofLp_sum, WithLp.ofLp_smul,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ket_apply, mul_ite, mul_one, mul_zero]

/-- Exact computational-basis action of `rowAddClassicalCodes` on clean ancillas. -/
private lemma rowAddClassicalCodes_run (n m : ℕ) (k : Fin (2 ^ n))
    (r₁ : BitString n) (c₁ : BitString m) (r₂ : BitString n) :
    classicalRun (rowAddClassicalCodes n m k)
      (rowAddWireEquiv n m (((((r₁, c₁), r₂), (allZeros 2, false)), allZeros n))) =
    rowAddWireEquiv n m
      (((((if r₁ = (BitString.equivFin n).symm k ∧ r₂ ≠ (BitString.equivFin n).symm k
           then r₂ else r₁, c₁),
         if r₁ = (BitString.equivFin n).symm k ∧ r₂ ≠ (BitString.equivFin n).symm k
           then r₁ else r₂),
        (![decide (r₂ = (BitString.equivFin n).symm k),
           decide (r₁ = (BitString.equivFin n).symm k ∧ r₂ ≠ (BitString.equivFin n).symm k)],
         decide (r₂ ≠ (BitString.equivFin n).symm k ∧
           ¬ (r₁ = (BitString.equivFin n).symm k ∧ r₂ ≠ (BitString.equivFin n).symm k)))),
        allZeros n)) := by
  set kBits := (BitString.equivFin n).symm k
  set x0 := rowAddWireEquiv n m (((((r₁, c₁), r₂), (allZeros 2, false)), allZeros n))
  have hx0_r1 : ∀ i : Fin n, readBit x0 i.val = r₁ i := fun i ↦ by
    rw [readBit_of_lt _ (by dsimp only [rowAddWidth]; omega)]
    simp [x0, rowAddWireEquiv, i.isLt]
  have hx0_c1 : ∀ j : Fin m, readBit x0 (n + j.val) = c₁ j := fun j ↦ by
    have := j.isLt
    rw [readBit_of_lt _ (by dsimp only [rowAddWidth]; omega)]
    simp only [x0, rowAddWireEquiv, Equiv.coe_fn_mk]
    split_ifs <;> first | (congr 1; apply Fin.ext; dsimp; omega) | omega
  have hx0_r2 : ∀ i : Fin n, readBit x0 (n + m + i.val) = r₂ i := fun i ↦ by
    have := i.isLt
    rw [readBit_of_lt _ (by dsimp only [rowAddWidth]; omega)]
    simp only [x0, rowAddWireEquiv, Equiv.coe_fn_mk]
    split_ifs <;> first | (congr 1; apply Fin.ext; dsimp; omega) | omega
  have hx0_b1 : readBit x0 (2 * n + m) = false := by
    rw [readBit_of_lt _ (by dsimp only [rowAddWidth]; omega)]
    simp only [x0, rowAddWireEquiv, Equiv.coe_fn_mk]
    split_ifs <;> first | exact allZeros_apply 2 0 | omega
  have hx0_b2 : readBit x0 (2 * n + m + 1) = false := by
    rw [readBit_of_lt _ (by dsimp only [rowAddWidth]; omega)]
    simp only [x0, rowAddWireEquiv, Equiv.coe_fn_mk]
    split_ifs <;> first | exact allZeros_apply 2 1 | omega
  have hx0_b3 : readBit x0 (2 * n + m + 2) = false := by
    rw [readBit_of_lt _ (by dsimp only [rowAddWidth]; omega)]
    simp only [x0, rowAddWireEquiv, Equiv.coe_fn_mk]
    split_ifs <;> first | rfl | omega
  have hx0_sc : ∀ a ∈ rowAddScratchWires n m, readBit x0 a = false := fun a ha ↦ by
    simp only [rowAddScratchWires, mem_map_range_iff] at ha
    rw [readBit_of_lt _ (by dsimp only [rowAddWidth]; omega)]
    simp only [x0, rowAddWireEquiv, Equiv.coe_fn_mk]
    split_ifs <;> first | exact allZeros_apply n _ | omega
  have hsc_len : (rowAddScratchWires n m).length = n := by simp [rowAddScratchWires]
  have hsc_nd : (rowAddScratchWires n m).Nodup := nodup_map_add (2 * n + m + 3) n
  -- Step 2: W1
  set x1 := classicalRun (mcxCodes (regCtrlList (n + m) kBits) (2 * n + m)
    (rowAddScratchWires n m)) x0
  have hx1 : ∀ q, readBit x1 q =
      if q = 2 * n + m then decide (r₂ = kBits) else readBit x0 q := fun q ↦ by
    have h := readBit_classicalRun_mcxCodes (W := rowAddWidth n m)
      (regCtrlList (n + m) kBits) (2 * n + m) (rowAddScratchWires n m)
      (by simp [hsc_len])
      (by
        rw [map_fst_regCtrlList, List.cons_append, List.nodup_cons, List.nodup_append]
        refine ⟨?_, nodup_map_add (n + m) n, hsc_nd, ?_⟩
        · simp only [List.mem_append, rowAddScratchWires, mem_map_range_iff]; omega
        · intro a ha b hb
          simp only [rowAddScratchWires, mem_map_range_iff] at ha hb; omega)
      (fun w hw ↦ by
        simp only [map_fst_regCtrlList, rowAddScratchWires, List.mem_append, List.mem_cons,
          mem_map_range_iff] at hw; dsimp only [rowAddWidth]; omega)
      x0 hx0_sc q
    rw [all_regCtrlList] at h
    have heq : (∀ i : Fin n, readBit x0 (n + m + i.val) = kBits i) ↔ r₂ = kBits := by
      simp [hx0_r2, funext_iff]
    simpa [x1, hx0_b1, heq] using h
  -- Step 3: W2
  set x2 := classicalRun (mcxCodes (regCtrlList 0 kBits ++ [(2 * n + m, false)])
    (2 * n + m + 1) (rowAddScratchWires n m)) x1
  have hx2 : ∀ q, readBit x2 q =
      if q = 2 * n + m + 1 then decide (r₁ = kBits ∧ r₂ ≠ kBits) else readBit x1 q := fun q ↦ by
    have h := readBit_classicalRun_mcxCodes (W := rowAddWidth n m)
      (regCtrlList 0 kBits ++ [(2 * n + m, false)]) (2 * n + m + 1) (rowAddScratchWires n m)
      (by simp [hsc_len])
      (by
        rw [List.map_append, map_fst_regCtrlList, List.map_cons, List.map_nil, List.cons_append,
          List.nodup_cons, List.nodup_append, List.nodup_append]
        refine ⟨?_, ⟨nodup_map_add 0 n, by simp, ?_⟩, hsc_nd, ?_⟩
        · simp only [List.mem_append, List.mem_singleton, rowAddScratchWires,
            mem_map_range_iff]; omega
        · intro a ha b hb; simp only [List.mem_singleton, mem_map_range_iff] at ha hb; omega
        · intro a ha b hb
          simp only [List.mem_append, List.mem_singleton, rowAddScratchWires,
            mem_map_range_iff] at ha hb; omega)
      (fun w hw ↦ by
        simp only [List.map_append, map_fst_regCtrlList, List.map_cons, List.map_nil,
          rowAddScratchWires, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
          mem_map_range_iff] at hw; dsimp only [rowAddWidth]; omega)
      x1
      (fun a ha ↦ by
        rw [hx1 a]
        have hne : a ≠ 2 * n + m := by
          simp only [rowAddScratchWires, mem_map_range_iff] at ha; omega
        simp [hne, hx0_sc a ha]) q
    rw [List.all_append, all_regCtrlList] at h
    have hread : ∀ i : Fin n, readBit x1 i.val = r₁ i := fun i ↦ by
      rw [hx1 i.val, ite_eq_right_iff.mpr (by omega), hx0_r1 i]
    have hr1_eq : (∀ i : Fin n, readBit x1 i.val = kBits i) ↔ r₁ = kBits := by
      simp_rw [hread]
      exact funext_iff.symm
    have hb1_val : readBit x1 (2 * n + m) = decide (r₂ = kBits) := by simp [hx1]
    have hb2_val : readBit x1 (2 * n + m + 1) = false := by
      rw [hx1, ite_eq_right_iff.mpr (by omega), hx0_b2]
    have hcond :
        (decide (∀ i : Fin n, readBit x1 (0 + i.val) = kBits i) &&
          ([(2 * n + m, false)].all fun p ↦ readBit x1 p.1 == p.2)) =
          decide (r₁ = kBits ∧ r₂ ≠ kBits) := by
      simp only [zero_add, hr1_eq, List.all_cons, List.all_nil, Bool.and_true, hb1_val]
      by_cases h1 : r₁ = kBits <;> by_cases h2 : r₂ = kBits <;> simp [h1, h2]
    rw [hb2_val, hcond, Bool.false_xor] at h
    exact h
  -- Step 4: W3 (C-SWAP)
  set x3 := classicalRun (cswapRegCodes (2 * n + m + 1) 0 (n + m) n) x2
  have hx3 : ∀ q, readBit x3 q =
      if r₁ = kBits ∧ r₂ ≠ kBits then
        if q < n then readBit x0 (n + m + q)
        else if n + m ≤ q ∧ q < 2 * n + m then readBit x0 (q - (n + m))
        else readBit x2 q
      else readBit x2 q := fun q ↦ by
    have h := readBit_classicalRun_cswapRegCodes (W := rowAddWidth n m)
      (2 * n + m + 1) 0 (n + m) n (Or.inl (by omega)) (Or.inr (by omega)) (Or.inr (by omega))
      (by dsimp only [rowAddWidth]; omega) (by dsimp only [rowAddWidth]; omega) x2 q
    have hctrl : readBit x2 (2 * n + m + 1) = decide (r₁ = kBits ∧ r₂ ≠ kBits) := by simp [hx2]
    have h2n : n + m + n = 2 * n + m := by omega
    rw [hctrl, h2n] at h
    by_cases hc : r₁ = kBits ∧ r₂ ≠ kBits
    · have hdec : decide (r₁ = kBits ∧ r₂ ≠ kBits) = true := decide_eq_true hc
      rw [hdec] at h
      simp only [↓reduceIte, zero_le, true_and, Nat.sub_zero, zero_add] at h
      rw [ite_eq_left_iff.mpr (fun h' ↦ (h' hc).elim), h]
      split_ifs with hq1 hq2
      · rw [hx2, ite_eq_right_iff.mpr (by omega), hx1, ite_eq_right_iff.mpr (by omega)]
      · rw [hx2, ite_eq_right_iff.mpr (by omega), hx1, ite_eq_right_iff.mpr (by omega)]
      · rfl
    · have hdec : decide (r₁ = kBits ∧ r₂ ≠ kBits) = false := decide_eq_false hc
      rw [hdec] at h
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      rw [ite_eq_right_iff.mpr (fun h' ↦ (hc h').elim)]
      exact h
  -- Step 5: W4
  set x4 := classicalRun
    (mcxCodes [(2 * n + m, false), (2 * n + m + 1, false)] (2 * n + m + 2) []) x3
  have hx4 : ∀ q, readBit x4 q =
      if q = 2 * n + m + 2 then decide (r₂ ≠ kBits ∧ ¬ (r₁ = kBits ∧ r₂ ≠ kBits))
      else readBit x3 q := fun q ↦ by
    have h := readBit_classicalRun_mcxCodes (W := rowAddWidth n m)
      [(2 * n + m, false), (2 * n + m + 1, false)] (2 * n + m + 2) []
      (by simp)
      (by simp only [List.map_cons, List.map_nil, List.append_nil, List.nodup_cons, List.mem_cons,
            List.not_mem_nil, or_false, List.nodup_nil, and_true, not_or, not_false_eq_true]
          omega)
      (fun w hw ↦ by
        simp only [List.map_cons, List.map_nil, List.append_nil, List.mem_cons, List.not_mem_nil,
          or_false] at hw
        dsimp only [rowAddWidth] at hw ⊢
        omega)
      x3 (fun _ ha ↦ (List.not_mem_nil ha).elim) q
    have hb1 : readBit x3 (2 * n + m) = decide (r₂ = kBits) := by
      rw [hx3]; split_ifs <;> first | omega | (rw [hx2, ite_eq_right_iff.mpr (by omega), hx1]; simp)
    have hb2 : readBit x3 (2 * n + m + 1) = decide (r₁ = kBits ∧ r₂ ≠ kBits) := by
      rw [hx3]; split_ifs <;> first | omega | simp [hx2]
    have hb3 : readBit x3 (2 * n + m + 2) = false := by
      rw [hx3]
      split_ifs <;>
        first | omega | (rw [hx2, ite_eq_right_iff.mpr (by omega), hx1,
          ite_eq_right_iff.mpr (by omega), hx0_b3])
    simpa [x4, hb1, hb2, hb3] using h
  -- Assemble x4 = target wire string
  simp only [rowAddClassicalCodes, classicalRun_append]
  change x4 = _
  refine funext_readBit fun q ↦ ?_
  by_cases hq : q < rowAddWidth n m
  · conv_rhs => rw [readBit_of_lt _ hq]
    rw [hx4 q]
    simp only [rowAddWireEquiv, Equiv.coe_fn_mk]
    by_cases h1 : q < n
    · rw [ite_eq_right_iff.mpr (by omega), hx3 q]
      simp only [h1, ↓reduceDIte, ↓reduceIte]
      by_cases hc : r₁ = kBits ∧ r₂ ≠ kBits
      · rw [ite_eq_left_iff.mpr (fun h' ↦ (h' hc).elim),
          ite_eq_left_iff.mpr (fun h' ↦ (h' hc).elim)]
        exact hx0_r2 ⟨q, h1⟩
      · rw [ite_eq_right_iff.mpr (fun h' ↦ (hc h').elim),
          ite_eq_right_iff.mpr (fun h' ↦ (hc h').elim),
          hx2 q, ite_eq_right_iff.mpr (by omega), hx1 q, ite_eq_right_iff.mpr (by omega)]
        exact hx0_r1 ⟨q, h1⟩
    · by_cases h2 : q < n + m
      · rw [ite_eq_right_iff.mpr (by omega), hx3 q]
        have hnot3 : ¬ (n + m ≤ q ∧ q < 2 * n + m) := by omega
        simp only [h1, h2, hnot3, ↓reduceDIte, ↓reduceIte, ite_self]
        rw [hx2 q, ite_eq_right_iff.mpr (by omega), hx1 q, ite_eq_right_iff.mpr (by omega)]
        have heq : q = n + (q - n) := by omega
        conv_lhs => rw [heq]
        exact hx0_c1 ⟨q - n, by omega⟩
      · by_cases h3 : q < 2 * n + m
        · rw [ite_eq_right_iff.mpr (by omega), hx3 q]
          have hq_sub : n + m ≤ q ∧ q < 2 * n + m := by omega
          simp only [h1, h2, h3, hq_sub, ↓reduceDIte, ↓reduceIte]
          by_cases hc : r₁ = kBits ∧ r₂ ≠ kBits
          · rw [ite_eq_left_iff.mpr (fun h' ↦ (h' hc).elim),
              ite_eq_left_iff.mpr (fun h' ↦ (h' hc).elim)]
            exact hx0_r1 ⟨q - (n + m), by omega⟩
          · rw [ite_eq_right_iff.mpr (fun h' ↦ (hc h').elim),
              ite_eq_right_iff.mpr (fun h' ↦ (hc h').elim),
              hx2 q, ite_eq_right_iff.mpr (by omega), hx1 q, ite_eq_right_iff.mpr (by omega)]
            have heq : q = n + m + (q - (n + m)) := by omega
            conv_lhs => rw [heq]
            exact hx0_r2 ⟨q - (n + m), by omega⟩
        · by_cases h4 : q = 2 * n + m
          · subst h4
            rw [ite_eq_right_iff.mpr (by omega), hx3 (2 * n + m)]
            split_ifs <;>
              first | omega | (rw [hx2, ite_eq_right_iff.mpr (by omega), hx1]; simp)
          · by_cases h5 : q = 2 * n + m + 1
            · subst h5
              rw [ite_eq_right_iff.mpr (by omega), hx3 (2 * n + m + 1)]
              split_ifs <;> first | omega | simp [hx2]
            · by_cases h6 : q = 2 * n + m + 2
              · subst h6
                split_ifs <;> first | rfl | omega
              · rw [ite_eq_right_iff.mpr (fun h ↦ (h6 h).elim), hx3 q]
                have hsc_mem : q ∈ rowAddScratchWires n m := by
                  simp only [rowAddScratchWires, mem_map_range_iff]
                  dsimp only [rowAddWidth] at hq; omega
                split_ifs <;>
                  first | omega |
                    (rw [hx2 q, ite_eq_right_iff.mpr (by omega), hx1 q,
                      ite_eq_right_iff.mpr (by omega), hx0_sc q hsc_mem];
                     exact (allZeros_apply n _).symm)
  · rw [readBit_of_le _ (not_lt.mp hq), readBit_of_le _ (not_lt.mp hq)]

/-- Exact step-by-step action of `rowAddClassicalCodes` on any basis string with clean scratch
ancillas (`sc = allZeros n`) matches Steps 2–5 (`W^{(4)} W^{(3)} W^{(2)} W^{(1)}`) and restores
all `n` scratch qubits to `|0^n⟩`. -/
theorem rowAddClassicalCodes_eval_init {n m : ℕ} (A : Matrix (Fin (2 ^ n)) (Fin (2 ^ m)) ℂ)
    {k l : Fin (2 ^ n)} (hkl : k ≠ l) :
    Circuit.eval (Circuit.ofCodes (rowAddWidth n m) (rowAddClassicalCodes n m k))
        (rowAddCircuitInit A k l) =
      stateEquiv (rowAddWireEquiv n m) (prodState (rowAddPhi4 A k l) (ket (allZeros n))) := by
  have hcl := isClassical_rowAddClassicalCodes n m k
  have hne_kl : (BitString.equivFin n).symm k ≠ (BitString.equivFin n).symm l :=
    fun h ↦ hkl ((BitString.equivFin n).symm.injective h)
  ext y
  rw [eval_classical_apply_add hcl, stateEquiv_apply, prodState_apply, ket_apply]
  rw [← (rowAddWireEquiv n m).sum_comp]
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  have hcollapse : ∀ s : RowAddSys n m,
      (∑ anc : BitString 2 × Bool, ∑ sc : BitString n,
        if y = classicalRun (rowAddClassicalCodes n m k) (rowAddWireEquiv n m ((s, anc), sc)) then
          (rowAddCircuitInit A k l).ofLp (rowAddWireEquiv n m ((s, anc), sc))
        else 0) =
      if y = classicalRun (rowAddClassicalCodes n m k)
          (rowAddWireEquiv n m ((s, (allZeros 2, false)), allZeros n)) then
        (rowAddPhi0 A k l).ofLp s
      else 0 := fun s ↦ by
    rw [Finset.sum_eq_single (allZeros 2, false)]
    · rw [Finset.sum_eq_single (allZeros n)]
      · simp [rowAddCircuitInit]
      · intro sc _ hsc; simp [rowAddCircuitInit, hsc]
      · simp
    · intro anc _ hanc
      exact Finset.sum_eq_zero fun sc _ ↦ by simp [rowAddCircuitInit, hanc]
    · simp
  simp_rw [hcollapse]
  rcases hy : (rowAddWireEquiv n m).symm y with ⟨⟨⟨⟨r₁, c₁⟩, r₂⟩, ⟨b12, b₃⟩⟩, scy⟩
  have hy_eq : y = rowAddWireEquiv n m (((((r₁, c₁), r₂), (b12, b₃)), scy)) := by
    rw [← hy]; exact ((rowAddWireEquiv n m).apply_symm_apply y).symm
  set s₀ : RowAddSys n m :=
    ((if b12 1 then r₂ else r₁, c₁), if b12 1 then r₁ else r₂)
  rw [Finset.sum_eq_single s₀]
  · rw [rowAddClassicalCodes_run n m k s₀.1.1 s₀.1.2 s₀.2, hy_eq]
    simp only [(rowAddWireEquiv n m).injective.eq_iff, Prod.mk.injEq]
    rw [rowAddPhi4_apply A hkl]
    by_cases hsc : scy = allZeros n
    · subst hsc
      simp only [and_true, ↓reduceIte, mul_one]
      have hb_eq : ∀ u v : Bool, b12 = ![u, v] ↔ b12 0 = u ∧ b12 1 = v := fun u v ↦
        ⟨fun h ↦ by rw [h]; simp, fun ⟨h0, h1⟩ ↦ by funext i; fin_cases i <;> simp [h0, h1]⟩
      simp only [hb_eq]
      dsimp only [s₀]
      clear hy hy_eq hcollapse hb_eq
      by_cases hb0 : b12 0 = true
      · by_cases hb1 : b12 1 = true
        · by_cases hr1k : r₁ = (BitString.equivFin n).symm k <;>
            by_cases hr2k : r₂ = (BitString.equivFin n).symm k <;>
            cases b₃ <;> simp [hb0, hb1, hr1k, hr2k]
        · have hb1f : b12 1 = false := Bool.eq_false_iff.mpr hb1
          cases b₃
          · simp only [hb0, hb1f, Bool.false_eq_true, ↓reduceIte, true_and, and_true,
              rowAddPhi0, prodState_apply, encodeMatrix_apply, rowAddAuxState,
              WithLp.ofLp_smul, WithLp.ofLp_add, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
              ket_apply]
            by_cases hr2k : r₂ = (BitString.equivFin n).symm k <;>
              simp [hr2k, hne_kl, mul_comm]
          · by_cases hr1k : r₁ = (BitString.equivFin n).symm k <;>
              by_cases hr2k : r₂ = (BitString.equivFin n).symm k <;>
              simp [hb0, hb1f, hr1k, hr2k]
      · have hb0f : b12 0 = false := Bool.eq_false_iff.mpr hb0
        by_cases hb1 : b12 1 = true
        · cases b₃
          · simp only [hb0f, hb1, Bool.false_eq_true, ↓reduceIte, true_and, and_true,
              rowAddPhi0, prodState_apply, encodeMatrix_apply, rowAddAuxState,
              WithLp.ofLp_smul, WithLp.ofLp_add, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
              ket_apply]
            by_cases hr1l : r₁ = (BitString.equivFin n).symm l <;>
              by_cases hr2k : r₂ = (BitString.equivFin n).symm k <;>
              by_cases hr1k : r₁ = (BitString.equivFin n).symm k <;>
              simp [hr1l, hr2k, hr1k, hne_kl, hne_kl.symm, mul_comm]
          · by_cases hr1k : r₁ = (BitString.equivFin n).symm k <;>
              by_cases hr2k : r₂ = (BitString.equivFin n).symm k <;>
              simp [hb0f, hb1, hr1k, hr2k]
        · have hb1f : b12 1 = false := Bool.eq_false_iff.mpr hb1
          cases b₃
          · by_cases hr1k : r₁ = (BitString.equivFin n).symm k <;>
              by_cases hr2k : r₂ = (BitString.equivFin n).symm k <;>
              simp [hb0f, hb1f, hr1k, hr2k]
          · simp only [hb0f, hb1f, Bool.false_eq_true, ↓reduceIte, true_and, and_true,
              rowAddPhi0, prodState_apply, encodeMatrix_apply, rowAddAuxState,
              WithLp.ofLp_smul, WithLp.ofLp_add, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
              ket_apply]
            by_cases hr1k : r₁ = (BitString.equivFin n).symm k
            · by_cases hr2l : r₂ = (BitString.equivFin n).symm l <;>
                simp [hr1k, hr2l, hne_kl, hne_kl.symm]
            · by_cases hr2l : r₂ = (BitString.equivFin n).symm l <;>
                by_cases hr2k : r₂ = (BitString.equivFin n).symm k <;>
                simp [hr1k, hr2l, hr2k, hne_kl, hne_kl.symm, mul_comm]
    · simp [hsc]
  · intro s _ hs
    rcases s with ⟨⟨sr₁, sc₁⟩, sr₂⟩
    rw [rowAddClassicalCodes_run n m k sr₁ sc₁ sr₂, hy_eq]
    simp only [(rowAddWireEquiv n m).injective.eq_iff]
    have hne : (((((r₁, c₁), r₂), (b12, b₃)), scy)) ≠
        (((((if sr₁ = (BitString.equivFin n).symm k ∧ sr₂ ≠ (BitString.equivFin n).symm k
             then sr₂ else sr₁, sc₁),
           if sr₁ = (BitString.equivFin n).symm k ∧ sr₂ ≠ (BitString.equivFin n).symm k
             then sr₁ else sr₂),
          (![decide (sr₂ = (BitString.equivFin n).symm k),
             decide (sr₁ = (BitString.equivFin n).symm k ∧ sr₂ ≠ (BitString.equivFin n).symm k)],
           decide (sr₂ ≠ (BitString.equivFin n).symm k ∧
             ¬ (sr₁ = (BitString.equivFin n).symm k ∧ sr₂ ≠ (BitString.equivFin n).symm k)))),
          allZeros n)) := by
      intro hEq
      apply hs
      have hc1 : c₁ = sc₁ := congrArg (fun u ↦ u.1.1.1.2) hEq
      have hr1 : r₁ = if sr₁ = (BitString.equivFin n).symm k ∧ sr₂ ≠ (BitString.equivFin n).symm k
          then sr₂ else sr₁ := congrArg (fun u ↦ u.1.1.1.1) hEq
      have hr2 : r₂ = if sr₁ = (BitString.equivFin n).symm k ∧ sr₂ ≠ (BitString.equivFin n).symm k
          then sr₁ else sr₂ := congrArg (fun u ↦ u.1.1.2) hEq
      have hb1 : b12 1 =
          decide (sr₁ = (BitString.equivFin n).symm k ∧ sr₂ ≠ (BitString.equivFin n).symm k) := by
        simpa using congrFun (congrArg (fun u ↦ u.1.2.1) hEq) 1
      dsimp only [s₀]
      rw [hb1, hr1, hr2, hc1]
      by_cases hc : sr₁ = (BitString.equivFin n).symm k ∧ sr₂ ≠ (BitString.equivFin n).symm k <;>
        simp [hc]
    rw [ite_eq_right_iff.mpr (fun h ↦ (hne h).elim)]
  · simp

/-- **Full elementary circuit correctness for Section 2.1**: running the `O(n)`-gate
`{H, NOT, CNOT, Toffoli}` circuit `rowAddCodes n m k` on `rowAddCircuitInit A k l` reproduces
the exact final state `|Φ₅⟩ ⊗ |0^n⟩_{scratch}` on the `|000⟩_{B₁ B₂ B₃}` measurement slice
(with zero amplitude on non-zero scratch states), achieving exact success probability `G^2 / 8`
and exact normalized output `|Ψ_out⟩ ⊗ |k⟩_{R₂}`. -/
theorem rowAdd_circuit_correct {n m : ℕ} (A : Matrix (Fin (2 ^ n)) (Fin (2 ^ m)) ℂ)
    {k l : Fin (2 ^ n)} (hkl : k ≠ l) (r₁ : BitString n) (c₁ : BitString m)
    (r₂ : BitString n) (sc : BitString n) :
    (Circuit.eval (Circuit.ofCodes (rowAddWidth n m) (rowAddCodes n m k))
        (rowAddCircuitInit A k l)).ofLp
      (rowAddWireEquiv n m (((((r₁, c₁), r₂), (allZeros 2, false)), sc))) =
      if sc = allZeros n then
        (ancillaCondState (allZeros 2, false) (rowAddPhi5 A k l)).ofLp ((r₁, c₁), r₂)
      else 0 := by
  rw [rowAddCodes, Circuit.ofCodes_append, Circuit.eval_append,
    rowAddClassicalCodes_eval_init A hkl]
  have hblk : (2 * n + m) + 2 ≤ rowAddWidth n m := by dsimp only [rowAddWidth]; omega
  set y := rowAddWireEquiv n m (((((r₁, c₁), r₂), (allZeros 2, false)), sc))
  have hy : ∀ i : Fin 2, y (blockEmb (2 * n + m) hblk i) = false := fun i ↦ by
    have hval := blockEmb_apply_val (2 * n + m) hblk i
    fin_cases i
    · dsimp only at hval ⊢
      simp only [y, rowAddWireEquiv, Equiv.coe_fn_mk, hval, zero_add]
      split_ifs <;> first | exact allZeros_apply 2 0 | omega
    · dsimp only at hval ⊢
      simp only [y, rowAddWireEquiv, Equiv.coe_fn_mk, hval]
      split_ifs <;> first | exact allZeros_apply 2 1 | omega
  rw [eval_hadamardCodes_apply_zero hblk _ y hy]
  have hglue : ∀ r : BitString 2,
      glue (blockEmb (2 * n + m) hblk) r y =
        rowAddWireEquiv n m (((((r₁, c₁), r₂), (r, false)), sc)) := fun r ↦ by
    funext q
    rw [glue_blockEmb_apply]
    by_cases hq : 2 * n + m ≤ (q : ℕ) ∧ (q : ℕ) < 2 * n + m + 2
    · rw [dite_eq_left hq]
      simp only [rowAddWireEquiv, Equiv.coe_fn_mk]
      split_ifs <;> first | (congr 1; apply Fin.ext; dsimp; omega) | omega
    · rw [dite_eq_right hq]
      simp only [y, rowAddWireEquiv, Equiv.coe_fn_mk]
      split_ifs <;> first | rfl | omega
  simp_rw [hglue, stateEquiv_apply, Equiv.symm_apply_apply, prodState_apply, ket_apply]
  by_cases hsc : sc = allZeros n
  · simp only [hsc, ↓reduceIte, mul_one]
    rw [ancillaCondState_apply, rowAddPhi5, rowAddW5, unitaryEquiv_oneKron_apply]
    have hhad := unitaryEquiv_hadamardTensor_kronOne_apply_allZeros (β := Bool) 2
      (WithLp.toLp 2 fun x : BitString 2 × Bool ↦ (rowAddPhi4 A k l).ofLp (((r₁, c₁), r₂), x)) false
    exact hhad.symm
  · simp [hsc]

end Papers.arxiv_2501_15137
