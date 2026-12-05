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

public import CslibFrontier.Computability.Circuit.Quantum.Basic
public import CslibFrontier.Foundations.Data.BitString.Basic
public import CslibFrontier.Foundations.Quantum.Bipartite
public import CslibFrontier.Foundations.Quantum.Pauli
public import Mathlib.LinearAlgebra.Matrix.RowCol
public import Mathlib.LinearAlgebra.Matrix.Trace
import CslibFrontier.Foundations.LinearAlgebra.Matrix.UnitaryGroup
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Core Quantum Matrix Encoding and Unitary Primitives (`arXiv:2501.15137`)

Shared definitions and unitary operator building blocks for formalizing Yu-Hang Liu,
Yuan-Hong Tao, Jing-Run Lan, and Shao-Ming Fei, *Quantum Algorithms for Matrix Operations Based
on Unitary Transformations and Ancillary State Measurements* (`arXiv:2501.15137`).

## Main definitions

* `allZeros`, `allOnes`: the `|0⟩` and `|2^n - 1⟩` computational basis bitstrings on `n` qubits.
* `IsNormalizedMatrix`, `encodeMatrix`: amplitude encoding of a `2^n × 2^m` complex matrix into
  `EuclideanSpace ℂ (BitString n × BitString m)` using `Cslib.BitString.equivFin`.
* `diagProj`, `ketProj`, `projCtrlNotMatrix`, `projCtrlNot`: projector-controlled Pauli-`X`
  unitary operators `P ⊗ σ_x + (I - P) ⊗ I`.
* `swapRegUnitary`, `cswapRegUnitary`: register `SWAP` and controlled-`SWAP` unitaries
  `SWAP ⊗ |1⟩⟨1| + I ⊗ |0⟩⟨0|`.
* `hadamardTensorUnitary`: the `r`-qubit Hadamard tensor operator `H^{⊗ r}`.
* `stateEquiv`, `ancillaCondState`, `ancillaMeasureProb`, `ancillaPostMeasure`: basis-reindexing
  isometries and right-factor ancillary measurement wrappers around `Cslib.Quantum.condState`,
  `Cslib.Quantum.measureProb`, and `Cslib.Quantum.postMeasure`.
-/

public section

namespace Papers.arxiv_2501_15137

open Cslib Cslib.Quantum Matrix Finset
open scoped Kronecker

/-! ### Computational basis bitstrings -/

/-- The all-zeros `n`-qubit basis string representing `|0⟩`. -/
def allZeros (n : ℕ) : BitString n := fun _ ↦ false

/-- The all-ones `n`-qubit basis string representing `|2^n - 1⟩`. -/
def allOnes (n : ℕ) : BitString n := fun _ ↦ true

@[simp] theorem allZeros_apply (n : ℕ) (i : Fin n) : allZeros n i = false := by rfl

@[simp] theorem allOnes_apply (n : ℕ) (i : Fin n) : allOnes n i = true := by rfl

/-- The all-zeros bitstring encodes index `0 : Fin (2 ^ n)`. -/
theorem equivFin_allZeros (n : ℕ) :
    BitString.equivFin n (allZeros n) = ⟨0, Nat.two_pow_pos n⟩ := by
  apply Fin.ext
  exact BitString.val_equivFin_false n

/-- The all-ones bitstring encodes index `2 ^ n - 1 : Fin (2 ^ n)`. -/
theorem equivFin_allOnes (n : ℕ) :
    BitString.equivFin n (allOnes n) = ⟨2 ^ n - 1, Nat.sub_lt (Nat.two_pow_pos n) Nat.one_pos⟩ := by
  apply Fin.ext
  rw [BitString.val_equivFin_eq_sum]
  simp only [allOnes_apply, Bool.toNat_true, one_mul]
  change ∑ i : Fin n, 2 ^ (i : ℕ) = 2 ^ n - 1
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, pow_succ]
    rw [ih]
    have hpos : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    omega

/-- Zero-extension of a `d`-bit string to `d' ≥ d` bits preserves its integer value. -/
theorem val_equivFin_zeroExtend {d d' : ℕ} (h : d ≤ d') (x : BitString d) :
    (BitString.equivFin d' (BitString.zeroExtend (d' := d') x) : ℕ) =
      BitString.equivFin d x := by
  rw [BitString.val_equivFin_eq_sum, BitString.val_equivFin_eq_sum]
  induction d' with
  | zero =>
    have hd : d = 0 := Nat.eq_zero_of_le_zero h
    subst hd
    simp
  | succ k ih =>
    rcases eq_or_lt_of_le h with rfl | hlt
    · simp only [BitString.zeroExtend_self]
    · have hk : d ≤ k := Nat.lt_succ_iff.mp hlt
      rw [Fin.sum_univ_castSucc, Fin.val_last]
      have hlast : BitString.zeroExtend (d' := k + 1) x (Fin.last k) = false := by
        simp [BitString.zeroExtend, show ¬ k < d by omega]
      rw [hlast, Bool.toNat_false, zero_mul, add_zero]
      have hcast : ∀ i : Fin k,
          BitString.zeroExtend (d' := k + 1) x i.castSucc =
            BitString.zeroExtend (d' := k) x i := fun i ↦ by
        simp [BitString.zeroExtend]
      simp_rw [hcast, Fin.val_castSucc]
      exact ih hk

/-! ### Matrix amplitude encoding -/

/-- A `2^n × 2^m` complex matrix is normalized when its squared Frobenius norm equals `1`,
matching the standing normalization condition `∑_{i,j} |a_{ij}|^2 = 1` in `arXiv:2501.15137`. -/
def IsNormalizedMatrix {n m : ℕ} (A : Matrix (Fin (2 ^ n)) (Fin (2 ^ m)) ℂ) : Prop :=
  ∑ i, ∑ j, ‖A i j‖ ^ 2 = 1

/-- Characterization of `IsNormalizedMatrix` via squared Frobenius norm. -/
theorem isNormalizedMatrix_iff {n m : ℕ} (A : Matrix (Fin (2 ^ n)) (Fin (2 ^ m)) ℂ) :
    IsNormalizedMatrix A ↔ ∑ i, ∑ j, ‖A i j‖ ^ 2 = 1 := by
  rfl

/-- Amplitude encoding of a `2^n × 2^m` complex matrix into the `(n + m)`-qubit bipartite
state `|Ψ⟩ = ∑_{i,j} a_{ij} |i⟩_R |j⟩_C`. -/
noncomputable def encodeMatrix {n m : ℕ} (A : Matrix (Fin (2 ^ n)) (Fin (2 ^ m)) ℂ) :
    EuclideanSpace ℂ (BitString n × BitString m) :=
  WithLp.toLp 2 fun p ↦ A (BitString.equivFin n p.1) (BitString.equivFin m p.2)

@[simp] theorem encodeMatrix_apply {n m : ℕ} (A : Matrix (Fin (2 ^ n)) (Fin (2 ^ m)) ℂ)
    (r : BitString n) (c : BitString m) :
    (encodeMatrix A).ofLp (r, c) = A (BitString.equivFin n r) (BitString.equivFin m c) := by
  rfl

/-- Explicit ket expansion `encodeMatrix A = ∑ i, ∑ j, A i j • (|i⟩ ⊗ |j⟩)`. -/
theorem encodeMatrix_eq_sum {n m : ℕ} (A : Matrix (Fin (2 ^ n)) (Fin (2 ^ m)) ℂ) :
    encodeMatrix A =
      ∑ i : Fin (2 ^ n), ∑ j : Fin (2 ^ m),
        A i j • prodState (ket ((BitString.equivFin n).symm i))
          (ket ((BitString.equivFin m).symm j)) := by
  ext ⟨r, c⟩
  simp only [encodeMatrix_apply, WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul, prodState_apply, ket_apply]
  rw [Finset.sum_eq_single (BitString.equivFin n r)]
  · rw [Finset.sum_eq_single (BitString.equivFin m c)]
    · simp
    · intro j _ hj
      have hne : c ≠ (BitString.equivFin m).symm j := fun h ↦ hj (by simp [h])
      simp [hne]
    · simp
  · intro i _ hi
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hne : r ≠ (BitString.equivFin n).symm i := fun h ↦ hi (by simp [h])
    simp [hne]
  · simp

/-- The squared norm of `encodeMatrix A` is the squared Frobenius norm `∑_{i,j} |a_{ij}|^2`. -/
theorem norm_sq_encodeMatrix {n m : ℕ} (A : Matrix (Fin (2 ^ n)) (Fin (2 ^ m)) ℂ) :
    ‖encodeMatrix A‖ ^ 2 = ∑ i, ∑ j, ‖A i j‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
  have hinner : ∀ r : BitString n,
      (∑ c : BitString m, ‖(encodeMatrix A).ofLp (r, c)‖ ^ 2) =
        ∑ j : Fin (2 ^ m), ‖A (BitString.equivFin n r) j‖ ^ 2 := fun r ↦
    (BitString.equivFin m).sum_comp (fun j ↦ ‖A (BitString.equivFin n r) j‖ ^ 2)
  simp_rw [hinner]
  exact (BitString.equivFin n).sum_comp (fun i ↦ ∑ j : Fin (2 ^ m), ‖A i j‖ ^ 2)

/-- A normalized matrix encodes a unit-norm quantum state. -/
theorem norm_encodeMatrix_eq_one {n m : ℕ} {A : Matrix (Fin (2 ^ n)) (Fin (2 ^ m)) ℂ}
    (hA : IsNormalizedMatrix A) : ‖encodeMatrix A‖ = 1 := by
  have hsq : ‖encodeMatrix A‖ ^ 2 = 1 ^ 2 := by
    rw [norm_sq_encodeMatrix, hA, one_pow]
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp hsq

/-- Scalar multiplication commutes with `encodeMatrix`. -/
theorem encodeMatrix_smul {n m : ℕ} (c : ℂ) (A : Matrix (Fin (2 ^ n)) (Fin (2 ^ m)) ℂ) :
    encodeMatrix (c • A) = c • encodeMatrix A := by
  ext ⟨r, c'⟩
  rfl

/-- Matrix addition commutes with `encodeMatrix`. -/
theorem encodeMatrix_add {n m : ℕ} (A B : Matrix (Fin (2 ^ n)) (Fin (2 ^ m)) ℂ) :
    encodeMatrix (A + B) = encodeMatrix A + encodeMatrix B := by
  ext ⟨r, c⟩
  rfl

/-! ### Basis-reindexing linear isometries and ancillary measurement -/

/-- Reindexing the computational basis of a `EuclideanSpace ℂ` along an equivalence `e : ι ≃ κ`. -/
noncomputable def stateEquiv {ι κ : Type*} [Fintype ι] [Fintype κ] (e : ι ≃ κ) :
    EuclideanSpace ℂ ι ≃ₗᵢ[ℂ] EuclideanSpace ℂ κ where
  toFun ψ := WithLp.toLp 2 fun k ↦ ψ.ofLp (e.symm k)
  invFun φ := WithLp.toLp 2 fun i ↦ φ.ofLp (e i)
  left_inv ψ := by ext i; simp
  right_inv φ := by ext k; simp
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' ψ := by
    have hsq : ‖(WithLp.toLp 2 fun k ↦ ψ.ofLp (e.symm k) : EuclideanSpace ℂ κ)‖ ^ 2 = ‖ψ‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      exact e.symm.sum_comp (fun i ↦ ‖ψ.ofLp i‖ ^ 2)
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

@[simp] theorem stateEquiv_apply {ι κ : Type*} [Fintype ι] [Fintype κ] (e : ι ≃ κ)
    (ψ : EuclideanSpace ℂ ι) (k : κ) :
    (stateEquiv e ψ).ofLp k = ψ.ofLp (e.symm k) := by
  rfl

@[simp] theorem stateEquiv_symm_apply {ι κ : Type*} [Fintype ι] [Fintype κ] (e : ι ≃ κ)
    (φ : EuclideanSpace ℂ κ) (i : ι) :
    ((stateEquiv e).symm φ).ofLp i = φ.ofLp (e i) := by
  rfl

/-- Basis reindexing maps computational basis kets to basis kets. -/
theorem stateEquiv_ket {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (e : ι ≃ κ) (i : ι) :
    stateEquiv e (ket i) = ket (e i) := by
  ext k
  simp [stateEquiv_apply, ket_apply, e.symm_apply_eq]

/-- Unnormalized conditional state of the primary register `Sys` after obtaining outcome `a`
when measuring the right-hand ancillary register `Anc`. -/
noncomputable def ancillaCondState {Sys Anc : Type*} [Fintype Sys] [Fintype Anc]
    (a : Anc) (Ψ : EuclideanSpace ℂ (Sys × Anc)) : EuclideanSpace ℂ Sys :=
  condState a (stateEquiv (Equiv.prodComm Sys Anc) Ψ)

@[simp] theorem ancillaCondState_apply {Sys Anc : Type*} [Fintype Sys] [Fintype Anc]
    (a : Anc) (Ψ : EuclideanSpace ℂ (Sys × Anc)) (s : Sys) :
    (ancillaCondState a Ψ).ofLp s = Ψ.ofLp (s, a) := by
  simp [ancillaCondState]

/-- Probability of obtaining outcome `a` when measuring the right-hand ancillary register `Anc`
in the computational basis. -/
noncomputable def ancillaMeasureProb {Sys Anc : Type*} [Fintype Sys] [Fintype Anc]
    [DecidableEq Anc] (a : Anc) (Ψ : EuclideanSpace ℂ (Sys × Anc)) : ℝ :=
  measureProb Ψ (Finset.univ.filter fun p ↦ p.2 = a)

/-- The ancillary measurement probability equals the squared norm of `ancillaCondState`. -/
theorem ancillaMeasureProb_eq_norm_sq {Sys Anc : Type*} [Fintype Sys] [Fintype Anc]
    [DecidableEq Anc] (a : Anc) (Ψ : EuclideanSpace ℂ (Sys × Anc)) :
    ancillaMeasureProb a Ψ = ‖ancillaCondState a Ψ‖ ^ 2 := by
  rw [ancillaMeasureProb, measureProb, EuclideanSpace.norm_sq_eq, Finset.sum_filter,
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  simp

/-- Marginal measurement distribution on the ancillary register via `Cslib.Quantum.measure`. -/
theorem measure_map_snd_apply {Sys Anc : Type*} [Fintype Sys] [Fintype Anc] [DecidableEq Anc]
    (Ψ : EuclideanSpace ℂ (Sys × Anc)) (hΨ : ‖Ψ‖ = 1) (a : Anc) :
    (Cslib.Quantum.measure Ψ hΨ).map Prod.snd a = ENNReal.ofReal (ancillaMeasureProb a Ψ) := by
  rw [PMF.map_apply, tsum_fintype, ancillaMeasureProb_eq_norm_sq, EuclideanSpace.norm_sq_eq,
    ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ by positivity, Fintype.sum_prod_type]
  simp only [measure_apply, ancillaCondState_apply]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [Finset.sum_eq_single a]
  · simp
  · intro b _ hb
    simp [Ne.symm hb]
  · simp

/-- Normalized post-measurement state of the primary register `Sys` conditioned on observing
outcome `a` on the ancillary register `Anc`. -/
noncomputable def ancillaPostMeasure {Sys Anc : Type*} [Fintype Sys] [Fintype Anc]
    (a : Anc) (Ψ : EuclideanSpace ℂ (Sys × Anc)) : EuclideanSpace ℂ Sys :=
  postMeasure a (stateEquiv (Equiv.prodComm Sys Anc) Ψ)

/-- Unfolded scalar normalization formula for `ancillaPostMeasure`. -/
theorem ancillaPostMeasure_eq {Sys Anc : Type*} [Fintype Sys] [Fintype Anc]
    (a : Anc) (Ψ : EuclideanSpace ℂ (Sys × Anc)) :
    ancillaPostMeasure a Ψ = ((‖ancillaCondState a Ψ‖⁻¹ : ℝ) : ℂ) • ancillaCondState a Ψ :=
  postMeasure_def a (stateEquiv (Equiv.prodComm Sys Anc) Ψ)

/-- Whenever `ancillaCondState a Ψ ≠ 0`, the post-measurement state is a unit vector. -/
theorem norm_ancillaPostMeasure {Sys Anc : Type*} [Fintype Sys] [Fintype Anc]
    (a : Anc) (Ψ : EuclideanSpace ℂ (Sys × Anc)) (h : ancillaCondState a Ψ ≠ 0) :
    ‖ancillaPostMeasure a Ψ‖ = 1 :=
  norm_postMeasure a (stateEquiv (Equiv.prodComm Sys Anc) Ψ) h

/-! ### Projector-controlled Pauli-X, SWAP, C-SWAP, and Hadamard unitaries -/

/-- Orthogonal diagonal projector matrix onto a decidable basis predicate `P`. -/
def diagProj {α : Type*} [DecidableEq α] (P : α → Prop) [DecidablePred P] : Matrix α α ℂ :=
  Matrix.diagonal fun a ↦ if P a then (1 : ℂ) else 0

/-- Rank-one basis projector `|c⟩⟨c|`. -/
def ketProj {α : Type*} [DecidableEq α] (c : α) : Matrix α α ℂ :=
  diagProj fun a ↦ a = c

/-- `diagProj P` is Hermitian. -/
theorem diagProj_isHermitian {α : Type*} [DecidableEq α] (P : α → Prop) [DecidablePred P] :
    (diagProj P).IsHermitian := by
  ext x y
  by_cases hxy : x = y
  · subst hxy
    by_cases hP : P x <;> simp [diagProj, hP]
  · simp [diagProj, hxy, Ne.symm hxy]

/-- `diagProj P` is idempotent: `P^2 = P`. -/
theorem diagProj_mul_self {α : Type*} [Fintype α] [DecidableEq α] (P : α → Prop)
    [DecidablePred P] :
    diagProj P * diagProj P = diagProj P := by
  rw [diagProj, Matrix.diagonal_mul_diagonal]
  congr 1
  funext a
  by_cases hP : P a <;> simp [hP]

/-- Controlled Pauli-`X` matrix `P ⊗ σ_x + (I - P) ⊗ I`. -/
noncomputable def projCtrlNotMatrix {α : Type*} [DecidableEq α] (P : α → Prop) [DecidablePred P] :
    Matrix (α × Bool) (α × Bool) ℂ :=
  diagProj P ⊗ₖ pauliX + (1 - diagProj P) ⊗ₖ (1 : Matrix Bool Bool ℂ)

/-- Entry formula for `projCtrlNotMatrix P`. -/
theorem projCtrlNotMatrix_apply {α : Type*} [DecidableEq α] (P : α → Prop) [DecidablePred P]
    (y x : α × Bool) :
    projCtrlNotMatrix P y x =
      if y.1 = x.1 ∧ y.2 = (if P x.1 then !x.2 else x.2) then 1 else 0 := by
  rcases y with ⟨y₁, y₂⟩
  rcases x with ⟨x₁, x₂⟩
  simp only [projCtrlNotMatrix, Matrix.add_apply, Matrix.kroneckerMap_apply, diagProj,
    Matrix.sub_apply, Matrix.one_apply, Matrix.diagonal_apply, pauliX_apply]
  by_cases h1 : y₁ = x₁
  · subst h1
    by_cases hP : P y₁ <;> by_cases h2 : y₂ = x₂ <;> cases x₂ <;> cases y₂ <;> simp [hP]
  · simp [h1]

/-- `projCtrlNotMatrix P` is Hermitian. -/
theorem projCtrlNotMatrix_isHermitian {α : Type*} [DecidableEq α] (P : α → Prop)
    [DecidablePred P] :
    (projCtrlNotMatrix P).IsHermitian := by
  ext ⟨y₁, y₂⟩ ⟨x₁, x₂⟩
  simp only [conjTranspose_apply, projCtrlNotMatrix_apply]
  by_cases h1 : x₁ = y₁
  · subst h1
    by_cases hP : P x₁ <;> cases x₂ <;> cases y₂ <;> simp [hP]
  · simp [h1, Ne.symm h1]

/-- `projCtrlNotMatrix P` is involutive: `W^2 = I`. -/
theorem projCtrlNotMatrix_mul_self {α : Type*} [Fintype α] [DecidableEq α] (P : α → Prop)
    [DecidablePred P] :
    projCtrlNotMatrix P * projCtrlNotMatrix P = 1 := by
  have hP2 : diagProj P * diagProj P = diagProj P := diagProj_mul_self P
  have h1P : diagProj P * (1 - diagProj P) = 0 := by
    rw [mul_sub, mul_one, hP2, sub_self]
  have hP1 : (1 - diagProj P) * diagProj P = 0 := by
    rw [sub_mul, one_mul, hP2, sub_self]
  have h1P2 : (1 - diagProj P) * (1 - diagProj P) = 1 - diagProj P := by
    rw [mul_sub, mul_one, sub_mul, one_mul, hP2]
    abel
  simp only [projCtrlNotMatrix, add_mul, mul_add, ← Matrix.mul_kronecker_mul, hP2, h1P, hP1, h1P2,
    pauliX_mul_self, mul_one, Matrix.zero_kronecker, add_zero, zero_add, ← Matrix.add_kronecker,
    add_sub_cancel, Matrix.one_kronecker_one]

/-- `projCtrlNotMatrix P` belongs to `Matrix.unitaryGroup (α × Bool) ℂ`. -/
theorem projCtrlNotMatrix_mem_unitaryGroup {α : Type*} [Fintype α] [DecidableEq α]
    (P : α → Prop) [DecidablePred P] :
    projCtrlNotMatrix P ∈ Matrix.unitaryGroup (α × Bool) ℂ :=
  Matrix.IsHermitian.mem_unitaryGroup_of_mul_self (projCtrlNotMatrix_isHermitian P)
    (projCtrlNotMatrix_mul_self P)

/-- The projector-controlled Pauli-`X` unitary `P ⊗ σ_x + (I - P) ⊗ I`. -/
noncomputable def projCtrlNot {α : Type*} [Fintype α] [DecidableEq α] (P : α → Prop)
    [DecidablePred P] : Matrix.unitaryGroup (α × Bool) ℂ :=
  ⟨projCtrlNotMatrix P, projCtrlNotMatrix_mem_unitaryGroup P⟩

/-- Action of `projCtrlNot P` on state amplitudes. -/
theorem unitaryEquiv_projCtrlNot_apply {α : Type*} [Fintype α] [DecidableEq α]
    (P : α → Prop) [DecidablePred P] (ψ : EuclideanSpace ℂ (α × Bool)) (a : α) (b : Bool) :
    (unitaryEquiv (projCtrlNot P) ψ).ofLp (a, b) = ψ.ofLp (a, if P a then !b else b) := by
  simp only [unitaryEquiv_apply, projCtrlNot, mulVec, dotProduct, projCtrlNotMatrix_apply,
    Fintype.sum_prod_type]
  rw [Finset.sum_eq_single a]
  · rw [Finset.sum_eq_single (if P a then !b else b)]
    · by_cases hP : P a <;> cases b <;> simp [hP]
    · intro b' _ hb'
      by_cases hP : P a <;> cases b <;> cases b' <;> simp_all
    · simp
  · intro a' _ ha'
    refine Finset.sum_eq_zero fun b' _ ↦ ?_
    simp [Ne.symm ha']
  · simp

/-- Unitary permutation matrix associated to any involutive bijection `f` on a finite basis. -/
noncomputable def unitaryOfInvol {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : ι → ι) (hf : Function.Involutive f) : Matrix.unitaryGroup ι ℂ :=
  ⟨(hf.toPerm f)⁻¹.permMatrix ℂ, by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_permMatrix,
      ← Matrix.permMatrix_mul, inv_mul_cancel, Matrix.permMatrix_one]⟩

/-- Action of `unitaryOfInvol f hf` on state amplitudes. -/
theorem unitaryEquiv_unitaryOfInvol_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : ι → ι) (hf : Function.Involutive f) (ψ : EuclideanSpace ℂ ι) (y : ι) :
    (unitaryEquiv (unitaryOfInvol f hf) ψ).ofLp y = ψ.ofLp (f y) := by
  have hrow : ∀ z : ι,
      ((unitaryOfInvol f hf : Matrix ι ι ℂ) y z) = if z = f y then 1 else 0 := by
    intro z
    have hinv : (hf.toPerm f)⁻¹ y = f y := rfl
    simp only [unitaryOfInvol, Equiv.Perm.permMatrix, Equiv.toPEquiv_apply, PEquiv.toMatrix_apply,
      Option.mem_def, Option.some.injEq, hinv]
    by_cases h : z = f y <;> simp [h, eq_comm]
  simp [unitaryEquiv_apply, mulVec, dotProduct, hrow]

/-- Reindexing a unitary matrix along a basis equivalence `e : κ ≃ ι`. -/
noncomputable def reindexUnitary {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
    [DecidableEq κ] (e : κ ≃ ι) (U : Matrix.unitaryGroup ι ℂ) : Matrix.unitaryGroup κ ℂ :=
  ⟨(U : Matrix ι ι ℂ).submatrix e e, Matrix.submatrix_equiv_mem_unitary.mpr U.2⟩

/-- Action of `reindexUnitary e U` commutes with `stateEquiv e`. -/
theorem unitaryEquiv_reindexUnitary_apply {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
    [DecidableEq κ] (e : κ ≃ ι) (U : Matrix.unitaryGroup ι ℂ) (ψ : EuclideanSpace ℂ κ) (k : κ) :
    (unitaryEquiv (reindexUnitary e U) ψ).ofLp k =
      (unitaryEquiv U (stateEquiv e ψ)).ofLp (e k) := by
  simp only [unitaryEquiv_apply, reindexUnitary, mulVec, dotProduct, Matrix.submatrix_apply,
    stateEquiv_apply]
  have h := e.sum_comp (fun i ↦ (U : Matrix ι ι ℂ) (e k) i * ψ.ofLp (e.symm i))
  simpa using h

/-- Kronecker product of two unitary operators on product state spaces. -/
def kronUnitary {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (U : Matrix.unitaryGroup ι ℂ) (V : Matrix.unitaryGroup κ ℂ) :
    Matrix.unitaryGroup (ι × κ) ℂ :=
  ⟨(U : Matrix ι ι ℂ) ⊗ₖ (V : Matrix κ κ ℂ), Matrix.kronecker_mem_unitary U.2 V.2⟩

/-- Action of `U ⊗ₖ 1` on a bipartite state. -/
theorem unitaryEquiv_kronOne_apply {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
    [DecidableEq κ] (U : Matrix.unitaryGroup ι ℂ) (ψ : EuclideanSpace ℂ (ι × κ))
    (i : ι) (k : κ) :
    (unitaryEquiv (kronUnitary U 1) ψ).ofLp (i, k) =
      ((U : Matrix ι ι ℂ) *ᵥ fun i' ↦ ψ.ofLp (i', k)) i := by
  change (((U : Matrix ι ι ℂ) ⊗ₖ (1 : Matrix κ κ ℂ)) *ᵥ ψ.ofLp) (i, k) = _
  exact Matrix.kronecker_one_mulVec_apply (U : Matrix ι ι ℂ) ψ.ofLp (i, k)

/-- Action of `1 ⊗ₖ V` on a bipartite state. -/
theorem unitaryEquiv_oneKron_apply {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
    [DecidableEq κ] (V : Matrix.unitaryGroup κ ℂ) (ψ : EuclideanSpace ℂ (ι × κ))
    (i : ι) (k : κ) :
    (unitaryEquiv (kronUnitary 1 V) ψ).ofLp (i, k) =
      ((V : Matrix κ κ ℂ) *ᵥ fun k' ↦ ψ.ofLp (i, k')) k := by
  change (((1 : Matrix ι ι ℂ) ⊗ₖ (V : Matrix κ κ ℂ)) *ᵥ ψ.ofLp) (i, k) = _
  exact Matrix.one_kronecker_mulVec_apply (V : Matrix κ κ ℂ) ψ.ofLp (i, k)

/-- Register `SWAP` matrix exchanging two registers with basis `α`. -/
def swapRegMatrix (α : Type*) [DecidableEq α] : Matrix (α × α) (α × α) ℂ :=
  Matrix.of fun y x ↦ if y = x.swap then 1 else 0

/-- Register `SWAP` unitary on `α × α`. -/
noncomputable def swapRegUnitary (α : Type*) [Fintype α] [DecidableEq α] :
    Matrix.unitaryGroup (α × α) ℂ :=
  unitaryOfInvol Prod.swap fun ⟨_, _⟩ ↦ rfl

/-- Action of `swapRegUnitary` swaps register coordinates. -/
theorem unitaryEquiv_swapRegUnitary_apply {α : Type*} [Fintype α] [DecidableEq α]
    (ψ : EuclideanSpace ℂ (α × α)) (x y : α) :
    (unitaryEquiv (swapRegUnitary α) ψ).ofLp (x, y) = ψ.ofLp (y, x) :=
  unitaryEquiv_unitaryOfInvol_apply Prod.swap (fun ⟨_, _⟩ ↦ rfl) ψ (x, y)

/-- Controlled-`SWAP` matrix `SWAP ⊗ |1⟩⟨1| + I ⊗ |0⟩⟨0|`. -/
def cswapRegMatrix (α : Type*) [DecidableEq α] :
    Matrix ((α × α) × Bool) ((α × α) × Bool) ℂ :=
  swapRegMatrix α ⊗ₖ ketProj true + (1 : Matrix (α × α) (α × α) ℂ) ⊗ₖ ketProj false

/-- Entry formula for `cswapRegMatrix α`. -/
theorem cswapRegMatrix_apply {α : Type*} [DecidableEq α]
    (y x : (α × α) × Bool) :
    cswapRegMatrix α y x =
      if y.2 = x.2 ∧ y.1 = (if x.2 then Prod.swap x.1 else x.1) then 1 else 0 := by
  rcases y with ⟨⟨y₁, y₂⟩, yb⟩
  rcases x with ⟨⟨x₁, x₂⟩, xb⟩
  simp only [cswapRegMatrix, swapRegMatrix, ketProj, diagProj, Matrix.add_apply,
    Matrix.kroneckerMap_apply, Matrix.of_apply, Matrix.diagonal_apply, Matrix.one_apply,
    Prod.swap_prod_mk]
  cases xb <;> cases yb <;> by_cases h : (y₁, y₂) = (x₂, x₁) <;>
    by_cases h' : (y₁, y₂) = (x₁, x₂) <;> simp [h, h']

/-- `cswapRegMatrix α` is Hermitian. -/
theorem cswapRegMatrix_isHermitian (α : Type*) [DecidableEq α] :
    (cswapRegMatrix α).IsHermitian := by
  ext ⟨⟨y₁, y₂⟩, yb⟩ ⟨⟨x₁, x₂⟩, xb⟩
  simp only [conjTranspose_apply, cswapRegMatrix_apply]
  cases xb <;> cases yb <;> simp [eq_comm, and_comm]

/-- `cswapRegMatrix α` is involutive: `W^2 = I`. -/
theorem cswapRegMatrix_mul_self (α : Type*) [Fintype α] [DecidableEq α] :
    cswapRegMatrix α * cswapRegMatrix α = 1 := by
  have hswap2 : swapRegMatrix α * swapRegMatrix α = 1 := by
    ext ⟨y₁, y₂⟩ ⟨x₁, x₂⟩
    simp only [Matrix.mul_apply, swapRegMatrix, Matrix.of_apply, Matrix.one_apply]
    rw [Finset.sum_eq_single (y₂, y₁)]
    · by_cases h1 : y₁ = x₁ <;> by_cases h2 : y₂ = x₂ <;> simp [h1, h2]
    · intro q _ hq
      have hne : (y₁, y₂) ≠ q.swap := fun h ↦ hq (by rcases q with ⟨q₁, q₂⟩; simp_all)
      simp [hne]
    · simp
  have ht2 : ketProj true * ketProj true = ketProj true := diagProj_mul_self _
  have hf2 : ketProj false * ketProj false = ketProj false := diagProj_mul_self _
  have htf : ketProj true * ketProj false = 0 := by
    ext a b; cases a <;> cases b <;> simp [ketProj, diagProj, Matrix.mul_apply]
  have hft : ketProj false * ketProj true = 0 := by
    ext a b; cases a <;> cases b <;> simp [ketProj, diagProj, Matrix.mul_apply]
  have hsum : ketProj true + ketProj false = (1 : Matrix Bool Bool ℂ) := by
    ext a b; cases a <;> cases b <;> simp [ketProj, diagProj]
  simp only [cswapRegMatrix, add_mul, mul_add, ← Matrix.mul_kronecker_mul, hswap2, ht2, hf2, htf,
    hft, mul_one, one_mul, Matrix.kronecker_zero, add_zero, zero_add, ← Matrix.kronecker_add, hsum,
    Matrix.one_kronecker_one]

/-- Controlled-`SWAP` unitary `SWAP ⊗ |1⟩⟨1| + I ⊗ |0⟩⟨0|`. -/
def cswapRegUnitary (α : Type*) [Fintype α] [DecidableEq α] :
    Matrix.unitaryGroup ((α × α) × Bool) ℂ :=
  ⟨cswapRegMatrix α,
    Matrix.IsHermitian.mem_unitaryGroup_of_mul_self (cswapRegMatrix_isHermitian α)
      (cswapRegMatrix_mul_self α)⟩

/-- Action of `cswapRegUnitary α` on state amplitudes. -/
theorem unitaryEquiv_cswapRegUnitary_apply {α : Type*} [Fintype α] [DecidableEq α]
    (ψ : EuclideanSpace ℂ ((α × α) × Bool)) (p : α × α) (b : Bool) :
    (unitaryEquiv (cswapRegUnitary α) ψ).ofLp (p, b) =
      ψ.ofLp (if b then Prod.swap p else p, b) := by
  simp only [unitaryEquiv_apply, cswapRegUnitary, mulVec, dotProduct, cswapRegMatrix_apply]
  rw [Finset.sum_eq_single (if b then Prod.swap p else p, b)]
  · cases b <;> simp
  · intro q _ hq
    rcases q with ⟨q₁, qb⟩
    by_cases hb : b = qb
    · subst hb
      have hne : p ≠ (if b then q₁.swap else q₁) := by
        intro hp
        apply hq
        refine Prod.ext ?_ rfl
        cases b
        · simpa using hp.symm
        · simpa using (congrArg Prod.swap hp).symm
      simp [hne]
    · simp [hb]
  · simp

/-- The `r`-qubit Hadamard tensor matrix `H^{⊗ r}` on `BitString r`. -/
noncomputable def hadamardTensorMatrix (r : ℕ) : Matrix (BitString r) (BitString r) ℂ :=
  Matrix.of fun y x ↦ ∏ i : Fin r, Gate.hadamardMatrix (y i) (x i)

/-- Entry formula for `hadamardTensorMatrix r` on the all-zeros output row `|0^r⟩`: every
basis state `|x⟩` contributes the positive amplitude `(1 / √2)^r`. -/
theorem hadamardTensorMatrix_allZeros (r : ℕ) (x : BitString r) :
    hadamardTensorMatrix r (allZeros r) x = (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ r := by
  simp [hadamardTensorMatrix, Gate.hadamardMatrix]

/-- `hadamardTensorMatrix r` is Hermitian. -/
theorem hadamardTensorMatrix_isHermitian (r : ℕ) :
    (hadamardTensorMatrix r).IsHermitian := by
  ext y x
  simp only [conjTranspose_apply, hadamardTensorMatrix, Matrix.of_apply, star_prod]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have hstar := congrFun (congrFun Gate.star_hadamardMatrix (y i)) (x i)
  simpa [Matrix.star_apply] using hstar

/-- `hadamardTensorMatrix r` is involutive: `(H^{⊗ r})^2 = I`. -/
theorem hadamardTensorMatrix_mul_self (r : ℕ) :
    hadamardTensorMatrix r * hadamardTensorMatrix r = 1 := by
  ext y x
  simp only [Matrix.mul_apply, hadamardTensorMatrix, Matrix.of_apply, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum fun (i : Fin r) (b : Bool) ↦
    Gate.hadamardMatrix (y i) b * Gate.hadamardMatrix b (x i)]
  have h1 : Gate.hadamardMatrix * Gate.hadamardMatrix = 1 := by
    have h := Gate.hadamardMatrix_mem_unitaryGroup.2
    rwa [Gate.star_hadamardMatrix] at h
  have hfactor : ∀ i : Fin r,
      (∑ b : Bool, Gate.hadamardMatrix (y i) b * Gate.hadamardMatrix b (x i)) =
        if y i = x i then 1 else 0 := fun i ↦ by
    have hi := congrFun (congrFun h1 (y i)) (x i)
    simpa [Matrix.mul_apply, Matrix.one_apply] using hi
  simp_rw [hfactor]
  by_cases hxy : y = x
  · subst hxy
    simp
  · rw [Matrix.one_apply_ne hxy]
    have hex : ∃ i : Fin r, y i ≠ x i := by
      by_contra h
      push Not at h
      exact hxy (funext h)
    obtain ⟨i, hi⟩ := hex
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

/-- The `r`-qubit Hadamard tensor unitary `H^{⊗ r}` in `Matrix.unitaryGroup (BitString r) ℂ`. -/
noncomputable def hadamardTensorUnitary (r : ℕ) : Matrix.unitaryGroup (BitString r) ℂ :=
  ⟨hadamardTensorMatrix r,
    Matrix.IsHermitian.mem_unitaryGroup_of_mul_self (hadamardTensorMatrix_isHermitian r)
      (hadamardTensorMatrix_mul_self r)⟩

/-- The `|0^r⟩` amplitude after applying `H^{⊗ r}` is `2^{-r/2}` times the sum of all input
amplitudes. -/
theorem unitaryEquiv_hadamardTensor_apply_allZeros (r : ℕ) (ψ : EuclideanSpace ℂ (BitString r)) :
    (unitaryEquiv (hadamardTensorUnitary r) ψ).ofLp (allZeros r) =
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ r * ∑ x : BitString r, ψ.ofLp x := by
  simp only [unitaryEquiv_apply, hadamardTensorUnitary, mulVec, dotProduct,
    hadamardTensorMatrix_allZeros, Finset.mul_sum]

/-- Applying `1 ⊗ H^{⊗ r}` and evaluating at `(a, |0^r⟩)` sums over the right register scaled
by `2^{-r/2}`. -/
theorem unitaryEquiv_oneKron_hadamardTensor_apply_allZeros {α : Type*} [Fintype α] [DecidableEq α]
    (r : ℕ) (ψ : EuclideanSpace ℂ (α × BitString r)) (a : α) :
    (unitaryEquiv (kronUnitary 1 (hadamardTensorUnitary r)) ψ).ofLp (a, allZeros r) =
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ r * ∑ x : BitString r, ψ.ofLp (a, x) := by
  rw [unitaryEquiv_oneKron_apply]
  simp only [hadamardTensorUnitary, mulVec, dotProduct, hadamardTensorMatrix_allZeros,
    Finset.mul_sum]

/-- Applying `H^{⊗ r} ⊗ 1` and evaluating at `(|0^r⟩, b)` sums over the left register scaled
by `2^{-r/2}`. -/
theorem unitaryEquiv_hadamardTensor_kronOne_apply_allZeros {β : Type*} [Fintype β] [DecidableEq β]
    (r : ℕ) (ψ : EuclideanSpace ℂ (BitString r × β)) (b : β) :
    (unitaryEquiv (kronUnitary (hadamardTensorUnitary r) 1) ψ).ofLp (allZeros r, b) =
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ r * ∑ x : BitString r, ψ.ofLp (x, b) := by
  rw [unitaryEquiv_kronOne_apply]
  simp only [hadamardTensorUnitary, mulVec, dotProduct, hadamardTensorMatrix_allZeros,
    Finset.mul_sum]

end Papers.arxiv_2501_15137
