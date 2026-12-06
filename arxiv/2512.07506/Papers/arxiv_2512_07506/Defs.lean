module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuzhen Qin, Zonglin Liu, Marcel van Gerven,
   "Control of Discrete-Time Linear Systems with Charge-Balanced Inputs", arXiv:2512.07506 (v1),
   https://arxiv.org/abs/2512.07506v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Control.Controllability.Basic
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.Basic.Real.Basic
public import Mathlib.Analysis.Real.Sqrt

import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Problem Formulation and Lifted Block Systems for Charge-Balanced Control

This module formalizes the problem setup, charge-balance constraints, and lifted block-to-block
dynamics for discrete-time linear time-invariant systems with charge-balanced inputs.

## Main declarations

- `blockVec` / `ofBlockSeq`: packing and unpacking between discrete-time control sequences
  `u : ℕ → m → ℝ` and block vectors `U_p : Fin h × m → ℝ`.
- `chargeBalanceMatrix`: the constraint matrix `R = 1_hᵀ ⊗ I_m` encoding zero net charge over
  each stimulation block of length `h`.
- `IsChargeBalancedReachable` / `IsChargeBalancedControllable`: reachability and controllability
  under charge-balanced input constraints.
- `IsChargeBalancedKernelBasis` / `canonicalChargeBalanceBasis`: orthonormal basis matrices `Q`
  spanning `ker(R)`, together with an explicit Helmert-matrix construction.
- `blockControllabilityMatrix`: the single-block controllability matrix
  `S = [A^{h-1} B, ..., A B, B]`.
- `IsLiftedNonRepetitiveReachable` / `IsLiftedNonRepetitiveControllable`,
  `isLiftedNonRepetitiveControllable_iff_isControllable`, and
  `isChargeBalancedControllable_of_lifted`: non-repetitive lifted dynamics and its bridge to
  charge-balanced controllability.

## Source correspondence

- `main.tex` (`arXiv:2512.07506v1`):
  - Section 2 (`main.tex:101-145`): system dynamics (1) (`main.tex:104-106`), Assumption 1
    (`Assumption 2.1`, `main.tex:108-111`), constraint (2) (`main.tex:116-118`), and Definition 1
    (`Definition 2.2`, `main.tex:122-124`) of charge-balanced reachability and controllability.
  - Section 3 (`Non-repetitive blocks`, `main.tex:146-176`): kernel basis (4) (`main.tex:149-151`),
    block matrix (5) (`main.tex:154-158`), lifted system (6) (`main.tex:160-162`), Definition 2
    (`Definition 3.1`, `main.tex:164-166`), and Lemma 1 (`Lemma 3.2`, `main.tex:168-170`).

## Formalization notes

See `README.md` (`## Formalization Notes`) for the block-horizon condition `b ≥ n` in Corollary 3
and the fixed-`(h, Q)` parameterization of lifted reachability/controllability.
-/

namespace Papers.arxiv_2512_07506

open Matrix
open scoped Kronecker

public section

section BlockVectors

/-- The `p`-th control input block `U_p ∈ ℝ^{mh}` extracted from a discrete-time input sequence
`u : ℕ → m → ℝ` with block length `h`. -/
@[expose] def blockVec {m : Type*} (u : ℕ → m → ℝ) (h p : ℕ) : Fin h × m → ℝ :=
  fun q ↦ u (p * h + (q.1 : ℕ)) q.2

/-- Defining equation for `blockVec`. -/
theorem blockVec_def {m : Type*} (u : ℕ → m → ℝ) (h p : ℕ) :
    blockVec u h p = fun q ↦ u (p * h + (q.1 : ℕ)) q.2 := rfl

/-- Entrywise evaluation of `blockVec`. -/
@[simp]
lemma blockVec_apply {m : Type*} (u : ℕ → m → ℝ) (h p : ℕ) (q : Fin h × m) :
    blockVec u h p q = u (p * h + (q.1 : ℕ)) q.2 := rfl

/-- Reconstruct a discrete-time control sequence `ℕ → m → ℝ` from a sequence of blocks
`U : ℕ → Fin h × m → ℝ` of length `h`. Returns `0` when `h = 0`. -/
@[expose] def ofBlockSeq {m : Type*} {h : ℕ} (U : ℕ → Fin h × m → ℝ) (k : ℕ) : m → ℝ :=
  if hh : h = 0 then 0
  else fun j ↦ U (k / h) (⟨k % h, Nat.mod_lt k (Nat.pos_of_ne_zero hh)⟩, j)

/-- Defining equation for `ofBlockSeq`. -/
theorem ofBlockSeq_def {m : Type*} {h : ℕ} (U : ℕ → Fin h × m → ℝ) (k : ℕ) :
    ofBlockSeq U k =
      if hh : h = 0 then 0
      else fun j ↦ U (k / h) (⟨k % h, Nat.mod_lt k (Nat.pos_of_ne_zero hh)⟩, j) := rfl

/-- Evaluating `ofBlockSeq U` at index `p * h + i` recovers the `i`-th slice of block `U p`. -/
@[simp]
lemma ofBlockSeq_block_index {m : Type*} {h : ℕ} (U : ℕ → Fin h × m → ℝ) (p : ℕ) (i : Fin h) :
    ofBlockSeq U (p * h + (i : ℕ)) = fun j ↦ U p (i, j) := by
  have hh : h ≠ 0 := by rintro rfl; exact i.elim0
  ext j
  simp only [ofBlockSeq_def, hh, ↓reduceDIte]
  have hdiv : (p * h + (i : ℕ)) / h = p := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ (Nat.pos_of_ne_zero hh),
      Nat.div_eq_of_lt i.isLt, Nat.zero_add]
  have hmod : (p * h + (i : ℕ)) % h = (i : ℕ) := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt i.isLt]
  simp [hdiv, hmod]

/-- Extracting the `p`-th block of `ofBlockSeq U` recovers `U p`. -/
@[simp]
lemma blockVec_ofBlockSeq {m : Type*} {h : ℕ} (U : ℕ → Fin h × m → ℝ) (p : ℕ) :
    blockVec (ofBlockSeq U) h p = U p := by
  ext ⟨i, j⟩
  rw [blockVec_apply, ofBlockSeq_block_index]

end BlockVectors

section ChargeBalanceConstraint

/-- The charge-balance constraint matrix `R = 1_hᵀ ⊗ I_m ∈ ℝ^{m × mh}`. -/
@[expose] def chargeBalanceMatrix (h : ℕ) (m : Type*) [DecidableEq m] :
    Matrix (Fin 1 × m) (Fin h × m) ℝ :=
  (Matrix.of fun (_ : Fin 1) (_ : Fin h) ↦ (1 : ℝ)) ⊗ₖ (1 : Matrix m m ℝ)

/-- Defining equation for `chargeBalanceMatrix`. -/
theorem chargeBalanceMatrix_def (h : ℕ) (m : Type*) [DecidableEq m] :
    chargeBalanceMatrix h m =
      (Matrix.of fun (_ : Fin 1) (_ : Fin h) ↦ (1 : ℝ)) ⊗ₖ (1 : Matrix m m ℝ) := rfl

/-- Entrywise evaluation of `chargeBalanceMatrix`. -/
@[simp]
lemma chargeBalanceMatrix_apply (h : ℕ) (m : Type*) [DecidableEq m]
    (r : Fin 1 × m) (c : Fin h × m) :
    chargeBalanceMatrix h m r c = if r.2 = c.2 then 1 else 0 := by
  simp [chargeBalanceMatrix_def, Matrix.kroneckerMap_apply, Matrix.one_apply]

/-- Multiplying `chargeBalanceMatrix h m` by a block vector `U` sums the `h` slices of `U`. -/
theorem chargeBalanceMatrix_mulVec_apply {h : ℕ} {m : Type*} [Fintype m] [DecidableEq m]
    (U : Fin h × m → ℝ) (j : m) :
    (chargeBalanceMatrix h m *ᵥ U) (0, j) = ∑ i : Fin h, U (i, j) := by
  simp only [Matrix.mulVec, dotProduct, chargeBalanceMatrix_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp

/-- `R U = 0` holds if and only if each input channel sums to zero over the block. -/
theorem chargeBalanceMatrix_mulVec_eq_zero_iff {h : ℕ} {m : Type*} [Fintype m] [DecidableEq m]
    (U : Fin h × m → ℝ) :
    chargeBalanceMatrix h m *ᵥ U = 0 ↔ ∀ j : m, ∑ i : Fin h, U (i, j) = 0 := by
  constructor
  · intro hU j
    have hj := congrFun hU (0, j)
    simpa [chargeBalanceMatrix_mulVec_apply] using hj
  · intro hU
    ext ⟨r, j⟩
    fin_cases r
    simpa [chargeBalanceMatrix_mulVec_apply] using hU j

/-- `R U_p = 0` holds if and only if `∑_{i=0}^{h-1} u_{p h + i} = 0`. -/
theorem chargeBalanceMatrix_mulVec_blockVec_eq_zero_iff {h : ℕ} {m : Type*}
    [Fintype m] [DecidableEq m] (u : ℕ → m → ℝ) (p : ℕ) :
    chargeBalanceMatrix h m *ᵥ blockVec u h p = 0 ↔
      ∑ i : Fin h, u (p * h + (i : ℕ)) = 0 := by
  rw [chargeBalanceMatrix_mulVec_eq_zero_iff]
  simp [funext_iff, Finset.sum_apply]

/-- `R Rᵀ = h I_m` for the charge-balance constraint matrix `R = 1_hᵀ ⊗ I_m`. -/
theorem chargeBalanceMatrix_mul_transpose (h : ℕ) (m : Type*) [Fintype m] [DecidableEq m] :
    chargeBalanceMatrix h m * (chargeBalanceMatrix h m)ᵀ =
      (h : ℝ) • (1 : Matrix (Fin 1 × m) (Fin 1 × m) ℝ) := by
  ext ⟨r₁, j₁⟩ ⟨r₂, j₂⟩
  fin_cases r₁; fin_cases r₂
  simp only [Matrix.mul_apply, Matrix.transpose_apply, chargeBalanceMatrix_apply,
    Fintype.sum_prod_type, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  by_cases hj : j₁ = j₂
  · subst hj
    simp [Finset.sum_const, Finset.card_univ]
  · simp [hj]

/-- A discrete-time control sequence `u` is charge-balanced with block length `h` if every
consecutive block of `h` inputs sums to zero. -/
@[expose] def IsChargeBalancedBlockSeq {m : Type*} (h : ℕ) (u : ℕ → m → ℝ) : Prop :=
  ∀ p : ℕ, ∑ i : Fin h, u (p * h + (i : ℕ)) = 0

/-- Defining equation for `IsChargeBalancedBlockSeq`. -/
theorem isChargeBalancedBlockSeq_def {m : Type*} (h : ℕ) (u : ℕ → m → ℝ) :
    IsChargeBalancedBlockSeq h u = ∀ p : ℕ, ∑ i : Fin h, u (p * h + (i : ℕ)) = 0 := rfl

/-- Characterization of `IsChargeBalancedBlockSeq`. -/
@[simp]
lemma isChargeBalancedBlockSeq_iff {m : Type*} (h : ℕ) (u : ℕ → m → ℝ) :
    IsChargeBalancedBlockSeq h u ↔ ∀ p : ℕ, ∑ i : Fin h, u (p * h + (i : ℕ)) = 0 := Iff.rfl

/-- Target state `x_f` is reachable from `x₀` under charge-balanced inputs if there exist a block
length `h ≥ 2`, block horizon `b ≥ 1`, and control inputs `u` satisfying `R U_p = 0` for all
`p < b` such that `x_{b h} = x_f`. -/
@[expose] def IsChargeBalancedReachable {n m : Type*} [Fintype n]
    [Fintype m] [DecidableEq m] (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (x₀ x_f : n → ℝ) : Prop :=
  ∃ (h b : ℕ), 2 ≤ h ∧ 1 ≤ b ∧ ∃ u : ℕ → m → ℝ,
    (∀ p < b, chargeBalanceMatrix h m *ᵥ blockVec u h p = 0) ∧
    Matrix.controlTrajectory A B x₀ u (b * h) = x_f

/-- Defining equation for `IsChargeBalancedReachable`. -/
theorem isChargeBalancedReachable_def {n m : Type*} [Fintype n]
    [Fintype m] [DecidableEq m] (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (x₀ x_f : n → ℝ) :
    IsChargeBalancedReachable A B x₀ x_f =
      ∃ (h b : ℕ), 2 ≤ h ∧ 1 ≤ b ∧ ∃ u : ℕ → m → ℝ,
        (∀ p < b, chargeBalanceMatrix h m *ᵥ blockVec u h p = 0) ∧
        Matrix.controlTrajectory A B x₀ u (b * h) = x_f := rfl

/-- Charge-balanced reachability is equivalent to requiring `IsChargeBalancedBlockSeq h u` for all
blocks `p ∈ ℕ`. -/
theorem isChargeBalancedReachable_iff_forall_block {n m : Type*} [Fintype n]
    [Fintype m] [DecidableEq m] (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (x₀ x_f : n → ℝ) :
    IsChargeBalancedReachable A B x₀ x_f ↔
      ∃ (h b : ℕ), 2 ≤ h ∧ 1 ≤ b ∧ ∃ u : ℕ → m → ℝ,
        IsChargeBalancedBlockSeq h u ∧ Matrix.controlTrajectory A B x₀ u (b * h) = x_f := by
  constructor
  · rintro ⟨h, b, hh, hb, u, hu, htraj⟩
    refine ⟨h, b, hh, hb, fun k ↦ if k < b * h then u k else 0, fun p ↦ ?_, ?_⟩
    · by_cases hp : p < b
      · have hsum : ∑ i : Fin h, (if p * h + (i : ℕ) < b * h then u (p * h + (i : ℕ)) else 0) =
            ∑ i : Fin h, u (p * h + (i : ℕ)) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          have hlt : p * h + (i : ℕ) < b * h := by
            calc
              p * h + (i : ℕ) < p * h + h := Nat.add_lt_add_left i.isLt _
              _ = (p + 1) * h := by ring
              _ ≤ b * h := Nat.mul_le_mul_right h hp
          simp [hlt]
        rw [hsum]
        exact (chargeBalanceMatrix_mulVec_blockVec_eq_zero_iff u p).mp (hu p hp)
      · have hge : b * h ≤ p * h := Nat.mul_le_mul_right h (Nat.not_lt.mp hp)
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        have hnot : ¬ p * h + (i : ℕ) < b * h := by omega
        simp [hnot]
    · rw [← htraj]
      exact Matrix.controlTrajectory_congr fun k hk ↦ by simp [hk]
  · rintro ⟨h, b, hh, hb, u, hu, htraj⟩
    exact ⟨h, b, hh, hb, u, fun p _ ↦
      (chargeBalanceMatrix_mulVec_blockVec_eq_zero_iff u p).mpr (hu p), htraj⟩

/-- A discrete-time linear system `(A, B)` is controllable under charge-balanced inputs if every
target state `x_f` is reachable under charge-balanced inputs from every initial state `x₀`. -/
@[expose] def IsChargeBalancedControllable {n m : Type*} [Fintype n]
    [Fintype m] [DecidableEq m] (A : Matrix n n ℝ) (B : Matrix n m ℝ) : Prop :=
  ∀ x₀ x_f : n → ℝ, IsChargeBalancedReachable A B x₀ x_f

/-- Defining equation for `IsChargeBalancedControllable`. -/
theorem isChargeBalancedControllable_def {n m : Type*} [Fintype n]
    [Fintype m] [DecidableEq m] (A : Matrix n n ℝ) (B : Matrix n m ℝ) :
    IsChargeBalancedControllable A B =
      ∀ x₀ x_f : n → ℝ, IsChargeBalancedReachable A B x₀ x_f := rfl

/-- Characterization of `IsChargeBalancedControllable`. -/
@[simp]
lemma isChargeBalancedControllable_iff {n m : Type*} [Fintype n]
    [Fintype m] [DecidableEq m] (A : Matrix n n ℝ) (B : Matrix n m ℝ) :
    IsChargeBalancedControllable A B ↔
      ∀ x₀ x_f : n → ℝ, IsChargeBalancedReachable A B x₀ x_f := Iff.rfl

end ChargeBalanceConstraint

section KernelBasisAndHelmert

/-- A matrix `Q ∈ ℝ^{(h × m) × k}` is an orthonormal kernel basis for the charge-balance
constraint `R = chargeBalanceMatrix h m` if `R Q = 0`, `Qᵀ Q = 1`, and `range(Q) = ker(R)`. -/
@[expose] def IsChargeBalancedKernelBasis {h : ℕ} {m k : Type*} [Fintype m] [DecidableEq m]
    [Fintype k] [DecidableEq k] (Q : Matrix (Fin h × m) k ℝ) : Prop :=
  chargeBalanceMatrix h m * Q = 0 ∧
    Qᵀ * Q = 1 ∧
    LinearMap.range Q.mulVecLin = LinearMap.ker (chargeBalanceMatrix h m).mulVecLin

/-- Defining equation for `IsChargeBalancedKernelBasis`. -/
theorem isChargeBalancedKernelBasis_def {h : ℕ} {m k : Type*} [Fintype m] [DecidableEq m]
    [Fintype k] [DecidableEq k] (Q : Matrix (Fin h × m) k ℝ) :
    IsChargeBalancedKernelBasis Q =
      (chargeBalanceMatrix h m * Q = 0 ∧
        Qᵀ * Q = 1 ∧
        LinearMap.range Q.mulVecLin = LinearMap.ker (chargeBalanceMatrix h m).mulVecLin) := rfl

/-- Every charge-balanced block vector `U` (`R U = 0`) admits a coordinate representation
`U = Q w`. -/
theorem IsChargeBalancedKernelBasis.exists_repr {h : ℕ} {m k : Type*} [Fintype m] [DecidableEq m]
    [Fintype k] [DecidableEq k] {Q : Matrix (Fin h × m) k ℝ}
    (hQ : IsChargeBalancedKernelBasis Q) {U : Fin h × m → ℝ}
    (hU : chargeBalanceMatrix h m *ᵥ U = 0) :
    ∃ w : k → ℝ, Q *ᵥ w = U := by
  have hmem : U ∈ LinearMap.ker (chargeBalanceMatrix h m).mulVecLin := hU
  rw [← hQ.2.2] at hmem
  exact hmem

/-- Every vector of the form `Q w` satisfies the charge-balance constraint `R (Q w) = 0`. -/
theorem IsChargeBalancedKernelBasis.mulVec_eq_zero {h : ℕ} {m k : Type*} [Fintype m] [DecidableEq m]
    [Fintype k] [DecidableEq k] {Q : Matrix (Fin h × m) k ℝ}
    (hQ : IsChargeBalancedKernelBasis Q) (w : k → ℝ) :
    chargeBalanceMatrix h m *ᵥ (Q *ᵥ w) = 0 := by
  rw [Matrix.mulVec_mulVec, hQ.1, Matrix.zero_mulVec]

private lemma dotProduct_mulVec_left {m k : Type*} [Fintype m] [Fintype k]
    (A : Matrix m k ℝ) (y : k → ℝ) (x : m → ℝ) :
    (A *ᵥ y) ⬝ᵥ x = y ⬝ᵥ (Aᵀ *ᵥ x) := by
  simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- Orthonormality `Qᵀ Q = 1` preserves Euclidean inner products (`(Q w₁) ⬝ᵥ (Q w₂) = w₁ ⬝ᵥ w₂`). -/
theorem IsChargeBalancedKernelBasis.dotProduct_mulVec {h : ℕ} {m k : Type*}
    [Fintype m] [DecidableEq m] [Fintype k] [DecidableEq k] {Q : Matrix (Fin h × m) k ℝ}
    (hQ : IsChargeBalancedKernelBasis Q) (w₁ w₂ : k → ℝ) :
    (Q *ᵥ w₁) ⬝ᵥ (Q *ᵥ w₂) = w₁ ⬝ᵥ w₂ := by
  rw [dotProduct_mulVec_left, Matrix.mulVec_mulVec, hQ.2.1, Matrix.one_mulVec]

/-- `Qᵀ v = 0` holds if and only if `v ∈ range(Rᵀ)`, i.e., `v` has identical `m`-blocks. -/
theorem IsChargeBalancedKernelBasis.transpose_mulVec_eq_zero_iff {h : ℕ} {m k : Type*}
    [Fintype m] [DecidableEq m] [Fintype k] [DecidableEq k] {Q : Matrix (Fin h × m) k ℝ}
    (hQ : IsChargeBalancedKernelBasis Q) (v : Fin h × m → ℝ) :
    Qᵀ *ᵥ v = 0 ↔ ∃ α : m → ℝ, ∀ (i : Fin h) (j : m), v (i, j) = α j := by
  constructor
  · intro hv
    have horth : ∀ x ∈ LinearMap.ker (chargeBalanceMatrix h m).mulVecLin, x ⬝ᵥ v = 0 := by
      rw [← hQ.2.2]
      rintro _ ⟨w, rfl⟩
      change (Q *ᵥ w) ⬝ᵥ v = 0
      rw [dotProduct_mulVec_left, hv, dotProduct_zero]
    by_cases hh : h = 0
    · subst hh
      exact ⟨fun _ ↦ 0, fun i ↦ i.elim0⟩
    · have hhpos : 0 < h := Nat.pos_of_ne_zero hh
      let i₀ : Fin h := ⟨0, hhpos⟩
      refine ⟨fun j ↦ v (i₀, j), fun i j ↦ ?_⟩
      by_cases hi : i = i₀
      · subst hi; rfl
      · let x : Fin h × m → ℝ := fun q ↦
          if q = (i, j) then 1 else if q = (i₀, j) then -1 else 0
        have hxker : x ∈ LinearMap.ker (chargeBalanceMatrix h m).mulVecLin := by
          rw [LinearMap.mem_ker]
          change chargeBalanceMatrix h m *ᵥ x = 0
          rw [chargeBalanceMatrix_mulVec_eq_zero_iff]
          intro j'
          by_cases hj' : j' = j
          · subst hj'
            simp only [x, Prod.mk.injEq, and_true]
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
              ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨Ne.symm hi, Finset.mem_univ i₀⟩)]
            have hrest : ∑ i' ∈ (Finset.univ.erase i).erase i₀,
                (if i' = i then (1 : ℝ) else if i' = i₀ then -1 else 0) = 0 := by
              refine Finset.sum_eq_zero fun i' hi' ↦ ?_
              have h1 : i' ≠ i₀ := (Finset.mem_erase.mp hi').1
              have h2 : i' ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hi').2).1
              simp [h1, h2]
            simp [Ne.symm hi, hrest]
          · simp [x, hj']
        have hdot := horth x hxker
        have hcalc : x ⬝ᵥ v = v (i, j) - v (i₀, j) := by
          simp only [dotProduct, x, Fintype.sum_prod_type]
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
          rw [Finset.sum_eq_single j]
          · have hrest : ∑ i' ∈ Finset.univ.erase i, ∑ j' : m,
                (if (i', j') = (i, j) then (1 : ℝ) else if (i', j') = (i₀, j) then -1 else 0) *
                  v (i', j') = -v (i₀, j) := by
              rw [Finset.sum_eq_single i₀]
              · rw [Finset.sum_eq_single j]
                · simp [Ne.symm hi]
                · intro j' _ hj'
                  simp [hj']
                · intro hjmem
                  exact (hjmem (Finset.mem_univ j)).elim
              · intro i' hi' hi'₀
                refine Finset.sum_eq_zero fun j' _ ↦ ?_
                have hne1 : (i', j') ≠ (i, j) := by
                  intro h_eq
                  exact (Finset.mem_erase.mp hi').1 (Prod.mk.inj h_eq).1
                have hne2 : (i', j') ≠ (i₀, j) := by
                  intro h_eq
                  exact hi'₀ (Prod.mk.inj h_eq).1
                simp [hne1, hne2]
              · intro hi₀mem
                exact (hi₀mem (Finset.mem_erase.mpr ⟨Ne.symm hi, Finset.mem_univ i₀⟩)).elim
            rw [hrest]
            simp [sub_eq_add_neg]
          · intro j' _ hj'
            have hne1 : (i, j') ≠ (i, j) := by intro h_eq; exact hj' (Prod.mk.inj h_eq).2
            have hne2 : (i, j') ≠ (i₀, j) := by intro h_eq; exact hi (Prod.mk.inj h_eq).1
            simp [hne1, hne2]
          · intro hjmem
            exact (hjmem (Finset.mem_univ j)).elim
        linarith
  · rintro ⟨α, hα⟩
    have hR : (chargeBalanceMatrix h m)ᵀ *ᵥ (fun q : Fin 1 × m ↦ α q.2) = v := by
      ext ⟨i, j⟩
      simp [Matrix.mulVec, dotProduct, chargeBalanceMatrix_apply, hα i j, Fintype.sum_prod_type]
    rw [← hR, Matrix.mulVec_mulVec, ← Matrix.transpose_mul, hQ.1, Matrix.transpose_zero,
      Matrix.zero_mulVec]

/-- For `1 ≤ h`, the orthogonal projector `Q Qᵀ` equals `I_{mh} - h⁻¹ Rᵀ R`. -/
theorem IsChargeBalancedKernelBasis.mul_transpose_eq_sub {h : ℕ} (hh : 1 ≤ h)
    {m k : Type*} [Fintype m] [DecidableEq m] [Fintype k] [DecidableEq k]
    {Q : Matrix (Fin h × m) k ℝ} (hQ : IsChargeBalancedKernelBasis Q) :
    Q * Qᵀ = 1 - ((h : ℝ)⁻¹) • ((chargeBalanceMatrix h m)ᵀ * chargeBalanceMatrix h m) := by
  have hh_ne : (h : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  ext q₁ q₂
  suffices hvec : ∀ v : Fin h × m → ℝ,
      (Q * Qᵀ) *ᵥ v =
        (1 - ((h : ℝ)⁻¹) • ((chargeBalanceMatrix h m)ᵀ * chargeBalanceMatrix h m)) *ᵥ v by
    have hq := congrFun (hvec (Pi.single q₂ 1)) q₁
    simpa [Matrix.mulVec_single, Matrix.col_apply] using hq
  intro v
  let P : Matrix (Fin h × m) (Fin h × m) ℝ :=
    ((h : ℝ)⁻¹) • ((chargeBalanceMatrix h m)ᵀ * chargeBalanceMatrix h m)
  have hRP : chargeBalanceMatrix h m * P = chargeBalanceMatrix h m := by
    simp [P, ← Matrix.mul_assoc, chargeBalanceMatrix_mul_transpose, smul_smul,
      inv_mul_cancel₀ hh_ne]
  have hQP : Qᵀ * P = 0 := by
    have hRQ : Qᵀ * (chargeBalanceMatrix h m)ᵀ = 0 := by
      rw [← Matrix.transpose_mul, hQ.1, Matrix.transpose_zero]
    simp only [P, Matrix.mul_smul, ← Matrix.mul_assoc, hRQ, Matrix.zero_mul, smul_zero]
  have hker : chargeBalanceMatrix h m *ᵥ (v - P *ᵥ v) = 0 := by
    rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec, hRP, sub_self]
  obtain ⟨w, hw⟩ := hQ.exists_repr hker
  have hQw : Q *ᵥ w = v - P *ᵥ v := hw
  have hQtv : Qᵀ *ᵥ v = w := by
    have h1 := congrArg (Qᵀ *ᵥ ·) hQw
    rw [Matrix.mulVec_mulVec, hQ.2.1, Matrix.one_mulVec, Matrix.mulVec_sub,
      Matrix.mulVec_mulVec, hQP, Matrix.zero_mulVec, sub_zero] at h1
    exact h1.symm
  rw [← Matrix.mulVec_mulVec, hQtv, hQw, Matrix.sub_mulVec, Matrix.one_mulVec]

/-- The `h × (h - 1)` Helmert matrix whose columns form an orthonormal basis of
`{x ∈ ℝ^h : ∑ x_i = 0}`. -/
@[expose] noncomputable def helmertMatrix (h : ℕ) : Matrix (Fin h) (Fin (h - 1)) ℝ :=
  Matrix.of fun (i : Fin h) (r : Fin (h - 1)) ↦
    if (i : ℕ) ≤ (r : ℕ) then
      1 / Real.sqrt (((r : ℕ) + 1 : ℝ) * ((r : ℕ) + 2 : ℝ))
    else if (i : ℕ) = (r : ℕ) + 1 then
      -(((r : ℕ) + 1 : ℝ) / Real.sqrt (((r : ℕ) + 1 : ℝ) * ((r : ℕ) + 2 : ℝ)))
    else 0

/-- Defining equation for `helmertMatrix`. -/
theorem helmertMatrix_def (h : ℕ) :
    helmertMatrix h = Matrix.of fun (i : Fin h) (r : Fin (h - 1)) ↦
      if (i : ℕ) ≤ (r : ℕ) then
        1 / Real.sqrt (((r : ℕ) + 1 : ℝ) * ((r : ℕ) + 2 : ℝ))
      else if (i : ℕ) = (r : ℕ) + 1 then
        -(((r : ℕ) + 1 : ℝ) / Real.sqrt (((r : ℕ) + 1 : ℝ) * ((r : ℕ) + 2 : ℝ)))
      else 0 := rfl

/-- Entrywise evaluation of `helmertMatrix`. -/
@[simp]
lemma helmertMatrix_apply (h : ℕ) (i : Fin h) (r : Fin (h - 1)) :
    helmertMatrix h i r =
      if (i : ℕ) ≤ (r : ℕ) then
        1 / Real.sqrt (((r : ℕ) + 1 : ℝ) * ((r : ℕ) + 2 : ℝ))
      else if (i : ℕ) = (r : ℕ) + 1 then
        -(((r : ℕ) + 1 : ℝ) / Real.sqrt (((r : ℕ) + 1 : ℝ) * ((r : ℕ) + 2 : ℝ)))
      else 0 := rfl

private lemma helmert_filter_card {h : ℕ} (r : Fin (h - 1)) (ir : Fin h)
    (hir : (ir : ℕ) = (r : ℕ) + 1) :
    (Finset.filter (fun i : Fin h ↦ (i : ℕ) ≤ (r : ℕ)) (Finset.univ.erase ir)).card =
      (r : ℕ) + 1 := by
  have heq : Finset.filter (fun i : Fin h ↦ (i : ℕ) ≤ (r : ℕ)) (Finset.univ.erase ir) =
      (Finset.range ((r : ℕ) + 1)).attachFin fun k hk ↦ by
        have := Finset.mem_range.mp hk; omega := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true,
      Finset.mem_attachFin, Finset.mem_range]
    constructor
    · rintro ⟨_, hle⟩
      exact Nat.lt_succ_iff.mpr hle
    · intro hlt
      have hle : (i : ℕ) ≤ (r : ℕ) := Nat.lt_succ_iff.mp hlt
      refine ⟨fun h_eq ↦ ?_, hle⟩
      rw [h_eq, hir] at hle
      omega
  rw [heq, Finset.card_attachFin, Finset.card_range]

private lemma helmert_col_sum {h : ℕ} (r : Fin (h - 1)) :
    ∑ i : Fin h, helmertMatrix h i r = 0 := by
  have hr : (r : ℕ) + 1 < h := by omega
  let ir : Fin h := ⟨(r : ℕ) + 1, hr⟩
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ ir)]
  have hir : helmertMatrix h ir r =
      -(((r : ℕ) + 1 : ℝ) / Real.sqrt (((r : ℕ) + 1 : ℝ) * ((r : ℕ) + 2 : ℝ))) := by
    simp [ir]
  have hrest : ∑ i ∈ Finset.univ.erase ir, helmertMatrix h i r =
      ((r : ℕ) + 1 : ℝ) * (1 / Real.sqrt (((r : ℕ) + 1 : ℝ) * ((r : ℕ) + 2 : ℝ))) := by
    have hfilter : ∑ i ∈ Finset.univ.erase ir, helmertMatrix h i r =
        ∑ i ∈ Finset.filter (fun i : Fin h ↦ (i : ℕ) ≤ (r : ℕ)) (Finset.univ.erase ir),
          (1 / Real.sqrt (((r : ℕ) + 1 : ℝ) * ((r : ℕ) + 2 : ℝ))) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hne : (i : ℕ) ≠ (r : ℕ) + 1 := fun h_eq ↦
        (Finset.mem_erase.mp hi).1 (Fin.ext h_eq)
      by_cases hle : (i : ℕ) ≤ (r : ℕ)
      · simp [hle]
      · simp [hle, hne]
    rw [hfilter, Finset.sum_const, nsmul_eq_mul, helmert_filter_card r ir rfl]
    push_cast
    rfl
  rw [hir, hrest]
  ring

private lemma helmert_transpose_mul_self (h : ℕ) :
    (helmertMatrix h)ᵀ * helmertMatrix h = 1 := by
  ext r₁ r₂
  rw [Matrix.mul_apply, Matrix.one_apply]
  by_cases heq : r₁ = r₂
  · subst heq
    simp only [↓reduceIte]
    have hr : (r₁ : ℕ) + 1 < h := by omega
    let ir : Fin h := ⟨(r₁ : ℕ) + 1, hr⟩
    let s : ℝ := Real.sqrt (((r₁ : ℕ) + 1 : ℝ) * ((r₁ : ℕ) + 2 : ℝ))
    have hs_pos : 0 < ((r₁ : ℕ) + 1 : ℝ) * ((r₁ : ℕ) + 2 : ℝ) := by positivity
    have hs_sq : s ^ 2 = ((r₁ : ℕ) + 1 : ℝ) * ((r₁ : ℕ) + 2 : ℝ) := Real.sq_sqrt hs_pos.le
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ ir)]
    have hir : (helmertMatrix h)ᵀ r₁ ir * helmertMatrix h ir r₁ =
        (((r₁ : ℕ) + 1 : ℝ) / s) ^ 2 := by
      simp only [Matrix.transpose_apply, helmertMatrix_apply, ir, s]
      have : ¬ (r₁ : ℕ) + 1 ≤ (r₁ : ℕ) := by omega
      simp [this, sq]
    have hrest : ∑ i ∈ Finset.univ.erase ir, (helmertMatrix h)ᵀ r₁ i * helmertMatrix h i r₁ =
        ((r₁ : ℕ) + 1 : ℝ) * (1 / s) ^ 2 := by
      have hfilter : ∑ i ∈ Finset.univ.erase ir, (helmertMatrix h)ᵀ r₁ i * helmertMatrix h i r₁ =
          ∑ i ∈ Finset.filter (fun i : Fin h ↦ (i : ℕ) ≤ (r₁ : ℕ)) (Finset.univ.erase ir),
            (1 / s) ^ 2 := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hne : (i : ℕ) ≠ (r₁ : ℕ) + 1 := fun h_eq ↦
          (Finset.mem_erase.mp hi).1 (Fin.ext h_eq)
        by_cases hle : (i : ℕ) ≤ (r₁ : ℕ)
        · simp [Matrix.transpose_apply, helmertMatrix_apply, hle, s, sq]
        · simp [Matrix.transpose_apply, helmertMatrix_apply, hle, hne]
      rw [hfilter, Finset.sum_const, nsmul_eq_mul, helmert_filter_card r₁ ir rfl]
      push_cast
      rfl
    rw [hir, hrest]
    have hs_ne : s ^ 2 ≠ 0 := by linarith
    calc
      (((r₁ : ℕ) + 1 : ℝ) / s) ^ 2 + ((r₁ : ℕ) + 1 : ℝ) * (1 / s) ^ 2
          = (((r₁ : ℕ) + 1 : ℝ) * ((r₁ : ℕ) + 2 : ℝ)) / s ^ 2 := by ring
      _ = s ^ 2 / s ^ 2 := by rw [hs_sq]
      _ = 1 := div_self hs_ne
  · simp only [heq, ↓reduceIte]
    suffices horth : ∀ {a b : Fin (h - 1)}, (a : ℕ) < (b : ℕ) →
        ∑ i : Fin h, helmertMatrix h i a * helmertMatrix h i b = 0 by
      rcases lt_trichotomy (r₁ : ℕ) (r₂ : ℕ) with hlt | heq' | hgt
      · simpa [Matrix.transpose_apply] using horth hlt
      · exact (heq (Fin.ext heq')).elim
      · simpa [Matrix.transpose_apply, mul_comm] using horth hgt
    intro a b hab
    have ha : (a : ℕ) + 1 < h := by omega
    let ia : Fin h := ⟨(a : ℕ) + 1, ha⟩
    let sa : ℝ := Real.sqrt (((a : ℕ) + 1 : ℝ) * ((a : ℕ) + 2 : ℝ))
    let sb : ℝ := Real.sqrt (((b : ℕ) + 1 : ℝ) * ((b : ℕ) + 2 : ℝ))
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ ia)]
    have hia : helmertMatrix h ia a * helmertMatrix h ia b =
        -(((a : ℕ) + 1 : ℝ) / sa) * (1 / sb) := by
      simp only [helmertMatrix_apply, ia, sa, sb]
      have h1 : ¬ (a : ℕ) + 1 ≤ (a : ℕ) := by omega
      have h2 : (a : ℕ) + 1 ≤ (b : ℕ) := by omega
      simp [h1, h2]
    have hrest : ∑ i ∈ Finset.univ.erase ia, helmertMatrix h i a * helmertMatrix h i b =
        ((a : ℕ) + 1 : ℝ) * ((1 / sa) * (1 / sb)) := by
      have hfilter : ∑ i ∈ Finset.univ.erase ia, helmertMatrix h i a * helmertMatrix h i b =
          ∑ i ∈ Finset.filter (fun i : Fin h ↦ (i : ℕ) ≤ (a : ℕ)) (Finset.univ.erase ia),
            ((1 / sa) * (1 / sb)) := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hne : (i : ℕ) ≠ (a : ℕ) + 1 := fun h_eq ↦
          (Finset.mem_erase.mp hi).1 (Fin.ext h_eq)
        by_cases hle : (i : ℕ) ≤ (a : ℕ)
        · have hleb : (i : ℕ) ≤ (b : ℕ) := by omega
          simp [helmertMatrix_apply, hle, hleb, sa, sb]
        · simp [helmertMatrix_apply, hle, hne]
      rw [hfilter, Finset.sum_const, nsmul_eq_mul, helmert_filter_card a ia rfl]
      push_cast
      rfl
    rw [hia, hrest]
    ring

private lemma helmert_inv_sum (a b : ℕ) (hab : a ≤ b) :
    ∑ r ∈ Finset.Ico a b, (1 : ℝ) / (((r : ℝ) + 1) * ((r : ℝ) + 2)) =
      1 / ((a : ℝ) + 1) - 1 / ((b : ℝ) + 1) := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    rw [Finset.sum_Ico_succ_top hk, ih]
    push_cast
    have h1 : ((k : ℝ) + 1) ≠ 0 := by positivity
    have h2 : ((k : ℝ) + 2) ≠ 0 := by positivity
    field_simp
    ring

private noncomputable def helmertEntry (i r : ℕ) : ℝ :=
  if i ≤ r then
    1 / Real.sqrt (((r : ℝ) + 1) * ((r : ℝ) + 2))
  else if i = r + 1 then
    -(((r : ℝ) + 1) / Real.sqrt (((r : ℝ) + 1) * ((r : ℝ) + 2)))
  else 0

private lemma helmert_mul_transpose_eq {h : ℕ} (hh : 1 ≤ h) :
    helmertMatrix h * (helmertMatrix h)ᵀ =
      1 - ((h : ℝ)⁻¹) • (Matrix.of fun (_ _ : Fin h) ↦ (1 : ℝ)) := by
  suffices hle : ∀ i₁ i₂ : Fin h, (i₁ : ℕ) ≤ (i₂ : ℕ) →
      (helmertMatrix h * (helmertMatrix h)ᵀ) i₁ i₂ =
        (if i₁ = i₂ then 1 else 0) - (h : ℝ)⁻¹ by
    ext i₁ i₂
    rcases le_total (i₁ : ℕ) (i₂ : ℕ) with h12 | h21
    · simpa [Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply] using hle i₁ i₂ h12
    · have hsymm : (helmertMatrix h * (helmertMatrix h)ᵀ) i₁ i₂ =
          (helmertMatrix h * (helmertMatrix h)ᵀ) i₂ i₁ := by
        simp [Matrix.mul_apply, mul_comm]
      rw [hsymm, hle i₂ i₁ h21]
      simp [eq_comm, Matrix.sub_apply, Matrix.one_apply]
  intro i₁ i₂ h12
  rw [Matrix.mul_apply]
  have hsplit : ∑ r : Fin (h - 1),
      helmertMatrix h i₁ r * (helmertMatrix h)ᵀ r i₂ =
      ∑ r ∈ Finset.Ico 0 (h - 1),
        helmertEntry (i₁ : ℕ) r * helmertEntry (i₂ : ℕ) r := by
    rw [← Finset.range_eq_Ico, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    simp [Matrix.transpose_apply, helmertMatrix_apply, helmertEntry]
  rw [hsplit]
  by_cases hi₂ : (i₂ : ℕ) = 0
  · have hi₁ : (i₁ : ℕ) = 0 := by omega
    have heq : i₁ = i₂ := Fin.ext (by omega)
    subst heq
    simp only [↓reduceIte]
    have hterm : ∑ r ∈ Finset.Ico 0 (h - 1),
        helmertEntry (i₁ : ℕ) r * helmertEntry (i₁ : ℕ) r =
        ∑ r ∈ Finset.Ico 0 (h - 1),
          (1 : ℝ) / (((r : ℝ) + 1) * ((r : ℝ) + 2)) := by
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      have h0 : (i₁ : ℕ) ≤ r := by omega
      let s : ℝ := Real.sqrt (((r : ℝ) + 1) * ((r : ℝ) + 2))
      have hs_pos : 0 < ((r : ℝ) + 1) * ((r : ℝ) + 2) := by positivity
      have hs_sq : s ^ 2 = ((r : ℝ) + 1) * ((r : ℝ) + 2) := Real.sq_sqrt hs_pos.le
      simp only [helmertEntry, h0, ↓reduceIte]
      calc
        1 / s * (1 / s) = 1 / s ^ 2 := by ring
        _ = 1 / (((r : ℝ) + 1) * ((r : ℝ) + 2)) := by rw [hs_sq]
    rw [hterm, helmert_inv_sum 0 (h - 1) (Nat.zero_le _)]
    have hh1 : ((h - 1 : ℕ) : ℝ) + 1 = (h : ℝ) := by
      rw [Nat.cast_sub hh, Nat.cast_one]
      ring
    rw [hh1]
    simp [one_div]
  · have hi₂_pos : 1 ≤ (i₂ : ℕ) := by omega
    have hi₂_le : (i₂ : ℕ) ≤ h - 1 := by omega
    let r₀ : ℕ := (i₂ : ℕ) - 1
    have hr₀_lt : r₀ < h - 1 := by omega
    have hIco_ins : Finset.Ico r₀ (h - 1) = insert r₀ (Finset.Ico (r₀ + 1) (h - 1)) := by
      ext x
      simp only [Finset.mem_Ico, Finset.mem_insert]
      omega
    rw [← Finset.sum_Ico_consecutive _ (Nat.zero_le r₀) (Nat.le_of_lt hr₀_lt),
      hIco_ins, Finset.sum_insert (by simp)]
    have hlow : ∑ r ∈ Finset.Ico 0 r₀,
        helmertEntry (i₁ : ℕ) r * helmertEntry (i₂ : ℕ) r = 0 := by
      refine Finset.sum_eq_zero fun r hr ↦ ?_
      have hrlt : r < r₀ := (Finset.mem_Ico.mp hr).2
      have hnot1 : ¬ (i₂ : ℕ) ≤ r := by omega
      have hnot2 : ¬ (i₂ : ℕ) = r + 1 := by omega
      simp [helmertEntry, hnot1, hnot2]
    have hhigh : ∑ r ∈ Finset.Ico (r₀ + 1) (h - 1),
        helmertEntry (i₁ : ℕ) r * helmertEntry (i₂ : ℕ) r =
        ∑ r ∈ Finset.Ico (r₀ + 1) (h - 1),
          (1 : ℝ) / (((r : ℝ) + 1) * ((r : ℝ) + 2)) := by
      refine Finset.sum_congr rfl fun r hr ↦ ?_
      have hrge : r₀ + 1 ≤ r := (Finset.mem_Ico.mp hr).1
      have hle2 : (i₂ : ℕ) ≤ r := by omega
      have hle1 : (i₁ : ℕ) ≤ r := by omega
      let s : ℝ := Real.sqrt (((r : ℝ) + 1) * ((r : ℝ) + 2))
      have hs_pos : 0 < ((r : ℝ) + 1) * ((r : ℝ) + 2) := by positivity
      have hs_sq : s ^ 2 = ((r : ℝ) + 1) * ((r : ℝ) + 2) := Real.sq_sqrt hs_pos.le
      simp only [helmertEntry, hle1, hle2, ↓reduceIte]
      calc
        1 / s * (1 / s) = 1 / s ^ 2 := by ring
        _ = 1 / (((r : ℝ) + 1) * ((r : ℝ) + 2)) := by rw [hs_sq]
    rw [hlow, zero_add, hhigh, helmert_inv_sum (r₀ + 1) (h - 1) (by omega)]
    have hh1 : ((h - 1 : ℕ) : ℝ) + 1 = (h : ℝ) := by
      rw [Nat.cast_sub hh, Nat.cast_one]
      ring
    have hr₀_eq : (r₀ : ℝ) + 1 = ((i₂ : ℕ) : ℝ) := by
      simp only [r₀]
      rw [Nat.cast_sub hi₂_pos, Nat.cast_one]
      ring
    push_cast
    rw [hh1, hr₀_eq]
    let s₀ : ℝ := Real.sqrt (((r₀ : ℝ) + 1) * ((r₀ : ℝ) + 2))
    have hs₀_pos : 0 < ((r₀ : ℝ) + 1) * ((r₀ : ℝ) + 2) := by positivity
    have hs₀_sq : s₀ ^ 2 = ((r₀ : ℝ) + 1) * ((r₀ : ℝ) + 2) := Real.sq_sqrt hs₀_pos.le
    have hnot2 : ¬ (i₂ : ℕ) ≤ r₀ := by omega
    have heq2 : (i₂ : ℕ) = r₀ + 1 := by omega
    by_cases heq : i₁ = i₂
    · subst heq
      simp only [↓reduceIte]
      have hmid : helmertEntry (i₁ : ℕ) r₀ * helmertEntry (i₁ : ℕ) r₀ =
          ((i₁ : ℕ) : ℝ) / (((i₁ : ℕ) : ℝ) + 1) := by
        simp only [helmertEntry, heq2, ↓reduceIte]
        have hnot_le : ¬ r₀ + 1 ≤ r₀ := by omega
        simp only [hnot_le, ↓reduceIte, neg_mul_neg]
        rw [div_mul_div_comm, Real.mul_self_sqrt hs₀_pos.le, ← sq]
        have hne : ((r₀ : ℝ) + 1) ≠ 0 := by positivity
        have h1 : ((r₀ : ℝ) + 1) ^ 2 / (((r₀ : ℝ) + 1) * ((r₀ : ℝ) + 2)) =
            ((r₀ : ℝ) + 1) / ((r₀ : ℝ) + 2) := by
          field_simp
        push_cast
        rw [h1, show (r₀ : ℝ) + 2 = ((r₀ : ℝ) + 1) + 1 by ring, hr₀_eq]
      rw [hmid]
      have hi₁_ne : (((i₁ : ℕ) : ℝ) + 1) ≠ 0 := by positivity
      calc
        ((i₁ : ℕ) : ℝ) / (((i₁ : ℕ) : ℝ) + 1) + (1 / (((i₁ : ℕ) : ℝ) + 1) - 1 / (h : ℝ))
            = (((i₁ : ℕ) : ℝ) + 1) / (((i₁ : ℕ) : ℝ) + 1) - (h : ℝ)⁻¹ := by
              rw [one_div]; ring
        _ = 1 - (h : ℝ)⁻¹ := by rw [div_self hi₁_ne]
    · simp only [heq, ↓reduceIte]
      have hlt12 : (i₁ : ℕ) < (i₂ : ℕ) := lt_of_le_of_ne h12 (fun h_eq ↦ heq (Fin.ext h_eq))
      have hle1 : (i₁ : ℕ) ≤ r₀ := by omega
      have hmid : helmertEntry (i₁ : ℕ) r₀ * helmertEntry (i₂ : ℕ) r₀ =
          -(1 / (((i₂ : ℕ) : ℝ) + 1)) := by
        simp only [helmertEntry, hle1, heq2, ↓reduceIte]
        have hnot_le : ¬ r₀ + 1 ≤ r₀ := by omega
        simp only [hnot_le, ↓reduceIte, mul_neg]
        congr 1
        rw [div_mul_div_comm, one_mul, Real.mul_self_sqrt hs₀_pos.le]
        have hne : ((r₀ : ℝ) + 1) ≠ 0 := by positivity
        have h1 : ((r₀ : ℝ) + 1) / (((r₀ : ℝ) + 1) * ((r₀ : ℝ) + 2)) =
            1 / ((r₀ : ℝ) + 2) := by
          field_simp
        push_cast
        rw [h1, show (r₀ : ℝ) + 2 = ((r₀ : ℝ) + 1) + 1 by ring, hr₀_eq]
      rw [hmid, one_div]
      ring

/-- The canonical orthonormal kernel basis `Q = V_h ⊗ I_m ∈ ℝ^{mh × m(h-1)}` for `ker(R)`. -/
@[expose] noncomputable def canonicalChargeBalanceBasis (h : ℕ) (m : Type*) [DecidableEq m] :
    Matrix (Fin h × m) (Fin (h - 1) × m) ℝ :=
  helmertMatrix h ⊗ₖ (1 : Matrix m m ℝ)

/-- Defining equation for `canonicalChargeBalanceBasis`. -/
theorem canonicalChargeBalanceBasis_def (h : ℕ) (m : Type*) [DecidableEq m] :
    canonicalChargeBalanceBasis h m = helmertMatrix h ⊗ₖ (1 : Matrix m m ℝ) := rfl

/-- Entrywise evaluation of `canonicalChargeBalanceBasis`. -/
@[simp]
lemma canonicalChargeBalanceBasis_apply (h : ℕ) (m : Type*) [DecidableEq m]
    (p : Fin h × m) (q : Fin (h - 1) × m) :
    canonicalChargeBalanceBasis h m p q =
      helmertMatrix h p.1 q.1 * (if p.2 = q.2 then 1 else 0) := by
  simp [canonicalChargeBalanceBasis_def, Matrix.kroneckerMap_apply, Matrix.one_apply]

/-- For every `1 ≤ h`, `canonicalChargeBalanceBasis h m` is an orthonormal kernel basis of
`chargeBalanceMatrix h m`. -/
theorem isChargeBalancedKernelBasis_canonicalChargeBalanceBasis {h : ℕ} (hh : 1 ≤ h)
    (m : Type*) [Fintype m] [DecidableEq m] :
    IsChargeBalancedKernelBasis (canonicalChargeBalanceBasis h m) := by
  have hRQ : chargeBalanceMatrix h m * canonicalChargeBalanceBasis h m = 0 := by
    rw [chargeBalanceMatrix_def, canonicalChargeBalanceBasis_def, ← Matrix.mul_kronecker_mul,
      Matrix.mul_one]
    have h1V : (Matrix.of fun (_ : Fin 1) (_ : Fin h) ↦ (1 : ℝ)) * helmertMatrix h = 0 := by
      ext r c
      fin_cases r
      simpa [Matrix.mul_apply] using helmert_col_sum c
    rw [h1V, Matrix.zero_kronecker]
  have hQtQ : (canonicalChargeBalanceBasis h m)ᵀ * canonicalChargeBalanceBasis h m = 1 := by
    rw [canonicalChargeBalanceBasis_def, ← Matrix.kroneckerMap_transpose,
      ← Matrix.mul_kronecker_mul, helmert_transpose_mul_self, Matrix.transpose_one,
      Matrix.mul_one, Matrix.one_kronecker_one]
  have hQQt : canonicalChargeBalanceBasis h m * (canonicalChargeBalanceBasis h m)ᵀ =
      1 - ((h : ℝ)⁻¹) • ((chargeBalanceMatrix h m)ᵀ * chargeBalanceMatrix h m) := by
    have hmul : canonicalChargeBalanceBasis h m * (canonicalChargeBalanceBasis h m)ᵀ =
        (helmertMatrix h * (helmertMatrix h)ᵀ) ⊗ₖ (1 : Matrix m m ℝ) := by
      rw [canonicalChargeBalanceBasis_def, ← Matrix.kroneckerMap_transpose,
        ← Matrix.mul_kronecker_mul, Matrix.transpose_one, Matrix.mul_one]
    rw [hmul, helmert_mul_transpose_eq hh]
    ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
    simp [chargeBalanceMatrix_def, Matrix.kroneckerMap_apply, Matrix.sub_apply,
      Matrix.smul_apply, Matrix.one_apply, Matrix.mul_apply, Fintype.sum_prod_type]
    by_cases hj : j₁ = j₂
    · subst hj
      simp
    · simp [hj, Ne.symm hj]
  have hle : LinearMap.range (canonicalChargeBalanceBasis h m).mulVecLin ≤
      LinearMap.ker (chargeBalanceMatrix h m).mulVecLin := by
    rintro _ ⟨w, rfl⟩
    rw [LinearMap.mem_ker]
    change chargeBalanceMatrix h m *ᵥ ((canonicalChargeBalanceBasis h m) *ᵥ w) = 0
    rw [Matrix.mulVec_mulVec, hRQ, Matrix.zero_mulVec]
  refine ⟨hRQ, hQtQ, le_antisymm hle fun x hx ↦ ?_⟩
  rw [LinearMap.mem_ker] at hx
  change chargeBalanceMatrix h m *ᵥ x = 0 at hx
  refine ⟨(canonicalChargeBalanceBasis h m)ᵀ *ᵥ x, ?_⟩
  change (canonicalChargeBalanceBasis h m) *ᵥ ((canonicalChargeBalanceBasis h m)ᵀ *ᵥ x) = x
  rw [Matrix.mulVec_mulVec, hQQt, Matrix.sub_mulVec, Matrix.one_mulVec,
    Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, hx, Matrix.mulVec_zero, smul_zero, sub_zero]

private lemma card_eq_finrank_ker_chargeBalanceMatrix {h : ℕ} {m k : Type*} [Fintype m]
    [DecidableEq m] [Fintype k] [DecidableEq k] {Q : Matrix (Fin h × m) k ℝ}
    (hQ : IsChargeBalancedKernelBasis Q) :
    Fintype.card k = Module.finrank ℝ (LinearMap.ker (chargeBalanceMatrix h m).mulVecLin) := by
  have hinj : Function.Injective Q.mulVecLin := by
    intro w₁ w₂ hw
    have hmul : Qᵀ *ᵥ (Q *ᵥ w₁) = Qᵀ *ᵥ (Q *ᵥ w₂) := congrArg (Qᵀ *ᵥ ·) hw
    simpa [Matrix.mulVec_mulVec, hQ.2.1, Matrix.one_mulVec] using hmul
  have hker : LinearMap.ker Q.mulVecLin = ⊥ := LinearMap.ker_eq_bot.mpr hinj
  have hrk := LinearMap.finrank_range_add_finrank_ker Q.mulVecLin
  rw [hker, finrank_bot, add_zero, hQ.2.2, Module.finrank_pi] at hrk
  exact hrk.symm

/-- Every orthonormal kernel basis `Q : Matrix (Fin h × m) k ℝ` for `1 ≤ h` has column index
cardinality `Fintype.card k = Fintype.card m * (h - 1)`. -/
theorem IsChargeBalancedKernelBasis.card_eq {h : ℕ} (hh : 1 ≤ h)
    {m k : Type*} [Fintype m] [DecidableEq m] [Fintype k] [DecidableEq k]
    {Q : Matrix (Fin h × m) k ℝ} (hQ : IsChargeBalancedKernelBasis Q) :
    Fintype.card k = Fintype.card m * (h - 1) := by
  have h1 := card_eq_finrank_ker_chargeBalanceMatrix hQ
  have h2 := card_eq_finrank_ker_chargeBalanceMatrix
    (isChargeBalancedKernelBasis_canonicalChargeBalanceBasis hh m)
  rw [h1, ← h2, Fintype.card_prod, Fintype.card_fin, Nat.mul_comm]

end KernelBasisAndHelmert

section LiftedSystems

/-- The single-block controllability matrix `S = [A^{h-1} B, A^{h-2} B, ..., B] ∈ ℝ^{n × mh}`. -/
@[expose] def blockControllabilityMatrix {n m : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (h : ℕ) : Matrix n (Fin h × m) ℝ :=
  Matrix.of fun (i : n) (p : Fin h × m) ↦ (A ^ (h - 1 - (p.1 : ℕ)) * B) i p.2

/-- Defining equation for `blockControllabilityMatrix`. -/
theorem blockControllabilityMatrix_def {n m : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (h : ℕ) :
    blockControllabilityMatrix A B h =
      Matrix.of fun (i : n) (p : Fin h × m) ↦ (A ^ (h - 1 - (p.1 : ℕ)) * B) i p.2 := rfl

/-- Entrywise evaluation of `blockControllabilityMatrix`. -/
@[simp]
lemma blockControllabilityMatrix_apply {n m : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (h : ℕ) (i : n) (p : Fin h × m) :
    blockControllabilityMatrix A B h i p = (A ^ (h - 1 - (p.1 : ℕ)) * B) i p.2 := rfl

/-- Action of `blockControllabilityMatrix A B h` on a block vector `U : Fin h × m → ℝ`. -/
theorem blockControllabilityMatrix_mulVec {n m : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] (A : Matrix n n ℝ) (B : Matrix n m ℝ) (h : ℕ) (U : Fin h × m → ℝ) :
    blockControllabilityMatrix A B h *ᵥ U =
      ∑ i : Fin h, (A ^ (h - 1 - (i : ℕ)) * B) *ᵥ fun j ↦ U (i, j) := by
  ext r
  simp only [Matrix.mulVec, dotProduct, blockControllabilityMatrix_apply, Fintype.sum_prod_type,
    Finset.sum_apply]

/-- Block-to-block state transition `x_{(p+1)h} = A^h x_{ph} + S U_p`. -/
theorem controlTrajectory_block_step {n m : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] (A : Matrix n n ℝ) (B : Matrix n m ℝ) (x₀ : n → ℝ)
    (u : ℕ → m → ℝ) (h p : ℕ) :
    Matrix.controlTrajectory A B x₀ u ((p + 1) * h) =
      (A ^ h) *ᵥ Matrix.controlTrajectory A B x₀ u (p * h) +
        blockControllabilityMatrix A B h *ᵥ blockVec u h p := by
  have heq : (p + 1) * h = p * h + h := by ring
  rw [heq, Matrix.controlTrajectory_add_time, Matrix.controlTrajectory_eq_pow_add_sum,
    blockControllabilityMatrix_mulVec, ← Fin.sum_univ_eq_sum_range]
  rfl

/-- Multi-block state evolution: when `blockVec u h p = Q *ᵥ w p` for all `p < b`, the state
`x_{bh}` coincides with the `b`-step trajectory of the lifted system `(A^h, S Q)`. -/
theorem controlTrajectory_block_lifted {n m k : Type*} {h : ℕ} [Fintype n] [DecidableEq n]
    [Fintype m] [Fintype k] (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (Q : Matrix (Fin h × m) k ℝ) (x₀ : n → ℝ) (u : ℕ → m → ℝ) (w : ℕ → k → ℝ) (b : ℕ)
    (hw : ∀ p < b, blockVec u h p = Q *ᵥ w p) :
    Matrix.controlTrajectory A B x₀ u (b * h) =
      Matrix.controlTrajectory (A ^ h) (blockControllabilityMatrix A B h * Q) x₀ w b := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [controlTrajectory_block_step, Matrix.controlTrajectory_succ,
      ih (fun p hp ↦ hw p (Nat.lt_succ_of_lt hp)), hw b (Nat.lt_succ_self b),
      Matrix.mulVec_mulVec]

/-- Reachability for the non-repetitive lifted system `y_{p+1} = A^h y_p + (S Q) w_p`. -/
@[expose] def IsLiftedNonRepetitiveReachable {n m k : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] [Fintype k]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (h : ℕ) (Q : Matrix (Fin h × m) k ℝ)
    (x₀ x_f : n → ℝ) : Prop :=
  ∃ (b : ℕ) (w : ℕ → k → ℝ),
    1 ≤ b ∧
    Matrix.controlTrajectory (A ^ h) (blockControllabilityMatrix A B h * Q) x₀ w b = x_f

/-- Defining equation for `IsLiftedNonRepetitiveReachable`. -/
theorem isLiftedNonRepetitiveReachable_def {n m k : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] [Fintype k]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (h : ℕ) (Q : Matrix (Fin h × m) k ℝ)
    (x₀ x_f : n → ℝ) :
    IsLiftedNonRepetitiveReachable A B h Q x₀ x_f =
      ∃ (b : ℕ) (w : ℕ → k → ℝ),
        1 ≤ b ∧
        Matrix.controlTrajectory (A ^ h) (blockControllabilityMatrix A B h * Q) x₀ w b = x_f := rfl

/-- Controllability for the non-repetitive lifted system `y_{p+1} = A^h y_p + (S Q) w_p`. -/
@[expose] def IsLiftedNonRepetitiveControllable {n m k : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] [Fintype k]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (h : ℕ) (Q : Matrix (Fin h × m) k ℝ) : Prop :=
  ∀ x₀ x_f : n → ℝ, IsLiftedNonRepetitiveReachable A B h Q x₀ x_f

/-- Defining equation for `IsLiftedNonRepetitiveControllable`. -/
theorem isLiftedNonRepetitiveControllable_def {n m k : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] [Fintype k]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (h : ℕ) (Q : Matrix (Fin h × m) k ℝ) :
    IsLiftedNonRepetitiveControllable A B h Q =
      ∀ x₀ x_f : n → ℝ, IsLiftedNonRepetitiveReachable A B h Q x₀ x_f := rfl

/-- Reachability of the lifted non-repetitive system implies reachability of `(A, B)` under
charge-balanced inputs (Lemma 1 / `Lemma 3.2`, `main.tex:168-170`, part 1). -/
theorem isChargeBalancedReachable_of_lifted {n m k : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] [DecidableEq m] [Fintype k] [DecidableEq k]
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} {h : ℕ} (hh : 2 ≤ h)
    {Q : Matrix (Fin h × m) k ℝ} (hQ : IsChargeBalancedKernelBasis Q)
    {x₀ x_f : n → ℝ} (hreach : IsLiftedNonRepetitiveReachable A B h Q x₀ x_f) :
    IsChargeBalancedReachable A B x₀ x_f := by
  obtain ⟨b, w, hb, htraj⟩ := hreach
  let u : ℕ → m → ℝ := ofBlockSeq fun p ↦ Q *ᵥ w p
  refine ⟨h, b, hh, hb, u, fun p _ ↦ ?_, ?_⟩
  · rw [blockVec_ofBlockSeq]
    exact hQ.mulVec_eq_zero (w p)
  · rw [controlTrajectory_block_lifted A B Q x₀ u w b (fun p _ ↦ blockVec_ofBlockSeq _ p)]
    exact htraj

/-- Controllability of the lifted non-repetitive system implies controllability of `(A, B)` under
charge-balanced inputs (Lemma 1 / `Lemma 3.2`, `main.tex:168-170`, part 2). -/
theorem isChargeBalancedControllable_of_lifted {n m k : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] [DecidableEq m] [Fintype k] [DecidableEq k]
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} {h : ℕ} (hh : 2 ≤ h)
    {Q : Matrix (Fin h × m) k ℝ} (hQ : IsChargeBalancedKernelBasis Q)
    (hctrl : IsLiftedNonRepetitiveControllable A B h Q) :
    IsChargeBalancedControllable A B :=
  fun x₀ x_f ↦ isChargeBalancedReachable_of_lifted hh hQ (hctrl x₀ x_f)

/-- Controllability of the lifted non-repetitive system `(A^h, S Q)` with positive block horizon
is equivalent to Kalman controllability `Matrix.IsControllable (A ^ h) (S Q)`. -/
theorem isLiftedNonRepetitiveControllable_iff_isControllable {n m k : Type*} [Fintype n]
    [DecidableEq n] [Fintype m] [Fintype k] (A : Matrix n n ℝ) (B : Matrix n m ℝ) (h : ℕ)
    (Q : Matrix (Fin h × m) k ℝ) :
    IsLiftedNonRepetitiveControllable A B h Q ↔
      Matrix.IsControllable (A ^ h) (blockControllabilityMatrix A B h * Q) := by
  constructor
  · intro hctrl
    refine Matrix.isControllable_iff_forall_exists_control.mpr fun x₀ x_f ↦ ?_
    obtain ⟨b, w, _, htraj⟩ := hctrl x₀ x_f
    exact ⟨b, w, htraj⟩
  · intro hctrl x₀ x_f
    obtain ⟨b, w, htraj⟩ := Matrix.isControllable_iff_forall_exists_control.mp hctrl x₀ x_f
    by_cases hb : b = 0
    · subst hb
      simp only [Matrix.controlTrajectory_zero] at htraj
      subst htraj
      obtain ⟨b', w', htraj'⟩ :=
        Matrix.isControllable_iff_forall_exists_control.mp hctrl ((A ^ h) *ᵥ x₀) x₀
      refine ⟨1 + b', fun p ↦ if p = 0 then 0 else w' (p - 1), by omega, ?_⟩
      rw [Matrix.controlTrajectory_add_time]
      have hstep1 : Matrix.controlTrajectory (A ^ h) (blockControllabilityMatrix A B h * Q)
          x₀ (fun p ↦ if p = 0 then 0 else w' (p - 1)) 1 = (A ^ h) *ᵥ x₀ := by
        simp [Matrix.controlTrajectory_succ]
      rw [hstep1]
      have hshift : Matrix.controlTrajectory (A ^ h) (blockControllabilityMatrix A B h * Q)
          ((A ^ h) *ᵥ x₀) (fun j ↦ if 1 + j = 0 then 0 else w' (1 + j - 1)) b' =
          Matrix.controlTrajectory (A ^ h) (blockControllabilityMatrix A B h * Q)
          ((A ^ h) *ᵥ x₀) w' b' :=
        Matrix.controlTrajectory_congr fun j _ ↦ by simp
      rw [hshift, htraj']
    · exact ⟨b, w, Nat.one_le_iff_ne_zero.mpr hb, htraj⟩

/-- Kalman controllability of `(A^h, S Q)` for some `h ≥ 2` and orthonormal kernel basis `Q`
implies controllability of `(A, B)` under charge-balanced inputs. -/
theorem isChargeBalancedControllable_of_lifted_isControllable {n m k : Type*}
    [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] [Fintype k] [DecidableEq k]
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} {h : ℕ} (hh : 2 ≤ h)
    {Q : Matrix (Fin h × m) k ℝ} (hQ : IsChargeBalancedKernelBasis Q)
    (hctrl : Matrix.IsControllable (A ^ h) (blockControllabilityMatrix A B h * Q)) :
    IsChargeBalancedControllable A B :=
  isChargeBalancedControllable_of_lifted hh hQ
    ((isLiftedNonRepetitiveControllable_iff_isControllable A B h Q).mpr hctrl)

end LiftedSystems

end

end Papers.arxiv_2512_07506
