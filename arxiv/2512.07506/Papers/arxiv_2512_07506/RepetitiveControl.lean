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

public import Papers.arxiv_2512_07506.Defs
public import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse
public import PaperLib.Optimization.Control.Controllability.Gramian
public import PaperLib.Optimization.Control.Controllability.Steering
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Ring

/-!
# Repetitive Charge-Balanced Control: Reachability, Minimum Energy, and Controllability

This module formalizes Section 4 (*Repetitive blocks*) of
*Control of Discrete-Time Linear Systems with Charge-Balanced Inputs* (`arXiv:2512.07506v1`).

## Main declarations

- `repetitiveTransferSum`: the cumulative block transfer matrix `H_b = ∑_{i=0}^{b-1} (A^h)^i`.
- `controlTrajectory_repetitive_block` / `controlEnergy_repetitive_block`: state evolution and
  control energy under identical charge-balanced input blocks `U_p = Q w`.
- `IsLiftedRepetitiveReachable` / `IsLiftedRepetitiveControllable` and
  `isChargeBalancedReachable_of_lifted_repetitive` /
  `isChargeBalancedControllable_of_lifted_repetitive`: lifted repetitive reachability and
  controllability and their bridge to charge-balanced inputs.
- `repetitiveMinEnergyCoord`, `repetitive_reachability_and_min_energy`, and
  `repetitive_min_energy_of_controlTrajectory` (Lemma 4):
  closed-form pseudoinverse coordinate law `w^*` and proof that `w^*` is the unique minimizer of
  `b ‖w‖₂²` and of the `(b * h)`-step control energy.
- `isUnit_repetitiveTransferSum_iff` (Lemma 6) and `rank_repetitiveTransferSum_mul_eq` (Lemma
  5): invertibility of `H_b` and rank preservation `rank(H_b S Q) = rank(S Q)`
  via eigenvalues of `A`.
- `card_le_mul_sub_one_of_rank_eq_card`: necessary dimension condition `n ≤ m (h - 1)` for
  `rank(S Q₀) = n` (`main.tex:479`).
- `repetitive_full_rank_and_controllable_two_of_basis` and
  `repetitive_full_rank_and_controllable_two` (Theorem 2): full-rank and
  charge-balanced controllability criteria for block length `h = 2` (for any orthonormal kernel
  basis `Q` and for `canonicalChargeBalanceBasis 2 m`).

## Source correspondence

- `main.tex` (`arXiv:2512.07506v1`), Section 4:
  - Lifted repetitive system `\eqref{lifted_repetitive}`, Definition 3 (`main.tex:406-408`), and
    bridge lemmas (`main.tex:410`).
  - Transfer sum `H_b` (`main.tex:417`), minimum-energy problem `\eqref{min_control_lifted2}`, and
    Lemma 4 (`\label{reachability_repetitive}`, `main.tex:426-431`).
  - Lemma 5 (`\label{full_H_p}`, `main.tex:442-447`), Lemma 6 (`main.tex:451-456`), necessary
    dimension condition (`main.tex:479`), and Theorem 2 (`\label{contro_rep}`,
    `main.tex:481-501`).
-/

namespace Papers.arxiv_2512_07506

open Matrix Polynomial

public section

section TransferSumAndEvolution

/-- The cumulative block transfer matrix `H_b = ∑_{i=0}^{b-1} (A^h)^i` for `b` repetitive
charge-balanced blocks of length `h`. -/
@[expose] def repetitiveTransferSum {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (h b : ℕ) : Matrix n n ℝ :=
  ∑ i ∈ Finset.range b, (A ^ h) ^ i

/-- Defining equation for `repetitiveTransferSum`. -/
theorem repetitiveTransferSum_def {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (h b : ℕ) :
    repetitiveTransferSum A h b = ∑ i ∈ Finset.range b, (A ^ h) ^ i := rfl

/-- Zero-block transfer sum vanishes. -/
@[simp]
lemma repetitiveTransferSum_zero {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (h : ℕ) :
    repetitiveTransferSum A h 0 = 0 := by
  simp [repetitiveTransferSum_def]

/-- Single-block transfer sum is the identity matrix. -/
@[simp]
lemma repetitiveTransferSum_one {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (h : ℕ) :
    repetitiveTransferSum A h 1 = 1 := by
  simp [repetitiveTransferSum_def]

/-- Recurrence relation for `repetitiveTransferSum`. -/
theorem repetitiveTransferSum_succ {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (h b : ℕ) :
    repetitiveTransferSum A h (b + 1) = repetitiveTransferSum A h b + (A ^ h) ^ b := by
  simp [repetitiveTransferSum_def, Finset.sum_range_succ]

/-- Telescoping identity `(1 - A^h) H_b = 1 - (A^h)^b`. -/
theorem one_sub_pow_mul_repetitiveTransferSum {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (h b : ℕ) :
    (1 - A ^ h) * repetitiveTransferSum A h b = 1 - (A ^ h) ^ b := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [repetitiveTransferSum_succ, mul_add, ih, sub_mul, one_mul, ← pow_succ']
    abel

/-- Right-handed telescoping identity `H_b (1 - A^h) = 1 - (A^h)^b`. -/
theorem repetitiveTransferSum_mul_one_sub {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (h b : ℕ) :
    repetitiveTransferSum A h b * (1 - A ^ h) = 1 - (A ^ h) ^ b := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [repetitiveTransferSum_succ, add_mul, ih, mul_sub, mul_one, ← pow_succ]
    abel

private lemma mul_sum_pow_add_one {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n ℝ) (b : ℕ) :
    M * (∑ i ∈ Finset.range b, M ^ i) + 1 = ∑ i ∈ Finset.range (b + 1), M ^ i := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [Finset.sum_range_succ _ b, mul_add, add_assoc, add_comm (M * M ^ b) 1, ← add_assoc, ih,
      Finset.sum_range_succ _ (b + 1), ← pow_succ']

private lemma controlTrajectory_const_input {n k : Type*} [Fintype n] [DecidableEq n]
    [Fintype k] (M₁ : Matrix n n ℝ) (M₂ : Matrix n k ℝ) (x₀ : n → ℝ) (w : k → ℝ) (b : ℕ) :
    Matrix.controlTrajectory M₁ M₂ x₀ (fun _ ↦ w) b =
      (M₁ ^ b) *ᵥ x₀ + ((∑ i ∈ Finset.range b, M₁ ^ i) * M₂) *ᵥ w := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [Matrix.controlTrajectory_succ, ih, Matrix.mulVec_add, Matrix.mulVec_mulVec,
      ← pow_succ', add_assoc, ← mul_sum_pow_add_one, Matrix.add_mul, Matrix.mul_assoc,
      Matrix.one_mul, Matrix.add_mulVec, Matrix.mulVec_mulVec]

/-- State evolution at time `b * h` under constant charge-balanced block coordinate `w`:
`x_{bh} = (A^h)^b x₀ + (H_b S Q) w`. -/
theorem controlTrajectory_repetitive_block {n m k : Type*} {h : ℕ} [Fintype n] [DecidableEq n]
    [Fintype m] [Fintype k] (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (Q : Matrix (Fin h × m) k ℝ) (x₀ : n → ℝ) (w : k → ℝ) (b : ℕ) :
    Matrix.controlTrajectory A B x₀ (ofBlockSeq fun _ ↦ Q *ᵥ w) (b * h) =
      ((A ^ h) ^ b) *ᵥ x₀ +
        (repetitiveTransferSum A h b * (blockControllabilityMatrix A B h * Q)) *ᵥ w := by
  rw [controlTrajectory_block_lifted A B Q x₀ _ (fun _ ↦ w) b
    (fun p _ ↦ blockVec_ofBlockSeq _ p)]
  exact controlTrajectory_const_input (A ^ h) (blockControllabilityMatrix A B h * Q) x₀ w b

/-- Total control energy over `b * h` steps under constant charge-balanced block coordinate `w`
with `Qᵀ Q = 1` equals `b * (w ⬝ᵥ w)`. -/
theorem controlEnergy_repetitive_block {m k : Type*} {h : ℕ} [Fintype m] [DecidableEq m]
    [Fintype k] [DecidableEq k] {Q : Matrix (Fin h × m) k ℝ}
    (hQ : IsChargeBalancedKernelBasis Q) (w : k → ℝ) (b : ℕ) :
    Matrix.controlEnergy (b * h) (ofBlockSeq fun _ ↦ Q *ᵥ w) = (b : ℝ) * (w ⬝ᵥ w) := by
  induction b with
  | zero => simp
  | succ b ih =>
    have hmul : (b + 1) * h = b * h + h := by ring
    rw [hmul, Matrix.controlEnergy_def, Finset.sum_range_add, ← Matrix.controlEnergy_def, ih]
    have hblock :
        ∑ i ∈ Finset.range h,
            ofBlockSeq (fun _ ↦ Q *ᵥ w) (b * h + i) ⬝ᵥ
              ofBlockSeq (fun _ ↦ Q *ᵥ w) (b * h + i) =
          w ⬝ᵥ w := by
      rw [← Fin.sum_univ_eq_sum_range]
      have hsum :
          ∑ i : Fin h,
              ofBlockSeq (fun _ ↦ Q *ᵥ w) (b * h + (i : ℕ)) ⬝ᵥ
                ofBlockSeq (fun _ ↦ Q *ᵥ w) (b * h + (i : ℕ)) =
            (Q *ᵥ w) ⬝ᵥ (Q *ᵥ w) := by
        simp only [ofBlockSeq_block_index, dotProduct, Fintype.sum_prod_type]
      rw [hsum, hQ.dotProduct_mulVec]
    rw [hblock]
    push_cast
    ring

end TransferSumAndEvolution

section LiftedRepetitiveSystem

/-- Reachability for the lifted repetitive system `x_{(p+1)h} = A^h x_{ph} + (S Q) w` with a
single repeated block coordinate `w` over `b ≥ 1` blocks (Definition 3, `main.tex:406-408`). -/
@[expose] def IsLiftedRepetitiveReachable {n m k : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] [Fintype k]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (h : ℕ) (Q : Matrix (Fin h × m) k ℝ)
    (x₀ x_f : n → ℝ) : Prop :=
  ∃ (b : ℕ) (w : k → ℝ),
    1 ≤ b ∧
    Matrix.controlTrajectory (A ^ h) (blockControllabilityMatrix A B h * Q) x₀ (fun _ ↦ w) b = x_f

/-- Defining equation for `IsLiftedRepetitiveReachable`. -/
theorem isLiftedRepetitiveReachable_def {n m k : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] [Fintype k]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (h : ℕ) (Q : Matrix (Fin h × m) k ℝ)
    (x₀ x_f : n → ℝ) :
    IsLiftedRepetitiveReachable A B h Q x₀ x_f =
      ∃ (b : ℕ) (w : k → ℝ),
        1 ≤ b ∧
        Matrix.controlTrajectory (A ^ h) (blockControllabilityMatrix A B h * Q) x₀ (fun _ ↦ w) b =
          x_f := rfl

/-- Characterization of `IsLiftedRepetitiveReachable`. -/
@[simp]
lemma isLiftedRepetitiveReachable_iff {n m k : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] [Fintype k]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (h : ℕ) (Q : Matrix (Fin h × m) k ℝ)
    (x₀ x_f : n → ℝ) :
    IsLiftedRepetitiveReachable A B h Q x₀ x_f ↔
      ∃ (b : ℕ) (w : k → ℝ),
        1 ≤ b ∧
        Matrix.controlTrajectory (A ^ h) (blockControllabilityMatrix A B h * Q) x₀ (fun _ ↦ w) b =
          x_f := Iff.rfl

/-- Controllability for the lifted repetitive system `x_{(p+1)h} = A^h x_{ph} + (S Q) w`
(Definition 3, `main.tex:406-408`). -/
@[expose] def IsLiftedRepetitiveControllable {n m k : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] [Fintype k]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (h : ℕ) (Q : Matrix (Fin h × m) k ℝ) : Prop :=
  ∀ x₀ x_f : n → ℝ, IsLiftedRepetitiveReachable A B h Q x₀ x_f

/-- Defining equation for `IsLiftedRepetitiveControllable`. -/
theorem isLiftedRepetitiveControllable_def {n m k : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] [Fintype k]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (h : ℕ) (Q : Matrix (Fin h × m) k ℝ) :
    IsLiftedRepetitiveControllable A B h Q =
      ∀ x₀ x_f : n → ℝ, IsLiftedRepetitiveReachable A B h Q x₀ x_f := rfl

/-- Characterization of `IsLiftedRepetitiveControllable`. -/
@[simp]
lemma isLiftedRepetitiveControllable_iff {n m k : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] [Fintype k]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (h : ℕ) (Q : Matrix (Fin h × m) k ℝ) :
    IsLiftedRepetitiveControllable A B h Q ↔
      ∀ x₀ x_f : n → ℝ, IsLiftedRepetitiveReachable A B h Q x₀ x_f := Iff.rfl

/-- Reachability of the lifted repetitive system implies reachability of `(A, B)` under
charge-balanced inputs (`main.tex:410`). -/
theorem isChargeBalancedReachable_of_lifted_repetitive {n m k : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] [DecidableEq m] [Fintype k] [DecidableEq k]
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} {h : ℕ} (hh : 2 ≤ h)
    {Q : Matrix (Fin h × m) k ℝ} (hQ : IsChargeBalancedKernelBasis Q)
    {x₀ x_f : n → ℝ} (hreach : IsLiftedRepetitiveReachable A B h Q x₀ x_f) :
    IsChargeBalancedReachable A B x₀ x_f := by
  obtain ⟨b, w, hb, htraj⟩ := hreach
  refine isChargeBalancedReachable_of_lifted hh hQ ⟨b, fun _ ↦ w, hb, htraj⟩

/-- Controllability of the lifted repetitive system implies controllability of `(A, B)` under
charge-balanced inputs (`main.tex:410`). -/
theorem isChargeBalancedControllable_of_lifted_repetitive {n m k : Type*}
    [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] [Fintype k] [DecidableEq k]
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} {h : ℕ} (hh : 2 ≤ h)
    {Q : Matrix (Fin h × m) k ℝ} (hQ : IsChargeBalancedKernelBasis Q)
    (hctrl : IsLiftedRepetitiveControllable A B h Q) :
    IsChargeBalancedControllable A B :=
  fun x₀ x_f ↦ isChargeBalancedReachable_of_lifted_repetitive hh hQ (hctrl x₀ x_f)

end LiftedRepetitiveSystem

section RepetitiveMinEnergy

/-- The closed-form minimum-energy repetitive block coordinate
`w^* = (H_b S Q)ᵀ ((H_b S Q) (H_b S Q)ᵀ)† (x_f - (A^h)^b x₀)` from Lemma 4
(`\label{reachability_repetitive}`, `main.tex:429`). -/
@[expose] noncomputable def repetitiveMinEnergyCoord {n m k : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] [Fintype k]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (h : ℕ) (Q : Matrix (Fin h × m) k ℝ)
    (b : ℕ) (x₀ x_f : n → ℝ) : k → ℝ :=
  let M := repetitiveTransferSum A h b * (blockControllabilityMatrix A B h * Q)
  Mᵀ *ᵥ ((M * Mᵀ).pinv *ᵥ (x_f - ((A ^ h) ^ b) *ᵥ x₀))

/-- Defining equation for `repetitiveMinEnergyCoord`. -/
theorem repetitiveMinEnergyCoord_def {n m k : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] [Fintype k]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (h : ℕ) (Q : Matrix (Fin h × m) k ℝ)
    (b : ℕ) (x₀ x_f : n → ℝ) :
    repetitiveMinEnergyCoord A B h Q b x₀ x_f =
      let M := repetitiveTransferSum A h b * (blockControllabilityMatrix A B h * Q)
      Mᵀ *ᵥ ((M * Mᵀ).pinv *ᵥ (x_f - ((A ^ h) ^ b) *ᵥ x₀)) := rfl

private lemma real_dotProduct_self_nonneg {k : Type*} [Fintype k] (x : k → ℝ) :
    0 ≤ x ⬝ᵥ x :=
  Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (x i)

private lemma real_dotProduct_self_eq_zero {k : Type*} [Fintype k] {x : k → ℝ} :
    x ⬝ᵥ x = 0 ↔ x = 0 := by
  rw [dotProduct, Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ mul_self_nonneg (x i)]
  simp only [Finset.mem_univ, forall_true_left, mul_self_eq_zero, funext_iff, Pi.zero_apply]

private lemma eq_zero_of_mul_transpose_self_eq_zero {n k : Type*} [Fintype k]
    {X : Matrix n k ℝ} (hX : X * Xᵀ = 0) : X = 0 := by
  ext i j
  have hii : (X * Xᵀ) i i = 0 := by rw [hX, Matrix.zero_apply]
  rw [Matrix.mul_apply] at hii
  have hsum := (Finset.sum_eq_zero_iff_of_nonneg fun c _ ↦ by
    simpa [Matrix.transpose_apply] using mul_self_nonneg (X i c)).mp hii
  have hij := hsum j (Finset.mem_univ j)
  simp only [Matrix.transpose_apply] at hij
  exact mul_self_eq_zero.mp hij

private lemma mul_transpose_mul_pinv_mul_self {n k : Type*} [Fintype n]
    [Fintype k] (M : Matrix n k ℝ) :
    M * Mᵀ * (M * Mᵀ).pinv * M = M := by
  let P : Matrix n n ℝ := M * Mᵀ * (M * Mᵀ).pinv
  have hP1 : P * (M * Mᵀ) = M * Mᵀ := Matrix.mul_pinv_mul_self (M * Mᵀ)
  have hPt : Pᵀ = P := Matrix.isHermitian_mul_pinv (M * Mᵀ)
  suffices hdiff : (P * M - M) * (P * M - M)ᵀ = 0 by
    exact sub_eq_zero.mp (eq_zero_of_mul_transpose_self_eq_zero hdiff)
  calc
    (P * M - M) * (P * M - M)ᵀ
        = (P * M - M) * (Mᵀ * Pᵀ - Mᵀ) := by rw [Matrix.transpose_sub, Matrix.transpose_mul]
    _ = P * (M * Mᵀ) * Pᵀ - P * (M * Mᵀ) - (M * Mᵀ) * Pᵀ + M * Mᵀ := by
      rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub]
      simp only [Matrix.mul_assoc]
      abel
    _ = (M * Mᵀ) * P - (M * Mᵀ) - (M * Mᵀ) * P + M * Mᵀ := by rw [hP1, hPt]
    _ = 0 := by abel

/-- Whenever `x_f - (A^h)^b x₀ ∈ range(H_b S Q)`, the closed-form coordinate `w^*` steers the
repetitive system to `x_f`. -/
theorem repetitiveMinEnergyCoord_mulVec_eq {n m k : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] [Fintype k]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (h : ℕ) (Q : Matrix (Fin h × m) k ℝ)
    (b : ℕ) (x₀ x_f : n → ℝ)
    (hrange : x_f - ((A ^ h) ^ b) *ᵥ x₀ ∈
      LinearMap.range
        (repetitiveTransferSum A h b * (blockControllabilityMatrix A B h * Q)).mulVecLin) :
    (repetitiveTransferSum A h b * (blockControllabilityMatrix A B h * Q)) *ᵥ
      repetitiveMinEnergyCoord A B h Q b x₀ x_f =
      x_f - ((A ^ h) ^ b) *ᵥ x₀ := by
  classical
  obtain ⟨w₀, hw₀⟩ := hrange
  rw [Matrix.mulVecLin_apply] at hw₀
  let M : Matrix n k ℝ := repetitiveTransferSum A h b * (blockControllabilityMatrix A B h * Q)
  have hw₀' : M *ᵥ w₀ = x_f - ((A ^ h) ^ b) *ᵥ x₀ := hw₀
  change M *ᵥ (Mᵀ *ᵥ ((M * Mᵀ).pinv *ᵥ (x_f - ((A ^ h) ^ b) *ᵥ x₀))) = x_f - ((A ^ h) ^ b) *ᵥ x₀
  rw [← hw₀', Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
    mul_transpose_mul_pinv_mul_self]

/-- **Lemma 4 (`\label{reachability_repetitive}`, `main.tex:426-431`)**:
For `1 ≤ b`, if `x_f - (A^h)^b x₀ ∈ range(H_b S Q)`, then:
1. `x_f` is reachable from `x₀` in `b` repetitive blocks via `w^* = repetitiveMinEnergyCoord ...`,
   and under charge-balanced inputs when `2 ≤ h` and `IsChargeBalancedKernelBasis Q`;
2. `w^*` minimizes the repetitive energy `J = b * (w ⬝ᵥ w)` over all `w` steering `x₀` to `x_f`
   in `b` blocks; and
3. `w^*` is the **unique** minimizer: any feasible `w` achieves `b * (w ⬝ᵥ w) = b * (w^* ⬝ᵥ w^*)`
   if and only if `w = w^*`. -/
theorem repetitive_reachability_and_min_energy {n m k : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] [DecidableEq m] [Fintype k] [DecidableEq k]
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} {h : ℕ} (hh : 2 ≤ h)
    {Q : Matrix (Fin h × m) k ℝ} (hQ : IsChargeBalancedKernelBasis Q)
    {b : ℕ} (hb : 1 ≤ b) {x₀ x_f : n → ℝ}
    (hrange : x_f - ((A ^ h) ^ b) *ᵥ x₀ ∈
      LinearMap.range
        (repetitiveTransferSum A h b * (blockControllabilityMatrix A B h * Q)).mulVecLin) :
    let M := repetitiveTransferSum A h b * (blockControllabilityMatrix A B h * Q)
    let w_star := repetitiveMinEnergyCoord A B h Q b x₀ x_f
    IsLiftedRepetitiveReachable A B h Q x₀ x_f ∧
    IsChargeBalancedReachable A B x₀ x_f ∧
    Matrix.controlTrajectory A B x₀ (ofBlockSeq fun _ ↦ Q *ᵥ w_star) (b * h) = x_f ∧
    (∀ w : k → ℝ, ((A ^ h) ^ b) *ᵥ x₀ + M *ᵥ w = x_f →
      (b : ℝ) * (w_star ⬝ᵥ w_star) ≤ (b : ℝ) * (w ⬝ᵥ w) ∧
      ((b : ℝ) * (w ⬝ᵥ w) = (b : ℝ) * (w_star ⬝ᵥ w_star) ↔ w = w_star)) := by
  intro M w_star
  have hM_star : M *ᵥ w_star = x_f - ((A ^ h) ^ b) *ᵥ x₀ :=
    repetitiveMinEnergyCoord_mulVec_eq A B h Q b x₀ x_f hrange
  have htraj_lifted :
      Matrix.controlTrajectory (A ^ h) (blockControllabilityMatrix A B h * Q)
        x₀ (fun _ ↦ w_star) b = x_f := by
    rw [controlTrajectory_const_input, ← repetitiveTransferSum_def, hM_star, add_sub_cancel]
  have hreach_lifted : IsLiftedRepetitiveReachable A B h Q x₀ x_f := ⟨b, w_star, hb, htraj_lifted⟩
  have hreach_cb : IsChargeBalancedReachable A B x₀ x_f :=
    isChargeBalancedReachable_of_lifted_repetitive hh hQ hreach_lifted
  have htraj_orig :
      Matrix.controlTrajectory A B x₀ (ofBlockSeq fun _ ↦ Q *ᵥ w_star) (b * h) = x_f := by
    rw [controlTrajectory_repetitive_block, hM_star, add_sub_cancel]
  refine ⟨hreach_lifted, hreach_cb, htraj_orig, fun w hw ↦ ?_⟩
  have hMw : M *ᵥ (w - w_star) = 0 := by
    rw [Matrix.mulVec_sub, hM_star]
    have hw' : M *ᵥ w = x_f - ((A ^ h) ^ b) *ᵥ x₀ := eq_sub_of_add_eq' hw
    rw [hw', sub_self]
  let η : n → ℝ := (M * Mᵀ).pinv *ᵥ (x_f - ((A ^ h) ^ b) *ᵥ x₀)
  have hw_star_eq : w_star = Mᵀ *ᵥ η := by
    dsimp only [w_star, repetitiveMinEnergyCoord]
  have horth : (w - w_star) ⬝ᵥ w_star = 0 := by
    rw [hw_star_eq, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, ← hw_star_eq,
      hMw, zero_dotProduct]
  have hpyth : w ⬝ᵥ w = w_star ⬝ᵥ w_star + (w - w_star) ⬝ᵥ (w - w_star) := by
    have hdecomp : w = w_star + (w - w_star) := (add_sub_cancel w_star w).symm
    conv_lhs => rw [hdecomp]
    rw [add_dotProduct, dotProduct_add, dotProduct_add, horth,
      dotProduct_comm w_star (w - w_star), horth]
    ring
  have hb_pos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr (by omega)
  have hnonneg : 0 ≤ (w - w_star) ⬝ᵥ (w - w_star) := real_dotProduct_self_nonneg (w - w_star)
  refine ⟨?_, ?_⟩
  · rw [hpyth]
    nlinarith
  · constructor
    · intro heq
      have hdiff_zero : (w - w_star) ⬝ᵥ (w - w_star) = 0 := by
        rw [hpyth] at heq
        nlinarith
      exact sub_eq_zero.mp (real_dotProduct_self_eq_zero.mp hdiff_zero)
    · intro heq
      rw [heq]

/-- Trajectory-and-energy phrasing of Lemma 4 (`\label{reachability_repetitive}`,
`main.tex:426-431`): under `x_f - (A^h)^b x₀ ∈ range(H_b S Q)`,
`w^* = repetitiveMinEnergyCoord A B h Q b x₀ x_f` uniquely minimizes the repetitive `(b * h)`-step
control energy among all constant block coordinates `w` whose lifted trajectory reaches `x_f` in
`b` blocks. -/
theorem repetitive_min_energy_of_controlTrajectory {n m k : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] [DecidableEq m] [Fintype k] [DecidableEq k]
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} {h : ℕ} (hh : 2 ≤ h)
    {Q : Matrix (Fin h × m) k ℝ} (hQ : IsChargeBalancedKernelBasis Q)
    {b : ℕ} (hb : 1 ≤ b) {x₀ x_f : n → ℝ}
    (hrange : x_f - ((A ^ h) ^ b) *ᵥ x₀ ∈
      LinearMap.range
        (repetitiveTransferSum A h b * (blockControllabilityMatrix A B h * Q)).mulVecLin) :
    let w_star := repetitiveMinEnergyCoord A B h Q b x₀ x_f
    ∀ w : k → ℝ,
      Matrix.controlTrajectory (A ^ h) (blockControllabilityMatrix A B h * Q) x₀
        (fun _ ↦ w) b = x_f →
      Matrix.controlEnergy (b * h) (ofBlockSeq fun _ ↦ Q *ᵥ w_star) ≤
        Matrix.controlEnergy (b * h) (ofBlockSeq fun _ ↦ Q *ᵥ w) ∧
      (Matrix.controlEnergy (b * h) (ofBlockSeq fun _ ↦ Q *ᵥ w) =
        Matrix.controlEnergy (b * h) (ofBlockSeq fun _ ↦ Q *ᵥ w_star) ↔ w = w_star) := by
  intro w_star w hw
  have hmain := (repetitive_reachability_and_min_energy hh hQ hb hrange).2.2.2 w
  have hw' :
      ((A ^ h) ^ b) *ᵥ x₀ +
        (repetitiveTransferSum A h b * (blockControllabilityMatrix A B h * Q)) *ᵥ w = x_f := by
    rw [repetitiveTransferSum_def,
      ← controlTrajectory_const_input (A ^ h) (blockControllabilityMatrix A B h * Q) x₀ w b]
    exact hw
  rw [controlEnergy_repetitive_block hQ w_star b, controlEnergy_repetitive_block hQ w b]
  exact hmain hw'

end RepetitiveMinEnergy

section TransferSumInvertibility

private lemma isUnit_map_complex_iff {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n ℝ) :
    IsUnit (M.map (algebraMap ℝ ℂ)) ↔ IsUnit M := by
  have hdet : (M.map (algebraMap ℝ ℂ)).det = algebraMap ℝ ℂ M.det :=
    (RingHom.map_det (algebraMap ℝ ℂ) M).symm
  rw [Matrix.isUnit_iff_isUnit_det, Matrix.isUnit_iff_isUnit_det, hdet,
    isUnit_iff_ne_zero, isUnit_iff_ne_zero, ne_eq, map_eq_zero]

private lemma exists_eigenvector_of_charpoly_isRoot {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n ℂ) {lam : ℂ} (hlam : M.charpoly.IsRoot lam) :
    ∃ v : n → ℂ, v ≠ 0 ∧ M *ᵥ v = lam • v := by
  have hdet : (scalar n lam - M).det = 0 := by
    rwa [Polynomial.IsRoot, Matrix.eval_charpoly] at hlam
  have hnotunit : ¬ IsUnit (scalar n lam - M) := by
    rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
    exact not_not.mpr hdet
  have hnotinj : ¬ Function.Injective (scalar n lam - M).mulVecLin := by
    intro hinj
    exact hnotunit ((Matrix.mulVec_injective_iff_isUnit).mp hinj)
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff] at hnotinj
  push Not at hnotinj
  obtain ⟨v, hv_ker, hv_ne⟩ := hnotinj
  refine ⟨v, hv_ne, ?_⟩
  rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.sub_mulVec,
    Matrix.scalar_apply] at hv_ker
  have hdiag : diagonal (fun _ : n ↦ lam) *ᵥ v = lam • v := by
    ext i
    simp [Matrix.mulVec_diagonal]
  rw [hdiag] at hv_ker
  exact (sub_eq_zero.mp hv_ker).symm

private lemma aeval_mulVec_of_eigenvector {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n ℂ) {lam : ℂ} {v : n → ℂ} (hv : M *ᵥ v = lam • v) (p : ℂ[X]) :
    (Polynomial.aeval M p) *ᵥ v = (p.eval lam) • v := by
  induction p using Polynomial.induction_on' with
  | add p q ihp ihq =>
    simp only [map_add, Matrix.add_mulVec, Polynomial.eval_add, add_smul, ihp, ihq]
  | monomial k c =>
    have hpow : ∀ m : ℕ, (M ^ m) *ᵥ v = (lam ^ m) • v := by
      intro m
      induction m with
      | zero => simp
      | succ m ihm =>
        rw [pow_succ', ← Matrix.mulVec_mulVec, ihm, Matrix.mulVec_smul, hv, smul_smul, ← pow_succ]
    rw [Polynomial.aeval_monomial, Polynomial.eval_monomial, Matrix.algebraMap_eq_diagonal,
      ← Matrix.mulVec_mulVec, hpow k]
    ext i
    simp [Matrix.mulVec_diagonal]
    ring

private lemma eval_finset_sum_poly {ι : Type*} (s : Finset ι) (f : ι → ℂ[X]) (z : ℂ) :
    (∑ i ∈ s, f i).eval z = ∑ i ∈ s, (f i).eval z := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

private lemma geom_poly_eval_eq_zero_iff {b : ℕ} (hb : 1 ≤ b) (z : ℂ) :
    (∑ i ∈ Finset.range b, Polynomial.X ^ i).eval z = 0 ↔ z ^ b = 1 ∧ z ≠ 1 := by
  let f : ℂ[X] := ∑ i ∈ Finset.range b, Polynomial.X ^ i
  have htel : (1 - z) * f.eval z = 1 - z ^ b := by
    dsimp only [f]
    rw [eval_finset_sum_poly]
    simp only [Polynomial.eval_pow, Polynomial.eval_X]
    induction b with
    | zero => omega
    | succ b ih =>
      rcases Nat.eq_zero_or_pos b with rfl | hb'
      · simp
      · rw [Finset.sum_range_succ, mul_add, ih (by omega), pow_succ]
        ring
  by_cases hz1 : z = 1
  · subst hz1
    have hf1 : f.eval 1 = (b : ℂ) := by
      dsimp only [f]
      rw [eval_finset_sum_poly]
      simp
    have hb_ne : (b : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    simp [hb_ne]
  · have h1z : 1 - z ≠ 0 := sub_ne_zero.mpr (Ne.symm hz1)
    constructor
    · intro hf0
      have hzb : 1 - z ^ b = 0 := by rw [← htel, hf0, mul_zero]
      exact ⟨(sub_eq_zero.mp hzb).symm, hz1⟩
    · rintro ⟨hzb, _⟩
      have hprod : (1 - z) * f.eval z = 0 := by rw [htel, hzb, sub_self]
      exact (mul_eq_zero.mp hprod).resolve_left h1z

private lemma matrix_map_finset_sum {n : Type*} (s : Finset ℕ) (f : ℕ → Matrix n n ℝ) :
    (∑ i ∈ s, f i).map (algebraMap ℝ ℂ) = ∑ i ∈ s, (f i).map (algebraMap ℝ ℂ) := by
  ext a b
  simp [Matrix.sum_apply]

/-- **Lemma 6 (`main.tex:451-456`)**: For any `1 ≤ b` and `h : ℕ`, the cumulative block transfer
matrix `H_b = repetitiveTransferSum A h b` is invertible if and only if there is no eigenvalue
`λ ∈ ℂ` of `A` satisfying `λ^{hb} = 1` and `λ^h ≠ 1`. -/
theorem isUnit_repetitiveTransferSum_iff {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (h : ℕ) {b : ℕ} (hb : 1 ≤ b) :
    IsUnit (repetitiveTransferSum A h b) ↔
      ∀ lam : ℂ, (Matrix.charpoly (A.map (algebraMap ℝ ℂ))).IsRoot lam →
        ¬ (lam ^ (h * b) = 1 ∧ lam ^ h ≠ 1) := by
  rw [← isUnit_map_complex_iff]
  let A_C : Matrix n n ℂ := A.map (algebraMap ℝ ℂ)
  let g : ℂ[X] := ∑ i ∈ Finset.range b, (Polynomial.X ^ h) ^ i
  have hH_eq : (repetitiveTransferSum A h b).map (algebraMap ℝ ℂ) = Polynomial.aeval A_C g := by
    rw [repetitiveTransferSum_def, matrix_map_finset_sum]
    dsimp only [g]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Matrix.map_pow, Matrix.map_pow, map_pow, map_pow, Polynomial.aeval_X]
  have hg_eval : ∀ lam : ℂ, g.eval lam = 0 ↔ lam ^ (h * b) = 1 ∧ lam ^ h ≠ 1 := by
    intro lam
    have hev : g.eval lam = (∑ i ∈ Finset.range b, Polynomial.X ^ i).eval (lam ^ h) := by
      dsimp only [g]
      rw [eval_finset_sum_poly, eval_finset_sum_poly]
      simp
    rw [hev, geom_poly_eval_eq_zero_iff hb, ← pow_mul]
  rw [hH_eq]
  constructor
  · intro hunit lam hlam hcond
    obtain ⟨v, hv_ne, hv_eig⟩ := exists_eigenvector_of_charpoly_isRoot A_C hlam
    have hgv : (Polynomial.aeval A_C g) *ᵥ v = 0 := by
      rw [aeval_mulVec_of_eigenvector A_C hv_eig g, (hg_eval lam).mpr hcond, zero_smul]
    obtain ⟨U, hU⟩ := hunit
    have hv0 : v = 0 := by
      calc
        v = ((↑(U⁻¹) : Matrix n n ℂ) * (U : Matrix n n ℂ)) *ᵥ v := by
          rw [Units.inv_mul, Matrix.one_mulVec]
        _ = (↑(U⁻¹) : Matrix n n ℂ) *ᵥ ((U : Matrix n n ℂ) *ᵥ v) :=
          (Matrix.mulVec_mulVec _ _ _).symm
        _ = (↑(U⁻¹) : Matrix n n ℂ) *ᵥ ((Polynomial.aeval A_C g) *ᵥ v) := by rw [hU]
        _ = 0 := by rw [hgv, Matrix.mulVec_zero]
    exact hv_ne hv0
  · intro hno
    have hcop : IsCoprime (Matrix.charpoly A_C) g := by
      rw [Polynomial.isCoprime_iff_aeval_ne_zero_of_isAlgClosed (K := ℂ)
        (p := Matrix.charpoly A_C) (q := g)]
      intro lam
      by_cases hlam : (Matrix.charpoly A_C).IsRoot lam
      · right
        simpa [Polynomial.aeval_def] using fun hg0 ↦ hno lam hlam ((hg_eval lam).mp hg0)
      · left
        simpa [Polynomial.aeval_def, Polynomial.IsRoot] using hlam
    obtain ⟨u, v, huv⟩ := hcop
    have hbez := congrArg (Polynomial.aeval A_C) huv
    rw [map_add, map_mul, map_mul, Matrix.aeval_self_charpoly, mul_zero, zero_add, map_one] at hbez
    have hcomm : Commute (Polynomial.aeval A_C v) (Polynomial.aeval A_C g) :=
      (Commute.all v g).map (Polynomial.aeval A_C)
    exact ⟨⟨Polynomial.aeval A_C g, Polynomial.aeval A_C v,
      hcomm.eq.symm.trans hbez, hbez⟩, rfl⟩

private lemma rank_mul_of_isUnit_left {m p : Type*} [Fintype m] [DecidableEq m] [Fintype p]
    {U : Matrix m m ℝ} (hU : IsUnit U) (M : Matrix m p ℝ) :
    (U * M).rank = M.rank := by
  obtain ⟨u, rfl⟩ := hU
  refine le_antisymm ((Matrix.rank_mul_le (u : Matrix m m ℝ) M).trans (min_le_right _ _)) ?_
  calc
    M.rank = (((↑(u⁻¹) : Matrix m m ℝ) * (u : Matrix m m ℝ)) * M).rank := by
      rw [Units.inv_mul, Matrix.one_mul]
    _ = ((↑(u⁻¹) : Matrix m m ℝ) * ((u : Matrix m m ℝ) * M)).rank := by
      rw [Matrix.mul_assoc]
    _ ≤ ((u : Matrix m m ℝ) * M).rank :=
      (Matrix.rank_mul_le _ _).trans (min_le_right _ _)

/-- **Lemma 5 (`\label{full_H_p}`, `main.tex:442-447`)**: For any `1 ≤ b` and `h : ℕ`, if there is
no eigenvalue `λ ∈ ℂ` of `A` such that `λ^{hb} = 1` and `λ^h ≠ 1`, then
`rank(H_b S Q) = rank(S Q)`. -/
theorem rank_repetitiveTransferSum_mul_eq {n m k : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] [Fintype k] (A : Matrix n n ℝ) (B : Matrix n m ℝ) (h : ℕ)
    (Q : Matrix (Fin h × m) k ℝ) {b : ℕ} (hb : 1 ≤ b)
    (hno : ∀ lam : ℂ, (Matrix.charpoly (A.map (algebraMap ℝ ℂ))).IsRoot lam →
      ¬ (lam ^ (h * b) = 1 ∧ lam ^ h ≠ 1)) :
    (repetitiveTransferSum A h b * (blockControllabilityMatrix A B h * Q)).rank =
      (blockControllabilityMatrix A B h * Q).rank :=
  rank_mul_of_isUnit_left ((isUnit_repetitiveTransferSum_iff A h hb).mpr hno) _

end TransferSumInvertibility

section RepetitiveControllability

/-- Full row rank `rank(H_b S Q) = n` for some `1 ≤ b` implies lifted repetitive controllability
(`main.tex:436`). -/
theorem isLiftedRepetitiveControllable_of_rank_eq_card {n m k : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] [Fintype k]
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} {h : ℕ} {Q : Matrix (Fin h × m) k ℝ}
    {b : ℕ} (hb : 1 ≤ b)
    (hrank : (repetitiveTransferSum A h b * (blockControllabilityMatrix A B h * Q)).rank =
      Fintype.card n) :
    IsLiftedRepetitiveControllable A B h Q := by
  intro x₀ x_f
  let M := repetitiveTransferSum A h b * (blockControllabilityMatrix A B h * Q)
  have hfin : Module.finrank ℝ (LinearMap.range M.mulVecLin) = Module.finrank ℝ (n → ℝ) := by
    rw [Module.finrank_pi]
    exact hrank
  have htop : LinearMap.range M.mulVecLin = ⊤ := Submodule.eq_top_of_finrank_eq hfin
  have hmem : x_f - ((A ^ h) ^ b) *ᵥ x₀ ∈ LinearMap.range M.mulVecLin := by
    rw [htop]
    exact Submodule.mem_top
  refine ⟨b, repetitiveMinEnergyCoord A B h Q b x₀ x_f, hb, ?_⟩
  rw [controlTrajectory_const_input, ← repetitiveTransferSum_def,
    repetitiveMinEnergyCoord_mulVec_eq A B h Q b x₀ x_f hmem, add_sub_cancel]

/-- Full row rank `rank(H_b S Q) = n` with `2 ≤ h`, `1 ≤ b`, and orthonormal kernel basis `Q`
implies controllability of `(A, B)` under charge-balanced inputs (`main.tex:436`). -/
theorem isChargeBalancedControllable_of_repetitive_rank_eq_card {n m k : Type*}
    [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] [Fintype k] [DecidableEq k]
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} {h : ℕ} (hh : 2 ≤ h)
    {Q : Matrix (Fin h × m) k ℝ} (hQ : IsChargeBalancedKernelBasis Q)
    {b : ℕ} (hb : 1 ≤ b)
    (hrank : (repetitiveTransferSum A h b * (blockControllabilityMatrix A B h * Q)).rank =
      Fintype.card n) :
    IsChargeBalancedControllable A B :=
  isChargeBalancedControllable_of_lifted_repetitive hh hQ
    (isLiftedRepetitiveControllable_of_rank_eq_card hb hrank)

/-- Necessary dimension condition for full rank `rank(S Q₀) = n` (`main.tex:479`): since `S Q₀`
has `m * (h - 1)` columns, `rank(S Q₀) = n` requires `n ≤ m * (h - 1)`. -/
theorem card_le_mul_sub_one_of_rank_eq_card {n m : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] [DecidableEq m] {A : Matrix n n ℝ} {B : Matrix n m ℝ} {h : ℕ}
    (hrank : (blockControllabilityMatrix A B h * canonicalChargeBalanceBasis h m).rank =
      Fintype.card n) :
    Fintype.card n ≤ Fintype.card m * (h - 1) := by
  have hle := Matrix.rank_le_card_width
    (blockControllabilityMatrix A B h * canonicalChargeBalanceBasis h m)
  rw [hrank, Fintype.card_prod, Fintype.card_fin, Nat.mul_comm] at hle
  exact hle

/-- Necessary dimension condition for full rank `rank(H_b S Q₀) = n` (`main.tex:479`):
since `H_b S Q₀` has `m * (h - 1)` columns, `rank(H_b S Q₀) = n` requires
`n ≤ m * (h - 1)`. -/
theorem card_le_mul_sub_one_of_repetitive_rank_eq_card {n m : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] [DecidableEq m] {A : Matrix n n ℝ} {B : Matrix n m ℝ} {h b : ℕ}
    (hrank : (repetitiveTransferSum A h b *
      (blockControllabilityMatrix A B h * canonicalChargeBalanceBasis h m)).rank =
      Fintype.card n) :
    Fintype.card n ≤ Fintype.card m * (h - 1) := by
  have hle := Matrix.rank_le_card_width
    (repetitiveTransferSum A h b *
      (blockControllabilityMatrix A B h * canonicalChargeBalanceBasis h m))
  rw [hrank, Fintype.card_prod, Fintype.card_fin, Nat.mul_comm] at hle
  exact hle

/-- Explicit formula for `S Q` at `h = 2` with the canonical Helmert basis `Q = V_2 ⊗ I_m`:
`S Q = (1 / √2) (A - I_n) B` (`\eqref{selection_Q}`, `main.tex:498`). -/
theorem blockControllabilityMatrix_two_mul_canonical {n m : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] [DecidableEq m] (A : Matrix n n ℝ) (B : Matrix n m ℝ) :
    blockControllabilityMatrix A B 2 * canonicalChargeBalanceBasis 2 m =
      Matrix.of fun i (q : Fin 1 × m) ↦
        (1 / Real.sqrt 2) * (((A - 1) * B : Matrix n m ℝ) i q.2) := by
  ext i ⟨r, j⟩
  fin_cases r
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two]
  simp only [blockControllabilityMatrix_apply, canonicalChargeBalanceBasis_apply,
    helmertMatrix_apply, Matrix.of_apply, Fin.val_zero, Fin.val_one]
  have h00 : (0 : ℕ) ≤ 0 := le_rfl
  have h10 : ¬ (1 : ℕ) ≤ 0 := Nat.not_succ_le_zero 0
  have h10' : (1 : ℕ) = 0 + 1 := rfl
  have hsub0 : 2 - 1 - 0 = 1 := rfl
  have hsub1 : 2 - 1 - 1 = 0 := rfl
  rw [ite_eq_left_iff.mpr (fun h ↦ (h h00).elim),
    ite_eq_right_iff.mpr (fun h ↦ (h10 h).elim)]
  simp only [ite_true, hsub0, hsub1, Nat.cast_zero, zero_add]
  have hsqrt : Real.sqrt ((1 : ℝ) * 2) = Real.sqrt 2 := by norm_num
  rw [hsqrt, Finset.sum_eq_single j, Finset.sum_eq_single j]
  · simp [Matrix.sub_mul, Matrix.one_mul]
    ring
  · intro j' _ hj'
    simp [hj']
  · intro hjmem
    exact (hjmem (Finset.mem_univ j)).elim
  · intro j' _ hj'
    simp [hj']
  · intro hjmem
    exact (hjmem (Finset.mem_univ j)).elim

private lemma isUnit_sub_one_of_not_charpoly_isRoot_one {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (h1 : ¬ (Matrix.charpoly (A.map (algebraMap ℝ ℂ))).IsRoot 1) :
    IsUnit (A - 1) := by
  rw [← isUnit_map_complex_iff]
  let A_C : Matrix n n ℂ := A.map (algebraMap ℝ ℂ)
  have hsub : (A - 1).map (algebraMap ℝ ℂ) = -(scalar n (1 : ℂ) - A_C) := by
    ext i j
    simp only [Matrix.map_apply, Matrix.sub_apply, Matrix.one_apply, Matrix.neg_apply,
      Matrix.scalar_apply, Matrix.diagonal_apply, A_C]
    split_ifs <;> simp
  rw [hsub, IsUnit.neg_iff, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  intro hdet
  apply h1
  rw [Polynomial.IsRoot, Matrix.eval_charpoly]
  exact hdet

private lemma range_blockControllabilityMatrix_mul_eq_canonical {n m k : Type*} [Fintype n]
    [DecidableEq n] [Fintype m] [DecidableEq m] [Fintype k] [DecidableEq k]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) {h : ℕ} (hh : 1 ≤ h)
    {Q : Matrix (Fin h × m) k ℝ} (hQ : IsChargeBalancedKernelBasis Q) :
    LinearMap.range (blockControllabilityMatrix A B h * Q).mulVecLin =
      LinearMap.range
        (blockControllabilityMatrix A B h * canonicalChargeBalanceBasis h m).mulVecLin := by
  rw [Matrix.mulVecLin_mul, Matrix.mulVecLin_mul, LinearMap.range_comp, LinearMap.range_comp,
    hQ.2.2, (isChargeBalancedKernelBasis_canonicalChargeBalanceBasis hh m).2.2]

private lemma rank_blockControllabilityMatrix_mul_eq_canonical {n m k : Type*} [Fintype n]
    [DecidableEq n] [Fintype m] [DecidableEq m] [Fintype k] [DecidableEq k]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) {h : ℕ} (hh : 1 ≤ h)
    {Q : Matrix (Fin h × m) k ℝ} (hQ : IsChargeBalancedKernelBasis Q) :
    (blockControllabilityMatrix A B h * Q).rank =
      (blockControllabilityMatrix A B h * canonicalChargeBalanceBasis h m).rank := by
  simp only [Matrix.rank]
  rw [range_blockControllabilityMatrix_mul_eq_canonical A B hh hQ]

private lemma rank_blockControllabilityMatrix_two_mul_canonical_eq_card {n m : Type*} [Fintype n]
    [DecidableEq n] [Fintype m] [DecidableEq m] {A : Matrix n n ℝ} {B : Matrix n m ℝ}
    (hno_one : ¬ (Matrix.charpoly (A.map (algebraMap ℝ ℂ))).IsRoot 1)
    (hrankB : B.rank = Fintype.card n) :
    (blockControllabilityMatrix A B 2 * canonicalChargeBalanceBasis 2 m).rank =
      Fintype.card n := by
  obtain ⟨u, hu⟩ := isUnit_sub_one_of_not_charpoly_isRoot_one hno_one
  let s : ℝ := 1 / Real.sqrt 2
  have hs_ne : s ≠ 0 := by positivity
  have hunit_scaled : IsUnit (s • (A - 1)) := by
    refine ⟨⟨s • (u : Matrix n n ℝ), s⁻¹ • (↑(u⁻¹) : Matrix n n ℝ), ?_, ?_⟩, ?_⟩
    · rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hs_ne, one_smul,
        Units.mul_inv]
    · rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hs_ne, one_smul,
        Units.inv_mul]
    · simp [hu]
  have hrank_scaled : ((s • (A - 1)) * B).rank = Fintype.card n := by
    rw [rank_mul_of_isUnit_left hunit_scaled, hrankB]
  let e : Fin 1 × m ≃ m :=
    { toFun := fun q ↦ q.2
      invFun := fun j ↦ (0, j)
      left_inv := fun ⟨r, j⟩ ↦ by fin_cases r; rfl
      right_inv := fun _ ↦ rfl }
  have hreidx :
      blockControllabilityMatrix A B 2 * canonicalChargeBalanceBasis 2 m =
        ((s • (A - 1)) * B).submatrix (Equiv.refl n) e := by
    rw [blockControllabilityMatrix_two_mul_canonical]
    ext i q
    simp [s, e, Matrix.smul_mul]
  rw [hreidx, Matrix.rank_submatrix ((s • (A - 1)) * B) (Equiv.refl n) e, hrank_scaled]

/-- **Theorem 2 (`\label{contro_rep}`, `main.tex:481-483`), arbitrary orthonormal kernel basis**:
For block length `h = 2`, horizon `1 ≤ b`, and any orthonormal kernel basis `Q` of
`chargeBalanceMatrix 2 m`, suppose:
1. there is no eigenvalue `λ ∈ ℂ` of `A` with `λ^{2b} = 1` and `λ^2 ≠ 1`,
2. `1` is not an eigenvalue of `A`, and
3. `rank(B) = n`.
Then `rank(H_b S Q) = n`, the lifted repetitive system is controllable, and `(A, B)` is
controllable under charge-balanced inputs. -/
theorem repetitive_full_rank_and_controllable_two_of_basis {n m k : Type*} [Fintype n]
    [DecidableEq n] [Fintype m] [DecidableEq m] [Fintype k] [DecidableEq k]
    {A : Matrix n n ℝ} {B : Matrix n m ℝ}
    {Q : Matrix (Fin 2 × m) k ℝ} (hQ : IsChargeBalancedKernelBasis Q)
    {b : ℕ} (hb : 1 ≤ b)
    (hno_root : ∀ lam : ℂ, (Matrix.charpoly (A.map (algebraMap ℝ ℂ))).IsRoot lam →
      ¬ (lam ^ (2 * b) = 1 ∧ lam ^ 2 ≠ 1))
    (hno_one : ¬ (Matrix.charpoly (A.map (algebraMap ℝ ℂ))).IsRoot 1)
    (hrankB : B.rank = Fintype.card n) :
    (repetitiveTransferSum A 2 b * (blockControllabilityMatrix A B 2 * Q)).rank =
        Fintype.card n ∧
    IsLiftedRepetitiveControllable A B 2 Q ∧
    IsChargeBalancedControllable A B := by
  have hH_rank := rank_repetitiveTransferSum_mul_eq A B 2 Q hb hno_root
  have hQ_rank := rank_blockControllabilityMatrix_mul_eq_canonical A B (by omega) hQ
  have hSQ_rank := rank_blockControllabilityMatrix_two_mul_canonical_eq_card hno_one hrankB
  have hrank_total :
      (repetitiveTransferSum A 2 b * (blockControllabilityMatrix A B 2 * Q)).rank =
        Fintype.card n :=
    hH_rank.trans (hQ_rank.trans hSQ_rank)
  refine ⟨hrank_total,
    isLiftedRepetitiveControllable_of_rank_eq_card hb hrank_total,
    isChargeBalancedControllable_of_repetitive_rank_eq_card (by omega) hQ hb hrank_total⟩

/-- **Theorem 2 (`\label{contro_rep}`, `main.tex:481-483`)**:
For block length `h = 2` and horizon `1 ≤ b`, suppose:
1. there is no eigenvalue `λ ∈ ℂ` of `A` with `λ^{2b} = 1` and `λ^2 ≠ 1`,
2. `1` is not an eigenvalue of `A`, and
3. `rank(B) = n`.
Then `rank(H_b S Q) = n` for `Q = canonicalChargeBalanceBasis 2 m`, the lifted repetitive system
is controllable, and `(A, B)` is controllable under charge-balanced inputs. -/
theorem repetitive_full_rank_and_controllable_two {n m : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] [DecidableEq m] {A : Matrix n n ℝ} {B : Matrix n m ℝ}
    {b : ℕ} (hb : 1 ≤ b)
    (hno_root : ∀ lam : ℂ, (Matrix.charpoly (A.map (algebraMap ℝ ℂ))).IsRoot lam →
      ¬ (lam ^ (2 * b) = 1 ∧ lam ^ 2 ≠ 1))
    (hno_one : ¬ (Matrix.charpoly (A.map (algebraMap ℝ ℂ))).IsRoot 1)
    (hrankB : B.rank = Fintype.card n) :
    (repetitiveTransferSum A 2 b *
      (blockControllabilityMatrix A B 2 * canonicalChargeBalanceBasis 2 m)).rank =
        Fintype.card n ∧
    IsLiftedRepetitiveControllable A B 2 (canonicalChargeBalanceBasis 2 m) ∧
    IsChargeBalancedControllable A B :=
  repetitive_full_rank_and_controllable_two_of_basis
    (isChargeBalancedKernelBasis_canonicalChargeBalanceBasis (by omega) m)
    hb hno_root hno_one hrankB

end RepetitiveControllability

end

end Papers.arxiv_2512_07506
