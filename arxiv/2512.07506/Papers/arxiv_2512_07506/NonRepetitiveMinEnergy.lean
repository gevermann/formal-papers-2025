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
public import PaperLib.Optimization.Control.Controllability.Gramian
public import PaperLib.Optimization.Control.Controllability.Steering
public import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse
public import Mathlib.Algebra.Order.Star.Real

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Non-Repetitive Minimum-Energy Charge-Balanced Control

This module formalizes Section 3.1 (`Reachability and minimum-energy control`) of
`arXiv:2512.07506v1`, deriving the `b`-block reachability matrix `\mathcal{R}_b`, the `b`-block
controllability Gramian `G_{h,b}`, energy preservation under orthonormal charge-balanced basis
encodings, and the closed-form unique minimum-energy charge-balanced control law (Lemma 2).

## Main declarations

- `blockReachabilityMatrix`: the `b`-block reachability matrix
  `\mathcal{R}_b = [\bar{A}^{b-1}\bar{B}, \dots, \bar{B}]` for `\bar{A} = A^h` and
  `\bar{B} = S Q`.
- `blockControllabilityGramian` and `blockControllabilityGramian_eq_mul_transpose`: the `b`-block
  controllability Gramian `G_{h,b} = \mathcal{R}_b \mathcal{R}_bᵀ`.
- `controlEnergy_block_eq`: equality of `b * h`-step input energy and `b`-step lifted energy
  under an orthonormal kernel basis `Q`.
- `nonRepetitiveMinEnergyBlock` and `nonRepetitiveMinEnergyControl`: the closed-form
  minimum-energy charge-balanced control inputs
  `U_p^* = Q Qᵀ Sᵀ (\bar{A}ᵀ)^{b - 1 - p} G_{h,b}† (x_f - \bar{A}^b x_0)`.
- `lemma2_nonRepetitiveMinEnergy`: Lemma 2 (`Lemma 3.3`, `main.tex:203-209`) establishing
  charge-balance, exact terminal steering, energy optimality, and uniqueness on the `b`-block
  horizon.
- `posDef_blockControllabilityGramian_of_le` and `isUnit_blockControllabilityGramian_of_le`:
  positive definiteness and invertibility of `G_{h,b}` when `(A^h, S Q)` is controllable and
  `Fintype.card n ≤ b`.

## Source correspondence

- `main.tex` (`arXiv:2512.07506v1`), Section 3.1
  (`Reachability and minimum-energy control`, lines 179–216):
  - `b`-block reachability matrix `\mathcal{R}_b` and Gramian `G_{h,b}` (equations (8)–(9)).
  - Energy equivalence `\sum_{p=0}^{b-1} \|U_p\|_2^2 = \sum_{p=0}^{b-1} \|w_p\|_2^2`.
  - Lemma 2 (`Lemma 3.3`, lines 203–209): minimum-energy charge-balanced control law and uniqueness.

## Standard Lean axioms

All declarations in this module are proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).
-/

namespace Papers.arxiv_2512_07506

open Matrix

public section

section BlockGramian

/-- The `b`-block reachability matrix
`\mathcal{R}_b = [\bar{A}^{b-1}\bar{B}, \bar{A}^{b-2}\bar{B}, \dots, \bar{B}]`
for the lifted system `\bar{A} = A^h`, `\bar{B} = S Q`. -/
@[expose] def blockReachabilityMatrix {n m k : Type*} {h : ℕ} [Fintype n] [DecidableEq n]
    [Fintype m] (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (Q : Matrix (Fin h × m) k ℝ) (b : ℕ) : Matrix n (Fin b × k) ℝ :=
  Matrix.of fun i p ↦
    ((A ^ h) ^ (b - 1 - (p.1 : ℕ)) * (blockControllabilityMatrix A B h * Q)) i p.2

/-- Defining equation for `blockReachabilityMatrix`. -/
theorem blockReachabilityMatrix_def {n m k : Type*} {h : ℕ} [Fintype n] [DecidableEq n]
    [Fintype m] (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (Q : Matrix (Fin h × m) k ℝ) (b : ℕ) :
    blockReachabilityMatrix A B Q b =
      Matrix.of fun i p ↦
        ((A ^ h) ^ (b - 1 - (p.1 : ℕ)) * (blockControllabilityMatrix A B h * Q)) i p.2 := rfl

/-- Entrywise evaluation of `blockReachabilityMatrix`. -/
@[simp]
lemma blockReachabilityMatrix_apply {n m k : Type*} {h : ℕ} [Fintype n] [DecidableEq n]
    [Fintype m] (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (Q : Matrix (Fin h × m) k ℝ) (b : ℕ) (i : n) (p : Fin b × k) :
    blockReachabilityMatrix A B Q b i p =
      ((A ^ h) ^ (b - 1 - (p.1 : ℕ)) * (blockControllabilityMatrix A B h * Q)) i p.2 := rfl

/-- The `b`-block controllability Gramian `G_{h,b}` of the lifted system `(A^h, S Q)`. -/
@[expose] def blockControllabilityGramian {n m k : Type*} {h : ℕ} [Fintype n] [DecidableEq n]
    [Fintype m] [Fintype k] (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (Q : Matrix (Fin h × m) k ℝ) (b : ℕ) : Matrix n n ℝ :=
  Matrix.controllabilityGramian (A ^ h) (blockControllabilityMatrix A B h * Q) b

/-- Defining equation for `blockControllabilityGramian`. -/
theorem blockControllabilityGramian_def {n m k : Type*} {h : ℕ} [Fintype n] [DecidableEq n]
    [Fintype m] [Fintype k] (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (Q : Matrix (Fin h × m) k ℝ) (b : ℕ) :
    blockControllabilityGramian A B Q b =
      Matrix.controllabilityGramian (A ^ h) (blockControllabilityMatrix A B h * Q) b := rfl

/-- Factorization `G_{h,b} = \mathcal{R}_b \mathcal{R}_bᵀ` of the `b`-block controllability
Gramian. -/
theorem blockControllabilityGramian_eq_mul_transpose {n m k : Type*} {h : ℕ} [Fintype n]
    [DecidableEq n] [Fintype m] [Fintype k] (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (Q : Matrix (Fin h × m) k ℝ) (b : ℕ) :
    blockControllabilityGramian A B Q b =
      blockReachabilityMatrix A B Q b * (blockReachabilityMatrix A B Q b)ᵀ := by
  ext i j
  rw [blockControllabilityGramian_def, Matrix.controllabilityGramian_def,
    Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [Matrix.sum_apply, Matrix.transpose_apply, blockReachabilityMatrix_apply]
  have hsum : (∑ x : Fin b, ∑ r : k,
      ((A ^ h) ^ (b - 1 - (x : ℕ)) * (blockControllabilityMatrix A B h * Q)) i r *
      ((A ^ h) ^ (b - 1 - (x : ℕ)) * (blockControllabilityMatrix A B h * Q)) j r) =
      ∑ c ∈ Finset.range b, ∑ r : k,
        ((A ^ h) ^ (b - 1 - c) * (blockControllabilityMatrix A B h * Q)) i r *
        ((A ^ h) ^ (b - 1 - c) * (blockControllabilityMatrix A B h * Q)) j r :=
    Fin.sum_univ_eq_sum_range (fun c ↦ ∑ r : k,
      ((A ^ h) ^ (b - 1 - c) * (blockControllabilityMatrix A B h * Q)) i r *
      ((A ^ h) ^ (b - 1 - c) * (blockControllabilityMatrix A B h * Q)) j r) b
  rw [hsum]
  simp only [Matrix.mul_apply]
  exact (Finset.sum_range_reflect
    (fun p ↦ ∑ r : k,
      (∑ l : n, ((A ^ h) ^ p) i l * (blockControllabilityMatrix A B h * Q) l r) *
      ∑ l : n, ((A ^ h) ^ p) j l * (blockControllabilityMatrix A B h * Q) l r) b).symm

/-- Symmetry of the `b`-block controllability Gramian `G_{h,b}`. -/
theorem isSymm_blockControllabilityGramian {n m k : Type*} {h : ℕ} [Fintype n] [DecidableEq n]
    [Fintype m] [Fintype k] (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (Q : Matrix (Fin h × m) k ℝ) (b : ℕ) :
    (blockControllabilityGramian A B Q b).IsSymm :=
  Matrix.isSymm_controllabilityGramian (A ^ h) (blockControllabilityMatrix A B h * Q) b

/-- Positive semidefiniteness of the `b`-block controllability Gramian `G_{h,b}`. -/
theorem posSemidef_blockControllabilityGramian {n m k : Type*} {h : ℕ} [Fintype n] [DecidableEq n]
    [Fintype m] [Fintype k] (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (Q : Matrix (Fin h × m) k ℝ) (b : ℕ) :
    (blockControllabilityGramian A B Q b).PosSemidef :=
  Matrix.posSemidef_controllabilityGramian (A ^ h) (blockControllabilityMatrix A B h * Q) b

end BlockGramian

section BlockEnergy

private lemma block_dotProduct_self_eq {m k : Type*} {h : ℕ} [Fintype m] [DecidableEq m]
    [Fintype k] [DecidableEq k] {Q : Matrix (Fin h × m) k ℝ}
    (hQ : IsChargeBalancedKernelBasis Q) (u : ℕ → m → ℝ) (w : ℕ → k → ℝ) (p : ℕ)
    (hp : blockVec u h p = Q *ᵥ w p) :
    (∑ i : Fin h, u (p * h + (i : ℕ)) ⬝ᵥ u (p * h + (i : ℕ))) = w p ⬝ᵥ w p := by
  have hblk : blockVec u h p ⬝ᵥ blockVec u h p =
      ∑ i : Fin h, u (p * h + (i : ℕ)) ⬝ᵥ u (p * h + (i : ℕ)) := by
    simp only [dotProduct, Fintype.sum_prod_type, blockVec_apply]
  rw [← hblk, hp, hQ.dotProduct_mulVec]

/-- The `(b * h)`-step control energy of `u` equals the sum of squared Euclidean norms of its `b`
blocks `U_p = blockVec u h p` (`\sum_{p=0}^{b-1} \|U_p\|_2^2`). -/
theorem controlEnergy_eq_sum_blockVec {m : Type*} [Fintype m]
    (u : ℕ → m → ℝ) (h b : ℕ) :
    Matrix.controlEnergy (b * h) u =
      ∑ p ∈ Finset.range b, blockVec u h p ⬝ᵥ blockVec u h p := by
  induction b with
  | zero => simp [Matrix.controlEnergy_zero]
  | succ b ih =>
    have hmul : (b + 1) * h = b * h + h := by ring
    rw [hmul, Matrix.controlEnergy_def, Finset.sum_range_add, ← Matrix.controlEnergy_def,
      ih, Finset.sum_range_succ]
    congr 1
    rw [← Fin.sum_univ_eq_sum_range]
    simp only [dotProduct, Fintype.sum_prod_type, blockVec_apply]

/-- When each block `U_p = Q w_p` (`p < b`) is encoded through an orthonormal kernel basis `Q`,
the `(b * h)`-step control energy equals the `b`-step lifted control energy. -/
theorem controlEnergy_block_eq {m k : Type*} {h : ℕ} [Fintype m] [DecidableEq m]
    [Fintype k] [DecidableEq k] {Q : Matrix (Fin h × m) k ℝ}
    (hQ : IsChargeBalancedKernelBasis Q) (u : ℕ → m → ℝ) (w : ℕ → k → ℝ) (b : ℕ)
    (hw : ∀ p < b, blockVec u h p = Q *ᵥ w p) :
    Matrix.controlEnergy (b * h) u = Matrix.controlEnergy b w := by
  induction b with
  | zero => simp [Matrix.controlEnergy_zero]
  | succ b ih =>
    have hmul : (b + 1) * h = b * h + h := by ring
    rw [hmul, Matrix.controlEnergy_def, Finset.sum_range_add, ← Matrix.controlEnergy_def,
      ih (fun p hp ↦ hw p (Nat.lt_succ_of_lt hp)), Matrix.controlEnergy_succ]
    congr 1
    rw [← Fin.sum_univ_eq_sum_range]
    exact block_dotProduct_self_eq hQ u w b (hw b (Nat.lt_succ_self b))

end BlockEnergy

section NonRepetitiveMinEnergyLaw

/-- Lifted `b`-step Gramian steering control `w_p^*` associated with the pseudoinverse multiplier
`G_{h,b}† (x_f - \bar{A}^b x_0)`. -/
@[expose] noncomputable def nonRepetitiveMinEnergyLiftedControl {n m k : Type*} {h : ℕ} [Fintype n]
    [DecidableEq n] [Fintype m] [Fintype k] (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (Q : Matrix (Fin h × m) k ℝ) (b : ℕ) (x₀ x_f : n → ℝ) : ℕ → k → ℝ :=
  Matrix.gramianSteeringControl (A ^ h) (blockControllabilityMatrix A B h * Q) b
    ((blockControllabilityGramian A B Q b).pinv *ᵥ (x_f - ((A ^ h) ^ b) *ᵥ x₀))

/-- Defining equation for `nonRepetitiveMinEnergyLiftedControl`. -/
theorem nonRepetitiveMinEnergyLiftedControl_def {n m k : Type*} {h : ℕ} [Fintype n]
    [DecidableEq n] [Fintype m] [Fintype k] (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (Q : Matrix (Fin h × m) k ℝ) (b : ℕ) (x₀ x_f : n → ℝ) :
    nonRepetitiveMinEnergyLiftedControl A B Q b x₀ x_f =
      Matrix.gramianSteeringControl (A ^ h) (blockControllabilityMatrix A B h * Q) b
        ((blockControllabilityGramian A B Q b).pinv *ᵥ (x_f - ((A ^ h) ^ b) *ᵥ x₀)) := rfl

/-- Closed-form minimum-energy charge-balanced control block
`U_p^* = Q Qᵀ Sᵀ (\bar{A}ᵀ)^{b - 1 - p} G_{h,b}† (x_f - \bar{A}^b x_0)` for `p < b`
(and `0` for `b ≤ p`). -/
@[expose] noncomputable def nonRepetitiveMinEnergyBlock {n m k : Type*} {h : ℕ} [Fintype n]
    [DecidableEq n] [Fintype m] [Fintype k] (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (Q : Matrix (Fin h × m) k ℝ) (b : ℕ) (x₀ x_f : n → ℝ) (p : ℕ) :
    Fin h × m → ℝ :=
  if p < b then
    (Q * Qᵀ * (blockControllabilityMatrix A B h)ᵀ * ((A ^ h)ᵀ ^ (b - 1 - p)) *
      (blockControllabilityGramian A B Q b).pinv) *ᵥ (x_f - ((A ^ h) ^ b) *ᵥ x₀)
  else 0

/-- Defining equation for `nonRepetitiveMinEnergyBlock`. -/
theorem nonRepetitiveMinEnergyBlock_def {n m k : Type*} {h : ℕ} [Fintype n]
    [DecidableEq n] [Fintype m] [Fintype k] (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (Q : Matrix (Fin h × m) k ℝ) (b : ℕ) (x₀ x_f : n → ℝ) (p : ℕ) :
    nonRepetitiveMinEnergyBlock A B Q b x₀ x_f p =
      if p < b then
        (Q * Qᵀ * (blockControllabilityMatrix A B h)ᵀ * ((A ^ h)ᵀ ^ (b - 1 - p)) *
          (blockControllabilityGramian A B Q b).pinv) *ᵥ (x_f - ((A ^ h) ^ b) *ᵥ x₀)
      else 0 := rfl

/-- Evaluation of `nonRepetitiveMinEnergyBlock` for `p < b`. -/
@[simp]
lemma nonRepetitiveMinEnergyBlock_of_lt {n m k : Type*} {h : ℕ} [Fintype n]
    [DecidableEq n] [Fintype m] [Fintype k] (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (Q : Matrix (Fin h × m) k ℝ) (b : ℕ) (x₀ x_f : n → ℝ) {p : ℕ} (hp : p < b) :
    nonRepetitiveMinEnergyBlock A B Q b x₀ x_f p =
      (Q * Qᵀ * (blockControllabilityMatrix A B h)ᵀ * ((A ^ h)ᵀ ^ (b - 1 - p)) *
        (blockControllabilityGramian A B Q b).pinv) *ᵥ (x_f - ((A ^ h) ^ b) *ᵥ x₀) := by
  simp only [nonRepetitiveMinEnergyBlock_def, hp, ↓reduceIte]

/-- Evaluation of `nonRepetitiveMinEnergyBlock` for `b ≤ p`. -/
@[simp]
lemma nonRepetitiveMinEnergyBlock_of_le {n m k : Type*} {h : ℕ} [Fintype n]
    [DecidableEq n] [Fintype m] [Fintype k] (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (Q : Matrix (Fin h × m) k ℝ) (b : ℕ) (x₀ x_f : n → ℝ) {p : ℕ} (hp : b ≤ p) :
    nonRepetitiveMinEnergyBlock A B Q b x₀ x_f p = 0 := by
  simp only [nonRepetitiveMinEnergyBlock_def, Nat.not_lt.mpr hp, ↓reduceIte]

/-- Factoring `U_p^* = Q w_p^*` for all `p : ℕ`. -/
theorem nonRepetitiveMinEnergyBlock_eq_mulVec {n m k : Type*} {h : ℕ} [Fintype n]
    [DecidableEq n] [Fintype m] [Fintype k] (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (Q : Matrix (Fin h × m) k ℝ) (b : ℕ) (x₀ x_f : n → ℝ) (p : ℕ) :
    nonRepetitiveMinEnergyBlock A B Q b x₀ x_f p =
      Q *ᵥ nonRepetitiveMinEnergyLiftedControl A B Q b x₀ x_f p := by
  by_cases hp : p < b
  · rw [nonRepetitiveMinEnergyBlock_of_lt A B Q b x₀ x_f hp,
      nonRepetitiveMinEnergyLiftedControl_def, Matrix.gramianSteeringControl_of_lt _ _ _ _ hp,
      Matrix.transpose_mul]
    simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
  · have hle : b ≤ p := Nat.not_lt.mp hp
    rw [nonRepetitiveMinEnergyBlock_of_le A B Q b x₀ x_f hle,
      nonRepetitiveMinEnergyLiftedControl_def, Matrix.gramianSteeringControl_of_le _ _ _ _ hle,
      Matrix.mulVec_zero]

/-- Discrete-time control sequence `u^* : ℕ → m → ℝ` unpacked from `nonRepetitiveMinEnergyBlock`. -/
@[expose] noncomputable def nonRepetitiveMinEnergyControl {n m k : Type*} {h : ℕ} [Fintype n]
    [DecidableEq n] [Fintype m] [Fintype k] (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (Q : Matrix (Fin h × m) k ℝ) (b : ℕ) (x₀ x_f : n → ℝ) : ℕ → m → ℝ :=
  ofBlockSeq (nonRepetitiveMinEnergyBlock A B Q b x₀ x_f)

/-- Defining equation for `nonRepetitiveMinEnergyControl`. -/
theorem nonRepetitiveMinEnergyControl_def {n m k : Type*} {h : ℕ} [Fintype n]
    [DecidableEq n] [Fintype m] [Fintype k] (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (Q : Matrix (Fin h × m) k ℝ) (b : ℕ) (x₀ x_f : n → ℝ) :
    nonRepetitiveMinEnergyControl A B Q b x₀ x_f =
      ofBlockSeq (nonRepetitiveMinEnergyBlock A B Q b x₀ x_f) := rfl

/-- Extracting the `p`-th block of `nonRepetitiveMinEnergyControl` recovers
`nonRepetitiveMinEnergyBlock`. -/
@[simp]
lemma blockVec_nonRepetitiveMinEnergyControl {n m k : Type*} {h : ℕ} [Fintype n]
    [DecidableEq n] [Fintype m] [Fintype k] (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (Q : Matrix (Fin h × m) k ℝ) (b : ℕ) (x₀ x_f : n → ℝ) (p : ℕ) :
    blockVec (nonRepetitiveMinEnergyControl A B Q b x₀ x_f) h p =
      nonRepetitiveMinEnergyBlock A B Q b x₀ x_f p := by
  rw [nonRepetitiveMinEnergyControl_def, blockVec_ofBlockSeq]

private lemma mulVec_pinv_mulVec_of_mem_range {n : Type*} [Fintype n]
    (G : Matrix n n ℝ) {δ : n → ℝ} (hδ : δ ∈ LinearMap.range G.mulVecLin) :
    G *ᵥ (G.pinv *ᵥ δ) = δ := by
  obtain ⟨η, rfl⟩ := hδ
  change G *ᵥ (G.pinv *ᵥ (G *ᵥ η)) = G *ᵥ η
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_pinv_mul_self]

/-- Every block of `nonRepetitiveMinEnergyControl` satisfies the charge-balance constraint
`R U_p^* = 0` when `IsChargeBalancedKernelBasis Q`. -/
theorem chargeBalance_nonRepetitiveMinEnergyControl {n m k : Type*} {h : ℕ} [Fintype n]
    [DecidableEq n] [Fintype m] [DecidableEq m] [Fintype k] [DecidableEq k]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) {Q : Matrix (Fin h × m) k ℝ}
    (hQ : IsChargeBalancedKernelBasis Q) (b : ℕ)
    (x₀ x_f : n → ℝ) (p : ℕ) :
    chargeBalanceMatrix h m *ᵥ
      blockVec (nonRepetitiveMinEnergyControl A B Q b x₀ x_f) h p = 0 := by
  rw [blockVec_nonRepetitiveMinEnergyControl A B Q b x₀ x_f p,
    nonRepetitiveMinEnergyBlock_eq_mulVec]
  exact hQ.mulVec_eq_zero _

/-- When `x_f - \bar{A}^b x_0 ∈ range(G_{h,b})`, `nonRepetitiveMinEnergyControl`
steers `x₀` to `x_f` in `b * h` steps. -/
theorem controlTrajectory_nonRepetitiveMinEnergyControl {n m k : Type*} {h : ℕ} [Fintype n]
    [DecidableEq n] [Fintype m] [Fintype k]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (Q : Matrix (Fin h × m) k ℝ)
    (b : ℕ) (x₀ x_f : n → ℝ)
    (hreach : x_f - ((A ^ h) ^ b) *ᵥ x₀ ∈
      LinearMap.range (blockControllabilityGramian A B Q b).mulVecLin) :
    Matrix.controlTrajectory A B x₀
      (nonRepetitiveMinEnergyControl A B Q b x₀ x_f) (b * h) = x_f := by
  have hw : ∀ p < b, blockVec (nonRepetitiveMinEnergyControl A B Q b x₀ x_f) h p =
      Q *ᵥ nonRepetitiveMinEnergyLiftedControl A B Q b x₀ x_f p := fun p _ ↦ by
    rw [blockVec_nonRepetitiveMinEnergyControl A B Q b x₀ x_f p,
      nonRepetitiveMinEnergyBlock_eq_mulVec]
  rw [controlTrajectory_block_lifted A B Q x₀ _ _ b hw,
    nonRepetitiveMinEnergyLiftedControl_def]
  exact Matrix.controlTrajectory_gramianSteeringControl
    (mulVec_pinv_mulVec_of_mem_range _ hreach)

/-- Minimum-energy optimality of `nonRepetitiveMinEnergyControl` among all charge-balanced
controls steering `x₀` to `x_f` in `b` blocks of length `h`. -/
theorem controlEnergy_nonRepetitiveMinEnergyControl_le {n m k : Type*} {h : ℕ} [Fintype n]
    [DecidableEq n] [Fintype m] [DecidableEq m] [Fintype k] [DecidableEq k]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) {Q : Matrix (Fin h × m) k ℝ}
    (hQ : IsChargeBalancedKernelBasis Q) (b : ℕ)
    (x₀ x_f : n → ℝ)
    (hreach : x_f - ((A ^ h) ^ b) *ᵥ x₀ ∈
      LinearMap.range (blockControllabilityGramian A B Q b).mulVecLin)
    {u : ℕ → m → ℝ}
    (hu_cb : ∀ p < b, chargeBalanceMatrix h m *ᵥ blockVec u h p = 0)
    (hu_traj : Matrix.controlTrajectory A B x₀ u (b * h) = x_f) :
    Matrix.controlEnergy (b * h) (nonRepetitiveMinEnergyControl A B Q b x₀ x_f) ≤
      Matrix.controlEnergy (b * h) u := by
  have hex : ∀ p : ℕ, ∃ wp : k → ℝ,
      p < b → blockVec u h p = Q *ᵥ wp := fun p ↦ by
    by_cases hp : p < b
    · obtain ⟨wp, hwp⟩ := hQ.exists_repr (hu_cb p hp)
      exact ⟨wp, fun _ ↦ hwp.symm⟩
    · exact ⟨0, fun hlt ↦ (hp hlt).elim⟩
  choose w hw using hex
  have hw_lifted : Matrix.controlTrajectory (A ^ h)
      (blockControllabilityMatrix A B h * Q) x₀ w b = x_f := by
    rw [← controlTrajectory_block_lifted A B Q x₀ u w b hw]
    exact hu_traj
  have hu_en : Matrix.controlEnergy (b * h) u = Matrix.controlEnergy b w :=
    controlEnergy_block_eq hQ u w b hw
  have hustar_en : Matrix.controlEnergy (b * h)
      (nonRepetitiveMinEnergyControl A B Q b x₀ x_f) =
      Matrix.controlEnergy b (nonRepetitiveMinEnergyLiftedControl A B Q b x₀ x_f) := by
    refine controlEnergy_block_eq hQ _ _ b fun p _ ↦ ?_
    rw [blockVec_nonRepetitiveMinEnergyControl A B Q b x₀ x_f p,
      nonRepetitiveMinEnergyBlock_eq_mulVec]
  rw [hustar_en, hu_en, nonRepetitiveMinEnergyLiftedControl_def]
  exact Matrix.controlEnergy_gramianSteeringControl_le
    (mulVec_pinv_mulVec_of_mem_range _ hreach) hw_lifted

/-- Uniqueness of minimum-energy charge-balanced steering on the `b` blocks `p < b`
(equivalently, on all steps `t < b * h`). -/
theorem controlEnergy_eq_nonRepetitiveMinEnergyControl_iff {n m k : Type*} {h : ℕ} [Fintype n]
    [DecidableEq n] [Fintype m] [DecidableEq m] [Fintype k] [DecidableEq k]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) {Q : Matrix (Fin h × m) k ℝ}
    (hQ : IsChargeBalancedKernelBasis Q) (b : ℕ)
    (x₀ x_f : n → ℝ)
    (hreach : x_f - ((A ^ h) ^ b) *ᵥ x₀ ∈
      LinearMap.range (blockControllabilityGramian A B Q b).mulVecLin)
    {u : ℕ → m → ℝ}
    (hu_cb : ∀ p < b, chargeBalanceMatrix h m *ᵥ blockVec u h p = 0)
    (hu_traj : Matrix.controlTrajectory A B x₀ u (b * h) = x_f) :
    Matrix.controlEnergy (b * h) u =
        Matrix.controlEnergy (b * h) (nonRepetitiveMinEnergyControl A B Q b x₀ x_f) ↔
      ∀ p < b, blockVec u h p = nonRepetitiveMinEnergyBlock A B Q b x₀ x_f p := by
  have hex : ∀ p : ℕ, ∃ wp : k → ℝ,
      p < b → blockVec u h p = Q *ᵥ wp := fun p ↦ by
    by_cases hp : p < b
    · obtain ⟨wp, hwp⟩ := hQ.exists_repr (hu_cb p hp)
      exact ⟨wp, fun _ ↦ hwp.symm⟩
    · exact ⟨0, fun hlt ↦ (hp hlt).elim⟩
  choose w hw using hex
  have hw_lifted : Matrix.controlTrajectory (A ^ h)
      (blockControllabilityMatrix A B h * Q) x₀ w b = x_f := by
    rw [← controlTrajectory_block_lifted A B Q x₀ u w b hw]
    exact hu_traj
  have hu_en : Matrix.controlEnergy (b * h) u = Matrix.controlEnergy b w :=
    controlEnergy_block_eq hQ u w b hw
  have hustar_en : Matrix.controlEnergy (b * h)
      (nonRepetitiveMinEnergyControl A B Q b x₀ x_f) =
      Matrix.controlEnergy b (nonRepetitiveMinEnergyLiftedControl A B Q b x₀ x_f) := by
    refine controlEnergy_block_eq hQ _ _ b fun p _ ↦ ?_
    rw [blockVec_nonRepetitiveMinEnergyControl A B Q b x₀ x_f p,
      nonRepetitiveMinEnergyBlock_eq_mulVec]
  rw [hustar_en, hu_en, nonRepetitiveMinEnergyLiftedControl_def, blockControllabilityGramian_def,
    Matrix.controlEnergy_eq_gramianSteeringControl_iff
      (mulVec_pinv_mulVec_of_mem_range _ hreach) hw_lifted]
  refine forall_congr' fun p ↦ forall_congr' fun hp ↦ ?_
  rw [hw p hp, nonRepetitiveMinEnergyBlock_eq_mulVec, nonRepetitiveMinEnergyLiftedControl_def,
    blockControllabilityGramian_def]
  constructor
  · intro hwp
    rw [hwp]
  · intro hQwp
    have h1 := congrArg (Qᵀ *ᵥ ·) hQwp
    rwa [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hQ.2.1, Matrix.one_mulVec,
      Matrix.one_mulVec] at h1

/-- Stepwise uniqueness equivalence on `t < b * h` for minimum-energy charge-balanced steering. -/
theorem controlEnergy_eq_nonRepetitiveMinEnergyControl_iff_step {n m k : Type*} {h : ℕ} [Fintype n]
    [DecidableEq n] [Fintype m] [DecidableEq m] [Fintype k] [DecidableEq k]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) {Q : Matrix (Fin h × m) k ℝ}
    (hQ : IsChargeBalancedKernelBasis Q) {hh : 0 < h} (b : ℕ)
    (x₀ x_f : n → ℝ)
    (hreach : x_f - ((A ^ h) ^ b) *ᵥ x₀ ∈
      LinearMap.range (blockControllabilityGramian A B Q b).mulVecLin)
    {u : ℕ → m → ℝ}
    (hu_cb : ∀ p < b, chargeBalanceMatrix h m *ᵥ blockVec u h p = 0)
    (hu_traj : Matrix.controlTrajectory A B x₀ u (b * h) = x_f) :
    Matrix.controlEnergy (b * h) u =
        Matrix.controlEnergy (b * h) (nonRepetitiveMinEnergyControl A B Q b x₀ x_f) ↔
      ∀ t < b * h, u t = nonRepetitiveMinEnergyControl A B Q b x₀ x_f t := by
  rw [controlEnergy_eq_nonRepetitiveMinEnergyControl_iff A B hQ b x₀ x_f hreach hu_cb hu_traj]
  constructor
  · intro hblk t ht
    have hp : t / h < b := by
      rw [Nat.div_lt_iff_lt_mul hh]
      exact ht
    have hdecomp : (t / h) * h + t % h = t := by
      rw [Nat.mul_comm]
      exact Nat.div_add_mod t h
    have hi : t % h < h := Nat.mod_lt t hh
    ext j
    have hq := congrFun (hblk (t / h) hp) (⟨t % h, hi⟩, j)
    rw [blockVec_apply, ← blockVec_nonRepetitiveMinEnergyControl A B Q b x₀ x_f (t / h),
      blockVec_apply] at hq
    simpa [hdecomp] using hq
  · intro hstep p hp
    ext ⟨i, j⟩
    rw [← blockVec_nonRepetitiveMinEnergyControl A B Q b x₀ x_f p,
      blockVec_apply, blockVec_apply]
    have ht : p * h + (i : ℕ) < b * h := by
      calc
        p * h + (i : ℕ) < p * h + h := Nat.add_lt_add_left i.isLt _
        _ = (p + 1) * h := by ring
        _ ≤ b * h := Nat.mul_le_mul_right h hp
    exact congrFun (hstep _ ht) j

/-- **Lemma 2 (`main.tex:203-209`)**: If `2 ≤ h`, `1 ≤ b`, `Q` is an orthonormal kernel basis of
the charge-balance constraint, and `x_f - \bar{A}^b x_0 ∈ range(G_{h,b})`, then `x_f` is
reachable from `x₀` under charge-balanced inputs in `b` blocks of length `h`, and
`nonRepetitiveMinEnergyControl`
(`U_p^* = Q Qᵀ Sᵀ (\bar{A}ᵀ)^{b-1-p} G_{h,b}† (x_f - \bar{A}^b x_0)`)
is the unique minimum-energy charge-balanced control steering `x₀` to `x_f`. -/
theorem lemma2_nonRepetitiveMinEnergy {n m k : Type*} {h b : ℕ} [Fintype n]
    [DecidableEq n] [Fintype m] [DecidableEq m] [Fintype k] [DecidableEq k]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) {Q : Matrix (Fin h × m) k ℝ}
    (hQ : IsChargeBalancedKernelBasis Q) (hh : 2 ≤ h) (hb : 1 ≤ b)
    (x₀ x_f : n → ℝ)
    (hreach : x_f - ((A ^ h) ^ b) *ᵥ x₀ ∈
      LinearMap.range (blockControllabilityGramian A B Q b).mulVecLin) :
    IsChargeBalancedReachable A B x₀ x_f ∧
      (∀ p : ℕ, chargeBalanceMatrix h m *ᵥ
        blockVec (nonRepetitiveMinEnergyControl A B Q b x₀ x_f) h p = 0) ∧
      Matrix.controlTrajectory A B x₀
        (nonRepetitiveMinEnergyControl A B Q b x₀ x_f) (b * h) = x_f ∧
      (∀ u : ℕ → m → ℝ,
        (∀ p < b, chargeBalanceMatrix h m *ᵥ blockVec u h p = 0) →
        Matrix.controlTrajectory A B x₀ u (b * h) = x_f →
        Matrix.controlEnergy (b * h) (nonRepetitiveMinEnergyControl A B Q b x₀ x_f) ≤
          Matrix.controlEnergy (b * h) u ∧
        (Matrix.controlEnergy (b * h) u =
          Matrix.controlEnergy (b * h) (nonRepetitiveMinEnergyControl A B Q b x₀ x_f) ↔
          ∀ p < b, blockVec u h p = nonRepetitiveMinEnergyBlock A B Q b x₀ x_f p)) := by
  have hcb := chargeBalance_nonRepetitiveMinEnergyControl A B hQ b x₀ x_f
  have htraj := controlTrajectory_nonRepetitiveMinEnergyControl A B Q b x₀ x_f hreach
  refine ⟨⟨h, b, hh, hb, nonRepetitiveMinEnergyControl A B Q b x₀ x_f,
      fun p _ ↦ hcb p, htraj⟩, hcb, htraj, fun u hu_cb hu_traj ↦ ⟨?_, ?_⟩⟩
  · exact controlEnergy_nonRepetitiveMinEnergyControl_le A B hQ b x₀ x_f hreach hu_cb hu_traj
  · exact controlEnergy_eq_nonRepetitiveMinEnergyControl_iff
      A B hQ b x₀ x_f hreach hu_cb hu_traj

end NonRepetitiveMinEnergyLaw

section BlockGramianInvertibility

/-- When `(A^h, S Q)` is controllable and `Fintype.card n ≤ b`, the `b`-block controllability
Gramian `G_{h,b}` is positive definite. -/
theorem posDef_blockControllabilityGramian_of_le {n m k : Type*} {h b : ℕ} [Fintype n]
    [DecidableEq n] [Fintype m] [Fintype k]
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} {Q : Matrix (Fin h × m) k ℝ}
    (hctrl : Matrix.IsControllable (A ^ h) (blockControllabilityMatrix A B h * Q))
    (hb : Fintype.card n ≤ b) :
    (blockControllabilityGramian A B Q b).PosDef := by
  rw [blockControllabilityGramian_def, Matrix.posDef_controllabilityGramian_iff,
    Matrix.reachableSubmoduleUpTo_eq_of_card_le hb]
  exact hctrl

/-- When `(A^h, S Q)` is controllable and `Fintype.card n ≤ b`, the `b`-block controllability
Gramian `G_{h,b}` is invertible (`IsUnit`). -/
theorem isUnit_blockControllabilityGramian_of_le {n m k : Type*} {h b : ℕ} [Fintype n]
    [DecidableEq n] [Fintype m] [Fintype k]
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} {Q : Matrix (Fin h × m) k ℝ}
    (hctrl : Matrix.IsControllable (A ^ h) (blockControllabilityMatrix A B h * Q))
    (hb : Fintype.card n ≤ b) :
    IsUnit (blockControllabilityGramian A B Q b) :=
  (posDef_blockControllabilityGramian_of_le hctrl hb).isUnit

/-- When `(A^h, S Q)` is controllable and `Fintype.card n ≤ b`, the Moore–Penrose pseudoinverse
of `G_{h,b}` coincides with its inverse `G_{h,b}⁻¹`. -/
theorem pinv_blockControllabilityGramian_of_le {n m k : Type*} {h b : ℕ} [Fintype n]
    [DecidableEq n] [Fintype m] [Fintype k]
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} {Q : Matrix (Fin h × m) k ℝ}
    (hctrl : Matrix.IsControllable (A ^ h) (blockControllabilityMatrix A B h * Q))
    (hb : Fintype.card n ≤ b) :
    (blockControllabilityGramian A B Q b).pinv =
      (blockControllabilityGramian A B Q b)⁻¹ :=
  (isUnit_blockControllabilityGramian_of_le hctrl hb).pinv_eq_inv

/-- Under controllability of `(A^h, S Q)` and `Fintype.card n ≤ b`, `nonRepetitiveMinEnergyBlock`
for `p < b` reduces to `Q Qᵀ Sᵀ (\bar{A}ᵀ)^{b - 1 - p} G_{h,b}⁻¹ (x_f - \bar{A}^b x_0)`. -/
theorem nonRepetitiveMinEnergyBlock_eq_inv_of_le {n m k : Type*} {h b : ℕ} [Fintype n]
    [DecidableEq n] [Fintype m] [Fintype k]
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} {Q : Matrix (Fin h × m) k ℝ}
    (hctrl : Matrix.IsControllable (A ^ h) (blockControllabilityMatrix A B h * Q))
    (hb : Fintype.card n ≤ b) (x₀ x_f : n → ℝ) {p : ℕ} (hp : p < b) :
    nonRepetitiveMinEnergyBlock A B Q b x₀ x_f p =
      (Q * Qᵀ * (blockControllabilityMatrix A B h)ᵀ * ((A ^ h)ᵀ ^ (b - 1 - p)) *
        (blockControllabilityGramian A B Q b)⁻¹) *ᵥ (x_f - ((A ^ h) ^ b) *ᵥ x₀) := by
  rw [nonRepetitiveMinEnergyBlock_of_lt A B Q b x₀ x_f hp,
    pinv_blockControllabilityGramian_of_le hctrl hb]

/-- If the `n`-block controllability Gramian satisfies `rank(G_{h,n}) = n` (`main.tex:211`), then
the lifted system `(A^h, S Q)` is controllable. -/
theorem isControllable_lifted_of_rank_gramian_eq_card {n m k : Type*} {h : ℕ} [Fintype n]
    [DecidableEq n] [Fintype m] [Fintype k]
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} {Q : Matrix (Fin h × m) k ℝ}
    (hrank : (blockControllabilityGramian A B Q (Fintype.card n)).rank = Fintype.card n) :
    Matrix.IsControllable (A ^ h) (blockControllabilityMatrix A B h * Q) := by
  rw [Matrix.isControllable_iff_reachableSubmoduleUpTo_card,
    ← Matrix.range_controllabilityGramian_eq_reachableSubmoduleUpTo,
    ← blockControllabilityGramian_def]
  have hfin : Module.finrank ℝ
      (LinearMap.range (blockControllabilityGramian A B Q (Fintype.card n)).mulVecLin) =
      Module.finrank ℝ (n → ℝ) := by
    rw [Module.finrank_pi]
    exact hrank
  exact Submodule.eq_top_of_finrank_eq hfin

/-- If `rank(G_{h,n}) = n` (`main.tex:211`), then the lifted non-repetitive system `(A^h, S Q)`
is controllable. -/
theorem isLiftedNonRepetitiveControllable_of_rank_gramian_eq_card {n m k : Type*} {h : ℕ}
    [Fintype n] [DecidableEq n] [Fintype m] [Fintype k]
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} {Q : Matrix (Fin h × m) k ℝ}
    (hrank : (blockControllabilityGramian A B Q (Fintype.card n)).rank = Fintype.card n) :
    IsLiftedNonRepetitiveControllable A B h Q :=
  (isLiftedNonRepetitiveControllable_iff_isControllable A B h Q).mpr
    (isControllable_lifted_of_rank_gramian_eq_card hrank)

/-- If `rank(G_{h,n}) = n` for some `h ≥ 2` and orthonormal kernel basis `Q` (`main.tex:211`),
then `(A, B)` is controllable under charge-balanced inputs. -/
theorem isChargeBalancedControllable_of_rank_gramian_eq_card {n m k : Type*} {h : ℕ}
    [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] [Fintype k] [DecidableEq k]
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} (hh : 2 ≤ h)
    {Q : Matrix (Fin h × m) k ℝ} (hQ : IsChargeBalancedKernelBasis Q)
    (hrank : (blockControllabilityGramian A B Q (Fintype.card n)).rank = Fintype.card n) :
    IsChargeBalancedControllable A B :=
  isChargeBalancedControllable_of_lifted_isControllable hh hQ
    (isControllable_lifted_of_rank_gramian_eq_card hrank)

end BlockGramianInvertibility

end

end Papers.arxiv_2512_07506
