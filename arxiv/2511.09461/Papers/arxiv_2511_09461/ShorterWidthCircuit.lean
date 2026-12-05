module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michelle Wynne Sze, David Zsolt Manrique,
   David Muñoz Ramo, Nathan Fitzpatrick, "Shorter width truncated Taylor series for Hamiltonian
   dynamics simulations", arXiv:2511.09461, https://arxiv.org/abs/2511.09461. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Quantum.Bipartite
public import CslibFrontier.Foundations.Quantum.Measurement
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Papers.arxiv_2511_09461.BlockEncoding
public import Papers.arxiv_2511_09461.Hamiltonian

import CslibFrontier.Foundations.LinearAlgebra.Matrix.Kronecker
import CslibFrontier.Foundations.LinearAlgebra.Matrix.UnitaryGroup
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Binary Parallelization and the Shorter-Width Circuit $\widetilde{W}$

This module formalizes the binary parallelization identity and the shorter-width truncated Taylor
series circuit $\widetilde{W}$ (with mid-circuit measurements) from Sze et al.
(`arXiv:2511.09461`, Eqs. (8)–(13), Fig. 2, and Algorithm 1).

## Main definitions

* `bitsToNat` and `natToBits`: binary encoding between `Fin κ → Bool` and
  $\{0, \dots, 2^\kappa - 1\}$.
* `singlyCtrlMatrix` and `multiCtrlPowMatrix`: singly-controlled operator
  $|0\rangle\langle 0|_i \otimes I + |1\rangle\langle 1|_i \otimes M$ and multi-controlled power
  operator $\sum_{k=0}^{2^\kappa - 1} |k\rangle\langle k| \otimes M^k$.
* `selectVtildeOp` and `wTildeOp`: the exact mid-circuit postselected
  $\mathrm{SELECT}(\widetilde{V})$ and $\widetilde{W}$ operators of Fig. 2 and Algorithm 1
  (`main.tex:180-216, 568-594`).

## Main results

* `binary_parallelization_eq`: Eq. (11) (`main.tex:195-197`),
  $\sum_{k=0}^{2^\kappa - 1} |k\rangle\langle k| \otimes M^k = \prod_{i=0}^{\kappa - 1}
  (|0\rangle\langle 0|_i \otimes I + |1\rangle\langle 1|_i \otimes M^{2^i})$.
* `selectVtildeOp_apply_ket`: Eq. (10) (`equation:selectVtilde`).
* `wTildeOp_condState_zero`, `wTildeOp_state_decomp`, and `wTildeOp_successProb`: Eqs. (12)–(13)
  (`eq:success_probability_U`), $p_{\widetilde{W}} = \langle \psi | U_{\tau, K}^\dagger U_{\tau, K}
  | \psi \rangle / \|\widetilde{\beta}\|_1^2$.
-/

public section

open scoped NNReal Matrix Kronecker

namespace Papers.arxiv_2511_09461

section BinaryParallelization

/-- Little-endian binary value of a $\kappa$-qubit bitstring $b : \mathrm{Fin}\,\kappa \to
\mathrm{Bool}$: $\sum_{i=0}^{\kappa - 1} b_i 2^i$. -/
def bitsToNat {κ : ℕ} (b : Fin κ → Bool) : ℕ :=
  ∑ i : Fin κ, if b i then 2 ^ i.val else 0

/-- Little-endian $\kappa$-bit binary representation of $k \in \mathbb{N}$. -/
def natToBits (κ : ℕ) (k : ℕ) : Fin κ → Bool :=
  fun i ↦ Nat.testBit k i.val

/-- The all-zero bitstring encodes $0$. -/
@[simp]
theorem bitsToNat_zero (κ : ℕ) : bitsToNat (fun _ : Fin κ ↦ false) = 0 := by
  simp [bitsToNat]

/-- Bit-extraction formula for `natToBits`. -/
theorem natToBits_apply (κ k : ℕ) (i : Fin κ) :
    natToBits κ k i = Nat.testBit k i.val := by rfl

/-- Every $\kappa$-bit string has binary value strictly less than $2^\kappa$. -/
theorem bitsToNat_lt {κ : ℕ} (b : Fin κ → Bool) : bitsToNat b < 2 ^ κ := by
  induction κ with
  | zero =>
    simp [bitsToNat]
  | succ κ ih =>
    unfold bitsToNat
    rw [Fin.sum_univ_castSucc]
    have hprev : (∑ i : Fin κ, if b i.castSucc then 2 ^ (i.castSucc : Fin (κ + 1)).val else 0) <
        2 ^ κ := by
      simpa [bitsToNat] using ih (fun i ↦ b i.castSucc)
    have hlast : (if b (Fin.last κ) then 2 ^ (Fin.last κ).val else 0) ≤ 2 ^ κ := by
      cases b (Fin.last κ) <;> simp
    have hpow : 2 ^ (κ + 1) = 2 ^ κ + 2 ^ κ := by ring
    omega

/-- Round-trip identity: `bitsToNat (natToBits κ k) = k` for all $k < 2^\kappa$. -/
theorem bitsToNat_natToBits {κ k : ℕ} (hk : k < 2 ^ κ) :
    bitsToNat (natToBits κ k) = k := by
  induction κ generalizing k with
  | zero =>
    have : k = 0 := by simpa using hk
    subst this; simp [bitsToNat]
  | succ κ ih =>
    unfold bitsToNat natToBits
    rw [Fin.sum_univ_succ]
    have hdiv_lt : k / 2 < 2 ^ κ := by
      rw [pow_succ'] at hk
      omega
    have hih := ih hdiv_lt
    unfold bitsToNat natToBits at hih
    have htail :
        ∑ x : Fin κ, (if Nat.testBit k x.succ.val then 2 ^ x.succ.val else 0) =
          2 * ∑ x : Fin κ, (if Nat.testBit (k / 2) x.val then 2 ^ x.val else 0) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      have htb : Nat.testBit k (x.val + 1) = Nat.testBit (k / 2) x.val := by
        rw [Nat.testBit_succ]
      simp only [Fin.val_succ, htb, pow_succ']
      split_ifs <;> ring
    rw [htail, hih]
    have h0 : Nat.testBit k 0 = decide (k % 2 = 1) := Nat.testBit_zero k
    simp only [Fin.val_zero, pow_zero, h0]
    by_cases hm : k % 2 = 1
    · simp only [hm, decide_true, ↓reduceIte]; omega
    · have hm0 : k % 2 = 0 := by omega
      simp only [hm, decide_false, Bool.false_eq_true, ↓reduceIte]; omega

/-- Round-trip identity: `natToBits κ (bitsToNat b) = b`. -/
theorem natToBits_bitsToNat {κ : ℕ} (b : Fin κ → Bool) :
    natToBits κ (bitsToNat b) = b := by
  induction κ with
  | zero =>
    ext i; exact Fin.elim0 i
  | succ κ ih =>
    have hdecomp : bitsToNat b =
      (if b 0 then 1 else 0) + 2 * bitsToNat (fun i : Fin κ ↦ b i.succ) := by
      unfold bitsToNat
      rw [Fin.sum_univ_succ]
      simp only [Fin.val_zero, pow_zero, Fin.val_succ]
      congr 1
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [pow_succ']
      split_ifs <;> ring
    ext i
    refine Fin.cases ?_ ?_ i
    · simp only [natToBits, Fin.val_zero, Nat.testBit_zero, hdecomp]
      cases b 0 <;> simp
    · intro j
      simp only [natToBits, Fin.val_succ, Nat.testBit_succ, hdecomp]
      have hdiv : ((if b 0 then 1 else 0) + 2 * bitsToNat fun i : Fin κ ↦ b i.succ) / 2 =
          bitsToNat fun i : Fin κ ↦ b i.succ := by
        cases hb0 : b 0
        · simp
        · simp; omega
      rw [hdiv]
      exact congr_fun (ih (fun i : Fin κ ↦ b i.succ)) j

/-- Injection from `Fin (K + 1)` into `Fin κ → Bool` when $K < 2^\kappa$. -/
def finToBitsEmb (κ K : ℕ) (hK : K < 2 ^ κ) : Fin (K + 1) ↪ (Fin κ → Bool) where
  toFun k := natToBits κ k.val
  inj' k₁ k₂ h := by
    dsimp only at h
    apply Fin.ext
    have h1 := bitsToNat_natToBits (κ := κ) (k :=
      k₁.val) (lt_of_le_of_lt (Nat.le_of_lt_succ k₁.isLt) hK)
    have h2 := bitsToNat_natToBits (κ := κ) (k :=
      k₂.val) (lt_of_le_of_lt (Nat.le_of_lt_succ k₂.isLt) hK)
    rw [← h1, ← h2, h]

/-- Singly-controlled matrix $|0\rangle\langle 0|_i \otimes I + |1\rangle\langle 1|_i \otimes M$
controlled on qubit $i : \mathrm{Fin}\,\kappa$ and acting on `τ` (`main.tex:196`). -/
def singlyCtrlMatrix {κ : ℕ} {τ : Type*} [DecidableEq τ]
    (i : Fin κ) (M : Matrix τ τ ℂ) : Matrix ((Fin κ → Bool) × τ) ((Fin κ → Bool) × τ) ℂ :=
  Matrix.of fun p q ↦
    if p.1 = q.1 then
      (if p.1 i then M else (1 : Matrix τ τ ℂ)) p.2 q.2
    else 0

/-- Multi-controlled power matrix $\sum_{k=0}^{2^\kappa - 1} |k\rangle\langle k| \otimes M^k$
(`main.tex:196`). -/
def multiCtrlPowMatrix {κ : ℕ} {τ : Type*} [Fintype τ] [DecidableEq τ]
    (M : Matrix τ τ ℂ) : Matrix ((Fin κ → Bool) × τ) ((Fin κ → Bool) × τ) ℂ :=
  Matrix.of fun p q ↦
    if p.1 = q.1 then (M ^ bitsToNat p.1) p.2 q.2 else 0

/-- Block-diagonal matrix multiplication helper over `(Fin κ → Bool) × τ`. -/
private lemma blockDiag_mul {κ : ℕ} {τ : Type*} [Fintype τ]
    (A B : (Fin κ → Bool) → Matrix τ τ ℂ) :
    (Matrix.of fun p q : (Fin κ → Bool) × τ ↦ if p.1 = q.1 then A p.1 p.2 q.2 else 0) *
      (Matrix.of fun p q : (Fin κ → Bool) × τ ↦ if p.1 = q.1 then B p.1 p.2 q.2 else 0) =
      Matrix.of fun p q : (Fin κ →
        Bool) × τ ↦ if p.1 = q.1 then (A p.1 * B p.1) p.2 q.2 else 0 := by
  ext ⟨b₁, x₁⟩ ⟨b₂, x₂⟩
  simp only [Matrix.mul_apply, Matrix.of_apply]
  rw [Fintype.sum_prod_type]
  by_cases hb : b₁ = b₂
  · subst hb
    rw [Finset.sum_eq_single b₁]
    · simp
    · intro b' _ hb'
      exact Finset.sum_eq_zero fun _ _ ↦ by simp [Ne.symm hb']
    · intro h; exact (h (Finset.mem_univ b₁)).elim
  · simp only [hb, ↓reduceIte]
    refine Finset.sum_eq_zero fun b' _ ↦ Finset.sum_eq_zero fun _ _ ↦ ?_
    by_cases h1 : b₁ = b'
    · subst h1; simp [hb]
    · simp [h1]

/-- If $U$ is unitary, then `singlyCtrlMatrix i U` is unitary. -/
theorem singlyCtrlMatrix_mem_unitaryGroup {κ : ℕ} {τ : Type*} [Fintype τ] [DecidableEq τ]
    (i : Fin κ) (U : Matrix.unitaryGroup τ ℂ) :
    singlyCtrlMatrix i (U : Matrix τ τ ℂ) ∈ Matrix.unitaryGroup ((Fin κ → Bool) × τ) ℂ := by
  have h : singlyCtrlMatrix i (U : Matrix τ τ ℂ) =
      (selectUnitary fun b : Fin κ → Bool ↦ if b i then U else 1 : Matrix _ _ ℂ) := by
    ext ⟨b₁, x₁⟩ ⟨b₂, x₂⟩
    rw [selectUnitary_apply]
    simp only [singlyCtrlMatrix, Matrix.of_apply]
    by_cases hb : b₁ = b₂
    · subst hb; by_cases hbi : b₁ i = true <;> simp [hbi]
    · simp [hb]
  rw [h]
  exact (selectUnitary fun b : Fin κ → Bool ↦ if b i then U else 1).2

/-- Power rule: `(singlyCtrlMatrix i M) ^ m = singlyCtrlMatrix i (M ^ m)`. -/
theorem singlyCtrlMatrix_pow {κ : ℕ} {τ : Type*} [Fintype τ] [DecidableEq τ]
    (i : Fin κ) (M : Matrix τ τ ℂ) (m : ℕ) :
    singlyCtrlMatrix i M ^ m = singlyCtrlMatrix i (M ^ m) := by
  induction m with
  | zero =>
    ext ⟨b₁, x₁⟩ ⟨b₂, x₂⟩
    simp only [pow_zero, singlyCtrlMatrix, Matrix.of_apply, Matrix.one_apply]
    by_cases hb : b₁ = b₂
    · subst hb
      by_cases hbi : b₁ i = true <;> by_cases hx : x₁ = x₂ <;> simp [hbi, hx, Matrix.one_apply]
    · have hne : (b₁, x₁) ≠ (b₂, x₂) := fun h ↦ hb (congr_arg Prod.fst h)
      simp [hb, hne]
  | succ m ih =>
    rw [pow_succ', ih]
    unfold singlyCtrlMatrix
    rw [blockDiag_mul (fun b ↦ if b i then M else 1) (fun b ↦ if b i then M ^ m else 1)]
    ext ⟨b₁, x₁⟩ ⟨b₂, x₂⟩
    simp only [Matrix.of_apply]
    by_cases hb : b₁ = b₂
    · subst hb
      by_cases hbi : b₁ i = true <;> simp [hbi, pow_succ']
    · simp [hb]

/-- Binary parallelization identity (Eq. (11), `main.tex:195-197`): for any matrix $M$
(unitary or postselected block-encoding) and any $\kappa \in \mathbb{N}$ ($K = 2^\kappa - 1$),
$\prod_{i=0}^{\kappa - 1} (|0\rangle\langle 0|_i \otimes I + |1\rangle\langle 1|_i \otimes M^{2^i})
= \sum_{k=0}^{2^\kappa - 1} |k\rangle\langle k| \otimes M^k$. -/
theorem binary_parallelization_eq {κ : ℕ} {τ : Type*} [Fintype τ] [DecidableEq τ]
    (M : Matrix τ τ ℂ) :
    (List.finRange κ).foldl (fun acc i ↦ singlyCtrlMatrix i (M ^ (2 ^ i.val)) * acc) 1 =
      multiCtrlPowMatrix M := by
  have hprefix : ∀ (t : ℕ) (ht : t ≤ κ),
      ((List.finRange κ).take t).foldl
          (fun acc i ↦ singlyCtrlMatrix i (M ^ (2 ^ i.val)) * acc) 1 =
        Matrix.of fun p q : (Fin κ → Bool) × τ ↦
          if p.1 = q.1 then
            (M ^ (∑ i : Fin κ, if i.val < t ∧ p.1 i then 2 ^ i.val else 0)) p.2 q.2
          else 0 := by
    intro t ht
    induction t with
    | zero =>
      ext ⟨b₁, x₁⟩ ⟨b₂, x₂⟩
      simp only [List.take_zero, List.foldl_nil, Matrix.of_apply, Matrix.one_apply,
        Nat.not_lt_zero, false_and, ↓reduceIte, Finset.sum_const_zero, pow_zero]
      by_cases hb : b₁ = b₂
      · subst hb; by_cases hx : x₁ = x₂ <;> simp [hx]
      · have hne : (b₁, x₁) ≠ (b₂, x₂) := fun h ↦ hb (congr_arg Prod.fst h)
        simp [hb, hne]
    | succ t ih =>
      have ht_lt : t < κ := Nat.lt_of_succ_le ht
      have htake : (List.finRange κ).take (t + 1) =
          (List.finRange κ).take t ++ [⟨t, ht_lt⟩] := by
        rw [List.take_succ_eq_append_getElem (by simp [ht_lt])]
        simp
      rw [htake, List.foldl_append, List.foldl_cons, List.foldl_nil, ih (Nat.le_of_lt ht_lt)]
      unfold singlyCtrlMatrix
      rw [blockDiag_mul (fun b ↦ if b ⟨t, ht_lt⟩ then M ^ (2 ^ t) else 1)
        (fun b ↦ M ^ (∑ i : Fin κ, if i.val < t ∧ b i then 2 ^ i.val else 0))]
      ext ⟨b₁, x₁⟩ ⟨b₂, x₂⟩
      simp only [Matrix.of_apply]
      by_cases hb : b₁ = b₂
      · subst hb
        simp only [↓reduceIte]
        have hsum :
            (∑ i : Fin κ, if i.val < t + 1 ∧ b₁ i then 2 ^ i.val else 0) =
              (if b₁ ⟨t, ht_lt⟩ then 2 ^ t else 0) +
                (∑ i : Fin κ, if i.val < t ∧ b₁ i then 2 ^ i.val else 0) := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ ⟨t, ht_lt⟩)]
          have hrest :
              ∑ i ∈ Finset.univ.erase ⟨t, ht_lt⟩,
                  (if i.val < t + 1 ∧ b₁ i then 2 ^ i.val else 0) =
                ∑ i ∈ Finset.univ.erase ⟨t, ht_lt⟩,
                  (if i.val < t ∧ b₁ i then 2 ^ i.val else 0) := by
            refine Finset.sum_congr rfl fun i hi ↦ ?_
            have hne : i.val ≠ t := fun h ↦ (Finset.mem_erase.mp hi).1 (Fin.ext h)
            have hiff : i.val < t + 1 ↔ i.val < t := by omega
            simp [hiff]
          rw [hrest]
          have hzero_t : (if (⟨t, ht_lt⟩ : Fin κ).val < t ∧
            b₁ ⟨t, ht_lt⟩ then 2 ^ t else 0) = 0 := by
            simp
          have hadd := Finset.add_sum_erase Finset.univ
            (fun i : Fin κ ↦ if i.val < t ∧ b₁ i then 2 ^ i.val else 0)
            (Finset.mem_univ ⟨t, ht_lt⟩)
          simp only [lt_self_iff_false, false_and, ↓reduceIte, zero_add] at hadd
          rw [hadd]
          simp
        rw [hsum]
        by_cases hbt : b₁ ⟨t, ht_lt⟩ = true
        · simp [hbt, pow_add]
        · simp [hbt]
      · simp [hb]
  have hfull := hprefix κ (le_refl κ)
  have htake : (List.finRange κ).take κ = List.finRange κ := by simp
  rw [htake] at hfull
  rw [hfull]
  ext ⟨b₁, x₁⟩ ⟨b₂, x₂⟩
  simp only [multiCtrlPowMatrix, bitsToNat, Matrix.of_apply]
  by_cases hb : b₁ = b₂
  · subst hb
    simp only [↓reduceIte]
    have hfin : ∀ i : Fin κ, i.val < κ := fun i ↦ i.isLt
    simp_rw [hfin, true_and]
  · simp [hb]

/-- Algorithm-1 factored form of Eq. (11): replacing each $M^{2^i}$ with $2^i$ repeated
singly-controlled $M$ operations gives the identical multi-controlled power operator. -/
theorem binary_parallelization_repeated_eq {κ : ℕ} {τ : Type*} [Fintype τ] [DecidableEq τ]
    (M : Matrix τ τ ℂ) :
    (List.finRange κ).foldl (fun acc i ↦ singlyCtrlMatrix i M ^ (2 ^ i.val) * acc) 1 =
      multiCtrlPowMatrix M := by
  have hfun : (fun (acc : Matrix ((Fin κ → Bool) × τ) ((Fin κ → Bool) × τ) ℂ) (i : Fin κ) ↦
      singlyCtrlMatrix i M ^ (2 ^ i.val) * acc) =
      (fun acc i ↦ singlyCtrlMatrix i (M ^ (2 ^ i.val)) * acc) := by
    funext acc i
    rw [singlyCtrlMatrix_pow]
  rw [hfun, binary_parallelization_eq]

end BinaryParallelization

section ShorterWidthCircuit

variable {α ι : Type*} [Fintype α] [DecidableEq α] [Fintype ι] [DecidableEq ι]

/-- Nonnegative Taylor weights packaged as `Fin (K + 1) → ℝ≥0`. -/
private noncomputable def taylorPrepareWeights {L : ℕ} (H : LCUHamiltonian ι L) (τ : ℝ≥0)
    (K : ℕ) : Fin (K + 1) → ℝ≥0 :=
  fun k ↦ ⟨H.taylorCoeff τ k.val, H.taylorCoeff_nonneg τ k.val⟩

private lemma sum_taylorPrepareWeights {L : ℕ} (H : LCUHamiltonian ι L) (τ : ℝ≥0) (K : ℕ) :
    ∑ j : Fin (K + 1), (taylorPrepareWeights H τ K j : ℝ) = H.taylorL1Norm τ K := by
  rw [H.taylorL1Norm_eq_sum]
  exact Fin.sum_univ_eq_sum_range (H.taylorCoeff τ) (K + 1)

/-- Taylor-weight $\mathrm{PREPARE}$ target state
$\sum_{k=0}^K \sqrt{\frac{\widetilde{\beta}_k}{\|\widetilde{\beta}\|_1}} |k\rangle$
encoded in binary on $\kappa$ ancilla qubits (`main.tex:185`, Eq. (9)). -/
noncomputable def taylorPrepareVec {L : ℕ} (H : LCUHamiltonian ι L) (τ : ℝ≥0) (K κ : ℕ)
    (hK : K < 2 ^ κ) : EuclideanSpace ℂ (Fin κ → Bool) :=
  prepareVec (taylorPrepareWeights H τ K) (finToBitsEmb κ K hK)

/-- `taylorPrepareVec` is always a unit vector (since $\|\widetilde{\beta}\|_1 \ge 1 > 0$). -/
theorem norm_taylorPrepareVec {L : ℕ} (H : LCUHamiltonian ι L) (τ : ℝ≥0) (K κ : ℕ)
    (hK : K < 2 ^ κ) :
    ‖taylorPrepareVec H τ K κ hK‖ = 1 := by
  unfold taylorPrepareVec
  refine norm_prepareVec _ _ ?_
  rw [sum_taylorPrepareWeights]
  exact H.taylorL1Norm_pos τ K

/-- Coordinate formula for `taylorPrepareVec` on binary basis state $|b\rangle$. -/
theorem taylorPrepareVec_apply {L : ℕ} (H : LCUHamiltonian ι L) (τ : ℝ≥0) (K κ : ℕ)
    (hK : K < 2 ^ κ) (b : Fin κ → Bool) :
    (taylorPrepareVec H τ K κ hK).ofLp b =
      if bitsToNat b ≤ K then
        ((Real.sqrt (H.taylorCoeff τ (bitsToNat b) / H.taylorL1Norm τ K) : ℝ) : ℂ)
      else 0 := by
  by_cases hle : bitsToNat b ≤ K
  · simp only [hle, ↓reduceIte]
    let k : Fin (K + 1) := ⟨bitsToNat b, Nat.lt_succ_of_le hle⟩
    have hemb : finToBitsEmb κ K hK k = b := natToBits_bitsToNat b
    rw [← hemb]
    unfold taylorPrepareVec
    rw [prepareVec_apply_emb, sum_taylorPrepareWeights]
    simp only [taylorPrepareWeights, k, hemb]
    rfl
  · simp only [hle, ↓reduceIte]
    unfold taylorPrepareVec
    refine prepareVec_apply_of_not_mem _ _ fun k heq ↦ hle ?_
    have hk := bitsToNat_natToBits (κ := κ) (k := k.val)
      (lt_of_le_of_lt (Nat.le_of_lt_succ k.isLt) hK)
    have hval : bitsToNat b = k.val := by
      rw [← heq]; exact hk
    rw [hval]
    exact Nat.le_of_lt_succ k.isLt

/-- One postselected singly-controlled block in Algorithm 1 (`main.tex:580-584`):
controlled-$U_{\widetilde{H}}$ on bit `i` of the $k$-register followed by $|\bar{0}\rangle_\ell$
postselection. -/
def postselectedCtrlStep {κ : ℕ} (U : Matrix.unitaryGroup (α × ι) ℂ) (zero : α) (i : Fin κ) :
    Matrix ((Fin κ → Bool) × (α × ι)) ((Fin κ → Bool) × (α × ι)) ℂ :=
  ((1 : Matrix (Fin κ → Bool) (Fin κ → Bool) ℂ) ⊗ₖ projZeroOp zero) *
    singlyCtrlMatrix i (U : Matrix (α × ι) (α × ι) ℂ)

/-- The postselected $\mathrm{SELECT}(\widetilde{V})$ operator of Fig. 2 and Algorithm 1
(`main.tex:190-198, 577-586`): for $i = 0, \dots, \kappa - 1$, execute $2^i$ sequential
singly-controlled $U_{\widetilde{H}}$ blocks each followed by $|\bar{0}\rangle_\ell$
postselection. -/
def selectVtildeOp (U : Matrix.unitaryGroup (α × ι) ℂ) (zero : α) (κ : ℕ) :
    Matrix ((Fin κ → Bool) × (α × ι)) ((Fin κ → Bool) × (α × ι)) ℂ :=
  (List.finRange κ).foldl (fun acc i ↦ postselectedCtrlStep U zero i ^ (2 ^ i.val) * acc) 1

/-- Fold characterization of `selectVtildeOp`. -/
theorem selectVtildeOp_eq_foldl (U : Matrix.unitaryGroup (α × ι) ℂ) (zero : α) (κ : ℕ) :
    selectVtildeOp U zero κ =
      (List.finRange κ).foldl
        (fun acc i ↦ postselectedCtrlStep U zero i ^ (2 ^ i.val) * acc) 1 := by rfl

/-- On the $|\bar{0}\rangle_\ell$ subspace, `postselectedCtrlStep U zero i` acts identically to
`singlyCtrlMatrix i (projZeroOp zero * U)`. -/
private lemma postselectedCtrlStep_apply_zero {κ : ℕ} (U : Matrix.unitaryGroup (α × ι) ℂ)
    (zero : α) (i : Fin κ) (b : Fin κ → Bool) (ψ : EuclideanSpace ℂ ι) :
    Matrix.toEuclideanCLM (n := (Fin κ → Bool) × (α × ι)) (𝕜 := ℂ)
        (postselectedCtrlStep U zero i)
        (Cslib.Quantum.prodState (Cslib.Quantum.ket b)
          (Cslib.Quantum.prodState (Cslib.Quantum.ket zero) ψ)) =
      Cslib.Quantum.prodState (Cslib.Quantum.ket b)
        (if b i then
          Cslib.Quantum.prodState (Cslib.Quantum.ket zero)
            (Cslib.Quantum.condState zero
              (Matrix.toEuclideanCLM (n := α × ι) (𝕜 := ℂ) (U : Matrix (α × ι) (α × ι) ℂ)
                (Cslib.Quantum.prodState (Cslib.Quantum.ket zero) ψ)))
        else
          Cslib.Quantum.prodState (Cslib.Quantum.ket zero) ψ) := by
  have hs :
      Matrix.toEuclideanCLM (n := (Fin κ → Bool) × (α × ι)) (𝕜 := ℂ)
          (singlyCtrlMatrix i (U : Matrix (α × ι) (α × ι) ℂ))
          (Cslib.Quantum.prodState (Cslib.Quantum.ket b)
            (Cslib.Quantum.prodState (Cslib.Quantum.ket zero) ψ)) =
        Cslib.Quantum.prodState (Cslib.Quantum.ket b)
          (if b i then
            Matrix.toEuclideanCLM (n := α × ι) (𝕜 := ℂ) (U : Matrix (α × ι) (α × ι) ℂ)
              (Cslib.Quantum.prodState (Cslib.Quantum.ket zero) ψ)
          else
            Cslib.Quantum.prodState (Cslib.Quantum.ket zero) ψ) := by
    ext ⟨b', ⟨a, x⟩⟩
    simp only [singlyCtrlMatrix, toEuclideanCLM_ofLp, Matrix.mulVec, dotProduct,
      Matrix.of_apply, Cslib.Quantum.prodState_apply, Cslib.Quantum.ket_apply]
    rw [Fintype.sum_prod_type]
    rw [Finset.sum_eq_single b]
    · by_cases hb : b' = b
      · subst hb
        by_cases hbi : b' i = true
        · simp [hbi, Matrix.mulVec, dotProduct, Cslib.Quantum.prodState_apply,
            Cslib.Quantum.ket_apply]
        · simp only [↓reduceIte, hbi, one_mul]
          rw [Finset.sum_eq_single (a, x)]
          · simp
          · intro p _ hp; simp [Ne.symm hp]
          · intro h; exact (h (Finset.mem_univ _)).elim
      · simp [hb]
    · intro c _ hc
      exact Finset.sum_eq_zero fun _ _ ↦ by simp [hc]
    · intro h; exact (h (Finset.mem_univ b)).elim
  unfold postselectedCtrlStep
  rw [map_mul, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, hs]
  have hproj : ∀ (Φ : EuclideanSpace ℂ (α × ι)),
      Matrix.toEuclideanCLM (n := (Fin κ → Bool) × (α × ι)) (𝕜 := ℂ)
          ((1 : Matrix (Fin κ → Bool) (Fin κ → Bool) ℂ) ⊗ₖ projZeroOp zero)
          (Cslib.Quantum.prodState (Cslib.Quantum.ket b) Φ) =
        Cslib.Quantum.prodState (Cslib.Quantum.ket b)
          (Matrix.toEuclideanCLM (n := α × ι) (𝕜 := ℂ) (projZeroOp zero) Φ) := by
    intro Φ
    ext ⟨b', p⟩
    simp only [toEuclideanCLM_ofLp, Cslib.Quantum.kronecker_mulVec_prodState,
      Matrix.one_mulVec, Cslib.Quantum.prodState_apply]
  rw [hproj]
  cases hbi : b i
  · simp [projZeroOp_apply, Cslib.Quantum.condState_prodState, Cslib.Quantum.ket_apply]
  · simp [projZeroOp_apply]

/-- Iterated action of `postselectedCtrlStep U zero i ^ m` on
$|b\rangle |\bar{0}\rangle |\psi\rangle$ for any block-encoding unitary $U$ of $M$. -/
private lemma postselectedCtrlStep_pow_apply {κ : ℕ} (U : Matrix.unitaryGroup (α × ι) ℂ)
    (zero : α) (M : Matrix ι ι ℂ)
    (hU : ∀ φ : EuclideanSpace ℂ ι,
      Cslib.Quantum.condState zero
          (Matrix.toEuclideanCLM (n := α × ι) (𝕜 := ℂ) (U : Matrix (α × ι) (α × ι) ℂ)
            (Cslib.Quantum.prodState (Cslib.Quantum.ket zero) φ)) =
        Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) M φ)
    (i : Fin κ) (m : ℕ) (b : Fin κ → Bool) (ψ : EuclideanSpace ℂ ι) :
    Matrix.toEuclideanCLM (n := (Fin κ → Bool) × (α × ι)) (𝕜 := ℂ)
        (postselectedCtrlStep U zero i ^ m)
        (Cslib.Quantum.prodState (Cslib.Quantum.ket b)
          (Cslib.Quantum.prodState (Cslib.Quantum.ket zero) ψ)) =
      Cslib.Quantum.prodState (Cslib.Quantum.ket b)
        (Cslib.Quantum.prodState (Cslib.Quantum.ket zero)
          (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) (M ^ (if b i then m else 0)) ψ)) := by
  induction m with
  | zero =>
    simp
  | succ m ih =>
    rw [pow_succ', map_mul, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, ih,
      postselectedCtrlStep_apply_zero]
    cases hbi : b i
    · simp
    · simp only [↓reduceIte, hU]
      rw [pow_succ', map_mul, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply]

/-- Single-step action of `postselectedCtrlStep U zero i` on
$|b\rangle |\bar{0}\rangle |\psi\rangle$ for any block-encoding unitary $U$ of $M$. -/
theorem postselectedCtrlStep_apply_ket_of_blockEncoding {κ : ℕ}
    (U : Matrix.unitaryGroup (α × ι) ℂ) (zero : α) (M : Matrix ι ι ℂ)
    (hU : ∀ φ : EuclideanSpace ℂ ι,
      Cslib.Quantum.condState zero
          (Matrix.toEuclideanCLM (n := α × ι) (𝕜 := ℂ) (U : Matrix (α × ι) (α × ι) ℂ)
            (Cslib.Quantum.prodState (Cslib.Quantum.ket zero) φ)) =
        Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) M φ)
    (i : Fin κ) (b : Fin κ → Bool) (ψ : EuclideanSpace ℂ ι) :
    Matrix.toEuclideanCLM (n := (Fin κ → Bool) × (α × ι)) (𝕜 := ℂ)
        (postselectedCtrlStep U zero i)
        (Cslib.Quantum.prodState (Cslib.Quantum.ket b)
          (Cslib.Quantum.prodState (Cslib.Quantum.ket zero) ψ)) =
      Cslib.Quantum.prodState (Cslib.Quantum.ket b)
        (Cslib.Quantum.prodState (Cslib.Quantum.ket zero)
          (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) (M ^ (if b i then 1 else 0)) ψ)) := by
  simpa using postselectedCtrlStep_pow_apply U zero M hU i 1 b ψ

/-- Eq. (10) (`equation:selectVtilde`, `main.tex:191`) for any block-encoding unitary $U$ of $M$:
`selectVtildeOp U zero κ` maps $|b\rangle_k |\bar{0}\rangle_\ell |\psi\rangle$ to
$|b\rangle_k |\bar{0}\rangle_\ell (M^{\mathrm{bitsToNat}\,b} |\psi\rangle)$. -/
theorem selectVtildeOp_apply_ket_of_blockEncoding (U : Matrix.unitaryGroup (α × ι) ℂ)
    (zero : α) (M : Matrix ι ι ℂ)
    (hU : ∀ φ : EuclideanSpace ℂ ι,
      Cslib.Quantum.condState zero
          (Matrix.toEuclideanCLM (n := α × ι) (𝕜 := ℂ) (U : Matrix (α × ι) (α × ι) ℂ)
            (Cslib.Quantum.prodState (Cslib.Quantum.ket zero) φ)) =
        Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) M φ)
    (κ : ℕ) (b : Fin κ → Bool) (ψ : EuclideanSpace ℂ ι) :
    Matrix.toEuclideanCLM (n := (Fin κ → Bool) × (α × ι)) (𝕜 := ℂ)
        (selectVtildeOp U zero κ)
        (Cslib.Quantum.prodState (Cslib.Quantum.ket b)
          (Cslib.Quantum.prodState (Cslib.Quantum.ket zero) ψ)) =
      Cslib.Quantum.prodState (Cslib.Quantum.ket b)
        (Cslib.Quantum.prodState (Cslib.Quantum.ket zero)
          (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) (M ^ bitsToNat b) ψ)) := by
  have hfold : ∀ (l : List (Fin κ)),
      Matrix.toEuclideanCLM (n := (Fin κ → Bool) × (α × ι)) (𝕜 := ℂ)
          (l.foldl (fun acc i ↦ postselectedCtrlStep U zero i ^ (2 ^ i.val) * acc) 1)
          (Cslib.Quantum.prodState (Cslib.Quantum.ket b)
            (Cslib.Quantum.prodState (Cslib.Quantum.ket zero) ψ)) =
        Cslib.Quantum.prodState (Cslib.Quantum.ket b)
          (Cslib.Quantum.prodState (Cslib.Quantum.ket zero)
            (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ)
              (M ^ (l.map fun i ↦ if b i then 2 ^ i.val else 0).sum) ψ)) := by
    intro l
    induction l using List.reverseRecOn with
    | nil =>
      simp
    | append_singleton l i ih =>
      simp only [List.foldl_append, List.foldl_cons, List.foldl_nil, map_mul,
        ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, ih, List.map_append,
        List.map_cons, List.map_nil, List.sum_append, List.sum_cons, List.sum_nil, add_zero]
      rw [postselectedCtrlStep_pow_apply U zero M hU i (2 ^ i.val) b]
      rw [← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.mul_def, ← map_mul, ← pow_add,
        add_comm]
  unfold selectVtildeOp
  rw [hfold (List.finRange κ)]
  congr 3

/-- Eq. (10) (`equation:selectVtilde`, `main.tex:191`) for $\widetilde{H}$:
$\mathrm{SELECT}(\widetilde{V})$ maps $|b\rangle_k |\bar{0}\rangle_\ell |\psi\rangle$ to
$|b\rangle_k |\bar{0}\rangle_\ell (\widetilde{H}^{\mathrm{bitsToNat}\,b} |\psi\rangle)$. -/
theorem selectVtildeOp_apply_ket {L : ℕ} (H : LCUHamiltonian ι L) (emb : Fin L ↪ α)
    (P : Matrix.unitaryGroup α ℂ) (zero : α)
    (hP : IsPrepareUnitary P zero (prepareVec H.coeff emb))
    (hα : 0 < H.l1Norm) (κ : ℕ) (b : Fin κ → Bool) (ψ : EuclideanSpace ℂ ι) :
    Matrix.toEuclideanCLM (n := (Fin κ → Bool) × (α × ι)) (𝕜 := ℂ)
        (selectVtildeOp (lcuBlockUnitary H emb P) zero κ)
        (Cslib.Quantum.prodState (Cslib.Quantum.ket b)
          (Cslib.Quantum.prodState (Cslib.Quantum.ket zero) ψ)) =
      Cslib.Quantum.prodState (Cslib.Quantum.ket b)
        (Cslib.Quantum.prodState (Cslib.Quantum.ket zero)
          (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ)
            (H.rescaledHamiltonian ^ bitsToNat b) ψ)) :=
  selectVtildeOp_apply_ket_of_blockEncoding (lcuBlockUnitary H emb P) zero H.rescaledHamiltonian
    (lcuBlockUnitary_condState_zero H emb P zero hP hα) κ b ψ

/-- The full shorter-width circuit operator
$\widetilde{W} = (\widetilde{B}^\dagger \otimes I)\,\mathrm{SELECT}(\widetilde{V})\,
(\widetilde{B} \otimes I)$ (`main.tex:180`, Eq. (8) `eq:lcu_W2`), representing the exact
unnormalized state after all $K = 2^\kappa - 1$ mid-circuit $|\bar{0}\rangle_\ell$ postselections
and the final $\widetilde{B}^\dagger$ gate (before measuring the $k$-register). -/
def wTildeOp {κ : ℕ} (Btilde : Matrix.unitaryGroup (Fin κ → Bool) ℂ)
    (U : Matrix.unitaryGroup (α × ι) ℂ) (zero : α) :
    Matrix ((Fin κ → Bool) × (α × ι)) ((Fin κ → Bool) × (α × ι)) ℂ :=
  ((Btilde : Matrix (Fin κ → Bool) (Fin κ → Bool) ℂ)ᴴ ⊗ₖ (1 : Matrix (α × ι) (α × ι) ℂ)) *
    selectVtildeOp U zero κ *
    ((Btilde : Matrix (Fin κ → Bool) (Fin κ → Bool) ℂ) ⊗ₖ (1 : Matrix (α × ι) (α × ι) ℂ))

/-- Exact action of $\mathrm{SELECT}(\widetilde{V})(\widetilde{B} \otimes I)$ on
$|\bar{0}\rangle_k |\bar{0}\rangle_\ell |\psi\rangle$. -/
theorem selectVtildeOp_after_prepare {L : ℕ} (H : LCUHamiltonian ι L) (emb : Fin L ↪ α)
    (P : Matrix.unitaryGroup α ℂ) (zero : α)
    (hP : IsPrepareUnitary P zero (prepareVec H.coeff emb)) (hα : 0 < H.l1Norm)
    (τ : ℝ≥0) (K κ : ℕ) (hK : K < 2 ^ κ)
    (Btilde : Matrix.unitaryGroup (Fin κ → Bool) ℂ)
    (hB : IsPrepareUnitary Btilde (fun _ ↦ false) (taylorPrepareVec H τ K κ hK))
    (ψ : EuclideanSpace ℂ ι) :
    Matrix.toEuclideanCLM (n := (Fin κ → Bool) × (α × ι)) (𝕜 := ℂ)
        (selectVtildeOp (lcuBlockUnitary H emb P) zero κ *
          ((Btilde : Matrix (Fin κ → Bool) (Fin κ → Bool) ℂ) ⊗ₖ (1 : Matrix (α × ι) (α × ι) ℂ)))
        (Cslib.Quantum.prodState (Cslib.Quantum.ket (fun _ ↦ false))
          (Cslib.Quantum.prodState (Cslib.Quantum.ket zero) ψ)) =
      ∑ k ∈ Finset.range (K + 1),
        ((Real.sqrt (H.taylorCoeff τ k / H.taylorL1Norm τ K) : ℝ) : ℂ) •
          Cslib.Quantum.prodState (Cslib.Quantum.ket (natToBits κ k))
            (Cslib.Quantum.prodState (Cslib.Quantum.ket zero)
              (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) (H.rescaledHamiltonian ^ k) ψ)) := by
  have hprep :
      Matrix.toEuclideanCLM (n := (Fin κ → Bool) × (α × ι)) (𝕜 := ℂ)
          ((Btilde : Matrix (Fin κ → Bool) (Fin κ → Bool) ℂ) ⊗ₖ (1 : Matrix (α × ι) (α × ι) ℂ))
          (Cslib.Quantum.prodState (Cslib.Quantum.ket (fun _ ↦ false))
            (Cslib.Quantum.prodState (Cslib.Quantum.ket zero) ψ)) =
        ∑ k ∈ Finset.range (K + 1),
          ((Real.sqrt (H.taylorCoeff τ k / H.taylorL1Norm τ K) : ℝ) : ℂ) •
            Cslib.Quantum.prodState (Cslib.Quantum.ket (natToBits κ k))
              (Cslib.Quantum.prodState (Cslib.Quantum.ket zero) ψ) := by
    ext ⟨b, p⟩
    simp only [toEuclideanCLM_ofLp, Cslib.Quantum.kronecker_mulVec_prodState,
      Matrix.one_mulVec, WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply,
      smul_eq_mul, Cslib.Quantum.prodState_apply, Cslib.Quantum.ket_apply]
    have hBb : ((Btilde : Matrix (Fin κ → Bool) (Fin κ → Bool) ℂ) *ᵥ
        (Cslib.Quantum.ket (fun _ : Fin κ ↦ false)).ofLp) b =
        (taylorPrepareVec H τ K κ hK).ofLp b := by
      simpa [toEuclideanCLM_ofLp] using
        congr_arg (fun v : EuclideanSpace ℂ (Fin κ → Bool) ↦ v.ofLp b) hB.apply_ket
    have hpull :
        ∑ x ∈ Finset.range (K + 1),
            ((Real.sqrt (H.taylorCoeff τ x / H.taylorL1Norm τ K) : ℝ) : ℂ) *
              ((if b = natToBits κ x then (1 : ℂ) else 0) *
                ((if p.1 = zero then (1 : ℂ) else 0) * ψ.ofLp p.2)) =
          (∑ x ∈ Finset.range (K + 1),
              ((Real.sqrt (H.taylorCoeff τ x / H.taylorL1Norm τ K) : ℝ) : ℂ) *
                (if b = natToBits κ x then (1 : ℂ) else 0)) *
            ((if p.1 = zero then (1 : ℂ) else 0) * ψ.ofLp p.2) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun x _ ↦ by ring
    rw [hBb, taylorPrepareVec_apply, hpull]
    congr 1
    by_cases hle : bitsToNat b ≤ K
    · simp only [hle, ↓reduceIte]
      rw [Finset.sum_eq_single (bitsToNat b)]
      · simp [natToBits_bitsToNat b]
      · intro k hk hne
        have hk_lt : k < 2 ^ κ := lt_of_le_of_lt (Nat.le_of_lt_succ (Finset.mem_range.mp hk)) hK
        have hnb : b ≠ natToBits κ k := fun heq ↦ hne (by rw [← bitsToNat_natToBits hk_lt, ← heq])
        simp [hnb]
      · intro hnot; exact (hnot (Finset.mem_range.mpr (Nat.lt_succ_of_le hle))).elim
    · simp only [hle, ↓reduceIte]
      symm
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      have hk_lt : k < 2 ^ κ := lt_of_le_of_lt (Nat.le_of_lt_succ (Finset.mem_range.mp hk)) hK
      have hnb : b ≠ natToBits κ k := fun heq ↦ hle (by
        have : bitsToNat b = k := by rw [heq, bitsToNat_natToBits hk_lt]
        rw [this]; exact Nat.le_of_lt_succ (Finset.mem_range.mp hk))
      simp [hnb]
  rw [map_mul, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, hprep, map_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [map_smul, selectVtildeOp_apply_ket H emb P zero hP hα κ (natToBits κ k) ψ]
  have hk_lt : k < 2 ^ κ := lt_of_le_of_lt (Nat.le_of_lt_succ (Finset.mem_range.mp hk)) hK
  rw [bitsToNat_natToBits hk_lt]

/-- Postselecting the $k$-register of
$\widetilde{W}|\bar{0}\rangle_k |\bar{0}\rangle_\ell |\psi\rangle$
onto $|\bar{0}\rangle_k$ yields $\frac{1}{\|\widetilde{\beta}\|_1} |\bar{0}\rangle_\ell \otimes
U_{\tau, K} |\psi\rangle$ (`main.tex:271, 276`). -/
theorem wTildeOp_condState_zero {L : ℕ} (H : LCUHamiltonian ι L) (emb : Fin L ↪ α)
    (P : Matrix.unitaryGroup α ℂ) (zero : α)
    (hP : IsPrepareUnitary P zero (prepareVec H.coeff emb)) (hα : 0 < H.l1Norm)
    (τ : ℝ≥0) (K κ : ℕ) (hK : K < 2 ^ κ)
    (Btilde : Matrix.unitaryGroup (Fin κ → Bool) ℂ)
    (hB : IsPrepareUnitary Btilde (fun _ ↦ false) (taylorPrepareVec H τ K κ hK))
    (ψ : EuclideanSpace ℂ ι) :
    Cslib.Quantum.condState (fun _ : Fin κ ↦ false)
        (Matrix.toEuclideanCLM (n := (Fin κ → Bool) × (α × ι)) (𝕜 := ℂ)
          (wTildeOp Btilde (lcuBlockUnitary H emb P) zero)
          (Cslib.Quantum.prodState (Cslib.Quantum.ket (fun _ ↦ false))
            (Cslib.Quantum.prodState (Cslib.Quantum.ket zero) ψ))) =
      ((H.taylorL1Norm τ K)⁻¹ : ℂ) •
        Cslib.Quantum.prodState (Cslib.Quantum.ket zero)
          (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) (H.truncatedTaylor τ K) ψ) := by
  have hmid := selectVtildeOp_after_prepare H emb P zero hP hα τ K κ hK Btilde hB ψ
  have hstep :
      Matrix.toEuclideanCLM (n := (Fin κ → Bool) × (α × ι)) (𝕜 := ℂ)
          (wTildeOp Btilde (lcuBlockUnitary H emb P) zero)
          (Cslib.Quantum.prodState (Cslib.Quantum.ket (fun _ ↦ false))
            (Cslib.Quantum.prodState (Cslib.Quantum.ket zero) ψ)) =
        Matrix.toEuclideanCLM (n := (Fin κ → Bool) × (α × ι)) (𝕜 := ℂ)
          ((Btilde : Matrix (Fin κ → Bool) (Fin κ → Bool) ℂ)ᴴ ⊗ₖ (1 : Matrix (α × ι) (α × ι) ℂ))
          (∑ k ∈ Finset.range (K + 1),
            ((Real.sqrt (H.taylorCoeff τ k / H.taylorL1Norm τ K) : ℝ) : ℂ) •
              Cslib.Quantum.prodState (Cslib.Quantum.ket (natToBits κ k))
                (Cslib.Quantum.prodState (Cslib.Quantum.ket zero)
                  (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) (H.rescaledHamiltonian ^ k) ψ))) := by
    unfold wTildeOp
    rw [Matrix.mul_assoc, map_mul, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
      hmid]
  rw [hstep, map_sum, map_sum]
  ext ⟨a, i⟩
  simp only [WithLp.ofLp_sum, Finset.sum_apply, Cslib.Quantum.condState_apply,
    WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, Cslib.Quantum.prodState_apply]
  have hterm : ∀ k ∈ Finset.range (K + 1),
      (Matrix.toEuclideanCLM (n := (Fin κ → Bool) × (α × ι)) (𝕜 := ℂ)
          ((Btilde : Matrix (Fin κ → Bool) (Fin κ → Bool) ℂ)ᴴ ⊗ₖ (1 : Matrix (α × ι) (α × ι) ℂ))
          (((Real.sqrt (H.taylorCoeff τ k / H.taylorL1Norm τ K) : ℝ) : ℂ) •
            Cslib.Quantum.prodState (Cslib.Quantum.ket (natToBits κ k))
              (Cslib.Quantum.prodState (Cslib.Quantum.ket zero)
                (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) (H.rescaledHamiltonian ^ k) ψ)))).ofLp
          ((fun _ ↦ false), (a, i)) =
        ((H.taylorL1Norm τ K : ℂ)⁻¹) *
          ((Cslib.Quantum.ket zero).ofLp a *
            ((H.taylorCoeff τ k : ℂ) *
              (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) (H.rescaledHamiltonian ^ k) ψ).ofLp i)) := by
    intro k hk
    have hk_le : k ≤ K := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
    have hk_lt : k < 2 ^ κ := lt_of_le_of_lt hk_le hK
    rw [map_smul, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
    simp only [toEuclideanCLM_ofLp, Cslib.Quantum.kronecker_mulVec_prodState,
      Matrix.one_mulVec, Cslib.Quantum.prodState_apply]
    have hBstar :
        ((Btilde : Matrix (Fin κ → Bool) (Fin κ → Bool) ℂ)ᴴ *ᵥ
            (Cslib.Quantum.ket (natToBits κ k)).ofLp) (fun _ ↦ false) =
          ((Real.sqrt (H.taylorCoeff τ k / H.taylorL1Norm τ K) : ℝ) : ℂ) := by
      simp only [Matrix.mulVec, dotProduct, Cslib.Quantum.ket_apply, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      rw [hB.conjTranspose_entry_eq (natToBits κ k), taylorPrepareVec_apply,
        bitsToNat_natToBits hk_lt]
      simp only [hk_le, ↓reduceIte, Complex.star_def, Complex.conj_ofReal]
    rw [hBstar]
    have hsq :
        ((Real.sqrt (H.taylorCoeff τ k / H.taylorL1Norm τ K) : ℝ) : ℂ) *
            ((Real.sqrt (H.taylorCoeff τ k / H.taylorL1Norm τ K) : ℝ) : ℂ) =
          (H.taylorCoeff τ k : ℂ) * ((H.taylorL1Norm τ K : ℂ)⁻¹) := by
      rw [← Complex.ofReal_mul,
        Real.mul_self_sqrt (div_nonneg (H.taylorCoeff_nonneg τ k)
          (le_of_lt (H.taylorL1Norm_pos τ K))), div_eq_mul_inv]
      push_cast; rfl
    calc
      ((Real.sqrt (H.taylorCoeff τ k / H.taylorL1Norm τ K) : ℝ) : ℂ) *
          (((Real.sqrt (H.taylorCoeff τ k / H.taylorL1Norm τ K) : ℝ) : ℂ) *
            ((Cslib.Quantum.ket zero).ofLp a *
              (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) (H.rescaledHamiltonian ^ k) ψ).ofLp i))
        = (((Real.sqrt (H.taylorCoeff τ k / H.taylorL1Norm τ K) : ℝ) : ℂ) *
            ((Real.sqrt (H.taylorCoeff τ k / H.taylorL1Norm τ K) : ℝ) : ℂ)) *
            ((Cslib.Quantum.ket zero).ofLp a *
              (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) (H.rescaledHamiltonian ^ k) ψ).ofLp i) := by
          ring
      _ = ((H.taylorL1Norm τ K : ℂ)⁻¹) *
            ((Cslib.Quantum.ket zero).ofLp a *
              ((H.taylorCoeff τ k : ℂ) *
                (Matrix.toEuclideanCLM (n := ι) (𝕜 :=
                  ℂ) (H.rescaledHamiltonian ^ k) ψ).ofLp i)) := by
          rw [hsq]; ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, ← Finset.mul_sum]
  congr 2
  rw [H.truncatedTaylor_eq_sum]
  simp only [map_sum, FunLike.coe_sum, Finset.sum_apply, WithLp.ofLp_sum, map_smul,
    FunLike.coe_smul, Pi.smul_apply, WithLp.ofLp_smul, smul_eq_mul]

/-- Exact probability $p_{\mathrm{mid}}$ of passing all $K$ mid-circuit $|\bar{0}\rangle_\ell$
postselections in $\widetilde{W}$:
$p_{\mathrm{mid}} = \sum_{k=0}^K \frac{\widetilde{\beta}_k}{\|\widetilde{\beta}\|_1}
\|\widetilde{H}^k |\psi\rangle\|^2$. -/
theorem wTildeOp_midCircuitProb {L : ℕ} (H : LCUHamiltonian ι L) (emb : Fin L ↪ α)
    (P : Matrix.unitaryGroup α ℂ) (zero : α)
    (hP : IsPrepareUnitary P zero (prepareVec H.coeff emb)) (hα : 0 < H.l1Norm)
    (τ : ℝ≥0) (K κ : ℕ) (hK : K < 2 ^ κ)
    (Btilde : Matrix.unitaryGroup (Fin κ → Bool) ℂ)
    (hB : IsPrepareUnitary Btilde (fun _ ↦ false) (taylorPrepareVec H τ K κ hK))
    (ψ : EuclideanSpace ℂ ι) :
    ‖Matrix.toEuclideanCLM (n := (Fin κ → Bool) × (α × ι)) (𝕜 := ℂ)
        (wTildeOp Btilde (lcuBlockUnitary H emb P) zero)
        (Cslib.Quantum.prodState (Cslib.Quantum.ket (fun _ ↦ false))
          (Cslib.Quantum.prodState (Cslib.Quantum.ket zero) ψ))‖ ^ 2 =
      ∑ k ∈ Finset.range (K + 1),
        (H.taylorCoeff τ k / H.taylorL1Norm τ K) *
          ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) (H.rescaledHamiltonian ^ k) ψ‖ ^ 2 := by
  have hmid := selectVtildeOp_after_prepare H emb P zero hP hα τ K κ hK Btilde hB ψ
  have hunit : ((Btilde : Matrix (Fin κ → Bool) (Fin κ → Bool) ℂ)ᴴ ⊗ₖ
      (1 : Matrix (α × ι) (α × ι) ℂ)) ∈
      Matrix.unitaryGroup ((Fin κ → Bool) × (α × ι)) ℂ := by
    have hcoe : (unitaryKronecker (star Btilde) (1 : Matrix.unitaryGroup (α × ι) ℂ) :
        Matrix ((Fin κ → Bool) × (α × ι)) ((Fin κ → Bool) × (α × ι)) ℂ) =
        (Btilde : Matrix (Fin κ → Bool) (Fin κ → Bool) ℂ)ᴴ ⊗ₖ
          (1 : Matrix (α × ι) (α × ι) ℂ) := by
      rw [unitaryKronecker_coe, Submonoid.coe_one]
      rfl
    rw [← hcoe]
    exact (unitaryKronecker (star Btilde) (1 : Matrix.unitaryGroup (α × ι) ℂ)).2
  unfold wTildeOp
  rw [Matrix.mul_assoc, map_mul, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
    (Matrix.mem_unitaryGroup_iff_forall_norm_toEuclideanCLM _).mp hunit, hmid]
  rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
  have hcoord : ∀ b : Fin κ → Bool,
      ∑ p : α × ι,
          ‖(∑ k ∈ Finset.range (K + 1),
              ((Real.sqrt (H.taylorCoeff τ k / H.taylorL1Norm τ K) : ℝ) : ℂ) •
                Cslib.Quantum.prodState (Cslib.Quantum.ket (natToBits κ k))
                  (Cslib.Quantum.prodState (Cslib.Quantum.ket zero)
                    (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) (H.rescaledHamiltonian ^ k) ψ))).ofLp
            (b, p)‖ ^ 2 =
        if bitsToNat b ≤ K then
          (H.taylorCoeff τ (bitsToNat b) / H.taylorL1Norm τ K) *
            ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ)
              (H.rescaledHamiltonian ^ bitsToNat b) ψ‖ ^ 2
        else 0 := by
    intro b
    by_cases hle : bitsToNat b ≤ K
    · simp only [hle, ↓reduceIte]
      have hentry : ∀ p : α × ι,
          (∑ k ∈ Finset.range (K + 1),
              ((Real.sqrt (H.taylorCoeff τ k / H.taylorL1Norm τ K) : ℝ) : ℂ) •
                Cslib.Quantum.prodState (Cslib.Quantum.ket (natToBits κ k))
                  (Cslib.Quantum.prodState (Cslib.Quantum.ket zero)
                    (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) (H.rescaledHamiltonian ^ k) ψ))).ofLp
            (b, p) =
          ((Real.sqrt (H.taylorCoeff τ (bitsToNat b) / H.taylorL1Norm τ K) : ℝ) : ℂ) *
            (Cslib.Quantum.prodState (Cslib.Quantum.ket zero)
              (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ)
                (H.rescaledHamiltonian ^ bitsToNat b) ψ)).ofLp p := by
        intro p
        simp only [WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
          Cslib.Quantum.prodState_apply, Cslib.Quantum.ket_apply]
        rw [Finset.sum_eq_single (bitsToNat b)]
        · simp [natToBits_bitsToNat b]
        · intro k hk hne
          have hk_lt : k < 2 ^ κ := lt_of_le_of_lt (Nat.le_of_lt_succ (Finset.mem_range.mp hk)) hK
          have hnb : b ≠ natToBits κ k := fun heq ↦ hne (by rw [← bitsToNat_natToBits hk_lt, ← heq])
          simp [hnb]
        · intro hnot; exact (hnot (Finset.mem_range.mpr (Nat.lt_succ_of_le hle))).elim
      simp_rw [hentry, norm_mul, mul_pow, Complex.norm_real,
        Real.norm_of_nonneg (Real.sqrt_nonneg _),
        Real.sq_sqrt (div_nonneg (H.taylorCoeff_nonneg τ _) (le_of_lt (H.taylorL1Norm_pos τ K))),
        ← Finset.mul_sum, ← EuclideanSpace.norm_sq_eq, Cslib.Quantum.norm_prodState,
        Cslib.Quantum.norm_ket, one_mul]
    · simp only [hle, ↓reduceIte]
      refine Finset.sum_eq_zero fun p _ ↦ ?_
      have hz :
          (∑ k ∈ Finset.range (K + 1),
              ((Real.sqrt (H.taylorCoeff τ k / H.taylorL1Norm τ K) : ℝ) : ℂ) •
                Cslib.Quantum.prodState (Cslib.Quantum.ket (natToBits κ k))
                  (Cslib.Quantum.prodState (Cslib.Quantum.ket zero)
                    (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) (H.rescaledHamiltonian ^ k) ψ))).ofLp
            (b, p) = 0 := by
        simp only [WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
          Cslib.Quantum.prodState_apply, Cslib.Quantum.ket_apply]
        refine Finset.sum_eq_zero fun k hk ↦ ?_
        have hk_lt : k < 2 ^ κ := lt_of_le_of_lt (Nat.le_of_lt_succ (Finset.mem_range.mp hk)) hK
        have hnb : b ≠ natToBits κ k := fun heq ↦ hle (by
          have : bitsToNat b = k := by rw [heq, bitsToNat_natToBits hk_lt]
          rw [this]; exact Nat.le_of_lt_succ (Finset.mem_range.mp hk))
        simp [hnb]
      rw [hz]
      simp
  simp_rw [hcoord]
  have hsub :
      ∑ b ∈ (Finset.range (K + 1)).image (natToBits κ),
          (if bitsToNat b ≤ K then
            (H.taylorCoeff τ (bitsToNat b) / H.taylorL1Norm τ K) *
              ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ)
                (H.rescaledHamiltonian ^ bitsToNat b) ψ‖ ^ 2
          else 0) =
        ∑ b : Fin κ → Bool,
          (if bitsToNat b ≤ K then
            (H.taylorCoeff τ (bitsToNat b) / H.taylorL1Norm τ K) *
              ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ)
                (H.rescaledHamiltonian ^ bitsToNat b) ψ‖ ^ 2
          else 0) := by
    refine Finset.sum_subset (Finset.subset_univ _) fun b _ hb_not ↦ ?_
    have hnot : ¬bitsToNat b ≤ K := fun hle ↦
      hb_not (Finset.mem_image.mpr ⟨bitsToNat b, Finset.mem_range.mpr (Nat.lt_succ_of_le hle),
        natToBits_bitsToNat b⟩)
    simp [hnot]
  rw [← hsub, Finset.sum_image]
  · refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk_le : k ≤ K := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
    have hk_lt : k < 2 ^ κ := lt_of_le_of_lt hk_le hK
    rw [bitsToNat_natToBits hk_lt]
    simp only [hk_le, ↓reduceIte]
  · intro k₁ hk₁ k₂ hk₂ heq
    have h1 := bitsToNat_natToBits (κ := κ) (k := k₁)
      (lt_of_le_of_lt (Nat.le_of_lt_succ (Finset.mem_coe.mp hk₁ |> Finset.mem_range.mp)) hK)
    have h2 := bitsToNat_natToBits (κ := κ) (k := k₂)
      (lt_of_le_of_lt (Nat.le_of_lt_succ (Finset.mem_coe.mp hk₂ |> Finset.mem_range.mp)) hK)
    rw [← h1, ← h2, heq]

/-- Eq. (12) (`main.tex:271`): orthogonal decomposition of the unnormalized postselected state
$\widetilde{W}|\bar{0}\rangle_k |\bar{0}\rangle_\ell |\psi\rangle$ into the $|\bar{0}\rangle_k$
signal branch $\frac{1}{\|\widetilde{\beta}\|_1} |\bar{0}\rangle_k |\bar{0}\rangle_\ell
U_{\tau, K} |\psi\rangle$ and a state $|\perp\rangle$ orthogonal to $|\bar{0}\rangle_k$
($\mathrm{condState}\, \bar{0}_k\, |\perp\rangle = 0$). -/
theorem wTildeOp_state_decomp {L : ℕ} (H : LCUHamiltonian ι L) (emb : Fin L ↪ α)
    (P : Matrix.unitaryGroup α ℂ) (zero : α)
    (hP : IsPrepareUnitary P zero (prepareVec H.coeff emb)) (hα : 0 < H.l1Norm)
    (τ : ℝ≥0) (K κ : ℕ) (hK : K < 2 ^ κ)
    (Btilde : Matrix.unitaryGroup (Fin κ → Bool) ℂ)
    (hB : IsPrepareUnitary Btilde (fun _ ↦ false) (taylorPrepareVec H τ K κ hK))
    (ψ : EuclideanSpace ℂ ι) :
    let Φ := Matrix.toEuclideanCLM (n := (Fin κ → Bool) × (α × ι)) (𝕜 := ℂ)
      (wTildeOp Btilde (lcuBlockUnitary H emb P) zero)
      (Cslib.Quantum.prodState (Cslib.Quantum.ket (fun _ ↦ false))
        (Cslib.Quantum.prodState (Cslib.Quantum.ket zero) ψ))
    let sig := ((H.taylorL1Norm τ K : ℂ)⁻¹) •
      Cslib.Quantum.prodState (Cslib.Quantum.ket (fun _ ↦ false))
        (Cslib.Quantum.prodState (Cslib.Quantum.ket zero)
          (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) (H.truncatedTaylor τ K) ψ))
    ∃ perp : EuclideanSpace ℂ ((Fin κ → Bool) × (α × ι)),
      Cslib.Quantum.condState (fun _ : Fin κ ↦ false) perp = 0 ∧
      Φ = sig + ((Real.sqrt (1 - (H.taylorL1Norm τ K)⁻¹ ^ 2) : ℝ) : ℂ) • perp := by
  intro Φ sig
  have hcond : Cslib.Quantum.condState (fun _ : Fin κ ↦ false) Φ =
      Cslib.Quantum.condState (fun _ : Fin κ ↦ false) sig := by
    rw [wTildeOp_condState_zero H emb P zero hP hα τ K κ hK Btilde hB ψ]
    ext p
    simp [sig, Cslib.Quantum.condState_apply, Cslib.Quantum.prodState_apply,
      Cslib.Quantum.ket_apply]
  let rem : EuclideanSpace ℂ ((Fin κ → Bool) × (α × ι)) := Φ - sig
  have hrem_orth : Cslib.Quantum.condState (fun _ : Fin κ ↦ false) rem = 0 := by
    ext p
    simp only [rem, Cslib.Quantum.condState_apply, WithLp.ofLp_sub, Pi.sub_apply,
      WithLp.ofLp_zero, Pi.zero_apply]
    have hp := congr_arg (fun v : EuclideanSpace ℂ (α × ι) ↦ v.ofLp p) hcond
    simp only [Cslib.Quantum.condState_apply] at hp
    rw [hp, sub_self]
  by_cases h1 : H.taylorL1Norm τ K = 1
  · -- When `‖β̃‖₁ = 1`, `rem = 0` because `‖Φ‖² = ‖sig‖²`!
    have hnorm_Φ : ‖Φ‖ ^ 2 = ‖Matrix.toEuclideanCLM (n := ι) (𝕜 :=
      ℂ) (H.truncatedTaylor τ K) ψ‖ ^ 2 := by
      have hmid := wTildeOp_midCircuitProb H emb P zero hP hα τ K κ hK Btilde hB ψ
      have hzero_tail : ∀ k ∈ Finset.range (K + 1), k ≠ 0 → H.taylorCoeff τ k = 0 := by
        intro k hk hne
        have hsum_eq : ∑ j ∈ Finset.range (K + 1), H.taylorCoeff τ j = 1 := by
          rw [← H.taylorL1Norm_eq_sum]; exact h1
        have h0mem : (0 : ℕ) ∈ Finset.range (K + 1) := Finset.mem_range.mpr (Nat.succ_pos K)
        have herase := Finset.add_sum_erase (Finset.range (K + 1)) (H.taylorCoeff τ) h0mem
        rw [H.taylorCoeff_zero, hsum_eq] at herase
        have hrest_zero : ∑ j ∈ (Finset.range (K + 1)).erase 0, H.taylorCoeff τ j = 0 := by linarith
        exact (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ H.taylorCoeff_nonneg τ j).mp hrest_zero
          k (Finset.mem_erase.mpr ⟨hne, hk⟩)
      have htrunc : H.truncatedTaylor τ K = 1 := by
        rw [H.truncatedTaylor_eq_sum, Finset.sum_eq_single 0]
        · simp
        · intro k hk hne; simp [hzero_tail k hk hne]
        · intro h; exact (h (Finset.mem_range.mpr (Nat.succ_pos K))).elim
      rw [hmid, htrunc, map_one, one_apply_eq_self, Finset.sum_eq_single 0]
      · simp [h1]
      · intro k hk hne; simp [hzero_tail k hk hne]
      · intro h; exact (h (Finset.mem_range.mpr (Nat.succ_pos K))).elim
    have hnorm_sig : ‖sig‖ ^ 2 =
        ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) (H.truncatedTaylor τ K) ψ‖ ^ 2 := by
      simp [sig, h1, Cslib.Quantum.norm_prodState, Cslib.Quantum.norm_ket]
    have hpyth : ‖Φ‖ ^ 2 = ‖sig‖ ^ 2 + ‖rem‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun ⟨b, p⟩ _ ↦ ?_
      by_cases hb : b = fun _ ↦ false
      · subst hb
        have hr0 : rem.ofLp (fun _ ↦ false, p) = 0 := by
          simpa [Cslib.Quantum.condState_apply] using
            congr_arg (fun v : EuclideanSpace ℂ (α × ι) ↦ v.ofLp p) hrem_orth
        have hEq : Φ.ofLp (fun _ ↦ false, p) = sig.ofLp (fun _ ↦ false, p) := sub_eq_zero.mp hr0
        rw [hr0, hEq]
        simp
      · have hs0 : sig.ofLp (b, p) = 0 := by
          simp [sig, Cslib.Quantum.prodState_apply, Cslib.Quantum.ket_apply, hb]
        simp [rem, hs0]
    have hrem0 : rem = 0 := by
      have hsq0 : ‖rem‖ ^ 2 = 0 := by linarith
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
    refine ⟨0, map_zero _, ?_⟩
    simp only [smul_zero, add_zero]
    exact sub_eq_zero.mp hrem0
  · have hgt : 1 < H.taylorL1Norm τ K := lt_of_le_of_ne (H.one_le_taylorL1Norm τ K) (Ne.symm h1)
    have hinv_lt : (H.taylorL1Norm τ K)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hgt
    have hinv_nn : 0 ≤ (H.taylorL1Norm τ K)⁻¹ := inv_nonneg.mpr (le_of_lt (H.taylorL1Norm_pos τ K))
    have hrad_pos : 0 < 1 - (H.taylorL1Norm τ K)⁻¹ ^ 2 := by nlinarith
    set c : ℝ := Real.sqrt (1 - (H.taylorL1Norm τ K)⁻¹ ^ 2)
    have hc_pos : 0 < c := Real.sqrt_pos.mpr hrad_pos
    have hc_ne : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hc_pos)
    refine ⟨((c : ℂ)⁻¹) • rem, ?_, ?_⟩
    · rw [map_smul, hrem_orth, smul_zero]
    · rw [smul_smul, mul_inv_cancel₀ hc_ne, one_smul]
      simp [rem]

/-- Eq. (13) (`eq:success_probability_U`, `main.tex:278`): the total success probability
$p_{\widetilde{W}}$ of passing all $K$ mid-circuit $|\bar{0}\rangle_\ell$ postselections and then
projecting the $k$-register onto $|\bar{0}\rangle_k$ equals
$\|U_{\tau, K} |\psi\rangle\|^2 / \|\widetilde{\beta}\|_1^2$. -/
theorem wTildeOp_successProb {L : ℕ} (H : LCUHamiltonian ι L) (emb : Fin L ↪ α)
    (P : Matrix.unitaryGroup α ℂ) (zero : α)
    (hP : IsPrepareUnitary P zero (prepareVec H.coeff emb)) (hα : 0 < H.l1Norm)
    (τ : ℝ≥0) (K κ : ℕ) (hK : K < 2 ^ κ)
    (Btilde : Matrix.unitaryGroup (Fin κ → Bool) ℂ)
    (hB : IsPrepareUnitary Btilde (fun _ ↦ false) (taylorPrepareVec H τ K κ hK))
    (ψ : EuclideanSpace ℂ ι) :
    Cslib.Quantum.measureProb
        (Matrix.toEuclideanCLM (n := (Fin κ → Bool) × (α × ι)) (𝕜 := ℂ)
          (wTildeOp Btilde (lcuBlockUnitary H emb P) zero)
          (Cslib.Quantum.prodState (Cslib.Quantum.ket (fun _ ↦ false))
            (Cslib.Quantum.prodState (Cslib.Quantum.ket zero) ψ)))
        (Finset.univ.filter fun p : (Fin κ → Bool) × (α × ι) ↦ p.1 = fun _ ↦ false) =
      ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) (H.truncatedTaylor τ K) ψ‖ ^ 2 /
        H.taylorL1Norm τ K ^ 2 := by
  rw [← Cslib.Quantum.norm_condState_sq,
    wTildeOp_condState_zero H emb P zero hP hα τ K κ hK Btilde hB ψ,
    norm_smul, norm_inv, Complex.norm_real,
    Real.norm_of_nonneg (le_of_lt (H.taylorL1Norm_pos τ K)),
    Cslib.Quantum.norm_prodState, Cslib.Quantum.norm_ket, one_mul, mul_pow, inv_pow,
    div_eq_inv_mul]

/-- Eq. (13) (`eq:success_probability_U`) in Dirac inner-product form:
$p_{\widetilde{W}} = \frac{\langle \psi | U_{\tau, K}^\dagger U_{\tau, K} | \psi \rangle}
{\|\widetilde{\beta}\|_1^2}$. -/
theorem wTildeOp_successProb_eq_inner {L : ℕ} (H : LCUHamiltonian ι L) (emb : Fin L ↪ α)
    (P : Matrix.unitaryGroup α ℂ) (zero : α)
    (hP : IsPrepareUnitary P zero (prepareVec H.coeff emb)) (hα : 0 < H.l1Norm)
    (τ : ℝ≥0) (K κ : ℕ) (hK : K < 2 ^ κ)
    (Btilde : Matrix.unitaryGroup (Fin κ → Bool) ℂ)
    (hB : IsPrepareUnitary Btilde (fun _ ↦ false) (taylorPrepareVec H τ K κ hK))
    (ψ : EuclideanSpace ℂ ι) :
    ((Cslib.Quantum.measureProb
        (Matrix.toEuclideanCLM (n := (Fin κ → Bool) × (α × ι)) (𝕜 := ℂ)
          (wTildeOp Btilde (lcuBlockUnitary H emb P) zero)
          (Cslib.Quantum.prodState (Cslib.Quantum.ket (fun _ ↦ false))
            (Cslib.Quantum.prodState (Cslib.Quantum.ket zero) ψ)))
        (Finset.univ.filter fun p : (Fin κ → Bool) × (α × ι) ↦ p.1 = fun _ ↦ false) : ℝ) : ℂ) =
      inner ℂ ψ
          (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ)
            ((H.truncatedTaylor τ K)ᴴ * H.truncatedTaylor τ K) ψ) /
        ((H.taylorL1Norm τ K : ℂ) ^ 2) := by
  rw [wTildeOp_successProb H emb P zero hP hα τ K κ hK Btilde hB ψ,
    Complex.ofReal_div, norm_sq_toEuclideanCLM_eq_inner, Complex.ofReal_pow]

end ShorterWidthCircuit

end Papers.arxiv_2511_09461
