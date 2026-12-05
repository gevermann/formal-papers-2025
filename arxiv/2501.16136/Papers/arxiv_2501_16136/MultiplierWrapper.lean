module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vivien Vandaele, "Quantum binary field
   multiplication with subquadratic Toffoli gate count and low space-time cost",
   arXiv:2501.16136, https://arxiv.org/abs/2501.16136. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2501_16136.Subquadratic
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Generic Multiplier Wrapper, Slice Embeddings, and Asymptotic Bounds

This module provides the shared infrastructure used by the Section 3.2 linear-depth multiplier
(`LinearDepth.lean`) and the Section 4 logarithmic-depth multipliers (`LogPhase.lean`,
`LogDepth.lean`):

1. `buildMultiplierFromPhase`: wraps any pure-CNOT reduction circuit `Qcirc` computing
   `c' = (Qᵀ c, 0)` and any power-of-two recursive phase circuit `Ph` computing
   `(-1)^(g(a, b, c) + h(a, b, c'))` via Hadamard conjugation and Theorem 2 zero-gate wire-routing
   padding (`multPhaseEmb`).
2. `sliceEmb` and `callSliceEmb`: contiguous wire-slice and five-block recursive-call embeddings
   with one-line disjointness and evaluation lemmas.
3. Exact real-valued bounds `three_pow_clog_two_le`, `clog_two_le_logb_add_one`, and the Table 1
   subquadratic Toffoli complexity bound `isBigO_subquadratic_toffoli`.

## Main definitions

* `Papers.arxiv_2501_16136.multQubits`, `multEmbA`, `multEmbB`, `multEmbC`, `multEmbC'`,
  `multInitState`, `multMidState`, `multPhaseEmb`: padded multiplier wire layout.
* `Papers.arxiv_2501_16136.buildMultiplierFromPhase`: generic `{H, CNOT, CCZ}` multiplier
  wrapper.
* `Papers.arxiv_2501_16136.sliceEmb`, `callSliceEmb`: contiguous register-slice embeddings.
* `Papers.arxiv_2501_16136.subquadraticToffoliBound`: `3 ^ Nat.clog 2 n`.

## Main results

* `Papers.arxiv_2501_16136.eval_buildMultiplierFromPhase_ket`, `depth_buildMultiplierFromPhase`,
  `cczCount_buildMultiplierFromPhase`: exact correctness and resource accounting of the multiplier
  wrapper.
* `Papers.arxiv_2501_16136.isBigO_subquadratic_toffoli`: `3 ^ ⌈log₂ n⌉ = O(n^{log₂ 3})`.
-/

public section

namespace Papers.arxiv_2501_16136

open Cslib.Quantum Cslib.BitString Matrix Polynomial Finset Filter Asymptotics

/-! ### Generic Multiplier Wrapper for Power-of-Two Phase Circuits -/

/-- Total qubit count of a padded multiplier built from a power-of-two phase circuit using
`phaseAnc` internal ancillas: `3n` input/output wires, `n` wires for `c' = (Qᵀ c, 0)`,
`3 * 2^(⌈log₂ n⌉)` padding wires, and `phaseAnc` phase ancillas. -/
@[expose] def multQubits (n phaseAnc : ℕ) : ℕ :=
  4 * n + 3 * 2 ^ Nat.clog 2 n + phaseAnc

theorem multQubits_eq (n phaseAnc : ℕ) :
    multQubits n phaseAnc = 4 * n + 3 * 2 ^ Nat.clog 2 n + phaseAnc := by rfl

/-- Input register `A` embedding (`0 .. n-1`) into `multQubits n phaseAnc`. -/
def multEmbA (n phaseAnc : ℕ) : Fin n ↪ Fin (multQubits n phaseAnc) :=
  ⟨fun i ↦ ⟨i, by unfold multQubits; omega⟩,
    fun _ _ h ↦ Fin.ext (by simpa using congr_arg Fin.val h)⟩

/-- Input register `B` embedding (`n .. 2n-1`) into `multQubits n phaseAnc`. -/
def multEmbB (n phaseAnc : ℕ) : Fin n ↪ Fin (multQubits n phaseAnc) :=
  ⟨fun i ↦ ⟨n + i, by unfold multQubits; omega⟩,
    fun _ _ h ↦ Fin.ext (by have := congr_arg Fin.val h; dsimp at this; omega)⟩

/-- Output/target register `C` embedding (`2n .. 3n-1`) into `multQubits n phaseAnc`. -/
def multEmbC (n phaseAnc : ℕ) : Fin n ↪ Fin (multQubits n phaseAnc) :=
  ⟨fun i ↦ ⟨2 * n + i, by unfold multQubits; omega⟩,
    fun _ _ h ↦ Fin.ext (by have := congr_arg Fin.val h; dsimp at this; omega)⟩

/-- Reduction ancilla register `C'` embedding (`3n .. 4n-1`) into `multQubits n phaseAnc`. -/
def multEmbC' (n phaseAnc : ℕ) : Fin n ↪ Fin (multQubits n phaseAnc) :=
  ⟨fun i ↦ ⟨3 * n + i, by unfold multQubits; omega⟩,
    fun _ _ h ↦ Fin.ext (by have := congr_arg Fin.val h; dsimp at this; omega)⟩

@[simp]
theorem val_multEmbA (n phaseAnc : ℕ) (i : Fin n) :
    ((multEmbA n phaseAnc i : Fin (multQubits n phaseAnc)) : ℕ) = i := by rfl

@[simp]
theorem val_multEmbB (n phaseAnc : ℕ) (i : Fin n) :
    ((multEmbB n phaseAnc i : Fin (multQubits n phaseAnc)) : ℕ) = n + i := by rfl

@[simp]
theorem val_multEmbC (n phaseAnc : ℕ) (i : Fin n) :
    ((multEmbC n phaseAnc i : Fin (multQubits n phaseAnc)) : ℕ) = 2 * n + i := by rfl

@[simp]
theorem val_multEmbC' (n phaseAnc : ℕ) (i : Fin n) :
    ((multEmbC' n phaseAnc i : Fin (multQubits n phaseAnc)) : ℕ) = 3 * n + i := by rfl

/-- Initial computational-basis state `|a, b, y, 0, ..., 0⟩` on `multQubits n phaseAnc` qubits. -/
def multInitState (n phaseAnc : ℕ) (a b y : Fin n → Bool) : Fin (multQubits n phaseAnc) → Bool :=
  fun w ↦
    if h1 : (w : ℕ) < n then a ⟨w, h1⟩
    else if h2 : (w : ℕ) < 2 * n then b ⟨(w : ℕ) - n, by omega⟩
    else if h3 : (w : ℕ) < 3 * n then y ⟨(w : ℕ) - 2 * n, by omega⟩
    else false

/-- Intermediate state `|a, b, c, c', 0, ..., 0⟩` after computing `c'` into register `C'`. -/
def multMidState (n phaseAnc : ℕ) (a b c c' : Fin n → Bool) :
    Fin (multQubits n phaseAnc) → Bool :=
  fun w ↦
    if h1 : (w : ℕ) < n then a ⟨w, h1⟩
    else if h2 : (w : ℕ) < 2 * n then b ⟨(w : ℕ) - n, by omega⟩
    else if h3 : (w : ℕ) < 3 * n then c ⟨(w : ℕ) - 2 * n, by omega⟩
    else if h4 : (w : ℕ) < 4 * n then c' ⟨(w : ℕ) - 3 * n, by omega⟩
    else false

theorem multInitState_embC (n phaseAnc : ℕ) (a b y : Fin n → Bool) (i : Fin n) :
    multInitState n phaseAnc a b y (multEmbC n phaseAnc i) = y i := by
  simp [multInitState, show ¬ 2 * n + (i : ℕ) < n by omega,
    show ¬ 2 * n + (i : ℕ) < 2 * n by omega, show 2 * n + (i : ℕ) < 3 * n by omega]

theorem multInitState_embC' (n phaseAnc : ℕ) (a b y : Fin n → Bool) (i : Fin n) :
    multInitState n phaseAnc a b y (multEmbC' n phaseAnc i) = false := by
  simp [multInitState, show ¬ 3 * n + (i : ℕ) < n by omega,
    show ¬ 3 * n + (i : ℕ) < 2 * n by omega, show ¬ 3 * n + (i : ℕ) < 3 * n by omega]

theorem glue_multEmbC_initState (n phaseAnc : ℕ) (a b y c : Fin n → Bool) :
    glue (multEmbC n phaseAnc) c (multInitState n phaseAnc a b y) =
      multInitState n phaseAnc a b c := by
  funext w
  by_cases h1 : (w : ℕ) < n
  · have hnot : ∀ i, multEmbC n phaseAnc i ≠ w := fun i hi ↦ by
      have hv := congr_arg Fin.val hi; rw [val_multEmbC] at hv; omega
    rw [glue_of_not _ _ _ hnot]; simp [multInitState, h1]
  · by_cases h2 : (w : ℕ) < 2 * n
    · have hnot : ∀ i, multEmbC n phaseAnc i ≠ w := fun i hi ↦ by
        have hv := congr_arg Fin.val hi; rw [val_multEmbC] at hv; omega
      rw [glue_of_not _ _ _ hnot]; simp [multInitState, h1, h2]
    · by_cases h3 : (w : ℕ) < 3 * n
      · have hw : w = multEmbC n phaseAnc ⟨(w : ℕ) - 2 * n, by omega⟩ := by
          apply Fin.ext; rw [val_multEmbC]; dsimp; omega
        rw [hw, glue_apply_emb, multInitState_embC]
      · have hnot : ∀ i, multEmbC n phaseAnc i ≠ w := fun i hi ↦ by
          have hv := congr_arg Fin.val hi; rw [val_multEmbC] at hv; omega
        rw [glue_of_not _ _ _ hnot]; simp [multInitState, h1, h2, h3]

theorem glue_multEmbC'_initState (n phaseAnc : ℕ) (a b c c' : Fin n → Bool) :
    glue (multEmbC' n phaseAnc) c' (multInitState n phaseAnc a b c) =
      multMidState n phaseAnc a b c c' := by
  funext w
  by_cases h1 : (w : ℕ) < n
  · have hnot : ∀ i, multEmbC' n phaseAnc i ≠ w := fun i hi ↦ by
      have hv := congr_arg Fin.val hi; rw [val_multEmbC'] at hv; omega
    rw [glue_of_not _ _ _ hnot]; simp [multInitState, multMidState, h1]
  · by_cases h2 : (w : ℕ) < 2 * n
    · have hnot : ∀ i, multEmbC' n phaseAnc i ≠ w := fun i hi ↦ by
        have hv := congr_arg Fin.val hi; rw [val_multEmbC'] at hv; omega
      rw [glue_of_not _ _ _ hnot]; simp [multInitState, multMidState, h1, h2]
    · by_cases h3 : (w : ℕ) < 3 * n
      · have hnot : ∀ i, multEmbC' n phaseAnc i ≠ w := fun i hi ↦ by
          have hv := congr_arg Fin.val hi; rw [val_multEmbC'] at hv; omega
        rw [glue_of_not _ _ _ hnot]; simp [multInitState, multMidState, h1, h2, h3]
      · by_cases h4 : (w : ℕ) < 4 * n
        · have hw : w = multEmbC' n phaseAnc ⟨(w : ℕ) - 3 * n, by omega⟩ := by
            apply Fin.ext; rw [val_multEmbC']; dsimp; omega
          rw [hw, glue_apply_emb]
          simp [multMidState, show ¬ 3 * n + ((w : ℕ) - 3 * n) < n by omega,
            show ¬ 3 * n + ((w : ℕ) - 3 * n) < 2 * n by omega,
            show ¬ 3 * n + ((w : ℕ) - 3 * n) < 3 * n by omega,
            show 3 * n + ((w : ℕ) - 3 * n) < 4 * n by omega]
        · have hnot : ∀ i, multEmbC' n phaseAnc i ≠ w := fun i hi ↦ by
            have hv := congr_arg Fin.val hi; rw [val_multEmbC'] at hv; omega
          rw [glue_of_not _ _ _ hnot]; simp [multInitState, multMidState, h1, h2, h3, h4]

/-- Raw index map implementing Theorem 2 zero-gate wire routing from `4 * N + phaseAnc` to
`4 * n + 3 * N + phaseAnc`. -/
def multPhaseIdx (n N idx : ℕ) : ℕ :=
  if idx < N then
    if idx < n then idx else 4 * n + idx
  else if idx < 2 * N then
    if idx - N < n then n + (idx - N) else 4 * n + N + (idx - N)
  else if idx < 3 * N then
    if idx - 2 * N < n then 2 * n + (idx - 2 * N) else 3 * n + (idx - 2 * N - n)
  else if idx < 4 * N then
    if (N - n) + (idx - 3 * N) < n - 1 then 3 * n + ((N - n) + (idx - 3 * N))
    else 4 * n + 2 * N + (idx - 3 * N)
  else
    4 * n + 3 * N + (idx - 4 * N)

theorem multPhaseIdx_lt {n N phaseAnc idx : ℕ} (hn : 0 < n) (hle : n ≤ N) (hlt : N < 2 * n)
    (hidx : idx < 4 * N + phaseAnc) : multPhaseIdx n N idx < 4 * n + 3 * N + phaseAnc := by
  unfold multPhaseIdx
  split_ifs <;> omega

theorem multPhaseIdx_inj {n N x y : ℕ} (hn : 0 < n) (hle : n ≤ N) (hlt : N < 2 * n)
    (heq : multPhaseIdx n N x = multPhaseIdx n N y) : x = y := by
  unfold multPhaseIdx at heq
  split_ifs at heq <;> omega

/-- Wire-routing embedding implementing Theorem 2 padding from `Fin (4 * 2^(⌈log₂ n⌉) + phaseAnc)`
into `Fin (multQubits n phaseAnc)` with zero extra gates. -/
def multPhaseEmb {n : ℕ} (hn : 0 < n) (phaseAnc : ℕ) :
    Fin (4 * 2 ^ Nat.clog 2 n + phaseAnc) ↪ Fin (multQubits n phaseAnc) :=
  ⟨fun idx ↦ ⟨multPhaseIdx n (2 ^ Nat.clog 2 n) idx,
      multPhaseIdx_lt hn (le_pow_clog_two n) (pow_clog_two_lt_two_mul hn) idx.isLt⟩,
   fun _ _ hxy ↦ Fin.ext (multPhaseIdx_inj hn (le_pow_clog_two n) (pow_clog_two_lt_two_mul hn)
      (congr_arg Fin.val hxy))⟩

@[simp]
theorem val_multPhaseEmb {n : ℕ} (hn : 0 < n) (phaseAnc : ℕ)
    (idx : Fin (4 * 2 ^ Nat.clog 2 n + phaseAnc)) :
    ((multPhaseEmb hn phaseAnc idx : Fin (multQubits n phaseAnc)) : ℕ) =
      multPhaseIdx n (2 ^ Nat.clog 2 n) idx := by rfl

/-- Extract register `A` from a phase-circuit basis state `Fin (4 * N + phaseAnc) → Bool`. -/
def phaseRegA {N phaseAnc : ℕ} (x : Fin (4 * N + phaseAnc) → Bool) : Fin N → ZMod 2 :=
  fun i ↦ bitEquiv.symm (x ⟨i, by omega⟩)

/-- Extract register `B` from a phase-circuit basis state. -/
def phaseRegB {N phaseAnc : ℕ} (x : Fin (4 * N + phaseAnc) → Bool) : Fin N → ZMod 2 :=
  fun i ↦ bitEquiv.symm (x ⟨N + i, by omega⟩)

/-- Extract register `C` from a phase-circuit basis state. -/
def phaseRegC {N phaseAnc : ℕ} (x : Fin (4 * N + phaseAnc) → Bool) : Fin N → ZMod 2 :=
  fun i ↦ bitEquiv.symm (x ⟨2 * N + i, by omega⟩)

/-- Extract register `C'` from a phase-circuit basis state. -/
def phaseRegC' {N phaseAnc : ℕ} (x : Fin (4 * N + phaseAnc) → Bool) : Fin N → ZMod 2 :=
  fun i ↦ bitEquiv.symm (x ⟨3 * N + i, by omega⟩)

/-- Predicate asserting that all internal phase ancillas are initialized to `false`. -/
def phaseAncZero {N phaseAnc : ℕ} (x : Fin (4 * N + phaseAnc) → Bool) : Prop :=
  ∀ j : Fin phaseAnc, x ⟨4 * N + j, by omega⟩ = false

theorem phaseRegA_apply {N phaseAnc : ℕ} (x : Fin (4 * N + phaseAnc) → Bool) (i : Fin N) :
    phaseRegA x i = bitEquiv.symm (x ⟨i, by omega⟩) := by rfl

theorem phaseRegB_apply {N phaseAnc : ℕ} (x : Fin (4 * N + phaseAnc) → Bool) (i : Fin N) :
    phaseRegB x i = bitEquiv.symm (x ⟨N + i, by omega⟩) := by rfl

theorem phaseRegC_apply {N phaseAnc : ℕ} (x : Fin (4 * N + phaseAnc) → Bool) (i : Fin N) :
    phaseRegC x i = bitEquiv.symm (x ⟨2 * N + i, by omega⟩) := by rfl

theorem phaseRegC'_apply {N phaseAnc : ℕ} (x : Fin (4 * N + phaseAnc) → Bool) (i : Fin N) :
    phaseRegC' x i = bitEquiv.symm (x ⟨3 * N + i, by omega⟩) := by rfl

theorem phaseAncZero_apply {N phaseAnc : ℕ} {x : Fin (4 * N + phaseAnc) → Bool}
    (hx : phaseAncZero x) (j : Fin phaseAnc) : x ⟨4 * N + j, by omega⟩ = false :=
  hx j

theorem multMidState_comp_multPhaseEmb {n : ℕ} (hn : 0 < n) (phaseAnc : ℕ)
    (a b c c' : Fin n → Bool) :
    let x := multMidState n phaseAnc a b c c' ∘ multPhaseEmb hn phaseAnc
    phaseRegA x = padZeroTo (bitEquiv.symm ∘ a) ∧
    phaseRegB x = padZeroTo (bitEquiv.symm ∘ b) ∧
    phaseRegC x = padCTo (bitEquiv.symm ∘ c) (bitEquiv.symm ∘ c') ∧
    phaseRegC' x = padCPrimeTo (bitEquiv.symm ∘ c') ∧
    phaseAncZero x := by
  let N := 2 ^ Nat.clog 2 n
  have hle : n ≤ N := le_pow_clog_two n
  have hlt : N < 2 * n := pow_clog_two_lt_two_mul hn
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · funext i
    simp only [phaseRegA, Function.comp_apply]
    by_cases hin : (i : ℕ) < n
    · have hv : multPhaseEmb hn phaseAnc ⟨i, by omega⟩ = ⟨i, by unfold multQubits; omega⟩ :=
        Fin.ext (by simp [multPhaseIdx, i.isLt, hin])
      rw [hv, padZeroTo_apply_lt _ i hin]
      simp [multMidState, hin]
    · have hv : multPhaseEmb hn phaseAnc ⟨i, by omega⟩ = ⟨4 * n + i, by unfold multQubits; omega⟩ :=
        Fin.ext (by simp [multPhaseIdx, i.isLt, hin])
      rw [hv, padZeroTo_apply_ge _ i hin]
      simp [multMidState, show ¬ 4 * n + (i : ℕ) < n by omega,
        show ¬ 4 * n + (i : ℕ) < 2 * n by omega, show ¬ 4 * n + (i : ℕ) < 3 * n by omega,
        show ¬ 4 * n + (i : ℕ) < 4 * n by omega, bitEquiv_symm_false]
  · funext i
    simp only [phaseRegB, Function.comp_apply]
    have h1 : ¬ N + (i : ℕ) < N := by omega
    have h2 : N + (i : ℕ) < 2 * N := by omega
    by_cases hin : (i : ℕ) < n
    · have hv : multPhaseEmb hn phaseAnc ⟨N + i, by omega⟩ =
          ⟨n + i, by unfold multQubits; omega⟩ :=
        Fin.ext (by simp [multPhaseIdx, N, h1, h2, hin])
      rw [hv, padZeroTo_apply_lt _ i hin]
      simp [multMidState, show ¬ n + (i : ℕ) < n by omega, show n + (i : ℕ) < 2 * n by omega]
    · have hv : multPhaseEmb hn phaseAnc ⟨N + i, by omega⟩ =
          ⟨4 * n + N + i, by unfold multQubits; omega⟩ :=
        Fin.ext (by simp [multPhaseIdx, N, h1, h2, hin])
      rw [hv, padZeroTo_apply_ge _ i hin]
      simp [multMidState, show ¬ 4 * n + N + (i : ℕ) < n by omega,
        show ¬ 4 * n + N + (i : ℕ) < 2 * n by omega, show ¬ 4 * n + N + (i : ℕ) < 3 * n by omega,
        show ¬ 4 * n + N + (i : ℕ) < 4 * n by omega, bitEquiv_symm_false]
  · funext i
    simp only [phaseRegC, Function.comp_apply]
    have h1 : ¬ 2 * N + (i : ℕ) < N := by omega
    have h2 : ¬ 2 * N + (i : ℕ) < 2 * N := by omega
    have h3 : 2 * N + (i : ℕ) < 3 * N := by omega
    by_cases hin : (i : ℕ) < n
    · have hv : multPhaseEmb hn phaseAnc ⟨2 * N + i, by omega⟩ =
          ⟨2 * n + i, by unfold multQubits; omega⟩ :=
        Fin.ext (by simp [multPhaseIdx, N, h1, h2, h3, hin])
      rw [hv, padCTo_apply_lt _ _ i hin]
      simp [multMidState, show ¬ 2 * n + (i : ℕ) < n by omega,
        show ¬ 2 * n + (i : ℕ) < 2 * n by omega, show 2 * n + (i : ℕ) < 3 * n by omega]
    · have hsub : (i : ℕ) - n < n - 1 := pow_clog_two_sub_lt hn i.isLt hin
      have hv : multPhaseEmb hn phaseAnc ⟨2 * N + i, by omega⟩ =
          ⟨3 * n + ((i : ℕ) - n), by unfold multQubits; omega⟩ :=
        Fin.ext (by simp [multPhaseIdx, N, h1, h2, h3, hin])
      rw [hv, padCTo_apply_mid _ _ i hin hsub]
      simp [multMidState, show ¬ 3 * n + ((i : ℕ) - n) < n by omega,
        show ¬ 3 * n + ((i : ℕ) - n) < 2 * n by omega,
        show ¬ 3 * n + ((i : ℕ) - n) < 3 * n by omega,
        show 3 * n + ((i : ℕ) - n) < 4 * n by omega]
  · funext i
    simp only [phaseRegC', Function.comp_apply]
    have h1 : ¬ 3 * N + (i : ℕ) < N := by omega
    have h2 : ¬ 3 * N + (i : ℕ) < 2 * N := by omega
    have h3 : ¬ 3 * N + (i : ℕ) < 3 * N := by omega
    have h4 : 3 * N + (i : ℕ) < 4 * N := by omega
    by_cases hc : (N - n) + (i : ℕ) < n - 1
    · have hv : multPhaseEmb hn phaseAnc ⟨3 * N + i, by omega⟩ =
          ⟨3 * n + ((N - n) + i), by unfold multQubits; omega⟩ :=
        Fin.ext (by simp [multPhaseIdx, N, h1, h2, h3, h4, hc])
      rw [hv, padCPrimeTo_apply_lt _ i hc]
      simp [multMidState, show ¬ 3 * n + (N - n + (i : ℕ)) < n by omega,
        show ¬ 3 * n + (N - n + (i : ℕ)) < 2 * n by omega,
        show ¬ 3 * n + (N - n + (i : ℕ)) < 3 * n by omega,
        show 3 * n + (N - n + (i : ℕ)) < 4 * n by omega, N]
    · have hv : multPhaseEmb hn phaseAnc ⟨3 * N + i, by omega⟩ =
          ⟨4 * n + 2 * N + i, by unfold multQubits; omega⟩ :=
        Fin.ext (by simp [multPhaseIdx, N, h1, h2, h3, h4, hc])
      rw [hv, padCPrimeTo_apply_ge _ i hc]
      simp [multMidState, show ¬ 4 * n + 2 * N + (i : ℕ) < n by omega,
        show ¬ 4 * n + 2 * N + (i : ℕ) < 2 * n by omega,
        show ¬ 4 * n + 2 * N + (i : ℕ) < 3 * n by omega,
        show ¬ 4 * n + 2 * N + (i : ℕ) < 4 * n by omega, bitEquiv_symm_false]
  · intro j
    simp only [Function.comp_apply]
    have h1 : ¬ 4 * N + (j : ℕ) < N := by omega
    have h2 : ¬ 4 * N + (j : ℕ) < 2 * N := by omega
    have h3 : ¬ 4 * N + (j : ℕ) < 3 * N := by omega
    have h4 : ¬ 4 * N + (j : ℕ) < 4 * N := by omega
    have hv : multPhaseEmb hn phaseAnc ⟨4 * N + j, by omega⟩ =
        ⟨4 * n + 3 * N + j, by unfold multQubits; omega⟩ :=
      Fin.ext (by simp [multPhaseIdx, N, h1, h2, h3, h4])
    rw [hv]
    simp [multMidState, show ¬ 4 * n + 3 * N + (j : ℕ) < n by omega,
      show ¬ 4 * n + 3 * N + (j : ℕ) < 2 * n by omega,
      show ¬ 4 * n + 3 * N + (j : ℕ) < 3 * n by omega,
      show ¬ 4 * n + 3 * N + (j : ℕ) < 4 * n by omega]

/-- Generic `{H, CNOT, CCZ}` binary field multiplier combining Hadamard conjugation on `C`, a
reduction circuit `Qcirc` computing `c' = (Qᵀ c, 0)` into `C'`, and a power-of-two phase circuit
`Ph` computing `(-1)^(g(a, b, c) + h(a, b, c'))`. -/
def buildMultiplierFromPhase {n : ℕ} (hn : 0 < n) (phaseAnc : ℕ)
    (Qcirc : LayeredCircuit (multQubits n phaseAnc))
    (Ph : LayeredCircuit (4 * 2 ^ Nat.clog 2 n + phaseAnc)) :
    LayeredCircuit (multQubits n phaseAnc) :=
  (LayeredCircuit.ofLayer (LayeredCircuit.hadamardLayer (multEmbC n phaseAnc))).append
    ((Qcirc.append ((Ph.mapWires (multPhaseEmb hn phaseAnc)).append Qcirc.reverse)).append
      (LayeredCircuit.ofLayer (LayeredCircuit.hadamardLayer (multEmbC n phaseAnc))))

theorem depth_buildMultiplierFromPhase {n : ℕ} (hn : 0 < n) (phaseAnc : ℕ)
    (Qcirc : LayeredCircuit (multQubits n phaseAnc))
    (Ph : LayeredCircuit (4 * 2 ^ Nat.clog 2 n + phaseAnc)) :
    (buildMultiplierFromPhase hn phaseAnc Qcirc Ph).depth =
      2 + 2 * Qcirc.depth + Ph.depth := by
  simp [buildMultiplierFromPhase]
  omega

theorem cczCount_buildMultiplierFromPhase {n : ℕ} (hn : 0 < n) (phaseAnc : ℕ)
    (Qcirc : LayeredCircuit (multQubits n phaseAnc))
    (Ph : LayeredCircuit (4 * 2 ^ Nat.clog 2 n + phaseAnc))
    (hQ : Qcirc.IsCnotOnly) :
    (buildMultiplierFromPhase hn phaseAnc Qcirc Ph).cczCount = Ph.cczCount := by
  simp [buildMultiplierFromPhase, LayeredCircuit.cczCount_eq_zero_of_isCnotOnly hQ]

theorem isHadamardCnotCcz_buildMultiplierFromPhase {n : ℕ} (hn : 0 < n) (phaseAnc : ℕ)
    (Qcirc : LayeredCircuit (multQubits n phaseAnc))
    (Ph : LayeredCircuit (4 * 2 ^ Nat.clog 2 n + phaseAnc))
    (hQ : Qcirc.IsCnotOnly) (hPh : Ph.IsCnotCcz) :
    (buildMultiplierFromPhase hn phaseAnc Qcirc Ph).IsHadamardCnotCcz :=
  LayeredCircuit.isHadamardCnotCcz_append
    (LayeredCircuit.isHadamardCnotCcz_ofLayer (LayeredCircuit.hadamardLayer_isHadamard _))
    (LayeredCircuit.isHadamardCnotCcz_append
      (LayeredCircuit.isCnotCcz_to_isHadamardCnotCcz
        (LayeredCircuit.isCnotCcz_append (LayeredCircuit.isCnotOnly_to_isCnotCcz hQ)
          (LayeredCircuit.isCnotCcz_append (LayeredCircuit.isCnotCcz_mapWires _ hPh)
            (LayeredCircuit.isCnotOnly_to_isCnotCcz (LayeredCircuit.isCnotOnly_reverse hQ)))))
      (LayeredCircuit.isHadamardCnotCcz_ofLayer (LayeredCircuit.hadamardLayer_isHadamard _)))

/-- Exact multiplication semantics of `buildMultiplierFromPhase`. -/
theorem eval_buildMultiplierFromPhase_ket {n : ℕ} (hn : 0 < n) (phaseAnc : ℕ)
    {P : (ZMod 2)[X]} (hPm : P.Monic) (hPd : P.natDegree = n)
    (Qcirc : LayeredCircuit (multQubits n phaseAnc))
    (Ph : LayeredCircuit (4 * 2 ^ Nat.clog 2 n + phaseAnc))
    (hQ : ∀ a b c : Fin n → Bool,
      Qcirc.eval (ket (multInitState n phaseAnc a b c)) =
        ket (multMidState n phaseAnc a b c
          (bitEquiv ∘ reductionTransposeVec n P (bitEquiv.symm ∘ c))))
    (hPh : ∀ z : Fin (4 * 2 ^ Nat.clog 2 n + phaseAnc) → Bool,
      phaseAncZero z →
      Ph.eval (ket z) =
        zmod2Phase (polyG (phaseRegA z) (phaseRegB z) (phaseRegC z) +
          polyH (phaseRegA z) (phaseRegB z) (phaseRegC' z)) • ket z)
    (a b y : Fin n → Bool) :
    (buildMultiplierFromPhase hn phaseAnc Qcirc Ph).eval
      (ket (multInitState n phaseAnc a b y)) =
      ket (multInitState n phaseAnc a b fun i ↦
        y i ^^ bitEquiv (vecMulMod n P (bitEquiv.symm ∘ a) (bitEquiv.symm ∘ b) i)) := by
  unfold buildMultiplierFromPhase
  rw [LayeredCircuit.eval_hadamardConj_phase (multEmbC n phaseAnc)
      (Qcirc.append ((Ph.mapWires (multPhaseEmb hn phaseAnc)).append Qcirc.reverse))
      (multInitState n phaseAnc a b y)
      (vecMulMod n P (bitEquiv.symm ∘ a) (bitEquiv.symm ∘ b))]
  · conv_rhs => rw [← glue_multEmbC_initState (y := y)]
    simp_rw [multInitState_embC]
  · intro z
    rw [glue_multEmbC_initState]
    simp only [LayeredCircuit.eval_append]
    rw [hQ a b z]
    have hcomp := multMidState_comp_multPhaseEmb hn phaseAnc a b z
      (bitEquiv ∘ reductionTransposeVec n P (bitEquiv.symm ∘ z))
    rw [LayeredCircuit.eval_mapWires_phase_ket (multPhaseEmb hn phaseAnc) Ph hPh hcomp.2.2.2.2]
    rw [map_smul, ← hQ a b z, LayeredCircuit.eval_reverse_eval]
    congr 1
    have hrt : bitEquiv.symm ∘ (bitEquiv ∘ reductionTransposeVec n P (bitEquiv.symm ∘ z)) =
        reductionTransposeVec n P (bitEquiv.symm ∘ z) := by
      funext i; simp
    rw [hcomp.1, hcomp.2.1, hcomp.2.2.1, hcomp.2.2.2.1, hrt,
      ← gf_mult_padTo (le_pow_clog_two n), polyG_add_polyH_transpose_eq_dotProduct_mul hPm hPd]
    rfl

/-! ### Contiguous Slice and Recursive Call Embeddings -/

/-- Contiguous wire slice embedding `[off, off + m)` into `Fin N`. -/
def sliceEmb (off m N : ℕ) (h : off + m ≤ N) : Fin m ↪ Fin N :=
  ⟨fun i ↦ ⟨off + i, by omega⟩, fun _ _ hxy ↦ Fin.ext (by
    have := congr_arg Fin.val hxy; dsimp at this; omega)⟩

@[simp]
theorem val_sliceEmb (off m N : ℕ) (h : off + m ≤ N) (i : Fin m) :
    ((sliceEmb off m N h i : Fin N) : ℕ) = off + i := by rfl

theorem sliceEmb_ne {a b m₁ m₂ N : ℕ} (ha : a + m₁ ≤ N) (hb : b + m₂ ≤ N)
    (h : a + m₁ ≤ b ∨ b + m₂ ≤ a) (i : Fin m₁) (j : Fin m₂) :
    sliceEmb a m₁ N ha i ≠ sliceEmb b m₂ N hb j := by
  intro heq
  have hv := congr_arg Fin.val heq
  rw [val_sliceEmb, val_sliceEmb] at hv
  omega

theorem disjoint_sliceEmb_map {a b m₁ m₂ N : ℕ} (ha : a + m₁ ≤ N) (hb : b + m₂ ≤ N)
    (h : a + m₁ ≤ b ∨ b + m₂ ≤ a) :
    Disjoint (Finset.univ.map (sliceEmb a m₁ N ha)) (Finset.univ.map (sliceEmb b m₂ N hb)) := by
  rw [Finset.disjoint_left]
  intro w hw1 hw2
  simp only [Finset.mem_map, Finset.mem_univ, true_and] at hw1 hw2
  rcases hw1 with ⟨i, rfl⟩
  rcases hw2 with ⟨j, hj⟩
  exact sliceEmb_ne ha hb h i j hj.symm

/-- Disjointness of wires for two `mapWires` circuits along embeddings with disjoint ranges. -/
theorem disjoint_wires_mapWires {m₁ m₂ W : ℕ} (C₁ : LayeredCircuit m₁) (C₂ : LayeredCircuit m₂)
    (e₁ : Fin m₁ ↪ Fin W) (e₂ : Fin m₂ ↪ Fin W) (h : ∀ i j, e₁ i ≠ e₂ j) :
    Disjoint (C₁.mapWires e₁).wires (C₂.mapWires e₂).wires := by
  rw [LayeredCircuit.wires_mapWires, LayeredCircuit.wires_mapWires, Finset.disjoint_left]
  intro w hw1 hw2
  rcases Finset.mem_map.mp hw1 with ⟨i, _, rfl⟩
  rcases Finset.mem_map.mp hw2 with ⟨j, _, hj⟩
  exact h i j hj.symm

/-- Explicit pointwise evaluation of a `regCnotLayer` between two disjoint slices. -/
theorem glue_regCnot_slice_apply {a b m N : ℕ} (ha : a + m ≤ N) (hb : b + m ≤ N)
    (x : Fin N → Bool) (w : Fin N) :
    glue (sliceEmb b m N hb)
      (fun i ↦ x (sliceEmb b m N hb i) ^^ x (sliceEmb a m N ha i)) x w =
      if hw : b ≤ (w : ℕ) ∧ (w : ℕ) < b + m then
        x w ^^ x ⟨a + ((w : ℕ) - b), by omega⟩
      else x w := by
  by_cases hw : b ≤ (w : ℕ) ∧ (w : ℕ) < b + m
  · have hweq : w = sliceEmb b m N hb ⟨(w : ℕ) - b, by omega⟩ := by
      apply Fin.ext; rw [val_sliceEmb]; dsimp; omega
    conv_lhs => rw [hweq, glue_apply_emb]
    simp only [hw]
    rw [← hweq]; rfl
  · have hnot : ∀ i : Fin m, sliceEmb b m N hb i ≠ w := fun i hi ↦ by
      have hv := congr_arg Fin.val hi; rw [val_sliceEmb] at hv; omega
    rw [glue_of_not _ _ _ hnot]
    simp [hw]

/-- Disjointness of two `regCnotLayer`s on pairwise-disjoint slices. -/
theorem disjoint_regCnotLayer_slices {a₁ b₁ a₂ b₂ m N : ℕ}
    {ha₁ : a₁ + m ≤ N} {hb₁ : b₁ + m ≤ N} {ha₂ : a₂ + m ≤ N} {hb₂ : b₂ + m ≤ N}
    {h₁ : ∀ i j, sliceEmb a₁ m N ha₁ i ≠ sliceEmb b₁ m N hb₁ j}
    {h₂ : ∀ i j, sliceEmb a₂ m N ha₂ i ≠ sliceEmb b₂ m N hb₂ j}
    (h12 : (a₁ + m ≤ a₂ ∨ a₂ + m ≤ a₁) ∧ (a₁ + m ≤ b₂ ∨ b₂ + m ≤ a₁) ∧
           (b₁ + m ≤ a₂ ∨ a₂ + m ≤ b₁) ∧ (b₁ + m ≤ b₂ ∨ b₂ + m ≤ b₁)) :
    Disjoint (regCnotLayer (sliceEmb a₁ m N ha₁) (sliceEmb b₁ m N hb₁) h₁).wires
      (regCnotLayer (sliceEmb a₂ m N ha₂) (sliceEmb b₂ m N hb₂) h₂).wires :=
  Disjoint.mono (wires_regCnotLayer_subset _ _ _) (wires_regCnotLayer_subset _ _ _)
    (by
      simp only [Finset.disjoint_union_left, Finset.disjoint_union_right]
      exact ⟨⟨disjoint_sliceEmb_map _ _ h12.1, disjoint_sliceEmb_map _ _ h12.2.2.1⟩,
        ⟨disjoint_sliceEmb_map _ _ h12.2.1, disjoint_sliceEmb_map _ _ h12.2.2.2⟩⟩)

/-- Raw index map assembling 5 disjoint slice offsets `(oA, oB, oC, oC', oAnc)` into a single
recursive-call map `Fin (4 * m + a) → ℕ`. -/
@[expose] def callSliceIdx (oA oB oC oC' oAnc m idx : ℕ) : ℕ :=
  if idx < m then oA + idx
  else if idx < 2 * m then oB + (idx - m)
  else if idx < 3 * m then oC + (idx - 2 * m)
  else if idx < 4 * m then oC' + (idx - 3 * m)
  else oAnc + (idx - 4 * m)

theorem callSliceIdx_lt {oA oB oC oC' oAnc m a W idx : ℕ}
    (hA : oA + m ≤ W) (hB : oB + m ≤ W) (hC : oC + m ≤ W) (hC' : oC' + m ≤ W)
    (hAnc : oAnc + a ≤ W) (hidx : idx < 4 * m + a) :
    callSliceIdx oA oB oC oC' oAnc m idx < W := by
  unfold callSliceIdx
  split_ifs <;> omega

theorem callSliceIdx_inj {oA oB oC oC' oAnc m a x y : ℕ}
    (hAB : oA + m ≤ oB ∨ oB + m ≤ oA) (hAC : oA + m ≤ oC ∨ oC + m ≤ oA)
    (hAC' : oA + m ≤ oC' ∨ oC' + m ≤ oA) (hAA : oA + m ≤ oAnc ∨ oAnc + a ≤ oA)
    (hBC : oB + m ≤ oC ∨ oC + m ≤ oB) (hBC' : oB + m ≤ oC' ∨ oC' + m ≤ oB)
    (hBA : oB + m ≤ oAnc ∨ oAnc + a ≤ oB) (hCC' : oC + m ≤ oC' ∨ oC' + m ≤ oC)
    (hCA : oC + m ≤ oAnc ∨ oAnc + a ≤ oC) (hC'A : oC' + m ≤ oAnc ∨ oAnc + a ≤ oC')
    (hx : x < 4 * m + a) (hy : y < 4 * m + a)
    (heq : callSliceIdx oA oB oC oC' oAnc m x = callSliceIdx oA oB oC oC' oAnc m y) :
    x = y := by
  unfold callSliceIdx at heq
  split_ifs at heq <;> omega

theorem callSliceIdx_mem {oA oB oC oC' oAnc m a idx : ℕ} (hidx : idx < 4 * m + a) :
    (oA ≤ callSliceIdx oA oB oC oC' oAnc m idx ∧
      callSliceIdx oA oB oC oC' oAnc m idx < oA + m) ∨
    (oB ≤ callSliceIdx oA oB oC oC' oAnc m idx ∧
      callSliceIdx oA oB oC oC' oAnc m idx < oB + m) ∨
    (oC ≤ callSliceIdx oA oB oC oC' oAnc m idx ∧
      callSliceIdx oA oB oC oC' oAnc m idx < oC + m) ∨
    (oC' ≤ callSliceIdx oA oB oC oC' oAnc m idx ∧
      callSliceIdx oA oB oC oC' oAnc m idx < oC' + m) ∨
    (oAnc ≤ callSliceIdx oA oB oC oC' oAnc m idx ∧
      callSliceIdx oA oB oC oC' oAnc m idx < oAnc + a) := by
  unfold callSliceIdx
  split_ifs <;> omega

/-- Assemble 5 pairwise-disjoint contiguous slices `(oA, oB, oC, oC', oAnc)` into an embedding
`Fin (4 * m + a) ↪ Fin W`. -/
def callSliceEmb (oA oB oC oC' oAnc m a W : ℕ)
    (hbound : ∀ idx < 4 * m + a, callSliceIdx oA oB oC oC' oAnc m idx < W)
    (hinj : ∀ x y, x < 4 * m + a → y < 4 * m + a →
      callSliceIdx oA oB oC oC' oAnc m x = callSliceIdx oA oB oC oC' oAnc m y → x = y) :
    Fin (4 * m + a) ↪ Fin W :=
  ⟨fun idx ↦ ⟨callSliceIdx oA oB oC oC' oAnc m idx, hbound idx idx.isLt⟩,
   fun x y hxy ↦ Fin.ext (hinj x y x.isLt y.isLt (congr_arg Fin.val hxy))⟩

@[simp]
theorem val_callSliceEmb (oA oB oC oC' oAnc m a W hbound hinj) (idx : Fin (4 * m + a)) :
    ((callSliceEmb oA oB oC oC' oAnc m a W hbound hinj idx : Fin W) : ℕ) =
      callSliceIdx oA oB oC oC' oAnc m idx := by rfl

theorem phaseRegs_comp_callSliceEmb (oA oB oC oC' oAnc m a W : ℕ) (hbound hinj)
    (hA : oA + m ≤ W) (hB : oB + m ≤ W) (hC : oC + m ≤ W) (hC' : oC' + m ≤ W)
    (hAnc : oAnc + a ≤ W) (x : Fin W → Bool) :
    let emb := callSliceEmb oA oB oC oC' oAnc m a W hbound hinj
    phaseRegA (x ∘ emb) = (fun i : Fin m ↦ bitEquiv.symm (x ⟨oA + i, by omega⟩)) ∧
    phaseRegB (x ∘ emb) = (fun i : Fin m ↦ bitEquiv.symm (x ⟨oB + i, by omega⟩)) ∧
    phaseRegC (x ∘ emb) = (fun i : Fin m ↦ bitEquiv.symm (x ⟨oC + i, by omega⟩)) ∧
    phaseRegC' (x ∘ emb) = (fun i : Fin m ↦ bitEquiv.symm (x ⟨oC' + i, by omega⟩)) ∧
    (phaseAncZero (x ∘ emb) ↔ ∀ j : Fin a, x ⟨oAnc + j, by omega⟩ = false) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · funext i; simp [phaseRegA, callSliceEmb, callSliceIdx, i.isLt]
  · funext i
    simp [phaseRegB, callSliceEmb, callSliceIdx, show ¬ m + (i : ℕ) < m by omega,
      show m + (i : ℕ) < 2 * m by omega]
  · funext i
    simp [phaseRegC, callSliceEmb, callSliceIdx, show ¬ 2 * m + (i : ℕ) < m by omega,
      show ¬ 2 * m + (i : ℕ) < 2 * m by omega, show 2 * m + (i : ℕ) < 3 * m by omega]
  · funext i
    simp [phaseRegC', callSliceEmb, callSliceIdx, show ¬ 3 * m + (i : ℕ) < m by omega,
      show ¬ 3 * m + (i : ℕ) < 2 * m by omega, show ¬ 3 * m + (i : ℕ) < 3 * m by omega,
      show 3 * m + (i : ℕ) < 4 * m by omega]
  · constructor <;> intro h j
    · simpa [callSliceEmb, callSliceIdx, show ¬ 4 * m + (j : ℕ) < m by omega,
        show ¬ 4 * m + (j : ℕ) < 2 * m by omega, show ¬ 4 * m + (j : ℕ) < 3 * m by omega,
        show ¬ 4 * m + (j : ℕ) < 4 * m by omega] using h j
    · simp only [Function.comp_apply, callSliceEmb, Function.Embedding.coeFn_mk, callSliceIdx,
        show ¬ 4 * m + (j : ℕ) < m by omega, show ¬ 4 * m + (j : ℕ) < 2 * m by omega,
        show ¬ 4 * m + (j : ℕ) < 3 * m by omega, show ¬ 4 * m + (j : ℕ) < 4 * m by omega,
        ↓reduceIte, Nat.add_sub_cancel_left]
      exact h j

/-! ### Shared Real-Valued Asymptotic Complexity Lemmas -/

/-- Exact CCZ / Toffoli gate count bound `3 ^ Nat.clog 2 n` (`O(n^{log₂ 3})`). -/
@[expose] def subquadraticToffoliBound (n : ℕ) : ℕ :=
  3 ^ Nat.clog 2 n

theorem subquadraticToffoliBound_eq (n : ℕ) :
    subquadraticToffoliBound n = 3 ^ Nat.clog 2 n := by rfl

theorem three_pow_clog_two_le {n : ℕ} (hn : 1 ≤ n) :
    ((3 ^ Nat.clog 2 n : ℕ) : ℝ) ≤ 3 * (n : ℝ) ^ (Real.log 3 / Real.log 2) := by
  by_cases h1 : n = 1
  · subst h1; simp
  · have hpos : 0 < Nat.clog 2 n := Nat.clog_pos (by omega) (by omega)
    have hlt : 2 ^ (Nat.clog 2 n - 1) < n :=
      (Nat.lt_clog_iff_pow_lt (b := 2) (by omega)).mp (Nat.sub_lt hpos (by omega : 0 < 1))
    have hltR : (2 : ℝ) ^ (Nat.clog 2 n - 1) < (n : ℝ) := by exact_mod_cast hlt
    have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
    have hlog3 : (0 : ℝ) < Real.log 3 := Real.log_pos (by norm_num)
    have hlog_lt : ((Nat.clog 2 n - 1 : ℕ) : ℝ) * Real.log 2 < Real.log (n : ℝ) := by
      rw [← Real.log_pow]
      exact Real.log_lt_log (by positivity) hltR
    have hmul : ((Nat.clog 2 n - 1 : ℕ) : ℝ) * Real.log 3 ≤
        Real.log (n : ℝ) * (Real.log 3 / Real.log 2) := by
      have hdiv : ((Nat.clog 2 n - 1 : ℕ) : ℝ) < Real.log (n : ℝ) / Real.log 2 :=
        (lt_div_iff₀ hlog2).mpr hlog_lt
      have h3 := mul_lt_mul_of_pos_right hdiv hlog3
      linarith [show Real.log (n : ℝ) / Real.log 2 * Real.log 3 =
        Real.log (n : ℝ) * (Real.log 3 / Real.log 2) by ring]
    have hexp : (3 : ℝ) ^ (Nat.clog 2 n - 1) ≤ (n : ℝ) ^ (Real.log 3 / Real.log 2) := by
      have hn0 : (0 : ℝ) < (n : ℝ) := by positivity
      rw [Real.rpow_def_of_pos hn0, ← Real.rpow_natCast (3 : ℝ),
        Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 3), mul_comm (Real.log 3)]
      exact Real.exp_le_exp.mpr hmul
    have hpow : (3 : ℝ) ^ Nat.clog 2 n = 3 * (3 : ℝ) ^ (Nat.clog 2 n - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hpos, pow_succ']
    push_cast
    rw [hpow]
    linarith

theorem clog_two_le_logb_add_one {n : ℕ} (hn : 2 ≤ n) :
    (Nat.clog 2 n : ℝ) ≤ Real.logb 2 (n : ℝ) + 1 := by
  have hpos : 0 < Nat.clog 2 n := Nat.clog_pos (by omega) (by omega)
  have hlt : 2 ^ (Nat.clog 2 n - 1) < n :=
    (Nat.lt_clog_iff_pow_lt (b := 2) (by omega)).mp (Nat.sub_lt hpos (by omega : 0 < 1))
  have hltR : (2 : ℝ) ^ (Nat.clog 2 n - 1) < (n : ℝ) := by exact_mod_cast hlt
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hlog_lt : ((Nat.clog 2 n - 1 : ℕ) : ℝ) * Real.log 2 < Real.log (n : ℝ) := by
    rw [← Real.log_pow]
    exact Real.log_lt_log (by positivity) hltR
  have hdiv : ((Nat.clog 2 n - 1 : ℕ) : ℝ) < Real.logb 2 (n : ℝ) := by
    rw [Real.logb]
    exact (lt_div_iff₀ hlog2).mpr hlog_lt
  have hcast : ((Nat.clog 2 n - 1 : ℕ) : ℝ) = (Nat.clog 2 n : ℝ) - 1 := by
    rw [Nat.cast_sub hpos, Nat.cast_one]
  linarith

/-- Table 1 (`main.tex:93, 97`): subquadratic Toffoli/CCZ gate count is `O(n ^ (log_2 3))`. -/
theorem isBigO_subquadratic_toffoli :
    (fun n : ℕ ↦ (subquadraticToffoliBound n : ℝ)) =O[atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ (Real.log 3 / Real.log 2)) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨3, Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩⟩
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  exact three_pow_clog_two_le hn

end Papers.arxiv_2501_16136
