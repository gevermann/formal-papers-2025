module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Harry Buhrman, Niklas Galke, Konstantinos
   Meichanetzidis, "Formal Framework for Quantum Advantage", arXiv:2510.01953,
   https://arxiv.org/abs/2510.01953. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_01953.UniversalQSimExec

import Mathlib.Tactic.Linarith

/-!
# Correctness of the Universal Quantum Circuit Simulator (`simCodes`)

This module proves that `simCodes W K` faithfully executes any well-formed `W`-qubit circuit `gs`
of at most `K` gates from its 1-hot gate-slot encoding `encodeCircuitSlots W K gs`:

* `eval_slotCStage`: each slot's classical stage acts as the slot's classical gate (or identity
  for Hadamard/empty slots) while uncomputing all shared scratch qubits back to `0`.
* `eval_slotHStage`: each slot's Hadamard stage applies `H[t]` on the target qubit (if active and
  Hadamard) and `H[ancH W K k t]` on unused ancillas, commuting cleanly past subsequent slots.
* `eval_simCodes_eq`: exact quantum-state factorization of `simCodes W K` into `gs` followed by
  unused ancilla Hadamards `simAncH W K gs`.
* `universalQSim_correct`: for every `U` with `U.WellFormed req`, `U.1 ≤ W`, `U.2.length ≤ K`, and
  every `i < U.1`, `b : Bool`,
  `patternProb (simWidth W K) (simCodes W K) [(i, b)]
     (List.ofFn (inputState W y) ++ encodeCircuitSlots W K U.2) = U.qubitProb y i b`.
* `universalQSim_correct_pattern`: the multi-qubit marginal theorem for any pattern on `[0, W)`.
-/

public section

namespace Papers.arxiv_2510_01953

open Cslib Cslib.Quantum GateCode Finset

/-! ### Section 1: Invariants and 1-Hot Slot Bit Decoding -/

/-- Basis vector `z` holds `encodeCircuitSlots W K gs` on `[W, scBase W K)`. -/
@[expose] def HasProg (W K : ℕ) (gs : List GateCode) (z : Fin (simWidth W K) → Bool) : Prop :=
  ∀ i, W ≤ i → i < scBase W K →
    readBit z i = (encodeCircuitSlots W K gs).getD (i - W) false

/-- Basis vector `z` has `false` on all 6 shared scratch qubits `[scBase W K, ancHBase W K)`. -/
@[expose] def HasZeroScratch (W K : ℕ) (z : Fin (simWidth W K) → Bool) : Prop :=
  ∀ i, scBase W K ≤ i → i < ancHBase W K → readBit z i = false

/-- Combined state-support invariant: program bits match `gs` and scratch bits are `0`. -/
@[expose] def HasProgAndZeroScratch (W K : ℕ) (gs : List GateCode)
    (ψ : Qubits (simWidth W K)) : Prop :=
  ∀ z, ψ.ofLp z ≠ 0 → HasProg W K gs z ∧ HasZeroScratch W K z

/-- Ancilla qubits `ancH W K k' t` for `k ≤ k' < K` and `t < W` are all `0` on `ψ`. -/
@[expose] def ZeroAncFrom (W K k : ℕ) (ψ : Qubits (simWidth W K)) : Prop :=
  ∀ z, ψ.ofLp z ≠ 0 → ∀ k', k ≤ k' → k' < K → ∀ t, t < W →
    readBit z (ancH W K k' t) = false

/-- Classical target action of slot `k`: `classicalStep g` if classical gate, else identity. -/
@[expose] def classicalSlotTarget {W K : ℕ} (gs : List GateCode) (k : ℕ)
    (x : Fin (simWidth W K) → Bool) : Fin (simWidth W K) → Bool :=
  match gs[k]? with
  | none => x
  | some g => if g.1 then x else classicalStep g x

/-- Gate list implementing `classicalSlotTarget`. -/
@[expose] def classicalSlotGate (gs : List GateCode) (k : ℕ) : List GateCode :=
  match gs[k]? with
  | none => []
  | some g => if g.1 then [] else [g]

/-- Unused Hadamard ancillas emitted by slot `k` on input `gs`. -/
@[expose] def slotAncH (W K : ℕ) (gs : List GateCode) (k : ℕ) : List GateCode :=
  (List.range W).filterMap fun t =>
    if gs[k]? = some (true, t, []) then none else some (true, ancH W K k t, [])

/-- All unused Hadamard ancillas emitted by `simCodes W K` on `gs`. -/
@[expose] def simAncH (W K : ℕ) (gs : List GateCode) : List GateCode :=
  (List.range K).flatMap (slotAncH W K gs)

private theorem hasProg_slot_read {W K k r : ℕ} {gs : List GateCode}
    {z : Fin (simWidth W K) → Bool} (hz : HasProg W K gs z) (hk : k < K) (hr : r < slotSize W) :
    readBit z (slotBase W k + r) = (encodeGateSlot W gs[k]?).getD r false := by
  have h1 : W ≤ slotBase W k + r := by simp [slotBase_eq]; omega
  have h2 : slotBase W k + r < scBase W K := by
    simp only [slotBase_eq, scBase_eq]
    have := Nat.mul_le_mul_right (slotSize W) (show k + 1 ≤ K by omega)
    rw [Nat.add_mul, Nat.one_mul] at this
    omega
  rw [hz (slotBase W k + r) h1 h2, show slotBase W k + r - W = k * slotSize W + r by
    simp [slotBase_eq]; omega]
  exact getD_encodeCircuitSlots gs hk hr

private theorem read_wActive {W K k : ℕ} {gs : List GateCode} {z : Fin (simWidth W K) → Bool}
    (hz : HasProg W K gs z) (hk : k < K) :
    readBit z (wActive W k) = decide gs[k]?.isSome := by
  have h := hasProg_slot_read (r := 0) hz hk (by simp [slotSize_eq])
  rcases hgs : gs[k]? with _ | g
  · simpa [wActive_eq, encodeGateSlot_none, hgs] using h
  · simpa [wActive_eq, encodeGateSlot_some, hgs] using h

private theorem read_wIsH {W K k : ℕ} {gs : List GateCode} {z : Fin (simWidth W K) → Bool}
    (hz : HasProg W K gs z) (hk : k < K) :
    readBit z (wIsH W k) = match gs[k]? with | none => false | some g => g.1 := by
  have h := hasProg_slot_read (r := 1) hz hk (by simp [slotSize_eq])
  rcases hgs : gs[k]? with _ | g
  · simpa [wIsH_eq, encodeGateSlot_none, hgs] using h
  · simpa [wIsH_eq, encodeGateSlot_some, hgs] using h

private theorem read_wTgt {W K k t : ℕ} {gs : List GateCode} {z : Fin (simWidth W K) → Bool}
    (hz : HasProg W K gs z) (hk : k < K) (ht : t < W) :
    readBit z (wTgt W k t) =
      match gs[k]? with | none => false | some g => decide (t = g.2.1) := by
  have h := hasProg_slot_read (r := 2 + t) hz hk (by simp [slotSize_eq]; omega)
  rw [show slotBase W k + (2 + t) = wTgt W k t from by simp [wTgt_eq]; omega] at h
  rcases hgs : gs[k]? with _ | g
  · simpa [encodeGateSlot_none, hgs] using h
  · rw [h]
    simp only [encodeGateSlot_some, List.append_assoc, hgs]
    have hget : ([true, g.1] ++ (oneHot W g.2.1 ++
        ([decide (0 < g.2.2.length)] ++
          ((if decide (0 < g.2.2.length) = true then oneHot W (g.2.2.getD 0 0)
            else List.replicate W false) ++
            ([decide (1 < g.2.2.length)] ++
              if decide (1 < g.2.2.length) = true then oneHot W (g.2.2.getD 1 0)
              else List.replicate W false))))).getD (2 + t) false =
        (oneHot W g.2.1).getD t false := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp),
        show 2 + t - ([true, g.1] : List Bool).length = t by simp,
        List.getElem?_append_left (by simp [ht]), ← List.getD_eq_getElem?_getD]
    rw [hget, getD_oneHot, decide_eq_true ht, Bool.true_and]

private theorem read_wUseC1 {W K k : ℕ} {gs : List GateCode} {z : Fin (simWidth W K) → Bool}
    (hz : HasProg W K gs z) (hk : k < K) :
    readBit z (wUseC1 W k) =
      match gs[k]? with | none => false | some g => decide (0 < g.2.2.length) := by
  have h := hasProg_slot_read (r := 2 + W) hz hk (by simp [slotSize_eq]; omega)
  rw [show slotBase W k + (2 + W) = wUseC1 W k from by simp [wUseC1_eq]; omega] at h
  rcases hgs : gs[k]? with _ | g
  · simpa [encodeGateSlot_none, hgs] using h
  · rw [h]
    simp only [encodeGateSlot_some, List.append_assoc, hgs]
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp),
      show 2 + W - ([true, g.1] : List Bool).length = W by simp,
      List.getElem?_append_right (by simp)]
    simp

private theorem read_wC1 {W K k i : ℕ} {gs : List GateCode} {z : Fin (simWidth W K) → Bool}
    (hz : HasProg W K gs z) (hk : k < K) (hi : i < W) :
    readBit z (wC1 W k i) =
      match gs[k]? with
      | none => false
      | some g => decide (0 < g.2.2.length) && decide (i = g.2.2.getD 0 0) := by
  have h := hasProg_slot_read (r := 3 + W + i) hz hk (by simp [slotSize_eq]; omega)
  rw [show slotBase W k + (3 + W + i) = wC1 W k i from by simp [wC1_eq]; omega] at h
  rcases hgs : gs[k]? with _ | g
  · simpa [encodeGateSlot_none, hgs] using h
  · rw [h]
    simp only [encodeGateSlot_some, List.append_assoc, hgs]
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp; omega),
      show 3 + W + i - ([true, g.1] : List Bool).length = 1 + W + i by simp; omega,
      List.getElem?_append_right (by simp; omega), length_oneHot,
      show 1 + W + i - W = 1 + i by omega,
      List.getElem?_append_right (by simp)]
    simp only [List.length_cons, List.length_nil, Nat.add_sub_cancel_left]
    have hlen_c1 : (if decide (0 < g.2.2.length) = true then oneHot W (g.2.2.getD 0 0)
        else List.replicate W false).length = W := by split_ifs <;> simp
    rw [List.getElem?_append_left (by rw [hlen_c1]; exact hi)]
    by_cases hc1 : 0 < g.2.2.length
    · rw [decide_eq_true hc1]
      simp only [↓reduceIte, ← List.getD_eq_getElem?_getD, getD_oneHot, decide_eq_true hi]
    · rw [decide_eq_false hc1]
      simp only [Bool.false_eq_true, ↓reduceIte, List.getElem?_replicate]
      simp [hi, hc1]

private theorem read_wUseC2 {W K k : ℕ} {gs : List GateCode} {z : Fin (simWidth W K) → Bool}
    (hz : HasProg W K gs z) (hk : k < K) :
    readBit z (wUseC2 W k) =
      match gs[k]? with | none => false | some g => decide (1 < g.2.2.length) := by
  have h := hasProg_slot_read (r := 3 + 2 * W) hz hk (by simp [slotSize_eq]; omega)
  rw [show slotBase W k + (3 + 2 * W) = wUseC2 W k from by simp [wUseC2_eq]; omega] at h
  rcases hgs : gs[k]? with _ | g
  · simpa [encodeGateSlot_none, hgs] using h
  · rw [h]
    simp only [encodeGateSlot_some, List.append_assoc, hgs]
    have hlen_c1 : (if decide (0 < g.2.2.length) = true then oneHot W (g.2.2.getD 0 0)
        else List.replicate W false).length = W := by split_ifs <;> simp
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp; omega),
      show 3 + 2 * W - ([true, g.1] : List Bool).length = 1 + 2 * W by simp; omega,
      List.getElem?_append_right (by simp; omega), length_oneHot,
      show 1 + 2 * W - W = 1 + W by omega,
      List.getElem?_append_right (by simp),
      show 1 + W - ([decide (0 < g.2.2.length)] : List Bool).length = W by simp,
      List.getElem?_append_right (by omega), hlen_c1, Nat.sub_self]
    simp

private theorem read_wC2 {W K k i : ℕ} {gs : List GateCode} {z : Fin (simWidth W K) → Bool}
    (hz : HasProg W K gs z) (hk : k < K) (hi : i < W) :
    readBit z (wC2 W k i) =
      match gs[k]? with
      | none => false
      | some g => decide (1 < g.2.2.length) && decide (i = g.2.2.getD 1 0) := by
  have h := hasProg_slot_read (r := 4 + 2 * W + i) hz hk (by simp [slotSize_eq]; omega)
  rw [show slotBase W k + (4 + 2 * W + i) = wC2 W k i from by simp [wC2_eq]; omega] at h
  rcases hgs : gs[k]? with _ | g
  · simpa [encodeGateSlot_none, hgs] using h
  · rw [h]
    simp only [encodeGateSlot_some, List.append_assoc, hgs]
    have hlen_c1 : (if decide (0 < g.2.2.length) = true then oneHot W (g.2.2.getD 0 0)
        else List.replicate W false).length = W := by split_ifs <;> simp
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp; omega),
      show 4 + 2 * W + i - ([true, g.1] : List Bool).length = 2 + 2 * W + i by simp; omega,
      List.getElem?_append_right (by simp; omega), length_oneHot,
      show 2 + 2 * W + i - W = 2 + W + i by omega,
      List.getElem?_append_right (by simp; omega),
      show 2 + W + i - ([decide (0 < g.2.2.length)] : List Bool).length = 1 + W + i by
        simp; omega,
      List.getElem?_append_right (by omega), hlen_c1,
      show 1 + W + i - W = 1 + i by omega,
      List.getElem?_append_right (by simp)]
    simp only [List.length_cons, List.length_nil, Nat.add_sub_cancel_left]
    by_cases hc2 : 1 < g.2.2.length
    · simp only [decide_eq_true hc2, ↓reduceIte, ← List.getD_eq_getElem?_getD, getD_oneHot,
        decide_eq_true hi, Bool.true_and]
    · simp only [decide_eq_false hc2, Bool.false_eq_true, ↓reduceIte, List.getElem?_replicate, hi]
      rfl

/-! ### Section 2: Classical Stage Evaluation (`slotCStage`) -/

private theorem target_c1ComputeCodes {W K k : ℕ} {g : GateCode}
    (hg : g ∈ c1ComputeCodes W K k) : target g = scC1Ok W K := by
  simp only [c1ComputeCodes_eq, List.mem_append, List.mem_map, List.mem_range, List.mem_cons,
    List.not_mem_nil, or_false] at hg
  rcases hg with ⟨i, _, rfl⟩ | rfl | rfl <;> rfl

private theorem target_c2ComputeCodes {W K k : ℕ} {g : GateCode}
    (hg : g ∈ c2ComputeCodes W K k) : target g = scC2Ok W K := by
  simp only [c2ComputeCodes_eq, List.mem_append, List.mem_map, List.mem_range, List.mem_cons,
    List.not_mem_nil, or_false] at hg
  rcases hg with ⟨i, _, rfl⟩ | rfl | rfl <;> rfl

private theorem control_lt_W {W : ℕ} {g : GateCode} (hwf : WellFormed W g) {j : ℕ}
    (hj : j < g.2.2.length) : g.2.2.getD j 0 < W := by
  rcases g with ⟨_ | _, tgt, cs⟩
  · exact hwf.2.2 _ (List.mem_cons_of_mem _ (by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]
      exact List.getElem_mem hj))
  · simp [GateCode.WellFormed] at hwf
    simp [hwf.2] at hj

private theorem controls_all_eq_pair {W K : ℕ} {g : GateCode} (hg0 : g.1 = false)
    (hwf : WellFormed W g) (x : Fin (simWidth W K) → Bool) :
    g.2.2.all (readBit x) =
      ((if 0 < g.2.2.length then readBit x (g.2.2.getD 0 0) else true) &&
       (if 1 < g.2.2.length then readBit x (g.2.2.getD 1 0) else true)) := by
  rcases g with ⟨_ | _, tgt, cs⟩
  · have hlen : cs.length ≤ 2 := hwf.1
    rcases cs with _ | ⟨c0, _ | ⟨c1, _ | ⟨c2, cs⟩⟩⟩
    · simp
    · simp
    · simp
    · simp at hlen
  · cases hg0

private theorem target_not_control_slot {W : ℕ} {g : GateCode} (hg0 : g.1 = false)
    (hwf : WellFormed W g) : g.2.1 ∉ g.2.2 := by
  rcases g with ⟨_ | _, tgt, cs⟩
  · exact (List.nodup_cons.mp hwf.2.1).1
  · cases hg0

private theorem target_lt_W {W : ℕ} {g : GateCode} (hwf : WellFormed W g) : g.2.1 < W := by
  rcases g with ⟨_ | _, tgt, cs⟩
  · exact hwf.2.2 _ List.mem_cons_self
  · exact hwf.1

private theorem xor_c1_parity {W K k : ℕ} (hk : k < K) {gs : List GateCode}
    (hgs : ∀ g ∈ gs, WellFormed W g) {x : Fin (simWidth W K) → Bool}
    (hprog : HasProg W K gs x) :
    (c1ComputeCodes W K k).foldl
      (fun b g => b ^^ (decide (scC1Ok W K = target g) && g.controls.all (readBit x))) false =
      match gs[k]? with
      | none => true
      | some g => if 0 < g.2.2.length then readBit x (g.2.2.getD 0 0) else true := by
  simp only [c1ComputeCodes_eq, List.foldl_append, List.foldl_map, List.foldl_cons, List.foldl_nil,
    GateCode.target, GateCode.controls, decide_true, Bool.true_and, List.all_cons, List.all_nil,
    Bool.and_true]
  rcases hgk : gs[k]? with _ | g
  · have hloop : (List.range W).foldl (fun b i =>
        b ^^ (readBit x (wC1 W k i) && readBit x i)) false = false := by
      refine (foldl_xor_range W W _ false fun i hi _ => ?_).trans (by simp)
      rw [read_wC1 hprog hk hi, hgk]
      simp
    rw [hloop, read_wUseC1 hprog hk, hgk]
    simp
  · have hwf := hgs g (List.mem_of_getElem? hgk)
    by_cases hc1 : 0 < g.2.2.length
    · have hc0_lt : g.2.2.getD 0 0 < W := control_lt_W hwf hc1
      have hloop : (List.range W).foldl (fun b i =>
          b ^^ (readBit x (wC1 W k i) && readBit x i)) false =
          (false ^^ (decide (g.2.2.getD 0 0 < W) &&
            (readBit x (wC1 W k (g.2.2.getD 0 0)) && readBit x (g.2.2.getD 0 0)))) := by
        refine foldl_xor_range W (g.2.2.getD 0 0) _ false fun i hi hne => ?_
        rw [read_wC1 hprog hk hi, hgk]
        simp only [decide_eq_true hc1, decide_eq_false hne, Bool.and_false, Bool.false_and]
      rw [hloop, read_wC1 hprog hk hc0_lt, read_wUseC1 hprog hk, hgk]
      simp only [hc0_lt, decide_true, hc1, Bool.true_and, Bool.false_xor, ↓reduceIte]
      cases readBit x (g.2.2.getD 0 0) <;> rfl
    · have hloop : (List.range W).foldl (fun b i =>
          b ^^ (readBit x (wC1 W k i) && readBit x i)) false = false := by
        refine (foldl_xor_range W W _ false fun i hi _ => ?_).trans (by simp)
        rw [read_wC1 hprog hk hi, hgk]
        simp [hc1]
      rw [hloop, read_wUseC1 hprog hk, hgk]
      simp [hc1]

private theorem xor_c2_parity {W K k : ℕ} (hk : k < K) {gs : List GateCode}
    (hgs : ∀ g ∈ gs, WellFormed W g) {x : Fin (simWidth W K) → Bool}
    (hprog : HasProg W K gs x) :
    (c2ComputeCodes W K k).foldl
      (fun b g => b ^^ (decide (scC2Ok W K = target g) && g.controls.all (readBit x))) false =
      match gs[k]? with
      | none => true
      | some g => if 1 < g.2.2.length then readBit x (g.2.2.getD 1 0) else true := by
  simp only [c2ComputeCodes_eq, List.foldl_append, List.foldl_map, List.foldl_cons, List.foldl_nil,
    GateCode.target, GateCode.controls, decide_true, Bool.true_and, List.all_cons, List.all_nil,
    Bool.and_true]
  rcases hgk : gs[k]? with _ | g
  · have hloop : (List.range W).foldl (fun b i =>
        b ^^ (readBit x (wC2 W k i) && readBit x i)) false = false := by
      refine (foldl_xor_range W W _ false fun i hi _ => ?_).trans (by simp)
      rw [read_wC2 hprog hk hi, hgk]
      simp
    rw [hloop, read_wUseC2 hprog hk, hgk]
    simp
  · have hwf := hgs g (List.mem_of_getElem? hgk)
    by_cases hc2 : 1 < g.2.2.length
    · have hc1_lt : g.2.2.getD 1 0 < W := control_lt_W hwf hc2
      have hloop : (List.range W).foldl (fun b i =>
          b ^^ (readBit x (wC2 W k i) && readBit x i)) false =
          (false ^^ (decide (g.2.2.getD 1 0 < W) &&
            (readBit x (wC2 W k (g.2.2.getD 1 0)) && readBit x (g.2.2.getD 1 0)))) := by
        refine foldl_xor_range W (g.2.2.getD 1 0) _ false fun i hi hne => ?_
        rw [read_wC2 hprog hk hi, hgk]
        simp only [decide_eq_true hc2, decide_eq_false hne, Bool.and_false, Bool.false_and]
      rw [hloop, read_wC2 hprog hk hc1_lt, read_wUseC2 hprog hk, hgk]
      simp only [hc1_lt, decide_true, hc2, Bool.true_and, Bool.false_xor, ↓reduceIte]
      cases readBit x (g.2.2.getD 1 0) <;> rfl
    · have hloop : (List.range W).foldl (fun b i =>
          b ^^ (readBit x (wC2 W k i) && readBit x i)) false = false := by
        refine (foldl_xor_range W W _ false fun i hi _ => ?_).trans (by simp)
        rw [read_wC2 hprog hk hi, hgk]
        simp [hc2]
      rw [hloop, read_wUseC2 hprog hk, hgk]
      simp [hc2]

private theorem foldl_xor_init {α : Type*} (l : List α) (f : α → Bool) (init : Bool) :
    l.foldl (fun b a => b ^^ f a) init = (init ^^ l.foldl (fun b a => b ^^ f a) false) := by
  induction l generalizing init with
  | nil => simp
  | cons a l ih =>
    simp only [List.foldl_cons, Bool.false_xor]
    rw [ih (init ^^ f a), ih (f a), Bool.xor_assoc]

private theorem hread_c1ComputeCodes {W K k : ℕ} (hk : k < K) :
    ∀ g ∈ c1ComputeCodes W K k, ∀ g' ∈ c1ComputeCodes W K k, target g ∉ controls g' := by
  intro g hg g' hg' hmem
  rw [target_c1ComputeCodes hg] at hmem
  simp only [c1ComputeCodes_eq, List.mem_append, List.mem_map, List.mem_range, List.mem_cons,
    List.not_mem_nil, or_false] at hg'
  rcases hg' with ⟨i, hi, rfl⟩ | rfl | rfl
  · simp only [GateCode.controls, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with h1 | h1
    · have := wC1_lt_scBase hk hi; simp [scC1Ok_eq] at h1; omega
    · have : W ≤ scBase W K := by simp [scBase_eq]
      simp [scC1Ok_eq] at h1; omega
  · simp at hmem
  · simp only [GateCode.controls, List.mem_singleton] at hmem
    have := wUseC1_lt_scBase (W := W) hk; simp [scC1Ok_eq] at hmem; omega

private theorem hread_c2ComputeCodes {W K k : ℕ} (hk : k < K) :
    ∀ g ∈ c2ComputeCodes W K k, ∀ g' ∈ c2ComputeCodes W K k, target g ∉ controls g' := by
  intro g hg g' hg' hmem
  rw [target_c2ComputeCodes hg] at hmem
  simp only [c2ComputeCodes_eq, List.mem_append, List.mem_map, List.mem_range, List.mem_cons,
    List.not_mem_nil, or_false] at hg'
  rcases hg' with ⟨i, hi, rfl⟩ | rfl | rfl
  · simp only [GateCode.controls, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with h1 | h1
    · have := wC2_lt_scBase hk hi; simp [scC2Ok_eq] at h1; omega
    · have : W ≤ scBase W K := by simp [scBase_eq]
      simp [scC2Ok_eq] at h1; omega
  · simp at hmem
  · simp only [GateCode.controls, List.mem_singleton] at hmem
    have := wUseC2_lt_scBase (W := W) hk; simp [scC2Ok_eq] at hmem; omega

private theorem readBit_slotCPrep {W K k : ℕ} (hk : k < K) {gs : List GateCode}
    (hgs : ∀ g ∈ gs, WellFormed W g) {x : Fin (simWidth W K) → Bool}
    (hprog : HasProg W K gs x) (hzero : HasZeroScratch W K x) :
    let u := classicalRun (slotCPrep W K k) x
    (∀ q, q < scBase W K → readBit u q = readBit x q) ∧
    (∀ q, scCtrl W K ≤ q → readBit u q = readBit x q) ∧
    readBit u (scC1Ok W K) =
      (match gs[k]? with
      | none => true
      | some g => if 0 < g.2.2.length then readBit x (g.2.2.getD 0 0) else true) ∧
    readBit u (scC2Ok W K) =
      (match gs[k]? with
      | none => true
      | some g => if 1 < g.2.2.length then readBit x (g.2.2.getD 1 0) else true) ∧
    readBit u (scTmp2 W K) =
      (match gs[k]? with
      | none => true
      | some g =>
          (if 0 < g.2.2.length then readBit x (g.2.2.getD 0 0) else true) &&
          (if 1 < g.2.2.length then readBit x (g.2.2.getD 1 0) else true)) ∧
    readBit u (scActNotH W K) =
      (match gs[k]? with | none => false | some g => !g.1) := by
  let x1 := classicalRun (c1ComputeCodes W K k) x
  have hx1_ne : ∀ q, q ≠ scC1Ok W K → readBit x1 q = readBit x q := fun q hq =>
    readBit_classicalRun_of_forall_ne
      (fun g hg h =>
        hq ((target_c1ComputeCodes (W := W) (K := K) (k := k) hg).symm.trans h).symm) x
  have hx1_prog : HasProg W K gs x1 := fun i hiW hiSc => by
    rw [hx1_ne i (by simp only [scC1Ok_eq]; omega)]; exact hprog i hiW hiSc
  have hx1_sc1 : readBit x1 (scC1Ok W K) =
      match gs[k]? with
      | none => true
      | some g => if 0 < g.2.2.length then readBit x (g.2.2.getD 0 0) else true := by
    rw [readBit_classicalRun_of_forall_notMem (isClassical_c1ComputeCodes hk)
      (hread_c1ComputeCodes hk), foldl_xor_init,
      hzero (scC1Ok W K) (by simp [scC1Ok_eq]) (by simp [scC1Ok_eq, ancHBase_eq]), Bool.false_xor]
    exact xor_c1_parity hk hgs hprog
  let x2 := classicalRun (c2ComputeCodes W K k) x1
  have hx2_ne : ∀ q, q ≠ scC2Ok W K → readBit x2 q = readBit x1 q := fun q hq =>
    readBit_classicalRun_of_forall_ne
      (fun g hg h =>
        hq ((target_c2ComputeCodes (W := W) (K := K) (k := k) hg).symm.trans h).symm) x1
  have hx2_sc1 : readBit x2 (scC1Ok W K) = readBit x1 (scC1Ok W K) :=
    hx2_ne _ (by simp [scC1Ok_eq, scC2Ok_eq])
  have hx2_sc2 : readBit x2 (scC2Ok W K) =
      match gs[k]? with
      | none => true
      | some g => if 1 < g.2.2.length then readBit x (g.2.2.getD 1 0) else true := by
    rw [readBit_classicalRun_of_forall_notMem (isClassical_c2ComputeCodes hk)
      (hread_c2ComputeCodes hk), foldl_xor_init,
      hx1_ne (scC2Ok W K) (by simp [scC1Ok_eq, scC2Ok_eq]),
      hzero (scC2Ok W K) (by simp [scC2Ok_eq]) (by simp [scC2Ok_eq, ancHBase_eq]), Bool.false_xor,
      xor_c2_parity hk hgs hx1_prog]
    rcases hgk : gs[k]? with _ | g
    · rfl
    · dsimp only
      split_ifs with hc2
      · have hc1_lt := control_lt_W (hgs _ (List.mem_of_getElem? hgk)) hc2
        have hWsc : W ≤ scBase W K := by simp [scBase_eq]
        exact hx1_ne _ (by simp only [scC1Ok_eq]; omega)
      · rfl
  have hx2_lt : ∀ q, q < scBase W K → readBit x2 q = readBit x q := fun q hq => by
    rw [hx2_ne q (by simp [scC2Ok_eq]; omega), hx1_ne q (by simp [scC1Ok_eq]; omega)]
  have hx2_ge2 : ∀ q, scTmp2 W K ≤ q → readBit x2 q = readBit x q := fun q hq => by
    rw [hx2_ne q (by simp [scC2Ok_eq, scTmp2_eq] at hq ⊢; omega),
      hx1_ne q (by simp [scC1Ok_eq, scTmp2_eq] at hq ⊢; omega)]
  have hu_eq : classicalRun (slotCPrep W K k) x =
      classicalRun [(false, scTmp2 W K, [scC1Ok W K, scC2Ok W K]),
        (false, scActNotH W K, [wActive W k]),
        (false, scActNotH W K, [wActive W k, wIsH W k])] x2 := by
    simp only [slotCPrep_eq, classicalRun_append]; rfl
  have hsc2_lt : scTmp2 W K < simWidth W K := scBase_add_lt_simWidth (s := 2) (by omega)
  have hsc3_lt : scActNotH W K < simWidth W K := scBase_add_lt_simWidth (s := 3) (by omega)
  have hsc2_0 : readBit x2 (scTmp2 W K) = false := by
    rw [hx2_ge2 _ le_rfl]
    exact hzero (scTmp2 W K) (by simp [scTmp2_eq]) (by simp [scTmp2_eq, ancHBase_eq])
  have hsc3_0 : readBit x2 (scActNotH W K) = false := by
    rw [hx2_ge2 _ (by simp [scTmp2_eq, scActNotH_eq])]
    exact hzero (scActNotH W K) (by simp [scActNotH_eq]) (by simp [scActNotH_eq, ancHBase_eq])
  have hwa : readBit x2 (wActive W k) = decide gs[k]?.isSome := by
    rw [hx2_lt _ (wActive_lt_scBase hk)]; exact read_wActive hprog hk
  have hwh : readBit x2 (wIsH W k) = match gs[k]? with | none => false | some g => g.1 := by
    rw [hx2_lt _ (wIsH_lt_scBase hk)]; exact read_wIsH hprog hk
  have hne_02 : scC1Ok W K ≠ scTmp2 W K := by simp [scC1Ok_eq, scTmp2_eq]
  have hne_12 : scC2Ok W K ≠ scTmp2 W K := by simp [scC2Ok_eq, scTmp2_eq]
  have hne_03 : scC1Ok W K ≠ scActNotH W K := by simp [scC1Ok_eq, scActNotH_eq]
  have hne_13 : scC2Ok W K ≠ scActNotH W K := by simp [scC2Ok_eq, scActNotH_eq]
  have hne_23 : scTmp2 W K ≠ scActNotH W K := by simp [scTmp2_eq, scActNotH_eq]
  have hne_A2 : wActive W k ≠ scTmp2 W K := by
    have := wActive_lt_scBase (W := W) hk; simp only [scTmp2_eq]; omega
  have hne_H2 : wIsH W k ≠ scTmp2 W K := by
    have := wIsH_lt_scBase (W := W) hk; simp only [scTmp2_eq]; omega
  have hne_A3 : wActive W k ≠ scActNotH W K := by
    have := wActive_lt_scBase (W := W) hk; simp only [scActNotH_eq]; omega
  have hne_H3 : wIsH W k ≠ scActNotH W K := by
    have := wIsH_lt_scBase (W := W) hk; simp only [scActNotH_eq]; omega
  dsimp only
  rw [hu_eq]
  refine ⟨fun q hq => ?_, fun q hq => ?_, ?_, ?_, ?_, ?_⟩
  · have hq2 : q ≠ scTmp2 W K := by simp only [scTmp2_eq]; omega
    have hq3 : q ≠ scActNotH W K := by simp only [scActNotH_eq]; omega
    simp only [classicalRun_cons, classicalRun_nil, readBit_classicalStep, GateCode.target,
      hq2, hq3, false_and, decide_false, Bool.false_and, Bool.xor_false]
    exact hx2_lt q hq
  · have hq2 : q ≠ scTmp2 W K := by simp only [scTmp2_eq, scCtrl_eq] at hq ⊢; omega
    have hq3 : q ≠ scActNotH W K := by simp only [scActNotH_eq, scCtrl_eq] at hq ⊢; omega
    simp only [classicalRun_cons, classicalRun_nil, readBit_classicalStep, GateCode.target,
      hq2, hq3, false_and, decide_false, Bool.false_and, Bool.xor_false]
    exact hx2_ge2 q (by simp only [scTmp2_eq, scCtrl_eq] at hq ⊢; omega)
  · simp only [classicalRun_cons, classicalRun_nil, readBit_classicalStep, GateCode.target,
      hne_02, hne_03, false_and, decide_false, Bool.false_and, Bool.xor_false, hx2_sc1]
    exact hx1_sc1
  · simp only [classicalRun_cons, classicalRun_nil, readBit_classicalStep, GateCode.target,
      hne_12, hne_13, false_and, decide_false, Bool.false_and, Bool.xor_false, hx2_sc2]
  · simp only [classicalRun_cons, classicalRun_nil, readBit_classicalStep, GateCode.target,
      GateCode.controls, hsc2_lt, decide_true, Bool.true_and, and_self, hne_23, false_and,
      decide_false, Bool.false_and, Bool.xor_false, List.all_cons, List.all_nil, Bool.and_true,
      hsc2_0, Bool.false_xor, hx2_sc1, hx1_sc1, hx2_sc2]
    rcases gs[k]? with _ | g <;> rfl
  · simp only [classicalRun_cons, classicalRun_nil, readBit_classicalStep, GateCode.target,
      GateCode.controls, hsc3_lt, decide_true, Bool.true_and, and_self, hne_23.symm, hne_A2,
      hne_H2, hne_A3, hne_H3, false_and, decide_false, Bool.false_and, Bool.xor_false,
      List.all_cons, List.all_nil, Bool.and_true, hsc3_0, Bool.false_xor, hwa, hwh]
    rcases gs[k]? with _ | ⟨_ | _, _, _⟩ <;> rfl

private theorem classicalRun_slotCTargetLoop {W K k : ℕ} (hk : k < K) {gs : List GateCode}
    (hgs : ∀ g ∈ gs, WellFormed W g) {u : Fin (simWidth W K) → Bool}
    (hprog : HasProg W K gs u)
    (hctrl : readBit u (scCtrl W K) = false)
    (htmp2 : readBit u (scTmp2 W K) =
      match gs[k]? with
      | none => true
      | some g =>
          (if 0 < g.2.2.length then readBit u (g.2.2.getD 0 0) else true) &&
          (if 1 < g.2.2.length then readBit u (g.2.2.getD 1 0) else true))
    (hact : readBit u (scActNotH W K) =
      match gs[k]? with | none => false | some g => !g.1) :
    classicalRun (slotCTargetLoop W K k) u = classicalSlotTarget gs k u := by
  have hsc4_lt : scCtrl W K < simWidth W K := scBase_add_lt_simWidth (s := 4) (by omega)
  have hloop : ∀ T ≤ W,
      let v := classicalRun ((List.range T).flatMap fun t =>
        [(false, scCtrl W K, [wTgt W k t, scTmp2 W K]),
         (false, t, [scActNotH W K, scCtrl W K]),
         (false, scCtrl W K, [wTgt W k t, scTmp2 W K])]) u
      (∀ q, W ≤ q → readBit v q = readBit u q) ∧
      (∀ t, t < W → readBit v t =
        if t < T then readBit (classicalSlotTarget gs k u) t else readBit u t) := by
    intro T hT
    induction T with
    | zero => exact ⟨fun q _ => rfl, fun t ht => by simp⟩
    | succ T ih =>
      obtain ⟨ih_ge, ih_lt⟩ := ih (by omega)
      set v0 := classicalRun ((List.range T).flatMap fun t =>
        [(false, scCtrl W K, [wTgt W k t, scTmp2 W K]),
         (false, t, [scActNotH W K, scCtrl W K]),
         (false, scCtrl W K, [wTgt W k t, scTmp2 W K])]) u
      have hv0_ge : ∀ q, W ≤ q → readBit v0 q = readBit u q := ih_ge
      have hT_lt : T < W := by omega
      have hT_sim : T < simWidth W K :=
        lt_trans (lt_scBase_of_lt_W hT_lt) (scBase_add_lt_simWidth (s := 0) (by omega))
      have hwt_ge : W ≤ wTgt W k T := by simp [wTgt_eq, slotBase_eq]; omega
      have hsc2_ge : W ≤ scTmp2 W K := by
        have : W ≤ scBase W K := by simp [scBase_eq]
        simp [scTmp2_eq]; omega
      have hsc3_ge : W ≤ scActNotH W K := by
        have : W ≤ scBase W K := by simp [scBase_eq]
        simp [scActNotH_eq]; omega
      have hsc4_ge : W ≤ scCtrl W K := by
        have : W ≤ scBase W K := by simp [scBase_eq]
        simp [scCtrl_eq]; omega
      have hne_T_4 : T ≠ scCtrl W K := by
        have := lt_scBase_of_lt_W (K := K) hT_lt; simp [scCtrl_eq]; omega
      have hne_wt_4 : wTgt W k T ≠ scCtrl W K := by
        have := wTgt_lt_scBase hk hT_lt; simp [scCtrl_eq]; omega
      have hne_sc2_4 : scTmp2 W K ≠ scCtrl W K := by simp [scTmp2_eq, scCtrl_eq]
      have hne_wt_T : wTgt W k T ≠ T := by omega
      have hne_sc2_T : scTmp2 W K ≠ T := by omega
      have hv_eq : classicalRun ((List.range (T + 1)).flatMap fun t =>
          [(false, scCtrl W K, [wTgt W k t, scTmp2 W K]),
           (false, t, [scActNotH W K, scCtrl W K]),
           (false, scCtrl W K, [wTgt W k t, scTmp2 W K])]) u =
          classicalRun
            [(false, scCtrl W K, [wTgt W k T, scTmp2 W K]),
             (false, T, [scActNotH W K, scCtrl W K]),
             (false, scCtrl W K, [wTgt W k T, scTmp2 W K])] v0 := by
        rw [List.range_succ, List.flatMap_append, classicalRun_append]
        simp [v0]
      let g1 : GateCode := (false, scCtrl W K, [wTgt W k T, scTmp2 W K])
      let g2 : GateCode := (false, T, [scActNotH W K, scCtrl W K])
      let v1 := classicalStep g1 v0
      let v2 := classicalStep g2 v1
      let v3 := classicalStep g1 v2
      have hv1_ge (q : ℕ) (hq : q ≠ scCtrl W K) : readBit v1 q = readBit v0 q := by
        simp [v1, g1, readBit_classicalStep, hq]
      have hv1_ctrl : readBit v1 (scCtrl W K) =
          (readBit u (wTgt W k T) && readBit u (scTmp2 W K)) := by
        simp only [v1, g1, readBit_classicalStep, GateCode.target, GateCode.controls, hsc4_lt,
          decide_true, Bool.true_and, and_self, List.all_cons, List.all_nil, Bool.and_true,
          hv0_ge _ hsc4_ge, hctrl, Bool.false_xor, hv0_ge _ hwt_ge, hv0_ge _ hsc2_ge]
      have hv2_ne (q : ℕ) (hq : q ≠ T) : readBit v2 q = readBit v1 q := by
        simp [v2, g2, readBit_classicalStep, hq]
      have hv2_T : readBit v2 T =
          (readBit v0 T ^^ (readBit u (scActNotH W K) &&
            (readBit u (wTgt W k T) && readBit u (scTmp2 W K)))) := by
        simp only [v2, g2, readBit_classicalStep, GateCode.target, GateCode.controls, hT_sim,
          decide_true, Bool.true_and, and_self, List.all_cons, List.all_nil, Bool.and_true,
          hv1_ge T hne_T_4, hv1_ge (scActNotH W K) (by simp [scActNotH_eq, scCtrl_eq]),
          hv0_ge _ hsc3_ge, hv1_ctrl]
      have hv3_ne (q : ℕ) (hq : q ≠ scCtrl W K) : readBit v3 q = readBit v2 q := by
        simp [v3, g1, readBit_classicalStep, hq]
      have hv3_ctrl : readBit v3 (scCtrl W K) = false := by
        simp only [v3, g1, readBit_classicalStep, GateCode.target, GateCode.controls, hsc4_lt,
          decide_true, Bool.true_and, and_self, List.all_cons, List.all_nil, Bool.and_true,
          hv2_ne _ hne_T_4.symm, hv2_ne _ hne_wt_T, hv2_ne _ hne_sc2_T,
          hv1_ctrl, hv1_ge _ hne_wt_4, hv1_ge _ hne_sc2_4, hv0_ge _ hwt_ge, hv0_ge _ hsc2_ge,
          Bool.xor_self]
      rw [hv_eq]
      change (∀ q, W ≤ q → readBit v3 q = readBit u q) ∧
        (∀ t, t < W → readBit v3 t =
          if t < T + 1 then readBit (classicalSlotTarget gs k u) t else readBit u t)
      refine ⟨fun q hq => ?_, fun t ht => ?_⟩
      · by_cases hq4 : q = scCtrl W K
        · subst hq4; rw [hv3_ctrl, hctrl]
        · rw [hv3_ne q hq4, hv2_ne q (by omega), hv1_ge q hq4, hv0_ge q hq]
      · rw [hv3_ne t (by omega)]
        by_cases htT : t = T
        · subst htT
          simp only [Nat.lt_add_one, ↓reduceIte]
          rw [hv2_T, ih_lt t hT_lt]
          simp only [lt_irrefl, ↓reduceIte, read_wTgt hprog hk hT_lt, hact, htmp2]
          dsimp only [classicalSlotTarget]
          rcases hgk : gs[k]? with _ | g
          · simp
          · dsimp only
            cases hg1 : g.1
            · have hwf := hgs g (List.mem_of_getElem? hgk)
              simp only [Bool.not_false, Bool.true_and, Bool.false_eq_true, ↓reduceIte]
              rw [readBit_classicalStep]
              have htg_lt : target g < W := target_lt_W hwf
              have htg_sim : target g < simWidth W K :=
                lt_trans (lt_scBase_of_lt_W htg_lt) (scBase_add_lt_simWidth (s := 0) (by omega))
              have hall := controls_all_eq_pair hg1 hwf u
              by_cases httg : t = target g
              · subst httg
                simp only [GateCode.target, decide_true, htg_sim, and_self, Bool.true_and, hall]
              · simp [GateCode.target, httg]
            · simp
        · have ht_iff : t < T + 1 ↔ t < T := by omega
          rw [hv2_ne t htT, hv1_ge t (by omega), ih_lt t ht]
          simp only [ht_iff]
  refine funext_readBit fun q => ?_
  obtain ⟨hge, hlt⟩ := hloop W le_rfl
  change ∀ q, W ≤ q → readBit (classicalRun (slotCTargetLoop W K k) u) q = readBit u q at hge
  change ∀ t, t < W → readBit (classicalRun (slotCTargetLoop W K k) u) t =
    if t < W then readBit (classicalSlotTarget gs k u) t else readBit u t at hlt
  by_cases hq : q < W
  · rw [hlt q hq]; simp only [hq, ↓reduceIte]
  · rw [hge q (not_lt.mp hq)]
    simp only [classicalSlotTarget]
    rcases hgk : gs[k]? with _ | g
    · rfl
    · cases hg1 : g.1
      · simp only [hg1, Bool.false_eq_true, ↓reduceIte, readBit_classicalStep]
        have hlt_tgt := target_lt_W (hgs g (List.mem_of_getElem? hgk))
        have hne_qt : q ≠ target g := fun h => hq (h ▸ hlt_tgt)
        simp [hne_qt]
      · simp [hg1]

private theorem classicalRun_slotCStage {W K k : ℕ} (hk : k < K) {gs : List GateCode}
    (hgs : ∀ g ∈ gs, WellFormed W g) {x : Fin (simWidth W K) → Bool}
    (hprog : HasProg W K gs x) (hzero : HasZeroScratch W K x) :
    classicalRun (slotCStage W K k) x = classicalSlotTarget gs k x := by
  let u := classicalRun (slotCPrep W K k) x
  obtain ⟨hu_lt, hu_ge, hu_c1, hu_c2, hu_tmp2, hu_act⟩ := readBit_slotCPrep hk hgs hprog hzero
  have hu_prog : HasProg W K gs u := fun i hiW hiSc => by
    rw [hu_lt i hiSc]; exact hprog i hiW hiSc
  have hu_ctrl : readBit u (scCtrl W K) = false := by
    rw [hu_ge (scCtrl W K) le_rfl]
    exact hzero (scCtrl W K) (by simp [scCtrl_eq]) (by simp [scCtrl_eq, ancHBase_eq])
  have hcs_pres (z : Fin (simWidth W K) → Bool) (hxz : ∀ q, q < scBase W K →
    readBit z q = readBit x q)
      (g : GateCode) (hg : g ∈ gs) :
      (if 0 < g.2.2.length then readBit z (g.2.2.getD 0 0) else true) =
        (if 0 < g.2.2.length then readBit x (g.2.2.getD 0 0) else true) ∧
      (if 1 < g.2.2.length then readBit z (g.2.2.getD 1 0) else true) =
        (if 1 < g.2.2.length then readBit x (g.2.2.getD 1 0) else true) := by
    have hwf := hgs g hg
    constructor <;> split_ifs with hl
    · exact hxz _ (lt_scBase_of_lt_W (control_lt_W hwf hl))
    · rfl
    · exact hxz _ (lt_scBase_of_lt_W (control_lt_W hwf hl))
    · rfl
  have hu_tmp2' : readBit u (scTmp2 W K) =
      match gs[k]? with
      | none => true
      | some g =>
          (if 0 < g.2.2.length then readBit u (g.2.2.getD 0 0) else true) &&
          (if 1 < g.2.2.length then readBit u (g.2.2.getD 1 0) else true) := by
    rw [hu_tmp2]
    rcases hgk : gs[k]? with _ | g
    · rfl
    · obtain ⟨h0, h1⟩ := hcs_pres u hu_lt g (List.mem_of_getElem? hgk)
      dsimp only
      rw [h0, h1]
  have hv_eq : classicalRun (slotCTargetLoop W K k) u = classicalSlotTarget gs k u :=
    classicalRun_slotCTargetLoop hk hgs hu_prog hu_ctrl hu_tmp2' hu_act
  let y := classicalSlotTarget gs k x
  have hy_ge : ∀ q, W ≤ q → readBit y q = readBit x q := fun q hq => by
    simp only [y, classicalSlotTarget]
    rcases hgk : gs[k]? with _ | g
    · rfl
    · cases hg1 : g.1
      · simp only [hg1, Bool.false_eq_true, ↓reduceIte, readBit_classicalStep]
        have hlt := target_lt_W (hgs g (List.mem_of_getElem? hgk))
        have : q ≠ target g := fun h => by
          simp only [GateCode.target] at h
          omega
        simp [this]
      · simp [hg1]
  have hy_prog : HasProg W K gs y := fun i hiW hiSc => by
    rw [hy_ge i hiW]; exact hprog i hiW hiSc
  have hy_zero : HasZeroScratch W K y := by
    have hWsc : W ≤ scBase W K := by simp [scBase_eq]
    intro i hiSc hiAnc
    rw [hy_ge i (by omega)]
    exact hzero i hiSc hiAnc
  obtain ⟨hyu_lt, hyu_ge, hyu_c1, hyu_c2, hyu_tmp2, hyu_act⟩ :=
    readBit_slotCPrep hk hgs hy_prog hy_zero
  have hslot_ctrl_pres :
      match gs[k]? with
      | none => True
      | some g =>
          (if 0 < g.2.2.length then readBit y (g.2.2.getD 0 0) else true) =
            (if 0 < g.2.2.length then readBit x (g.2.2.getD 0 0) else true) ∧
          (if 1 < g.2.2.length then readBit y (g.2.2.getD 1 0) else true) =
            (if 1 < g.2.2.length then readBit x (g.2.2.getD 1 0) else true) := by
    rcases hgk : gs[k]? with _ | g
    · trivial
    · have hwf := hgs g (List.mem_of_getElem? hgk)
      simp only [y, classicalSlotTarget, hgk]
      cases hg1 : g.1
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have hne_mem : target g ∉ controls g := target_not_control_slot hg1 hwf
        constructor <;> split_ifs with hl
        · have hmem : g.2.2.getD 0 0 ∈ controls g := by
            rw [GateCode.controls, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl]
            exact List.getElem_mem hl
          have hne : g.2.2.getD 0 0 ≠ target g := fun h => hne_mem (h ▸ hmem)
          rw [readBit_classicalStep]
          simp [GateCode.target] at hne ⊢
          simp [hne]
        · rfl
        · have hmem : g.2.2.getD 1 0 ∈ controls g := by
            rw [GateCode.controls, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl]
            exact List.getElem_mem hl
          have hne : g.2.2.getD 1 0 ≠ target g := fun h => hne_mem (h ▸ hmem)
          rw [readBit_classicalStep]
          simp [GateCode.target] at hne ⊢
          simp [hne]
        · rfl
      · simp
  have hv_ge : ∀ q, W ≤ q → readBit (classicalSlotTarget gs k u) q = readBit u q := by
    intro q hqW
    simp only [classicalSlotTarget]
    rcases hgk : gs[k]? with _ | ⟨b, tg, cs⟩
    · rfl
    · cases b
      · have hlt := target_lt_W (hgs _ (List.mem_of_getElem? hgk))
        simp [readBit_classicalStep, show q ≠ tg by simp at hlt; omega]
      · simp
  have hv_prep : classicalRun (slotCPrep W K k) y = classicalRun (slotCTargetLoop W K k) u := by
    rw [hv_eq]
    refine funext_readBit fun q => ?_
    rcases lt_or_ge q (scBase W K) with hq | hq
    · rw [hyu_lt q hq]
      by_cases hqW : q < W
      · simp only [y, classicalSlotTarget]
        rcases hgk : gs[k]? with _ | g
        · exact (hu_lt q hq).symm
        · dsimp only
          cases hg1 : g.1
          · simp only [Bool.false_eq_true, ↓reduceIte, readBit_classicalStep]
            dsimp only [u]
            rw [hu_lt q hq]
            have hwf := hgs g (List.mem_of_getElem? hgk)
            by_cases hqt : q = target g
            · subst hqt
              have hc := controls_all_eq_pair (K := K) hg1 hwf
              rw [hc u, hc x]
              obtain ⟨h0, h1⟩ := hcs_pres u hu_lt g (List.mem_of_getElem? hgk)
              rw [h0, h1]
            · simp [hqt]
          · simp only [↓reduceIte]; exact (hu_lt q hq).symm
      · rw [hy_ge q (not_lt.mp hqW), hv_ge q (not_lt.mp hqW)]
        exact (hu_lt q hq).symm
    · rcases lt_or_ge q (scCtrl W K) with hq_ctrl | hq_ctrl
      · have hW_sc : W ≤ scBase W K := by simp [scBase_eq]
        rw [hv_ge q (hW_sc.trans hq)]
        have hcases : q = scC1Ok W K ∨ q = scC2Ok W K ∨ q = scTmp2 W K ∨ q = scActNotH W K := by
          simp only [scC1Ok_eq, scC2Ok_eq, scTmp2_eq, scActNotH_eq, scCtrl_eq] at hq hq_ctrl ⊢
          omega
        rcases hcases with rfl | rfl | rfl | rfl
        · rw [hyu_c1, hu_c1]
          rcases hgk : gs[k]? with _ | g
          · rfl
          · rw [hgk] at hslot_ctrl_pres; dsimp only at hslot_ctrl_pres ⊢; rw [hslot_ctrl_pres.1]
        · rw [hyu_c2, hu_c2]
          rcases hgk : gs[k]? with _ | g
          · rfl
          · rw [hgk] at hslot_ctrl_pres; dsimp only at hslot_ctrl_pres ⊢; rw [hslot_ctrl_pres.2]
        · rw [hyu_tmp2, hu_tmp2]
          rcases hgk : gs[k]? with _ | g
          · rfl
          · rw [hgk] at hslot_ctrl_pres
            dsimp only at hslot_ctrl_pres ⊢
            rw [hslot_ctrl_pres.1, hslot_ctrl_pres.2]
        · rw [hyu_act, hu_act]
      · rw [hyu_ge q hq_ctrl]
        have hW_ctrl : W ≤ scCtrl W K := by
          have : W ≤ scBase W K := by simp [scBase_eq]
          simp [scCtrl_eq]; omega
        rw [hv_ge q (hW_ctrl.trans hq_ctrl), hu_ge q hq_ctrl, hy_ge q (hW_ctrl.trans hq_ctrl)]
  change classicalRun ((slotCPrep W K k ++ slotCTargetLoop W K k) ++
    (slotCPrep W K k).reverse) x = y
  rw [classicalRun_append, classicalRun_append]
  change classicalRun (slotCPrep W K k).reverse (classicalRun (slotCTargetLoop W K k) u) = y
  rw [← hv_prep, ← classicalUnrun_eq_classicalRun_reverse]
  exact classicalUnrun_classicalRun (isClassical_slotCPrep hk) y

private theorem isClassical_classicalSlotGate {W K : ℕ} {gs : List GateCode}
    (hgs : ∀ g ∈ gs, WellFormed W g) (k : ℕ) :
    IsClassical (simWidth W K) (classicalSlotGate gs k) := by
  simp only [classicalSlotGate]
  rcases hgk : gs[k]? with _ | g
  · intro g hg; simp at hg
  · cases hg1 : g.1
    · intro g' hg'
      dsimp only at hg'
      rw [hg1] at hg'
      simp only [Bool.false_eq_true, ↓reduceIte, List.mem_singleton] at hg'
      rw [hg']
      have hwf0 := hgs g (List.mem_of_getElem? hgk)
      have hWle : W ≤ simWidth W K := by
        have : W ≤ scBase W K := by simp [scBase_eq]
        have : scBase W K < simWidth W K := scBase_add_lt_simWidth (s := 0) (by omega)
        omega
      rcases g with ⟨_ | _, tg, cs⟩
      · exact ⟨rfl, hwf0.1, hwf0.2.1, fun i hi => lt_of_lt_of_le (hwf0.2.2 i hi) hWle⟩
      · cases hg1
    · intro g' hg'; dsimp only at hg'; rw [hg1] at hg'; simp at hg'

private theorem classicalRun_classicalSlotGate {W K : ℕ} {gs : List GateCode} (k : ℕ)
    (x : Fin (simWidth W K) → Bool) :
    classicalRun (classicalSlotGate gs k) x = classicalSlotTarget gs k x := by
  simp only [classicalSlotGate, classicalSlotTarget]
  rcases gs[k]? with _ | g
  · rfl
  · cases hg1 : g.1 <;> simp [hg1]

private theorem classicalSlotTarget_invol {W K : ℕ} {gs : List GateCode}
    (hgs : ∀ g ∈ gs, WellFormed W g) (k : ℕ) (x : Fin (simWidth W K) → Bool) :
    classicalSlotTarget gs k (classicalSlotTarget gs k x) = x := by
  simp only [classicalSlotTarget]
  rcases hgk : gs[k]? with _ | g
  · rfl
  · cases hg1 : g.1
    · simp only [hg1, Bool.false_eq_true, ↓reduceIte]
      exact classicalStep_classicalStep
        (target_not_control_slot hg1 (hgs g (List.mem_of_getElem? hgk))) x
    · simp [hg1]

private theorem classicalSlotTarget_pres_prog_zero {W K k : ℕ} {gs : List GateCode}
    (hgs : ∀ g ∈ gs, WellFormed W g) {x : Fin (simWidth W K) → Bool} :
    (HasProg W K gs (classicalSlotTarget gs k x) ↔ HasProg W K gs x) ∧
    (HasZeroScratch W K (classicalSlotTarget gs k x) ↔ HasZeroScratch W K x) := by
  have hge : ∀ q, W ≤ q → readBit (classicalSlotTarget gs k x) q = readBit x q := fun q hq => by
    simp only [classicalSlotTarget]
    rcases hgk : gs[k]? with _ | g
    · rfl
    · cases hg1 : g.1
      · have hlt := target_lt_W (hgs g (List.mem_of_getElem? hgk))
        simp [hg1, readBit_classicalStep,
          show q ≠ target g by simp only [GateCode.target]; omega]
      · simp [hg1]
  constructor
  · constructor <;> intro h i hiW hiSc
    · have := h i hiW hiSc; rwa [hge i hiW] at this
    · rw [hge i hiW]; exact h i hiW hiSc
  · have hWsc : W ≤ scBase W K := by simp [scBase_eq]
    constructor <;> intro h i hiSc hiAnc
    · have := h i hiSc hiAnc; rwa [hge i (by omega)] at this
    · rw [hge i (by omega)]; exact h i hiSc hiAnc

/-- `slotCStage W K k` acts identically to `classicalSlotGate gs k` on states satisfying
`HasProgAndZeroScratch W K gs ψ`. -/
theorem eval_slotCStage {W K k : ℕ} (hk : k < K) {gs : List GateCode}
    (hgs : ∀ g ∈ gs, WellFormed W g) (ψ : Qubits (simWidth W K))
    (hψ : HasProgAndZeroScratch W K gs ψ) :
    Circuit.eval (Circuit.ofCodes (simWidth W K) (slotCStage W K k)) ψ =
      Circuit.eval (Circuit.ofCodes (simWidth W K) (classicalSlotGate gs k)) ψ := by
  have hcl_stage := isClassical_slotCStage hk (W := W) (K := K)
  have hcl_gate : IsClassical (simWidth W K) (classicalSlotGate gs k) :=
    isClassical_classicalSlotGate hgs k
  ext y
  rw [Circuit.eval_ofCodes_apply hcl_stage, Circuit.eval_ofCodes_apply hcl_gate]
  by_cases hy : HasProg W K gs y ∧ HasZeroScratch W K y
  · have hstep : classicalRun (slotCStage W K k) (classicalSlotTarget gs k y) = y := by
      have hpres := classicalSlotTarget_pres_prog_zero (W := W) (K := K) hgs (k := k) (x := y)
      rw [classicalRun_slotCStage hk hgs (hpres.1.mpr hy.1) (hpres.2.mpr hy.2),
        classicalSlotTarget_invol hgs k y]
    have hun : classicalUnrun (slotCStage W K k) y = classicalSlotTarget gs k y := by
      conv_lhs => rw [← hstep]
      exact classicalUnrun_classicalRun hcl_stage _
    have hgate : classicalUnrun (classicalSlotGate gs k) y = classicalSlotTarget gs k y := by
      have hrun : classicalRun (classicalSlotGate gs k) (classicalSlotTarget gs k y) = y := by
        rw [classicalRun_classicalSlotGate, classicalSlotTarget_invol hgs k y]
      conv_lhs => rw [← hrun]
      exact classicalUnrun_classicalRun hcl_gate _
    rw [hun, hgate]
  · have hz1 : ψ.ofLp (classicalUnrun (slotCStage W K k) y) = 0 := by
      by_contra hne
      obtain ⟨hprog_z, hzero_z⟩ := hψ _ hne
      have hy' : classicalRun (slotCStage W K k) (classicalUnrun (slotCStage W K k) y) = y :=
        classicalRun_classicalUnrun hcl_stage y
      rw [classicalRun_slotCStage hk hgs hprog_z hzero_z] at hy'
      have hpres := classicalSlotTarget_pres_prog_zero (W := W) (K := K) hgs (k := k)
        (x := classicalUnrun (slotCStage W K k) y)
      rw [hy'] at hpres
      exact hy ⟨hpres.1.mpr hprog_z, hpres.2.mpr hzero_z⟩
    have hz2 : ψ.ofLp (classicalUnrun (classicalSlotGate gs k) y) = 0 := by
      by_contra hne
      obtain ⟨hprog_z, hzero_z⟩ := hψ _ hne
      have hy' : classicalRun (classicalSlotGate gs k) (classicalUnrun (classicalSlotGate gs k) y) =
          y := classicalRun_classicalUnrun hcl_gate y
      rw [classicalRun_classicalSlotGate] at hy'
      have hpres := classicalSlotTarget_pres_prog_zero (W := W) (K := K) hgs (k := k)
        (x := classicalUnrun (classicalSlotGate gs k) y)
      rw [hy'] at hpres
      exact hy ⟨hpres.1.mpr hprog_z, hpres.2.mpr hzero_z⟩
    rw [hz1, hz2]

/-! ### Section 3: Hadamard Stage Evaluation (`slotHStage`) & Single-Slot Equivalence -/

/-- Hadamard list applied by `slotHStage W K k` on the first `T` work wires. -/
@[expose] def hadStepList (W K : ℕ) (gs : List GateCode) (k T : ℕ) : List GateCode :=
  (List.range T).map fun t => (true, if gs[k]? = some (true, t, []) then t else ancH W K k t, [])

private theorem eval_conj_classical_single {m : ℕ} {g : GateCode} (hg0 : g.1 = false)
    (hwf : WellFormed m g) {q : ℕ} (hq : q < m) (hqt : q ≠ target g) (hqc : q ∉ controls g)
    (ψ : Qubits m) :
    Circuit.eval (Circuit.ofCodes m [g])
      (Circuit.eval (Circuit.ofCodes m [(true, q, [])])
        (Circuit.eval (Circuit.ofCodes m [g]) ψ)) =
      Circuit.eval (Circuit.ofCodes m [(true, q, [])]) ψ := by
  rw [Circuit.eval_hadamard_comm_gate hq hwf hqt hqc]
  congr 1
  have hcl : IsClassical m [g] := fun g' hg' => by rw [List.mem_singleton.mp hg']; exact ⟨hg0, hwf⟩
  ext y
  rw [Circuit.eval_ofCodes_apply hcl, Circuit.eval_ofCodes_apply hcl]
  simp [classicalStep_classicalStep (target_notMem_of_wellFormed hg0 hwf)]

private theorem eval_classical_gate_readBit_anc {m : ℕ} {g : GateCode} (hg0 : g.1 = false)
    (hwf : WellFormed m g) (ψ : Qubits m) {q : ℕ} (hq : q ≠ target g)
    (hψ : ∀ z, ψ.ofLp z ≠ 0 → readBit z q = false) :
    ∀ z, (Circuit.eval (Circuit.ofCodes m [g]) ψ).ofLp z ≠ 0 → readBit z q = false := by
  intro z hz
  have hcl : IsClassical m [g] := fun g' hg' => by rw [List.mem_singleton.mp hg']; exact ⟨hg0, hwf⟩
  rw [Circuit.eval_ofCodes_apply hcl] at hz
  have hq_unrun : readBit (classicalUnrun [g] z) q = readBit z q := by
    simp [classicalUnrun, readBit_classicalStep, hq]
  rw [← hq_unrun]
  exact hψ _ hz

private theorem eval_hadamard_preserves_readBit {m a q : ℕ} (ha : a < m) (hne : q ≠ a)
    (ψ : Qubits m) (P : Bool → Prop)
    (hψ : ∀ z, ψ.ofLp z ≠ 0 → P (readBit z q)) :
    ∀ z, (Circuit.eval (Circuit.ofCodes m [(true, a, [])]) ψ).ofLp z ≠ 0 → P (readBit z q) := by
  intro z hz
  rw [eval_ofCodes_hadamard_apply ha] at hz
  by_cases hz0 : ψ.ofLp (Function.update z ⟨a, ha⟩ false) = 0
  · by_cases hz1 : ψ.ofLp (Function.update z ⟨a, ha⟩ true) = 0
    · simp [hz0, hz1] at hz
    · have h1 := hψ _ hz1
      have hr : readBit (Function.update z ⟨a, ha⟩ true) q = readBit z q := by
        by_cases hqm : q < m
        · rw [readBit_of_lt _ hqm, readBit_of_lt _ hqm,
            Function.update_of_ne (fun h => hne (congrArg Fin.val h))]
        · rw [readBit_of_le _ (not_lt.mp hqm), readBit_of_le _ (not_lt.mp hqm)]
      rwa [hr] at h1
  · have h0 := hψ _ hz0
    have hr : readBit (Function.update z ⟨a, ha⟩ false) q = readBit z q := by
      by_cases hqm : q < m
      · rw [readBit_of_lt _ hqm, readBit_of_lt _ hqm,
          Function.update_of_ne (fun h => hne (congrArg Fin.val h))]
      · rw [readBit_of_le _ (not_lt.mp hqm), readBit_of_le _ (not_lt.mp hqm)]
    rwa [hr] at h0

/-- State-support invariant: program bits match `gs` and first 5 scratch bits are `0`. -/
@[expose] def HasProgAndZeroUpTo5 (W K : ℕ) (gs : List GateCode)
    (ψ : Qubits (simWidth W K)) : Prop :=
  ∀ z, ψ.ofLp z ≠ 0 →
    HasProg W K gs z ∧ ∀ i, scBase W K ≤ i → i < scBase W K + 5 → readBit z i = false

theorem hasProgAndZero_hadamard {W K a : ℕ} (ha : a < simWidth W K)
    (ha_lt_or_ge : a < W ∨ ancHBase W K ≤ a) {gs : List GateCode}
    (ψ : Qubits (simWidth W K)) (hψ : HasProgAndZeroScratch W K gs ψ) :
    HasProgAndZeroScratch W K gs (Circuit.eval (Circuit.ofCodes (simWidth W K) [(true, a,
      [])]) ψ) := by
  intro z hz
  rw [eval_ofCodes_hadamard_apply ha] at hz
  have hWsc : W ≤ scBase W K := by simp [scBase_eq]
  have hfrom : ∀ b : Bool, ψ.ofLp (Function.update z ⟨a, ha⟩ b) ≠ 0 →
      HasProg W K gs z ∧ HasZeroScratch W K z := by
    intro b hb
    obtain ⟨hp, hzc⟩ := hψ _ hb
    refine ⟨fun i hiW hiSc => ?_, fun i hiSc hiAnc => ?_⟩
    · have hne : i ≠ a := by rcases ha_lt_or_ge with h | h <;> simp [ancHBase_eq] at h ⊢ <;> omega
      have hi_sim : i < simWidth W K :=
        lt_of_lt_of_le hiSc (by simp [simWidth_eq, scBase_eq, slotSize_eq]; omega)
      have := hp i hiW hiSc
      rwa [readBit_of_lt _ hi_sim, Function.update_of_ne (fun h => hne (congrArg Fin.val h)),
        ← readBit_of_lt z hi_sim] at this
    · have hne : i ≠ a := by rcases ha_lt_or_ge with h | h <;> omega
      have hi_sim : i < simWidth W K :=
        lt_of_lt_of_le hiAnc (by simp [simWidth_eq, ancHBase_eq, scBase_eq, slotSize_eq])
      have := hzc i hiSc hiAnc
      rwa [readBit_of_lt _ hi_sim, Function.update_of_ne (fun h => hne (congrArg Fin.val h)),
        ← readBit_of_lt z hi_sim] at this
  by_cases h0 : ψ.ofLp (Function.update z ⟨a, ha⟩ false) = 0
  · by_cases h1 : ψ.ofLp (Function.update z ⟨a, ha⟩ true) = 0
    · simp [h0, h1] at hz
    · exact hfrom true h1
  · exact hfrom false h0

private theorem hasProgAndZeroUpTo5_hadamard {W K a : ℕ} (ha : a < simWidth W K)
    (ha_lt_or_ge : a < W ∨ ancHBase W K ≤ a) {gs : List GateCode}
    (ψ : Qubits (simWidth W K)) (hψ : HasProgAndZeroUpTo5 W K gs ψ) :
    HasProgAndZeroUpTo5 W K gs (Circuit.eval (Circuit.ofCodes (simWidth W K) [(true, a,
      [])]) ψ) := by
  intro z hz
  rw [eval_ofCodes_hadamard_apply ha] at hz
  have hWsc : W ≤ scBase W K := by simp [scBase_eq]
  have hfrom : ∀ b : Bool, ψ.ofLp (Function.update z ⟨a, ha⟩ b) ≠ 0 →
      HasProg W K gs z ∧ ∀ i, scBase W K ≤ i → i < scBase W K + 5 → readBit z i = false := by
    intro b hb
    obtain ⟨hp, hzc⟩ := hψ _ hb
    refine ⟨fun i hiW hiSc => ?_, fun i hiSc hi5 => ?_⟩
    · have hne : i ≠ a := by rcases ha_lt_or_ge with h | h <;> simp [ancHBase_eq] at h ⊢ <;> omega
      have hi_sim : i < simWidth W K :=
        lt_of_lt_of_le hiSc (by simp [simWidth_eq, scBase_eq, slotSize_eq]; omega)
      have := hp i hiW hiSc
      rwa [readBit_of_lt _ hi_sim, Function.update_of_ne (fun h => hne (congrArg Fin.val h)),
        ← readBit_of_lt z hi_sim] at this
    · have hne : i ≠ a := by
        rcases ha_lt_or_ge with h | h
        · omega
        · simp [ancHBase_eq] at h; omega
      have := hzc i hiSc hi5
      have hi_sim : i < simWidth W K :=
        lt_of_lt_of_le hi5 (by simp [simWidth_eq, scBase_eq, slotSize_eq]; omega)
      rwa [readBit_of_lt _ hi_sim, Function.update_of_ne (fun h => hne (congrArg Fin.val h)),
        ← readBit_of_lt z hi_sim] at this
  by_cases h0 : ψ.ofLp (Function.update z ⟨a, ha⟩ false) = 0
  · by_cases h1 : ψ.ofLp (Function.update z ⟨a, ha⟩ true) = 0
    · simp [h0, h1] at hz
    · exact hfrom true h1
  · exact hfrom false h0

private theorem eval_slotHStep {W K k t : ℕ} (hk : k < K) (ht : t < W) {gs : List GateCode}
    (hgs : ∀ g ∈ gs, WellFormed W g) (ψ : Qubits (simWidth W K))
    (hψ : HasProgAndZeroUpTo5 W K gs ψ)
    (hact : ∀ z, ψ.ofLp z ≠ 0 →
      readBit z (scActH W K) = match gs[k]? with | none => false | some g => g.1)
    (_hanc : ∀ z, ψ.ofLp z ≠ 0 → readBit z (ancH W K k t) = false) :
    Circuit.eval (Circuit.ofCodes (simWidth W K) (slotHStep W K k t)) ψ =
      Circuit.eval (Circuit.ofCodes (simWidth W K)
        [(true, if gs[k]? = some (true, t, []) then t else ancH W K k t, [])]) ψ := by
  let gc : GateCode := (false, scCtrl W K, [scActH W K, wTgt W k t])
  have hwt_lt : wTgt W k t < scBase W K := wTgt_lt_scBase hk ht
  have hwt_sim : wTgt W k t < simWidth W K :=
    lt_trans hwt_lt (scBase_add_lt_simWidth (s := 0) (by omega))
  have hsc4_lt : scCtrl W K < simWidth W K := scBase_add_lt_simWidth (s := 4) (by omega)
  have hsc5_lt : scActH W K < simWidth W K := scBase_add_lt_simWidth (s := 5) (by omega)
  have ht_sim : t < simWidth W K :=
    lt_trans (lt_scBase_of_lt_W ht) (scBase_add_lt_simWidth (s := 0) (by omega))
  have ha_sim : ancH W K k t < simWidth W K := ancH_lt_simWidth hk ht
  have hgc_wf : WellFormed (simWidth W K) gc := by
    have h1 : scCtrl W K ≠ scActH W K := by simp [scCtrl_eq, scActH_eq]
    have h2 : scCtrl W K ≠ wTgt W k t := by simp only [scCtrl_eq]; omega
    have h3 : scActH W K ≠ wTgt W k t := by simp only [scActH_eq]; omega
    refine ⟨by simp, by simp [h1, h2, h3], fun q hq => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl <;> assumption
  have hcl_gc : IsClassical (simWidth W K) [gc] := fun g hg => by
    rw [List.mem_singleton.mp hg]; exact ⟨rfl, hgc_wf⟩
  have hψ1_ctrl : ∀ z, (Circuit.eval (Circuit.ofCodes (simWidth W K) [gc]) ψ).ofLp z ≠ 0 →
      z ⟨scCtrl W K, hsc4_lt⟩ = decide (gs[k]? = some (true, t, [])) := by
    intro z hz
    rw [Circuit.eval_ofCodes_apply hcl_gc] at hz
    have hp := (hψ _ hz).1
    have hz0 := (hψ _ hz).2
    have hact_u := hact _ hz
    have hctrl_0 : readBit (classicalUnrun [gc] z) (scCtrl W K) = false :=
      hz0 (scCtrl W K) (by simp [scCtrl_eq]) (by simp [scCtrl_eq])
    have hun_eq : z ⟨scCtrl W K, hsc4_lt⟩ =
        readBit (classicalStep gc (classicalUnrun [gc] z)) (scCtrl W K) := by
      have hz_eq : z = classicalRun [gc] (classicalUnrun [gc] z) :=
        (classicalRun_classicalUnrun hcl_gc z).symm
      conv_lhs => rw [← readBit_of_lt z hsc4_lt, hz_eq]
      rfl
    rw [hun_eq, readBit_classicalStep]
    have hact_eq : readBit (classicalUnrun [gc] z) (scActH W K) =
        match gs[k]? with | none => false | some g => g.1 := hact_u
    have hwt_eq : readBit (classicalUnrun [gc] z) (wTgt W k t) =
        match gs[k]? with | none => false | some g => decide (t = g.2.1) := read_wTgt hp hk ht
    simp only [gc, GateCode.target, GateCode.controls, decide_true, hsc4_lt, and_self,
      Bool.true_and, List.all_cons, List.all_nil, Bool.and_true, hctrl_0, Bool.false_xor,
      hact_eq, hwt_eq]
    rcases hgk : gs[k]? with _ | ⟨b, u, cs⟩
    · simp
    · have hwf_g := hgs _ (List.mem_of_getElem? hgk)
      rcases b
      · simp
      · have hcs : cs = [] := hwf_g.2
        subst hcs
        by_cases htu : t = u
        · subst htu; simp
        · simp [htu, eq_comm]
  have hct : scCtrl W K ≠ t := by
    have := lt_scBase_of_lt_W (K := K) ht; simp only [scCtrl_eq]; omega
  have hca : scCtrl W K ≠ ancH W K k t := by
    simp only [scCtrl_eq, ancH_eq, ancHBase_eq]; omega
  have hta : t ≠ ancH W K k t := by
    have := lt_scBase_of_lt_W (K := K) ht; simp only [ancH_eq, ancHBase_eq]; omega
  rw [slotHStep_eq, Circuit.ofCodes_append, Circuit.eval_append, Circuit.ofCodes_append,
    Circuit.eval_append]
  by_cases hmatch : gs[k]? = some (true, t, [])
  · simp only [hmatch, ↓reduceIte]
    rw [eval_cHadamardGates_true hsc4_lt ht_sim ha_sim hct hca hta _ (fun z hz => by
      rw [hψ1_ctrl z hz, decide_eq_true hmatch])]
    exact eval_conj_classical_single (g := gc) rfl hgc_wf ht_sim
      (by simp only [gc, GateCode.target, ne_eq]; exact hct.symm)
      (by
        simp only [gc, GateCode.controls, List.mem_cons, List.not_mem_nil, or_false, not_or]
        exact ⟨by have := lt_scBase_of_lt_W (K := K) ht; simp only [scActH_eq]; omega,
          by simp only [wTgt_eq, slotBase_eq]; omega⟩) ψ
  · simp only [hmatch, ↓reduceIte]
    rw [eval_cHadamardGates_false hsc4_lt ht_sim ha_sim hct hca hta _ (fun z hz => by
      rw [hψ1_ctrl z hz, decide_eq_false hmatch])]
    exact eval_conj_classical_single (g := gc) rfl hgc_wf ha_sim
      (by simp only [gc, GateCode.target, ne_eq]; exact hca.symm)
      (by
        simp only [gc, GateCode.controls, List.mem_cons, List.not_mem_nil, or_false, not_or]
        exact ⟨by simp only [scActH_eq, ancH_eq, ancHBase_eq]; omega,
          by have := wTgt_lt_scBase hk ht; simp only [ancH_eq, ancHBase_eq]; omega⟩) ψ

/-- `slotHStage W K k` applies `hadStepList W K gs k W` on valid simulator states. -/
theorem eval_slotHStage {W K k : ℕ} (hk : k < K) {gs : List GateCode}
    (hgs : ∀ g ∈ gs, WellFormed W g) (ψ : Qubits (simWidth W K))
    (hψ : HasProgAndZeroScratch W K gs ψ)
    (hanc : ZeroAncFrom W K k ψ) :
    Circuit.eval (Circuit.ofCodes (simWidth W K) (slotHStage W K k)) ψ =
      Circuit.eval (Circuit.ofCodes (simWidth W K) (hadStepList W K gs k W)) ψ := by
  let ga : GateCode := (false, scActH W K, [wActive W k, wIsH W k])
  have hwA_lt : wActive W k < scBase W K := wActive_lt_scBase hk
  have hwH_lt : wIsH W k < scBase W K := wIsH_lt_scBase hk
  have hwA_sim : wActive W k < simWidth W K :=
    lt_trans hwA_lt (scBase_add_lt_simWidth (s := 0) (by omega))
  have hwH_sim : wIsH W k < simWidth W K :=
    lt_trans hwH_lt (scBase_add_lt_simWidth (s := 0) (by omega))
  have hsc5_lt : scActH W K < simWidth W K := scBase_add_lt_simWidth (s := 5) (by omega)
  have hga_wf : WellFormed (simWidth W K) ga := by
    have h1 : scActH W K ≠ wActive W k := by simp only [scActH_eq]; omega
    have h2 : scActH W K ≠ wIsH W k := by simp only [scActH_eq]; omega
    have h3 : wActive W k ≠ wIsH W k := by simp [wActive_eq, wIsH_eq]
    refine ⟨by simp, by simp [h1, h2, h3], fun q hq => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl <;> assumption
  have hcl_ga : IsClassical (simWidth W K) [ga] := fun g hg => by
    rw [List.mem_singleton.mp hg]; exact ⟨rfl, hga_wf⟩
  let ψa := Circuit.eval (Circuit.ofCodes (simWidth W K) [ga]) ψ
  have hψa_prog : HasProgAndZeroUpTo5 W K gs ψa := fun z hz => by
    rw [Circuit.eval_ofCodes_apply hcl_ga] at hz
    obtain ⟨hp, hzc⟩ := hψ _ hz
    have hne : ∀ q, q ≠ scActH W K → readBit z q = readBit (classicalUnrun [ga] z) q :=
      fun q hq => by
      have hz_eq : z = classicalRun [ga] (classicalUnrun [ga] z) :=
        (classicalRun_classicalUnrun hcl_ga z).symm
      conv_lhs => rw [hz_eq]
      simp [classicalRun, readBit_classicalStep, ga, hq]
    refine ⟨fun i hiW hiSc => ?_, fun i hiSc hi5 => ?_⟩
    · rw [hne i (by simp only [scActH_eq]; omega)]; exact hp i hiW hiSc
    · rw [hne i (by simp only [scActH_eq] at *; omega)]
      exact hzc i hiSc (by simp [ancHBase_eq]; omega)
  have hψa_act : ∀ z, ψa.ofLp z ≠ 0 →
      readBit z (scActH W K) = match gs[k]? with | none => false | some g => g.1 := by
    intro z hz
    rw [Circuit.eval_ofCodes_apply hcl_ga] at hz
    obtain ⟨hp, hzc⟩ := hψ _ hz
    have h0 : readBit (classicalUnrun [ga] z) (scActH W K) = false :=
      hzc (scActH W K) (by simp [scActH_eq]) (by simp [scActH_eq, ancHBase_eq])
    have hz_eq : z = classicalRun [ga] (classicalUnrun [ga] z) :=
      (classicalRun_classicalUnrun hcl_ga z).symm
    conv_lhs => rw [hz_eq]
    simp only [classicalRun, List.foldl_cons, List.foldl_nil, readBit_classicalStep, ga,
      GateCode.target, GateCode.controls, hsc5_lt, decide_true, and_self, Bool.true_and,
      List.all_cons, List.all_nil, Bool.and_true, h0, Bool.false_xor, read_wActive hp hk,
      read_wIsH hp hk]
    rcases gs[k]? with _ | g <;> simp
  have hψa_anc : ∀ z, ψa.ofLp z ≠ 0 → ∀ t, t < W → readBit z (ancH W K k t) = false := by
    intro z hz t ht
    rw [Circuit.eval_ofCodes_apply hcl_ga] at hz
    have hne : ancH W K k t ≠ scActH W K := by simp [ancH_eq, ancHBase_eq, scActH_eq]; omega
    have hz_eq : z = classicalRun [ga] (classicalUnrun [ga] z) :=
      (classicalRun_classicalUnrun hcl_ga z).symm
    rw [hz_eq]
    simp only [classicalRun_cons, classicalRun_nil, readBit_classicalStep, ga, GateCode.target,
      hne, false_and, decide_false, Bool.false_and, Bool.xor_false]
    exact hanc _ hz k le_rfl hk t ht
  have hloop : ∀ T ≤ W,
      Circuit.eval (Circuit.ofCodes (simWidth W K)
        ((List.range T).flatMap fun t => slotHStep W K k t)) ψa =
      Circuit.eval (Circuit.ofCodes (simWidth W K) (hadStepList W K gs k T)) ψa ∧
      HasProgAndZeroUpTo5 W K gs
        (Circuit.eval (Circuit.ofCodes (simWidth W K) (hadStepList W K gs k T)) ψa) ∧
      (∀ z, (Circuit.eval (Circuit.ofCodes (simWidth W K) (hadStepList W K gs k T)) ψa).ofLp z ≠ 0 →
        readBit z (scActH W K) = match gs[k]? with | none => false | some g => g.1) ∧
      (∀ z, (Circuit.eval (Circuit.ofCodes (simWidth W K) (hadStepList W K gs k T)) ψa).ofLp z ≠ 0 →
        ∀ t, T ≤ t → t < W → readBit z (ancH W K k t) = false) := by
    intro T hT
    induction T with
    | zero =>
      have h0 : Circuit.eval (Circuit.ofCodes (simWidth W K) (hadStepList W K gs k 0)) ψa = ψa := by
        simp [hadStepList]
      rw [h0]
      exact ⟨by simp, hψa_prog, hψa_act, fun z hz t _ ht => hψa_anc z hz t ht⟩
    | succ T ih =>
      obtain ⟨ih_eq, ih_prog, ih_act, ih_anc⟩ := ih (by omega)
      have hT_lt : T < W := by omega
      let qT := if gs[k]? = some (true, T, []) then T else ancH W K k T
      have hqT_sim : qT < simWidth W K := by
        dsimp only [qT]; split_ifs
        · exact lt_trans (lt_scBase_of_lt_W hT_lt) (scBase_add_lt_simWidth (s := 0) (by omega))
        · exact ancH_lt_simWidth hk hT_lt
      have hqT_range : qT < W ∨ ancHBase W K ≤ qT := by
        dsimp only [qT]; split_ifs
        · exact Or.inl hT_lt
        · exact Or.inr (by simp only [ancH_eq]; omega)
      have hqT_ne5 : scActH W K ≠ qT := by
        dsimp only [qT]; split_ifs
        · have := lt_scBase_of_lt_W (K := K) hT_lt; simp only [scActH_eq]; omega
        · simp only [scActH_eq, ancH_eq, ancHBase_eq]; omega
      have hstep := eval_slotHStep hk hT_lt hgs _ ih_prog ih_act
        (fun z hz => ih_anc z hz T le_rfl hT_lt)
      have hsub : hadStepList W K gs k (T + 1) = hadStepList W K gs k T ++ [(true, qT, [])] := by
        simp [hadStepList, List.range_succ, qT]
      have heq : Circuit.eval (Circuit.ofCodes (simWidth W K)
          ((List.range (T + 1)).flatMap fun t => slotHStep W K k t)) ψa =
          Circuit.eval (Circuit.ofCodes (simWidth W K) (hadStepList W K gs k (T + 1))) ψa := by
        rw [List.range_succ, List.flatMap_append, Circuit.ofCodes_append, Circuit.eval_append,
          ih_eq, List.flatMap_cons, List.flatMap_nil, List.append_nil, hstep, hsub,
          Circuit.ofCodes_append, Circuit.eval_append]
      refine ⟨heq, ?_, ?_, ?_⟩
      · rw [hsub, Circuit.ofCodes_append, Circuit.eval_append]
        exact hasProgAndZeroUpTo5_hadamard hqT_sim hqT_range _ ih_prog
      · rw [hsub, Circuit.ofCodes_append, Circuit.eval_append]
        exact eval_hadamard_preserves_readBit hqT_sim hqT_ne5 _
          (fun b => b = match gs[k]? with | none => false | some g => g.1) ih_act
      · intro z hz t ht1 ht2
        rw [hsub, Circuit.ofCodes_append, Circuit.eval_append] at hz
        have hqt_anc : ancH W K k t ≠ qT := by
          dsimp only [qT]; split_ifs
          · have := lt_scBase_of_lt_W (K := K) hT_lt; simp [ancH_eq, ancHBase_eq]; omega
          · simp only [ancH_eq]; omega
        exact eval_hadamard_preserves_readBit hqT_sim hqt_anc _ (· = false)
          (fun z' hz' => ih_anc z' hz' t (by omega) ht2) z hz
  obtain ⟨hmid, _, _, _⟩ := hloop W le_rfl
  rw [slotHStage_eq, Circuit.ofCodes_append, Circuit.eval_append, Circuit.ofCodes_append,
    Circuit.eval_append]
  change Circuit.eval (Circuit.ofCodes (simWidth W K) [ga])
    (Circuit.eval (Circuit.ofCodes (simWidth W K)
      ((List.range W).flatMap fun t => slotHStep W K k t)) ψa) = _
  rw [hmid]
  have hcomm : ∀ g ∈ hadStepList W K gs k W,
      WellFormed (simWidth W K) g ∧ g.1 = true ∧ g.target ≠ scActH W K ∧
        g.target ≠ wActive W k ∧ g.target ≠ wIsH W k := by
    intro g hg
    simp only [hadStepList, List.mem_map, List.mem_range] at hg
    obtain ⟨t, ht, rfl⟩ := hg
    dsimp only [GateCode.target]
    split_ifs
    · have hts : t < simWidth W K :=
        lt_trans (lt_scBase_of_lt_W ht) (scBase_add_lt_simWidth (s := 0) (by omega))
      have hwA_lt' : W ≤ wActive W k := by simp [wActive_eq, slotBase_eq]
      have hwH_lt' : W ≤ wIsH W k := by simp [wIsH_eq, slotBase_eq]; omega
      exact ⟨⟨hts, rfl⟩, rfl,
        by have := lt_scBase_of_lt_W (K := K) ht; simp only [scActH_eq]; omega,
        by omega, by omega⟩
    · exact ⟨⟨ancH_lt_simWidth hk ht, rfl⟩, rfl,
        by simp only [scActH_eq, ancH_eq, ancHBase_eq]; omega,
        by simp only [ancH_eq, ancHBase_eq]; omega, by simp only [ancH_eq, ancHBase_eq]; omega⟩
  have hcomm_ga : ∀ (L : List GateCode),
      (∀ g ∈ L, WellFormed (simWidth W K) g ∧ g.1 = true ∧ g.target ≠ scActH W K ∧
        g.target ≠ wActive W k ∧ g.target ≠ wIsH W k) →
      ∀ φ : Qubits (simWidth W K),
      Circuit.eval (Circuit.ofCodes (simWidth W K) [ga])
        (Circuit.eval (Circuit.ofCodes (simWidth W K) L) φ) =
      Circuit.eval (Circuit.ofCodes (simWidth W K) L)
        (Circuit.eval (Circuit.ofCodes (simWidth W K) [ga]) φ) := by
    intro L
    induction L with
    | nil => intro _ φ; simp
    | cons g rest ih =>
      intro hL φ
      have hg := hL g List.mem_cons_self
      have hrest : ∀ g' ∈ rest, WellFormed (simWidth W K) g' ∧ g'.1 = true ∧
          g'.target ≠ scActH W K ∧ g'.target ≠ wActive W k ∧ g'.target ≠ wIsH W k :=
        fun g' hg' => hL g' (List.mem_cons_of_mem _ hg')
      rcases g with ⟨b, a, cs⟩
      have hb : b = true := hg.2.1
      subst hb
      rcases cs with _ | ⟨c, cs'⟩
      · rw [show (true, a, []) :: rest = [(true, a, [])] ++ rest from rfl,
          Circuit.ofCodes_append, Circuit.eval_append, Circuit.eval_append]
        have hc1 : Circuit.eval (Circuit.ofCodes (simWidth W K) [ga])
            (Circuit.eval (Circuit.ofCodes (simWidth W K) [(true, a, [])]) φ) =
            Circuit.eval (Circuit.ofCodes (simWidth W K) [(true, a, [])])
              (Circuit.eval (Circuit.ofCodes (simWidth W K) [ga]) φ) :=
          Circuit.eval_hadamard_comm_gate hg.1.1 hga_wf hg.2.2.1
            (by simp [ga, GateCode.controls, hg.2.2.2.1, hg.2.2.2.2]) φ
        rw [ih hrest]
        exact congrArg (Circuit.eval (Circuit.ofCodes (simWidth W K) rest)) hc1
      · exact absurd hg.1.2 (List.cons_ne_nil c cs')
  rw [hcomm_ga (hadStepList W K gs k W) hcomm ψa]
  congr 1
  dsimp only [ψa]
  ext y
  rw [Circuit.eval_ofCodes_apply hcl_ga, Circuit.eval_ofCodes_apply hcl_ga]
  simp [classicalStep_classicalStep (target_notMem_of_wellFormed rfl hga_wf)]

/-- Equation lemma for `classicalSlotGate`. -/
theorem classicalSlotGate_eq (gs : List GateCode) (k : ℕ) :
    classicalSlotGate gs k =
      match gs[k]? with
      | none => []
      | some g => if g.1 then [] else [g] := rfl

/-- Equation lemma for `slotAncH`. -/
theorem slotAncH_eq (W K : ℕ) (gs : List GateCode) (k : ℕ) :
    slotAncH W K gs k = (List.range W).filterMap fun t =>
      if gs[k]? = some (true, t, []) then none else some (true, ancH W K k t, []) := rfl

/-- Equation lemma for `simAncH`. -/
theorem simAncH_eq (W K : ℕ) (gs : List GateCode) :
    simAncH W K gs = (List.range K).flatMap (slotAncH W K gs) := rfl

/-- Equation lemma for `hadStepList`. -/
theorem hadStepList_eq (W K : ℕ) (gs : List GateCode) (k T : ℕ) :
    hadStepList W K gs k T = (List.range T).map fun t =>
      (true, if gs[k]? = some (true, t, []) then t else ancH W K k t, []) := rfl

end Papers.arxiv_2510_01953
