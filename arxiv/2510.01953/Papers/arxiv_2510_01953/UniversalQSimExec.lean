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

public import Papers.arxiv_2510_01953.HadamardPrimitives

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Universal Quantum Circuit Execution Gadget (`simCodes`)

This module constructs and verifies `simCodes W K`, a fixed `{H, NOT, CNOT, Toffoli}` quantum
circuit on `simWidth W K = W + K * (4 * W + 4) + 6` qubits and `K * (16 * W + 16)` gates that
executes any `K`-gate quantum circuit on `W` work qubits from its 1-hot gate-slot encoding
(`encodeCircuitSlots W K gs`). Both `simWidth`, `simCodes`, and `encodeCircuitSlots` are
computable in polynomial time in `(W, K)` in unary.
-/

public section

namespace Papers.arxiv_2510_01953

open Cslib Cslib.Quantum Turing.MultiTapeTM GateCode Finset

/-! ### Section 1: 1-Hot Gate-Slot Layout, Size Bounds, and Polynomial-Time Generation -/

/-- Number of classical program bits per gate slot for a `W`-qubit work register. -/
@[expose] def slotSize (W : ℕ) : ℕ := 3 * W + 4

/-- Starting wire of gate slot `k`. -/
@[expose] def slotBase (W k : ℕ) : ℕ := W + k * slotSize W
/-- Active flag wire of gate slot `k`. -/
@[expose] def wActive (W k : ℕ) : ℕ := slotBase W k
/-- Hadamard-selector flag wire of gate slot `k`. -/
@[expose] def wIsH (W k : ℕ) : ℕ := slotBase W k + 1
/-- Base wire of the 1-hot target register for gate slot `k`. -/
@[expose] def wTgt (W k t : ℕ) : ℕ := slotBase W k + 2 + t
/-- First-control-enabled flag wire for gate slot `k`. -/
@[expose] def wUseC1 (W k : ℕ) : ℕ := slotBase W k + 2 + W
/-- First-control 1-hot wire `i` for gate slot `k`. -/
@[expose] def wC1 (W k i : ℕ) : ℕ := slotBase W k + 3 + W + i
/-- Second-control-enabled flag wire for gate slot `k`. -/
@[expose] def wUseC2 (W k : ℕ) : ℕ := slotBase W k + 3 + 2 * W
/-- Second-control 1-hot wire `i` for gate slot `k`. -/
@[expose] def wC2 (W k i : ℕ) : ℕ := slotBase W k + 4 + 2 * W + i

/-- Base wire of simulator scratch bits. -/
@[expose] def scBase (W K : ℕ) : ℕ := W + K * slotSize W
/-- Scratch wire holding satisfaction of first control condition. -/
@[expose] def scC1Ok (W K : ℕ) : ℕ := scBase W K
/-- Scratch wire holding satisfaction of second control condition. -/
@[expose] def scC2Ok (W K : ℕ) : ℕ := scBase W K + 1
/-- Scratch wire holding combined control-satisfaction bit. -/
@[expose] def scTmp2 (W K : ℕ) : ℕ := scBase W K + 2
/-- Scratch wire active when non-Hadamard gate should fire. -/
@[expose] def scActNotH (W K : ℕ) : ℕ := scBase W K + 3
/-- Scratch control wire for controlled Hadamard gate application. -/
@[expose] def scCtrl (W K : ℕ) : ℕ := scBase W K + 4
/-- Scratch wire active when Hadamard gate should fire. -/
@[expose] def scActH (W K : ℕ) : ℕ := scBase W K + 5

/-- Base wire of controlled-Hadamard ancillas. -/
@[expose] def ancHBase (W K : ℕ) : ℕ := scBase W K + 6
/-- Controlled-Hadamard ancilla wire for slot `k` and target qubit `t`. -/
@[expose] def ancH (W K k t : ℕ) : ℕ := ancHBase W K + k * W + t

/-- Total register width of the universal simulator on `W` work qubits and `K` gate slots. -/
@[expose] def simWidth (W K : ℕ) : ℕ := ancHBase W K + K * W

theorem simWidth_eq (W K : ℕ) :
    simWidth W K = W + K * (3 * W + 4) + 6 + K * W := rfl

theorem slotOffset_lt_mul (W K k r : ℕ) (hk : k < K) (hr : r < slotSize W) :
    k * slotSize W + r < K * slotSize W := by
  have h2 := Nat.mul_le_mul_right (slotSize W) (show k + 1 ≤ K by omega)
  rw [Nat.add_mul, Nat.one_mul] at h2
  omega

theorem ancH_lt_simWidth {W K k t : ℕ} (hk : k < K) (ht : t < W) :
    ancH W K k t < simWidth W K := by
  have h2 := Nat.mul_le_mul_right W (show k + 1 ≤ K by omega)
  rw [Nat.add_mul, Nat.one_mul] at h2
  simp only [ancH, simWidth]
  omega

/-- 1-hot bit vector of length `W` with a `true` at position `j` (if `j < W`). -/
@[expose] def oneHot (W j : ℕ) : List Bool :=
  (List.range W).map fun i => decide (i = j)

@[simp] theorem length_oneHot (W j : ℕ) : (oneHot W j).length = W := by
  simp [oneHot]

theorem getD_oneHot (W j i : ℕ) :
    (oneHot W j).getD i false = (decide (i < W) && decide (i = j)) := by
  by_cases hi : i < W
  · simp [oneHot, List.getD_eq_getElem?_getD, hi]
  · simp [oneHot, List.getD_eq_getElem?_getD, hi]

/-- 1-hot encoding of an optional gate code into `slotSize W` bits. -/
@[expose] def encodeGateSlot (W : ℕ) : Option GateCode → List Bool
  | none => List.replicate (slotSize W) false
  | some g =>
      let useC1 := decide (0 < g.2.2.length)
      let useC2 := decide (1 < g.2.2.length)
      [true, g.1] ++ oneHot W g.2.1 ++ [useC1] ++
        (if useC1 then oneHot W (g.2.2.getD 0 0) else List.replicate W false) ++ [useC2] ++
        (if useC2 then oneHot W (g.2.2.getD 1 0) else List.replicate W false)

theorem length_encodeGateSlot (W : ℕ) (og : Option GateCode) :
    (encodeGateSlot W og).length = slotSize W := by
  cases og with
  | none => simp [encodeGateSlot]
  | some g =>
    simp only [encodeGateSlot, List.length_append, List.length_cons, List.length_nil,
      length_oneHot]
    split_ifs <;> simp [slotSize] <;> omega

/-- 1-hot slot encoding of gate list `gs` into `K * slotSize W` bits. -/
@[expose] def encodeCircuitSlots (W K : ℕ) (gs : List GateCode) : List Bool :=
  ((List.range K).map fun k => encodeGateSlot W gs[k]?).flatten

theorem length_encodeCircuitSlots (W K : ℕ) (gs : List GateCode) :
    (encodeCircuitSlots W K gs).length = K * slotSize W := by
  unfold encodeCircuitSlots
  rw [List.length_flatten, List.map_map]
  simp [Function.comp_def, length_encodeGateSlot, List.sum_replicate, List.length_range]

private theorem getD_flatten_uniform {α : Type*} (l : List (List α)) (s : ℕ)
    (hs : ∀ xs ∈ l, xs.length = s) (k r : ℕ) (hk : k < l.length) (hr : r < s)
    (d : α) :
    (l.flatten).getD (k * s + r) d = (l[k]).getD r d := by
  induction l generalizing k with
  | nil => simp at hk
  | cons x l ih =>
    have hx : x.length = s := hs x List.mem_cons_self
    cases k with
    | zero =>
      simp only [List.flatten_cons, zero_mul, zero_add, List.getElem_cons_zero]
      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
        List.getElem?_append_left (by omega)]
    | succ k =>
      have hk' : k < l.length := by simpa using hk
      rw [List.flatten_cons, Nat.succ_mul, Nat.add_right_comm,
        show k * s + r + s = x.length + (k * s + r) by omega,
        List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega)]
      simp only [Nat.add_sub_cancel_left]
      rw [← List.getD_eq_getElem?_getD]
      exact ih (fun xs hxs => hs xs (List.mem_cons_of_mem _ hxs)) k hk'

theorem getD_encodeCircuitSlots {W K : ℕ} (gs : List GateCode) {k r : ℕ} (hk : k < K)
    (hr : r < slotSize W) :
    (encodeCircuitSlots W K gs).getD (k * slotSize W + r) false =
      (encodeGateSlot W gs[k]?).getD r false := by
  unfold encodeCircuitSlots
  rw [getD_flatten_uniform _ (slotSize W) (fun xs hxs => by
      obtain ⟨k', _, rfl⟩ := List.mem_map.mp hxs
      exact length_encodeGateSlot W _)
    k r (by simpa) hr false]
  simp

/-- Reversible circuit computing whether control 1 matches for slot `k`. -/
@[expose] def c1ComputeCodes (W K k : ℕ) : List GateCode :=
  ((List.range W).map fun i => (false, scC1Ok W K, [wC1 W k i, i])) ++
    [(false, scC1Ok W K, []), (false, scC1Ok W K, [wUseC1 W k])]

/-- Reversible circuit computing whether control 2 matches for slot `k`. -/
@[expose] def c2ComputeCodes (W K k : ℕ) : List GateCode :=
  ((List.range W).map fun i => (false, scC2Ok W K, [wC2 W k i, i])) ++
    [(false, scC2Ok W K, []), (false, scC2Ok W K, [wUseC2 W k])]

/-- Prepare control scratch flags prior to executing slot `k`'s classical gate. -/
@[expose] def slotCPrep (W K k : ℕ) : List GateCode :=
  c1ComputeCodes W K k ++ c2ComputeCodes W K k ++
    [(false, scTmp2 W K, [scC1Ok W K, scC2Ok W K]),
     (false, scActNotH W K, [wActive W k]),
     (false, scActNotH W K, [wActive W k, wIsH W k])]

/-- Loop over targets `t < W` executing controlled classical gate for slot `k`. -/
@[expose] def slotCTargetLoop (W K k : ℕ) : List GateCode :=
  ((List.range W).map fun t =>
    [(false, scCtrl W K, [wTgt W k t, scTmp2 W K]),
     (false, t, [scActNotH W K, scCtrl W K]),
     (false, scCtrl W K, [wTgt W k t, scTmp2 W K])]).flatten

/-- Full classical-gate simulation stage for slot `k` with uncomputation. -/
@[expose] def slotCStage (W K k : ℕ) : List GateCode :=
  slotCPrep W K k ++ slotCTargetLoop W K k ++ (slotCPrep W K k).reverse

/-- Execute controlled Hadamard on target wire `t` for slot `k`. -/
@[expose] def slotHStep (W K k t : ℕ) : List GateCode :=
  [(false, scCtrl W K, [scActH W K, wTgt W k t])] ++
    cHadamardGates (scCtrl W K) t (ancH W K k t) ++
    [(false, scCtrl W K, [scActH W K, wTgt W k t])]

/-- Full Hadamard-gate simulation stage for slot `k`. -/
@[expose] def slotHStage (W K k : ℕ) : List GateCode :=
  [(false, scActH W K, [wActive W k, wIsH W k])] ++
    ((List.range W).map fun t => slotHStep W K k t).flatten ++
    [(false, scActH W K, [wActive W k, wIsH W k])]

/-- Combined simulation gate sequence for gate slot `k`. -/
@[expose] def slotCodes (W K k : ℕ) : List GateCode :=
  slotCStage W K k ++ slotHStage W K k

/-- The universal quantum circuit simulator on `W` work qubits and `K` gate slots. -/
@[expose] def simCodes (W K : ℕ) : List GateCode :=
  ((List.range K).map fun k => slotCodes W K k).flatten

private theorem length_flatten_map_const {α β : Type*} (l : List α) (f : α → List β) (c : ℕ)
    (hc : ∀ a ∈ l, (f a).length = c) : (l.map f).flatten.length = l.length * c := by
  rw [List.length_flatten, List.map_map]
  have hmap : l.map (List.length ∘ f) = List.replicate l.length c := by
    refine List.ext_getElem (by simp) fun i hi₁ hi₂ => ?_
    simp only [List.getElem_map, Function.comp_apply, List.getElem_replicate]
    exact hc _ (List.getElem_mem (by simpa using hi₁))
  rw [hmap, List.sum_replicate, smul_eq_mul]

@[simp] theorem length_c1ComputeCodes (W K k : ℕ) : (c1ComputeCodes W K k).length = W + 2 := by
  simp [c1ComputeCodes]

@[simp] theorem length_c2ComputeCodes (W K k : ℕ) : (c2ComputeCodes W K k).length = W + 2 := by
  simp [c2ComputeCodes]

@[simp] theorem length_slotCPrep (W K k : ℕ) : (slotCPrep W K k).length = 2 * W + 7 := by
  simp [slotCPrep]; omega

@[simp] theorem length_slotCTargetLoop (W K k : ℕ) : (slotCTargetLoop W K k).length = 3 * W := by
  unfold slotCTargetLoop
  rw [length_flatten_map_const _ _ 3 (fun _ _ => rfl), List.length_range, mul_comm]

@[simp] theorem length_slotCStage (W K k : ℕ) : (slotCStage W K k).length = 7 * W + 14 := by
  simp [slotCStage]; omega

@[simp] theorem length_slotHStep (W K k t : ℕ) : (slotHStep W K k t).length = 9 := by
  simp [slotHStep]

@[simp] theorem length_slotHStage (W K k : ℕ) : (slotHStage W K k).length = 9 * W + 2 := by
  unfold slotHStage
  rw [List.length_append, List.length_append,
    length_flatten_map_const _ _ 9 (fun _ _ => length_slotHStep _ _ _ _), List.length_range]
  simp
  omega

@[simp] theorem length_slotCodes (W K k : ℕ) : (slotCodes W K k).length = 16 * W + 16 := by
  simp [slotCodes]; omega

/-- Exact gate count of `simCodes W K`: `K * (16 * W + 16)`. -/
theorem length_simCodes (W K : ℕ) : (simCodes W K).length = K * (16 * W + 16) := by
  unfold simCodes
  rw [length_flatten_map_const _ _ (16 * W + 16) (fun _ _ => length_slotCodes W K _),
    List.length_range]

/-! #### Well-formedness of `simCodes` -/

theorem wActive_lt_scBase {W K k : ℕ} (hk : k < K) : wActive W k < scBase W K := by
  simp only [wActive, slotBase, scBase]
  have := slotOffset_lt_mul W K k 0 hk (by simp [slotSize])
  omega

theorem wIsH_lt_scBase {W K k : ℕ} (hk : k < K) : wIsH W k < scBase W K := by
  simp only [wIsH, slotBase, scBase]
  have := slotOffset_lt_mul W K k 1 hk (by simp [slotSize])
  omega

theorem wTgt_lt_scBase {W K k t : ℕ} (hk : k < K) (ht : t < W) :
    wTgt W k t < scBase W K := by
  simp only [wTgt, slotBase, scBase]
  have := slotOffset_lt_mul W K k (2 + t) hk (by simp [slotSize]; omega)
  omega

theorem wUseC1_lt_scBase {W K k : ℕ} (hk : k < K) : wUseC1 W k < scBase W K := by
  simp only [wUseC1, slotBase, scBase]
  have := slotOffset_lt_mul W K k (2 + W) hk (by simp [slotSize]; omega)
  omega

theorem wC1_lt_scBase {W K k i : ℕ} (hk : k < K) (hi : i < W) :
    wC1 W k i < scBase W K := by
  simp only [wC1, slotBase, scBase]
  have := slotOffset_lt_mul W K k (3 + W + i) hk (by simp [slotSize]; omega)
  omega

theorem wUseC2_lt_scBase {W K k : ℕ} (hk : k < K) : wUseC2 W k < scBase W K := by
  simp only [wUseC2, slotBase, scBase]
  have := slotOffset_lt_mul W K k (3 + 2 * W) hk (by simp [slotSize]; omega)
  omega

theorem wC2_lt_scBase {W K k i : ℕ} (hk : k < K) (hi : i < W) :
    wC2 W k i < scBase W K := by
  simp only [wC2, slotBase, scBase]
  have := slotOffset_lt_mul W K k (4 + 2 * W + i) hk (by simp [slotSize]; omega)
  omega

theorem scBase_add_lt_simWidth {W K s : ℕ} (hs : s < 6) :
    scBase W K + s < simWidth W K := by
  simp only [simWidth, ancHBase]
  omega

theorem lt_scBase_of_lt_W {W K i : ℕ} (hi : i < W) : i < scBase W K := by
  simp only [scBase]; omega

theorem isClassical_c1ComputeCodes {W K k : ℕ} (hk : k < K) :
    IsClassical (simWidth W K) (c1ComputeCodes W K k) := by
  have hsc0 : scC1Ok W K < simWidth W K := scBase_add_lt_simWidth (s := 0) (by omega)
  intro g hg
  simp only [c1ComputeCodes, List.mem_append, List.mem_map, List.mem_range, List.mem_cons,
    List.not_mem_nil, or_false] at hg
  rcases hg with ⟨i, hi, rfl⟩ | (rfl | rfl)
  · have hc1 : wC1 W k i < scBase W K := wC1_lt_scBase hk hi
    have hi_sc : i < scBase W K := lt_scBase_of_lt_W hi
    have hlt_sim : wC1 W k i < simWidth W K :=
      lt_trans hc1 (scBase_add_lt_simWidth (s := 0) (by omega))
    have hi_sim : i < simWidth W K :=
      lt_trans hi_sc (scBase_add_lt_simWidth (s := 0) (by omega))
    have hne1 : scC1Ok W K ≠ wC1 W k i := by simp only [scC1Ok]; omega
    have hne2 : scC1Ok W K ≠ i := by simp only [scC1Ok]; omega
    have hne3 : wC1 W k i ≠ i := by simp only [wC1, slotBase]; omega
    refine ⟨rfl, by simp, by simp [hne1, hne2, hne3], fun q hq => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl <;> assumption
  · refine ⟨rfl, by simp, by simp, fun q hq => ?_⟩
    rw [List.mem_singleton.mp hq]
    exact hsc0
  · have hu1 : wUseC1 W k < scBase W K := wUseC1_lt_scBase hk
    have hlt_sim : wUseC1 W k < simWidth W K :=
      lt_trans hu1 (scBase_add_lt_simWidth (s := 0) (by omega))
    have hne : scC1Ok W K ≠ wUseC1 W k := by simp only [scC1Ok]; omega
    refine ⟨rfl, by simp, by simp [hne], fun q hq => ?_⟩
    rcases List.mem_cons.mp hq with rfl | hq
    · exact hsc0
    · rw [List.mem_singleton.mp hq]
      exact hlt_sim

theorem isClassical_c2ComputeCodes {W K k : ℕ} (hk : k < K) :
    IsClassical (simWidth W K) (c2ComputeCodes W K k) := by
  have hsc1 : scC2Ok W K < simWidth W K := scBase_add_lt_simWidth (s := 1) (by omega)
  intro g hg
  simp only [c2ComputeCodes, List.mem_append, List.mem_map, List.mem_range, List.mem_cons,
    List.not_mem_nil, or_false] at hg
  rcases hg with ⟨i, hi, rfl⟩ | (rfl | rfl)
  · have hc2 : wC2 W k i < scBase W K := wC2_lt_scBase hk hi
    have hi_sc : i < scBase W K := lt_scBase_of_lt_W hi
    have hlt_sim : wC2 W k i < simWidth W K :=
      lt_trans hc2 (scBase_add_lt_simWidth (s := 0) (by omega))
    have hi_sim : i < simWidth W K :=
      lt_trans hi_sc (scBase_add_lt_simWidth (s := 0) (by omega))
    have hne1 : scC2Ok W K ≠ wC2 W k i := by simp only [scC2Ok]; omega
    have hne2 : scC2Ok W K ≠ i := by simp only [scC2Ok]; omega
    have hne3 : wC2 W k i ≠ i := by simp only [wC2, slotBase]; omega
    refine ⟨rfl, by simp, by simp [hne1, hne2, hne3], fun q hq => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl <;> assumption
  · refine ⟨rfl, by simp, by simp, fun q hq => ?_⟩
    rw [List.mem_singleton.mp hq]
    exact hsc1
  · have hu2 : wUseC2 W k < scBase W K := wUseC2_lt_scBase hk
    have hlt_sim : wUseC2 W k < simWidth W K :=
      lt_trans hu2 (scBase_add_lt_simWidth (s := 0) (by omega))
    have hne : scC2Ok W K ≠ wUseC2 W k := by simp only [scC2Ok]; omega
    refine ⟨rfl, by simp, by simp [hne], fun q hq => ?_⟩
    rcases List.mem_cons.mp hq with rfl | hq
    · exact hsc1
    · rw [List.mem_singleton.mp hq]
      exact hlt_sim

theorem isClassical_slotCPrep {W K k : ℕ} (hk : k < K) :
    IsClassical (simWidth W K) (slotCPrep W K k) := by
  have hsc0 : scC1Ok W K < simWidth W K := scBase_add_lt_simWidth (s := 0) (by omega)
  have hsc1 : scC2Ok W K < simWidth W K := scBase_add_lt_simWidth (s := 1) (by omega)
  have hsc2 : scTmp2 W K < simWidth W K := scBase_add_lt_simWidth (s := 2) (by omega)
  have hsc3 : scActNotH W K < simWidth W K := scBase_add_lt_simWidth (s := 3) (by omega)
  have hwA : wActive W k < scBase W K := wActive_lt_scBase hk
  have hwH : wIsH W k < scBase W K := wIsH_lt_scBase hk
  have hwA_sim : wActive W k < simWidth W K :=
    lt_trans hwA (scBase_add_lt_simWidth (s := 0) (by omega))
  have hwH_sim : wIsH W k < simWidth W K :=
    lt_trans hwH (scBase_add_lt_simWidth (s := 0) (by omega))
  have hne_3A : scActNotH W K ≠ wActive W k := by simp only [scActNotH]; omega
  have hne_3H : scActNotH W K ≠ wIsH W k := by simp only [scActNotH]; omega
  have hne_AH : wActive W k ≠ wIsH W k := by simp only [wActive, wIsH]; omega
  intro g hg
  simp only [slotCPrep, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with (hg | hg) | (rfl | rfl | rfl)
  · exact isClassical_c1ComputeCodes hk g hg
  · exact isClassical_c2ComputeCodes hk g hg
  · refine ⟨rfl, by simp, by simp [scTmp2, scC1Ok, scC2Ok], fun q hq => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl <;> assumption
  · refine ⟨rfl, by simp, by simp [hne_3A], fun q hq => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl <;> assumption
  · refine ⟨rfl, by simp, by simp [hne_3A, hne_3H, hne_AH], fun q hq => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl <;> assumption

theorem isClassical_slotCTargetLoop {W K k : ℕ} (hk : k < K) :
    IsClassical (simWidth W K) (slotCTargetLoop W K k) := by
  have hsc2 : scTmp2 W K < simWidth W K := scBase_add_lt_simWidth (s := 2) (by omega)
  have hsc3 : scActNotH W K < simWidth W K := scBase_add_lt_simWidth (s := 3) (by omega)
  have hsc4 : scCtrl W K < simWidth W K := scBase_add_lt_simWidth (s := 4) (by omega)
  intro g hg
  simp only [slotCTargetLoop, List.mem_flatten, List.mem_map, List.mem_range] at hg
  obtain ⟨gs', ⟨t, ht, rfl⟩, hg⟩ := hg
  have hwt : wTgt W k t < scBase W K := wTgt_lt_scBase hk ht
  have ht_sc : t < scBase W K := lt_scBase_of_lt_W ht
  have hwt_sim : wTgt W k t < simWidth W K :=
    lt_trans hwt (scBase_add_lt_simWidth (s := 0) (by omega))
  have ht_sim : t < simWidth W K :=
    lt_trans ht_sc (scBase_add_lt_simWidth (s := 0) (by omega))
  have hne1 : scCtrl W K ≠ wTgt W k t := by simp only [scCtrl]; omega
  have hne2 : scCtrl W K ≠ scTmp2 W K := by simp only [scCtrl, scTmp2]; omega
  have hne3 : wTgt W k t ≠ scTmp2 W K := by simp only [scTmp2]; omega
  have hne4 : t ≠ scActNotH W K := by simp only [scActNotH]; omega
  have hne5 : t ≠ scCtrl W K := by simp only [scCtrl]; omega
  have hne6 : scActNotH W K ≠ scCtrl W K := by simp only [scActNotH, scCtrl]; omega
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl
  · refine ⟨rfl, by simp, by simp [hne1, hne2, hne3], fun q hq => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl <;> assumption
  · refine ⟨rfl, by simp, by simp [hne4, hne5, hne6], fun q hq => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl <;> assumption
  · refine ⟨rfl, by simp, by simp [hne1, hne2, hne3], fun q hq => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl <;> assumption

theorem isClassical_slotCStage {W K k : ℕ} (hk : k < K) :
    IsClassical (simWidth W K) (slotCStage W K k) := by
  intro g hg
  simp only [slotCStage, List.mem_append, List.mem_reverse] at hg
  rcases hg with (hg | hg) | hg
  · exact isClassical_slotCPrep hk g hg
  · exact isClassical_slotCTargetLoop hk g hg
  · exact isClassical_slotCPrep hk g hg

theorem wellFormed_slotCodes {W K k : ℕ} (hk : k < K) :
    ∀ g ∈ slotCodes W K k, WellFormed (simWidth W K) g := by
  have hwA : wActive W k < scBase W K := wActive_lt_scBase hk
  have hwH : wIsH W k < scBase W K := wIsH_lt_scBase hk
  have hwA_sim : wActive W k < simWidth W K :=
    lt_trans hwA (scBase_add_lt_simWidth (s := 0) (by omega))
  have hwH_sim : wIsH W k < simWidth W K :=
    lt_trans hwH (scBase_add_lt_simWidth (s := 0) (by omega))
  have hsc4 : scCtrl W K < simWidth W K := scBase_add_lt_simWidth (s := 4) (by omega)
  have hsc5 : scActH W K < simWidth W K := scBase_add_lt_simWidth (s := 5) (by omega)
  have hne_AH : wActive W k ≠ wIsH W k := by simp only [wActive, wIsH]; omega
  have hne_5A : scActH W K ≠ wActive W k := by simp only [scActH]; omega
  have hne_5H : scActH W K ≠ wIsH W k := by simp only [scActH]; omega
  have h1 : ∀ g ∈ [(false, scActH W K, [wActive W k, wIsH W k])],
      WellFormed (simWidth W K) g := by
    intro g hg
    rw [List.mem_singleton.mp hg]
    refine ⟨by simp, by simp [hne_5A, hne_5H, hne_AH], fun q hq => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl <;> assumption
  intro g hg
  simp only [slotCodes, List.mem_append] at hg
  rcases hg with hg | hg
  · exact (isClassical_slotCStage hk g hg).2
  · simp only [slotHStage, List.mem_append, List.mem_flatten, List.mem_map, List.mem_range] at hg
    rcases hg with (hg | ⟨gs', ⟨t, ht, rfl⟩, hg⟩) | hg
    · exact h1 g hg
    · have hwt : wTgt W k t < scBase W K := wTgt_lt_scBase hk ht
      have hwt_sim : wTgt W k t < simWidth W K :=
        lt_trans hwt (scBase_add_lt_simWidth (s := 0) (by omega))
      have ha : ancH W K k t < simWidth W K := ancH_lt_simWidth hk ht
      have ht_sim : t < simWidth W K := by
        have : W ≤ scBase W K := by simp [scBase]
        have : scBase W K < simWidth W K := scBase_add_lt_simWidth (s := 0) (by omega)
        omega
      have hne_45 : scCtrl W K ≠ scActH W K := by simp only [scCtrl, scActH]; omega
      have hne_4t : scCtrl W K ≠ wTgt W k t := by simp only [scCtrl]; omega
      have hne_5t : scActH W K ≠ wTgt W k t := by simp only [scActH]; omega
      have h2 : ∀ g' ∈ [(false, scCtrl W K, [scActH W K, wTgt W k t])],
          WellFormed (simWidth W K) g' := by
        intro g' hg'
        rw [List.mem_singleton.mp hg']
        refine ⟨by simp, by simp [hne_45, hne_4t, hne_5t], fun q hq => ?_⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl | rfl <;> assumption
      simp only [slotHStep, List.mem_append] at hg
      rcases hg with (hg | hg) | hg
      · exact h2 g hg
      · exact wellFormed_cHadamardGates hsc4 ht_sim ha
          (by have : W ≤ scBase W K := by simp [scBase]
              simp only [scCtrl]; omega)
          (by simp only [ancH, ancHBase, scCtrl]; omega)
          (by have : W ≤ scBase W K := by simp [scBase]
              simp only [ancH, ancHBase]; omega) g hg
      · exact h2 g hg
    · exact h1 g hg

theorem wellFormed_simCodes (W K : ℕ) :
    ∀ g ∈ simCodes W K, WellFormed (simWidth W K) g := by
  intro g hg
  simp only [simCodes, List.mem_flatten, List.mem_map, List.mem_range] at hg
  obtain ⟨gs', ⟨k, hk, rfl⟩, hg⟩ := hg
  exact wellFormed_slotCodes hk g hg

/-! #### Polynomial-Time Uniformity of Simulator Components -/

theorem computableInPolyTime_simWidth :
    ComputableInPolyTime (fun p : ℕ × ℕ => simWidth p.1 p.2)
      (encPair encUnary encUnary) encUnary := by
  unfold simWidth ancHBase scBase slotSize
  fun_prop

theorem computableInPolyTime_encodeCircuitSlots :
    ComputableInPolyTime (fun p : (ℕ × ℕ) × List GateCode =>
        encodeCircuitSlots p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary encUnary) (encList encGateCode)) encBits := by
  let hp2 := (ComputableInPolyTime.fst (encPair encUnary encUnary) (encList encGateCode)).snd'
  have honeHot : ComputableInPolyTime (fun q : ℕ × ℕ => oneHot q.1 q.2)
      (encPair encUnary encUnary) (encList encBool) := by
    unfold oneHot
    have hW := ComputableInPolyTime.fst encUnary encUnary
    have hrange : ComputableInPolyTime (fun q : ℕ × ℕ => List.range q.1)
        (encPair encUnary encUnary) (encList encUnary) :=
      ComputableInPolyTime.range.comp hW
    have hbody : ComputableInPolyTime (fun x : (ℕ × ℕ) × ℕ => decide (x.2 = x.1.2))
        (encPair (encPair encUnary encUnary) encUnary) encBool := by fun_prop
    exact ComputableInPolyTime.mapWithInput (f := fun (q : ℕ × ℕ) (i : ℕ) => decide (i = q.2))
      hrange hbody
  have htoBits : ComputableInPolyTime (fun q : List Bool => q) (encList encBool) encBits :=
    (bits_encList_polyTime encBool).2
  have honeHotBits : ComputableInPolyTime (fun q : ℕ × ℕ => oneHot q.1 q.2)
      (encPair encUnary encUnary) encBits := htoBits.comp honeHot
  have hnoneBits : ComputableInPolyTime (fun W : ℕ => List.replicate (slotSize W) false)
      encUnary encBits := by
    have hrep : ComputableInPolyTime (fun W : ℕ => List.replicate (slotSize W) false)
        encUnary (encList encBool) := by
      unfold slotSize
      fun_prop
    exact htoBits.comp hrep
  let encPar : ((ℕ × ℕ) × List GateCode) × ℕ ↪ List Bool :=
    encPair (encPair (encPair encUnary encUnary) (encList encGateCode)) encUnary
  have hslot : ComputableInPolyTime
      (fun x : ((ℕ × ℕ) × List GateCode) × ℕ => encodeGateSlot x.1.1.1 x.1.2[x.2]?)
      encPar encBits := by
    have hW : ComputableInPolyTime (fun x : ((ℕ × ℕ) × List GateCode) × ℕ => x.1.1.1)
        encPar encUnary :=
      (ComputableInPolyTime.fst _ _).fst'.fst'
    have hlist : ComputableInPolyTime (fun x : ((ℕ × ℕ) × List GateCode) × ℕ => x.1.2)
        encPar (encList encGateCode) :=
      (ComputableInPolyTime.fst _ _).snd'
    have hk : ComputableInPolyTime (fun x : ((ℕ × ℕ) × List GateCode) × ℕ => x.2)
        encPar encUnary :=
      ComputableInPolyTime.snd _ _
    have hlt : ComputableInPolyTime
        (fun x : ((ℕ × ℕ) × List GateCode) × ℕ => decide (x.2 < x.1.2.length))
        encPar encBool := by fun_prop
    have hg : ComputableInPolyTime
        (fun x : ((ℕ × ℕ) × List GateCode) × ℕ => x.1.2.getD x.2 (false, 0, []))
        encPar encGateCode :=
      ComputableInPolyTime.listGetDWithInput hlist hk (false, 0, [])
    have hgt : ComputableInPolyTime
        (fun x : ((ℕ × ℕ) × List GateCode) × ℕ => (x.1.2.getD x.2 (false, 0, [])).2.1)
        encPar encUnary := hg.snd'.fst'
    have hgcs : ComputableInPolyTime
        (fun x : ((ℕ × ℕ) × List GateCode) × ℕ => (x.1.2.getD x.2 (false, 0, [])).2.2)
        encPar (encList encUnary) := hg.snd'.snd'
    have hc1 : ComputableInPolyTime
        (fun x : ((ℕ × ℕ) × List GateCode) × ℕ =>
          decide (0 < (x.1.2.getD x.2 (false, 0, [])).2.2.length))
        encPar encBool := by fun_prop
    have hc2 : ComputableInPolyTime
        (fun x : ((ℕ × ℕ) × List GateCode) × ℕ =>
          decide (1 < (x.1.2.getD x.2 (false, 0, [])).2.2.length))
        encPar encBool := by fun_prop
    have hc1v : ComputableInPolyTime
        (fun x : ((ℕ × ℕ) × List GateCode) × ℕ => (x.1.2.getD x.2 (false, 0, [])).2.2.getD 0 0)
        encPar encUnary :=
      ComputableInPolyTime.listGetDWithInput hgcs (.const 0) 0
    have hc2v : ComputableInPolyTime
        (fun x : ((ℕ × ℕ) × List GateCode) × ℕ => (x.1.2.getD x.2 (false, 0, [])).2.2.getD 1 0)
        encPar encUnary :=
      ComputableInPolyTime.listGetDWithInput hgcs (.const 1) 0
    have hrepW : ComputableInPolyTime
        (fun x : ((ℕ × ℕ) × List GateCode) × ℕ => List.replicate x.1.1.1 false)
        encPar encBits := htoBits.comp (ComputableInPolyTime.replicate hW (.const false))
    have hhdr : ComputableInPolyTime
        (fun x : ((ℕ × ℕ) × List GateCode) × ℕ => [true, (x.1.2.getD x.2 (false, 0, [])).1])
        encPar encBits :=
      htoBits.comp (by fun_prop)
    have htgt : ComputableInPolyTime
        (fun x : ((ℕ × ℕ) × List GateCode) × ℕ =>
          oneHot x.1.1.1 (x.1.2.getD x.2 (false, 0, [])).2.1)
        encPar encBits := honeHotBits.comp (hW.prod hgt)
    have huc1_bit : ComputableInPolyTime
        (fun x : ((ℕ × ℕ) × List GateCode) × ℕ =>
          [decide (0 < (x.1.2.getD x.2 (false, 0, [])).2.2.length)])
        encPar encBits := htoBits.comp (by fun_prop)
    have hc1_blk : ComputableInPolyTime
        (fun x : ((ℕ × ℕ) × List GateCode) × ℕ =>
          if decide (0 < (x.1.2.getD x.2 (false, 0, [])).2.2.length) = true then
            oneHot x.1.1.1 ((x.1.2.getD x.2 (false, 0, [])).2.2.getD 0 0)
          else List.replicate x.1.1.1 false)
        encPar encBits :=
      ComputableInPolyTime.ite' hc1 (honeHotBits.comp (hW.prod hc1v)) hrepW
    have huc2_bit : ComputableInPolyTime
        (fun x : ((ℕ × ℕ) × List GateCode) × ℕ =>
          [decide (1 < (x.1.2.getD x.2 (false, 0, [])).2.2.length)])
        encPar encBits := htoBits.comp (by fun_prop)
    have hc2_blk : ComputableInPolyTime
        (fun x : ((ℕ × ℕ) × List GateCode) × ℕ =>
          if decide (1 < (x.1.2.getD x.2 (false, 0, [])).2.2.length) = true then
            oneHot x.1.1.1 ((x.1.2.getD x.2 (false, 0, [])).2.2.getD 1 0)
          else List.replicate x.1.1.1 false)
        encPar encBits :=
      ComputableInPolyTime.ite' hc2 (honeHotBits.comp (hW.prod hc2v)) hrepW
    have hsome : ComputableInPolyTime
        (fun x : ((ℕ × ℕ) × List GateCode) × ℕ =>
          encodeGateSlot x.1.1.1 (some (x.1.2.getD x.2 (false, 0, []))))
        encPar encBits := by
      have ha1 := ComputableInPolyTime.bitsAppend hhdr htgt
      have ha2 := ComputableInPolyTime.bitsAppend ha1 huc1_bit
      have ha3 := ComputableInPolyTime.bitsAppend ha2 hc1_blk
      have ha4 := ComputableInPolyTime.bitsAppend ha3 huc2_bit
      exact ComputableInPolyTime.bitsAppend ha4 hc2_blk
    have hite := ComputableInPolyTime.ite' hlt hsome (hnoneBits.comp hW)
    refine hite.of_enc_eq fun x => ?_
    by_cases hx : x.2 < x.1.2.length
    · simp only [hx, decide_true, ↓reduceIte, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem hx, Option.getD_some]
    · simp only [hx, decide_false, Bool.false_eq_true, ↓reduceIte,
        List.getElem?_eq_none (not_lt.mp hx)]
      rfl
  have hrange : ComputableInPolyTime (fun p : (ℕ × ℕ) × List GateCode => List.range p.1.2)
      (encPair (encPair encUnary encUnary) (encList encGateCode)) (encList encUnary) :=
    ComputableInPolyTime.range.comp hp2
  have hlistSlots : ComputableInPolyTime
      (fun p : (ℕ × ℕ) × List GateCode =>
        (List.range p.1.2).map fun k => encodeGateSlot p.1.1 p.2[k]?)
      (encPair (encPair encUnary encUnary) (encList encGateCode)) (encList encBits) :=
    ComputableInPolyTime.mapWithInput
      (f := fun (p : (ℕ × ℕ) × List GateCode) (k : ℕ) => encodeGateSlot p.1.1 p.2[k]?)
      hrange hslot
  have hconcatBits : ComputableInPolyTime (fun ls : List (List Bool) => ls.flatten)
      (encList encBits) encBits := by
    have hb := ComputableInPolyTime.flatten encBool
    have hmap : ComputableInPolyTime (fun ls : List (List Bool) => ls.map id)
        (encList encBits) (encList (encList encBool)) :=
      ComputableInPolyTime.mapWithInput
        (f := fun (_ : List (List Bool)) (x : List Bool) => x)
        (ComputableInPolyTime.id' (encIn := encList encBits))
        ((bits_encList_polyTime encBool).1.comp
          (ComputableInPolyTime.snd (encList encBits) encBits))
    have hflat := hb.comp hmap
    exact htoBits.comp (hflat.of_enc_eq fun ls => by simp)
  exact hconcatBits.comp hlistSlots

theorem computableInPolyTime_simCodes :
    ComputableInPolyTime (fun p : ℕ × ℕ => simCodes p.1 p.2)
      (encPair encUnary encUnary) (encList encGateCode) := by
  let encP : (ℕ × ℕ) × ℕ ↪ List Bool := encPair (encPair encUnary encUnary) encUnary
  let encQ : ((ℕ × ℕ) × ℕ) × ℕ ↪ List Bool := encPair encP encUnary
  have hW_p : ComputableInPolyTime (fun q : (ℕ × ℕ) × ℕ => q.1.1) encP encUnary :=
    (ComputableInPolyTime.fst _ _).fst'
  have hK_p : ComputableInPolyTime (fun q : (ℕ × ℕ) × ℕ => q.1.2) encP encUnary :=
    (ComputableInPolyTime.fst _ _).snd'
  have hk_p : ComputableInPolyTime (fun q : (ℕ × ℕ) × ℕ => q.2) encP encUnary :=
    ComputableInPolyTime.snd _ _
  have hslotSz_p : ComputableInPolyTime (fun q : (ℕ × ℕ) × ℕ => slotSize q.1.1) encP encUnary :=
    ((ComputableInPolyTime.const 3).unary_mul' hW_p).unary_add' (.const 4)
  have hslotB_p : ComputableInPolyTime (fun q : (ℕ × ℕ) × ℕ => slotBase q.1.1 q.2)
      encP encUnary :=
    hW_p.unary_add' (hk_p.unary_mul' hslotSz_p)
  have hscB_p : ComputableInPolyTime (fun q : (ℕ × ℕ) × ℕ => scBase q.1.1 q.1.2)
      encP encUnary :=
    hW_p.unary_add' (hK_p.unary_mul' hslotSz_p)
  have hfalse_p : ComputableInPolyTime (fun _ : (ℕ × ℕ) × ℕ => false) encP encBool := .const false
  have hnilU_p : ComputableInPolyTime (fun _ : (ℕ × ℕ) × ℕ => ([] : List ℕ))
      encP (encList encUnary) := .const []
  have hnilGC_p : ComputableInPolyTime (fun _ : (ℕ × ℕ) × ℕ => ([] : List GateCode))
      encP (encList encGateCode) := .const []
  have hrangeW_p : ComputableInPolyTime (fun q : (ℕ × ℕ) × ℕ => List.range q.1.1)
      encP (encList encUnary) := ComputableInPolyTime.range.comp hW_p
  have hfstQ : ComputableInPolyTime (fun q : ((ℕ × ℕ) × ℕ) × ℕ => q.1) encQ encP := .fst _ _
  have hsndQ : ComputableInPolyTime (fun q : ((ℕ × ℕ) × ℕ) × ℕ => q.2) encQ encUnary := .snd _ _
  have hfalse_q : ComputableInPolyTime (fun _ : ((ℕ × ℕ) × ℕ) × ℕ => false) encQ encBool :=
    .const false
  have htrue_q : ComputableInPolyTime (fun _ : ((ℕ × ℕ) × ℕ) × ℕ => true) encQ encBool :=
    .const true
  have hnilU_q : ComputableInPolyTime (fun _ : ((ℕ × ℕ) × ℕ) × ℕ => ([] : List ℕ))
      encQ (encList encUnary) := .const []
  have hnilGC_q : ComputableInPolyTime (fun _ : ((ℕ × ℕ) × ℕ) × ℕ => ([] : List GateCode))
      encQ (encList encGateCode) := .const []
  have hW_q := hW_p.comp hfstQ
  have hslotB_q := hslotB_p.comp hfstQ
  have hscB_q := hscB_p.comp hfstQ
  have hwUseC1_p := (hslotB_p.unary_add' (.const 2)).unary_add' hW_p
  have hwUseC2_p := (hslotB_p.unary_add' (.const 3)).unary_add'
    ((ComputableInPolyTime.const 2).unary_mul' hW_p)
  have hc1 : ComputableInPolyTime (fun q : (ℕ × ℕ) × ℕ => c1ComputeCodes q.1.1 q.1.2 q.2)
      encP (encList encGateCode) := by
    have hmap := ComputableInPolyTime.mapWithInput
      (f := fun (q : (ℕ × ℕ) × ℕ) (i : ℕ) =>
        ((false, scC1Ok q.1.1 q.1.2, [wC1 q.1.1 q.2 i, i]) : GateCode)) hrangeW_p
      (hfalse_q.prod (hscB_q.prod
        ((((((hslotB_q.unary_add' (.const 3)).unary_add' hW_q).unary_add' hsndQ)).cons'
          (hsndQ.cons' hnilU_q)))))
    have hg1 : ComputableInPolyTime
        (fun q : (ℕ × ℕ) × ℕ => ((false, scC1Ok q.1.1 q.1.2, []) : GateCode))
        encP encGateCode := hfalse_p.prod (hscB_p.prod hnilU_p)
    have hg2 : ComputableInPolyTime
        (fun q : (ℕ × ℕ) × ℕ => ((false, scC1Ok q.1.1 q.1.2, [wUseC1 q.1.1 q.2]) : GateCode))
        encP encGateCode := hfalse_p.prod (hscB_p.prod (hwUseC1_p.cons' hnilU_p))
    exact hmap.listAppend' (hg1.cons' (hg2.cons' hnilGC_p))
  have hc2 : ComputableInPolyTime (fun q : (ℕ × ℕ) × ℕ => c2ComputeCodes q.1.1 q.1.2 q.2)
      encP (encList encGateCode) := by
    have hsc1_p := hscB_p.unary_add' (.const 1)
    have hsc1_q := hsc1_p.comp hfstQ
    have hmap := ComputableInPolyTime.mapWithInput
      (f := fun (q : (ℕ × ℕ) × ℕ) (i : ℕ) =>
        ((false, scC2Ok q.1.1 q.1.2, [wC2 q.1.1 q.2 i, i]) : GateCode)) hrangeW_p
      (hfalse_q.prod (hsc1_q.prod
        ((((((hslotB_q.unary_add' (.const 4)).unary_add'
          ((ComputableInPolyTime.const 2).unary_mul' hW_q)).unary_add' hsndQ)).cons'
          (hsndQ.cons' hnilU_q)))))
    have hg1 : ComputableInPolyTime
        (fun q : (ℕ × ℕ) × ℕ => ((false, scC2Ok q.1.1 q.1.2, []) : GateCode))
        encP encGateCode := hfalse_p.prod (hsc1_p.prod hnilU_p)
    have hg2 : ComputableInPolyTime
        (fun q : (ℕ × ℕ) × ℕ => ((false, scC2Ok q.1.1 q.1.2, [wUseC2 q.1.1 q.2]) : GateCode))
        encP encGateCode := hfalse_p.prod (hsc1_p.prod (hwUseC2_p.cons' hnilU_p))
    exact hmap.listAppend' (hg1.cons' (hg2.cons' hnilGC_p))
  have hprep : ComputableInPolyTime (fun q : (ℕ × ℕ) × ℕ => slotCPrep q.1.1 q.1.2 q.2)
      encP (encList encGateCode) := by
    have hsc0_p := hscB_p
    have hsc1_p := hscB_p.unary_add' (.const 1)
    have hsc2_p := hscB_p.unary_add' (.const 2)
    have hsc3_p := hscB_p.unary_add' (.const 3)
    have hwA_p := hslotB_p
    have hwH_p := hslotB_p.unary_add' (.const 1)
    have hg1 : ComputableInPolyTime (fun q : (ℕ × ℕ) × ℕ =>
        ((false, scTmp2 q.1.1 q.1.2, [scC1Ok q.1.1 q.1.2, scC2Ok q.1.1 q.1.2]) : GateCode))
        encP encGateCode := hfalse_p.prod (hsc2_p.prod (hsc0_p.cons' (hsc1_p.cons' hnilU_p)))
    have hg2 : ComputableInPolyTime (fun q : (ℕ × ℕ) × ℕ =>
        ((false, scActNotH q.1.1 q.1.2, [wActive q.1.1 q.2]) : GateCode))
        encP encGateCode := hfalse_p.prod (hsc3_p.prod (hwA_p.cons' hnilU_p))
    have hg3 : ComputableInPolyTime (fun q : (ℕ × ℕ) × ℕ =>
        ((false, scActNotH q.1.1 q.1.2, [wActive q.1.1 q.2, wIsH q.1.1 q.2]) : GateCode))
        encP encGateCode := hfalse_p.prod (hsc3_p.prod (hwA_p.cons' (hwH_p.cons' hnilU_p)))
    exact (hc1.listAppend' hc2).listAppend' (hg1.cons' (hg2.cons' (hg3.cons' hnilGC_p)))
  have hcloop : ComputableInPolyTime (fun q : (ℕ × ℕ) × ℕ => slotCTargetLoop q.1.1 q.1.2 q.2)
      encP (encList encGateCode) := by
    have hwt_q := (hslotB_q.unary_add' (.const 2)).unary_add' hsndQ
    have hsc2_q := (hscB_q.unary_add' (.const 2))
    have hsc3_q := (hscB_q.unary_add' (.const 3))
    have hsc4_q := (hscB_q.unary_add' (.const 4))
    have hg1 : ComputableInPolyTime (fun q : ((ℕ × ℕ) × ℕ) × ℕ =>
        ((false, scCtrl q.1.1.1 q.1.1.2, [wTgt q.1.1.1 q.1.2 q.2, scTmp2 q.1.1.1 q.1.1.2]) :
          GateCode)) encQ encGateCode :=
      hfalse_q.prod (hsc4_q.prod (hwt_q.cons' (hsc2_q.cons' hnilU_q)))
    have hg2 : ComputableInPolyTime (fun q : ((ℕ × ℕ) × ℕ) × ℕ =>
        ((false, q.2, [scActNotH q.1.1.1 q.1.1.2, scCtrl q.1.1.1 q.1.1.2]) : GateCode))
        encQ encGateCode :=
      hfalse_q.prod (hsndQ.prod (hsc3_q.cons' (hsc4_q.cons' hnilU_q)))
    exact ComputableInPolyTime.flatMapWithInput hrangeW_p
      (hg1.cons' (hg2.cons' (hg1.cons' hnilGC_q)))
  have hcstage : ComputableInPolyTime (fun q : (ℕ × ℕ) × ℕ => slotCStage q.1.1 q.1.2 q.2)
      encP (encList encGateCode) :=
    (hprep.listAppend' hcloop).listAppend'
      ((ComputableInPolyTime.listReverse encGateCode).comp hprep)
  have hhstage : ComputableInPolyTime (fun q : (ℕ × ℕ) × ℕ => slotHStage q.1.1 q.1.2 q.2)
      encP (encList encGateCode) := by
    have hwA_p := hslotB_p
    have hwH_p := hslotB_p.unary_add' (.const 1)
    have hsc5_p := hscB_p.unary_add' (.const 5)
    have hedge_p : ComputableInPolyTime (fun q : (ℕ × ℕ) × ℕ =>
        ([(false, scActH q.1.1 q.1.2, [wActive q.1.1 q.2, wIsH q.1.1 q.2])] : List GateCode))
        encP (encList encGateCode) :=
      (hfalse_p.prod (hsc5_p.prod (hwA_p.cons' (hwH_p.cons' hnilU_p)))).cons' hnilGC_p
    have hwt_q := (hslotB_q.unary_add' (.const 2)).unary_add' hsndQ
    have hsc4_q := hscB_q.unary_add' (.const 4)
    have hsc5_q := hscB_q.unary_add' (.const 5)
    have hanc_q := ((hscB_q.unary_add' (.const 6)).unary_add'
      ((hk_p.comp hfstQ).unary_mul' hW_q)).unary_add' hsndQ
    have hc_q : ComputableInPolyTime (fun q : ((ℕ × ℕ) × ℕ) × ℕ =>
        ((false, scCtrl q.1.1.1 q.1.1.2, [scActH q.1.1.1 q.1.1.2, wTgt q.1.1.1 q.1.2 q.2]) :
          GateCode)) encQ encGateCode :=
      hfalse_q.prod (hsc4_q.prod (hsc5_q.cons' (hwt_q.cons' hnilU_q)))
    have hsw1 : ComputableInPolyTime (fun q : ((ℕ × ℕ) × ℕ) × ℕ =>
        ((false, q.2, [scCtrl q.1.1.1 q.1.1.2, ancH q.1.1.1 q.1.1.2 q.1.2 q.2]) : GateCode))
        encQ encGateCode :=
      hfalse_q.prod (hsndQ.prod (hsc4_q.cons' (hanc_q.cons' hnilU_q)))
    have hsw2 : ComputableInPolyTime (fun q : ((ℕ × ℕ) × ℕ) × ℕ =>
        ((false, ancH q.1.1.1 q.1.1.2 q.1.2 q.2, [scCtrl q.1.1.1 q.1.1.2, q.2]) : GateCode))
        encQ encGateCode :=
      hfalse_q.prod (hanc_q.prod (hsc4_q.cons' (hsndQ.cons' hnilU_q)))
    have hhad : ComputableInPolyTime (fun q : ((ℕ × ℕ) × ℕ) × ℕ =>
        ((true, ancH q.1.1.1 q.1.1.2 q.1.2 q.2, []) : GateCode)) encQ encGateCode :=
      htrue_q.prod (hanc_q.prod hnilU_q)
    have hstep_q : ComputableInPolyTime
        (fun q : ((ℕ × ℕ) × ℕ) × ℕ => slotHStep q.1.1.1 q.1.1.2 q.1.2 q.2)
        encQ (encList encGateCode) := by
      convert hc_q.cons' (hsw1.cons' (hsw2.cons' (hsw1.cons' (hhad.cons'
        (hsw1.cons' (hsw2.cons' (hsw1.cons' (hc_q.cons' hnilGC_q)))))))) using 1
      funext x
      simp [slotHStep, cHadamardGates_eq, cswapCodes_eq, swapWireCodes, addControl]
    exact (hedge_p.listAppend'
      (ComputableInPolyTime.flatMapWithInput hrangeW_p hstep_q)).listAppend' hedge_p
  have hslot : ComputableInPolyTime (fun q : (ℕ × ℕ) × ℕ => slotCodes q.1.1 q.1.2 q.2)
      encP (encList encGateCode) := hcstage.listAppend' hhstage
  unfold simCodes
  have hrange : ComputableInPolyTime (fun p : ℕ × ℕ => List.range p.2)
      (encPair encUnary encUnary) (encList encUnary) :=
    ComputableInPolyTime.range.comp (ComputableInPolyTime.snd encUnary encUnary)
  exact ComputableInPolyTime.flatMapWithInput
    (f := fun (p : ℕ × ℕ) (k : ℕ) => slotCodes p.1 p.2 k) hrange hslot

/-- Equation lemma for `slotSize`. -/
theorem slotSize_eq (W : ℕ) : slotSize W = 3 * W + 4 := rfl

/-- Equation lemma for `slotBase`. -/
theorem slotBase_eq (W k : ℕ) : slotBase W k = W + k * slotSize W := rfl

/-- Equation lemma for `wActive`. -/
theorem wActive_eq (W k : ℕ) : wActive W k = slotBase W k := rfl

/-- Equation lemma for `wIsH`. -/
theorem wIsH_eq (W k : ℕ) : wIsH W k = slotBase W k + 1 := rfl

/-- Equation lemma for `wTgt`. -/
theorem wTgt_eq (W k t : ℕ) : wTgt W k t = slotBase W k + 2 + t := rfl

/-- Equation lemma for `wUseC1`. -/
theorem wUseC1_eq (W k : ℕ) : wUseC1 W k = slotBase W k + 2 + W := rfl

/-- Equation lemma for `wC1`. -/
theorem wC1_eq (W k i : ℕ) : wC1 W k i = slotBase W k + 3 + W + i := rfl

/-- Equation lemma for `wUseC2`. -/
theorem wUseC2_eq (W k : ℕ) : wUseC2 W k = slotBase W k + 3 + 2 * W := rfl

/-- Equation lemma for `wC2`. -/
theorem wC2_eq (W k i : ℕ) : wC2 W k i = slotBase W k + 4 + 2 * W + i := rfl

/-- Equation lemma for `scBase`. -/
theorem scBase_eq (W K : ℕ) : scBase W K = W + K * slotSize W := rfl

/-- Equation lemma for `scC1Ok`. -/
theorem scC1Ok_eq (W K : ℕ) : scC1Ok W K = scBase W K := rfl

/-- Equation lemma for `scC2Ok`. -/
theorem scC2Ok_eq (W K : ℕ) : scC2Ok W K = scBase W K + 1 := rfl

/-- Equation lemma for `scTmp2`. -/
theorem scTmp2_eq (W K : ℕ) : scTmp2 W K = scBase W K + 2 := rfl

/-- Equation lemma for `scActNotH`. -/
theorem scActNotH_eq (W K : ℕ) : scActNotH W K = scBase W K + 3 := rfl

/-- Equation lemma for `scCtrl`. -/
theorem scCtrl_eq (W K : ℕ) : scCtrl W K = scBase W K + 4 := rfl

/-- Equation lemma for `scActH`. -/
theorem scActH_eq (W K : ℕ) : scActH W K = scBase W K + 5 := rfl

/-- Equation lemma for `ancHBase`. -/
theorem ancHBase_eq (W K : ℕ) : ancHBase W K = scBase W K + 6 := rfl

/-- Equation lemma for `ancH`. -/
theorem ancH_eq (W K k t : ℕ) : ancH W K k t = ancHBase W K + k * W + t := rfl

/-- Equation lemma for `encodeGateSlot` in the `none` case. -/
theorem encodeGateSlot_none (W : ℕ) :
    encodeGateSlot W none = List.replicate (slotSize W) false := rfl

/-- Equation lemma for `encodeGateSlot` in the `some` case. -/
theorem encodeGateSlot_some (W : ℕ) (g : GateCode) :
    encodeGateSlot W (some g) =
      let useC1 := decide (0 < g.2.2.length)
      let useC2 := decide (1 < g.2.2.length)
      [true, g.1] ++ oneHot W g.2.1 ++ [useC1] ++
        (if useC1 then oneHot W (g.2.2.getD 0 0) else List.replicate W false) ++ [useC2] ++
        (if useC2 then oneHot W (g.2.2.getD 1 0) else List.replicate W false) := rfl

/-- Equation lemma for `c1ComputeCodes`. -/
theorem c1ComputeCodes_eq (W K k : ℕ) :
    c1ComputeCodes W K k =
      ((List.range W).map fun i => (false, scC1Ok W K, [wC1 W k i, i])) ++
        [(false, scC1Ok W K, []), (false, scC1Ok W K, [wUseC1 W k])] := rfl

/-- Equation lemma for `c2ComputeCodes`. -/
theorem c2ComputeCodes_eq (W K k : ℕ) :
    c2ComputeCodes W K k =
      ((List.range W).map fun i => (false, scC2Ok W K, [wC2 W k i, i])) ++
        [(false, scC2Ok W K, []), (false, scC2Ok W K, [wUseC2 W k])] := rfl

/-- Equation lemma for `slotCPrep`. -/
theorem slotCPrep_eq (W K k : ℕ) :
    slotCPrep W K k =
      c1ComputeCodes W K k ++ c2ComputeCodes W K k ++
        [(false, scTmp2 W K, [scC1Ok W K, scC2Ok W K]),
         (false, scActNotH W K, [wActive W k]),
         (false, scActNotH W K, [wActive W k, wIsH W k])] := rfl

/-- Equation lemma for `slotHStep`. -/
theorem slotHStep_eq (W K k t : ℕ) :
    slotHStep W K k t =
      [(false, scCtrl W K, [scActH W K, wTgt W k t])] ++
        cHadamardGates (scCtrl W K) t (ancH W K k t) ++
        [(false, scCtrl W K, [scActH W K, wTgt W k t])] := rfl

/-- Equation lemma for `slotHStage`. -/
theorem slotHStage_eq (W K k : ℕ) :
    slotHStage W K k =
      [(false, scActH W K, [wActive W k, wIsH W k])] ++
        ((List.range W).map fun t => slotHStep W K k t).flatten ++
        [(false, scActH W K, [wActive W k, wIsH W k])] := rfl

/-- Equation lemma for `slotCodes`. -/
theorem slotCodes_eq (W K k : ℕ) :
    slotCodes W K k = slotCStage W K k ++ slotHStage W K k := rfl

end Papers.arxiv_2510_01953
