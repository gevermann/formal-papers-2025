module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Avantika Agarwal, Srijita Kundu,
   "Non-Standard Oracles for Bounded-Error Complexity Classes", arXiv:2504.19470,
   https://arxiv.org/abs/2504.19470. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.Problems.CircuitValue.Completeness
public import Papers.arxiv_2504_19470.LLPYDecoderSpec
public import Papers.arxiv_2504_19470.LLPYOracleDefs
public import Papers.arxiv_2504_19470.ReversibleOracleGadgets

import CslibFrontier.Computability.Circuit.Quantum.Classical
import CslibFrontier.Computability.Circuit.Quantum.Parallel
import CslibFrontier.Computability.Circuit.Quantum.Reversible
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Sum
import CslibFrontier.Tactic.PolyTime

/-!
# `[LLPY24]` Quantum Verifier Circuit Construction (Lemma 5.2 Item 1)

This module constructs the uniform polynomial-time unitary oracle verifier family
`llpyQMAVerifier : UniformUnitaryOracleVerifierFamily` for **Lemma 5.2 (Item 1)** of Agarwal and
Kundu, *Non-Standard Oracles for Bounded-Error Complexity Classes* (`arXiv:2504.19470`).

## Main definitions

* `Papers.arxiv_2504_19470.LLPY.llpyDualDecodeBit`: uniform bit-level dual decoder compiled via
  `CircuitValue.exists_uniformCircuits` into reversible uncomputation gates.
* `Papers.arxiv_2504_19470.LLPY.llpyVerifierWidth`, `llpyVerifierGates`: explicit register
  layout and 8-stage quantum circuit (load `r`, blockwise controlled `-D_L`, `H^{⊗ N}`, exact
  `|C^⊥⟩` state preparation from `llpyDualGenRref`, CNOT `C → E`, reversible dual-decoder
  uncomputation of `C`, `H^{⊗ N}`, Type-1 oracle verification).
* `Papers.arxiv_2504_19470.LLPY.llpyQMAVerifier`: the uniform `QMA` verifier family.

## Main results

* `Papers.arxiv_2504_19470.LLPY.readBit_classicalRun_bitVecGadgetCodes_xor`: exact XOR action of
  `bitVecGadgetCodes` without assuming the output register starts at zero.
* `Papers.arxiv_2504_19470.LLPY.wellFormed_llpyVerifierGates`: well-formedness of all 8 stages.
* `Papers.arxiv_2504_19470.LLPY.computableInPolyTime_llpyVerifierGates`: polynomial-time
  uniformity of the verifier family.
-/

public section

namespace Papers.arxiv_2504_19470

namespace LLPY

open Cslib.Complexity Cslib.Quantum Cslib.Quantum.GateCode Cslib.Circuits Cslib.Circuits.Boolean
  Turing.MultiTapeTM Finset
open scoped BigOperators

/-! ### 1. Uniform Boolean Circuit Compilation of `llpyDualDecode` -/

/-- Uniform bit-level dual decoder: parses `raw = (1^n 0) ++ e ++ oneHot(N, j)` and outputs the
`j`-th bit of `llpyDualDecode n e`. -/
@[expose] def llpyDualDecodeBit (raw : List Bool) : Bool :=
  let n := raw.idxOf false
  let rest := raw.drop (n + 1)
  let N := llpyWordBits n
  let e := rest.take N
  let j := (rest.drop N).idxOf true
  (llpyDualDecode n e).getD j false

theorem computableInPolyTime_llpyDualDecodeBit :
    ComputableInPolyTime llpyDualDecodeBit encBits encBool := by
  have hn : ComputableInPolyTime (fun raw : List Bool => raw.idxOf false) encBits encUnary :=
    ComputableInPolyTime.idxOfWithInput
      ((Turing.MultiTapeTM.bits_encList_polyTime encBool).1.comp ComputableInPolyTime.id')
      (ComputableInPolyTime.const false)
  have hn1 : ComputableInPolyTime (fun raw : List Bool => raw.idxOf false + 1) encBits encUnary :=
    ComputableInPolyTime.unary_add.comp (hn.prod (ComputableInPolyTime.const 1))
  have hrest : ComputableInPolyTime (fun raw : List Bool => raw.drop (raw.idxOf false + 1))
      encBits encBits :=
    ComputableInPolyTime.bitsDropWithInput ComputableInPolyTime.id' hn1
  have hN : ComputableInPolyTime (fun raw : List Bool => llpyWordBits (raw.idxOf false))
      encBits encUnary :=
    computableInPolyTime_llpyWordBits.comp hn
  have he : ComputableInPolyTime
      (fun raw : List Bool =>
        (raw.drop (raw.idxOf false + 1)).take (llpyWordBits (raw.idxOf false)))
      encBits encBits :=
    ComputableInPolyTime.bitsTakeWithInput hrest hN
  have htail : ComputableInPolyTime
      (fun raw : List Bool =>
        (raw.drop (raw.idxOf false + 1)).drop (llpyWordBits (raw.idxOf false)))
      encBits encBits :=
    ComputableInPolyTime.bitsDropWithInput hrest hN
  have hj : ComputableInPolyTime
      (fun raw : List Bool =>
        ((raw.drop (raw.idxOf false + 1)).drop (llpyWordBits (raw.idxOf false))).idxOf true)
      encBits encUnary :=
    ComputableInPolyTime.idxOfWithInput
      ((Turing.MultiTapeTM.bits_encList_polyTime encBool).1.comp htail)
      (ComputableInPolyTime.const true)
  have hdec : ComputableInPolyTime
      (fun raw : List Bool =>
        llpyDualDecode (raw.idxOf false)
          ((raw.drop (raw.idxOf false + 1)).take (llpyWordBits (raw.idxOf false))))
      encBits encBits :=
    computableInPolyTime_llpyDualDecode.comp (hn.prod he)
  exact ComputableInPolyTime.bitsGetDWithInput hdec hj false

/-- Uniform Boolean circuit family evaluating `llpyDualDecodeBit`. -/
noncomputable def llpyDecCircuits : (k : ℕ) → Cslib.Circuits.Circuit signature k 1 :=
  (CircuitValue.exists_uniformCircuits computableInPolyTime_llpyDualDecodeBit).choose

/-- Compiled gate code of the `n`-th dual-decoder circuit on inputs of length
`n + 1 + 2 * llpyWordBits n`. -/
noncomputable def llpyDecCode (n : ℕ) : List (Op × List ℕ) × List ℕ :=
  (llpyDecCircuits (n + 1 + 2 * llpyWordBits n)).code

theorem computableInPolyTime_llpyDecCode :
    ComputableInPolyTime llpyDecCode encUnary encCode := by
  have hpt :=
    (CircuitValue.exists_uniformCircuits computableInPolyTime_llpyDualDecodeBit).choose_spec.1
  have hlen : ComputableInPolyTime (fun n => n + 1 + 2 * llpyWordBits n) encUnary encUnary := by
    have hW := computableInPolyTime_llpyWordBits
    fun_prop
  exact hpt.comp hlen

private theorem idxOf_false_replicate_true (n : ℕ) (rest : List Bool) :
    (List.replicate n true ++ false :: rest).idxOf false = n := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp [List.replicate_succ, List.idxOf_cons_ne _ (by decide : true ≠ false), ih]

private theorem idxOf_oneHot_llpy {m j : ℕ} (hj : j < m) :
    ((List.range m).map fun k => decide (k = j)).idxOf true = j := by
  have hmem : true ∈ (List.range m).map (fun k => decide (k = j)) :=
    List.mem_map.mpr ⟨j, List.mem_range.mpr hj, by simp⟩
  have hlt : ((List.range m).map fun k => decide (k = j)).idxOf true < m := by
    have := List.idxOf_lt_length_of_mem hmem; simpa using this
  have hget := List.getElem_idxOf (by simpa using hlt :
    ((List.range m).map fun k => decide (k = j)).idxOf true < _)
  simp only [List.getElem_map, List.getElem_range, decide_eq_true_eq] at hget
  exact hget

theorem evalOutput_llpyDecCode {n : ℕ} {e : List Bool} (he : e.length = llpyWordBits n)
    {j : ℕ} (hj : j < llpyWordBits n) :
    evalOutput
        ((List.replicate n true ++ [false] ++ e) ++
          (List.range (llpyWordBits n)).map fun k => decide (k = j))
        (llpyDecCode n).1 ((llpyDecCode n).2.getD 0 0) =
      (llpyDualDecode n e).getD j false := by
  set N := llpyWordBits n
  let raw := (List.replicate n true ++ [false] ++ e) ++ (List.range N).map fun k => decide (k = j)
  have hraw_len : raw.length = n + 1 + 2 * N := by simp [raw, he]; omega
  have hev :=
    (CircuitValue.exists_uniformCircuits computableInPolyTime_llpyDualDecodeBit).choose_spec.2 raw
  change (llpyDecCircuits raw.length).eval interpretation (fun i : Fin raw.length => raw[i]) 0 =
    llpyDualDecodeBit raw at hev
  rw [Cslib.Circuits.Circuit.eval_eq_evalOutput,
    show (List.ofFn fun i : Fin raw.length => raw[i]) = raw from
      List.ext_getElem (by simp) fun _ _ _ => by simp] at hev
  have hout : ((llpyDecCircuits raw.length).outputs 0).toNat =
      (llpyDecCircuits raw.length).code.2.getD 0 0 := by
    simp [Cslib.Circuits.Circuit.code, List.getD_eq_getElem?_getD]
  rw [hout] at hev
  have hce : evalOutput raw (llpyDecCode n).1 ((llpyDecCode n).2.getD 0 0) =
      llpyDualDecodeBit raw := by
    unfold llpyDecCode
    rw [← hraw_len]
    exact hev
  rw [hce]
  have hraw_eq : raw = List.replicate n true ++ false :: (e ++ (List.range N).map fun k =>
      decide (k = j)) := by
    simp [raw, List.append_assoc]
  have hidx : raw.idxOf false = n := by rw [hraw_eq]; exact idxOf_false_replicate_true n _
  have hdrop1 : raw.drop (n + 1) = e ++ (List.range N).map fun k => decide (k = j) := by
    rw [hraw_eq, show List.replicate n true ++ false :: (e ++ (List.range N).map fun k =>
        decide (k = j)) = (List.replicate n true ++ [false]) ++
        (e ++ (List.range N).map fun k => decide (k = j)) by simp [List.append_assoc],
      List.drop_append]
    simp
  have htake : (raw.drop (n + 1)).take N = e := by
    rw [hdrop1, List.take_append_of_le_length he.ge, List.take_of_length_le he.le]
  have hdrop2 : (raw.drop (n + 1)).drop N = (List.range N).map fun k => decide (k = j) := by
    rw [hdrop1, List.drop_append, List.drop_eq_nil_of_le he.le, List.nil_append, he, Nat.sub_self,
      List.drop_zero]
  unfold llpyDualDecodeBit
  dsimp only
  rw [hidx, hdrop1]
  have htake' : (e ++ (List.range N).map fun k => decide (k = j)).take N = e := by
    rw [List.take_append_of_le_length he.ge, List.take_of_length_le he.le]
  have hdrop2' : (e ++ (List.range N).map fun k => decide (k = j)).drop N =
      (List.range N).map fun k => decide (k = j) := by
    rw [List.drop_append, List.drop_eq_nil_of_le he.le, List.nil_append, he, Nat.sub_self,
      List.drop_zero]
  rw [htake', hdrop2', idxOf_oneHot_llpy hj]

/-! ### 2. XOR Generalization of `bitVecGadgetCodes` (Arbitrary Initial Output Register) -/

/-- Exact XOR action of `bitVecGadgetCodes` when the output register `outPos .. outPos + outLen - 1`
holds arbitrary initial bits `readBit X (outPos + j)` (not necessarily `false`). -/
theorem readBit_classicalRun_bitVecGadgetCodes_xor {W inPos outPos scrPos inLen outLen : ℕ}
    {code : List (Op × List ℕ) × List ℕ}
    (h1 : inPos + inLen ≤ outPos) (h2 : outPos + outLen ≤ scrPos)
    (h3 : scrPos + (inLen + outLen + code.1.length + 1) ≤ W)
    (X : Fin W → Bool)
    (hscr_zero : ∀ j < inLen + outLen + code.1.length + 1, readBit X (scrPos + j) = false) :
    let xs := (List.range inLen).map fun j => readBit X (inPos + j)
    let Y := classicalRun (bitVecGadgetCodes inPos outPos scrPos inLen outLen code) X
    (∀ j < outLen, readBit Y (outPos + j) =
      (readBit X (outPos + j) ^^
        evalOutput (xs ++ (List.range outLen).map fun k => decide (k = j))
          code.1 (code.2.getD 0 0))) ∧
    (∀ p, (p < outPos ∨ outPos + outLen ≤ p) → readBit Y p = readBit X p) := by
  intro xs Y
  -- Let `X0` agree with `X` everywhere except being `false` on `[outPos, outPos + outLen)`.
  -- Since `bitVecGadgetCodes` never reads `[outPos, outPos + outLen)` as controls (only targets
  -- them via CNOTs from `scrPos + outW`), running it on `X` differs from running on `X0` by an
  -- exact bitwise XOR with `X` on `[outPos, outPos + outLen)`!
  let X0 : Fin W → Bool := fun p =>
    if outPos ≤ p.1 ∧ p.1 < outPos + outLen then false else X p
  have hX0_read (p : ℕ) : readBit X0 p =
      if outPos ≤ p ∧ p < outPos + outLen then false else readBit X p := by
    by_cases hp : p < W
    · rw [readBit_of_lt X0 hp, readBit_of_lt X hp]
    · have hnot : ¬(outPos ≤ p ∧ p < outPos + outLen) := by omega
      rw [readBit_of_le X0 (by omega), readBit_of_le X (by omega), ite_eq_right hnot]
  have hgs_no_ctrl : ∀ g ∈ bitVecGadgetCodes inPos outPos scrPos inLen outLen code,
      ∀ c ∈ g.2.2, c < outPos ∨ outPos + outLen ≤ c := by
    intro g hg c hc
    simp only [bitVecGadgetCodes_eq] at hg
    simp only [List.mem_append] at hg
    rcases hg with (hg | hg) | hg
    · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hg
      rw [List.mem_range] at hj
      obtain rfl := List.mem_singleton.mp hc; left; omega
    · obtain ⟨j, hj, hg⟩ := List.mem_flatMap.mp hg
      rw [List.mem_range] at hj
      simp only [List.mem_append, List.mem_singleton] at hg
      rcases hg with (((rfl | hg) | rfl) | hg) | rfl
      · simp at hc
      · obtain ⟨g', _, rfl⟩ := List.mem_map.mp hg
        rcases g' with ⟨b, t, cs⟩
        obtain ⟨q, _, rfl⟩ := List.mem_map.mp hc
        right; omega
      · obtain rfl := List.mem_singleton.mp hc; right; omega
      · rw [List.mem_reverse] at hg
        obtain ⟨g', _, rfl⟩ := List.mem_map.mp hg
        rcases g' with ⟨b, t, cs⟩
        obtain ⟨q, _, rfl⟩ := List.mem_map.mp hc
        right; omega
      · simp at hc
    · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hg
      rw [List.mem_range] at hj
      obtain rfl := List.mem_singleton.mp hc; left; omega
  -- Key invariance: for ANY gate list whose controls stay outside `[outPos, outPos + outLen)`,
  -- flipping any subset of bits inside `[outPos, outPos + outLen)` commutes with `classicalRun`!
  have hxor_comm : ∀ (gs : List GateCode)
      (_hno : ∀ g ∈ gs, ∀ c ∈ g.2.2, c < outPos ∨ outPos + outLen ≤ c)
      (A B : Fin W → Bool)
      (_hA : ∀ p, (p < outPos ∨ outPos + outLen ≤ p) → readBit A p = readBit B p),
      ∀ p, readBit (classicalRun gs A) p =
        if outPos ≤ p ∧ p < outPos + outLen then
          readBit (classicalRun gs B) p ^^ (readBit A p ^^ readBit B p)
        else readBit (classicalRun gs B) p := by
    intro gs
    induction gs with
    | nil =>
      intro _ A B hA p
      simp only [classicalRun_nil]
      split_ifs with hp
      · cases readBit A p <;> cases readBit B p <;> decide
      · exact hA p (by omega)
    | cons g gs ih =>
      intro hno A B hA p
      rw [classicalRun_cons, classicalRun_cons]
      have hg_no := hno g List.mem_cons_self
      have hall_eq : g.2.2.all (readBit A) = g.2.2.all (readBit B) := by
        generalize g.2.2 = cs at hg_no ⊢
        induction cs with
        | nil => rfl
        | cons c cs ihc =>
          simp only [List.all_cons]
          rw [hA c (hg_no c List.mem_cons_self)]
          congr 1
          exact ihc (fun c' hc' => hg_no c' (List.mem_cons_of_mem _ hc'))
      have hstep_out : ∀ q, (q < outPos ∨ outPos + outLen ≤ q) →
          readBit (classicalStep g A) q = readBit (classicalStep g B) q := fun q hq => by
        rw [readBit_classicalStep, readBit_classicalStep, hA q hq, hall_eq]
      have hstep_xor : ∀ q, outPos ≤ q ∧ q < outPos + outLen →
          (readBit (classicalStep g A) q ^^ readBit (classicalStep g B) q) =
            (readBit A q ^^ readBit B q) := fun q hq => by
        rw [readBit_classicalStep, readBit_classicalStep, hall_eq]
        cases readBit A q <;> cases readBit B q <;>
          cases (decide (q = g.2.1 ∧ g.2.1 < W) && g.2.2.all (readBit B)) <;> decide
      have h1 := ih (fun g' hg' => hno g' (List.mem_cons_of_mem _ hg'))
        (classicalStep g A) (classicalStep g B) hstep_out p
      rw [h1]
      split_ifs with hp
      · rw [hstep_xor p hp]
      · rfl
  have hX_X0 : ∀ p, (p < outPos ∨ outPos + outLen ≤ p) → readBit X p = readBit X0 p :=
    fun p hp => by
      rw [hX0_read, ite_eq_right (by omega)]
  have hY_X0 := hxor_comm (bitVecGadgetCodes inPos outPos scrPos inLen outLen code) hgs_no_ctrl
    X X0 hX_X0
  have hX0_out : ∀ j < outLen, readBit X0 (outPos + j) = false := fun j hj => by
    rw [hX0_read, ite_eq_left (by omega)]
  have hX0_scr : ∀ j < inLen + outLen + code.1.length + 1, readBit X0 (scrPos + j) = false :=
    fun j hj => by rw [hX0_read, ite_eq_right (by omega)]; exact hscr_zero j hj
  have hbase := readBit_classicalRun_bitVecGadgetCodes h1 h2 h3 X0 hX0_out hX0_scr
  have hxs_eq : ((List.range inLen).map fun j => readBit X0 (inPos + j)) = xs := by
    refine List.map_congr_left fun j hj => ?_
    rw [List.mem_range] at hj
    rw [hX0_read, ite_eq_right (by omega)]
  constructor
  · intro j hj
    rw [hY_X0 (outPos + j), ite_eq_left (by omega), hbase.1 j hj, hxs_eq, hX0_out j hj,
      Bool.xor_false, Bool.xor_comm]
  · intro p hp
    rw [hY_X0 p, ite_eq_right (by omega), hbase.2 p hp, ← hX_X0 p hp]

/-! ### 3. Register Layout and 8-Stage Quantum Verifier Circuit `llpyQMAVerifier` -/

/-- Witness register start `ePos = n` (length `llpyWordBits n`). -/
@[expose] def llpyEPos (n : ℕ) : ℕ := n
theorem llpyEPos_eq (n : ℕ) : llpyEPos n = n := rfl

/-- Sampled-`r` register start `rPos = n + N` (length `n`). -/
@[expose] def llpyRPos (n : ℕ) : ℕ := n + llpyWordBits n
theorem llpyRPos_eq (n : ℕ) : llpyRPos n = n + llpyWordBits n := rfl

/-- Oracle query header start `hdrPos = 2n + N` (length `n + 2`). -/
@[expose] def llpyHdrPos (n : ℕ) : ℕ := llpyRPos n + n
theorem llpyHdrPos_eq (n : ℕ) : llpyHdrPos n = llpyRPos n + n := rfl

/-- Grover diffusion prefix-AND ancilla start `diffPos` (length `L + 1`). -/
@[expose] def llpyDiffPos (n : ℕ) : ℕ := llpyHdrPos n + (n + 2)
theorem llpyDiffPos_eq (n : ℕ) : llpyDiffPos n = llpyHdrPos n + (n + 2) := rfl

/-- Phase-kickback `|-⟩` ancilla `minusQ` for controlled `-D_L`. -/
@[expose] def llpyMinusQ (n : ℕ) : ℕ := llpyDiffPos n + llpyBlockBits n + 1
theorem llpyMinusQ_eq (n : ℕ) : llpyMinusQ n = llpyDiffPos n + llpyBlockBits n + 1 := rfl

/-- Decoder input buffer `(1^n 0) ++ E` start `inPos` (length `n + 1 + N`). -/
@[expose] def llpyInPos (n : ℕ) : ℕ := llpyMinusQ n + 1
theorem llpyInPos_eq (n : ℕ) : llpyInPos n = llpyMinusQ n + 1 := rfl

/-- Dual-codeword superposition register `C` start `cPos` (length `N`). -/
@[expose] def llpyCPos (n : ℕ) : ℕ := llpyInPos n + (n + 1 + llpyWordBits n)
theorem llpyCPos_eq (n : ℕ) : llpyCPos n = llpyInPos n + (n + 1 + llpyWordBits n) := rfl

/-- Final verification output qubit `outPos` (length `1`). -/
@[expose] def llpyOutPos (n : ℕ) : ℕ := llpyCPos n + llpyWordBits n
theorem llpyOutPos_eq (n : ℕ) : llpyOutPos n = llpyCPos n + llpyWordBits n := rfl

/-- Clean reversible-decoder scratch start `scrPos`. -/
@[expose] def llpyScrPos (n : ℕ) : ℕ := llpyOutPos n + 1
theorem llpyScrPos_eq (n : ℕ) : llpyScrPos n = llpyOutPos n + 1 := rfl

/-- Total qubit width of `llpyQMAVerifier` at input length `n`. -/
@[expose] noncomputable def llpyVerifierWidth (n : ℕ) : ℕ :=
  llpyScrPos n + (n + 1 + 2 * llpyWordBits n + (llpyDecCode n).1.length + 1)

theorem llpyVerifierWidth_eq (n : ℕ) :
    llpyVerifierWidth n =
      llpyScrPos n + (n + 1 + 2 * llpyWordBits n + (llpyDecCode n).1.length + 1) := rfl

/-- Stage 1: load `r : Fin n → Bool` into `rPos .. rPos + n - 1` via `n` Type-0 oracle queries. -/
@[expose] def llpyStep1LoadR (n : ℕ) : List UnitaryOracleGateCode :=
  let hP := llpyHdrPos n
  let rP := llpyRPos n
  let qs := (List.range (n + 1)).map fun k => hP + k
  (List.range n).flatMap fun j =>
    let setH : List GateCode := (List.range (n + 1)).flatMap fun k =>
      if k ≠ 0 ∧ k ≠ j + 1 then [(false, hP + k, [])] else []
    embedClassicalCodes setH ++ oracleKickbackCodes (rP + j) qs ++ embedClassicalCodes setH

theorem llpyStep1LoadR_eq (n : ℕ) :
    llpyStep1LoadR n =
      (let hP := llpyHdrPos n
      let rP := llpyRPos n
      let qs := (List.range (n + 1)).map fun k => hP + k
      (List.range n).flatMap fun j =>
        let setH : List GateCode := (List.range (n + 1)).flatMap fun k =>
          if k ≠ 0 ∧ k ≠ j + 1 then [(false, hP + k, [])] else []
        embedClassicalCodes setH ++ oracleKickbackCodes (rP + j) qs ++
          embedClassicalCodes setH) := rfl

/-- Stage 2: blockwise controlled Grover reflection `(-D_L)^{r_i}` on each block `i < n` of `E`. -/
@[expose] def llpyStep2Grover (n : ℕ) : List UnitaryOracleGateCode :=
  let eP := llpyEPos n
  let rP := llpyRPos n
  let dP := llpyDiffPos n
  let mQ := llpyMinusQ n
  let L := llpyBlockBits n
  let prepMinus : List UnitaryOracleGateCode :=
    [.gate (false, false, mQ, []), .gate (false, true, mQ, [])]
  let uncompMinus : List UnitaryOracleGateCode :=
    [.gate (false, true, mQ, []), .gate (false, false, mQ, [])]
  let body : List UnitaryOracleGateCode :=
    (List.range n).flatMap fun i =>
      let bPos := eP + i * L
      let hadB : List UnitaryOracleGateCode :=
        (List.range L).map fun k => .gate (false, true, bPos + k, [])
      let xB : List GateCode := (List.range L).map fun k => (false, bPos + k, [])
      let prefAnd : List GateCode :=
        (false, dP, []) :: (List.range L).map fun k => (false, dP + k + 1, [dP + k, bPos + k])
      let kick : List GateCode := [(false, mQ, [rP + i, dP + L])]
      hadB ++ embedClassicalCodes (xB ++ prefAnd ++ kick ++ prefAnd.reverse ++ xB) ++ hadB
  prepMinus ++ body ++ uncompMinus

theorem llpyStep2Grover_eq (n : ℕ) :
    llpyStep2Grover n =
      (let eP := llpyEPos n
      let rP := llpyRPos n
      let dP := llpyDiffPos n
      let mQ := llpyMinusQ n
      let L := llpyBlockBits n
      let prepMinus : List UnitaryOracleGateCode :=
        [.gate (false, false, mQ, []), .gate (false, true, mQ, [])]
      let uncompMinus : List UnitaryOracleGateCode :=
        [.gate (false, true, mQ, []), .gate (false, false, mQ, [])]
      let body : List UnitaryOracleGateCode :=
        (List.range n).flatMap fun i =>
          let bPos := eP + i * L
          let hadB : List UnitaryOracleGateCode :=
            (List.range L).map fun k => .gate (false, true, bPos + k, [])
          let xB : List GateCode := (List.range L).map fun k => (false, bPos + k, [])
          let prefAnd : List GateCode :=
            (false, dP, []) :: (List.range L).map fun k => (false, dP + k + 1, [dP + k, bPos + k])
          let kick : List GateCode := [(false, mQ, [rP + i, dP + L])]
          hadB ++ embedClassicalCodes (xB ++ prefAnd ++ kick ++ prefAnd.reverse ++ xB) ++ hadB
      prepMinus ++ body ++ uncompMinus) := rfl

/-- Stage 3 (and Stage 7): `H^{⊗ N}` across register `E`. -/
@[expose] def llpyStepHadE (n : ℕ) : List UnitaryOracleGateCode :=
  let eP := llpyEPos n
  (List.range (llpyWordBits n)).map fun k => .gate (false, true, eP + k, [])

theorem llpyStepHadE_eq (n : ℕ) :
    llpyStepHadE n =
      (List.range (llpyWordBits n)).map fun k => .gate (false, true, llpyEPos n + k, []) := rfl

/-- Stage 4: exact zero-ancilla `|C^⊥⟩` state preparation on `C` from `llpyDualGenRref n`. -/
@[expose] def llpyStep4PrepDual (n : ℕ) : List UnitaryOracleGateCode :=
  if n = 0 then []
  else
    let d := llpyDualK n * llpyT n
    let N := llpyWordBits n
    let cP := llpyCPos n
    let res := llpyDualGenRref n
    let hads : List UnitaryOracleGateCode :=
      res.2.map fun p => .gate (false, true, cP + p, [])
    let cnots : List GateCode :=
      (List.range d).flatMap fun r =>
        let p := res.2.getD r 0
        (List.range N).flatMap fun col =>
          if col ≠ p ∧ res.1.getD (r * N + col) false then [(false, cP + col, [cP + p])]
          else []
    hads ++ embedClassicalCodes cnots

theorem llpyStep4PrepDual_eq (n : ℕ) :
    llpyStep4PrepDual n =
      (if n = 0 then []
      else
        let d := llpyDualK n * llpyT n
        let N := llpyWordBits n
        let cP := llpyCPos n
        let res := llpyDualGenRref n
        let hads : List UnitaryOracleGateCode :=
          res.2.map fun p => .gate (false, true, cP + p, [])
        let cnots : List GateCode :=
          (List.range d).flatMap fun r =>
            let p := res.2.getD r 0
            (List.range N).flatMap fun col =>
              if col ≠ p ∧ res.1.getD (r * N + col) false then [(false, cP + col, [cP + p])]
              else []
        hads ++ embedClassicalCodes cnots) := rfl

/-- Stage 5: CNOT `C → E` mapping `|e⟩_E |c⟩_C ↦ |e ⊕ c⟩_E |c⟩_C`. -/
@[expose] def llpyStep5CopyCE (n : ℕ) : List UnitaryOracleGateCode :=
  embedClassicalCodes (copyRange (llpyCPos n) (llpyEPos n) (llpyWordBits n))

theorem llpyStep5CopyCE_eq (n : ℕ) :
    llpyStep5CopyCE n =
      embedClassicalCodes (copyRange (llpyCPos n) (llpyEPos n) (llpyWordBits n)) := rfl

/-- Stage 6: reversible uncomputation of `C` via `llpyDecCode n`. -/
@[expose] noncomputable def llpyStep6UncompC (n : ℕ) : List UnitaryOracleGateCode :=
  let inP := llpyInPos n
  let eP := llpyEPos n
  let cP := llpyCPos n
  let sP := llpyScrPos n
  let N := llpyWordBits n
  let setOnes : List GateCode := (List.range n).map fun k => (false, inP + k, [])
  let cpE : List GateCode := copyRange eP (inP + n + 1) N
  let decG : List GateCode := bitVecGadgetCodes inP cP sP (n + 1 + N) N (llpyDecCode n)
  embedClassicalCodes (setOnes ++ cpE ++ decG ++ cpE ++ setOnes)

theorem llpyStep6UncompC_eq (n : ℕ) :
    llpyStep6UncompC n =
      (let inP := llpyInPos n
      let eP := llpyEPos n
      let cP := llpyCPos n
      let sP := llpyScrPos n
      let N := llpyWordBits n
      let setOnes : List GateCode := (List.range n).map fun k => (false, inP + k, [])
      let cpE : List GateCode := copyRange eP (inP + n + 1) N
      let decG : List GateCode := bitVecGadgetCodes inP cP sP (n + 1 + N) N (llpyDecCode n)
      embedClassicalCodes (setOnes ++ cpE ++ decG ++ cpE ++ setOnes)) := rfl

/-- Stage 8: Type-1 oracle verification query on `E` into `outPos` and swap to qubit `0`. -/
@[expose] def llpyStep8Check (n : ℕ) : List UnitaryOracleGateCode :=
  let hP := llpyHdrPos n
  let eP := llpyEPos n
  let oP := llpyOutPos n
  let N := llpyWordBits n
  let setHdr : List GateCode := (List.range (n + 1)).map fun k => (false, hP + k, [])
  let qs : List ℕ :=
    (List.range (n + 2)).map (fun k => hP + k) ++ (List.range N).map (fun k => eP + k)
  embedClassicalCodes setHdr ++ oracleKickbackCodes oP qs ++
    embedClassicalCodes (setHdr ++ swapCodes oP)

theorem llpyStep8Check_eq (n : ℕ) :
    llpyStep8Check n =
      (let hP := llpyHdrPos n
      let eP := llpyEPos n
      let oP := llpyOutPos n
      let N := llpyWordBits n
      let setHdr : List GateCode := (List.range (n + 1)).map fun k => (false, hP + k, [])
      let qs : List ℕ :=
        (List.range (n + 2)).map (fun k => hP + k) ++ (List.range N).map (fun k => eP + k)
      embedClassicalCodes setHdr ++ oracleKickbackCodes oP qs ++
        embedClassicalCodes (setHdr ++ swapCodes oP)) := rfl

/-- Complete 8-stage unitary oracle gate list of `llpyQMAVerifier`. -/
@[expose] noncomputable def llpyVerifierGates (n : ℕ) : List UnitaryOracleGateCode :=
  llpyStep1LoadR n ++ llpyStep2Grover n ++ llpyStepHadE n ++ llpyStep4PrepDual n ++
    llpyStep5CopyCE n ++ llpyStep6UncompC n ++ llpyStepHadE n ++ llpyStep8Check n

theorem llpyVerifierGates_eq (n : ℕ) :
    llpyVerifierGates n =
      llpyStep1LoadR n ++ llpyStep2Grover n ++ llpyStepHadE n ++ llpyStep4PrepDual n ++
        llpyStep5CopyCE n ++ llpyStep6UncompC n ++ llpyStepHadE n ++ llpyStep8Check n := rfl

/-! ### 4. Well-Formedness and Polynomial-Time Constructibility -/

private theorem wellFormed_oracleKickbackCodes {W a : ℕ} {qs : List ℕ}
    (ha : a < W) (hqs : ∀ q ∈ qs, q < W) (hnd : (a :: qs).Nodup) :
    ∀ g ∈ oracleKickbackCodes a qs, g.WellFormed W := by
  intro g hg
  simp only [oracleKickbackCodes_eq] at hg
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl
  · simp [UnitaryOracleGateCode.wellFormed_gate,
    PhaseGateCode.WellFormed, WellFormed, ha]
  · refine ⟨hnd, fun q hq => ?_⟩
    rcases List.mem_cons.mp hq with rfl | hq
    · exact ha
    · exact hqs q hq
  · simp [UnitaryOracleGateCode.wellFormed_gate,
    PhaseGateCode.WellFormed, WellFormed, ha]

theorem wellFormed_llpyVerifierGates (n : ℕ) :
    ∀ g ∈ llpyVerifierGates n, g.WellFormed (llpyVerifierWidth n) := by
  set W := llpyVerifierWidth n
  set N := llpyWordBits n
  set L := llpyBlockBits n
  have hW_ge : llpyScrPos n + (n + 1 + 2 * N + (llpyDecCode n).1.length + 1) = W := rfl
  have hpos_ord :
      llpyEPos n = n ∧
      llpyRPos n = n + N ∧
      llpyHdrPos n = n + N + n ∧
      llpyDiffPos n = llpyHdrPos n + (n + 2) ∧
      llpyMinusQ n = llpyDiffPos n + L + 1 ∧
      llpyInPos n = llpyMinusQ n + 1 ∧
      llpyCPos n = llpyInPos n + (n + 1 + N) ∧
      llpyOutPos n = llpyCPos n + N ∧
      llpyScrPos n = llpyOutPos n + 1 :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hstep1 : ∀ g ∈ llpyStep1LoadR n, g.WellFormed W := by
    intro g hg
    unfold llpyStep1LoadR at hg
    obtain ⟨j, hj, hg⟩ := List.mem_flatMap.mp hg
    rw [List.mem_range] at hj
    simp only [List.mem_append] at hg
    have hsetH : ∀ g' ∈ embedClassicalCodes ((List.range (n + 1)).flatMap fun k =>
        if k ≠ 0 ∧ k ≠ j + 1 then [(false, llpyHdrPos n + k, [])] else []), g'.WellFormed W := by
      refine wellFormed_embedClassicalCodes (IsClassical.flatMap fun k hk => ?_)
      rw [List.mem_range] at hk
      split_ifs
      · intro c hc; obtain rfl := List.mem_singleton.mp hc
        exact ⟨rfl, by simp [WellFormed]; omega⟩
      · intro c hc; simp at hc
    rcases hg with (hg | hg) | hg
    · exact hsetH g hg
    · refine wellFormed_oracleKickbackCodes (a := llpyRPos n + j)
        (qs := (List.range (n + 1)).map fun k => llpyHdrPos n + k) (by omega) ?_ ?_ g hg
      · intro q hq; obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hq
        rw [List.mem_range] at hk; omega
      · rw [List.nodup_cons]
        refine ⟨?_, (List.nodup_range).map fun a b h => by omega⟩
        intro hm; obtain ⟨k, hk, heq⟩ := List.mem_map.mp hm; omega
    · exact hsetH g hg
  have hstep2 : ∀ g ∈ llpyStep2Grover n, g.WellFormed W := by
    intro g hg
    unfold llpyStep2Grover at hg
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with ((rfl | rfl) | hg) | (rfl | rfl)
    · simp [UnitaryOracleGateCode.wellFormed_gate,
      PhaseGateCode.WellFormed, WellFormed]; omega
    · simp [UnitaryOracleGateCode.wellFormed_gate,
      PhaseGateCode.WellFormed, WellFormed]; omega
    · obtain ⟨i, hi, hg⟩ := List.mem_flatMap.mp hg
      rw [List.mem_range] at hi
      have hbi : i * L + L ≤ N := by
        have : i + 1 ≤ n := hi
        unfold N; simp only [llpyWordBits_eq]; nlinarith
      simp only [List.mem_append] at hg
      have hhadB : ∀ g' ∈ (List.range L).map (fun k =>
          UnitaryOracleGateCode.gate (false, true, llpyEPos n + i * L + k, [])),
          g'.WellFormed W := by
        intro g' hg'
        obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hg'
        rw [List.mem_range] at hk
        simp [UnitaryOracleGateCode.wellFormed_gate,
          PhaseGateCode.WellFormed, WellFormed]; omega
      rcases hg with (hg | hg) | hg
      · exact hhadB g hg
      · refine wellFormed_embedClassicalCodes ?_ g hg
        have hxB : IsClassical W
            ((List.range L).map fun k => (false, llpyEPos n + i * L + k, [])) := by
          intro c hc; obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hc
          rw [List.mem_range] at hk; exact ⟨rfl, by simp [WellFormed]; omega⟩
        have hpref : IsClassical W ((false, llpyDiffPos n, []) :: (List.range L).map fun k =>
            (false, llpyDiffPos n + k + 1, [llpyDiffPos n + k, llpyEPos n + i * L + k])) := by
          refine IsClassical.cons.mpr ⟨⟨rfl, by simp [WellFormed]; omega⟩, ?_⟩
          intro c hc; obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hc
          rw [List.mem_range] at hk; exact ⟨rfl, by simp [WellFormed]; omega⟩
        have hkick : IsClassical W
            [(false, llpyMinusQ n, [llpyRPos n + i, llpyDiffPos n + L])] := by
          intro c hc; obtain rfl := List.mem_singleton.mp hc
          exact ⟨rfl, by simp [WellFormed]; omega⟩
        simp only [IsClassical.append]
        exact ⟨⟨⟨⟨hxB, hpref⟩, hkick⟩, isClassical_reverse hpref⟩, hxB⟩
      · exact hhadB g hg
    · simp [UnitaryOracleGateCode.wellFormed_gate,
      PhaseGateCode.WellFormed, WellFormed]; omega
    · simp [UnitaryOracleGateCode.wellFormed_gate,
      PhaseGateCode.WellFormed, WellFormed]; omega
  have hstepHad : ∀ g ∈ llpyStepHadE n, g.WellFormed W := by
    intro g hg
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hg
    rw [List.mem_range] at hk
    simp [UnitaryOracleGateCode.wellFormed_gate,
      PhaseGateCode.WellFormed, WellFormed]; omega
  have hstep4 : ∀ g ∈ llpyStep4PrepDual n, g.WellFormed W := by
    intro g hg
    unfold llpyStep4PrepDual at hg
    split_ifs at hg with hn0
    · simp at hg
    · have hn1 : 1 ≤ n := by omega
      have hspec := llpyDualGenRref_spec hn1
      simp only [List.mem_append] at hg
      rcases hg with hg | hg
      · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hg
        have hpN := hspec.2.2.2.1 p hp
        simp [UnitaryOracleGateCode.wellFormed_gate,
          PhaseGateCode.WellFormed, WellFormed]; omega
      · refine wellFormed_embedClassicalCodes ?_ g hg
        refine IsClassical.flatMap fun r hr => IsClassical.flatMap fun col hcol => ?_
        rw [List.mem_range] at hr hcol
        split_ifs with hcond
        · intro c hc; obtain rfl := List.mem_singleton.mp hc
          have hr_lt : r < (llpyDualGenRref n).2.length := by rw [hspec.2.1]; exact hr
          have hp_lt : (llpyDualGenRref n).2.getD r 0 < N := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hr_lt, Option.getD_some]
            exact hspec.2.2.2.1 _ (List.getElem_mem hr_lt)
          have hne_col : col ≠ (llpyDualGenRref n).2.getD r 0 := hcond.1
          rw [List.getD_eq_getElem?_getD] at hp_lt hne_col
          exact ⟨rfl, by simp [WellFormed]; omega⟩
        · intro c hc; simp at hc
  have hstep5 : ∀ g ∈ llpyStep5CopyCE n, g.WellFormed W := by
    refine wellFormed_embedClassicalCodes ?_
    intro c hc
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hc
    rw [List.mem_range] at hj
    exact ⟨rfl, by simp [WellFormed]; omega⟩
  have hstep6 : ∀ g ∈ llpyStep6UncompC n, g.WellFormed W := by
    refine wellFormed_embedClassicalCodes ?_
    have hones : IsClassical W ((List.range n).map fun k => (false, llpyInPos n + k, [])) := by
      intro c hc; obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hc
      rw [List.mem_range] at hk; exact ⟨rfl, by simp [WellFormed]; omega⟩
    have hcpE : IsClassical W (copyRange (llpyEPos n) (llpyInPos n + n + 1) N) := by
      intro c hc; obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hc
      rw [List.mem_range] at hk; exact ⟨rfl, by simp [WellFormed]; omega⟩
    have hdec : IsClassical W
        (bitVecGadgetCodes (llpyInPos n) (llpyCPos n) (llpyScrPos n)
          (n + 1 + N) N (llpyDecCode n)) :=
      isClassical_bitVecGadgetCodes (by omega) (by omega) (by omega)
    simp only [IsClassical.append]
    exact ⟨⟨⟨⟨hones, hcpE⟩, hdec⟩, hcpE⟩, hones⟩
  have hstep8 : ∀ g ∈ llpyStep8Check n, g.WellFormed W := by
    intro g hg
    unfold llpyStep8Check at hg
    simp only [List.mem_append] at hg
    have hsetHdr : IsClassical W
        ((List.range (n + 1)).map fun k => (false, llpyHdrPos n + k, [])) := by
      intro c hc; obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hc
      rw [List.mem_range] at hk; exact ⟨rfl, by simp [WellFormed]; omega⟩
    have hsw : IsClassical W (swapCodes (llpyOutPos n)) :=
      isClassical_swapCodes (by omega) (by omega)
    rcases hg with (hg | hg) | hg
    · exact wellFormed_embedClassicalCodes hsetHdr g hg
    · refine wellFormed_oracleKickbackCodes (a := llpyOutPos n)
        (qs := (List.range (n + 2)).map (fun k => llpyHdrPos n + k) ++
          (List.range N).map (fun k => llpyEPos n + k)) (by omega) ?_ ?_ g hg
      · intro q hq
        simp only [List.mem_append, List.mem_map, List.mem_range] at hq
        rcases hq with ⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩ <;> omega
      · rw [List.nodup_cons]
        refine ⟨?_, List.nodup_append.mpr ⟨(List.nodup_range).map fun a b h => by omega,
          (List.nodup_range).map fun a b h => by omega, ?_⟩⟩
        · intro hm
          simp only [List.mem_append, List.mem_map, List.mem_range] at hm
          rcases hm with ⟨k, hk, heq⟩ | ⟨k, hk, heq⟩ <;> omega
        · intro a ha b hb
          obtain ⟨k1, hk1, rfl⟩ := List.mem_map.mp ha
          obtain ⟨k2, hk2, rfl⟩ := List.mem_map.mp hb
          rw [List.mem_range] at hk1 hk2; omega
    · exact wellFormed_embedClassicalCodes (IsClassical.append.mpr ⟨hsetHdr, hsw⟩) g hg
  intro g hg
  unfold llpyVerifierGates at hg
  simp only [List.mem_append] at hg
  rcases hg with ((((((hg | hg) | hg) | hg) | hg) | hg) | hg) | hg
  · exact hstep1 g hg
  · exact hstep2 g hg
  · exact hstepHad g hg
  · exact hstep4 g hg
  · exact hstep5 g hg
  · exact hstep6 g hg
  · exact hstepHad g hg
  · exact hstep8 g hg

theorem computableInPolyTime_llpyVerifierWidth :
    ComputableInPolyTime llpyVerifierWidth encUnary encUnary := by
  have hW := computableInPolyTime_llpyWordBits
  have hB := computableInPolyTime_llpyBlockBits
  have hdec := computableInPolyTime_llpyDecCode
  have hdec1 : ComputableInPolyTime (fun n => (llpyDecCode n).1) encUnary (encList encGate) :=
    (ComputableInPolyTime.fst (encList encGate) (encList encNat)).comp hdec
  have hdl : ComputableInPolyTime (fun n => (llpyDecCode n).1.length) encUnary encUnary := by
    fun_prop
  unfold llpyVerifierWidth llpyScrPos llpyOutPos llpyCPos llpyInPos llpyMinusQ llpyDiffPos
    llpyHdrPos llpyRPos
  fun_prop

private theorem computableInPolyTime_oracleKickbackCodes_aux {γ : Type} {encIn : γ ↪ List Bool}
    {a : γ → ℕ} {qs : γ → List ℕ}
    (ha : ComputableInPolyTime a encIn encUnary)
    (hqs : ComputableInPolyTime qs encIn (encList encUnary)) :
    ComputableInPolyTime (fun x => oracleKickbackCodes (a x) (qs x))
      encIn (encList encUnitaryOracleGateCode) := by
  have hH : ComputableInPolyTime
      (fun x => UnitaryOracleGateCode.gate (false, true, a x, []))
      encIn encUnitaryOracleGateCode :=
    computableInPolyTime_unitaryOracleGateCode_gate (by fun_prop)
  have horc : ComputableInPolyTime
      (fun x => UnitaryOracleGateCode.oracle .fwd (some (a x)) (qs x))
      encIn encUnitaryOracleGateCode := by
    have hpay : ComputableInPolyTime
        (fun x => (OracleOpKind.fwd, some (a x), qs x)) encIn encOracleCallPayload :=
      (ComputableInPolyTime.const OracleOpKind.fwd).prod
        (((ComputableInPolyTime.optionSome encUnary).comp ha).prod hqs)
    exact ((ComputableInPolyTime.sumInr encPhaseGateCode encOracleCallPayload).comp hpay).of_enc_eq
      fun _ => rfl
  simp only [oracleKickbackCodes_eq]
  fun_prop

private theorem computableInPolyTime_llpyStep1LoadR :
    ComputableInPolyTime llpyStep1LoadR encUnary (encList encUnitaryOracleGateCode) := by
  have hW := computableInPolyTime_llpyWordBits
  have hrP : ComputableInPolyTime llpyRPos encUnary encUnary := by unfold llpyRPos; fun_prop
  have hhP : ComputableInPolyTime llpyHdrPos encUnary encUnary := by
    unfold llpyHdrPos llpyRPos; fun_prop
  have happU := ComputableInPolyTime.listAppend encUnitaryOracleGateCode
  let encNJ := encPair encUnary encUnary
  have hn1 := ComputableInPolyTime.fst encUnary encUnary
  have hj1 := ComputableInPolyTime.snd encUnary encUnary
  have hsetH : ComputableInPolyTime
      (fun p : ℕ × ℕ => (List.range (p.1 + 1)).flatMap fun k =>
        if k ≠ 0 ∧ k ≠ p.2 + 1 then [(false, llpyHdrPos p.1 + k, [])] else [])
      encNJ (encList encGateCode) := by
    let encNJK := encPair encNJ encUnary
    have hitem : ComputableInPolyTime
        (fun q : (ℕ × ℕ) × ℕ =>
          if q.2 ≠ 0 ∧ q.2 ≠ q.1.2 + 1 then [(false, llpyHdrPos q.1.1 + q.2, [])] else [])
        encNJK (encList encGateCode) := by
      have hcond : ComputableInPolyTime
          (fun q : (ℕ × ℕ) × ℕ => decide (q.2 ≠ 0 ∧ q.2 ≠ q.1.2 + 1)) encNJK encBool := by
        fun_prop
      have hpos : ComputableInPolyTime
          (fun q : (ℕ × ℕ) × ℕ => ([(false, llpyHdrPos q.1.1 + q.2, [])] : List GateCode))
          encNJK (encList encGateCode) := by
        have hh1 := hhP.comp (hn1.comp (ComputableInPolyTime.fst encNJ encUnary))
        fun_prop
      exact (hcond.ite' hpos (ComputableInPolyTime.const [])).of_enc_eq fun _ => by simp
    exact ComputableInPolyTime.flatMapWith hitem ComputableInPolyTime.id'
      (by fun_prop : ComputableInPolyTime (fun p : ℕ × ℕ => List.range (p.1 + 1))
        encNJ (encList encUnary))
  have hqs : ComputableInPolyTime
      (fun p : ℕ × ℕ => (List.range (p.1 + 1)).map fun k => llpyHdrPos p.1 + k)
      encNJ (encList encUnary) :=
    ComputableInPolyTime.mapWith
      (by fun_prop : ComputableInPolyTime (fun q : ℕ × ℕ => q.1 + q.2)
        (encPair encUnary encUnary) encUnary)
      (hhP.comp hn1)
      (by fun_prop : ComputableInPolyTime (fun p : ℕ × ℕ => List.range (p.1 + 1))
        encNJ (encList encUnary))
  have hkick := computableInPolyTime_oracleKickbackCodes_aux
    (ComputableInPolyTime.unary_add.comp ((hrP.comp hn1).prod hj1)) hqs
  have hbody : ComputableInPolyTime
      (fun p : ℕ × ℕ =>
        embedClassicalCodes ((List.range (p.1 + 1)).flatMap fun k =>
          if k ≠ 0 ∧ k ≠ p.2 + 1 then [(false, llpyHdrPos p.1 + k, [])] else []) ++
        oracleKickbackCodes (llpyRPos p.1 + p.2)
          ((List.range (p.1 + 1)).map fun k => llpyHdrPos p.1 + k) ++
        embedClassicalCodes ((List.range (p.1 + 1)).flatMap fun k =>
          if k ≠ 0 ∧ k ≠ p.2 + 1 then [(false, llpyHdrPos p.1 + k, [])] else []))
      encNJ (encList encUnitaryOracleGateCode) :=
    let hE := computableInPolyTime_embedClassicalCodes hsetH
    happU.comp ((happU.comp (hE.prod hkick)).prod hE)
  exact ComputableInPolyTime.flatMapWith hbody ComputableInPolyTime.id'
    (by fun_prop : ComputableInPolyTime List.range encUnary (encList encUnary))

private theorem computableInPolyTime_llpyStep2Grover :
    ComputableInPolyTime llpyStep2Grover encUnary (encList encUnitaryOracleGateCode) := by
  have hW := computableInPolyTime_llpyWordBits
  have hB := computableInPolyTime_llpyBlockBits
  have heP : ComputableInPolyTime llpyEPos encUnary encUnary := by unfold llpyEPos; fun_prop
  have hrP : ComputableInPolyTime llpyRPos encUnary encUnary := by unfold llpyRPos; fun_prop
  have hdP : ComputableInPolyTime llpyDiffPos encUnary encUnary := by
    unfold llpyDiffPos llpyHdrPos llpyRPos; fun_prop
  have hmQ : ComputableInPolyTime llpyMinusQ encUnary encUnary := by
    unfold llpyMinusQ llpyDiffPos llpyHdrPos llpyRPos; fun_prop
  have happU := ComputableInPolyTime.listAppend encUnitaryOracleGateCode
  have happG := ComputableInPolyTime.listAppend encGateCode
  let encNI := encPair encUnary encUnary
  have hn1 := ComputableInPolyTime.fst encUnary encUnary
  have hi1 := ComputableInPolyTime.snd encUnary encUnary
  have hbPos : ComputableInPolyTime (fun p : ℕ × ℕ => llpyEPos p.1 + p.2 * llpyBlockBits p.1)
      encNI encUnary := by
    have he1 := heP.comp hn1
    have hB1 := hB.comp hn1
    fun_prop
  have hL1 : ComputableInPolyTime (fun p : ℕ × ℕ => llpyBlockBits p.1) encNI encUnary :=
    hB.comp hn1
  have hdP1 : ComputableInPolyTime (fun p : ℕ × ℕ => llpyDiffPos p.1) encNI encUnary :=
    hdP.comp hn1
  have hmQ1 : ComputableInPolyTime (fun p : ℕ × ℕ => llpyMinusQ p.1) encNI encUnary :=
    hmQ.comp hn1
  have hrP1 : ComputableInPolyTime (fun p : ℕ × ℕ => llpyRPos p.1) encNI encUnary :=
    hrP.comp hn1
  have hrangeL : ComputableInPolyTime (fun p : ℕ × ℕ => List.range (llpyBlockBits p.1))
      encNI (encList encUnary) :=
    (by fun_prop : ComputableInPolyTime List.range encUnary (encList encUnary)).comp hL1
  have hhadB : ComputableInPolyTime
      (fun p : ℕ × ℕ => (List.range (llpyBlockBits p.1)).map fun k =>
        UnitaryOracleGateCode.gate (false, true, llpyEPos p.1 + p.2 * llpyBlockBits p.1 + k, []))
      encNI (encList encUnitaryOracleGateCode) :=
    ComputableInPolyTime.mapWith
      (computableInPolyTime_unitaryOracleGateCode_gate (by fun_prop :
        ComputableInPolyTime (fun q : ℕ × ℕ => ((false, true, q.1 + q.2, []) : PhaseGateCode))
          (encPair encUnary encUnary) encPhaseGateCode))
      hbPos hrangeL
  have hxB : ComputableInPolyTime
      (fun p : ℕ × ℕ => (List.range (llpyBlockBits p.1)).map fun k =>
        ((false, llpyEPos p.1 + p.2 * llpyBlockBits p.1 + k, []) : GateCode))
      encNI (encList encGateCode) :=
    ComputableInPolyTime.mapWith
      (by fun_prop : ComputableInPolyTime (fun q : ℕ × ℕ => ((false, q.1 + q.2, []) : GateCode))
        (encPair encUnary encUnary) encGateCode)
      hbPos hrangeL
  have hpref : ComputableInPolyTime
      (fun p : ℕ × ℕ =>
        ((false, llpyDiffPos p.1, []) : GateCode) ::
        (List.range (llpyBlockBits p.1)).map fun k =>
          ((false, llpyDiffPos p.1 + k + 1,
            [llpyDiffPos p.1 + k, llpyEPos p.1 + p.2 * llpyBlockBits p.1 + k]) : GateCode))
      encNI (encList encGateCode) := by
    have hhead : ComputableInPolyTime
        (fun p : ℕ × ℕ => ((false, llpyDiffPos p.1, []) : GateCode)) encNI encGateCode := by
      fun_prop
    have htail : ComputableInPolyTime
        (fun p : ℕ × ℕ => (List.range (llpyBlockBits p.1)).map fun k =>
          ((false, llpyDiffPos p.1 + k + 1,
            [llpyDiffPos p.1 + k, llpyEPos p.1 + p.2 * llpyBlockBits p.1 + k]) : GateCode))
        encNI (encList encGateCode) :=
      ComputableInPolyTime.mapWith
        (by fun_prop : ComputableInPolyTime
          (fun q : (ℕ × ℕ) × ℕ =>
            ((false, q.1.1 + q.2 + 1, [q.1.1 + q.2, q.1.2 + q.2]) : GateCode))
          (encPair (encPair encUnary encUnary) encUnary) encGateCode)
        (hdP1.prod hbPos) hrangeL
    exact (ComputableInPolyTime.cons encGateCode).comp (hhead.prod htail)
  have hkick : ComputableInPolyTime
      (fun p : ℕ × ℕ =>
        ([((false, llpyMinusQ p.1, [llpyRPos p.1 + p.2, llpyDiffPos p.1 + llpyBlockBits p.1]) :
          GateCode)]))
      encNI (encList encGateCode) := by fun_prop
  have hmid : ComputableInPolyTime
      (fun p : ℕ × ℕ =>
        ((List.range (llpyBlockBits p.1)).map fun k =>
          ((false, llpyEPos p.1 + p.2 * llpyBlockBits p.1 + k, []) : GateCode)) ++
        (((false, llpyDiffPos p.1, []) : GateCode) ::
          (List.range (llpyBlockBits p.1)).map fun k =>
            ((false, llpyDiffPos p.1 + k + 1,
              [llpyDiffPos p.1 + k, llpyEPos p.1 + p.2 * llpyBlockBits p.1 + k]) : GateCode)) ++
        [((false, llpyMinusQ p.1, [llpyRPos p.1 + p.2, llpyDiffPos p.1 + llpyBlockBits p.1]) :
          GateCode)] ++
        (((false, llpyDiffPos p.1, []) : GateCode) ::
          (List.range (llpyBlockBits p.1)).map fun k =>
            ((false, llpyDiffPos p.1 + k + 1,
              [llpyDiffPos p.1 + k, llpyEPos p.1 + p.2 * llpyBlockBits p.1 + k]) :
              GateCode)).reverse ++
        ((List.range (llpyBlockBits p.1)).map fun k =>
          ((false, llpyEPos p.1 + p.2 * llpyBlockBits p.1 + k, []) : GateCode)))
      encNI (encList encGateCode) := by
    have hrev := (ComputableInPolyTime.listReverse encGateCode).comp hpref
    exact happG.comp ((happG.comp ((happG.comp ((happG.comp (hxB.prod hpref)).prod hkick)).prod
      hrev)).prod hxB)
  have hitem : ComputableInPolyTime
      (fun p : ℕ × ℕ =>
        ((List.range (llpyBlockBits p.1)).map fun k =>
          UnitaryOracleGateCode.gate
            (false, true, llpyEPos p.1 + p.2 * llpyBlockBits p.1 + k, [])) ++
        embedClassicalCodes (
          ((List.range (llpyBlockBits p.1)).map fun k =>
            ((false, llpyEPos p.1 + p.2 * llpyBlockBits p.1 + k, []) : GateCode)) ++
          (((false, llpyDiffPos p.1, []) : GateCode) ::
            (List.range (llpyBlockBits p.1)).map fun k =>
              ((false, llpyDiffPos p.1 + k + 1,
                [llpyDiffPos p.1 + k, llpyEPos p.1 + p.2 * llpyBlockBits p.1 + k]) : GateCode)) ++
          [((false, llpyMinusQ p.1, [llpyRPos p.1 + p.2, llpyDiffPos p.1 + llpyBlockBits p.1]) :
            GateCode)] ++
          (((false, llpyDiffPos p.1, []) : GateCode) ::
            (List.range (llpyBlockBits p.1)).map fun k =>
              ((false, llpyDiffPos p.1 + k + 1,
                [llpyDiffPos p.1 + k, llpyEPos p.1 + p.2 * llpyBlockBits p.1 + k]) :
                GateCode)).reverse ++
          ((List.range (llpyBlockBits p.1)).map fun k =>
            ((false, llpyEPos p.1 + p.2 * llpyBlockBits p.1 + k, []) : GateCode))) ++
        ((List.range (llpyBlockBits p.1)).map fun k =>
          UnitaryOracleGateCode.gate
            (false, true, llpyEPos p.1 + p.2 * llpyBlockBits p.1 + k, [])))
      encNI (encList encUnitaryOracleGateCode) :=
    happU.comp
      ((happU.comp (hhadB.prod (computableInPolyTime_embedClassicalCodes hmid))).prod hhadB)
  have hbody := ComputableInPolyTime.flatMapWith hitem ComputableInPolyTime.id'
    (by fun_prop : ComputableInPolyTime List.range encUnary (encList encUnary))
  have hprepM : ComputableInPolyTime
      (fun n => [UnitaryOracleGateCode.gate (false, false, llpyMinusQ n, []),
        UnitaryOracleGateCode.gate (false, true, llpyMinusQ n, [])])
      encUnary (encList encUnitaryOracleGateCode) := by
    have g1 := computableInPolyTime_unitaryOracleGateCode_gate (by fun_prop :
      ComputableInPolyTime (fun n => ((false, false, llpyMinusQ n, []) : PhaseGateCode))
        encUnary encPhaseGateCode)
    have g2 := computableInPolyTime_unitaryOracleGateCode_gate (by fun_prop :
      ComputableInPolyTime (fun n => ((false, true, llpyMinusQ n, []) : PhaseGateCode))
        encUnary encPhaseGateCode)
    exact (ComputableInPolyTime.cons encUnitaryOracleGateCode).comp
      (g1.prod ((ComputableInPolyTime.cons encUnitaryOracleGateCode).comp
        (g2.prod (ComputableInPolyTime.const []))))
  have hunM : ComputableInPolyTime
      (fun n => [UnitaryOracleGateCode.gate (false, true, llpyMinusQ n, []),
        UnitaryOracleGateCode.gate (false, false, llpyMinusQ n, [])])
      encUnary (encList encUnitaryOracleGateCode) := by
    have g1 := computableInPolyTime_unitaryOracleGateCode_gate (by fun_prop :
      ComputableInPolyTime (fun n => ((false, true, llpyMinusQ n, []) : PhaseGateCode))
        encUnary encPhaseGateCode)
    have g2 := computableInPolyTime_unitaryOracleGateCode_gate (by fun_prop :
      ComputableInPolyTime (fun n => ((false, false, llpyMinusQ n, []) : PhaseGateCode))
        encUnary encPhaseGateCode)
    exact (ComputableInPolyTime.cons encUnitaryOracleGateCode).comp
      (g1.prod ((ComputableInPolyTime.cons encUnitaryOracleGateCode).comp
        (g2.prod (ComputableInPolyTime.const []))))
  exact happU.comp ((happU.comp (hprepM.prod hbody)).prod hunM)

private theorem computableInPolyTime_llpyStep4ColItem :
    let encColPar :=
      encPair (encPair encBits encUnary) (encPair encUnary (encPair encUnary encUnary))
    ComputableInPolyTime
      (fun t : (((List Bool × ℕ) × (ℕ × (ℕ × ℕ))) × ℕ) =>
        if t.2 ≠ t.1.2.2.1 ∧ t.1.1.1.getD (t.1.1.2 + t.2) false then
          [((false, t.1.2.1 + t.2, [t.1.2.1 + t.1.2.2.1]) : GateCode)]
        else [])
      (encPair encColPar encUnary) (encList encGateCode) := by
  intro encColPar
  let encCol := encPair encColPar encUnary
  have ht1 := ComputableInPolyTime.fst encColPar encUnary
  have htcol := ComputableInPolyTime.snd encColPar encUnary
  have htM := (ComputableInPolyTime.fst encBits encUnary).comp
    ((ComputableInPolyTime.fst (encPair encBits encUnary)
      (encPair encUnary (encPair encUnary encUnary))).comp ht1)
  have htOff := (ComputableInPolyTime.snd encBits encUnary).comp
    ((ComputableInPolyTime.fst (encPair encBits encUnary)
      (encPair encUnary (encPair encUnary encUnary))).comp ht1)
  have htcP := (ComputableInPolyTime.fst encUnary (encPair encUnary encUnary)).comp
    ((ComputableInPolyTime.snd (encPair encBits encUnary)
      (encPair encUnary (encPair encUnary encUnary))).comp ht1)
  have htp := (ComputableInPolyTime.fst encUnary encUnary).comp
    ((ComputableInPolyTime.snd encUnary (encPair encUnary encUnary)).comp
      ((ComputableInPolyTime.snd (encPair encBits encUnary)
        (encPair encUnary (encPair encUnary encUnary))).comp ht1))
  have hbit := ComputableInPolyTime.bitsGetDWithInput htM
    (ComputableInPolyTime.unary_add.comp (htOff.prod htcol)) false
  have hneq : ComputableInPolyTime
      (fun t : (((List Bool × ℕ) × (ℕ × (ℕ × ℕ))) × ℕ) => decide (t.2 ≠ t.1.2.2.1))
      encCol encBool :=
    ComputableInPolyTime.bool_not.comp (htcol.decide_eq' htp)
  have hcond := ComputableInPolyTime.bool_and.comp (hneq.prod hbit)
  have htarget := ComputableInPolyTime.unary_add.comp (htcP.prod htcol)
  have hctrl := ComputableInPolyTime.unary_add.comp (htcP.prod htp)
  have hctrls : ComputableInPolyTime
      (fun t : (((List Bool × ℕ) × (ℕ × (ℕ × ℕ))) × ℕ) => [t.1.2.1 + t.1.2.2.1])
      encCol (encList encUnary) :=
    (ComputableInPolyTime.cons encUnary).comp (hctrl.prod (ComputableInPolyTime.const []))
  have hgate1 : ComputableInPolyTime
      (fun t : (((List Bool × ℕ) × (ℕ × (ℕ × ℕ))) × ℕ) =>
        ((false, t.1.2.1 + t.2, [t.1.2.1 + t.1.2.2.1]) : GateCode))
      encCol encGateCode :=
    (ComputableInPolyTime.const false).prod (htarget.prod hctrls)
  have hgate : ComputableInPolyTime
      (fun t : (((List Bool × ℕ) × (ℕ × (ℕ × ℕ))) × ℕ) =>
        ([((false, t.1.2.1 + t.2, [t.1.2.1 + t.1.2.2.1]) : GateCode)]))
      encCol (encList encGateCode) :=
    (ComputableInPolyTime.cons encGateCode).comp (hgate1.prod (ComputableInPolyTime.const []))
  exact (hcond.ite' hgate (ComputableInPolyTime.const [])).of_enc_eq fun t =>
    congrArg (encList encGateCode) (by
      dsimp only [Function.comp_def]
      by_cases h1 : t.2 = t.1.2.2.1 <;> simp [h1])

private def llpyStep4CnotsFn (u : (List Bool × List ℕ) × ((ℕ × ℕ) × ℕ)) : List GateCode :=
  (List.range u.2.2).flatMap fun r =>
    (List.range u.2.1.2).flatMap fun col =>
      if col ≠ u.1.2.getD r 0 ∧ u.1.1.getD (r * u.2.1.2 + col) false then
        [(false, u.2.1.1 + col, [u.2.1.1 + u.1.2.getD r 0])]
      else []

private theorem computableInPolyTime_llpyStep4Cnots :
    ComputableInPolyTime llpyStep4CnotsFn
      (encPair (encPair encBits (encList encUnary))
        (encPair (encPair encUnary encUnary) encUnary))
      (encList encGateCode) := by
  let encIn := encPair (encPair encBits (encList encUnary))
    (encPair (encPair encUnary encUnary) encUnary)
  let encPar := encPair (encPair encBits (encList encUnary)) (encPair encUnary encUnary)
  have hu1 := ComputableInPolyTime.fst (encPair encBits (encList encUnary))
    (encPair (encPair encUnary encUnary) encUnary)
  have hu2 := ComputableInPolyTime.snd (encPair encBits (encList encUnary))
    (encPair (encPair encUnary encUnary) encUnary)
  have hpar_fn : ComputableInPolyTime
      (fun u : (List Bool × List ℕ) × ((ℕ × ℕ) × ℕ) => (u.1, u.2.1)) encIn encPar :=
    hu1.prod ((ComputableInPolyTime.fst (encPair encUnary encUnary) encUnary).comp hu2)
  have hd_fn : ComputableInPolyTime
      (fun u : (List Bool × List ℕ) × ((ℕ × ℕ) × ℕ) => u.2.2) encIn encUnary :=
    (ComputableInPolyTime.snd (encPair encUnary encUnary) encUnary).comp hu2
  let encRow := encPair encPar encUnary
  have hrow_par := ComputableInPolyTime.fst encPar encUnary
  have hrow_r := ComputableInPolyTime.snd encPar encUnary
  have hrow_M : ComputableInPolyTime (fun s : ((List Bool × List ℕ) × (ℕ × ℕ)) × ℕ => s.1.1.1)
      encRow encBits :=
    (ComputableInPolyTime.fst encBits (encList encUnary)).comp
      ((ComputableInPolyTime.fst (encPair encBits (encList encUnary))
        (encPair encUnary encUnary)).comp hrow_par)
  have hrow_pivs : ComputableInPolyTime (fun s : ((List Bool × List ℕ) × (ℕ × ℕ)) × ℕ => s.1.1.2)
      encRow (encList encUnary) :=
    (ComputableInPolyTime.snd encBits (encList encUnary)).comp
      ((ComputableInPolyTime.fst (encPair encBits (encList encUnary))
        (encPair encUnary encUnary)).comp hrow_par)
  have hrow_cP : ComputableInPolyTime (fun s : ((List Bool × List ℕ) × (ℕ × ℕ)) × ℕ => s.1.2.1)
      encRow encUnary :=
    (ComputableInPolyTime.fst encUnary encUnary).comp
      ((ComputableInPolyTime.snd (encPair encBits (encList encUnary))
        (encPair encUnary encUnary)).comp hrow_par)
  have hrow_N : ComputableInPolyTime (fun s : ((List Bool × List ℕ) × (ℕ × ℕ)) × ℕ => s.1.2.2)
      encRow encUnary :=
    (ComputableInPolyTime.snd encUnary encUnary).comp
      ((ComputableInPolyTime.snd (encPair encBits (encList encUnary))
        (encPair encUnary encUnary)).comp hrow_par)
  have hrow_p : ComputableInPolyTime
      (fun s : ((List Bool × List ℕ) × (ℕ × ℕ)) × ℕ => s.1.1.2.getD s.2 0) encRow encUnary :=
    ComputableInPolyTime.listGetDWithInput hrow_pivs hrow_r 0
  let encColPar :=
    encPair (encPair encBits encUnary) (encPair encUnary (encPair encUnary encUnary))
  have hcol_par_fn : ComputableInPolyTime
      (fun s : ((List Bool × List ℕ) × (ℕ × ℕ)) × ℕ =>
        ((s.1.1.1, s.2 * s.1.2.2), (s.1.2.1, (s.1.1.2.getD s.2 0, s.1.2.2))))
      encRow encColPar :=
    (hrow_M.prod (ComputableInPolyTime.unary_mul.comp (hrow_r.prod hrow_N))).prod
      (hrow_cP.prod (hrow_p.prod hrow_N))
  have hrow_body : ComputableInPolyTime
      (fun s : ((List Bool × List ℕ) × (ℕ × ℕ)) × ℕ =>
        (List.range s.1.2.2).flatMap fun col =>
          if col ≠ s.1.1.2.getD s.2 0 ∧ s.1.1.1.getD (s.2 * s.1.2.2 + col) false then
            [(false, s.1.2.1 + col, [s.1.2.1 + s.1.1.2.getD s.2 0])]
          else [])
      encRow (encList encGateCode) :=
    ComputableInPolyTime.flatMapWith computableInPolyTime_llpyStep4ColItem hcol_par_fn
      ((by fun_prop : ComputableInPolyTime List.range encUnary (encList encUnary)).comp hrow_N)
  exact ComputableInPolyTime.flatMapWith hrow_body hpar_fn
    ((by fun_prop : ComputableInPolyTime List.range encUnary (encList encUnary)).comp hd_fn)

private theorem computableInPolyTime_llpyStep4PrepDual :
    ComputableInPolyTime llpyStep4PrepDual encUnary (encList encUnitaryOracleGateCode) := by
  have hW := computableInPolyTime_llpyWordBits
  have hB := computableInPolyTime_llpyBlockBits
  have hK := computableInPolyTime_llpyDualK
  have hT := computableInPolyTime_llpyT
  have hRref := computableInPolyTime_llpyDualGenRref
  have hcP : ComputableInPolyTime llpyCPos encUnary encUnary := by
    unfold llpyCPos llpyInPos llpyMinusQ llpyDiffPos llpyHdrPos llpyRPos; fun_prop
  have happU := ComputableInPolyTime.listAppend encUnitaryOracleGateCode
  have hresP : ComputableInPolyTime (fun n => (llpyDualGenRref n).2) encUnary (encList encUnary) :=
    (ComputableInPolyTime.snd encBits (encList encUnary)).comp hRref
  have hhads := ComputableInPolyTime.mapWith
    (computableInPolyTime_unitaryOracleGateCode_gate (by fun_prop :
      ComputableInPolyTime (fun q : ℕ × ℕ => ((false, true, q.1 + q.2, []) : PhaseGateCode))
        (encPair encUnary encUnary) encPhaseGateCode))
    hcP hresP
  have hcnots := computableInPolyTime_llpyStep4Cnots.comp
    (hRref.prod ((hcP.prod hW).prod (ComputableInPolyTime.unary_mul.comp (hK.prod hT))))
  have hpos_branch := happU.comp (hhads.prod (computableInPolyTime_embedClassicalCodes hcnots))
  have hzero : ComputableInPolyTime (fun n : ℕ => decide (n = 0)) encUnary encBool := by fun_prop
  exact (hzero.ite' (ComputableInPolyTime.const []) hpos_branch).of_enc_eq fun n =>
    congrArg (encList encUnitaryOracleGateCode) (by
      unfold llpyStep4PrepDual
      dsimp only [Function.comp_def, llpyStep4CnotsFn]
      generalize llpyDualGenRref n = res
      generalize llpyCPos n = cP
      generalize llpyWordBits n = N
      generalize llpyDualK n = K
      generalize llpyT n = T
      by_cases h : n = 0
      · rw [ite_eq_left h, decide_eq_true h, ite_eq_left rfl]
      · rw [ite_eq_right h, decide_eq_false h, ite_eq_right (by decide)])

private theorem computableInPolyTime_llpyStep6UncompC :
    ComputableInPolyTime llpyStep6UncompC encUnary (encList encUnitaryOracleGateCode) := by
  have hW := computableInPolyTime_llpyWordBits
  have hB := computableInPolyTime_llpyBlockBits
  have hdec := computableInPolyTime_llpyDecCode
  have heP : ComputableInPolyTime llpyEPos encUnary encUnary := by unfold llpyEPos; fun_prop
  have hinP : ComputableInPolyTime llpyInPos encUnary encUnary := by
    unfold llpyInPos llpyMinusQ llpyDiffPos llpyHdrPos llpyRPos; fun_prop
  have hcP : ComputableInPolyTime llpyCPos encUnary encUnary := by
    unfold llpyCPos llpyInPos llpyMinusQ llpyDiffPos llpyHdrPos llpyRPos; fun_prop
  have hsP : ComputableInPolyTime llpyScrPos encUnary encUnary := by
    unfold llpyScrPos llpyOutPos llpyCPos llpyInPos llpyMinusQ llpyDiffPos llpyHdrPos llpyRPos
    fun_prop
  have happG := ComputableInPolyTime.listAppend encGateCode
  have hones : ComputableInPolyTime
      (fun n => (List.range n).map fun k => ((false, llpyInPos n + k, []) : GateCode))
      encUnary (encList encGateCode) :=
    ComputableInPolyTime.mapWith
      (by fun_prop : ComputableInPolyTime (fun q : ℕ × ℕ => ((false, q.1 + q.2, []) : GateCode))
        (encPair encUnary encUnary) encGateCode)
      hinP (by fun_prop : ComputableInPolyTime List.range encUnary (encList encUnary))
  have hcpE := computableInPolyTime_copyRange heP
    (by fun_prop : ComputableInPolyTime (fun n => llpyInPos n + n + 1) encUnary encUnary) hW
  have hdecG := computableInPolyTime_bitVecGadgetCodes hinP hcP hsP
    (by fun_prop : ComputableInPolyTime (fun n => n + 1 + llpyWordBits n) encUnary encUnary)
    hW hdec
  unfold llpyStep6UncompC
  exact computableInPolyTime_embedClassicalCodes
    (happG.comp ((happG.comp ((happG.comp ((happG.comp (hones.prod hcpE)).prod hdecG)).prod
      hcpE)).prod hones))

private theorem computableInPolyTime_llpyStep8Check :
    ComputableInPolyTime llpyStep8Check encUnary (encList encUnitaryOracleGateCode) := by
  have hW := computableInPolyTime_llpyWordBits
  have hB := computableInPolyTime_llpyBlockBits
  have heP : ComputableInPolyTime llpyEPos encUnary encUnary := by unfold llpyEPos; fun_prop
  have hhP : ComputableInPolyTime llpyHdrPos encUnary encUnary := by
    unfold llpyHdrPos llpyRPos; fun_prop
  have hoP : ComputableInPolyTime llpyOutPos encUnary encUnary := by
    unfold llpyOutPos llpyCPos llpyInPos llpyMinusQ llpyDiffPos llpyHdrPos llpyRPos; fun_prop
  have happU := ComputableInPolyTime.listAppend encUnitaryOracleGateCode
  have happG := ComputableInPolyTime.listAppend encGateCode
  have hsetHdr : ComputableInPolyTime
      (fun n => (List.range (n + 1)).map fun k => ((false, llpyHdrPos n + k, []) : GateCode))
      encUnary (encList encGateCode) :=
    ComputableInPolyTime.mapWith
      (by fun_prop : ComputableInPolyTime (fun q : ℕ × ℕ => ((false, q.1 + q.2, []) : GateCode))
        (encPair encUnary encUnary) encGateCode)
      hhP (by fun_prop : ComputableInPolyTime (fun n => List.range (n + 1))
        encUnary (encList encUnary))
  have hqs1 : ComputableInPolyTime
      (fun n => (List.range (n + 2)).map fun k => llpyHdrPos n + k)
      encUnary (encList encUnary) :=
    ComputableInPolyTime.mapWith
      (by fun_prop : ComputableInPolyTime (fun q : ℕ × ℕ => q.1 + q.2)
        (encPair encUnary encUnary) encUnary)
      hhP (by fun_prop : ComputableInPolyTime (fun n => List.range (n + 2))
        encUnary (encList encUnary))
  have hqs2 : ComputableInPolyTime
      (fun n => (List.range (llpyWordBits n)).map fun k => llpyEPos n + k)
      encUnary (encList encUnary) :=
    ComputableInPolyTime.mapWith
      (by fun_prop : ComputableInPolyTime (fun q : ℕ × ℕ => q.1 + q.2)
        (encPair encUnary encUnary) encUnary)
      heP ((by fun_prop : ComputableInPolyTime List.range encUnary (encList encUnary)).comp hW)
  have hqs := (ComputableInPolyTime.listAppend encUnary).comp (hqs1.prod hqs2)
  have hkick := computableInPolyTime_oracleKickbackCodes_aux hoP hqs
  have hsw : ComputableInPolyTime (fun n => swapCodes (llpyOutPos n))
      encUnary (encList encGateCode) := by
    unfold swapCodes swapWireCodes; fun_prop
  unfold llpyStep8Check
  exact happU.comp
    ((happU.comp ((computableInPolyTime_embedClassicalCodes hsetHdr).prod hkick)).prod
      (computableInPolyTime_embedClassicalCodes (happG.comp (hsetHdr.prod hsw))))

theorem computableInPolyTime_llpyVerifierGates :
    ComputableInPolyTime llpyVerifierGates encUnary (encList encUnitaryOracleGateCode) := by
  have hW := computableInPolyTime_llpyWordBits
  have hB := computableInPolyTime_llpyBlockBits
  have heP : ComputableInPolyTime llpyEPos encUnary encUnary := by unfold llpyEPos; fun_prop
  have hcP : ComputableInPolyTime llpyCPos encUnary encUnary := by
    unfold llpyCPos llpyInPos llpyMinusQ llpyDiffPos llpyHdrPos llpyRPos; fun_prop
  have happU := ComputableInPolyTime.listAppend encUnitaryOracleGateCode
  have h1 := computableInPolyTime_llpyStep1LoadR
  have h2 := computableInPolyTime_llpyStep2Grover
  have hHad : ComputableInPolyTime llpyStepHadE encUnary (encList encUnitaryOracleGateCode) := by
    unfold llpyStepHadE
    exact ComputableInPolyTime.mapWith
      (computableInPolyTime_unitaryOracleGateCode_gate (by fun_prop :
        ComputableInPolyTime (fun q : ℕ × ℕ => ((false, true, q.1 + q.2, []) : PhaseGateCode))
          (encPair encUnary encUnary) encPhaseGateCode))
      heP
      ((by fun_prop : ComputableInPolyTime List.range encUnary (encList encUnary)).comp hW)
  have h4 := computableInPolyTime_llpyStep4PrepDual
  have h5 : ComputableInPolyTime llpyStep5CopyCE encUnary (encList encUnitaryOracleGateCode) :=
    computableInPolyTime_embedClassicalCodes (computableInPolyTime_copyRange hcP heP hW)
  have h6 := computableInPolyTime_llpyStep6UncompC
  have h8 := computableInPolyTime_llpyStep8Check
  unfold llpyVerifierGates
  exact happU.comp ((happU.comp ((happU.comp ((happU.comp ((happU.comp ((happU.comp
    ((happU.comp (h1.prod h2)).prod hHad)).prod h4)).prod h5)).prod h6)).prod hHad)).prod h8)

/-- The explicit uniform polynomial-time `QMA` verifier family for `[LLPY24]` Lemma 5.2 (Item 1)
and Theorem 5.3. -/
@[expose] noncomputable def llpyQMAVerifier : UniformUnitaryOracleVerifierFamily where
  width := llpyVerifierWidth
  witnessLength := llpyWordBits
  gates := llpyVerifierGates
  computableInPolyTime_width := computableInPolyTime_llpyVerifierWidth
  computableInPolyTime_witnessLength := computableInPolyTime_llpyWordBits
  computableInPolyTime_gates := computableInPolyTime_llpyVerifierGates
  le_width n := by
    unfold llpyVerifierWidth llpyScrPos llpyOutPos llpyCPos llpyInPos llpyMinusQ llpyDiffPos
      llpyHdrPos llpyRPos
    omega
  add_witnessLength_le n := by
    unfold llpyVerifierWidth llpyScrPos llpyOutPos llpyCPos llpyInPos llpyMinusQ llpyDiffPos
      llpyHdrPos llpyRPos
    omega
  width_pos n := by
    unfold llpyVerifierWidth llpyScrPos llpyOutPos llpyCPos llpyInPos llpyMinusQ llpyDiffPos
      llpyHdrPos llpyRPos
    omega
  wellFormed := wellFormed_llpyVerifierGates

end LLPY

end Papers.arxiv_2504_19470
