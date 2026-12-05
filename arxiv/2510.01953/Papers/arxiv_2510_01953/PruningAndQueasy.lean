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

public import Papers.arxiv_2510_01953.QuantumReduction

import CslibFrontier.Computability.Circuit.Quantum.Classical
import CslibFrontier.Computability.Circuit.Quantum.Input
import CslibFrontier.Computability.Circuit.Quantum.Output
import CslibFrontier.Computability.Circuit.Quantum.Parallel
import CslibFrontier.Computability.Complexity.Problems.Primes
import CslibFrontier.Computability.Machines.Turing.MultiTape.Combinators.IterateWhile
import CslibFrontier.Computability.Machines.Turing.MultiTape.Combinators.TidyNormalForm
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.Lists
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.BinaryNormalization
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.OPrimitives
import CslibFrontier.Computability.Machines.Turing.MultiTape.Plumbing.Tidy.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.WindowedComplexity
import CslibFrontier.Tactic.PolyTime
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# BQP Upper Bound, Extend-and-Prune Lemma, and Queasy SAT Instances (Lemma 3 & Theorem 3)

This module formalizes Section 5.1 of "Formal Framework for Quantum Advantage":
1. **Constant `Qic` for `BQP`**: `BQP_subset_Qic_const` and `BQTIME_subset_Qic_const`.
2. **Lemma 3 (`lemma:pruning`)**: `factoring_infinitely_many_high_ic`, together with
   `factoring_hard_le_one` (`FactoringHard ε → ε ≤ 1`).
3. **Theorem 3 (`thm:infqueasy`)**: `infinitely_many_queasy_sat` assuming `FactoringHard ε` and
   Shor's algorithm (`FAC ∈ BQP encFAC`), plus non-vacuity witnesses.
-/

public section

namespace Papers.arxiv_2510_01953

open Cslib Cslib.Kolmogorov Cslib.Kolmogorov.DescriptionMethod Cslib.Quantum Cslib.Complexity
open Turing.MultiTapeTM Turing.MultiTapeTM.Universal Finset

/-! ### Section 1: `BQP ⊆ Qic^{poly} ≤ O(1)` -/

private noncomputable def bqpHdr {k : ℕ} {State : Type} [Fintype State]
    (tm : Turing.MultiTapeTM k Bool State) : List Bool :=
  let eS : State ↪ ℕ := (Fintype.equivFin State).toEmbedding.trans Fin.valEmbedding
  frame (eDesc (desc eS eBit tm))

private theorem condUniversalTMRunFor_bqpHdr {k : ℕ} {State : Type} [Fintype State]
    (tm : Turing.MultiTapeTM k Bool State) (w y : List Bool) (s : ℕ) :
    condUniversalTMRunFor (bqpHdr tm ++ w) y s =
      tm.runFor (encPair encBits encBits (w, y)) s := by
  let eS : State ↪ ℕ := (Fintype.equivFin State).toEmbedding.trans Fin.valEmbedding
  have hprog : condUniversalTMProgram (bqpHdr tm ++ w) y =
      frame (eDesc (desc eS eBit tm)) ++ encPair encBits encBits (w, y) := by
    simp [condUniversalTMProgram, bqpHdr, eS]
  rw [condUniversalTMRunFor, hprog, universalTMRunFor_frame_eDesc_append]

private def det2BQP (y : List Bool) (q0 q1 : Bool) : QuantumCircuitDesc :=
  (max 2 y.length,
    (if y.getD 0 false != q0 then [(false, 0, [])] else []) ++
    (if y.getD 1 false != q1 then [(false, 1, [])] else []))

private theorem det2BQP_isClassical (y : List Bool) (q0 q1 : Bool) :
    GateCode.IsClassical (max 2 y.length) (det2BQP y q0 q1).2 := by
  have hm : 2 ≤ max 2 y.length := le_max_left 2 y.length
  intro g hg
  simp only [det2BQP, List.mem_append] at hg
  rcases hg with h | h <;> split_ifs at h with hb
  · obtain rfl := List.mem_singleton.mp h; exact ⟨rfl, by simp [GateCode.WellFormed]⟩
  · simp at h
  · obtain rfl := List.mem_singleton.mp h; exact ⟨rfl, by simp [GateCode.WellFormed]⟩
  · simp at h

private theorem det2BQP_wellFormed (y : List Bool) (q0 q1 : Bool) :
    (det2BQP y q0 q1).WellFormed (max 2 y.length) :=
  ⟨by simp [det2BQP], by simp [det2BQP], fun g hg => (det2BQP_isClassical y q0 q1 g hg).2⟩

private theorem det2BQP_qubitProb (y : List Bool) (q0 q1 : Bool) :
    (det2BQP y q0 q1).qubitProb y 0 q0 = 1 ∧ (det2BQP y q0 q1).qubitProb y 1 q1 = 1 := by
  have hlen : y.length ≤ max 2 y.length := le_max_right 2 y.length
  have hm0 : 0 < max 2 y.length := by omega
  have hm1 : 1 < max 2 y.length := by omega
  have hcls : GateCode.IsClassical (max 2 y.length) (det2BQP y q0 q1).2 :=
    det2BQP_isClassical y q0 q1
  have h01 : readBit (GateCode.classicalRun (det2BQP y q0 q1).2 (inputState (max 2 y.length) y)) 0 =
      q0 ∧ readBit (GateCode.classicalRun (det2BQP y q0 q1).2 (inputState (max 2 y.length) y)) 1 =
      q1 := by
    simp only [det2BQP, GateCode.classicalRun_append]
    set b0 := y.getD 0 false
    set b1 := y.getD 1 false
    set mid := GateCode.classicalRun (if b0 != q0 then [(false, 0, [])] else [])
      (inputState (max 2 y.length) y)
    have h0m : readBit mid 0 = q0 := by
      dsimp only [mid]; split_ifs with hb
      · simp only [GateCode.classicalRun_cons, GateCode.classicalRun_nil,
          GateCode.readBit_classicalStep, GateCode.target_mk, GateCode.controls_mk, hm0,
          List.all_nil, Bool.and_true, readBit_inputState hlen 0]
        have hxor : ∀ a b : Bool, (a != b) = true → (a ^^ true) = b := by decide
        exact hxor b0 q0 hb
      · simp only [GateCode.classicalRun_nil, readBit_inputState hlen 0]
        have heq : ∀ a b : Bool, ¬((a != b) = true) → a = b := by decide
        exact heq b0 q0 hb
    have h1m : readBit mid 1 = b1 := by
      dsimp only [mid]; split_ifs
      · simp [GateCode.readBit_classicalStep, readBit_inputState hlen 1, b1]
      · simp [readBit_inputState hlen 1, b1]
    have h0e : readBit (GateCode.classicalRun
        (if b1 != q1 then [(false, 1, [])] else []) mid) 0 = readBit mid 0 := by
      split_ifs <;> simp [GateCode.readBit_classicalStep]
    have h1e : readBit (GateCode.classicalRun
        (if b1 != q1 then [(false, 1, [])] else []) mid) 1 = q1 := by
      split_ifs with hb
      · simp only [GateCode.classicalRun_cons, GateCode.classicalRun_nil,
          GateCode.readBit_classicalStep, GateCode.target_mk, GateCode.controls_mk, hm1,
          List.all_nil, Bool.and_true, h1m]
        have hxor : ∀ a b : Bool, (a != b) = true → (a ^^ true) = b := by decide
        exact hxor b1 q1 hb
      · simp only [GateCode.classicalRun_nil, h1m]
        have heq : ∀ a b : Bool, ¬((a != b) = true) → a = b := by decide
        exact heq b1 q1 hb
    exact ⟨h0e.trans h0m, h1e⟩
  have hprob (i : ℕ) (hi : i < max 2 y.length) (b : Bool) :
      (det2BQP y q0 q1).qubitProb y i b =
        if readBit (GateCode.classicalRun (det2BQP y q0 q1).2
          (inputState (max 2 y.length) y)) i = b then 1 else 0 := by
    change measureProb (Circuit.run (Circuit.ofCodes (max 2 y.length) (det2BQP y q0 q1).2)
      (inputState (max 2 y.length) y)) (patternAt (max 2 y.length) [(i, b)]) = _
    rw [Circuit.run_ofCodes hcls (inputState (max 2 y.length) y), measureProb_ket]
    simp only [mem_patternAt, List.mem_singleton, forall_eq, hi, true_and]
  exact ⟨(hprob 0 hm0 q0).trans (by simp [h01.1]), (hprob 1 hm1 q1).trans (by simp [h01.2])⟩

private theorem computableInPolyTime_det2BQP {α : Type} {encIn : α ↪ List Bool}
    {y : α → List Bool} {q0 q1 : α → Bool}
    (hy : ComputableInPolyTime y encIn encBits)
    (hq0 : ComputableInPolyTime q0 encIn encBool)
    (hq1 : ComputableInPolyTime q1 encIn encBool) :
    ComputableInPolyTime (fun a => det2BQP (y a) (q0 a) (q1 a)) encIn encQuantumCircuit := by
  have hlen : ComputableInPolyTime (fun a => (y a).length) encIn encUnary :=
    ComputableInPolyTime.length_bits.comp hy
  have hm : ComputableInPolyTime (fun a => max 2 (y a).length) encIn encUnary := by
    have h2 : ComputableInPolyTime (fun _ : α => (2 : ℕ)) encIn encUnary := .const 2
    have hlt := ComputableInPolyTime.unary_lt.comp (h2.prod hlen)
    rw [show (fun a => max 2 (y a).length) =
        fun a => if decide (2 < (y a).length) then (y a).length else 2 from funext fun a => by
      by_cases h : 2 < (y a).length <;> simp only [decide_eq_true_eq, h, ↓reduceIte]
      · exact max_eq_right h.le
      · exact max_eq_left (Nat.le_of_not_lt h)]
    exact ComputableInPolyTime.ite' hlt hlen h2
  have hb0 : ComputableInPolyTime (fun a => (y a).getD 0 false != q0 a) encIn encBool :=
    ComputableInPolyTime.bne (ComputableInPolyTime.bitsGetDWithInput hy (.const 0) false) hq0
  have hb1 : ComputableInPolyTime (fun a => (y a).getD 1 false != q1 a) encIn encBool :=
    ComputableInPolyTime.bne (ComputableInPolyTime.bitsGetDWithInput hy (.const 1) false) hq1
  have hg0 : ComputableInPolyTime
      (fun a => if (y a).getD 0 false != q0 a then [(false, 0, ([] : List ℕ))] else [])
      encIn (encList encGateCode) :=
    ComputableInPolyTime.ite' hb0 (.const [(false, 0, [])]) (.const [])
  have hg1 : ComputableInPolyTime
      (fun a => if (y a).getD 1 false != q1 a then [(false, 1, ([] : List ℕ))] else [])
      encIn (encList encGateCode) :=
    ComputableInPolyTime.ite' hb1 (.const [(false, 1, [])]) (.const [])
  exact hm.prod ((ComputableInPolyTime.listAppend encGateCode).comp (hg0.prod hg1))

private def copyPrepBQP (y : List Bool) : List GateCode :=
  GateCode.flipCodes ((List.range (y.length + 2)).filter fun q =>
    y.getD q false != if q < 2 then false else y.getD (q - 2) false)

private def wrapBQP (y : List Bool) (wF : ℕ) (gsF : List GateCode) : QuantumCircuitDesc :=
  (wF + 2, copyPrepBQP y ++ gsF.map (GateCode.shift 2) ++ [(false, 0, []), (false, 1, [2])])

private theorem copyPrepBQP_isClassical {wF : ℕ} (y : List Bool) (hy : y.length ≤ wF) :
    GateCode.IsClassical (wF + 2) (copyPrepBQP y) := by
  intro g hg
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hg
  have hqr : q < y.length + 2 := List.mem_range.mp (List.mem_filter.mp hq).1
  exact ⟨rfl, by simp [GateCode.WellFormed]; omega⟩

private theorem classicalRun_copyPrepBQP {wF : ℕ} (y : List Bool) (hy : y.length ≤ wF) :
    GateCode.classicalRun (copyPrepBQP y) (inputState (wF + 2) y) =
      glue (blockEmb 2 (by omega : 2 + wF ≤ wF + 2)) (inputState wF y) (fun _ => false) := by
  let S := (List.range (y.length + 2)).filter fun q =>
    y.getD q false != if q < 2 then false else y.getD (q - 2) false
  have hS_nd : S.Nodup := List.nodup_range.sublist List.filter_sublist
  have hS_lt : ∀ q ∈ S, q < wF + 2 := fun q hq => by
    have := List.mem_range.mp (List.mem_filter.mp hq).1; omega
  refine funext_readBit fun q => ?_
  by_cases hqm : q < wF + 2
  · rw [copyPrepBQP, GateCode.readBit_classicalRun_flipCodes hS_nd hS_lt,
      readBit_inputState (by omega) q, readBit_of_lt _ hqm, glue_blockEmb_apply]
    by_cases hq2 : q < 2
    · have hmem : decide (q ∈ S) = (y.getD q false != false) := by
        simp only [S, List.mem_filter, List.mem_range, show q < y.length + 2 by omega, true_and,
          hq2, ite_true]
        cases y.getD q false <;> rfl
      have hnb : ¬(2 ≤ (⟨q, hqm⟩ : Fin (wF + 2)).val ∧
          ((⟨q, hqm⟩ : Fin (wF + 2)) : ℕ) < 2 + wF) := by dsimp; omega
      rw [hmem, dite_eq_right hnb]
      cases y.getD q false <;> rfl
    · have hb : 2 ≤ (⟨q, hqm⟩ : Fin (wF + 2)).val ∧
          ((⟨q, hqm⟩ : Fin (wF + 2)) : ℕ) < 2 + wF := by dsimp; omega
      rw [dite_eq_left hb]
      by_cases hyl : q < y.length + 2
      · have hmem : decide (q ∈ S) = (y.getD q false != y.getD (q - 2) false) := by
          simp only [S, List.mem_filter, List.mem_range, hyl, true_and, hq2, ite_false]
          cases y.getD q false <;> cases y.getD (q - 2) false <;> rfl
        rw [hmem, inputState]
        cases y.getD q false <;> cases y.getD (q - 2) false <;> rfl
      · have hns : q ∉ S := fun h => hyl (List.mem_range.mp (List.mem_filter.mp h).1)
        have hyq : y.getD q false = false := List.getD_eq_default y false (by omega)
        have hyq2 : y.getD (q - 2) false = false := List.getD_eq_default y false (by omega)
        rw [decide_eq_false hns, inputState, hyq, hyq2]
        rfl
  · rw [readBit_of_le _ (not_lt.mp hqm), readBit_of_le _ (not_lt.mp hqm)]

private theorem wrapBQP_wellFormed {y : List Bool} {wF : ℕ} {gsF : List GateCode}
    (hy : y.length ≤ wF) (hpos : 0 < wF) (hgs : ∀ g ∈ gsF, g.WellFormed wF) :
    (wrapBQP y wF gsF).WellFormed (max 2 y.length) := by
  refine ⟨by simp [wrapBQP], by simp [wrapBQP]; omega, fun g hg => ?_⟩
  simp only [wrapBQP, List.mem_append, List.mem_cons] at hg
  rcases hg with (hg | hg) | (rfl | rfl | hg)
  · exact (copyPrepBQP_isClassical y hy g hg).2
  · obtain ⟨g₀, hg₀, rfl⟩ := List.mem_map.mp hg
    exact GateCode.WellFormed.shift (by simp [wrapBQP]; omega) (hgs g₀ hg₀)
  · simp [wrapBQP, GateCode.WellFormed]
  · simp [wrapBQP, GateCode.WellFormed]; omega
  · simp at hg

private theorem wrapBQP_qubitProbs {y : List Bool} {wF : ℕ} {gsF : List GateCode}
    (hy : y.length ≤ wF) (hpos : 0 < wF) (hgs : ∀ g ∈ gsF, g.WellFormed wF) :
    (wrapBQP y wF gsF).qubitProb y 0 true = 1 ∧
      (wrapBQP y wF gsF).qubitProb y 1 true = Quantum.acceptProb wF gsF y ∧
      (wrapBQP y wF gsF).qubitProb y 1 false = 1 - Quantum.acceptProb wF gsF y := by
  let m := wF + 2
  have hm_pos : 0 < m := by omega
  let e : Fin wF ↪ Fin m := blockEmb 2 (by omega : 2 + wF ≤ m)
  let ψ : Qubits wF := Circuit.run (Circuit.ofCodes wF gsF) (inputState wF y)
  let post : List GateCode := [(false, 0, []), (false, 1, [2])]
  have hpost_cls : GateCode.IsClassical m post := by
    intro g hg; simp only [post, List.mem_cons] at hg
    rcases hg with rfl | rfl | hg
    · exact ⟨rfl, by simp [GateCode.WellFormed, hm_pos]⟩
    · exact ⟨rfl, by simp [GateCode.WellFormed]; omega⟩
    · simp at hg
  have hstate : Circuit.run (Circuit.ofCodes m (wrapBQP y wF gsF).2) (inputState m y) =
      Circuit.eval (Circuit.ofCodes m post) (embedState e (fun _ => false) ψ) := by
    have hsplit : (wrapBQP y wF gsF).2 =
        (copyPrepBQP y ++ gsF.map (GateCode.shift 2)) ++ post := by
      simp [wrapBQP, post, List.append_assoc]
    rw [hsplit, Circuit.run, Circuit.ofCodes_append, Circuit.eval_append]
    congr 1
    rw [Circuit.ofCodes_append, Circuit.eval_append,
      Circuit.eval_ofCodes_ket (copyPrepBQP_isClassical y hy), classicalRun_copyPrepBQP y hy,
      ← embedState_ket, Circuit.ofCodes_map_shift (by omega : 2 + wF ≤ m) hgs,
      Circuit.eval_mapWires_embedState]
    rfl
  have hrun_post (r : Fin wF → Bool) :
      readBit (GateCode.classicalRun post (glue e r (fun _ => false))) 0 = true ∧
      readBit (GateCode.classicalRun post (glue e r (fun _ => false))) 1 = readBit r 0 := by
    let s0 := glue e r (fun _ => false)
    have hs0_0 : readBit s0 0 = false := by
      dsimp only [s0]; rw [readBit_of_lt _ (by omega : 0 < m), glue_blockEmb_apply]; rfl
    have hs0_1 : readBit s0 1 = false := by
      dsimp only [s0]; rw [readBit_of_lt _ (by omega : 1 < m), glue_blockEmb_apply]; rfl
    have hs0_2 : readBit s0 2 = readBit r 0 := by
      dsimp only [s0]
      rw [readBit_of_lt _ (by omega : 2 < m), glue_blockEmb_apply, dite_eq_left (by dsimp; omega)]
      simp only [Nat.sub_self, readBit_of_lt _ hpos]
    let s1 := GateCode.classicalStep (false, 0, []) s0
    have hs1_0 : readBit s1 0 = true := by
      simp [s1, GateCode.readBit_classicalStep, hs0_0, show 0 < m by omega]
    have hs1_1 : readBit s1 1 = false := by simp [s1, GateCode.readBit_classicalStep, hs0_1]
    have hs1_2 : readBit s1 2 = readBit r 0 := by simp [s1, GateCode.readBit_classicalStep, hs0_2]
    have hpeq : GateCode.classicalRun post s0 = GateCode.classicalStep (false, 1, [2]) s1 := by
      simp [post, s1]
    rw [hpeq]
    exact ⟨by simp [GateCode.readBit_classicalStep, hs1_0],
      by simp [GateCode.readBit_classicalStep, hs1_1, hs1_2, show 1 < m by omega]⟩
  have hprob_post (i : ℕ) (c : Bool) (rcond : (Fin wF → Bool) → Bool)
      (hcond : ∀ r, (GateCode.classicalRun post (glue e r (fun _ => false)) ∈
        patternAt m [(i, c)]) ↔ rcond r = true) :
      (wrapBQP y wF gsF).qubitProb y i c =
        ∑ r : Fin wF → Bool, if rcond r = true then ‖ψ.ofLp r‖ ^ 2 else 0 := by
    rw [QuantumCircuitDesc.qubitProb_eq]; unfold patternProb
    change measureProb (Circuit.run (Circuit.ofCodes m (wrapBQP y wF gsF).2) (inputState m y))
        (patternAt m [(i, c)]) = _
    rw [hstate, Circuit.measureProb_eval_ofCodes hpost_cls]
    simp only [embedState_apply]
    have hsum : (∑ z : Fin m → Bool,
        if GateCode.classicalRun post z ∈ patternAt m [(i, c)] then
          ‖if AgreeOff e z fun _ => false then ψ.ofLp (z ∘ e) else 0‖ ^ 2 else 0) =
        ∑ z : Fin m → Bool, if AgreeOff e z fun _ => false then
          (if GateCode.classicalRun post z ∈ patternAt m [(i, c)] then
            ‖ψ.ofLp (z ∘ e)‖ ^ 2 else 0) else 0 := by
      refine Finset.sum_congr rfl fun z _ => ?_; split_ifs <;> simp
    rw [hsum, sum_agreeOff]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [glue_comp]
    exact if_congr (hcond r) rfl rfl
  have hp0t : (wrapBQP y wF gsF).qubitProb y 0 true = 1 := by
    rw [hprob_post 0 true (fun _ => true) (fun r => by
      simp [mem_patternAt, show 0 < m by omega, (hrun_post r).1])]
    simp only [↓reduceIte]
    have hnorm := congrArg (· ^ 2) (Circuit.norm_run (Circuit.ofCodes wF gsF) (inputState wF y))
    rw [EuclideanSpace.norm_sq_eq] at hnorm
    simpa [ψ] using hnorm
  have hp1t : (wrapBQP y wF gsF).qubitProb y 1 true = Quantum.acceptProb wF gsF y := by
    rw [hprob_post 1 true (fun r => readBit r 0) (fun r => by
      simp [mem_patternAt, show 1 < m by omega, (hrun_post r).2])]
    unfold Quantum.acceptProb measureProb
    rw [← Finset.filter_mem_eq_of_subset (Finset.subset_univ (accepting wF)), Finset.sum_filter]
    refine Finset.sum_congr rfl fun r _ => ?_
    dsimp only [ψ]
    simp [accepting, mem_onesAt_iff, hpos]
  have hpart := (wrapBQP y wF gsF).qubitProb_true_add_false y (i := 1) (by simp [wrapBQP])
  exact ⟨hp0t, hp1t, by linarith⟩

private theorem computableInPolyTime_wrapBQP {α : Type} {encIn : α ↪ List Bool}
    {y : α → List Bool} {wF : α → ℕ} {gsF : α → List GateCode}
    (hy : ComputableInPolyTime y encIn encBits)
    (hwF : ComputableInPolyTime wF encIn encUnary)
    (hgsF : ComputableInPolyTime gsF encIn (encList encGateCode)) :
    ComputableInPolyTime (fun a => wrapBQP (y a) (wF a) (gsF a)) encIn encQuantumCircuit := by
  have hm : ComputableInPolyTime (fun a => wF a + 2) encIn encUnary := by fun_prop
  have hylen : ComputableInPolyTime (fun a => (y a).length) encIn encUnary :=
    ComputableInPolyTime.length_bits.comp hy
  have hyl2 : ComputableInPolyTime (fun a => (y a).length + 2) encIn encUnary := by fun_prop
  have hrange := ComputableInPolyTime.range.comp hyl2
  have hpred : ComputableInPolyTime (fun p : α × ℕ =>
      (y p.1).getD p.2 false != if p.2 < 2 then false else (y p.1).getD (p.2 - 2) false)
      (encPair encIn encUnary) encBool := by
    have hp1 := ComputableInPolyTime.fst encIn encUnary
    have hp2 := ComputableInPolyTime.snd encIn encUnary
    have hyp1 : ComputableInPolyTime (fun p : α × ℕ => y p.1) (encPair encIn encUnary) encBits :=
      hy.comp hp1
    have hd1 : ComputableInPolyTime (fun p : α × ℕ => (y p.1).getD p.2 false)
        (encPair encIn encUnary) encBool :=
      ComputableInPolyTime.bitsGetDWithInput hyp1 hp2 false
    have hq2 : ComputableInPolyTime (fun p : α × ℕ => decide (p.2 < 2))
        (encPair encIn encUnary) encBool :=
      ComputableInPolyTime.unary_lt.comp (hp2.prod (.const 2))
    have hsub : ComputableInPolyTime (fun p : α × ℕ => (y p.1).getD (p.2 - 2) false)
        (encPair encIn encUnary) encBool := by
      have hp2m : ComputableInPolyTime (fun p : α × ℕ => p.2 - 2)
          (encPair encIn encUnary) encUnary := by fun_prop
      exact ComputableInPolyTime.bitsGetDWithInput hyp1 hp2m false
    have hite : ComputableInPolyTime
        (fun p : α × ℕ => if p.2 < 2 then false else (y p.1).getD (p.2 - 2) false)
        (encPair encIn encUnary) encBool := by
      rw [show (fun p : α × ℕ => if p.2 < 2 then false else (y p.1).getD (p.2 - 2) false) =
          fun p => if decide (p.2 < 2) then false else (y p.1).getD (p.2 - 2) false from
        funext fun p => by by_cases h : p.2 < 2 <;> simp [h]]
      exact ComputableInPolyTime.ite' hq2 (.const false) hsub
    exact ComputableInPolyTime.bne hd1 hite
  have hfl : ComputableInPolyTime
      (fun a => GateCode.flipCodes ((List.range ((y a).length + 2)).filter fun q =>
        (y a).getD q false != if q < 2 then false else (y a).getD (q - 2) false))
      encIn (encList encGateCode) := by
    have hfil := ComputableInPolyTime.filterWithInput hrange
      (test := fun a q => (y a).getD q false != if q < 2 then false else (y a).getD (q - 2) false)
      hpred
    have hf : ComputableInPolyTime (fun p : α × ℕ => ((false, p.2, ([] : List ℕ)) : GateCode))
        (encPair encIn encUnary) encGateCode :=
      (ComputableInPolyTime.const (encIn := encPair encIn encUnary) false).prod
        ((ComputableInPolyTime.snd encIn encUnary).prod (.const ([] : List ℕ)))
    have hgf := ComputableInPolyTime.mapWithInput (f := fun _ q => (false, q, ([] : List ℕ)))
      hfil hf
    simpa only [GateCode.flipCodes, Function.comp_def] using hgf
  have hsh : ComputableInPolyTime (fun a => (gsF a).map (GateCode.shift 2))
      encIn (encList encGateCode) := by
    refine ComputableInPolyTime.mapWithInput hgsF ?_
    have hg := ComputableInPolyTime.snd encIn encGateCode
    have hg1 := (ComputableInPolyTime.fst encBool (encPair encUnary (encList encUnary))).comp hg
    have hg2 := (ComputableInPolyTime.snd encBool (encPair encUnary (encList encUnary))).comp hg
    have hg21 : ComputableInPolyTime (fun p : α × GateCode => p.2.2.1 + 2)
        (encPair encIn encGateCode) encUnary := by
      have h0 := (ComputableInPolyTime.fst encUnary (encList encUnary)).comp hg2
      fun_prop
    have hg22 : ComputableInPolyTime (fun p : α × GateCode => p.2.2.2.map (· + 2))
        (encPair encIn encGateCode) (encList encUnary) := by
      have h0 := (ComputableInPolyTime.snd encUnary (encList encUnary)).comp hg2
      refine ComputableInPolyTime.mapWithInput h0 ?_
      have hc := ComputableInPolyTime.snd (encPair encIn encGateCode) encUnary
      fun_prop
    exact hg1.prod (hg21.prod hg22)
  have h1 := (ComputableInPolyTime.listAppend encGateCode).comp (hfl.prod hsh)
  have h2 := (ComputableInPolyTime.listAppend encGateCode).comp
    (h1.prod (.const [(false, 0, []), (false, 1, [2])]))
  exact hm.prod h2

/-- **BQP implies constant quantum instance complexity** at polynomial time: for any
`A ∈ BQP encA` with total polynomial-time exact decoder `decA`, there exist constants `c C D`
such that `QicTimeBounded (encA '' A) (fun n => C * (n + 1) ^ D) x ≤ c` for all `x`. -/
theorem BQP_subset_Qic_const {α : Type} {encA : α ↪ List Bool} (decA : Decoder encA)
    {A : Set α} (hA : A ∈ BQP encA) :
    ∃ c C D : ℕ, ∀ x : List Bool,
      QicTimeBounded (encA '' A) (fun n => C * (n + 1) ^ D) x ≤ c := by
  obtain ⟨F, hF⟩ := hA
  have hdecA := computableInPolyTime_decodeOpt decA
  let outFn : List Bool × List Bool → List Bool := fun wy =>
    let y := wy.2
    match decodeOpt decA y with
    | none => encQuantumCircuit (det2BQP y true false)
    | some _ => encQuantumCircuit (wrapBQP y (F.width y.length) (F.gates y.length))
  have hout_poly : ComputableInPolyTime outFn (encPair encBits encBits) encBits := by
    let encPY := encPair encBits encBits
    have hy : ComputableInPolyTime (fun wy : List Bool × List Bool => wy.2) encPY encBits :=
      ComputableInPolyTime.snd encBits encBits
    have hencQC : ComputableInPolyTime
        (fun U : QuantumCircuitDesc => (encQuantumCircuit U : List Bool))
        encQuantumCircuit encBits :=
      ComputableInPolyTime.of_eq (f := fun U : QuantumCircuitDesc => encQuantumCircuit U)
        fun _ => rfl
    have hnone := hencQC.comp (computableInPolyTime_det2BQP hy (.const true) (.const false))
    have hy1 := hy.comp (ComputableInPolyTime.fst encPY encA)
    have hyl := ComputableInPolyTime.length_bits.comp hy1
    have hsome := hencQC.comp (computableInPolyTime_wrapBQP hy1
      (F.computableInPolyTime_width.comp hyl) (F.computableInPolyTime_gates.comp hyl))
    have hfn : (fun wy => Option.elim (decodeOpt decA wy.2)
        (encQuantumCircuit (det2BQP wy.2 true false))
        fun _ => encQuantumCircuit (wrapBQP wy.2 (F.width wy.2.length) (F.gates wy.2.length))) =
        outFn := by
      funext wy; dsimp only [outFn]; cases decodeOpt decA wy.2 <;> rfl
    rw [← hfn]
    exact ComputableInPolyTime.optionElimWithInput (hdecA.comp hy) hnone hsome
  obtain ⟨t_out, s_out, ht_out, -, k_tm, State, _, tm, htm⟩ := hout_poly
  obtain ⟨ct, dt, hct⟩ := Cslib.polynomiallyBounded_iff_le.mp ht_out
  let _instF : Fintype State := Fintype.ofFinite State
  let P := bqpHdr tm
  let C := ct * 3 ^ dt + 1
  let D := dt
  refine ⟨P.length, C, D, fun x => ?_⟩
  have hgen_y (y : List Bool) (U : QuantumCircuitDesc)
      (hU : outFn ([], y) = encQuantumCircuit U) (hwf : U.WellFormed (max 2 y.length)) :
      GeneratesCircuitWithinFor P y (C * (y.length + 1) ^ D) U (max 2 y.length) := by
    have hc := htm ([], y)
    have hlen : (encPair encBits encBits ([], y)).length + 1 ≤ 3 * (y.length + 1) := by
      simp [encPair_apply]
    have htle : t_out (encPair encBits encBits ([], y)).length ≤ C * (y.length + 1) ^ D := by
      have h1 := (hct _).trans (Nat.mul_le_mul_left ct (Nat.pow_le_pow_left hlen dt))
      rw [Nat.mul_pow, ← Nat.mul_assoc] at h1
      exact h1.trans (Nat.mul_le_mul_right _ (Nat.le_succ _))
    have hc' : tm.ComputesInTimeAndSpace (encPair encBits encBits ([], y))
        (encBits (encQuantumCircuit U)) (C * (y.length + 1) ^ D)
        (s_out (encPair encBits encBits ([], y)).length) := by
      rw [← hU]; exact ⟨hc.1, hc.2.1.mono htle, hc.2.2⟩
    have hmem : encQuantumCircuit U ∈ condUniversalTMRunFor P y (C * (y.length + 1) ^ D) := by
      have hP : P = bqpHdr tm ++ [] := by simp [P]
      rw [hP, condUniversalTMRunFor_bqpHdr]
      simpa [encBits_apply] using
        (Turing.MultiTapeTM.mem_runFor_iff tm).mpr (hc'.runFrom_of_le le_rfl)
    exact ⟨encQuantumCircuit U, hmem, decodeQuantumCircuit?_enc _, hwf⟩
  have hcons : QuantumLConsistent (encA '' A) (fun n => C * (n + 1) ^ D) (1 / 8) P := by
    intro y
    cases hopt : decodeOpt decA y with
    | none =>
      refine ⟨det2BQP y true false, hgen_y y _ (by simp [outFn, hopt]) (det2BQP_wellFormed _ _ _),
        ?_, ?_⟩
      · obtain ⟨hp0, _⟩ := det2BQP_qubitProb y true false
        exact Or.inl (by linarith)
      · intro _
        obtain ⟨_, hp1⟩ := det2BQP_qubitProb y true false
        have hny : y ∉ encA '' A := by
          rintro ⟨a, _, rfl⟩
          have hs := (decodeOpt_eq_some_iff decA (w := encA a) (a := a)).mpr rfl
          rw [hopt] at hs; cases hs
        simp [charBit_of_not_mem hny, hp1]; norm_num
    | some a =>
      have hya : encA a = y := (decodeOpt_eq_some_iff decA).mp hopt
      let wF := F.width y.length
      let gsF := F.gates y.length
      have hyw : y.length ≤ wF := F.le_width y.length
      have hpos : 0 < wF := F.width_pos y.length
      have hgs : ∀ g ∈ gsF, g.WellFormed wF := F.wellFormed y.length
      refine ⟨wrapBQP y wF gsF,
        hgen_y y _ (by simp [outFn, hopt, wF, gsF]) (wrapBQP_wellFormed hyw hpos hgs), ?_, ?_⟩
      · obtain ⟨hp0, _⟩ := wrapBQP_qubitProbs hyw hpos hgs
        exact Or.inl (by linarith)
      · intro _
        obtain ⟨_, hp1t, hp1f⟩ := wrapBQP_qubitProbs hyw hpos hgs
        by_cases haA : a ∈ A
        · have hyA : y ∈ encA '' A := ⟨a, haA, hya⟩
          have hacc : 2 / 3 ≤ F.acceptProb y := hya ▸ (hF a).1 haA
          have hacc' : 2 / 3 ≤ Quantum.acceptProb wF gsF y := hacc
          simp [charBit_of_mem hyA]
          linarith
        · have hny : y ∉ encA '' A := by
            rintro ⟨a', ha', heq⟩
            exact haA (encA.injective (heq.trans hya.symm) ▸ ha')
          have hacc : F.acceptProb y ≤ 1 / 3 := hya ▸ (hF a).2 haA
          have hacc' : Quantum.acceptProb wF gsF y ≤ 1 / 3 := hacc
          simp [charBit_of_not_mem hny]
          linarith
  have hdec : QuantumDecides (fun n => C * (n + 1) ^ D) (1 / 8) P x := by
    cases hopt : decodeOpt decA x with
    | none =>
      refine ⟨det2BQP x true false, hgen_y x _ (by simp [outFn, hopt]) (det2BQP_wellFormed _ _ _),
        ?_⟩
      obtain ⟨hp0, _⟩ := det2BQP_qubitProb x true false; linarith
    | some a =>
      let wF := F.width x.length
      let gsF := F.gates x.length
      refine ⟨wrapBQP x wF gsF,
        hgen_y x _ (by simp [outFn, hopt, wF, gsF])
          (wrapBQP_wellFormed (F.le_width _) (F.width_pos _) (F.wellFormed _)), ?_⟩
      obtain ⟨hp0, _⟩ := wrapBQP_qubitProbs (F.le_width x.length) (F.width_pos _) (F.wellFormed _)
      linarith
  exact QicTimeBounded_le_natCast_iff.mpr ⟨P, 1 / 8, le_rfl, by norm_num, hcons, hdec⟩

/-- `BQTIME` specialization of `BQP_subset_Qic_const` via `BQTIME_subset_BQP`. -/
theorem BQTIME_subset_Qic_const {α : Type} {encA : α ↪ List Bool} (decA : Decoder encA)
    {A : Set α} {t : ℕ → ℕ} (hA : A ∈ BQTIME encA t) :
    ∃ c C D : ℕ, ∀ x : List Bool,
      QicTimeBounded (encA '' A) (fun n => C * (n + 1) ^ D) x ≤ c :=
  BQP_subset_Qic_const decA (BQTIME_subset_BQP t hA)

/-! ### Section 2: Integer Root Bounds, Asymptotics, Bit Enumerators, and `ε ≤ 1` -/

/-- Exact integer floor of `m ^ (a / b)` for `1 ≤ b`. -/
@[expose] def natRootFloor (a b m : ℕ) : ℕ :=
  (List.range (m + 1)).foldl (fun acc i => if decide (i ^ b ≤ m ^ a) then i else acc) 0

theorem natRootFloor_le (a b m : ℕ) : natRootFloor a b m ≤ m := by
  have hgen : ∀ (l : List ℕ) (acc : ℕ), acc ≤ m → (∀ i ∈ l, i ≤ m) →
      l.foldl (fun acc i => if decide (i ^ b ≤ m ^ a) then i else acc) acc ≤ m := by
    intro l acc ha hl
    induction l generalizing acc with
    | nil => exact ha
    | cons hd tl ih =>
      refine ih _ ?_ fun i hi => hl i (List.mem_cons_of_mem hd hi)
      dsimp only
      split_ifs
      · exact hl hd List.mem_cons_self
      · exact ha
  exact hgen _ 0 (Nat.zero_le m) fun i hi => by
    have := List.mem_range.mp hi; omega

theorem natRootFloor_pow_le {a b : ℕ} (hb : 1 ≤ b) (m : ℕ) :
    (natRootFloor a b m) ^ b ≤ m ^ a := by
  have hgen : ∀ (l : List ℕ) (acc : ℕ), acc ^ b ≤ m ^ a →
      (l.foldl (fun acc i => if decide (i ^ b ≤ m ^ a) then i else acc) acc) ^ b ≤ m ^ a := by
    intro l acc ha
    induction l generalizing acc with
    | nil => exact ha
    | cons hd tl ih =>
      refine ih _ ?_
      dsimp only
      split_ifs with h
      · exact decide_eq_true_eq.mp h
      · exact ha
  exact hgen _ 0 (by rw [Nat.zero_pow hb]; exact Nat.zero_le _)

theorem lt_succ_natRootFloor_pow {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hab : a ≤ b) (m : ℕ) :
    m ^ a < (natRootFloor a b m + 1) ^ b := by
  have hgen : ∀ (k : ℕ),
      ∃ acc, acc = (List.range (k + 1)).foldl
        (fun acc i => if decide (i ^ b ≤ m ^ a) then i else acc) 0 ∧
        (acc ^ b ≤ m ^ a) ∧
        (∀ j ≤ k, j ^ b ≤ m ^ a → j ≤ acc) := by
    intro k
    induction k with
    | zero =>
      refine ⟨0, ?_, by rw [Nat.zero_pow hb]; exact Nat.zero_le _, fun j hj _ => by omega⟩
      simp [List.range_succ, Nat.zero_pow hb]
    | succ k ih =>
      obtain ⟨acc, hacc_eq, hacc_le, hmax⟩ := ih
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      rw [← hacc_eq]
      by_cases hk : (k + 1) ^ b ≤ m ^ a
      · refine ⟨k + 1, (ite_eq_left (decide_eq_true hk)).symm, hk, fun j hj _ => hj⟩
      · refine ⟨acc, (ite_eq_right (fun h => hk (decide_eq_true_eq.mp h))).symm, hacc_le,
          fun j hj hjle => ?_⟩
        rcases eq_or_lt_of_le hj with rfl | hjlt
        · exact absurd hjle hk
        · exact hmax j (Nat.lt_succ_iff.mp hjlt) hjle
  obtain ⟨r, hr, _, hmax⟩ := hgen m
  change r = natRootFloor a b m at hr
  subst hr
  by_cases hm0 : m = 0
  · subst hm0; rw [Nat.zero_pow ha]; exact Nat.pow_pos (Nat.succ_pos _)
  · have hm1 : 1 ≤ m := Nat.pos_of_ne_zero hm0
    have hmb : m ^ a < (m + 1) ^ b :=
      (Nat.pow_le_pow_right hm1 hab).trans_lt (Nat.pow_lt_pow_left (Nat.lt_succ_self m) (by omega))
    by_contra hnot
    have hle : (natRootFloor a b m + 1) ^ b ≤ m ^ a := Nat.le_of_not_lt hnot
    have hlt_m : natRootFloor a b m + 1 ≤ m := by
      have : (natRootFloor a b m + 1) ^ b < (m + 1) ^ b := hle.trans_lt hmb
      exact Nat.lt_succ_iff.mp ((Nat.pow_lt_pow_iff_left (a := natRootFloor a b m + 1)
        (b := m + 1) (by omega : b ≠ 0)).mp this)
    have hle2 := hmax (natRootFloor a b m + 1) hlt_m hle
    omega

theorem natRootFloor_mono {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hab : a ≤ b) :
    Monotone (natRootFloor a b) := by
  intro m₁ m₂ hm
  by_contra hlt
  have h1 : natRootFloor a b m₂ + 1 ≤ natRootFloor a b m₁ := Nat.lt_of_not_ge hlt
  have hp1 : (natRootFloor a b m₂ + 1) ^ b ≤ (natRootFloor a b m₁) ^ b :=
    Nat.pow_le_pow_left h1 b
  have hp2 : (natRootFloor a b m₁) ^ b ≤ m₁ ^ a := natRootFloor_pow_le hb m₁
  have hp3 : m₁ ^ a ≤ m₂ ^ a := Nat.pow_le_pow_left hm a
  have hp4 : m₂ ^ a < (natRootFloor a b m₂ + 1) ^ b := lt_succ_natRootFloor_pow ha hb hab m₂
  omega

theorem natRootFloor_le_rpow {a b : ℕ} (hb : 1 ≤ b) (m : ℕ) :
    (natRootFloor a b m : ℝ) ≤ (m : ℝ) ^ ((a : ℝ) / b) := by
  have hb0 : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hpow : ((natRootFloor a b m : ℝ)) ^ b ≤ ((m : ℝ) ^ ((a : ℝ) / b)) ^ b := by
    rw [← Real.rpow_natCast ((m : ℝ) ^ _), ← Real.rpow_mul (Nat.cast_nonneg m),
      div_mul_cancel₀ _ hb0, Real.rpow_natCast]
    exact_mod_cast natRootFloor_pow_le hb m
  exact le_of_pow_le_pow_left₀ (by omega) (Real.rpow_nonneg (Nat.cast_nonneg m) _) hpow

theorem rpow_lt_succ_natRootFloor {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hab : a ≤ b) (m : ℕ) :
    (m : ℝ) ^ ((a : ℝ) / b) < natRootFloor a b m + 1 := by
  have hb0 : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hpow : ((m : ℝ) ^ ((a : ℝ) / b)) ^ b < ((natRootFloor a b m + 1 : ℝ)) ^ b := by
    rw [← Real.rpow_natCast ((m : ℝ) ^ _), ← Real.rpow_mul (Nat.cast_nonneg m),
      div_mul_cancel₀ _ hb0, Real.rpow_natCast]
    exact_mod_cast lt_succ_natRootFloor_pow ha hb hab m
  exact lt_of_pow_lt_pow_left₀ b (by positivity) hpow

theorem computableInPolyTime_natRootFloor (a b : ℕ) :
    ComputableInPolyTime (natRootFloor a b) encUnary encUnary := by
  have hq := ComputableInPolyTime.fst (encPair encUnary encUnary) encUnary
  have hm_u : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => p.1.1)
      (encPair (encPair encUnary encUnary) encUnary) encUnary :=
    (ComputableInPolyTime.fst encUnary encUnary).comp hq
  have hacc_u : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => p.1.2)
      (encPair (encPair encUnary encUnary) encUnary) encUnary :=
    (ComputableInPolyTime.snd encUnary encUnary).comp hq
  have hi_u : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => p.2)
      (encPair (encPair encUnary encUnary) encUnary) encUnary :=
    ComputableInPolyTime.snd (encPair encUnary encUnary) encUnary
  have hm_b : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => p.1.1)
      (encPair (encPair encUnary encUnary) encUnary) encNat :=
    ComputableInPolyTime.unary_to_binary.comp hm_u
  have hi_b : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => p.2)
      (encPair (encPair encUnary encUnary) encUnary) encNat :=
    ComputableInPolyTime.unary_to_binary.comp hi_u
  have htest := ComputableInPolyTime.binary_le'
    (ComputableInPolyTime.binary_pow' hi_b (.const b))
    (ComputableInPolyTime.binary_pow' hm_b (.const a))
  have hstep := ComputableInPolyTime.ite' htest hi_u hacc_u
  refine ComputableInPolyTime.foldlWith_of_bounded_growth (encA := encUnary)
    (encL := encList encUnary) (encB := encUnary)
    (par := fun m : ℕ => m) (list := fun m => List.range (m + 1))
    (step := fun m acc i => if decide (i ^ b ≤ m ^ a) then i else acc)
    .id' (ComputableInPolyTime.range.comp (by fun_prop)) (.const 0) hstep
    (growth := fun m => (encUnary m).length) .self fun m acc i hi => ?_
  have him : i ≤ m := by have := List.mem_range.mp hi; omega
  simp only [encUnary_apply, List.length_replicate]
  split_ifs
  · omega
  · omega

theorem nat_succ_le_two_pow : ∀ m : ℕ, m + 1 ≤ 2 ^ m
  | 0 => by decide
  | m + 1 => by have := nat_succ_le_two_pow m; rw [Nat.pow_succ]; omega

theorem nat_pow_eventually_le_two_pow (k : ℕ) : ∃ U : ℕ, ∀ u ≥ U, u ^ k ≤ 2 ^ u := by
  refine ⟨(k + 2) * (k + 2) * (k + 1), fun u hu => ?_⟩
  let m := u / (k + 2)
  have hm_ge : (k + 2) * (k + 1) ≤ m :=
    (Nat.le_div_iff_mul_le (by omega)).mpr (by nlinarith : (k + 2) * (k + 1) * (k + 2) ≤ u)
  have hu_lt : u < (k + 2) * (m + 1) := by
    have := Nat.lt_mul_div_succ u (by omega : 0 < k + 2)
    omega
  have hu_le : u ≤ (k + 2) * 2 ^ m :=
    hu_lt.le.trans (Nat.mul_le_mul_left _ (nat_succ_le_two_pow m))
  have hpow1 : u ^ k ≤ (k + 2) ^ k * 2 ^ (m * k) := by
    calc u ^ k ≤ ((k + 2) * 2 ^ m) ^ k := Nat.pow_le_pow_left hu_le k
      _ = (k + 2) ^ k * (2 ^ m) ^ k := Nat.mul_pow _ _ k
      _ = (k + 2) ^ k * 2 ^ (m * k) := by rw [← Nat.pow_mul]
  have hpow2 : (k + 2) ^ k ≤ 2 ^ ((k + 2) * k) := by
    calc (k + 2) ^ k ≤ (2 ^ (k + 2)) ^ k := Nat.pow_le_pow_left (Nat.lt_two_pow_self.le) k
      _ = 2 ^ ((k + 2) * k) := by rw [← Nat.pow_mul]
  have hexp : (k + 2) * k + m * k ≤ u := by
    have h1 : (k + 2) * k ≤ 2 * m := by nlinarith
    have h2 : (k + 2) * m ≤ u := by simpa [m, Nat.mul_comm] using Nat.div_mul_le_self u (k + 2)
    calc (k + 2) * k + m * k ≤ 2 * m + m * k := Nat.add_le_add_right h1 _
      _ = (k + 2) * m := by ring
      _ ≤ u := h2
  calc u ^ k ≤ 2 ^ ((k + 2) * k) * 2 ^ (m * k) :=
        hpow1.trans (Nat.mul_le_mul_right _ hpow2)
    _ = 2 ^ ((k + 2) * k + m * k) := (Nat.pow_add 2 _ _).symm
    _ ≤ 2 ^ u := Nat.pow_le_pow_right two_pos hexp

theorem poly_mul_two_pow_eventually_le {c₁ c₂ : ℕ} {r₁ r₂ : ℝ}
    (hr1 : 0 < r₁) (hr12 : r₁ < r₂) :
    ∀ᶠ n : ℕ in Filter.atTop,
      ((n + 1 : ℝ) ^ c₁) * (2 : ℝ) ^ ((c₂ : ℝ) * (n : ℝ) ^ r₁) ≤ (2 : ℝ) ^ ((n : ℝ) ^ r₂) := by
  obtain ⟨b, hbinv⟩ := exists_nat_one_div_lt (sub_pos.mpr hr12)
  let b1 := b + 1
  have hb1 : 1 ≤ b1 := by omega
  have hrb1 : (1 : ℝ) / b1 < r₂ - r₁ := by simpa [b1] using hbinv
  let b₀ := max (b1 + 1) (Nat.ceil (1 / r₁) + 1)
  have hb₀ : 1 ≤ b₀ := by omega
  have hrb0_r1 : (1 : ℝ) / b₀ < r₁ := by
    have hceil : Nat.ceil (1 / r₁) < b₀ :=
      Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_right _ _)
    have h1 : (1 : ℝ) / r₁ < b₀ :=
      (Nat.le_ceil (1 / r₁)).trans_lt (by exact_mod_cast hceil)
    exact (div_lt_iff₀ (by positivity : (0 : ℝ) < b₀)).mpr (by
      rw [mul_comm]; exact (div_lt_iff₀ hr1).mp h1)
  obtain ⟨U₀, hU₀⟩ := nat_pow_eventually_le_two_pow (b₀ * c₁)
  let K := c₂ + b₀ * c₁ + 2
  let N₀ := max 1 (max ((U₀ + 1) ^ b₀) (K ^ b1))
  refine Filter.eventually_atTop.mpr ⟨N₀, fun n hn => ?_⟩
  have hn1 : 1 ≤ n := le_trans (le_max_left _ _) hn
  have hnr : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
  let u := natRootFloor 1 b₀ n
  have hU : U₀ ≤ u := by
    by_contra hnot
    have h1 : u + 1 ≤ U₀ := Nat.lt_of_not_ge hnot
    have hlt : n < U₀ ^ b₀ := by
      have hpow := lt_succ_natRootFloor_pow le_rfl hb₀ hb₀ n
      simp only [pow_one] at hpow
      exact hpow.trans_le (Nat.pow_le_pow_left h1 b₀)
    have h2 : (U₀ + 1) ^ b₀ ≤ n := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hn)
    have h3 : U₀ ^ b₀ ≤ (U₀ + 1) ^ b₀ := Nat.pow_le_pow_left (Nat.le_succ U₀) b₀
    omega
  have hn_le : n + 1 ≤ 2 ^ b₀ * (u + 1) ^ b₀ := by
    have hlt : n < (u + 1) ^ b₀ := by
      simpa only [pow_one] using lt_succ_natRootFloor_pow le_rfl hb₀ hb₀ n
    exact (Nat.succ_le_of_lt hlt).trans (Nat.le_mul_of_pos_left _ (Nat.one_le_pow _ _ two_pos))
  have hu2 : (u + 1) ^ (b₀ * c₁) ≤ 2 ^ (u + 1) := hU₀ (u + 1) (by omega)
  have hnat : (n + 1) ^ c₁ ≤ 2 ^ (b₀ * c₁ + 1) * 2 ^ u := by
    calc (n + 1) ^ c₁ ≤ (2 ^ b₀ * (u + 1) ^ b₀) ^ c₁ := Nat.pow_le_pow_left hn_le c₁
      _ = 2 ^ (b₀ * c₁) * (u + 1) ^ (b₀ * c₁) := by rw [Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul]
      _ ≤ 2 ^ (b₀ * c₁) * 2 ^ (u + 1) := Nat.mul_le_mul_left _ hu2
      _ = 2 ^ (b₀ * c₁ + 1) * 2 ^ u := by rw [pow_succ 2 u]; ring
  have hnatR : ((n + 1 : ℝ) ^ c₁) ≤ (2 : ℝ) ^ (b₀ * c₁ + 1 : ℝ) * (2 : ℝ) ^ (u : ℝ) := by
    have hr : ((n + 1 : ℝ) ^ c₁) ≤ ((2 : ℝ) ^ (b₀ * c₁ + 1) * (2 : ℝ) ^ u) := by
      exact_mod_cast hnat
    rwa [← Real.rpow_natCast (2 : ℝ) (b₀ * c₁ + 1), ← Real.rpow_natCast (2 : ℝ) u,
      Nat.cast_add, Nat.cast_mul, Nat.cast_one] at hr
  have hu_rpow : (u : ℝ) ≤ (n : ℝ) ^ r₁ :=
    (natRootFloor_le_rpow hb₀ n).trans
      (Real.rpow_le_rpow_of_exponent_le hnr (by simpa using hrb0_r1.le))
  have h1_rpow : (1 : ℝ) ≤ (n : ℝ) ^ r₁ := Real.one_le_rpow hnr hr1.le
  have hK_le : (K : ℝ) ≤ (n : ℝ) ^ (r₂ - r₁) := by
    have hKn : K ^ b1 ≤ n := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hn)
    have hKb : (K : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / b1) := by
      have hb1_ne : (b1 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      refine le_of_pow_le_pow_left₀ (n := b1) (Nat.succ_ne_zero b)
        (Real.rpow_nonneg (Nat.cast_nonneg n) _) ?_
      rw [← Real.rpow_natCast ((n : ℝ) ^ _), ← Real.rpow_mul (Nat.cast_nonneg n),
        div_mul_cancel₀ _ hb1_ne, Real.rpow_one]
      exact_mod_cast hKn
    exact hKb.trans (Real.rpow_le_rpow_of_exponent_le hnr (by simpa using hrb1.le))
  have hexp : (b₀ * c₁ + 1 : ℝ) + (u : ℝ) + (c₂ : ℝ) * (n : ℝ) ^ r₁ ≤ (n : ℝ) ^ r₂ := by
    have hle1 : (b₀ * c₁ + 1 : ℝ) ≤ ((b₀ * c₁ + 1 : ℕ) : ℝ) * (n : ℝ) ^ r₁ := by
      norm_cast; nlinarith
    have hle2 : (b₀ * c₁ + 1 : ℝ) + (u : ℝ) + (c₂ : ℝ) * (n : ℝ) ^ r₁ ≤ (K : ℝ) * (n : ℝ) ^ r₁ := by
      have : (K : ℝ) = (c₂ : ℝ) + (b₀ * c₁ + 1 : ℕ) + 1 := by simp [K]; ring
      nlinarith
    have hle3 : (K : ℝ) * (n : ℝ) ^ r₁ ≤ (n : ℝ) ^ (r₂ - r₁) * (n : ℝ) ^ r₁ := by
      gcongr
    have hle4 : (n : ℝ) ^ (r₂ - r₁) * (n : ℝ) ^ r₁ = (n : ℝ) ^ r₂ := by
      rw [← Real.rpow_add (by positivity : (0 : ℝ) < n)]
      ring_nf
    linarith
  calc ((n + 1 : ℝ) ^ c₁) * (2 : ℝ) ^ ((c₂ : ℝ) * (n : ℝ) ^ r₁)
      ≤ ((2 : ℝ) ^ (b₀ * c₁ + 1 : ℝ) * (2 : ℝ) ^ (u : ℝ)) *
          (2 : ℝ) ^ ((c₂ : ℝ) * (n : ℝ) ^ r₁) :=
        mul_le_mul_of_nonneg_right hnatR (by positivity)
    _ = (2 : ℝ) ^ ((b₀ * c₁ + 1 : ℝ) + (u : ℝ) + (c₂ : ℝ) * (n : ℝ) ^ r₁) := by
        rw [mul_assoc, ← Real.rpow_add two_pos, ← Real.rpow_add two_pos]; ring_nf
    _ ≤ (2 : ℝ) ^ ((n : ℝ) ^ r₂) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp

theorem pick_rational_between {r₁ r₂ : ℝ} (h0 : 0 ≤ r₁) (hr : r₁ < r₂) :
    ∃ a b : ℕ, 1 ≤ a ∧ 1 ≤ b ∧ r₁ < (a : ℝ) / b ∧ (a : ℝ) / b < r₂ := by
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hr
  have hq0 : (0 : ℚ) < q := by exact_mod_cast h0.trans_lt hq1
  have hnum : (q.num.natAbs : ℝ) = (q.num : ℝ) := by
    have h_int : (q.num.natAbs : ℤ) = q.num := Int.natAbs_of_nonneg (Rat.num_pos.mpr hq0).le
    rw [← Int.cast_natCast, h_int]
  refine ⟨q.num.natAbs, q.den, ?_, q.pos, ?_, ?_⟩
  · exact Nat.pos_of_ne_zero fun h => by
      have : q.num = 0 := Int.natAbs_eq_zero.mp h
      simp [Rat.num_eq_zero.mp this] at hq0
  · rw [show ((q.num.natAbs : ℝ) / q.den) = (q : ℝ) from by rw [Rat.cast_def, hnum]]
    exact hq1
  · rw [show ((q.num.natAbs : ℝ) / q.den) = (q : ℝ) from by rw [Rat.cast_def, hnum]]
    exact hq2

/-- Trial-division upper bound: `FactoringHard ε → ε ≤ 1`. -/
theorem factoring_hard_le_one {ε : ℝ} (hHard : FactoringHard ε) : ε ≤ 1 := by
  by_contra hlt
  have hgt : 1 < ε := lt_of_not_ge hlt
  obtain ⟨primeB, hprime_poly, hprime_spec⟩ := mem_P.mp primes_mem_P
  let trialStep : Option (ℕ × ℕ × ℕ) → Option (ℕ × ℕ × ℕ)
    | some (x, d, best) =>
      if x < d then none
      else
        let nb := if primeB d && decide (x % d = 0) then d else best
        some (x, d + 1, nb)
    | none => none
  let encT := encOption (encPair encNat (encPair encNat encNat))
  have hstep_poly : ComputableInPolyTime trialStep encT encT := by
    let encB0 := encPair encNat (encPair encNat encNat)
    have hx : ComputableInPolyTime (fun q : ℕ × ℕ × ℕ => q.1) encB0 encNat :=
      ComputableInPolyTime.fst encNat (encPair encNat encNat)
    have hd : ComputableInPolyTime (fun q : ℕ × ℕ × ℕ => q.2.1) encB0 encNat :=
      (ComputableInPolyTime.fst encNat encNat).comp
        (ComputableInPolyTime.snd encNat (encPair encNat encNat))
    have hbest : ComputableInPolyTime (fun q : ℕ × ℕ × ℕ => q.2.2) encB0 encNat :=
      (ComputableInPolyTime.snd encNat encNat).comp
        (ComputableInPolyTime.snd encNat (encPair encNat encNat))
    have hlt_xd := ComputableInPolyTime.binary_lt.comp (hx.prod hd)
    have hpr := hprime_poly.comp hd
    have hmod := (ComputableInPolyTime.binary_mod' hx hd).decide_eq' (.const 0)
    have hcond := ComputableInPolyTime.bool_and.comp (hpr.prod hmod)
    have hnb := ComputableInPolyTime.ite' hcond hd hbest
    have hd1 : ComputableInPolyTime (fun q : ℕ × ℕ × ℕ => q.2.1 + 1) encB0 encNat :=
      ComputableInPolyTime.binary_add' hd (.const 1)
    have hnext := (ComputableInPolyTime.optionSome _).comp (hx.prod (hd1.prod hnb))
    have hbranch : ComputableInPolyTime
        (fun q : ℕ × ℕ × ℕ => if decide (q.1 < q.2.1) then none else
          some (q.1, q.2.1 + 1, if primeB q.2.1 && decide (q.1 % q.2.1 = 0) then q.2.1 else q.2.2))
        encB0 encT :=
      ComputableInPolyTime.ite' hlt_xd (.const none) hnext
    have hsome : ComputableInPolyTime
        (fun p : Option (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ) =>
          if decide (p.2.1 < p.2.2.1) then none else
            some (p.2.1, p.2.2.1 + 1,
              if primeB p.2.2.1 && decide (p.2.1 % p.2.2.1 = 0) then p.2.2.1 else p.2.2.2))
        (encPair encT encB0) encT :=
      hbranch.comp (ComputableInPolyTime.snd encT encB0)
    have hfn : (fun s : Option (ℕ × ℕ × ℕ) => Option.elim s none fun q =>
        if decide (q.1 < q.2.1) then none else
          some (q.1, q.2.1 + 1,
            if primeB q.2.1 && decide (q.1 % q.2.1 = 0) then q.2.1 else q.2.2)) = trialStep := by
      funext s; cases s <;> simp [trialStep]
    rw [← hfn]
    exact ComputableInPolyTime.optionElimWithInput ComputableInPolyTime.id' (.const none) hsome
  obtain ⟨ts, ss, hts, hss, ks, Qs, _, tms, htms⟩ := hstep_poly
  obtain ⟨cts, dts, hcts⟩ := Cslib.polynomiallyBounded_iff_le.mp hts
  obtain ⟨css, dss, hcss⟩ := Cslib.polynomiallyBounded_iff_le.mp hss
  let Ds := max dts dss
  let Cs := max cts css + 1
  have hstep_tidy : ∃ c, ComputableTidilyInTimeAndSpace trialStep encT encT
      (fun a => 2 * (Cs * ((encT a).length + 1) ^ Ds) +
        3 * (Cs * ((encT a).length + 1) ^ Ds) + c)
      (fun a => c * (Cs * ((encT a).length + 1) ^ Ds + 1)) := by
    have hc_base : ComputableInTimeAndSpace trialStep encT encT
        (fun a => Cs * ((encT a).length + 1) ^ Ds)
        (fun a => Cs * ((encT a).length + 1) ^ Ds) :=
      ⟨ks, Qs, inferInstance, tms, fun a => ⟨(htms a).1,
        (htms a).2.1.mono ((hcts _).trans (Nat.mul_le_mul (by omega)
          (Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_left _ _)))),
        (htms a).2.2.mono ((hcss _).trans (Nat.mul_le_mul (by omega)
          (Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_right _ _))))⟩⟩
    exact hc_base.exists_computableTidilyInTimeAndSpace
  obtain ⟨c_td, htd⟩ := hstep_tidy
  let rFn : Option (ℕ × ℕ × ℕ) → ℕ
    | some (x, d, _) => if d ≤ x + 1 then x + 1 - d else 0
    | none => 0
  have hr : ∀ a, IsLeast {n | encT (trialStep^[n + 1] a) = []} (rFn a) := by
    intro a
    induction hn : rFn a generalizing a with
    | zero =>
      cases a with
      | none =>
        refine ⟨by simp [trialStep, encT], fun n _ => Nat.zero_le n⟩
      | some p =>
        rcases p with ⟨x, d, best⟩
        dsimp only [rFn] at hn
        have hxd : x < d := by split_ifs at hn with h <;> omega
        refine ⟨by simp [trialStep, hxd, encT], fun n _ => Nat.zero_le n⟩
    | succ k ih =>
      rcases a with _ | ⟨x, d, best⟩
      · simp [rFn] at hn
      · dsimp only [rFn] at hn
        have hxd : d ≤ x := by
          split_ifs at hn
          omega
        rw [ite_eq_left (by omega : d ≤ x + 1)] at hn
        have hstep1 : trialStep (some (x, d, best)) =
            some (x, d + 1, if primeB d && decide (x % d = 0) then d else best) := by
          simp [trialStep, not_lt.mpr hxd]
        have hr1 : rFn (trialStep (some (x, d, best))) = k := by
          rw [hstep1]; dsimp [rFn]; split_ifs <;> omega
        have ih1 := ih _ hr1
        refine ⟨?_, fun n hn_mem => ?_⟩
        · change encT (trialStep^[k + 1 + 1] (some (x, d, best))) = []
          rw [Function.iterate_succ_apply]
          exact ih1.1
        · cases n with
          | zero =>
            change encT (trialStep^[1] (some (x, d, best))) = [] at hn_mem
            rw [Function.iterate_one, hstep1] at hn_mem
            simp [encT] at hn_mem
          | succ m =>
            change encT (trialStep^[m + 1 + 1] (some (x, d, best))) = [] at hn_mem
            rw [Function.iterate_succ_apply] at hn_mem
            have hle := ih1.2 hn_mem
            omega
  obtain ⟨c_it, hit⟩ := htd.iterateWhile hr
  have hit_ts := hit.computableInTimeAndSpace
  let tInitFn : ℕ → Option (ℕ × ℕ × ℕ) := fun x =>
    if x < 2 then none else some (x, 2, 0)
  let tFinFn : Option (ℕ × ℕ × ℕ) → ℕ
    | some (_, _, best) => best
    | none => 0
  have hinit_poly : ComputableInPolyTime tInitFn encNat encT := by
    let encB0 := encPair encNat (encPair encNat encNat)
    have hlt2 := ComputableInPolyTime.binary_lt.comp (ComputableInPolyTime.id'.prod (.const 2))
    have hsome : ComputableInPolyTime (fun x : ℕ => some (x, 2, 0)) encNat encT :=
      (ComputableInPolyTime.optionSome encB0).comp
        (ComputableInPolyTime.id'.prod ((ComputableInPolyTime.const 2).prod (.const 0)))
    have hite := ComputableInPolyTime.ite' hlt2 (.const none) hsome
    have hfn : (fun x => if ((fun p : ℕ × ℕ => decide (p.1 < p.2)) ∘ fun a => (a, 2)) x = true
        then none else some (x, 2, 0)) = tInitFn :=
      funext fun x => by simp [tInitFn]
    rwa [hfn] at hite
  have hfin_poly : ComputableInPolyTime tFinFn encT encNat := by
    let encB0 := encPair encNat (encPair encNat encNat)
    have hsome := ((ComputableInPolyTime.snd encNat encNat).comp
      (ComputableInPolyTime.snd encNat (encPair encNat encNat))).comp
      (ComputableInPolyTime.snd encT encB0)
    have hfn : (fun s : Option (ℕ × ℕ × ℕ) => Option.elim s 0 fun q => q.2.2) = tFinFn := by
      funext s; cases s <;> rfl
    rw [← hfn]
    exact ComputableInPolyTime.optionElimWithInput ComputableInPolyTime.id' (.const 0) hsome
  obtain ⟨D_i, hinit_O⟩ := uComputableInO_of_polyTime hinit_poly
  obtain ⟨D_f, hfin_O⟩ := uComputableInO_of_polyTime hfin_poly
  have hit_O : ComputableInO (fun a => trialStep^[rFn a] a) encT encT
      (fun a => (rFn a + 1) * ((Finset.Iic (rFn a)).sup
        (fun n => 2 * (Cs * ((encT (trialStep^[n] a)).length + 1) ^ Ds) +
          3 * (Cs * ((encT (trialStep^[n] a)).length + 1) ^ Ds) + c_td) +
        c_it * ((Finset.Iic (rFn a)).sup (fun n => (encT (trialStep^[n] a)).length) + 1)))
      (fun a => (c_it + 1) * ((Finset.Iic (rFn a)).sup
        (fun n => c_td * (Cs * ((encT (trialStep^[n] a)).length + 1) ^ Ds + 1)) +
        (Finset.Iic (rFn a)).sup (fun n => (encT (trialStep^[n] a)).length) + 1)) :=
    ComputableInO.of_bounds hit_ts 1
      (fun a => by rw [one_mul]; exact Nat.le_add_right _ _)
      (fun a => by
        rw [one_mul]
        exact (Nat.mul_le_mul_right _ (Nat.le_succ c_it)).trans (Nat.le_add_right _ _))
      fun a => by
        have hl : (encT (trialStep^[rFn a] a)).length ≤
            (Finset.Iic (rFn a)).sup (fun n => (encT (trialStep^[n] a)).length) :=
          Finset.le_sup (f := fun n => (encT (trialStep^[n] a)).length) (Finset.mem_Iic.mpr le_rfl)
        nlinarith
  have hmid := (hit_O.comp hinit_O)
  have hcomp := hfin_O.comp hmid
  have hinv_trial (x : ℕ) (hx : 2 ≤ x) (n : ℕ) (hn : n ≤ x - 1) :
      ∃ best, trialStep^[n] (some (x, 2, 0)) = some (x, n + 2, best) ∧
        best ≤ x ∧ (∀ d, 2 ≤ d → d < n + 2 → d.Prime → d ∣ x → d ≤ best) ∧
        (best = 0 ∨ (2 ≤ best ∧ best.Prime ∧ best ∣ x)) := by
    induction n with
    | zero => exact ⟨0, rfl, Nat.zero_le x, fun d hd hlt => by omega, Or.inl rfl⟩
    | succ n ih =>
      obtain ⟨best, hst, hbx, hdom, hok⟩ := ih (by omega)
      rw [Function.iterate_succ_apply', hst]
      have hnd : ¬(x < n + 2) := by omega
      simp only [trialStep, hnd, ↓reduceIte]
      by_cases hcond : (primeB (n + 2) && decide (x % (n + 2) = 0)) = true
      · simp only [hcond, ↓reduceIte]
        have hp : (n + 2).Prime := (hprime_spec (n + 2)).mpr (Bool.and_eq_true _ _ |>.mp hcond).1
        have hdvd : n + 2 ∣ x := Nat.dvd_of_mod_eq_zero
          (decide_eq_true_eq.mp (Bool.and_eq_true _ _ |>.mp hcond).2)
        refine ⟨n + 2, rfl, by omega, fun d hd hlt => ?_, Or.inr ⟨by omega, hp, hdvd⟩⟩
        intro _ _
        omega
      · simp only [Bool.not_eq_true] at hcond
        simp only [hcond, Bool.false_eq_true, ↓reduceIte]
        refine ⟨best, rfl, hbx, fun d hd hlt hp hdvd => ?_, hok⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with h1 | rfl
        · exact hdom d hd h1 hp hdvd
        · exfalso
          have h1 : primeB (n + 2) = true := (hprime_spec (n + 2)).mp hp
          have h2 : decide (x % (n + 2) = 0) = true :=
            decide_eq_true (Nat.mod_eq_zero_of_dvd hdvd)
          rw [h1, h2] at hcond
          cases hcond
  have heq_lpf (x : ℕ) : tFinFn ((trialStep^[rFn (tInitFn x)]) (tInitFn x)) =
      largestPrimeFactor x := by
    by_cases hx : x < 2
    · have hnot : ¬(2 ≤ x) := not_le.mpr hx
      have hinit : tInitFn x = none := ite_eq_left hx
      simp [hinit, rFn, trialStep, tFinFn, largestPrimeFactor_of_lt_two hx]
    · have hx2 : 2 ≤ x := not_lt.mp hx
      have hinit_eq : tInitFn x = some (x, 2, 0) := ite_eq_right hx
      have hr_eq : rFn (tInitFn x) = x - 1 := by
        rw [hinit_eq]; dsimp [rFn]; split_ifs <;> omega
      rw [hr_eq, hinit_eq]
      obtain ⟨best, hst, hbx, hdom, hok⟩ := hinv_trial x hx2 (x - 1) le_rfl
      rw [hst]
      dsimp only [tFinFn]
      have hlpf_p := largestPrimeFactor_prime hx2
      have hlpf_dvd := largestPrimeFactor_dvd hx2
      have hlpf_le : largestPrimeFactor x ≤ best :=
        hdom (largestPrimeFactor x) hlpf_p.two_le (by
          have := Nat.le_of_dvd (by omega) hlpf_dvd; omega) hlpf_p hlpf_dvd
      rcases hok with rfl | ⟨_, hp, hdvd⟩
      · omega
      · exact le_antisymm (le_largestPrimeFactor_of_prime_dvd hx2 hp hdvd) hlpf_le
  have hexp_bound : ∃ D_t : ℕ, FactoringComputableInTime (fun n => 2 ^ n * (n + 1) ^ D_t) := by
    let D_t := max D_i (max (Ds + 1) D_f)
    let K_bnd := 11 ^ D_f + (5 * Cs * 11 ^ Ds + c_td + 11 * c_it) +
      (c_it + 1) * (c_td * (Cs * 11 ^ Ds + 1) + 11) + 10
    have hlen_bound (x : ℕ) : ∀ n ≤ rFn (tInitFn x),
        (encT (trialStep^[n] (tInitFn x))).length ≤ 10 * ((encNat x).length + 1) := by
      intro n hn
      by_cases hx : x < 2
      · have hinit : tInitFn x = none := ite_eq_left hx
        have hn0 : n = 0 := by rw [hinit] at hn; simpa [rFn] using hn
        subst hn0
        rw [hinit]
        simp [encT]
      · have hx2 : 2 ≤ x := not_lt.mp hx
        rw [show tInitFn x = some (x, 2, 0) from ite_eq_right hx] at hn ⊢
        have hn' : n ≤ x - 1 := by
          have : rFn (some (x, 2, 0)) = x - 1 := by dsimp [rFn]; split_ifs <;> omega
          omega
        obtain ⟨best, hst, hbx, _, _⟩ := hinv_trial x hx2 n hn'
        rw [hst]
        have hxlen : (encNat (n + 2)).length ≤ (encNat x).length + 1 := by
          rw [encNat_apply, encNat_apply, Nat.size_eq_bits_len, Nat.size_eq_bits_len]
          refine Nat.size_le.mpr ?_
          have := Nat.lt_size_self x
          have := Nat.one_le_pow x.size 2 two_pos
          rw [Nat.pow_succ]
          omega
        have hblen : (encNat best).length ≤ (encNat x).length := by
          rw [encNat_apply, encNat_apply, Nat.size_eq_bits_len, Nat.size_eq_bits_len]
          exact Nat.size_le_size hbx
        simp only [encT, encOption_some, encPair_apply, length_frame, List.length_cons,
          List.length_append]
        omega
    have h_steps_le (x : ℕ) : rFn (tInitFn x) + 1 ≤ 2 ^ (encNat x).length := by
      have hx_lt : x < 2 ^ (encNat x).length := by
        rw [encNat_apply, Nat.size_eq_bits_len]
        exact Nat.lt_size_self x
      have hr_le : rFn (tInitFn x) ≤ x := by
        by_cases hx : x < 2
        · rw [show tInitFn x = none from ite_eq_left hx]
          simp [rFn]
        · rw [show tInitFn x = some (x, 2, 0) from ite_eq_right hx]
          dsimp only [rFn]; split_ifs <;> omega
      omega
    have h_sup1 (x : ℕ) :
        (Finset.Iic (rFn (tInitFn x))).sup (fun n => (encT (trialStep^[n] (tInitFn x))).length) ≤
          10 * ((encNat x).length + 1) :=
      Finset.sup_le fun n hn => hlen_bound x n (Finset.mem_Iic.mp hn)
    have h_sup2 (x : ℕ) :
        (Finset.Iic (rFn (tInitFn x))).sup (fun n =>
          2 * (Cs * ((encT (trialStep^[n] (tInitFn x))).length + 1) ^ Ds) +
            3 * (Cs * ((encT (trialStep^[n] (tInitFn x))).length + 1) ^ Ds) + c_td) ≤
          (5 * Cs * 11 ^ Ds + c_td) * ((encNat x).length + 1) ^ Ds := by
      refine Finset.sup_le fun n hn => ?_
      have hl : (encT (trialStep^[n] (tInitFn x))).length + 1 ≤
          11 * ((encNat x).length + 1) := by
        have := hlen_bound x n (Finset.mem_Iic.mp hn)
        omega
      have hpow : ((encT (trialStep^[n] (tInitFn x))).length + 1) ^ Ds ≤
          11 ^ Ds * ((encNat x).length + 1) ^ Ds := by
        rw [← Nat.mul_pow]
        exact Nat.pow_le_pow_left hl Ds
      have h1pow : 1 ≤ ((encNat x).length + 1) ^ Ds := Nat.one_le_pow _ _ (Nat.succ_pos _)
      calc 2 * (Cs * ((encT (trialStep^[n] (tInitFn x))).length + 1) ^ Ds) +
            3 * (Cs * ((encT (trialStep^[n] (tInitFn x))).length + 1) ^ Ds) + c_td
          = 5 * Cs * ((encT (trialStep^[n] (tInitFn x))).length + 1) ^ Ds + c_td := by ring
        _ ≤ 5 * Cs * (11 ^ Ds * ((encNat x).length + 1) ^ Ds) +
              c_td * ((encNat x).length + 1) ^ Ds :=
            Nat.add_le_add (Nat.mul_le_mul_left _ hpow) (Nat.le_mul_of_pos_right _ h1pow)
        _ = (5 * Cs * 11 ^ Ds + c_td) * ((encNat x).length + 1) ^ Ds := by ring
    have h_sup3 (x : ℕ) :
        (Finset.Iic (rFn (tInitFn x))).sup (fun n =>
          c_td * (Cs * ((encT (trialStep^[n] (tInitFn x))).length + 1) ^ Ds + 1)) ≤
          c_td * (Cs * 11 ^ Ds + 1) * ((encNat x).length + 1) ^ Ds := by
      refine Finset.sup_le fun n hn => ?_
      have hl : (encT (trialStep^[n] (tInitFn x))).length + 1 ≤
          11 * ((encNat x).length + 1) := by
        have := hlen_bound x n (Finset.mem_Iic.mp hn)
        omega
      have hpow : ((encT (trialStep^[n] (tInitFn x))).length + 1) ^ Ds ≤
          11 ^ Ds * ((encNat x).length + 1) ^ Ds := by
        rw [← Nat.mul_pow]
        exact Nat.pow_le_pow_left hl Ds
      have h1pow : 1 ≤ ((encNat x).length + 1) ^ Ds := Nat.one_le_pow _ _ (Nat.succ_pos _)
      calc c_td * (Cs * ((encT (trialStep^[n] (tInitFn x))).length + 1) ^ Ds + 1)
          ≤ c_td * (Cs * (11 ^ Ds * ((encNat x).length + 1) ^ Ds) +
              ((encNat x).length + 1) ^ Ds) :=
            Nat.mul_le_mul_left _ (Nat.add_le_add (Nat.mul_le_mul_left _ hpow) h1pow)
        _ = c_td * (Cs * 11 ^ Ds + 1) * ((encNat x).length + 1) ^ Ds := by ring
    have h_fin_le (x : ℕ) :
        ((encT (trialStep^[rFn (tInitFn x)] (tInitFn x))).length + 1) ^ D_f ≤
          11 ^ D_f * ((encNat x).length + 1) ^ D_t := by
      have hl : (encT (trialStep^[rFn (tInitFn x)] (tInitFn x))).length + 1 ≤
          11 * ((encNat x).length + 1) := by
        have := hlen_bound x _ le_rfl
        omega
      have h1 : ((encT (trialStep^[rFn (tInitFn x)] (tInitFn x))).length + 1) ^ D_f ≤
          (11 * ((encNat x).length + 1)) ^ D_f := Nat.pow_le_pow_left hl D_f
      rw [Nat.mul_pow] at h1
      exact h1.trans (Nat.mul_le_mul_left _
        (Nat.pow_le_pow_right (Nat.succ_pos _) (le_trans (le_max_right _ _) (le_max_right _ _))))
    have h_pow_mono (x : ℕ) {k : ℕ} (hk : k ≤ D_t) :
        ((encNat x).length + 1) ^ k ≤ ((encNat x).length + 1) ^ D_t :=
      Nat.pow_le_pow_right (Nat.succ_pos _) hk
    have h_two_pos (x : ℕ) : 1 ≤ 2 ^ (encNat x).length := Nat.one_le_pow _ _ two_pos
    refine ⟨D_t, fun n => 2 ^ n * (n + 1) ^ D_t, ?_⟩
    have hcomp' := hcomp.of_enc_eq (g := largestPrimeFactor) fun x => by
      dsimp only [Function.comp_def]
      rw [heq_lpf x]
    refine hcomp'.mono K_bnd (fun x => ?_) (fun x => ?_)
    · dsimp only
      set m := (encNat x).length
      have h1 : (m + 1) ^ D_i ≤ (m + 1) ^ D_t := h_pow_mono x (le_max_left _ _)
      have hDs1 : (m + 1) ^ Ds ≤ (m + 1) ^ D_t :=
        h_pow_mono x (by
          have : Ds + 1 ≤ D_t := le_trans (le_max_left _ _) (le_max_right _ _)
          omega)
      have hDs2 : (m + 1) ^ 1 ≤ (m + 1) ^ D_t :=
        h_pow_mono x (by
          have : Ds + 1 ≤ D_t := le_trans (le_max_left _ _) (le_max_right _ _)
          omega)
      have hm1 : m + 1 ≤ (m + 1) ^ D_t := by simpa using hDs2
      have h_inner :
          (Finset.Iic (rFn (tInitFn x))).sup (fun n =>
            2 * (Cs * ((encT (trialStep^[n] (tInitFn x))).length + 1) ^ Ds) +
              3 * (Cs * ((encT (trialStep^[n] (tInitFn x))).length + 1) ^ Ds) + c_td) +
          c_it * ((Finset.Iic (rFn (tInitFn x))).sup
            (fun n => (encT (trialStep^[n] (tInitFn x))).length) + 1) ≤
          (5 * Cs * 11 ^ Ds + c_td + 11 * c_it) * (m + 1) ^ D_t := by
        have hs2 := (h_sup2 x).trans (Nat.mul_le_mul_left _ hDs1)
        have hs1 := h_sup1 x
        have hs1' : c_it * ((Finset.Iic (rFn (tInitFn x))).sup
            (fun n => (encT (trialStep^[n] (tInitFn x))).length) + 1) ≤
            11 * c_it * (m + 1) ^ D_t := by
          calc c_it * ((Finset.Iic (rFn (tInitFn x))).sup
                (fun n => (encT (trialStep^[n] (tInitFn x))).length) + 1)
              ≤ c_it * (10 * (m + 1) + 1) := Nat.mul_le_mul_left _ (by omega)
            _ ≤ c_it * (11 * (m + 1)) := Nat.mul_le_mul_left _ (by omega)
            _ = 11 * c_it * (m + 1) := by ring
            _ ≤ 11 * c_it * (m + 1) ^ D_t := Nat.mul_le_mul_left _ hm1
        calc _ ≤ (5 * Cs * 11 ^ Ds + c_td) * (m + 1) ^ D_t + 11 * c_it * (m + 1) ^ D_t :=
              Nat.add_le_add hs2 hs1'
          _ = (5 * Cs * 11 ^ Ds + c_td + 11 * c_it) * (m + 1) ^ D_t := by ring
      have hhit_le :
          (rFn (tInitFn x) + 1) * ((Finset.Iic (rFn (tInitFn x))).sup (fun n =>
            2 * (Cs * ((encT (trialStep^[n] (tInitFn x))).length + 1) ^ Ds) +
              3 * (Cs * ((encT (trialStep^[n] (tInitFn x))).length + 1) ^ Ds) + c_td) +
          c_it * ((Finset.Iic (rFn (tInitFn x))).sup
            (fun n => (encT (trialStep^[n] (tInitFn x))).length) + 1)) ≤
          (5 * Cs * 11 ^ Ds + c_td + 11 * c_it) * (2 ^ m * (m + 1) ^ D_t) := by
        calc _ ≤ 2 ^ m * ((5 * Cs * 11 ^ Ds + c_td + 11 * c_it) * (m + 1) ^ D_t) :=
              Nat.mul_le_mul (h_steps_le x) h_inner
          _ = (5 * Cs * 11 ^ Ds + c_td + 11 * c_it) * (2 ^ m * (m + 1) ^ D_t) := by ring
      have h1_le : (m + 1) ^ D_i ≤ 2 ^ m * (m + 1) ^ D_t :=
        h1.trans (Nat.le_mul_of_pos_left _ (h_two_pos x))
      have hfin_le' : ((encT (trialStep^[rFn (tInitFn x)] (tInitFn x))).length + 1) ^ D_f ≤
          11 ^ D_f * (2 ^ m * (m + 1) ^ D_t) :=
        (h_fin_le x).trans (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ (h_two_pos x)))
      calc (m + 1) ^ D_i + _ + ((encT (trialStep^[rFn (tInitFn x)] (tInitFn x))).length + 1) ^ D_f
          ≤ (1 + (5 * Cs * 11 ^ Ds + c_td + 11 * c_it) + 11 ^ D_f) * (2 ^ m * (m + 1) ^ D_t) := by
            linarith
        _ ≤ K_bnd * (2 ^ m * (m + 1) ^ D_t + 1) := by
            exact Nat.mul_le_mul (by dsimp only [K_bnd]; omega) (Nat.le_succ _)
    · dsimp only
      set m := (encNat x).length
      have h1 : (m + 1) ^ D_i ≤ (m + 1) ^ D_t := h_pow_mono x (le_max_left _ _)
      have hDs1 : (m + 1) ^ Ds ≤ (m + 1) ^ D_t :=
        h_pow_mono x (by
          have : Ds + 1 ≤ D_t := le_trans (le_max_left _ _) (le_max_right _ _)
          omega)
      have hDs2 : (m + 1) ^ 1 ≤ (m + 1) ^ D_t :=
        h_pow_mono x (by
          have : Ds + 1 ≤ D_t := le_trans (le_max_left _ _) (le_max_right _ _)
          omega)
      have hm1 : m + 1 ≤ (m + 1) ^ D_t := by simpa using hDs2
      have h_sh_le :
          (c_it + 1) * ((Finset.Iic (rFn (tInitFn x))).sup (fun n =>
            c_td * (Cs * ((encT (trialStep^[n] (tInitFn x))).length + 1) ^ Ds + 1)) +
            (Finset.Iic (rFn (tInitFn x))).sup
              (fun n => (encT (trialStep^[n] (tInitFn x))).length) + 1) ≤
          (c_it + 1) * (c_td * (Cs * 11 ^ Ds + 1) + 11) * (2 ^ m * (m + 1) ^ D_t) := by
        have hs3 := (h_sup3 x).trans (Nat.mul_le_mul_left _ hDs1)
        have hs1 := h_sup1 x
        have hsum : (Finset.Iic (rFn (tInitFn x))).sup (fun n =>
            c_td * (Cs * ((encT (trialStep^[n] (tInitFn x))).length + 1) ^ Ds + 1)) +
            (Finset.Iic (rFn (tInitFn x))).sup
              (fun n => (encT (trialStep^[n] (tInitFn x))).length) + 1 ≤
            (c_td * (Cs * 11 ^ Ds + 1) + 11) * (m + 1) ^ D_t := by
          have : 11 * (m + 1) ≤ 11 * (m + 1) ^ D_t := Nat.mul_le_mul_left _ hm1
          calc _ ≤ c_td * (Cs * 11 ^ Ds + 1) * (m + 1) ^ D_t + 10 * (m + 1) + 1 := by omega
            _ ≤ c_td * (Cs * 11 ^ Ds + 1) * (m + 1) ^ D_t + 11 * (m + 1) := by omega
            _ ≤ c_td * (Cs * 11 ^ Ds + 1) * (m + 1) ^ D_t + 11 * (m + 1) ^ D_t := by omega
            _ = (c_td * (Cs * 11 ^ Ds + 1) + 11) * (m + 1) ^ D_t := by ring
        calc _ ≤ (c_it + 1) * ((c_td * (Cs * 11 ^ Ds + 1) + 11) * (m + 1) ^ D_t) :=
              Nat.mul_le_mul_left _ hsum
          _ = (c_it + 1) * (c_td * (Cs * 11 ^ Ds + 1) + 11) * (m + 1) ^ D_t := by ring
          _ ≤ (c_it + 1) * (c_td * (Cs * 11 ^ Ds + 1) + 11) * (2 ^ m * (m + 1) ^ D_t) :=
              Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ (h_two_pos x))
      have h1_le : (m + 1) ^ D_i ≤ 2 ^ m * (m + 1) ^ D_t :=
        h1.trans (Nat.le_mul_of_pos_left _ (h_two_pos x))
      have hfin_le' : ((encT (trialStep^[rFn (tInitFn x)] (tInitFn x))).length + 1) ^ D_f ≤
          11 ^ D_f * (2 ^ m * (m + 1) ^ D_t) :=
        (h_fin_le x).trans (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ (h_two_pos x)))
      calc (m + 1) ^ D_i + _ + ((encT (trialStep^[rFn (tInitFn x)] (tInitFn x))).length + 1) ^ D_f
          ≤ (1 + (c_it + 1) * (c_td * (Cs * 11 ^ Ds + 1) + 11) + 11 ^ D_f) *
              (2 ^ m * (m + 1) ^ D_t) := by linarith
        _ ≤ K_bnd * (2 ^ m * (m + 1) ^ D_t + 1) := by
            exact Nat.mul_le_mul (by dsimp only [K_bnd]; omega) (Nat.le_succ _)
  obtain ⟨D_t, hfac⟩ := hexp_bound
  have hev : ∀ᶠ n : ℕ in Filter.atTop,
      ((2 ^ n * (n + 1) ^ D_t : ℕ) : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) ^ ε) := by
    have hpoly := poly_mul_two_pow_eventually_le (c₁ := D_t) (c₂ := 1) (r₁ := 1) (r₂ := ε)
      zero_lt_one hgt
    filter_upwards [hpoly] with n hn
    calc ((2 ^ n * (n + 1) ^ D_t : ℕ) : ℝ)
        = ((n + 1 : ℝ) ^ D_t) * (2 : ℝ) ^ (((1 : ℕ) : ℝ) * (n : ℝ) ^ (1 : ℝ)) := by
          push_cast
          rw [Real.rpow_one, one_mul, Real.rpow_natCast, mul_comm]
      _ ≤ (2 : ℝ) ^ ((n : ℝ) ^ ε) := hn
  exact hHard.2 _ hev hfac

end Papers.arxiv_2510_01953
