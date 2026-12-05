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

public import Papers.arxiv_2510_01953.FactoringAndSat

import CslibFrontier.Computability.Circuit.Quantum.Classical
import CslibFrontier.Computability.Circuit.Quantum.Input
import CslibFrontier.Computability.Circuit.Quantum.Parallel
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder
import CslibFrontier.Computability.Machines.Turing.MultiTape.Halting.IterateWhile
import CslibFrontier.Tactic.PolyTime
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Quantum Instance Complexity Under 1-1 Poly-Time Invertible Reductions

This module formalizes **Lemma 4, Part 2 (`lem:easytoeasyhardtohard`)** from Section 5.1 of
"Formal Framework for Quantum Advantage": under a 1-1 polynomial-time invertible reduction
`R : PolyTimeInvertibleReduction encA encB A B` with exact decoder `decB`, quantum instance
complexity transfers up to an additive constant and polynomial time blowup
(`QicTimeBounded_le_of_polyTimeInvertibleReduction`, together with the constant-complexity
specialization `QicTimeBounded_le_of_polyTimeInvertibleReduction_of_le`).
-/

public section

namespace Papers.arxiv_2510_01953

open Cslib Cslib.Kolmogorov Cslib.Kolmogorov.DescriptionMethod Cslib.Quantum Cslib.Complexity
open Cslib.Logic.PL Turing.MultiTapeTM Turing.MultiTapeTM.Universal Finset

private noncomputable def redHdr {k : ℕ} {State : Type} [Fintype State]
    (tm : Turing.MultiTapeTM k Bool State) : List Bool :=
  let eS : State ↪ ℕ := (Fintype.equivFin State).toEmbedding.trans Fin.valEmbedding
  frame (eDesc (desc eS eBit tm))

private theorem condUniversalTMRunFor_redHdr {k : ℕ} {State : Type} [Fintype State]
    (tm : Turing.MultiTapeTM k Bool State) (w y : List Bool) (s : ℕ) :
    condUniversalTMRunFor (redHdr tm ++ w) y s =
      tm.runFor (encPair encBits encBits (w, y)) s := by
  let eS : State ↪ ℕ := (Fintype.equivFin State).toEmbedding.trans Fin.valEmbedding
  have hprog : condUniversalTMProgram (redHdr tm ++ w) y =
      frame (eDesc (desc eS eBit tm)) ++ encPair encBits encBits (w, y) := by
    simp [condUniversalTMProgram, redHdr, eS]
  rw [condUniversalTMRunFor, hprog, universalTMRunFor_frame_eDesc_append]

private theorem qubitProb_eq_ite_of_isClassical' {m : ℕ} {gs : List GateCode}
    (hgs : GateCode.IsClassical m gs) (y : List Bool) {i : ℕ} (hi : i < m) (b : Bool) :
    QuantumCircuitDesc.qubitProb (m, gs) y i b =
      if readBit (GateCode.classicalRun gs (inputState m y)) i = b then 1 else 0 := by
  rw [QuantumCircuitDesc.qubitProb_eq]; unfold patternProb
  rw [Circuit.run_ofCodes hgs (inputState m y), measureProb_ket]
  simp only [mem_patternAt, List.mem_singleton, forall_eq, hi, true_and]

private def det2C (y : List Bool) (q0 q1 : Bool) : QuantumCircuitDesc :=
  (max 2 y.length,
    (if y.getD 0 false != q0 then [(false, 0, [])] else []) ++
    (if y.getD 1 false != q1 then [(false, 1, [])] else []))

private theorem det2C_isClassical (y : List Bool) (q0 q1 : Bool) :
    GateCode.IsClassical (max 2 y.length) (det2C y q0 q1).2 := by
  have hm : 2 ≤ max 2 y.length := le_max_left 2 y.length
  intro g hg
  simp only [det2C, List.mem_append] at hg
  rcases hg with h | h <;> split_ifs at h with hb
  · obtain rfl := List.mem_singleton.mp h; exact ⟨rfl, by simp [GateCode.WellFormed]⟩
  · simp at h
  · obtain rfl := List.mem_singleton.mp h; exact ⟨rfl, by simp [GateCode.WellFormed]⟩
  · simp at h

private theorem det2C_wellFormed (y : List Bool) (q0 q1 : Bool) :
    (det2C y q0 q1).WellFormed (max 2 y.length) :=
  ⟨by simp [det2C], by simp [det2C], fun g hg => (det2C_isClassical y q0 q1 g hg).2⟩

private theorem det2C_qubitProb (y : List Bool) (q0 q1 : Bool) :
    (det2C y q0 q1).qubitProb y 0 q0 = 1 ∧ (det2C y q0 q1).qubitProb y 1 q1 = 1 := by
  have hlen : y.length ≤ max 2 y.length := le_max_right 2 y.length
  have hm0 : 0 < max 2 y.length := by omega
  have hm1 : 1 < max 2 y.length := by omega
  have h01 : readBit (GateCode.classicalRun (det2C y q0 q1).2 (inputState (max 2 y.length) y)) 0 =
      q0 ∧ readBit (GateCode.classicalRun (det2C y q0 q1).2 (inputState (max 2 y.length) y)) 1 =
      q1 := by
    simp only [det2C, GateCode.classicalRun_append]
    set b0 := y.getD 0 false
    set b1 := y.getD 1 false
    set mid := GateCode.classicalRun (if b0 != q0 then [(false, 0, [])] else [])
      (inputState (max 2 y.length) y)
    have h0m : readBit mid 0 = q0 := by
      dsimp only [mid]; split_ifs with hb
      · simp only [GateCode.classicalRun_cons, GateCode.classicalRun_nil,
          GateCode.readBit_classicalStep, GateCode.target_mk, GateCode.controls_mk, hm0,
          List.all_nil, Bool.and_true, readBit_inputState hlen 0]
        change (b0 ^^ true) = q0
        have hxor : ∀ a b : Bool, (a != b) = true → (a ^^ true) = b := by decide
        exact hxor b0 q0 hb
      · simp only [GateCode.classicalRun_nil, readBit_inputState hlen 0]
        change b0 = q0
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
  exact ⟨(qubitProb_eq_ite_of_isClassical' (det2C_isClassical y q0 q1) y hm0 q0).trans
    (by simp [h01.1]),
    (qubitProb_eq_ite_of_isClassical' (det2C_isClassical y q0 q1) y hm1 q1).trans
    (by simp [h01.2])⟩

private theorem computableInPolyTime_det2C {α : Type} {encIn : α ↪ List Bool}
    {y : α → List Bool} {q0 q1 : α → Bool}
    (hy : ComputableInPolyTime y encIn encBits)
    (hq0 : ComputableInPolyTime q0 encIn encBool)
    (hq1 : ComputableInPolyTime q1 encIn encBool) :
    ComputableInPolyTime (fun a => det2C (y a) (q0 a) (q1 a)) encIn encQuantumCircuit := by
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

private def copyPrep2 (y w : List Bool) (mU : ℕ) : List GateCode :=
  GateCode.flipCodes ((List.range (max (mU + 2) y.length)).filter fun q =>
    y.getD q false != if q < 2 then false else if q < mU + 2 then w.getD (q - 2) false else false)

private def wrapInQC (y w : List Bool) (U : QuantumCircuitDesc) : QuantumCircuitDesc :=
  (max (U.1 + 2) y.length,
    copyPrep2 y w U.1 ++ U.2.map (GateCode.shift 2) ++ [(false, 0, [2]), (false, 1, [3])])

private theorem copyPrep2_isClassical {mU : ℕ} (y w : List Bool) :
    GateCode.IsClassical (max (mU + 2) y.length) (copyPrep2 y w mU) := by
  intro g hg
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hg
  have hqr : q < max (mU + 2) y.length := List.mem_range.mp (List.mem_filter.mp hq).1
  exact ⟨rfl, by simpa [GateCode.WellFormed] using hqr⟩

private theorem classicalRun_copyPrep2 {mU : ℕ} (y w : List Bool) (_hw : w.length ≤ mU) :
    GateCode.classicalRun (copyPrep2 y w mU) (inputState (max (mU + 2) y.length) y) =
      glue (blockEmb 2 (by omega : 2 + mU ≤ max (mU + 2) y.length))
        (inputState mU w) (fun _ => false) := by
  set m := max (mU + 2) y.length
  let S := (List.range m).filter fun q =>
    y.getD q false != if q < 2 then false else if q < mU + 2 then w.getD (q - 2) false else false
  have hS_nd : S.Nodup := List.nodup_range.sublist List.filter_sublist
  have hS_lt : ∀ q ∈ S, q < m := fun q hq => List.mem_range.mp (List.mem_filter.mp hq).1
  refine funext_readBit fun q => ?_
  by_cases hqm : q < m
  · rw [copyPrep2, GateCode.readBit_classicalRun_flipCodes hS_nd hS_lt,
      readBit_inputState (le_max_right _ _) q, readBit_of_lt _ hqm, glue_blockEmb_apply]
    have hmem : decide (q ∈ S) =
        (y.getD q false !=
          if q < 2 then false else if q < mU + 2 then w.getD (q - 2) false else false) := by
      simp only [S, List.mem_filter, List.mem_range, hqm, true_and]
      cases y.getD q false <;>
        cases (if q < 2 then false else if q < mU + 2 then w.getD (q - 2) false else false) <;> rfl
    rw [hmem]
    by_cases h2 : q < 2
    · have hq2 : ¬(2 ≤ (⟨q, hqm⟩ : Fin m).val ∧ ((⟨q, hqm⟩ : Fin m) : ℕ) < 2 + mU) := by
        dsimp; omega
      rw [ite_eq_left h2, dite_eq_right hq2]
      cases y.getD q false <;> rfl
    · by_cases hmu : q < mU + 2
      · have hq2 : 2 ≤ (⟨q, hqm⟩ : Fin m).val ∧ ((⟨q, hqm⟩ : Fin m) : ℕ) < 2 + mU := by
          dsimp; omega
        rw [ite_eq_right h2, ite_eq_left hmu, dite_eq_left hq2]
        simp only [inputState]
        cases y.getD q false <;> cases w.getD (q - 2) false <;> rfl
      · have hq2 : ¬(2 ≤ (⟨q, hqm⟩ : Fin m).val ∧ ((⟨q, hqm⟩ : Fin m) : ℕ) < 2 + mU) := by
          dsimp; omega
        rw [ite_eq_right h2, ite_eq_right hmu, dite_eq_right hq2]
        cases y.getD q false <;> rfl
  · rw [readBit_of_le _ (not_lt.mp hqm), readBit_of_le _ (not_lt.mp hqm)]

private theorem wrapInQC_wellFormed {y w : List Bool} {U : QuantumCircuitDesc}
    (hU : U.WellFormed (max 2 w.length)) :
    (wrapInQC y w U).WellFormed (max 2 y.length) := by
  have h2U : 2 ≤ U.1 := (le_max_left 2 w.length).trans hU.2.1
  have hw0 : 0 < (wrapInQC y w U).1 := by simp [wrapInQC]
  have hw1 : max 2 y.length ≤ (wrapInQC y w U).1 := by simp [wrapInQC]; omega
  refine ⟨hw0, hw1, fun g hg => ?_⟩
  simp only [wrapInQC, List.mem_append, List.mem_cons] at hg
  rcases hg with (hg | hg) | (rfl | rfl | hg)
  · exact (copyPrep2_isClassical y w g hg).2
  · obtain ⟨g₀, hg₀, rfl⟩ := List.mem_map.mp hg
    exact GateCode.WellFormed.shift (by simp [wrapInQC]; omega) (hU.2.2 g₀ hg₀)
  · simp [wrapInQC, GateCode.WellFormed]; omega
  · simp [wrapInQC, GateCode.WellFormed]; omega
  · simp at hg

private theorem wrapInQC_qubitProbs {y w : List Bool} {U : QuantumCircuitDesc}
    (hU : U.WellFormed (max 2 w.length)) :
    (wrapInQC y w U).qubitProb y 0 true = U.qubitProb w 0 true ∧
      (wrapInQC y w U).qubitProb y 0 false = U.qubitProb w 0 false ∧
      ∀ b, (wrapInQC y w U).qubitProb y 1 b = U.qubitProb w 1 b := by
  have hw : w.length ≤ U.1 := (le_max_right 2 w.length).trans hU.2.1
  have h2U : 2 ≤ U.1 := (le_max_left 2 w.length).trans hU.2.1
  set m := max (U.1 + 2) y.length
  have hm4 : 4 ≤ m := by omega
  let e : Fin U.1 ↪ Fin m := blockEmb 2 (by omega : 2 + U.1 ≤ m)
  let ψ : Qubits U.1 := Circuit.run (Circuit.ofCodes U.1 U.2) (inputState U.1 w)
  let post : List GateCode := [(false, 0, [2]), (false, 1, [3])]
  have hpost_cls : GateCode.IsClassical m post := by
    intro g hg
    simp only [post, List.mem_cons] at hg
    rcases hg with rfl | rfl | hg
    · exact ⟨rfl, by simp [GateCode.WellFormed]; omega⟩
    · exact ⟨rfl, by simp [GateCode.WellFormed]; omega⟩
    · simp at hg
  have hstate : Circuit.run (Circuit.ofCodes m (wrapInQC y w U).2) (inputState m y) =
      Circuit.eval (Circuit.ofCodes m post) (embedState e (fun _ => false) ψ) := by
    have hsplit : (wrapInQC y w U).2 =
        (copyPrep2 y w U.1 ++ U.2.map (GateCode.shift 2)) ++ post := by
      simp [wrapInQC, post, List.append_assoc]
    rw [hsplit, Circuit.run, Circuit.ofCodes_append, Circuit.eval_append]
    congr 1
    rw [Circuit.ofCodes_append, Circuit.eval_append,
      Circuit.eval_ofCodes_ket (copyPrep2_isClassical y w), classicalRun_copyPrep2 y w hw,
      ← embedState_ket, Circuit.ofCodes_map_shift (by omega : 2 + U.1 ≤ m) hU.2.2,
      Circuit.eval_mapWires_embedState]
    rfl
  have hrun_post (r : Fin U.1 → Bool) :
      readBit (GateCode.classicalRun post (glue e r (fun _ => false))) 0 = readBit r 0 ∧
      readBit (GateCode.classicalRun post (glue e r (fun _ => false))) 1 = readBit r 1 := by
    let s0 := glue e r (fun _ => false)
    have hs0_0 : readBit s0 0 = false := by
      dsimp only [s0]
      rw [readBit_of_lt _ (by omega : 0 < m), glue_blockEmb_apply]
      rfl
    have hs0_1 : readBit s0 1 = false := by
      dsimp only [s0]
      rw [readBit_of_lt _ (by omega : 1 < m), glue_blockEmb_apply]
      rfl
    have hs0_2 : readBit s0 2 = readBit r 0 := by
      dsimp only [s0]
      rw [readBit_of_lt _ (by omega : 2 < m), glue_blockEmb_apply, dite_eq_left (by dsimp; omega)]
      simp only [Nat.sub_self, readBit_of_lt _ (by omega : 0 < U.1)]
    have hs0_3 : readBit s0 3 = readBit r 1 := by
      dsimp only [s0]
      rw [readBit_of_lt _ (by omega : 3 < m), glue_blockEmb_apply, dite_eq_left (by dsimp; omega)]
      simp only [readBit_of_lt _ (by omega : 1 < U.1)]
    let s1 := GateCode.classicalStep (false, 0, [2]) s0
    have hs1_0 : readBit s1 0 = readBit r 0 := by
      simp [s1, GateCode.readBit_classicalStep, hs0_0, hs0_2, show 0 < m by omega]
    have hs1_1 : readBit s1 1 = false := by simp [s1, GateCode.readBit_classicalStep, hs0_1]
    have hs1_3 : readBit s1 3 = readBit r 1 := by simp [s1, GateCode.readBit_classicalStep, hs0_3]
    let s2 := GateCode.classicalStep (false, 1, [3]) s1
    have hpost_eq : GateCode.classicalRun post s0 = s2 := by
      simp [post, s2, s1]
    rw [hpost_eq]
    exact ⟨by simp [s2, GateCode.readBit_classicalStep, hs1_0],
      by simp [s2, GateCode.readBit_classicalStep, hs1_1, hs1_3, show 1 < m by omega]⟩
  have hprob (i : ℕ) (hi : i < 2) (c : Bool) :
      (wrapInQC y w U).qubitProb y i c = U.qubitProb w i c := by
    rw [QuantumCircuitDesc.qubitProb_eq]; unfold patternProb
    change measureProb (Circuit.run (Circuit.ofCodes m (wrapInQC y w U).2) (inputState m y))
        (patternAt m [(i, c)]) =
      measureProb ψ (patternAt U.1 [(i, c)])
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
    unfold measureProb
    rw [← Finset.filter_mem_eq_of_subset (Finset.subset_univ (patternAt U.1 [(i, c)])),
      Finset.sum_filter]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [glue_comp]
    have hiff : GateCode.classicalRun post (glue e r fun _ => false) ∈ patternAt m [(i, c)] ↔
        r ∈ patternAt U.1 [(i, c)] := by
      simp only [mem_patternAt, List.mem_singleton, forall_eq, show i < m by omega,
        show i < U.1 by omega, true_and]
      rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
      · rw [(hrun_post r).1]
      · rw [(hrun_post r).2]
    exact if_congr hiff rfl rfl
  exact ⟨hprob 0 (by omega) true, hprob 0 (by omega) false, fun b => hprob 1 (by omega) b⟩

private theorem computableInPolyTime_wrapInQC {α : Type} {encIn : α ↪ List Bool}
    {y w : α → List Bool} {U : α → QuantumCircuitDesc}
    (hy : ComputableInPolyTime y encIn encBits)
    (hw : ComputableInPolyTime w encIn encBits)
    (hU : ComputableInPolyTime U encIn encQuantumCircuit) :
    ComputableInPolyTime (fun a => wrapInQC (y a) (w a) (U a)) encIn encQuantumCircuit := by
  have hUw : ComputableInPolyTime (fun a => (U a).1) encIn encUnary :=
    (ComputableInPolyTime.fst encUnary (encList encGateCode)).comp hU
  have hUgs : ComputableInPolyTime (fun a => (U a).2) encIn (encList encGateCode) :=
    (ComputableInPolyTime.snd encUnary (encList encGateCode)).comp hU
  have hylen : ComputableInPolyTime (fun a => (y a).length) encIn encUnary :=
    ComputableInPolyTime.length_bits.comp hy
  have hmU2 : ComputableInPolyTime (fun a => (U a).1 + 2) encIn encUnary := by fun_prop
  have hm : ComputableInPolyTime (fun a => max ((U a).1 + 2) (y a).length) encIn encUnary := by
    have hlt := ComputableInPolyTime.unary_lt.comp (hmU2.prod hylen)
    rw [show (fun a => max ((U a).1 + 2) (y a).length) =
        fun a => if decide ((U a).1 + 2 < (y a).length) then (y a).length else (U a).1 + 2 from
      funext fun a => by
        by_cases h : (U a).1 + 2 < (y a).length <;>
          simp only [decide_eq_true_eq, h, ↓reduceIte]
        · exact max_eq_right h.le
        · exact max_eq_left (Nat.le_of_not_lt h)]
    exact ComputableInPolyTime.ite' hlt hylen hmU2
  have hrange : ComputableInPolyTime (fun a => List.range (max ((U a).1 + 2) (y a).length))
      encIn (encList encUnary) :=
    ComputableInPolyTime.range.comp hm
  have hpred : ComputableInPolyTime (fun p : α × ℕ =>
      (y p.1).getD p.2 false !=
        if p.2 < 2 then false else if p.2 < (U p.1).1 + 2 then (w p.1).getD (p.2 - 2) false
        else false)
      (encPair encIn encUnary) encBool := by
    have hp1 : ComputableInPolyTime (fun p : α × ℕ => p.1) (encPair encIn encUnary) encIn :=
      ComputableInPolyTime.fst encIn encUnary
    have hp2 : ComputableInPolyTime (fun p : α × ℕ => p.2) (encPair encIn encUnary) encUnary :=
      ComputableInPolyTime.snd encIn encUnary
    have hcur := ComputableInPolyTime.bitsGetDWithInput (hy.comp hp1) hp2 false
    have hlt2 := ComputableInPolyTime.unary_lt.comp (hp2.prod (.const 2))
    have hltm := ComputableInPolyTime.unary_lt.comp (hp2.prod (hmU2.comp hp1))
    have hp2m : ComputableInPolyTime (fun p : α × ℕ => p.2 - 2)
        (encPair encIn encUnary) encUnary := by fun_prop
    have hwsub := ComputableInPolyTime.bitsGetDWithInput (hw.comp hp1) hp2m false
    have hinner : ComputableInPolyTime (fun p : α × ℕ =>
        if p.2 < (U p.1).1 + 2 then (w p.1).getD (p.2 - 2) false else false)
        (encPair encIn encUnary) encBool := by
      rw [show (fun p : α × ℕ => if p.2 < (U p.1).1 + 2 then (w p.1).getD (p.2 - 2) false
            else false) =
          fun p => if decide (p.2 < (U p.1).1 + 2) then (w p.1).getD (p.2 - 2) false else false
          from funext fun p => by by_cases h : p.2 < (U p.1).1 + 2 <;> simp [h]]
      exact ComputableInPolyTime.ite' hltm hwsub (.const false)
    have houter : ComputableInPolyTime (fun p : α × ℕ =>
        if p.2 < 2 then false else if p.2 < (U p.1).1 + 2 then (w p.1).getD (p.2 - 2) false
        else false)
        (encPair encIn encUnary) encBool := by
      rw [show (fun p : α × ℕ => if p.2 < 2 then false else if p.2 < (U p.1).1 + 2 then
            (w p.1).getD (p.2 - 2) false else false) =
          fun p => if decide (p.2 < 2) then false else if p.2 < (U p.1).1 + 2 then
            (w p.1).getD (p.2 - 2) false else false
          from funext fun p => by by_cases h : p.2 < 2 <;> simp [h]]
      exact ComputableInPolyTime.ite' hlt2 (.const false) hinner
    exact ComputableInPolyTime.bne hcur houter
  have hS := ComputableInPolyTime.filterWithInput
    (test := fun a q => (y a).getD q false !=
      if q < 2 then false else if q < (U a).1 + 2 then (w a).getD (q - 2) false else false)
    hrange hpred
  have hcopy : ComputableInPolyTime (fun a => copyPrep2 (y a) (w a) (U a).1)
      encIn (encList encGateCode) := by
    have hf : ComputableInPolyTime (fun p : α × ℕ => ((false, p.2, ([] : List ℕ)) : GateCode))
        (encPair encIn encUnary) encGateCode :=
      (ComputableInPolyTime.const (encIn := encPair encIn encUnary) false).prod
        ((ComputableInPolyTime.snd encIn encUnary).prod (.const ([] : List ℕ)))
    simpa [copyPrep2, GateCode.flipCodes, Function.comp_def] using
      ComputableInPolyTime.mapWithInput (f := fun _ q => (false, q, ([] : List ℕ))) hS hf
  have hshift : ComputableInPolyTime (fun a => (U a).2.map (GateCode.shift 2))
      encIn (encList encGateCode) := by
    refine ComputableInPolyTime.mapWithInput hUgs ?_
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
  have h1 := (ComputableInPolyTime.listAppend encGateCode).comp (hcopy.prod hshift)
  have h2 := (ComputableInPolyTime.listAppend encGateCode).comp
    (h1.prod (.const [(false, 0, [2]), (false, 1, [3])]))
  exact hm.prod h2

private abbrev QRedS := Option ((ℕ × (List Bool × List Bool × List Bool)) × ℕ)

private abbrev encQRedS : QRedS ↪ List Bool :=
  encOption (encPair (encPair encUnary (encPair encBits (encPair encBits encBits))) encUnary)

private lemma QicTimeBoundedWithGap_le_of_polyTimeInvertibleReduction_core {α β : Type}
    {encA : α ↪ List Bool} {encB : β ↪ List Bool} (decB : Decoder encB)
    {A : Set α} {B : Set β} (R : PolyTimeInvertibleReduction encA encB A B) :
    ∃ (c_hdr c₀ d₀ C_g d_g : ℕ), 1 ≤ c₀ ∧ 1 ≤ C_g ∧ 1 ≤ d_g ∧
      ∀ (P_A : List Bool) (t : ℕ → ℕ), Monotone t → (∀ m, m + 1 ≤ t m) →
        ∀ (ε : ℝ), 0 < ε → QuantumLConsistent (encA '' A) t ε P_A → ε < 1 / 2 →
        ∀ (t' : ℕ → ℕ),
        (∀ y : List Bool, c₀ * (t (C_g * (y.length + 1) ^ d_g) + 1) *
          (6 * P_A.length + 6 * y.length + 6 * (C_g * (y.length + 1) ^ d_g) +
            6 * t (C_g * (y.length + 1) ^ d_g) + 40) ^ d₀ ≤ t' y.length) →
      ∃ Q : List Bool, Q.length ≤ c_hdr + P_A.length ∧
        QuantumLConsistent (encB '' B) t' ε Q ∧
        ∀ x : α, QuantumDecides t ε P_A (encA x) → QuantumDecides t' ε Q (encB (R.toFun x)) := by
  have hdecB := computableInPolyTime_decodeOpt decB
  have hinv_bits : ComputableInPolyTime
      (fun w : List Bool => Option.elim (decodeOpt decB w) [] fun b => encA (R.invFun b))
      encBits encBits := by
    have hga : ComputableInPolyTime (fun a : α => (encA a : List Bool)) encA encBits :=
      ComputableInPolyTime.of_eq (f := fun a : α => (encA a : List Bool)) fun _ => rfl
    exact ComputableInPolyTime.optionElimWithInput hdecB (.const [])
      ((hga.comp R.computableInPolyTime_invFun).comp (ComputableInPolyTime.snd encBits encB))
  obtain ⟨c_g0, d_g0, hcg_len⟩ := hinv_bits.polyBounded_length.exists_le
  let C_g := max 1 c_g0
  let d_g := max 1 d_g0
  have hcg_ge : ∀ b : β, (encA (R.invFun b)).length ≤ C_g * ((encB b).length + 1) ^ d_g := by
    intro b
    have h0 := hcg_len (encB b)
    have hev : (Option.elim (decodeOpt decB (encB b)) [] fun b' => encA (R.invFun b')) =
        encA (R.invFun b) := by
      simp [(decodeOpt_eq_some_iff decB).mpr rfl]
    rw [hev, encBits_apply] at h0
    exact h0.trans (Nat.mul_le_mul (le_max_right _ _)
      (Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_right _ _)))
  let checkImg : β → Bool := by classical exact fun b => decide (R.toFun (R.invFun b) = b)
  have hchk_poly : ComputableInPolyTime checkImg encB encBool := by
    have hfg := R.computableInPolyTime_toFun.comp R.computableInPolyTime_invFun
    have hfgb : ComputableInPolyTime (fun b => (encB (R.toFun (R.invFun b)) : List Bool))
        encB encBits :=
      (ComputableInPolyTime.of_eq (f := fun b : β => (encB b : List Bool)) fun _ => rfl).comp hfg
    have hbb : ComputableInPolyTime (fun b : β => (encB b : List Bool)) encB encBits :=
      ComputableInPolyTime.of_eq (f := fun b : β => (encB b : List Bool)) fun _ => rfl
    have heq := hfgb.decide_eq' hbb
    rw [show (fun b => decide (encB (R.toFun (R.invFun b)) = encB b)) = checkImg from
      funext fun b => by classical simp [checkImg, encB.injective.eq_iff]] at heq
    exact heq
  let initFn : List Bool × List Bool → QRedS := fun wy =>
    match decodeOpt decB wy.2 with
    | none => some ((0, wy.1, wy.2, []), 0)
    | some b =>
      if checkImg b then some ((2, wy.1, wy.2, encA (R.invFun b)), 1)
      else some ((1, wy.1, wy.2, []), 0)
  let stepFn : QRedS → QRedS
    | some ((2, P, y, w), s) =>
      if (condUniversalTMRunFor P w s).isSome then none else some ((2, P, y, w), s + 1)
    | _ => none
  let finFn : QRedS → List Bool
    | some ((0, _, y, _), _) => encQuantumCircuit (det2C y true false)
    | some ((1, _, y, _), _) => encQuantumCircuit (det2C y false false)
    | some ((2, P, y, w), s) =>
      match condUniversalTMRunFor P w s with
      | some out =>
        match decodeQuantumCircuit? out with
        | some U => encQuantumCircuit (wrapInQC y w U)
        | none => encQuantumCircuit (det2C y false false)
      | none => encQuantumCircuit (det2C y false false)
    | _ => []
  have hinit : ComputableInPolyTime initFn (encPair encBits encBits) encQRedS := by
    let encPY := encPair encBits encBits
    have hP : ComputableInPolyTime (fun wy : List Bool × List Bool => wy.1) encPY encBits :=
      ComputableInPolyTime.fst encBits encBits
    have hy : ComputableInPolyTime (fun wy : List Bool × List Bool => wy.2) encPY encBits :=
      ComputableInPolyTime.snd encBits encBits
    have hnil0 : ComputableInPolyTime (fun _ : List Bool × List Bool => ([] : List Bool))
        encPY encBits :=
      ComputableInPolyTime.const ([] : List Bool)
    have h0 : ComputableInPolyTime (fun _ : List Bool × List Bool => (0 : ℕ)) encPY encUnary :=
      ComputableInPolyTime.const (0 : ℕ)
    have hnone := (ComputableInPolyTime.optionSome _).comp
      ((h0.prod (hP.prod (hy.prod hnil0))).prod h0)
    have hbranch : ComputableInPolyTime (fun p : (List Bool × List Bool) × β =>
        if checkImg p.2 then some ((2, p.1.1, p.1.2, encA (R.invFun p.2)), 1)
        else some ((1, p.1.1, p.1.2, []), 0)) (encPair encPY encB) encQRedS := by
      have hp1 := ComputableInPolyTime.fst encPY encB
      have hp2 := ComputableInPolyTime.snd encPY encB
      have hP' := hP.comp hp1
      have hy' := hy.comp hp1
      have hga : ComputableInPolyTime (fun a : α => (encA a : List Bool)) encA encBits :=
        ComputableInPolyTime.of_eq (f := fun a : α => (encA a : List Bool)) fun _ => rfl
      have hw' := hga.comp (R.computableInPolyTime_invFun.comp hp2)
      have h2' : ComputableInPolyTime (fun _ : (List Bool × List Bool) × β => (2 : ℕ))
          (encPair encPY encB) encUnary := ComputableInPolyTime.const 2
      have h1' : ComputableInPolyTime (fun _ : (List Bool × List Bool) × β => (1 : ℕ))
          (encPair encPY encB) encUnary := ComputableInPolyTime.const 1
      have h0' : ComputableInPolyTime (fun _ : (List Bool × List Bool) × β => (0 : ℕ))
          (encPair encPY encB) encUnary := ComputableInPolyTime.const 0
      have hnil' : ComputableInPolyTime (fun _ : (List Bool × List Bool) × β => ([] : List Bool))
          (encPair encPY encB) encBits := ComputableInPolyTime.const []
      have hb2 := (ComputableInPolyTime.optionSome _).comp
        ((h2'.prod (hP'.prod (hy'.prod hw'))).prod h1')
      have hb1 := (ComputableInPolyTime.optionSome _).comp
        ((h1'.prod (hP'.prod (hy'.prod hnil'))).prod h0')
      exact ComputableInPolyTime.ite' (hchk_poly.comp hp2) hb2 hb1
    have hfn : (fun wy => Option.elim (decodeOpt decB wy.2)
        (some ((0, wy.1, wy.2, []), 0))
        fun b => if checkImg b then some ((2, wy.1, wy.2, encA (R.invFun b)), 1)
          else some ((1, wy.1, wy.2, []), 0)) = initFn := by
      funext wy; simp only [initFn]; cases decodeOpt decB wy.2 <;> rfl
    rw [← hfn]
    exact ComputableInPolyTime.optionElimWithInput (hdecB.comp hy) hnone hbranch
  have hstep : ComputableInPolyTime stepFn encQRedS encQRedS := by
    let encB0 := encPair (encPair encUnary (encPair encBits (encPair encBits encBits))) encUnary
    have htest : ComputableInPolyTime
        (fun a : (ℕ × (List Bool × List Bool × List Bool)) × ℕ =>
          (condUniversalTMRunFor a.1.2.1 a.1.2.2.2 a.2).isSome)
        encB0 encBool := by fun_prop
    have htag2 : ComputableInPolyTime
        (fun a : (ℕ × (List Bool × List Bool × List Bool)) × ℕ => decide (a.1.1 = 2))
        encB0 encBool := by
      have ha1 := (ComputableInPolyTime.fst encUnary
        (encPair encBits (encPair encBits encBits))).comp
        (ComputableInPolyTime.fst _ encUnary)
      exact ha1.decide_eq' (.const 2)
    have hnext : ComputableInPolyTime
        (fun a : (ℕ × (List Bool × List Bool × List Bool)) × ℕ => some (a.1, a.2 + 1))
        encB0 encQRedS := by fun_prop
    have hsome : ComputableInPolyTime
        (fun p : QRedS × ((ℕ × (List Bool × List Bool × List Bool)) × ℕ) =>
          if decide (p.2.1.1 = 2) then
            if (condUniversalTMRunFor p.2.1.2.1 p.2.1.2.2.2 p.2.2).isSome then none
            else some (p.2.1, p.2.2 + 1)
          else none)
        (encPair encQRedS encB0) encQRedS := by
      have hp2 := ComputableInPolyTime.snd encQRedS encB0
      have hsub := ComputableInPolyTime.ite' (htest.comp hp2) (.const none) (hnext.comp hp2)
      exact ComputableInPolyTime.ite' (htag2.comp hp2) hsub (.const none)
    have hfn : (fun s => Option.elim s none fun a =>
        if decide (a.1.1 = 2) then
          if (condUniversalTMRunFor a.1.2.1 a.1.2.2.2 a.2).isSome then none else some (a.1, a.2 + 1)
        else none) = stepFn := by
      funext s
      rcases s with _ | ⟨⟨⟨_ | _ | _ | k, P, y, w⟩, s⟩⟩ <;> rfl
    rw [← hfn]
    exact ComputableInPolyTime.optionElimWithInput ComputableInPolyTime.id' (.const none) hsome
  have hfin : ComputableInPolyTime finFn encQRedS encBits := by
    let encB0 := encPair (encPair encUnary (encPair encBits (encPair encBits encBits))) encUnary
    have hencQC : ComputableInPolyTime
        (fun U : QuantumCircuitDesc => (encQuantumCircuit U : List Bool))
        encQuantumCircuit encBits :=
      ComputableInPolyTime.of_eq (f := fun U : QuantumCircuitDesc => encQuantumCircuit U)
        fun _ => rfl
    have ha221 : ComputableInPolyTime
        (fun a : (ℕ × (List Bool × List Bool × List Bool)) × ℕ => a.1.2.2.1)
        encB0 encBits :=
      (ComputableInPolyTime.fst encBits encBits).comp
        ((ComputableInPolyTime.snd encBits (encPair encBits encBits)).comp
          ((ComputableInPolyTime.snd encUnary _).comp
            (ComputableInPolyTime.fst _ encUnary)))
    have hdet0 := hencQC.comp
      (computableInPolyTime_det2C ha221 (.const true) (.const false))
    have hdetF := hencQC.comp
      (computableInPolyTime_det2C ha221 (.const false) (.const false))
    have hrun : ComputableInPolyTime
        (fun a : (ℕ × (List Bool × List Bool × List Bool)) × ℕ =>
          condUniversalTMRunFor a.1.2.1 a.1.2.2.2 a.2)
        encB0 (encOption encBits) := by fun_prop
    have hwrap : ComputableInPolyTime
        (fun q : ((QRedS × ((ℕ × (List Bool × List Bool × List Bool)) × ℕ)) × List Bool) ×
            QuantumCircuitDesc =>
          encQuantumCircuit (wrapInQC q.1.1.2.1.2.2.1 q.1.1.2.1.2.2.2 q.2))
        (encPair (encPair (encPair encQRedS encB0) encBits) encQuantumCircuit) encBits := by
      have qp1 := ComputableInPolyTime.fst (encPair (encPair encQRedS encB0) encBits)
        encQuantumCircuit
      have qp2 := ComputableInPolyTime.snd (encPair (encPair encQRedS encB0) encBits)
        encQuantumCircuit
      have q11 := ComputableInPolyTime.fst (encPair encQRedS encB0) encBits |>.comp qp1
      have qb0 := ComputableInPolyTime.snd encQRedS encB0 |>.comp q11
      have qy := ComputableInPolyTime.fst encBits encBits |>.comp
        ((ComputableInPolyTime.snd encBits (encPair encBits encBits)).comp
          ((ComputableInPolyTime.snd encUnary _).comp
            (ComputableInPolyTime.fst _ encUnary |>.comp qb0)))
      have qw := ComputableInPolyTime.snd encBits encBits |>.comp
        ((ComputableInPolyTime.snd encBits (encPair encBits encBits)).comp
          ((ComputableInPolyTime.snd encUnary _).comp
            (ComputableInPolyTime.fst _ encUnary |>.comp qb0)))
      exact hencQC.comp (computableInPolyTime_wrapInQC qy qw qp2)
    have hdecU := ComputableInPolyTime.optionElimWithInput
      (body := fun (p : (QRedS × ((ℕ × (List Bool × List Bool × List Bool)) × ℕ)) × List Bool)
          (U : QuantumCircuitDesc) =>
        encQuantumCircuit (wrapInQC p.1.2.1.2.2.1 p.1.2.1.2.2.2 U))
      (computableInPolyTime_decodeQuantumCircuit?.comp
        (ComputableInPolyTime.snd (encPair encQRedS encB0) encBits))
      (hdetF.comp (ComputableInPolyTime.snd encQRedS encB0 |>.comp
        (ComputableInPolyTime.fst (encPair encQRedS encB0) encBits)))
      hwrap
    have hrunE := ComputableInPolyTime.optionElimWithInput
      (body := fun (p : QRedS × ((ℕ × (List Bool × List Bool × List Bool)) × ℕ))
          (out : List Bool) =>
        Option.elim (decodeQuantumCircuit? out)
          (encQuantumCircuit (det2C p.2.1.2.2.1 false false))
          fun U => encQuantumCircuit (wrapInQC p.2.1.2.2.1 p.2.1.2.2.2 U))
      (hrun.comp (ComputableInPolyTime.snd encQRedS encB0))
      (hdetF.comp (ComputableInPolyTime.snd encQRedS encB0))
      hdecU
    have hp2 := ComputableInPolyTime.snd encQRedS encB0
    have htag0 : ComputableInPolyTime
        (fun p : QRedS × ((ℕ × (List Bool × List Bool × List Bool)) × ℕ) =>
          decide (p.2.1.1 = 0))
        (encPair encQRedS encB0) encBool :=
      ((ComputableInPolyTime.fst encUnary _).comp
        ((ComputableInPolyTime.fst _ encUnary).comp hp2)).decide_eq' (.const 0)
    have htag1 : ComputableInPolyTime
        (fun p : QRedS × ((ℕ × (List Bool × List Bool × List Bool)) × ℕ) =>
          decide (p.2.1.1 = 1))
        (encPair encQRedS encB0) encBool :=
      ((ComputableInPolyTime.fst encUnary _).comp
        ((ComputableInPolyTime.fst _ encUnary).comp hp2)).decide_eq' (.const 1)
    have htag2 : ComputableInPolyTime
        (fun p : QRedS × ((ℕ × (List Bool × List Bool × List Bool)) × ℕ) =>
          decide (p.2.1.1 = 2))
        (encPair encQRedS encB0) encBool :=
      ((ComputableInPolyTime.fst encUnary _).comp
        ((ComputableInPolyTime.fst _ encUnary).comp hp2)).decide_eq' (.const 2)
    have hb2 := ComputableInPolyTime.ite' htag2 hrunE (.const ([] : List Bool))
    have hb1 := ComputableInPolyTime.ite' htag1 (hdetF.comp hp2) hb2
    have hsome := ComputableInPolyTime.ite' htag0 (hdet0.comp hp2) hb1
    have hfn : (fun s => Option.elim s ([] : List Bool) fun a =>
        if decide (a.1.1 = 0) then encQuantumCircuit (det2C a.1.2.2.1 true false)
        else if decide (a.1.1 = 1) then encQuantumCircuit (det2C a.1.2.2.1 false false)
        else if decide (a.1.1 = 2) then
          Option.elim (condUniversalTMRunFor a.1.2.1 a.1.2.2.2 a.2)
            (encQuantumCircuit (det2C a.1.2.2.1 false false))
            fun out => Option.elim (decodeQuantumCircuit? out)
              (encQuantumCircuit (det2C a.1.2.2.1 false false))
              fun U => encQuantumCircuit (wrapInQC a.1.2.2.1 a.1.2.2.2 U)
        else []) = finFn := by
      funext s
      rcases s with _ | ⟨⟨⟨_ | _ | _ | k, P, y, w⟩, s⟩⟩
      · rfl
      · rfl
      · rfl
      · cases hrun' : condUniversalTMRunFor P w s with
        | none => simp [finFn, hrun']
        | some out => cases hdec' : decodeQuantumCircuit? out <;> simp [finFn, hrun', hdec']
      · rfl
    rw [← hfn]
    exact ComputableInPolyTime.optionElimWithInput ComputableInPolyTime.id' (.const []) hsome
  obtain ⟨k_tm, State, _, tm, c₀, d₀, hiter, -⟩ := exists_partial_iterateWhile hinit hstep hfin
  let _instF : Fintype State := Fintype.ofFinite State
  let hdr := redHdr tm
  refine ⟨hdr.length, max 1 c₀, d₀, C_g, d_g, le_max_left _ _, le_max_left _ _, le_max_left _ _,
    fun P_A t ht_mono ht_ge ε hε hPcons hε_lt t' ht'_bound => ?_⟩
  let Q := hdr ++ P_A
  have hQlen : Q.length ≤ hdr.length + P_A.length := by simp [Q]
  refine ⟨Q, hQlen, ?_, ?_⟩
  · intro y
    have ht_bound_y : c₀ * (t (C_g * (y.length + 1) ^ d_g) + 1) *
        (6 * P_A.length + 6 * y.length + 6 * (C_g * (y.length + 1) ^ d_g) +
          6 * t (C_g * (y.length + 1) ^ d_g) + 40) ^ d₀ ≤ t' y.length :=
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (le_max_right 1 c₀))).trans (ht'_bound y)
    cases hopt : decodeOpt decB y with
    | none =>
      have hinit_eq : initFn (P_A, y) = some ((0, P_A, y, []), 0) := by
        simp [initFn, hopt]
      have hl : ∀ m ≤ 0, (encQRedS (stepFn^[m] (initFn (P_A, y)))).length ≤
          4 * P_A.length + 4 * y.length + 2 * (C_g * (y.length + 1) ^ d_g) +
            t (C_g * (y.length + 1) ^ d_g) + 35 := by
        intro m hm; obtain rfl : m = 0 := by omega
        rw [Function.iterate_zero_apply, hinit_eq]
        simp only [encQRedS, encOption_some, encPair_apply, encUnary_apply, encBits_apply,
          List.length_cons, List.length_append, length_frame, List.length_replicate,
          List.length_nil]
        omega
      have hc := hiter (P_A, y) 0 _ hl (fun _ hm => by omega)
        (by rw [Function.iterate_one, hinit_eq]; rfl)
      rw [Function.iterate_zero_apply, hinit_eq] at hc
      dsimp only [finFn] at hc
      have htm_le : c₀ * (0 + 1) *
          (4 * P_A.length + 4 * y.length + 2 * (C_g * (y.length + 1) ^ d_g) +
            t (C_g * (y.length + 1) ^ d_g) + 35 +
            (encPair encBits encBits (P_A, y)).length + 1) ^ d₀ ≤ t' y.length := by
        have hin : (encPair encBits encBits (P_A, y)).length ≤
            2 * P_A.length + y.length + 2 := by
          simp [encPair_apply, length_frame]; omega
        have hc1 : c₀ * 1 ≤ c₀ * (t (C_g * (y.length + 1) ^ d_g) + 1) :=
          Nat.mul_le_mul_left c₀ (Nat.succ_pos _)
        have hc2 : (4 * P_A.length + 4 * y.length + 2 * (C_g * (y.length + 1) ^ d_g) +
            t (C_g * (y.length + 1) ^ d_g) + 35 +
            (encPair encBits encBits (P_A, y)).length + 1) ^ d₀ ≤
            (6 * P_A.length + 6 * y.length + 6 * (C_g * (y.length + 1) ^ d_g) +
              6 * t (C_g * (y.length + 1) ^ d_g) + 40) ^ d₀ :=
          Nat.pow_le_pow_left (by omega) d₀
        exact (Nat.mul_le_mul hc1 hc2).trans ht_bound_y
      have hc' : tm.ComputesInTimeAndSpace (encPair encBits encBits (P_A, y))
          (encBits (encQuantumCircuit (det2C y true false))) (t' y.length) _ :=
        ⟨hc.1, hc.2.1.mono htm_le, hc.2.2⟩
      have hmem : encQuantumCircuit (det2C y true false) ∈
          condUniversalTMRunFor Q y (t' y.length) := by
        rw [condUniversalTMRunFor_redHdr]
        simpa [encBits_apply, Q] using
          (Turing.MultiTapeTM.mem_runFor_iff tm).mpr (hc'.runFrom_of_le le_rfl)
      obtain ⟨hp0, hp1⟩ := det2C_qubitProb y true false
      refine ⟨det2C y true false, ⟨_, hmem, decodeQuantumCircuit?_enc _, det2C_wellFormed y _ _⟩,
        Or.inl (by rw [hp0]; linarith), fun _ => ?_⟩
      have hny : y ∉ encB '' B := by
        rintro ⟨b, _, hb⟩
        have hsome := (decodeOpt_eq_some_iff decB).mpr hb
        rw [hopt] at hsome
        cases hsome
      simp [charBit_of_not_mem hny, hp1]; linarith
    | some b =>
      have hyb : encB b = y := (decodeOpt_eq_some_iff decB).mp hopt
      by_cases hchk : checkImg b = true
      · let a := R.invFun b
        let w := encA a
        have hfab : R.toFun a = b := by
          simpa [checkImg] using hchk
        have hw_le : w.length ≤ C_g * (y.length + 1) ^ d_g := by
          simpa [w, a, hyb] using hcg_ge b
        obtain ⟨Uw, ⟨out_w, hout_w, hdec_w, hwf_w⟩, h1_w, h2_w⟩ := hPcons w
        have ht_w_pos : 1 ≤ t w.length := by have := ht_ge w.length; omega
        have ht_w_le : t w.length ≤ t (C_g * (y.length + 1) ^ d_g) := ht_mono hw_le
        have hRw : ∃ s ≥ 1, (condUniversalTMRunFor P_A w s).isSome :=
          ⟨t w.length, ht_w_pos, Option.isSome_iff_exists.mpr ⟨out_w, hout_w⟩⟩
        have hfind := Nat.find_spec hRw
        have hfind_le : Nat.find hRw ≤ t w.length :=
          Nat.find_le ⟨ht_w_pos, Option.isSome_iff_exists.mpr ⟨out_w, hout_w⟩⟩
        have hfind_eq : condUniversalTMRunFor P_A w (Nat.find hRw) = some out_w := by
          obtain ⟨out', hout'⟩ := Option.isSome_iff_exists.mp hfind.2
          have hout'_t := condUniversalTMRunFor_mono P_A w hfind_le hout'
          rw [hout', Option.some.inj (hout'_t.symm.trans hout_w)]
        let r_w := Nat.find hRw - 1
        have hinit_eq : initFn (P_A, y) = some ((2, P_A, y, w), 1) := by
          simp [initFn, hopt, hchk, w, a]
        have hstep_n : ∀ m ≤ r_w, stepFn^[m] (initFn (P_A, y)) = some ((2, P_A, y, w), m + 1) := by
          intro m hm
          induction m with
          | zero => simp [hinit_eq]
          | succ m ih =>
            rw [Function.iterate_succ_apply', ih (by omega)]
            have hnot := Nat.find_min hRw (show m + 1 < Nat.find hRw by omega)
            have hf : (condUniversalTMRunFor P_A w (m + 1)).isSome = false := by
              cases hb' : (condUniversalTMRunFor P_A w (m + 1)).isSome
              · rfl
              · exact absurd ⟨by omega, hb'⟩ hnot
            simp [stepFn, hf]
        have hne_nil : ∀ m < r_w, encQRedS (stepFn^[m + 1] (initFn (P_A, y))) ≠ [] := by
          intro m hm
          rw [Function.iterate_succ_apply', hstep_n m (by omega)]
          have hnot := Nat.find_min hRw (show m + 1 < Nat.find hRw by omega)
          have hf : (condUniversalTMRunFor P_A w (m + 1)).isSome = false := by
            cases hb' : (condUniversalTMRunFor P_A w (m + 1)).isSome
            · rfl
            · exact absurd ⟨by omega, hb'⟩ hnot
          simp [stepFn, hf, encQRedS]
        have hnil_r : encQRedS (stepFn^[r_w + 1] (initFn (P_A, y))) = [] := by
          rw [Function.iterate_succ_apply', hstep_n r_w le_rfl]
          dsimp only [stepFn, r_w]
          rw [Nat.sub_add_cancel hfind.1]
          simp [hfind.2, encQRedS]
        have hl : ∀ m ≤ r_w, (encQRedS (stepFn^[m] (initFn (P_A, y)))).length ≤
            4 * P_A.length + 4 * y.length + 2 * (C_g * (y.length + 1) ^ d_g) +
              t (C_g * (y.length + 1) ^ d_g) + 35 := by
          intro m hm
          rw [hstep_n m hm]
          simp only [encQRedS, encOption_some, encPair_apply, encUnary_apply, encBits_apply,
            List.length_cons, List.length_append, length_frame, List.length_replicate]
          omega
        have hc := hiter (P_A, y) r_w _ hl hne_nil hnil_r
        rw [hstep_n r_w le_rfl, Nat.sub_add_cancel hfind.1] at hc
        have hfin_eval : finFn (some ((2, P_A, y, w), Nat.find hRw)) =
            encQuantumCircuit (wrapInQC y w Uw) := by
          simp [finFn, hfind_eq, hdec_w]
        rw [hfin_eval] at hc
        have htm_le : c₀ * (r_w + 1) *
            (4 * P_A.length + 4 * y.length + 2 * (C_g * (y.length + 1) ^ d_g) +
              t (C_g * (y.length + 1) ^ d_g) + 35 +
              (encPair encBits encBits (P_A, y)).length + 1) ^ d₀ ≤ t' y.length := by
          have hr_le : r_w + 1 ≤ t (C_g * (y.length + 1) ^ d_g) + 1 := by
            dsimp [r_w]; omega
          have hin : (encPair encBits encBits (P_A, y)).length ≤
              2 * P_A.length + y.length + 2 := by
            simp [encPair_apply, length_frame]; omega
          have hc1 := Nat.mul_le_mul_left c₀ hr_le
          have hc2 := Nat.pow_le_pow_left (show 4 * P_A.length + 4 * y.length +
            2 * (C_g * (y.length + 1) ^ d_g) + t (C_g * (y.length + 1) ^ d_g) + 35 +
            (encPair encBits encBits (P_A, y)).length + 1 ≤
            6 * P_A.length + 6 * y.length + 6 * (C_g * (y.length + 1) ^ d_g) +
              6 * t (C_g * (y.length + 1) ^ d_g) + 40 by omega) d₀
          exact (Nat.mul_le_mul hc1 hc2).trans ht_bound_y
        have hc' : tm.ComputesInTimeAndSpace (encPair encBits encBits (P_A, y))
            (encBits (encQuantumCircuit (wrapInQC y w Uw))) (t' y.length) _ :=
          ⟨hc.1, hc.2.1.mono (by rwa [show r_w + 1 = Nat.find hRw by dsimp [r_w]; omega] at htm_le),
            hc.2.2⟩
        have hmem : encQuantumCircuit (wrapInQC y w Uw) ∈
            condUniversalTMRunFor Q y (t' y.length) := by
          rw [condUniversalTMRunFor_redHdr]
          simpa [encBits_apply, Q] using
            (Turing.MultiTapeTM.mem_runFor_iff tm).mpr (hc'.runFrom_of_le le_rfl)
        obtain ⟨hp0t, hp0f, hp1⟩ := wrapInQC_qubitProbs hwf_w
        refine ⟨wrapInQC y w Uw,
          ⟨_, hmem, decodeQuantumCircuit?_enc _, wrapInQC_wellFormed hwf_w⟩, ?_, ?_⟩
        · rcases h1_w with ht | hf
          · exact Or.inl (hp0t ▸ ht)
          · exact Or.inr (hp0f ▸ hf)
        · intro hknow
          rw [hp0t] at hknow
          have hcb : charBit (encB '' B) y = charBit (encA '' A) w := by
            have hiff : y ∈ encB '' B ↔ w ∈ encA '' A := by
              have hbB : y ∈ encB '' B ↔ b ∈ B := by
                rw [← hyb]
                exact ⟨fun ⟨b', hb', heq⟩ => encB.injective heq ▸ hb', fun hb' => ⟨b, hb', rfl⟩⟩
              have haA : w ∈ encA '' A ↔ a ∈ A :=
                ⟨fun ⟨a', ha', heq⟩ => encA.injective heq ▸ ha', fun ha' => ⟨a, ha', rfl⟩⟩
              rw [hbB, haA, R.mem_iff a, hfab]
            by_cases hyB : y ∈ encB '' B
            · have hwA : w ∈ encA '' A := hiff.mp hyB
              simp [charBit_of_mem hyB, charBit_of_mem hwA]
            · have hwA : w ∉ encA '' A := fun h => hyB (hiff.mpr h)
              simp [charBit_of_not_mem hyB, charBit_of_not_mem hwA]
          rw [hcb, hp1]
          exact h2_w hknow
      · have hinit_eq : initFn (P_A, y) = some ((1, P_A, y, []), 0) := by
          simp [initFn, hopt, hchk]
        have hl : ∀ m ≤ 0, (encQRedS (stepFn^[m] (initFn (P_A, y)))).length ≤
            4 * P_A.length + 4 * y.length + 2 * (C_g * (y.length + 1) ^ d_g) +
              t (C_g * (y.length + 1) ^ d_g) + 35 := by
          intro m hm; obtain rfl : m = 0 := by omega
          rw [Function.iterate_zero_apply, hinit_eq]
          simp only [encQRedS, encOption_some, encPair_apply, encUnary_apply, encBits_apply,
            List.length_cons, List.length_append, length_frame, List.length_replicate,
            List.length_nil]
          omega
        have hc := hiter (P_A, y) 0 _ hl (fun _ hm => by omega)
          (by rw [Function.iterate_one, hinit_eq]; rfl)
        rw [Function.iterate_zero_apply, hinit_eq] at hc
        dsimp only [finFn] at hc
        have htm_le : c₀ * (0 + 1) *
            (4 * P_A.length + 4 * y.length + 2 * (C_g * (y.length + 1) ^ d_g) +
              t (C_g * (y.length + 1) ^ d_g) + 35 +
              (encPair encBits encBits (P_A, y)).length + 1) ^ d₀ ≤ t' y.length := by
          have hin : (encPair encBits encBits (P_A, y)).length ≤
              2 * P_A.length + y.length + 2 := by
            simp [encPair_apply, length_frame]; omega
          have hc1 : c₀ * 1 ≤ c₀ * (t (C_g * (y.length + 1) ^ d_g) + 1) :=
            Nat.mul_le_mul_left c₀ (Nat.succ_pos _)
          have hc2 := Nat.pow_le_pow_left (show 4 * P_A.length + 4 * y.length +
            2 * (C_g * (y.length + 1) ^ d_g) + t (C_g * (y.length + 1) ^ d_g) + 35 +
            (encPair encBits encBits (P_A, y)).length + 1 ≤
            6 * P_A.length + 6 * y.length + 6 * (C_g * (y.length + 1) ^ d_g) +
              6 * t (C_g * (y.length + 1) ^ d_g) + 40 by omega) d₀
          exact (Nat.mul_le_mul hc1 hc2).trans ht_bound_y
        have hc' : tm.ComputesInTimeAndSpace (encPair encBits encBits (P_A, y))
            (encBits (encQuantumCircuit (det2C y false false))) (t' y.length) _ :=
          ⟨hc.1, hc.2.1.mono htm_le, hc.2.2⟩
        have hmem : encQuantumCircuit (det2C y false false) ∈
            condUniversalTMRunFor Q y (t' y.length) := by
          rw [condUniversalTMRunFor_redHdr]
          simpa [encBits_apply, Q] using
            (Turing.MultiTapeTM.mem_runFor_iff tm).mpr (hc'.runFrom_of_le le_rfl)
        obtain ⟨hp0, _⟩ := det2C_qubitProb y false false
        refine ⟨det2C y false false, ⟨_, hmem, decodeQuantumCircuit?_enc _, det2C_wellFormed y _ _⟩,
          Or.inr (by rw [hp0]; linarith), fun hknow => ?_⟩
        exfalso
        have hpart := (det2C y false false).qubitProb_true_add_false y
          (det2C_wellFormed y false false).1
        linarith
  · intro x ⟨Ux, ⟨out_x, hout_x, hdec_x, hwf_x⟩, hacc_x⟩
    let y := encB (R.toFun x)
    let w := encA x
    have ht_bound_y : c₀ * (t (C_g * (y.length + 1) ^ d_g) + 1) *
        (6 * P_A.length + 6 * y.length + 6 * (C_g * (y.length + 1) ^ d_g) +
          6 * t (C_g * (y.length + 1) ^ d_g) + 40) ^ d₀ ≤ t' y.length :=
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (le_max_right 1 c₀))).trans (ht'_bound y)
    have hopt : decodeOpt decB y = some (R.toFun x) := (decodeOpt_eq_some_iff decB).mpr rfl
    have hchk : checkImg (R.toFun x) = true := by classical simp [checkImg, R.left_inv]
    have hw_eq : encA (R.invFun (R.toFun x)) = w := by simp [R.left_inv, w]
    have hw_le : w.length ≤ C_g * (y.length + 1) ^ d_g := by
      simpa [hw_eq, y] using hcg_ge (R.toFun x)
    have ht_w_pos : 1 ≤ t w.length := by have := ht_ge w.length; omega
    have ht_w_le : t w.length ≤ t (C_g * (y.length + 1) ^ d_g) := ht_mono hw_le
    have hRw : ∃ s ≥ 1, (condUniversalTMRunFor P_A w s).isSome :=
      ⟨t w.length, ht_w_pos, Option.isSome_iff_exists.mpr ⟨out_x, hout_x⟩⟩
    have hfind := Nat.find_spec hRw
    have hfind_le : Nat.find hRw ≤ t w.length :=
      Nat.find_le ⟨ht_w_pos, Option.isSome_iff_exists.mpr ⟨out_x, hout_x⟩⟩
    have hfind_eq : condUniversalTMRunFor P_A w (Nat.find hRw) = some out_x := by
      obtain ⟨out', hout'⟩ := Option.isSome_iff_exists.mp hfind.2
      have hout'_t := condUniversalTMRunFor_mono P_A w hfind_le hout'
      rw [hout', Option.some.inj (hout'_t.symm.trans hout_x)]
    let r_w := Nat.find hRw - 1
    have hinit_eq : initFn (P_A, y) = some ((2, P_A, y, w), 1) := by
      simp [initFn, hopt, hchk, hw_eq]
    have hstep_n : ∀ m ≤ r_w, stepFn^[m] (initFn (P_A, y)) = some ((2, P_A, y, w), m + 1) := by
      intro m hm
      induction m with
      | zero => simp [hinit_eq]
      | succ m ih =>
        rw [Function.iterate_succ_apply', ih (by omega)]
        have hnot := Nat.find_min hRw (show m + 1 < Nat.find hRw by omega)
        have hf : (condUniversalTMRunFor P_A w (m + 1)).isSome = false := by
          cases hb' : (condUniversalTMRunFor P_A w (m + 1)).isSome
          · rfl
          · exact absurd ⟨by omega, hb'⟩ hnot
        simp [stepFn, hf]
    have hne_nil : ∀ m < r_w, encQRedS (stepFn^[m + 1] (initFn (P_A, y))) ≠ [] := by
      intro m hm
      rw [Function.iterate_succ_apply', hstep_n m (by omega)]
      have hnot := Nat.find_min hRw (show m + 1 < Nat.find hRw by omega)
      have hf : (condUniversalTMRunFor P_A w (m + 1)).isSome = false := by
        cases hb' : (condUniversalTMRunFor P_A w (m + 1)).isSome
        · rfl
        · exact absurd ⟨by omega, hb'⟩ hnot
      simp [stepFn, hf, encQRedS]
    have hnil_r : encQRedS (stepFn^[r_w + 1] (initFn (P_A, y))) = [] := by
      rw [Function.iterate_succ_apply', hstep_n r_w le_rfl]
      dsimp only [stepFn, r_w]
      rw [Nat.sub_add_cancel hfind.1]
      simp [hfind.2, encQRedS]
    have hl : ∀ m ≤ r_w, (encQRedS (stepFn^[m] (initFn (P_A, y)))).length ≤
        4 * P_A.length + 4 * y.length + 2 * (C_g * (y.length + 1) ^ d_g) +
          t (C_g * (y.length + 1) ^ d_g) + 35 := by
      intro m hm
      rw [hstep_n m hm]
      simp only [encQRedS, encOption_some, encPair_apply, encUnary_apply, encBits_apply,
        List.length_cons, List.length_append, length_frame, List.length_replicate]
      omega
    have hc := hiter (P_A, y) r_w _ hl hne_nil hnil_r
    rw [hstep_n r_w le_rfl, Nat.sub_add_cancel hfind.1] at hc
    have hfin_eval : finFn (some ((2, P_A, y, w), Nat.find hRw)) =
        encQuantumCircuit (wrapInQC y w Ux) := by
      simp [finFn, hfind_eq, hdec_x]
    rw [hfin_eval] at hc
    have htm_le : c₀ * (r_w + 1) *
        (4 * P_A.length + 4 * y.length + 2 * (C_g * (y.length + 1) ^ d_g) +
          t (C_g * (y.length + 1) ^ d_g) + 35 +
          (encPair encBits encBits (P_A, y)).length + 1) ^ d₀ ≤ t' y.length := by
      have hr_le : r_w + 1 ≤ t (C_g * (y.length + 1) ^ d_g) + 1 := by dsimp [r_w]; omega
      have hin : (encPair encBits encBits (P_A, y)).length ≤ 2 * P_A.length + y.length + 2 := by
        simp [encPair_apply, length_frame]; omega
      have hc1 := Nat.mul_le_mul_left c₀ hr_le
      have hc2 := Nat.pow_le_pow_left (show 4 * P_A.length + 4 * y.length +
        2 * (C_g * (y.length + 1) ^ d_g) + t (C_g * (y.length + 1) ^ d_g) + 35 +
        (encPair encBits encBits (P_A, y)).length + 1 ≤
        6 * P_A.length + 6 * y.length + 6 * (C_g * (y.length + 1) ^ d_g) +
          6 * t (C_g * (y.length + 1) ^ d_g) + 40 by omega) d₀
      exact (Nat.mul_le_mul hc1 hc2).trans ht_bound_y
    have hc' : tm.ComputesInTimeAndSpace (encPair encBits encBits (P_A, y))
        (encBits (encQuantumCircuit (wrapInQC y w Ux))) (t' y.length) _ :=
      ⟨hc.1, hc.2.1.mono (by rwa [show r_w + 1 = Nat.find hRw by dsimp [r_w]; omega] at htm_le),
        hc.2.2⟩
    have hmem : encQuantumCircuit (wrapInQC y w Ux) ∈ condUniversalTMRunFor Q y (t' y.length) := by
      rw [condUniversalTMRunFor_redHdr]
      simpa [encBits_apply, Q] using
        (Turing.MultiTapeTM.mem_runFor_iff tm).mpr (hc'.runFrom_of_le le_rfl)
    obtain ⟨hp0t, _, _⟩ := wrapInQC_qubitProbs hwf_x
    exact ⟨wrapInQC y w Ux, ⟨_, hmem, decodeQuantumCircuit?_enc _, wrapInQC_wellFormed hwf_x⟩,
      hp0t ▸ hacc_x⟩

/-- **Lemma 4, Part 2 (`lem:easytoeasyhardtohard`)**: If `R : PolyTimeInvertibleReduction` is a
1-1 polynomial-time invertible reduction from `A` to `B` with exact total decoder `decB` on
`encB`, then for any monotone `t` with `∀ m, m + 1 ≤ t m`, quantum instance complexity transfers:
`Qic^{t'}(encB (f x) : encB '' B) ≤ Qic^t(encA x : encA '' A) + c`. -/
theorem QicTimeBounded_le_of_polyTimeInvertibleReduction {α β : Type}
    {encA : α ↪ List Bool} {encB : β ↪ List Bool} (decB : Decoder encB)
    {A : Set α} {B : Set β} (R : PolyTimeInvertibleReduction encA encB A B) :
    ∃ c C_g d_g C D : ℕ, 1 ≤ C_g ∧ 1 ≤ d_g ∧
      ∀ (t : ℕ → ℕ), Monotone t → (∀ m, m + 1 ≤ t m) → ∀ x : α,
        QicTimeBounded (encB '' B)
          (fun m => C * (t (C_g * (m + 1) ^ d_g) + (encB (R.toFun x)).length + m + 1) ^ D)
          (encB (R.toFun x)) ≤ QicTimeBounded (encA '' A) t (encA x) + c := by
  obtain ⟨c_len, C_len, d_len, hlen⟩ := QicTimeBounded_le_length_add
  obtain ⟨c_hdr, c₀', d₀, C_g, d_g, _hc01, hCg1, hdg1, hcore⟩ :=
    QicTimeBoundedWithGap_le_of_polyTimeInvertibleReduction_core decB R
  let C_sim := c₀' * (6 * c_len + 6 * C_g + 58) ^ d₀
  let C_out := max C_len C_sim
  let D_out := max d_len (d_g * d₀ + 1)
  refine ⟨max c_len c_hdr, C_g, d_g, C_out, D_out, hCg1, hdg1, fun t ht_mono ht_ge x => ?_⟩
  let L_x := (encB (R.toFun x)).length
  let t' : ℕ → ℕ := fun m => C_out * (t (C_g * (m + 1) ^ d_g) + L_x + m + 1) ^ D_out
  have hlen_bound : QicTimeBounded (encB '' B) t' (encB (R.toFun x)) ≤ L_x + c_len := by
    refine (QicTimeBounded_anti_time (fun m => ?_) (encB (R.toFun x))).trans
      (hlen (encB '' B) (fun m => m + 1) (encB (R.toFun x)) fun n => le_rfl)
    have hm1 : (m + 1) + L_x + 1 ≤ t (C_g * (m + 1) ^ d_g) + L_x + m + 1 := by
      have h1 := ht_ge (C_g * (m + 1) ^ d_g)
      omega
    exact Nat.mul_le_mul (le_max_left _ _)
      ((Nat.pow_le_pow_left hm1 d_len).trans (Nat.pow_le_pow_right (by omega) (le_max_left _ _)))
  by_cases htop : QicTimeBounded (encA '' A) t (encA x) = ⊤
  · rw [htop]; exact le_top
  obtain ⟨k, hk_eq⟩ := Option.ne_none_iff_exists'.mp htop
  change QicTimeBounded (encA '' A) t (encA x) = ↑k at hk_eq
  by_cases hk_big : L_x + c_len ≤ k
  · calc QicTimeBounded (encB '' B) t' (encB (R.toFun x))
        ≤ L_x + c_len := hlen_bound
      _ ≤ k := by exact_mod_cast hk_big
      _ ≤ k + max c_len c_hdr := by exact_mod_cast Nat.le_add_right k (max c_len c_hdr)
      _ = QicTimeBounded (encA '' A) t (encA x) + ↑(max c_len c_hdr) := by rw [hk_eq]
  · have hk_lt : k < L_x + c_len := Nat.lt_of_not_ge hk_big
    obtain ⟨P_A, ε, hPlen_le, hε, hPcons, hPdec⟩ :=
      QicTimeBounded_le_natCast_iff.mp (le_of_eq hk_eq)
    have hPlen : P_A.length ≤ L_x + c_len := hPlen_le.trans hk_lt.le
    have hε_lt : ε < 1 / 2 := by
      obtain ⟨Ux, ⟨_, _, _, hwf_x⟩, haccx⟩ := hPdec
      have hsum := Ux.qubitProb_true_add_false (encA x) hwf_x.1
      have hnn : 0 ≤ Ux.qubitProb (encA x) 0 false := patternProb_nonneg _ _ _ _
      linarith
    have ht'_bound (y : List Bool) :
        c₀' * (t (C_g * (y.length + 1) ^ d_g) + 1) *
          (6 * P_A.length + 6 * y.length + 6 * (C_g * (y.length + 1) ^ d_g) +
            6 * t (C_g * (y.length + 1) ^ d_g) + 40) ^ d₀ ≤ t' y.length := by
      set B := t (C_g * (y.length + 1) ^ d_g) + L_x + y.length + 1
      have hB_pos : 1 ≤ B := by omega
      have hB_pow : B ≤ B ^ d_g := Nat.le_self_pow (by omega) B
      have hcg_B : C_g * (y.length + 1) ^ d_g ≤ C_g * B ^ d_g :=
        Nat.mul_le_mul_left C_g (Nat.pow_le_pow_left (by omega) d_g)
      have ht_B : t (C_g * (y.length + 1) ^ d_g) + 1 ≤ B := by omega
      have hyB : y.length ≤ B ^ d_g := (show y.length ≤ B by omega).trans hB_pow
      have htB2 : t (C_g * (y.length + 1) ^ d_g) ≤ B ^ d_g :=
        (show t (C_g * (y.length + 1) ^ d_g) ≤ B by omega).trans hB_pow
      have h1B : 1 ≤ B ^ d_g := hB_pos.trans hB_pow
      have hp_B : P_A.length ≤ (c_len + 1) * B := by
        calc P_A.length ≤ L_x + c_len := hPlen
          _ ≤ B + c_len * B := Nat.add_le_add (by omega) (Nat.le_mul_of_pos_right c_len hB_pos)
          _ = (c_len + 1) * B := by ring
      have hp2 : P_A.length ≤ (c_len + 1) * B ^ d_g :=
        hp_B.trans (Nat.mul_le_mul_left _ hB_pow)
      have hb_base : 6 * P_A.length + 6 * y.length + 6 * (C_g * (y.length + 1) ^ d_g) +
          6 * t (C_g * (y.length + 1) ^ d_g) + 40 ≤ (6 * c_len + 6 * C_g + 58) * B ^ d_g := by
        calc 6 * P_A.length + 6 * y.length + 6 * (C_g * (y.length + 1) ^ d_g) +
              6 * t (C_g * (y.length + 1) ^ d_g) + 40
            ≤ 6 * ((c_len + 1) * B ^ d_g) + 6 * B ^ d_g + 6 * (C_g * B ^ d_g) +
              6 * B ^ d_g + 40 * B ^ d_g := by omega
          _ = (6 * c_len + 6 * C_g + 58) * B ^ d_g := by ring
      have hpow : ((6 * c_len + 6 * C_g + 58) * B ^ d_g) ^ d₀ =
          (6 * c_len + 6 * C_g + 58) ^ d₀ * B ^ (d_g * d₀) := by
        rw [Nat.mul_pow, ← Nat.pow_mul]
      calc c₀' * (t (C_g * (y.length + 1) ^ d_g) + 1) *
            (6 * P_A.length + 6 * y.length + 6 * (C_g * (y.length + 1) ^ d_g) +
              6 * t (C_g * (y.length + 1) ^ d_g) + 40) ^ d₀
          ≤ c₀' * B * ((6 * c_len + 6 * C_g + 58) * B ^ d_g) ^ d₀ :=
              Nat.mul_le_mul (Nat.mul_le_mul_left c₀' ht_B) (Nat.pow_le_pow_left hb_base d₀)
        _ = C_sim * B ^ (d_g * d₀ + 1) := by
              rw [hpow, pow_succ]
              dsimp only [C_sim]
              ring
        _ ≤ C_out * B ^ D_out :=
              Nat.mul_le_mul (le_max_right _ _)
                (Nat.pow_le_pow_right hB_pos (le_max_right _ _))
    obtain ⟨Q, hQlen, hQcons, hQdec⟩ :=
      hcore P_A t ht_mono ht_ge ε hε hPcons hε_lt t' ht'_bound
    refine (QicTimeBounded_le_natCast_iff.mpr
      ⟨Q, ε, le_rfl, hε, hQcons, hQdec x hPdec⟩).trans ?_
    have hle_k : Q.length ≤ k + max c_len c_hdr := by
      have h1 : Q.length ≤ P_A.length + max c_len c_hdr :=
        hQlen.trans (by omega)
      omega
    rw [hk_eq]
    exact_mod_cast hle_k

/-- Constant-complexity specialization of Lemma 4, Part 2 (`lem:easytoeasyhardtohard`): when
`Qic^t(encA x : encA '' A) ≤ k₀`, the transferred time bound `t'` does not depend on `x`. -/
theorem QicTimeBounded_le_of_polyTimeInvertibleReduction_of_le {α β : Type}
    {encA : α ↪ List Bool} {encB : β ↪ List Bool} (decB : Decoder encB)
    {A : Set α} {B : Set β} (R : PolyTimeInvertibleReduction encA encB A B) (k₀ : ℕ) :
    ∃ c C_g d_g C D : ℕ, 1 ≤ C_g ∧ 1 ≤ d_g ∧
      ∀ (t : ℕ → ℕ), Monotone t → (∀ m, m + 1 ≤ t m) → ∀ x : α,
        QicTimeBounded (encA '' A) t (encA x) ≤ k₀ →
        QicTimeBounded (encB '' B) (fun m => C * (t (C_g * (m + 1) ^ d_g) + m + 1) ^ D)
          (encB (R.toFun x)) ≤ QicTimeBounded (encA '' A) t (encA x) + c := by
  obtain ⟨c_hdr, c₀', d₀, C_g, d_g, _hc01, hCg1, hdg1, hcore⟩ :=
    QicTimeBoundedWithGap_le_of_polyTimeInvertibleReduction_core decB R
  let C_out := c₀' * (6 * k₀ + 6 * C_g + 52) ^ d₀
  let D_out := d_g * d₀ + 1
  refine ⟨c_hdr, C_g, d_g, C_out, D_out, hCg1, hdg1, fun t ht_mono ht_ge x hle => ?_⟩
  let t' : ℕ → ℕ := fun m => C_out * (t (C_g * (m + 1) ^ d_g) + m + 1) ^ D_out
  have hne_top : QicTimeBounded (encA '' A) t (encA x) ≠ ⊤ :=
    ne_top_of_le_ne_top (ENat.natCast_ne_top k₀) hle
  obtain ⟨k, hk_eq⟩ := Option.ne_none_iff_exists'.mp hne_top
  change QicTimeBounded (encA '' A) t (encA x) = ↑k at hk_eq
  have hk_le : k ≤ k₀ := by
    rw [hk_eq] at hle
    exact_mod_cast hle
  obtain ⟨P_A, ε, hPlen_le, hε, hPcons, hPdec⟩ :=
    QicTimeBounded_le_natCast_iff.mp (le_of_eq hk_eq)
  have hPlen : P_A.length ≤ k₀ := hPlen_le.trans hk_le
  have hε_lt : ε < 1 / 2 := by
    obtain ⟨Ux, ⟨_, _, _, hwf_x⟩, haccx⟩ := hPdec
    have hsum := Ux.qubitProb_true_add_false (encA x) hwf_x.1
    have hnn : 0 ≤ Ux.qubitProb (encA x) 0 false := patternProb_nonneg _ _ _ _
    linarith
  have ht'_bound (y : List Bool) :
      c₀' * (t (C_g * (y.length + 1) ^ d_g) + 1) *
        (6 * P_A.length + 6 * y.length + 6 * (C_g * (y.length + 1) ^ d_g) +
          6 * t (C_g * (y.length + 1) ^ d_g) + 40) ^ d₀ ≤ t' y.length := by
    set B := t (C_g * (y.length + 1) ^ d_g) + y.length + 1
    have hB_pos : 1 ≤ B := by omega
    have hB_pow : B ≤ B ^ d_g := Nat.le_self_pow (by omega) B
    have h1B : 1 ≤ B ^ d_g := hB_pos.trans hB_pow
    have hcg_B : C_g * (y.length + 1) ^ d_g ≤ C_g * B ^ d_g :=
      Nat.mul_le_mul_left C_g (Nat.pow_le_pow_left (by omega) d_g)
    have ht_B : t (C_g * (y.length + 1) ^ d_g) + 1 ≤ B := by omega
    have hyB : y.length ≤ B ^ d_g := (show y.length ≤ B by omega).trans hB_pow
    have htB2 : t (C_g * (y.length + 1) ^ d_g) ≤ B ^ d_g :=
      (show t (C_g * (y.length + 1) ^ d_g) ≤ B by omega).trans hB_pow
    have hp1 : P_A.length ≤ k₀ * B ^ d_g :=
      hPlen.trans (Nat.le_mul_of_pos_right k₀ h1B)
    have hb_base : 6 * P_A.length + 6 * y.length + 6 * (C_g * (y.length + 1) ^ d_g) +
        6 * t (C_g * (y.length + 1) ^ d_g) + 40 ≤ (6 * k₀ + 6 * C_g + 52) * B ^ d_g := by
      calc 6 * P_A.length + 6 * y.length + 6 * (C_g * (y.length + 1) ^ d_g) +
            6 * t (C_g * (y.length + 1) ^ d_g) + 40
          ≤ 6 * (k₀ * B ^ d_g) + 6 * B ^ d_g + 6 * (C_g * B ^ d_g) +
            6 * B ^ d_g + 40 * B ^ d_g := by omega
        _ = (6 * k₀ + 6 * C_g + 52) * B ^ d_g := by ring
    have hpow : ((6 * k₀ + 6 * C_g + 52) * B ^ d_g) ^ d₀ =
        (6 * k₀ + 6 * C_g + 52) ^ d₀ * B ^ (d_g * d₀) := by
      rw [Nat.mul_pow, ← Nat.pow_mul]
    calc c₀' * (t (C_g * (y.length + 1) ^ d_g) + 1) *
          (6 * P_A.length + 6 * y.length + 6 * (C_g * (y.length + 1) ^ d_g) +
            6 * t (C_g * (y.length + 1) ^ d_g) + 40) ^ d₀
        ≤ c₀' * B * ((6 * k₀ + 6 * C_g + 52) * B ^ d_g) ^ d₀ :=
            Nat.mul_le_mul (Nat.mul_le_mul_left c₀' ht_B) (Nat.pow_le_pow_left hb_base d₀)
      _ = t' y.length := by
            rw [hpow]
            dsimp only [t', C_out, D_out]
            rw [pow_succ]
            ring
  obtain ⟨Q, hQlen, hQcons, hQdec⟩ :=
    hcore P_A t ht_mono ht_ge ε hε hPcons hε_lt t' ht'_bound
  refine (QicTimeBounded_le_natCast_iff.mpr ⟨Q, ε, le_rfl, hε, hQcons, hQdec x hPdec⟩).trans ?_
  rw [hk_eq]
  exact_mod_cast show Q.length ≤ k + c_hdr by omega

end Papers.arxiv_2510_01953

