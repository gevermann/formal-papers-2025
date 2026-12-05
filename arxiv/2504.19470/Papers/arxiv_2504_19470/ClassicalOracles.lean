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

public import Papers.arxiv_2504_19470.Defs
public import Papers.arxiv_2504_19470.PSPACEToPolyPH
public import Papers.arxiv_2504_19470.PolyQCPHToPSPACE

import CslibFrontier.Computability.Circuit.Quantum.Classical
import CslibFrontier.Computability.Circuit.Quantum.Parallel
import CslibFrontier.Computability.Circuit.Quantum.Reversible
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Sum
import CslibFrontier.Tactic.PolyTime
import Papers.arxiv_2504_19470.OracleConfigEncoding
import Papers.arxiv_2504_19470.PolyPHStepCircuits
import Papers.arxiv_2504_19470.ReversibleOracleGadgets

/-!
# Equality of `PSPACE`, `polyPH`, and `polyQCPH` Relative to Classical Oracles (Lemma 3.2)

This module completes **Lemma 3.2** of Agarwal and Kundu, *Non-Standard Oracles for Bounded-Error
Complexity Classes* (`arXiv:2504.19470`): for every classical oracle `O`,
`PSPACE^O = polyPH^O = polyQCPH^O` (proved both for promise problems and for decision languages).

## Main results

* `Papers.arxiv_2504_19470.PromisePolyPHWithOracle_subset_PromisePolyQCPHWithOracle`:
  `PromisePolyPH^O ⊆ PromisePolyQCPH^O` by compiling classical oracle time machines into uniform
  unitary oracle circuits with `H · c-O_ℓ · H` phase-kickback widgets.
* `PromisePSPACEWithOracle_eq_PromisePolyPHWithOracle_eq_PromisePolyQCPHWithOracle`:
  `PromisePSPACE^O = PromisePolyPH^O = PromisePolyQCPH^O`.
* `Papers.arxiv_2504_19470.PSPACEWithOracle_eq_PolyPHWithOracle_eq_PolyQCPHWithOracle`:
  decision-language equality `PSPACE^O = polyPH^O = polyQCPH^O`.
-/

public section

namespace Papers.arxiv_2504_19470

open Cslib.Complexity Cslib.Quantum Cslib.Quantum.GateCode Cslib.Circuits Cslib.Circuits.Boolean
  Turing.MultiTapeTM Finset

/-- Phase-2 kickback step helper factored out so the main simulation stays within
default heartbeat limits. -/
private theorem classicalOracles_kick_step (O : ClassicalOracle) (V : OracleTimeMachine)
    {Wtot S qPos uPos aPos ansP : ℕ}
    (huPos : uPos = qPos + S) (haPos : aPos = uPos + (S + 1)) (hansP : ansP = aPos + (S + 1))
    (hans_lt : ansP < Wtot) (z cfg : List Bool) (Y1 : Fin Wtot → Bool)
    (hY1_q : ∀ j < 2 * S + 1, readBit Y1 (qPos + j) = (polyPHQueryVec V S z cfg).getD j false)
    (hY1_zero : ∀ p, aPos ≤ p → readBit Y1 p = false) :
    let ansVal : Bool :=
      if isRunningCfg S cfg then
        match V.step (z, decodeRunningMem cfg) with
        | .query q₀ _ _ => if q₀.length ≤ S then O q₀ else false
        | _ => false
      else false
    ∃ Y2 : Fin Wtot → Bool,
      (ofOracleCodes Wtot (classicalPhaseOracle O)
        ((List.range (S + 1)).flatMap fun len =>
          oracleKickbackCodes (aPos + len) ((List.range len).map fun j => qPos + j) ++
          [.gate (false, false, ansP, [uPos + len, aPos + len])])).eval (ket Y1) = ket Y2 ∧
      readBit Y2 ansP = ansVal ∧
      (∀ p, (p < aPos ∨ ansP + 1 ≤ p) → readBit Y2 p = readBit Y1 p) := by
  intro ansVal
  have hkick_loop : ∀ r ≤ S + 1, ∃ Yr : Fin Wtot → Bool,
      (ofOracleCodes Wtot (classicalPhaseOracle O)
        ((List.range r).flatMap fun len =>
          oracleKickbackCodes (aPos + len) ((List.range len).map fun j => qPos + j) ++
          [.gate (false, false, ansP, [uPos + len, aPos + len])])).eval (ket Y1) = ket Yr ∧
      readBit Yr ansP =
        (List.range r).foldl (fun acc len =>
          acc ^^ (readBit Y1 (uPos + len) &&
            O (((List.range len).map fun j => qPos + j).map (readBit Y1)))) false ∧
      (∀ p, (p < aPos ∨ (aPos + r ≤ p ∧ p ≠ ansP)) → readBit Yr p = readBit Y1 p) := by
    intro r hr
    induction r with
    | zero =>
      refine ⟨Y1, by simp [ofOracleCodes_eq_filterMap], ?_, fun _ _ => rfl⟩
      rw [hY1_zero ansP (by omega)]; rfl
    | succ r ihr =>
      obtain ⟨Yr, hYr_eval, hYr_ans, hYr_other⟩ := ihr (by omega)
      rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, ofOracleCodes_append,
        Circuit.eval_append, hYr_eval, ofOracleCodes_append, Circuit.eval_append]
      have ha_lt : aPos + r < Wtot := by omega
      have hqs_lt : ∀ q ∈ (List.range r).map (fun j => qPos + j), q < Wtot := by
        intro q hq; obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hq; rw [List.mem_range] at hj; omega
      have hnd : ((aPos + r) :: (List.range r).map (fun j => qPos + j)).Nodup := by
        rw [List.nodup_cons]
        refine ⟨fun hmem => ?_, List.nodup_range.map fun _ _ h => by omega⟩
        obtain ⟨j, hj, heq⟩ := List.mem_map.mp hmem; rw [List.mem_range] at hj; omega
      have ha_zero : Yr ⟨aPos + r, ha_lt⟩ = false := by
        rw [← readBit_of_lt Yr ha_lt, hYr_other _ (Or.inr ⟨le_rfl, by omega⟩),
          hY1_zero _ (by omega)]
      rw [eval_oracleKickbackCodes_ket O (aPos + r) _ ha_lt hqs_lt hnd Yr ha_zero]
      have hq_agree : ((List.range r).map fun j => qPos + j).map (readBit Yr) =
          ((List.range r).map fun j => qPos + j).map (readBit Y1) := by
        refine List.map_congr_left fun q hq => ?_
        obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hq; rw [List.mem_range] at hj
        exact hYr_other _ (Or.inl (by omega))
      rw [hq_agree]
      set Z1 := Function.update Yr ⟨aPos + r, ha_lt⟩
        (O (((List.range r).map fun j => qPos + j).map (readBit Y1)))
      have htof_cl : IsClassical Wtot [(false, ansP, [uPos + r, aPos + r])] := by
        intro c hc; obtain rfl := List.mem_singleton.mp hc
        exact ⟨rfl, by simp [WellFormed]; omega⟩
      have htof_eq : ofOracleCodes Wtot (classicalPhaseOracle O)
          [.gate (false, false, ansP, [uPos + r, aPos + r])] =
          ofOracleCodes Wtot (classicalPhaseOracle O)
            (embedClassicalCodes [(false, ansP, [uPos + r, aPos + r])]) := rfl
      rw [htof_eq, eval_embedClassicalCodes_ket _ htof_cl]
      refine ⟨_, rfl, ?_, fun p hp => ?_⟩
      · rw [classicalRun_cons, classicalRun_nil, readBit_classicalStep]
        simp only [target_mk, controls_mk, List.all_cons, List.all_nil, Bool.and_true,
          hans_lt, and_true, decide_true, Bool.true_and]
        have hZ1_ans : readBit Z1 ansP = readBit Yr ansP := by
          rw [readBit_of_lt _ hans_lt, readBit_of_lt _ hans_lt]
          dsimp only [Z1]
          rw [Function.update_of_ne (fun h => by
            have := congrArg Fin.val h; dsimp only at this; omega)]
        have hZ1_u : readBit Z1 (uPos + r) = readBit Y1 (uPos + r) := by
          rw [readBit_of_lt _ (by omega)]
          dsimp only [Z1]
          rw [Function.update_of_ne (fun h => by
              have := congrArg Fin.val h; dsimp only at this; omega),
            ← readBit_of_lt Yr (by omega), hYr_other _ (Or.inl (by omega))]
        have hZ1_a : readBit Z1 (aPos + r) =
            O (((List.range r).map fun j => qPos + j).map (readBit Y1)) := by
          rw [readBit_of_lt _ ha_lt]; dsimp only [Z1]; rw [Function.update_self]
        rw [hZ1_ans, hZ1_u, hZ1_a, hYr_ans, List.foldl_append, List.foldl_cons, List.foldl_nil]
      · rw [classicalRun_cons, classicalRun_nil, readBit_classicalStep]
        have hne_ans : p ≠ ansP := by
          rcases hp with h | ⟨_, h⟩
          · omega
          · exact h
        simp only [target_mk, hne_ans, false_and, decide_false, Bool.false_and, Bool.xor_false]
        have hne_a : p ≠ aPos + r := by rcases hp with h | ⟨h, _⟩ <;> omega
        have hZ1_p : readBit Z1 p = readBit Yr p := by
          by_cases hpW : p < Wtot
          · rw [readBit_of_lt _ hpW, readBit_of_lt _ hpW]
            dsimp only [Z1]
            rw [Function.update_of_ne (fun h => hne_a (congrArg Fin.val h))]
          · rw [readBit_of_le Z1 (by omega), readBit_of_le Yr (by omega)]
        rw [hZ1_p, hYr_other p (by
          rcases hp with h | ⟨h1, h2⟩
          · exact Or.inl h
          · exact Or.inr ⟨by omega, h2⟩)]
  obtain ⟨Y2, hY2_eval, hY2_ans, hY2_other⟩ := hkick_loop (S + 1) le_rfl
  refine ⟨Y2, hY2_eval, ?_, fun p hp =>
    hY2_other p (by
      rcases hp with h | h
      · exact Or.inl h
      · exact Or.inr ⟨by omega, by omega⟩)⟩
  rw [hY2_ans]
  have hu_bit (len : ℕ) (hlen : len < S + 1) :
      readBit Y1 (uPos + len) = (polyPHQueryVec V S z cfg).getD (S + len) false := by
    have := hY1_q (S + len) (by omega)
    rwa [show qPos + (S + len) = uPos + len by omega] at this
  simp only [ansVal, polyPHQueryVec_eq] at hu_bit ⊢
  by_cases hr : isRunningCfg S cfg = true
  · simp only [hr, ↓reduceIte] at hu_bit ⊢
    cases hst : V.step (z, decodeRunningMem cfg) with
    | halt _ | next _ =>
      simp only [hst] at hu_bit
      have h0 : ∀ len < S + 1, readBit Y1 (uPos + len) = false := fun len hlen => by
        rw [hu_bit len hlen]; simp [List.getD_eq_getElem?_getD, show S + len < 2 * S + 1 by omega]
      simpa using foldl_xor_range (S + 1) (S + 1)
        (fun len => readBit Y1 (uPos + len) &&
          O (((List.range len).map fun j => qPos + j).map (readBit Y1)))
        false (fun len hlen _ => by simp [h0 len hlen])
    | query q₀ m0 m1 =>
      simp only [hst] at hu_bit
      by_cases hqL : q₀.length ≤ S
      · simp only [hqL, ↓reduceIte] at hu_bit ⊢
        have hoh (len : ℕ) (hlen : len < S + 1) :
            readBit Y1 (uPos + len) = decide (len = q₀.length) := by
          rw [hu_bit len hlen, List.getD_eq_getElem?_getD,
            List.getElem?_append_right (by simp; omega)]
          simp only [List.length_append, List.length_replicate,
            show S + len - (q₀.length + (S - q₀.length)) = len by omega,
            List.getElem?_map, List.getElem?_range hlen, Option.map_some, Option.getD_some]
        have hfold := foldl_xor_range (S + 1) q₀.length
          (fun len => readBit Y1 (uPos + len) &&
            O (((List.range len).map fun j => qPos + j).map (readBit Y1)))
          false (fun len hlen hne => by simp [hoh len hlen, hne])
        rw [hfold]
        simp only [show q₀.length < S + 1 by omega, decide_true, Bool.true_and, Bool.false_xor,
          hoh q₀.length (by omega)]
        congr 1
        refine List.ext_getElem (by simp) fun j hj1 _ => ?_
        simp only [List.length_map, List.length_range] at hj1
        simp only [List.getElem_map, List.getElem_range]
        rw [hY1_q j (by omega)]
        simp only [polyPHQueryVec_eq, hr, hst, hqL, ↓reduceIte, List.getD_eq_getElem?_getD,
          List.append_assoc, List.getElem?_append_left hj1, List.getElem?_eq_getElem hj1,
          Option.getD_some]
      · simp only [hqL, ↓reduceIte] at hu_bit ⊢
        have h0 : ∀ len < S + 1, readBit Y1 (uPos + len) = false := fun len hlen => by
          rw [hu_bit len hlen]; simp [List.getD_eq_getElem?_getD, show S + len < 2 * S + 1 by omega]
        simpa using foldl_xor_range (S + 1) (S + 1)
          (fun len => readBit Y1 (uPos + len) &&
            O (((List.range len).map fun j => qPos + j).map (readBit Y1)))
          false (fun len hlen _ => by simp [h0 len hlen])
  · simp only [hr, Bool.false_eq_true, ↓reduceIte] at hu_bit ⊢
    have h0 : ∀ len < S + 1, readBit Y1 (uPos + len) = false := fun len hlen => by
      rw [hu_bit len hlen]; simp [List.getD_eq_getElem?_getD, show S + len < 2 * S + 1 by omega]
    simpa using foldl_xor_range (S + 1) (S + 1)
      (fun len => readBit Y1 (uPos + len) &&
        O (((List.range len).map fun j => qPos + j).map (readBit Y1)))
      false (fun len hlen _ => by simp [h0 len hlen])

/-- Polynomial-time computability of the compiled unitary oracle gate list in
`PromisePolyPHWithOracle_subset_PromisePolyQCPHWithOracle`, factored out to stay well within
default heartbeat limits. -/
private theorem classicalOracles_fullGates_polyTime
    (mLen S Wcfg T : ℕ → ℕ)
    (cInit cQry cNxt : ℕ → List (Op × List ℕ) × List ℕ)
    (hmLen_pt : ComputableInPolyTime mLen encUnary encUnary)
    (hS_pt : ComputableInPolyTime S encUnary encUnary)
    (hWcfg_pt : ComputableInPolyTime Wcfg encUnary encUnary)
    (hT_pt : ComputableInPolyTime T encUnary encUnary)
    (hcInit_pt : ComputableInPolyTime cInit encUnary encCode)
    (hcQry_pt : ComputableInPolyTime cQry encUnary encCode)
    (hcNxt_pt : ComputableInPolyTime cNxt encUnary encCode) :
    let stepStride (n : ℕ) : ℕ := Wcfg n + (2 * S n + 1) + (S n + 1) + 1
    let inB (n : ℕ) : ℕ := mLen n
    let inBLen (n : ℕ) : ℕ := mLen n + Wcfg n + 1
    let baseSteps (n : ℕ) : ℕ := inB n + inBLen n
    let cPos (n t : ℕ) : ℕ := baseSteps n + t * stepStride n
    let qPos (n t : ℕ) : ℕ := cPos n t + Wcfg n
    let uPos (n t : ℕ) : ℕ := qPos n t + S n
    let aPos (n t : ℕ) : ℕ := uPos n t + (S n + 1)
    let ansP (n t : ℕ) : ℕ := aPos n t + (S n + 1)
    let fPos (n : ℕ) : ℕ := baseSteps n + T n * stepStride n
    let oPos (n : ℕ) : ℕ := fPos n + Wcfg n
    let sPos (n : ℕ) : ℕ := oPos n + 1
    let oneStep (n t : ℕ) : List UnitaryOracleGateCode :=
      let cpIn1 := copyRange 0 (inB n) (mLen n) ++
        copyRange (cPos n t) (inB n + mLen n) (Wcfg n)
      let gQ := bitVecGadgetCodes (inB n) (qPos n t) (sPos n)
        (mLen n + Wcfg n) (2 * S n + 1) (cQry n)
      let kick := (List.range (S n + 1)).flatMap fun len =>
        oracleKickbackCodes (aPos n t + len) ((List.range len).map fun j => qPos n t + j) ++
          [.gate (false, false, ansP n t, [uPos n t + len, aPos n t + len])]
      let cpIn2 := cpIn1 ++ [(false, inB n + mLen n + Wcfg n, [ansP n t])]
      let gN := bitVecGadgetCodes (inB n) (cPos n (t + 1)) (sPos n)
        (mLen n + Wcfg n + 1) (Wcfg n) (cNxt n)
      embedClassicalCodes (cpIn1 ++ gQ ++ cpIn1) ++ kick ++
        embedClassicalCodes (cpIn2 ++ gN ++ cpIn2)
    let fullGates (n : ℕ) : List UnitaryOracleGateCode :=
      embedClassicalCodes
        (bitVecGadgetCodes 0 (cPos n 0) (sPos n) (mLen n) (Wcfg n) (cInit n)) ++
      (List.range (T n)).flatMap (oneStep n) ++
      embedClassicalCodes ([(false, oPos n, [fPos n, fPos n + 1])] ++ swapCodes (oPos n))
    ComputableInPolyTime fullGates encUnary (encList encUnitaryOracleGateCode) := by
  intro stepStride inB inBLen baseSteps cPos qPos uPos aPos ansP fPos oPos sPos oneStep fullGates
  have hcPos0_pt : ComputableInPolyTime (fun n => cPos n 0) encUnary encUnary := by
    unfold cPos baseSteps inB inBLen; fun_prop
  have hsPos_pt : ComputableInPolyTime sPos encUnary encUnary := by
    unfold sPos oPos fPos baseSteps inB inBLen stepStride; fun_prop
  have hinit_g := computableInPolyTime_embedClassicalCodes
    (computableInPolyTime_bitVecGadgetCodes (ComputableInPolyTime.const 0)
      hcPos0_pt hsPos_pt hmLen_pt hWcfg_pt hcInit_pt)
  have honeStep_pt : ComputableInPolyTime (fun p : ℕ × ℕ => oneStep p.1 p.2)
      (encPair encUnary encUnary) (encList encUnitaryOracleGateCode) := by
    let encP := encPair encUnary encUnary
    have hp1 := ComputableInPolyTime.fst encUnary encUnary
    have hp2 := ComputableInPolyTime.snd encUnary encUnary
    have hm1 := hmLen_pt.comp hp1; have hs1 := hS_pt.comp hp1; have hw1 := hWcfg_pt.comp hp1
    have hT1 := hT_pt.comp hp1
    have hinB1 : ComputableInPolyTime (fun p : ℕ × ℕ => inB p.1) encP encUnary := hm1
    have hcPos1 : ComputableInPolyTime (fun p : ℕ × ℕ => cPos p.1 p.2) encP encUnary := by
      unfold cPos baseSteps inB inBLen stepStride; fun_prop
    have hcPos1' : ComputableInPolyTime (fun p : ℕ × ℕ => cPos p.1 (p.2 + 1)) encP encUnary := by
      unfold cPos baseSteps inB inBLen stepStride; fun_prop
    have hqPos1 : ComputableInPolyTime (fun p : ℕ × ℕ => qPos p.1 p.2) encP encUnary := by
      unfold qPos; fun_prop
    have huPos1 : ComputableInPolyTime (fun p : ℕ × ℕ => uPos p.1 p.2) encP encUnary := by
      unfold uPos; fun_prop
    have haPos1 : ComputableInPolyTime (fun p : ℕ × ℕ => aPos p.1 p.2) encP encUnary := by
      unfold aPos; fun_prop
    have hansP1 : ComputableInPolyTime (fun p : ℕ × ℕ => ansP p.1 p.2) encP encUnary := by
      unfold ansP; fun_prop
    have hsPos1 : ComputableInPolyTime (fun p : ℕ × ℕ => sPos p.1) encP encUnary := by
      unfold sPos oPos fPos baseSteps inB inBLen stepStride; fun_prop
    have hcp1 : ComputableInPolyTime
        (fun p : ℕ × ℕ => copyRange 0 (inB p.1) (mLen p.1) ++
          copyRange (cPos p.1 p.2) (inB p.1 + mLen p.1) (Wcfg p.1))
        encP (encList encGateCode) := by
      have ha := computableInPolyTime_copyRange (ComputableInPolyTime.const 0) hinB1 hm1
      have hdst1 : ComputableInPolyTime (fun p : ℕ × ℕ => inB p.1 + mLen p.1)
          encP encUnary := by fun_prop
      have hb := computableInPolyTime_copyRange hcPos1 hdst1 hw1
      fun_prop
    have hmw1 : ComputableInPolyTime (fun p : ℕ × ℕ => mLen p.1 + Wcfg p.1)
        encP encUnary := by fun_prop
    have h2s1 : ComputableInPolyTime (fun p : ℕ × ℕ => 2 * S p.1 + 1)
        encP encUnary := by fun_prop
    have hgQ := computableInPolyTime_bitVecGadgetCodes hinB1 hqPos1 hsPos1 hmw1 h2s1
      (hcQry_pt.comp hp1)
    have hcp2 : ComputableInPolyTime
        (fun p : ℕ × ℕ => (copyRange 0 (inB p.1) (mLen p.1) ++
          copyRange (cPos p.1 p.2) (inB p.1 + mLen p.1) (Wcfg p.1)) ++
          [(false, inB p.1 + mLen p.1 + Wcfg p.1, [ansP p.1 p.2])])
        encP (encList encGateCode) := by fun_prop
    have hmw1p : ComputableInPolyTime (fun p : ℕ × ℕ => mLen p.1 + Wcfg p.1 + 1)
        encP encUnary := by fun_prop
    have hgN := computableInPolyTime_bitVecGadgetCodes hinB1 hcPos1' hsPos1 hmw1p hw1
      (hcNxt_pt.comp hp1)
    have hkick : ComputableInPolyTime
        (fun p : ℕ × ℕ => (List.range (S p.1 + 1)).flatMap fun len =>
          oracleKickbackCodes (aPos p.1 p.2 + len)
            ((List.range len).map fun j => qPos p.1 p.2 + j) ++
            [.gate (false, false, ansP p.1 p.2, [uPos p.1 p.2 + len, aPos p.1 p.2 + len])])
        encP (encList encUnitaryOracleGateCode) := by
      let encKP := encPair (encPair encUnary encUnary) (encPair encUnary encUnary)
      have hkpar : ComputableInPolyTime
          (fun p : ℕ × ℕ => ((aPos p.1 p.2, qPos p.1 p.2), (uPos p.1 p.2, ansP p.1 p.2)))
          encP encKP := (haPos1.prod hqPos1).prod (huPos1.prod hansP1)
      have hkitem : ComputableInPolyTime
          (fun r : ((ℕ × ℕ) × (ℕ × ℕ)) × ℕ =>
            oracleKickbackCodes (r.1.1.1 + r.2) ((List.range r.2).map fun j => r.1.1.2 + j) ++
              [.gate (false, false, r.1.2.2, [r.1.2.1 + r.2, r.1.1.1 + r.2])])
          (encPair encKP encUnary) (encList encUnitaryOracleGateCode) := by
        let encR := encPair encKP encUnary
        have hr1 := ComputableInPolyTime.fst encKP encUnary
        have hr2 := ComputableInPolyTime.snd encKP encUnary
        have ha0 : ComputableInPolyTime (fun r : ((ℕ × ℕ) × (ℕ × ℕ)) × ℕ => r.1.1.1 + r.2)
            encR encUnary := by fun_prop
        have hq0 : ComputableInPolyTime (fun r : ((ℕ × ℕ) × (ℕ × ℕ)) × ℕ => r.1.1.2)
            encR encUnary := by fun_prop
        have hqs : ComputableInPolyTime
            (fun r : ((ℕ × ℕ) × (ℕ × ℕ)) × ℕ => (List.range r.2).map fun j => r.1.1.2 + j)
            encR (encList encUnary) :=
          ComputableInPolyTime.mapWith
            (by fun_prop : ComputableInPolyTime (fun p : ℕ × ℕ => p.1 + p.2)
              (encPair encUnary encUnary) encUnary)
            hq0 (by fun_prop)
        have hH : ComputableInPolyTime
            (fun r : ((ℕ × ℕ) × (ℕ × ℕ)) × ℕ =>
              UnitaryOracleGateCode.gate (false, true, r.1.1.1 + r.2, []))
            encR encUnitaryOracleGateCode :=
          computableInPolyTime_unitaryOracleGateCode_gate (by fun_prop)
        have horc : ComputableInPolyTime
            (fun r : ((ℕ × ℕ) × (ℕ × ℕ)) × ℕ =>
              UnitaryOracleGateCode.oracle .fwd (some (r.1.1.1 + r.2))
                ((List.range r.2).map fun j => r.1.1.2 + j))
            encR encUnitaryOracleGateCode := by
          have hpay : ComputableInPolyTime
              (fun r : ((ℕ × ℕ) × (ℕ × ℕ)) × ℕ =>
                (OracleOpKind.fwd, some (r.1.1.1 + r.2),
                  (List.range r.2).map fun j => r.1.1.2 + j))
              encR encOracleCallPayload :=
            (ComputableInPolyTime.const OracleOpKind.fwd).prod
              (((ComputableInPolyTime.optionSome encUnary).comp ha0).prod hqs)
          exact ((ComputableInPolyTime.sumInr encPhaseGateCode encOracleCallPayload).comp
            hpay).of_enc_eq fun _ => rfl
        have htof : ComputableInPolyTime
            (fun r : ((ℕ × ℕ) × (ℕ × ℕ)) × ℕ =>
              UnitaryOracleGateCode.gate (false, false, r.1.2.2, [r.1.2.1 + r.2, r.1.1.1 + r.2]))
            encR encUnitaryOracleGateCode :=
          computableInPolyTime_unitaryOracleGateCode_gate (by fun_prop)
        simp only [oracleKickbackCodes_eq]; fun_prop
      exact ComputableInPolyTime.flatMapWith hkitem hkpar
        (by fun_prop : ComputableInPolyTime (fun p : ℕ × ℕ => List.range (S p.1 + 1))
          encP (encList encUnary))
    unfold oneStep
    have happG := ComputableInPolyTime.listAppend encGateCode
    have happU := ComputableInPolyTime.listAppend encUnitaryOracleGateCode
    have hp_a := computableInPolyTime_embedClassicalCodes
      (happG.comp ((happG.comp (hcp1.prod hgQ)).prod hcp1))
    have hp_b := computableInPolyTime_embedClassicalCodes
      (happG.comp ((happG.comp (hcp2.prod hgN)).prod hcp2))
    exact happU.comp ((happU.comp (hp_a.prod hkick)).prod hp_b)
  have hsteps := ComputableInPolyTime.flatMapWith honeStep_pt ComputableInPolyTime.id'
    (by fun_prop : ComputableInPolyTime (fun n => List.range (T n)) encUnary (encList encUnary))
  have hfin_cl_pt : ComputableInPolyTime
      (fun n => [(false, oPos n, [fPos n, fPos n + 1])] ++ swapCodes (oPos n))
      encUnary (encList encGateCode) := by
    have hf1 : ComputableInPolyTime (fun n => fPos n) encUnary encUnary := by
      unfold fPos baseSteps inB inBLen stepStride; fun_prop
    have ho1 : ComputableInPolyTime (fun n => oPos n) encUnary encUnary := by
      unfold oPos; fun_prop
    have htof : ComputableInPolyTime
        (fun n => ([(false, oPos n, [fPos n, fPos n + 1])] : List GateCode))
        encUnary (encList encGateCode) := by fun_prop
    have hsw : ComputableInPolyTime (fun n => swapCodes (oPos n))
        encUnary (encList encGateCode) := by
      unfold swapCodes swapWireCodes; fun_prop
    exact (ComputableInPolyTime.listAppend encGateCode).comp (htof.prod hsw)
  have hfin := computableInPolyTime_embedClassicalCodes hfin_cl_pt
  have happU := ComputableInPolyTime.listAppend encUnitaryOracleGateCode
  exact happU.comp ((happU.comp (hinit_g.prod hsteps)).prod hfin)

/-- **Lemma 3.2 (direction 2)**: `PromisePolyPHWithOracle O` is contained in
`PromisePolyQCPHWithOracle (classicalPhaseOracle O)` for every classical oracle `O`. -/
theorem PromisePolyPHWithOracle_subset_PromisePolyQCPHWithOracle (O : ClassicalOracle) :
    PromisePolyPHWithOracle O ⊆ PromisePolyQCPHWithOracle (classicalPhaseOracle O) := by
  rintro L hL
  rw [mem_PromisePolyPHWithOracle_iff] at hL
  obtain ⟨i, p, V, hyes, hno⟩ := hL
  obtain ⟨P, hP⟩ := V.polySpace
  let mLen (n : ℕ) : ℕ := n + n ^ i * p.eval n
  let c : ℕ := P.eval 1 + 1
  let d : ℕ := P.natDegree
  let S (n : ℕ) : ℕ := c * (mLen n + 1) ^ d
  have hVS (n : ℕ) : V.space (mLen n) ≤ S n := by
    refine (hP (mLen n)).trans ?_
    have hp : P.eval (mLen n) ≤ P.eval 1 * (mLen n + 1) ^ P.natDegree := by
      rw [Polynomial.eval_eq_sum_range, Polynomial.eval_eq_sum_range, Finset.sum_mul]
      refine Finset.sum_le_sum fun j hj => ?_
      rw [Finset.mem_range] at hj; simp only [one_pow, mul_one]
      exact Nat.mul_le_mul_left _
        ((Nat.pow_le_pow_left (Nat.le_succ _) j).trans
          (Nat.pow_le_pow_right (Nat.succ_pos _) (by omega)))
    exact hp.trans (Nat.mul_le_mul_right _ (Nat.le_succ _))
  let Wcfg (n : ℕ) : ℕ := S n + 3
  let T (n : ℕ) : ℕ := V.timeBound.eval (mLen n)
  have hmLen_pt : ComputableInPolyTime mLen encUnary encUnary := by
    unfold mLen
    have hp_pt := ComputableInPolyTime.unary_eval p
    fun_prop
  have hS_pt : ComputableInPolyTime S encUnary encUnary := by unfold S; fun_prop
  have hWcfg_pt : ComputableInPolyTime Wcfg encUnary encUnary := by unfold Wcfg; fun_prop
  have hT_pt : ComputableInPolyTime T encUnary encUnary :=
    (ComputableInPolyTime.unary_eval V.timeBound).comp hmLen_pt
  obtain ⟨⟨C_init, hC_init_pt, hC_init_eval⟩, ⟨C_qry, hC_qry_pt, hC_qry_eval⟩,
      ⟨C_nxt, hC_nxt_pt, hC_nxt_eval⟩⟩ := exists_polyPHStepCircuits V i p c d
  let cInit (n : ℕ) := (C_init (mLen n + Wcfg n)).code
  let cQry (n : ℕ) := (C_qry (mLen n + Wcfg n + (2 * S n + 1))).code
  let cNxt (n : ℕ) := (C_nxt (mLen n + Wcfg n + 1 + Wcfg n)).code
  let stepStride (n : ℕ) : ℕ := Wcfg n + (2 * S n + 1) + (S n + 1) + 1
  let inB (n : ℕ) : ℕ := mLen n
  let inBLen (n : ℕ) : ℕ := mLen n + Wcfg n + 1
  let maxG (n : ℕ) : ℕ := max (cInit n).1.length (max (cQry n).1.length (cNxt n).1.length)
  let scrLen (n : ℕ) : ℕ := inBLen n + max (2 * S n + 1) (Wcfg n) + maxG n + 1
  let baseSteps (n : ℕ) : ℕ := inB n + inBLen n
  let cPos (n t : ℕ) : ℕ := baseSteps n + t * stepStride n
  let qPos (n t : ℕ) : ℕ := cPos n t + Wcfg n
  let uPos (n t : ℕ) : ℕ := qPos n t + S n
  let aPos (n t : ℕ) : ℕ := uPos n t + (S n + 1)
  let ansP (n t : ℕ) : ℕ := aPos n t + (S n + 1)
  let fPos (n : ℕ) : ℕ := baseSteps n + T n * stepStride n
  let oPos (n : ℕ) : ℕ := fPos n + Wcfg n
  let sPos (n : ℕ) : ℕ := oPos n + 1
  let Wtot (n : ℕ) : ℕ := sPos n + scrLen n
  let oneStep (n t : ℕ) : List UnitaryOracleGateCode :=
    let cpIn1 := copyRange 0 (inB n) (mLen n) ++
      copyRange (cPos n t) (inB n + mLen n) (Wcfg n)
    let gQ := bitVecGadgetCodes (inB n) (qPos n t) (sPos n)
      (mLen n + Wcfg n) (2 * S n + 1) (cQry n)
    let kick := (List.range (S n + 1)).flatMap fun len =>
      oracleKickbackCodes (aPos n t + len) ((List.range len).map fun j => qPos n t + j) ++
        [.gate (false, false, ansP n t, [uPos n t + len, aPos n t + len])]
    let cpIn2 := cpIn1 ++ [(false, inB n + mLen n + Wcfg n, [ansP n t])]
    let gN := bitVecGadgetCodes (inB n) (cPos n (t + 1)) (sPos n)
      (mLen n + Wcfg n + 1) (Wcfg n) (cNxt n)
    embedClassicalCodes (cpIn1 ++ gQ ++ cpIn1) ++ kick ++
      embedClassicalCodes (cpIn2 ++ gN ++ cpIn2)
  let fullGates (n : ℕ) : List UnitaryOracleGateCode :=
    embedClassicalCodes
      (bitVecGadgetCodes 0 (cPos n 0) (sPos n) (mLen n) (Wcfg n) (cInit n)) ++
    (List.range (T n)).flatMap (oneStep n) ++
    embedClassicalCodes ([(false, oPos n, [fPos n, fPos n + 1])] ++ swapCodes (oPos n))
  -- Polynomial-time computability of `Wtot` and `fullGates`!
  have hcInit_pt : ComputableInPolyTime cInit encUnary encCode :=
    hC_init_pt.comp (by fun_prop)
  have hcQry_pt : ComputableInPolyTime cQry encUnary encCode :=
    hC_qry_pt.comp (by fun_prop)
  have hcNxt_pt : ComputableInPolyTime cNxt encUnary encCode :=
    hC_nxt_pt.comp (by fun_prop)
  have hWtot_pt : ComputableInPolyTime Wtot encUnary encUnary := by
    have hgi : ComputableInPolyTime (fun n => (cInit n).1.length) encUnary encUnary := by fun_prop
    have hgq : ComputableInPolyTime (fun n => (cQry n).1.length) encUnary encUnary := by fun_prop
    have hgn : ComputableInPolyTime (fun n => (cNxt n).1.length) encUnary encUnary := by fun_prop
    unfold Wtot sPos oPos fPos baseSteps inB inBLen stepStride scrLen maxG
    fun_prop
  have hfullGates_pt : ComputableInPolyTime fullGates encUnary
      (encList encUnitaryOracleGateCode) :=
    classicalOracles_fullGates_polyTime mLen S Wcfg T cInit cQry cNxt
      hmLen_pt hS_pt hWcfg_pt hT_pt hcInit_pt hcQry_pt hcNxt_pt
  -- Well-formedness of `fullGates n` on `Wtot n` qubits!
  have hWF : ∀ n, ∀ g ∈ fullGates n, g.WellFormed (Wtot n) := by
    intro n g hg
    have hcopy_cl {src dst len : ℕ} (hdisj : src + len ≤ dst) (hdst : dst + len ≤ Wtot n) :
        IsClassical (Wtot n) (copyRange src dst len) := by
      intro c hc; obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hc; rw [List.mem_range] at hj
      exact ⟨rfl, by simp [WellFormed]; omega⟩
    have hscr_ge : sPos n + (inBLen n + max (2 * S n + 1) (Wcfg n) + maxG n + 1) ≤ Wtot n := le_rfl
    have hinit_wf : ∀ g ∈ embedClassicalCodes
        (bitVecGadgetCodes 0 (cPos n 0) (sPos n) (mLen n) (Wcfg n) (cInit n)),
        g.WellFormed (Wtot n) :=
      wellFormed_embedClassicalCodes (isClassical_bitVecGadgetCodes
        (by dsimp only [cPos, baseSteps, inB, inBLen]; omega)
        (by
          have h0 : 0 * stepStride n + Wcfg n ≤ T n * stepStride n + Wcfg n := by
            simp only [zero_mul, zero_add]; omega
          dsimp only [sPos, oPos, fPos, cPos]; omega)
        (by
          have h1 : (cInit n).1.length ≤ maxG n := le_max_left _ _
          have h2 : Wcfg n ≤ max (2 * S n + 1) (Wcfg n) := le_max_right _ _
          dsimp only [Wtot, scrLen, inBLen]; omega))
    have hfin_wf : ∀ g ∈ embedClassicalCodes
        ([(false, oPos n, [fPos n, fPos n + 1])] ++ swapCodes (oPos n)),
        g.WellFormed (Wtot n) := by
      refine wellFormed_embedClassicalCodes (IsClassical.append.mpr ⟨?_, ?_⟩)
      · intro c hc; obtain rfl := List.mem_singleton.mp hc
        exact ⟨rfl, by
          dsimp only [Wtot, sPos, oPos, fPos, Wcfg, scrLen]
          simp [WellFormed]; omega⟩
      · exact isClassical_swapCodes
          (by dsimp only [oPos, fPos, baseSteps, inB, inBLen, Wcfg]; omega)
          (by dsimp only [Wtot, sPos, oPos, scrLen]; omega)
    simp only [fullGates, List.mem_append, List.mem_flatMap, List.mem_range] at hg
    rcases hg with (hg | ⟨t, ht, hg⟩) | hg
    · exact hinit_wf g hg
    · have hst_le : (t + 1) * stepStride n ≤ T n * stepStride n :=
        Nat.mul_le_mul_right _ ht
      have hst_exp : (t + 1) * stepStride n = t * stepStride n + stepStride n := by ring
      have hst_val : stepStride n = Wcfg n + (2 * S n + 1) + (S n + 1) + 1 := rfl
      have hcPos_step : cPos n (t + 1) = cPos n t + stepStride n := by
        dsimp only [cPos]; rw [hst_exp]; omega
      have hcPos_le_fPos : cPos n (t + 1) ≤ fPos n := by
        dsimp only [cPos, fPos]; omega
      simp only [oneStep, List.mem_append] at hg
      rcases hg with (hg | hg) | hg
      · refine wellFormed_embedClassicalCodes ?_ g hg
        have hcp1 : IsClassical (Wtot n) (copyRange 0 (inB n) (mLen n) ++
            copyRange (cPos n t) (inB n + mLen n) (Wcfg n)) := by
          refine IsClassical.append.mpr ⟨hcopy_cl (by dsimp only [inB]; omega)
              (by dsimp only [Wtot, sPos, oPos, fPos, baseSteps, inB, inBLen, scrLen]; omega), ?_⟩
          intro c hc; obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hc; rw [List.mem_range] at hj
          exact ⟨rfl, by
            dsimp only [Wtot, sPos, oPos, fPos, cPos, baseSteps, inB, inBLen, scrLen] at *
            simp [WellFormed]; omega⟩
        have hgQ := isClassical_bitVecGadgetCodes (W := Wtot n)
          (inPos := inB n) (outPos := qPos n t) (scrPos := sPos n)
          (inLen := mLen n + Wcfg n) (outLen := 2 * S n + 1) (code := cQry n)
          (by dsimp only [qPos, cPos, baseSteps, inB, inBLen]; omega)
          (by dsimp only [sPos, oPos, fPos, qPos, cPos] at *; omega)
          (by
            have h1 : (cQry n).1.length ≤ maxG n := (le_max_left _ _).trans (le_max_right _ _)
            have h2 : 2 * S n + 1 ≤ max (2 * S n + 1) (Wcfg n) := le_max_left _ _
            dsimp only [Wtot, scrLen, inBLen]; omega)
        exact IsClassical.append.mpr ⟨IsClassical.append.mpr ⟨hcp1, hgQ⟩, hcp1⟩
      · simp only [List.mem_flatMap, List.mem_range, List.mem_append, oracleKickbackCodes_eq,
          List.mem_cons, List.not_mem_nil, or_false] at hg
        obtain ⟨len, hlen, hg⟩ := hg
        rcases hg with (rfl | rfl | rfl) | rfl
        · exact ⟨by dsimp only [Wtot, sPos, oPos, fPos, aPos, uPos, qPos, cPos, scrLen]
              at *; omega, rfl⟩
        · refine ⟨?_, ?_⟩
          · rw [List.nodup_cons]
            refine ⟨fun hmem => ?_, List.nodup_range.map fun _ _ h => by omega⟩
            obtain ⟨j, hj, heq⟩ := List.mem_map.mp hmem; rw [List.mem_range] at hj
            dsimp only [aPos, uPos, qPos] at heq; omega
          · intro w hw
            rcases List.mem_cons.mp hw with rfl | hw
            · dsimp only [Wtot, sPos, oPos, fPos, aPos, uPos, qPos, cPos, scrLen] at *
              omega
            · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hw; rw [List.mem_range] at hj
              dsimp only [Wtot, sPos, oPos, fPos, qPos, cPos, scrLen] at *; omega
        · exact ⟨by dsimp only [Wtot, sPos, oPos, fPos, aPos, uPos, qPos, cPos, scrLen]
              at *; omega, rfl⟩
        · simp only [UnitaryOracleGateCode.wellFormed_gate,
            PhaseGateCode.WellFormed]
          refine ⟨by simp, ?_, ?_⟩
          · dsimp only [ansP, aPos, uPos]; simp; omega
          · intro w hw
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
            rcases hw with rfl | rfl | rfl <;>
              (dsimp only [Wtot, sPos, oPos, fPos, ansP, aPos, uPos, qPos, cPos, scrLen]
                at *; omega)
      · refine wellFormed_embedClassicalCodes ?_ g hg
        have hcp2 : IsClassical (Wtot n) ((copyRange 0 (inB n) (mLen n) ++
            copyRange (cPos n t) (inB n + mLen n) (Wcfg n)) ++
            [(false, inB n + mLen n + Wcfg n, [ansP n t])]) := by
          refine IsClassical.append.mpr ⟨IsClassical.append.mpr
            ⟨hcopy_cl (by dsimp only [inB]; omega)
              (by dsimp only [Wtot, sPos, oPos, fPos, baseSteps, inB, inBLen, scrLen]; omega),
            fun c hc => by
              obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hc; rw [List.mem_range] at hj
              exact ⟨rfl, by
                dsimp only [Wtot, sPos, oPos, fPos, cPos, baseSteps, inB, inBLen, scrLen] at *
                simp [WellFormed]; omega⟩⟩,
            fun c hc => by
              obtain rfl := List.mem_singleton.mp hc
              exact ⟨rfl, by
                dsimp only [Wtot, sPos, oPos, fPos, ansP, aPos, uPos, qPos, cPos, baseSteps, inB,
                  inBLen, scrLen] at *
                simp [WellFormed]; omega⟩⟩
        have hgN := isClassical_bitVecGadgetCodes (W := Wtot n)
          (inPos := inB n) (outPos := cPos n (t + 1)) (scrPos := sPos n)
          (inLen := mLen n + Wcfg n + 1) (outLen := Wcfg n) (code := cNxt n)
          (by dsimp only [cPos, baseSteps, inB, inBLen]; omega)
          (by dsimp only [sPos, oPos, fPos, cPos] at *; omega)
          (by
            have h1 : (cNxt n).1.length ≤ maxG n := (le_max_right _ _).trans (le_max_right _ _)
            have h2 : Wcfg n ≤ max (2 * S n + 1) (Wcfg n) := le_max_right _ _
            dsimp only [Wtot, scrLen, inBLen]; omega)
        exact IsClassical.append.mpr ⟨IsClassical.append.mpr ⟨hcp2, hgN⟩, hcp2⟩
    · exact hfin_wf g hg
  let Q : UniformUnitaryOracleVerifierFamily :=
    { width := Wtot
      gates := fullGates
      computableInPolyTime_width := hWtot_pt
      computableInPolyTime_gates := hfullGates_pt
      le_width := fun n => by
        dsimp only [Wtot, sPos, oPos, fPos, baseSteps, inB, inBLen, mLen]; omega
      width_pos := fun n => by
        dsimp only [Wtot, sPos, oPos, fPos, baseSteps, inB, inBLen, scrLen]; omega
      wellFormed := hWF
      witnessLength := fun n => n ^ i * p.eval n
      computableInPolyTime_witnessLength := by
        have hp_pt := ComputableInPolyTime.unary_eval p; fun_prop
      add_witnessLength_le := fun n => by
        dsimp only [Wtot, sPos, oPos, fPos, baseSteps, inB, inBLen, mLen]; omega }
  -- Exact deterministic simulation: `Q.classicalAcceptProb (classicalPhaseOracle O) x w = if V.eval
  -- O (x ++ w) then 1 else 0`!
  have hQ_prob (x w : List Bool) (hw : w.length = x.length ^ i * p.eval x.length) :
      Q.classicalAcceptProb (classicalPhaseOracle O) x w =
        if V.eval O (x ++ w) then 1 else 0 := by
    let n := x.length
    let z := x ++ w
    have hz_len : z.length = mLen n := by simp [z, mLen, n, hw]
    let F : List Bool → List Bool := fun prev =>
      if isRunningCfg (S n) prev then
        match V.step (z, decodeRunningMem prev) with
        | .halt a => haltCfg (S n) a
        | .next m' => cfgOfMem (S n) m'
        | .query q₀ m0 m1 => cfgOfMem (S n) (if O q₀ then m1 else m0)
      else prev
    let cfgOf (t : ℕ) : List Bool := F^[t] (cfgOfMem (S n) (V.initMem z))
    have hF_halt (b : Bool) (k : ℕ) : F^[k] (haltCfg (S n) b) = haltCfg (S n) b :=
      Function.iterate_fixed (by simp [F, isRunningCfg_haltCfg]) k
    have hcfg_run : ∀ (t : ℕ) (mem : List Bool), mem.length ≤ V.space (mLen n) →
        (∃ b, V.runSteps O z t mem = some b ∧ F^[t] (cfgOfMem (S n) mem) = haltCfg (S n) b) ∨
        (V.runSteps O z t mem = none ∧
          ∃ mem', mem'.length ≤ V.space (mLen n) ∧
            F^[t] (cfgOfMem (S n) mem) = cfgOfMem (S n) mem') := by
      intro t
      induction t with
      | zero => intro mem hm; exact Or.inr ⟨rfl, mem, hm, rfl⟩
      | succ t ih =>
        intro mem hm
        rw [Function.iterate_succ_apply]
        have hms : mem.length ≤ S n := hm.trans (hVS n)
        have hwf := V.step_len z mem (by rwa [hz_len])
        simp only [OracleSpaceMachine.runSteps_succ]
        cases hst : V.step (z, mem) with
        | halt a =>
          left; refine ⟨a, rfl, ?_⟩
          have hF1 : F (cfgOfMem (S n) mem) = haltCfg (S n) a := by
            simp [F, isRunningCfg_cfgOfMem hms, decodeRunningMem_cfgOfMem hms, hst]
          rw [hF1, hF_halt]
        | next m' =>
          rw [hst] at hwf
          have hF1 : F (cfgOfMem (S n) mem) = cfgOfMem (S n) m' := by
            simp [F, isRunningCfg_cfgOfMem hms, decodeRunningMem_cfgOfMem hms, hst]
          rw [hF1]
          exact ih m' (by rwa [← hz_len])
        | query q₀ m0 m1 =>
          rw [hst] at hwf
          have hF1 : F (cfgOfMem (S n) mem) = cfgOfMem (S n) (if O q₀ then m1 else m0) := by
            simp [F, isRunningCfg_cfgOfMem hms, decodeRunningMem_cfgOfMem hms, hst]
          rw [hF1]
          have hmb : (if O q₀ then m1 else m0).length ≤ V.space (mLen n) := by
            rw [← hz_len]; split_ifs <;> [exact hwf.2.2; exact hwf.2.1]
          exact ih _ hmb
    have hcfg_len : ∀ t, (cfgOf t).length = Wcfg n := fun t => by
      rcases hcfg_run t (V.initMem z) (by rw [← hz_len]; exact V.initMem_len z) with
        ⟨b, _, hb⟩ | ⟨_, mem', hm', hmem'⟩
      · rw [show cfgOf t = haltCfg (S n) b from hb]; exact length_haltCfg (S n) b
      · rw [show cfgOf t = cfgOfMem (S n) mem' from hmem']
        exact length_cfgOfMem (hm'.trans (hVS n))
    have hcfg_final_bits : ((cfgOf (T n)).getD 0 false && (cfgOf (T n)).getD 1 false) =
        V.eval O z := by
      simp only [OracleTimeMachine.eval_eq, hz_len, show V.timeBound.eval (mLen n) = T n from rfl]
      rcases hcfg_run (T n) (V.initMem z) (by rw [← hz_len]; exact V.initMem_len z) with
        ⟨b, hb_run, hb_cfg⟩ | ⟨hnone, mem', _, hmem'⟩
      · rw [hb_run, show cfgOf (T n) = haltCfg (S n) b from hb_cfg]; simp [haltCfg_eq]
      · rw [hnone, show cfgOf (T n) = cfgOfMem (S n) mem' from hmem']; simp [cfgOfMem_eq]
    -- Step 0: init gadget places `cfgOf 0` at `cPos n 0`, preserving `z` and keeping `≥ cPos n 0 +
    -- Wcfg n` zero!
    have hinit_state : ∃ X₀ : Fin (Wtot n) → Bool,
        (ofOracleCodes (Wtot n) (classicalPhaseOracle O)
          (embedClassicalCodes
            (bitVecGadgetCodes 0 (cPos n 0) (sPos n) (mLen n) (Wcfg n) (cInit n)))).eval
          (ket (inputState (Wtot n) z)) = ket X₀ ∧
        (∀ j < mLen n, readBit X₀ j = z.getD j false) ∧
        (∀ j < inBLen n, readBit X₀ (inB n + j) = false) ∧
        (∀ j < Wcfg n, readBit X₀ (cPos n 0 + j) = (cfgOf 0).getD j false) ∧
        (∀ p, cPos n 0 + Wcfg n ≤ p → readBit X₀ p = false) := by
      have hcl := isClassical_bitVecGadgetCodes (W := Wtot n)
        (inPos := 0) (outPos := cPos n 0) (scrPos := sPos n)
        (inLen := mLen n) (outLen := Wcfg n) (code := cInit n)
        (by dsimp only [cPos, baseSteps, inB, inBLen]; omega)
        (by dsimp only [sPos, oPos, fPos, cPos]; omega)
        (by
          have h1 : (cInit n).1.length ≤ maxG n := le_max_left _ _
          have h2 : Wcfg n ≤ max (2 * S n + 1) (Wcfg n) := le_max_right _ _
          dsimp only [Wtot, scrLen, inBLen]; omega)
      refine ⟨classicalRun (bitVecGadgetCodes 0 (cPos n 0) (sPos n) (mLen n) (Wcfg n) (cInit n))
          (inputState (Wtot n) z), eval_embedClassicalCodes_ket _ hcl _, ?_⟩
      obtain ⟨hY1, hY2⟩ := readBit_classicalRun_bitVecGadgetCodes (W := Wtot n)
        (inPos := 0) (outPos := cPos n 0) (scrPos := sPos n)
        (inLen := mLen n) (outLen := Wcfg n) (code := cInit n)
        (by dsimp only [cPos, baseSteps, inB, inBLen]; omega)
        (by dsimp only [sPos, oPos, fPos, cPos]; omega)
        (by
          have h1 : (cInit n).1.length ≤ maxG n := le_max_left _ _
          have h2 : Wcfg n ≤ max (2 * S n + 1) (Wcfg n) := le_max_right _ _
          dsimp only [Wtot, scrLen, inBLen]; omega)
        (inputState (Wtot n) z)
        (fun j _ => readBit_inputState_of_le (by
          rw [hz_len]; dsimp only [cPos, baseSteps, inB, inBLen]; omega))
        (fun j _ => readBit_inputState_of_le (by
          rw [hz_len]; dsimp only [sPos, oPos, fPos, baseSteps, inB, inBLen]; omega))
      refine ⟨fun j hj => by
          rw [hY2 j (Or.inl (by dsimp only [cPos, baseSteps, inB, inBLen]; omega)),
            readBit_inputState (by
              rw [hz_len]; dsimp only [Wtot, sPos, oPos, fPos, baseSteps, inB]; omega)],
        fun j hj => by
          rw [hY2 _ (Or.inl (by
              dsimp only [cPos, baseSteps, inB, inBLen] at hj ⊢; simp only [zero_mul, add_zero]
              omega)),
            readBit_inputState_of_le (by rw [hz_len]; dsimp only [inB]; omega)],
        fun j hj => ?_, fun p hp => by
          rw [hY2 p (Or.inr hp), readBit_inputState_of_le (by
            rw [hz_len]; dsimp only [cPos, baseSteps, inB, inBLen] at hp; omega)]⟩
      rw [hY1 j hj]
      have hxs : ((List.range (mLen n)).map fun k => readBit (inputState (Wtot n) z) (0 + k)) =
        z := by
        refine List.ext_getElem (by simp [hz_len]) fun k hk _ => ?_
        simp only [List.length_map, List.length_range] at hk
        simp only [List.getElem_map, List.getElem_range, zero_add]
        rw [readBit_inputState (by
            rw [hz_len]; dsimp only [Wtot, sPos, oPos, fPos, baseSteps, inB]; omega),
          List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
        rfl
      rw [hxs]
      exact hC_init_eval n z j hz_len hj
    -- Inductive invariant across steps `t = 0 .. T n`!
    obtain ⟨X₀, hX₀_eval, hX₀_z, hX₀_inB, hX₀_cfg, hX₀_hi⟩ := hinit_state
    have hsteps_inv : ∀ t ≤ T n, ∃ Xt : Fin (Wtot n) → Bool,
        (ofOracleCodes (Wtot n) (classicalPhaseOracle O)
          ((List.range t).flatMap (oneStep n))).eval (ket X₀) = ket Xt ∧
        (∀ j < mLen n, readBit Xt j = z.getD j false) ∧
        (∀ j < inBLen n, readBit Xt (inB n + j) = false) ∧
        (∀ j < Wcfg n, readBit Xt (cPos n t + j) = (cfgOf t).getD j false) ∧
        (∀ p, cPos n t + Wcfg n ≤ p → readBit Xt p = false) := by
      intro t ht
      induction t with
      | zero => exact ⟨X₀, by simp [ofOracleCodes_eq_filterMap], hX₀_z, hX₀_inB, hX₀_cfg, hX₀_hi⟩
      | succ t ih =>
        obtain ⟨Xt, hXt_eval, hXt_z, hXt_inB, hXt_cfg, hXt_hi⟩ := ih (by omega)
        have hst_le : (t + 1) * stepStride n ≤ T n * stepStride n := Nat.mul_le_mul_right _ ht
        have hst_exp : (t + 1) * stepStride n = t * stepStride n + stepStride n := by ring
        have hst_val : stepStride n = Wcfg n + (2 * S n + 1) + (S n + 1) + 1 := rfl
        have hcPos_step : cPos n (t + 1) = cPos n t + stepStride n := by
          dsimp only [cPos]; rw [hst_exp]; omega
        have hcPos_le_fPos : cPos n (t + 1) ≤ fPos n := by
          dsimp only [cPos, fPos]; omega
        rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, ofOracleCodes_append,
          Circuit.eval_append, hXt_eval]
        -- Phase 1: `cpIn1 ++ gQ ++ cpIn1` computes `polyPHQueryVec V (S n) z (cfgOf t)` into `qPos
        -- n t`!
        let cpIn1 := copyRange 0 (inB n) (mLen n) ++
          copyRange (cPos n t) (inB n + mLen n) (Wcfg n)
        let gQ := bitVecGadgetCodes (inB n) (qPos n t) (sPos n)
          (mLen n + Wcfg n) (2 * S n + 1) (cQry n)
        have hcp1_cl : IsClassical (Wtot n) cpIn1 := by
          refine IsClassical.append.mpr ⟨?_, ?_⟩ <;>
            (intro c hc; obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hc; rw [List.mem_range] at hj;
             exact ⟨rfl, by
               dsimp only [Wtot, sPos, oPos, fPos, cPos, baseSteps, inB, inBLen, scrLen] at *
               simp [WellFormed]; omega⟩)
        have hgQ_cl := isClassical_bitVecGadgetCodes (W := Wtot n)
          (inPos := inB n) (outPos := qPos n t) (scrPos := sPos n)
          (inLen := mLen n + Wcfg n) (outLen := 2 * S n + 1) (code := cQry n)
          (by dsimp only [qPos, cPos, baseSteps, inB, inBLen]; omega)
          (by dsimp only [sPos, oPos, fPos, qPos, cPos] at *; omega)
          (by
            have h1 : (cQry n).1.length ≤ maxG n := (le_max_left _ _).trans (le_max_right _ _)
            have h2 : 2 * S n + 1 ≤ max (2 * S n + 1) (Wcfg n) := le_max_left _ _
            dsimp only [Wtot, scrLen, inBLen]; omega)
        set Y1 := classicalRun (cpIn1 ++ gQ ++ cpIn1) Xt
        have hcp1_run (Z : Fin (Wtot n) → Bool) (p : ℕ) :
            readBit (classicalRun cpIn1 Z) p =
              if inB n ≤ p ∧ p < inB n + mLen n then
                readBit Z p ^^ readBit Z (p - inB n)
              else if inB n + mLen n ≤ p ∧ p < inB n + mLen n + Wcfg n then
                readBit Z p ^^ readBit Z (cPos n t + (p - (inB n + mLen n)))
              else readBit Z p := by
          have hc0 := readBit_classicalRun_copyRange (W := Wtot n) (src := 0) (dst := inB n)
            (len := mLen n) (Or.inl (by dsimp only [inB]; omega))
            (by dsimp only [Wtot, sPos, oPos, fPos, baseSteps, inB, inBLen, scrLen]; omega)
            (by dsimp only [Wtot, sPos, oPos, fPos, baseSteps, inB, inBLen, scrLen]; omega) Z
          rw [classicalRun_append,
            readBit_classicalRun_copyRange (src := cPos n t) (dst := inB n + mLen n) (len := Wcfg n)
              (Or.inr (by dsimp only [cPos, baseSteps, inB, inBLen]; omega))
              (by dsimp only [Wtot, sPos, oPos, fPos, cPos] at *; omega)
              (by dsimp only [Wtot, sPos, oPos, fPos, baseSteps, inB, inBLen, scrLen]; omega)]
          by_cases h1 : inB n ≤ p ∧ p < inB n + mLen n
          · rw [ite_eq_right (by omega), ite_eq_left h1, hc0 p, ite_eq_left h1, Nat.zero_add]
          · rw [ite_eq_right h1]
            by_cases h2 : inB n + mLen n ≤ p ∧ p < inB n + mLen n + Wcfg n
            · rw [ite_eq_left h2, ite_eq_left h2, hc0 p, ite_eq_right h1,
                hc0 (cPos n t + (p - (inB n + mLen n))),
                ite_eq_right (by dsimp only [cPos, baseSteps, inB, inBLen]; omega)]
            · rw [ite_eq_right h2, ite_eq_right h2, hc0 p, ite_eq_right h1]
        set X1a := classicalRun cpIn1 Xt
        obtain ⟨hQ1, hQ2⟩ := readBit_classicalRun_bitVecGadgetCodes (W := Wtot n)
          (inPos := inB n) (outPos := qPos n t) (scrPos := sPos n)
          (inLen := mLen n + Wcfg n) (outLen := 2 * S n + 1) (code := cQry n)
          (by dsimp only [qPos, cPos, baseSteps, inB, inBLen]; omega)
          (by dsimp only [sPos, oPos, fPos, qPos, cPos] at *; omega)
          (by
            have h1 : (cQry n).1.length ≤ maxG n := (le_max_left _ _).trans (le_max_right _ _)
            have h2 : 2 * S n + 1 ≤ max (2 * S n + 1) (Wcfg n) := le_max_left _ _
            dsimp only [Wtot, scrLen, inBLen]; omega)
          X1a
          (fun j _ => by
            rw [hcp1_run, ite_eq_right (by dsimp only [qPos, cPos, baseSteps, inB, inBLen]; omega),
              ite_eq_right (by dsimp only [qPos, cPos, baseSteps, inB, inBLen]; omega),
              hXt_hi _ (by dsimp only [qPos]; omega)])
          (fun j _ => by
            rw [hcp1_run,
              ite_eq_right (by dsimp only [sPos, oPos, fPos, baseSteps, inB, inBLen]; omega),
              ite_eq_right (by dsimp only [sPos, oPos, fPos, baseSteps, inB, inBLen]; omega),
              hXt_hi _ (by dsimp only [sPos, oPos, fPos, cPos] at *; omega)])
        have hX1a_xs : ((List.range (mLen n + Wcfg n)).map fun k => readBit X1a (inB n + k)) =
            z ++ cfgOf t := by
          refine List.ext_getElem (by simp [hz_len, hcfg_len]) fun k hk _ => ?_
          simp only [List.length_map, List.length_range] at hk
          simp only [List.getElem_map, List.getElem_range]
          rw [hcp1_run]
          by_cases hk1 : k < mLen n
          · rw [ite_eq_left (by omega), hXt_inB k (by dsimp only [inBLen]; omega), Bool.false_xor,
              Nat.add_sub_cancel_left, hXt_z k hk1, List.getElem_append_left (by omega),
              List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
            rfl
          · rw [ite_eq_right (by omega), ite_eq_left (by omega),
              hXt_inB k (by dsimp only [inBLen]; omega), Bool.false_xor,
              show inB n + k - (inB n + mLen n) = k - mLen n by omega,
              hXt_cfg (k - mLen n) (by omega),
              List.getElem_append_right (by omega),
              List.getD_eq_getElem?_getD,
              List.getElem?_eq_getElem (by rw [hcfg_len]; omega), Option.getD_some]
            congr 1; omega
        have hY1_q (j : ℕ) (hj : j < 2 * S n + 1) :
            readBit Y1 (qPos n t + j) = (polyPHQueryVec V (S n) z (cfgOf t)).getD j false := by
          rw [show Y1 = classicalRun cpIn1 (classicalRun gQ X1a) by simp [Y1, X1a,
            classicalRun_append],
            hcp1_run, ite_eq_right (by dsimp only [qPos, cPos, baseSteps, inB, inBLen]; omega),
            ite_eq_right (by dsimp only [qPos, cPos, baseSteps, inB, inBLen]; omega),
            hQ1 j hj, hX1a_xs]
          exact hC_qry_eval n z (cfgOf t) j hz_len (hcfg_len t) hj
        have hY1_other (p : ℕ) (hp : p < qPos n t ∨ qPos n t + (2 * S n + 1) ≤ p) :
            readBit Y1 p = readBit Xt p := by
          rw [show Y1 = classicalRun cpIn1 (classicalRun gQ X1a) by simp [Y1, X1a,
            classicalRun_append],
            hcp1_run]
          by_cases h1 : inB n ≤ p ∧ p < inB n + mLen n
          · rw [ite_eq_left h1,
              hQ2 p (Or.inl (by dsimp only [qPos, cPos, baseSteps, inB, inBLen] at h1 ⊢; omega)),
              hQ2 (p - inB n) (Or.inl (by
                dsimp only [qPos, cPos, baseSteps, inB, inBLen] at h1 ⊢; omega)),
              hcp1_run, ite_eq_left h1, hcp1_run,
              ite_eq_right (by dsimp only [inB] at h1 ⊢; omega),
              ite_eq_right (by dsimp only [inB] at h1 ⊢; omega),
              Bool.xor_assoc, Bool.xor_self, Bool.xor_false]
          · rw [ite_eq_right h1]
            by_cases h2 : inB n + mLen n ≤ p ∧ p < inB n + mLen n + Wcfg n
            · rw [ite_eq_left h2,
                hQ2 p (Or.inl (by dsimp only [qPos, cPos, baseSteps, inB, inBLen] at h2 ⊢; omega)),
                hQ2 (cPos n t + (p - (inB n + mLen n)))
                  (Or.inl (by dsimp only [qPos] at h2 ⊢; omega)),
                hcp1_run, ite_eq_right h1, ite_eq_left h2, hcp1_run,
                ite_eq_right (by dsimp only [cPos, baseSteps, inB, inBLen]; omega),
                ite_eq_right (by dsimp only [cPos, baseSteps, inB, inBLen]; omega),
                Bool.xor_assoc, Bool.xor_self, Bool.xor_false]
            · rw [ite_eq_right h2, hQ2 p hp, hcp1_run, ite_eq_right h1, ite_eq_right h2]
        -- Phase 2: `kick` computes the oracle answer into `ansP n t`!
        let ansVal : Bool :=
          if isRunningCfg (S n) (cfgOf t) then
            match V.step (z, decodeRunningMem (cfgOf t)) with
            | .query q₀ _ _ => if q₀.length ≤ S n then O q₀ else false
            | _ => false
          else false
        have hkick_eval : ∃ Y2 : Fin (Wtot n) → Bool,
            (ofOracleCodes (Wtot n) (classicalPhaseOracle O)
              ((List.range (S n + 1)).flatMap fun len =>
                oracleKickbackCodes (aPos n t + len)
                  ((List.range len).map fun j => qPos n t + j) ++
                [.gate (false, false, ansP n t, [uPos n t + len, aPos n t + len])])).eval
              (ket Y1) = ket Y2 ∧
            readBit Y2 (ansP n t) = ansVal ∧
            (∀ p, (p < aPos n t ∨ ansP n t + 1 ≤ p) → readBit Y2 p = readBit Y1 p) :=
          classicalOracles_kick_step O V rfl rfl rfl
            (by dsimp only [Wtot, sPos, oPos, fPos, ansP, aPos, uPos, qPos, cPos, scrLen] at *
                omega)
            z (cfgOf t) Y1 hY1_q (fun p hp => by
              rw [hY1_other p (Or.inr (by dsimp only [aPos, uPos, qPos] at hp ⊢; omega)),
                hXt_hi p (by dsimp only [aPos, uPos, qPos] at hp ⊢; omega)])
        -- Phase 3: `cpIn2 ++ gN ++ cpIn2` computes `cfgOf (t + 1)` into `cPos n (t + 1)`!
        let cpIn2 := cpIn1 ++ [(false, inB n + mLen n + Wcfg n, [ansP n t])]
        let gN := bitVecGadgetCodes (inB n) (cPos n (t + 1)) (sPos n)
          (mLen n + Wcfg n + 1) (Wcfg n) (cNxt n)
        have hcp2_cl : IsClassical (Wtot n) cpIn2 := by
          refine IsClassical.append.mpr ⟨hcp1_cl, fun c hc => ?_⟩
          obtain rfl := List.mem_singleton.mp hc
          exact ⟨rfl, by
            dsimp only [Wtot, sPos, oPos, fPos, ansP, aPos, uPos, qPos, cPos, baseSteps, inB,
              inBLen, scrLen] at *
            simp [WellFormed]; omega⟩
        have hgN_cl := isClassical_bitVecGadgetCodes (W := Wtot n)
          (inPos := inB n) (outPos := cPos n (t + 1)) (scrPos := sPos n)
          (inLen := mLen n + Wcfg n + 1) (outLen := Wcfg n) (code := cNxt n)
          (by dsimp only [cPos, baseSteps, inB, inBLen]; omega)
          (by dsimp only [sPos, oPos, fPos, cPos] at *; omega)
          (by
            have h1 : (cNxt n).1.length ≤ maxG n := (le_max_right _ _).trans (le_max_right _ _)
            have h2 : Wcfg n ≤ max (2 * S n + 1) (Wcfg n) := le_max_right _ _
            dsimp only [Wtot, scrLen, inBLen]; omega)
        obtain ⟨Y2, hY2_eval, hY2_ans, hY2_other⟩ := hkick_eval
        have hcp2_run (Z : Fin (Wtot n) → Bool) (p : ℕ) :
            readBit (classicalRun cpIn2 Z) p =
              if p = inB n + mLen n + Wcfg n then readBit Z p ^^ readBit Z (ansP n t)
              else readBit (classicalRun cpIn1 Z) p := by
          rw [show cpIn2 = cpIn1 ++ [(false, inB n + mLen n + Wcfg n, [ansP n t])] from rfl,
            classicalRun_append, classicalRun_cons, classicalRun_nil, readBit_classicalStep]
          simp only [target_mk, controls_mk, List.all_cons, List.all_nil, Bool.and_true,
            show inB n + mLen n + Wcfg n < Wtot n by
              dsimp only [Wtot, sPos, oPos, fPos, baseSteps, inB, inBLen, scrLen]; omega, and_true]
          by_cases hp : p = inB n + mLen n + Wcfg n
          · subst hp
            simp only [↓reduceIte, decide_true, Bool.true_and]
            rw [hcp1_run, ite_eq_right (by omega), ite_eq_right (by omega), hcp1_run,
              ite_eq_right (by
                dsimp only [ansP, aPos, uPos, qPos, cPos, baseSteps, inB, inBLen]; omega),
              ite_eq_right (by
                dsimp only [ansP, aPos, uPos, qPos, cPos, baseSteps, inB, inBLen]; omega)]
          · simp [hp]
        set X2a := classicalRun cpIn2 Y2
        set Y3 := classicalRun (cpIn2 ++ gN ++ cpIn2) Y2
        have hY2_lo (p : ℕ) (hp : p < qPos n t) : readBit Y2 p = readBit Xt p := by
          rw [hY2_other p (Or.inl (by dsimp only [aPos, uPos]; omega)), hY1_other p (Or.inl hp)]
        have hY2_hi (p : ℕ) (hp : cPos n (t + 1) ≤ p) : readBit Y2 p = false := by
          have h1 : ansP n t + 1 ≤ p := by
            dsimp only [ansP, aPos, uPos, qPos] at *; omega
          have h2 : qPos n t + (2 * S n + 1) ≤ p := by
            dsimp only [qPos] at *; omega
          have h3 : cPos n t + Wcfg n ≤ p := by dsimp only [qPos] at h2; omega
          rw [hY2_other p (Or.inr h1), hY1_other p (Or.inr h2), hXt_hi p h3]
        obtain ⟨hN1, hN2⟩ := readBit_classicalRun_bitVecGadgetCodes (W := Wtot n)
          (inPos := inB n) (outPos := cPos n (t + 1)) (scrPos := sPos n)
          (inLen := mLen n + Wcfg n + 1) (outLen := Wcfg n) (code := cNxt n)
          (by dsimp only [cPos, baseSteps, inB, inBLen]; omega)
          (by dsimp only [sPos, oPos, fPos, cPos] at *; omega)
          (by
            have h1 : (cNxt n).1.length ≤ maxG n := (le_max_right _ _).trans (le_max_right _ _)
            have h2 : Wcfg n ≤ max (2 * S n + 1) (Wcfg n) := le_max_right _ _
            dsimp only [Wtot, scrLen, inBLen]; omega)
          X2a
          (fun j _ => by
            rw [hcp2_run, ite_eq_right (by dsimp only [cPos, baseSteps, inB, inBLen]; omega),
              hcp1_run, ite_eq_right (by dsimp only [cPos, baseSteps, inB, inBLen]; omega),
              ite_eq_right (by dsimp only [cPos, baseSteps, inB, inBLen]; omega),
              hY2_hi _ (by omega)])
          (fun j _ => by
            rw [hcp2_run,
              ite_eq_right (by dsimp only [sPos, oPos, fPos, baseSteps, inB, inBLen]; omega),
              hcp1_run,
              ite_eq_right (by dsimp only [sPos, oPos, fPos, baseSteps, inB, inBLen]; omega),
              ite_eq_right (by dsimp only [sPos, oPos, fPos, baseSteps, inB, inBLen]; omega),
              hY2_hi _ (by dsimp only [sPos, oPos, fPos, cPos] at *; omega)])
        have hX2a_xs : ((List.range (mLen n + Wcfg n + 1)).map fun k => readBit X2a (inB n + k)) =
            z ++ cfgOf t ++ [ansVal] := by
          refine List.ext_getElem (by simp [hz_len, hcfg_len]; omega) fun k hk _ => ?_
          simp only [List.length_map, List.length_range] at hk
          simp only [List.getElem_map, List.getElem_range]
          rw [hcp2_run]
          by_cases hk3 : k = mLen n + Wcfg n
          · subst hk3
            rw [ite_eq_left (by omega),
              hY2_lo _ (by dsimp only [qPos, cPos, baseSteps, inB, inBLen]; omega),
              hXt_inB (mLen n + Wcfg n) (by dsimp only [inBLen]; omega), Bool.false_xor, hY2_ans,
              List.getElem_append_right (by simp [hz_len, hcfg_len])]
            simp [hz_len, hcfg_len]
          · rw [ite_eq_right (by omega), hcp1_run]
            by_cases hk1 : k < mLen n
            · rw [ite_eq_left (by omega),
                hY2_lo _ (by dsimp only [qPos, cPos, baseSteps, inB, inBLen]; omega),
                hY2_lo _ (by dsimp only [qPos, cPos, baseSteps, inB, inBLen]; omega),
                hXt_inB k (by dsimp only [inBLen]; omega), Bool.false_xor, Nat.add_sub_cancel_left,
                hXt_z k hk1, List.getElem_append_left (by simp [hz_len]; omega),
                List.getElem_append_left (by omega), List.getD_eq_getElem?_getD,
                List.getElem?_eq_getElem (by omega)]
              rfl
            · rw [ite_eq_right (by omega), ite_eq_left (by omega),
                hY2_lo _ (by dsimp only [qPos, cPos, baseSteps, inB, inBLen]; omega),
                hY2_lo _ (by dsimp only [qPos]; omega),
                hXt_inB k (by dsimp only [inBLen]; omega), Bool.false_xor,
                show inB n + k - (inB n + mLen n) = k - mLen n by omega,
                hXt_cfg (k - mLen n) (by omega),
                List.getElem_append_left (by simp [hz_len, hcfg_len]; omega),
                List.getElem_append_right (by omega), List.getD_eq_getElem?_getD,
                List.getElem?_eq_getElem (by rw [hcfg_len]; omega), Option.getD_some]
              congr 1; omega
        have hY3_eval : (ofOracleCodes (Wtot n) (classicalPhaseOracle O) (oneStep n t)).eval
            (ket Xt) = ket Y3 := by
          unfold oneStep
          rw [ofOracleCodes_append, ofOracleCodes_append, Circuit.eval_append, Circuit.eval_append,
            eval_embedClassicalCodes_ket _ (IsClassical.append.mpr
              ⟨IsClassical.append.mpr ⟨hcp1_cl, hgQ_cl⟩, hcp1_cl⟩),
            hY2_eval,
            eval_embedClassicalCodes_ket _ (IsClassical.append.mpr
              ⟨IsClassical.append.mpr ⟨hcp2_cl, hgN_cl⟩, hcp2_cl⟩)]
        have hY3_cfg (j : ℕ) (hj : j < Wcfg n) :
            readBit Y3 (cPos n (t + 1) + j) = (cfgOf (t + 1)).getD j false := by
          rw [show Y3 = classicalRun cpIn2 (classicalRun gN X2a) by simp [Y3, X2a,
            classicalRun_append],
            hcp2_run, ite_eq_right (by dsimp only [cPos, baseSteps, inB, inBLen]; omega),
            hcp1_run, ite_eq_right (by dsimp only [cPos, baseSteps, inB, inBLen]; omega),
            ite_eq_right (by dsimp only [cPos, baseSteps, inB, inBLen]; omega),
            hN1 j hj, hX2a_xs]
          rw [hC_nxt_eval n z (cfgOf t) ansVal j hz_len (hcfg_len t) hj]
          -- Check `nextCfgVec n z (cfgOf t) ansVal = cfgOf (t + 1)`!
          congr 1
          rw [show cfgOf (t + 1) = F (cfgOf t) from Function.iterate_succ_apply' F t _]
          simp only [polyPHNextCfgVec_eq, ansVal, F]
          have hS_eq : c * (n + n ^ i * Polynomial.eval n p + 1) ^ d = S n := rfl
          simp only [hS_eq]
          rcases hcfg_run t (V.initMem z) (by rw [← hz_len]; exact V.initMem_len z) with
            ⟨b, _, hb⟩ | ⟨_, mem', hm', hmem'⟩
          · rw [show cfgOf t = haltCfg (S n) b from hb]; simp [isRunningCfg_haltCfg]
          · have hms : mem'.length ≤ S n := hm'.trans (hVS n)
            rw [show cfgOf t = cfgOfMem (S n) mem' from hmem']
            simp only [isRunningCfg_cfgOfMem hms, decodeRunningMem_cfgOfMem hms, ↓reduceIte]
            have hwf := V.step_len z mem' (by rwa [hz_len])
            cases hst : V.step (z, mem') with
            | halt a => rfl
            | next m' => rfl
            | query q₀ m0 m1 =>
              rw [hst] at hwf
              have hq0 := hwf.1
              have hq1 : q₀.length ≤ V.space (mLen n) := by rwa [hz_len] at hq0
              have hqL : q₀.length ≤ S n := hq1.trans (hVS n)
              simp [hqL]
        refine ⟨Y3, hY3_eval, ?_, ?_, hY3_cfg, ?_⟩
        · intro j hj
          rw [show Y3 = classicalRun cpIn2 (classicalRun gN X2a) by simp [Y3, X2a,
            classicalRun_append],
            hcp2_run, ite_eq_right (by dsimp only [inB]; omega),
            hcp1_run, ite_eq_right (by dsimp only [inB]; omega),
            ite_eq_right (by dsimp only [inB]; omega),
            hN2 j (Or.inl (by dsimp only [cPos, baseSteps, inB, inBLen]; omega)),
            hcp2_run, ite_eq_right (by dsimp only [inB]; omega),
            hcp1_run, ite_eq_right (by dsimp only [inB]; omega),
            ite_eq_right (by dsimp only [inB]; omega),
            hY2_lo j (by dsimp only [qPos, cPos, baseSteps, inB, inBLen]; omega), hXt_z j hj]
        · intro j hj
          rw [show Y3 = classicalRun cpIn2 (classicalRun gN X2a) by simp [Y3, X2a,
            classicalRun_append],
            hcp2_run]
          by_cases hj3 : j = mLen n + Wcfg n
          · subst hj3
            rw [ite_eq_left (by omega),
              hN2 _ (Or.inl (by dsimp only [cPos, baseSteps, inB, inBLen]; omega)),
              hN2 (ansP n t) (Or.inl (by dsimp only [ansP, aPos, uPos, qPos] at *; omega)),
              hcp2_run, ite_eq_left (by omega), hcp2_run,
              ite_eq_right (by
                dsimp only [ansP, aPos, uPos, qPos, cPos, baseSteps, inB, inBLen]; omega),
              hcp1_run,
              ite_eq_right (by
                dsimp only [ansP, aPos, uPos, qPos, cPos, baseSteps, inB, inBLen]; omega),
              ite_eq_right (by
                dsimp only [ansP, aPos, uPos, qPos, cPos, baseSteps, inB, inBLen]; omega),
              Bool.xor_assoc, Bool.xor_self, Bool.xor_false,
              hY2_lo _ (by dsimp only [qPos, cPos, baseSteps, inB, inBLen]; omega), hXt_inB _ hj]
          · rw [ite_eq_right (by omega), hcp1_run]
            by_cases hj1 : j < mLen n
            · rw [ite_eq_left (by omega),
                hN2 _ (Or.inl (by dsimp only [cPos, baseSteps, inB, inBLen]; omega)),
                hN2 (inB n + j -
                  inB n) (Or.inl (by dsimp only [cPos, baseSteps, inB, inBLen]; omega)),
                hcp2_run, ite_eq_right (by omega), hcp1_run, ite_eq_left (by omega),
                hcp2_run, ite_eq_right (by dsimp only [inB]; omega), hcp1_run,
                ite_eq_right (by dsimp only [inB]; omega),
                ite_eq_right (by dsimp only [inB]; omega), Bool.xor_assoc, Bool.xor_self,
                Bool.xor_false,
                hY2_lo _ (by dsimp only [qPos, cPos, baseSteps, inB, inBLen]; omega), hXt_inB j hj]
            · rw [ite_eq_right (by omega), ite_eq_left (by dsimp only [inBLen] at hj; omega),
                hN2 _ (Or.inl (by dsimp only [cPos, baseSteps, inB, inBLen] at hj ⊢; omega)),
                hN2 (cPos n t + (inB n + j - (inB n + mLen n)))
                  (Or.inl (by dsimp only [inBLen] at hj; omega)),
                hcp2_run, ite_eq_right (by omega), hcp1_run, ite_eq_right (by omega),
                ite_eq_left (by dsimp only [inBLen] at hj; omega),
                hcp2_run, ite_eq_right (by dsimp only [cPos, baseSteps, inB, inBLen]; omega),
                hcp1_run, ite_eq_right (by dsimp only [cPos, baseSteps, inB, inBLen]; omega),
                ite_eq_right (by dsimp only [cPos, baseSteps, inB, inBLen]; omega),
                Bool.xor_assoc, Bool.xor_self, Bool.xor_false,
                hY2_lo _ (by dsimp only [qPos, cPos, baseSteps, inB, inBLen] at hj ⊢; omega),
                hXt_inB j hj]
        · intro p hp
          rw [show Y3 = classicalRun cpIn2 (classicalRun gN X2a) by simp [Y3, X2a,
            classicalRun_append],
            hcp2_run, ite_eq_right (by dsimp only [cPos, baseSteps, inB, inBLen] at hp ⊢; omega),
            hcp1_run, ite_eq_right (by dsimp only [cPos, baseSteps, inB, inBLen] at hp ⊢; omega),
            ite_eq_right (by dsimp only [cPos, baseSteps, inB, inBLen] at hp ⊢; omega),
            hN2 p (Or.inr hp),
            hcp2_run, ite_eq_right (by dsimp only [cPos, baseSteps, inB, inBLen] at hp ⊢; omega),
            hcp1_run, ite_eq_right (by dsimp only [cPos, baseSteps, inB, inBLen] at hp ⊢; omega),
            ite_eq_right (by dsimp only [cPos, baseSteps, inB, inBLen] at hp ⊢; omega),
            hY2_hi p (by omega)]
    -- Apply final Toffoli + swap onto qubit `0`!
    obtain ⟨XT, hXT_eval, _, _, hXT_cfg, hXT_hi⟩ := hsteps_inv (T n) le_rfl
    have hfin_cl : IsClassical (Wtot n)
        ([(false, oPos n, [fPos n, fPos n + 1])] ++ swapCodes (oPos n)) := by
      refine IsClassical.append.mpr ⟨?_, ?_⟩
      · intro c hc; obtain rfl := List.mem_singleton.mp hc
        exact ⟨rfl, by
          dsimp only [Wtot, sPos, oPos, fPos, Wcfg, scrLen]
          simp [WellFormed]; omega⟩
      · exact isClassical_swapCodes
          (by dsimp only [oPos, fPos, baseSteps, inB, inBLen, Wcfg]; omega)
          (by dsimp only [Wtot, sPos, oPos, scrLen]; omega)
    have hbit0 : readBit (classicalRun
        ([(false, oPos n, [fPos n, fPos n + 1])] ++ swapCodes (oPos n)) XT) 0 = V.eval O z := by
      rw [classicalRun_append, readBit_classicalRun_swapCodes
          (by dsimp only [oPos, fPos, baseSteps, inB, inBLen, Wcfg]; omega)
          (by dsimp only [Wtot, sPos, oPos, scrLen]; omega),
        classicalRun_cons, classicalRun_nil, readBit_classicalStep]
      have ho_lt : oPos n < Wtot n := by dsimp only [Wtot, sPos, oPos, scrLen]; omega
      have ho_zero : readBit XT (oPos n) = false :=
        hXT_hi (oPos n) (by dsimp only [oPos, fPos, cPos]; omega)
      have hf0 : readBit XT (fPos n) = (cfgOf (T n)).getD 0 false := by
        simpa [fPos, cPos] using hXT_cfg 0 (by dsimp only [Wcfg]; omega)
      have hf1 : readBit XT (fPos n + 1) = (cfgOf (T n)).getD 1 false := by
        simpa [fPos, cPos] using hXT_cfg 1 (by dsimp only [Wcfg]; omega)
      simp only [target_mk, controls_mk, List.all_cons, List.all_nil, Bool.and_true, ho_lt,
        and_true, decide_true, Bool.true_and, ho_zero, Bool.false_xor, hf0, hf1, hcfg_final_bits]
    simp only [UniformUnitaryOracleVerifierFamily.classicalAcceptProb_eq, oracleAcceptProb_eq]
    change measureProb ((ofOracleCodes (Wtot n) (classicalPhaseOracle O) (fullGates n)).eval
      (ket (inputState (Wtot n) z))) (accepting (Wtot n)) = _
    simp only [fullGates, ofOracleCodes_append, Circuit.eval_append]
    rw [hX₀_eval, hXT_eval, eval_embedClassicalCodes_ket _ hfin_cl, measureProb_ket]
    have hmem : classicalRun ([(false, oPos n, [fPos n, fPos n + 1])] ++ swapCodes (oPos n)) XT ∈
        accepting (Wtot n) ↔ V.eval O z = true := by
      rw [mem_accepting (Q.width_pos n),
        ← readBit_of_lt
          (classicalRun ([(false, oPos n, [fPos n, fPos n + 1])] ++ swapCodes (oPos n)) XT)
          (Q.width_pos n),
        hbit0]
    simp only [hmem]; rfl
  -- Finish membership in `PromisePolyQCPHWithOracle (classicalPhaseOracle O)`!
  refine Set.mem_iUnion.mpr ⟨i, p, Q, fun _ => rfl, fun x hx => ?_, fun x hx => ?_⟩
  · have hlen_mono : ∀ q ns (P Q : List Bool → Prop),
        (∀ w, w.length = ns.sum → P w → Q w) → Alternation q ns P → Alternation q ns Q := by
      intro q ns; induction ns generalizing q with
      | nil => intro P Q h hP; exact h [] rfl hP
      | cons _ _ ih =>
        intro P Q h hP; cases q
        · exact fun w hw => ih true _ _ (fun v hv => h (w ++ v) (by simp [hw, hv])) (hP w hw)
        · obtain ⟨w, hw, hP'⟩ := hP
          exact ⟨w, hw, ih false _ _ (fun v hv => h (w ++ v) (by simp [hw, hv])) hP'⟩
    refine hlen_mono true _ _ _ (fun w hw hV => ?_) (hyes x hx)
    rw [List.sum_replicate, smul_eq_mul] at hw
    rw [hQ_prob x w hw, hV]; norm_num
  · have hlen_mono : ∀ q ns (P Q : List Bool → Prop),
        (∀ w, w.length = ns.sum → P w → Q w) → Alternation q ns P → Alternation q ns Q := by
      intro q ns; induction ns generalizing q with
      | nil => intro P Q h hP; exact h [] rfl hP
      | cons _ _ ih =>
        intro P Q h hP; cases q
        · exact fun w hw => ih true _ _ (fun v hv => h (w ++ v) (by simp [hw, hv])) (hP w hw)
        · obtain ⟨w, hw, hP'⟩ := hP
          exact ⟨w, hw, ih false _ _ (fun v hv => h (w ++ v) (by simp [hw, hv])) hP'⟩
    refine hlen_mono false _ _ _ (fun w hw hV => ?_) (hno x hx)
    rw [List.sum_replicate, smul_eq_mul] at hw
    rw [hQ_prob x w hw, hV]; norm_num

/-! ### Main Theorem (Lemma 3.2): `PSPACE^O = polyPH^O = polyQCPH^O` -/

/-- **Lemma 3.2 (promise problems)**: For every classical oracle `O`,
`PromisePSPACE^O = PromisePolyPH^O = PromisePolyQCPH^O`. -/
theorem PromisePSPACEWithOracle_eq_PromisePolyPHWithOracle_eq_PromisePolyQCPHWithOracle
    (O : ClassicalOracle) :
    PromisePSPACEWithOracle O = PromisePolyPHWithOracle O ∧
      PromisePolyPHWithOracle O = PromisePolyQCPHWithOracle (classicalPhaseOracle O) := by
  have h1 : PromisePSPACEWithOracle O ⊆ PromisePolyPHWithOracle O :=
    PromisePSPACEWithOracle_subset_PromisePolyPHWithOracle O
  have h2 : PromisePolyPHWithOracle O ⊆ PromisePolyQCPHWithOracle (classicalPhaseOracle O) :=
    PromisePolyPHWithOracle_subset_PromisePolyQCPHWithOracle O
  have h3 : PromisePolyQCPHWithOracle (classicalPhaseOracle O) ⊆ PromisePSPACEWithOracle O :=
    PromisePolyQCPHWithOracle_classical_subset_PromisePSPACEWithOracle O
  exact ⟨Set.Subset.antisymm h1 (h2.trans h3), Set.Subset.antisymm h2 (h3.trans h1)⟩

/-- **Lemma 3.2 (decision languages)**: For every classical oracle `O`,
`PSPACE^O = polyPH^O = polyQCPH^O`. -/
theorem PSPACEWithOracle_eq_PolyPHWithOracle_eq_PolyQCPHWithOracle (O : ClassicalOracle) :
    PSPACEWithOracle O = PolyPHWithOracle O ∧
      PolyPHWithOracle O = PolyQCPHWithOracle (classicalPhaseOracle O) := by
  obtain ⟨h1, h2⟩ :=
    PromisePSPACEWithOracle_eq_PromisePolyPHWithOracle_eq_PromisePolyQCPHWithOracle O
  constructor <;> ext A
  · simp [mem_PSPACEWithOracle_iff, mem_PolyPHWithOracle_iff, h1]
  · simp [mem_PolyPHWithOracle_iff, mem_PolyQCPHWithOracle_iff, h2]

end Papers.arxiv_2504_19470
