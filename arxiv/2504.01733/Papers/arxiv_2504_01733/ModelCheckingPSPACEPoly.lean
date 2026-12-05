module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaolong Liang, Yì N. Wáng, "Epistemic
   Skills: Reasoning about Knowledge and Oblivion", arXiv:2504.01733,
   https://arxiv.org/abs/2504.01733, DOI: https://doi.org/10.46298/lmcs-22(2:21)2026. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_01733.ModelCheckingPSPACEGame

import Papers.arxiv_2504_01733.ModelCheckingP
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Iteration
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Tactic.PolyTime
import Mathlib.Tactic.Basic

/-!
# Section 3.2: Polynomial-Time Computability of the Hintikka Game Verifier

This module proves `computableInPolyTime_mcGameVerifier` and
`computableInPolyTime_gameRoundsPerStep` for the alternating Hintikka game verifier defined in
`ModelCheckingPSPACEGame.lean`.
-/

public section

namespace Papers.arxiv_2504_01733

open Cslib.Complexity Turing.MultiTapeTM

section GameVerifierPoly

private abbrev encGameParams : GameParams ↪ List Bool :=
  encPair encFinModel (encPair (encList encNat) (encPair (encList encNat) encUnary))

private abbrev encGameState : GameState ↪ List Bool :=
  encPair (encList encFormulaToken)
    (encPair encCapTable (encPair encUnary (encPair encBool (encPair encUnary encBits))))

@[fun_prop]
private theorem computableInPolyTime_skipStep :
    ComputableInPolyTime skipStep (encPair encUnary (encList encFormulaToken))
      (encPair encUnary (encList encFormulaToken)) := by
  let P := ℕ × List FormulaToken
  let encP := encPair encUnary (encList encFormulaToken)
  have hstop : ComputableInPolyTime (fun p : P => p.1 == 0 || p.2.isEmpty) encP encBool := by
    dsimp only [P, encP]; polytime
  have hhd : ComputableInPolyTime (fun p : P => p.2.headD (FormulaKind.atom, 0, []))
      encP encFormulaToken :=
    ComputableInPolyTime.listHeadDWithInput (ComputableInPolyTime.snd encUnary _)
      (ComputableInPolyTime.const (FormulaKind.atom, 0, []))
  have hkind : ComputableInPolyTime (fun p : P => (p.2.headD (.atom, 0, [])).1)
      encP encFormulaKind :=
    (ComputableInPolyTime.fst encFormulaKind (encPair encNat (encList encNat))).comp hhd
  have hcA : ComputableInPolyTime (fun p : P => (p.2.headD (.atom, 0, [])).1 == .atom)
      encP encBool :=
    (by polytime : ComputableInPolyTime (fun k : FormulaKind => k == .atom)
      encFormulaKind encBool).comp hkind
  have hcI : ComputableInPolyTime (fun p : P => (p.2.headD (.atom, 0, [])).1 == .imp)
      encP encBool :=
    (by polytime : ComputableInPolyTime (fun k : FormulaKind => k == .imp)
      encFormulaKind encBool).comp hkind
  have htl : ComputableInPolyTime (fun p : P => p.2.tail) encP (encList encFormulaToken) := by
    dsimp only [P, encP]; polytime
  have hm1 : ComputableInPolyTime (fun p : P => (p.1 - 1, p.2.tail)) encP encP :=
    (by dsimp only [P, encP]; polytime :
      ComputableInPolyTime (fun p : P => p.1 - 1) encP encUnary).prod htl
  have hp1 : ComputableInPolyTime (fun p : P => (p.1 + 1, p.2.tail)) encP encP :=
    (by dsimp only [P, encP]; polytime :
      ComputableInPolyTime (fun p : P => p.1 + 1) encP encUnary).prod htl
  have hs0 : ComputableInPolyTime (fun p : P => (p.1, p.2.tail)) encP encP :=
    (ComputableInPolyTime.fst encUnary _).prod htl
  exact ComputableInPolyTime.ite hstop ComputableInPolyTime.id'
    (ComputableInPolyTime.ite hcA hm1 (ComputableInPolyTime.ite hcI hp1 hs0))

@[fun_prop]
private theorem computableInPolyTime_skipFormula :
    ComputableInPolyTime skipFormula (encList encFormulaToken) (encList encFormulaToken) := by
  have hiter : ComputableInPolyTime (fun ts : List FormulaToken => skipStep^[ts.length] (1, ts))
      (encList encFormulaToken) (encPair encUnary (encList encFormulaToken)) := by
    refine (ComputableInPolyTime.iterate_spec
      (count := List.length) (init := fun ts => (1, ts)) (step := skipStep)
      (by polytime) (by polytime) computableInPolyTime_skipStep
      (invariant := fun ts i st => st.1 ≤ i + 1 ∧ st.2 <:+ ts)
      (fun ts => ⟨le_rfl, List.suffix_refl ts⟩)
      (fun ts i st _ ⟨h1, h2⟩ => ⟨by
        show (skipStep st).1 ≤ i + 1 + 1
        simp only [skipStep_def]; split_ifs <;> (try dsimp only) <;> omega,
        (skipStep_suffix st).trans h2⟩)
      (size := fun ts => 2 * (ts.length + 1) + 2 * (encList encFormulaToken ts).length + 4)
      ((((PolyBounded.const 2).mul
        ((ComputableInPolyTime.length_list encFormulaToken).polyBounded.add
          (.const 1))).add ((PolyBounded.const 2).mul PolyBounded.self)).add (.const 4))
      (fun ts i st hi ⟨h1, h2⟩ => by
        have hlen := length_encList_of_suffix encFormulaToken h2
        simp only [encPair_apply, List.length_append, length_frame, encUnary_apply,
          List.length_replicate]
        omega)).1
  exact (ComputableInPolyTime.snd encUnary (encList encFormulaToken)).comp hiter

@[fun_prop]
private theorem computableInPolyTime_gReachStep :
    ComputableInPolyTime
      (fun p : (EvalParams × CapTable × List ℕ) × List Bool =>
        gReachStep p.1.1.1 p.1.1.2.1 p.1.1.2.2 p.1.2.1 p.1.2.2 p.2)
      (encPair (encPair encEvalParams (encPair encCapTable (encList encNat))) (encList encBool))
      (encList encBool) := by
  simp only [gReachStep_def, encCapTable_def]
  polytime

@[fun_prop]
private theorem computableInPolyTime_gPathBool :
    ComputableInPolyTime
      (fun p : (EvalParams × CapTable × List ℕ) × ℕ × ℕ =>
        gPathBool p.1.1.1 p.1.1.2.1 p.1.1.2.2 p.1.2.1 p.1.2.2 p.2.1 p.2.2)
      (encPair (encPair encEvalParams (encPair encCapTable (encList encNat)))
        (encPair encUnary encUnary)) encBool := by
  simp only [gPathBool_def]
  let encP := encPair encEvalParams (encPair encCapTable (encList encNat))
  let encIn := encPair encP (encPair encUnary encUnary)
  have hpar : ComputableInPolyTime (fun p : (EvalParams × CapTable × List ℕ) × ℕ × ℕ => p.1)
      encIn encP := ComputableInPolyTime.fst encP (encPair encUnary encUnary)
  have hcnt : ComputableInPolyTime
      (fun p : (EvalParams × CapTable × List ℕ) × ℕ × ℕ => p.1.1.1.numWorlds + 1)
      encIn encUnary := by dsimp only [encIn, encP]; simp only [encCapTable_def]; polytime
  have hinit : ComputableInPolyTime
      (fun p : (EvalParams × CapTable × List ℕ) × ℕ × ℕ =>
        (List.range (p.1.1.1.numWorlds + 1)).map fun y =>
          gStepBool p.1.1.1 p.1.1.2.1 p.1.1.2.2 p.1.2.1 p.1.2.2 p.2.1 y)
      encIn (encList encBool) := by dsimp only [encIn, encP]; simp only [encCapTable_def]; polytime
  have hiter : ComputableInPolyTime
      (fun p : (EvalParams × CapTable × List ℕ) × ℕ × ℕ =>
        (gReachStep p.1.1.1 p.1.1.2.1 p.1.1.2.2 p.1.2.1 p.1.2.2)^[p.1.1.1.numWorlds + 1]
          ((List.range (p.1.1.1.numWorlds + 1)).map fun y =>
            gStepBool p.1.1.1 p.1.1.2.1 p.1.1.2.2 p.1.2.1 p.1.2.2 p.2.1 y))
      encIn (encList encBool) := by
    refine ComputableInPolyTime.iterateWith
      (step := fun par r => gReachStep par.1.1 par.1.2.1 par.1.2.2 par.2.1 par.2.2 r)
      hpar hcnt hinit computableInPolyTime_gReachStep
      ((PolyBounded.const 3).mul hcnt.polyBounded) ?_
    intro p i _
    have hlen : ((gReachStep p.1.1.1 p.1.1.2.1 p.1.1.2.2 p.1.2.1 p.1.2.2)^[i]
        ((List.range (p.1.1.1.numWorlds + 1)).map fun y =>
          gStepBool p.1.1.1 p.1.1.2.1 p.1.1.2.2 p.1.2.1 p.1.2.2 p.2.1 y)).length =
        p.1.1.1.numWorlds + 1 := by
      cases i with
      | zero => simp
      | succ i => rw [Function.iterate_succ_apply']; simp [gReachStep_def]
    exact (length_encList_bool_le _).trans (by rw [hlen])
  have hu : ComputableInPolyTime
      (fun p : (EvalParams × CapTable × List ℕ) × ℕ × ℕ => p.2.2) encIn encUnary := by
    dsimp only [encIn, encP]; polytime
  have hget : ComputableInPolyTime (fun q : List Bool × ℕ => q.1.getD q.2 false)
      (encPair (encList encBool) encUnary) encBool := by polytime
  exact hget.comp (hiter.prod hu)

@[fun_prop]
private theorem computableInPolyTime_playerBits :
    ComputableInPolyTime (fun p : Bool × ℕ × List Bool => playerBits p.1 p.2.1 p.2.2)
      (encPair encBool (encPair encUnary encBits)) (encList encBool) := by
  simp only [playerBits_def]
  let P := Bool × ℕ × List Bool
  let encP := encPair encBool (encPair encUnary encBits)
  have hidx : ComputableInPolyTime
      (fun q : P × ℕ => if q.1.1 = true then 2 * q.2 else 2 * q.2 + 1)
      (encPair encP encUnary) encUnary := by dsimp only [P, encP]; polytime
  have hbits : ComputableInPolyTime (fun q : P × ℕ => q.1.2.2)
      (encPair encP encUnary) encBits := by dsimp only [P, encP]; polytime
  have hitem : ComputableInPolyTime
      (fun q : P × ℕ => q.1.2.2.getD (if q.1.1 = true then 2 * q.2 else 2 * q.2 + 1) false)
      (encPair encP encUnary) encBool :=
    ComputableInPolyTime.bitsGetDWithInput hbits hidx false
  exact ComputableInPolyTime.mapWithInput
    (by dsimp only [P, encP]; polytime : ComputableInPolyTime
      (fun p : P => List.range p.2.1) encP (encList encUnary))
    hitem

@[fun_prop]
private theorem computableInPolyTime_applyQuantMask :
    ComputableInPolyTime
      (fun p : (List ℕ × List ℕ) × CapTable × FormulaKind × ℕ × List Bool =>
        applyQuantMask p.1.1 p.1.2 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)
      (encPair (encPair (encList encNat) (encList encNat))
        (encPair encCapTable (encPair encFormulaKind (encPair encNat (encList encBool)))))
      encCapTable := by
  let Q := ((List ℕ × List ℕ) × CapTable × FormulaKind × ℕ × List Bool) × ℕ
  let encP := encPair (encPair (encList encNat) (encList encNat))
    (encPair encCapTable (encPair encFormulaKind (encPair encNat (encList encBool))))
  let encQ := encPair encP encUnary
  have hrowQ : ComputableInPolyTime (fun q : Q => q.1.2.1.getD q.2 []) encQ (encList encBool) :=
    ComputableInPolyTime.listGetDWithInput
      (by dsimp only [Q, encQ, encP]; simp only [encCapTable_def]; polytime)
      (by dsimp only [Q, encQ, encP]; simp only [encCapTable_def]; polytime) []
  have hmaskQ : ComputableInPolyTime (fun x : Q × ℕ => x.1.1.2.2.2.2)
      (encPair encQ encUnary) (encList encBool) := by
    dsimp only [Q, encQ, encP]; simp only [encCapTable_def]; polytime
  have hrangeQ : ComputableInPolyTime (fun q : Q => List.range q.1.1.2.length)
      encQ (encList encUnary) := by
    dsimp only [Q, encQ, encP]; simp only [encCapTable_def]; polytime
  have h1 : ComputableInPolyTime
      (fun q : Q => (List.range q.1.1.2.length).map fun j =>
        (q.1.2.1.getD q.2 []).getD j false || q.1.2.2.2.2.getD j false)
      encQ (encList encBool) :=
    ComputableInPolyTime.mapWithInput
      (f := fun (q : Q) (j : ℕ) => (q.1.2.1.getD q.2 []).getD j false || q.1.2.2.2.2.getD j false)
      hrangeQ
      ((by polytime : ComputableInPolyTime (fun x : Bool × Bool => x.1 || x.2)
          (encPair encBool encBool) encBool).comp
        ((ComputableInPolyTime.listGetDWithInput
            (hrowQ.comp (ComputableInPolyTime.fst encQ encUnary))
            (ComputableInPolyTime.snd encQ encUnary) false).prod
          (ComputableInPolyTime.listGetDWithInput hmaskQ
            (ComputableInPolyTime.snd encQ encUnary) false)))
  have h2 : ComputableInPolyTime
      (fun q : Q => (List.range q.1.1.2.length).map fun j =>
        (q.1.2.1.getD q.2 []).getD j false && !(q.1.2.2.2.2.getD j false))
      encQ (encList encBool) :=
    ComputableInPolyTime.mapWithInput
      (f := fun (q : Q) (j : ℕ) =>
        (q.1.2.1.getD q.2 []).getD j false && !(q.1.2.2.2.2.getD j false))
      hrangeQ
      ((by polytime : ComputableInPolyTime (fun x : Bool × Bool => x.1 && !x.2)
          (encPair encBool encBool) encBool).comp
        ((ComputableInPolyTime.listGetDWithInput
            (hrowQ.comp (ComputableInPolyTime.fst encQ encUnary))
            (ComputableInPolyTime.snd encQ encUnary) false).prod
          (ComputableInPolyTime.listGetDWithInput hmaskQ
            (ComputableInPolyTime.snd encQ encUnary) false)))
  have h3 : ComputableInPolyTime
      (fun q : Q => (List.range q.1.1.2.length).map fun j => q.1.2.2.2.2.getD j false)
      encQ (encList encBool) := by
    dsimp only [Q, encQ, encP]; simp only [encCapTable_def]; polytime
  have h4 : ComputableInPolyTime
      (fun q : Q => if q.2 < q.1.2.1.length then q.1.2.1.getD q.2 []
        else List.replicate q.1.1.2.length false)
      encQ (encList encBool) := by
    dsimp only [Q, encQ, encP]; simp only [encCapTable_def]; polytime
  have hc1 : ComputableInPolyTime (fun q : Q => q.1.1.1.getD q.2 0 == q.1.2.2.2.1)
      encQ encBool := by
    have hag : ComputableInPolyTime (fun q : Q => q.1.1.1) encQ (encList encNat) := by
      dsimp only [Q, encQ, encP]; simp only [encCapTable_def]; polytime
    have hidx : ComputableInPolyTime (fun q : Q => q.2) encQ encUnary := by
      dsimp only [Q, encQ, encP]; simp only [encCapTable_def]; polytime
    have hget : ComputableInPolyTime (fun q : Q => q.1.1.1.getD q.2 0) encQ encNat :=
      ComputableInPolyTime.listGetDWithInput hag hidx 0
    have ha : ComputableInPolyTime (fun q : Q => q.1.2.2.2.1) encQ encNat := by
      dsimp only [Q, encQ, encP]; simp only [encCapTable_def]; polytime
    exact ComputableInPolyTime.beq hget ha
  have hc2 : ComputableInPolyTime (fun q : Q => q.1.2.2.1 == FormulaKind.boxPlus)
      encQ encBool := by dsimp only [Q, encQ, encP]; simp only [encCapTable_def]; polytime
  have hc3 : ComputableInPolyTime (fun q : Q => q.1.2.2.1 == FormulaKind.boxMinus)
      encQ encBool := by dsimp only [Q, encQ, encP]; simp only [encCapTable_def]; polytime
  have hrow : ComputableInPolyTime
      (fun x : ((List ℕ × List ℕ) × CapTable × FormulaKind × ℕ × List Bool) × ℕ =>
        if (x.1.1.1.getD x.2 0 == x.1.2.2.2.1) = true then
          if (x.1.2.2.1 == FormulaKind.boxPlus) = true then
            (List.range x.1.1.2.length).map fun j =>
              (x.1.2.1.getD x.2 []).getD j false || x.1.2.2.2.2.getD j false
          else if (x.1.2.2.1 == FormulaKind.boxMinus) = true then
            (List.range x.1.1.2.length).map fun j =>
              (x.1.2.1.getD x.2 []).getD j false && !(x.1.2.2.2.2.getD j false)
          else (List.range x.1.1.2.length).map fun j => x.1.2.2.2.2.getD j false
        else if x.2 < x.1.2.1.length then x.1.2.1.getD x.2 []
        else List.replicate x.1.1.2.length false)
      (encPair encP encUnary) (encList encBool) :=
    ComputableInPolyTime.ite hc1
      (ComputableInPolyTime.ite hc2 h1 (ComputableInPolyTime.ite hc3 h2 h3)) h4
  have hmap := ComputableInPolyTime.mapWithInput
    (f := fun p i =>
      if (p.1.1.getD i 0 == p.2.2.2.1) = true then
        if (p.2.2.1 == FormulaKind.boxPlus) = true then
          (List.range p.1.2.length).map fun j =>
            (p.2.1.getD i []).getD j false || p.2.2.2.2.getD j false
        else if (p.2.2.1 == FormulaKind.boxMinus) = true then
          (List.range p.1.2.length).map fun j =>
            (p.2.1.getD i []).getD j false && !(p.2.2.2.2.getD j false)
        else (List.range p.1.2.length).map fun j => p.2.2.2.2.getD j false
      else if i < p.2.1.length then p.2.1.getD i []
      else List.replicate p.1.2.length false)
    (by dsimp only [encP]; simp only [encCapTable_def]; polytime : ComputableInPolyTime
      (fun p : (List ℕ × List ℕ) × CapTable × FormulaKind × ℕ × List Bool =>
        List.range p.1.1.length)
      encP (encList encUnary))
    hrow
  refine hmap.of_enc_eq fun p => congrArg encCapTable ?_
  simp only [applyQuantMask_def]
  congr 1; funext i
  by_cases ha : (p.1.1.getD i 0 == p.2.2.2.1) = true
  · simp only [ha, ↓reduceIte]
  · simp only [ha]
    by_cases hb : i < p.2.1.length <;> simp [hb, List.getD_eq_getElem?_getD]

@[fun_prop]
private theorem computableInPolyTime_mcGameStep :
    ComputableInPolyTime (fun p : GameParams × GameState => mcGameStep p.1 p.2)
      (encPair encGameParams encGameState) encGameState := by
  let P := GameParams × GameState
  let encP := encPair encGameParams encGameState
  have hM : ComputableInPolyTime (fun p : P => p.1.1) encP encFinModel := by
    dsimp only [P, encP]; unfold encGameParams encGameState; polytime
  have hAg : ComputableInPolyTime (fun p : P => p.1.2.1) encP (encList encNat) := by
    dsimp only [P, encP]; unfold encGameParams encGameState; polytime
  have hSk : ComputableInPolyTime (fun p : P => p.1.2.2.1) encP (encList encNat) := by
    dsimp only [P, encP]; unfold encGameParams encGameState; polytime
  have hSkLen : ComputableInPolyTime (fun p : P => p.1.2.2.1.length) encP encUnary :=
    (ComputableInPolyTime.length_list encNat).comp hSk
  have hstop : ComputableInPolyTime (fun p : P => p.2.2.2.2.2.1 != 0 || p.2.1.isEmpty)
      encP encBool := by dsimp only [P, encP]; unfold encGameParams encGameState; polytime
  have hst : ComputableInPolyTime (fun p : P => p.2) encP encGameState :=
    ComputableInPolyTime.snd encGameParams encGameState
  have hrem : ComputableInPolyTime (fun p : P => p.2.1) encP (encList encFormulaToken) := by
    dsimp only [P, encP]; unfold encGameParams encGameState; polytime
  have hrem' : ComputableInPolyTime (fun p : P => p.2.1.tail) encP (encList encFormulaToken) :=
    (ComputableInPolyTime.listTail encFormulaToken).comp hrem
  have hbits' : ComputableInPolyTime (fun p : P => p.2.2.2.2.2.2.drop (2 * p.1.2.2.2))
      encP encBits := by dsimp only [P, encP]; unfold encGameParams encGameState; polytime
  have hchunk : ComputableInPolyTime (fun p : P => p.2.2.2.2.2.2.take (2 * p.1.2.2.2))
      encP encBits := by dsimp only [P, encP]; unfold encGameParams encGameState; polytime
  have htok : ComputableInPolyTime (fun p : P => p.2.1.headD (FormulaKind.atom, 0, []))
      encP encFormulaToken :=
    ComputableInPolyTime.listHeadDWithInput hrem
      (ComputableInPolyTime.const (FormulaKind.atom, 0, []))
  have htkind : ComputableInPolyTime (fun p : P => (p.2.1.headD (.atom, 0, [])).1)
      encP encFormulaKind :=
    (ComputableInPolyTime.fst encFormulaKind _).comp htok
  have hta : ComputableInPolyTime (fun p : P => (p.2.1.headD (.atom, 0, [])).2.1)
      encP encNat :=
    (ComputableInPolyTime.fst encNat _).comp ((ComputableInPolyTime.snd encFormulaKind _).comp htok)
  have htG : ComputableInPolyTime
      (fun p : P => (p.2.1.headD (.atom, 0, [])).2.1 :: (p.2.1.headD (.atom, 0, [])).2.2)
      encP (encList encNat) :=
    (ComputableInPolyTime.cons encNat).comp ((ComputableInPolyTime.snd encFormulaKind _).comp htok)
  have hcap : ComputableInPolyTime (fun p : P => p.2.2.1) encP encCapTable := by
    dsimp only [P, encP]; unfold encGameParams encGameState; polytime
  have hw : ComputableInPolyTime (fun p : P => p.2.2.2.1) encP encUnary := by
    dsimp only [P, encP]; unfold encGameParams encGameState; polytime
  have hpol : ComputableInPolyTime (fun p : P => p.2.2.2.2.1) encP encBool := by
    dsimp only [P, encP]; unfold encGameParams encGameState; polytime
  have hnpol : ComputableInPolyTime (fun p : P => !p.2.2.2.2.1) encP encBool :=
    (by polytime : ComputableInPolyTime (fun b : Bool => !b) encBool encBool).comp hpol
  have hu : ComputableInPolyTime
      (fun p : P => (playerBits (!p.2.2.2.2.1) p.1.1.numWorlds
        (p.2.2.2.2.2.2.take (2 * p.1.2.2.2))).countP id) encP encUnary := by
    have hpb := computableInPolyTime_playerBits.comp
      (hnpol.prod ((computableInPolyTime_finModel_numWorlds.comp hM).prod hchunk))
    exact (by polytime : ComputableInPolyTime (fun l : List Bool => l.countP id)
      (encList encBool) encUnary).comp hpb
  have hmk : ∀ {f1 : P → List FormulaToken} {f2 : P → CapTable} {f3 : P → ℕ}
      {f4 : P → Bool} {f5 : P → ℕ} {f6 : P → List Bool},
      ComputableInPolyTime f1 encP (encList encFormulaToken) →
      ComputableInPolyTime f2 encP encCapTable →
      ComputableInPolyTime f3 encP encUnary →
      ComputableInPolyTime f4 encP encBool →
      ComputableInPolyTime f5 encP encUnary →
      ComputableInPolyTime f6 encP encBits →
      ComputableInPolyTime (fun p : P => (f1 p, f2 p, f3 p, f4 p, f5 p, f6 p))
        encP encGameState := fun h1 h2 h3 h4 h5 h6 =>
    h1.prod (h2.prod (h3.prod (h4.prod (h5.prod h6))))
  have h0 : ComputableInPolyTime (fun _ : P => (0 : ℕ)) encP encUnary :=
    ComputableInPolyTime.const 0
  have hpolStatus : ComputableInPolyTime (fun p : P => if p.2.2.2.2.1 then (1 : ℕ) else 2)
      encP encUnary :=
    ComputableInPolyTime.ite hpol (ComputableInPolyTime.const 1) (ComputableInPolyTime.const 2)
  have hmodal : ∀ {acc : P → Bool}, ComputableInPolyTime acc encP encBool →
      ComputableInPolyTime
        (fun p : P => if acc p then
            (p.2.1.tail, p.2.2.1, (playerBits (!p.2.2.2.2.1) p.1.1.numWorlds
              (p.2.2.2.2.2.2.take (2 * p.1.2.2.2))).countP id, p.2.2.2.2.1, 0,
              p.2.2.2.2.2.2.drop (2 * p.1.2.2.2))
          else
            (p.2.1.tail, p.2.2.1, p.2.2.2.1, p.2.2.2.2.1,
              if p.2.2.2.2.1 then 1 else 2, p.2.2.2.2.2.2.drop (2 * p.1.2.2.2)))
        encP encGameState := fun hacc =>
    ComputableInPolyTime.ite hacc (hmk hrem' hcap hu hpol h0 hbits')
      (hmk hrem' hcap hw hpol hpolStatus hbits')
  have bAtom : ComputableInPolyTime (fun p : P =>
      let t := p.2.1.headD (.atom, 0, [])
      (p.2.1.tail, p.2.2.1, p.2.2.2.1, p.2.2.2.2.1,
        if ((p.1.1.valAtoms p.2.2.2.1).elem t.2.1 == p.2.2.2.2.1) then 1 else 2,
        p.2.2.2.2.2.2.drop (2 * p.1.2.2.2))) encP encGameState := by
    have hval := computableInPolyTime_valAtoms.comp (hM.prod hw)
    have helem : ComputableInPolyTime (fun q : List ℕ × ℕ => q.1.elem q.2)
        (encPair (encList encNat) encNat) encBool := by polytime
    have hwon : ComputableInPolyTime
        (fun p : P =>
          (p.1.1.valAtoms p.2.2.2.1).elem (p.2.1.headD (.atom, 0, [])).2.1 == p.2.2.2.2.1)
        encP encBool :=
      (by polytime : ComputableInPolyTime (fun q : Bool × Bool => q.1 == q.2)
        (encPair encBool encBool) encBool).comp ((helem.comp (hval.prod hta)).prod hpol)
    exact hmk hrem' hcap hw hpol
      (ComputableInPolyTime.ite hwon (ComputableInPolyTime.const 1) (ComputableInPolyTime.const 2))
      hbits'
  have bNeg := hmk hrem' hcap hw hnpol h0 hbits'
  have bImp := ComputableInPolyTime.ite
    (ComputableInPolyTime.listHeadDWithInput
      (computableInPolyTime_playerBits.comp
        (hpol.prod ((ComputableInPolyTime.const 1).prod hchunk)))
      (ComputableInPolyTime.const false))
    (hmk (computableInPolyTime_skipFormula.comp hrem') hcap hw hpol h0 hbits')
    bNeg
  have bKnow := hmodal (computableInPolyTime_rowSubsetEdge hM hSk
    (computableInPolyTime_lookupCapRow hAg hSkLen hcap hta) hw hu)
  have hEp : ComputableInPolyTime (fun p : P => (p.1.1, p.1.2.1, p.1.2.2.1))
      encP encEvalParams := hM.prod (hAg.prod hSk)
  have bCommon := hmodal (computableInPolyTime_gPathBool.comp
    ((hEp.prod (hcap.prod htG)).prod (hw.prod hu)))
  have bDistrib : ComputableInPolyTime (fun p : P =>
      let t := p.2.1.headD (.atom, 0, [])
      let unionRow := (List.range p.1.2.2.1.length).map fun j =>
        (t.2.1 :: t.2.2).any fun a => (lookupCapRow p.1.2.1 p.1.2.2.1.length p.2.2.1 a).getD j false
      if rowSubsetEdge p.1.1 p.1.2.2.1 unionRow p.2.2.2.1
          ((playerBits (!p.2.2.2.2.1) p.1.1.numWorlds
            (p.2.2.2.2.2.2.take (2 * p.1.2.2.2))).countP id) then
        (p.2.1.tail, p.2.2.1, (playerBits (!p.2.2.2.2.1) p.1.1.numWorlds
          (p.2.2.2.2.2.2.take (2 * p.1.2.2.2))).countP id, p.2.2.2.2.1, 0,
          p.2.2.2.2.2.2.drop (2 * p.1.2.2.2))
      else
        (p.2.1.tail, p.2.2.1, p.2.2.2.1, p.2.2.2.2.1,
          if p.2.2.2.2.1 then 1 else 2, p.2.2.2.2.2.2.drop (2 * p.1.2.2.2)))
      encP encGameState := by
    have hrow : ComputableInPolyTime
        (fun p : P => (List.range p.1.2.2.1.length).map fun j =>
          ((p.2.1.headD (.atom, 0, [])).2.1 :: (p.2.1.headD (.atom, 0, [])).2.2).any fun a =>
            (lookupCapRow p.1.2.1 p.1.2.2.1.length p.2.2.1 a).getD j false)
        encP (encList encBool) := by
      let hp := (ComputableInPolyTime.fst encP encUnary).comp
        (ComputableInPolyTime.fst (encPair encP encUnary) encNat)
      have hcell : ComputableInPolyTime
          (fun q : (P × ℕ) × ℕ =>
            (lookupCapRow q.1.1.1.2.1 q.1.1.1.2.2.1.length q.1.1.2.2.1 q.2).getD q.1.2 false)
          (encPair (encPair encP encUnary) encNat) encBool :=
        ComputableInPolyTime.listGetDWithInput
          (computableInPolyTime_lookupCapRow
            (hAg.comp hp) (hSkLen.comp hp) (hcap.comp hp) (ComputableInPolyTime.snd _ encNat))
          ((ComputableInPolyTime.snd encP encUnary).comp (ComputableInPolyTime.fst _ encNat)) false
      have htG' : ComputableInPolyTime
          (fun x : P × ℕ =>
            (x.1.2.1.headD (.atom, 0, [])).2.1 :: (x.1.2.1.headD (.atom, 0, [])).2.2)
          (encPair encP encUnary) (encList encNat) :=
        htG.comp (ComputableInPolyTime.fst encP encUnary)
      have hany : ComputableInPolyTime
          (fun x : P × ℕ =>
            ((x.1.2.1.headD (.atom, 0, [])).2.1 :: (x.1.2.1.headD (.atom, 0, [])).2.2).any fun a =>
              (lookupCapRow x.1.1.2.1 x.1.1.2.2.1.length x.1.2.2.1 a).getD x.2 false)
          (encPair encP encUnary) encBool :=
        ComputableInPolyTime.anyWithInput
          (test := fun (q : P × ℕ) (a : ℕ) =>
            (lookupCapRow q.1.1.2.1 q.1.1.2.2.1.length q.1.2.2.1 a).getD q.2 false)
          htG' hcell
      exact ComputableInPolyTime.mapWithInput
        (f := fun (p : P) (j : ℕ) =>
          ((p.2.1.headD (.atom, 0, [])).2.1 :: (p.2.1.headD (.atom, 0, [])).2.2).any fun a =>
            (lookupCapRow p.1.2.1 p.1.2.2.1.length p.2.2.1 a).getD j false)
        ((ComputableInPolyTime.unary_range' ComputableInPolyTime.id').comp hSkLen) hany
    exact hmodal (computableInPolyTime_rowSubsetEdge hM hSk hrow hw hu)
  have bEvery := hmodal (computableInPolyTime_gStepBool hM hAg hSk hcap htG hw hu)
  have bField : ComputableInPolyTime (fun p : P =>
      let t := p.2.1.headD (.atom, 0, [])
      let interRow := (List.range p.1.2.2.1.length).map fun j =>
        (t.2.1 :: t.2.2).all fun a => (lookupCapRow p.1.2.1 p.1.2.2.1.length p.2.2.1 a).getD j false
      if rowSubsetEdge p.1.1 p.1.2.2.1 interRow p.2.2.2.1
          ((playerBits (!p.2.2.2.2.1) p.1.1.numWorlds
            (p.2.2.2.2.2.2.take (2 * p.1.2.2.2))).countP id) then
        (p.2.1.tail, p.2.2.1, (playerBits (!p.2.2.2.2.1) p.1.1.numWorlds
          (p.2.2.2.2.2.2.take (2 * p.1.2.2.2))).countP id, p.2.2.2.2.1, 0,
          p.2.2.2.2.2.2.drop (2 * p.1.2.2.2))
      else
        (p.2.1.tail, p.2.2.1, p.2.2.2.1, p.2.2.2.2.1,
          if p.2.2.2.2.1 then 1 else 2, p.2.2.2.2.2.2.drop (2 * p.1.2.2.2)))
      encP encGameState := by
    have hrow : ComputableInPolyTime
        (fun p : P => (List.range p.1.2.2.1.length).map fun j =>
          ((p.2.1.headD (.atom, 0, [])).2.1 :: (p.2.1.headD (.atom, 0, [])).2.2).all fun a =>
            (lookupCapRow p.1.2.1 p.1.2.2.1.length p.2.2.1 a).getD j false)
        encP (encList encBool) := by
      let hp := (ComputableInPolyTime.fst encP encUnary).comp
        (ComputableInPolyTime.fst (encPair encP encUnary) encNat)
      have hcell : ComputableInPolyTime
          (fun q : (P × ℕ) × ℕ =>
            (lookupCapRow q.1.1.1.2.1 q.1.1.1.2.2.1.length q.1.1.2.2.1 q.2).getD q.1.2 false)
          (encPair (encPair encP encUnary) encNat) encBool :=
        ComputableInPolyTime.listGetDWithInput
          (computableInPolyTime_lookupCapRow
            (hAg.comp hp) (hSkLen.comp hp) (hcap.comp hp) (ComputableInPolyTime.snd _ encNat))
          ((ComputableInPolyTime.snd encP encUnary).comp (ComputableInPolyTime.fst _ encNat)) false
      have htG' : ComputableInPolyTime
          (fun x : P × ℕ =>
            (x.1.2.1.headD (.atom, 0, [])).2.1 :: (x.1.2.1.headD (.atom, 0, [])).2.2)
          (encPair encP encUnary) (encList encNat) :=
        htG.comp (ComputableInPolyTime.fst encP encUnary)
      have hall : ComputableInPolyTime
          (fun x : P × ℕ =>
            ((x.1.2.1.headD (.atom, 0, [])).2.1 :: (x.1.2.1.headD (.atom, 0, [])).2.2).all fun a =>
              (lookupCapRow x.1.1.2.1 x.1.1.2.2.1.length x.1.2.2.1 a).getD x.2 false)
          (encPair encP encUnary) encBool :=
        ComputableInPolyTime.allWithInput
          (test := fun (q : P × ℕ) (a : ℕ) =>
            (lookupCapRow q.1.1.2.1 q.1.1.2.2.1.length q.1.2.2.1 a).getD q.2 false)
          htG' hcell
      exact ComputableInPolyTime.mapWithInput
        (f := fun (p : P) (j : ℕ) =>
          ((p.2.1.headD (.atom, 0, [])).2.1 :: (p.2.1.headD (.atom, 0, [])).2.2).all fun a =>
            (lookupCapRow p.1.2.1 p.1.2.2.1.length p.2.2.1 a).getD j false)
        ((ComputableInPolyTime.unary_range' ComputableInPolyTime.id').comp hSkLen) hall
    exact hmodal (computableInPolyTime_rowSubsetEdge hM hSk hrow hw hu)
  have bCap := hmk hrem' (computableInPolyTime_applyCapToken hAg hSk hcap htok) hw hpol h0 hbits'
  have bQuant := hmk hrem'
    (computableInPolyTime_applyQuantMask.comp
      ((hAg.prod hSk).prod (hcap.prod (htkind.prod (hta.prod
        (computableInPolyTime_playerBits.comp (hnpol.prod (hSkLen.prod hchunk))))))))
    hw hpol h0 hbits'
  have hk : ∀ k : FormulaKind, ComputableInPolyTime
      (fun p : P => (p.2.1.headD (.atom, 0, [])).1 == k) encP encBool := fun k =>
    (by polytime : ComputableInPolyTime (fun x : FormulaKind => x == k)
      encFormulaKind encBool).comp htkind
  have hcapK : ComputableInPolyTime
      (fun p : P =>
        let k := (p.2.1.headD (.atom, 0, [])).1
        k == .upskill || k == .downskill || k == .reskill || k == .learn) encP encBool :=
    (by polytime : ComputableInPolyTime
      (fun k : FormulaKind => k == .upskill || k == .downskill || k == .reskill || k == .learn)
      encFormulaKind encBool).comp htkind
  exact ComputableInPolyTime.ite hstop hst
    (ComputableInPolyTime.ite (hk .atom) bAtom
      (ComputableInPolyTime.ite (hk .neg) bNeg
        (ComputableInPolyTime.ite (hk .imp) bImp
          (ComputableInPolyTime.ite (hk .know) bKnow
            (ComputableInPolyTime.ite (hk .common) bCommon
              (ComputableInPolyTime.ite (hk .distrib) bDistrib
                (ComputableInPolyTime.ite (hk .every) bEvery
                  (ComputableInPolyTime.ite (hk .field) bField
                    (ComputableInPolyTime.ite hcapK bCap bQuant)))))))))

@[fun_prop]
private theorem computableInPolyTime_baseSkills :
    ComputableInPolyTime (fun p : FinModel × Formula => baseSkills p.1 p.2)
      (encPair encFinModel encFormula) (encList encNat) := by
  simp only [baseSkills_def]; polytime

@[fun_prop]
private theorem computableInPolyTime_gameSkills (addFresh : Bool) :
    ComputableInPolyTime (fun p : FinModel × Formula => gameSkills addFresh p.1 p.2)
      (encPair encFinModel encFormula) (encList encNat) := by
  simp only [gameSkills_def]
  cases addFresh <;> polytime

theorem computableInPolyTime_gameRoundsPerStep (addFresh : Bool) :
    ComputableInPolyTime (fun p : FinModel × Formula => gameRoundsPerStep addFresh p.1 p.2)
      (encPair encFinModel encFormula) encUnary := by
  simp only [gameRoundsPerStep_def]; polytime

@[fun_prop]
private theorem computableInPolyTime_clampWorldUnary :
    ComputableInPolyTime (fun p : ℕ × ℕ => clampWorldUnary p.1 p.2)
      (encPair encUnary encNat) encUnary := by
  simp only [clampWorldUnary_def]
  have hlt : ComputableInPolyTime (fun q : (ℕ × ℕ) × ℕ => decide (q.2 < q.1.2))
      (encPair (encPair encUnary encNat) encUnary) encBool :=
    ComputableInPolyTime.binary_lt'
      (ComputableInPolyTime.unary_to_binary.comp (ComputableInPolyTime.snd _ encUnary))
      ((ComputableInPolyTime.snd encUnary encNat).comp (ComputableInPolyTime.fst _ encUnary))
  have hfilt : ComputableInPolyTime
      (fun p : ℕ × ℕ => (List.range (p.1 + 1)).filter fun i => decide (i < p.2))
      (encPair encUnary encNat) (encList encUnary) :=
    ComputableInPolyTime.filterWithInput (by polytime) hlt
  exact ((ComputableInPolyTime.length_list encUnary).comp hfilt).of_enc_eq fun p => by
    simp only [Function.comp_def, List.countP_eq_length_filter]

private theorem mcGameStep_preserves_inv (par : GameParams) (ts₀ : List FormulaToken)
    (bs₀ : List Bool) (st : GameState)
    (h1 : st.1 <:+ ts₀)
    (h2 : st.2.1.length = par.2.1.length ∧ ∀ r ∈ st.2.1, r.length = par.2.2.1.length)
    (h3 : st.2.2.1 ≤ par.1.numWorlds + 1)
    (h4 : st.2.2.2.2.1 ≤ 2)
    (h5 : st.2.2.2.2.2.length ≤ bs₀.length) :
    let st' := mcGameStep par st
    st'.1 <:+ ts₀ ∧
    (st'.2.1.length = par.2.1.length ∧ ∀ r ∈ st'.2.1, r.length = par.2.2.1.length) ∧
    st'.2.2.1 ≤ par.1.numWorlds + 1 ∧
    st'.2.2.2.2.1 ≤ 2 ∧
    st'.2.2.2.2.2.length ≤ bs₀.length := by
  have htail : st.1.tail <:+ ts₀ := (isSuffix_tail st.1).trans h1
  have hskip : skipFormula st.1.tail <:+ ts₀ := (skipFormula_suffix st.1.tail).trans htail
  have hdrop : (st.2.2.2.2.2.drop (2 * par.2.2.2)).length ≤ bs₀.length := by simp; omega
  have hcnt : ∀ b,
      ((playerBits b par.1.numWorlds (st.2.2.2.2.2.take (2 * par.2.2.2))).countP id) ≤
        par.1.numWorlds + 1 := fun b =>
    (List.countP_le_length).trans (by simp [playerBits_def])
  have hcapUpd : ∀ t,
      (applyCapToken par.2.1 par.2.2.1 st.2.1 t).length = par.2.1.length ∧
      ∀ r ∈ applyCapToken par.2.1 par.2.2.1 st.2.1 t, r.length = par.2.2.1.length := by
    intro ⟨k, a, S⟩
    cases k <;> simp only [applyCapToken_def]
    all_goals try exact h2
    all_goals refine ⟨by simp, fun r hr => ?_⟩
    all_goals simp only [List.mem_map, List.mem_range] at hr
    all_goals rcases hr with ⟨i, hi, rfl⟩
    all_goals split_ifs
    all_goals first
      | (simp; done)
      | (rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (h2.1 ▸ hi), Option.getD_some]
         exact h2.2 _ (List.getElem_mem _))
      | (simp only [List.headD_eq_head?_getD]
         rw [lookupCapRow_def, List.getD_eq_getElem?_getD]
         cases hget : st.2.1[par.2.1.idxOf _]? with
         | none => simp
         | some row => exact h2.2 row (List.mem_of_getElem? hget))
  have hcapQ : ∀ k a mask,
      (applyQuantMask par.2.1 par.2.2.1 st.2.1 k a mask).length = par.2.1.length ∧
      ∀ r ∈ applyQuantMask par.2.1 par.2.2.1 st.2.1 k a mask, r.length = par.2.2.1.length := by
    intro k a mask
    refine ⟨by simp [applyQuantMask_def], fun r hr => ?_⟩
    simp only [applyQuantMask_def, List.mem_map, List.mem_range] at hr
    rcases hr with ⟨i, hi, rfl⟩
    split_ifs
    · simp
    · simp
    · simp
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (h2.1 ▸ hi), Option.getD_some]
      exact h2.2 _ (List.getElem_mem _)
  rw [mcGameStep_def]
  dsimp only
  cases hstop : (st.2.2.2.2.1 != 0 || st.1.isEmpty) with
  | true =>
    simp only [↓reduceIte]
    exact ⟨h1, h2, h3, h4, h5⟩
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    cases (st.1.headD (.atom, 0, [])).1 <;>
      simp only [beq_iff_eq, reduceCtorEq, ↓reduceIte] <;>
      (try split_ifs) <;>
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
    all_goals first
      | exact htail | exact hskip
      | exact h2 | exact hcapUpd _ | exact hcapQ _ _ _
      | exact h3 | exact hcnt _
      | exact hdrop
      | (try dsimp only); omega

theorem computableInPolyTime_mcGameVerifier (addFresh : Bool) (m : LangMask) :
    ComputableInPolyTime (mcGameVerifier addFresh m) (encPair encMCInstance encBits) encBool := by
  have hM : ComputableInPolyTime (fun p : MCInstance × List Bool => p.1.1)
      (encPair encMCInstance encBits) encFinModel :=
    (ComputableInPolyTime.fst encFinModel (encPair encNat encFormula)).comp
      (ComputableInPolyTime.fst encMCInstance encBits)
  have hw : ComputableInPolyTime (fun p : MCInstance × List Bool => p.1.2.1)
      (encPair encMCInstance encBits) encNat :=
    (ComputableInPolyTime.fst encNat encFormula).comp
      ((ComputableInPolyTime.snd encFinModel (encPair encNat encFormula)).comp
        (ComputableInPolyTime.fst encMCInstance encBits))
  have hφ : ComputableInPolyTime (fun p : MCInstance × List Bool => p.1.2.2)
      (encPair encMCInstance encBits) encFormula :=
    (ComputableInPolyTime.snd encNat encFormula).comp
      ((ComputableInPolyTime.snd encFinModel (encPair encNat encFormula)).comp
        (ComputableInPolyTime.fst encMCInstance encBits))
  have hbits : ComputableInPolyTime (fun p : MCInstance × List Bool => p.2)
      (encPair encMCInstance encBits) encBits :=
    ComputableInPolyTime.snd encMCInstance encBits
  have hMφ : ComputableInPolyTime (fun p : MCInstance × List Bool => (p.1.1, p.1.2.2))
      (encPair encMCInstance encBits) (encPair encFinModel encFormula) :=
    hM.prod hφ
  have hAg : ComputableInPolyTime
      (fun p : MCInstance × List Bool => mcAgents p.1.1 p.1.2.2)
      (encPair encMCInstance encBits) (encList encNat) :=
    computableInPolyTime_mcAgents.comp hMφ
  have hSk : ComputableInPolyTime
      (fun p : MCInstance × List Bool => gameSkills addFresh p.1.1 p.1.2.2)
      (encPair encMCInstance encBits) (encList encNat) :=
    (computableInPolyTime_gameSkills addFresh).comp hMφ
  have hR : ComputableInPolyTime
      (fun p : MCInstance × List Bool => gameRoundsPerStep addFresh p.1.1 p.1.2.2)
      (encPair encMCInstance encBits) encUnary :=
    (computableInPolyTime_gameRoundsPerStep addFresh).comp hMφ
  let parFn : MCInstance × List Bool → GameParams := fun p =>
    (p.1.1, mcAgents p.1.1 p.1.2.2, gameSkills addFresh p.1.1 p.1.2.2,
      gameRoundsPerStep addFresh p.1.1 p.1.2.2)
  let initFn : MCInstance × List Bool → GameState := fun p =>
    (p.1.2.2.tokens,
      initCapTable p.1.1 (mcAgents p.1.1 p.1.2.2) (gameSkills addFresh p.1.1 p.1.2.2),
      clampWorldUnary p.1.1.numWorlds p.1.2.1, true, 0, p.2)
  have hpar : ComputableInPolyTime parFn (encPair encMCInstance encBits) encGameParams :=
    hM.prod (hAg.prod (hSk.prod hR))
  have htoks : ComputableInPolyTime (fun p : MCInstance × List Bool => p.1.2.2.tokens)
      (encPair encMCInstance encBits) (encList encFormulaToken) :=
    (by polytime : ComputableInPolyTime Formula.tokens encFormula (encList encFormulaToken)).comp hφ
  have hicap : ComputableInPolyTime
      (fun p : MCInstance × List Bool =>
        initCapTable p.1.1 (mcAgents p.1.1 p.1.2.2) (gameSkills addFresh p.1.1 p.1.2.2))
      (encPair encMCInstance encBits) encCapTable :=
    computableInPolyTime_initCapTable.comp (hM.prod (hAg.prod hSk))
  have hnw : ComputableInPolyTime (fun p : MCInstance × List Bool => p.1.1.numWorlds)
      (encPair encMCInstance encBits) encUnary :=
    computableInPolyTime_finModel_numWorlds.comp hM
  have hclamp : ComputableInPolyTime
      (fun p : MCInstance × List Bool => clampWorldUnary p.1.1.numWorlds p.1.2.1)
      (encPair encMCInstance encBits) encUnary :=
    computableInPolyTime_clampWorldUnary.comp (hnw.prod hw)
  have hinit : ComputableInPolyTime initFn (encPair encMCInstance encBits) encGameState :=
    htoks.prod (hicap.prod (hclamp.prod
      ((ComputableInPolyTime.const true).prod ((ComputableInPolyTime.const 0).prod hbits))))
  have hcount : ComputableInPolyTime (fun p : MCInstance × List Bool => p.1.2.2.tokens.length)
      (encPair encMCInstance encBits) encUnary :=
    (ComputableInPolyTime.length_list encFormulaToken).comp htoks
  have hiter : ComputableInPolyTime
      (fun p : MCInstance × List Bool =>
        (mcGameStep (parFn p))^[p.1.2.2.tokens.length] (initFn p))
      (encPair encMCInstance encBits) encGameState := by
    let sizeFn : MCInstance × List Bool → ℕ := fun p =>
      4 * (encFormula p.1.2.2).length +
      4 * ((mcAgents p.1.1 p.1.2.2).length *
        (6 * (gameSkills addFresh p.1.1 p.1.2.2).length + 1)) +
      4 * (p.1.1.numWorlds + 1) + 4 * p.2.length + 100
    have hsize : PolyBounded (fun p : MCInstance × List Bool =>
        (encPair encMCInstance encBits p).length) sizeFn := by
      dsimp only [sizeFn]
      have hf : PolyBounded (fun p : MCInstance × List Bool =>
          (encPair encMCInstance encBits p).length) (fun p => (encFormula p.1.2.2).length) :=
        ComputableInPolyTime.polyBounded_length hφ
      have ha : PolyBounded (fun p : MCInstance × List Bool =>
          (encPair encMCInstance encBits p).length)
          (fun p => (mcAgents p.1.1 p.1.2.2).length) :=
        ComputableInPolyTime.polyBounded ((ComputableInPolyTime.length_list encNat).comp hAg)
      have hs : PolyBounded (fun p : MCInstance × List Bool =>
          (encPair encMCInstance encBits p).length)
          (fun p => (gameSkills addFresh p.1.1 p.1.2.2).length) :=
        ComputableInPolyTime.polyBounded ((ComputableInPolyTime.length_list encNat).comp hSk)
      have hwB : PolyBounded (fun p : MCInstance × List Bool =>
          (encPair encMCInstance encBits p).length) (fun p => p.1.1.numWorlds + 1) :=
        ComputableInPolyTime.polyBounded
          ((by polytime : ComputableInPolyTime (fun n : ℕ => n + 1) encUnary encUnary).comp hnw)
      have hb : PolyBounded (fun p : MCInstance × List Bool =>
          (encPair encMCInstance encBits p).length) (fun p => p.2.length) := by
        simpa only [encBits_apply] using ComputableInPolyTime.polyBounded_length hbits
      exact ((((PolyBounded.const 4).mul hf).add
        ((PolyBounded.const 4).mul (ha.mul (((PolyBounded.const 6).mul hs).add (.const 1))))).add
        ((PolyBounded.const 4).mul hwB)).add (((PolyBounded.const 4).mul hb).add (.const 100))
    refine (ComputableInPolyTime.iterateWith_spec hpar hcount hinit
      computableInPolyTime_mcGameStep
      (invariant := fun p _ st =>
        st.1 <:+ p.1.2.2.tokens ∧
        (st.2.1.length = (parFn p).2.1.length ∧ ∀ r ∈ st.2.1, r.length = (parFn p).2.2.1.length) ∧
        st.2.2.1 ≤ p.1.1.numWorlds + 1 ∧
        st.2.2.2.2.1 ≤ 2 ∧
        st.2.2.2.2.2.length ≤ p.2.length)
      (fun p => ⟨List.suffix_refl _, ⟨by simp [initFn, parFn, initCapTable_def], fun r hr => by
          simp only [initFn, initCapTable_def, List.mem_map] at hr
          rcases hr with ⟨_, _, rfl⟩; simp [parFn]⟩,
        clampWorldUnary_le _ _, by dsimp only [initFn]; omega, le_rfl⟩)
      (fun p _ st _ ⟨h1, h2, h3, h4, h5⟩ =>
        mcGameStep_preserves_inv (parFn p) p.1.2.2.tokens p.2 st h1 h2 h3 h4 h5)
      hsize
      (fun p _ st _ ⟨h1, h2, h3, h4, h5⟩ => by
        have hrem : (encList encFormulaToken st.1).length ≤ (encFormula p.1.2.2).length := by
          rw [encFormula_apply]; exact length_encList_of_suffix encFormulaToken h1
        have hcap := length_encCapTable_le st.2.1 (parFn p).2.1.length (parFn p).2.2.1.length
          h2.1.le (fun r hr => (h2.2 r hr).le)
        have hpol : (encBool st.2.2.2.1).length ≤ 1 := by cases st.2.2.2.1 <;> simp
        rw [encGameState, length_encPair, length_encPair, length_encPair, length_encPair,
          length_encPair, encUnary_apply, encUnary_apply, List.length_replicate,
          List.length_replicate, encBits_apply]
        dsimp only [sizeFn, parFn] at hcap ⊢
        omega)).1
  have hnum : ComputableInPolyTime (fun p : MCInstance × List Bool => p.1.1.numWorlds + 1)
      (encPair encMCInstance encBits) encNat :=
    ComputableInPolyTime.unary_to_binary.comp
      ((by polytime : ComputableInPolyTime (fun n : ℕ => n + 1) encUnary encUnary).comp hnw)
  have hlt : ComputableInPolyTime
      (fun p : MCInstance × List Bool => decide (p.1.2.1 < p.1.1.numWorlds + 1))
      (encPair encMCInstance encBits) encBool :=
    (by polytime : ComputableInPolyTime (fun q : ℕ × ℕ => decide (q.1 < q.2))
      (encPair encNat encNat) encBool).comp (hw.prod hnum)
  have hlang : ComputableInPolyTime (fun p : MCInstance × List Bool => p.1.2.2.inLang m)
      (encPair encMCInstance encBits) encBool :=
    (computableInPolyTime_inLang m).comp hφ
  have hcond : ComputableInPolyTime
      (fun p : MCInstance × List Bool =>
        !(decide (p.1.2.1 < p.1.1.numWorlds + 1) && p.1.2.2.inLang m))
      (encPair encMCInstance encBits) encBool :=
    (by polytime : ComputableInPolyTime (fun q : Bool × Bool => !(q.1 && q.2))
      (encPair encBool encBool) encBool).comp (hlt.prod hlang)
  have hres : ComputableInPolyTime
      (fun p : MCInstance × List Bool =>
        ((mcGameStep (parFn p))^[p.1.2.2.tokens.length] (initFn p)).2.2.2.2.1 == 1)
      (encPair encMCInstance encBits) encBool := by
    have hdec : ComputableInPolyTime (fun st : GameState => decide (st.2.2.2.2.1 = 1))
        encGameState encBool := by
      unfold encGameState; polytime
    have hbeq : ComputableInPolyTime (fun st : GameState => st.2.2.2.2.1 == 1)
        encGameState encBool :=
      ComputableInPolyTime.of_enc_eq hdec (fun st => congrArg encBool (by
        cases h : (st.2.2.2.2.1 == 1) <;> simp_all [beq_iff_eq]))
    exact hbeq.comp hiter
  exact ComputableInPolyTime.ite hcond (ComputableInPolyTime.const false) hres

end GameVerifierPoly

end Papers.arxiv_2504_01733
