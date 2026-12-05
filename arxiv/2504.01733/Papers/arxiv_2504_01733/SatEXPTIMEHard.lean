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

public import Papers.arxiv_2504_01733.SatKU1Hard
public import CslibFrontier.Computability.Complexity.Classes.EXP

import CslibFrontier.Computability.Complexity.Classes.Alternation.SpaceGame
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Finite
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Tactic.PolyTime
import Mathlib.Tactic.Basic
import Mathlib.Tactic.Linarith

/-!
# Unconditional EXPTIME-Hardness of `K^U_2` and `S5^C_2` (Section 4.2)

This module proves polynomial-time computability of the `APSPACE ≤p KU1Sat` reduction from
`SatKU1Hard.lean`, deduces `ku1Sat_expHard` via `APSPACE_eq_EXP`, and then proves unconditionally:
* `ku2Sat_expHard : PolyTimeHard @EXP encFormula KU2Sat`,
* `s5c2Sat_expHard : PolyTimeHard @EXP encFormula S5C2Sat`.
-/

public section

namespace Papers.arxiv_2504_01733

open Cslib.Complexity Turing Turing.MultiTapeTM Turing.MultiTapeATM

section APSPACEReduction

/-! #### Polynomial-time computability of `atmToKU1` -/

private theorem computableInPolyTime_bigAnd_constList {τ : Type*} (L : List τ)
    (F : τ → List Bool → Formula)
    (hF : ∀ t ∈ L, ComputableInPolyTime (F t) encBits encFormula) :
    ComputableInPolyTime (fun x => Formula.bigAnd (L.map fun t => F t x)) encBits encFormula := by
  induction L with
  | nil => exact ComputableInPolyTime.const Formula.top
  | cons a as ih =>
    cases as with
    | nil => exact hF a (List.mem_cons_self ..)
    | cons b rest =>
      exact computableInPolyTime_formula_and (hF a (List.mem_cons_self ..))
        (ih fun t ht => hF t (List.mem_cons_of_mem _ ht))

private theorem computableInPolyTime_cantor2_unary :
    ComputableInPolyTime (fun p : ℕ × ℕ => cantor2 p.1 p.2)
      (encPair encUnary encUnary) encNat := by
  have hu : ComputableInPolyTime (fun p : ℕ × ℕ => cantor2 p.1 p.2)
      (encPair encUnary encUnary) encUnary := by
    simp only [cantor2_def]; polytime
  exact ComputableInPolyTime.unary_to_binary.comp hu

private theorem computableInPolyTime_inSymCode :
    ComputableInPolyTime (fun p : List Bool × ℕ => inSymCode p.1 p.2)
      (encPair encBits encUnary) encNat := by
  have hx : ComputableInPolyTime (fun p : List Bool × ℕ => p.1)
      (encPair encBits encUnary) (encList encBool) :=
    ComputableInPolyTime.bitsToList.comp (ComputableInPolyTime.fst encBits encUnary)
  have hj := ComputableInPolyTime.snd encBits encUnary
  have hlen : ComputableInPolyTime (fun p : List Bool × ℕ => p.1.length)
      (encPair encBits encUnary) encUnary :=
    (ComputableInPolyTime.length_list encBool).comp hx
  have hzero : ComputableInPolyTime (fun p : List Bool × ℕ => decide (p.2 = 0))
      (encPair encBits encUnary) encBool := by polytime
  have hle : ComputableInPolyTime (fun p : List Bool × ℕ => decide (p.2 ≤ p.1.length))
      (encPair encBits encUnary) encBool :=
    ComputableInPolyTime.unary_le.comp (hj.prod hlen)
  have hj1 : ComputableInPolyTime (fun p : List Bool × ℕ => p.2 - 1)
      (encPair encBits encUnary) encUnary := by polytime
  have hbit := ComputableInPolyTime.listGetDWithInput hx hj1 false
  refine (ComputableInPolyTime.ite hzero (ComputableInPolyTime.const 0)
    (ComputableInPolyTime.ite hle
      (ComputableInPolyTime.ite hbit (ComputableInPolyTime.const 2) (ComputableInPolyTime.const 1))
      (ComputableInPolyTime.const 0))).of_enc_eq fun p => congrArg encNat ?_
  simp only [inSymCode_def]; simp only [decide_eq_true_eq]

private theorem computableInPolyTime_moveInPosVal (m : SignType) :
    ComputableInPolyTime (fun p : ℕ × ℕ => moveInPosVal p.1 p.2 m)
      (encPair encUnary encUnary) encNat := by
  cases m with
  | neg =>
    have h : ComputableInPolyTime (fun p : ℕ × ℕ => if p.2 = 0 then 0 else p.2 - 1)
        (encPair encUnary encUnary) encUnary := by
      refine (ComputableInPolyTime.ite
        (by polytime : ComputableInPolyTime (fun p : ℕ × ℕ => decide (p.2 = 0))
          (encPair encUnary encUnary) encBool)
        (ComputableInPolyTime.const 0)
        (by polytime : ComputableInPolyTime (fun p : ℕ × ℕ => p.2 - 1)
          (encPair encUnary encUnary) encUnary)).of_enc_eq fun p => congrArg encUnary ?_
      simp
    exact (ComputableInPolyTime.unary_to_binary.comp h).of_enc_eq fun _ => rfl
  | zero =>
    exact (ComputableInPolyTime.unary_to_binary.comp (ComputableInPolyTime.snd encUnary encUnary))
  | pos =>
    have h : ComputableInPolyTime (fun p : ℕ × ℕ => if p.2 < p.1 + 1 then p.2 + 1 else p.1 + 1)
        (encPair encUnary encUnary) encUnary := by
      refine (ComputableInPolyTime.ite
        (by polytime : ComputableInPolyTime (fun p : ℕ × ℕ => decide (p.2 < p.1 + 1))
          (encPair encUnary encUnary) encBool)
        (by polytime : ComputableInPolyTime (fun p : ℕ × ℕ => p.2 + 1)
          (encPair encUnary encUnary) encUnary)
        (by polytime : ComputableInPolyTime (fun p : ℕ × ℕ => p.1 + 1)
          (encPair encUnary encUnary) encUnary)).of_enc_eq fun p => congrArg encUnary ?_
      simp
    exact (ComputableInPolyTime.unary_to_binary.comp h).of_enc_eq fun _ => rfl

private theorem computableInPolyTime_moveWorkVal (m : SignType) :
    ComputableInPolyTime (fun p : ℕ × ℕ => moveWorkVal p.1 p.2 m)
      (encPair encUnary encUnary) encUnary := by
  cases m with
  | neg =>
    refine (ComputableInPolyTime.ite
      (by polytime : ComputableInPolyTime (fun p : ℕ × ℕ => decide (p.2 = 0))
        (encPair encUnary encUnary) encBool)
      (ComputableInPolyTime.const 0)
      (by polytime : ComputableInPolyTime (fun p : ℕ × ℕ => p.2 - 1)
        (encPair encUnary encUnary) encUnary)).of_enc_eq fun p => congrArg encUnary ?_
    simp [moveWorkVal_def]
  | zero => exact ComputableInPolyTime.snd encUnary encUnary
  | pos =>
    refine (ComputableInPolyTime.ite
      (by polytime : ComputableInPolyTime (fun p : ℕ × ℕ => decide (p.2 < 2 * p.1))
        (encPair encUnary encUnary) encBool)
      (by polytime : ComputableInPolyTime (fun p : ℕ × ℕ => p.2 + 1)
        (encPair encUnary encUnary) encUnary)
      (by polytime : ComputableInPolyTime (fun p : ℕ × ℕ => 2 * p.1)
        (encPair encUnary encUnary) encUnary)).of_enc_eq fun p => congrArg encUnary ?_
    simp [moveWorkVal_def]

private theorem computableInPolyTime_natPow_const (d : ℕ) :
    ComputableInPolyTime (fun n : ℕ => n ^ d) encUnary encUnary := by
  induction d with
  | zero =>
    exact (ComputableInPolyTime.const (encIn := encUnary) (encOut := encUnary) 1).of_enc_eq
      (fun _ => by simp)
  | succ d ih =>
    have hmul : ComputableInPolyTime (fun p : ℕ × ℕ => p.1 * p.2)
        (encPair encUnary encUnary) encUnary := by polytime
    exact (hmul.comp (ih.prod ComputableInPolyTime.id')).of_enc_eq fun n => by
      simp [pow_succ]

private theorem computableInPolyTime_spaceBound (c d : ℕ) :
    ComputableInPolyTime (fun x : List Bool => c * (x.length + 1) ^ d + 1) encBits encUnary := by
  have hlen : ComputableInPolyTime (fun x : List Bool => x.length + 1) encBits encUnary := by
    have h1 := (ComputableInPolyTime.length_list encBool).comp ComputableInPolyTime.bitsToList
    have h2 : ComputableInPolyTime (fun n : ℕ => n + 1) encUnary encUnary := by polytime
    exact h2.comp h1
  have hpow := (computableInPolyTime_natPow_const d).comp hlen
  have hlin : ComputableInPolyTime (fun m : ℕ => c * m + 1) encUnary encUnary := by
    have hm : ComputableInPolyTime (fun p : ℕ × ℕ => p.1 * p.2 + 1)
        (encPair encUnary encUnary) encUnary := by polytime
    exact hm.comp ((ComputableInPolyTime.const c).prod ComputableInPolyTime.id')
  exact (hlin.comp hpow).of_enc_eq fun _ => rfl

private theorem computableInPolyTime_atHead (i : ℕ) :
    ComputableInPolyTime (fun p : ℕ => atHead i p) encUnary encNat := by
  have h1 := computableInPolyTime_cantor2_unary.comp
    ((ComputableInPolyTime.const i).prod ComputableInPolyTime.id')
  have h2 : ComputableInPolyTime (fun m : ℕ => 8 * m + 4) encNat encNat := by polytime
  exact (h2.comp h1).of_enc_eq fun _ => rfl

private theorem computableInPolyTime_atCell (i s : ℕ) :
    ComputableInPolyTime (fun p : ℕ => atCell i p s) encUnary encNat := by
  have hu : ComputableInPolyTime (fun p : ℕ => 8 * cantor2 i (cantor2 p s) + 5)
      encUnary encUnary := by
    have hps : ComputableInPolyTime (fun p : ℕ => cantor2 p s) encUnary encUnary := by
      have h : ComputableInPolyTime (fun q : ℕ × ℕ => cantor2 q.1 q.2)
          (encPair encUnary encUnary) encUnary := by simp only [cantor2_def]; polytime
      exact h.comp (ComputableInPolyTime.id'.prod (ComputableInPolyTime.const s))
    have hc : ComputableInPolyTime (fun p : ℕ => cantor2 i (cantor2 p s)) encUnary encUnary := by
      have h : ComputableInPolyTime (fun q : ℕ × ℕ => cantor2 q.1 q.2)
          (encPair encUnary encUnary) encUnary := by simp only [cantor2_def]; polytime
      exact h.comp ((ComputableInPolyTime.const i).prod hps)
    have hlin : ComputableInPolyTime (fun m : ℕ => 8 * m + 5) encUnary encUnary := by polytime
    exact hlin.comp hc
  exact (ComputableInPolyTime.unary_to_binary.comp hu).of_enc_eq fun _ => rfl

private theorem computableInPolyTime_atmToKU1 {k numStates : ℕ} {State : Type}
    (e : State ≃ Fin numStates) (atm : MultiTapeATM k Bool State) (c d : ℕ) :
    ComputableInPolyTime (atmToKU1 e atm c d) encBits encFormula := by
  have hS := computableInPolyTime_spaceBound c d
  have h2S1 : ComputableInPolyTime (fun x : List Bool => 2 * (c * (x.length + 1) ^ d + 1) + 1)
      encBits encUnary :=
    (by polytime : ComputableInPolyTime (fun m : ℕ => 2 * m + 1) encUnary encUnary).comp hS
  have hR2S1 : ComputableInPolyTime
      (fun x : List Bool => List.range (2 * (c * (x.length + 1) ^ d + 1) + 1))
      encBits (encList encUnary) := ComputableInPolyTime.range.comp h2S1
  have hN : ComputableInPolyTime (fun x : List Bool => x.length) encBits encUnary :=
    (ComputableInPolyTime.length_list encBool).comp ComputableInPolyTime.bitsToList
  have hRN2 : ComputableInPolyTime (fun x : List Bool => List.range (x.length + 2))
      encBits (encList encUnary) :=
    ComputableInPolyTime.range.comp
      ((by polytime : ComputableInPolyTime (fun m : ℕ => m + 2) encUnary encUnary).comp hN)
  -- Init formula
  have hInit : ComputableInPolyTime
      (fun x : List Bool => atmInitF e atm (c * (x.length + 1) ^ d + 1)) encBits encFormula := by
    have hfHeads := computableInPolyTime_bigAnd_constList (List.finRange k)
      (fun i x => Formula.atom (atHead i.val (c * (x.length + 1) ^ d + 1))) fun i _ =>
        computableInPolyTime_formula_atom ((computableInPolyTime_atHead i.val).comp hS)
    have hfCells := computableInPolyTime_bigAnd_constList (List.finRange k)
      (fun i x => Formula.bigAnd ((List.range (2 * (c * (x.length + 1) ^ d + 1) + 1)).map
        fun p => Formula.atom (atCell i.val p 0))) fun i _ =>
        computableInPolyTime_formula_bigAnd
          ((ComputableInPolyTime.map (computableInPolyTime_formula_atom
            (computableInPolyTime_atCell i.val 0))).comp hR2S1)
    exact (computableInPolyTime_formula_and (ComputableInPolyTime.const _)
      (computableInPolyTime_formula_and (ComputableInPolyTime.const _)
        (computableInPolyTime_formula_and (ComputableInPolyTime.const _)
          (computableInPolyTime_formula_and hfHeads hfCells)))).of_enc_eq fun _ => rfl
  -- Universal invariant components
  have hReadIn : ComputableInPolyTime
      (fun x : List Bool => Formula.bigAnd ((List.range (x.length + 2)).map fun j =>
        Formula.imp (Formula.atom (atInPos j)) (Formula.atom (atInSym (inSymCode x j)))))
      encBits encFormula := by
    have hj : ComputableInPolyTime (fun p : List Bool × ℕ => atInPos p.2)
        (encPair encBits encUnary) encNat :=
      (by polytime : ComputableInPolyTime (fun m : ℕ => 8 * m + 2) encNat encNat).comp
        (ComputableInPolyTime.unary_to_binary.comp (ComputableInPolyTime.snd encBits encUnary))
    have hsym : ComputableInPolyTime (fun p : List Bool × ℕ => atInSym (inSymCode p.1 p.2))
        (encPair encBits encUnary) encNat :=
      (by polytime : ComputableInPolyTime (fun m : ℕ => 8 * m + 6) encNat encNat).comp
        computableInPolyTime_inSymCode
    exact computableInPolyTime_formula_bigAnd (ComputableInPolyTime.mapWithInput
      (f := fun (x : List Bool) (j : ℕ) =>
        Formula.imp (Formula.atom (atInPos j)) (Formula.atom (atInSym (inSymCode x j))))
      hRN2 (computableInPolyTime_formula_imp
        (computableInPolyTime_formula_atom hj) (computableInPolyTime_formula_atom hsym)))
  have hReadWork : ComputableInPolyTime
      (fun x : List Bool => bigAndFin (n := k) fun i =>
        Formula.bigAnd (([0, 1, 2] : List ℕ).map fun s =>
          Formula.bigAnd ((List.range (2 * (c * (x.length + 1) ^ d + 1) + 1)).map fun p =>
            Formula.imp
              (Formula.and (Formula.atom (atHead i.val p)) (Formula.atom (atCell i.val p s)))
              (Formula.atom (atWorkSym i.val s))))) encBits encFormula :=
    computableInPolyTime_bigAnd_constList (List.finRange k) _ fun i _ =>
      computableInPolyTime_bigAnd_constList [0, 1, 2] _ fun s _ =>
        computableInPolyTime_formula_bigAnd ((ComputableInPolyTime.map
          (computableInPolyTime_formula_imp
            (computableInPolyTime_formula_and
              (computableInPolyTime_formula_atom (computableInPolyTime_atHead i.val))
              (computableInPolyTime_formula_atom (computableInPolyTime_atCell i.val s)))
            (ComputableInPolyTime.const _))).comp hR2S1)
  have hUniqHead : ComputableInPolyTime
      (fun x : List Bool => bigAndFin (n := k) fun i =>
        Formula.bigAnd ((List.range (2 * (c * (x.length + 1) ^ d + 1) + 1)).flatMap fun p =>
          ((List.range (2 * (c * (x.length + 1) ^ d + 1) + 1)).filter fun p' => decide (p' ≠ p)).map
            fun p' => Formula.imp (Formula.atom (atHead i.val p))
              (Formula.neg (Formula.atom (atHead i.val p'))))) encBits encFormula :=
    computableInPolyTime_bigAnd_constList (List.finRange k) _ fun i _ => by
      have hfilt : ComputableInPolyTime
          (fun q : List Bool × ℕ =>
            (List.range (2 * (c * (q.1.length + 1) ^ d + 1) + 1)).filter
              fun p' => decide (p' ≠ q.2))
          (encPair encBits encUnary) (encList encUnary) :=
        ComputableInPolyTime.filterWithInput
          (test := fun (q : List Bool × ℕ) (p' : ℕ) => decide (p' ≠ q.2))
          (hR2S1.comp (ComputableInPolyTime.fst encBits encUnary))
          (by polytime : ComputableInPolyTime (fun t : (List Bool × ℕ) × ℕ => decide (t.2 ≠ t.1.2))
            (encPair (encPair encBits encUnary) encUnary) encBool)
      have hitem : ComputableInPolyTime
          (fun t : (List Bool × ℕ) × ℕ =>
            Formula.imp (Formula.atom (atHead i.val t.1.2))
              (Formula.neg (Formula.atom (atHead i.val t.2))))
          (encPair (encPair encBits encUnary) encUnary) encFormula :=
        computableInPolyTime_formula_imp
          (computableInPolyTime_formula_atom ((computableInPolyTime_atHead i.val).comp
            ((ComputableInPolyTime.snd encBits encUnary).comp
              (ComputableInPolyTime.fst (encPair encBits encUnary) encUnary))))
          (computableInPolyTime_formula_neg (computableInPolyTime_formula_atom
            ((computableInPolyTime_atHead i.val).comp
              (ComputableInPolyTime.snd (encPair encBits encUnary) encUnary))))
      exact computableInPolyTime_formula_bigAnd (ComputableInPolyTime.flatMapWithInput
        (f := fun (x : List Bool) (p : ℕ) =>
          ((List.range (2 * (c * (x.length + 1) ^ d + 1) + 1)).filter fun p' => decide (p' ≠ p)).map
            fun p' => Formula.imp (Formula.atom (atHead i.val p))
              (Formula.neg (Formula.atom (atHead i.val p'))))
        hR2S1 (ComputableInPolyTime.mapWithInput hfilt hitem))
  have hFrame : ComputableInPolyTime
      (fun x : List Bool => bigAndFin (n := k) fun i =>
        Formula.bigAnd (([0, 1, 2] : List ℕ).map fun s =>
          Formula.bigAnd ((List.range (2 * (c * (x.length + 1) ^ d + 1) + 1)).map fun p =>
            Formula.imp (Formula.and (Formula.neg (Formula.atom (atHead i.val p)))
              (Formula.atom (atCell i.val p s)))
              (Formula.know 0 (Formula.atom (atCell i.val p s)))))) encBits encFormula :=
    computableInPolyTime_bigAnd_constList (List.finRange k) _ fun i _ =>
      computableInPolyTime_bigAnd_constList [0, 1, 2] _ fun s _ =>
        computableInPolyTime_formula_bigAnd ((ComputableInPolyTime.map
          (computableInPolyTime_formula_imp
            (computableInPolyTime_formula_and
              (computableInPolyTime_formula_neg
                (computableInPolyTime_formula_atom (computableInPolyTime_atHead i.val)))
              (computableInPolyTime_formula_atom (computableInPolyTime_atCell i.val s)))
            (computableInPolyTime_formula_know (ComputableInPolyTime.const 0)
              (computableInPolyTime_formula_atom (computableInPolyTime_atCell i.val s))))).comp
          hR2S1)
  have hTransOne : ∀ (q : Fin numStates) (inS : Fin 3) (ws : Fin k → Fin 3) (b : Bool),
      ComputableInPolyTime
        (fun x : List Bool => atmTransOne e atm x.length (c * (x.length + 1) ^ d + 1) q inS ws b)
        encBits encFormula := fun q inS ws b => by
    let act := atm.action (e.symm q) (decodeSym inS) (fun i => decodeSym (ws i)) b
    let guard := Formula.bigAnd
      [Formula.atom (atState q.val), Formula.atom (atInSym inS.val),
        Formula.bigAnd ((List.finRange k).map fun i => Formula.atom (atWorkSym i.val (ws i).val))]
    have hfIn : ComputableInPolyTime (fun x : List Bool =>
        Formula.bigAnd ((List.range (x.length + 2)).map fun j =>
          Formula.imp (Formula.and guard (Formula.atom (atInPos j)))
            (Formula.know 0 (Formula.imp (tagLit b)
              (Formula.atom (atInPos (moveInPosVal x.length j act.inputTape)))))))
        encBits encFormula := by
      have hj : ComputableInPolyTime (fun p : List Bool × ℕ => atInPos p.2)
          (encPair encBits encUnary) encNat :=
        (by polytime : ComputableInPolyTime (fun m : ℕ => 8 * m + 2) encNat encNat).comp
          (ComputableInPolyTime.unary_to_binary.comp (ComputableInPolyTime.snd encBits encUnary))
      have hmv : ComputableInPolyTime
          (fun p : List Bool × ℕ => atInPos (moveInPosVal p.1.length p.2 act.inputTape))
          (encPair encBits encUnary) encNat :=
        (by polytime : ComputableInPolyTime (fun m : ℕ => 8 * m + 2) encNat encNat).comp
          ((computableInPolyTime_moveInPosVal act.inputTape).comp
            ((hN.comp (ComputableInPolyTime.fst encBits encUnary)).prod
              (ComputableInPolyTime.snd encBits encUnary)))
      exact computableInPolyTime_formula_bigAnd (ComputableInPolyTime.mapWithInput
        (f := fun (x : List Bool) (j : ℕ) =>
          Formula.imp (Formula.and guard (Formula.atom (atInPos j)))
            (Formula.know 0 (Formula.imp (tagLit b)
              (Formula.atom (atInPos (moveInPosVal x.length j act.inputTape))))))
        hRN2 (computableInPolyTime_formula_imp
          (computableInPolyTime_formula_and (ComputableInPolyTime.const guard)
            (computableInPolyTime_formula_atom hj))
          (computableInPolyTime_formula_know (ComputableInPolyTime.const 0)
            (computableInPolyTime_formula_imp (ComputableInPolyTime.const (tagLit b))
              (computableInPolyTime_formula_atom hmv)))))
    have hfWork : ComputableInPolyTime (fun x : List Bool =>
        Formula.bigAnd ((List.finRange k).map fun i =>
          let wact := act.workTapes i
          Formula.and
            (Formula.bigAnd ((List.range (2 * (c * (x.length + 1) ^ d + 1) + 1)).map fun p =>
              Formula.imp (Formula.and guard (Formula.atom (atHead i.val p)))
                (Formula.know 0 (Formula.imp (tagLit b)
                  (Formula.atom (atHead i.val
                    (moveWorkVal (c * (x.length + 1) ^ d + 1) p wact.2)))))))
            (match wact.1 with
              | some newSym =>
                Formula.bigAnd ((List.range (2 * (c * (x.length + 1) ^ d + 1) + 1)).map fun p =>
                  Formula.imp (Formula.and guard (Formula.atom (atHead i.val p)))
                    (Formula.know 0 (Formula.imp (tagLit b)
                      (Formula.atom (atCell i.val p (symCode newSym))))))
              | none =>
                Formula.bigAnd (([0, 1, 2] : List ℕ).map fun s =>
                  Formula.bigAnd ((List.range (2 * (c * (x.length + 1) ^ d + 1) + 1)).map fun p =>
                    Formula.imp (Formula.and guard
                        (Formula.and (Formula.atom (atHead i.val p))
                          (Formula.atom (atCell i.val p s))))
                      (Formula.know 0 (Formula.imp (tagLit b)
                        (Formula.atom (atCell i.val p s))))))))) encBits encFormula :=
      computableInPolyTime_bigAnd_constList (List.finRange k) _ fun i _ => by
        have hhd := computableInPolyTime_formula_bigAnd (ComputableInPolyTime.mapWithInput
          (f := fun (x : List Bool) (p : ℕ) =>
            Formula.imp (Formula.and guard (Formula.atom (atHead i.val p)))
              (Formula.know 0 (Formula.imp (tagLit b)
                (Formula.atom (atHead i.val
                  (moveWorkVal (c * (x.length + 1) ^ d + 1) p (act.workTapes i).2))))))
          hR2S1
          (computableInPolyTime_formula_imp
            (computableInPolyTime_formula_and (ComputableInPolyTime.const guard)
              (computableInPolyTime_formula_atom ((computableInPolyTime_atHead i.val).comp
                (ComputableInPolyTime.snd encBits encUnary))))
            (computableInPolyTime_formula_know (ComputableInPolyTime.const 0)
              (computableInPolyTime_formula_imp (ComputableInPolyTime.const (tagLit b))
                (computableInPolyTime_formula_atom ((computableInPolyTime_atHead i.val).comp
                  ((computableInPolyTime_moveWorkVal (act.workTapes i).2).comp
                    ((hS.comp (ComputableInPolyTime.fst encBits encUnary)).prod
                      (ComputableInPolyTime.snd encBits encUnary)))))))))
        have hwr : ComputableInPolyTime (fun x : List Bool =>
            match (act.workTapes i).1 with
            | some newSym =>
              Formula.bigAnd ((List.range (2 * (c * (x.length + 1) ^ d + 1) + 1)).map fun p =>
                Formula.imp (Formula.and guard (Formula.atom (atHead i.val p)))
                  (Formula.know 0 (Formula.imp (tagLit b)
                    (Formula.atom (atCell i.val p (symCode newSym))))))
            | none =>
              Formula.bigAnd (([0, 1, 2] : List ℕ).map fun s =>
                Formula.bigAnd ((List.range (2 * (c * (x.length + 1) ^ d + 1) + 1)).map fun p =>
                  Formula.imp (Formula.and guard
                      (Formula.and (Formula.atom (atHead i.val p))
                        (Formula.atom (atCell i.val p s))))
                    (Formula.know 0 (Formula.imp (tagLit b)
                      (Formula.atom (atCell i.val p s))))))) encBits encFormula := by
          cases hwa : (act.workTapes i).1 with
          | some newSym =>
            exact computableInPolyTime_formula_bigAnd ((ComputableInPolyTime.map
              (computableInPolyTime_formula_imp
                (computableInPolyTime_formula_and (ComputableInPolyTime.const guard)
                  (computableInPolyTime_formula_atom (computableInPolyTime_atHead i.val)))
                (computableInPolyTime_formula_know (ComputableInPolyTime.const 0)
                  (computableInPolyTime_formula_imp (ComputableInPolyTime.const (tagLit b))
                    (computableInPolyTime_formula_atom
                      (computableInPolyTime_atCell i.val (symCode newSym))))))).comp hR2S1)
          | none =>
            exact computableInPolyTime_bigAnd_constList [0, 1, 2] _ fun s _ =>
              computableInPolyTime_formula_bigAnd ((ComputableInPolyTime.map
                (computableInPolyTime_formula_imp
                  (computableInPolyTime_formula_and (ComputableInPolyTime.const guard)
                    (computableInPolyTime_formula_and
                      (computableInPolyTime_formula_atom (computableInPolyTime_atHead i.val))
                      (computableInPolyTime_formula_atom (computableInPolyTime_atCell i.val s))))
                  (computableInPolyTime_formula_know (ComputableInPolyTime.const 0)
                    (computableInPolyTime_formula_imp (ComputableInPolyTime.const (tagLit b))
                      (computableInPolyTime_formula_atom
                        (computableInPolyTime_atCell i.val s)))))).comp hR2S1)
        exact computableInPolyTime_formula_and hhd hwr
    exact (computableInPolyTime_formula_and (ComputableInPolyTime.const _)
      (computableInPolyTime_formula_and (ComputableInPolyTime.const _)
        (computableInPolyTime_formula_and hfIn hfWork))).of_enc_eq fun _ => rfl
  have hTrans : ComputableInPolyTime
      (fun x : List Bool => bigAndFin (n := numStates) fun q =>
        Formula.bigAnd (([0, 1, 2] : List (Fin 3)).map fun inS =>
          Formula.bigAnd ((allTuple3 k).map fun ws =>
            Formula.and (atmTransOne e atm x.length (c * (x.length + 1) ^ d + 1) q inS ws false)
              (atmTransOne e atm x.length (c * (x.length + 1) ^ d + 1) q inS ws true))))
      encBits encFormula :=
    computableInPolyTime_bigAnd_constList (List.finRange numStates) _ fun q _ =>
      computableInPolyTime_bigAnd_constList [0, 1, 2] _ fun inS _ =>
        computableInPolyTime_bigAnd_constList (allTuple3 k) _ fun ws _ =>
          computableInPolyTime_formula_and (hTransOne q inS ws false) (hTransOne q inS ws true)
  have hInv : ComputableInPolyTime
      (fun x : List Bool => atmInvF e atm x (c * (x.length + 1) ^ d + 1)) encBits encFormula :=
    (computableInPolyTime_formula_and (ComputableInPolyTime.const _)
      (computableInPolyTime_formula_and hReadIn
        (computableInPolyTime_formula_and hReadWork
          (computableInPolyTime_formula_and hUniqHead
            (computableInPolyTime_formula_and hFrame
              (computableInPolyTime_formula_and (ComputableInPolyTime.const _) hTrans))))))
      |>.of_enc_eq fun _ => rfl
  exact computableInPolyTime_formula_and hInit (computableInPolyTime_formula_univ hInv)

/-- Unconditional EXPTIME-hardness of `K^U_1` (`KU1Sat`) via `APSPACE = EXP`. -/
theorem ku1Sat_expHard : PolyTimeHard @EXP encFormula KU1Sat := by
  intro α enc A hA
  rw [← APSPACE_eq_EXP] at hA
  obtain ⟨k, State, hfin, atm, s, hs, hdec⟩ := hA
  obtain ⟨numStates, ⟨e⟩⟩ := Finite.exists_equiv_fin State
  obtain ⟨c, d, hcd⟩ := hs.exists_le
  have hred : ComputableInPolyTime (fun a : α => atmToKU1 e atm c d (enc a)) enc encFormula :=
    (computableInPolyTime_atmToKU1 e atm c d).comp
      (ComputableInPolyTime.of_eq (f := enc) (encOut := encBits) fun _ => rfl)
  refine ⟨fun a => atmToKU1 e atm c d (enc a), hred, fun a => ?_⟩
  have hsp : atm.toPTM.toNTM.RunsInSpace (enc a) (c * ((enc a).length + 1) ^ d + 1) :=
    (hdec.1 a).1.mono (Nat.le_trans (hcd a) (Nat.le_succ _))
  obtain ⟨t, htm⟩ := hdec.2 a
  constructor
  · intro ha
    have hacc := (hdec.1 a).2.mp ha
    exact ⟨atmToKU1_inLang e atm c d (enc a), atmToKU1_usesOnlyAgents e atm c d (enc a),
      atmToKU1_forward e atm hsp hacc⟩
  · rintro ⟨_, _, W, M, w0, hsat⟩
    exact (hdec.1 a).2.mpr (atmToKU1_backward e atm hsp htm hsat)

end APSPACEReduction

/-! ### Part 2: `KU2Sat` is EXPTIME-hard -/

private theorem usesOnlyAgents_mono {S T : List ℕ} (hsub : ∀ a, S.elem a = true → T.elem a = true)
    (φ : Formula) (h : φ.usesOnlyAgents S = true) : φ.usesOnlyAgents T = true := by
  induction φ with
  | atom _ => rfl
  | neg ψ ih => exact ih h
  | imp ψ χ ih₁ ih₂ =>
    simp only [Formula.usesOnlyAgents_imp, Bool.and_eq_true] at h ⊢
    exact ⟨ih₁ h.1, ih₂ h.2⟩
  | know a ψ ih =>
    simp only [Formula.usesOnlyAgents_know, Bool.and_eq_true] at h ⊢
    exact ⟨hsub a h.1, ih h.2⟩
  | common G ψ ih | distrib G ψ ih | every G ψ ih | field G ψ ih =>
    simp only [Formula.usesOnlyAgents_common, Formula.usesOnlyAgents_distrib,
      Formula.usesOnlyAgents_every, Formula.usesOnlyAgents_field,
      Bool.and_eq_true, List.all_eq_true] at h ⊢
    exact ⟨fun a ha => hsub a (h.1 a ha), ih h.2⟩
  | univ ψ ih => exact ih h
  | _ => simp at h

private theorem computableInPolyTime_usesOnly0 :
    ComputableInPolyTime (Formula.usesOnlyAgents [0]) encFormula encBool := by
  have hstep : ComputableInPolyTime
      (fun t : FormulaToken =>
        if t.1 == .atom || t.1 == .neg || t.1 == .imp || t.1 == .univ then true
        else if t.1 == .know then [0].elem t.2.1
        else if t.1 == .common || t.1 == .distrib || t.1 == .every || t.1 == .field then
          [0].elem t.2.1 && t.2.2.all (fun a => [0].elem a)
        else false) encFormulaToken encBool := by
    have hk := ComputableInPolyTime.fst encFormulaKind (encPair encNat (encList encNat))
    have ha := (ComputableInPolyTime.fst encNat (encList encNat)).comp
      (ComputableInPolyTime.snd encFormulaKind (encPair encNat (encList encNat)))
    have hl := (ComputableInPolyTime.snd encNat (encList encNat)).comp
      (ComputableInPolyTime.snd encFormulaKind (encPair encNat (encList encNat)))
    have hp1 : ComputableInPolyTime
        (fun k : FormulaKind => k == .atom || k == .neg || k == .imp || k == .univ)
        encFormulaKind encBool :=
      ComputableInPolyTime.of_finite (encIn := encFormulaKind) (encOut := encBool) _
    have hp2 : ComputableInPolyTime (fun k : FormulaKind => k == .know)
        encFormulaKind encBool :=
      ComputableInPolyTime.of_finite (encIn := encFormulaKind) (encOut := encBool) _
    have hp3 : ComputableInPolyTime
        (fun k : FormulaKind =>
          k == .common || k == .distrib || k == .every || k == .field)
        encFormulaKind encBool :=
      ComputableInPolyTime.of_finite (encIn := encFormulaKind) (encOut := encBool) _
    have heq0 : ComputableInPolyTime (fun a : ℕ => [0].elem a) encNat encBool := by
      refine (by polytime : ComputableInPolyTime (fun a : ℕ => decide (a = 0))
        encNat encBool).of_enc_eq fun a => congrArg encBool ?_
      cases a <;> simp
    have hall0 : ComputableInPolyTime (fun l : List ℕ => l.all fun a => [0].elem a)
        (encList encNat) encBool :=
      ComputableInPolyTime.allWithInput (test := fun (_ : List ℕ) (a : ℕ) => [0].elem a)
        ComputableInPolyTime.id'
        (heq0.comp (ComputableInPolyTime.snd (encList encNat) encNat))
    have hand : ComputableInPolyTime (fun p : Bool × Bool => p.1 && p.2)
        (encPair encBool encBool) encBool :=
      ComputableInPolyTime.of_finite (encIn := encPair encBool encBool) (encOut := encBool) _
    exact ComputableInPolyTime.ite (hp1.comp hk) (ComputableInPolyTime.const true)
      (ComputableInPolyTime.ite (hp2.comp hk) (heq0.comp ha)
        (ComputableInPolyTime.ite (hp3.comp hk)
          (hand.comp ((heq0.comp ha).prod (hall0.comp hl)))
          (ComputableInPolyTime.const false)))
  have hall := ComputableInPolyTime.allWithInput
    (test := fun (_ : Formula) (t : FormulaToken) =>
      if t.1 == .atom || t.1 == .neg || t.1 == .imp || t.1 == .univ then true
      else if t.1 == .know then [0].elem t.2.1
      else if t.1 == .common || t.1 == .distrib || t.1 == .every || t.1 == .field then
        [0].elem t.2.1 && t.2.2.all (fun a => [0].elem a)
      else false)
    computableInPolyTime_formulaTokens
    (hstep.comp (ComputableInPolyTime.snd encFormula encFormulaToken))
  refine hall.of_enc_eq fun φ => congrArg encBool ?_
  induction φ with
  | atom _ => simp
  | neg ψ ih =>
    dsimp only [Formula.usesOnlyAgents_neg, Formula.tokens_neg]
    rw [List.all_cons]; exact ih
  | univ ψ ih =>
    dsimp only [Formula.usesOnlyAgents_univ, Formula.tokens_univ]
    rw [List.all_cons]; exact ih
  | imp ψ χ ih₁ ih₂ => simp [ih₁, ih₂]
  | know a ψ ih => simp [ih]
  | common G ψ ih | distrib G ψ ih | every G ψ ih | field G ψ ih =>
    cases G; simp [AgentGroup.toList_def, ih]
  | upskill _ _ _ | downskill _ _ _ | reskill _ _ _ | learn _ _ _
  | boxPlus _ _ | boxMinus _ _ | boxReskill _ _ =>
    simp

/-- Unconditional EXPTIME-hardness of two-agent `K^U_2` (`KU2Sat`), referenced in Section 4.2 of
Liang and Wáng (`arXiv:2504.01733`, `main.tex:1997`). -/
theorem ku2Sat_expHard : PolyTimeHard @EXP encFormula KU2Sat := by
  have hincl : PolyTimeReducible encFormula encFormula KU1Sat KU2Sat := by
    refine ⟨fun φ => if φ.inLang LangMask.LU && φ.usesOnlyAgents [0] then φ else Formula.bot, ?_,
      fun φ => ?_⟩
    · have hand : ComputableInPolyTime (fun p : Bool × Bool => p.1 && p.2)
          (encPair encBool encBool) encBool :=
        ComputableInPolyTime.of_finite (encIn := encPair encBool encBool) (encOut := encBool) _
      exact ComputableInPolyTime.ite
        (hand.comp ((computableInPolyTime_inLang LangMask.LU).prod computableInPolyTime_usesOnly0))
        ComputableInPolyTime.id' (ComputableInPolyTime.const Formula.bot)
    · dsimp only
      cases hL : φ.inLang LangMask.LU <;> cases hU : φ.usesOnlyAgents [0]
      · simp only [Bool.and_false, Bool.false_eq_true, ↓reduceIte]
        exact ⟨fun ⟨h, _⟩ => absurd (hL ▸ h) (by decide),
          fun ⟨_, _, _, _, _, hbot⟩ => False.elim (kripkeModels_bot hbot)⟩
      · simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
        exact ⟨fun ⟨h, _⟩ => absurd (hL ▸ h) (by decide),
          fun ⟨_, _, _, _, _, hbot⟩ => False.elim (kripkeModels_bot hbot)⟩
      · simp only [Bool.and_false, Bool.false_eq_true, ↓reduceIte]
        exact ⟨fun ⟨_, h, _⟩ => absurd (hU ▸ h) (by decide),
          fun ⟨_, _, _, _, _, hbot⟩ => False.elim (kripkeModels_bot hbot)⟩
      · simp only [Bool.and_self, ↓reduceIte]
        refine ⟨fun ⟨_, _, hsat⟩ => ⟨hL, ?_, hsat⟩, fun ⟨_, _, hsat⟩ => ⟨hL, hU, hsat⟩⟩
        exact usesOnlyAgents_mono (fun a ha => by
          simp only [List.elem_eq_mem, decide_eq_true_eq, List.mem_cons, List.not_mem_nil,
            or_false] at ha ⊢
          exact Or.inl ha) φ hU
  exact fun α enc A hA => (ku1Sat_expHard enc A hA).trans hincl

/-! ### Part 3: 3-tag equivalence-relation reduction `KU1Sat ≤p S5C2Sat` -/

section KU1ToS5C2

private def s5Tag0 (p1 p2 : ℕ) : Formula :=
  Formula.and (Formula.neg (.atom p1)) (Formula.neg (.atom p2))

private def s5Tag1 (p1 p2 : ℕ) : Formula :=
  Formula.and (.atom p1) (Formula.neg (.atom p2))

private def s5Tag2 (p1 p2 : ℕ) : Formula :=
  Formula.and (Formula.neg (.atom p1)) (.atom p2)

private def ku1ToS5Aux (p1 p2 : ℕ) : Formula → Formula
  | .atom q => .atom q
  | .neg ψ => .neg (ku1ToS5Aux p1 p2 ψ)
  | .imp ψ χ => .imp (ku1ToS5Aux p1 p2 ψ) (ku1ToS5Aux p1 p2 χ)
  | .know a ψ =>
    .know a (.imp (s5Tag1 p1 p2)
      (.know 1 (.imp (s5Tag2 p1 p2) (.know 0 (.imp (s5Tag0 p1 p2) (ku1ToS5Aux p1 p2 ψ))))))
  | .univ ψ => .common (0, [1]) (.imp (s5Tag0 p1 p2) (ku1ToS5Aux p1 p2 ψ))
  | _ => .bot

private def ku1ToS5 (φ : Formula) : Formula :=
  if φ.inLang LangMask.LU && φ.usesOnlyAgents [0] then
    let p1 := φ.freshAtom
    let p2 := p1 + 1
    Formula.and (s5Tag0 p1 p2) (ku1ToS5Aux p1 p2 φ)
  else Formula.bot

private theorem ku1ToS5Aux_inLang (p1 p2 : ℕ) (φ : Formula) :
    (ku1ToS5Aux p1 p2 φ).inLang LangMask.LC = true := by
  induction φ with
  | atom _ => rfl
  | neg _ ih => exact ih
  | imp _ _ ih₁ ih₂ => simp [ku1ToS5Aux, ih₁, ih₂]
  | know _ _ ih =>
    simp [ku1ToS5Aux, s5Tag0, s5Tag1, s5Tag2, Formula.and_def, ih]
  | univ _ ih =>
    simpa [ku1ToS5Aux, s5Tag0, Formula.and_def, LangMask.LC_def] using ih
  | _ => rfl

private theorem ku1ToS5Aux_usesOnlyAgents (p1 p2 : ℕ) (φ : Formula)
    (hL : φ.inLang LangMask.LU = true) (h : φ.usesOnlyAgents [0] = true) :
    (ku1ToS5Aux p1 p2 φ).usesOnlyAgents [0, 1] = true := by
  induction φ with
  | atom _ => rfl
  | neg _ ih => exact ih hL h
  | imp _ _ ih₁ ih₂ =>
    simp only [Formula.inLang_imp, Formula.usesOnlyAgents_imp, Bool.and_eq_true] at hL h
    simp [ku1ToS5Aux, ih₁ hL.1 h.1, ih₂ hL.2 h.2]
  | know a _ ih =>
    simp only [Formula.usesOnlyAgents_know, Bool.and_eq_true] at h
    have ha : a = 0 := by simpa using h.1
    subst ha
    simp [ku1ToS5Aux, s5Tag0, s5Tag1, s5Tag2, Formula.and_def, ih hL h.2]
  | univ ψ ih =>
    have hL' : ψ.inLang LangMask.LU = true := by simpa [LangMask.LU_def] using hL
    simp [ku1ToS5Aux, s5Tag0, Formula.and_def, AgentGroup.toList_def, ih hL' h]
  | _ => simp [LangMask.LU_def] at hL

private theorem ku1ToS5_forward {φ : Formula} (hL : φ.inLang LangMask.LU = true)
    (hU : φ.usesOnlyAgents [0] = true)
    {W : Type} {N : KripkeModel W} {w0 : W} (hN : KripkeModels N w0 φ) :
    ∃ (W' : Type) (M : KripkeModel W') (w' : W'), M.isS5 ∧
      KripkeModels M w' (Formula.and (s5Tag0 φ.freshAtom (φ.freshAtom + 1))
        (ku1ToS5Aux φ.freshAtom (φ.freshAtom + 1) φ)) := by
  let p1 := φ.freshAtom
  let p2 := p1 + 1
  let W' := W ⊕ { e : W × W × Bool // N.R 0 e.1 e.2.1 }
  let proj0 : W' → W
    | .inl u => u
    | .inr ⟨(u, _, false), _⟩ => u
    | .inr ⟨(_, v, true), _⟩ => v
  let proj1 : W' → Option (W × W)
    | .inl _ => none
    | .inr ⟨(u, v, _), _⟩ => some (u, v)
  let M : KripkeModel W' :=
    { R := fun a x y =>
        if a = 0 then proj0 x = proj0 y
        else if a = 1 then proj1 x = proj1 y
        else x = y
      V := fun x q =>
        match x with
        | .inl u => q ≠ p1 ∧ q ≠ p2 ∧ N.V u q
        | .inr ⟨(_, _, false), _⟩ => q = p1
        | .inr ⟨(_, _, true), _⟩ => q = p2 }
  have hS5 : M.isS5 := fun a => by
    refine ⟨fun x => ?_, fun x y h => ?_, fun x y z h1 h2 => ?_⟩
    · simp only [M]; split_ifs
    · simp only [M] at h ⊢; split_ifs at h ⊢ <;> exact h.symm
    · simp only [M] at h1 h2 ⊢; split_ifs at h1 h2 ⊢ <;> exact h1.trans h2
  have hp12 : p1 ≠ p2 := by omega
  have hT0 : ∀ x : W', KripkeModels M x (s5Tag0 p1 p2) ↔ ∃ u, x = .inl u := fun x => by
    cases x with
    | inl u => simp [s5Tag0, kripkeModels_and, KripkeModels_atom, KripkeModels_neg, M]
    | inr e =>
      rcases e with ⟨⟨u, v, b⟩, _⟩
      cases b <;> simp [s5Tag0, kripkeModels_and, KripkeModels_atom, KripkeModels_neg, M, hp12]
  have hT1 : ∀ x : W', KripkeModels M x (s5Tag1 p1 p2) ↔
      ∃ u v h, x = .inr ⟨(u, v, false), h⟩ := fun x => by
    cases x with
    | inl u => simp [s5Tag1, kripkeModels_and, KripkeModels_atom, KripkeModels_neg, M]
    | inr e =>
      rcases e with ⟨⟨u, v, b⟩, h⟩
      cases b with
      | false =>
        exact ⟨fun _ => ⟨u, v, h, rfl⟩,
          fun _ => by
            simp [s5Tag1, kripkeModels_and, KripkeModels_atom, KripkeModels_neg, M, hp12.symm]⟩
      | true =>
        exact ⟨fun h1 => by
          simp [s5Tag1, kripkeModels_and, KripkeModels_atom, KripkeModels_neg, M, hp12] at h1,
          fun ⟨_, _, _, h1⟩ => by cases h1⟩
  have hT2 : ∀ x : W', KripkeModels M x (s5Tag2 p1 p2) ↔
      ∃ u v h, x = .inr ⟨(u, v, true), h⟩ := fun x => by
    cases x with
    | inl u => simp [s5Tag2, kripkeModels_and, KripkeModels_atom, KripkeModels_neg, M]
    | inr e =>
      rcases e with ⟨⟨u, v, b⟩, h⟩
      cases b with
      | false =>
        exact ⟨fun h1 => by
          simp [s5Tag2, kripkeModels_and, KripkeModels_atom, KripkeModels_neg, M, hp12.symm] at h1,
          fun ⟨_, _, _, h1⟩ => by cases h1⟩
      | true =>
        exact ⟨fun _ => ⟨u, v, h, rfl⟩,
          fun _ => by
            simp [s5Tag2, kripkeModels_and, KripkeModels_atom, KripkeModels_neg, M, hp12]⟩
  have hMain : ∀ ψ : Formula, ψ.inLang LangMask.LU = true → ψ.usesOnlyAgents [0] = true →
      (∀ q, (.atom, q, []) ∈ ψ.tokens → q < p1) →
      ∀ u : W, KripkeModels M (.inl u) (ku1ToS5Aux p1 p2 ψ) ↔ KripkeModels N u ψ := by
    intro ψ hψL hψU hψA
    induction ψ with
    | atom q =>
      intro u
      have hq : q < p1 := hψA q (by simp)
      simp only [ku1ToS5Aux, KripkeModels_atom, M]
      exact ⟨fun h => h.2.2, fun h => ⟨by omega, by omega, h⟩⟩
    | neg χ ih =>
      intro u; simp only [ku1ToS5Aux, KripkeModels_neg]
      exact not_congr (ih hψL hψU (fun q hq => hψA q (by simp [hq])) u)
    | imp χ₁ χ₂ ih₁ ih₂ =>
      simp only [Formula.inLang_imp, Formula.usesOnlyAgents_imp, Bool.and_eq_true] at hψL hψU
      intro u; simp only [ku1ToS5Aux, KripkeModels_imp]
      exact imp_congr
        (ih₁ hψL.1 hψU.1 (fun q hq => hψA q (by simp [hq])) u)
        (ih₂ hψL.2 hψU.2 (fun q hq => hψA q (by simp [hq])) u)
    | know a χ ih =>
      simp only [Formula.usesOnlyAgents_know, Bool.and_eq_true] at hψU
      have ha : a = 0 := by simpa using hψU.1
      subst ha
      intro u
      simp only [ku1ToS5Aux, KripkeModels_know]
      constructor
      · intro h v huv
        have hx : M.R 0 (.inl u) (.inr ⟨(u, v, false), huv⟩) := rfl
        have hy : M.R 1 (.inr ⟨(u, v, false), huv⟩) (.inr ⟨(u, v, true), huv⟩) := by
          simp [M, proj1]
        have hv : M.R 0 (.inr ⟨(u, v, true), huv⟩) (.inl v) := rfl
        have hres := h _ hx ((hT1 _).mpr ⟨u, v, huv, rfl⟩) _ hy
          ((hT2 _).mpr ⟨u, v, huv, rfl⟩) _ hv ((hT0 _).mpr ⟨v, rfl⟩)
        exact (ih hψL hψU.2 (fun q hq => hψA q (by simp [hq])) v).mp hres
      · intro h x hx hxt1 y hy hyt2 z hz hzt0
        obtain ⟨u', v', huv, rfl⟩ := (hT1 x).mp hxt1
        obtain ⟨u'', v'', _, rfl⟩ := (hT2 y).mp hyt2
        obtain ⟨v, rfl⟩ := (hT0 z).mp hzt0
        simp only [M, ↓reduceIte, proj0] at hx hz
        simp only [M, one_ne_zero, ↓reduceIte, proj1, Option.some.injEq, Prod.mk.injEq] at hy
        rcases hy with ⟨rfl, rfl⟩
        subst hx; subst hz
        exact (ih hψL hψU.2 (fun q hq => hψA q (by simp [hq])) v').mpr (h v' huv)
    | univ χ ih =>
      intro u
      simp only [ku1ToS5Aux, KripkeModels_univ]
      constructor
      · intro h v
        have hreach : KripkeReach M (0, [1]) (.inl u) (.inl v) :=
          Relation.TransGen.single ⟨1, by simp [AgentGroup.toList_def], by simp [M, proj1]⟩
        exact (ih hψL hψU (fun q hq => hψA q (by simp [hq])) v).mp
          (h _ hreach ((hT0 _).mpr ⟨v, rfl⟩))
      · intro h z _ hzt0
        obtain ⟨v, rfl⟩ := (hT0 z).mp hzt0
        exact (ih hψL hψU (fun q hq => hψA q (by simp [hq])) v).mpr (h v)
    | _ => simp [LangMask.LU_def] at hψL
  refine ⟨W', M, .inl w0, hS5, kripkeModels_and.mpr ⟨(hT0 _).mpr ⟨w0, rfl⟩, ?_⟩⟩
  exact (hMain φ hL hU (fun q hq => atom_lt_freshAtom_of_mem_tokens hq) w0).mpr hN

private theorem kripkeReach_symm {W : Type} {M : KripkeModel W} (hS5 : M.isS5)
    {G : AgentGroup} {u v : W} (h : KripkeReach M G u v) : KripkeReach M G v u := by
  induction h with
  | single hr =>
    rcases hr with ⟨a, ha, hab⟩
    exact Relation.TransGen.single ⟨a, ha, (hS5 a).2.1 _ _ hab⟩
  | tail _ hr ih =>
    rcases hr with ⟨a, ha, hab⟩
    exact Relation.TransGen.trans (Relation.TransGen.single ⟨a, ha, (hS5 a).2.1 _ _ hab⟩) ih

private theorem ku1ToS5_backward {φ : Formula} (hL : φ.inLang LangMask.LU = true)
    (hU : φ.usesOnlyAgents [0] = true)
    {W' : Type} {M : KripkeModel W'} {w0 : W'} (hS5 : M.isS5)
    (hM : KripkeModels M w0 (Formula.and (s5Tag0 φ.freshAtom (φ.freshAtom + 1))
      (ku1ToS5Aux φ.freshAtom (φ.freshAtom + 1) φ))) :
    ∃ (W : Type) (N : KripkeModel W) (w : W), KripkeModels N w φ := by
  let p1 := φ.freshAtom
  let p2 := p1 + 1
  rw [kripkeModels_and] at hM
  obtain ⟨hT0w0, hAux⟩ := hM
  let W := { w : W' // KripkeReach M (0, [1]) w0 w ∧ KripkeModels M w (s5Tag0 p1 p2) }
  let N : KripkeModel W :=
    { R := fun a u v =>
        a = 0 ∧ ∃ x y : W', M.R 0 u.1 x ∧ KripkeModels M x (s5Tag1 p1 p2) ∧
          M.R 1 x y ∧ KripkeModels M y (s5Tag2 p1 p2) ∧ M.R 0 y v.1
      V := fun u q => M.V u.1 q }
  have hMain : ∀ ψ : Formula, ψ.inLang LangMask.LU = true → ψ.usesOnlyAgents [0] = true →
      ∀ u : W, KripkeModels M u.1 (ku1ToS5Aux p1 p2 ψ) ↔ KripkeModels N u ψ := by
    intro ψ hψL hψU
    induction ψ with
    | atom _ => intro u; rfl
    | neg _ ih => intro u; exact not_congr (ih hψL hψU u)
    | imp _ _ ih₁ ih₂ =>
      simp only [Formula.inLang_imp, Formula.usesOnlyAgents_imp, Bool.and_eq_true] at hψL hψU
      intro u; exact imp_congr (ih₁ hψL.1 hψU.1 u) (ih₂ hψL.2 hψU.2 u)
    | know a χ ih =>
      simp only [Formula.usesOnlyAgents_know, Bool.and_eq_true] at hψU
      have ha : a = 0 := by simpa using hψU.1
      subst ha
      intro u
      simp only [ku1ToS5Aux, KripkeModels_know]
      constructor
      · intro h v huv
        rcases huv with ⟨_, x, y, hux, hxt1, hxy, hyt2, hyv⟩
        exact (ih hψL hψU.2 v).mp (h x hux hxt1 y hxy hyt2 v.1 hyv v.2.2)
      · intro h x hux hxt1 y hxy hyt2 z hyz hzt0
        have hrz : KripkeReach M (0, [1]) w0 z :=
          Relation.TransGen.tail
            (Relation.TransGen.tail
              (Relation.TransGen.tail u.2.1 ⟨0, by simp [AgentGroup.toList_def], hux⟩)
              ⟨1, by simp [AgentGroup.toList_def], hxy⟩)
            ⟨0, by simp [AgentGroup.toList_def], hyz⟩
        let v : W := ⟨z, hrz, hzt0⟩
        exact (ih hψL hψU.2 v).mpr (h v ⟨rfl, x, y, hux, hxt1, hxy, hyt2, hyz⟩)
    | univ χ ih =>
      intro u
      simp only [ku1ToS5Aux, KripkeModels_univ]
      constructor
      · intro h v
        have huv : KripkeReach M (0, [1]) u.1 v.1 :=
          Relation.TransGen.trans (kripkeReach_symm hS5 u.2.1) v.2.1
        exact (ih hψL hψU v).mp (h v.1 huv v.2.2)
      · intro h z huz hzt0
        have hwz : KripkeReach M (0, [1]) w0 z := Relation.TransGen.trans u.2.1 huz
        exact (ih hψL hψU ⟨z, hwz, hzt0⟩).mpr (h ⟨z, hwz, hzt0⟩)
    | _ => simp [LangMask.LU_def] at hψL
  have hw0r : KripkeReach M (0, [1]) w0 w0 :=
    Relation.TransGen.single ⟨0, by simp [AgentGroup.toList_def], (hS5 0).1 w0⟩
  let u0 : W := ⟨w0, hw0r, hT0w0⟩
  exact ⟨W, N, u0, (hMain φ hL hU u0).mp hAux⟩

private def ku1ToS5Tok (p1 p2 : ℕ) (t : FormulaToken) : List FormulaToken :=
  match t.1 with
  | .atom => [(.atom, t.2.1, [])]
  | .neg => [(.neg, 0, [])]
  | .imp => [(.imp, 0, [])]
  | .know =>
    (.know, t.2.1, []) :: (.imp, 0, []) :: (s5Tag1 p1 p2).tokens ++
      [(.know, 1, []), (.imp, 0, [])] ++ (s5Tag2 p1 p2).tokens ++
      [(.know, 0, []), (.imp, 0, [])] ++ (s5Tag0 p1 p2).tokens
  | .univ => (.common, 0, [1]) :: (.imp, 0, []) :: (s5Tag0 p1 p2).tokens
  | _ => [(.atom, 0, [])]

private theorem tokens_ku1ToS5Aux (p1 p2 : ℕ) {φ : Formula} (hL : φ.inLang LangMask.LU = true) :
    (ku1ToS5Aux p1 p2 φ).tokens = φ.tokens.flatMap (ku1ToS5Tok p1 p2) := by
  induction φ with
  | atom q => simp [ku1ToS5Aux, ku1ToS5Tok]
  | neg ψ ih => simp [ku1ToS5Aux, ku1ToS5Tok, ih hL]
  | imp ψ χ ih₁ ih₂ =>
    simp only [Formula.inLang_imp, Bool.and_eq_true] at hL
    simp [ku1ToS5Aux, ku1ToS5Tok, ih₁ hL.1, ih₂ hL.2]
  | know a ψ ih =>
    simp [ku1ToS5Aux, ku1ToS5Tok, ih hL, List.append_assoc]
  | univ ψ ih =>
    simp [ku1ToS5Aux, ku1ToS5Tok, ih hL]
  | _ => simp [LangMask.LU_def] at hL

private theorem computableInPolyTime_ku1ToS5Know_aux :
    ComputableInPolyTime
      (fun q : (ℕ × ℕ) × ℕ =>
        (.know, q.2, []) :: (.imp, 0, []) :: (s5Tag1 q.1.1 q.1.2).tokens ++
          [(.know, 1, []), (.imp, 0, [])] ++ (s5Tag2 q.1.1 q.1.2).tokens ++
          [(.know, 0, []), (.imp, 0, [])] ++ (s5Tag0 q.1.1 q.1.2).tokens)
      (encPair (encPair encNat encNat) encNat) (encList encFormulaToken) := by
  have hraw : ComputableInPolyTime
      (fun q : (ℕ × ℕ) × ℕ =>
        [(.know, q.2, []), (.imp, 0, [])] ++
        [(.neg, 0, []), (.imp, 0, []), (.atom, q.1.1, []), (.neg, 0, []), (.neg, 0, []),
          (.atom, q.1.2, [])] ++
        [(.know, 1, []), (.imp, 0, [])] ++
        [(.neg, 0, []), (.imp, 0, []), (.neg, 0, []), (.atom, q.1.1, []), (.neg, 0, []),
          (.atom, q.1.2, [])] ++
        [(.know, 0, []), (.imp, 0, [])] ++
        [(.neg, 0, []), (.imp, 0, []), (.neg, 0, []), (.atom, q.1.1, []), (.neg, 0, []),
          (.neg, 0, []), (.atom, q.1.2, [])])
      (encPair (encPair encNat encNat) encNat) (encList encFormulaToken) := by
    simp only [encFormulaToken_def]; polytime
  refine hraw.of_enc_eq fun q => congrArg (encList encFormulaToken) ?_
  simp [s5Tag0, s5Tag1, s5Tag2, Formula.and_def]

private theorem computableInPolyTime_ku1ToS5Tok :
    ComputableInPolyTime
      (fun p : Formula × FormulaToken => ku1ToS5Tok p.1.freshAtom (p.1.freshAtom + 1) p.2)
      (encPair encFormula encFormulaToken) (encList encFormulaToken) := by
  have hp1 : ComputableInPolyTime (fun p : Formula × FormulaToken => p.1.freshAtom)
      (encPair encFormula encFormulaToken) encNat :=
    computableInPolyTime_freshAtom.comp (ComputableInPolyTime.fst encFormula encFormulaToken)
  have hp2 : ComputableInPolyTime (fun p : Formula × FormulaToken => p.1.freshAtom + 1)
      (encPair encFormula encFormulaToken) encNat :=
    (by polytime : ComputableInPolyTime (fun n : ℕ => n + 1) encNat encNat).comp hp1
  have hp12 := hp1.prod hp2
  have hk : ComputableInPolyTime (fun p : Formula × FormulaToken => p.2.1)
      (encPair encFormula encFormulaToken) encFormulaKind :=
    (ComputableInPolyTime.fst encFormulaKind (encPair encNat (encList encNat))).comp
      (ComputableInPolyTime.snd encFormula encFormulaToken)
  have hid : ComputableInPolyTime (fun p : Formula × FormulaToken => p.2.2.1)
      (encPair encFormula encFormulaToken) encNat :=
    (ComputableInPolyTime.fst encNat (encList encNat)).comp
      ((ComputableInPolyTime.snd encFormulaKind (encPair encNat (encList encNat))).comp
        (ComputableInPolyTime.snd encFormula encFormulaToken))
  have hkind : ∀ k : FormulaKind,
      ComputableInPolyTime (fun p : Formula × FormulaToken => p.2.1 == k)
        (encPair encFormula encFormulaToken) encBool := fun k =>
    (ComputableInPolyTime.of_finite (encIn := encFormulaKind) (encOut := encBool)
      (fun t : FormulaKind => t == k)).comp hk
  have htokKnow := computableInPolyTime_ku1ToS5Know_aux.comp (hp12.prod hid)
  have htokUniv : ComputableInPolyTime
      (fun p : Formula × FormulaToken =>
        (.common, 0, [1]) :: (.imp, 0, []) :: (s5Tag0 p.1.freshAtom (p.1.freshAtom + 1)).tokens)
      (encPair encFormula encFormulaToken) (encList encFormulaToken) := by
    have h1 : ComputableInPolyTime
        (fun q : ℕ × ℕ => (.common, 0, [1]) :: (.imp, 0, []) :: (s5Tag0 q.1 q.2).tokens)
        (encPair encNat encNat) (encList encFormulaToken) := by
      have hraw : ComputableInPolyTime
          (fun q : ℕ × ℕ => [(.common, 0, [1]), (.imp, 0, []), (.neg, 0, []), (.imp, 0, []),
            (.neg, 0, []), (.atom, q.1, []), (.neg, 0, []), (.neg, 0, []), (.atom, q.2, [])])
          (encPair encNat encNat) (encList encFormulaToken) := by
        simp only [encFormulaToken_def]; polytime
      exact hraw.of_enc_eq fun q => congrArg (encList encFormulaToken)
        (by simp [s5Tag0, Formula.and_def])
    exact (h1.comp hp12).of_enc_eq fun _ => rfl
  have htokAtom : ComputableInPolyTime
      (fun p : Formula × FormulaToken => [(FormulaKind.atom, p.2.2.1, [])])
      (encPair encFormula encFormulaToken) (encList encFormulaToken) := by
    have h1 : ComputableInPolyTime (fun a : ℕ => [(FormulaKind.atom, a, [])])
        encNat (encList encFormulaToken) := by
      simp only [encFormulaToken_def]; polytime
    exact (h1.comp hid).of_enc_eq fun _ => rfl
  refine (ComputableInPolyTime.ite (hkind .atom) htokAtom
    (ComputableInPolyTime.ite (hkind .neg) (ComputableInPolyTime.const [(.neg, 0, [])])
      (ComputableInPolyTime.ite (hkind .imp) (ComputableInPolyTime.const [(.imp, 0, [])])
        (ComputableInPolyTime.ite (hkind .know) htokKnow
          (ComputableInPolyTime.ite (hkind .univ) htokUniv
            (ComputableInPolyTime.const [(.atom, 0, [])])))))).of_enc_eq fun p =>
    congrArg (encList encFormulaToken) ?_
  rcases p with ⟨φ, k, a, gs⟩
  cases k <;> simp [ku1ToS5Tok]

private theorem computableInPolyTime_ku1ToS5 :
    ComputableInPolyTime ku1ToS5 encFormula encFormula := by
  have hauxToks := ComputableInPolyTime.flatMapWithInput
    (f := fun (φ : Formula) (t : FormulaToken) => ku1ToS5Tok φ.freshAtom (φ.freshAtom + 1) t)
    computableInPolyTime_formulaTokens computableInPolyTime_ku1ToS5Tok
  have hand : ComputableInPolyTime (fun p : Bool × Bool => p.1 && p.2)
      (encPair encBool encBool) encBool :=
    ComputableInPolyTime.of_finite (encIn := encPair encBool encBool) (encOut := encBool) _
  have hcond : ComputableInPolyTime
      (fun φ : Formula => φ.inLang LangMask.LU && φ.usesOnlyAgents [0]) encFormula encBool :=
    hand.comp ((computableInPolyTime_inLang LangMask.LU).prod computableInPolyTime_usesOnly0)
  have hauxF : ComputableInPolyTime
      (fun φ : Formula =>
        if φ.inLang LangMask.LU && φ.usesOnlyAgents [0] then
          ku1ToS5Aux φ.freshAtom (φ.freshAtom + 1) φ
        else Formula.bot) encFormula encFormula := by
    refine computableInPolyTime_of_formulaTokens
      (ComputableInPolyTime.ite hcond hauxToks (ComputableInPolyTime.const Formula.bot.tokens))
      fun φ => ?_
    cases hL : φ.inLang LangMask.LU <;> cases hU : φ.usesOnlyAgents [0]
    · simp
    · simp
    · simp
    · simp only [Bool.and_self, ↓reduceIte]
      exact tokens_ku1ToS5Aux _ _ hL
  have ht0F : ComputableInPolyTime
      (fun φ : Formula => s5Tag0 φ.freshAtom (φ.freshAtom + 1)) encFormula encFormula :=
    computableInPolyTime_formula_and
      (computableInPolyTime_formula_neg (computableInPolyTime_formula_atom
        computableInPolyTime_freshAtom))
      (computableInPolyTime_formula_neg (computableInPolyTime_formula_atom
        ((by polytime : ComputableInPolyTime (fun n : ℕ => n + 1) encNat encNat).comp
          computableInPolyTime_freshAtom)))
  have hcomb := computableInPolyTime_formula_and ht0F hauxF
  refine (ComputableInPolyTime.ite hcond hcomb (ComputableInPolyTime.const Formula.bot)).of_enc_eq
    fun φ => congrArg encFormula ?_
  unfold ku1ToS5
  cases hL : φ.inLang LangMask.LU <;> cases hU : φ.usesOnlyAgents [0] <;> simp

/-- Unconditional EXPTIME-hardness of two-agent `S5^C_2` (`S5C2Sat`), referenced in Section 4.2 of
Liang and Wáng (`arXiv:2504.01733`, `main.tex:1821`). -/
theorem s5c2Sat_expHard : PolyTimeHard @EXP encFormula S5C2Sat := by
  have hred : PolyTimeReducible encFormula encFormula KU1Sat S5C2Sat := by
    refine ⟨ku1ToS5, computableInPolyTime_ku1ToS5, fun φ => ?_⟩
    unfold ku1ToS5
    cases hL : φ.inLang LangMask.LU <;> cases hU : φ.usesOnlyAgents [0]
    · simp only [Bool.and_false, Bool.false_eq_true, ↓reduceIte]
      exact ⟨fun ⟨h, _⟩ => absurd (hL ▸ h) (by decide),
        fun ⟨_, _, _, _, _, _, hbot⟩ => False.elim (kripkeModels_bot hbot)⟩
    · simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      exact ⟨fun ⟨h, _⟩ => absurd (hL ▸ h) (by decide),
        fun ⟨_, _, _, _, _, _, hbot⟩ => False.elim (kripkeModels_bot hbot)⟩
    · simp only [Bool.and_false, Bool.false_eq_true, ↓reduceIte]
      exact ⟨fun ⟨_, h, _⟩ => absurd (hU ▸ h) (by decide),
        fun ⟨_, _, _, _, _, _, hbot⟩ => False.elim (kripkeModels_bot hbot)⟩
    · simp only [Bool.and_self, ↓reduceIte]
      constructor
      · rintro ⟨_, _, W, N, w0, hN⟩
        refine ⟨?_, ?_, ku1ToS5_forward hL hU hN⟩
        · exact Formula.inLang_and rfl (ku1ToS5Aux_inLang _ _ φ)
        · simp [s5Tag0, usesOnlyAgents_and,
            ku1ToS5Aux_usesOnlyAgents _ _ _ hL hU]
      · rintro ⟨_, _, W', M, w0, hS5, hM⟩
        exact ⟨hL, hU, ku1ToS5_backward hL hU hS5 hM⟩
  exact fun α enc A hA => (ku1Sat_expHard enc A hA).trans hred

end KU1ToS5C2

end Papers.arxiv_2504_01733
