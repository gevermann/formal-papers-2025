module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Neha Kuntewar, Jayalal Sarma, "Range
   Avoidance in Boolean Circuits via Turan-type Bounds", arXiv:2503.17114,
   https://arxiv.org/abs/2503.17114. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_17114.Defs
public import Papers.arxiv_2503_17114.NC02AvoidCore
import CslibFrontier.Computability.Circuit.Encoding.EvaluationTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LinearSpaceArith
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Fold
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Size
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith
import Papers.arxiv_2503_17114.CircuitSupportPolyTime
import Papers.arxiv_2503_17114.SignedCyclesBFS
import Papers.arxiv_2503_17114.SignedCyclesCore

/-!
# Deterministic Polynomial-Time Range Avoidance for `NC⁰₂` Circuits

This module proves polynomial-time computability of `solveNC02Avoid` (defined and verified for
soundness in `NC02AvoidCore.lean`) and deduces `Proposition \ref{prop:nc02-alternate-proof}`:
a deterministic polynomial-time (`FP`) algorithm solving `NC⁰₂-Avoid` for all De Morgan Boolean
circuits `c : {0,1}ⁿ → {0,1}ᵐ` with `m > n` and every output depending on at most `2` inputs.

## Main results

* `Papers.arxiv_2503_17114.computableInPolyTime_solveNC02Avoid`: polynomial-time computability of
  `solveNC02Avoid`.
* `Papers.arxiv_2503_17114.prop_nc02_alternate_proof`: `SolvesAvoidOn (fun c => c.1 < c.2.1 ∧
  IsNC0 2 c.2.2) Boolean.interpretation Boolean.encOp`.
-/

public section

namespace Papers.arxiv_2503_17114

open Cslib Cslib.Circuits Turing.MultiTapeTM ComputableInPolyTime

/-- Encoding of `TT2`. -/
@[expose]
def encTT2 : TT2 ↪ List Bool :=
  encPair (encPair encBool encBool) (encPair encBool encBool)

/-- Encoding of `Gate2`. -/
@[expose]
def encGate2 : Gate2 ↪ List Bool :=
  encPair (encPair encNat (encPair encNat encNat)) encTT2

/-- Encoding of `NC2State`. -/
@[expose]
def encNC2State : NC2State ↪ List Bool :=
  encPair (encPair (encList (encOption encBool)) (encList encGate2))
    (encPair (encList (encPair encNat encBool)) encBool)

private theorem poly_nc2_sF : ComputableInPolyTime (fun st : NC2State => st.1.1)
    encNC2State (encList (encOption encBool)) := (fst _ _).comp (fst _ _)

private theorem poly_nc2_sA : ComputableInPolyTime (fun st : NC2State => st.1.2)
    encNC2State (encList encGate2) := (snd _ _).comp (fst _ _)

private theorem poly_nc2_sO : ComputableInPolyTime (fun st : NC2State => st.2.1)
    encNC2State (encList (encPair encNat encBool)) := (fst _ _).comp (snd _ _)

private theorem poly_nc2_gJ : ComputableInPolyTime (fun g : Gate2 => g.1.1) encGate2 encNat :=
  (fst _ _).comp (fst _ _)

private theorem polyTime_congrN {α β : Type} {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    {f g : α → β} (hg : ComputableInPolyTime g encA encB) (h : ∀ x, f x = g x) :
    ComputableInPolyTime f encA encB := by
  rwa [show f = g from funext h]

private theorem findSomeWithInput {α β γ : Type} {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    {encIn : γ ↪ List Bool} {list : γ → List α} {f : γ → α → Option β}
    (hlist : ComputableInPolyTime list encIn (encList encA))
    (hf : ComputableInPolyTime (fun p : γ × α => f p.1 p.2) (encPair encIn encA) (encOption encB)) :
    ComputableInPolyTime (fun c => (list c).findSome? (f c)) encIn (encOption encB) := by
  have hfind : ComputableInPolyTime (fun c => (list c).find? fun x => (f c x).isSome)
      encIn (encOption encA) :=
    findWithInput hlist (optionIsSome hf)
  have hres := optionElimWithInput (body := f) hfind (const none) hf
  exact polyTime_congrN hres fun c => by
    induction list c with
    | nil => rfl
    | cons a t ih =>
      cases hfa : f c a with
      | none => simp [hfa, ih]
      | some b => simp [hfa]

private theorem computableInPolyTime_evalTT2 :
    ComputableInPolyTime (fun p : TT2 × (Bool × Bool) => evalTT2 p.1 p.2.1 p.2.2)
      (encPair encTT2 (encPair encBool encBool)) encBool := by
  let encP := encPair encTT2 (encPair encBool encBool)
  have h11 : ComputableInPolyTime (fun p : TT2 × (Bool × Bool) => p.1.1.1) encP encBool :=
    (fst _ _).comp ((fst _ _).comp (fst _ _))
  have h12 : ComputableInPolyTime (fun p : TT2 × (Bool × Bool) => p.1.1.2) encP encBool :=
    (snd _ _).comp ((fst _ _).comp (fst _ _))
  have h21 : ComputableInPolyTime (fun p : TT2 × (Bool × Bool) => p.1.2.1) encP encBool :=
    (fst _ _).comp ((snd _ _).comp (fst _ _))
  have h22 : ComputableInPolyTime (fun p : TT2 × (Bool × Bool) => p.1.2.2) encP encBool :=
    (snd _ _).comp ((snd _ _).comp (fst _ _))
  have ha : ComputableInPolyTime (fun p : TT2 × (Bool × Bool) => p.2.1) encP encBool :=
    (fst _ _).comp (snd _ _)
  have hb : ComputableInPolyTime (fun p : TT2 × (Bool × Bool) => p.2.2) encP encBool :=
    (snd _ _).comp (snd _ _)
  exact polyTime_congrN (ha.ite (hb.ite h22 h21) (hb.ite h12 h11)) fun _ => rfl

private theorem computableInPolyTime_pathAdjPairs :
    ComputableInPolyTime pathAdjPairs (encList encNat) (encList (encPair encNat encNat)) := by
  have hlen := length_list encNat
  have hcnt := unary_sub' hlen (const 1)
  have h1 := fst (encList encNat) encUnary
  have h2 := snd (encList encNat) encUnary
  have ha := listGetDWithInput h1 h2 0
  have hb := listGetDWithInput h1 (unary_succ.comp h2) 0
  have hpair : ComputableInPolyTime
      (fun q : List ℕ × ℕ => (q.1.getD q.2 0, q.1.getD (q.2 + 1) 0))
      (encPair (encList encNat) encUnary) (encPair encNat encNat) :=
    polyTime_congrN (ha.prod hb) fun _ => rfl
  have hmap := mapWithInput (f := fun l i => (l.getD i 0, l.getD (i + 1) 0))
    (range.comp hcnt) hpair
  exact polyTime_congrN hmap fun l => by
    dsimp only [Function.comp_def]
    induction l with
    | nil => rfl
    | cons a r ih =>
      cases r with
      | nil => rfl
      | cons b s =>
        simp only [pathAdjPairs_cons_cons, List.length_cons, Nat.add_sub_cancel,
          List.range_succ_eq_map, List.map_cons, List.map_map, Function.comp_def,
          List.getD_cons_zero, List.getD_cons_succ, ih]

private theorem computableInPolyTime_extractGate2Code :
    ComputableInPolyTime
      (fun q : ((ℕ × (List (Boolean.signature.Op × List ℕ) × List ℕ)) × List (List ℕ)) × ℕ =>
        extractGate2 q.1.1.1 q.1.1.2 q.1.2 q.2)
      (encPair (encPair (encPair encUnary (Circuit.encCode Boolean.encOp))
        (encList (encList encNat))) encUnary) encGate2 := by
  have q1 := fst (encPair (encPair encUnary (Circuit.encCode Boolean.encOp))
    (encList (encList encNat))) encUnary
  have qJ := snd (encPair (encPair encUnary (Circuit.encCode Boolean.encOp))
    (encList (encList encNat))) encUnary
  have qNC := (fst (encPair encUnary (Circuit.encCode Boolean.encOp))
    (encList (encList encNat))).comp q1
  have qN := (fst encUnary (Circuit.encCode Boolean.encOp)).comp qNC
  have qCode := (snd encUnary (Circuit.encCode Boolean.encOp)).comp qNC
  have qSupps := (snd (encPair encUnary (Circuit.encCode Boolean.encOp))
    (encList (encList encNat))).comp q1
  have qJbin := unary_to_binary.comp qJ
  have qS := listGetDWithInput qSupps qJ []
  have qU := listGetDWithInput qS (const 0) 0
  have qV := listGetDWithInput qS (const 1) 0
  have mkEv (a b : Bool) :=
    let hass := computableInPolyTime_boolListOfAssign.comp
      (qN.prod (cons' (qU.prod (const a)) (cons' (qV.prod (const b)) (const []))))
    let hev := Circuits.computableInPolyTime_evalOutputs (σ := Boolean.signature)
      (eOp := Boolean.encOp) (eU := encBool) Boolean.interpretation false qCode
      ((bits_encList_polyTime encBool).1.comp hass)
    listGetDWithInput hev qJ false
  exact polyTime_congrN
    ((qJbin.prod (qU.prod qV)).prod
      (((mkEv false false).prod (mkEv false true)).prod
        ((mkEv true false).prod (mkEv true true)))) fun _ => rfl

private theorem computableInPolyTime_extractAllGate2 :
    ComputableInPolyTime extractAllGate2 (encMultiCircuit Boolean.encOp) (encList encGate2) := by
  have hview := computableInPolyTime_multiCircuit_view (σ := Boolean.signature) Boolean.encOp
  have hsupps := computableInPolyTime_outputSupportsCode (σ := Boolean.signature) Boolean.encOp
  have hm := hview.snd'.fst'
  have hnc := hview.fst'.prod hview.snd'.snd'
  have hpack := hm.prod (hnc.prod hsupps)
  have hM := fst encUnary (encPair (encPair encUnary (Circuit.encCode Boolean.encOp))
    (encList (encList encNat)))
  have hNCS := snd encUnary (encPair (encPair encUnary (Circuit.encCode Boolean.encOp))
    (encList (encList encNat)))
  have hbody : ComputableInPolyTime
      (fun q : (ℕ × ((ℕ × (List (Boolean.signature.Op × List ℕ) × List ℕ)) × List (List ℕ))) ×
          ℕ =>
        extractGate2 q.1.2.1.1 q.1.2.1.2 q.1.2.2 q.2)
      (encPair (encPair encUnary (encPair (encPair encUnary (Circuit.encCode Boolean.encOp))
        (encList (encList encNat)))) encUnary) encGate2 :=
    polyTime_congrN
      (computableInPolyTime_extractGate2Code.comp
        ((hNCS.comp (fst (encPair encUnary (encPair (encPair encUnary
          (Circuit.encCode Boolean.encOp)) (encList (encList encNat)))) encUnary)).prod
          (snd (encPair encUnary (encPair (encPair encUnary
            (Circuit.encCode Boolean.encOp)) (encList (encList encNat)))) encUnary)))
      fun _ => rfl
  have hmap := mapWithInput (f := fun p j => extractGate2 p.2.1.1 p.2.1.2 p.2.2 j)
    (range.comp hM) hbody
  exact polyTime_congrN (hmap.comp hpack) fun _ => rfl

private theorem computableInPolyTime_gateAllowed :
    ComputableInPolyTime (fun p : List (Option Bool) × Gate2 => gateAllowed p.1 p.2)
      (encPair (encList (encOption encBool)) encGate2)
      (encList (encPair (encPair encBool encBool) encBool)) := by
  let encP := encPair (encList (encOption encBool)) encGate2
  have pF : ComputableInPolyTime (fun p : List (Option Bool) × Gate2 => p.1)
      encP (encList (encOption encBool)) := fst _ _
  have pU : ComputableInPolyTime (fun p : List (Option Bool) × Gate2 => p.2.1.2.1)
      encP encNat := (fst _ _).comp ((snd _ _).comp ((fst _ _).comp (snd _ _)))
  have pV : ComputableInPolyTime (fun p : List (Option Bool) × Gate2 => p.2.1.2.2)
      encP encNat := (snd _ _).comp ((snd _ _).comp ((fst _ _).comp (snd _ _)))
  have pTT : ComputableInPolyTime (fun p : List (Option Bool) × Gate2 => p.2.2)
      encP encTT2 := (snd _ _).comp (snd _ _)
  have hflt : ComputableInPolyTime
      (fun p : List (Option Bool) × Gate2 =>
        allPairsBool.filter (pairConsistent p.1 p.2.1.2.1 p.2.1.2.2))
      encP (encList (encPair encBool encBool)) := by
    refine filterWithInput (const allPairsBool) ?_
    have q1 := fst encP (encPair encBool encBool)
    have q2 := snd encP (encPair encBool encBool)
    have qFu := listGetD_binary (encA := encOption encBool) (none : Option Bool)
      (pF.comp q1) (pU.comp q1)
    have qFv := listGetD_binary (encA := encOption encBool) (none : Option Bool)
      (pF.comp q1) (pV.comp q1)
    have qA := (fst encBool encBool).comp q2
    have qB := (snd encBool encBool).comp q2
    have h1 := optionElimWithInput
      (body := fun (q : (List (Option Bool) × Gate2) × (Bool × Bool)) (b : Bool) => b == q.2.1)
      qFu (const true) ((snd _ _).beq (qA.comp (fst _ _)))
    have h2 := optionElimWithInput
      (body := fun (q : (List (Option Bool) × Gate2) × (Bool × Bool)) (b : Bool) => b == q.2.2)
      qFv (const true) ((snd _ _).beq (qB.comp (fst _ _)))
    have h3 := ((pU.comp q1).beq (pV.comp q1)).ite (qA.beq qB) (const true)
    exact polyTime_congrN (bool_and' (bool_and' h1 h2) h3) fun _ => rfl
  refine mapWithInput hflt ?_
  exact (snd _ _).prod (computableInPolyTime_evalTT2.comp ((pTT.comp (fst _ _)).prod (snd _ _)))

private theorem computableInPolyTime_gateUnreachable :
    ComputableInPolyTime (fun p : List (Option Bool) × Gate2 => gateUnreachable p.1 p.2)
      (encPair (encList (encOption encBool)) encGate2) (encOption encBool) := by
  have hal := computableInPolyTime_gateAllowed
  have hhasF : ComputableInPolyTime
      (fun p : List (Option Bool) × Gate2 => (gateAllowed p.1 p.2).any fun r => r.2 == false)
      (encPair (encList (encOption encBool)) encGate2) encBool :=
    anyWithInput hal (((snd _ _).comp (snd _ _)).beq (const false))
  have hhasT : ComputableInPolyTime
      (fun p : List (Option Bool) × Gate2 => (gateAllowed p.1 p.2).any fun r => r.2 == true)
      (encPair (encList (encOption encBool)) encGate2) encBool :=
    anyWithInput hal (((snd _ _).comp (snd _ _)).beq (const true))
  exact polyTime_congrN
    ((bool_not.comp hhasF).ite (const (some false))
      ((bool_not.comp hhasT).ite (const (some true)) (const none))) fun _ => rfl

private theorem computableInPolyTime_gateForcing :
    ComputableInPolyTime (fun p : List (Option Bool) × Gate2 => gateForcing p.1 p.2)
      (encPair (encList (encOption encBool)) encGate2)
      (encOption (encPair encBool (encPair encNat encBool))) := by
  let encP := encPair (encList (encOption encBool)) encGate2
  let encC := encPair encBool (encPair encBool encBool)
  have pF : ComputableInPolyTime (fun p : List (Option Bool) × Gate2 => p.1)
      encP (encList (encOption encBool)) := fst _ _
  have pU : ComputableInPolyTime (fun p : List (Option Bool) × Gate2 => p.2.1.2.1)
      encP encNat := (fst _ _).comp ((snd _ _).comp ((fst _ _).comp (snd _ _)))
  have pV : ComputableInPolyTime (fun p : List (Option Bool) × Gate2 => p.2.1.2.2)
      encP encNat := (snd _ _).comp ((snd _ _).comp ((fst _ _).comp (snd _ _)))
  have hfind : ComputableInPolyTime
      (fun p : List (Option Bool) × Gate2 =>
        forcingCands.find? fun c =>
          let varIdx := if c.2.1 then p.2.1.2.1 else p.2.1.2.2
          (p.1.getD varIdx none).isNone &&
            (gateAllowed p.1 p.2).all fun r =>
              if r.2 == c.1 then (if c.2.1 then r.1.1 else r.1.2) == c.2.2 else true)
      encP (encOption encC) := by
    refine findWithInput (const forcingCands) ?_
    let encQ := encPair encP encC
    have q1 := fst encP encC
    have q2 := snd encP encC
    have qOut := (fst encBool (encPair encBool encBool)).comp q2
    have qIsF := (fst encBool encBool).comp ((snd encBool (encPair encBool encBool)).comp q2)
    have qVal := (snd encBool encBool).comp ((snd encBool (encPair encBool encBool)).comp q2)
    have qVar := qIsF.ite (pU.comp q1) (pV.comp q1)
    have hnone : ComputableInPolyTime
        (fun q : (List (Option Bool) × Gate2) × (Bool × (Bool × Bool)) =>
          (q.1.1.getD (if q.2.2.1 then q.1.2.1.2.1 else q.1.2.1.2.2) none).isNone)
        encQ encBool :=
      polyTime_congrN
        (bool_not.comp (optionIsSome
          (listGetD_binary (encA := encOption encBool) (none : Option Bool) (pF.comp q1) qVar)))
        fun q => by
          dsimp only [Function.comp_def]
          cases q.1.1.getD (if q.2.2.1 then q.1.2.1.2.1 else q.1.2.1.2.2) none <;> rfl
    have hall : ComputableInPolyTime
        (fun q : (List (Option Bool) × Gate2) × (Bool × (Bool × Bool)) =>
          (gateAllowed q.1.1 q.1.2).all fun r =>
            if r.2 == q.2.1 then (if q.2.2.1 then r.1.1 else r.1.2) == q.2.2.2 else true)
        encQ encBool := by
      have hpred : ComputableInPolyTime
          (fun r : ((List (Option Bool) × Gate2) × (Bool × (Bool × Bool))) ×
              ((Bool × Bool) × Bool) =>
            if r.2.2 == r.1.2.1 then
              (if r.1.2.2.1 then r.2.1.1 else r.2.1.2) == r.1.2.2.2
            else true)
          (encPair (encPair encP encC) (encPair (encPair encBool encBool) encBool)) encBool := by
        have r1 := fst (encPair encP encC) (encPair (encPair encBool encBool) encBool)
        have r2 := snd (encPair encP encC) (encPair (encPair encBool encBool) encBool)
        have rOut := (snd (encPair encBool encBool) encBool).comp r2
        have rIn1 := (fst encBool encBool).comp ((fst (encPair encBool encBool) encBool).comp r2)
        have rIn2 := (snd encBool encBool).comp ((fst (encPair encBool encBool) encBool).comp r2)
        exact polyTime_congrN
          ((rOut.beq (qOut.comp r1)).ite
            (((qIsF.comp r1).ite rIn1 rIn2).beq (qVal.comp r1)) (const true)) fun _ => rfl
      exact polyTime_congrN
        (allWith hpred (id' (encIn := encPair encP encC))
          (computableInPolyTime_gateAllowed.comp q1)) fun _ => rfl
    exact polyTime_congrN (bool_and' hnone hall) fun _ => rfl
  refine polyTime_congrN
    (optionMapWithInput
      (f := fun (p : List (Option Bool) × Gate2) (c : Bool × (Bool × Bool)) =>
        (c.1, (if c.2.1 then p.2.1.2.1 else p.2.1.2.2, c.2.2))) hfind ?_) fun _ => rfl
  have r1 := fst encP encC
  have r2 := snd encP encC
  have rOut := (fst encBool (encPair encBool encBool)).comp r2
  have rIsF := (fst encBool encBool).comp ((snd encBool (encPair encBool encBool)).comp r2)
  have rVal := (snd encBool encBool).comp ((snd encBool (encPair encBool encBool)).comp r2)
  exact rOut.prod ((rIsF.ite (pU.comp r1) (pV.comp r1)).prod rVal)

private def nc2StepBr1 (st : NC2State) (g : Gate2) : NC2State :=
  let b := (gateUnreachable st.1.1 g).getD false
  let active' := st.1.2.filter fun h => h.1.1 != g.1.1
  ((st.1.1, active'), ((g.1.1, b) :: st.2.1, true))

private def nc2StepBr2 (st : NC2State) (g : Gate2) : NC2State :=
  let f := (gateForcing st.1.1 g).getD (false, (0, false))
  let fixed' := (List.range st.1.1.length).map fun i =>
    if i == f.2.1 then some f.2.2 else st.1.1.getD i none
  let active' := st.1.2.filter fun h => h.1.1 != g.1.1
  ((fixed', active'), ((g.1.1, f.1) :: st.2.1, false))

private theorem computableInPolyTime_nc2StepBr1 :
    ComputableInPolyTime (fun p : NC2State × Gate2 => nc2StepBr1 p.1 p.2)
      (encPair encNC2State encGate2) encNC2State := by
  have p1 := fst encNC2State encGate2
  have p2 := snd encNC2State encGate2
  have pJ := poly_nc2_gJ.comp p2
  have pB := optionGetDWithInput
    (computableInPolyTime_gateUnreachable.comp ((poly_nc2_sF.comp p1).prod p2)) (const false)
  have hpred : ComputableInPolyTime
      (fun q : (NC2State × Gate2) × Gate2 => q.2.1.1 != q.1.2.1.1)
      (encPair (encPair encNC2State encGate2) encGate2) encBool :=
    polyTime_congrN
      (bool_not.comp ((poly_nc2_gJ.comp (snd (encPair encNC2State encGate2) encGate2)).beq
        (pJ.comp (fst (encPair encNC2State encGate2) encGate2)))) fun _ => rfl
  have pAct' := filterWithInput (test := fun p h => h.1.1 != p.2.1.1) (poly_nc2_sA.comp p1) hpred
  exact polyTime_congrN
    (((poly_nc2_sF.comp p1).prod pAct').prod ((cons' (pJ.prod pB) (poly_nc2_sO.comp p1)).prod
      (const true)))
    fun _ => rfl

private def nc2ApplyForcing (st : NC2State) (g : Gate2) (f : Bool × (ℕ × Bool)) : NC2State :=
  let fixed' := (List.range st.1.1.length).map fun i =>
    if i == f.2.1 then some f.2.2 else st.1.1.getD i none
  let active' := st.1.2.filter fun h => h.1.1 != g.1.1
  ((fixed', active'), ((g.1.1, f.1) :: st.2.1, false))

private theorem computableInPolyTime_nc2ApplyForcing :
    ComputableInPolyTime
      (fun p : (NC2State × Gate2) × (Bool × (ℕ × Bool)) => nc2ApplyForcing p.1.1 p.1.2 p.2)
      (encPair (encPair encNC2State encGate2) (encPair encBool (encPair encNat encBool)))
      encNC2State := by
  have h1 := fst (encPair encNC2State encGate2) (encPair encBool (encPair encNat encBool))
  have h2 := snd (encPair encNC2State encGate2) (encPair encBool (encPair encNat encBool))
  have pSt := (fst encNC2State encGate2).comp h1
  have pG := (snd encNC2State encGate2).comp h1
  have sF := poly_nc2_sF
  have sA := poly_nc2_sA
  have sO := poly_nc2_sO
  have gJ := poly_nc2_gJ
  have pJ := gJ.comp pG
  have pFout := (fst encBool (encPair encNat encBool)).comp h2
  have pFvar := (fst encNat encBool).comp ((snd encBool (encPair encNat encBool)).comp h2)
  have pFval := (snd encNat encBool).comp ((snd encBool (encPair encNat encBool)).comp h2)
  have q1 := fst (encPair (encPair encNC2State encGate2)
    (encPair encBool (encPair encNat encBool))) encUnary
  have q2 := snd (encPair (encPair encNC2State encGate2)
    (encPair encBool (encPair encNat encBool))) encUnary
  have hfixBody : ComputableInPolyTime
      (fun q : ((NC2State × Gate2) × (Bool × (ℕ × Bool))) × ℕ =>
        if q.2 == q.1.2.2.1 then some q.1.2.2.2 else q.1.1.1.1.1.getD q.2 none)
      (encPair (encPair (encPair encNC2State encGate2)
        (encPair encBool (encPair encNat encBool))) encUnary) (encOption encBool) :=
    polyTime_congrN
      (((unary_to_binary.comp q2).beq (pFvar.comp q1)).ite
        ((optionSome encBool).comp (pFval.comp q1))
        (listGetDWithInput ((sF.comp pSt).comp q1) q2 (none : Option Bool)))
      fun _ => rfl
  have pFix' := mapWithInput
    (f := fun (p : (NC2State × Gate2) × (Bool × (ℕ × Bool))) (i : ℕ) =>
      if i == p.2.2.1 then some p.2.2.2 else p.1.1.1.1.getD i none)
    (range.comp ((length_list (encOption encBool)).comp (sF.comp pSt))) hfixBody
  have hpred : ComputableInPolyTime
      (fun q : ((NC2State × Gate2) × (Bool × (ℕ × Bool))) × Gate2 => q.2.1.1 != q.1.1.2.1.1)
      (encPair (encPair (encPair encNC2State encGate2)
        (encPair encBool (encPair encNat encBool))) encGate2) encBool :=
    polyTime_congrN
      (bool_not.comp ((gJ.comp (snd (encPair (encPair encNC2State encGate2)
        (encPair encBool (encPair encNat encBool))) encGate2)).beq
        (pJ.comp (fst (encPair (encPair encNC2State encGate2)
          (encPair encBool (encPair encNat encBool))) encGate2)))) fun _ => rfl
  have pAct' := filterWithInput (test := fun p h => h.1.1 != p.1.2.1.1) (sA.comp pSt) hpred
  exact polyTime_congrN
    ((pFix'.prod pAct').prod ((cons' (pJ.prod pFout) (sO.comp pSt)).prod (const false)))
    fun _ => rfl

private theorem computableInPolyTime_nc2StepBr2 :
    ComputableInPolyTime (fun p : NC2State × Gate2 => nc2StepBr2 p.1 p.2)
      (encPair encNC2State encGate2) encNC2State := by
  have p1 := fst encNC2State encGate2
  have p2 := snd encNC2State encGate2
  have sF : ComputableInPolyTime (fun st : NC2State => st.1.1)
      encNC2State (encList (encOption encBool)) := (fst _ _).comp (fst _ _)
  have pF := optionGetDWithInput
    (computableInPolyTime_gateForcing.comp ((sF.comp p1).prod p2)) (const (false, (0, false)))
  exact polyTime_congrN
    (computableInPolyTime_nc2ApplyForcing.comp
      ((id' (encIn := encPair encNC2State encGate2)).prod pF))
    fun _ => rfl

private theorem computableInPolyTime_nc2Step :
    ComputableInPolyTime nc2Step encNC2State encNC2State := by
  have sF : ComputableInPolyTime (fun st : NC2State => st.1.1)
      encNC2State (encList (encOption encBool)) := (fst _ _).comp (fst _ _)
  have sA : ComputableInPolyTime (fun st : NC2State => st.1.2)
      encNC2State (encList encGate2) := (snd _ _).comp (fst _ _)
  have sD : ComputableInPolyTime (fun st : NC2State => st.2.2)
      encNC2State encBool := (snd _ _).comp (snd _ _)
  have hfind1 : ComputableInPolyTime
      (fun st : NC2State => st.1.2.find? fun g => (gateUnreachable st.1.1 g).isSome)
      encNC2State (encOption encGate2) := by
    refine findWithInput sA ?_
    exact optionIsSome
      (computableInPolyTime_gateUnreachable.comp ((sF.comp (fst _ _)).prod (snd _ _)))
  have hfind2 : ComputableInPolyTime
      (fun st : NC2State => st.1.2.find? fun g => (gateForcing st.1.1 g).isSome)
      encNC2State (encOption encGate2) := by
    refine findWithInput sA ?_
    exact optionIsSome
      (computableInPolyTime_gateForcing.comp ((sF.comp (fst _ _)).prod (snd _ _)))
  have hinner := optionElimWithInput (body := nc2StepBr2) hfind2 (id' (encIn := encNC2State))
    computableInPolyTime_nc2StepBr2
  have houter := optionElimWithInput (body := nc2StepBr1) hfind1 hinner
    computableInPolyTime_nc2StepBr1
  exact polyTime_congrN (sD.ite (id' (encIn := encNC2State)) houter) fun st => by
    cases hd : st.2.2 with
    | true => rw [nc2Step_of_done hd]; rfl
    | false =>
      rw [nc2Step_of_not_done hd]
      cases st.1.2.find? fun g => (gateUnreachable st.1.1 g).isSome with
      | some g => rfl
      | none =>
        cases st.1.2.find? fun g => (gateForcing st.1.1 g).isSome with
        | some g => rfl
        | none => rfl

private theorem computableInPolyTime_sameUnorderedPair :
    ComputableInPolyTime (fun p : (ℕ × ℕ) × (ℕ × ℕ) => sameUnorderedPair p.1.1 p.1.2 p.2.1 p.2.2)
      (encPair (encPair encNat encNat) (encPair encNat encNat)) encBool := by
  let encNN := encPair encNat encNat
  have u1 := (fst encNat encNat).comp (fst encNN encNN)
  have v1 := (snd encNat encNat).comp (fst encNN encNN)
  have u2 := (fst encNat encNat).comp (snd encNN encNN)
  have v2 := (snd encNat encNat).comp (snd encNN encNN)
  exact bool_or' (bool_and' (u1.beq u2) (v1.beq v2)) (bool_and' (u1.beq v2) (v1.beq u2))

private theorem computableInPolyTime_nc2FinishAssign :
    ComputableInPolyTime nc2FinishAssign encNC2State (encList (encPair encNat encBool)) := by
  have sF := poly_nc2_sF
  have sA := poly_nc2_sA
  have sO := poly_nc2_sO
  have sD : ComputableInPolyTime (fun st : NC2State => st.2.2)
      encNC2State encBool := (snd _ _).comp (snd _ _)
  have gJ := poly_nc2_gJ
  have gUV : ComputableInPolyTime (fun g : Gate2 => g.1.2) encGate2 (encPair encNat encNat) :=
    (snd _ _).comp (fst _ _)
  have gPol : ComputableInPolyTime (fun g : Gate2 => g.2.1.1) encGate2 encBool :=
    (fst _ _).comp ((fst _ _).comp (snd _ _))
  have hparOpt : ComputableInPolyTime
      (fun st : NC2State => st.1.2.findSome? fun g₁ =>
        (st.1.2.find? fun g₂ =>
          g₁.1.1 != g₂.1.1 &&
            sameUnorderedPair g₁.1.2.1 g₁.1.2.2 g₂.1.2.1 g₂.1.2.2).map fun g₂ => (g₁, g₂))
      encNC2State (encOption (encPair encGate2 encGate2)) := by
    refine findSomeWithInput sA ?_
    have p1 := fst encNC2State encGate2
    have p2 := snd encNC2State encGate2
    have hf2 : ComputableInPolyTime
        (fun p : NC2State × Gate2 =>
          p.1.1.2.find? fun g₂ =>
            p.2.1.1 != g₂.1.1 &&
              sameUnorderedPair p.2.1.2.1 p.2.1.2.2 g₂.1.2.1 g₂.1.2.2)
        (encPair encNC2State encGate2) (encOption encGate2) := by
      refine findWithInput (sA.comp p1) ?_
      have q1 := fst (encPair encNC2State encGate2) encGate2
      have q2 := snd (encPair encNC2State encGate2) encGate2
      exact bool_and'
        (bool_not.comp ((gJ.comp (p2.comp q1)).beq (gJ.comp q2)))
        (computableInPolyTime_sameUnorderedPair.comp
          ((gUV.comp (p2.comp q1)).prod (gUV.comp q2)))
    exact polyTime_congrN
      (optionMapWithInput (f := fun (p : NC2State × Gate2) (g₂ : Gate2) => (p.2, g₂)) hf2
        ((p2.comp (fst _ _)).prod (snd _ _))) fun _ => rfl
  have hfree : ComputableInPolyTime
      (fun st : NC2State =>
        (List.range st.1.1.length).filter fun i => (st.1.1.getD i none).isNone)
      encNC2State (encList encNat) := by
    have hflt : ComputableInPolyTime
        (fun st : NC2State =>
          (List.range st.1.1.length).filter fun i => (st.1.1.getD i none).isNone)
        encNC2State (encList encUnary) := by
      refine filterWithInput (range.comp ((length_list (encOption encBool)).comp sF)) ?_
      exact polyTime_congrN
        (bool_not.comp (optionIsSome
          (listGetDWithInput (sF.comp (fst _ _)) (snd _ _) (none : Option Bool))))
        fun q => by
          dsimp only [Function.comp_def]
          cases q.1.1.1.getD q.2 none <;> rfl
    exact polyTime_congrN ((map unary_to_binary).comp hflt) fun st => by simp
  have hcycOpt : ComputableInPolyTime
      (fun st : NC2State =>
        let freeVerts := (List.range st.1.1.length).filter fun i => (st.1.1.getD i none).isNone
        st.1.2.findSome? fun g =>
          let rest := st.1.2.filter fun h => h.1.1 != g.1.1
          let edges : List WEdge := rest.map fun h => (h.1.2.1, (h.1.2.2, true))
          (bfsPath freeVerts edges [g.1.2.1] [g.1.2.2]).map fun path => (g, path))
      encNC2State (encOption (encPair encGate2 (encList encNat))) := by
    refine findSomeWithInput sA ?_
    have p1 := fst encNC2State encGate2
    have p2 := snd encNC2State encGate2
    have pRest : ComputableInPolyTime
        (fun p : NC2State × Gate2 => p.1.1.2.filter fun h => h.1.1 != p.2.1.1)
        (encPair encNC2State encGate2) (encList encGate2) := by
      refine filterWithInput (sA.comp p1) ?_
      exact bool_not.comp ((gJ.comp (snd _ _)).beq ((gJ.comp p2).comp (fst _ _)))
    have pEdges : ComputableInPolyTime
        (fun p : NC2State × Gate2 =>
          (p.1.1.2.filter fun h => h.1.1 != p.2.1.1).map fun h => (h.1.2.1, (h.1.2.2, true)))
        (encPair encNC2State encGate2) (encList encWEdge) :=
      (map (((fst _ _).comp gUV).prod (((snd _ _).comp gUV).prod (const true)))).comp pRest
    have pBfs : ComputableInPolyTime
        (fun p : NC2State × Gate2 =>
          let freeVerts := (List.range p.1.1.1.length).filter fun i => (p.1.1.1.getD i none).isNone
          let rest := p.1.1.2.filter fun h => h.1.1 != p.2.1.1
          let edges : List WEdge := rest.map fun h => (h.1.2.1, (h.1.2.2, true))
          bfsPath freeVerts edges [p.2.1.2.1] [p.2.1.2.2])
        (encPair encNC2State encGate2) (encOption (encList encNat)) :=
      polyTime_congrN
        (computableInPolyTime_bfsPath.comp
          (((hfree.comp p1).prod pEdges).prod
            ((cons' ((fst _ _).comp (gUV.comp p2)) (const [])).prod
              (cons' ((snd _ _).comp (gUV.comp p2)) (const []))))) fun _ => rfl
    exact polyTime_congrN
      (optionMapWithInput
        (f := fun (p : NC2State × Gate2) (path : List ℕ) => (p.2, path)) pBfs
        ((p2.comp (fst _ _)).prod (snd _ _))) fun _ => rfl
  have hcycSome : ComputableInPolyTime
      (fun p : NC2State × (Gate2 × List ℕ) =>
        let g := p.2.1
        let path := p.2.2
        let rest := p.1.1.2.filter fun h => h.1.1 != g.1.1
        let pathGates := (pathAdjPairs path).filterMap fun ab =>
          rest.find? fun h => sameUnorderedPair h.1.2.1 h.1.2.2 ab.1 ab.2
        let totalFlip := pathGates.foldl (fun acc h => acc != h.2.1.1) false
        let forcedVal := evalTT2 g.2 false totalFlip
        let pathAssign := pathGates.map fun h => (h.1.1, false)
        ((g.1.1, !forcedVal) :: pathAssign) ++ p.1.2.1)
      (encPair encNC2State (encPair encGate2 (encList encNat)))
      (encList (encPair encNat encBool)) := by
    let encP := encPair encNC2State (encPair encGate2 (encList encNat))
    have p1 := fst encNC2State (encPair encGate2 (encList encNat))
    have pG := (fst encGate2 (encList encNat)).comp
      (snd encNC2State (encPair encGate2 (encList encNat)))
    have pPath := (snd encGate2 (encList encNat)).comp
      (snd encNC2State (encPair encGate2 (encList encNat)))
    have pRest : ComputableInPolyTime
        (fun p : NC2State × (Gate2 × List ℕ) => p.1.1.2.filter fun h => h.1.1 != p.2.1.1.1)
        encP (encList encGate2) := by
      refine filterWithInput (sA.comp p1) ?_
      exact bool_not.comp ((gJ.comp (snd _ _)).beq ((gJ.comp pG).comp (fst _ _)))
    have pAdj : ComputableInPolyTime
        (fun p : NC2State × (Gate2 × List ℕ) => pathAdjPairs p.2.2)
        encP (encList (encPair encNat encNat)) :=
      computableInPolyTime_pathAdjPairs.comp pPath
    have pGates : ComputableInPolyTime
        (fun p : NC2State × (Gate2 × List ℕ) =>
          (pathAdjPairs p.2.2).filterMap fun ab =>
            (p.1.1.2.filter fun h => h.1.1 != p.2.1.1.1).find? fun h =>
              sameUnorderedPair h.1.2.1 h.1.2.2 ab.1 ab.2)
        encP (encList encGate2) := by
      have hfm : ComputableInPolyTime
          (fun p : NC2State × (Gate2 × List ℕ) =>
            (pathAdjPairs p.2.2).flatMap fun ab =>
              ((p.1.1.2.filter fun h => h.1.1 != p.2.1.1.1).find? fun h =>
                sameUnorderedPair h.1.2.1 h.1.2.2 ab.1 ab.2).elim [] fun h => [h])
          encP (encList encGate2) := by
        refine flatMapWithInput pAdj ?_
        have hfd : ComputableInPolyTime
            (fun q : (NC2State × (Gate2 × List ℕ)) × (ℕ × ℕ) =>
              (q.1.1.1.2.filter fun h => h.1.1 != q.1.2.1.1.1).find? fun h =>
                sameUnorderedPair h.1.2.1 h.1.2.2 q.2.1 q.2.2)
            (encPair encP (encPair encNat encNat)) (encOption encGate2) := by
          refine findWithInput (pRest.comp (fst _ _)) ?_
          exact computableInPolyTime_sameUnorderedPair.comp
            ((gUV.comp (snd _ _)).prod ((snd _ _).comp (fst _ _)))
        exact optionElimWithInput
          (body := fun (_ : (NC2State × (Gate2 × List ℕ)) × (ℕ × ℕ)) (h : Gate2) => [h])
          hfd (const []) (cons' (snd _ _) (const []))
      exact polyTime_congrN hfm fun p => by
        clear hfm
        induction pathAdjPairs p.2.2 with
        | nil => rfl
        | cons ab t ih =>
          simp only [List.filterMap_cons, List.flatMap_cons, ih]
          cases (p.1.1.2.filter fun h => h.1.1 != p.2.1.1.1).find?
            (fun h => sameUnorderedPair h.1.2.1 h.1.2.2 ab.1 ab.2) <;> simp
    have pFlip : ComputableInPolyTime
        (fun p : NC2State × (Gate2 × List ℕ) =>
          ((pathAdjPairs p.2.2).filterMap fun ab =>
            (p.1.1.2.filter fun h => h.1.1 != p.2.1.1.1).find? fun h =>
              sameUnorderedPair h.1.2.1 h.1.2.2 ab.1 ab.2).foldl
            (fun acc h => acc != h.2.1.1) false) encP encBool := by
      refine foldl' pGates (const false)
        (bool_not.comp ((fst encBool encGate2).beq (gPol.comp (snd encBool encGate2))))
        (B := fun _ => 1) (PolyBounded.of_forall_le 1 0 fun _ => by simp)
        fun _ _ _ => by simp only [encBool_apply, List.length_singleton, le_refl]
    have pForced := computableInPolyTime_evalTT2.comp
      (((snd _ encTT2).comp pG).prod ((const false).prod pFlip))
    have pAssign := (map (gJ.prod (const (encOut := encBool) false))).comp pGates
    exact polyTime_congrN
      ((listAppend (encPair encNat encBool)).comp
        ((cons' ((gJ.comp pG).prod (bool_not.comp pForced)) pAssign).prod (sO.comp p1)))
      fun _ => rfl
  have hcycBranch := optionElimWithInput
    (body := fun (st : NC2State) (gp : Gate2 × List ℕ) =>
      let g := gp.1
      let path := gp.2
      let rest := st.1.2.filter fun h => h.1.1 != g.1.1
      let pathGates := (pathAdjPairs path).filterMap fun ab =>
        rest.find? fun h => sameUnorderedPair h.1.2.1 h.1.2.2 ab.1 ab.2
      let totalFlip := pathGates.foldl (fun acc h => acc != h.2.1.1) false
      let forcedVal := evalTT2 g.2 false totalFlip
      let pathAssign := pathGates.map fun h => (h.1.1, false)
      ((g.1.1, !forcedVal) :: pathAssign) ++ st.2.1) hcycOpt sO hcycSome
  have hparSome : ComputableInPolyTime
      (fun p : NC2State × (Gate2 × Gate2) =>
        if p.2.1.2.1.1 == p.2.2.2.1.1 then
          (p.2.1.1.1, false) :: (p.2.2.1.1, true) :: p.1.2.1
        else
          (p.2.1.1.1, false) :: (p.2.2.1.1, false) :: p.1.2.1)
      (encPair encNC2State (encPair encGate2 encGate2)) (encList (encPair encNat encBool)) := by
    have p1 := fst encNC2State (encPair encGate2 encGate2)
    have pG1 := (fst encGate2 encGate2).comp (snd encNC2State (encPair encGate2 encGate2))
    have pG2 := (snd encGate2 encGate2).comp (snd encNC2State (encPair encGate2 encGate2))
    have hcond := (gPol.comp pG1).beq (gPol.comp pG2)
    have hbrT := cons' ((gJ.comp pG1).prod (const false))
      (cons' ((gJ.comp pG2).prod (const true)) (sO.comp p1))
    have hbrF := cons' ((gJ.comp pG1).prod (const false))
      (cons' ((gJ.comp pG2).prod (const false)) (sO.comp p1))
    exact polyTime_congrN (hcond.ite hbrT hbrF) fun _ => rfl
  have hparBranch := optionElimWithInput
    (body := fun (st : NC2State) (gp : Gate2 × Gate2) =>
      if gp.1.2.1.1 == gp.2.2.1.1 then
        (gp.1.1.1, false) :: (gp.2.1.1, true) :: st.2.1
      else
        (gp.1.1.1, false) :: (gp.2.1.1, false) :: st.2.1) hparOpt hcycBranch hparSome
  exact polyTime_congrN (sD.ite sO hparBranch) fun st => by
    cases hd : st.2.2 with
    | true => rw [nc2FinishAssign_of_done hd]; rfl
    | false =>
      rw [nc2FinishAssign_of_not_done hd]
      cases st.1.2.findSome? (fun g₁ =>
          (st.1.2.find? fun g₂ =>
            g₁.1.1 != g₂.1.1 &&
              sameUnorderedPair g₁.1.2.1 g₁.1.2.2 g₂.1.2.1 g₂.1.2.2).map fun g₂ => (g₁, g₂)) with
      | some gp => rfl
      | none =>
        have hcyc_eq : ∀ o : Option (Gate2 × List ℕ),
            (match o with
            | none => st.2.1
            | some (g, path) =>
              let rest := st.1.2.filter fun h => h.1.1 != g.1.1
              let pathGates := (pathAdjPairs path).filterMap fun ab =>
                rest.find? fun h => sameUnorderedPair h.1.2.1 h.1.2.2 ab.1 ab.2
              let totalFlip := pathGates.foldl (fun acc h => acc != h.2.1.1) false
              (g.1.1, !evalTT2 g.2 false totalFlip) ::
                pathGates.map (fun h => (h.1.1, false)) ++ st.2.1) =
            o.elim st.2.1 (fun gp =>
              let g := gp.1; let path := gp.2
              let rest := st.1.2.filter fun h => h.1.1 != g.1.1
              let pathGates := (pathAdjPairs path).filterMap fun ab =>
                rest.find? fun h => sameUnorderedPair h.1.2.1 h.1.2.2 ab.1 ab.2
              let totalFlip := pathGates.foldl (fun acc h => acc != h.2.1.1) false
              (g.1.1, !evalTT2 g.2 false totalFlip) ::
                pathGates.map (fun h => (h.1.1, false)) ++ st.2.1) := fun o => by cases o <;> rfl
        exact hcyc_eq _

private theorem computableInPolyTime_nc2RunLoop :
    ComputableInPolyTime (fun p : ℕ × NC2State => nc2Step^[p.1] p.2)
      (encPair encUnary encNC2State) encNC2State := by
  have h1 := fst encUnary encNC2State
  have h2 := snd encUnary encNC2State
  have hstep : ComputableInPolyTime (fun q : (ℕ × NC2State) × NC2State => nc2Step q.2)
      (encPair (encPair encUnary encNC2State) encNC2State) encNC2State :=
    polyTime_congrN
      (computableInPolyTime_nc2Step.comp (snd (encPair encUnary encNC2State) encNC2State))
      fun _ => rfl
  refine (iterateWith_spec
    (step := fun (_ : ℕ × NC2State) (st : NC2State) => nc2Step st)
    (id' (encIn := encPair encUnary encNC2State)) h1 h2 hstep
    (fun p k st =>
      st.1.1.length = p.2.1.1.length ∧
      st.1.2.length ≤ p.2.1.2.length ∧
      st.2.1.length ≤ p.2.2.1.length + k ∧
      (∀ g ∈ st.1.2, g ∈ p.2.1.2) ∧
      (∀ x ∈ st.2.1, x ∈ p.2.2.1 ∨ ∃ g ∈ p.2.1.2, x.1 = g.1.1))
    (fun p => ⟨rfl, le_rfl, by omega, fun _ h => h, fun _ h => Or.inl h⟩)
    (fun p k st _ hinv => by
      obtain ⟨hfl, hal, hol, hsub, hout⟩ := hinv
      cases hd : st.2.2 with
      | true => rw [nc2Step_of_done hd]; exact ⟨hfl, hal, by omega, hsub, hout⟩
      | false =>
        rw [nc2Step_of_not_done hd]
        cases h1 : st.1.2.find? fun g => (gateUnreachable st.1.1 g).isSome with
        | some g =>
          dsimp only
          have hgm := List.mem_of_find?_eq_some h1
          refine ⟨hfl, (List.length_filter_le _ _).trans hal, by simp; omega,
            fun h hh => hsub h (List.mem_filter.mp hh).1, fun x hx => ?_⟩
          simp only [List.mem_cons] at hx
          rcases hx with rfl | hx
          · exact Or.inr ⟨g, hsub g hgm, rfl⟩
          · exact hout x hx
        | none =>
          cases h2 : st.1.2.find? fun g => (gateForcing st.1.1 g).isSome with
          | none => dsimp only; exact ⟨hfl, hal, by omega, hsub, hout⟩
          | some g =>
            dsimp only
            have hgm := List.mem_of_find?_eq_some h2
            refine ⟨by simp [hfl], (List.length_filter_le _ _).trans hal, by simp; omega,
              fun h hh => hsub h (List.mem_filter.mp hh).1, fun x hx => ?_⟩
            simp only [List.mem_cons] at hx
            rcases hx with rfl | hx
            · exact Or.inr ⟨g, hsub g hgm, rfl⟩
            · exact hout x hx)
    (size := fun p => 128 * ((encPair encUnary encNC2State p).length + 1) ^ 3)
    (PolyBounded.of_forall_le 128 3 fun _ => le_rfl)
    (fun p k st hk hinv => by
      obtain ⟨hfl, hal, hol, hsub, hout⟩ := hinv
      set L := (encPair encUnary encNC2State p).length
      have hp_eq := length_encPair (enc₁ := encUnary) (enc₂ := encNC2State) p
      have hp1 : p.1 ≤ L := by
        have hlen : (encUnary p.1).length = p.1 := List.length_replicate
        change L = _ at hp_eq; omega
      have hp2_le : (encNC2State p.2).length ≤ L := by change L = _ at hp_eq; omega
      have hF0_enc : (encList (encOption encBool) p.2.1.1).length ≤ L := by
        have h := hp2_le; simp only [encNC2State, length_encPair] at h; omega
      have hA0_enc : (encList encGate2 p.2.1.2).length ≤ L := by
        have h := hp2_le; simp only [encNC2State, length_encPair] at h; omega
      have hO0_enc : (encList (encPair encNat encBool) p.2.2.1).length ≤ L := by
        have h := hp2_le; simp only [encNC2State, length_encPair] at h; omega
      have hF0_len : p.2.1.1.length ≤ L :=
        (SizedListEncoding.length_le (encA := encOption encBool) p.2.1.1).trans hF0_enc
      have hA0_len : p.2.1.2.length ≤ L :=
        (SizedListEncoding.length_le (encA := encGate2) p.2.1.2).trans hA0_enc
      have hO0_len : p.2.2.1.length ≤ L :=
        (SizedListEncoding.length_le (encA := encPair encNat encBool) p.2.2.1).trans hO0_enc
      have hF_enc : (encList (encOption encBool) st.1.1).length ≤ 7 * L := by
        have h1 := length_encList_le (encOption encBool) st.1.1 (b := 3) (fun o _ => by
          cases o
          · simp [encOption_none]
          · simp [encOption_some, encBool_apply])
        rw [hfl] at h1; omega
      have hA_enc : (encList encGate2 st.1.2).length ≤ L * (2 * L + 1) := by
        have h1 := length_encList_le encGate2 st.1.2 (b := L) (fun g hg =>
          (SizedListEncoding.length_elem_le (encA := encGate2) p.2.1.2 g (hsub g hg)).trans
            hA0_enc)
        exact h1.trans (Nat.mul_le_mul_right _ (hal.trans hA0_len))
      have hO_enc : (encList (encPair encNat encBool) st.2.1).length ≤
          (2 * L) * (2 * (L + 3) + 1) := by
        have h1 := length_encList_le (encPair encNat encBool) st.2.1 (b := L + 3) (fun x hx => by
          rcases hout x hx with hx0 | ⟨g, hg, hxg⟩
          · exact ((SizedListEncoding.length_elem_le (encA := encPair encNat encBool)
              p.2.2.1 x hx0).trans hO0_enc).trans (by omega)
          · have hgL : (encGate2 g).length ≤ L :=
              (SizedListEncoding.length_elem_le (encA := encGate2) p.2.1.2 g hg).trans hA0_enc
            have hnat : 2 * (encNat x.1).length ≤ L := by
              rw [hxg]; simp only [encGate2, length_encPair] at hgL; omega
            simp only [length_encPair, encBool_apply, List.length_singleton]; omega)
        exact h1.trans (Nat.mul_le_mul_right _ (by omega))
      simp only [encNC2State, length_encPair, encBool_apply, List.length_singleton]
      nlinarith [sq_nonneg L])).1

/-- Polynomial-time computability of `solveNC02Avoid`. -/
theorem computableInPolyTime_solveNC02Avoid :
    ComputableInPolyTime solveNC02Avoid (encMultiCircuit Boolean.encOp) encBits := by
  have hview := computableInPolyTime_multiCircuit_view (σ := Boolean.signature) Boolean.encOp
  have hn := hview.fst'
  have hm := hview.snd'.fst'
  have hinit : ComputableInPolyTime
      (fun c : MultiBooleanCircuit =>
        ((List.replicate c.1 (none : Option Bool), extractAllGate2 c), ([], false)))
      (encMultiCircuit Boolean.encOp) encNC2State :=
    polyTime_congrN
      (((ComputableInPolyTime.replicate hn (const none)).prod
        computableInPolyTime_extractAllGate2).prod ((const []).prod (const false)))
      fun _ => rfl
  have hloop : ComputableInPolyTime
      (fun c : MultiBooleanCircuit =>
        nc2Step^[c.2.1] ((List.replicate c.1 none, extractAllGate2 c), ([], false)))
      (encMultiCircuit Boolean.encOp) encNC2State :=
    polyTime_congrN (computableInPolyTime_nc2RunLoop.comp (hm.prod hinit)) fun _ => rfl
  have hmain := computableInPolyTime_boolListOfAssign.comp
    (hm.prod (computableInPolyTime_nc2FinishAssign.comp hloop))
  have hbf := computableInPolyTime_bruteForceAvoid Boolean.encOp 1 Boolean.interpretation
  exact polyTime_congrN ((hn.beq (const 0)).ite hbf hmain) fun _ => rfl

/-- **Proposition (`prop:nc02-alternate-proof`)**: Deterministic polynomial-time (`FP`) algorithm
solving `NC⁰₂-Avoid` for all De Morgan Boolean circuits with `m > n` and every output depending on
at most `2` inputs. -/
theorem prop_nc02_alternate_proof :
    SolvesAvoidOn (fun c => c.1 < c.2.1 ∧ IsNC0 2 c.2.2)
      Boolean.interpretation Boolean.encOp :=
  ⟨solveNC02Avoid, computableInPolyTime_solveNC02Avoid,
    fun c ⟨hm, hnc⟩ => solveNC02Avoid_avoids c hm hnc⟩

end Papers.arxiv_2503_17114
