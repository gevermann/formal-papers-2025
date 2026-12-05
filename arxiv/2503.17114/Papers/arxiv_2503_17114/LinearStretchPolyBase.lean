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

public import Papers.arxiv_2503_17114.LinearStretchSound
public import Papers.arxiv_2503_17114.SignedCycles
import CslibFrontier.Computability.Circuit.Encoding.EvaluationTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LinearSpaceArith
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Fold
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Size

/-!
# Polynomial-Time Building Blocks for `Mon-NC⁰₃-Avoid`

This module provides the `ComputableInPolyTime` proofs for the encodings and subroutines of the
linear-stretch `Mon-NC⁰₃-Avoid` solver and `Mon-NC⁰₃-Avoid`-to-`Maj₃-Avoid` reduction: gate
extraction (`extractAllGate3`), gate classification (`gate3Unreachable`, `gate3Forcing`),
variable-map updates (`setRootConst`, `setRootEquiv`, `activeRoots`), bipartite graph construction
(`buildMaj3WGraph`), `cycleStepRecords`, and `applyCycleForcing`.
-/

public section

namespace Papers.arxiv_2503_17114

open Cslib Cslib.Circuits Turing.MultiTapeTM ComputableInPolyTime

/-! ### 1. Encodings and Local Combinator Helpers -/

/-- Encoding of a `3`-variable truth table `TT3`. -/
@[expose]
def encTT3 : TT3 ↪ List Bool :=
  encPair (encPair (encPair encBool encBool) (encPair encBool encBool))
    (encPair (encPair encBool encBool) (encPair encBool encBool))

/-- Encoding of an extracted `3`-local gate `Gate3`. -/
@[expose]
def encGate3 : Gate3 ↪ List Bool :=
  encPair (encPair encNat (encPair encNat (encPair encNat encNat))) encTT3

/-- Length formula for `encGate3`. -/
theorem length_encGate3 (g : Gate3) :
    (encGate3 g).length =
      2 * (2 * (encNat g.1.1).length + 1 +
        (2 * (encNat g.1.2.1).length + 1 +
          (2 * (encNat g.1.2.2.1).length + 1 + (encNat g.1.2.2.2).length))) + 1 +
        (encTT3 g.2).length := by
  simp only [encGate3, length_encPair]

/-- Encoding of a `VarVal` entry. -/
@[expose]
def encVarVal : VarVal ↪ List Bool :=
  encPair encBool (encPair encBool encNat)

/-- Encoding of a single `cycleStepRecords` entry. -/
@[expose]
def encStepRec : ((ℕ × Bool) × ((ℕ × Bool) × (ℕ × Bool))) ↪ List Bool :=
  encPair (encPair encNat encBool) (encPair (encPair encNat encBool) (encPair encNat encBool))

/-- Encoding of the linear-stretch solver state `LSState`. -/
@[expose]
def encLSState : LSState ↪ List Bool :=
  encPair (encPair (encList encVarVal) (encList encGate3))
    (encPair (encList (encPair encNat encBool)) encBool)

/-- Length formula for `encLSState`. -/
theorem length_encLSState (st : LSState) :
    (encLSState st).length =
      2 * (2 * (encList encVarVal st.1.1).length + 1 + (encList encGate3 st.1.2).length) + 1 +
        (2 * (encList (encPair encNat encBool) st.2.1).length + 2) := by
  simp only [encLSState, length_encPair, encBool_apply, List.length_singleton]

private theorem polyTime_congrL {α β : Type} {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    {f g : α → β} (hg : ComputableInPolyTime g encA encB) (h : ∀ x, f x = g x) :
    ComputableInPolyTime f encA encB := by
  rwa [show f = g from funext h]

private theorem allWithInputL {α γ : Type} {encA : α ↪ List Bool} {encIn : γ ↪ List Bool}
    {test : γ → α → Bool} {list : γ → List α}
    (hlist : ComputableInPolyTime list encIn (encList encA))
    (htest : ComputableInPolyTime (fun p : γ × α => test p.1 p.2) (encPair encIn encA) encBool) :
    ComputableInPolyTime (fun x => (list x).all (test x)) encIn encBool :=
  allWith htest id' hlist

private theorem unary_le' {α : Type} {input : α ↪ List Bool} {left right : α → ℕ}
    (hleft : ComputableInPolyTime left input encUnary)
    (hright : ComputableInPolyTime right input encUnary) :
    ComputableInPolyTime (fun a => decide (left a ≤ right a)) input encBool :=
  polyTime_congrL (bool_not.comp (unary_lt' hright hleft)) fun a => by
    dsimp only [Function.comp_def]
    by_cases h : left a ≤ right a
    · simp [h, Nat.not_lt.mpr h]
    · simp [h, Nat.lt_of_not_ge h]

theorem length_encVarVal_le (e : VarVal) :
    (encVarVal e).length = 6 + (encNat e.2.2).length := by
  rcases e with ⟨a, ⟨b, k⟩⟩
  simp only [encVarVal, length_encPair, encBool_apply, List.length_singleton]
  omega

private theorem range_filter_two_mul_add_one_lt (m N : ℕ) :
    (List.range m).filter (fun k => decide (2 * k + 1 < N)) = List.range (min m (N / 2)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.filter_append, ih, List.filter_cons, List.filter_nil]
    by_cases h : 2 * m + 1 < N
    · have hm : m < N / 2 := by omega
      simp only [h, decide_true, ↓reduceIte, show min m (N / 2) = m by omega,
        show min (m + 1) (N / 2) = m + 1 by omega, List.range_succ]
    · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte, List.append_nil,
        show min m (N / 2) = N / 2 by omega, show min (m + 1) (N / 2) = N / 2 by omega]

private theorem range_div_two_eq_filter (N : ℕ) :
    List.range (N / 2) = (List.range N).filter (fun k => decide (2 * k + 1 < N)) := by
  rw [range_filter_two_mul_add_one_lt, show min N (N / 2) = N / 2 by omega]

/-! ### 2. Polynomial-Time Gate Extraction (Circuit-Free Core) -/

private theorem computableInPolyTime_extractGate3Code :
    ComputableInPolyTime
      (fun q : ((ℕ × (List (Monotone.signature.Op × List ℕ) × List ℕ)) × List (List ℕ)) × ℕ =>
        extractGate3 q.1.1.1 q.1.1.2 q.1.2 q.2)
      (encPair (encPair (encPair encUnary (Circuit.encCode Monotone.encOp))
        (encList (encList encNat))) encUnary)
      encGate3 := by
  let encNCS := encPair (encPair encUnary (Circuit.encCode Monotone.encOp))
    (encList (encList encNat))
  let encQ := encPair encNCS encUnary
  have q1 : ComputableInPolyTime (fun q : _ × ℕ => q.1) encQ encNCS := fst _ _
  have qJ : ComputableInPolyTime (fun q : _ × ℕ => q.2) encQ encUnary := snd _ _
  have qN : ComputableInPolyTime (fun q : _ × ℕ => q.1.1.1) encQ encUnary :=
    (fst encUnary _).comp ((fst _ _).comp q1)
  have qC : ComputableInPolyTime (fun q : _ × ℕ => q.1.1.2) encQ
      (Circuit.encCode Monotone.encOp) :=
    (snd encUnary _).comp ((fst _ _).comp q1)
  have qS : ComputableInPolyTime (fun q : _ × ℕ => q.1.2) encQ (encList (encList encNat)) :=
    (snd _ _).comp q1
  have qSup : ComputableInPolyTime (fun q : _ × ℕ => q.1.2.getD q.2 []) encQ (encList encNat) :=
    listGetDWithInput qS qJ []
  have qU : ComputableInPolyTime (fun q : _ × ℕ => (q.1.2.getD q.2 []).getD 0 0) encQ encNat :=
    listGetDWithInput qSup (const 0) 0
  have qV : ComputableInPolyTime (fun q : _ × ℕ => (q.1.2.getD q.2 []).getD 1 0) encQ encNat :=
    listGetDWithInput qSup (const 1) 0
  have qW : ComputableInPolyTime (fun q : _ × ℕ => (q.1.2.getD q.2 []).getD 2 0) encQ encNat :=
    listGetDWithInput qSup (const 2) 0
  have mkEv : ∀ a b d : Bool, ComputableInPolyTime
      (fun q : ((ℕ × (List (Monotone.signature.Op × List ℕ) × List ℕ)) × List (List ℕ)) × ℕ =>
        let s := q.1.2.getD q.2 []
        (evalOutputs Monotone.interpretation false q.1.1.2
          (boolListOfAssign q.1.1.1
            [(s.getD 0 0, a), (s.getD 1 0, b), (s.getD 2 0, d)])).getD q.2 false)
      encQ encBool := fun a b d => by
    have hassign : ComputableInPolyTime
        (fun q : ((ℕ × (List (Monotone.signature.Op × List ℕ) × List ℕ)) × List (List ℕ)) × ℕ =>
          let s := q.1.2.getD q.2 []
          [(s.getD 0 0, a), (s.getD 1 0, b), (s.getD 2 0, d)])
        encQ (encList (encPair encNat encBool)) :=
      cons' (qU.prod (const a)) (cons' (qV.prod (const b)) (cons' (qW.prod (const d)) (const [])))
    have hbits := computableInPolyTime_boolListOfAssign.comp (qN.prod hassign)
    have houts := Circuits.computableInPolyTime_evalOutputs (σ := Monotone.signature)
      (eOp := Monotone.encOp) (eU := encBool) Monotone.interpretation false qC
      ((bits_encList_polyTime encBool).1.comp hbits)
    exact polyTime_congrL (listGetDWithInput houts qJ false) fun _ => rfl
  have qTT : ComputableInPolyTime
      (fun q : ((ℕ × (List (Monotone.signature.Op × List ℕ) × List ℕ)) × List (List ℕ)) × ℕ =>
        (extractGate3 q.1.1.1 q.1.1.2 q.1.2 q.2).2) encQ encTT3 :=
    polyTime_congrL
      ((((mkEv false false false).prod (mkEv false false true)).prod
        ((mkEv false true false).prod (mkEv false true true))).prod
       (((mkEv true false false).prod (mkEv true false true)).prod
        ((mkEv true true false).prod (mkEv true true true))))
      fun _ => rfl
  have qHead : ComputableInPolyTime
      (fun q : ((ℕ × (List (Monotone.signature.Op × List ℕ) × List ℕ)) × List (List ℕ)) × ℕ =>
        (extractGate3 q.1.1.1 q.1.1.2 q.1.2 q.2).1)
      encQ (encPair encNat (encPair encNat (encPair encNat encNat))) :=
    polyTime_congrL ((unary_to_binary.comp qJ).prod (qU.prod (qV.prod qW))) fun _ => rfl
  exact polyTime_congrL (qHead.prod qTT) fun _ => rfl

theorem computableInPolyTime_extractAllGate3 :
    ComputableInPolyTime extractAllGate3 (encMultiCircuit Monotone.encOp) (encList encGate3) := by
  have hview := computableInPolyTime_multiCircuit_view (σ := Monotone.signature) Monotone.encOp
  have hsupps := computableInPolyTime_outputSupportsCode (σ := Monotone.signature) Monotone.encOp
  have hm := hview.snd'.fst'
  have hnc := hview.fst'.prod hview.snd'.snd'
  have hpack := hm.prod (hnc.prod hsupps)
  let encNCS := encPair (encPair encUnary (Circuit.encCode Monotone.encOp))
    (encList (encList encNat))
  let encPack := encPair encUnary encNCS
  have hM := fst encUnary encNCS
  have hNCS := snd encUnary encNCS
  have hbody : ComputableInPolyTime
      (fun q : (ℕ × ((ℕ × (List (Monotone.signature.Op × List ℕ) × List ℕ)) × List (List ℕ))) ×
          ℕ =>
        extractGate3 q.1.2.1.1 q.1.2.1.2 q.1.2.2 q.2)
      (encPair encPack encUnary) encGate3 :=
    polyTime_congrL
      (computableInPolyTime_extractGate3Code.comp
        ((hNCS.comp (fst encPack encUnary)).prod (snd encPack encUnary)))
      fun _ => rfl
  have hmap := mapWithInput (f := fun p j => extractGate3 p.2.1.1 p.2.1.2 p.2.2 j)
    (range.comp hM) hbody
  exact polyTime_congrL (hmap.comp hpack) fun _ => rfl

/-! ### 3. Polynomial-Time `VarVal`, Gate Classification, and Graph Construction -/

private theorem computableInPolyTime_evalTT3 :
    ComputableInPolyTime (fun p : TT3 × (Bool × (Bool × Bool)) =>
        evalTT3 p.1 p.2.1 p.2.2.1 p.2.2.2)
      (encPair encTT3 (encPair encBool (encPair encBool encBool))) encBool := by
  let encIn := encPair encTT3 (encPair encBool (encPair encBool encBool))
  let encH := encPair (encPair encBool encBool) (encPair encBool encBool)
  have pTT := fst encTT3 (encPair encBool (encPair encBool encBool))
  have pA := (fst encBool _).comp (snd encTT3 (encPair encBool (encPair encBool encBool)))
  have pB := (fst encBool encBool).comp
    ((snd encBool _).comp (snd encTT3 (encPair encBool (encPair encBool encBool))))
  have pD := (snd encBool encBool).comp
    ((snd encBool _).comp (snd encTT3 (encPair encBool (encPair encBool encBool))))
  have pHalf : ComputableInPolyTime
      (fun p : TT3 × (Bool × (Bool × Bool)) => if p.2.1 then p.1.2 else p.1.1) encIn encH :=
    pA.ite ((snd encH encH).comp pTT) ((fst encH encH).comp pTT)
  have pQ : ComputableInPolyTime
      (fun p : TT3 × (Bool × (Bool × Bool)) =>
        let half := if p.2.1 then p.1.2 else p.1.1
        if p.2.2.1 then half.2 else half.1) encIn (encPair encBool encBool) :=
    pB.ite ((snd (encPair encBool encBool) _).comp pHalf)
      ((fst (encPair encBool encBool) _).comp pHalf)
  exact polyTime_congrL
    (pD.ite ((snd encBool encBool).comp pQ) ((fst encBool encBool).comp pQ)) fun _ => rfl

private theorem computableInPolyTime_evalEntryAt3 :
    ComputableInPolyTime
      (fun p : ((ℕ × ℕ) × (Bool × (Bool × Bool))) × VarVal =>
        evalEntryAt3 p.1.1.1 p.1.1.2 0 p.1.2.1 p.1.2.2.1 p.1.2.2.2 p.2)
      (encPair (encPair (encPair encNat encNat) (encPair encBool (encPair encBool encBool)))
        encVarVal) encBool := by
  let encP1 := encPair (encPair encNat encNat) (encPair encBool (encPair encBool encBool))
  let encIn := encPair encP1 encVarVal
  have p1 := fst encP1 encVarVal
  have pE := snd encP1 encVarVal
  have pR0 := (fst encNat encNat).comp ((fst _ _).comp p1)
  have pR1 := (snd encNat encNat).comp ((fst _ _).comp p1)
  have pA0 := (fst encBool _).comp ((snd _ _).comp p1)
  have pA1 := (fst encBool encBool).comp ((snd encBool _).comp ((snd _ _).comp p1))
  have pA2 := (snd encBool encBool).comp ((snd encBool _).comp ((snd _ _).comp p1))
  have pE1 := (fst encBool _).comp pE
  have pEP := (fst encBool encNat).comp ((snd encBool _).comp pE)
  have pER := (snd encBool encNat).comp ((snd encBool _).comp pE)
  have hbase := (pER.beq pR0).ite pA0 ((pER.beq pR1).ite pA1 pA2)
  exact polyTime_congrL ((bool_not.comp pE1).ite pEP (hbase.beq pEP)) fun _ => rfl

private theorem computableInPolyTime_gateRoots :
    ComputableInPolyTime (fun p : List VarVal × Gate3 => gateRoots p.1 p.2)
      (encPair (encList encVarVal) encGate3) (encList encNat) := by
  let encIn := encPair (encList encVarVal) encGate3
  have pVM := fst (encList encVarVal) encGate3
  have pG := snd (encList encVarVal) encGate3
  have pU := (fst encNat _).comp ((snd encNat _).comp ((fst _ encTT3).comp pG))
  have pV := (fst encNat encNat).comp
    ((snd encNat _).comp ((snd encNat _).comp ((fst _ encTT3).comp pG)))
  have pW := (snd encNat encNat).comp
    ((snd encNat _).comp ((snd encNat _).comp ((fst _ encTT3).comp pG)))
  have hEU := listGetD_binary (encA := encVarVal) (false, (false, 0)) pVM pU
  have hEV := listGetD_binary (encA := encVarVal) (false, (false, 0)) pVM pV
  have hEW := listGetD_binary (encA := encVarVal) (false, (false, 0)) pVM pW
  have h3 := cons' hEU (cons' hEV (cons' hEW (const [])))
  have hflt := (filter (fst encBool (encPair encBool encNat))).comp h3
  have hmap := (map ((snd encBool encNat).comp (snd encBool (encPair encBool encNat)))).comp hflt
  exact polyTime_congrL (computableInPolyTime_dedupNat.comp hmap) fun _ => rfl

private theorem computableInPolyTime_evalGateUnder :
    ComputableInPolyTime
      (fun p : (List VarVal × Gate3) × (Bool × (Bool × Bool)) =>
        evalGateUnder p.1.1 p.1.2 p.2.1 p.2.2.1 p.2.2.2)
      (encPair (encPair (encList encVarVal) encGate3)
        (encPair encBool (encPair encBool encBool))) encBool := by
  let encP1 := encPair (encList encVarVal) encGate3
  let encT := encPair encBool (encPair encBool encBool)
  let encIn := encPair encP1 encT
  have p1 := fst encP1 encT
  have pT := snd encP1 encT
  have pVM := (fst (encList encVarVal) encGate3).comp p1
  have pG := (snd (encList encVarVal) encGate3).comp p1
  have pRS := computableInPolyTime_gateRoots.comp p1
  have pR0 := listGetDWithInput pRS (const 0) 0
  have pR1 := listGetDWithInput pRS (const 1) 0
  have pU := (fst encNat _).comp ((snd encNat _).comp ((fst _ encTT3).comp pG))
  have pV := (fst encNat encNat).comp
    ((snd encNat _).comp ((snd encNat _).comp ((fst _ encTT3).comp pG)))
  have pW := (snd encNat encNat).comp
    ((snd encNat _).comp ((snd encNat _).comp ((fst _ encTT3).comp pG)))
  have hEU := listGetD_binary (encA := encVarVal) (false, (false, 0)) pVM pU
  have hEV := listGetD_binary (encA := encVarVal) (false, (false, 0)) pVM pV
  have hEW := listGetD_binary (encA := encVarVal) (false, (false, 0)) pVM pW
  have pCtx := (pR0.prod pR1).prod pT
  have hA := computableInPolyTime_evalEntryAt3.comp (pCtx.prod hEU)
  have hB := computableInPolyTime_evalEntryAt3.comp (pCtx.prod hEV)
  have hD := computableInPolyTime_evalEntryAt3.comp (pCtx.prod hEW)
  have hTT := (snd _ encTT3).comp pG
  exact polyTime_congrL
    (computableInPolyTime_evalTT3.comp (hTT.prod (hA.prod (hB.prod hD)))) fun _ => rfl

theorem computableInPolyTime_gate3Unreachable :
    ComputableInPolyTime (fun p : List VarVal × Gate3 => gate3Unreachable p.1 p.2)
      (encPair (encList encVarVal) encGate3) (encOption encBool) := by
  let encIn := encPair (encList encVarVal) encGate3
  let encT := encPair encBool (encPair encBool encBool)
  have mkAny : ∀ b : Bool, ComputableInPolyTime
      (fun p : List VarVal × Gate3 =>
        allTriplesBool.any fun t => evalGateUnder p.1 p.2 t.1 t.2.1 t.2.2 == b)
      encIn encBool := fun b => by
    refine anyWithInput (encA := encT) (const (encOut := encList encT) allTriplesBool) ?_
    exact computableInPolyTime_evalGateUnder.beq (const b)
  exact polyTime_congrL
    ((bool_not.comp (mkAny false)).ite (const (some false))
      ((bool_not.comp (mkAny true)).ite (const (some true)) (const none)))
    fun _ => rfl

private theorem computableInPolyTime_tripleCoord :
    ComputableInPolyTime (fun p : (Bool × (Bool × Bool)) × ℕ => tripleCoord p.1 p.2)
      (encPair (encPair encBool (encPair encBool encBool)) encNat) encBool := by
  let encT := encPair encBool (encPair encBool encBool)
  have pT := fst encT encNat
  have pPos := snd encT encNat
  have p0 := (fst encBool _).comp pT
  have p1 := (fst encBool encBool).comp ((snd encBool _).comp pT)
  have p2 := (snd encBool encBool).comp ((snd encBool _).comp pT)
  exact polyTime_congrL ((pPos.beq (const 0)).ite p0 ((pPos.beq (const 1)).ite p1 p2)) fun _ => rfl

theorem computableInPolyTime_gate3Forcing :
    ComputableInPolyTime (fun p : List VarVal × Gate3 => gate3Forcing p.1 p.2)
      (encPair (encList encVarVal) encGate3)
      (encOption (encPair encBool (encPair encNat encBool))) := by
  let encIn := encPair (encList encVarVal) encGate3
  let encC := encPair encBool (encPair encNat encBool)
  let encT := encPair encBool (encPair encBool encBool)
  have hfind : ComputableInPolyTime
      (fun p : List VarVal × Gate3 =>
        let rs := gateRoots p.1 p.2
        forcing3Cands.find? fun cand =>
          (cand.2.1 < rs.length) &&
            allTriplesBool.all fun t =>
              if evalGateUnder p.1 p.2 t.1 t.2.1 t.2.2 == cand.1 then
                tripleCoord t cand.2.1 == cand.2.2
              else true)
      encIn (encOption encC) := by
    refine findWithInput (const forcing3Cands) ?_
    let encQ := encPair encIn encC
    have qP := fst encIn encC
    have qC := snd encIn encC
    have qOut := (fst encBool _).comp qC
    have qPos := (fst encNat encBool).comp ((snd encBool _).comp qC)
    have qVal := (snd encNat encBool).comp ((snd encBool _).comp qC)
    have hlt := binary_lt' qPos (unary_to_binary.comp
      ((length_list encNat).comp (computableInPolyTime_gateRoots.comp qP)))
    have hall : ComputableInPolyTime
        (fun q : (List VarVal × Gate3) × (Bool × (ℕ × Bool)) =>
          allTriplesBool.all fun t =>
            if evalGateUnder q.1.1 q.1.2 t.1 t.2.1 t.2.2 == q.2.1 then
              tripleCoord t q.2.2.1 == q.2.2.2
            else true) encQ encBool := by
      refine allWithInputL (encA := encT) (const (encOut := encList encT) allTriplesBool) ?_
      have rQ := fst encQ encT
      have rT := snd encQ encT
      have hev := computableInPolyTime_evalGateUnder.comp ((qP.comp rQ).prod rT)
      have htc := computableInPolyTime_tripleCoord.comp (rT.prod (qPos.comp rQ))
      exact (hev.beq (qOut.comp rQ)).ite (htc.beq (qVal.comp rQ)) (const true)
    exact bool_and' hlt hall
  have hbody : ComputableInPolyTime
      (fun q : (List VarVal × Gate3) × (Bool × (ℕ × Bool)) =>
        some (q.2.1, ((gateRoots q.1.1 q.1.2).getD q.2.2.1 0, q.2.2.2)))
      (encPair encIn encC) (encOption (encPair encBool (encPair encNat encBool))) := by
    have qP := fst encIn encC
    have qC := snd encIn encC
    have qOut := (fst encBool _).comp qC
    have qPos := (fst encNat encBool).comp ((snd encBool _).comp qC)
    have qVal := (snd encNat encBool).comp ((snd encBool _).comp qC)
    have hget := listGetD_binary (encA := encNat) 0 (computableInPolyTime_gateRoots.comp qP) qPos
    exact (optionSome (encPair encBool (encPair encNat encBool))).comp (qOut.prod (hget.prod qVal))
  exact polyTime_congrL
    (optionElimWithInput
      (body := fun (p : List VarVal × Gate3) (cand : Bool × (ℕ × Bool)) =>
        some (cand.1, ((gateRoots p.1 p.2).getD cand.2.1 0, cand.2.2)))
      hfind (const none) hbody)
    fun p => by
      rw [gate3Forcing_eq_find]; dsimp only
      cases forcing3Cands.find? _ <;> rfl

theorem computableInPolyTime_setRootConst :
    ComputableInPolyTime (fun p : List VarVal × (ℕ × Bool) => setRootConst p.1 p.2.1 p.2.2)
      (encPair (encList encVarVal) (encPair encNat encBool)) (encList encVarVal) := by
  let encIn := encPair (encList encVarVal) (encPair encNat encBool)
  refine mapWithInput (fst _ _) ?_
  have q1 := fst encIn encVarVal
  have qE := snd encIn encVarVal
  have qR := (fst encNat encBool).comp ((snd _ _).comp q1)
  have qVal := (snd encNat encBool).comp ((snd _ _).comp q1)
  have qE1 := (fst encBool _).comp qE
  have qEP := (fst encBool encNat).comp ((snd encBool _).comp qE)
  have qER := (snd encBool encNat).comp ((snd encBool _).comp qE)
  exact (bool_and' qE1 (qER.beq qR)).ite ((const false).prod ((qVal.beq qEP).prod (const 0))) qE

theorem computableInPolyTime_setRootEquiv :
    ComputableInPolyTime
      (fun p : List VarVal × (ℕ × (Bool × ℕ)) => setRootEquiv p.1 p.2.1 p.2.2.1 p.2.2.2)
      (encPair (encList encVarVal) (encPair encNat (encPair encBool encNat)))
      (encList encVarVal) := by
  let encIn := encPair (encList encVarVal) (encPair encNat (encPair encBool encNat))
  refine mapWithInput (fst _ _) ?_
  have q1 := fst encIn encVarVal
  have qE := snd encIn encVarVal
  have qR2 := (fst encNat _).comp ((snd _ _).comp q1)
  have qPol := (fst encBool encNat).comp ((snd encNat _).comp ((snd _ _).comp q1))
  have qR1 := (snd encBool encNat).comp ((snd encNat _).comp ((snd _ _).comp q1))
  have qE1 := (fst encBool _).comp qE
  have qEP := (fst encBool encNat).comp ((snd encBool _).comp qE)
  have qER := (snd encBool encNat).comp ((snd encBool _).comp qE)
  exact (bool_and' qE1 (qER.beq qR2)).ite ((const true).prod ((qEP.beq qPol).prod qR1)) qE

theorem computableInPolyTime_activeRoots :
    ComputableInPolyTime activeRoots (encList encVarVal) (encList encNat) := by
  have hflt : ComputableInPolyTime
      (fun vm : List VarVal => (List.range vm.length).filter (isActiveRoot vm))
      (encList encVarVal) (encList encUnary) := by
    refine filterWithInput (range.comp (length_list encVarVal)) ?_
    have qVM := fst (encList encVarVal) encUnary
    have qR := snd (encList encVarVal) encUnary
    have qE := listGetDWithInput qVM qR (false, (false, 0))
    have qE1 := (fst encBool _).comp qE
    have qEP := (fst encBool encNat).comp ((snd encBool _).comp qE)
    have qER := (snd encBool encNat).comp ((snd encBool _).comp qE)
    exact polyTime_congrL
      (bool_and' (bool_and' qE1 qEP) (qER.beq (unary_to_binary.comp qR))) fun _ => rfl
  exact polyTime_congrL ((map unary_to_binary).comp hflt) fun vm => by
    rw [activeRoots_eq_filter]; simp

theorem computableInPolyTime_buildMaj3WGraph :
    ComputableInPolyTime
      (fun p : (ℕ × ℕ) × (List VarVal × List Gate3) =>
        buildMaj3WGraph p.1.1 p.1.2 p.2.1 p.2.2)
      (encPair (encPair encUnary encUnary) (encPair (encList encVarVal) (encList encGate3)))
      encWGraph := by
  let encL := encPair encUnary encUnary
  let encR := encPair (encList encVarVal) (encList encGate3)
  let encIn := encPair encL encR
  have pN := (fst encUnary encUnary).comp (fst encL encR)
  have pM := (snd encUnary encUnary).comp (fst encL encR)
  have pVM := (fst (encList encVarVal) (encList encGate3)).comp (snd encL encR)
  have pAct := (snd (encList encVarVal) (encList encGate3)).comp (snd encL encR)
  have hroots := computableInPolyTime_activeRoots.comp pVM
  have hgverts : ComputableInPolyTime
      (fun p : (ℕ × ℕ) × (List VarVal × List Gate3) => p.2.2.map fun g => p.1.1 + g.1.1)
      encIn (encList encNat) := by
    refine mapWithInput pAct ?_
    have qG := snd encIn encGate3
    exact binary_add' (unary_to_binary.comp (pN.comp (fst encIn encGate3)))
      ((fst encNat _).comp ((fst _ encTT3).comp qG))
  have hverts := (listAppend encNat).comp (hroots.prod hgverts)
  have hcol := (listAppend encBool).comp
    ((ComputableInPolyTime.replicate pN (const false)).prod
      (ComputableInPolyTime.replicate pM (const true)))
  have hedges : ComputableInPolyTime
      (fun p : (ℕ × ℕ) × (List VarVal × List Gate3) =>
        p.2.2.flatMap fun g =>
          let eu := p.2.1.getD g.1.2.1 (false, (false, 0))
          let ev := p.2.1.getD g.1.2.2.1 (false, (false, 0))
          let ew := p.2.1.getD g.1.2.2.2 (false, (false, 0))
          let gv := p.1.1 + g.1.1
          [(eu.2.2, (gv, eu.2.1)), (ev.2.2, (gv, ev.2.1)), (ew.2.2, (gv, ew.2.1))])
      encIn (encList encWEdge) := by
    refine flatMapWithInput pAct ?_
    have q1 := fst encIn encGate3
    have qG := snd encIn encGate3
    have qVM := pVM.comp q1
    have qU := (fst encNat _).comp ((snd encNat _).comp ((fst _ encTT3).comp qG))
    have qV := (fst encNat encNat).comp
      ((snd encNat _).comp ((snd encNat _).comp ((fst _ encTT3).comp qG)))
    have qW := (snd encNat encNat).comp
      ((snd encNat _).comp ((snd encNat _).comp ((fst _ encTT3).comp qG)))
    have hEU := listGetD_binary (encA := encVarVal) (false, (false, 0)) qVM qU
    have hEV := listGetD_binary (encA := encVarVal) (false, (false, 0)) qVM qV
    have hEW := listGetD_binary (encA := encVarVal) (false, (false, 0)) qVM qW
    have hGV := binary_add' (unary_to_binary.comp (pN.comp q1))
      ((fst encNat _).comp ((fst _ encTT3).comp qG))
    have eU := ((snd encBool encNat).comp ((snd encBool _).comp hEU)).prod
      (hGV.prod ((fst encBool encNat).comp ((snd encBool _).comp hEU)))
    have eV := ((snd encBool encNat).comp ((snd encBool _).comp hEV)).prod
      (hGV.prod ((fst encBool encNat).comp ((snd encBool _).comp hEV)))
    have eW := ((snd encBool encNat).comp ((snd encBool _).comp hEW)).prod
      (hGV.prod ((fst encBool encNat).comp ((snd encBool _).comp hEW)))
    exact cons' eU (cons' eV (cons' eW (const [])))
  exact polyTime_congrL (hverts.prod (hcol.prod hedges)) fun _ => rfl

/-! ### 4. Polynomial-Time `cycleStepRecords`, `applyCycleForcing`, and `lsStep` -/

theorem computableInPolyTime_cycleStepRecords :
    ComputableInPolyTime
      (fun p : (ℕ × (List VarVal × List Gate3)) × List ℕ =>
        cycleStepRecords p.1.1 p.1.2.1 p.1.2.2 p.2)
      (encPair (encPair encUnary (encPair (encList encVarVal) (encList encGate3)))
        (encList encNat))
      (encList encStepRec) := by
  let encP1 := encPair encUnary (encPair (encList encVarVal) (encList encGate3))
  let encIn := encPair encP1 (encList encNat)
  have pN := (fst encUnary _).comp (fst encP1 (encList encNat))
  have pVM := (fst (encList encVarVal) (encList encGate3)).comp
    ((snd encUnary _).comp (fst encP1 (encList encNat)))
  have pAct := (snd (encList encVarVal) (encList encGate3)).comp
    ((snd encUnary _).comp (fst encP1 (encList encNat)))
  have pCyc := snd encP1 (encList encNat)
  have pCyc' : ComputableInPolyTime
      (fun p : (ℕ × (List VarVal × List Gate3)) × List ℕ =>
        if p.2.headD 0 < p.1.1 then p.2 else rotateLeft p.2 1)
      encIn (encList encNat) :=
    polyTime_congrL
      ((binary_lt' ((headD (encA := encNat) (encL := encList encNat) 0).comp pCyc)
        (unary_to_binary.comp pN)).ite
        pCyc (computableInPolyTime_rotateLeft.comp (pCyc.prod (const 1))))
      fun p => by dsimp only [Function.comp_def]; simp
  have pRange : ComputableInPolyTime
      (fun p : (ℕ × (List VarVal × List Gate3)) × List ℕ =>
        let cyc' := if p.2.headD 0 < p.1.1 then p.2 else rotateLeft p.2 1
        List.range (cyc'.length / 2))
      encIn (encList encUnary) := by
    have hflt : ComputableInPolyTime
        (fun p : (ℕ × (List VarVal × List Gate3)) × List ℕ =>
          let cyc' := if p.2.headD 0 < p.1.1 then p.2 else rotateLeft p.2 1
          (List.range cyc'.length).filter fun k => decide (2 * k + 1 < cyc'.length))
        encIn (encList encUnary) := by
      refine filterWithInput (range.comp ((length_list encNat).comp pCyc')) ?_
      exact unary_lt'
        (unary_add' (unary_mul' (const 2) (snd encIn encUnary)) (const 1))
        ((length_list encNat).comp (pCyc'.comp (fst encIn encUnary)))
    exact polyTime_congrL hflt fun p => range_div_two_eq_filter _
  let encPar := encPair encP1 (encList encNat)
  let encAcc := encPair encBool (encList encStepRec)
  let parFn : (ℕ × (List VarVal × List Gate3)) × List ℕ →
      (ℕ × (List VarVal × List Gate3)) × List ℕ :=
    fun p => (p.1, if p.2.headD 0 < p.1.1 then p.2 else rotateLeft p.2 1)
  have hpar : ComputableInPolyTime parFn encIn encPar := (fst encP1 (encList encNat)).prod pCyc'
  let stepFn : ((ℕ × (List VarVal × List Gate3)) × List ℕ) →
      (Bool × List ((ℕ × Bool) × ((ℕ × Bool) × (ℕ × Bool)))) → ℕ →
      Bool × List ((ℕ × Bool) × ((ℕ × Bool) × (ℕ × Bool))) :=
    fun par st k =>
      let n := par.1.1
      let varMap := par.1.2.1
      let active := par.1.2.2
      let cyc' := par.2
      let ck := st.1
      let xk := cyc'.getD (2 * k) 0
      let gk := cyc'.getD (2 * k + 1) 0
      let xNext := cyc'.getD ((2 * k + 2) % cyc'.length) 0
      let jk := gk - n
      let g := (active.find? fun h => h.1.1 == jk).getD ((0, (0, (0, 0))), maj3TT)
      let eu := varMap.getD g.1.2.1 (false, (false, 0))
      let ev := varMap.getD g.1.2.2.1 (false, (false, 0))
      let ew := varMap.getD g.1.2.2.2 (false, (false, 0))
      let lits := [eu, ev, ew]
      let sk := (lits.find? fun e => e.2.2 == xk).elim true fun e => e.2.1
      let tk := (lits.find? fun e => e.2.2 == xNext).elim true fun e => e.2.1
      let third := (lits.find? fun e => e.2.2 != xk && e.2.2 != xNext).getD (false, (false, 0))
      let bk := !(sk == ck)
      let cNext := !(ck == (sk == tk))
      let uk := third.2.2
      let dk := (bk == third.2.1)
      (cNext, st.2 ++ [((jk, bk), ((xk, ck), (uk, dk)))])
  have hstep : ComputableInPolyTime (fun q : (((ℕ × (List VarVal × List Gate3)) × List ℕ) ×
        (Bool × List ((ℕ × Bool) × ((ℕ × Bool) × (ℕ × Bool))))) × ℕ =>
        stepFn q.1.1 q.1.2 q.2)
      (encPair (encPair encPar encAcc) encUnary) encAcc := by
    let encQ := encPair (encPair encPar encAcc) encUnary
    have qPar := (fst encPar encAcc).comp (fst _ encUnary)
    have qSt := (snd encPar encAcc).comp (fst _ encUnary)
    have qK := snd (encPair encPar encAcc) encUnary
    have qN := (fst encUnary _).comp ((fst encP1 (encList encNat)).comp qPar)
    have qVM := (fst (encList encVarVal) (encList encGate3)).comp
      ((snd encUnary _).comp ((fst encP1 (encList encNat)).comp qPar))
    have qAct := (snd (encList encVarVal) (encList encGate3)).comp
      ((snd encUnary _).comp ((fst encP1 (encList encNat)).comp qPar))
    have qCyc := (snd encP1 (encList encNat)).comp qPar
    have qCK := (fst encBool _).comp qSt
    have qAcc := (snd encBool _).comp qSt
    have hXK := listGetDWithInput qCyc (unary_mul' (const 2) qK) 0
    have hGK := listGetDWithInput qCyc (unary_add' (unary_mul' (const 2) qK) (const 1)) 0
    have hModIdx := binary_mod'
      (unary_to_binary.comp (unary_add' (unary_mul' (const 2) qK) (const 2)))
      (unary_to_binary.comp ((length_list encNat).comp qCyc))
    have hXN := listGetD_binary (encA := encNat) 0 qCyc hModIdx
    have hJK := binary_sub' hGK (unary_to_binary.comp qN)
    have hFindG : ComputableInPolyTime
        (fun q : (((ℕ × (List VarVal × List Gate3)) × List ℕ) ×
            (Bool × List ((ℕ × Bool) × ((ℕ × Bool) × (ℕ × Bool))))) × ℕ =>
          let jk := q.1.1.2.getD (2 * q.2 + 1) 0 - q.1.1.1.1
          q.1.1.1.2.2.find? fun h => h.1.1 == jk)
        encQ (encOption encGate3) := by
      refine findWithInput qAct ?_
      exact ((fst encNat _).comp ((fst _ encTT3).comp (snd encQ encGate3))).beq
        (hJK.comp (fst encQ encGate3))
    have hG : ComputableInPolyTime
        (fun q : (((ℕ × (List VarVal × List Gate3)) × List ℕ) ×
            (Bool × List ((ℕ × Bool) × ((ℕ × Bool) × (ℕ × Bool))))) × ℕ =>
          let jk := q.1.1.2.getD (2 * q.2 + 1) 0 - q.1.1.1.1
          (q.1.1.1.2.2.find? fun h => h.1.1 == jk).getD ((0, (0, (0, 0))), maj3TT))
        encQ encGate3 :=
      polyTime_congrL
        (optionElimWithInput (body := fun _ g => g) hFindG (const ((0, (0, (0, 0))), maj3TT))
          (snd encQ encGate3))
        fun q => by
          dsimp only
          cases q.1.1.1.2.2.find? (fun h => h.1.1 == q.1.1.2.getD (2 * q.2 + 1) 0 - q.1.1.1.1) <;>
            rfl
    have qU := (fst encNat _).comp ((snd encNat _).comp ((fst _ encTT3).comp hG))
    have qV := (fst encNat encNat).comp
      ((snd encNat _).comp ((snd encNat _).comp ((fst _ encTT3).comp hG)))
    have qW := (snd encNat encNat).comp
      ((snd encNat _).comp ((snd encNat _).comp ((fst _ encTT3).comp hG)))
    have hEU := listGetD_binary (encA := encVarVal) (false, (false, 0)) qVM qU
    have hEV := listGetD_binary (encA := encVarVal) (false, (false, 0)) qVM qV
    have hEW := listGetD_binary (encA := encVarVal) (false, (false, 0)) qVM qW
    have hLits := cons' hEU (cons' hEV (cons' hEW (const [])))
    have hFindS : ComputableInPolyTime
        (fun q : (((ℕ × (List VarVal × List Gate3)) × List ℕ) ×
            (Bool × List ((ℕ × Bool) × ((ℕ × Bool) × (ℕ × Bool))))) × ℕ =>
          let xk := q.1.1.2.getD (2 * q.2) 0
          let jk := q.1.1.2.getD (2 * q.2 + 1) 0 - q.1.1.1.1
          let g := (q.1.1.1.2.2.find? fun h => h.1.1 == jk).getD ((0, (0, (0, 0))), maj3TT)
          [q.1.1.1.2.1.getD g.1.2.1 (false, (false, 0)),
           q.1.1.1.2.1.getD g.1.2.2.1 (false, (false, 0)),
           q.1.1.1.2.1.getD g.1.2.2.2 (false, (false, 0))].find? fun e => e.2.2 == xk)
        encQ (encOption encVarVal) := by
      refine findWithInput hLits ?_
      exact ((snd encBool encNat).comp ((snd encBool _).comp (snd encQ encVarVal))).beq
        (hXK.comp (fst encQ encVarVal))
    have hFindT : ComputableInPolyTime
        (fun q : (((ℕ × (List VarVal × List Gate3)) × List ℕ) ×
            (Bool × List ((ℕ × Bool) × ((ℕ × Bool) × (ℕ × Bool))))) × ℕ =>
          let xNext := q.1.1.2.getD ((2 * q.2 + 2) % q.1.1.2.length) 0
          let jk := q.1.1.2.getD (2 * q.2 + 1) 0 - q.1.1.1.1
          let g := (q.1.1.1.2.2.find? fun h => h.1.1 == jk).getD ((0, (0, (0, 0))), maj3TT)
          [q.1.1.1.2.1.getD g.1.2.1 (false, (false, 0)),
           q.1.1.1.2.1.getD g.1.2.2.1 (false, (false, 0)),
           q.1.1.1.2.1.getD g.1.2.2.2 (false, (false, 0))].find? fun e => e.2.2 == xNext)
        encQ (encOption encVarVal) := by
      refine findWithInput hLits ?_
      exact ((snd encBool encNat).comp ((snd encBool _).comp (snd encQ encVarVal))).beq
        (hXN.comp (fst encQ encVarVal))
    have hFind3 : ComputableInPolyTime
        (fun q : (((ℕ × (List VarVal × List Gate3)) × List ℕ) ×
            (Bool × List ((ℕ × Bool) × ((ℕ × Bool) × (ℕ × Bool))))) × ℕ =>
          let xk := q.1.1.2.getD (2 * q.2) 0
          let xNext := q.1.1.2.getD ((2 * q.2 + 2) % q.1.1.2.length) 0
          let jk := q.1.1.2.getD (2 * q.2 + 1) 0 - q.1.1.1.1
          let g := (q.1.1.1.2.2.find? fun h => h.1.1 == jk).getD ((0, (0, (0, 0))), maj3TT)
          [q.1.1.1.2.1.getD g.1.2.1 (false, (false, 0)),
           q.1.1.1.2.1.getD g.1.2.2.1 (false, (false, 0)),
           q.1.1.1.2.1.getD g.1.2.2.2 (false, (false, 0))].find? fun e =>
            e.2.2 != xk && e.2.2 != xNext)
        encQ (encOption encVarVal) := by
      refine findWithInput hLits ?_
      have rE := (snd encBool encNat).comp ((snd encBool _).comp (snd encQ encVarVal))
      exact bool_and'
        (bool_not.comp (rE.beq (hXK.comp (fst encQ encVarVal))))
        (bool_not.comp (rE.beq (hXN.comp (fst encQ encVarVal))))
    have hSK := optionElimWithInput (body := fun _ e => e.2.1) hFindS (const true)
      ((fst encBool encNat).comp ((snd encBool _).comp (snd encQ encVarVal)))
    have hTK := optionElimWithInput (body := fun _ e => e.2.1) hFindT (const true)
      ((fst encBool encNat).comp ((snd encBool _).comp (snd encQ encVarVal)))
    have hThird := optionElimWithInput (body := fun _ e => e) hFind3 (const (false, (false, 0)))
      (snd encQ encVarVal)
    have hBK := bool_not.comp (hSK.beq qCK)
    have hCNext := bool_not.comp (qCK.beq (hSK.beq hTK))
    have hUK := (snd encBool encNat).comp ((snd encBool _).comp hThird)
    have hDK := hBK.beq ((fst encBool encNat).comp ((snd encBool _).comp hThird))
    have hRec := (hJK.prod hBK).prod ((hXK.prod qCK).prod (hUK.prod hDK))
    have hNewAcc := (listAppend encStepRec).comp (qAcc.prod (cons' hRec (const [])))
    exact polyTime_congrL (hCNext.prod hNewAcc) fun q => by
      dsimp only [stepFn, Function.comp_def]
      have hel : ∀ o : Option VarVal,
          o.getD (false, (false, 0)) = o.elim (false, (false, 0)) fun e => e := fun o => by
        cases o <;> rfl
      rw [hel]
  have hfold := (foldlWith_spec (encA := encUnary) (encB := encAcc) (encL := encList encUnary)
    (encP := encPar) (step := stepFn) hpar pRange (const (true, [])) hstep
    (fun p consumed st =>
      st.2.length = consumed.length ∧
      ∀ r ∈ st.2,
        (encNat r.1.1).length ≤ (encIn p).length ∧
        (encNat r.2.1.1).length ≤ (encIn p).length ∧
        (encNat r.2.2.1).length ≤ (encIn p).length)
    (fun _ => ⟨rfl, fun _ h => by cases h⟩)
    (fun p consumed st k _ hinv => by
      obtain ⟨hlen, hmem⟩ := hinv
      set L := (encIn p).length
      have hcyc_enc : (encList encNat p.2).length ≤ L := by
        have h := length_encPair (enc₁ := encP1) (enc₂ := encList encNat) p
        change L = _ at h; omega
      have hvm_enc : (encList encVarVal p.1.2.1).length ≤ L := by
        have h := length_encPair (enc₁ := encP1) (enc₂ := encList encNat) p
        change L = _ at h
        have h1 : (encP1 p.1).length ≤ L := by omega
        simp only [encP1, length_encPair] at h1; omega
      have hcyc'_mem : ∀ v ∈ (parFn p).2, v ∈ p.2 := fun v hv => by
        dsimp only [parFn] at hv
        split_ifs at hv
        · exact hv
        · exact mem_rotateLeft_iff.mp hv
      have hget_cyc : ∀ idx, (encNat ((parFn p).2.getD idx 0)).length ≤ L := fun idx => by
        rw [List.getD_eq_getElem?_getD]
        by_cases hlt : idx < (parFn p).2.length
        · rw [List.getElem?_eq_getElem hlt, Option.getD_some]
          exact (SizedListEncoding.length_elem_le (encA := encNat) p.2 _
            (hcyc'_mem _ (List.getElem_mem hlt))).trans hcyc_enc
        · rw [List.getElem?_eq_none (Nat.le_of_not_lt hlt), Option.getD_none]
          rw [length_encNat_eq_size]; simp
      have hget_vm : ∀ idx,
          (encNat ((p.1.2.1.getD idx (false, (false, 0))).2.2)).length ≤ L := fun idx => by
        rw [List.getD_eq_getElem?_getD]
        by_cases hlt : idx < p.1.2.1.length
        · rw [List.getElem?_eq_getElem hlt, Option.getD_some]
          have he := (SizedListEncoding.length_elem_le (encA := encVarVal) p.1.2.1 _
            (List.getElem_mem hlt)).trans hvm_enc
          rw [length_encVarVal_le] at he; omega
        · rw [List.getElem?_eq_none (Nat.le_of_not_lt hlt), Option.getD_none]
          rw [length_encNat_eq_size]; simp
      refine ⟨by simp [stepFn, hlen], fun r hr => ?_⟩
      simp only [stepFn, List.mem_append, List.mem_singleton] at hr
      rcases hr with hr | rfl
      · exact hmem r hr
      · refine ⟨?_, hget_cyc (2 * k), ?_⟩
        · have hgk := hget_cyc (2 * k + 1)
          rw [length_encNat_eq_size] at hgk ⊢
          exact (Nat.size_le_size (Nat.sub_le _ _)).trans hgk
        · set g := (p.1.2.2.find? fun h => h.1.1 == (parFn p).2.getD (2 * k + 1) 0 - p.1.1).getD
            ((0, (0, (0, 0))), maj3TT)
          set lits := [p.1.2.1.getD g.1.2.1 (false, (false, 0)),
            p.1.2.1.getD g.1.2.2.1 (false, (false, 0)),
            p.1.2.1.getD g.1.2.2.2 (false, (false, 0))]
          cases hf : lits.find? (fun e => e.2.2 != (parFn p).2.getD (2 * k) 0 &&
              e.2.2 != (parFn p).2.getD ((2 * k + 2) % (parFn p).2.length) 0) with
          | none => rw [length_encNat_eq_size]; simp
          | some e =>
            have hem := List.mem_of_find?_eq_some hf
            simp only [lits, List.mem_cons, List.not_mem_nil, or_false] at hem
            rcases hem with rfl | rfl | rfl
            · exact hget_vm g.1.2.1
            · exact hget_vm g.1.2.2.1
            · exact hget_vm g.1.2.2.2)
    (size := fun p => 128 * ((encIn p).length + 1) ^ 2)
    (PolyBounded.of_forall_le 128 2 fun _ => le_rfl)
    (fun p consumed st hpref hinv => by
      obtain ⟨hlen, hmem⟩ := hinv
      set L := (encIn p).length
      have hcyc_enc : (encList encNat p.2).length ≤ L := by
        have h := length_encPair (enc₁ := encP1) (enc₂ := encList encNat) p
        change L = _ at h; omega
      have hcyc_len : p.2.length ≤ L :=
        (SizedListEncoding.length_le (encA := encNat) p.2).trans hcyc_enc
      have hcyc'_len : (parFn p).2.length = p.2.length := by
        dsimp only [parFn]; split_ifs
        · rfl
        · simp
      have hcon_le : consumed.length ≤ L := by
        have h1 : consumed.length ≤ (List.range ((parFn p).2.length / 2)).length :=
          hpref.length_le
        rw [List.length_range, hcyc'_len] at h1; omega
      have hst2_enc : (encList encStepRec st.2).length ≤ L * (2 * (10 * L + 12) + 1) := by
        have h1 := length_encList_le encStepRec st.2 (b := 10 * L + 12) (fun r hr => by
          obtain ⟨h1, h2, h3⟩ := hmem r hr
          simp only [encStepRec, length_encPair, encBool_apply, List.length_singleton]
          omega)
        exact h1.trans (Nat.mul_le_mul_right _ (by omega))
      simp only [encAcc, length_encPair, encBool_apply, List.length_singleton]
      have hsq : L * L ≤ (L + 1) ^ 2 := by
        rw [sq]; exact Nat.mul_le_mul (Nat.le_succ L) (Nat.le_succ L)
      have h20L : L * (2 * (10 * L + 12) + 1) = 20 * (L * L) + 25 * L := by
        calc L * (2 * (10 * L + 12) + 1) = L * (20 * L + 25) := by congr 1; omega
          _ = L * (20 * L) + L * 25 := Nat.mul_add _ _ _
          _ = 20 * (L * L) + 25 * L := by rw [Nat.mul_left_comm, Nat.mul_comm L 25]
      have hL_sq : L ≤ (L + 1) ^ 2 := by
        have : L ≤ L + 1 := Nat.le_succ L
        have : L + 1 ≤ (L + 1) * (L + 1) := Nat.le_mul_self (L + 1)
        rw [sq]; omega
      have h1_le : 1 ≤ (L + 1) ^ 2 := Nat.one_le_pow _ _ (Nat.succ_pos L)
      omega)).1
  exact polyTime_congrL ((snd encBool (encList encStepRec)).comp hfold) fun _ => rfl

theorem computableInPolyTime_applyCycleForcing :
    ComputableInPolyTime
      (fun p : List VarVal × List ((ℕ × Bool) × ((ℕ × Bool) × (ℕ × Bool))) =>
        applyCycleForcing p.1 p.2)
      (encPair (encList encVarVal) (encList encStepRec))
      (encPair (encList encVarVal) encBool) := by
  let encIn := encPair (encList encVarVal) (encList encStepRec)
  have pVM := fst (encList encVarVal) (encList encStepRec)
  have pRecs := snd (encList encVarVal) (encList encStepRec)
  have pX0 : ComputableInPolyTime
      (fun p : List VarVal × List ((ℕ × Bool) × ((ℕ × Bool) × (ℕ × Bool))) =>
        p.2.head?.elim 0 fun r => r.2.1.1) encIn encNat := by
    have hhd := (headD (encA := encStepRec) (encL := encList encStepRec)
      ((0, false), ((0, false), (0, false)))).comp pRecs
    exact polyTime_congrL ((fst encNat encBool).comp ((fst _ _).comp ((snd _ _).comp hhd)))
      fun p => by rcases p with ⟨vm, recs⟩; cases recs <;> rfl
  have pDrop : ComputableInPolyTime
      (fun p : List VarVal × List ((ℕ × Bool) × ((ℕ × Bool) × (ℕ × Bool))) => p.2.drop 1)
      encIn (encList encStepRec) :=
    polyTime_congrL ((listTail encStepRec).comp pRecs) fun p => by
      rcases p with ⟨vm, recs⟩; cases recs <;> rfl
  have hstep1 : ComputableInPolyTime
      (fun q : (ℕ × List VarVal) × ((ℕ × Bool) × ((ℕ × Bool) × (ℕ × Bool))) =>
        setRootEquiv q.1.2 q.2.2.1.1 q.2.2.1.2 q.1.1)
      (encPair (encPair encNat (encList encVarVal)) encStepRec) (encList encVarVal) := by
    have qX0 := (fst encNat (encList encVarVal)).comp (fst _ encStepRec)
    have qVM := (snd encNat (encList encVarVal)).comp (fst _ encStepRec)
    have qR := snd (encPair encNat (encList encVarVal)) encStepRec
    have qRK := (fst encNat encBool).comp ((fst _ _).comp ((snd _ _).comp qR))
    have qPol := (snd encNat encBool).comp ((fst _ _).comp ((snd _ _).comp qR))
    exact computableInPolyTime_setRootEquiv.comp (qVM.prod (qRK.prod (qPol.prod qX0)))
  have hvm1 := (foldlWith_spec (encA := encStepRec) (encB := encList encVarVal)
    (encL := encList encStepRec) (encP := encNat)
    (step := fun x0 vm r => setRootEquiv vm r.2.1.1 r.2.1.2 x0)
    pX0 pDrop pVM hstep1
    (fun p _ vm =>
      vm.length = p.1.length ∧
      ∀ e ∈ vm, (encNat e.2.2).length ≤ (encIn p).length)
    (fun p => by
      refine ⟨rfl, fun e he => ?_⟩
      have h1 : (encList encVarVal p.1).length ≤ (encIn p).length := by
        have h := length_encPair (enc₁ := encList encVarVal) (enc₂ := encList encStepRec) p
        change (encIn p).length = _ at h; omega
      have h2 := (SizedListEncoding.length_elem_le (encA := encVarVal) p.1 e he).trans h1
      rw [length_encVarVal_le] at h2; omega)
    (fun p _ vm r _ hinv => by
      obtain ⟨hl, hb⟩ := hinv
      refine ⟨by simp [hl], fun e he => ?_⟩
      obtain ⟨e0, he0, rfl⟩ := List.mem_map.mp he
      split_ifs
      · dsimp only
        have hrec_enc : (encList encStepRec p.2).length ≤ (encIn p).length := by
          have h := length_encPair (enc₁ := encList encVarVal) (enc₂ := encList encStepRec) p
          change (encIn p).length = _ at h; omega
        cases hr : p.2 with
        | nil => rw [length_encNat_eq_size]; simp
        | cons r0 rs =>
          simp only [List.head?_cons, Option.elim_some]
          have h1 := (SizedListEncoding.length_elem_le (encA := encStepRec) p.2 r0
            (by simp [hr])).trans hrec_enc
          simp only [encStepRec, length_encPair] at h1; omega
      · exact hb e0 he0)
    (size := fun p => 16 * ((encIn p).length + 1) ^ 2)
    (PolyBounded.of_forall_le 16 2 fun _ => le_rfl)
    (fun p _ vm _ hinv => by
      obtain ⟨hl, hb⟩ := hinv
      set L := (encIn p).length
      have hvm_len : p.1.length ≤ L := by
        have h := length_encPair (enc₁ := encList encVarVal) (enc₂ := encList encStepRec) p
        have h1 : (encList encVarVal p.1).length ≤ L := by change L = _ at h; omega
        exact (SizedListEncoding.length_le (encA := encVarVal) p.1).trans h1
      have henc := length_encList_le encVarVal vm (b := L + 6) (fun e he => by
        rw [length_encVarVal_le]; have := hb e he; omega)
      have hbound : vm.length * (2 * (L + 6) + 1) ≤ L * (2 * L + 13) :=
        Nat.mul_le_mul (by omega) (by omega)
      have hsq : L * L ≤ (L + 1) ^ 2 := by
        rw [sq]; exact Nat.mul_le_mul (Nat.le_succ L) (Nat.le_succ L)
      have hL_sq : L ≤ (L + 1) ^ 2 := by
        have := Nat.le_mul_self (L + 1); rw [sq]; omega
      have h2L : L * (2 * L + 13) = 2 * (L * L) + 13 * L := by
        rw [Nat.mul_add, Nat.mul_left_comm, Nat.mul_comm L 13]
      omega)).1
  let encSt2 := encPair (encList encVarVal) encBool
  let step2 : (List VarVal × Bool) → ((ℕ × Bool) × ((ℕ × Bool) × (ℕ × Bool))) →
      List VarVal × Bool :=
    fun st r =>
      if st.2 then st
      else
        let e := st.1.getD r.2.2.1 (false, (false, 0))
        if !e.1 then
          if e.2.1 == r.2.2.2 then st else (st.1, true)
        else
          (setRootConst st.1 e.2.2 (r.2.2.2 == e.2.1), false)
  have hstep2 : ComputableInPolyTime
      (fun q : (List VarVal × Bool) × ((ℕ × Bool) × ((ℕ × Bool) × (ℕ × Bool))) =>
        step2 q.1 q.2)
      (encPair encSt2 encStepRec) encSt2 := by
    have qSt := fst encSt2 encStepRec
    have qR := snd encSt2 encStepRec
    have qVM := (fst (encList encVarVal) encBool).comp qSt
    have qConf := (snd (encList encVarVal) encBool).comp qSt
    have qU := (fst encNat encBool).comp ((snd _ _).comp ((snd _ _).comp qR))
    have qD := (snd encNat encBool).comp ((snd _ _).comp ((snd _ _).comp qR))
    have hE := listGetD_binary (encA := encVarVal) (false, (false, 0)) qVM qU
    have hE1 := (fst encBool _).comp hE
    have hEP := (fst encBool encNat).comp ((snd encBool _).comp hE)
    have hER := (snd encBool encNat).comp ((snd encBool _).comp hE)
    have hSet := computableInPolyTime_setRootConst.comp (qVM.prod (hER.prod (qD.beq hEP)))
    exact polyTime_congrL
      (qConf.ite qSt
        ((bool_not.comp hE1).ite
          ((hEP.beq qD).ite qSt (qVM.prod (const true)))
          (hSet.prod (const false))))
      fun _ => rfl
  have hfold2 := (foldlWith_spec (encA := encStepRec) (encB := encSt2)
    (encL := encList encStepRec) (encP := encBool)
    (step := fun _ => step2) (const false) pRecs (hvm1.prod (const false))
    (hstep2.comp (((snd encBool encSt2).comp (fst _ encStepRec)).prod (snd _ encStepRec)))
    (fun p _ st =>
      st.1.length = p.1.length ∧
      ∀ e ∈ st.1, (encNat e.2.2).length ≤ (encIn p).length)
    (fun p => by
      let x0 := p.2.head?.elim 0 fun r => r.2.1.1
      have hbase_inv : ∀ (l : List ((ℕ × Bool) × ((ℕ × Bool) × (ℕ × Bool)))) (vm : List VarVal),
          vm.length = p.1.length → (∀ e ∈ vm, (encNat e.2.2).length ≤ (encIn p).length) →
          (encNat x0).length ≤ (encIn p).length →
          let vmf := l.foldl (fun vm r => setRootEquiv vm r.2.1.1 r.2.1.2 x0) vm
          vmf.length = p.1.length ∧ ∀ e ∈ vmf, (encNat e.2.2).length ≤ (encIn p).length := by
        intro l; induction l with
        | nil => intro vm hl hb _; exact ⟨hl, hb⟩
        | cons r rs ih =>
          intro vm hl hb hx0
          refine ih _ (by simp [hl]) (fun e he => ?_) hx0
          obtain ⟨e0, he0, rfl⟩ := List.mem_map.mp he
          split_ifs
          · exact hx0
          · exact hb e0 he0
      have hx0_le : (encNat x0).length ≤ (encIn p).length := by
        have hrec_enc : (encList encStepRec p.2).length ≤ (encIn p).length := by
          have h := length_encPair (enc₁ := encList encVarVal) (enc₂ := encList encStepRec) p
          change (encIn p).length = _ at h; omega
        dsimp only [x0]
        cases hr : p.2 with
        | nil => rw [length_encNat_eq_size]; simp
        | cons r0 rs =>
          simp only [List.head?_cons, Option.elim_some]
          have h1 := (SizedListEncoding.length_elem_le (encA := encStepRec) p.2 r0
            (by simp [hr])).trans hrec_enc
          simp only [encStepRec, length_encPair] at h1; omega
      exact hbase_inv (p.2.drop 1) p.1 rfl (fun e he => by
        have h1 : (encList encVarVal p.1).length ≤ (encIn p).length := by
          have h := length_encPair (enc₁ := encList encVarVal) (enc₂ := encList encStepRec) p
          change (encIn p).length = _ at h; omega
        have h2 := (SizedListEncoding.length_elem_le (encA := encVarVal) p.1 e he).trans h1
        rw [length_encVarVal_le] at h2; omega) hx0_le)
    (fun p _ st r _ hinv => by
      obtain ⟨hl, hb⟩ := hinv
      dsimp only [step2]
      split_ifs
      · exact ⟨hl, hb⟩
      · exact ⟨hl, hb⟩
      · exact ⟨hl, hb⟩
      · refine ⟨by simp [hl], fun e he => ?_⟩
        obtain ⟨e0, he0, rfl⟩ := List.mem_map.mp he
        split_ifs
        · rw [length_encNat_eq_size]; simp
        · exact hb e0 he0)
    (size := fun p => 32 * ((encIn p).length + 1) ^ 2)
    (PolyBounded.of_forall_le 32 2 fun _ => le_rfl)
    (fun p _ st _ hinv => by
      obtain ⟨hl, hb⟩ := hinv
      set L := (encIn p).length
      have hvm_len : p.1.length ≤ L := by
        have h := length_encPair (enc₁ := encList encVarVal) (enc₂ := encList encStepRec) p
        have h1 : (encList encVarVal p.1).length ≤ L := by change L = _ at h; omega
        exact (SizedListEncoding.length_le (encA := encVarVal) p.1).trans h1
      have henc := length_encList_le encVarVal st.1 (b := L + 6) (fun e he => by
        rw [length_encVarVal_le]; have := hb e he; omega)
      have hbound : st.1.length * (2 * (L + 6) + 1) ≤ L * (2 * L + 13) :=
        Nat.mul_le_mul (by omega) (by omega)
      have hsq : L * L ≤ (L + 1) ^ 2 := by
        rw [sq]; exact Nat.mul_le_mul (Nat.le_succ L) (Nat.le_succ L)
      have hL_sq : L ≤ (L + 1) ^ 2 := by
        have := Nat.le_mul_self (L + 1); rw [sq]; omega
      have h1_le : 1 ≤ (L + 1) ^ 2 := Nat.one_le_pow _ _ (Nat.succ_pos L)
      have h2L : L * (2 * L + 13) = 2 * (L * L) + 13 * L := by
        rw [Nat.mul_add, Nat.mul_left_comm, Nat.mul_comm L 13]
      simp only [encSt2, length_encPair, encBool_apply, List.length_singleton]
      omega)).1
  exact polyTime_congrL hfold2 fun _ => rfl


end Papers.arxiv_2503_17114
