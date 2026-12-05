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

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
public import Papers.arxiv_2503_17114.SignedCycles3Conn
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LinearSpaceArith
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Fold
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option

/-!
# Polynomial-Time Computability of 3-Connected Signed Bipartite Cycle Finding

This module establishes `ComputableInPolyTime` for `cycleOfPaths`, `isCycleEdge`, `pickZeroMod4`,
and `findCycle3Conn` from `SignedCycles3Conn`.
-/

public section

namespace Papers.arxiv_2503_17114

open Turing.MultiTapeTM ComputableInPolyTime

private theorem polyTime_congr3 {α β : Type} {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    {f g : α → β} (hg : ComputableInPolyTime g encA encB) (h : ∀ x, f x = g x) :
    ComputableInPolyTime f encA encB := by
  rwa [show f = g from funext h]

private theorem computableInPolyTime_dropLast {α : Type} {encIn : α ↪ List Bool}
    {g : α → List ℕ} (hg : ComputableInPolyTime g encIn (encList encNat)) :
    ComputableInPolyTime (fun x => (g x).dropLast) encIn (encList encNat) :=
  polyTime_congr3
    (listTakeWithInput hg (unary_sub' ((length_list encNat).comp hg) (const 1)))
    fun x => by simp [List.dropLast_eq_take]

private theorem computableInPolyTime_getLastD0 {α : Type} {encIn : α ↪ List Bool}
    {g : α → List ℕ} (hg : ComputableInPolyTime g encIn (encList encNat)) :
    ComputableInPolyTime (fun x => (g x).getLast?.elim 0 id) encIn encNat :=
  polyTime_congr3
    (optionElimWithInput (body := fun _ a => a)
      ((head? encNat).comp ((listReverse encNat).comp hg)) (const 0) (snd encIn encNat))
    fun x => by simp only [Function.comp_def, List.head?_reverse]; rfl

theorem computableInPolyTime_cycleOfPaths :
    ComputableInPolyTime (fun p : List ℕ × List ℕ => cycleOfPaths p.1 p.2)
      (encPair (encList encNat) (encList encNat)) (encList encNat) := by
  have h := (listAppend encNat).comp
    ((computableInPolyTime_dropLast (fst (encList encNat) (encList encNat))).prod
      (computableInPolyTime_dropLast
        ((listReverse encNat).comp (snd (encList encNat) (encList encNat)))))
  exact polyTime_congr3 h fun _ => rfl

theorem computableInPolyTime_isCycleEdge :
    ComputableInPolyTime (fun p : List ℕ × (ℕ × ℕ) => isCycleEdge p.1 p.2.1 p.2.2)
      (encPair (encList encNat) (encPair encNat encNat)) encBool := by
  let encIn := encPair (encList encNat) (encPair encNat encNat)
  have hc : ComputableInPolyTime (fun p : List ℕ × (ℕ × ℕ) => p.1) encIn (encList encNat) :=
    fst _ _
  have hu : ComputableInPolyTime (fun p : List ℕ × (ℕ × ℕ) => p.2.1) encIn encNat :=
    (fst encNat encNat).comp (snd _ _)
  have hv : ComputableInPolyTime (fun p : List ℕ × (ℕ × ℕ) => p.2.2) encIn encNat :=
    (snd encNat encNat).comp (snd _ _)
  have hcond := bool_or' (bool_not.comp (contains hc hu)) (bool_not.comp (contains hc hv))
  have htail := (listTail encNat).comp (computableInPolyTime_rotateTo.comp (hu.prod hc))
  have hhd : ComputableInPolyTime (fun p : List ℕ × (ℕ × ℕ) =>
      (rotateTo p.2.1 p.1).tail.head? == some p.2.2) encIn encBool :=
    polyTime_congr3
      (optionElimWithInput (body := fun p a => a == p.2.2) ((head? encNat).comp htail)
        (const false) ((snd encIn encNat).beq (hv.comp (fst encIn encNat))))
      fun p => by dsimp only [Function.comp_def]; cases (rotateTo p.2.1 p.1).tail.head? <;> rfl
  have hlt : ComputableInPolyTime (fun p : List ℕ × (ℕ × ℕ) =>
      (rotateTo p.2.1 p.1).tail.getLast? == some p.2.2) encIn encBool :=
    polyTime_congr3
      (optionElimWithInput (body := fun p a => a == p.2.2)
        ((head? encNat).comp ((listReverse encNat).comp htail)) (const false)
        ((snd encIn encNat).beq (hv.comp (fst encIn encNat))))
      fun p => by
        simp only [Function.comp_def, List.head?_reverse]
        cases (rotateTo p.2.1 p.1).tail.getLast? <;> rfl
  exact polyTime_congr3 (hcond.ite (const false) (bool_or' hhd hlt)) fun _ => rfl

theorem computableInPolyTime_pickZeroMod4 :
    ComputableInPolyTime (fun p : List WEdge × List (List ℕ) => pickZeroMod4 p.1 p.2)
      (encPair (encList encWEdge) (encList (encList encNat))) (encOption (encList encNat)) := by
  let encIn := encPair (encList encWEdge) (encList (encList encNat))
  have hfind : ComputableInPolyTime
      (fun p : List WEdge × List (List ℕ) =>
        p.2.find? fun c => pathWeight p.1 (c ++ [c.headD 0]) % 4 == 0)
      encIn (encOption (encList encNat)) := by
    refine findWithInput (snd _ _) ?_
    have hedges : ComputableInPolyTime (fun q : (List WEdge × List (List ℕ)) × List ℕ => q.1.1)
        (encPair encIn (encList encNat)) (encList encWEdge) :=
      (fst (encList encWEdge) (encList (encList encNat))).comp (fst encIn (encList encNat))
    have hc : ComputableInPolyTime (fun q : (List WEdge × List (List ℕ)) × List ℕ => q.2)
        (encPair encIn (encList encNat)) (encList encNat) := snd encIn (encList encNat)
    have hhd := (headD (encA := encNat) (encL := encList encNat) 0).comp hc
    have hclosed := (listAppend encNat).comp (hc.prod (cons' hhd (const [])))
    have hwt := computableInPolyTime_pathWeight.comp (hedges.prod hclosed)
    exact polyTime_congr3 ((binary_mod.comp (hwt.prod (const 4))).beq (const 0)) fun _ => rfl
  exact polyTime_congr3 hfind fun _ => rfl

private def thetaBridgePick (edges : List WEdge) (q1 q2 q3 br : List ℕ) : Option (List ℕ) :=
  let i2 := q2.tail.dropLast
  let x := br.headD 0
  let y := br.getLast?.elim 0 id
  let pOne := q1
  let pTwo := if i2.contains y then q2 else q3
  let pThree := if i2.contains y then q3 else q2
  let r1 := takeUpTo pOne x
  let s1 := pOne.drop (indexOfNat pOne x)
  let r2 := takeUpTo pTwo y
  let s2 := pTwo.drop (indexOfNat pTwo y)
  let cyc1 := cycleOfPaths (r1 ++ br.tail) r2
  let cyc2 := cycleOfPaths s1 (br ++ s2.tail)
  let cyc3 := cycleOfPaths ((r1 ++ br.tail) ++ s2.tail) pThree
  let cyc4 := cycleOfPaths ((r2 ++ br.reverse.tail) ++ s1.tail) pThree
  pickZeroMod4 edges [cyc1, cyc2, cyc3, cyc4]

private theorem computableInPolyTime_thetaBridgePick :
    ComputableInPolyTime
      (fun q : (List WEdge × (List ℕ × List ℕ × List ℕ)) × List ℕ =>
        thetaBridgePick q.1.1 q.1.2.1 q.1.2.2.1 q.1.2.2.2 q.2)
      (encPair (encPair (encList encWEdge)
        (encPair (encList encNat) (encPair (encList encNat) (encList encNat)))) (encList encNat))
      (encOption (encList encNat)) := by
  let encL := encList encNat
  let encTri := encPair encL (encPair encL encL)
  let encA := encPair (encList encWEdge) encTri
  let encQ := encPair encA encL
  have qA := fst encA encL
  have qBr := snd encA encL
  have qE := (fst (encList encWEdge) encTri).comp qA
  have qTri := (snd (encList encWEdge) encTri).comp qA
  have qq1 := (fst encL (encPair encL encL)).comp qTri
  have qq2 := (fst encL encL).comp ((snd encL (encPair encL encL)).comp qTri)
  have qq3 := (snd encL encL).comp ((snd encL (encPair encL encL)).comp qTri)
  have qi2 := computableInPolyTime_dropLast ((listTail encNat).comp qq2)
  have qX := (headD (encA := encNat) (encL := encL) 0).comp qBr
  have qY := computableInPolyTime_getLastD0 qBr
  have hiy := contains qi2 qY
  have qpTwo := hiy.ite qq2 qq3
  have qpThree := hiy.ite qq3 qq2
  have qr1 := computableInPolyTime_takeUpTo.comp (qq1.prod qX)
  have qs1 := listDropWithInput qq1 (computableInPolyTime_indexOfNat.comp (qq1.prod qX))
  have qr2 := computableInPolyTime_takeUpTo.comp (qpTwo.prod qY)
  have qs2 := listDropWithInput qpTwo (computableInPolyTime_indexOfNat.comp (qpTwo.prod qY))
  have qBrT := (listTail encNat).comp qBr
  have qBrRT := (listTail encNat).comp ((listReverse encNat).comp qBr)
  have qs1T := (listTail encNat).comp qs1
  have qs2T := (listTail encNat).comp qs2
  have qr1Br := (listAppend encNat).comp (qr1.prod qBrT)
  have qC1 := computableInPolyTime_cycleOfPaths.comp (qr1Br.prod qr2)
  have qC2 := computableInPolyTime_cycleOfPaths.comp
    (qs1.prod ((listAppend encNat).comp (qBr.prod qs2T)))
  have qC3 := computableInPolyTime_cycleOfPaths.comp
    (((listAppend encNat).comp (qr1Br.prod qs2T)).prod qpThree)
  have qC4 := computableInPolyTime_cycleOfPaths.comp
    (((listAppend encNat).comp
      (((listAppend encNat).comp (qr2.prod qBrRT)).prod qs1T)).prod qpThree)
  exact polyTime_congr3
    (computableInPolyTime_pickZeroMod4.comp
      (qE.prod (cons' qC1 (cons' qC2 (cons' qC3 (cons' qC4 (const [])))))))
    fun _ => rfl

private theorem computableInPolyTime_findCycleFromTheta :
    ComputableInPolyTime
      (fun p : (WGraph × (ℕ × ℕ)) × (List ℕ × List ℕ × List ℕ) =>
        findCycleFromTheta p.1.1 p.1.2.1 p.1.2.2 p.2.1 p.2.2.1 p.2.2.2)
      (encPair (encPair encWGraph (encPair encNat encNat))
        (encPair (encList encNat) (encPair (encList encNat) (encList encNat))))
      (encOption (encList encNat)) := by
  let encL := encList encNat
  let encTri := encPair encL (encPair encL encL)
  let encG := encPair encWGraph (encPair encNat encNat)
  let encIn := encPair encG encTri
  have hG := (fst encWGraph (encPair encNat encNat)).comp (fst encG encTri)
  have hV := (fst encL (encPair (encList encBool) (encList encWEdge))).comp hG
  have hE := (snd (encList encBool) (encList encWEdge)).comp
    ((snd encL (encPair (encList encBool) (encList encWEdge))).comp hG)
  have hA := (fst encNat encNat).comp
    ((snd encWGraph (encPair encNat encNat)).comp (fst encG encTri))
  have hB := (snd encNat encNat).comp
    ((snd encWGraph (encPair encNat encNat)).comp (fst encG encTri))
  have hp1 := (fst encL (encPair encL encL)).comp (snd encG encTri)
  have hp2 := (fst encL encL).comp ((snd encL (encPair encL encL)).comp (snd encG encTri))
  have hp3 := (snd encL encL).comp ((snd encL (encPair encL encL)).comp (snd encG encTri))
  have hc12 := computableInPolyTime_cycleOfPaths.comp (hp1.prod hp2)
  have hc13 := computableInPolyTime_cycleOfPaths.comp (hp1.prod hp3)
  have hc23 := computableInPolyTime_cycleOfPaths.comp (hp2.prod hp3)
  have hpick1 := computableInPolyTime_pickZeroMod4.comp
    (hE.prod (cons' hc12 (cons' hc13 (cons' hc23 (const [])))))
  let ordFn : ((WGraph × (ℕ × ℕ)) × (List ℕ × List ℕ × List ℕ)) → List ℕ × List ℕ × List ℕ :=
    fun p =>
      if 3 ≤ p.2.1.length && 3 ≤ p.2.2.1.length then (p.2.1, p.2.2.1, p.2.2.2)
      else if 3 ≤ p.2.1.length && 3 ≤ p.2.2.2.length then (p.2.1, p.2.2.2, p.2.2.1)
      else (p.2.2.1, p.2.2.2, p.2.1)
  have hord : ComputableInPolyTime ordFn encIn encTri := by
    have hl1 := unary_le' (const 3) ((length_list encNat).comp hp1)
    have hl2 := unary_le' (const 3) ((length_list encNat).comp hp2)
    have hl3 := unary_le' (const 3) ((length_list encNat).comp hp3)
    exact polyTime_congr3
      ((bool_and' hl1 hl2).ite (hp1.prod (hp2.prod hp3))
        ((bool_and' hl1 hl3).ite (hp1.prod (hp3.prod hp2)) (hp2.prod (hp3.prod hp1))))
      fun _ => rfl
  have hq1 := (fst encL (encPair encL encL)).comp hord
  have hq2 := (fst encL encL).comp ((snd encL (encPair encL encL)).comp hord)
  have hq3 := (snd encL encL).comp ((snd encL (encPair encL encL)).comp hord)
  have hi1 := computableInPolyTime_dropLast ((listTail encNat).comp hq1)
  have hi2 := computableInPolyTime_dropLast ((listTail encNat).comp hq2)
  have hi3 := computableInPolyTime_dropLast ((listTail encNat).comp hq3)
  have hpredV : ComputableInPolyTime
      (fun p : ((WGraph × (ℕ × ℕ)) × (List ℕ × List ℕ × List ℕ)) × ℕ =>
        p.2 != p.1.1.2.1 && p.2 != p.1.1.2.2)
      (encPair (encPair encG encTri) encNat) encBool :=
    polyTime_congr3
      (bool_and' (bool_not.comp ((snd encIn encNat).beq (hA.comp (fst encIn encNat))))
        (bool_not.comp ((snd encIn encNat).beq (hB.comp (fst encIn encNat)))))
      fun _ => rfl
  have hverts' := filterWithInput (test := fun x v => v != x.1.2.1 && v != x.1.2.2) hV hpredV
  have hbfs := computableInPolyTime_bfsPath.comp
    ((hverts'.prod hE).prod (hi1.prod ((listAppend encNat).comp (hi2.prod hi3))))
  let bridgeBody :
      ((WGraph × (ℕ × ℕ)) × (List ℕ × List ℕ × List ℕ)) → List ℕ → Option (List ℕ) :=
    fun p br => thetaBridgePick p.1.1.2.2 (ordFn p).1 (ordFn p).2.1 (ordFn p).2.2 br
  have hbridge_some : ComputableInPolyTime
      (fun q : ((WGraph × (ℕ × ℕ)) × (List ℕ × List ℕ × List ℕ)) × List ℕ =>
        bridgeBody q.1 q.2)
      (encPair (encPair encG encTri) encL) (encOption encL) :=
    polyTime_congr3 (computableInPolyTime_thetaBridgePick.comp
      (((hE.comp (fst encIn encL)).prod (hord.comp (fst encIn encL))).prod (snd encIn encL)))
      fun _ => rfl
  have hnone_branch := optionElimWithInput (body := bridgeBody) hbfs (const none) hbridge_some
  have hsome_c : ComputableInPolyTime
      (fun q : ((WGraph × (ℕ × ℕ)) × (List ℕ × List ℕ × List ℕ)) × List ℕ => some q.2)
      (encPair (encPair encG encTri) encL) (encOption encL) :=
    polyTime_congr3 ((optionSome encL).comp (snd encIn encL)) fun _ => rfl
  have hall := optionElimWithInput (body := fun _ c => some c) hpick1 hnone_branch hsome_c
  exact polyTime_congr3 hall fun p => by
    dsimp only [Function.comp_def, bridgeBody, ordFn, thetaBridgePick]
    cases hpk : pickZeroMod4 p.1.1.2.2
        [cycleOfPaths p.2.1 p.2.2.1, cycleOfPaths p.2.1 p.2.2.2,
         cycleOfPaths p.2.2.1 p.2.2.2] with
    | some c => rw [findCycleFromTheta_of_pick hpk]; rfl
    | none =>
      rw [findCycleFromTheta_of_none hpk]
      simp only [Option.elim_none]
      cases bfsPath (p.1.1.1.filter fun v => v != p.1.2.1 && v != p.1.2.2) p.1.1.2.2 _ _ <;> rfl

theorem computableInPolyTime_findCycle3Conn :
    ComputableInPolyTime findCycle3Conn encWGraph (encOption (encList encNat)) := by
  have hV : ComputableInPolyTime (fun G : WGraph => G.1) encWGraph (encList encNat) := fst _ _
  have hE : ComputableInPolyTime (fun G : WGraph => G.2.2) encWGraph (encList encWEdge) :=
    (snd _ _).comp (snd _ _)
  have hhd := (head? encWEdge).comp hE
  let earFn : (((WGraph × WEdge) × List ℕ) × WEdge) → Option (List ℕ) := fun r =>
    if r.1.2.contains r.2.1 && r.1.2.contains r.2.2.1 then some [r.2.1, r.2.2.1]
    else
      let w0 := if !r.1.2.contains r.2.1 then r.2.1 else r.2.2.1
      match bfsPath r.1.1.1.1 r.1.1.1.2.2 [w0] r.1.2 with
      | none => none
      | some r1 =>
        let a := r1.getLast?.elim 0 id
        let vertsNoA := r.1.1.1.1.filter fun w => w != a
        let c0NoA := r.1.2.filter fun w => w != a
        match bfsPath vertsNoA r.1.1.1.2.2 r1.dropLast c0NoA with
        | none => none
        | some r2 => some (takeUpTo r1.reverse (r2.headD 0) ++ r2.tail)
  let thetaOfEar : (((WGraph × WEdge) × List ℕ) × WEdge) → List ℕ → Option (List ℕ) :=
    fun r p3 =>
      let a := p3.headD 0
      let b := p3.getLast?.elim 0 id
      let crot := rotateTo a r.1.2
      let idx := indexOfNat crot b
      let p1 := crot.take (idx + 1)
      let p2 := (crot.drop idx ++ [a]).reverse
      findCycleFromTheta r.1.1.1 a b p1 p2 p3
  let e1Fn : (WGraph × WEdge) × List ℕ → WEdge → Option (List ℕ) := fun q e1 =>
    (earFn (q, e1)).elim none (thetaOfEar (q, e1))
  let c0Fn : WGraph × WEdge → List ℕ → Option (List ℕ) := fun p c0 =>
    if pathWeight p.1.2.2 (c0 ++ [c0.headD 0]) % 4 == 0 then some c0
    else (p.1.2.2.find? fun e => !isCycleEdge c0 e.1 e.2.1).elim none (e1Fn (p, c0))
  let e0Fn : WGraph → WEdge → Option (List ℕ) := fun G e0 =>
    let edges' := G.2.2.filter fun e => !edgeMatches e0.1 e0.2.1 e
    (bfsPath G.1 edges' [e0.1] [e0.2.1]).elim none (c0Fn (G, e0))
  let encP := encPair encWGraph encWEdge
  let encQ := encPair encP (encList encNat)
  let encR := encPair encQ encWEdge
  have pG := fst encWGraph encWEdge
  have pV := hV.comp pG
  have pE := hE.comp pG
  have pU : ComputableInPolyTime (fun p : WGraph × WEdge => p.2.1) encP encNat :=
    (fst encNat _).comp (snd _ _)
  have pV0 : ComputableInPolyTime (fun p : WGraph × WEdge => p.2.2.1) encP encNat :=
    (fst encNat encBool).comp ((snd encNat _).comp (snd _ _))
  have pEdges' : ComputableInPolyTime
      (fun p : WGraph × WEdge => p.1.2.2.filter fun e => !edgeMatches p.2.1 p.2.2.1 e)
      encP (encList encWEdge) := by
    refine filterWithInput pE ?_
    exact bool_not.comp (computableInPolyTime_edgeMatches.comp
      (((pU.comp (fst _ _)).prod (pV0.comp (fst _ _))).prod (snd _ _)))
  have pBfs0 := computableInPolyTime_bfsPath.comp
    ((pV.prod pEdges').prod ((cons' pU (const [])).prod (cons' pV0 (const []))))
  have qG := pG.comp (fst encP (encList encNat))
  have qV := hV.comp qG
  have qE := hE.comp qG
  have qC0 := snd encP (encList encNat)
  have qClosed := (listAppend encNat).comp
    (qC0.prod (cons' ((headD (encA := encNat) (encL := encList encNat) 0).comp qC0) (const [])))
  have qTest := (binary_mod.comp
    ((computableInPolyTime_pathWeight.comp (qE.prod qClosed)).prod (const 4))).beq (const 0)
  have qFindE1 : ComputableInPolyTime
      (fun q : (WGraph × WEdge) × List ℕ =>
        q.1.1.2.2.find? fun e => !isCycleEdge q.2 e.1 e.2.1)
      encQ (encOption encWEdge) := by
    refine findWithInput qE ?_
    have h1 : ComputableInPolyTime (fun r : ((WGraph × WEdge) × List ℕ) × WEdge => r.2.1)
        encR encNat := (fst encNat _).comp (snd _ _)
    have h2 : ComputableInPolyTime (fun r : ((WGraph × WEdge) × List ℕ) × WEdge => r.2.2.1)
        encR encNat := (fst encNat encBool).comp ((snd encNat _).comp (snd _ _))
    exact bool_not.comp (computableInPolyTime_isCycleEdge.comp
      ((qC0.comp (fst _ _)).prod (h1.prod h2)))
  have rG := qG.comp (fst encQ encWEdge)
  have rV := hV.comp rG
  have rE := hE.comp rG
  have rC0 := qC0.comp (fst encQ encWEdge)
  have rU1 : ComputableInPolyTime (fun r : ((WGraph × WEdge) × List ℕ) × WEdge => r.2.1)
      encR encNat := (fst encNat _).comp (snd _ _)
  have rV1 : ComputableInPolyTime (fun r : ((WGraph × WEdge) × List ℕ) × WEdge => r.2.2.1)
      encR encNat := (fst encNat encBool).comp ((snd encNat _).comp (snd _ _))
  have rW0 := (bool_not.comp (contains rC0 rU1)).ite rU1 rV1
  have rBfs1 := computableInPolyTime_bfsPath.comp
    ((rV.prod rE).prod ((cons' rW0 (const [])).prod rC0))
  have hr1_body : ComputableInPolyTime
      (fun s : (((WGraph × WEdge) × List ℕ) × WEdge) × List ℕ =>
        let a := s.2.getLast?.elim 0 id
        let vertsNoA := s.1.1.1.1.1.filter fun w => w != a
        let c0NoA := s.1.1.2.filter fun w => w != a
        (bfsPath vertsNoA s.1.1.1.1.2.2 s.2.dropLast c0NoA).elim none fun r2 =>
          some (takeUpTo s.2.reverse (r2.headD 0) ++ r2.tail))
      (encPair encR (encList encNat)) (encOption (encList encNat)) := by
    let encS := encPair encR (encList encNat)
    have sV := rV.comp (fst encR (encList encNat))
    have sE := rE.comp (fst encR (encList encNat))
    have sC0 := rC0.comp (fst encR (encList encNat))
    have sR1 := snd encR (encList encNat)
    have sA := computableInPolyTime_getLastD0 sR1
    have sVertsNoA : ComputableInPolyTime
        (fun s => s.1.1.1.1.1.filter fun w => w != s.2.getLast?.elim 0 id)
        encS (encList encNat) := by
      refine filterWithInput sV ?_
      exact bool_not.comp ((snd _ _).beq (sA.comp (fst _ _)))
    have sC0NoA : ComputableInPolyTime
        (fun s => s.1.1.2.filter fun w => w != s.2.getLast?.elim 0 id)
        encS (encList encNat) := by
      refine filterWithInput sC0 ?_
      exact bool_not.comp ((snd _ _).beq (sA.comp (fst _ _)))
    have sBfs2 := computableInPolyTime_bfsPath.comp
      ((sVertsNoA.prod sE).prod ((computableInPolyTime_dropLast sR1).prod sC0NoA))
    have hr2_body : ComputableInPolyTime
        (fun t : ((((WGraph × WEdge) × List ℕ) × WEdge) × List ℕ) × List ℕ =>
          some (takeUpTo t.1.2.reverse (t.2.headD 0) ++ t.2.tail))
        (encPair encS (encList encNat)) (encOption (encList encNat)) := by
      have tR1Rev := (listReverse encNat).comp (sR1.comp (fst encS (encList encNat)))
      have tR2 := snd encS (encList encNat)
      have tW1 := (headD (encA := encNat) (encL := encList encNat) 0).comp tR2
      exact polyTime_congr3
        ((optionSome (encList encNat)).comp ((listAppend encNat).comp
          ((computableInPolyTime_takeUpTo.comp (tR1Rev.prod tW1)).prod
            ((listTail encNat).comp tR2))))
        fun _ => rfl
    exact polyTime_congr3
      (optionElimWithInput (body := fun s r2 => some (takeUpTo s.2.reverse (r2.headD 0) ++ r2.tail))
        sBfs2 (const none) hr2_body)
      fun _ => rfl
  have hEarOpt : ComputableInPolyTime earFn encR (encOption (encList encNat)) := by
    have h1 := optionElimWithInput
      (body := fun r r1 =>
        let a := r1.getLast?.elim 0 id
        let vertsNoA := r.1.1.1.1.filter fun w => w != a
        let c0NoA := r.1.2.filter fun w => w != a
        (bfsPath vertsNoA r.1.1.1.2.2 r1.dropLast c0NoA).elim none fun r2 =>
          some (takeUpTo r1.reverse (r2.headD 0) ++ r2.tail))
      rBfs1 (const none) hr1_body
    have h2 := (bool_and' (contains rC0 rU1) (contains rC0 rV1)).ite
      ((optionSome (encList encNat)).comp (cons' rU1 (cons' rV1 (const [])))) h1
    exact polyTime_congr3 h2 fun r => by
      dsimp only [earFn, Function.comp_def]
      split_ifs
      · rfl
      · cases bfsPath r.1.1.1.1 r.1.1.1.2.2 _ r.1.2 with
        | none => rfl
        | some r1 =>
          simp only [Option.elim_some]
          cases bfsPath _ r.1.1.1.2.2 r1.dropLast _ <;> rfl
      · cases bfsPath r.1.1.1.1 r.1.1.1.2.2 _ r.1.2 with
        | none => rfl
        | some r1 =>
          simp only [Option.elim_some]
          cases bfsPath _ r.1.1.1.2.2 r1.dropLast _ <;> rfl
  have hp3_body : ComputableInPolyTime
      (fun u : (((WGraph × WEdge) × List ℕ) × WEdge) × List ℕ => thetaOfEar u.1 u.2)
      (encPair encR (encList encNat)) (encOption (encList encNat)) := by
    have u1 := fst encR (encList encNat)
    have uP3 := snd encR (encList encNat)
    have uG := rG.comp u1
    have uC0 := rC0.comp u1
    have uA := (headD (encA := encNat) (encL := encList encNat) 0).comp uP3
    have uB := computableInPolyTime_getLastD0 uP3
    have uCrot := computableInPolyTime_rotateTo.comp (uA.prod uC0)
    have uIdx := computableInPolyTime_indexOfNat.comp (uCrot.prod uB)
    have uP1 := listTakeWithInput uCrot (unary_succ.comp uIdx)
    have uP2 := (listReverse encNat).comp
      ((listAppend encNat).comp ((listDropWithInput uCrot uIdx).prod (cons' uA (const []))))
    exact polyTime_congr3
      (computableInPolyTime_findCycleFromTheta.comp
        ((uG.prod (uA.prod uB)).prod (uP1.prod (uP2.prod uP3))))
      fun _ => rfl
  have he1_body : ComputableInPolyTime (fun r => e1Fn r.1 r.2) encR (encOption (encList encNat)) :=
    polyTime_congr3 (optionElimWithInput (body := thetaOfEar) hEarOpt (const none) hp3_body)
      fun _ => rfl
  have hc0_body : ComputableInPolyTime (fun q => c0Fn q.1 q.2) encQ (encOption (encList encNat)) :=
    polyTime_congr3
      (qTest.ite ((optionSome (encList encNat)).comp qC0)
        (optionElimWithInput (body := e1Fn) qFindE1 (const none) he1_body))
      fun _ => rfl
  have he0_body : ComputableInPolyTime (fun p => e0Fn p.1 p.2) encP (encOption (encList encNat)) :=
    polyTime_congr3 (optionElimWithInput (body := c0Fn) pBfs0 (const none) hc0_body)
      fun _ => rfl
  have hall := optionElimWithInput (body := e0Fn) hhd (const none) he0_body
  exact polyTime_congr3 hall fun G => by
    dsimp only [e0Fn, c0Fn, e1Fn, earFn, thetaOfEar, Function.comp_def]
    cases hhd : G.2.2.head? with
    | none => rw [findCycle3Conn_of_head_none hhd]; rfl
    | some e0 =>
      rw [findCycle3Conn_of_head_some hhd]
      simp only [Option.elim_some]
      cases bfsPath G.1 _ [e0.1] [e0.2.1] with
      | none => rfl
      | some c0 =>
        simp only [Option.elim_some]
        split_ifs
        · rfl
        · cases G.2.2.find? fun e => !isCycleEdge c0 e.1 e.2.1 with
          | none => rfl
          | some e1 =>
            simp only [Option.elim_some]
            split_ifs
            · rfl
            · cases bfsPath G.1 G.2.2 _ c0 with
              | none => rfl
              | some r1 =>
                dsimp only
                cases bfsPath _ G.2.2 r1.dropLast _ <;> rfl
            · cases bfsPath G.1 G.2.2 _ c0 with
              | none => rfl
              | some r1 =>
                dsimp only
                cases bfsPath _ G.2.2 r1.dropLast _ <;> rfl

end Papers.arxiv_2503_17114
