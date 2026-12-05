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

public import Papers.arxiv_2503_17114.SignedCycles3ConnPolyTime
public import Papers.arxiv_2503_17114.SignedCyclesReduce
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LinearSpaceArith
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Fold
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Size
import Mathlib.Tactic.Linarith

/-!
# Polynomial-Time Computability of `findZeroMod4Cycle`

This module proves `computableInPolyTime_findZeroMod4Cycle`: the deterministic `0 (mod 4)`
simple-cycle finder `findZeroMod4Cycle` of `SignedCyclesReduce.lean` runs in deterministic
polynomial time (`FP`) on `WGraph`, unconditionally under standard Lean axioms.

Together with `findZeroMod4Cycle_spec`, this provides the constructive polynomial-time engine for
finding `0 (mod 4)` cycles in dense `{1, 3}`-weighted bipartite graphs (used for `Mon-NC⁰₃-Avoid`
with linear stretch `m > n`).
-/

public section

namespace Papers.arxiv_2503_17114

open Turing.MultiTapeTM ComputableInPolyTime

/-! ### 1. Encodings and Local Combinator Helpers -/

/-- Encoding of a single step output `(G', liftOpt, foundOpt)`. -/
@[expose]
def encStepOut : (WGraph × Option LiftEntry × Option (List ℕ)) ↪ List Bool :=
  encPair encWGraph (encPair (encOption encLiftEntry) (encOption (encList encNat)))

/-- Encoding of the reduction loop state `ReduceState`. -/
@[expose]
def encReduceState : ReduceState ↪ List Bool :=
  encPair encWGraph (encPair (encList encLiftEntry) (encOption (encList encNat)))

private theorem polyTime_congrS {α β : Type} {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    {f g : α → β} (hg : ComputableInPolyTime g encA encB) (h : ∀ x, f x = g x) :
    ComputableInPolyTime f encA encB := by
  rwa [show f = g from funext h]

private theorem allWithInput {α γ : Type} {encA : α ↪ List Bool} {encIn : γ ↪ List Bool}
    {test : γ → α → Bool} {list : γ → List α}
    (hlist : ComputableInPolyTime list encIn (encList encA))
    (htest : ComputableInPolyTime (fun p : γ × α => test p.1 p.2) (encPair encIn encA) encBool) :
    ComputableInPolyTime (fun x => (list x).all (test x)) encIn encBool :=
  allWith htest id' hlist

private theorem binary_le' {α : Type} {input : α ↪ List Bool} {left right : α → ℕ}
    (hleft : ComputableInPolyTime left input encNat)
    (hright : ComputableInPolyTime right input encNat) :
    ComputableInPolyTime (fun a => decide (left a ≤ right a)) input encBool :=
  polyTime_congrS (bool_not.comp (binary_lt' hright hleft)) fun a => by
    dsimp only [Function.comp_def]
    by_cases h : left a ≤ right a
    · simp [h, Nat.not_lt.mpr h]
    · simp [h, Nat.lt_of_not_ge h]

private theorem unary_dense_lt {α : Type} {encIn : α ↪ List Bool} {a b : α → ℕ}
    (ha : ComputableInPolyTime a encIn encUnary)
    (hb : ComputableInPolyTime b encIn encUnary) :
    ComputableInPolyTime (fun x => decide (3 * a x < 2 * b x + 4)) encIn encBool :=
  unary_lt' (unary_mul' (const 3) ha) (unary_add' (unary_mul' (const 2) hb) (const 4))

/-! ### 2. Polynomial-Time Basic Graph Combinators -/

private theorem computableInPolyTime_vertDeg :
    ComputableInPolyTime (fun p : List WEdge × ℕ => vertDeg p.1 p.2)
      (encPair (encList encWEdge) encNat) encUnary := by
  let encIn := encPair (encList encWEdge) encNat
  have hfilt : ComputableInPolyTime
      (fun p : List WEdge × ℕ => p.1.filter fun e => e.1 == p.2 || e.2.1 == p.2)
      encIn (encList encWEdge) := by
    refine filterWithInput (fst _ _) ?_
    have hv : ComputableInPolyTime (fun q : (List WEdge × ℕ) × WEdge => q.1.2)
        (encPair encIn encWEdge) encNat := (snd (encList encWEdge) encNat).comp (fst _ _)
    have he1 : ComputableInPolyTime (fun q : (List WEdge × ℕ) × WEdge => q.2.1)
        (encPair encIn encWEdge) encNat := (fst encNat _).comp (snd _ _)
    have he2 : ComputableInPolyTime (fun q : (List WEdge × ℕ) × WEdge => q.2.2.1)
        (encPair encIn encWEdge) encNat := (fst encNat encBool).comp ((snd encNat _).comp (snd _ _))
    exact bool_or' (he1.beq hv) (he2.beq hv)
  exact polyTime_congrS ((length_list encWEdge).comp hfilt) fun _ => rfl

private theorem computableInPolyTime_inducedEdges :
    ComputableInPolyTime (fun p : List WEdge × List ℕ => inducedEdges p.1 p.2)
      (encPair (encList encWEdge) (encList encNat)) (encList encWEdge) := by
  let encIn := encPair (encList encWEdge) (encList encNat)
  refine filterWithInput (fst _ _) ?_
  have hvs : ComputableInPolyTime (fun q : (List WEdge × List ℕ) × WEdge => q.1.2)
      (encPair encIn encWEdge) (encList encNat) := (snd _ _).comp (fst _ _)
  have he1 : ComputableInPolyTime (fun q : (List WEdge × List ℕ) × WEdge => q.2.1)
      (encPair encIn encWEdge) encNat := (fst encNat _).comp (snd _ _)
  have he2 : ComputableInPolyTime (fun q : (List WEdge × List ℕ) × WEdge => q.2.2.1)
      (encPair encIn encWEdge) encNat := (fst encNat encBool).comp ((snd encNat _).comp (snd _ _))
  exact bool_and' (contains hvs he1) (contains hvs he2)

private theorem computableInPolyTime_mkWEdge :
    ComputableInPolyTime (fun p : (ℕ × ℕ) × Bool => mkWEdge p.1.1 p.1.2 p.2)
      (encPair (encPair encNat encNat) encBool) encWEdge := by
  let encIn := encPair (encPair encNat encNat) encBool
  have ha : ComputableInPolyTime (fun p : (ℕ × ℕ) × Bool => p.1.1) encIn encNat :=
    (fst encNat encNat).comp (fst _ _)
  have hb : ComputableInPolyTime (fun p : (ℕ × ℕ) × Bool => p.1.2) encIn encNat :=
    (snd encNat encNat).comp (fst _ _)
  have hpos : ComputableInPolyTime (fun p : (ℕ × ℕ) × Bool => p.2) encIn encBool := snd _ _
  exact polyTime_congrS ((binary_lt' ha hb).ite (ha.prod (hb.prod hpos)) (hb.prod (ha.prod hpos)))
    fun p => by
      rw [mkWEdge_eq_ite]
      by_cases h : p.1.1 < p.1.2 <;> simp [h]

private theorem computableInPolyTime_orderedPairs :
    ComputableInPolyTime orderedPairs (encList encNat) (encList (encPair encNat encNat)) := by
  refine flatMapWithInput id' ?_
  let encQ := encPair (encList encNat) encNat
  have hvs : ComputableInPolyTime (fun q : List ℕ × ℕ => q.1) encQ (encList encNat) := fst _ _
  have hx : ComputableInPolyTime (fun q : List ℕ × ℕ => q.2) encQ encNat := snd _ _
  have hfilt : ComputableInPolyTime (fun q : List ℕ × ℕ => q.1.filter fun y => decide (q.2 < y))
      encQ (encList encNat) := by
    refine filterWithInput hvs ?_
    exact binary_lt' (hx.comp (fst encQ encNat)) (snd encQ encNat)
  have hmap : ComputableInPolyTime
      (fun q : List ℕ × ℕ => (q.1.filter fun y => decide (q.2 < y)).map fun y => (q.2, y))
      encQ (encList (encPair encNat encNat)) :=
    mapWithInput hfilt ((hx.comp (fst encQ encNat)).prod (snd encQ encNat))
  exact polyTime_congrS hmap fun _ => rfl

private theorem computableInPolyTime_handleDeg2Cut :
    ComputableInPolyTime
      (fun p : ((List Bool × (ℕ × ℕ)) × (List ℕ × List WEdge)) ×
          ((List ℕ × List ℕ) × List WEdge) =>
        handleDeg2Cut p.1.1.1 p.1.1.2.1 p.1.1.2.2 p.1.2.1 p.1.2.2 p.2.1.1 p.2.1.2 p.2.2)
      (encPair (encPair (encPair (encList encBool) (encPair encNat encNat))
        (encPair (encList encNat) (encList encWEdge)))
        (encPair (encPair (encList encNat) (encList encNat)) (encList encWEdge)))
      encStepOut := by
  let encA := encPair (encList encBool) (encPair encNat encNat)
  let encB := encPair (encList encNat) (encList encWEdge)
  let encC := encPair (encPair (encList encNat) (encList encNat)) (encList encWEdge)
  let encIn := encPair (encPair encA encB) encC
  have hcol : ComputableInPolyTime (fun p => p.1.1.1) encIn (encList encBool) :=
    (fst _ _).comp ((fst _ _).comp (fst _ _))
  have hx : ComputableInPolyTime (fun p => p.1.1.2.1) encIn encNat :=
    (fst _ _).comp ((snd _ _).comp ((fst _ _).comp (fst _ _)))
  have hy : ComputableInPolyTime (fun p => p.1.1.2.2) encIn encNat :=
    (snd _ _).comp ((snd _ _).comp ((fst _ _).comp (fst _ _)))
  have hVb : ComputableInPolyTime (fun p => p.1.2.1) encIn (encList encNat) :=
    (fst _ _).comp ((snd _ _).comp (fst _ _))
  have hEb : ComputableInPolyTime (fun p => p.1.2.2) encIn (encList encWEdge) :=
    (snd _ _).comp ((snd _ _).comp (fst _ _))
  have hpS : ComputableInPolyTime (fun p => p.2.1.1) encIn (encList encNat) :=
    (fst _ _).comp ((fst _ _).comp (snd _ _))
  have hpB : ComputableInPolyTime (fun p => p.2.1.2) encIn (encList encNat) :=
    (snd _ _).comp ((fst _ _).comp (snd _ _))
  have hEf : ComputableInPolyTime (fun p => p.2.2) encIn (encList encWEdge) :=
    (snd _ _).comp (snd _ _)
  have hGb : ComputableInPolyTime (fun p => (p.1.2.1, p.1.1.1, p.1.2.2)) encIn encWGraph :=
    hVb.prod (hcol.prod hEb)
  have hdense := unary_dense_lt ((length_list encNat).comp hVb) ((length_list encWEdge).comp hEb)
  have hthen : ComputableInPolyTime
      (fun p => ((p.1.2.1, p.1.1.1, p.1.2.2), (none : Option LiftEntry), (none : Option (List ℕ))))
      encIn encStepOut :=
    hGb.prod ((const (encIn := encIn) (encOut := encOption encLiftEntry) none).prod
      (const (encIn := encIn) (encOut := encOption (encList encNat)) none))
  -- Inner vertices `Vbig.filter (v != x && v != y)`
  have hinner : ComputableInPolyTime
      (fun p => p.1.2.1.filter fun v => v != p.1.1.2.1 && v != p.1.1.2.2)
      encIn (encList encNat) := by
    refine filterWithInput hVb ?_
    exact bool_and' (bool_not.comp ((snd encIn encNat).beq (hx.comp (fst encIn encNat))))
      (bool_not.comp ((snd encIn encNat).beq (hy.comp (fst encIn encNat))))
  have hVz : ComputableInPolyTime
      (fun q : (((List Bool × (ℕ × ℕ)) × (List ℕ × List WEdge)) ×
          ((List ℕ × List ℕ) × List WEdge)) × ℕ =>
        q.1.1.2.1.filter fun v => v != q.2)
      (encPair encIn encNat) (encList encNat) := by
    refine filterWithInput (hVb.comp (fst encIn encNat)) ?_
    exact bool_not.comp ((snd (encPair encIn encNat) encNat).beq
      ((snd encIn encNat).comp (fst (encPair encIn encNat) encNat)))
  have hR : ComputableInPolyTime
      (fun q : (((List Bool × (ℕ × ℕ)) × (List ℕ × List WEdge)) ×
          ((List ℕ × List ℕ) × List WEdge)) × ℕ =>
        bfsReachable (q.1.1.2.1.filter fun v => v != q.2) q.1.1.2.2 [q.1.1.1.2.1])
      (encPair encIn encNat) (encList encNat) :=
    polyTime_congrS (computableInPolyTime_bfsReachable.comp
      ((hVz.prod (hEb.comp (fst encIn encNat))).prod
        (cons' (hx.comp (fst encIn encNat)) (const []))))
      fun _ => rfl
  have hfind : ComputableInPolyTime
      (fun p => (p.1.2.1.filter fun v => v != p.1.1.2.1 && v != p.1.1.2.2).find? fun z =>
        !(bfsReachable (p.1.2.1.filter fun v => v != z) p.1.2.2 [p.1.1.2.1]).contains p.1.1.2.2)
      encIn (encOption encNat) := by
    refine findWithInput hinner ?_
    exact bool_not.comp (contains hR (hy.comp (fst encIn encNat)))
  -- `some z` branch
  have hsome : ComputableInPolyTime
      (fun q : (((List Bool × (ℕ × ℕ)) × (List ℕ × List WEdge)) ×
          ((List ℕ × List ℕ) × List WEdge)) × ℕ =>
        let Vz := q.1.1.2.1.filter fun v => v != q.2
        let R := bfsReachable Vz q.1.1.2.2 [q.1.1.1.2.1]
        let Q := Vz.filter fun v => !R.contains v
        let Hx := q.2 :: R
        let Hy := q.2 :: Q
        let Ex := inducedEdges q.1.1.2.2 Hx
        let Ey := inducedEdges q.1.1.2.2 Hy
        if 3 * Hx.length < 2 * Ex.length + 4 then ((Hx, q.1.1.1.1, Ex), none, none)
        else ((Hy, q.1.1.1.1, Ey), none, none))
      (encPair encIn encNat) encStepOut := by
    let encQ := encPair encIn encNat
    have hQ : ComputableInPolyTime
        (fun q => (q.1.1.2.1.filter fun v => v != q.2).filter fun v =>
          !(bfsReachable (q.1.1.2.1.filter fun v => v != q.2) q.1.1.2.2 [q.1.1.1.2.1]).contains v)
        encQ (encList encNat) := by
      refine filterWithInput hVz ?_
      exact bool_not.comp (contains (hR.comp (fst encQ encNat)) (snd encQ encNat))
    have hHx := cons' (snd encIn encNat) hR
    have hHy := cons' (snd encIn encNat) hQ
    have hEx := computableInPolyTime_inducedEdges.comp ((hEb.comp (fst encIn encNat)).prod hHx)
    have hEy := computableInPolyTime_inducedEdges.comp ((hEb.comp (fst encIn encNat)).prod hHy)
    have hdx := unary_dense_lt ((length_list encNat).comp hHx) ((length_list encWEdge).comp hEx)
    have hGx := hHx.prod ((hcol.comp (fst encIn encNat)).prod hEx)
    have hGy := hHy.prod ((hcol.comp (fst encIn encNat)).prod hEy)
    have hnn := (const (encIn := encQ) (encOut := encOption encLiftEntry) none).prod
      (const (encIn := encQ) (encOut := encOption (encList encNat)) none)
    exact polyTime_congrS (hdx.ite (hGx.prod hnn) (hGy.prod hnn)) fun _ => by simp
  -- `none` branch: `mengerTwoPaths`
  have hnone : ComputableInPolyTime
      (fun p =>
        let qs := mengerTwoPaths p.1.2.1 p.1.2.2 p.2.1.2
        let found := pickZeroMod4 p.2.2
          [cycleOfPaths p.2.1.1 qs.1, cycleOfPaths p.2.1.1 qs.2, cycleOfPaths qs.1 qs.2]
        ((p.1.2.1, p.1.1.1, p.1.2.2), none, found))
      encIn encStepOut := by
    have hqs := computableInPolyTime_mengerTwoPaths.comp ((hVb.prod hEb).prod hpB)
    have hq1 := (fst (encList encNat) (encList encNat)).comp hqs
    have hq2 := (snd (encList encNat) (encList encNat)).comp hqs
    have hc1 := computableInPolyTime_cycleOfPaths.comp (hpS.prod hq1)
    have hc2 := computableInPolyTime_cycleOfPaths.comp (hpS.prod hq2)
    have hc3 := computableInPolyTime_cycleOfPaths.comp (hq1.prod hq2)
    have hcands := cons' hc1 (cons' hc2 (cons' hc3 (const [])))
    have hfound := computableInPolyTime_pickZeroMod4.comp (hEf.prod hcands)
    exact polyTime_congrS
      (hGb.prod ((const (encIn := encIn) (encOut := encOption encLiftEntry) none).prod hfound))
      fun _ => rfl
  have helse := optionElimWithInput
    (body := fun (p : ((List Bool × (ℕ × ℕ)) × (List ℕ × List WEdge)) ×
        ((List ℕ × List ℕ) × List WEdge)) (z : ℕ) =>
      let Vz := p.1.2.1.filter fun v => v != z
      let R := bfsReachable Vz p.1.2.2 [p.1.1.2.1]
      let Q := Vz.filter fun v => !R.contains v
      let Hx := z :: R
      let Hy := z :: Q
      let Ex := inducedEdges p.1.2.2 Hx
      let Ey := inducedEdges p.1.2.2 Hy
      if 3 * Hx.length < 2 * Ex.length + 4 then ((Hx, p.1.1.1, Ex), none, none)
      else ((Hy, p.1.1.1, Ey), none, none))
    hfind hnone hsome
  exact polyTime_congrS (hdense.ite hthen helse) fun p => by
    dsimp only [Function.comp_def]
    by_cases h : 3 * p.1.2.1.length < 2 * p.1.2.2.length + 4
    · rw [handleDeg2Cut_of_dense h]; simp [h]
    · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte]
      cases hz : (p.1.2.1.filter fun v => v != p.1.1.2.1 && v != p.1.1.2.2).find?
        (fun z => !(bfsReachable (p.1.2.1.filter fun v => v != z) p.1.2.2 [p.1.1.2.1]).contains
          p.1.1.2.2) with
      | some z => rw [handleDeg2Cut_of_cut h hz]; rfl
      | none => rw [handleDeg2Cut_of_no_cut h hz]; rfl

/-! ### 3. Polynomial-Time Computability of `reduceStepRaw`, Guards, and `reduceStep` -/

private theorem computableInPolyTime_reduceStepCase4 :
    ComputableInPolyTime
      (fun q : WGraph × (ℕ × ℕ) =>
        let G := q.1
        let V := G.1
        let color := G.2.1
        let E := G.2.2
        let x := q.2.1
        let y := q.2.2
        let Vxy := V.filter fun w => w != x && w != y
        let A := bfsReachable Vxy E [Vxy.headD 0]
        let B := Vxy.filter fun v => !A.contains v
        let V1 := x :: y :: A
        let V2 := x :: y :: B
        let Eno := E.filter fun e => !edgeMatches x y e
        let E1 := inducedEdges Eno V1
        let E2 := inducedEdges Eno V2
        let p1 := (bfsPath V1 E1 [x] [y]).elim [x, y] id
        let p2 := (bfsPath V2 E2 [x] [y]).elim [x, y] id
        if (pathWeight E p1 + pathWeight E p2) % 4 == 0 then
          (G, none, some (cycleOfPaths p1 p2))
        else if color.getD x false != color.getD y false then
          if hasEdge E x y && (edgeWeightOf E x y + pathWeight E p1) % 4 == 0 then
            (G, none, some p1)
          else
            let pos2 := pathWeight E p2 % 4 == 1
            let pos1 := pathWeight E p1 % 4 == 1
            if 3 * V1.length < 2 * (E1.length + 1) + 4 then
              ((V1, color, mkWEdge x y pos2 :: E1), some (x, none, y, p2), none)
            else
              ((V2, color, mkWEdge x y pos1 :: E2), some (x, none, y, p1), none)
        else
          if A.length == 1 then handleDeg2Cut color x y V2 E2 p1 p2 E
          else if B.length == 1 then handleDeg2Cut color x y V1 E1 p2 p1 E
          else
            let z := color.length
            let color' := color ++ [!color.getD x false]
            let pos2 := !(pathWeight E p2 % 4 == 0)
            let pos1 := !(pathWeight E p1 % 4 == 0)
            if 3 * (V1.length + 1) < 2 * (E1.length + 2) + 4 then
              ((z :: V1, color', mkWEdge x z true :: mkWEdge y z pos2 :: E1),
                some (x, some z, y, p2), none)
            else
              ((z :: V2, color', mkWEdge x z true :: mkWEdge y z pos1 :: E2),
                some (x, some z, y, p1), none))
      (encPair encWGraph (encPair encNat encNat)) encStepOut := by
  let encQ := encPair encWGraph (encPair encNat encNat)
  have hG : ComputableInPolyTime (fun q : WGraph × (ℕ × ℕ) => q.1) encQ encWGraph := fst _ _
  have hV : ComputableInPolyTime (fun q : WGraph × (ℕ × ℕ) => q.1.1) encQ (encList encNat) :=
    (fst _ _).comp hG
  have hC : ComputableInPolyTime (fun q : WGraph × (ℕ × ℕ) => q.1.2.1) encQ (encList encBool) :=
    (fst _ _).comp ((snd _ _).comp hG)
  have hE : ComputableInPolyTime (fun q : WGraph × (ℕ × ℕ) => q.1.2.2) encQ (encList encWEdge) :=
    (snd _ _).comp ((snd _ _).comp hG)
  have hx : ComputableInPolyTime (fun q : WGraph × (ℕ × ℕ) => q.2.1) encQ encNat :=
    (fst encNat encNat).comp (snd _ _)
  have hy : ComputableInPolyTime (fun q : WGraph × (ℕ × ℕ) => q.2.2) encQ encNat :=
    (snd encNat encNat).comp (snd _ _)
  have hVxy : ComputableInPolyTime
      (fun q : WGraph × (ℕ × ℕ) => q.1.1.filter fun w => w != q.2.1 && w != q.2.2)
      encQ (encList encNat) := by
    refine filterWithInput hV ?_
    exact bool_and' (bool_not.comp ((snd encQ encNat).beq (hx.comp (fst encQ encNat))))
      (bool_not.comp ((snd encQ encNat).beq (hy.comp (fst encQ encNat))))
  have hA : ComputableInPolyTime
      (fun q : WGraph × (ℕ × ℕ) =>
        let Vxy := q.1.1.filter fun w => w != q.2.1 && w != q.2.2
        bfsReachable Vxy q.1.2.2 [Vxy.headD 0])
      encQ (encList encNat) :=
    polyTime_congrS (computableInPolyTime_bfsReachable.comp
      ((hVxy.prod hE).prod
        (cons' ((headD (encA := encNat) (encL := encList encNat) 0).comp hVxy) (const []))))
      fun _ => rfl
  have hB : ComputableInPolyTime
      (fun q : WGraph × (ℕ × ℕ) =>
        let Vxy := q.1.1.filter fun w => w != q.2.1 && w != q.2.2
        let A := bfsReachable Vxy q.1.2.2 [Vxy.headD 0]
        Vxy.filter fun v => !A.contains v)
      encQ (encList encNat) := by
    refine filterWithInput hVxy ?_
    exact bool_not.comp (contains (hA.comp (fst encQ encNat)) (snd encQ encNat))
  have hV1 := cons' hx (cons' hy hA)
  have hV2 := cons' hx (cons' hy hB)
  have hEno : ComputableInPolyTime
      (fun q : WGraph × (ℕ × ℕ) => q.1.2.2.filter fun e => !edgeMatches q.2.1 q.2.2 e)
      encQ (encList encWEdge) := by
    refine filterWithInput hE ?_
    exact bool_not.comp (computableInPolyTime_edgeMatches.comp
      (((hx.comp (fst encQ encWEdge)).prod (hy.comp (fst encQ encWEdge))).prod
        (snd encQ encWEdge)))
  have hE1 := computableInPolyTime_inducedEdges.comp (hEno.prod hV1)
  have hE2 := computableInPolyTime_inducedEdges.comp (hEno.prod hV2)
  have hxyPair := cons' hx (cons' hy (const []))
  have hp1 : ComputableInPolyTime
      (fun q : WGraph × (ℕ × ℕ) =>
        let Vxy := q.1.1.filter fun w => w != q.2.1 && w != q.2.2
        let A := bfsReachable Vxy q.1.2.2 [Vxy.headD 0]
        let V1 := q.2.1 :: q.2.2 :: A
        let E1 := inducedEdges (q.1.2.2.filter fun e => !edgeMatches q.2.1 q.2.2 e) V1
        (bfsPath V1 E1 [q.2.1] [q.2.2]).elim [q.2.1, q.2.2] id)
      encQ (encList encNat) :=
    polyTime_congrS (optionGetDWithInput (computableInPolyTime_bfsPath.comp
      ((hV1.prod hE1).prod ((cons' hx (const [])).prod (cons' hy (const []))))) hxyPair)
      fun q => by
        dsimp only [Function.comp_def]
        cases bfsPath (q.2.1 :: q.2.2 ::
            bfsReachable (q.1.1.filter fun w => w != q.2.1 && w != q.2.2)
              q.1.2.2 [(q.1.1.filter fun w => w != q.2.1 && w != q.2.2).headD 0])
          (inducedEdges (q.1.2.2.filter fun e => !edgeMatches q.2.1 q.2.2 e)
            (q.2.1 :: q.2.2 :: bfsReachable (q.1.1.filter fun w => w != q.2.1 && w != q.2.2)
              q.1.2.2 [(q.1.1.filter fun w => w != q.2.1 && w != q.2.2).headD 0]))
          [q.2.1] [q.2.2] <;> rfl
  have hp2 : ComputableInPolyTime
      (fun q : WGraph × (ℕ × ℕ) =>
        let Vxy := q.1.1.filter fun w => w != q.2.1 && w != q.2.2
        let A := bfsReachable Vxy q.1.2.2 [Vxy.headD 0]
        let B := Vxy.filter fun v => !A.contains v
        let V2 := q.2.1 :: q.2.2 :: B
        let E2 := inducedEdges (q.1.2.2.filter fun e => !edgeMatches q.2.1 q.2.2 e) V2
        (bfsPath V2 E2 [q.2.1] [q.2.2]).elim [q.2.1, q.2.2] id)
      encQ (encList encNat) :=
    polyTime_congrS (optionGetDWithInput (computableInPolyTime_bfsPath.comp
      ((hV2.prod hE2).prod ((cons' hx (const [])).prod (cons' hy (const []))))) hxyPair)
      fun q => by
        dsimp only [Function.comp_def]
        cases bfsPath (q.2.1 :: q.2.2 :: (q.1.1.filter fun w => w != q.2.1 && w != q.2.2).filter
            fun v => !(bfsReachable (q.1.1.filter fun w => w != q.2.1 && w != q.2.2) q.1.2.2
              [(q.1.1.filter fun w => w != q.2.1 && w != q.2.2).headD 0]).contains v)
          (inducedEdges (q.1.2.2.filter fun e => !edgeMatches q.2.1 q.2.2 e)
            (q.2.1 :: q.2.2 :: (q.1.1.filter fun w => w != q.2.1 && w != q.2.2).filter
              fun v => !(bfsReachable (q.1.1.filter fun w => w != q.2.1 && w != q.2.2) q.1.2.2
                [(q.1.1.filter fun w => w != q.2.1 && w != q.2.2).headD 0]).contains v))
          [q.2.1] [q.2.2] <;> rfl
  have hw1 := computableInPolyTime_pathWeight.comp (hE.prod hp1)
  have hw2 := computableInPolyTime_pathWeight.comp (hE.prod hp2)
  have hsum0 := (binary_mod.comp ((binary_add' hw1 hw2).prod (const 4))).beq (const 0)
  have hnoneL := const (encIn := encQ) (encOut := encOption encLiftEntry) none
  have hnoneF := const (encIn := encQ) (encOut := encOption (encList encNat)) none
  have hbr0 := hG.prod (hnoneL.prod ((optionSome (encList encNat)).comp
    (computableInPolyTime_cycleOfPaths.comp (hp1.prod hp2))))
  have hcolX := listGetD_binary (encA := encBool) false hC hx
  have hcolY := listGetD_binary (encA := encBool) false hC hy
  have hcolNe := bool_not.comp (hcolX.beq hcolY)
  -- Subcase 4a
  have hedge0 := bool_and' (computableInPolyTime_hasEdge.comp (hE.prod (hx.prod hy)))
    ((binary_mod.comp ((binary_add'
      (computableInPolyTime_edgeWeightOf.comp (hE.prod (hx.prod hy))) hw1).prod
      (const 4))).beq (const 0))
  have hbr4a_found := hG.prod (hnoneL.prod ((optionSome (encList encNat)).comp hp1))
  have hpos2a := (binary_mod.comp (hw2.prod (const 4))).beq (const 1)
  have hpos1a := (binary_mod.comp (hw1.prod (const 4))).beq (const 1)
  have hd4a := unary_dense_lt ((length_list encNat).comp hV1)
    (unary_succ.comp ((length_list encWEdge).comp hE1))
  have h4a_1 := (hV1.prod (hC.prod (cons' (computableInPolyTime_mkWEdge.comp
    ((hx.prod hy).prod hpos2a)) hE1))).prod
    (((optionSome encLiftEntry).comp (hx.prod ((const (encIn := encQ)
      (encOut := encOption encNat) none).prod (hy.prod hp2)))).prod hnoneF)
  have h4a_2 := (hV2.prod (hC.prod (cons' (computableInPolyTime_mkWEdge.comp
    ((hx.prod hy).prod hpos1a)) hE2))).prod
    (((optionSome encLiftEntry).comp (hx.prod ((const (encIn := encQ)
      (encOut := encOption encNat) none).prod (hy.prod hp1)))).prod hnoneF)
  have hbr4a := hedge0.ite hbr4a_found (hd4a.ite h4a_1 h4a_2)
  -- Subcase 4b
  have hA1 := unary_beq ((length_list encNat).comp hA) (const 1)
  have hB1 := unary_beq ((length_list encNat).comp hB) (const 1)
  have hdegA := computableInPolyTime_handleDeg2Cut.comp
    (((hC.prod (hx.prod hy)).prod (hV2.prod hE2)).prod ((hp1.prod hp2).prod hE))
  have hdegB := computableInPolyTime_handleDeg2Cut.comp
    (((hC.prod (hx.prod hy)).prod (hV1.prod hE1)).prod ((hp2.prod hp1).prod hE))
  have hz := unary_to_binary.comp ((length_list encBool).comp hC)
  have hC' := (listAppend encBool).comp (hC.prod (cons' (bool_not.comp hcolX) (const [])))
  have hpos2b := bool_not.comp ((binary_mod.comp (hw2.prod (const 4))).beq (const 0))
  have hpos1b := bool_not.comp ((binary_mod.comp (hw1.prod (const 4))).beq (const 0))
  have hd4b := unary_dense_lt (unary_succ.comp ((length_list encNat).comp hV1))
    (unary_add' ((length_list encWEdge).comp hE1) (const 2))
  have h4b_1 := ((cons' hz hV1).prod (hC'.prod
    (cons' (computableInPolyTime_mkWEdge.comp ((hx.prod hz).prod (const true)))
      (cons' (computableInPolyTime_mkWEdge.comp ((hy.prod hz).prod hpos2b)) hE1)))).prod
    (((optionSome encLiftEntry).comp (hx.prod (((optionSome encNat).comp hz).prod
      (hy.prod hp2)))).prod hnoneF)
  have h4b_2 := ((cons' hz hV2).prod (hC'.prod
    (cons' (computableInPolyTime_mkWEdge.comp ((hx.prod hz).prod (const true)))
      (cons' (computableInPolyTime_mkWEdge.comp ((hy.prod hz).prod hpos1b)) hE2)))).prod
    (((optionSome encLiftEntry).comp (hx.prod (((optionSome encNat).comp hz).prod
      (hy.prod hp1)))).prod hnoneF)
  have hbr4b := hA1.ite hdegA (hB1.ite hdegB (hd4b.ite h4b_1 h4b_2))
  exact polyTime_congrS (hsum0.ite hbr0 (hcolNe.ite hbr4a hbr4b)) fun _ => by
    simp only [Function.comp_def, decide_eq_true_eq, _root_.bne]

private theorem computableInPolyTime_reduceStepRaw :
    ComputableInPolyTime reduceStepRaw encWGraph encStepOut := by
  have hV : ComputableInPolyTime (fun G : WGraph => G.1) encWGraph (encList encNat) := fst _ _
  have hC : ComputableInPolyTime (fun G : WGraph => G.2.1) encWGraph (encList encBool) :=
    (fst _ _).comp (snd _ _)
  have hE : ComputableInPolyTime (fun G : WGraph => G.2.2) encWGraph (encList encWEdge) :=
    (snd _ _).comp (snd _ _)
  have hnoneL := const (encIn := encWGraph) (encOut := encOption encLiftEntry) none
  have hnoneF := const (encIn := encWGraph) (encOut := encOption (encList encNat)) none
  -- Case 1
  have hf1 : ComputableInPolyTime
      (fun G : WGraph => G.1.find? fun v => decide (vertDeg G.2.2 v ≤ 1))
      encWGraph (encOption encNat) := by
    refine findWithInput hV ?_
    exact unary_le' (computableInPolyTime_vertDeg.comp
      ((hE.comp (fst encWGraph encNat)).prod (snd encWGraph encNat))) (const 1)
  have hcase1 : ComputableInPolyTime
      (fun p : WGraph × ℕ =>
        let V' := p.1.1.filter fun w => w != p.2
        ((V', p.1.2.1, inducedEdges p.1.2.2 V'), (none : Option LiftEntry),
          (none : Option (List ℕ))))
      (encPair encWGraph encNat) encStepOut := by
    let encP := encPair encWGraph encNat
    have hV' : ComputableInPolyTime (fun p : WGraph × ℕ => p.1.1.filter fun w => w != p.2)
        encP (encList encNat) := by
      refine filterWithInput (hV.comp (fst encWGraph encNat)) ?_
      exact bool_not.comp ((snd encP encNat).beq ((snd encWGraph encNat).comp (fst encP encNat)))
    have hE' := computableInPolyTime_inducedEdges.comp ((hE.comp (fst encWGraph encNat)).prod hV')
    exact polyTime_congrS ((hV'.prod ((hC.comp (fst encWGraph encNat)).prod hE')).prod
      ((const (encIn := encP) (encOut := encOption encLiftEntry) none).prod
        (const (encIn := encP) (encOut := encOption (encList encNat)) none))) fun _ => rfl
  -- Case 2
  have hC1 : ComputableInPolyTime (fun G : WGraph => bfsReachable G.1 G.2.2 [G.1.headD 0])
      encWGraph (encList encNat) :=
    polyTime_congrS (computableInPolyTime_bfsReachable.comp
      ((hV.prod hE).prod
        (cons' ((headD (encA := encNat) (encL := encList encNat) 0).comp hV) (const []))))
      fun _ => rfl
  have hdisc := unary_lt' ((length_list encNat).comp hC1) ((length_list encNat).comp hV)
  have hC2 : ComputableInPolyTime
      (fun G : WGraph => G.1.filter fun v => !(bfsReachable G.1 G.2.2 [G.1.headD 0]).contains v)
      encWGraph (encList encNat) := by
    refine filterWithInput hV ?_
    exact bool_not.comp (contains (hC1.comp (fst encWGraph encNat)) (snd encWGraph encNat))
  have hE1_2 := computableInPolyTime_inducedEdges.comp (hE.prod hC1)
  have hE2_2 := computableInPolyTime_inducedEdges.comp (hE.prod hC2)
  have hd2 := unary_dense_lt ((length_list encNat).comp hC1) ((length_list encWEdge).comp hE1_2)
  have hcase2 := hd2.ite ((hC1.prod (hC.prod hE1_2)).prod (hnoneL.prod hnoneF))
    ((hC2.prod (hC.prod hE2_2)).prod (hnoneL.prod hnoneF))
  -- Case 3
  have hVx : ComputableInPolyTime
      (fun p : WGraph × ℕ => p.1.1.filter fun w => w != p.2)
      (encPair encWGraph encNat) (encList encNat) := by
    refine filterWithInput (hV.comp (fst encWGraph encNat)) ?_
    exact bool_not.comp ((snd (encPair encWGraph encNat) encNat).beq
      ((snd encWGraph encNat).comp (fst (encPair encWGraph encNat) encNat)))
  have hA3 : ComputableInPolyTime
      (fun p : WGraph × ℕ =>
        let Vx := p.1.1.filter fun w => w != p.2
        bfsReachable Vx p.1.2.2 [Vx.headD 0])
      (encPair encWGraph encNat) (encList encNat) :=
    polyTime_congrS (computableInPolyTime_bfsReachable.comp
      ((hVx.prod (hE.comp (fst encWGraph encNat))).prod
        (cons' ((headD (encA := encNat) (encL := encList encNat) 0).comp hVx) (const []))))
      fun _ => rfl
  have hf3 : ComputableInPolyTime
      (fun G : WGraph => G.1.find? fun x =>
        let Vx := G.1.filter fun w => w != x
        decide ((bfsReachable Vx G.2.2 [Vx.headD 0]).length < Vx.length))
      encWGraph (encOption encNat) := by
    refine findWithInput hV ?_
    exact unary_lt' ((length_list encNat).comp hA3) ((length_list encNat).comp hVx)
  have hcase3 : ComputableInPolyTime
      (fun p : WGraph × ℕ =>
        let Vx := p.1.1.filter fun w => w != p.2
        let A := bfsReachable Vx p.1.2.2 [Vx.headD 0]
        let B := Vx.filter fun v => !A.contains v
        let V1 := p.2 :: A
        let V2 := p.2 :: B
        let E1 := inducedEdges p.1.2.2 V1
        let E2 := inducedEdges p.1.2.2 V2
        if 3 * V1.length < 2 * E1.length + 4 then ((V1, p.1.2.1, E1), none, none)
        else ((V2, p.1.2.1, E2), none, none))
      (encPair encWGraph encNat) encStepOut := by
    let encP := encPair encWGraph encNat
    have hB3 : ComputableInPolyTime
        (fun p : WGraph × ℕ =>
          let Vx := p.1.1.filter fun w => w != p.2
          let A := bfsReachable Vx p.1.2.2 [Vx.headD 0]
          Vx.filter fun v => !A.contains v)
        encP (encList encNat) := by
      refine filterWithInput hVx ?_
      exact bool_not.comp (contains (hA3.comp (fst encP encNat)) (snd encP encNat))
    have hV1 := cons' (snd encWGraph encNat) hA3
    have hV2 := cons' (snd encWGraph encNat) hB3
    have hE1 := computableInPolyTime_inducedEdges.comp ((hE.comp (fst encWGraph encNat)).prod hV1)
    have hE2 := computableInPolyTime_inducedEdges.comp ((hE.comp (fst encWGraph encNat)).prod hV2)
    have hd3 := unary_dense_lt ((length_list encNat).comp hV1) ((length_list encWEdge).comp hE1)
    have hnn := (const (encIn := encP) (encOut := encOption encLiftEntry) none).prod
      (const (encIn := encP) (encOut := encOption (encList encNat)) none)
    exact polyTime_congrS
      (hd3.ite ((hV1.prod ((hC.comp (fst encWGraph encNat)).prod hE1)).prod hnn)
        ((hV2.prod ((hC.comp (fst encWGraph encNat)).prod hE2)).prod hnn))
      fun _ => by simp
  -- Case 4 & Case 5
  have hpairs := computableInPolyTime_orderedPairs.comp hV
  have hf4 : ComputableInPolyTime
      (fun G : WGraph => (orderedPairs G.1).find? fun xy =>
        let Vxy := G.1.filter fun w => w != xy.1 && w != xy.2
        decide ((bfsReachable Vxy G.2.2 [Vxy.headD 0]).length < Vxy.length))
      encWGraph (encOption (encPair encNat encNat)) := by
    refine findWithInput hpairs ?_
    let encQ := encPair encWGraph (encPair encNat encNat)
    have hVxy : ComputableInPolyTime
        (fun q : WGraph × (ℕ × ℕ) => q.1.1.filter fun w => w != q.2.1 && w != q.2.2)
        encQ (encList encNat) := by
      refine filterWithInput (hV.comp (fst _ _)) ?_
      have hx := (fst encNat encNat).comp ((snd encWGraph _).comp (fst encQ encNat))
      have hy := (snd encNat encNat).comp ((snd encWGraph _).comp (fst encQ encNat))
      exact bool_and' (bool_not.comp ((snd encQ encNat).beq hx))
        (bool_not.comp ((snd encQ encNat).beq hy))
    have hR := computableInPolyTime_bfsReachable.comp
      ((hVxy.prod (hE.comp (fst _ _))).prod
        (cons' ((headD (encA := encNat) (encL := encList encNat) 0).comp hVxy) (const [])))
    exact polyTime_congrS
      (unary_lt' ((length_list encNat).comp hR) ((length_list encNat).comp hVxy)) fun _ => rfl
  have hcase5 : ComputableInPolyTime
      (fun G : WGraph => (G, (none : Option LiftEntry), findCycle3Conn G))
      encWGraph encStepOut :=
    id'.prod (hnoneL.prod computableInPolyTime_findCycle3Conn)
  have h45 := optionElimWithInput
    (body := fun (G : WGraph) (xy : ℕ × ℕ) =>
      let V := G.1; let color := G.2.1; let E := G.2.2; let x := xy.1; let y := xy.2
      let Vxy := V.filter fun w => w != x && w != y
      let A := bfsReachable Vxy E [Vxy.headD 0]
      let B := Vxy.filter fun v => !A.contains v
      let V1 := x :: y :: A; let V2 := x :: y :: B
      let Eno := E.filter fun e => !edgeMatches x y e
      let E1 := inducedEdges Eno V1; let E2 := inducedEdges Eno V2
      let p1 := (bfsPath V1 E1 [x] [y]).elim [x, y] id
      let p2 := (bfsPath V2 E2 [x] [y]).elim [x, y] id
      if (pathWeight E p1 + pathWeight E p2) % 4 == 0 then (G, none, some (cycleOfPaths p1 p2))
      else if color.getD x false != color.getD y false then
        if hasEdge E x y && (edgeWeightOf E x y + pathWeight E p1) % 4 == 0 then (G, none, some p1)
        else
          let pos2 := pathWeight E p2 % 4 == 1; let pos1 := pathWeight E p1 % 4 == 1
          if 3 * V1.length < 2 * (E1.length + 1) + 4 then
            ((V1, color, mkWEdge x y pos2 :: E1), some (x, none, y, p2), none)
          else ((V2, color, mkWEdge x y pos1 :: E2), some (x, none, y, p1), none)
      else
        if A.length == 1 then handleDeg2Cut color x y V2 E2 p1 p2 E
        else if B.length == 1 then handleDeg2Cut color x y V1 E1 p2 p1 E
        else
          let z := color.length; let color' := color ++ [!color.getD x false]
          let pos2 := !(pathWeight E p2 % 4 == 0); let pos1 := !(pathWeight E p1 % 4 == 0)
          if 3 * (V1.length + 1) < 2 * (E1.length + 2) + 4 then
            ((z :: V1, color', mkWEdge x z true :: mkWEdge y z pos2 :: E1),
              some (x, some z, y, p2), none)
          else
            ((z :: V2, color', mkWEdge x z true :: mkWEdge y z pos1 :: E2),
              some (x, some z, y, p1), none))
    hf4 hcase5 computableInPolyTime_reduceStepCase4
  have h345 := optionElimWithInput
    (body := fun (G : WGraph) (x : ℕ) =>
      let Vx := G.1.filter fun w => w != x
      let A := bfsReachable Vx G.2.2 [Vx.headD 0]
      let B := Vx.filter fun v => !A.contains v
      let V1 := x :: A; let V2 := x :: B
      let E1 := inducedEdges G.2.2 V1; let E2 := inducedEdges G.2.2 V2
      if 3 * V1.length < 2 * E1.length + 4 then ((V1, G.2.1, E1), none, none)
      else ((V2, G.2.1, E2), none, none))
    hf3 h45 hcase3
  have h2345 := hdisc.ite hcase2 h345
  have hall := optionElimWithInput
    (body := fun (G : WGraph) (v : ℕ) =>
      let V' := G.1.filter fun w => w != v
      ((V', G.2.1, inducedEdges G.2.2 V'), none, none))
    hf1 h2345 hcase1
  exact polyTime_congrS hall fun G => by
    dsimp only [Function.comp_def]
    cases h1 : G.1.find? (fun v => decide (vertDeg G.2.2 v ≤ 1)) with
    | some v => rw [reduceStepRaw_of_deg1 h1]; rfl
    | none =>
      by_cases hd : (bfsReachable G.1 G.2.2 [G.1.headD 0]).length < G.1.length
      · rw [reduceStepRaw_of_disconn h1 hd]; simp only [hd, decide_true, ↓reduceIte]; simp
      · simp only [hd, decide_false, Bool.false_eq_true, ↓reduceIte]
        cases h3 : G.1.find? (fun x =>
            decide ((bfsReachable (G.1.filter fun w => w != x) G.2.2
              [(G.1.filter fun w => w != x).headD 0]).length <
              (G.1.filter fun w => w != x).length)) with
        | some x => rw [reduceStepRaw_of_cut1 h1 hd h3]; rfl
        | none =>
          cases h4 : (orderedPairs G.1).find? (fun xy =>
              decide ((bfsReachable (G.1.filter fun w => w != xy.1 && w != xy.2) G.2.2
                [(G.1.filter fun w => w != xy.1 && w != xy.2).headD 0]).length <
                (G.1.filter fun w => w != xy.1 && w != xy.2).length)) with
          | some xy => rw [reduceStepRaw_of_cut2 h1 hd h3 h4]; rfl
          | none => rw [reduceStepRaw_of_3conn h1 hd h3 h4]; rfl

private theorem computableInPolyTime_validLiftGuard :
    ComputableInPolyTime (fun p : (ℕ × ℕ) × LiftEntry => validLiftGuard p.1.1 p.1.2 p.2)
      (encPair (encPair encNat encUnary) encLiftEntry) encBool := by
  let encIn := encPair (encPair encNat encUnary) encLiftEntry
  have hmv : ComputableInPolyTime (fun p : (ℕ × ℕ) × LiftEntry => p.1.1) encIn encNat :=
    (fst encNat encUnary).comp (fst _ _)
  have hml : ComputableInPolyTime (fun p : (ℕ × ℕ) × LiftEntry => p.1.2) encIn encUnary :=
    (snd encNat encUnary).comp (fst _ _)
  have he1 : ComputableInPolyTime (fun p : (ℕ × ℕ) × LiftEntry => p.2.1) encIn encNat :=
    (fst encNat _).comp (snd _ _)
  have hez : ComputableInPolyTime (fun p : (ℕ × ℕ) × LiftEntry => p.2.2.1) encIn
      (encOption encNat) :=
    (fst (encOption encNat) _).comp ((snd encNat _).comp (snd _ _))
  have he2 : ComputableInPolyTime (fun p : (ℕ × ℕ) × LiftEntry => p.2.2.2.1) encIn encNat :=
    (fst encNat (encList encNat)).comp
      ((snd (encOption encNat) _).comp ((snd encNat _).comp (snd _ _)))
  have hep : ComputableInPolyTime (fun p : (ℕ × ℕ) × LiftEntry => p.2.2.2.2) encIn
      (encList encNat) :=
    (snd encNat (encList encNat)).comp
      ((snd (encOption encNat) _).comp ((snd encNat _).comp (snd _ _)))
  have hzOk := optionElimWithInput
    (body := fun (p : (ℕ × ℕ) × LiftEntry) (z : ℕ) => decide (z ≤ p.1.1))
    hez (const true) (binary_le' (snd encIn encNat) (hmv.comp (fst encIn encNat)))
  have hallP := allWithInput (test := fun (p : (ℕ × ℕ) × LiftEntry) (v : ℕ) => decide (v ≤ p.1.1))
    hep (binary_le' (snd encIn encNat) (hmv.comp (fst encIn encNat)))
  exact polyTime_congrS
    (bool_and' (bool_and' (bool_and' (bool_and' (binary_le' he1 hmv) (binary_le' he2 hmv)) hzOk)
      (unary_le' ((length_list encNat).comp hep) hml)) hallP)
    fun _ => rfl

private theorem computableInPolyTime_validStepGraphGuard :
    ComputableInPolyTime (fun p : WGraph × WGraph => validStepGraphGuard p.1 p.2)
      (encPair encWGraph encWGraph) encBool := by
  let encIn := encPair encWGraph encWGraph
  have hV1 : ComputableInPolyTime (fun p : WGraph × WGraph => p.1.1) encIn (encList encNat) :=
    (fst _ _).comp (fst _ _)
  have hC1 : ComputableInPolyTime (fun p : WGraph × WGraph => p.1.2.1) encIn (encList encBool) :=
    (fst _ _).comp ((snd _ _).comp (fst _ _))
  have hE1 : ComputableInPolyTime (fun p : WGraph × WGraph => p.1.2.2) encIn (encList encWEdge) :=
    (snd _ _).comp ((snd _ _).comp (fst _ _))
  have hV2 : ComputableInPolyTime (fun p : WGraph × WGraph => p.2.1) encIn (encList encNat) :=
    (fst _ _).comp (snd _ _)
  have hC2 : ComputableInPolyTime (fun p : WGraph × WGraph => p.2.2.1) encIn (encList encBool) :=
    (fst _ _).comp ((snd _ _).comp (snd _ _))
  have hE2 : ComputableInPolyTime (fun p : WGraph × WGraph => p.2.2.2) encIn (encList encWEdge) :=
    (snd _ _).comp ((snd _ _).comp (snd _ _))
  have hmv := unary_to_binary.comp (unary_succ.comp ((length_list encBool).comp hC1))
  have hvOk := allWithInput
    (test := fun (p : WGraph × WGraph) (v : ℕ) => decide (v ≤ p.1.2.1.length + 1))
    hV2 (binary_le' (snd encIn encNat) (hmv.comp (fst encIn encNat)))
  have heOk : ComputableInPolyTime
      (fun p : WGraph × WGraph => p.2.2.2.all fun e =>
        decide (e.1 ≤ p.1.2.1.length + 1) && decide (e.2.1 ≤ p.1.2.1.length + 1))
      encIn encBool := by
    refine allWithInput hE2 ?_
    have he1 : ComputableInPolyTime (fun q : (WGraph × WGraph) × WEdge => q.2.1)
        (encPair encIn encWEdge) encNat := (fst encNat _).comp (snd _ _)
    have he2 : ComputableInPolyTime (fun q : (WGraph × WGraph) × WEdge => q.2.2.1)
        (encPair encIn encWEdge) encNat := (fst encNat encBool).comp ((snd encNat _).comp (snd _ _))
    exact bool_and' (binary_le' he1 (hmv.comp (fst encIn encWEdge)))
      (binary_le' he2 (hmv.comp (fst encIn encWEdge)))
  exact polyTime_congrS
    (bool_and' (bool_and' (bool_and' (bool_and'
      (unary_lt' ((length_list encNat).comp hV2) ((length_list encNat).comp hV1))
      (unary_le' ((length_list encBool).comp hC2)
        (unary_succ.comp ((length_list encBool).comp hC1))))
      (unary_le' ((length_list encWEdge).comp hE2)
        (unary_add' ((length_list encWEdge).comp hE1) (const 2)))) hvOk) heOk)
    fun _ => rfl

private theorem computableInPolyTime_reduceStep :
    ComputableInPolyTime reduceStep encReduceState encReduceState := by
  have hG : ComputableInPolyTime (fun st : ReduceState => st.1) encReduceState encWGraph := fst _ _
  have hL : ComputableInPolyTime (fun st : ReduceState => st.2.1) encReduceState
      (encList encLiftEntry) :=
    (fst _ _).comp (snd _ _)
  have hF : ComputableInPolyTime (fun st : ReduceState => st.2.2) encReduceState
      (encOption (encList encNat)) :=
    (snd _ _).comp (snd _ _)
  have hres := computableInPolyTime_reduceStepRaw.comp hG
  have hG' : ComputableInPolyTime (fun st : ReduceState => (reduceStepRaw st.1).1)
      encReduceState encWGraph :=
    (fst _ _).comp hres
  have hlOpt : ComputableInPolyTime (fun st : ReduceState => (reduceStepRaw st.1).2.1)
      encReduceState (encOption encLiftEntry) :=
    (fst _ _).comp ((snd _ _).comp hres)
  have hfOpt : ComputableInPolyTime (fun st : ReduceState => (reduceStepRaw st.1).2.2)
      encReduceState (encOption (encList encNat)) :=
    (snd _ _).comp ((snd _ _).comp hres)
  have hVlen := (length_list encNat).comp ((fst _ _).comp hG)
  have hClen := (length_list encBool).comp ((fst _ _).comp ((snd _ _).comp hG))
  -- `foundOpt = some c` branch
  have hsomeF : ComputableInPolyTime
      (fun p : ReduceState × List ℕ =>
        if p.2.length ≤ p.1.1.1.length + 1 && p.2.all (fun v => v ≤ p.1.1.2.1.length) then
          (p.1.1, p.1.2.1, some p.2)
        else p.1)
      (encPair encReduceState (encList encNat)) encReduceState := by
    let encP := encPair encReduceState (encList encNat)
    have hst := fst encReduceState (encList encNat)
    have hc := snd encReduceState (encList encNat)
    have hcl := unary_le' ((length_list encNat).comp hc) (unary_succ.comp (hVlen.comp hst))
    have hcm := allWithInput
      (test := fun (p : ReduceState × List ℕ) (v : ℕ) => decide (v ≤ p.1.1.2.1.length))
      hc (binary_le' (snd encP encNat)
        ((unary_to_binary.comp (hClen.comp hst)).comp (fst encP encNat)))
    exact polyTime_congrS ((bool_and' hcl hcm).ite
      ((hG.comp hst).prod ((hL.comp hst).prod ((optionSome (encList encNat)).comp hc))) hst)
      fun _ => rfl
  -- `foundOpt = none` branch
  have hnoneF : ComputableInPolyTime
      (fun st : ReduceState =>
        let res := reduceStepRaw st.1
        if validStepGraphGuard st.1 res.1 then
          res.2.1.elim (res.1, st.2.1, none) fun e =>
            if validLiftGuard (st.1.2.1.length + 1) (st.1.1.length + 1) e then
              (res.1, e :: st.2.1, none)
            else st
        else st)
      encReduceState encReduceState := by
    have hgg := computableInPolyTime_validStepGraphGuard.comp (hG.prod hG')
    have hnoneL := hG'.prod (hL.prod (const (encIn := encReduceState)
      (encOut := encOption (encList encNat)) none))
    have hsomeL : ComputableInPolyTime
        (fun p : ReduceState × LiftEntry =>
          if validLiftGuard (p.1.1.2.1.length + 1) (p.1.1.1.length + 1) p.2 then
            ((reduceStepRaw p.1.1).1, p.2 :: p.1.2.1, none)
          else p.1)
        (encPair encReduceState encLiftEntry) encReduceState := by
      let encP := encPair encReduceState encLiftEntry
      have hst := fst encReduceState encLiftEntry
      have he := snd encReduceState encLiftEntry
      have hlg := computableInPolyTime_validLiftGuard.comp
        (((unary_to_binary.comp (unary_succ.comp (hClen.comp hst))).prod
          (unary_succ.comp (hVlen.comp hst))).prod he)
      exact polyTime_congrS (hlg.ite
        ((hG'.comp hst).prod ((cons' he (hL.comp hst)).prod
          (const (encIn := encP) (encOut := encOption (encList encNat)) none))) hst)
        fun _ => rfl
    have helimL := optionElimWithInput
      (body := fun (st : ReduceState) (e : LiftEntry) =>
        if validLiftGuard (st.1.2.1.length + 1) (st.1.1.length + 1) e then
          ((reduceStepRaw st.1).1, e :: st.2.1, none)
        else st)
      hlOpt hnoneL hsomeL
    exact polyTime_congrS (hgg.ite helimL id') fun _ => rfl
  have helse := optionElimWithInput
    (body := fun (st : ReduceState) (c : List ℕ) =>
      if c.length ≤ st.1.1.length + 1 && c.all (fun v => v ≤ st.1.2.1.length) then
        (st.1, st.2.1, some c)
      else st)
    hfOpt hnoneF hsomeF
  exact polyTime_congrS ((optionIsSome hF).ite id' helse) fun st => by
    dsimp only [Function.comp_def]
    cases hst : st.2.2 with
    | some _ => rw [reduceStep_of_isSome (by simp [hst])]; simp
    | none =>
      simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
      cases hf : (reduceStepRaw st.1).2.2 with
      | some c => rw [reduceStep_of_found hst hf]; rfl
      | none =>
        rw [reduceStep_of_step hst hf]
        by_cases hg : validStepGraphGuard st.1 (reduceStepRaw st.1).1 = true
        · simp only [hg, ↓reduceIte]
          cases (reduceStepRaw st.1).2.1 <;> rfl
        · simp [hg]

/-! ### 4. Main Polynomial-Time Theorem for `findZeroMod4Cycle` -/

/-- **Main polynomial-time certificate**: `findZeroMod4Cycle` is computable in deterministic
polynomial time (`FP`) on `WGraph`. -/
theorem computableInPolyTime_findZeroMod4Cycle :
    ComputableInPolyTime findZeroMod4Cycle encWGraph (encOption (encList encNat)) := by
  have hcount : ComputableInPolyTime (fun G : WGraph => G.1.length) encWGraph encUnary :=
    (length_list encNat).comp (fst _ _)
  have hinit : ComputableInPolyTime (fun G : WGraph => ((G, [], none) : ReduceState))
      encWGraph encReduceState :=
    id'.prod ((const (encIn := encWGraph) (encOut := encList encLiftEntry) []).prod
      (const (encIn := encWGraph) (encOut := encOption (encList encNat)) none))
  -- Step 1: Forward reduction loop `reduceStep^[G.1.length] (G, [], none)` in polynomial time.
  have hloop : ComputableInPolyTime
      (fun G : WGraph => reduceStep^[G.1.length] (G, [], none))
      encWGraph encReduceState := by
    refine (iterate_spec hcount hinit computableInPolyTime_reduceStep
      (fun G i st =>
        let B := G.2.1.length + i
        st.1.1.length ≤ G.1.length ∧
        st.1.2.1.length ≤ B ∧
        st.1.2.2.length ≤ G.2.2.length + 2 * i ∧
        (∀ v ∈ st.1.1, v ≤ B ∨ v ∈ G.1) ∧
        (∀ e ∈ st.1.2.2, (e.1 ≤ B ∧ e.2.1 ≤ B) ∨ e ∈ G.2.2) ∧
        st.2.1.length ≤ i ∧
        (∀ e ∈ st.2.1, e.1 ≤ B ∧ e.2.2.1 ≤ B ∧
          (e.2.1.elim true fun z => decide (z ≤ B)) = true ∧
          e.2.2.2.length ≤ G.1.length + 1 ∧ ∀ w ∈ e.2.2.2, w ≤ B) ∧
        (∀ c, st.2.2 = some c → c.length ≤ G.1.length + 1 ∧ ∀ v ∈ c, v ≤ B))
      (fun G => ⟨le_rfl, by simp, by simp, fun _ hv => Or.inr hv, fun _ he => Or.inr he,
        by simp, by simp, by simp⟩)
      (fun G i st _ hinv => by
        obtain ⟨hV, hC, hE, hVm, hEm, hL, hLm, hF⟩ := hinv
        have hmono_L : ∀ e ∈ st.2.1, e.1 ≤ G.2.1.length + (i + 1) ∧
            e.2.2.1 ≤ G.2.1.length + (i + 1) ∧
            (e.2.1.elim true fun z => decide (z ≤ G.2.1.length + (i + 1))) = true ∧
            e.2.2.2.length ≤ G.1.length + 1 ∧ ∀ w ∈ e.2.2.2, w ≤ G.2.1.length + (i + 1) := by
          intro e he
          obtain ⟨h1, h2, h3, h4, h5⟩ := hLm e he
          refine ⟨by omega, by omega, ?_, h4, fun w hw => by have := h5 w hw; omega⟩
          cases hz : e.2.1 with
          | none => rfl
          | some z =>
            rw [hz] at h3; simp only [Option.elim_some, decide_eq_true_eq] at h3 ⊢; omega
        have hstay : st.1.1.length ≤ G.1.length ∧ st.1.2.1.length ≤ G.2.1.length + (i + 1) ∧
            st.1.2.2.length ≤ G.2.2.length + 2 * (i + 1) ∧
            (∀ v ∈ st.1.1, v ≤ G.2.1.length + (i + 1) ∨ v ∈ G.1) ∧
            (∀ e ∈ st.1.2.2, (e.1 ≤ G.2.1.length + (i + 1) ∧ e.2.1 ≤ G.2.1.length + (i + 1)) ∨
              e ∈ G.2.2) ∧
            st.2.1.length ≤ i + 1 ∧
            (∀ e ∈ st.2.1, e.1 ≤ G.2.1.length + (i + 1) ∧ e.2.2.1 ≤ G.2.1.length + (i + 1) ∧
              (e.2.1.elim true fun z => decide (z ≤ G.2.1.length + (i + 1))) = true ∧
              e.2.2.2.length ≤ G.1.length + 1 ∧ ∀ w ∈ e.2.2.2, w ≤ G.2.1.length + (i + 1)) ∧
            (∀ c, st.2.2 = some c → c.length ≤ G.1.length + 1 ∧
              ∀ v ∈ c, v ≤ G.2.1.length + (i + 1)) :=
          ⟨hV, by omega, by omega, fun v hv => (hVm v hv).elim (fun h => Or.inl (by omega)) Or.inr,
            fun e he => (hEm e he).elim (fun ⟨a, b⟩ => Or.inl ⟨by omega, by omega⟩) Or.inr,
            by omega, hmono_L, fun c hc =>
              ⟨(hF c hc).1, fun v hv => by have := (hF c hc).2 v hv; omega⟩⟩
        generalize hst' : reduceStep st = st'
        cases hsome : st.2.2 with
        | some c0 =>
          rw [reduceStep_of_isSome (by simp [hsome])] at hst'; subst hst'; exact hstay
        | none =>
          cases hf : (reduceStepRaw st.1).2.2 with
          | some c =>
            rw [reduceStep_of_found hsome hf] at hst'
            cases hcg : (c.length ≤ st.1.1.length + 1 &&
                c.all (fun v => v ≤ st.1.2.1.length)) with
            | true =>
              simp only [hcg, ↓reduceIte] at hst'; subst hst'
              simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hcg
              refine ⟨hstay.1, hstay.2.1, hstay.2.2.1, hstay.2.2.2.1, hstay.2.2.2.2.1,
                hstay.2.2.2.2.2.1, hmono_L, fun c' hc' => ?_⟩
              simp only [Option.some.injEq] at hc'; subst hc'
              exact ⟨by omega, fun v hv => by have := hcg.2 v hv; omega⟩
            | false =>
              simp only [hcg, Bool.false_eq_true, ↓reduceIte] at hst'; subst hst'; exact hstay
          | none =>
            rw [reduceStep_of_step hsome hf] at hst'
            cases hgg : validStepGraphGuard st.1 (reduceStepRaw st.1).1 with
            | true =>
              simp only [hgg, ↓reduceIte] at hst'
              obtain ⟨hVl, hCl, hEl, hVok, hEok⟩ :=
                (validStepGraphGuard_eq_true_iff _ _).mp hgg
              cases hl : (reduceStepRaw st.1).2.1 with
              | none =>
                rw [hl] at hst'; dsimp only at hst'; subst hst'; dsimp only
                exact ⟨by omega, by omega, by omega,
                  fun v hv => Or.inl (by have := hVok v hv; omega),
                  fun e he => Or.inl ⟨by have := (hEok e he).1; omega,
                    by have := (hEok e he).2; omega⟩,
                  by omega, hmono_L, by simp⟩
              | some e =>
                rw [hl] at hst'; dsimp only at hst'
                cases hlg : validLiftGuard (st.1.2.1.length + 1) (st.1.1.length + 1) e with
                | true =>
                  simp only [hlg, ↓reduceIte] at hst'; subst hst'; dsimp only
                  obtain ⟨h1, h2, h3, h4, h5⟩ := (validLiftGuard_eq_true_iff _ _ _).mp hlg
                  refine ⟨by omega, by omega, by omega,
                    fun v hv => Or.inl (by have := hVok v hv; omega),
                    fun e' he' => Or.inl ⟨by have := (hEok e' he').1; omega,
                      by have := (hEok e' he').2; omega⟩,
                    by simp; omega, fun e' he' => ?_, by simp⟩
                  rcases List.mem_cons.mp he' with rfl | he'
                  · refine ⟨by omega, by omega, ?_, by omega, fun w hw => by have := h5 w hw; omega⟩
                    cases hz : e'.2.1 with
                    | none => rfl
                    | some z =>
                      rw [hz] at h3; simp only [Option.elim_some, decide_eq_true_eq] at h3 ⊢; omega
                  · exact hmono_L e' he'
                | false =>
                  simp only [hlg, Bool.false_eq_true, ↓reduceIte] at hst'; subst hst'; exact hstay
            | false =>
              simp only [hgg, Bool.false_eq_true, ↓reduceIte] at hst'; subst hst'; exact hstay)
      (size := fun G => 1024 * ((encWGraph G).length + 1) ^ 3)
      (PolyBounded.of_forall_le 1024 3 fun _ => le_rfl)
      (fun G i st hi hinv => by
        obtain ⟨hV, hC, hE, hVm, hEm, hL, hLm, hF⟩ := hinv
        set L := (encWGraph G).length
        have hV_enc : (encList encNat G.1).length ≤ L := by
          have := length_encWGraph G; omega
        have hC_enc : (encList encBool G.2.1).length ≤ L := by
          have := length_encWGraph G; omega
        have hE_enc : (encList encWEdge G.2.2).length ≤ L := by
          have := length_encWGraph G; omega
        have hV_len : G.1.length ≤ L :=
          (SizedListEncoding.length_le (encA := encNat) (encL := encList encNat) G.1).trans hV_enc
        have hC_len : G.2.1.length ≤ L :=
          (SizedListEncoding.length_le (encA := encBool) (encL := encList encBool) G.2.1).trans
            hC_enc
        have hE_len : G.2.2.length ≤ L :=
          (SizedListEncoding.length_le (encA := encWEdge) (encL := encList encWEdge) G.2.2).trans
            hE_enc
        have hnat_le : ∀ v, v ≤ G.2.1.length + i → (encNat v).length ≤ 2 * L + 1 := fun v hv =>
          (length_encNat_le_self v).trans (by omega)
        have hV_el : ∀ v ∈ st.1.1, (encNat v).length ≤ 2 * L + 1 := fun v hv => by
          rcases hVm v hv with h | h
          · exact hnat_le v h
          · exact ((SizedListEncoding.length_elem_le (encA := encNat) (encL := encList encNat)
              G.1 v h).trans hV_enc).trans (by omega)
        have hE_el : ∀ e ∈ st.1.2.2, (encWEdge e).length ≤ 8 * L + 8 := fun e he => by
          rcases hEm e he with ⟨h1, h2⟩ | h
          · have a := hnat_le e.1 h1; have b := hnat_le e.2.1 h2
            have := length_encWEdge e; omega
          · exact ((SizedListEncoding.length_elem_le (encA := encWEdge) (encL := encList encWEdge)
              G.2.2 e h).trans hE_enc).trans (by omega)
        have hL1_sq : (L + 1) ^ 2 = (L + 1) * (L + 1) := sq (L + 1)
        have hL1_cb : (L + 1) ^ 3 = (L + 1) * (L + 1) ^ 2 := by rw [pow_succ, mul_comm]
        have hsq1 : L + 1 ≤ (L + 1) ^ 2 := by rw [hL1_sq]; exact Nat.le_mul_self (L + 1)
        have h1sq : 1 ≤ (L + 1) ^ 2 := by omega
        have hsV : (encList encNat st.1.1).length ≤ 5 * (L + 1) ^ 2 := by
          have h1 := (length_encList_le encNat st.1.1 (b := 2 * L + 1) hV_el).trans
            (Nat.mul_le_mul_right _ (hV.trans hV_len))
          have h2 : L * (2 * (2 * L + 1) + 1) ≤ (L + 1) * (5 * (L + 1)) :=
            Nat.mul_le_mul (by omega) (by omega)
          have h3 : (L + 1) * (5 * (L + 1)) = 5 * (L + 1) ^ 2 := by
            rw [hL1_sq, Nat.mul_left_comm]
          omega
        have hsC : (encList encBool st.1.2.1).length ≤ 6 * (L + 1) := by
          have h1 := (length_encList_le encBool st.1.2.1 (b := 1) fun b _ => by
            simp [encBool_apply]).trans
            (Nat.mul_le_mul_right _ (by omega : st.1.2.1.length ≤ 2 * L))
          omega
        have hsE : (encList encWEdge st.1.2.2).length ≤ 60 * (L + 1) ^ 2 := by
          have h1 := (length_encList_le encWEdge st.1.2.2 (b := 8 * L + 8) hE_el).trans
            (Nat.mul_le_mul_right _ (by omega : st.1.2.2.length ≤ 3 * L))
          have h2 : 3 * L * (2 * (8 * L + 8) + 1) ≤ (3 * (L + 1)) * (20 * (L + 1)) :=
            Nat.mul_le_mul (by omega) (by omega)
          have h3 : (3 * (L + 1)) * (20 * (L + 1)) = 60 * (L + 1) ^ 2 := by
            calc (3 * (L + 1)) * (20 * (L + 1))
                = (3 * 20) * ((L + 1) * (L + 1)) := Nat.mul_mul_mul_comm 3 (L + 1) 20 (L + 1)
              _ = 60 * (L + 1) ^ 2 := by rw [← hL1_sq]
          omega
        have hG_sz : (encWGraph st.1).length ≤ 100 * (L + 1) ^ 2 := by
          have := length_encWGraph st.1; omega
        have hL_el : ∀ e ∈ st.2.1, (encLiftEntry e).length ≤ 24 * (L + 1) ^ 2 := fun e he => by
          obtain ⟨h1, h2, h3, h4, h5⟩ := hLm e he
          have ha := hnat_le e.1 h1
          have hb := hnat_le e.2.2.1 h2
          have hz : (encOption encNat e.2.1).length ≤ 2 * L + 2 := by
            cases h : e.2.1 with
            | none => simp [encOption_none]
            | some z =>
              rw [h] at h3; simp only [Option.elim_some, decide_eq_true_eq] at h3
              have := hnat_le z h3; simp only [encOption_some, List.length_cons]; omega
          have hp : (encList encNat e.2.2.2).length ≤ 5 * (L + 1) ^ 2 := by
            have h1' := (length_encList_le encNat e.2.2.2 (b := 2 * L + 1)
              (fun w hw => hnat_le w (h5 w hw))).trans
              (Nat.mul_le_mul_right _ (by omega : e.2.2.2.length ≤ L + 1))
            have h2' : (L + 1) * (2 * (2 * L + 1) + 1) ≤ (L + 1) * (5 * (L + 1)) :=
              Nat.mul_le_mul_left _ (by omega)
            have h3' : (L + 1) * (5 * (L + 1)) = 5 * (L + 1) ^ 2 := by
              rw [hL1_sq, Nat.mul_left_comm]
            omega
          have := length_encLiftEntry e; omega
        have hsL : (encList encLiftEntry st.2.1).length ≤ 49 * (L + 1) ^ 3 := by
          have h1 := (length_encList_le encLiftEntry st.2.1 (b := 24 * (L + 1) ^ 2) hL_el).trans
            (Nat.mul_le_mul_right _ (by omega : st.2.1.length ≤ L))
          have h2 : L * (2 * (24 * (L + 1) ^ 2) + 1) ≤ (L + 1) * (49 * (L + 1) ^ 2) :=
            Nat.mul_le_mul (by omega) (by omega)
          have h3 : (L + 1) * (49 * (L + 1) ^ 2) = 49 * (L + 1) ^ 3 := by
            rw [hL1_cb, Nat.mul_left_comm]
          omega
        have hsF : (encOption (encList encNat) st.2.2).length ≤ 6 * (L + 1) ^ 2 := by
          cases hf : st.2.2 with
          | none => simp [encOption_none]
          | some c =>
            obtain ⟨hcl, hcm⟩ := hF c hf
            have hc : (encList encNat c).length ≤ 5 * (L + 1) ^ 2 := by
              have h1' := (length_encList_le encNat c (b := 2 * L + 1)
                (fun v hv => hnat_le v (hcm v hv))).trans
                (Nat.mul_le_mul_right _ (by omega : c.length ≤ L + 1))
              have h2' : (L + 1) * (2 * (2 * L + 1) + 1) ≤ (L + 1) * (5 * (L + 1)) :=
                Nat.mul_le_mul_left _ (by omega)
              have h3' : (L + 1) * (5 * (L + 1)) = 5 * (L + 1) ^ 2 := by
                rw [hL1_sq, Nat.mul_left_comm]
              omega
            simp only [encOption_some, List.length_cons]; omega
        have hsq_cb : (L + 1) ^ 2 ≤ (L + 1) ^ 3 := by
          rw [hL1_cb]; exact Nat.le_mul_of_pos_left _ (Nat.succ_pos L)
        have h1_cb : 1 ≤ (L + 1) ^ 3 := h1sq.trans hsq_cb
        simp only [encReduceState, length_encPair]; omega)).1
  -- Step 2: Unwind the lift stack `st.2.1.foldl liftStep c` on `st.2.2`.
  have hunwind : ComputableInPolyTime
      (fun p : ReduceState × List ℕ => p.1.2.1.foldl liftStep p.2)
      (encPair encReduceState (encList encNat)) (encList encNat) := by
    let encP := encPair encReduceState (encList encNat)
    have hlist : ComputableInPolyTime (fun p : ReduceState × List ℕ => p.1.2.1) encP
        (encList encLiftEntry) :=
      (fst _ _).comp ((snd _ _).comp (fst _ _))
    have hc0 : ComputableInPolyTime (fun p : ReduceState × List ℕ => p.2) encP (encList encNat) :=
      snd _ _
    refine (foldl_spec hlist hc0 computableInPolyTime_liftStep
      (fun p consumed acc =>
        let M := (encP p).length
        acc.length ≤ p.2.length + consumed.length * M ∧
        ∀ v ∈ acc, (encNat v).length ≤ M)
      (fun p => by
        refine ⟨by simp, fun v hv => ?_⟩
        have hc_enc : (encList encNat p.2).length ≤ (encP p).length := by
          dsimp only [encP]; simp only [length_encPair]; omega
        exact (SizedListEncoding.length_elem_le (encA := encNat) (encL := encList encNat)
          p.2 v hv).trans hc_enc)
      (fun p consumed acc e hpref hinv => by
        obtain ⟨hlen, hmem⟩ := hinv
        have he_mem : e ∈ p.1.2.1 := hpref.subset (by simp)
        have hL_enc : (encList encLiftEntry p.1.2.1).length ≤ (encP p).length := by
          dsimp only [encP, encReduceState]; simp only [length_encPair]; omega
        have he_enc : (encLiftEntry e).length ≤ (encP p).length :=
          (SizedListEncoding.length_elem_le (encA := encLiftEntry)
            (encL := encList encLiftEntry) p.1.2.1 e he_mem).trans hL_enc
        have hep_enc : (encList encNat e.2.2.2).length ≤ (encP p).length := by
          have := length_encLiftEntry e; omega
        have hep_len : e.2.2.2.length ≤ (encP p).length :=
          (SizedListEncoding.length_le (encA := encNat) (encL := encList encNat) e.2.2.2).trans
            hep_enc
        obtain ⟨hsl, hsm⟩ := liftStep_length_and_mem acc e
        refine ⟨?_, fun v hv => ?_⟩
        · simp only [List.length_append, List.length_singleton, Nat.add_mul, Nat.one_mul]; omega
        · rcases hsm v hv with hv | hv
          · exact hmem v hv
          · exact (SizedListEncoding.length_elem_le (encA := encNat) (encL := encList encNat)
              e.2.2.2 v hv).trans hep_enc)
      (size := fun p => 8 * ((encP p).length + 1) ^ 3)
      (PolyBounded.of_forall_le 8 3 fun _ => le_rfl)
      (fun p consumed acc hpref hinv => by
        obtain ⟨hlen, hmem⟩ := hinv
        set M := (encP p).length
        have hc_len : p.2.length ≤ M := by
          have h1 : (encList encNat p.2).length ≤ M := by
            dsimp only [M, encP]; simp only [length_encPair]; omega
          exact (SizedListEncoding.length_le (encA := encNat) (encL := encList encNat) p.2).trans h1
        have hL_len : consumed.length ≤ M := by
          have h1 : (encList encLiftEntry p.1.2.1).length ≤ M := by
            dsimp only [M, encP, encReduceState]; simp only [length_encPair]; omega
          exact hpref.length_le.trans
            ((SizedListEncoding.length_le (encA := encLiftEntry)
              (encL := encList encLiftEntry) p.1.2.1).trans h1)
        have ha_len : acc.length ≤ (M + 1) * (M + 1) := by
          have h1 : M + M * M ≤ M + 1 + M * (M + 1) := by
            have := Nat.mul_le_mul_left M (by omega : M ≤ M + 1); omega
          have h2 : M + 1 + M * (M + 1) = (M + 1) * (M + 1) := by
            rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
          exact (hlen.trans (Nat.add_le_add hc_len (Nat.mul_le_mul_right M hL_len))).trans
            (h1.trans h2.le)
        have h1 := (length_encList_le encNat acc (b := M) hmem).trans
          (Nat.mul_le_mul_right _ ha_len)
        have h2 : (M + 1) * (M + 1) * (2 * M + 1) ≤ (M + 1) * (M + 1) * (2 * (M + 1)) :=
          Nat.mul_le_mul_left _ (by omega)
        have h3 : (M + 1) * (M + 1) * (2 * (M + 1)) = 2 * (M + 1) ^ 3 := by
          rw [pow_succ, sq, Nat.mul_left_comm ((M + 1) * (M + 1)) 2 (M + 1)]
        omega)).1
  have hmap : ComputableInPolyTime
      (fun st : ReduceState => st.2.2.map fun c => st.2.1.foldl liftStep c)
      encReduceState (encOption (encList encNat)) :=
    optionMapWithInput
      (f := fun (st : ReduceState) (c : List ℕ) => st.2.1.foldl liftStep c)
      ((snd _ _).comp (snd _ _)) hunwind
  exact polyTime_congrS (hmap.comp hloop) fun _ => rfl

end Papers.arxiv_2503_17114
