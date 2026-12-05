module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anubhav Dhar, Ashlesha Hota, Palash Dey,
   Sudeshna Kolay, "Minimizing Envy and Maximizing Happiness in Graphical House Allocation",
   arXiv:2505.00296, https://arxiv.org/abs/2505.00296. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2505_00296.Defs
public import Papers.arxiv_2505_00296.ExactUtils
public import Papers.arxiv_2505_00296.SeparatorBounds
public import Papers.arxiv_2505_00296.SeparatorCore
public import Papers.arxiv_2505_00296.SeparatorStack
public import Papers.arxiv_2505_00296.SeparatorPoly
public import Papers.arxiv_2505_00296.TreewidthSeparator
public import CslibFrontier.Computability.Complexity.FineGrained.FunctionRates

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Iteration
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeTermination
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Balanced-Separator Recursive Algorithm for OHAANR, OHAAN, and OHHAAN (`exact.tex:130-248`)

This module wraps the explicit-stack DFS of `SeparatorStack.lean` inside the outer `2^m`
house-subset loop to obtain the complete Algorithm 3 (`exact.tex:184-223`) and proves:
- `solveSepRecAnnotated_correct` & `solveSepRec_correct`: exact **OHAANR-H** / **OHHAAN**
  (and hence **OHAANR** / **OHAAN**) optimality on every instance.
- `thm_sep_rec` & `thm_sep_rec_gha`: **Theorem 6** (`exact.tex:130`) + **Remark** (`exact.tex:228`).
- `cor_sep_rec_treewidth`: **Corollary Part 1** (`exact.tex:246`), `2^{O(tw · log² n + n)}` time
  for graphs of treewidth `≤ tw` with `m = O(n)`.
- `cor_sep_rec_sublinear`: **Corollary Part 2** (`exact.tex:247`), `2^{O(n)}` time for
  `O(n / log n)`-balanced-separable graph classes with `m = O(n)`.
-/

public section

namespace Papers.arxiv_2505_00296

open Turing.MultiTapeTM Cslib.Complexity

private theorem list_getD_eq_getElem {α : Type*} (l : List α) (d : α) {i : ℕ}
    (hi : i < l.length) : l.getD i d = l[i]'hi := by
  simp [List.getD, hi]

/-! ## Outer House-Subset Loop State and Transition -/

/-- Payload of an active outer-loop state:
`((rawAnn, (ohbits, outerBest)), (active, ss))`. -/
abbrev SepOuterBody :=
  (AnnotatedGHAInstance.RawAnnotatedGHA × (Option (List Bool) × Option SepRes)) ×
    (Bool × SepStackState)

/-- Outer iteration state (`none` signals halting for `iterateWhile`). -/
abbrev SepOuterState := Option SepOuterBody

/-- Encoding of `SepOuterBody`. -/
@[expose] def encSepOuterBody : SepOuterBody ↪ List Bool :=
  encPair
    (encPair AnnotatedGHAInstance.encRawAnnotatedGHA
      (encPair (encOption encBits) (encOption encSepRes)))
    (encPair encBool encSepStackState)

/-- Encoding of `SepOuterState`. -/
@[expose] def encSepOuterState : SepOuterState ↪ List Bool :=
  encOption encSepOuterBody

/-- Initial outer state for an annotated instance `x`. -/
@[expose] def sepOuterInit (x : AnnotatedGHAInstance) : SepOuterState :=
  let n := x.base.numAgents
  let m := x.base.numHouses
  some ((x.toRaw, (if decide (n ≤ m) then some (List.replicate m false) else none, none)),
    (false, ([], none)))

/-- Single polynomial-time outer/inner transition step of Algorithm 3. -/
@[expose] def sepOuterStep (st : SepOuterState) : SepOuterState :=
  st.elim none fun body =>
    let rawAnn := body.1.1
    let raw := rawAnn.1
    let n := raw.1.1
    let m := raw.1.2
    let ohbits := body.1.2.1
    let outerBest := body.1.2.2
    let active := body.2.1
    let ss := body.2.2
    if active then
      if !ss.1.isEmpty then
        some ((rawAnn, (ohbits, outerBest)), (true, sepInnerStep raw ss))
      else
        let outerBest' := betterOHHAAN outerBest ss.2
        let ohbits' := ohbits.elim none nextBits
        some ((rawAnn, (ohbits', outerBest')), (false, ([], none)))
    else
      ohbits.elim none fun hbits =>
        let H_sub := (List.range m).filter fun h => hbits.getD h false
        if decide (H_sub.length = n) then
          let rootSub : SubInst := ((List.range n, H_sub), rawAnn.2)
          some ((rawAnn, (some hbits, outerBest)), (true, ([mkSepFrame rootSub], none)))
        else
          some ((rawAnn, (nextBits hbits, outerBest)), (false, ([], none)))

/-- Extract the optimal allocation list upon halting. -/
@[expose] def sepOuterFin (st : SepOuterState) : Option (List ℕ) :=
  st.elim none fun body => body.1.2.2.elim none fun r => some r.2

/-! ## Polynomial-Time Computability of Outer Loop Primitives -/

private theorem computableInPolyTime_sepOuterInit :
    ComputableInPolyTime sepOuterInit AnnotatedGHAInstance.encAnnotatedGHAInstance
      encSepOuterState := by
  have hrawAnn : ComputableInPolyTime AnnotatedGHAInstance.toRaw
      AnnotatedGHAInstance.encAnnotatedGHAInstance AnnotatedGHAInstance.encRawAnnotatedGHA :=
    ComputableInPolyTime.of_eq fun _ => rfl
  have hraw := (ComputableInPolyTime.fst GHAInstance.encRawGHA
    (encPair encBits encBits)).comp hrawAnn
  have hnm := (ComputableInPolyTime.fst (encPair encUnary encUnary)
    (encPair encBits encBits)).comp hraw
  have hn := (ComputableInPolyTime.fst encUnary encUnary).comp hnm
  have hm := (ComputableInPolyTime.snd encUnary encUnary).comp hnm
  have hcond := ComputableInPolyTime.unary_le' hn hm
  have hrep : ComputableInPolyTime (fun x : AnnotatedGHAInstance =>
      List.replicate x.base.numHouses false)
      AnnotatedGHAInstance.encAnnotatedGHAInstance encBits :=
    (bits_encList_polyTime encBool).2.comp
      (ComputableInPolyTime.replicate hm (ComputableInPolyTime.const false))
  have hohbits := hcond.ite ((ComputableInPolyTime.optionSome encBits).comp hrep)
    (ComputableInPolyTime.const (none : Option (List Bool)))
  have hbody : ComputableInPolyTime
      (fun x : AnnotatedGHAInstance =>
        ((x.toRaw, (if decide (x.base.numAgents ≤ x.base.numHouses) then
          some (List.replicate x.base.numHouses false) else none, (none : Option SepRes))),
          (false, (([] : List SepFrame), (none : Option SepRes)))))
      AnnotatedGHAInstance.encAnnotatedGHAInstance encSepOuterBody :=
    (hrawAnn.prod (hohbits.prod (ComputableInPolyTime.const (none : Option SepRes)))).prod
      (ComputableInPolyTime.const (false, (([] : List SepFrame), (none : Option SepRes))))
  exact (ComputableInPolyTime.optionSome encSepOuterBody).comp hbody

private theorem computableInPolyTime_sepOuterStep :
    ComputableInPolyTime sepOuterStep encSepOuterState encSepOuterState := by
  unfold sepOuterStep
  refine ComputableInPolyTime.optionElimWithInput
    ComputableInPolyTime.id' (ComputableInPolyTime.const none) ?_
  let encP := encPair encSepOuterState encSepOuterBody
  let encLeft := encPair AnnotatedGHAInstance.encRawAnnotatedGHA
    (encPair (encOption encBits) (encOption encSepRes))
  let encRight := encPair encBool encSepStackState
  have hbody := ComputableInPolyTime.snd encSepOuterState encSepOuterBody
  have hleft := (ComputableInPolyTime.fst encLeft encRight).comp hbody
  have hright := (ComputableInPolyTime.snd encLeft encRight).comp hbody
  have hrawAnn := (ComputableInPolyTime.fst AnnotatedGHAInstance.encRawAnnotatedGHA
    (encPair (encOption encBits) (encOption encSepRes))).comp hleft
  have hraw := (ComputableInPolyTime.fst GHAInstance.encRawGHA
    (encPair encBits encBits)).comp hrawAnn
  have hFB := (ComputableInPolyTime.snd GHAInstance.encRawGHA
    (encPair encBits encBits)).comp hrawAnn
  have hnm := (ComputableInPolyTime.fst (encPair encUnary encUnary)
    (encPair encBits encBits)).comp hraw
  have hn := (ComputableInPolyTime.fst encUnary encUnary).comp hnm
  have hm := (ComputableInPolyTime.snd encUnary encUnary).comp hnm
  have hpairOB := (ComputableInPolyTime.snd AnnotatedGHAInstance.encRawAnnotatedGHA
    (encPair (encOption encBits) (encOption encSepRes))).comp hleft
  have hohbits := (ComputableInPolyTime.fst (encOption encBits) (encOption encSepRes)).comp hpairOB
  have hbest := (ComputableInPolyTime.snd (encOption encBits) (encOption encSepRes)).comp hpairOB
  have hactive := (ComputableInPolyTime.fst encBool encSepStackState).comp hright
  have hss := (ComputableInPolyTime.snd encBool encSepStackState).comp hright
  have hstk := (ComputableInPolyTime.fst (encList encSepFrame) (encOption encSepRes)).comp hss
  have hret := (ComputableInPolyTime.snd (encList encSepFrame) (encOption encSepRes)).comp hss
  -- Active branch:
  have hnotEmpty := ComputableInPolyTime.bool_not.comp
    ((ComputableInPolyTime.listIsEmpty' encSepFrame).comp hstk)
  have hActiveCont := (ComputableInPolyTime.optionSome encSepOuterBody).comp
    ((hrawAnn.prod (hohbits.prod hbest)).prod
      ((ComputableInPolyTime.const true).prod
        (computableInPolyTime_sepInnerStep.comp (hraw.prod hss))))
  have hohbitsNext : ComputableInPolyTime
      (fun p : SepOuterState × SepOuterBody => p.2.1.2.1.elim none nextBits)
      encP (encOption encBits) :=
    ComputableInPolyTime.optionElimWithInput hohbits
      (ComputableInPolyTime.const (encOut := encOption encBits) (none : Option (List Bool)))
      (computableInPolyTime_nextBits.comp (ComputableInPolyTime.snd encP encBits))
  have hbest' := computableInPolyTime_betterOHHAAN_unary.comp (hbest.prod hret)
  have hActiveDone := (ComputableInPolyTime.optionSome encSepOuterBody).comp
    ((hrawAnn.prod (hohbitsNext.prod hbest')).prod
      (ComputableInPolyTime.const (false, (([] : List SepFrame), (none : Option SepRes)))))
  have hActiveBranch := hnotEmpty.ite hActiveCont hActiveDone
  -- Inactive branch:
  have hInactiveBranch : ComputableInPolyTime
      (fun p : SepOuterState × SepOuterBody =>
        p.2.1.2.1.elim none fun hbits =>
          let rawAnn := p.2.1.1
          let n := rawAnn.1.1.1
          let m := rawAnn.1.1.2
          let H_sub := (List.range m).filter fun h => hbits.getD h false
          if decide (H_sub.length = n) then
            some ((rawAnn, (some hbits, p.2.1.2.2)),
              (true, ([mkSepFrame ((List.range n, H_sub), rawAnn.2)], none)))
          else
            some ((rawAnn, (nextBits hbits, p.2.1.2.2)), (false, ([], none))))
      encP encSepOuterState := by
    refine ComputableInPolyTime.optionElimWithInput hohbits (ComputableInPolyTime.const none) ?_
    let encQ := encPair encP encBits
    have hq_p := ComputableInPolyTime.fst encP encBits
    have hq_hb := ComputableInPolyTime.snd encP encBits
    have hq_m := hm.comp hq_p
    have hq_n := hn.comp hq_p
    have hq_Hsub : ComputableInPolyTime
        (fun q : (SepOuterState × SepOuterBody) × List Bool =>
          (List.range q.1.2.1.1.1.1.2).filter fun h => q.2.getD h false)
        encQ (encList encUnary) :=
      ComputableInPolyTime.filterWithInput (ComputableInPolyTime.range.comp hq_m)
        (ComputableInPolyTime.bitsGetDWithInput
          (hq_hb.comp (ComputableInPolyTime.fst encQ encUnary))
          (ComputableInPolyTime.snd encQ encUnary) false)
    have hq_cond := ComputableInPolyTime.unary_beq
      ((ComputableInPolyTime.length_list encUnary).comp hq_Hsub) hq_n
    have hq_rootSub := ((ComputableInPolyTime.range.comp hq_n).prod hq_Hsub).prod
      (hFB.comp hq_p)
    have hq_stk := ComputableInPolyTime.cons'
      (computableInPolyTime_mkSepFrame.comp hq_rootSub)
      (ComputableInPolyTime.const ([] : List SepFrame))
    have hq_yes := (ComputableInPolyTime.optionSome encSepOuterBody).comp
      (((hrawAnn.comp hq_p).prod
        (((ComputableInPolyTime.optionSome encBits).comp hq_hb).prod (hbest.comp hq_p))).prod
        ((ComputableInPolyTime.const true).prod
          (hq_stk.prod (ComputableInPolyTime.const (none : Option SepRes)))))
    have hq_no := (ComputableInPolyTime.optionSome encSepOuterBody).comp
      (((hrawAnn.comp hq_p).prod
        ((computableInPolyTime_nextBits.comp hq_hb).prod (hbest.comp hq_p))).prod
        (ComputableInPolyTime.const (false, (([] : List SepFrame), (none : Option SepRes)))))
    exact hq_cond.ite hq_yes hq_no
  exact hactive.ite hActiveBranch hInactiveBranch

private theorem computableInPolyTime_sepOuterFin :
    ComputableInPolyTime sepOuterFin encSepOuterState (encOption (encList encUnary)) := by
  unfold sepOuterFin
  refine ComputableInPolyTime.optionElimWithInput
    ComputableInPolyTime.id' (ComputableInPolyTime.const none) ?_
  let encP := encPair encSepOuterState encSepOuterBody
  let encLeft := encPair AnnotatedGHAInstance.encRawAnnotatedGHA
    (encPair (encOption encBits) (encOption encSepRes))
  let encRight := encPair encBool encSepStackState
  have hbest := (ComputableInPolyTime.snd (encOption encBits) (encOption encSepRes)).comp
    ((ComputableInPolyTime.snd AnnotatedGHAInstance.encRawAnnotatedGHA
      (encPair (encOption encBits) (encOption encSepRes))).comp
      ((ComputableInPolyTime.fst encLeft encRight).comp
        (ComputableInPolyTime.snd encSepOuterState encSepOuterBody)))
  refine ComputableInPolyTime.optionElimWithInput hbest (ComputableInPolyTime.const none) ?_
  exact (ComputableInPolyTime.optionSome (encList encUnary)).comp
    ((ComputableInPolyTime.snd (encPair encUnary encUnary) (encList encUnary)).comp
      (ComputableInPolyTime.snd encP encSepRes))

private theorem computableInPolyTime_ofGHA :
    ComputableInPolyTime AnnotatedGHAInstance.ofGHA GHAInstance.encGHAInstance
      AnnotatedGHAInstance.encAnnotatedGHAInstance := by
  have hraw : ComputableInPolyTime GHAInstance.toRaw GHAInstance.encGHAInstance
      GHAInstance.encRawGHA := ComputableInPolyTime.of_eq fun _ => rfl
  have hnm := (ComputableInPolyTime.fst (encPair encUnary encUnary)
    (encPair encBits encBits)).comp hraw
  have hn := (ComputableInPolyTime.fst encUnary encUnary).comp hnm
  have hm := (ComputableInPolyTime.snd encUnary encUnary).comp hnm
  have hfeas : ComputableInPolyTime (fun x : GHAInstance => (AnnotatedGHAInstance.ofGHA x).feasBits)
      GHAInstance.encGHAInstance encBits := by
    have hrep := (bits_encList_polyTime encBool).2.comp
      (ComputableInPolyTime.replicate (ComputableInPolyTime.unary_mul.comp (hn.prod hm))
        (ComputableInPolyTime.const true))
    have heq : (fun x : GHAInstance => List.replicate (x.numAgents * x.numHouses) true) =
        (fun x : GHAInstance => (AnnotatedGHAInstance.ofGHA x).feasBits) := by
      funext x
      apply List.ext_getElem
      · simp [AnnotatedGHAInstance.length_feasBits, AnnotatedGHAInstance.ofGHA_base]
      · intro i h1 h2
        rw [List.getElem_replicate]
        have hlt : i < x.numAgents * x.numHouses := by simpa using h1
        have hmpos : 0 < x.numHouses := by
          by_contra h0; simp [show x.numHouses = 0 by omega] at hlt
        have ha : i / x.numHouses < x.numAgents := Nat.div_lt_of_lt_mul (by rwa [mul_comm])
        have hh : i % x.numHouses < x.numHouses := Nat.mod_lt _ hmpos
        have hget := (AnnotatedGHAInstance.ofGHA x).getD_feasBits ⟨i / x.numHouses, ha⟩
          ⟨i % x.numHouses, hh⟩
        have hidx : i / x.numHouses * x.numHouses + i % x.numHouses = i := by
          rw [mul_comm]; exact Nat.div_add_mod i x.numHouses
        change (AnnotatedGHAInstance.ofGHA x).feasBits.getD
          (i / x.numHouses * x.numHouses + i % x.numHouses) false = true at hget
        rw [hidx, list_getD_eq_getElem _ false h2] at hget
        exact hget.symm
    exact heq ▸ hrep
  have hangry : ComputableInPolyTime
      (fun x : GHAInstance => (AnnotatedGHAInstance.ofGHA x).angryBits)
      GHAInstance.encGHAInstance encBits := by
    have hrep := (bits_encList_polyTime encBool).2.comp
      (ComputableInPolyTime.replicate hn (ComputableInPolyTime.const false))
    have heq : (fun x : GHAInstance => List.replicate x.numAgents false) =
        (fun x : GHAInstance => (AnnotatedGHAInstance.ofGHA x).angryBits) := by
      funext x
      exact (AnnotatedGHAInstance.ofGHA_angryBits x).symm
    exact heq ▸ hrep
  exact (ComputableInPolyTime.of_eq (f := id) fun _ => rfl).comp
    (hraw.prod (hfeas.prod hangry))

/-! ## Encoding Size Bound and Outer-Loop Simulation -/

private theorem sepDepth_le_self (s : ℕ) : sepDepth s ≤ s := by
  induction s using Nat.strong_induction_on with
  | _ s ih =>
    cases s with
    | zero => simp [sepDepth_zero]
    | succ s' =>
      rw [sepDepth_succ]
      have := ih ((2 * (s' + 1)) / 3) (by omega)
      omega

/-- Soundness invariant on the outer accumulator `best : Option SepRes`. -/
private def OuterAccSound (x : AnnotatedGHAInstance) (best : Option SepRes) : Prop :=
  ∀ e h al, best = some ((e, h), al) →
    ∃ hval : ValidAllocList x.base al,
      IsFeasibleAllocation x.feasSet (allocOfList hval) ∧
      e = annotatedEnvy x.base.graph x.base.prefs x.angrySet (allocOfList hval) ∧
      h = happiness x.base.prefs (allocOfList hval)

private theorem outerAccSound_betterOHHAAN {x : AnnotatedGHAInstance}
    {cur cand : Option SepRes} (h1 : OuterAccSound x cur) (h2 : OuterAccSound x cand) :
    OuterAccSound x (betterOHHAAN cur cand) := by
  intro e h al heq
  cases cur with
  | none =>
    cases cand with
    | none => simp [betterOHHAAN_eq] at heq
    | some d =>
      simp only [betterOHHAAN_eq, Option.elim_some, Option.elim_none] at heq
      exact h2 e h al heq
  | some c =>
    cases cand with
    | none =>
      simp only [betterOHHAAN_eq, Option.elim_none] at heq
      exact h1 e h al heq
    | some d =>
      simp only [betterOHHAAN_eq, Option.elim_some] at heq
      split_ifs at heq
      · exact h2 e h al heq
      · exact h1 e h al heq

private theorem resBounded_betterOHHAAN {n m : ℕ} {cur cand : Option SepRes}
    (h1 : ResBounded n m cur) (h2 : ResBounded n m cand) :
    ResBounded n m (betterOHHAAN cur cand) := by
  cases cur with
  | none => cases cand <;> simpa [betterOHHAAN_eq] using h2
  | some c =>
    cases cand with
    | none => simpa [betterOHHAAN_eq] using h1
    | some d =>
      simp only [betterOHHAAN_eq, Option.elim_some]
      split_ifs <;> assumption

private theorem betterOHHAAN_le_cand {cur : Option SepRes} {e h : ℕ} {al : List ℕ} :
    ∃ e' h' al',
      betterOHHAAN cur (some ((e, h), al)) = some ((e', h'), al') ∧
      e' ≤ e ∧ (e' = e → h ≤ h') := by
  cases cur with
  | none => exact ⟨e, h, al, rfl, le_rfl, fun _ => le_rfl⟩
  | some p =>
    rcases p with ⟨⟨ec, hc⟩, ac⟩
    simp only [betterOHHAAN_eq, Option.elim_some]
    split_ifs with hcond
    · exact ⟨e, h, al, rfl, le_rfl, fun _ => le_rfl⟩
    · simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hcond
      exact ⟨ec, hc, ac, rfl, by omega, fun _ => by omega⟩

private theorem betterOHHAAN_le_cur {cur cand : Option SepRes} {ec hc : ℕ} {ac : List ℕ}
    (hcur : cur = some ((ec, hc), ac)) :
    ∃ e' h' al',
      betterOHHAAN cur cand = some ((e', h'), al') ∧
      e' ≤ ec ∧ (e' = ec → hc ≤ h') := by
  subst hcur
  cases cand with
  | none => exact ⟨ec, hc, ac, rfl, le_rfl, fun _ => le_rfl⟩
  | some p =>
    rcases p with ⟨⟨ed, hd⟩, ad⟩
    simp only [betterOHHAAN_eq, Option.elim_some]
    split_ifs with hcond
    · simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hcond
      exact ⟨ed, hd, ad, rfl, by omega, fun _ => by omega⟩
    · exact ⟨ec, hc, ac, rfl, le_rfl, fun _ => le_rfl⟩

/-- Size invariant on an outer state guaranteeing `≤ 5000 * (n + m + 1)^3` tape length. -/
private def OuterStateBounded (x : AnnotatedGHAInstance) : SepOuterState → Prop
  | none => True
  | some ((rawAnn, (ohbits, outerBest)), (_, ss)) =>
      rawAnn = x.toRaw ∧
      (∀ hb, ohbits = some hb → hb.length = x.base.numHouses) ∧
      ResBounded x.base.numAgents x.base.numHouses outerBest ∧
      ss.1.length ≤ x.base.numAgents + 1 ∧
      (∀ fr ∈ ss.1, FrameBounded x.base.numAgents x.base.numHouses fr) ∧
      ResBounded x.base.numAgents x.base.numHouses ss.2

private theorem length_encSepOuterState_le_of_bounded {x : AnnotatedGHAInstance}
    {st : SepOuterState} (hb : OuterStateBounded x st) :
    (encSepOuterState st).length ≤ 5000 * (x.base.numAgents + x.base.numHouses + 1) ^ 3 := by
  set n := x.base.numAgents
  set m := x.base.numHouses
  set S := n + m + 1
  have hS1 : 1 ≤ S := by omega
  have hS2 : S ^ 2 ≤ S ^ 3 := Nat.pow_le_pow_right hS1 (by decide)
  have hS0 : 1 ≤ S ^ 3 := Nat.one_le_pow 3 S hS1
  cases st with
  | none =>
    simp only [encSepOuterState, encOption_none, List.length_nil]
    exact Nat.zero_le _
  | some body =>
    rcases body with ⟨⟨rawAnn, ⟨ohbits, outerBest⟩⟩, ⟨active, ss⟩⟩
    obtain ⟨rfl, hhb, hob, hstkl, hstkb, hretb⟩ := hb
    have hraw : (AnnotatedGHAInstance.encRawAnnotatedGHA x.toRaw).length ≤ 16 * S ^ 2 :=
      x.length_encAnnotatedGHAInstance_le
    have hoh : (encOption encBits ohbits).length ≤ S + 1 := by
      cases ohbits with
      | none => simp
      | some l =>
        have hl := hhb l rfl
        simp only [encOption_some, List.length_cons, encBits_apply, hl]
        omega
    have hob_len : (encOption encSepRes outerBest).length ≤ 8 * S ^ 2 :=
      length_encOption_sepRes_le hob
    have hret_len : (encOption encSepRes ss.2).length ≤ 8 * S ^ 2 :=
      length_encOption_sepRes_le hretb
    have hstk_len : (encList encSepFrame ss.1).length ≤ 1204 * S ^ 3 + 1 := by
      have h1 := length_encList_sepFrame_le hstkb
      change (encList encSepFrame ss.1).length ≤ ss.1.length * (1200 * S ^ 2 + 3) + 1 at h1
      have h2 : ss.1.length * (1200 * S ^ 2 + 3) ≤ S * (1200 * S ^ 2 + 3) :=
        Nat.mul_le_mul_right _ (by omega)
      have h3 : S * (1200 * S ^ 2 + 3) = 1200 * S ^ 3 + 3 * S := by ring
      have h4 : S ≤ S ^ 3 := Nat.le_self_pow (by decide) S
      omega
    have hbool : (encBool active).length = 1 := by cases active <;> rfl
    have hS_le : S ≤ S ^ 2 := Nat.le_self_pow (by decide) S
    simp only [encSepOuterState, encOption_some, List.length_cons, encSepOuterBody,
      encSepStackState_eq, length_encPair, hbool]
    nlinarith

/-- Full outer-loop simulation, correctness, size-bound, and step-bound theorem. -/
private theorem sepOuter_spec (x : AnnotatedGHAInstance) :
    ∃ (rounds : ℕ) (best : Option SepRes),
      sepOuterStep^[rounds] (sepOuterInit x) =
        some ((x.toRaw, (none, best)), (false, ([], none))) ∧
      sepOuterStep^[rounds + 1] (sepOuterInit x) = none ∧
      (∀ j ≤ rounds,
        (sepOuterStep^[j] (sepOuterInit x)).isSome = true ∧
        OuterStateBounded x (sepOuterStep^[j] (sepOuterInit x))) ∧
      OuterAccSound x best ∧
      (∀ φ : Fin x.base.numAgents → Fin x.base.numHouses,
        IsFeasibleAllocation x.feasSet φ →
          ∃ e h al, best = some ((e, h), al) ∧
            e ≤ annotatedEnvy x.base.graph x.base.prefs x.angrySet φ ∧
            (e = annotatedEnvy x.base.graph x.base.prefs x.angrySet φ →
              happiness x.base.prefs φ ≤ h)) ∧
      (∀ (GClass : ∀ {n : ℕ}, SimpleGraph (Fin n) → Prop) (f : ℕ → ℕ),
        IsBalancedSeparable GClass f → Monotone f → GClass x.base.graph →
        rounds ≤ 2 ^ x.base.numHouses * (2 + sepStepBound f x.base.numAgents)) := by
  set n := x.base.numAgents
  set m := x.base.numHouses
  by_cases hnm : n ≤ m
  · have hinit : sepOuterInit x =
        some ((x.toRaw, (some (bitsOfNat m 0), none)), (false, ([], none))) := by
      unfold sepOuterInit
      simp [n, m, hnm, bitsOfNat_zero]
    -- Outer induction over `0 ≤ k ≤ 2 ^ m` house-subset bitmasks.
    have hloop : ∀ k ≤ 2 ^ m,
        ∃ (steps : ℕ) (best : Option SepRes),
          sepOuterStep^[steps] (sepOuterInit x) =
            some ((x.toRaw, (if k < 2 ^ m then some (bitsOfNat m k) else none, best)),
              (false, ([], none))) ∧
          (∀ j ≤ steps,
            (sepOuterStep^[j] (sepOuterInit x)).isSome = true ∧
            OuterStateBounded x (sepOuterStep^[j] (sepOuterInit x))) ∧
          OuterAccSound x best ∧
          ResBounded n m best ∧
          (∀ b < k,
            ((List.range m).filter fun h => (bitsOfNat m b).getD h false).length = n →
            ∀ allocStar,
              ValidSubAlloc x.base
                ((List.range n, (List.range m).filter fun h => (bitsOfNat m b).getD h false),
                  (x.feasBits, x.angryBits)) allocStar →
              ∃ e h al, best = some ((e, h), al) ∧
                e ≤ rawSubAnnotatedEnvy x.base.toRaw
                  ((List.range n, (List.range m).filter fun h => (bitsOfNat m b).getD h false),
                    (x.feasBits, x.angryBits)) allocStar ∧
                (e = rawSubAnnotatedEnvy x.base.toRaw
                  ((List.range n, (List.range m).filter fun h => (bitsOfNat m b).getD h false),
                    (x.feasBits, x.angryBits)) allocStar →
                  rawSubHappy x.base.toRaw
                    ((List.range n, (List.range m).filter fun h => (bitsOfNat m b).getD h false),
                      (x.feasBits, x.angryBits)) allocStar ≤ h)) ∧
          (∀ (GClass : ∀ {n : ℕ}, SimpleGraph (Fin n) → Prop) (f : ℕ → ℕ),
            IsBalancedSeparable GClass f → Monotone f → GClass x.base.graph →
            steps ≤ k * (2 + sepStepBound f n)) := by
      intro k hk
      induction k with
      | zero =>
        refine ⟨0, none, ?_, ?_, fun _ _ _ h => by simp at h, trivial,
          fun _ hb => absurd hb (Nat.not_lt_zero _), fun _ _ _ _ _ => Nat.zero_le _⟩
        · have hpow : 0 < 2 ^ m := Nat.pos_of_ne_zero (by positivity)
          simpa [hpow] using hinit
        · intro j hj
          have hj0 : j = 0 := by omega
          subst hj0
          rw [Function.iterate_zero, id_eq, hinit]
          refine ⟨rfl, rfl, fun hb hhb => ?_, trivial, by simp, by simp, trivial⟩
          injection hhb with hhb
          rw [← hhb, length_bitsOfNat]
      | succ k ih =>
        obtain ⟨st0, best0, hend0, hmid0, hsound0, hres0, hcov0, hbnd0⟩ := ih (by omega)
        have hklt : k < 2 ^ m := by omega
        simp only [hklt, ↓reduceIte] at hend0
        set hbits := bitsOfNat m k
        set H_sub := (List.range m).filter fun h => hbits.getD h false
        have hH_nodup : H_sub.Nodup := List.Nodup.filter _ List.nodup_range
        have hH_lt : ∀ h ∈ H_sub, h < m := fun h hh => List.mem_range.mp (List.mem_filter.mp hh).1
        have hnext_eq : nextBits hbits =
            if k + 1 < 2 ^ m then some (bitsOfNat m (k + 1)) else none := by
          by_cases hk1 : k + 1 < 2 ^ m
          · simp only [hk1, ↓reduceIte, hbits, nextBits_bitsOfNat_of_lt hk1]
          · simp only [hk1, ↓reduceIte]
            have hkeq : k = 2 ^ m - 1 := by omega
            simp only [hbits, hkeq, nextBits_bitsOfNat_last]
        by_cases hHlen : H_sub.length = n
        · -- Valid size-`n` house subset: enter inner DFS stack machine!
          set rootSub : SubInst := ((List.range n, H_sub), (x.feasBits, x.angryBits))
          have hroot_val : ValidSubInst x.base rootSub :=
            ⟨by simp only [rootSub, List.length_range, hHlen], List.nodup_range,
              fun a ha => List.mem_range.mp ha,
              hH_nodup, hH_lt, x.length_feasBits, x.length_angryBits⟩
          obtain ⟨inSteps, inOut, hinPos, hinResB, hinOpt, hinBnd, hinSim⟩ :=
            sepInner_spec x.base rootSub hroot_val
          obtain ⟨hinEnd, hinMid⟩ := hinSim [] none
          -- Step 1: enter active mode pushing `mkSepFrame rootSub`.
          have hstep_enter : sepOuterStep
              (some ((x.toRaw, (some hbits, best0)), (false, ([], none)))) =
              some ((x.toRaw, (some hbits, best0)), (true, ([mkSepFrame rootSub], none))) := by
            unfold sepOuterStep
            simp only [Option.elim_some, Bool.false_eq_true, ↓reduceIte]
            change (if decide (H_sub.length = n) then _ else _) = _
            simp only [hHlen, decide_true, ↓reduceIte, AnnotatedGHAInstance.toRaw_eq,
              GHAInstance.toRaw_eq, rootSub, H_sub, n, m]
          -- Next `inSteps` steps: run `sepInnerStep` faithfully while stack is non-empty.
          have hrun_inner : ∀ j ≤ inSteps,
              sepOuterStep^[j]
                (some ((x.toRaw, (some hbits, best0)), (true, ([mkSepFrame rootSub], none)))) =
              some ((x.toRaw, (some hbits, best0)),
                (true, (sepInnerStep x.base.toRaw)^[j] ([mkSepFrame rootSub], none))) := by
            intro j hj
            induction j with
            | zero => simp
            | succ j ihj =>
              rw [Function.iterate_succ_apply', ihj (by omega), Function.iterate_succ_apply']
              have hne := (hinMid j (by omega)).1
              cases hst : (sepInnerStep x.base.toRaw)^[j] ([mkSepFrame rootSub], none) with
              | mk stk ret =>
                rw [hst] at hne
                cases stk with
                | nil => exact absurd rfl hne
                | cons fr frs =>
                  simp [sepOuterStep, AnnotatedGHAInstance.toRaw_eq]
          -- Final step: stack empty, merge `inOut` into `best0` and advance `hbits`.
          set best1 := betterOHHAAN best0 inOut
          have hstep_exit : sepOuterStep
              (some ((x.toRaw, (some hbits, best0)), (true, ([], inOut)))) =
              some ((x.toRaw, (if k + 1 < 2 ^ m then some (bitsOfNat m (k + 1)) else none, best1)),
                (false, ([], none))) := by
            unfold sepOuterStep
            simp only [Option.elim_some, ↓reduceIte, List.isEmpty_nil, Bool.not_true,
              Bool.false_eq_true, hnext_eq, best1]
          have hinSound : OuterAccSound x inOut := by
            intro e h al heq
            rw [heq] at hinOpt
            obtain ⟨hopt, rfl, rfl⟩ := hinOpt
            refine ⟨validAllocList_of_root_subAlloc x hH_lt hopt.1,
              isFeasibleAllocation_of_root_subAlloc x hH_lt hopt.1,
              rawSubAnnotatedEnvy_root_eq x hH_lt hopt.1 _, rawSubHappy_root_eq x _⟩
          have hbest1_sound : OuterAccSound x best1 := outerAccSound_betterOHHAAN hsound0 hinSound
          have hbest1_res : ResBounded n m best1 := resBounded_betterOHHAAN hres0 hinResB
          have htotal_end :
              sepOuterStep^[st0 + (1 + inSteps + 1)] (sepOuterInit x) =
              some ((x.toRaw, (if k + 1 < 2 ^ m then some (bitsOfNat m (k + 1)) else none, best1)),
                (false, ([], none))) := by
            rw [show st0 + (1 + inSteps + 1) = 1 + (inSteps + (1 + st0)) by omega,
              Function.iterate_add_apply, Function.iterate_add_apply, Function.iterate_add_apply,
              hend0, Function.iterate_one, hstep_enter, hrun_inner inSteps le_rfl, hinEnd,
              hstep_exit]
          refine ⟨st0 + (1 + inSteps + 1), best1, htotal_end, ?_, hbest1_sound, hbest1_res, ?_, ?_⟩
          · intro j hj
            by_cases hj0 : j ≤ st0
            · exact hmid0 j hj0
            · by_cases hj_end : j = st0 + (1 + inSteps + 1)
              · rw [hj_end, htotal_end]
                refine ⟨rfl, rfl, fun hb hhb => ?_, hbest1_res, by simp, by simp, trivial⟩
                split_ifs at hhb with hk1
                · injection hhb with hhb; rw [← hhb, length_bitsOfNat]
              · set j' := j - (st0 + 1)
                have hj'_le : j' ≤ inSteps := by omega
                have hj_eq : j = j' + (1 + st0) := by omega
                rw [hj_eq, Function.iterate_add_apply, Function.iterate_add_apply, hend0,
                  Function.iterate_one, hstep_enter, hrun_inner j' hj'_le]
                refine ⟨rfl, rfl, fun hb hhb => ?_, hres0, ?_, ?_, ?_⟩
                · injection hhb with hhb; rw [← hhb, length_bitsOfNat]
                · by_cases hlt : j' < inSteps
                  · have hl := (hinMid j' hlt).2.1
                    have hd := sepDepth_le_self rootSub.1.1.length
                    have hrl : rootSub.1.1.length = n := by simp [rootSub]
                    rw [hrl] at hl hd
                    simp only [List.length_nil, Nat.zero_add] at hl
                    omega
                  · have hjeq : j' = inSteps := by omega
                    rw [hjeq, hinEnd]; simp
                · intro fr hfr
                  by_cases hlt : j' < inSteps
                  · rcases (hinMid j' hlt).2.2.1 fr hfr with hnil | hfb
                    · simp at hnil
                    · exact hfb
                  · have hjeq : j' = inSteps := by omega
                    rw [hjeq, hinEnd] at hfr; simp at hfr
                · by_cases hlt : j' < inSteps
                  · by_cases hj'0 : j' = 0
                    · rw [(hinMid j' hlt).2.2.2.1 hj'0]; trivial
                    · exact (hinMid j' hlt).2.2.2.2 (by omega)
                  · have hjeq : j' = inSteps := by omega
                    rw [hjeq, hinEnd]; exact hinResB
          · intro b hb hHblen allocStar hstar
            by_cases hbk : b < k
            · obtain ⟨e0, h0, al0, hbe0, he_le, hh_le⟩ := hcov0 b hbk hHblen allocStar hstar
              obtain ⟨e1, h1, al1, hbe1, he1, hh1⟩ := betterOHHAAN_le_cur (cand := inOut) hbe0
              exact ⟨e1, h1, al1, hbe1, he1.trans he_le, fun hEq => (hh_le (by omega)).trans
                (hh1 (by omega))⟩
            · have hbeq : b = k := by omega
              subst hbeq
              cases hinOut_eq : inOut with
              | none =>
                rw [hinOut_eq] at hinOpt
                exact absurd ⟨allocStar, hstar⟩ hinOpt
              | some p =>
                rcases p with ⟨⟨ei, hi⟩, ali⟩
                rw [hinOut_eq] at hinOpt
                obtain ⟨hopt, rfl, rfl⟩ := hinOpt
                obtain ⟨he_opt, hh_opt⟩ := hopt.2 allocStar hstar
                obtain ⟨e1, h1, al1, hbe1, he1, hh1⟩ :=
                  betterOHHAAN_le_cand (cur := best0)
                    (e := rawSubAnnotatedEnvy x.base.toRaw rootSub ali)
                    (h := rawSubHappy x.base.toRaw rootSub ali) (al := ali)
                rw [show best1 = betterOHHAAN best0 (some ((rawSubAnnotatedEnvy x.base.toRaw rootSub
                  ali, rawSubHappy x.base.toRaw rootSub ali), ali)) by rw [← hinOut_eq]]
                change ∃ e h al,
                  betterOHHAAN best0 (some ((rawSubAnnotatedEnvy x.base.toRaw rootSub ali,
                      rawSubHappy x.base.toRaw rootSub ali), ali)) = some ((e, h), al) ∧
                    e ≤ rawSubAnnotatedEnvy x.base.toRaw rootSub allocStar ∧
                    (e = rawSubAnnotatedEnvy x.base.toRaw rootSub allocStar →
                      rawSubHappy x.base.toRaw rootSub allocStar ≤ h)
                exact ⟨e1, h1, al1, hbe1, he1.trans he_opt, fun hEq =>
                  (hh_opt (by omega)).trans (hh1 (by omega))⟩
          · intro GClass f hsep hmf hGx
            have h1 := hbnd0 GClass f hsep hmf hGx
            have h2 := hinBnd GClass f hsep hmf hGx
            simp only [rootSub, List.length_range] at h2
            rw [Nat.succ_mul]
            omega
        · -- `H_sub.length ≠ n`: skip in 1 outer step.
          have hstep_skip : sepOuterStep
              (some ((x.toRaw, (some hbits, best0)), (false, ([], none)))) =
              some ((x.toRaw, (if k + 1 < 2 ^ m then some (bitsOfNat m (k + 1)) else none, best0)),
                (false, ([], none))) := by
            unfold sepOuterStep
            simp only [Option.elim_some, Bool.false_eq_true, ↓reduceIte]
            change (if decide (H_sub.length = n) then _ else _) = _
            simp only [hHlen, decide_false, Bool.false_eq_true, ↓reduceIte, hnext_eq]
          have htotal_end :
              sepOuterStep^[st0 + 1] (sepOuterInit x) =
              some ((x.toRaw, (if k + 1 < 2 ^ m then some (bitsOfNat m (k + 1)) else none, best0)),
                (false, ([], none))) := by
            rw [Function.iterate_succ_apply', hend0, hstep_skip]
          refine ⟨st0 + 1, best0, htotal_end, ?_, hsound0, hres0, ?_, ?_⟩
          · intro j hj
            by_cases hj0 : j ≤ st0
            · exact hmid0 j hj0
            · have hj_eq : j = st0 + 1 := by omega
              rw [hj_eq, htotal_end]
              refine ⟨rfl, rfl, fun hb hhb => ?_, hres0, by simp, by simp, trivial⟩
              split_ifs at hhb with hk1
              · injection hhb with hhb; rw [← hhb, length_bitsOfNat]
          · intro b hb hHblen allocStar hstar
            by_cases hbk : b < k
            · exact hcov0 b hbk hHblen allocStar hstar
            · have hbeq : b = k := by omega
              subst hbeq
              exact absurd hHblen hHlen
          · intro GClass f hsep hmf hGx
            have h1 := hbnd0 GClass f hsep hmf hGx
            rw [Nat.succ_mul]
            omega
    obtain ⟨rounds, best, hend, hmid, hsound, _, hcov, hbnd⟩ := hloop (2 ^ m) le_rfl
    simp only [lt_irrefl (2 ^ m), ↓reduceIte] at hend
    refine ⟨rounds, best, hend, ?_, hmid, hsound, ?_, hbnd⟩
    · rw [Function.iterate_succ_apply', hend]; simp [sepOuterStep]
    · intro φ hφ
      -- Build the size-`n` house subset `im(φ)` and corresponding bitmask `b < 2^m`.
      classical
      let f_bits : Fin m → Bool := fun h => decide (∃ a : Fin n, φ a = h)
      obtain ⟨b, hb_lt, hb_eq⟩ := exists_nat_bitsOfNat_eq m f_bits
      set H_sub := (List.range m).filter fun h => (bitsOfNat m b).getD h false
      have hH_lt : ∀ h ∈ H_sub, h < m := fun h hh => List.mem_range.mp (List.mem_filter.mp hh).1
      have hH_mem : ∀ h : ℕ, h ∈ H_sub ↔ ∃ a : Fin n, (φ a).val = h := by
        intro h
        simp only [H_sub, List.mem_filter, List.mem_range]
        constructor
        · rintro ⟨hlt, hget⟩
          rw [hb_eq ⟨h, hlt⟩] at hget
          simp only [f_bits, decide_eq_true_eq] at hget
          obtain ⟨a, ha⟩ := hget
          exact ⟨a, congrArg Fin.val ha⟩
        · rintro ⟨a, rfl⟩
          refine ⟨(φ a).isLt, ?_⟩
          rw [hb_eq (φ a)]
          simp [f_bits]
      have hH_len : H_sub.length = n := by
        rw [← List.toFinset_card_of_nodup (List.Nodup.filter _ List.nodup_range)]
        have hbij : H_sub.toFinset = Finset.univ.image (fun a : Fin n => (φ a).val) := by
          ext h; simp [hH_mem]
        rw [hbij, Finset.card_image_of_injective _ (fun a₁ a₂ h => hφ.1 (Fin.ext h))]
        simp [n]
      let allocStar : List ℕ := (List.finRange n).map fun a => (φ a).val
      have hval_list : ValidAllocList x.base allocStar := by
        refine ⟨by simp [allocStar, n], fun i hi => ?_, ?_⟩
        · simp only [allocStar, List.getElem_map, List.getElem_finRange]
          exact (φ ⟨i, by simpa [allocStar] using hi⟩).isLt
        · exact (List.nodup_map_iff_inj_on (List.nodup_finRange n)).mpr
            fun a₁ _ a₂ _ h => hφ.1 (Fin.ext h)
      have halloc_eq : allocOfList hval_list = φ := by
        funext a
        apply Fin.ext
        simp [allocOfList_apply, allocStar]
      have hstar : ValidSubAlloc x.base ((List.range n, H_sub), (x.feasBits, x.angryBits))
          allocStar := by
        refine ⟨by simp [allocStar, n], fun a ha => ?_, fun a₁ ha₁ a₂ ha₂ heq => ?_, fun a ha => ?_⟩
        · have halt : a < n := List.mem_range.mp ha
          have hget : allocStar.getD a 0 = (φ ⟨a, halt⟩).val := by
            rw [list_getD_eq_getElem allocStar 0 (by simp [allocStar, halt])]
            simp [allocStar]
          rw [hget]
          exact (hH_mem _).mpr ⟨⟨a, halt⟩, rfl⟩
        · have ha1 : a₁ < n := List.mem_range.mp ha₁
          have ha2 : a₂ < n := List.mem_range.mp ha₂
          rw [list_getD_eq_getElem allocStar 0 (by simp [allocStar, ha1]),
            list_getD_eq_getElem allocStar 0 (by simp [allocStar, ha2])] at heq
          simp only [allocStar, List.getElem_map, List.getElem_finRange] at heq
          exact congrArg Fin.val (hφ.1 (Fin.ext heq))
        · have halt : a < n := List.mem_range.mp ha
          have hget : allocStar.getD a 0 = (φ ⟨a, halt⟩).val := by
            rw [list_getD_eq_getElem allocStar 0 (by simp [allocStar, halt])]
            simp [allocStar]
          rw [hget, x.getD_feasBits ⟨a, halt⟩ (φ ⟨a, halt⟩)]
          exact (AnnotatedGHAInstance.mem_feasSet_iff x ⟨a, halt⟩ (φ ⟨a, halt⟩)).mp
            (hφ.2 ⟨a, halt⟩)
      obtain ⟨e, h, al, hbe, he_le, hh_le⟩ := hcov b hb_lt hH_len allocStar hstar
      rw [rawSubAnnotatedEnvy_root_eq x hH_lt hstar hval_list, halloc_eq] at he_le hh_le
      rw [rawSubHappy_root_eq x hval_list, halloc_eq] at hh_le
      exact ⟨e, h, al, hbe, he_le, hh_le⟩
  · -- `m < n`: halts after `0` rounds (`sepOuterStep (sepOuterInit x) = none`); infeasible.
    have hinit : sepOuterInit x = some ((x.toRaw, (none, none)), (false, ([], none))) := by
      unfold sepOuterInit
      simp [n, m, hnm]
    refine ⟨0, none, by simpa using hinit, ?_, ?_, fun _ _ _ h => by simp at h, ?_,
      fun _ _ _ _ _ => Nat.zero_le _⟩
    · rw [Function.iterate_one, hinit]; simp [sepOuterStep]
    · intro j hj
      have hj0 : j = 0 := by omega
      subst hj0
      rw [Function.iterate_zero, id_eq, hinit]
      exact ⟨rfl, rfl, fun _ h => by simp at h, trivial, by simp, by simp, trivial⟩
    · intro φ hφ
      have hcard := Fintype.card_le_of_injective φ hφ.1
      simp only [Fintype.card_fin] at hcard
      omega

/-- Exact deterministic outer-loop round count for Algorithm 3 on `x`. -/
noncomputable def sepOuterRounds (x : AnnotatedGHAInstance) : ℕ :=
  Classical.choose (sepOuter_spec x)

/-- Algorithm 3 solver for **OHAANR** / **OHAANR-H** (`exact.tex:184-223`), returning an optimal
allocation list `Option (List ℕ)`. -/
noncomputable def solveSepRecAnnotated (x : AnnotatedGHAInstance) : Option (List ℕ) :=
  sepOuterFin (sepOuterStep^[sepOuterRounds x] (sepOuterInit x))

/-- Algorithm 3 solver for **OHAAN** / **OHHAAN** on a plain `GHAInstance` via
`AnnotatedGHAInstance.ofGHA`. -/
noncomputable def solveSepRec (x : GHAInstance) : Option (List ℕ) :=
  solveSepRecAnnotated (AnnotatedGHAInstance.ofGHA x)

/-! ## Correctness Theorems for OHAANR-H, OHAANR, OHHAAN, and OHAAN -/

/-- **Exact Correctness of Algorithm 3 on Annotated Instances (`exact.tex:130,228`)**:
`solveSepRecAnnotated x` outputs an **OHAANR-H**-optimal (and hence **OHAANR**-optimal) feasible
allocation whenever one exists, and `none` iff no feasible allocation exists. -/
theorem solveSepRecAnnotated_correct (x : AnnotatedGHAInstance) :
    match solveSepRecAnnotated x with
    | some alloc =>
        ∃ hval : ValidAllocList x.base alloc,
          IsAnnotatedOptimallyHappy x.base.graph x.base.prefs x.feasSet x.angrySet
            (allocOfList hval)
    | none => ¬ ∃ φ : Fin x.base.numAgents → Fin x.base.numHouses,
        IsFeasibleAllocation x.feasSet φ := by
  have hspec := Classical.choose_spec (sepOuter_spec x)
  obtain ⟨best, hend, _, _, hsound, hcov, _⟩ := hspec
  have hsol : solveSepRecAnnotated x = best.elim none (fun r => some r.2) := by
    unfold solveSepRecAnnotated sepOuterRounds
    rw [hend]
    rfl
  rw [hsol]
  cases hbest : best with
  | none =>
    simp only [Option.elim_none]
    rintro ⟨φ, hφ⟩
    obtain ⟨_, _, _, hbe, _, _⟩ := hcov φ hφ
    rw [hbest] at hbe
    simp at hbe
  | some p =>
    rcases p with ⟨⟨e, h⟩, al⟩
    simp only [Option.elim_some]
    obtain ⟨hval, hfeas, rfl, rfl⟩ := hsound e h al hbest
    have hmin : IsAnnotatedMinEnvy x.base.graph x.base.prefs x.feasSet x.angrySet
        (allocOfList hval) := by
      refine ⟨hfeas, fun φ hφ => ?_⟩
      obtain ⟨e', h', al', hbe, he_le, _⟩ := hcov φ hφ
      rw [hbest] at hbe
      injection hbe with hbe
      injection hbe with heh _
      injection heh with he _
      subst he
      exact he_le
    refine ⟨hval, hmin, fun φ hφ => ?_⟩
    obtain ⟨e', h', al', hbe, he_le, hh_le⟩ := hcov φ hφ.1
    rw [hbest] at hbe
    injection hbe with hbe
    injection hbe with heh _
    injection heh with he hh
    subst he; subst hh
    exact hh_le (le_antisymm he_le (hφ.2 (allocOfList hval) hfeas))

/-- **Exact Correctness of Algorithm 3 on Plain `GHAInstance` (`exact.tex:124,130,228`)**:
`solveSepRec x` outputs an **OHHAAN**-optimal (and hence **OHAAN**-optimal) allocation whenever
one exists, and `none` iff no allocation exists. -/
theorem solveSepRec_correct (x : GHAInstance) :
    match solveSepRec x with
    | some alloc =>
        ∃ hval : ValidAllocList x alloc,
          IsOptimallyHappy x.graph x.prefs (allocOfList hval)
    | none => ¬ ∃ φ : Fin x.numAgents → Fin x.numHouses, IsAllocation φ := by
  have hcorr := solveSepRecAnnotated_correct (AnnotatedGHAInstance.ofGHA x)
  have hfeas_iff : ∀ φ : Fin x.numAgents → Fin x.numHouses,
      IsFeasibleAllocation (AnnotatedGHAInstance.ofGHA x).feasSet φ ↔ IsAllocation φ := fun φ => by
    constructor
    · exact fun h => h.1
    · intro h
      refine ⟨h, fun a => ?_⟩
      exact (AnnotatedGHAInstance.mem_feasSet_iff (AnnotatedGHAInstance.ofGHA x) a (φ a)).mpr rfl
  have henvy_eq : ∀ φ : Fin (AnnotatedGHAInstance.ofGHA x).base.numAgents →
        Fin (AnnotatedGHAInstance.ofGHA x).base.numHouses,
      annotatedEnvy (AnnotatedGHAInstance.ofGHA x).base.graph
        (AnnotatedGHAInstance.ofGHA x).base.prefs (AnnotatedGHAInstance.ofGHA x).angrySet φ =
        envy x.graph x.prefs φ := fun φ => by
    have hangry : (AnnotatedGHAInstance.ofGHA x).angrySet = ∅ := by
      ext a
      rw [AnnotatedGHAInstance.mem_angrySet_iff]
      change false = true ↔ a ∈ (∅ : Finset _)
      simp
    rw [hangry]
    exact annotatedEnvy_empty_eq_envy x.graph x.prefs φ
  unfold solveSepRec
  cases hres : solveSepRecAnnotated (AnnotatedGHAInstance.ofGHA x) with
  | none =>
    rw [hres] at hcorr
    rintro ⟨φ, hφ⟩
    exact hcorr ⟨φ, (hfeas_iff φ).mpr hφ⟩
  | some alloc =>
    rw [hres] at hcorr
    obtain ⟨hval, ⟨hfeas, hmin⟩, hmax⟩ := hcorr
    have hmin' : IsMinEnvy x.graph x.prefs (allocOfList hval) := by
      refine ⟨(hfeas_iff _).mp hfeas, fun φ hφ => ?_⟩
      have h1 := hmin φ ((hfeas_iff φ).mpr hφ)
      rwa [henvy_eq (allocOfList hval), henvy_eq φ] at h1
    refine ⟨hval, hmin', fun φ hφ => hmax φ ⟨(hfeas_iff φ).mpr hφ.1, fun ψ hψ => ?_⟩⟩
    have h1 := hφ.2 ψ ((hfeas_iff ψ).mp hψ)
    rwa [henvy_eq φ, henvy_eq ψ]

/-! ## Master Multi-Tape TM Complexity Theorem and Main Theorems -/

/-- Master uniform multi-tape TM complexity bound for `solveSepRecAnnotated`: a single machine
computes `solveSepRecAnnotated` on EVERY `AnnotatedGHAInstance` in time
`c * (sepOuterRounds x + 1) * (5000 * (n + m + 1)^3 + |enc(x)| + 1)^d`. -/
private theorem sepRecAnnotated_computableInTimeAndSpace :
    ∃ c d : ℕ, ComputableInTimeAndSpace solveSepRecAnnotated
      AnnotatedGHAInstance.encAnnotatedGHAInstance (encOption (encList encUnary))
      (fun x => c * (sepOuterRounds x + 1) *
        (5000 * (x.base.numAgents + x.base.numHouses + 1) ^ 3 +
          (AnnotatedGHAInstance.encAnnotatedGHAInstance x).length + 1) ^ d)
      (fun x => c * (5000 * (x.base.numAgents + x.base.numHouses + 1) ^ 3 +
          (AnnotatedGHAInstance.encAnnotatedGHAInstance x).length + 1) ^ d) := by
  exact exists_computableInTimeAndSpace_iterateWhile
    computableInPolyTime_sepOuterInit
    computableInPolyTime_sepOuterStep
    computableInPolyTime_sepOuterFin
    (r := sepOuterRounds)
    (l := fun x => 5000 * (x.base.numAgents + x.base.numHouses + 1) ^ 3)
    (fun x j hj => by
      obtain ⟨_, _, _, hmid, _, _, _⟩ := Classical.choose_spec (sepOuter_spec x)
      exact length_encSepOuterState_le_of_bounded (hmid j hj).2)
    (fun x k hk => by
      obtain ⟨_, _, _, hmid, _, _, _⟩ := Classical.choose_spec (sepOuter_spec x)
      have his := (hmid (k + 1) hk).1
      cases hst : sepOuterStep^[k + 1] (sepOuterInit x) with
      | none => rw [hst] at his; simp at his
      | some _ => simp [encSepOuterState])
    (fun x => by
      obtain ⟨_, _, hhalt, _, _, _, _⟩ := Classical.choose_spec (sepOuter_spec x)
      unfold sepOuterRounds; rw [hhalt]; rfl)

/-- Helper bounding `5000 * S^3 + |enc(x)| + 1 ≤ 5020 * S^3`. -/
private theorem sepOuterLen_le (x : AnnotatedGHAInstance) :
    5000 * (x.base.numAgents + x.base.numHouses + 1) ^ 3 +
      (AnnotatedGHAInstance.encAnnotatedGHAInstance x).length + 1 ≤
    5020 * (x.base.numAgents + x.base.numHouses + 1) ^ 3 := by
  have h1 := x.length_encAnnotatedGHAInstance_le
  have hS1 : 1 ≤ x.base.numAgents + x.base.numHouses + 1 := by omega
  have hS2 : (x.base.numAgents + x.base.numHouses + 1) ^ 2 ≤
      (x.base.numAgents + x.base.numHouses + 1) ^ 3 := Nat.pow_le_pow_right hS1 (by decide)
  have hS0 : 1 ≤ (x.base.numAgents + x.base.numHouses + 1) ^ 3 :=
    Nat.one_le_pow 3 (x.base.numAgents + x.base.numHouses + 1) hS1
  nlinarith

/-- Restricting / re-encoding a `ComputableInTimeAndSpace` machine along maps preserving bit
encodings preserves the same multi-tape TM and resource bounds. -/
private theorem computableInTimeAndSpace_reencode {α β γ δ : Type*}
    {f : α → β} {encIn : α ↪ List Bool} {encOut : β ↪ List Bool} {t s : α → ℕ}
    (h : ComputableInTimeAndSpace f encIn encOut t s)
    (gIn : γ → α) (f' : γ → δ) (encIn' : γ ↪ List Bool) (encOut' : δ ↪ List Bool)
    (hencIn : ∀ c, encIn' c = encIn (gIn c))
    (hencOut : ∀ c, encOut' (f' c) = encOut (f (gIn c))) :
    ComputableInTimeAndSpace f' encIn' encOut'
      (fun c => t (gIn c)) (fun c => s (gIn c)) := by
  obtain ⟨k, State, hfinite, tm, htm⟩ := h
  refine ⟨k, State, hfinite, tm, fun c => ?_⟩
  have hc := htm (gIn c)
  simpa [hencIn c, hencOut c] using hc

/-- Shared real-valued complexity algebra for `thm_sep_rec` and `thm_sep_rec_gha`. -/
private theorem sepRec_monotone_bound (f : ℕ → ℕ) (hmf : Monotone f)
    {c d n m rounds encLen : ℕ}
    (hrounds : rounds ≤ 2 ^ m * (2 + sepStepBound f n))
    (hlen : 5000 * (n + m + 1) ^ 3 + encLen + 1 ≤ 5020 * (n + m + 1) ^ 3) :
    ((c * (rounds + 1) * (5000 * (n + m + 1) ^ 3 + encLen + 1) ^ d : ℕ) : ℝ) ≤
    ((c * 4 * (2 ^ 500) * 5020 ^ d : ℕ) : ℝ) *
      (((n + m + 1 : ℕ) : ℝ) ^ (3 * d) *
        (2 : ℝ) ^ ((m : ℝ) + 10 * (f n : ℝ) * (Real.log ((n + 2 : ℕ) : ℝ)) ^ 2 +
          250 * (n : ℝ))) +
    ((c * 4 * (2 ^ 500) * 5020 ^ d : ℕ) : ℝ) := by
  have hrounds1 : rounds + 1 ≤ 4 * (2 ^ m * sepStepBound f n) := by
    have h1 := sepStepBound_pos f n
    have h2 : 1 ≤ 2 ^ m := Nat.one_le_two_pow
    have h3 : 2 + sepStepBound f n ≤ 3 * sepStepBound f n := by omega
    have h4 : 2 ^ m * (2 + sepStepBound f n) ≤ 3 * (2 ^ m * sepStepBound f n) := by
      calc 2 ^ m * (2 + sepStepBound f n) ≤ 2 ^ m * (3 * sepStepBound f n) :=
            Nat.mul_le_mul_left _ h3
        _ = 3 * (2 ^ m * sepStepBound f n) := by ring
    have h5 : 1 ≤ 2 ^ m * sepStepBound f n := Nat.mul_pos h2 h1
    omega
  have hpow_le : (5000 * (n + m + 1) ^ 3 + encLen + 1) ^ d ≤
      5020 ^ d * (n + m + 1) ^ (3 * d) := by
    calc _ ≤ (5020 * (n + m + 1) ^ 3) ^ d := Nat.pow_le_pow_left hlen d
      _ = 5020 ^ d * ((n + m + 1) ^ 3) ^ d := Nat.mul_pow ..
      _ = 5020 ^ d * (n + m + 1) ^ (3 * d) := by rw [← Nat.pow_mul]
  have hnat : c * (rounds + 1) * (5000 * (n + m + 1) ^ 3 + encLen + 1) ^ d ≤
      c * 4 * 5020 ^ d * ((n + m + 1) ^ (3 * d) * (2 ^ m * sepStepBound f n)) := by
    calc _ ≤ c * (4 * (2 ^ m * sepStepBound f n)) * (5020 ^ d * (n + m + 1) ^ (3 * d)) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left c hrounds1) hpow_le
      _ = c * 4 * 5020 ^ d * ((n + m + 1) ^ (3 * d) * (2 ^ m * sepStepBound f n)) := by ring
  have hcast :
      ((c * (rounds + 1) * (5000 * (n + m + 1) ^ 3 + encLen + 1) ^ d : ℕ) : ℝ) ≤
      ((c * 4 * 5020 ^ d : ℕ) : ℝ) *
        (((n + m + 1 : ℕ) : ℝ) ^ (3 * d) * ((2 : ℝ) ^ m * ((sepStepBound f n : ℕ) : ℝ))) := by
    have h1 : ((c * (rounds + 1) * (5000 * (n + m + 1) ^ 3 + encLen + 1) ^ d : ℕ) : ℝ) ≤
        ((c * 4 * 5020 ^ d * ((n + m + 1) ^ (3 * d) * (2 ^ m * sepStepBound f n)) : ℕ) : ℝ) :=
      Nat.cast_le.mpr hnat
    simpa [Nat.cast_mul, Nat.cast_pow] using h1
  have hsb := sepStepBound_monotone f hmf n
  have hC500_cast : (2 : ℝ) ^ (500 : ℕ) = ((2 ^ 500 : ℕ) : ℝ) := by
    rw [Nat.cast_pow, Nat.cast_ofNat]
  generalize (2 ^ 500 : ℕ) = C500 at hC500_cast ⊢
  have h2split :
      (2 : ℝ) ^ m * (2 : ℝ) ^ (10 * (f n : ℝ) * (Real.log ((n + 2 : ℕ) : ℝ)) ^ 2 +
        250 * (n : ℝ) + 500) =
      (C500 : ℝ) *
        (2 : ℝ) ^ ((m : ℝ) + 10 * (f n : ℝ) * (Real.log ((n + 2 : ℕ) : ℝ)) ^ 2 +
          250 * (n : ℝ)) := by
    rw [← Real.rpow_natCast 2 m, ← Real.rpow_add (by norm_num),
      show (m : ℝ) + (10 * (f n : ℝ) * (Real.log ((n + 2 : ℕ) : ℝ)) ^ 2 + 250 * (n : ℝ) + 500) =
        ((500 : ℕ) : ℝ) + ((m : ℝ) + 10 * (f n : ℝ) * (Real.log ((n + 2 : ℕ) : ℝ)) ^ 2 +
          250 * (n : ℝ)) by push_cast; ring,
      Real.rpow_add (by norm_num), Real.rpow_natCast, hC500_cast]
  have hcomb :
      ((c * 4 * 5020 ^ d : ℕ) : ℝ) *
        (((n + m + 1 : ℕ) : ℝ) ^ (3 * d) * ((2 : ℝ) ^ m * ((sepStepBound f n : ℕ) : ℝ))) ≤
      ((c * 4 * C500 * 5020 ^ d : ℕ) : ℝ) *
        (((n + m + 1 : ℕ) : ℝ) ^ (3 * d) *
          (2 : ℝ) ^ ((m : ℝ) + 10 * (f n : ℝ) * (Real.log ((n + 2 : ℕ) : ℝ)) ^ 2 +
            250 * (n : ℝ))) := by
    have hmul :
        ((n + m + 1 : ℕ) : ℝ) ^ (3 * d) * ((2 : ℝ) ^ m * ((sepStepBound f n : ℕ) : ℝ)) ≤
        ((n + m + 1 : ℕ) : ℝ) ^ (3 * d) *
          ((2 : ℝ) ^ m * (2 : ℝ) ^ (10 * (f n : ℝ) * (Real.log ((n + 2 : ℕ) : ℝ)) ^ 2 +
            250 * (n : ℝ) + 500)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsb (by positivity)) (by positivity)
    rw [h2split] at hmul
    have hmul2 := mul_le_mul_of_nonneg_left hmul (Nat.cast_nonneg (α := ℝ) (c * 4 * 5020 ^ d))
    have hEq :
        ((c * 4 * 5020 ^ d : ℕ) : ℝ) *
          (((n + m + 1 : ℕ) : ℝ) ^ (3 * d) *
            ((C500 : ℝ) *
              (2 : ℝ) ^ ((m : ℝ) + 10 * (f n : ℝ) * (Real.log ((n + 2 : ℕ) : ℝ)) ^ 2 +
                250 * (n : ℝ)))) =
        ((c * 4 * C500 * 5020 ^ d : ℕ) : ℝ) *
          (((n + m + 1 : ℕ) : ℝ) ^ (3 * d) *
            (2 : ℝ) ^ ((m : ℝ) + 10 * (f n : ℝ) * (Real.log ((n + 2 : ℕ) : ℝ)) ^ 2 +
              250 * (n : ℝ))) := by
      push_cast; ring
    linarith
  have hCnn : (0 : ℝ) ≤ ((c * 4 * C500 * 5020 ^ d : ℕ) : ℝ) := Nat.cast_nonneg _
  linarith

/-- **Theorem 6 (`thm:sep-rec`, `exact.tex:130`) + Remark (`exact.tex:228`)**:
For every hereditary `f`-balanced-separable graph class `GClass` with `Monotone f`,
`solveSepRecAnnotated` solves **OHAANR** and **OHAANR-H** on `{x // GClass x.base.graph}` in time
`O((n + m + 1)^e · 2^{m + 10 · f(n) · log²(n + 2) + 250 · n})` on a native multi-tape Turing
machine. -/
theorem thm_sep_rec (GClass : ∀ {n : ℕ}, SimpleGraph (Fin n) → Prop) (f : ℕ → ℕ)
    (hsep : IsBalancedSeparable GClass f) (hmf : Monotone f) :
    ∃ e : ℕ, ComputableInTimeO
      (fun x : {x : AnnotatedGHAInstance // GClass x.base.graph} => solveSepRecAnnotated x.1)
      ((Function.Embedding.subtype _).trans AnnotatedGHAInstance.encAnnotatedGHAInstance)
      (encOption (encList encUnary))
      (fun x =>
        ((x.1.base.numAgents + x.1.base.numHouses + 1 : ℕ) : ℝ) ^ e *
          (2 : ℝ) ^ ((x.1.base.numHouses : ℝ) +
            10 * (f x.1.base.numAgents : ℝ) *
              (Real.log ((x.1.base.numAgents + 2 : ℕ) : ℝ)) ^ 2 +
            250 * (x.1.base.numAgents : ℝ))) := by
  obtain ⟨c, d, hcomp⟩ := sepRecAnnotated_computableInTimeAndSpace
  have hcomp_sub : ComputableInTimeAndSpace
      (fun x : {x : AnnotatedGHAInstance // GClass x.base.graph} => solveSepRecAnnotated x.1)
      ((Function.Embedding.subtype _).trans AnnotatedGHAInstance.encAnnotatedGHAInstance)
      (encOption (encList encUnary))
      (fun x => c * (sepOuterRounds x.1 + 1) *
        (5000 * (x.1.base.numAgents + x.1.base.numHouses + 1) ^ 3 +
          (AnnotatedGHAInstance.encAnnotatedGHAInstance x.1).length + 1) ^ d)
      (fun x => c * (5000 * (x.1.base.numAgents + x.1.base.numHouses + 1) ^ 3 +
          (AnnotatedGHAInstance.encAnnotatedGHAInstance x.1).length + 1) ^ d) :=
    computableInTimeAndSpace_reencode hcomp Subtype.val (fun x => solveSepRecAnnotated x.1)
      _ _ (fun _ => rfl) (fun _ => rfl)
  refine ⟨3 * d, c * 4 * 2 ^ 500 * 5020 ^ d, _, _, fun x => ?_, hcomp_sub⟩
  obtain ⟨_, _, _, _, _, _, hbnd⟩ := Classical.choose_spec (sepOuter_spec x.1)
  exact sepRec_monotone_bound f hmf
    (by simpa [sepOuterRounds] using hbnd GClass f hsep hmf x.2) (sepOuterLen_le x.1)

/-- Companion statement of **Theorem 6** (`exact.tex:130,228`) for plain `GHAInstance`
(**OHAAN** and **OHHAAN**) via `solveSepRec`. -/
theorem thm_sep_rec_gha (GClass : ∀ {n : ℕ}, SimpleGraph (Fin n) → Prop) (f : ℕ → ℕ)
    (hsep : IsBalancedSeparable GClass f) (hmf : Monotone f) :
    ∃ e : ℕ, ComputableInTimeO
      (fun x : {x : GHAInstance // GClass x.graph} => solveSepRec x.1)
      ((Function.Embedding.subtype _).trans GHAInstance.encGHAInstance)
      (encOption (encList encUnary))
      (fun x =>
        ((x.1.numAgents + x.1.numHouses + 1 : ℕ) : ℝ) ^ e *
          (2 : ℝ) ^ ((x.1.numHouses : ℝ) +
            10 * (f x.1.numAgents : ℝ) *
              (Real.log ((x.1.numAgents + 2 : ℕ) : ℝ)) ^ 2 +
            250 * (x.1.numAgents : ℝ))) := by
  obtain ⟨c, d, hcomp⟩ :
      ∃ c d : ℕ, ComputableInTimeAndSpace solveSepRec
        GHAInstance.encGHAInstance (encOption (encList encUnary))
        (fun x => c * (sepOuterRounds (AnnotatedGHAInstance.ofGHA x) + 1) *
          (5000 * (x.numAgents + x.numHouses + 1) ^ 3 +
            (GHAInstance.encGHAInstance x).length + 1) ^ d)
        (fun x => c * (5000 * (x.numAgents + x.numHouses + 1) ^ 3 +
            (GHAInstance.encGHAInstance x).length + 1) ^ d) := by
    exact exists_computableInTimeAndSpace_iterateWhile
      (computableInPolyTime_sepOuterInit.comp computableInPolyTime_ofGHA)
      computableInPolyTime_sepOuterStep
      computableInPolyTime_sepOuterFin
      (r := fun x => sepOuterRounds (AnnotatedGHAInstance.ofGHA x))
      (l := fun x => 5000 * (x.numAgents + x.numHouses + 1) ^ 3)
      (fun x j hj => by
        obtain ⟨_, _, _, hmid, _, _, _⟩ :=
          Classical.choose_spec (sepOuter_spec (AnnotatedGHAInstance.ofGHA x))
        exact length_encSepOuterState_le_of_bounded (hmid j hj).2)
      (fun x k hk => by
        obtain ⟨_, _, _, hmid, _, _, _⟩ :=
          Classical.choose_spec (sepOuter_spec (AnnotatedGHAInstance.ofGHA x))
        have his := (hmid (k + 1) hk).1
        cases hst : sepOuterStep^[k + 1] (sepOuterInit (AnnotatedGHAInstance.ofGHA x)) with
        | none => rw [hst] at his; simp at his
        | some _ =>
          change encSepOuterState
            (sepOuterStep^[k + 1] (sepOuterInit (AnnotatedGHAInstance.ofGHA x))) ≠ []
          rw [hst]; simp [encSepOuterState])
      (fun x => by
        obtain ⟨_, _, hhalt, _, _, _, _⟩ :=
          Classical.choose_spec (sepOuter_spec (AnnotatedGHAInstance.ofGHA x))
        change encSepOuterState
          (sepOuterStep^[sepOuterRounds (AnnotatedGHAInstance.ofGHA x) + 1]
            (sepOuterInit (AnnotatedGHAInstance.ofGHA x))) = []
        unfold sepOuterRounds; rw [hhalt]; rfl)
  have hcomp_sub : ComputableInTimeAndSpace
      (fun x : {x : GHAInstance // GClass x.graph} => solveSepRec x.1)
      ((Function.Embedding.subtype _).trans GHAInstance.encGHAInstance)
      (encOption (encList encUnary))
      (fun x => c * (sepOuterRounds (AnnotatedGHAInstance.ofGHA x.1) + 1) *
        (5000 * (x.1.numAgents + x.1.numHouses + 1) ^ 3 +
          (GHAInstance.encGHAInstance x.1).length + 1) ^ d)
      (fun x => c * (5000 * (x.1.numAgents + x.1.numHouses + 1) ^ 3 +
          (GHAInstance.encGHAInstance x.1).length + 1) ^ d) :=
    computableInTimeAndSpace_reencode hcomp Subtype.val (fun x => solveSepRec x.1)
      _ _ (fun _ => rfl) (fun _ => rfl)
  refine ⟨3 * d, c * 4 * 2 ^ 500 * 5020 ^ d, _, _, fun x => ?_, hcomp_sub⟩
  obtain ⟨_, _, _, _, _, _, hbnd⟩ :=
    Classical.choose_spec (sepOuter_spec (AnnotatedGHAInstance.ofGHA x.1))
  have hlen :
      5000 * (x.1.numAgents + x.1.numHouses + 1) ^ 3 + (GHAInstance.encGHAInstance x.1).length + 1 ≤
      5020 * (x.1.numAgents + x.1.numHouses + 1) ^ 3 := by
    have h1 := x.1.length_encGHAInstance_le
    have hS1 : 1 ≤ x.1.numAgents + x.1.numHouses + 1 := by omega
    have hS2 : (x.1.numAgents + x.1.numHouses + 1) ^ 2 ≤
        (x.1.numAgents + x.1.numHouses + 1) ^ 3 := Nat.pow_le_pow_right hS1 (by decide)
    have hS0 : 1 ≤ (x.1.numAgents + x.1.numHouses + 1) ^ 3 :=
      Nat.one_le_pow 3 (x.1.numAgents + x.1.numHouses + 1) hS1
    nlinarith
  exact sepRec_monotone_bound f hmf
    (by simpa [sepOuterRounds, AnnotatedGHAInstance.ofGHA_base] using
      hbnd GClass f hsep hmf x.2) hlen

/-! ## Corollary: Treewidth and Sublinear Balanced Separators (`exact.tex:243-248`) -/

/-- Helper absorbing `((n + m + 1)^e : ℝ)` into `2^e * 2^(e * (Cm + 1) * n)` when `m ≤ Cm * n`. -/
private theorem poly_le_two_pow_of_linear {n m Cm e : ℕ} (hm : m ≤ Cm * n) :
    ((n + m + 1 : ℕ) : ℝ) ^ e ≤
      ((2 ^ e : ℕ) : ℝ) * (2 : ℝ) ^ (((e * (Cm + 1) : ℕ) : ℝ) * (n : ℝ)) := by
  have h1 : n + m + 1 ≤ (Cm + 1) * n + 1 := by nlinarith
  have h2 : (Cm + 1) * n + 1 ≤ 2 ^ ((Cm + 1) * n + 1) := Nat.lt_two_pow_self.le
  have h3 : (n + m + 1) ^ e ≤ 2 ^ e * 2 ^ (e * (Cm + 1) * n) := by
    calc (n + m + 1) ^ e ≤ (2 ^ ((Cm + 1) * n + 1)) ^ e :=
          Nat.pow_le_pow_left (h1.trans h2) e
      _ = 2 ^ (((Cm + 1) * n + 1) * e) := (Nat.pow_mul ..).symm
      _ = 2 ^ (e + e * (Cm + 1) * n) := by congr 1; ring
      _ = 2 ^ e * 2 ^ (e * (Cm + 1) * n) := Nat.pow_add ..
  have h4 :
      (((n + m + 1 : ℕ) : ℝ) ^ e) ≤ ((2 ^ e : ℕ) : ℝ) * ((2 : ℝ) ^ (e * (Cm + 1) * n : ℕ)) := by
    exact_mod_cast h3
  rw [← Real.rpow_natCast 2 (e * (Cm + 1) * n)] at h4
  simpa [Nat.cast_mul] using h4

/-- Monotonicity of `u ↦ u / Real.log (u + 2)` on `ℕ`. -/
private theorem nat_div_log_add_two_mono {u t : ℕ} (hut : u ≤ t) :
    (u : ℝ) / Real.log ((u + 2 : ℕ) : ℝ) ≤ (t : ℝ) / Real.log ((t + 2 : ℕ) : ℝ) := by
  have hlog_pos : ∀ k : ℕ, (0 : ℝ) < Real.log ((k + 2 : ℕ) : ℝ) := fun k =>
    Real.log_pos (by exact_mod_cast (show 1 < k + 2 by omega))
  cases u with
  | zero =>
    simp only [Nat.cast_zero, zero_div]
    exact div_nonneg (Nat.cast_nonneg _) (hlog_pos t).le
  | succ u' =>
    rw [div_le_div_iff₀ (hlog_pos (u' + 1)) (hlog_pos t)]
    have hlog3 : (1 : ℝ) < Real.log ((u' + 1 + 2 : ℕ) : ℝ) := by
      rw [← Real.log_exp 1]
      refine Real.log_lt_log (Real.exp_pos 1) ?_
      have he := Real.exp_one_lt_d9
      have hge3 : (3 : ℝ) ≤ ((u' + 1 + 2 : ℕ) : ℝ) := by
        exact_mod_cast (show 3 ≤ u' + 1 + 2 by omega)
      linarith
    have hdiff : Real.log ((t + 2 : ℕ) : ℝ) - Real.log ((u' + 1 + 2 : ℕ) : ℝ) ≤
        ((t : ℝ) - ((u' + 1 : ℕ) : ℝ)) / ((u' + 1 + 2 : ℕ) : ℝ) := by
      have h1 := Real.log_le_sub_one_of_pos
        (div_pos (by positivity : (0 : ℝ) < ((t + 2 : ℕ) : ℝ))
          (by positivity : (0 : ℝ) < ((u' + 1 + 2 : ℕ) : ℝ)))
      rw [Real.log_div (by positivity) (by positivity)] at h1
      have hsub : ((t + 2 : ℕ) : ℝ) / ((u' + 1 + 2 : ℕ) : ℝ) - 1 =
          ((t : ℝ) - ((u' + 1 : ℕ) : ℝ)) / ((u' + 1 + 2 : ℕ) : ℝ) := by
        field_simp; push_cast; ring
      linarith
    have hmul :
        ((u' + 1 : ℕ) : ℝ) *
            (Real.log ((t + 2 : ℕ) : ℝ) - Real.log ((u' + 1 + 2 : ℕ) : ℝ)) ≤
          ((t : ℝ) - ((u' + 1 : ℕ) : ℝ)) := by
      have h1 := mul_le_mul_of_nonneg_left hdiff (Nat.cast_nonneg (α := ℝ) (u' + 1))
      have h2 :
          ((u' + 1 : ℕ) : ℝ) *
              (((t : ℝ) - ((u' + 1 : ℕ) : ℝ)) / ((u' + 1 + 2 : ℕ) : ℝ)) ≤
            ((t : ℝ) - ((u' + 1 : ℕ) : ℝ)) := by
        rw [mul_div_assoc', div_le_iff₀ (by positivity : (0 : ℝ) < ((u' + 1 + 2 : ℕ) : ℝ))]
        have htd : (0 : ℝ) ≤ (t : ℝ) - ((u' + 1 : ℕ) : ℝ) := by
          have : ((u' + 1 : ℕ) : ℝ) ≤ (t : ℝ) := by exact_mod_cast hut
          linarith
        have hle : ((u' + 1 : ℕ) : ℝ) ≤ ((u' + 1 + 2 : ℕ) : ℝ) := by
          exact_mod_cast (show u' + 1 ≤ u' + 1 + 2 by omega)
        nlinarith
      exact h1.trans h2
    have htd : (0 : ℝ) ≤ (t : ℝ) - ((u' + 1 : ℕ) : ℝ) := by
      have : ((u' + 1 : ℕ) : ℝ) ≤ (t : ℝ) := by exact_mod_cast hut
      linarith
    nlinarith

/-- **Corollary Part 1 (`exact.tex:246`)**:
For every treewidth bound `tw` and house-ratio bound `m ≤ Cm * n`, Algorithm 3 solves
**OHAANR** and **OHAANR-H** (and hence **OHAAN** / **OHHAAN**) in worst-case time
`2^{O((tw + 1) · log²(n + 2) + n)}`. -/
theorem cor_sep_rec_treewidth (tw Cm : ℕ) :
    ∃ K : ℕ, ComputableInTimeO
      (fun x : {x : AnnotatedGHAInstance //
          x.base.graph.treewidth ≤ tw ∧ x.base.numHouses ≤ Cm * x.base.numAgents} =>
        solveSepRecAnnotated x.1)
      ((Function.Embedding.subtype _).trans AnnotatedGHAInstance.encAnnotatedGHAInstance)
      (encOption (encList encUnary))
      (fun x =>
        (2 : ℝ) ^ ((K : ℝ) *
          (((tw + 1 : ℕ) : ℝ) * (Real.log ((x.1.base.numAgents + 2 : ℕ) : ℝ)) ^ 2 +
            (x.1.base.numAgents : ℝ)))) := by
  obtain ⟨e, C, t, s, hbound, hcomp⟩ :=
    thm_sep_rec (fun {n} (G : SimpleGraph (Fin n)) => G.treewidth ≤ tw)
      (fun _ => tw + 1) (isBalancedSeparable_treewidth_le tw) (fun _ _ _ => le_rfl)
  have hcomp_sub : ComputableInTimeAndSpace
      (fun x : {x : AnnotatedGHAInstance //
          x.base.graph.treewidth ≤ tw ∧ x.base.numHouses ≤ Cm * x.base.numAgents} =>
        solveSepRecAnnotated x.1)
      ((Function.Embedding.subtype _).trans AnnotatedGHAInstance.encAnnotatedGHAInstance)
      (encOption (encList encUnary))
      (fun x => t ⟨x.1, x.2.1⟩) (fun x => s ⟨x.1, x.2.1⟩) :=
    computableInTimeAndSpace_reencode hcomp
      (fun x : {x : AnnotatedGHAInstance //
          x.base.graph.treewidth ≤ tw ∧ x.base.numHouses ≤ Cm * x.base.numAgents} => ⟨x.1, x.2.1⟩)
      (fun x => solveSepRecAnnotated x.1) _ _ (fun _ => rfl) (fun _ => rfl)
  set K := max 10 (e * (Cm + 1) + Cm + 250)
  refine ⟨K, C * 2 ^ e, _, _, fun x => ?_, hcomp_sub⟩
  set n := x.1.base.numAgents
  set m := x.1.base.numHouses
  have htb : (t ⟨x.1, x.2.1⟩ : ℝ) ≤
      (C : ℝ) * (((n + m + 1 : ℕ) : ℝ) ^ e *
        (2 : ℝ) ^ ((m : ℝ) + 10 * ((tw + 1 : ℕ) : ℝ) * (Real.log ((n + 2 : ℕ) : ℝ)) ^ 2 +
          250 * (n : ℝ))) + (C : ℝ) :=
    hbound ⟨x.1, x.2.1⟩
  have hpoly := poly_le_two_pow_of_linear (e := e) x.2.2
  have hexp :
      (((e * (Cm + 1) : ℕ) : ℝ) * (n : ℝ)) +
        ((m : ℝ) + 10 * ((tw + 1 : ℕ) : ℝ) * (Real.log ((n + 2 : ℕ) : ℝ)) ^ 2 + 250 * (n : ℝ)) ≤
      (K : ℝ) * (((tw + 1 : ℕ) : ℝ) * (Real.log ((n + 2 : ℕ) : ℝ)) ^ 2 + (n : ℝ)) := by
    have hmR : (m : ℝ) ≤ (Cm : ℝ) * (n : ℝ) := by exact_mod_cast x.2.2
    have hK1 : (10 : ℝ) ≤ (K : ℝ) := by exact_mod_cast le_max_left 10 (e * (Cm + 1) + Cm + 250)
    have hK2 : ((e * (Cm + 1) + Cm + 250 : ℕ) : ℝ) ≤ (K : ℝ) := by
      exact_mod_cast le_max_right 10 (e * (Cm + 1) + Cm + 250)
    have hsq : (0 : ℝ) ≤ ((tw + 1 : ℕ) : ℝ) * (Real.log ((n + 2 : ℕ) : ℝ)) ^ 2 := by positivity
    push_cast at hK2 hsq ⊢
    nlinarith [Nat.cast_nonneg (α := ℝ) n]
  have hprod :
      ((n + m + 1 : ℕ) : ℝ) ^ e *
        (2 : ℝ) ^ ((m : ℝ) + 10 * ((tw + 1 : ℕ) : ℝ) * (Real.log ((n + 2 : ℕ) : ℝ)) ^ 2 +
          250 * (n : ℝ)) ≤
      ((2 ^ e : ℕ) : ℝ) *
        (2 : ℝ) ^ ((K : ℝ) *
          (((tw + 1 : ℕ) : ℝ) * (Real.log ((n + 2 : ℕ) : ℝ)) ^ 2 + (n : ℝ))) := by
    have h1 := mul_le_mul_of_nonneg_right hpoly (by positivity : (0 : ℝ) ≤
      (2 : ℝ) ^ ((m : ℝ) + 10 * ((tw + 1 : ℕ) : ℝ) * (Real.log ((n + 2 : ℕ) : ℝ)) ^ 2 +
        250 * (n : ℝ)))
    rw [mul_assoc (a := ((2 ^ e : ℕ) : ℝ)), ← Real.rpow_add (by norm_num)] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp) (by positivity))
  have hC : (0 : ℝ) ≤ (C : ℝ) := Nat.cast_nonneg C
  have h2e : (1 : ℝ) ≤ ((2 ^ e : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_two_pow
  have hC_le : (C : ℝ) ≤ ((C * 2 ^ e : ℕ) : ℝ) := by
    have : C ≤ C * 2 ^ e := Nat.le_mul_of_pos_right C (Nat.one_le_two_pow)
    exact_mod_cast this
  have hmul := mul_le_mul_of_nonneg_left hprod hC
  have hEq :
      (C : ℝ) * (((2 ^ e : ℕ) : ℝ) *
        (2 : ℝ) ^ ((K : ℝ) *
          (((tw + 1 : ℕ) : ℝ) * (Real.log ((n + 2 : ℕ) : ℝ)) ^ 2 + (n : ℝ)))) =
      ((C * 2 ^ e : ℕ) : ℝ) *
        (2 : ℝ) ^ ((K : ℝ) *
          (((tw + 1 : ℕ) : ℝ) * (Real.log ((n + 2 : ℕ) : ℝ)) ^ 2 + (n : ℝ))) := by
    rw [Nat.cast_mul, mul_assoc]
  change (t ⟨x.1, x.2.1⟩ : ℝ) ≤
    ((C * 2 ^ e : ℕ) : ℝ) *
      (2 : ℝ) ^ ((K : ℝ) *
        (((tw + 1 : ℕ) : ℝ) * (Real.log ((n + 2 : ℕ) : ℝ)) ^ 2 + (n : ℝ))) +
    ((C * 2 ^ e : ℕ) : ℝ)
  linarith

/-- **Corollary Part 2 (`exact.tex:247`)**:
For every hereditary `f`-balanced-separable graph class `GClass` with
`f(t) ≤ Cf · t / log(t + 2)` (no monotonicity assumption on `f` needed) and `m ≤ Cm * n`,
Algorithm 3 solves **OHAANR** and **OHAANR-H** (and hence **OHAAN** / **OHHAAN**) in worst-case
time `2^{O(n)}`. -/
theorem cor_sep_rec_sublinear (GClass : ∀ {n : ℕ}, SimpleGraph (Fin n) → Prop) (f : ℕ → ℕ)
    (Cf : ℝ) (hCf : 0 ≤ Cf) (Cm : ℕ)
    (hsep : IsBalancedSeparable GClass f)
    (hf : ∀ t : ℕ, (f t : ℝ) ≤ Cf * (t : ℝ) / Real.log ((t + 2 : ℕ) : ℝ)) :
    ∃ K : ℕ, ComputableInTimeO
      (fun x : {x : AnnotatedGHAInstance //
          GClass x.base.graph ∧ x.base.numHouses ≤ Cm * x.base.numAgents} =>
        solveSepRecAnnotated x.1)
      ((Function.Embedding.subtype _).trans AnnotatedGHAInstance.encAnnotatedGHAInstance)
      (encOption (encList encUnary))
      (fun x => (2 : ℝ) ^ ((K : ℝ) * (x.1.base.numAgents : ℝ))) := by
  let fHat : ℕ → ℕ := fun t => (Finset.range (t + 1)).sup f
  have hfHat_mono : Monotone fHat := fun a b hab =>
    Finset.sup_mono (Finset.range_mono (Nat.add_le_add_right hab 1))
  have hf_le_fHat : ∀ t, f t ≤ fHat t := fun t =>
    Finset.le_sup (f := f) (Finset.mem_range.mpr (Nat.lt_succ_self t))
  have hsepHat : IsBalancedSeparable GClass fHat := by
    refine ⟨hsep.1, fun G hG => ?_⟩
    obtain ⟨S, V₁, V₂, h1, h2, h3, h4, hcard, h5, h6, h7⟩ := hsep.2 G hG
    exact ⟨S, V₁, V₂, h1, h2, h3, h4, hcard.trans (hf_le_fHat _), h5, h6, h7⟩
  have hfHat_bound : ∀ t : ℕ, (fHat t : ℝ) ≤ Cf * (t : ℝ) / Real.log ((t + 2 : ℕ) : ℝ) := by
    intro t
    obtain ⟨u, hu_mem, hu_eq⟩ : ∃ u ∈ Finset.range (t + 1), fHat t = f u := by
      obtain ⟨u, hu, hmax⟩ := Finset.exists_max_image (Finset.range (t + 1)) f
        (Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero t))
      exact ⟨u, hu, le_antisymm (Finset.sup_le fun v hv => hmax v hv) (Finset.le_sup (f := f) hu)⟩
    rw [hu_eq]
    have hut : u ≤ t := Nat.lt_succ_iff.mp (Finset.mem_range.mp hu_mem)
    calc (f u : ℝ) ≤ Cf * (u : ℝ) / Real.log ((u + 2 : ℕ) : ℝ) := hf u
      _ = Cf * ((u : ℝ) / Real.log ((u + 2 : ℕ) : ℝ)) := by ring
      _ ≤ Cf * ((t : ℝ) / Real.log ((t + 2 : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_left (nat_div_log_add_two_mono hut) hCf
      _ = Cf * (t : ℝ) / Real.log ((t + 2 : ℕ) : ℝ) := by ring
  obtain ⟨c, d, hcomp⟩ := sepRecAnnotated_computableInTimeAndSpace
  have hcomp_sub : ComputableInTimeAndSpace
      (fun x : {x : AnnotatedGHAInstance //
          GClass x.base.graph ∧ x.base.numHouses ≤ Cm * x.base.numAgents} =>
        solveSepRecAnnotated x.1)
      ((Function.Embedding.subtype _).trans AnnotatedGHAInstance.encAnnotatedGHAInstance)
      (encOption (encList encUnary))
      (fun x => c * (sepOuterRounds x.1 + 1) *
        (5000 * (x.1.base.numAgents + x.1.base.numHouses + 1) ^ 3 +
          (AnnotatedGHAInstance.encAnnotatedGHAInstance x.1).length + 1) ^ d)
      (fun x => c * (5000 * (x.1.base.numAgents + x.1.base.numHouses + 1) ^ 3 +
          (AnnotatedGHAInstance.encAnnotatedGHAInstance x.1).length + 1) ^ d) :=
    computableInTimeAndSpace_reencode hcomp Subtype.val (fun x => solveSepRecAnnotated x.1)
      _ _ (fun _ => rfl) (fun _ => rfl)
  set K := 3 * d * (Cm + 1) + Cm + Nat.ceil (6 * Cf) + 250
  refine ⟨K, c * 4 * 2 ^ 500 * 5020 ^ d * 2 ^ (3 * d), _, _, fun x => ?_, hcomp_sub⟩
  set n := x.1.base.numAgents
  set m := x.1.base.numHouses
  obtain ⟨_, _, _, _, _, _, hbnd⟩ := Classical.choose_spec (sepOuter_spec x.1)
  have hrounds : sepOuterRounds x.1 ≤ 2 ^ m * (2 + sepStepBound fHat n) := by
    simpa [sepOuterRounds] using hbnd GClass fHat hsepHat hfHat_mono x.2.1
  have hrounds1 : sepOuterRounds x.1 + 1 ≤ 4 * (2 ^ m * sepStepBound fHat n) := by
    have h1 := sepStepBound_pos fHat n
    have h2 : 1 ≤ 2 ^ m := Nat.one_le_two_pow
    have h3 : 2 + sepStepBound fHat n ≤ 3 * sepStepBound fHat n := by omega
    have h4 : 2 ^ m * (2 + sepStepBound fHat n) ≤ 3 * (2 ^ m * sepStepBound fHat n) := by
      calc 2 ^ m * (2 + sepStepBound fHat n) ≤ 2 ^ m * (3 * sepStepBound fHat n) :=
            Nat.mul_le_mul_left _ h3
        _ = 3 * (2 ^ m * sepStepBound fHat n) := by ring
    have h5 : 1 ≤ 2 ^ m * sepStepBound fHat n := Nat.mul_pos h2 h1
    omega
  have hpow_le :
      (5000 * (n + m + 1) ^ 3 +
          (AnnotatedGHAInstance.encAnnotatedGHAInstance x.1).length + 1) ^ d ≤
      5020 ^ d * (n + m + 1) ^ (3 * d) := by
    calc _ ≤ (5020 * (n + m + 1) ^ 3) ^ d := Nat.pow_le_pow_left (sepOuterLen_le x.1) d
      _ = 5020 ^ d * ((n + m + 1) ^ 3) ^ d := Nat.mul_pow ..
      _ = 5020 ^ d * (n + m + 1) ^ (3 * d) := by rw [← Nat.pow_mul]
  have hnat :
      c * (sepOuterRounds x.1 + 1) *
        (5000 * (n + m + 1) ^ 3 +
          (AnnotatedGHAInstance.encAnnotatedGHAInstance x.1).length + 1) ^ d ≤
      c * 4 * 5020 ^ d * ((n + m + 1) ^ (3 * d) * (2 ^ m * sepStepBound fHat n)) := by
    calc _ ≤ c * (4 * (2 ^ m * sepStepBound fHat n)) * (5020 ^ d * (n + m + 1) ^ (3 * d)) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left c hrounds1) hpow_le
      _ = c * 4 * 5020 ^ d * ((n + m + 1) ^ (3 * d) * (2 ^ m * sepStepBound fHat n)) := by ring
  have hcast :
      ((c * (sepOuterRounds x.1 + 1) *
        (5000 * (n + m + 1) ^ 3 +
          (AnnotatedGHAInstance.encAnnotatedGHAInstance x.1).length + 1) ^ d : ℕ) : ℝ) ≤
      ((c * 4 * 5020 ^ d : ℕ) : ℝ) *
        (((n + m + 1 : ℕ) : ℝ) ^ (3 * d) * ((2 : ℝ) ^ m * ((sepStepBound fHat n : ℕ) : ℝ))) := by
    have h1 : ((c * (sepOuterRounds x.1 + 1) *
        (5000 * (n + m + 1) ^ 3 +
          (AnnotatedGHAInstance.encAnnotatedGHAInstance x.1).length + 1) ^ d : ℕ) : ℝ) ≤
        ((c * 4 * 5020 ^ d * ((n + m + 1) ^ (3 * d) * (2 ^ m * sepStepBound fHat n)) : ℕ) : ℝ) :=
      Nat.cast_le.mpr hnat
    simpa [Nat.cast_mul, Nat.cast_pow] using h1
  have hsb := sepStepBound_sublinear fHat Cf hCf hfHat_bound n
  have hpoly := poly_le_two_pow_of_linear (e := 3 * d) x.2.2
  have hexp :
      (((3 * d * (Cm + 1) : ℕ) : ℝ) * (n : ℝ)) +
        ((m : ℝ) + ((6 * Cf + 250) * (n : ℝ))) ≤ (K : ℝ) * (n : ℝ) := by
    have hmR : (m : ℝ) ≤ (Cm : ℝ) * (n : ℝ) := by exact_mod_cast x.2.2
    have hceil : 6 * Cf ≤ (Nat.ceil (6 * Cf) : ℝ) := Nat.le_ceil (6 * Cf)
    have hKeq : (K : ℝ) = ((3 * d * (Cm + 1) : ℕ) : ℝ) + (Cm : ℝ) +
        (Nat.ceil (6 * Cf) : ℝ) + 250 := by
      simp only [K]; push_cast; ring
    rw [hKeq]
    nlinarith [Nat.cast_nonneg (α := ℝ) n]
  have hC500_cast : (2 : ℝ) ^ (500 : ℕ) = ((2 ^ 500 : ℕ) : ℝ) := by
    rw [Nat.cast_pow, Nat.cast_ofNat]
  change ((c * (sepOuterRounds x.1 + 1) *
      (5000 * (n + m + 1) ^ 3 +
        (AnnotatedGHAInstance.encAnnotatedGHAInstance x.1).length + 1) ^ d : ℕ) : ℝ) ≤
    ((c * 4 * (2 ^ 500) * 5020 ^ d * 2 ^ (3 * d) : ℕ) : ℝ) * (2 : ℝ) ^ ((K : ℝ) * (n : ℝ)) +
    ((c * 4 * (2 ^ 500) * 5020 ^ d * 2 ^ (3 * d) : ℕ) : ℝ)
  generalize (2 ^ 500 : ℕ) = C500 at hC500_cast ⊢
  have hprod :
      ((n + m + 1 : ℕ) : ℝ) ^ (3 * d) * ((2 : ℝ) ^ m * ((sepStepBound fHat n : ℕ) : ℝ)) ≤
      ((C500 * 2 ^ (3 * d) : ℕ) : ℝ) * (2 : ℝ) ^ ((K : ℝ) * (n : ℝ)) := by
    have h1 :
        ((n + m + 1 : ℕ) : ℝ) ^ (3 * d) * ((2 : ℝ) ^ m * ((sepStepBound fHat n : ℕ) : ℝ)) ≤
        (((2 ^ (3 * d) : ℕ) : ℝ) * (2 : ℝ) ^ (((3 * d * (Cm + 1) : ℕ) : ℝ) * (n : ℝ))) *
          ((2 : ℝ) ^ m * (2 : ℝ) ^ ((6 * Cf + 250) * (n : ℝ) + 500)) :=
      mul_le_mul hpoly (mul_le_mul_of_nonneg_left hsb (by positivity))
        (by positivity) (by positivity)
    have h2 :
        (((2 ^ (3 * d) : ℕ) : ℝ) * (2 : ℝ) ^ (((3 * d * (Cm + 1) : ℕ) : ℝ) * (n : ℝ))) *
          ((2 : ℝ) ^ m * (2 : ℝ) ^ ((6 * Cf + 250) * (n : ℝ) + 500)) =
        ((C500 * 2 ^ (3 * d) : ℕ) : ℝ) *
          (2 : ℝ) ^ ((((3 * d * (Cm + 1) : ℕ) : ℝ) * (n : ℝ)) +
            ((m : ℝ) + (6 * Cf + 250) * (n : ℝ))) := by
      rw [← Real.rpow_natCast 2 m, ← Real.rpow_add (by norm_num),
        mul_assoc, ← Real.rpow_add (by norm_num),
        show (((3 * d * (Cm + 1) : ℕ) : ℝ) * (n : ℝ)) +
            ((m : ℝ) + ((6 * Cf + 250) * (n : ℝ) + 500)) =
          ((500 : ℕ) : ℝ) + ((((3 * d * (Cm + 1) : ℕ) : ℝ) * (n : ℝ)) +
            ((m : ℝ) + (6 * Cf + 250) * (n : ℝ))) by push_cast; ring,
        Real.rpow_add (by norm_num), Real.rpow_natCast, hC500_cast, Nat.cast_mul (m := C500)]
      ring
    rw [h2] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp) (by positivity))
  have hmul := mul_le_mul_of_nonneg_left hprod (Nat.cast_nonneg (α := ℝ) (c * 4 * 5020 ^ d))
  have hEq :
      ((c * 4 * 5020 ^ d : ℕ) : ℝ) *
        (((C500 * 2 ^ (3 * d) : ℕ) : ℝ) * (2 : ℝ) ^ ((K : ℝ) * (n : ℝ))) =
      ((c * 4 * C500 * 5020 ^ d * 2 ^ (3 * d) : ℕ) : ℝ) * (2 : ℝ) ^ ((K : ℝ) * (n : ℝ)) := by
    push_cast; ring
  have hCnn : (0 : ℝ) ≤ ((c * 4 * C500 * 5020 ^ d * 2 ^ (3 * d) : ℕ) : ℝ) := Nat.cast_nonneg _
  linarith

end Papers.arxiv_2505_00296
