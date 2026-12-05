module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Koustav De, "On Robust Popular Matchings
   with Tie-Bounded Preferences and Stable Matchings with Two-Sided Ties", arXiv:2510.25209,
   https://arxiv.org/abs/2510.25209. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.Classes.P
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
public import Papers.arxiv_2510_25209.ComplexityOneSided
public import Papers.arxiv_2510_25209.Defs
public import Papers.arxiv_2510_25209.TwoSidedSolver

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Eq
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Max
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Size
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeLoops
import CslibFrontier.Tactic.PolyTime
import Mathlib.Data.List.GetD

/-!
# Polynomial-Time Monotone Dulmage–Mendelsohn Solver for `\TwoSd`

This module implements our verified monotone Dulmage–Mendelsohn solver (`TwoSidedSolver.solverRun`)
on a multi-tape Turing machine (`Cslib.Complexity.P`), proving:

- `computableInPolyTime_solverRunImpl`: the `(2|B| + 1)`-round solver runs in polynomial time.
- `solverRunImpl_eq_true_iff`: exact bisimulation with `TwoSidedOneTieInstance.HasPopularInMode`.
- `twoSided_popular_mem_P`: popular matching existence in `\TwoSd` belongs to `Cslib.Complexity.P`.
- `isPopular_map_equiv`, `hybridRow_spec`: shared transport and hybrid-row lemmas for
  `ComplexityRobustTwoSided`.

## Main definitions

- `ModeCode`, `encModeCode`, `SolverStateCode`, `encSolverState`, `solverStepImpl`,
  `solverRunImpl`, `decodeMode`: encoded monotone DM solver.
- `TwoSidedPopularLanguage`: language of valid `\TwoSd` tables admitting a popular matching.

## Main results

- `computableInPolyTime_solverRunImpl`, `solverRunImpl_eq_true_iff`, `twoSided_popular_mem_P`.
-/

public section

namespace Papers.arxiv_2510_25209

open Cslib.Algorithms.Lean.MaxFlow
open Cslib.Complexity
open Turing.MultiTapeTM

/-! ### 1. Polynomial-Time Implementation of the Monotone DM Solver for `\TwoSd` -/

/-- Mode tag encoding: `(0, 0, 0)` = `plain`, `(1, a₀, 0)` = `forbidA a₀`,
`(2, a₀, b₀)` = `forceEdge a₀ b₀`. -/
abbrev ModeCode := ℕ × ℕ × ℕ

/-- Encoding of `ModeCode`. -/
abbrev encModeCode : ModeCode ↪ List Bool := encPair encUnary (encPair encUnary encUnary)

/-- Solver state `(status, levels)`: `status = 0` running, `1` accepted, `2` rejected. -/
abbrev SolverStateCode := ℕ × List ℕ

/-- Encoding of `SolverStateCode`. -/
abbrev encSolverState : SolverStateCode ↪ List Bool := encPair encUnary (encList encUnary)

/-- Check if `(a, b)` is a plain tight edge of `p` at level vector `ℓ`. -/
def isPlainLevelEdgeImpl (p : PrefTable) (ℓ : List ℕ) (a b : ℕ) : Bool :=
  let L := p.2.getD a []
  let lb := ℓ.getD b 0
  (L.any fun x => decide (x = b)) &&
  if decide (lb = 0) then
    L.all (fun b' => decide (ℓ.getD b' 0 ≤ 1)) && isHeadEq L b
  else if decide (lb = 1) then
    isHeadEq (L.filter fun b' => decide (1 ≤ ℓ.getD b' 0)) b
  else
    isHeadEq (L.filter fun b' => decide (ℓ.getD b' 0 = 2)) b

/-- Mode-restricted tight edge predicate for `(p, mc)` at level vector `ℓ`. -/
def levelEdgeImpl (p : PrefTable) (mc : ModeCode) (ℓ : List ℕ) (a b : ℕ) : Bool :=
  if decide (mc.1 = 0) then
    isPlainLevelEdgeImpl p ℓ a b
  else if decide (mc.1 = 1) then
    decide (a ≠ mc.2.1) && isPlainLevelEdgeImpl p ℓ a b
  else
    (decide (a = mc.2.1) && decide (b = mc.2.2) && isPlainLevelEdgeImpl p ℓ mc.2.1 mc.2.2) ||
    (decide (a ≠ mc.2.1) && decide (b ≠ mc.2.2) && isPlainLevelEdgeImpl p ℓ a b)

/-- Mode compatibility check before matching. -/
def modeOKImpl (p : PrefTable) (mc : ModeCode) (ℓ : List ℕ) : Bool :=
  if decide (mc.1 = 0) then true
  else if decide (mc.1 = 1) then
    (p.2.getD mc.2.1 []).all fun b => decide (ℓ.getD b 0 = 0)
  else
    (p.2.getD mc.2.1 []).any fun x => decide (x = mc.2.2)

/-- Required job membership indicator `b ∈ reqB`. -/
def inReqBImpl (mc : ModeCode) (ℓ : List ℕ) (b : ℕ) : Bool :=
  decide (ℓ.getD b 0 ≤ 1) || (decide (mc.1 = 2) && decide (b = mc.2.2))

/-- Required applicant membership indicator `a ∈ reqA`. -/
def inReqAImpl (p : PrefTable) (mc : ModeCode) (ℓ : List ℕ) (a : ℕ) : Bool :=
  let hasPos := (p.2.getD a []).any fun b => decide (1 ≤ ℓ.getD b 0)
  if decide (mc.1 = 0) then hasPos
  else if decide (mc.1 = 1) then decide (a ≠ mc.2.1) && hasPos
  else decide (a = mc.2.1) || hasPos

/-- Even-right Boolean mask for `solverStepImpl` at `(p, mc, ℓ)`. -/
def solverErList (p : PrefTable) (mc : ModeCode) (ℓ : List ℕ) : List Bool :=
  (List.range p.1).map fun b =>
    inReqBImpl mc ℓ b &&
    decide (maxMatchCard p.2.length p.1
      (fun a b' => decide (b' ≠ b) && inReqBImpl mc ℓ b' && levelEdgeImpl p mc ℓ a b') =
      maxMatchCard p.2.length p.1 (fun a b' => inReqBImpl mc ℓ b' && levelEdgeImpl p mc ℓ a b'))

/-- One iteration of the monotone Dulmage–Mendelsohn solver on encoded states. -/
def solverStepImpl (inp : PrefTable × ModeCode) (st : SolverStateCode) : SolverStateCode :=
  if decide (st.1 ≠ 0) then st
  else if !(modeOKImpl inp.1 inp.2 st.2) then (2, [])
  else if (solverErList inp.1 inp.2 st.2).any fun b => b then
    if (List.range inp.1.1).any fun b =>
        (solverErList inp.1 inp.2 st.2).getD b false && decide (st.2.getD b 0 = 2) then
      (2, [])
    else
      (0, (List.range inp.1.1).map fun b =>
        if (solverErList inp.1 inp.2 st.2).getD b false then st.2.getD b 0 + 1 else st.2.getD b 0)
  else if decide (maxMatchCard inp.1.2.length inp.1.1
      (fun a b => inReqAImpl inp.1 inp.2 st.2 a && levelEdgeImpl inp.1 inp.2 st.2 a b) =
      ((List.range inp.1.2.length).filter (inReqAImpl inp.1 inp.2 st.2)).length) then
    (1, [])
  else (2, [])

/-- Full `(2 * nB + 1)`-round monotone DM solver on `PrefTable × ModeCode`. -/
def solverRunImpl (p : PrefTable) (mc : ModeCode) : Bool :=
  decide (((solverStepImpl (p, mc))^[2 * p.1 + 1] (0, List.replicate p.1 0)).1 = 1)

private theorem computableInPolyTime_isPlainLevelEdgeImpl :
    ComputableInPolyTime
      (fun x : (PrefTable × List ℕ) × ℕ × ℕ => isPlainLevelEdgeImpl x.1.1 x.1.2 x.2.1 x.2.2)
      (encPair (encPair encPrefTable (encList encUnary)) (encPair encUnary encUnary)) encBool := by
  let encX := encPair (encPair encPrefTable (encList encUnary)) (encPair encUnary encUnary)
  have hL : ComputableInPolyTime
      (fun x : (PrefTable × List ℕ) × ℕ × ℕ => x.1.1.2.getD x.2.1 []) encX (encList encUnary) := by
    fun_prop
  have hB : ComputableInPolyTime
      (fun x : (PrefTable × List ℕ) × ℕ × ℕ => x.2.2) encX encUnary := by fun_prop
  have hAny : ComputableInPolyTime
      (fun x : (PrefTable × List ℕ) × ℕ × ℕ =>
        (x.1.1.2.getD x.2.1 []).any fun y => decide (y = x.2.2)) encX encBool := by fun_prop
  have hAll1 : ComputableInPolyTime
      (fun x : (PrefTable × List ℕ) × ℕ × ℕ =>
        (x.1.1.2.getD x.2.1 []).all fun b' => decide (x.1.2.getD b' 0 ≤ 1)) encX encBool := by
    fun_prop
  have hHead0 : ComputableInPolyTime
      (fun x : (PrefTable × List ℕ) × ℕ × ℕ => isHeadEq (x.1.1.2.getD x.2.1 []) x.2.2)
      encX encBool :=
    computableInPolyTime_isHeadEq.comp' (hL.prod hB)
  have hFilt1 : ComputableInPolyTime
      (fun x : (PrefTable × List ℕ) × ℕ × ℕ =>
        (x.1.1.2.getD x.2.1 []).filter fun b' => decide (1 ≤ x.1.2.getD b' 0))
      encX (encList encUnary) := by fun_prop
  have hFilt2 : ComputableInPolyTime
      (fun x : (PrefTable × List ℕ) × ℕ × ℕ =>
        (x.1.1.2.getD x.2.1 []).filter fun b' => decide (x.1.2.getD b' 0 = 2))
      encX (encList encUnary) := by fun_prop
  have hHead1 : ComputableInPolyTime
      (fun x : (PrefTable × List ℕ) × ℕ × ℕ =>
        isHeadEq ((x.1.1.2.getD x.2.1 []).filter fun b' => decide (1 ≤ x.1.2.getD b' 0)) x.2.2)
      encX encBool :=
    computableInPolyTime_isHeadEq.comp' (hFilt1.prod hB)
  have hHead2 : ComputableInPolyTime
      (fun x : (PrefTable × List ℕ) × ℕ × ℕ =>
        isHeadEq ((x.1.1.2.getD x.2.1 []).filter fun b' => decide (x.1.2.getD b' 0 = 2)) x.2.2)
      encX encBool :=
    computableInPolyTime_isHeadEq.comp' (hFilt2.prod hB)
  have hC0 : ComputableInPolyTime
      (fun x : (PrefTable × List ℕ) × ℕ × ℕ => decide (x.1.2.getD x.2.2 0 = 0))
      encX encBool := by fun_prop
  have hC1 : ComputableInPolyTime
      (fun x : (PrefTable × List ℕ) × ℕ × ℕ => decide (x.1.2.getD x.2.2 0 = 1))
      encX encBool := by fun_prop
  have hIte1 := ComputableInPolyTime.ite' hC1 hHead1 hHead2
  have hIte0 := ComputableInPolyTime.ite' hC0 (ComputableInPolyTime.bool_and' hAll1 hHead0) hIte1
  exact ComputableInPolyTime.bool_and' hAny hIte0

private theorem computableInPolyTime_levelEdgeImpl :
    ComputableInPolyTime
      (fun x : ((PrefTable × ModeCode) × List ℕ) × ℕ × ℕ =>
        levelEdgeImpl x.1.1.1 x.1.1.2 x.1.2 x.2.1 x.2.2)
      (encPair (encPair (encPair encPrefTable encModeCode) (encList encUnary))
        (encPair encUnary encUnary)) encBool := by
  let encX := encPair (encPair (encPair encPrefTable encModeCode) (encList encUnary))
    (encPair encUnary encUnary)
  let encP := encPair (encPair encPrefTable (encList encUnary)) (encPair encUnary encUnary)
  have hP1 : ComputableInPolyTime
      (fun x : ((PrefTable × ModeCode) × List ℕ) × ℕ × ℕ =>
        isPlainLevelEdgeImpl x.1.1.1 x.1.2 x.2.1 x.2.2) encX encBool :=
    computableInPolyTime_isPlainLevelEdgeImpl.comp'
      (by fun_prop : ComputableInPolyTime
        (fun x : ((PrefTable × ModeCode) × List ℕ) × ℕ × ℕ =>
          ((x.1.1.1, x.1.2), (x.2.1, x.2.2))) encX encP)
  have hP0 : ComputableInPolyTime
      (fun x : ((PrefTable × ModeCode) × List ℕ) × ℕ × ℕ =>
        isPlainLevelEdgeImpl x.1.1.1 x.1.2 x.1.1.2.2.1 x.1.1.2.2.2) encX encBool :=
    computableInPolyTime_isPlainLevelEdgeImpl.comp'
      (by fun_prop : ComputableInPolyTime
        (fun x : ((PrefTable × ModeCode) × List ℕ) × ℕ × ℕ =>
          ((x.1.1.1, x.1.2), (x.1.1.2.2.1, x.1.1.2.2.2))) encX encP)
  have hG1 : ComputableInPolyTime
      (fun x : ((PrefTable × ModeCode) × List ℕ) × ℕ × ℕ =>
        decide (x.2.1 ≠ x.1.1.2.2.1)) encX encBool := by fun_prop
  have hG2a : ComputableInPolyTime
      (fun x : ((PrefTable × ModeCode) × List ℕ) × ℕ × ℕ =>
        decide (x.2.1 = x.1.1.2.2.1) && decide (x.2.2 = x.1.1.2.2.2)) encX encBool := by fun_prop
  have hG2b : ComputableInPolyTime
      (fun x : ((PrefTable × ModeCode) × List ℕ) × ℕ × ℕ =>
        decide (x.2.1 ≠ x.1.1.2.2.1) && decide (x.2.2 ≠ x.1.1.2.2.2)) encX encBool := by fun_prop
  have hB1 := ComputableInPolyTime.bool_and' hG1 hP1
  have hB2a := ComputableInPolyTime.bool_and' hG2a hP0
  have hB2b := ComputableInPolyTime.bool_and' hG2b hP1
  have hB2 := ComputableInPolyTime.bool_or.comp' (hB2a.prod hB2b)
  have hElse := ComputableInPolyTime.ite'
    (by fun_prop : ComputableInPolyTime
      (fun x : ((PrefTable × ModeCode) × List ℕ) × ℕ × ℕ => decide (x.1.1.2.1 = 1)) encX encBool)
    hB1 hB2
  exact ComputableInPolyTime.ite'
    (by fun_prop : ComputableInPolyTime
      (fun x : ((PrefTable × ModeCode) × List ℕ) × ℕ × ℕ => decide (x.1.1.2.1 = 0)) encX encBool)
    hP1 hElse

private theorem computableInPolyTime_solverStepImpl :
    ComputableInPolyTime
      (fun x : (PrefTable × ModeCode) × SolverStateCode => solverStepImpl x.1 x.2)
      (encPair (encPair encPrefTable encModeCode) encSolverState) encSolverState := by
  let encS := encPair (encPair encPrefTable encModeCode) encSolverState
  let encL := encPair (encPair encPrefTable encModeCode) (encList encUnary)
  let encLE := encPair encL (encPair encUnary encUnary)
  let encLB := encPair encL encUnary
  let encLBE := encPair encLB (encPair encUnary encUnary)
  have hEdgeL : ComputableInPolyTime
      (fun x : ((PrefTable × ModeCode) × List ℕ) × ℕ × ℕ =>
        levelEdgeImpl x.1.1.1 x.1.1.2 x.1.2 x.2.1 x.2.2) encLE encBool :=
    computableInPolyTime_levelEdgeImpl
  have hModeOK : ComputableInPolyTime
      (fun x : (PrefTable × ModeCode) × SolverStateCode =>
        !(modeOKImpl x.1.1 x.1.2 x.2.2)) encS encBool := by
    simp only [modeOKImpl]
    fun_prop
  have hReqB : ComputableInPolyTime
      (fun x : ((PrefTable × ModeCode) × List ℕ) × ℕ × ℕ =>
        inReqBImpl x.1.1.2 x.1.2 x.2.2) encLE encBool := by
    simp only [inReqBImpl]
    fun_prop
  have hReqA : ComputableInPolyTime
      (fun x : ((PrefTable × ModeCode) × List ℕ) × ℕ × ℕ =>
        inReqAImpl x.1.1.1 x.1.1.2 x.1.2 x.2.1) encLE encBool := by
    simp only [inReqAImpl]
    fun_prop
  have hNAL : ComputableInPolyTime (fun x : (PrefTable × ModeCode) × List ℕ => x.1.1.2.length)
      encL encUnary := by fun_prop
  have hNBL : ComputableInPolyTime (fun x : (PrefTable × ModeCode) × List ℕ => x.1.1.1)
      encL encUnary := by fun_prop
  have hBaseCard_L : ComputableInPolyTime
      (fun x : (PrefTable × ModeCode) × List ℕ =>
        maxMatchCard x.1.1.2.length x.1.1.1 fun a b =>
          inReqBImpl x.1.2 x.2 b && levelEdgeImpl x.1.1 x.1.2 x.2 a b) encL encUnary :=
    computableInPolyTime_maxMatchCard hNAL hNBL
      (ComputableInPolyTime.bool_and' hReqB hEdgeL)
  have hEdgeDel : ComputableInPolyTime
      (fun x : (((PrefTable × ModeCode) × List ℕ) × ℕ) × ℕ × ℕ =>
        decide (x.2.2 ≠ x.1.2) && inReqBImpl x.1.1.1.2 x.1.1.2 x.2.2 &&
          levelEdgeImpl x.1.1.1.1 x.1.1.1.2 x.1.1.2 x.2.1 x.2.2) encLBE encBool := by
    have hproj : ComputableInPolyTime
        (fun x : (((PrefTable × ModeCode) × List ℕ) × ℕ) × ℕ × ℕ => (x.1.1, x.2)) encLBE encLE := by
      fun_prop
    have hE := hEdgeL.comp' hproj
    have hB := hReqB.comp' hproj
    have hNe : ComputableInPolyTime
        (fun x : (((PrefTable × ModeCode) × List ℕ) × ℕ) × ℕ × ℕ =>
          decide (x.2.2 ≠ x.1.2)) encLBE encBool := by fun_prop
    exact ComputableInPolyTime.bool_and' (ComputableInPolyTime.bool_and' hNe hB) hE
  have hNALB : ComputableInPolyTime
      (fun x : ((PrefTable × ModeCode) × List ℕ) × ℕ => x.1.1.1.2.length) encLB encUnary := by
    fun_prop
  have hNBLB : ComputableInPolyTime
      (fun x : ((PrefTable × ModeCode) × List ℕ) × ℕ => x.1.1.1.1) encLB encUnary := by fun_prop
  have hDelCard : ComputableInPolyTime
      (fun x : ((PrefTable × ModeCode) × List ℕ) × ℕ =>
        maxMatchCard x.1.1.1.2.length x.1.1.1.1 fun a b' =>
          decide (b' ≠ x.2) && inReqBImpl x.1.1.2 x.1.2 b' &&
            levelEdgeImpl x.1.1.1 x.1.1.2 x.1.2 a b') encLB encUnary :=
    computableInPolyTime_maxMatchCard hNALB hNBLB hEdgeDel
  have hErItem : ComputableInPolyTime
      (fun x : ((PrefTable × ModeCode) × List ℕ) × ℕ =>
        inReqBImpl x.1.1.2 x.1.2 x.2 &&
        decide (maxMatchCard x.1.1.1.2.length x.1.1.1.1
          (fun a b' => decide (b' ≠ x.2) && inReqBImpl x.1.1.2 x.1.2 b' &&
            levelEdgeImpl x.1.1.1 x.1.1.2 x.1.2 a b') =
          maxMatchCard x.1.1.1.2.length x.1.1.1.1
            (fun a b' => inReqBImpl x.1.1.2 x.1.2 b' && levelEdgeImpl x.1.1.1 x.1.1.2 x.1.2 a b')))
      encLB encBool := by
    have hReqB1 : ComputableInPolyTime
        (fun x : ((PrefTable × ModeCode) × List ℕ) × ℕ => inReqBImpl x.1.1.2 x.1.2 x.2)
        encLB encBool := by simp only [inReqBImpl]; fun_prop
    have hBase1 : ComputableInPolyTime
        (fun x : ((PrefTable × ModeCode) × List ℕ) × ℕ =>
          maxMatchCard x.1.1.1.2.length x.1.1.1.1 fun a b' =>
            inReqBImpl x.1.1.2 x.1.2 b' && levelEdgeImpl x.1.1.1 x.1.1.2 x.1.2 a b')
        encLB encUnary :=
      hBaseCard_L.comp' (ComputableInPolyTime.fst encL encUnary)
    exact ComputableInPolyTime.bool_and' hReqB1 (ComputableInPolyTime.unary_eq' hDelCard hBase1)
  have hRangeB_L : ComputableInPolyTime
      (fun x : (PrefTable × ModeCode) × List ℕ => List.range x.1.1.1) encL (encList encUnary) := by
    fun_prop
  have hErList_L : ComputableInPolyTime
      (fun x : (PrefTable × ModeCode) × List ℕ => solverErList x.1.1 x.1.2 x.2)
      encL (encList encBool) :=
    ComputableInPolyTime.mapWithInput hRangeB_L hErItem
  have hCardA_L : ComputableInPolyTime
      (fun x : (PrefTable × ModeCode) × List ℕ =>
        maxMatchCard x.1.1.2.length x.1.1.1 fun a b =>
          inReqAImpl x.1.1 x.1.2 x.2 a && levelEdgeImpl x.1.1 x.1.2 x.2 a b) encL encUnary :=
    computableInPolyTime_maxMatchCard hNAL hNBL
      (ComputableInPolyTime.bool_and' hReqA hEdgeL)
  have hReqACard_L : ComputableInPolyTime
      (fun x : (PrefTable × ModeCode) × List ℕ =>
        ((List.range x.1.1.2.length).filter (inReqAImpl x.1.1 x.1.2 x.2)).length)
      encL encUnary := by
    have hRangeA_L : ComputableInPolyTime
        (fun x : (PrefTable × ModeCode) × List ℕ => List.range x.1.1.2.length)
        encL (encList encUnary) := by fun_prop
    have hPredA : ComputableInPolyTime
        (fun p : ((PrefTable × ModeCode) × List ℕ) × ℕ => inReqAImpl p.1.1.1 p.1.1.2 p.1.2 p.2)
        encLB encBool := by
      simp only [inReqAImpl]
      fun_prop
    exact (ComputableInPolyTime.length_list encUnary).comp'
      (ComputableInPolyTime.filterWithInput hRangeA_L hPredA)
  let encBody := encPair encL (encList encBool)
  have hBodyFromEr : ComputableInPolyTime
      (fun y : ((PrefTable × ModeCode) × List ℕ) × List Bool =>
        if y.2.any fun b => b then
          if (List.range y.1.1.1.1).any fun b =>
              y.2.getD b false && decide (y.1.2.getD b 0 = 2) then
            (2, [])
          else
            (0, (List.range y.1.1.1.1).map fun b =>
              if y.2.getD b false then y.1.2.getD b 0 + 1 else y.1.2.getD b 0)
        else
          if decide (maxMatchCard y.1.1.1.2.length y.1.1.1.1
              (fun a b => inReqAImpl y.1.1.1 y.1.1.2 y.1.2 a &&
                levelEdgeImpl y.1.1.1 y.1.1.2 y.1.2 a b) =
              ((List.range y.1.1.1.2.length).filter (inReqAImpl y.1.1.1 y.1.1.2 y.1.2)).length) then
            (1, [])
          else (2, []))
      encBody encSolverState := by
    have hAnyEr : ComputableInPolyTime
        (fun y : ((PrefTable × ModeCode) × List ℕ) × List Bool => y.2.any fun b => b)
        encBody encBool := by fun_prop
    have hThenB : ComputableInPolyTime
        (fun y : ((PrefTable × ModeCode) × List ℕ) × List Bool =>
          if (List.range y.1.1.1.1).any fun b =>
              y.2.getD b false && decide (y.1.2.getD b 0 = 2) then
            (2, [])
          else
            (0, (List.range y.1.1.1.1).map fun b =>
              if y.2.getD b false then y.1.2.getD b 0 + 1 else y.1.2.getD b 0))
        encBody encSolverState := by fun_prop
    have hElseCond : ComputableInPolyTime
        (fun y : ((PrefTable × ModeCode) × List ℕ) × List Bool =>
          decide (maxMatchCard y.1.1.1.2.length y.1.1.1.1
              (fun a b => inReqAImpl y.1.1.1 y.1.1.2 y.1.2 a &&
                levelEdgeImpl y.1.1.1 y.1.1.2 y.1.2 a b) =
              ((List.range y.1.1.1.2.length).filter (inReqAImpl y.1.1.1 y.1.1.2 y.1.2)).length))
        encBody encBool :=
      ComputableInPolyTime.unary_eq'
        (hCardA_L.comp' (ComputableInPolyTime.fst encL (encList encBool)))
        (hReqACard_L.comp' (ComputableInPolyTime.fst encL (encList encBool)))
    have hElseB : ComputableInPolyTime
        (fun y : ((PrefTable × ModeCode) × List ℕ) × List Bool =>
          if decide (maxMatchCard y.1.1.1.2.length y.1.1.1.1
              (fun a b => inReqAImpl y.1.1.1 y.1.1.2 y.1.2 a &&
                levelEdgeImpl y.1.1.1 y.1.1.2 y.1.2 a b) =
              ((List.range y.1.1.1.2.length).filter (inReqAImpl y.1.1.1 y.1.1.2 y.1.2)).length) then
            (1, [])
          else (2, []))
        encBody encSolverState :=
      ComputableInPolyTime.ite' hElseCond
        (ComputableInPolyTime.const (1, [])) (ComputableInPolyTime.const (2, []))
    exact ComputableInPolyTime.ite' hAnyEr hThenB hElseB
  have hToL : ComputableInPolyTime
      (fun x : (PrefTable × ModeCode) × SolverStateCode => (x.1, x.2.2)) encS encL := by fun_prop
  have hBodyS := hBodyFromEr.comp' (hToL.prod (hErList_L.comp' hToL))
  have hInner := ComputableInPolyTime.ite' hModeOK (ComputableInPolyTime.const (2, [])) hBodyS
  exact ComputableInPolyTime.ite'
    (by fun_prop : ComputableInPolyTime
      (fun x : (PrefTable × ModeCode) × SolverStateCode => decide (x.2.1 ≠ 0)) encS encBool)
    (ComputableInPolyTime.snd (encPair encPrefTable encModeCode) encSolverState) hInner

private def BoundedState (nB : ℕ) (st : SolverStateCode) : Prop :=
  st.1 ≤ 2 ∧ st.2.length ≤ nB ∧ ∀ v ∈ st.2, v ≤ 2

private lemma boundedState_step (inp : PrefTable × ModeCode) {st : SolverStateCode}
    (h : BoundedState inp.1.1 st) : BoundedState inp.1.1 (solverStepImpl inp st) := by
  unfold solverStepImpl
  split_ifs with h1 h2 h3 h4 h5
  · exact h
  · exact ⟨by omega, Nat.zero_le _, fun _ hm => nomatch hm⟩
  · exact ⟨by omega, Nat.zero_le _, fun _ hm => nomatch hm⟩
  · refine ⟨Nat.zero_le _, by simp, fun v hv => ?_⟩
    simp only [List.mem_map, List.mem_range] at hv
    obtain ⟨b, hb, rfl⟩ := hv
    split_ifs with hbER
    · have hne2 : st.2.getD b 0 ≠ 2 := by
        intro heq
        have hmem : b ∈ List.range inp.1.1 := List.mem_range.mpr hb
        have htrue : ((List.range inp.1.1).any fun b =>
            (solverErList inp.1 inp.2 st.2).getD b false && decide (st.2.getD b 0 = 2)) = true :=
          List.any_eq_true.mpr ⟨b, hmem, by rw [hbER, heq]; decide⟩
        exact absurd htrue h4
      have hle2 : st.2.getD b 0 ≤ 2 := by
        rw [List.getD_eq_getElem?_getD]
        cases hopt : st.2[b]? with
        | none => simp
        | some x => exact h.2.2 x (List.mem_of_getElem? hopt)
      omega
    · rw [List.getD_eq_getElem?_getD]
      cases hopt : st.2[b]? with
      | none => simp
      | some x => exact h.2.2 x (List.mem_of_getElem? hopt)
  · exact ⟨by omega, Nat.zero_le _, fun _ hm => nomatch hm⟩
  · exact ⟨by omega, Nat.zero_le _, fun _ hm => nomatch hm⟩

private lemma boundedState_iterate (inp : PrefTable × ModeCode) (i : ℕ) :
    BoundedState inp.1.1 ((solverStepImpl inp)^[i] (0, List.replicate inp.1.1 0)) := by
  induction i with
  | zero =>
    exact ⟨Nat.zero_le _, by simp, fun v hv => by rw [List.eq_of_mem_replicate hv]; omega⟩
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact boundedState_step inp ih

private lemma length_encSolverState_of_bounded {nB : ℕ} {st : SolverStateCode}
    (h : BoundedState nB st) : (encSolverState st).length ≤ 5 * nB + 5 := by
  have h1 : (encUnary st.1).length ≤ 2 := by simpa [encUnary_apply] using h.1
  have h2 : (encList encUnary st.2).length ≤ 5 * nB := by
    calc (encList encUnary st.2).length
        ≤ st.2.length * (2 * 2 + 1) :=
          length_encList_le encUnary st.2 fun v hv => by simpa [encUnary_apply] using h.2.2 v hv
      _ ≤ nB * 5 := Nat.mul_le_mul_right 5 h.2.1
      _ = 5 * nB := Nat.mul_comm _ _
  have hp := length_encPair (enc₁ := encUnary) (enc₂ := encList encUnary) st
  dsimp only [encSolverState]
  omega

/-- `solverRunImpl` is polynomial-time computable. -/
theorem computableInPolyTime_solverRunImpl :
    ComputableInPolyTime (fun x : PrefTable × ModeCode => solverRunImpl x.1 x.2)
      (encPair encPrefTable encModeCode) encBool := by
  let encIn := encPair encPrefTable encModeCode
  have hcount : ComputableInPolyTime (fun x : PrefTable × ModeCode => 2 * x.1.1 + 1)
      encIn encUnary := by fun_prop
  have hinit : ComputableInPolyTime
      (fun x : PrefTable × ModeCode => ((0 : ℕ), List.replicate x.1.1 0))
      encIn encSolverState := by fun_prop
  have hiter : ComputableInPolyTime
      (fun x : PrefTable × ModeCode =>
        (solverStepImpl x)^[2 * x.1.1 + 1] (0, List.replicate x.1.1 0))
      encIn encSolverState := by
    refine ComputableInPolyTime.iterateWith ComputableInPolyTime.id' hcount hinit
      computableInPolyTime_solverStepImpl
      (bound := fun x => 5 * ((encIn x).length + 1) ^ 1)
      (PolyBounded.of_forall_le 5 1 fun _ => le_rfl) fun x i _ => ?_
    have hnb : x.1.1 ≤ (encIn x).length := by
      have h1 := length_le_encPair_left encPrefTable encModeCode x
      have h2 := length_le_encPair_left encUnary (encList (encList encUnary)) x.1
      rw [encUnary_apply, List.length_replicate] at h2
      exact h2.trans h1
    have hst := length_encSolverState_of_bounded (boundedState_iterate x i)
    simp only [pow_one]
    omega
  have hfst : ComputableInPolyTime
      (fun x : PrefTable × ModeCode =>
        ((solverStepImpl x)^[2 * x.1.1 + 1] (0, List.replicate x.1.1 0)).1) encIn encUnary :=
    (ComputableInPolyTime.fst encUnary (encList encUnary)).comp hiter
  have h := ComputableInPolyTime.unary_eq' hfst (ComputableInPolyTime.const 1)
  refine Eq.mpr (congrArg (fun f => ComputableInPolyTime f encIn encBool) ?_) h
  funext x
  unfold solverRunImpl
  rfl

/-- Decode a `ModeCode` into a `TwoSidedOneTieInstance.SolverMode` on `Fin nA × Fin nB`. -/
def decodeMode {nA nB : ℕ} (mc : ModeCode) :
    Option (TwoSidedOneTieInstance.SolverMode (Fin nA) (Fin nB)) :=
  if mc.1 = 0 then some .plain
  else if h1 : mc.1 = 1 ∧ mc.2.1 < nA then some (.forbidA ⟨mc.2.1, h1.2⟩)
  else if h2 : mc.1 = 2 ∧ mc.2.1 < nA ∧ mc.2.2 < nB then
    some (.forceEdge ⟨mc.2.1, h2.2.1⟩ ⟨mc.2.2, h2.2.2⟩)
  else none

/-- Decoding equation for `decodeMode` at `.plain`. -/
theorem decodeMode_plain {nA nB : ℕ} :
    decodeMode (nA := nA) (nB := nB) (0, 0, 0) = some .plain := by
  simp [decodeMode]

/-- Decoding equation for `decodeMode` at `.forbidA`. -/
theorem decodeMode_forbidA {nA nB a₀ : ℕ} (ha : a₀ < nA) :
    decodeMode (nA := nA) (nB := nB) (1, a₀, 0) = some (.forbidA ⟨a₀, ha⟩) := by
  simp [decodeMode, ha]

/-- Decoding equation for `decodeMode` at `.forceEdge`. -/
theorem decodeMode_forceEdge {nA nB a₀ b₀ : ℕ} (ha : a₀ < nA) (hb : b₀ < nB) :
    decodeMode (nA := nA) (nB := nB) (2, a₀, b₀) = some (.forceEdge ⟨a₀, ha⟩ ⟨b₀, hb⟩) := by
  simp [decodeMode, ha, hb]

private lemma filter_isHeadEq_iff (L : List ℕ) (pred : ℕ → Bool) (x : ℕ) :
    isHeadEq (L.filter pred) x = true ↔
      x ∈ L ∧ pred x = true ∧ ∀ y ∈ L, pred y = true → L.idxOf x ≤ L.idxOf y := by
  rw [isHeadEq_eq_true_iff]
  induction L with
  | nil => simp
  | cons z zs ih =>
    simp only [List.filter_cons]
    cases hcz : pred z with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, ih]
      constructor
      · rintro ⟨hx, hpx, hmin⟩
        refine ⟨List.mem_cons_of_mem z hx, hpx, fun y hy hpy => ?_⟩
        rcases List.mem_cons.mp hy with rfl | hyzs
        · exact Bool.noConfusion (hcz.symm.trans hpy)
        · have hzx : z ≠ x := fun h => Bool.noConfusion ((h ▸ hcz).symm.trans hpx)
          have hzy : z ≠ y := fun h => Bool.noConfusion ((h ▸ hcz).symm.trans hpy)
          simp only [List.idxOf_cons_ne _ hzx, List.idxOf_cons_ne _ hzy]
          exact Nat.succ_le_succ (hmin y hyzs hpy)
      · rintro ⟨hx, hpx, hmin⟩
        have hzx : z ≠ x := fun h => Bool.noConfusion ((h ▸ hcz).symm.trans hpx)
        have hxzs : x ∈ zs := (List.mem_cons.mp hx).resolve_left hzx.symm
        refine ⟨hxzs, hpx, fun y hyzs hpy => ?_⟩
        have hzy : z ≠ y := fun h => Bool.noConfusion ((h ▸ hcz).symm.trans hpy)
        have h := hmin y (List.mem_cons_of_mem z hyzs) hpy
        simp only [List.idxOf_cons_ne _ hzx, List.idxOf_cons_ne _ hzy] at h
        omega
    | true =>
      simp only [↓reduceIte, List.head?_cons, Option.some.injEq]
      constructor
      · rintro rfl
        exact ⟨List.mem_cons_self, hcz, fun _ _ _ => by simp⟩
      · rintro ⟨_, _, hmin⟩
        have hle := hmin z List.mem_cons_self hcz
        simp only [List.idxOf_cons_self, Nat.le_zero] at hle
        by_cases hzx : z = x
        · exact hzx
        · simp [List.idxOf_cons_ne _ hzx] at hle

private lemma solverStepImpl_bisim (p : PrefTable) (hp : validPrefTable p = true)
    (mc : ModeCode) (mode : TwoSidedOneTieInstance.SolverMode (Fin p.2.length) (Fin p.1))
    (hmode : decodeMode mc = some mode) :
    ∀ t,
      let st := (solverStepImpl (p, mc))^[t] (0, List.replicate p.1 0)
      let sp := ((toTwoSided p).solverStep mode)^[t] (.running fun _ => ⟨0, by omega⟩)
      (st.1 = 1 ↔ sp = .accepted) ∧
      (st.1 = 2 ↔ sp = .rejected) ∧
      (∀ ℓ, sp = .running ℓ →
        st.1 = 0 ∧ st.2.length = p.1 ∧ ∀ b : Fin p.1, st.2.getD b.val 0 = (ℓ b).val) := by
  classical
  set I := toTwoSided p
  have hmc_cases :
      (mc.1 = 0 ∧ mode = .plain) ∨
      (∃ (ha : mc.2.1 < p.2.length), mc.1 = 1 ∧ mode = .forbidA ⟨mc.2.1, ha⟩) ∨
      (∃ (ha : mc.2.1 < p.2.length) (hb : mc.2.2 < p.1),
        mc.1 = 2 ∧ mode = .forceEdge ⟨mc.2.1, ha⟩ ⟨mc.2.2, hb⟩) := by
    unfold decodeMode at hmode
    split_ifs at hmode with c0 c1 c2
    · exact Or.inl ⟨c0, (Option.some.inj hmode).symm⟩
    · exact Or.inr (Or.inl ⟨c1.2, c1.1, (Option.some.inj hmode).symm⟩)
    · exact Or.inr (Or.inr ⟨c2.2.1, c2.2.2, c2.1, (Option.some.inj hmode).symm⟩)
  intro t
  induction t with
  | zero =>
    refine ⟨by simp, by simp, fun ℓ h => ?_⟩
    injection h with hℓ
    refine ⟨rfl, List.length_replicate, fun b => ?_⟩
    dsimp only [Function.iterate_zero_apply]
    rw [← hℓ, List.getD_eq_getElem?_getD, List.getElem?_replicate]
    simp [b.isLt]
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    set st := (solverStepImpl (p, mc))^[k] (0, List.replicate p.1 0)
    set sp := (I.solverStep mode)^[k] (.running fun _ => ⟨0, by omega⟩)
    obtain ⟨ih1, ih2, ihR⟩ := ih
    cases hsp : sp with
    | accepted =>
      have hst1 : st.1 = 1 := ih1.mpr hsp
      have hne0 : st.1 ≠ 0 := by omega
      rw [TwoSidedOneTieInstance.solverStep_accepted]
      simp [solverStepImpl, hst1]
    | rejected =>
      have hst2 : st.1 = 2 := ih2.mpr hsp
      have hne0 : st.1 ≠ 0 := by omega
      rw [TwoSidedOneTieInstance.solverStep_rejected]
      simp [solverStepImpl, hst2]
    | running ℓ =>
      obtain ⟨hst0, hlen, hℓEq⟩ := ihR ℓ hsp
      have hPlainAgree : ∀ (a : Fin p.2.length) (b : Fin p.1),
          isPlainLevelEdgeImpl p st.2 a.val b.val = true ↔ I.isPlainLevelEdge ℓ a b := by
        intro a b
        have hvalidA : (∀ x ∈ p.2.getD a.val [], x < p.1) ∧ (p.2.getD a.val []).Nodup := by
          rw [List.getD_eq_getElem p.2 [] a.isLt]
          exact (validPrefTable_eq_true_iff p).mp hp _ (List.getElem_mem a.isLt)
        have hAdjIff : ∀ x : Fin p.1, I.adj (a, x) = true ↔ x.val ∈ p.2.getD a.val [] := by
          intro x; simp [I, toTwoSided_adj, List.any_eq_true]
        dsimp only [isPlainLevelEdgeImpl]
        rw [hℓEq b, Bool.and_eq_true]
        have hHead0 : isHeadEq (p.2.getD a.val []) b.val = true ↔
            b.val ∈ p.2.getD a.val [] ∧
              ∀ y ∈ p.2.getD a.val [], (p.2.getD a.val []).idxOf b.val ≤
                (p.2.getD a.val []).idxOf y := by
          simpa using filter_isHeadEq_iff (p.2.getD a.val []) (fun _ => true) b.val
        have hHead1 := filter_isHeadEq_iff (p.2.getD a.val [])
          (fun b' => decide (1 ≤ st.2.getD b' 0)) b.val
        have hHead2 := filter_isHeadEq_iff (p.2.getD a.val [])
          (fun b' => decide (st.2.getD b' 0 = 2)) b.val
        have hlt3 := (ℓ b).isLt
        rw [TwoSidedOneTieInstance.isPlainLevelEdge_iff]
        by_cases h0 : (ℓ b).val = 0
        · simp only [h0, decide_true, ↓reduceIte, Bool.and_eq_true, List.all_eq_true,
            decide_eq_true_eq, hHead0]
          constructor
          · rintro ⟨_, ⟨hAll, hbMem, hMin⟩⟩
            refine ⟨(hAdjIff b).mpr hbMem, fun _ => ⟨fun b' hb' => ?_, fun b' hb' => ?_⟩,
              fun hc => by omega, fun hc => by omega⟩
            · have hle := hAll b'.val ((hAdjIff b').mp hb')
              rwa [hℓEq b'] at hle
            · simpa [I, toTwoSided_rankA] using hMin b'.val ((hAdjIff b').mp hb')
          · rintro ⟨hAdj, h0spec, _, _⟩
            have hbMem := (hAdjIff b).mp hAdj
            refine ⟨by simpa [List.any_eq_true] using hbMem,
              ⟨fun y hy => ?_, hbMem, fun y hy => ?_⟩⟩
            · have hyLt := hvalidA.1 y hy
              have hle := (h0spec trivial).1 ⟨y, hyLt⟩ ((hAdjIff ⟨y, hyLt⟩).mpr hy)
              rwa [← hℓEq ⟨y, hyLt⟩] at hle
            · have hyLt := hvalidA.1 y hy
              simpa [I, toTwoSided_rankA] using
                (h0spec trivial).2 ⟨y, hyLt⟩ ((hAdjIff ⟨y, hyLt⟩).mpr hy)
        · by_cases h1 : (ℓ b).val = 1
          · simp only [h1, Nat.one_ne_zero, decide_false, decide_true, Bool.false_eq_true,
              ↓reduceIte, hHead1, decide_eq_true_eq]
            constructor
            · rintro ⟨_, hbMem, _, hMin⟩
              refine ⟨(hAdjIff b).mpr hbMem, fun hc => hc.elim, fun _ b' hb' hge1 => ?_,
                fun hc => by omega⟩
              have hge1' : 1 ≤ st.2.getD b'.val 0 := by rwa [hℓEq b']
              simpa [I, toTwoSided_rankA] using hMin b'.val ((hAdjIff b').mp hb') hge1'
            · rintro ⟨hAdj, _, h1spec, _⟩
              have hbMem := (hAdjIff b).mp hAdj
              refine ⟨by simpa [List.any_eq_true] using hbMem, hbMem, by rw [hℓEq b]; omega,
                fun y hy hy1 => ?_⟩
              have hyLt := hvalidA.1 y hy
              have hy1' : 1 ≤ (ℓ ⟨y, hyLt⟩).val := by rwa [← hℓEq ⟨y, hyLt⟩]
              simpa [I, toTwoSided_rankA] using
                h1spec trivial ⟨y, hyLt⟩ ((hAdjIff ⟨y, hyLt⟩).mpr hy) hy1'
          · have h2 : (ℓ b).val = 2 := by omega
            simp only [h2, show ¬(2 = 0) by omega, show ¬(2 = 1) by omega, decide_false,
              Bool.false_eq_true, ↓reduceIte, hHead2, decide_eq_true_eq]
            constructor
            · rintro ⟨_, hbMem, _, hMin⟩
              refine ⟨(hAdjIff b).mpr hbMem, fun hc => hc.elim, fun hc => hc.elim,
                fun _ b' hb' hv2 => ?_⟩
              have hv2' : st.2.getD b'.val 0 = 2 := by rwa [hℓEq b']
              simpa [I, toTwoSided_rankA] using hMin b'.val ((hAdjIff b').mp hb') hv2'
            · rintro ⟨hAdj, _, _, h2spec⟩
              have hbMem := (hAdjIff b).mp hAdj
              refine ⟨by simpa [List.any_eq_true] using hbMem, hbMem, by rw [hℓEq b]; omega,
                fun y hy hy2 => ?_⟩
              have hyLt := hvalidA.1 y hy
              have hy2' : (ℓ ⟨y, hyLt⟩).val = 2 := by rwa [← hℓEq ⟨y, hyLt⟩]
              simpa [I, toTwoSided_rankA] using
                h2spec trivial ⟨y, hyLt⟩ ((hAdjIff ⟨y, hyLt⟩).mpr hy) hy2'
      have hLvlAgree : ∀ (a : Fin p.2.length) (b : Fin p.1),
          levelEdgeImpl p mc st.2 a.val b.val = I.levelGraph mode ℓ (a, b) := by
        intro a b
        rw [Bool.eq_iff_iff]
        rcases hmc_cases with ⟨hc0, rfl⟩ | ⟨ha₀, hc1, rfl⟩ | ⟨ha₀, hb₀, hc2, rfl⟩
        · rw [TwoSidedOneTieInstance.levelGraph_plain_iff]
          simp [levelEdgeImpl, hc0, hPlainAgree a b]
        · rw [TwoSidedOneTieInstance.levelGraph_forbidA_iff]
          simp [levelEdgeImpl, hc1, hPlainAgree a b, Fin.ext_iff]
        · rw [TwoSidedOneTieInstance.levelGraph_forceEdge_iff]
          dsimp only
          simp only [levelEdgeImpl, hc2, show ¬(2 = 0) by omega, show ¬(2 = 1) by omega,
            decide_false, Bool.false_eq_true, ↓reduceIte, Bool.or_eq_true, Bool.and_eq_true,
            decide_eq_true_eq]
          rw [hPlainAgree ⟨mc.2.1, ha₀⟩ ⟨mc.2.2, hb₀⟩, hPlainAgree a b]
          simp only [ne_eq, Fin.ext_iff, and_assoc]
      have hOKAgree : modeOKImpl p mc st.2 = true ↔ I.modeOK mode ℓ := by
        rcases hmc_cases with ⟨hc0, rfl⟩ | ⟨ha₀, hc1, rfl⟩ | ⟨ha₀, hb₀, hc2, rfl⟩
        · rw [TwoSidedOneTieInstance.modeOK_plain]
          simp [modeOKImpl, hc0]
        · rw [TwoSidedOneTieInstance.modeOK_forbidA]
          have hvalidA : (∀ x ∈ p.2.getD mc.2.1 [], x < p.1) ∧ (p.2.getD mc.2.1 []).Nodup := by
            rw [List.getD_eq_getElem p.2 [] ha₀]
            exact (validPrefTable_eq_true_iff p).mp hp _ (List.getElem_mem ha₀)
          simp only [modeOKImpl, hc1, show ¬(1 = 0) by omega, decide_false, decide_true,
            Bool.false_eq_true, ↓reduceIte, List.all_eq_true, decide_eq_true_eq]
          constructor
          · intro h b hbAdj
            have hbMem : b.val ∈ p.2.getD mc.2.1 [] := by
              simpa [I, toTwoSided_adj, List.any_eq_true] using hbAdj
            have h0 := h b.val hbMem
            rwa [hℓEq b] at h0
          · intro h y hy
            have hyLt := hvalidA.1 y hy
            have h0 := h ⟨y, hyLt⟩ (by simpa [I, toTwoSided_adj, List.any_eq_true] using hy)
            rwa [← hℓEq ⟨y, hyLt⟩] at h0
        · rw [TwoSidedOneTieInstance.modeOK_forceEdge]
          simp [modeOKImpl, hc2, I, toTwoSided_adj]
      have hReqBAgree : ∀ b : Fin p.1,
          inReqBImpl mc st.2 b.val = true ↔ b ∈ TwoSidedOneTieInstance.reqB mode ℓ := by
        intro b
        rcases hmc_cases with ⟨hc0, rfl⟩ | ⟨ha₀, hc1, rfl⟩ | ⟨ha₀, hb₀, hc2, rfl⟩
        · rw [TwoSidedOneTieInstance.mem_reqB_plain]; simp only [inReqBImpl, hc0,
            show ¬(0 = 2) by omega, decide_false, Bool.false_and, Bool.or_false,
            decide_eq_true_eq, hℓEq b]
        · rw [TwoSidedOneTieInstance.mem_reqB_forbidA]; simp only [inReqBImpl, hc1,
            show ¬(1 = 2) by omega, decide_false, Bool.false_and, Bool.or_false,
            decide_eq_true_eq, hℓEq b]
        · rw [TwoSidedOneTieInstance.mem_reqB_forceEdge]; simp only [inReqBImpl, hc2,
            decide_true, Bool.true_and, Bool.or_eq_true, decide_eq_true_eq, hℓEq b, Fin.ext_iff]
      have hReqAAgree : ∀ a : Fin p.2.length,
          inReqAImpl p mc st.2 a.val = true ↔ a ∈ I.reqA mode ℓ := by
        intro a
        have hvalidA : (∀ x ∈ p.2.getD a.val [], x < p.1) ∧ (p.2.getD a.val []).Nodup := by
          rw [List.getD_eq_getElem p.2 [] a.isLt]
          exact (validPrefTable_eq_true_iff p).mp hp _ (List.getElem_mem a.isLt)
        have hHasPos : ((p.2.getD a.val []).any fun b => decide (1 ≤ st.2.getD b 0)) = true ↔
            ∃ b : Fin p.1, I.adj (a, b) = true ∧ 1 ≤ (ℓ b).val := by
          simp only [List.any_eq_true, decide_eq_true_eq]
          constructor
          · rintro ⟨y, hy, hy1⟩
            have hyLt := hvalidA.1 y hy
            exact ⟨⟨y, hyLt⟩, by simpa [I, toTwoSided_adj, List.any_eq_true] using hy,
              by rwa [← hℓEq ⟨y, hyLt⟩]⟩
          · rintro ⟨b, hbAdj, hb1⟩
            exact ⟨b.val, by simpa [I, toTwoSided_adj, List.any_eq_true] using hbAdj,
              by rwa [hℓEq b]⟩
        rcases hmc_cases with ⟨hc0, rfl⟩ | ⟨ha₀, hc1, rfl⟩ | ⟨ha₀, hb₀, hc2, rfl⟩
        · rw [TwoSidedOneTieInstance.mem_reqA_plain]
          simp only [inReqAImpl, hc0, decide_true, ↓reduceIte, hHasPos]
        · rw [TwoSidedOneTieInstance.mem_reqA_forbidA]
          simp only [inReqAImpl, hc1, show ¬(1 = 0) by omega, decide_false, decide_true,
            Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq, hHasPos,
            ne_eq, Fin.ext_iff]
        · rw [TwoSidedOneTieInstance.mem_reqA_forceEdge]
          simp only [inReqAImpl, hc2, show ¬(2 = 0) by omega, show ¬(2 = 1) by omega,
            decide_false, Bool.false_eq_true, ↓reduceIte, Bool.or_eq_true, decide_eq_true_eq,
            hHasPos, Fin.ext_iff]
      rw [TwoSidedOneTieInstance.solverStep_running]
      dsimp only
      unfold solverStepImpl
      simp only [hst0, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte]
      by_cases hok : I.modeOK mode ℓ
      · have hokB : modeOKImpl p mc st.2 = true := hOKAgree.mpr hok
        simp only [hok, hokB, not_true_eq_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        let GB := TwoSidedOneTieInstance.restrictRight (I.levelGraph mode ℓ)
          (TwoSidedOneTieInstance.reqB mode ℓ)
        obtain ⟨M₀, hM₀⟩ := TwoSidedOneTieInstance.exists_isMaxMatching GB
        have hBase : maxMatchCard p.2.length p.1
            (fun a b => inReqBImpl mc st.2 b && levelEdgeImpl p mc st.2 a b) = M₀.card := by
          rw [maxMatchCard_eq]
          refine maxMatchCard_spec GB _ ?_ M₀ hM₀
          intro a b
          dsimp only [GB]
          rw [TwoSidedOneTieInstance.restrictRight_apply, hLvlAgree a b]
          congr 1; rw [Bool.eq_iff_iff, decide_eq_true_eq]; exact hReqBAgree b
        let erList : List Bool := solverErList p mc st.2
        let ER := (TwoSidedOneTieInstance.reqB mode ℓ).filter fun b =>
          TwoSidedOneTieInstance.dmEvenRProp GB b
        have hERAgree : ∀ b : Fin p.1, erList.getD b.val false = true ↔ b ∈ ER := by
          intro b
          have hget : erList.getD b.val false =
              (inReqBImpl mc st.2 b.val &&
                decide (maxMatchCard p.2.length p.1
                  (fun a b' =>
                    decide (b' ≠ b.val) && inReqBImpl mc st.2 b' && levelEdgeImpl p mc st.2 a b') =
                  M₀.card)) := by
            rw [← hBase]
            dsimp only [erList, solverErList]
            rw [List.getD_eq_getElem _ _ (by simp [b.isLt]), List.getElem_map, List.getElem_range]
          rw [hget, Bool.and_eq_true, decide_eq_true_eq, hReqBAgree b]
          obtain ⟨Mdel, hMdel⟩ := TwoSidedOneTieInstance.exists_isMaxMatching
            (TwoSidedOneTieInstance.deleteRight GB b)
          have hDelCard : maxMatchCard p.2.length p.1
              (fun a b' =>
                decide (b' ≠ b.val) && inReqBImpl mc st.2 b' && levelEdgeImpl p mc st.2 a b') =
              Mdel.card := by
            rw [maxMatchCard_eq]
            refine maxMatchCard_spec (TwoSidedOneTieInstance.deleteRight GB b) _ ?_ Mdel hMdel
            intro a b'
            rw [TwoSidedOneTieInstance.deleteRight_apply]
            dsimp only [GB]
            rw [TwoSidedOneTieInstance.restrictRight_apply, hLvlAgree a b', Bool.and_assoc,
              Bool.eq_iff_iff]
            simp only [Bool.and_eq_true, decide_eq_true_eq, ne_eq, Fin.ext_iff, hReqBAgree b']
          rw [hDelCard, ← TwoSidedOneTieInstance.dmEvenRProp_iff_maxCard_delete_eq GB b hM₀ hMdel]
          simp [ER]
        have hERAny : (erList.any fun b => b) = true ↔ ER.Nonempty := by
          simp only [List.any_eq_true]
          constructor
          · rintro ⟨x, hx, rfl⟩
            obtain ⟨i, hi, heq⟩ := List.mem_map.mp hx
            have hiLt : i < p.1 := List.mem_range.mp hi
            refine ⟨⟨i, hiLt⟩, (hERAgree ⟨i, hiLt⟩).mp ?_⟩
            dsimp only [erList, solverErList]
            rw [List.getD_eq_getElem _ _ (by simp [hiLt]), List.getElem_map, List.getElem_range]
            exact heq
          · rintro ⟨b, hb⟩
            have h1 := (hERAgree b).mpr hb
            have hlt : b.val < erList.length := by simp [erList, solverErList, b.isLt]
            refine ⟨erList[b.val]'hlt, List.getElem_mem hlt, ?_⟩
            rwa [← List.getD_eq_getElem erList false hlt]
        by_cases hER : ER.Nonempty
        · have hERB : (erList.any fun b => b) = true := hERAny.mpr hER
          dsimp only [erList] at hERB
          have hER' : ((TwoSidedOneTieInstance.reqB mode ℓ).filter fun b =>
              TwoSidedOneTieInstance.dmEvenRProp
                (TwoSidedOneTieInstance.restrictRight (I.levelGraph mode ℓ)
                  (TwoSidedOneTieInstance.reqB mode ℓ)) b).Nonempty := hER
          simp only [hER', hERB, ↓reduceIte]
          have hTwoAgree :
              ((List.range p.1).any fun b => erList.getD b false && decide (st.2.getD b 0 = 2)) =
                true ↔ ∃ b ∈ ER, (ℓ b).val = 2 := by
            simp only [List.any_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq]
            constructor
            · rintro ⟨b, hb, h1, h2⟩
              exact ⟨⟨b, hb⟩, (hERAgree ⟨b, hb⟩).mp h1, (hℓEq ⟨b, hb⟩).symm.trans h2⟩
            · rintro ⟨b, hb, h2⟩
              exact ⟨b.val, b.isLt, (hERAgree b).mpr hb, (hℓEq b).trans h2⟩
          by_cases hTwo : ∃ b ∈ ER, (ℓ b).val = 2
          · have hTwoB := hTwoAgree.mpr hTwo
            dsimp only [erList] at hTwoB
            have hTwo' : ∃ b ∈ (TwoSidedOneTieInstance.reqB mode ℓ).filter (fun b =>
                TwoSidedOneTieInstance.dmEvenRProp
                  (TwoSidedOneTieInstance.restrictRight (I.levelGraph mode ℓ)
                    (TwoSidedOneTieInstance.reqB mode ℓ)) b), (ℓ b).val = 2 := hTwo
            simp only [hTwo', hTwoB, ↓reduceIte]
            simp
          · have hTwoB : ((List.range p.1).any fun b =>
                erList.getD b false && decide (st.2.getD b 0 = 2)) = false := by
              cases h : ((List.range p.1).any fun b =>
                  erList.getD b false && decide (st.2.getD b 0 = 2))
              · rfl
              · exact absurd (hTwoAgree.mp h) hTwo
            dsimp only [erList] at hTwoB
            have hTwo' : ¬ ∃ b ∈ (TwoSidedOneTieInstance.reqB mode ℓ).filter (fun b =>
                TwoSidedOneTieInstance.dmEvenRProp
                  (TwoSidedOneTieInstance.restrictRight (I.levelGraph mode ℓ)
                    (TwoSidedOneTieInstance.reqB mode ℓ)) b), (ℓ b).val = 2 := hTwo
            simp only [hTwo', hTwoB, Bool.false_eq_true, ↓reduceIte]
            refine ⟨by simp, by simp, fun ℓ' hEq => ?_⟩
            injection hEq with hℓ'
            refine ⟨trivial, by simp, fun b => ?_⟩
            rw [← hℓ', TwoSidedOneTieInstance.raiseLevels_apply,
              List.getD_eq_getElem _ _ (by simp [b.isLt]), List.getElem_map, List.getElem_range]
            by_cases hbER : b ∈ ER
            · have hbERB := (hERAgree b).mpr hbER
              dsimp only [erList] at hbERB
              have hbER' : b ∈ (TwoSidedOneTieInstance.reqB mode ℓ).filter (fun b =>
                  TwoSidedOneTieInstance.dmEvenRProp
                    (TwoSidedOneTieInstance.restrictRight (I.levelGraph mode ℓ)
                      (TwoSidedOneTieInstance.reqB mode ℓ)) b) := hbER
              have hne2 : (ℓ b).val ≠ 2 := fun h => hTwo ⟨b, hbER, h⟩
              have hlt2 : (ℓ b).val < 2 := by have := (ℓ b).isLt; omega
              rw [hbERB, hℓEq b]
              simp [hbER', hlt2]
            · have hbERB : erList.getD b.val false = false := by
                cases h : erList.getD b.val false
                · rfl
                · exact absurd ((hERAgree b).mp h) hbER
              dsimp only [erList] at hbERB
              have hbER' : b ∉ (TwoSidedOneTieInstance.reqB mode ℓ).filter (fun b =>
                  TwoSidedOneTieInstance.dmEvenRProp
                    (TwoSidedOneTieInstance.restrictRight (I.levelGraph mode ℓ)
                      (TwoSidedOneTieInstance.reqB mode ℓ)) b) := hbER
              rw [hbERB, hℓEq b]
              simp [hbER']
        · have hERB : (erList.any fun b => b) = false := by
            cases h : erList.any fun b => b
            · rfl
            · exact absurd (hERAny.mp h) hER
          dsimp only [erList] at hERB
          have hER' : ¬ ((TwoSidedOneTieInstance.reqB mode ℓ).filter fun b =>
              TwoSidedOneTieInstance.dmEvenRProp
                (TwoSidedOneTieInstance.restrictRight (I.levelGraph mode ℓ)
                  (TwoSidedOneTieInstance.reqB mode ℓ)) b).Nonempty := hER
          simp only [hER', hERB, Bool.false_eq_true, ↓reduceIte]
          let GA := TwoSidedOneTieInstance.restrictLeft (I.levelGraph mode ℓ) (I.reqA mode ℓ)
          obtain ⟨MA, hMA⟩ := TwoSidedOneTieInstance.exists_isMaxMatching GA
          have hCardA : maxMatchCard p.2.length p.1
              (fun a b => inReqAImpl p mc st.2 a && levelEdgeImpl p mc st.2 a b) = MA.card := by
            rw [maxMatchCard_eq]
            refine maxMatchCard_spec GA _ ?_ MA hMA
            intro a b
            dsimp only [GA]
            rw [TwoSidedOneTieInstance.restrictLeft_apply, hLvlAgree a b]
            congr 1; rw [Bool.eq_iff_iff, decide_eq_true_eq]; exact hReqAAgree a
          have hReqACard : ((List.range p.2.length).filter (inReqAImpl p mc st.2)).length =
              (I.reqA mode ℓ).card := by
            let L := (List.range p.2.length).filter (inReqAImpl p mc st.2)
            have hnd : L.Nodup := List.nodup_range.filter _
            rw [← List.toFinset_card_of_nodup hnd]
            have heq : L.toFinset = (I.reqA mode ℓ).image Fin.val := by
              ext a
              simp only [L, List.mem_toFinset, List.mem_filter, List.mem_range, Finset.mem_image]
              exact ⟨fun ⟨ha, h⟩ => ⟨⟨a, ha⟩, (hReqAAgree ⟨a, ha⟩).mp h, rfl⟩,
                fun ⟨a', ha', heq⟩ => heq ▸ ⟨a'.isLt, (hReqAAgree a').mpr ha'⟩⟩
            rw [heq, Finset.card_image_of_injective _ Fin.val_injective]
          have hSatA_eq :
              decide (maxMatchCard p.2.length p.1
                (fun a b => inReqAImpl p mc st.2 a && levelEdgeImpl p mc st.2 a b) =
                ((List.range p.2.length).filter (inReqAImpl p mc st.2)).length) = true ↔
                TwoSidedOneTieInstance.HasSatLeft (I.levelGraph mode ℓ) (I.reqA mode ℓ) := by
            rw [decide_eq_true_eq, hCardA, hReqACard,
              ← TwoSidedOneTieInstance.hasSatLeft_iff_maxCard_restrict_eq _ _ hMA]
          by_cases hSat : TwoSidedOneTieInstance.HasSatLeft (I.levelGraph mode ℓ) (I.reqA mode ℓ)
          · have hSatB := hSatA_eq.mpr hSat
            simp [hSat, hSatB]
          · have hSatB : decide (maxMatchCard p.2.length p.1
                (fun a b => inReqAImpl p mc st.2 a && levelEdgeImpl p mc st.2 a b) =
                ((List.range p.2.length).filter (inReqAImpl p mc st.2)).length) = false := by
              cases h : decide (maxMatchCard p.2.length p.1 _ = _)
              · rfl
              · exact absurd (hSatA_eq.mp h) hSat
            simp [hSat, hSatB]
      · have hokB : modeOKImpl p mc st.2 = false := by
          cases h : modeOKImpl p mc st.2
          · rfl
          · exact absurd (hOKAgree.mp h) hok
        simp [hok, hokB]

/-- Exact correctness of `solverRunImpl` across all three `SolverMode`s. -/
theorem solverRunImpl_eq_true_iff (p : PrefTable) (hp : validPrefTable p = true)
    (mc : ModeCode) (mode : TwoSidedOneTieInstance.SolverMode (Fin p.2.length) (Fin p.1))
    (hmode : decodeMode mc = some mode) :
    solverRunImpl p mc = true ↔ (toTwoSided p).HasPopularInMode mode := by
  have hbisim := solverStepImpl_bisim p hp mc mode hmode (2 * p.1 + 1)
  rw [solverRunImpl, decide_eq_true_eq, hbisim.1,
    ← TwoSidedOneTieInstance.solverRun_eq_accepted_iff (toTwoSided p) mode,
    TwoSidedOneTieInstance.solverRun_eq_iterate,
    show Fintype.card (Fin p.1) = p.1 from Fintype.card_fin p.1]

/-- Language of valid `\TwoSd` preference tables admitting a popular matching. -/
def TwoSidedPopularLanguage : Set PrefTable :=
  { p | validPrefTable p = true ∧ ∃ M, (toTwoSided p).IsPopular M }

/-- **Polynomial-time decidability of popular matchings in `\TwoSd`**:
unconditional proof in `Cslib.Complexity.P encPrefTable` via our monotone DM solver. -/
theorem twoSided_popular_mem_P : TwoSidedPopularLanguage ∈ P encPrefTable := by
  refine ⟨fun p => validPrefTable p && solverRunImpl p (0, 0, 0), ?_, fun p => ?_⟩
  · have hs : ComputableInPolyTime (fun p : PrefTable => solverRunImpl p (0, 0, 0))
        encPrefTable encBool :=
      computableInPolyTime_solverRunImpl.comp
        (ComputableInPolyTime.id'.prod (ComputableInPolyTime.const (0, 0, 0)))
    exact ComputableInPolyTime.bool_and.comp (computableInPolyTime_validPrefTable.prod hs)
  · rw [TwoSidedPopularLanguage, Set.mem_ofPred_eq, Bool.and_eq_true]
    constructor
    · rintro ⟨hp, M, hpop⟩
      exact ⟨hp, (solverRunImpl_eq_true_iff p hp (0, 0, 0) .plain decodeMode_plain).mpr
        (TwoSidedOneTieInstance.hasPopularInMode_iff.mpr ⟨M, hpop, trivial⟩)⟩
    · rintro ⟨hp, hrun⟩
      obtain ⟨M, hpop, _⟩ := TwoSidedOneTieInstance.hasPopularInMode_iff.mp
        ((solverRunImpl_eq_true_iff p hp (0, 0, 0) .plain decodeMode_plain).mp hrun)
      exact ⟨hp, M, hpop⟩

/-! ### 2. Shared Equiv-Transport & Hybrid-Row Lemmas -/

/-- Popularity in `\TwoSd` is invariant under graph/preference-preserving equivalences. -/
theorem isPopular_map_equiv {A₁ B₁ A₂ B₂ : Type*} [Fintype A₁] [Fintype B₁]
    [Fintype A₂] [Fintype B₂] [DecidableEq A₂] [DecidableEq B₂]
    (eA : A₁ ≃ A₂) (eB : B₁ ≃ B₂)
    {I₁ : TwoSidedOneTieInstance A₁ B₁} {I₂ : TwoSidedOneTieInstance A₂ B₂}
    (hadj : ∀ a b, I₂.adj (eA a, eB b) = I₁.adj (a, b))
    (hrank : ∀ a b, I₂.rankA (eA a) (eB b) = I₁.rankA a b)
    {M₁ : Finset (A₁ × B₁)} (hpop₁ : I₁.IsPopular M₁) :
    I₂.IsPopular (M₁.image fun e => (eA e.1, eB e.2)) := by
  classical
  obtain ⟨hM₁, hmar₁⟩ := I₁.isPopular_iff.mp hpop₁
  let M₂ : Finset (A₂ × B₂) := M₁.image fun e => (eA e.1, eB e.2)
  have hM₂ : IsMatching I₂.adj M₂ := by
    refine ⟨fun e he => ?_, fun u v₁ v₂ h1 h2 => ?_, fun u₁ u₂ v h1 h2 => ?_⟩
    · obtain ⟨⟨a, b⟩, hab, rfl⟩ := Finset.mem_image.mp he
      rw [hadj]; exact hM₁.1 (a, b) hab
    · obtain ⟨⟨a₁, b₁⟩, hm1, he1⟩ := Finset.mem_image.mp h1
      obtain ⟨⟨a₂, b₂⟩, hm2, he2⟩ := Finset.mem_image.mp h2
      have haEq : a₁ = a₂ := eA.injective ((Prod.mk.inj he1).1.trans (Prod.mk.inj he2).1.symm)
      rw [← (Prod.mk.inj he1).2, ← (Prod.mk.inj he2).2, hM₁.2.1 a₂ b₁ b₂ (haEq ▸ hm1) hm2]
    · obtain ⟨⟨a₁, b₁⟩, hm1, he1⟩ := Finset.mem_image.mp h1
      obtain ⟨⟨a₂, b₂⟩, hm2, he2⟩ := Finset.mem_image.mp h2
      have hbEq : b₁ = b₂ := eB.injective ((Prod.mk.inj he1).2.trans (Prod.mk.inj he2).2.symm)
      rw [← (Prod.mk.inj he1).1, ← (Prod.mk.inj he2).1, hM₁.2.2 a₁ a₂ b₂ (hbEq ▸ hm1) hm2]
  rw [I₂.isPopular_iff]
  refine ⟨hM₂, fun N₂ hN₂ => ?_⟩
  let N₁ : Finset (A₁ × B₁) := N₂.image fun e => (eA.symm e.1, eB.symm e.2)
  have hN₁ : IsMatching I₁.adj N₁ := by
    refine ⟨fun e he => ?_, fun u v₁ v₂ h1 h2 => ?_, fun u₁ u₂ v h1 h2 => ?_⟩
    · obtain ⟨⟨a, b⟩, hab, rfl⟩ := Finset.mem_image.mp he
      rw [← hadj]; simpa using hN₂.1 (a, b) hab
    · obtain ⟨⟨a₁, b₁⟩, hm1, he1⟩ := Finset.mem_image.mp h1
      obtain ⟨⟨a₂, b₂⟩, hm2, he2⟩ := Finset.mem_image.mp h2
      have haEq : a₁ = a₂ := eA.symm.injective ((Prod.mk.inj he1).1.trans (Prod.mk.inj he2).1.symm)
      rw [← (Prod.mk.inj he1).2, ← (Prod.mk.inj he2).2, hN₂.2.1 a₂ b₁ b₂ (haEq ▸ hm1) hm2]
    · obtain ⟨⟨a₁, b₁⟩, hm1, he1⟩ := Finset.mem_image.mp h1
      obtain ⟨⟨a₂, b₂⟩, hm2, he2⟩ := Finset.mem_image.mp h2
      have hbEq : b₁ = b₂ := eB.symm.injective ((Prod.mk.inj he1).2.trans (Prod.mk.inj he2).2.symm)
      rw [← (Prod.mk.inj he1).1, ← (Prod.mk.inj he2).1, hN₂.2.2 a₁ a₂ b₂ (hbEq ▸ hm1) hm2]
  have hge := hmar₁ N₁ hN₁
  have hEqMargin : I₂.popMargin M₂ N₂ = I₁.popMargin M₁ N₁ := by
    rw [I₂.popMargin_eq_sum, I₁.popMargin_eq_sum]
    congr 1
    · rw [← Equiv.sum_comp eA]
      refine Finset.sum_congr rfl fun a _ => ?_
      have hpM : partnerA M₂ (eA a) = (partnerA M₁ a).map eB := by
        cases h1 : partnerA M₁ a with
        | none =>
          rw [Option.map_none, partnerA_eq_none_iff]
          intro b hb
          obtain ⟨⟨a', b'⟩, hm, heq⟩ := Finset.mem_image.mp hb
          exact partnerA_eq_none_iff.mp h1 b' (eA.injective (Prod.mk.inj heq).1 ▸ hm)
        | some b =>
          rw [Option.map_some]
          exact (partnerA_eq_some_iff hM₂).mpr
            (Finset.mem_image.mpr ⟨(a, b), (partnerA_eq_some_iff hM₁).mp h1, rfl⟩)
      have hpN : partnerA N₂ (eA a) = (partnerA N₁ a).map eB := by
        cases h1 : partnerA N₁ a with
        | none =>
          rw [Option.map_none, partnerA_eq_none_iff]
          intro b hb
          exact partnerA_eq_none_iff.mp h1 (eB.symm b)
            (Finset.mem_image.mpr ⟨(eA a, b), hb, by simp⟩)
        | some b =>
          rw [Option.map_some]
          obtain ⟨⟨a', b'⟩, hm, heq⟩ := Finset.mem_image.mp ((partnerA_eq_some_iff hN₁).mp h1)
          have haEq : a' = eA a := (Equiv.symm_apply_eq eA).mp (Prod.mk.inj heq).1
          have hbEq : b' = eB b := (Equiv.symm_apply_eq eB).mp (Prod.mk.inj heq).2
          exact (partnerA_eq_some_iff hN₂).mpr (haEq ▸ hbEq ▸ hm)
      cases h1 : partnerA M₁ a with
      | none =>
        cases h2 : partnerA N₁ a with
        | none =>
          rw [I₂.voteA_none_none (by simp [hpM, h1]) (by simp [hpN, h2]),
            I₁.voteA_none_none h1 h2]
        | some b =>
          rw [I₂.voteA_none_some (b₂ := eB b) (by simp [hpM, h1]) (by simp [hpN, h2]),
            I₁.voteA_none_some h1 h2]
      | some b₁ =>
        cases h2 : partnerA N₁ a with
        | none =>
          rw [I₂.voteA_some_none (b₁ := eB b₁) (by simp [hpM, h1]) (by simp [hpN, h2]),
            I₁.voteA_some_none h1 h2]
        | some b₂ =>
          rw [I₂.voteA_some_some (b₁ := eB b₁) (b₂ := eB b₂)
              (by simp [hpM, h1]) (by simp [hpN, h2]),
            I₁.voteA_some_some h1 h2, hrank, hrank]
    · rw [← Equiv.sum_comp eB]
      refine Finset.sum_congr rfl fun b _ => ?_
      have hpM : partnerB M₂ (eB b) = (partnerB M₁ b).map eA := by
        cases h1 : partnerB M₁ b with
        | none =>
          rw [Option.map_none, partnerB_eq_none_iff]
          intro a ha
          obtain ⟨⟨a', b'⟩, hm, heq⟩ := Finset.mem_image.mp ha
          exact partnerB_eq_none_iff.mp h1 a' (eB.injective (Prod.mk.inj heq).2 ▸ hm)
        | some a =>
          rw [Option.map_some]
          exact (partnerB_eq_some_iff hM₂).mpr
            (Finset.mem_image.mpr ⟨(a, b), (partnerB_eq_some_iff hM₁).mp h1, rfl⟩)
      have hpN : partnerB N₂ (eB b) = (partnerB N₁ b).map eA := by
        cases h1 : partnerB N₁ b with
        | none =>
          rw [Option.map_none, partnerB_eq_none_iff]
          intro a ha
          exact partnerB_eq_none_iff.mp h1 (eA.symm a)
            (Finset.mem_image.mpr ⟨(a, eB b), ha, by simp⟩)
        | some a =>
          rw [Option.map_some]
          obtain ⟨⟨a', b'⟩, hm, heq⟩ := Finset.mem_image.mp ((partnerB_eq_some_iff hN₁).mp h1)
          have haEq : a' = eA a := (Equiv.symm_apply_eq eA).mp (Prod.mk.inj heq).1
          have hbEq : b' = eB b := (Equiv.symm_apply_eq eB).mp (Prod.mk.inj heq).2
          exact (partnerB_eq_some_iff hN₂).mpr (haEq ▸ hbEq ▸ hm)
      cases h1 : partnerB M₁ b with
      | none =>
        cases h2 : partnerB N₁ b with
        | none =>
          rw [TwoSidedOneTieInstance.voteB_none_none (by simp [hpM, h1]) (by simp [hpN, h2]),
            TwoSidedOneTieInstance.voteB_none_none h1 h2]
        | some a =>
          rw [TwoSidedOneTieInstance.voteB_none_some (a₂ := eA a)
              (by simp [hpM, h1]) (by simp [hpN, h2]),
            TwoSidedOneTieInstance.voteB_none_some h1 h2]
      | some a₁ =>
        cases h2 : partnerB N₁ b with
        | none =>
          rw [TwoSidedOneTieInstance.voteB_some_none (a₁ := eA a₁)
              (by simp [hpM, h1]) (by simp [hpN, h2]),
            TwoSidedOneTieInstance.voteB_some_none h1 h2]
        | some a₂ =>
          rw [TwoSidedOneTieInstance.voteB_some_some (a₁ := eA a₁) (a₂ := eA a₂)
              (by simp [hpM, h1]) (by simp [hpN, h2]),
            TwoSidedOneTieInstance.voteB_some_some h1 h2]
  change 0 ≤ I₂.popMargin M₂ N₂
  rw [hEqMargin]
  exact hge

/-- Specification of partitioning a nodup list `L` around pivot `b₀` by predicate `pred`. -/
theorem hybridRow_spec (L : List ℕ) (pred : ℕ → Bool) (b₀ : ℕ)
    (hnd : L.Nodup) (hb₀ : b₀ ∈ L) (hpred0 : pred b₀ = false) :
    let above := L.filter pred
    let below := L.filter fun b => decide (b ≠ b₀) && !(pred b)
    let R := above ++ [b₀] ++ below
    R.Nodup ∧ (∀ x, x ∈ R ↔ x ∈ L) ∧
      (∀ x ∈ L, R.idxOf x < R.idxOf b₀ ↔ pred x = true) := by
  intro above below R
  have hndA : above.Nodup := hnd.filter _
  have hndB : below.Nodup := hnd.filter _
  have hb₀NotA : b₀ ∉ above := by simp [above, hpred0]
  have hb₀NotB : b₀ ∉ below := by simp [below]
  have hdisjAB : ∀ x, x ∈ above → x ∉ below := by
    intro x hxA hxB
    have h1 := (List.mem_filter.mp hxA).2
    have h2 := (List.mem_filter.mp hxB).2
    simp [h1] at h2
  have hndR : R.Nodup := by
    rw [show R = above ++ (b₀ :: below) by simp [R], List.nodup_append]
    refine ⟨hndA, List.nodup_cons.mpr ⟨hb₀NotB, hndB⟩, fun x hxA y hyB hxy => ?_⟩
    subst hxy
    rcases List.mem_cons.mp hyB with rfl | hxB'
    · exact hb₀NotA hxA
    · exact hdisjAB x hxA hxB'
  have hmemR : ∀ x, x ∈ R ↔ x ∈ L := by
    intro x
    simp only [R, List.mem_append, List.mem_singleton, above, below, List.mem_filter,
      Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true']
    constructor
    · rintro ((⟨hx, _⟩ | rfl) | ⟨hx, _, _⟩)
      · exact hx
      · exact hb₀
      · exact hx
    · intro hx
      by_cases hxb : x = b₀
      · exact Or.inl (Or.inr hxb)
      · cases pred x
        · exact Or.inr ⟨hx, hxb, rfl⟩
        · exact Or.inl (Or.inl ⟨hx, rfl⟩)
  have hidx0 : R.idxOf b₀ = above.length := by
    have hR : R = above ++ (b₀ :: below) := by simp [R]
    rw [hR, List.idxOf_append_of_notMem hb₀NotA, List.idxOf_cons_self, add_zero]
  refine ⟨hndR, hmemR, fun x hx => ?_⟩
  rw [hidx0]
  have hR : R = above ++ (b₀ :: below) := by simp [R]
  rw [hR]
  cases hpx : pred x with
  | true =>
    have hxA : x ∈ above := List.mem_filter.mpr ⟨hx, hpx⟩
    rw [List.idxOf_append_of_mem hxA]
    exact ⟨fun _ => rfl, fun _ => List.idxOf_lt_length_of_mem hxA⟩
  | false =>
    have hxNotA : x ∉ above := by simp [above, hpx]
    rw [List.idxOf_append_of_notMem hxNotA]
    simp

end Papers.arxiv_2510_25209
