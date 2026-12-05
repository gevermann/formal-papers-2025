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

public import CslibFrontier.Computability.Circuit.Encoding.EvaluationTime
public import Papers.arxiv_2503_17114.CircuitSupportPolyTime
public import Papers.arxiv_2503_17114.Defs
public import Papers.arxiv_2503_17114.SignedCyclesBFS
public import Papers.arxiv_2503_17114.SignedCyclesCore
import CslibFrontier.Computability.Circuit.Encoding.Evaluation
import Mathlib.Data.List.GetD
import Mathlib.Data.List.Nodup
import Mathlib.Tactic.Linarith

/-!
# Core Algorithm and Soundness Proof for `NC⁰₂` Range Avoidance

This module defines the deterministic forcing-and-cycle range-avoidance algorithm `solveNC02Avoid`
for `NC⁰₂` Boolean circuits with `m > n` (`Proposition \ref{prop:nc02-alternate-proof}`) and proves
its unconditional correctness under standard Lean axioms (`solveNC02Avoid_avoids`). Polynomial-time
computability and the headline `SolvesAvoidOn` theorem live in `NC02Avoid.lean`.

## Main definitions

* `Papers.arxiv_2503_17114.TT2`, `Gate2`, `NC2State`: explicit `2`-variable truth tables,
  extracted `2`-local gates, and elimination state.
* `Papers.arxiv_2503_17114.nc2Step`, `nc2FinishAssign`, `solveNC02Avoid`: forcing/constant
  elimination loop and parallel-edge / cycle avoidance finisher.

## Main results

* `Papers.arxiv_2503_17114.solveNC02Avoid_avoids`: `AvoidsRange` soundness on every `NC⁰₂`
  Boolean circuit with `m > n`.
-/

public section

namespace Papers.arxiv_2503_17114

open Cslib Cslib.Circuits Turing.MultiTapeTM ComputableInPolyTime

/-! ### 1. Two-Variable Truth Tables and Gate Extraction -/

/-- Truth table of a `2`-variable Boolean function `((f 0 0, f 0 1), (f 1 0, f 1 1))`. -/
abbrev TT2 := (Bool × Bool) × (Bool × Bool)

/-- Extracted `2`-local output gate `(outIdx, (u, v), tt)`. -/
abbrev Gate2 := (ℕ × (ℕ × ℕ)) × TT2

/-- Evaluate a `2`-variable truth table on `(a, b)`. -/
@[expose]
def evalTT2 (tt : TT2) (a b : Bool) : Bool :=
  if a then (if b then tt.2.2 else tt.2.1) else (if b then tt.1.2 else tt.1.1)

/-- Extract the `2`-variable truth table and support pair of output `j` from a Boolean circuit
code and its support list `supps`. -/
@[expose]
def extractGate2 (n : ℕ) (code : List (Boolean.signature.Op × List ℕ) × List ℕ)
    (supps : List (List ℕ)) (j : ℕ) : Gate2 :=
  let s := supps.getD j []
  let u := s.getD 0 0
  let v := s.getD 1 0
  let ev (a b : Bool) : Bool :=
    (evalOutputs Boolean.interpretation false code (boolListOfAssign n [(u, a), (v, b)])).getD j
      false
  ((j, (u, v)), ((ev false false, ev false true), (ev true false, ev true true)))

/-- Extract all `m` output `Gate2` descriptors from a multi-output Boolean circuit. -/
@[expose]
def extractAllGate2 (c : MultiBooleanCircuit) : List Gate2 :=
  let supps := outputSupportsCode c.1 c.2.2.code
  (List.range c.2.1).map (extractGate2 c.1 c.2.2.code supps)

private theorem evalTT2_extractGate2 (c : MultiBooleanCircuit) (hn : 0 < c.1)
    (hnc : IsNC0 2 c.2.2) (j : Fin c.2.1) :
    let g := extractGate2 c.1 c.2.2.code (outputSupportsCode c.1 c.2.2.code) j.val
    g.1.1 = j.val ∧
      ∃ (hu : g.1.2.1 < c.1) (hv : g.1.2.2 < c.1),
        ∀ x : Fin c.1 → Bool,
          c.2.2.eval Boolean.interpretation x j =
            evalTT2 g.2 (x ⟨g.1.2.1, hu⟩) (x ⟨g.1.2.2, hv⟩) := by
  obtain ⟨_, hnd, hmem, hlen⟩ := outputSupportsCode_spec c.2.2
  set supps := outputSupportsCode c.1 c.2.2.code
  set s := supps.getD j.val []
  have hs_nd : s.Nodup := hnd j
  have hs_le : s.length ≤ 2 := by rw [hlen j]; exact hnc j
  have hs_lt : ∀ w ∈ s, w < c.1 := fun w hw => ((hmem j w).mp hw).1
  set u := s.getD 0 0
  set v := s.getD 1 0
  have hget_lt : ∀ idx, s.getD idx 0 < c.1 := fun idx => by
    by_cases h : idx < s.length
    · rw [List.getD_eq_getElem _ _ h]; exact hs_lt _ (List.getElem_mem h)
    · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt h)]; exact hn
  have hu : u < c.1 := hget_lt 0
  have hv : v < c.1 := hget_lt 1
  refine ⟨rfl, hu, hv, fun x => ?_⟩
  set a := x ⟨u, hu⟩
  set b := x ⟨v, hv⟩
  let x' : Fin c.1 → Bool := fun i => (boolListOfAssign c.1 [(u, a), (v, b)]).getD i.val false
  have hx'_list : List.ofFn x' = boolListOfAssign c.1 [(u, a), (v, b)] := by
    apply List.ext_getElem (by simp)
    intro i hi1 hi2
    simp only [List.getElem_ofFn, x', List.getD_eq_getElem _ _ hi2]
  have hagree : ∀ k ∈ c.2.2.program.wireSupport (c.2.2.outputs j), x k = x' k := by
    intro k hk
    have hk_mem : k.val ∈ s := (hmem j k.val).mpr ⟨k.isLt, hk⟩
    have hx'_k : x' k = (([(u, a), (v, b)] : List (ℕ × Bool)).find? fun p => p.1 == k.val).elim
        false Prod.snd := by
      dsimp only [x']
      rw [List.getD_eq_getElem _ _ (by simp [k.isLt]), getElem_boolListOfAssign k.isLt]
    rw [hx'_k]
    cases hs : s with
    | nil => simp [hs] at hk_mem
    | cons s0 rest =>
      have hu_eq : u = s0 := by simp [u, hs]
      cases rest with
      | nil =>
        rw [hs, List.mem_singleton] at hk_mem
        have hk_u : k.val = u := hk_mem.trans hu_eq.symm
        simpa [List.find?_cons, hk_u] using congrArg x (Fin.ext hk_u)
      | cons s1 rest2 =>
        cases rest2 with
        | nil =>
          have hv_eq : v = s1 := by simp [v, hs]
          have hne_uv : u ≠ v := by
            rw [hs] at hs_nd; rw [hu_eq, hv_eq]; simpa using (List.nodup_cons.mp hs_nd).1
          rw [hs] at hk_mem
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hk_mem
          rcases hk_mem with hks0 | hks1
          · have hk_u : k.val = u := hks0.trans hu_eq.symm
            have hku_t : (u == k.val) = true := beq_iff_eq.mpr hk_u.symm
            simp only [List.find?_cons, hku_t, Option.elim_some]
            exact congrArg x (Fin.ext hk_u)
          · have hk_v : k.val = v := hks1.trans hv_eq.symm
            have hne_uk : (u == k.val) = false := beq_false_of_ne (hk_v ▸ hne_uv)
            have hkv_t : (v == k.val) = true := beq_iff_eq.mpr hk_v.symm
            simp only [List.find?_cons, hne_uk, hkv_t, Option.elim_some]
            exact congrArg x (Fin.ext hk_v)
        | cons _ _ => simp [hs] at hs_le
  have hev_eq : c.2.2.eval Boolean.interpretation x j =
      (evalOutputs Boolean.interpretation false c.2.2.code
        (boolListOfAssign c.1 [(u, a), (v, b)])).getD j.val false := by
    have htr := c.2.2.program.trace_congr Boolean.interpretation x x' (c.2.2.outputs j) hagree
    change c.2.2.program.trace Boolean.interpretation x (c.2.2.outputs j) = _
    rw [htr, ← hx'_list, Circuit.evalOutputs_code,
      List.getD_eq_getElem _ _ (by simp [j.isLt]), List.getElem_ofFn]
    rfl
  rw [hev_eq]
  change (evalOutputs Boolean.interpretation false c.2.2.code
      (boolListOfAssign c.1 [(u, a), (v, b)])).getD j.val false =
    evalTT2 (extractGate2 c.1 c.2.2.code supps j.val).2 a b
  cases a <;> cases b <;> rfl

/-! ### 2. Forcing Elimination Loop and XOR/XNOR Cycle Avoidance -/

/-- All four Boolean pairs. -/
@[expose]
def allPairsBool : List (Bool × Bool) :=
  [(false, false), (false, true), (true, false), (true, true)]

/-- Check whether `(p.1, p.2)` is consistent with partial assignment `fixed` on variables
`(u, v)`. -/
@[expose]
def pairConsistent (fixed : List (Option Bool)) (u v : ℕ) (p : Bool × Bool) : Bool :=
  ((fixed.getD u none).elim true (· == p.1)) &&
    ((fixed.getD v none).elim true (· == p.2)) &&
    (if u == v then p.1 == p.2 else true)

/-- All consistent `(inputPair, outputBit)` evaluations of gate `g` under `fixed`. -/
@[expose]
def gateAllowed (fixed : List (Option Bool)) (g : Gate2) : List ((Bool × Bool) × Bool) :=
  (allPairsBool.filter (pairConsistent fixed g.1.2.1 g.1.2.2)).map fun p =>
    (p, evalTT2 g.2 p.1 p.2)

/-- If some output bit `b` is unreachable by `g` under `fixed`, return `some b`. -/
@[expose]
def gateUnreachable (fixed : List (Option Bool)) (g : Gate2) : Option Bool :=
  let al := gateAllowed fixed g
  if !(al.any fun r => r.2 == false) then some false
  else if !(al.any fun r => r.2 == true) then some true
  else none

/-- Candidate `(outBit, isFirstVar, forcedVal)` triples for checking variable forcing. -/
@[expose]
def forcingCands : List (Bool × (Bool × Bool)) :=
  [(false, (true, false)), (false, (true, true)),
   (true, (true, false)), (true, (true, true)),
   (false, (false, false)), (false, (false, true)),
   (true, (false, false)), (true, (false, true))]

/-- If setting `g` to `outB` forces an unfixed variable `varIdx ∈ {u, v}` to `valB`, return
`some (outB, (varIdx, valB))`. -/
@[expose]
def gateForcing (fixed : List (Option Bool)) (g : Gate2) : Option (Bool × (ℕ × Bool)) :=
  let al := gateAllowed fixed g
  (forcingCands.find? fun c =>
    let varIdx := if c.2.1 then g.1.2.1 else g.1.2.2
    (fixed.getD varIdx none).isNone &&
      al.all fun r => if r.2 == c.1 then (if c.2.1 then r.1.1 else r.1.2) == c.2.2 else true).map
    fun c => (c.1, (if c.2.1 then g.1.2.1 else g.1.2.2, c.2.2))

/-- State `((fixed, active), (outAssign, done))` of the `NC⁰₂` elimination loop. -/
abbrev NC2State := (List (Option Bool) × List Gate2) × (List (ℕ × Bool) × Bool)

/-- One forcing/constant-elimination step on `NC2State`. -/
@[expose]
def nc2Step (st : NC2State) : NC2State :=
  if st.2.2 then st
  else
    let fixed := st.1.1
    let active := st.1.2
    let outAssign := st.2.1
    match active.find? fun g => (gateUnreachable fixed g).isSome with
    | some g =>
      let b := (gateUnreachable fixed g).getD false
      let active' := active.filter fun h => h.1.1 != g.1.1
      ((fixed, active'), ((g.1.1, b) :: outAssign, true))
    | none =>
      match active.find? fun g => (gateForcing fixed g).isSome with
      | some g =>
        let f := (gateForcing fixed g).getD (false, (0, false))
        let fixed' := (List.range fixed.length).map fun i =>
          if i == f.2.1 then some f.2.2 else fixed.getD i none
        let active' := active.filter fun h => h.1.1 != g.1.1
        ((fixed', active'), ((g.1.1, f.1) :: outAssign, false))
      | none => st

/-- Active branch (`st.2.2 = false`) of `nc2Step`. -/
theorem nc2Step_of_not_done {st : NC2State} (h : st.2.2 = false) :
    nc2Step st =
      match st.1.2.find? fun g => (gateUnreachable st.1.1 g).isSome with
      | some g =>
        ((st.1.1, st.1.2.filter fun h => h.1.1 != g.1.1),
          ((g.1.1, (gateUnreachable st.1.1 g).getD false) :: st.2.1, true))
      | none =>
        match st.1.2.find? fun g => (gateForcing st.1.1 g).isSome with
        | some g =>
          let f := (gateForcing st.1.1 g).getD (false, (0, false))
          (((List.range st.1.1.length).map fun i =>
              if i == f.2.1 then some f.2.2 else st.1.1.getD i none,
            st.1.2.filter fun h => h.1.1 != g.1.1),
            ((g.1.1, f.1) :: st.2.1, false))
        | none => st := by
  simp [nc2Step, h]

/-- Check whether unordered pairs `{u₁, v₁}` and `{u₂, v₂}` coincide. -/
@[expose]
def sameUnorderedPair (u₁ v₁ u₂ v₂ : ℕ) : Bool :=
  (u₁ == u₂ && v₁ == v₂) || (u₁ == v₂ && v₁ == u₂)

/-- Finish an `NC2State` once forcing terminates: if `done` is already `true`, return `outAssign`;
otherwise all remaining `m' > n'` gates are XOR/XNOR on distinct unfixed variables, so find either
a parallel pair or a simple cycle via `bfsPath` and produce an unsatisfiable output assignment. -/
@[expose]
def nc2FinishAssign (st : NC2State) : List (ℕ × Bool) :=
  if st.2.2 then st.2.1
  else
    let fixed := st.1.1
    let active := st.1.2
    let outAssign := st.2.1
    let parOpt := active.findSome? fun g₁ =>
      (active.find? fun g₂ =>
        g₁.1.1 != g₂.1.1 &&
          sameUnorderedPair g₁.1.2.1 g₁.1.2.2 g₂.1.2.1 g₂.1.2.2).map fun g₂ => (g₁, g₂)
    match parOpt with
    | some (g₁, g₂) =>
      if g₁.2.1.1 == g₂.2.1.1 then
        (g₁.1.1, false) :: (g₂.1.1, true) :: outAssign
      else
        (g₁.1.1, false) :: (g₂.1.1, false) :: outAssign
    | none =>
      let freeVerts := (List.range fixed.length).filter fun i => (fixed.getD i none).isNone
      let cycOpt := active.findSome? fun g =>
        let rest := active.filter fun h => h.1.1 != g.1.1
        let edges : List WEdge := rest.map fun h => (h.1.2.1, (h.1.2.2, true))
        (bfsPath freeVerts edges [g.1.2.1] [g.1.2.2]).map fun path => (g, path)
      match cycOpt with
      | none => outAssign
      | some (g, path) =>
        let rest := active.filter fun h => h.1.1 != g.1.1
        let pathGates := (pathAdjPairs path).filterMap fun ab =>
          rest.find? fun h => sameUnorderedPair h.1.2.1 h.1.2.2 ab.1 ab.2
        let totalFlip := pathGates.foldl (fun acc h => acc != h.2.1.1) false
        let forcedVal := evalTT2 g.2 false totalFlip
        let pathAssign := pathGates.map fun h => (h.1.1, false)
        ((g.1.1, !forcedVal) :: pathAssign) ++ outAssign

/-- Done branch (`st.2.2 = true`) of `nc2FinishAssign`. -/
theorem nc2FinishAssign_of_done {st : NC2State} (h : st.2.2 = true) :
    nc2FinishAssign st = st.2.1 := by simp [nc2FinishAssign, h]

/-- Active branch (`st.2.2 = false`) of `nc2FinishAssign`. -/
theorem nc2FinishAssign_of_not_done {st : NC2State} (h : st.2.2 = false) :
    nc2FinishAssign st =
      let parOpt := st.1.2.findSome? fun g₁ =>
        (st.1.2.find? fun g₂ =>
          g₁.1.1 != g₂.1.1 &&
            sameUnorderedPair g₁.1.2.1 g₁.1.2.2 g₂.1.2.1 g₂.1.2.2).map fun g₂ => (g₁, g₂)
      match parOpt with
      | some (g₁, g₂) =>
        if g₁.2.1.1 == g₂.2.1.1 then (g₁.1.1, false) :: (g₂.1.1, true) :: st.2.1
        else (g₁.1.1, false) :: (g₂.1.1, false) :: st.2.1
      | none =>
        let freeVerts := (List.range st.1.1.length).filter fun i => (st.1.1.getD i none).isNone
        let cycOpt := st.1.2.findSome? fun g =>
          let rest := st.1.2.filter fun h => h.1.1 != g.1.1
          (bfsPath freeVerts (rest.map fun h => (h.1.2.1, (h.1.2.2, true)))
            [g.1.2.1] [g.1.2.2]).map fun path => (g, path)
        match cycOpt with
        | none => st.2.1
        | some (g, path) =>
          let rest := st.1.2.filter fun h => h.1.1 != g.1.1
          let pathGates := (pathAdjPairs path).filterMap fun ab =>
            rest.find? fun h => sameUnorderedPair h.1.2.1 h.1.2.2 ab.1 ab.2
          let totalFlip := pathGates.foldl (fun acc h => acc != h.2.1.1) false
          ((g.1.1, !evalTT2 g.2 false totalFlip) :: pathGates.map fun h => (h.1.1, false)) ++
            st.2.1 := by
  simp [nc2FinishAssign, h]

/-- Full deterministic polynomial-time range-avoidance algorithm for `NC⁰₂` circuits (`m > n`). -/
@[expose]
def solveNC02Avoid (c : MultiBooleanCircuit) : List Bool :=
  if c.1 == 0 then
    bruteForceAvoid 1 Boolean.interpretation c
  else
    let init : NC2State := ((List.replicate c.1 none, extractAllGate2 c), ([], false))
    let st := nc2Step^[c.2.1] init
    boolListOfAssign c.2.1 (nc2FinishAssign st)

/-! ### 3. Soundness Proof of `solveNC02Avoid` -/

private def finitePairCons (ou ov : Option Bool) (sameVar : Bool) (p : Bool × Bool) : Bool :=
  (ou.elim true (· == p.1)) && (ov.elim true (· == p.2)) &&
    (if sameVar then p.1 == p.2 else true)

private def finiteAllowed (ou ov : Option Bool) (sameVar : Bool) (tt : TT2) :
    List ((Bool × Bool) × Bool) :=
  (allPairsBool.filter (finitePairCons ou ov sameVar)).map fun p => (p, evalTT2 tt p.1 p.2)

private def finiteUnreachable (ou ov : Option Bool) (sameVar : Bool) (tt : TT2) : Option Bool :=
  let al := finiteAllowed ou ov sameVar tt
  if !(al.any fun r => r.2 == false) then some false
  else if !(al.any fun r => r.2 == true) then some true
  else none

private def finiteForcingFound (ou ov : Option Bool) (sameVar : Bool) (tt : TT2) : Bool :=
  let al := finiteAllowed ou ov sameVar tt
  forcingCands.any fun c =>
    (if c.2.1 then ou else ov).isNone &&
      al.all fun r => if r.2 == c.1 then (if c.2.1 then r.1.1 else r.1.2) == c.2.2 else true

private def allOptBool : List (Option Bool) := [none, some false, some true]
private def allBool2 : List Bool := [false, true]
private theorem mem_allOptBool (o : Option Bool) : o ∈ allOptBool := by
  cases o with | none => simp [allOptBool] | some b => cases b <;> simp [allOptBool]
private theorem mem_allBool2 (b : Bool) : b ∈ allBool2 := by cases b <;> simp [allBool2]
private def checkXorOrXnorAll : Bool :=
  allOptBool.all fun ou => allOptBool.all fun ov => allBool2.all fun sameVar =>
  allBool2.all fun t00 => allBool2.all fun t01 => allBool2.all fun t10 => allBool2.all fun t11 =>
    let tt : TT2 := ((t00, t01), (t10, t11))
    if (sameVar && !(ou == ov)) || (finiteUnreachable ou ov sameVar tt).isSome ||
       finiteForcingFound ou ov sameVar tt then true
    else (!sameVar) && ou.isNone && ov.isNone &&
      (tt == ((false, true), (true, false)) || tt == ((true, false), (false, true)))
private theorem checkXorOrXnorAll_true : checkXorOrXnorAll = true := by decide

private theorem finite_xor_or_xnor (ou ov : Option Bool) (sameVar t00 t01 t10 t11 : Bool)
    (hsame : sameVar = true → ou = ov)
    (hunr : finiteUnreachable ou ov sameVar ((t00, t01), (t10, t11)) = none)
    (hfrc : finiteForcingFound ou ov sameVar ((t00, t01), (t10, t11)) = false) :
    sameVar = false ∧ ou = none ∧ ov = none ∧
      (((t00, t01), (t10, t11)) = ((false, true), (true, false)) ∨
       ((t00, t01), (t10, t11)) = ((true, false), (false, true))) := by
  have h := checkXorOrXnorAll_true
  unfold checkXorOrXnorAll at h
  simp only [List.all_eq_true] at h
  have h1 := h ou (mem_allOptBool ou) ov (mem_allOptBool ov) sameVar (mem_allBool2 sameVar)
    t00 (mem_allBool2 t00) t01 (mem_allBool2 t01) t10 (mem_allBool2 t10) t11 (mem_allBool2 t11)
  have hcond : ((sameVar && !(ou == ov)) ||
      (finiteUnreachable ou ov sameVar ((t00, t01), (t10, t11))).isSome ||
      finiteForcingFound ou ov sameVar ((t00, t01), (t10, t11))) = false := by
    rw [hunr, hfrc]
    cases hs : sameVar with
    | false => rfl
    | true => rw [hsame hs]; simp
  simp only [hcond, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, Bool.not_eq_true',
    Bool.or_eq_true, beq_iff_eq, Option.isNone_iff_eq_none] at h1
  exact ⟨h1.1.1.1, h1.1.1.2, h1.1.2, h1.2⟩

private theorem tt2_xor_or_xnor_of_no_elim (fixed : List (Option Bool)) (g : Gate2)
    (hunr : gateUnreachable fixed g = none) (hfrc : gateForcing fixed g = none) :
    g.1.2.1 ≠ g.1.2.2 ∧
      fixed.getD g.1.2.1 none = none ∧
      fixed.getD g.1.2.2 none = none ∧
      (g.2 = ((false, true), (true, false)) ∨ g.2 = ((true, false), (false, true))) := by
  rcases g with ⟨⟨j, ⟨u, v⟩⟩, ⟨⟨t00, t01⟩, ⟨t10, t11⟩⟩⟩
  set ou := fixed.getD u none
  set ov := fixed.getD v none
  set sv := (u == v)
  have hpc : pairConsistent fixed u v = finitePairCons ou ov sv := by
    funext p; rfl
  have hal : gateAllowed fixed ((j, (u, v)), ((t00, t01), (t10, t11))) =
      finiteAllowed ou ov sv ((t00, t01), (t10, t11)) := by
    simp only [gateAllowed, finiteAllowed, hpc]
  have hunr' : finiteUnreachable ou ov sv ((t00, t01), (t10, t11)) = none := by
    simpa only [gateUnreachable, finiteUnreachable, hal] using hunr
  have hfrc' : finiteForcingFound ou ov sv ((t00, t01), (t10, t11)) = false := by
    unfold gateForcing at hfrc
    rw [Option.map_eq_none_iff, List.find?_eq_none] at hfrc
    unfold finiteForcingFound
    rw [List.any_eq_false]
    intro c hc
    have h1 := hfrc c hc
    have hvar : fixed.getD (if c.2.1 then u else v) none = if c.2.1 then ou else ov := by
      cases c.2.1 <;> rfl
    simpa only [hal, hvar] using h1
  have hsame_eq : sv = true → ou = ov := fun h => by
    have : u = v := beq_iff_eq.mp h
    simp [ou, ov, this]
  obtain ⟨hsv, hou, hov, hxor⟩ := finite_xor_or_xnor ou ov sv t00 t01 t10 t11 hsame_eq hunr' hfrc'
  refine ⟨fun heq => ?_, hou, hov, hxor⟩
  have heq' : u = v := heq
  have : sv = true := by simp [sv, heq']
  rw [this] at hsv; cases hsv

private theorem evalTT2_xor_iff {tt : TT2}
    (hx : tt = ((false, true), (true, false)) ∨ tt = ((true, false), (false, true)))
    (a b : Bool) :
    evalTT2 tt a b = false ↔ (b = (a != tt.1.1)) := by
  rcases hx with rfl | rfl <;> cases a <;> cases b <;> decide

private theorem evalTT2_xor_shift {tt : TT2}
    (hx : tt = ((false, true), (true, false)) ∨ tt = ((true, false), (false, true)))
    (a flip : Bool) :
    evalTT2 tt a (a != flip) = evalTT2 tt false flip := by
  rcases hx with rfl | rfl <;> cases a <;> cases flip <;> decide

private theorem length_filter_add_not {α : Type*} (p : α → Bool) (l : List α) :
    (l.filter p).length + (l.filter fun x => !p x).length = l.length := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    cases h : p a <;> simp [h] <;> omega

private theorem mem_eraseIdx_of_getElem_ne {α : Type*} {l : List α} {i j : ℕ}
    (hj : j < l.length) (hne : j ≠ i) : l[j]'hj ∈ l.eraseIdx i := by
  by_cases hi : i < l.length
  · by_cases hlt : j < i
    · have hlen : j < (l.eraseIdx i).length := by rw [List.length_eraseIdx_of_lt hi]; omega
      have hget : (l.eraseIdx i)[j]'hlen = l[j]'hj := by
        rw [List.getElem_eraseIdx]; simp [hlt]
      rw [← hget]; exact List.getElem_mem hlen
    · have hlen : j - 1 < (l.eraseIdx i).length := by rw [List.length_eraseIdx_of_lt hi]; omega
      have hget : (l.eraseIdx i)[j - 1]'hlen = l[j]'hj := by
        rw [List.getElem_eraseIdx]
        have hnot : ¬(j - 1 < i) := by omega
        simp only [hnot, ↓reduceDIte]
        congr 1; omega
      rw [← hget]; exact List.getElem_mem hlen
  · rw [List.eraseIdx_of_length_le (Nat.le_of_not_lt hi)]
    exact List.getElem_mem hj

/-- `nc2Step` is the identity once `st.2.2 = true`. -/
theorem nc2Step_of_done {st : NC2State} (h : st.2.2 = true) : nc2Step st = st := by
  unfold nc2Step; simp [h]

/-- Soundness invariant maintained across `nc2Step` iterations. -/
private def NC2Inv (c : MultiBooleanCircuit) (st : NC2State) : Prop :=
  let fixed := st.1.1
  let active := st.1.2
  let outAssign := st.2.1
  let done := st.2.2
  fixed.length = c.1 ∧
  (active.map fun g => g.1.1).Nodup ∧
  (∀ g ∈ active, g.1.1 < c.2.1 ∧ g.1.2.1 < c.1 ∧ g.1.2.2 < c.1 ∧
    ∀ p ∈ outAssign, p.1 ≠ g.1.1) ∧
  (∀ g ∈ active, ∀ (hj : g.1.1 < c.2.1) (hu : g.1.2.1 < c.1) (hv : g.1.2.2 < c.1)
    (x : Fin c.1 → Bool),
      c.2.2.eval Boolean.interpretation x ⟨g.1.1, hj⟩ =
        evalTT2 g.2 (x ⟨g.1.2.1, hu⟩) (x ⟨g.1.2.2, hv⟩)) ∧
  (∀ p ∈ outAssign, p.1 < c.2.1) ∧
  (outAssign.map Prod.fst).Nodup ∧
  (∀ x : Fin c.1 → Bool,
    (∀ p ∈ outAssign, ∀ hp : p.1 < c.2.1,
      c.2.2.eval Boolean.interpretation x ⟨p.1, hp⟩ = p.2) →
    ¬done ∧ ∀ (i : Fin c.1) (b : Bool), fixed.getD i.val none = some b → x i = b) ∧
  (¬done → ((List.range c.1).filter fun i => (fixed.getD i none).isNone).length < active.length)

private theorem nc2Inv_init (c : MultiBooleanCircuit) (hn : 0 < c.1) (hm : c.1 < c.2.1)
    (hnc : IsNC0 2 c.2.2) :
    NC2Inv c ((List.replicate c.1 none, extractAllGate2 c), ([], false)) := by
  refine ⟨List.length_replicate, ?_, ?_, ?_, by simp, List.nodup_nil, ?_, ?_⟩
  · have : ((extractAllGate2 c).map fun g => g.1.1) = List.range c.2.1 := by
      simp [extractAllGate2, extractGate2, List.map_map, Function.comp_def]
    rw [this]; exact List.nodup_range
  · intro g hg
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hg
    have hj' : j < c.2.1 := List.mem_range.mp hj
    obtain ⟨h1, hu, hv, _⟩ := evalTT2_extractGate2 c hn hnc ⟨j, hj'⟩
    exact ⟨by simpa [h1] using hj', hu, hv, by simp⟩
  · intro g hg hj hu hv x
    obtain ⟨j, hj_r, rfl⟩ := List.mem_map.mp hg
    have hj' : j < c.2.1 := List.mem_range.mp hj_r
    obtain ⟨_, _, _, hev⟩ := evalTT2_extractGate2 c hn hnc ⟨j, hj'⟩
    exact hev x
  · intro x _
    refine ⟨by simp, fun i b hb => ?_⟩
    rw [List.getD_eq_getElem _ _ (by simp [i.isLt]), List.getElem_replicate] at hb
    cases hb
  · intro _
    have hflt : ((List.range c.1).filter fun i =>
        ((List.replicate c.1 (none : Option Bool)).getD i none).isNone) = List.range c.1 := by
      refine List.filter_eq_self.mpr fun i hi => ?_
      have hi' : i < c.1 := List.mem_range.mp hi
      rw [List.getD_eq_getElem _ _ (by simp [hi']), List.getElem_replicate]; rfl
    rw [hflt, List.length_range]
    simp only [extractAllGate2, List.length_map, List.length_range]
    exact hm

private theorem mem_gateAllowed_of_consistent {c : MultiBooleanCircuit} {fixed : List (Option Bool)}
    {g : Gate2} {x : Fin c.1 → Bool} {hu : g.1.2.1 < c.1} {hv : g.1.2.2 < c.1}
    (hfix : ∀ (i : Fin c.1) (b : Bool), fixed.getD i.val none = some b → x i = b) :
    ((x ⟨g.1.2.1, hu⟩, x ⟨g.1.2.2, hv⟩), evalTT2 g.2 (x ⟨g.1.2.1, hu⟩) (x ⟨g.1.2.2, hv⟩)) ∈
      gateAllowed fixed g := by
  refine List.mem_map.mpr ⟨(x ⟨g.1.2.1, hu⟩, x ⟨g.1.2.2, hv⟩), List.mem_filter.mpr ⟨?_, ?_⟩, rfl⟩
  · cases x ⟨g.1.2.1, hu⟩ <;> cases x ⟨g.1.2.2, hv⟩ <;> simp [allPairsBool]
  · unfold pairConsistent
    have h1 : ((fixed.getD g.1.2.1 none).elim true (· == x ⟨g.1.2.1, hu⟩)) = true := by
      cases hf : fixed.getD g.1.2.1 none with
      | none => rfl | some b => simp [hfix ⟨g.1.2.1, hu⟩ b hf]
    have h2 : ((fixed.getD g.1.2.2 none).elim true (· == x ⟨g.1.2.2, hv⟩)) = true := by
      cases hf : fixed.getD g.1.2.2 none with
      | none => rfl | some b => simp [hfix ⟨g.1.2.2, hv⟩ b hf]
    have h3 : (if g.1.2.1 == g.1.2.2 then x ⟨g.1.2.1, hu⟩ == x ⟨g.1.2.2, hv⟩ else true) = true := by
      by_cases heq : g.1.2.1 = g.1.2.2 <;> simp [heq]
    rw [h1, h2, h3]; rfl

private theorem nc2Inv_step {c : MultiBooleanCircuit} {st : NC2State} (hinv : NC2Inv c st) :
    NC2Inv c (nc2Step st) := by
  obtain ⟨hflen, hnd_a, hg_bnd, hg_ev, hout_lt, hnd_o, hsound, hcnt⟩ := hinv
  unfold nc2Step; dsimp only
  by_cases hdone : st.2.2 = true
  · simp only [hdone, ↓reduceIte]; exact ⟨hflen, hnd_a, hg_bnd, hg_ev, hout_lt, hnd_o, hsound, hcnt⟩
  · have hdoneF : st.2.2 = false := Bool.eq_false_iff.mpr hdone
    simp only [hdoneF, Bool.false_eq_true, ↓reduceIte]
    cases h1 : st.1.2.find? fun g => (gateUnreachable st.1.1 g).isSome with
    | some g =>
      dsimp only
      have hg_mem : g ∈ st.1.2 := List.mem_of_find?_eq_some h1
      have hg_unr : (gateUnreachable st.1.1 g).isSome = true := by simpa using List.find?_some h1
      obtain ⟨b, hb_eq⟩ := Option.isSome_iff_exists.mp hg_unr
      obtain ⟨hj, hu, hv, hdisj⟩ := hg_bnd g hg_mem
      refine ⟨hflen, hnd_a.sublist (List.Sublist.map _ (List.filter_sublist)),
        fun h hh => ?_, fun h hh => hg_ev h (List.mem_filter.mp hh).1, ?_, ?_, ?_, by simp⟩
      · obtain ⟨hh_mem, hh_ne⟩ := List.mem_filter.mp hh
        obtain ⟨h1', h2', h3', h4'⟩ := hg_bnd h hh_mem
        refine ⟨h1', h2', h3', fun p hp => ?_⟩
        rcases List.mem_cons.mp hp with rfl | hp
        · intro heq; simp only [bne_iff_ne, ne_eq] at hh_ne; exact hh_ne heq.symm
        · exact h4' p hp
      · intro p hp; rcases List.mem_cons.mp hp with rfl | hp
        · exact hj
        · exact hout_lt p hp
      · rw [List.map_cons, List.nodup_cons]
        refine ⟨fun hm => ?_, hnd_o⟩
        obtain ⟨p, hp, hpeq⟩ := List.mem_map.mp hm
        exact hdisj p hp hpeq
      · intro x hx
        exfalso
        have hprev := hsound x fun p hp hp_lt => hx p (List.mem_cons_of_mem _ hp) hp_lt
        have hg_val : c.2.2.eval Boolean.interpretation x ⟨g.1.1, hj⟩ = b := by
          have := hx (g.1.1, (gateUnreachable st.1.1 g).getD false) List.mem_cons_self hj
          simpa [hb_eq] using this
        have hmem_al := mem_gateAllowed_of_consistent (g := g) (hu := hu) (hv := hv) hprev.2
        have hev_b : evalTT2 g.2 (x ⟨g.1.2.1, hu⟩) (x ⟨g.1.2.2, hv⟩) = b := by
          rw [← hg_ev g hg_mem hj hu hv x, hg_val]
        unfold gateUnreachable at hb_eq
        dsimp only at hb_eq
        split_ifs at hb_eq with hf ht
        · injection hb_eq with hb; subst hb
          simp only [Bool.not_eq_true', List.any_eq_false] at hf
          exact absurd (beq_iff_eq.mpr hev_b) (by simpa using hf _ hmem_al)
        · injection hb_eq with hb; subst hb
          simp only [Bool.not_eq_true', List.any_eq_false] at ht
          exact absurd (beq_iff_eq.mpr hev_b) (by simpa using ht _ hmem_al)
    | none =>
      dsimp only
      cases h2 : st.1.2.find? fun g => (gateForcing st.1.1 g).isSome with
      | none =>
        exact ⟨hflen, hnd_a, hg_bnd, hg_ev, hout_lt, hnd_o, hsound, hcnt⟩
      | some g =>
        dsimp only
        have hg_mem : g ∈ st.1.2 := List.mem_of_find?_eq_some h2
        have hg_frc : (gateForcing st.1.1 g).isSome = true := by simpa using List.find?_some h2
        obtain ⟨⟨outB, ⟨varIdx, valB⟩⟩, hf_eq⟩ := Option.isSome_iff_exists.mp hg_frc
        have hf_eq' : gateForcing st.1.1 g = some (outB, (varIdx, valB)) := hf_eq
        obtain ⟨hj, hu, hv, hdisj⟩ := hg_bnd g hg_mem
        unfold gateForcing at hf_eq
        obtain ⟨cand, hcand_eq, hcand_map⟩ := Option.map_eq_some_iff.mp hf_eq
        have hcand_p := List.find?_some hcand_eq
        simp only [Bool.and_eq_true, List.all_eq_true] at hcand_p
        obtain ⟨hvar_none, hcand_all⟩ := hcand_p
        have hvar_eq : varIdx = if cand.2.1 then g.1.2.1 else g.1.2.2 := by
          have := congrArg (fun p => p.2.1) hcand_map; simpa using this.symm
        have hout_eq : outB = cand.1 := by
          have := congrArg Prod.fst hcand_map; simpa using this.symm
        have hval_eq : valB = cand.2.2 := by
          have := congrArg (fun p => p.2.2) hcand_map; simpa using this.symm
        have hvar_lt : varIdx < c.1 := by rw [hvar_eq]; split_ifs <;> assumption
        have hvar_none' : st.1.1.getD varIdx none = none := by
          rw [hvar_eq]; exact Option.isNone_iff_eq_none.mp hvar_none
        set fixed' := (List.range st.1.1.length).map fun i =>
          if i == varIdx then some valB else st.1.1.getD i none
        have hgetD_fixed' : ∀ i < c.1,
            fixed'.getD i none = if i == varIdx then some valB else st.1.1.getD i none := by
          intro i hi
          have hi' : i < fixed'.length := by simp [fixed', hflen, hi]
          rw [List.getD_eq_getElem _ _ hi']
          simp [fixed']
        refine ⟨by simp [hflen], hnd_a.sublist (List.Sublist.map _ (List.filter_sublist)),
          fun h hh => ?_, fun h hh => hg_ev h (List.mem_filter.mp hh).1, ?_, ?_, ?_, ?_⟩
        · obtain ⟨hh_mem, hh_ne⟩ := List.mem_filter.mp hh
          obtain ⟨h1', h2', h3', h4'⟩ := hg_bnd h hh_mem
          refine ⟨h1', h2', h3', fun p hp => ?_⟩
          simp only [List.mem_cons] at hp
          rcases hp with rfl | hp
          · intro heq; simp only [bne_iff_ne, ne_eq] at hh_ne; exact hh_ne heq.symm
          · exact h4' p hp
        · intro p hp
          simp only [List.mem_cons] at hp
          rcases hp with rfl | hp
          · exact hj
          · exact hout_lt p hp
        · rw [List.map_cons, List.nodup_cons]
          refine ⟨fun hm => ?_, hnd_o⟩
          obtain ⟨p, hp, hpeq⟩ := List.mem_map.mp hm
          exact hdisj p hp hpeq
        · intro x hx
          have hprev := hsound x fun p hp hp_lt => hx p (List.mem_cons_of_mem _ hp) hp_lt
          have hg_val : c.2.2.eval Boolean.interpretation x ⟨g.1.1, hj⟩ = outB := by
            have := hx (g.1.1, ((gateForcing st.1.1 g).getD (false, (0, false))).1)
              List.mem_cons_self hj
            simpa [hf_eq'] using this
          have hmem_al := mem_gateAllowed_of_consistent (g := g) (hu := hu) (hv := hv) hprev.2
          have hev_out : evalTT2 g.2 (x ⟨g.1.2.1, hu⟩) (x ⟨g.1.2.2, hv⟩) = cand.1 := by
            rw [← hg_ev g hg_mem hj hu hv x, hg_val, hout_eq]
          have hforced := hcand_all _ hmem_al
          simp only [hev_out, beq_self_eq_true, ↓reduceIte, beq_iff_eq] at hforced
          have hx_var : x ⟨varIdx, hvar_lt⟩ = valB := by
            rw [hval_eq]
            cases hc21 : cand.2.1 with
            | true =>
              simp only [hc21, ↓reduceIte] at hvar_eq hforced
              have : (⟨varIdx, hvar_lt⟩ : Fin c.1) = ⟨g.1.2.1, hu⟩ := Fin.ext hvar_eq
              rw [this]; exact hforced
            | false =>
              simp only [hc21, Bool.false_eq_true, ↓reduceIte] at hvar_eq hforced
              have : (⟨varIdx, hvar_lt⟩ : Fin c.1) = ⟨g.1.2.2, hv⟩ := Fin.ext hvar_eq
              rw [this]; exact hforced
          refine ⟨by simp, fun i b hb => ?_⟩
          have hb' : fixed'.getD i.val none = some b := by simpa [fixed', hf_eq'] using hb
          rw [hgetD_fixed' i.val i.isLt] at hb'
          by_cases hiv : i.val = varIdx
          · simp only [hiv, beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hb'
            have : i = ⟨varIdx, hvar_lt⟩ := Fin.ext hiv
            rw [this, ← hb']; exact hx_var
          · simp only [beq_false_of_ne hiv, Bool.false_eq_true, ↓reduceIte] at hb'
            exact hprev.2 i b hb'
        · intro _
          dsimp only
          have hcnt0 := hcnt hdone
          have hact_len : (st.1.2.filter fun h => h.1.1 != g.1.1).length + 1 = st.1.2.length := by
            have hnod : (st.1.2.map fun h => h.1.1).Nodup := hnd_a
            have hcnt_g : (st.1.2.filter fun h => h.1.1 == g.1.1).length = 1 := by
              have hmap_eq : (st.1.2.filter fun h => h.1.1 == g.1.1).length =
                  ((st.1.2.map fun h => h.1.1).filter (· == g.1.1)).length := by
                rw [List.filter_map, List.length_map]; rfl
              rw [hmap_eq, ← List.count_eq_length_filter, List.Nodup.count hnod]
              simp [List.mem_map_of_mem hg_mem]
            have hpart := length_filter_add_not (fun h : Gate2 => h.1.1 != g.1.1) st.1.2
            have hnot : (st.1.2.filter fun h => !(h.1.1 != g.1.1)) =
                st.1.2.filter fun h => h.1.1 == g.1.1 := by
              congr 1; funext h; simp only [_root_.bne, Bool.not_not]
            rw [hnot, hcnt_g] at hpart; exact hpart
          have hfree_len : ((List.range c.1).filter fun i =>
              (((List.range st.1.1.length).map fun i =>
                if i == ((gateForcing st.1.1 g).getD (false, (0, false))).2.1 then
                  some ((gateForcing st.1.1 g).getD (false, (0, false))).2.2
                else st.1.1.getD i none).getD i none).isNone).length + 1 =
              ((List.range c.1).filter fun i => (st.1.1.getD i none).isNone).length := by
            have heq_f : ((List.range st.1.1.length).map fun i =>
                if i == ((gateForcing st.1.1 g).getD (false, (0, false))).2.1 then
                  some ((gateForcing st.1.1 g).getD (false, (0, false))).2.2
                else st.1.1.getD i none) = fixed' := by
              simp [fixed', hf_eq']
            rw [heq_f]
            set oldFree := (List.range c.1).filter fun i => (st.1.1.getD i none).isNone
            have hnew_eq : ((List.range c.1).filter fun i => (fixed'.getD i none).isNone) =
                oldFree.filter fun i => i != varIdx := by
              rw [List.filter_filter]
              refine List.filter_congr fun i hi => ?_
              have hi_lt : i < c.1 := List.mem_range.mp hi
              rw [hgetD_fixed' i hi_lt]
              by_cases hiv : i = varIdx
              · simp [hiv]
              · have hne : (i == varIdx) = false := beq_false_of_ne hiv
                have hne' : (i != varIdx) = true := bne_iff_ne.mpr hiv
                simp [hne, hne']
            have hvar_in : varIdx ∈ oldFree :=
              List.mem_filter.mpr ⟨List.mem_range.mpr hvar_lt, by rw [hvar_none']; rfl⟩
            have hnd_old : oldFree.Nodup := List.nodup_range.filter _
            have hcnt_v : (oldFree.filter (· == varIdx)).length = 1 := by
              rw [← List.count_eq_length_filter, List.Nodup.count hnd_old]
              simp [hvar_in]
            have hpart := length_filter_add_not (fun i => i != varIdx) oldFree
            have hnot : oldFree.filter (fun i => !(i != varIdx)) =
                oldFree.filter (· == varIdx) := by
              congr 1; funext i; simp only [_root_.bne, Bool.not_not]
            rw [hnot, hcnt_v] at hpart
            rw [hnew_eq]; exact hpart
          omega

private theorem nc2Step_fixed_progress {st : NC2State} :
    (nc2Step st).2.2 = true ∨ (nc2Step st).1.2.length < st.1.2.length ∨ nc2Step st = st := by
  unfold nc2Step
  dsimp only
  by_cases hdone : st.2.2 = true
  · left; simp [hdone]
  · have hdoneF : st.2.2 = false := Bool.eq_false_iff.mpr hdone
    simp only [hdoneF, Bool.false_eq_true, ↓reduceIte]
    cases h1 : st.1.2.find? fun g => (gateUnreachable st.1.1 g).isSome with
    | some g => left; rfl
    | none =>
      cases h2 : st.1.2.find? fun g => (gateForcing st.1.1 g).isSome with
      | none => right; right; rfl
      | some g =>
        right; left
        have hg_mem : g ∈ st.1.2 := List.mem_of_find?_eq_some h2
        exact List.length_filter_lt_length_iff_exists.mpr ⟨g, hg_mem, by simp⟩

private theorem exists_cycle_edge_of_lt {V : List ℕ} (hndV : V.Nodup) {E : List (ℕ × ℕ)}
    (hsub : ∀ e ∈ E, e.1 ∈ V ∧ e.2 ∈ V ∧ e.1 ≠ e.2)
    (hsimple : ∀ i (hi : i < E.length) j (hj : j < E.length), i ≠ j →
      sameUnorderedPair E[i].1 E[i].2 E[j].1 E[j].2 = false)
    (hgt : V.length < E.length) :
    ∃ i, ∃ (hi : i < E.length),
      ∃ path, IsSimplePath V
        ((E.eraseIdx i).map fun e => (e.1, (e.2, true))) path E[i].1 E[i].2 := by
  -- Strong induction on `V.length`: if no edge has a bypass path, some vertex has degree ≤ 1.
  suffices h : ∀ k (V : List ℕ), V.length = k → V.Nodup →
      ∀ (E : List (ℕ × ℕ)),
        (∀ e ∈ E, e.1 ∈ V ∧ e.2 ∈ V ∧ e.1 ≠ e.2) →
        (∀ i (hi : i < E.length) j (hj : j < E.length), i ≠ j →
          sameUnorderedPair E[i].1 E[i].2 E[j].1 E[j].2 = false) →
        V.length < E.length →
        ∃ i, ∃ (hi : i < E.length),
          ∃ path, IsSimplePath V
            ((E.eraseIdx i).map fun e => (e.1, (e.2, true))) path E[i].1 E[i].2 from
    h V.length V rfl hndV E hsub hsimple hgt
  intro k
  induction k with
  | zero =>
    intro V hVk _ E hsub _ hgt
    cases E with
    | nil => simp at hgt
    | cons e _ =>
      have := (hsub e List.mem_cons_self).1
      have hV0 : V = [] := List.eq_nil_of_length_eq_zero hVk
      simp [hV0] at this
  | succ k ih =>
    intro V hVk hndV E hsub hsimple hgt
    by_contra hno
    push Not at hno
    -- Show some vertex `v ∈ V` is incident to at most 1 edge in `E`.
    have hex_deg1 : ∃ v ∈ V, (E.filter fun e => e.1 == v || e.2 == v).length ≤ 1 := by
      by_contra hall_deg2
      push Not at hall_deg2
      -- Consider all simple paths in `(V, E.map (fun e => (e.1, (e.2, true))))`.
      let edges : List WEdge := E.map fun e => (e.1, (e.2, true))
      have hex_p : ∃ l, ∃ p, p.length = l ∧ 2 ≤ p.length ∧
          ∃ a b, IsSimplePath V edges p a b := by
        cases hE : E with
        | nil => simp [hE] at hgt
        | cons e es =>
          obtain ⟨h1, h2, hne⟩ := hsub e (by simp [hE])
          refine ⟨2, [e.1, e.2], rfl, le_rfl, e.1, e.2,
            by simp [hne], rfl, rfl, fun v hv => ?_, fun uv huv => ?_⟩
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
            rcases hv with rfl | rfl <;> assumption
          · simp only [pathAdjPairs_cons_cons, pathAdjPairs_singleton, List.mem_singleton] at huv
            subst huv
            rw [hasEdge_iff]
            exact ⟨(e.1, (e.2, true)), List.mem_map.mpr ⟨e, by simp [hE], rfl⟩, Or.inl ⟨rfl, rfl⟩⟩
      -- Pick a simple path of maximum length (`≤ V.length`).
      have hlen_le : ∀ p a b, IsSimplePath V edges p a b → p.length ≤ V.length := fun p a b hp => by
        rw [← List.toFinset_card_of_nodup hp.1, ← List.toFinset_card_of_nodup hndV]
        exact Finset.card_le_card fun w hw =>
          List.mem_toFinset.mpr (hp.2.2.2.1 w (List.mem_toFinset.mp hw))
      classical
      let P (l : ℕ) : Prop := ∃ p a b, p.length = l ∧ IsSimplePath V edges p a b
      obtain ⟨l0, p0, hp0l, hp0_2, a0, b0, hp0_sp⟩ := hex_p
      have hl0_le : l0 ≤ V.length := hp0l ▸ hlen_le p0 a0 b0 hp0_sp
      set Lmax := Nat.findGreatest P V.length
      have hLmax_ge : l0 ≤ Lmax := Nat.le_findGreatest hl0_le ⟨p0, a0, b0, hp0l, hp0_sp⟩
      have hLmax_P : P Lmax :=
        Nat.findGreatest_spec hl0_le ⟨p0, a0, b0, hp0l, hp0_sp⟩
      obtain ⟨p, a, b, hp_len, hp_sp⟩ := hLmax_P
      have hp_2 : 2 ≤ p.length := by omega
      have hb_mem_p : b ∈ p := by
        have hne : p ≠ [] := fun h => by simp [h] at hp_2
        have h1 := List.getLast?_eq_some_getLast hne
        rw [hp_sp.2.2.1, Option.some.injEq] at h1
        rw [h1]; exact List.getLast_mem hne
      have hb_mem_V : b ∈ V := hp_sp.2.2.2.1 b hb_mem_p
      have hb_deg : 2 ≤ (E.filter fun e => e.1 == b || e.2 == b).length := hall_deg2 b hb_mem_V
      -- Let `prev := p[p.length - 2]` be the predecessor of `b` on `p`.
      set prev := p[p.length - 2]'(by omega)
      have hb_last : p[p.length - 1]'(by omega) = b := by
        have hne : p ≠ [] := fun h => by simp [h] at hp_2
        have h1 := List.getLast?_eq_some_getLast hne
        rw [hp_sp.2.2.1, Option.some.injEq] at h1
        rw [← List.getLast_eq_getElem hne, h1]
      have hndE : E.Nodup := by
        rw [List.nodup_iff_injective_getElem]
        intro ⟨i, hi⟩ ⟨j, hj⟩ heq
        by_contra hne
        have hs := hsimple i hi j hj (fun h => hne (Fin.ext h))
        dsimp only at heq; rw [heq] at hs; simp [sameUnorderedPair] at hs
      -- At least one edge incident to `b` has other endpoint `c ≠ prev`!
      set incB := E.filter fun e => e.1 == b || e.2 == b
      have hinc_nd : incB.Nodup := hndE.filter _
      have hex_other : ∃ e ∈ incB, (if e.1 == b then e.2 else e.1) ≠ prev := by
        by_contra hall_prev
        push Not at hall_prev
        have h0_lt : 0 < incB.length := by omega
        have h1_lt : 1 < incB.length := by omega
        set e0 := incB[0]'h0_lt
        set e1 := incB[1]'h1_lt
        have he0_ne_e1 : e0 ≠ e1 := fun heq => by
          have h01 : (0 : ℕ) = 1 := congrArg Fin.val (List.nodup_iff_injective_getElem.mp hinc_nd
            (a₁ := ⟨0, h0_lt⟩) (a₂ := ⟨1, h1_lt⟩) heq)
          omega
        have he0_m : e0 ∈ incB := List.getElem_mem h0_lt
        have he1_m : e1 ∈ incB := List.getElem_mem h1_lt
        have hs0 := hall_prev e0 he0_m
        have hs1 := hall_prev e1 he1_m
        have hb0 := (List.mem_filter.mp he0_m).2
        have hb1 := (List.mem_filter.mp he1_m).2
        have hsame : sameUnorderedPair e0.1 e0.2 e1.1 e1.2 = true := by
          simp only [Bool.or_eq_true, beq_iff_eq] at hb0 hb1
          rcases hb0 with hb0 | hb0 <;> rcases hb1 with hb1 | hb1
          · simp only [hb0, beq_self_eq_true, ↓reduceIte] at hs0
            simp only [hb1, beq_self_eq_true, ↓reduceIte] at hs1
            simp [sameUnorderedPair, hb0, hb1, hs0, hs1]
          · simp only [hb0, beq_self_eq_true, ↓reduceIte] at hs0
            have hne1 := (hsub e1 (List.mem_filter.mp he1_m).1).2.2
            simp only [beq_false_of_ne (hb1 ▸ hne1), Bool.false_eq_true, ↓reduceIte] at hs1
            simp [sameUnorderedPair, hb0, hb1, hs0, hs1]
          · have hne0 := (hsub e0 (List.mem_filter.mp he0_m).1).2.2
            simp only [beq_false_of_ne (hb0 ▸ hne0), Bool.false_eq_true, ↓reduceIte] at hs0
            simp only [hb1, beq_self_eq_true, ↓reduceIte] at hs1
            simp [sameUnorderedPair, hb0, hb1, hs0, hs1]
          · have hne0 := (hsub e0 (List.mem_filter.mp he0_m).1).2.2
            have hne1 := (hsub e1 (List.mem_filter.mp he1_m).1).2.2
            simp only [beq_false_of_ne (hb0 ▸ hne0), Bool.false_eq_true, ↓reduceIte] at hs0
            simp only [beq_false_of_ne (hb1 ▸ hne1), Bool.false_eq_true, ↓reduceIte] at hs1
            simp [sameUnorderedPair, hb0, hb1, hs0, hs1]
        obtain ⟨i0, hi0, hi0_eq⟩ := List.mem_iff_getElem.mp (List.mem_filter.mp he0_m).1
        obtain ⟨i1, hi1, hi1_eq⟩ := List.mem_iff_getElem.mp (List.mem_filter.mp he1_m).1
        have hi01 : i0 ≠ i1 := fun h => he0_ne_e1 (by subst h; exact hi0_eq.symm.trans hi1_eq)
        have hff := hsimple i0 hi0 i1 hi1 hi01
        rw [hi0_eq, hi1_eq, hsame] at hff; cases hff
      obtain ⟨e, he_inc, hc_ne_prev⟩ := hex_other
      set c := if e.1 == b then e.2 else e.1
      have he_E : e ∈ E := (List.mem_filter.mp he_inc).1
      have he_b : e.1 = b ∨ e.2 = b := by
        simpa [Bool.or_eq_true, beq_iff_eq] using (List.mem_filter.mp he_inc).2
      have hc_V : c ∈ V := by
        dsimp only [c]; split_ifs
        · exact (hsub e he_E).2.1
        · exact (hsub e he_E).1
      have hc_ne_b : c ≠ b := by
        have hne := (hsub e he_E).2.2
        dsimp only [c]; split_ifs with h1
        · rw [beq_iff_eq] at h1; exact h1 ▸ hne.symm
        · simp only [beq_iff_eq] at h1; exact h1
      have he_ends : (e.1 = b ∧ e.2 = c) ∨ (e.1 = c ∧ e.2 = b) := by
        rcases he_b with h1 | h2
        · left; refine ⟨h1, ?_⟩; simp [c, h1]
        · right; refine ⟨?_, h2⟩
          have hne := (hsub e he_E).2.2
          simp [c, beq_false_of_ne (h2 ▸ hne)]
      by_cases hc_in : c ∈ p
      · -- `c ∈ p`, so the subpath of `p` from `c` to `b` avoids edge `e`!
        obtain ⟨idx, hidx_lt, hidx_eq⟩ := List.mem_iff_getElem.mp hc_in
        have hidx_ne_last : idx ≠ p.length - 1 := fun h => by
          subst h; exact hc_ne_b (hidx_eq.symm.trans hb_last)
        have hidx_ne_prev : idx ≠ p.length - 2 := fun h => by
          subst h; exact hc_ne_prev hidx_eq.symm
        obtain ⟨ie, hie, hie_eq⟩ := List.mem_iff_getElem.mp he_E
        let q := p.drop idx
        have hq_nd : q.Nodup := hp_sp.1.sublist (List.drop_sublist _ _)
        have hq_head : q.head? = some c := by
          simp [q, List.drop_eq_getElem_cons hidx_lt, hidx_eq]
        have hq_last : q.getLast? = some b := by
          have hne : q ≠ [] := fun h => by
            have := congrArg List.length h; simp [q] at this; omega
          have hsp := (List.take_append_drop idx p).symm
          have hl := hp_sp.2.2.1
          rw [hsp, List.getLast?_append_of_ne_nil _ hne] at hl; exact hl
        have hq_adj : ∀ uv ∈ pathAdjPairs q,
            hasEdge ((E.eraseIdx ie).map fun f => (f.1, (f.2, true))) uv.1 uv.2 = true := by
          intro uv huv
          have hpa_idx : ∀ (l : List ℕ) (uv : ℕ × ℕ), uv ∈ pathAdjPairs l →
              ∃ m, ∃ (hm : m + 1 < l.length), l[m] = uv.1 ∧ l[m + 1] = uv.2 := by
            intro l
            induction l with
            | nil => intro uv h; simp at h
            | cons x r ihr =>
              cases r with
              | nil => intro uv h; simp at h
              | cons y s =>
                intro uv h
                simp only [pathAdjPairs_cons_cons, List.mem_cons] at h
                rcases h with rfl | h
                · exact ⟨0, by simp, rfl, rfl⟩
                · obtain ⟨m, hm, h1, h2⟩ := ihr uv h
                  exact ⟨m + 1, by simpa using hm, h1, h2⟩
          obtain ⟨m, hm, hm1, hm2⟩ := hpa_idx q uv huv
          rw [List.length_drop] at hm
          rw [List.getElem_drop] at hm1 hm2
          have hpm_lt : idx + m + 1 < p.length := by omega
          have hm2' : p[idx + m + 1]'hpm_lt = uv.2 := by simpa only [Nat.add_assoc] using hm2
          have huv_in_p : uv ∈ pathAdjPairs p := by
            have haux : ∀ (l : List ℕ) (r : ℕ) (hr : r + 1 < l.length),
                (l[r], l[r + 1]) ∈ pathAdjPairs l := by
              intro l; induction l with
              | nil => intro r hr; simp at hr
              | cons x t iht =>
                cases t with
                | nil => intro r hr; simp at hr
                | cons y s =>
                  intro r hr; cases r with
                  | zero => simp
                  | succ r => exact List.mem_cons_of_mem _ (iht r (by simpa using hr))
            have := haux p (idx + m) hpm_lt
            rwa [hm1, hm2'] at this
          have hadj_all := hp_sp.2.2.2.2 uv huv_in_p
          rw [hasEdge_iff] at hadj_all ⊢
          obtain ⟨we, hw_m, hw_end⟩ := hadj_all
          obtain ⟨f, hf_E, rfl⟩ := List.mem_map.mp hw_m
          refine ⟨(f.1, (f.2, true)), List.mem_map.mpr ⟨f, ?_, rfl⟩, hw_end⟩
          have hf_ne_e : f ≠ e := by
            intro hfeq; subst hfeq
            dsimp only at hw_end
            have hpair : (uv.1 = b ∧ uv.2 = c) ∨ (uv.1 = c ∧ uv.2 = b) := by
              rcases hw_end with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases he_ends with ⟨g1, g2⟩ | ⟨g1, g2⟩
              · left; exact ⟨h1.symm.trans g1, h2.symm.trans g2⟩
              · right; exact ⟨h1.symm.trans g1, h2.symm.trans g2⟩
              · right; exact ⟨h2.symm.trans g2, h1.symm.trans g1⟩
              · left; exact ⟨h2.symm.trans g2, h1.symm.trans g1⟩
            rcases hpair with ⟨hu_b, hv_c⟩ | ⟨hu_c, hv_b⟩
            · have heq_b : idx + m = p.length - 1 := congrArg Fin.val
                (List.nodup_iff_injective_getElem.mp hp_sp.1
                  (a₁ := ⟨idx + m, by omega⟩) (a₂ := ⟨p.length - 1, by omega⟩)
                  (hm1.trans (hu_b.trans hb_last.symm)))
              omega
            · have heq_b : idx + m + 1 = p.length - 1 := congrArg Fin.val
                (List.nodup_iff_injective_getElem.mp hp_sp.1
                  (a₁ := ⟨idx + m + 1, hpm_lt⟩) (a₂ := ⟨p.length - 1, by omega⟩)
                  (hm2'.trans (hv_b.trans hb_last.symm)))
              have heq_c : idx + m = idx := congrArg Fin.val
                (List.nodup_iff_injective_getElem.mp hp_sp.1
                  (a₁ := ⟨idx + m, by omega⟩) (a₂ := ⟨idx, hidx_lt⟩)
                  (hm1.trans (hu_c.trans hidx_eq.symm)))
              omega
          obtain ⟨j0, hj0, hj0_eq⟩ := List.mem_iff_getElem.mp hf_E
          have hj0_ne : j0 ≠ ie := fun h => hf_ne_e (by subst h; exact hj0_eq.symm.trans hie_eq)
          rw [← hj0_eq]
          exact mem_eraseIdx_of_getElem_ne hj0 hj0_ne
        have hq_sp : IsSimplePath V ((E.eraseIdx ie).map fun f => (f.1, (f.2, true))) q c b :=
          ⟨hq_nd, hq_head, hq_last, fun v hv => hp_sp.2.2.2.1 v (List.mem_of_mem_drop hv), hq_adj⟩
        rcases he_ends with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact hno ie hie q.reverse (by rw [hie_eq, h1, h2]; exact hq_sp.reverse)
        · exact hno ie hie q (by rw [hie_eq, h1, h2]; exact hq_sp)
      · -- `c ∉ p`, so `p ++ [c]` is a strictly longer simple path, contradicting `Lmax`!
        have hp_c_sp : IsSimplePath V edges (p ++ [c]) a c := by
          have hstep : IsSimplePath V edges [b, c] b c := by
            refine ⟨by simp [hc_ne_b.symm], rfl, rfl, fun v hv => ?_, fun uv huv => ?_⟩
            · simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
              rcases hv with rfl | rfl <;> assumption
            · simp only [pathAdjPairs_cons_cons, pathAdjPairs_singleton, List.mem_singleton] at huv
              subst huv
              rw [hasEdge_iff]
              exact ⟨(e.1, (e.2, true)), List.mem_map.mpr ⟨e, he_E, rfl⟩,
                he_ends.imp (fun h => ⟨h.1, h.2⟩) (fun h => ⟨h.1, h.2⟩)⟩
          simpa using hp_sp.append hstep fun v hv1 hv2 => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hv2
            rcases hv2 with rfl | rfl
            · rfl
            · exact absurd hv1 hc_in
        have hle_V : (p ++ [c]).length ≤ V.length := hlen_le _ _ _ hp_c_sp
        have hle_max : (p ++ [c]).length ≤ Lmax :=
          Nat.le_findGreatest hle_V ⟨p ++ [c], a, c, rfl, hp_c_sp⟩
        simp only [List.length_append, List.length_singleton, hp_len] at hle_max
        omega
    obtain ⟨v, hv_mem, hdeg_v⟩ := hex_deg1
    let V' := V.filter fun w => w != v
    have hV'_len : V'.length = k := by
      have hcnt : (V.filter (· == v)).length = 1 := by
        rw [← List.count_eq_length_filter, List.Nodup.count hndV]; simp [hv_mem]
      have hp := length_filter_add_not (fun w => w != v) V
      have hn : V.filter (fun w => !(w != v)) = V.filter (· == v) := by
        congr 1; funext w; simp only [_root_.bne, Bool.not_not]
      rw [hn, hcnt] at hp
      change (V.filter fun w => w != v).length = k
      omega
    let E' := E.filter fun e => !(e.1 == v || e.2 == v)
    have hE'_len : V'.length < E'.length := by
      have hp := length_filter_add_not (fun e : ℕ × ℕ => !(e.1 == v || e.2 == v)) E
      have hn : E.filter (fun e => !(!(e.1 == v || e.2 == v))) =
          E.filter fun e => e.1 == v || e.2 == v := by
        congr 1; funext e; simp only [Bool.not_not]
      rw [hn] at hp
      change V'.length < (E.filter fun e => !(e.1 == v || e.2 == v)).length
      omega
    have hsub' : ∀ e ∈ E', e.1 ∈ V' ∧ e.2 ∈ V' ∧ e.1 ≠ e.2 := by
      intro e he
      obtain ⟨heE, hev⟩ := List.mem_filter.mp he
      obtain ⟨h1, h2, hne⟩ := hsub e heE
      simp only [Bool.not_eq_true', Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hev
      exact ⟨List.mem_filter.mpr ⟨h1, by simp [hev.1]⟩,
        List.mem_filter.mpr ⟨h2, by simp [hev.2]⟩, hne⟩
    have hndE : E.Nodup := by
      rw [List.nodup_iff_injective_getElem]
      intro ⟨i, hi⟩ ⟨j, hj⟩ heq
      by_contra hne
      have hs := hsimple i hi j hj (fun h => hne (Fin.ext h))
      dsimp only at heq; rw [heq] at hs; simp [sameUnorderedPair] at hs
    have hsimple' : ∀ i (hi : i < E'.length) j (hj : j < E'.length), i ≠ j →
        sameUnorderedPair E'[i].1 E'[i].2 E'[j].1 E'[j].2 = false := by
      have hndE' : E'.Nodup := hndE.filter _
      intro i hi j hj hij
      have hne_el : E'[i] ≠ E'[j] := fun heq => hij (congrArg Fin.val
        (List.nodup_iff_injective_getElem.mp hndE' (a₁ := ⟨i, hi⟩) (a₂ := ⟨j, hj⟩) heq))
      obtain ⟨i0, hi0, hi0_eq⟩ :=
        List.mem_iff_getElem.mp (List.mem_filter.mp (List.getElem_mem hi)).1
      obtain ⟨j0, hj0, hj0_eq⟩ :=
        List.mem_iff_getElem.mp (List.mem_filter.mp (List.getElem_mem hj)).1
      have hij0 : i0 ≠ j0 := fun h => hne_el (by subst h; exact hi0_eq.symm.trans hj0_eq)
      rw [← hi0_eq, ← hj0_eq]
      exact hsimple i0 hi0 j0 hj0 hij0
    obtain ⟨i', hi', path, hpath⟩ := ih V' hV'_len (hndV.filter _) E' hsub' hsimple' hE'_len
    have hei'_mem : E'[i'] ∈ E := (List.mem_filter.mp (List.getElem_mem hi')).1
    obtain ⟨i0, hi0, hi0_eq⟩ := List.mem_iff_getElem.mp hei'_mem
    refine hno i0 hi0 path ⟨hpath.1, hpath.2.1.trans (by rw [hi0_eq]),
      hpath.2.2.1.trans (by rw [hi0_eq]),
      fun w hw => (List.mem_filter.mp (hpath.2.2.2.1 w hw)).1, fun uv huv => ?_⟩
    have hadj := hpath.2.2.2.2 uv huv
    rw [hasEdge_iff] at hadj ⊢
    obtain ⟨we, hw_mem, hw_end⟩ := hadj
    obtain ⟨e, he_er, rfl⟩ := List.mem_map.mp hw_mem
    refine ⟨(e.1, (e.2, true)), List.mem_map.mpr ⟨e, ?_, rfl⟩, hw_end⟩
    have he_mem_E' : e ∈ E' := List.mem_of_mem_eraseIdx he_er
    have he_ne : e ≠ E[i0] := by
      intro heq
      rw [hi0_eq] at heq
      have hndE' : E'.Nodup := hndE.filter _
      obtain ⟨k, hk, hk_eq⟩ := List.mem_iff_getElem.mp (heq ▸ he_er)
      have hlen_er : (E'.eraseIdx i').length = E'.length - 1 := List.length_eraseIdx_of_lt hi'
      have hk_lt : k < E'.length - 1 := hlen_er ▸ hk
      rw [List.getElem_eraseIdx] at hk_eq
      split_ifs at hk_eq with hki
      · have hk1 : k < E'.length := by omega
        have hEq : k = i' := congrArg Fin.val (List.nodup_iff_injective_getElem.mp hndE'
          (a₁ := ⟨k, hk1⟩) (a₂ := ⟨i', hi'⟩) hk_eq)
        omega
      · have hk1 : k + 1 < E'.length := by omega
        have hEq : k + 1 = i' := congrArg Fin.val (List.nodup_iff_injective_getElem.mp hndE'
          (a₁ := ⟨k + 1, hk1⟩) (a₂ := ⟨i', hi'⟩) hk_eq)
        omega
    obtain ⟨m, hm, hm_eq⟩ := List.mem_iff_getElem.mp (List.mem_filter.mp he_mem_E').1
    have hmi0 : m ≠ i0 := fun h => he_ne (by subst h; exact hm_eq.symm)
    rw [← hm_eq]
    exact mem_eraseIdx_of_getElem_ne hm hmi0

private theorem nc2FinishAssign_avoids {c : MultiBooleanCircuit} {st : NC2State}
    (hinv : NC2Inv c st) (hfix_step : nc2Step st = st) :
    AvoidsRange c.2.2 Boolean.interpretation (boolListOfAssign c.2.1 (nc2FinishAssign st)) := by
  obtain ⟨hflen, hnd_a, hg_bnd, hg_ev, hout_lt, hnd_o, hsound, hcnt⟩ := hinv
  refine ⟨length_boolListOfAssign _ _, fun x hx => ?_⟩
  have hget : ∀ (j : Fin c.2.1),
      c.2.2.eval Boolean.interpretation x j =
        ((nc2FinishAssign st).find? fun p => p.1 == j.val).elim false Prod.snd := by
    intro j
    have h1 := congrArg (fun l => l.getD j.val false) hx
    rw [List.getD_eq_getElem _ _ (by simp [j.isLt]), List.getElem_ofFn,
      List.getD_eq_getElem _ _ (by simp [j.isLt]), getElem_boolListOfAssign j.isLt] at h1
    exact h1
  have hcons_assign : ∀ (assign : List (ℕ × Bool)),
      (∀ p ∈ assign, p.1 < c.2.1) →
      (∀ p ∈ assign, ∀ q ∈ assign, p.1 = q.1 → p.2 = q.2) →
      (∀ j : Fin c.2.1, c.2.2.eval Boolean.interpretation x j =
        (assign.find? fun p => p.1 == j.val).elim false Prod.snd) →
      ∀ p ∈ assign, ∀ hp : p.1 < c.2.1,
        c.2.2.eval Boolean.interpretation x ⟨p.1, hp⟩ = p.2 := by
    intro assign _ huniq hge p hp hp_lt
    rw [hge ⟨p.1, hp_lt⟩]
    cases hf : assign.find? fun q => q.1 == p.1 with
    | none =>
      have := List.find?_eq_none.mp hf p hp
      simp at this
    | some q =>
      have hq_m := List.mem_of_find?_eq_some hf
      have hq_eq : q.1 = p.1 := beq_iff_eq.mp (by simpa using List.find?_some hf)
      simp only [Option.elim_some]
      exact huniq q hq_m p hp hq_eq
  unfold nc2FinishAssign at hget
  dsimp only at hget
  by_cases hdone : st.2.2 = true
  · simp only [hdone, ↓reduceIte] at hget
    have hout_ok : ∀ p ∈ st.2.1, ∀ hp : p.1 < c.2.1,
        c.2.2.eval Boolean.interpretation x ⟨p.1, hp⟩ = p.2 :=
      hcons_assign st.2.1 hout_lt (fun p hp q hq heq => by
        obtain ⟨i1, hi1, hi1_eq⟩ := List.mem_iff_getElem.mp hp
        obtain ⟨i2, hi2, hi2_eq⟩ := List.mem_iff_getElem.mp hq
        have hmap_eq : (st.2.1.map Prod.fst)[i1]'(by simpa using hi1) =
            (st.2.1.map Prod.fst)[i2]'(by simpa using hi2) := by
          simp [hi1_eq, hi2_eq, heq]
        have hi12 : i1 = i2 := congrArg Fin.val (List.nodup_iff_injective_getElem.mp hnd_o
          (a₁ := ⟨i1, by simpa using hi1⟩) (a₂ := ⟨i2, by simpa using hi2⟩) hmap_eq)
        have hpq : p = q := by subst hi12; exact hi1_eq.symm.trans hi2_eq
        exact congrArg Prod.snd hpq) hget
    exact (hsound x hout_ok).1 hdone
  · have hdoneF : st.2.2 = false := Bool.eq_false_iff.mpr hdone
    simp only [hdoneF, Bool.false_eq_true, ↓reduceIte] at hget
    have hno_unr : ∀ g ∈ st.1.2, gateUnreachable st.1.1 g = none := by
      intro g hg
      by_contra hne
      have his : (gateUnreachable st.1.1 g).isSome = true := Option.isSome_iff_ne_none.mpr hne
      have hne_find : (st.1.2.find? fun h => (gateUnreachable st.1.1 h).isSome) ≠ none := fun h =>
        absurd his (by simpa using List.find?_eq_none.mp h g hg)
      obtain ⟨g0, hg0⟩ := Option.ne_none_iff_exists'.mp hne_find
      have hst' := congrArg (fun s => s.2.2) hfix_step
      unfold nc2Step at hst'
      simp only [hdoneF, Bool.false_eq_true, ↓reduceIte, hg0] at hst'
      cases hst'
    have hno_frc : ∀ g ∈ st.1.2, gateForcing st.1.1 g = none := by
      intro g hg
      by_contra hne
      have his : (gateForcing st.1.1 g).isSome = true := Option.isSome_iff_ne_none.mpr hne
      have h1 : (st.1.2.find? fun h => (gateUnreachable st.1.1 h).isSome) = none :=
        List.find?_eq_none.mpr fun h hh => by simp [hno_unr h hh]
      have hne_find : (st.1.2.find? fun h => (gateForcing st.1.1 h).isSome) ≠ none := fun h =>
        absurd his (by simpa using List.find?_eq_none.mp h g hg)
      obtain ⟨g0, hg0⟩ := Option.ne_none_iff_exists'.mp hne_find
      have hst' := congrArg (fun s => s.1.2.length) hfix_step
      unfold nc2Step at hst'
      simp only [hdoneF, Bool.false_eq_true, ↓reduceIte, h1, hg0] at hst'
      have hg0_mem : g0 ∈ st.1.2 := List.mem_of_find?_eq_some hg0
      have hlt : (st.1.2.filter fun h => h.1.1 != g0.1.1).length < st.1.2.length :=
        List.length_filter_lt_length_iff_exists.mpr ⟨g0, hg0_mem, by simp⟩
      omega
    have hall_xor : ∀ g ∈ st.1.2, g.1.2.1 ≠ g.1.2.2 ∧
        st.1.1.getD g.1.2.1 none = none ∧ st.1.1.getD g.1.2.2 none = none ∧
        (g.2 = ((false, true), (true, false)) ∨ g.2 = ((true, false), (false, true))) :=
      fun g hg => tt2_xor_or_xnor_of_no_elim st.1.1 g (hno_unr g hg) (hno_frc g hg)
    have huniq_out : ∀ p ∈ st.2.1, ∀ q ∈ st.2.1, p.1 = q.1 → p.2 = q.2 := by
      intro p hp q hq heq
      obtain ⟨i1, hi1, hi1_eq⟩ := List.mem_iff_getElem.mp hp
      obtain ⟨i2, hi2, hi2_eq⟩ := List.mem_iff_getElem.mp hq
      have hmap_eq : (st.2.1.map Prod.fst)[i1]'(by simpa using hi1) =
          (st.2.1.map Prod.fst)[i2]'(by simpa using hi2) := by simp [hi1_eq, hi2_eq, heq]
      have hi12 : i1 = i2 := congrArg Fin.val (List.nodup_iff_injective_getElem.mp hnd_o
        (a₁ := ⟨i1, by simpa using hi1⟩) (a₂ := ⟨i2, by simpa using hi2⟩) hmap_eq)
      exact congrArg Prod.snd (by subst hi12; exact hi1_eq.symm.trans hi2_eq)
    set parOpt := st.1.2.findSome? fun g₁ =>
      (st.1.2.find? fun g₂ =>
        g₁.1.1 != g₂.1.1 &&
          sameUnorderedPair g₁.1.2.1 g₁.1.2.2 g₂.1.2.1 g₂.1.2.2).map fun g₂ => (g₁, g₂)
    cases hpar : parOpt with
    | some gp =>
      rcases gp with ⟨g₁, g₂⟩
      rw [hpar] at hget
      dsimp only at hget
      obtain ⟨g₁', hg₁'_mem, hmap_eq⟩ := List.exists_of_findSome?_eq_some hpar
      obtain ⟨g₂', hg₂'_find, hpair_eq⟩ := Option.map_eq_some_iff.mp hmap_eq
      rcases Prod.mk.inj hpair_eq with ⟨rfl, rfl⟩
      have hg₂_mem : g₂' ∈ st.1.2 := List.mem_of_find?_eq_some hg₂'_find
      have hcond2 := List.find?_some hg₂'_find
      simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hcond2
      obtain ⟨hg12_ne, hsame12⟩ := hcond2
      obtain ⟨hj1, hu1, hv1, hd1⟩ := hg_bnd g₁' hg₁'_mem
      obtain ⟨hj2, hu2, hv2, hd2⟩ := hg_bnd g₂' hg₂_mem
      obtain ⟨_, _, _, hxor1⟩ := hall_xor g₁' hg₁'_mem
      obtain ⟨_, _, _, hxor2⟩ := hall_xor g₂' hg₂_mem
      have hvals_eq : ∀ b₁ b₂ : Bool,
          (c.2.2.eval Boolean.interpretation x ⟨g₁'.1.1, hj1⟩ = b₁ ∧
            c.2.2.eval Boolean.interpretation x ⟨g₂'.1.1, hj2⟩ = b₂) →
          (b₁ = false ∧ b₂ = true ∧ g₁'.2.1.1 = g₂'.2.1.1 ∨
            b₁ = false ∧ b₂ = false ∧ g₁'.2.1.1 ≠ g₂'.2.1.1) → False := by
        rintro b₁ b₂ ⟨he1, he2⟩ hcas
        rw [hg_ev g₁' hg₁'_mem hj1 hu1 hv1 x] at he1
        rw [hg_ev g₂' hg₂_mem hj2 hu2 hv2 x] at he2
        simp only [sameUnorderedPair, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hsame12
        have heq_in : (x ⟨g₁'.1.2.1, hu1⟩ = x ⟨g₂'.1.2.1, hu2⟩ ∧
            x ⟨g₁'.1.2.2, hv1⟩ = x ⟨g₂'.1.2.2, hv2⟩) ∨
            (x ⟨g₁'.1.2.1, hu1⟩ = x ⟨g₂'.1.2.2, hv2⟩ ∧
            x ⟨g₁'.1.2.2, hv1⟩ = x ⟨g₂'.1.2.1, hu2⟩) := by
          rcases hsame12 with ⟨ha, hb⟩ | ⟨ha, hb⟩
          · left; exact ⟨congrArg x (Fin.ext ha), congrArg x (Fin.ext hb)⟩
          · right; exact ⟨congrArg x (Fin.ext ha), congrArg x (Fin.ext hb)⟩
        rcases hcas with ⟨rfl, rfl, hpol⟩ | ⟨rfl, rfl, hpol⟩ <;>
          rcases hxor1 with hx1 | hx1 <;> rcases hxor2 with hx2 | hx2 <;>
          rw [hx1] at he1 hpol <;> rw [hx2] at he2 hpol <;>
          rcases heq_in with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;>
          rw [ha, hb] at he1 <;>
          cases hx1v : x ⟨g₂'.1.2.1, hu2⟩ <;> cases hx2v : x ⟨g₂'.1.2.2, hv2⟩ <;>
          rw [hx1v, hx2v] at he1 he2 <;>
          simp [evalTT2] at he1 he2 hpol
      have hok_pair (b₁ b₂ : Bool)
          (hge : ∀ j : Fin c.2.1, c.2.2.eval Boolean.interpretation x j =
            (((g₁'.1.1, b₁) :: (g₂'.1.1, b₂) :: st.2.1).find? fun p => p.1 == j.val).elim false
              Prod.snd) :
          c.2.2.eval Boolean.interpretation x ⟨g₁'.1.1, hj1⟩ = b₁ ∧
            c.2.2.eval Boolean.interpretation x ⟨g₂'.1.1, hj2⟩ = b₂ := by
        have hok := hcons_assign ((g₁'.1.1, b₁) :: (g₂'.1.1, b₂) :: st.2.1)
          (fun p hp => by
            simp only [List.mem_cons] at hp
            rcases hp with rfl | rfl | hp
            · exact hj1
            · exact hj2
            · exact hout_lt p hp)
          (fun p hp q hq heq => by
            simp only [List.mem_cons] at hp hq
            rcases hp with rfl | rfl | hp <;> rcases hq with rfl | rfl | hq <;>
              first | rfl | exact absurd heq hg12_ne | exact absurd heq.symm hg12_ne |
                exact absurd heq.symm (hd1 q hq) | exact absurd heq.symm (hd2 q hq) |
                exact absurd heq (hd1 p hp) | exact absurd heq (hd2 p hp) |
                exact huniq_out p hp q hq heq) hge
        exact ⟨hok _ List.mem_cons_self hj1, hok _ (List.mem_cons_of_mem _ List.mem_cons_self) hj2⟩
      by_cases hpol : g₁'.2.1.1 = g₂'.2.1.1
      · simp only [hpol, beq_self_eq_true, ↓reduceIte] at hget
        exact hvals_eq false true (hok_pair false true hget) (Or.inl ⟨rfl, rfl, hpol⟩)
      · simp only [beq_false_of_ne hpol, Bool.false_eq_true, ↓reduceIte] at hget
        exact hvals_eq false false (hok_pair false false hget) (Or.inr ⟨rfl, rfl, hpol⟩)
    | none =>
      rw [hpar] at hget
      dsimp only at hget
      set freeVerts := (List.range st.1.1.length).filter fun i => (st.1.1.getD i none).isNone
      have hnd_fv : freeVerts.Nodup := List.nodup_range.filter _
      have hfv_lt : freeVerts.length < st.1.2.length := by
        simpa [freeVerts, hflen] using hcnt hdone
      have hno_par : ∀ g₁ ∈ st.1.2, ∀ g₂ ∈ st.1.2, g₁.1.1 ≠ g₂.1.1 →
          sameUnorderedPair g₁.1.2.1 g₁.1.2.2 g₂.1.2.1 g₂.1.2.2 = false := by
        intro g₁ hg₁ g₂ hg₂ hne
        have h1 := List.findSome?_eq_none_iff.mp hpar g₁ hg₁
        simp only [Option.map_eq_none_iff, List.find?_eq_none] at h1
        have h2 := h1 g₂ hg₂
        simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, not_and] at h2
        exact Bool.eq_false_iff.mpr (h2 hne)
      let E := st.1.2.map fun g => g.1.2
      have hE_sub : ∀ e ∈ E, e.1 ∈ freeVerts ∧ e.2 ∈ freeVerts ∧ e.1 ≠ e.2 := by
        intro e he
        obtain ⟨g, hg, rfl⟩ := List.mem_map.mp he
        obtain ⟨_, hu, hv, _⟩ := hg_bnd g hg
        obtain ⟨hne, hun, hvn, _⟩ := hall_xor g hg
        exact ⟨List.mem_filter.mpr ⟨List.mem_range.mpr (by omega), by rw [hun]; rfl⟩,
          List.mem_filter.mpr ⟨List.mem_range.mpr (by omega), by rw [hvn]; rfl⟩, hne⟩
      have hE_simple : ∀ i (hi : i < E.length) j (hj : j < E.length), i ≠ j →
          sameUnorderedPair E[i].1 E[i].2 E[j].1 E[j].2 = false := by
        intro i hi j hj hij
        have hi' : i < st.1.2.length := by simpa [E] using hi
        have hj' : j < st.1.2.length := by simpa [E] using hj
        have hne_id : st.1.2[i].1.1 ≠ st.1.2[j].1.1 := fun heq => hij (congrArg Fin.val
          (List.nodup_iff_injective_getElem.mp hnd_a
            (a₁ := ⟨i, by simpa using hi'⟩) (a₂ := ⟨j, by simpa using hj'⟩) (by simpa using heq)))
        simpa [E] using hno_par st.1.2[i] (List.getElem_mem hi') st.1.2[j] (List.getElem_mem hj')
          hne_id
      obtain ⟨i0, hi0, path0, hpath0⟩ := exists_cycle_edge_of_lt hnd_fv hE_sub hE_simple
        (by simpa [E] using hfv_lt)
      have hi0' : i0 < st.1.2.length := by simpa [E] using hi0
      set g0 := st.1.2[i0]'hi0'
      have hpath0_rest : IsSimplePath freeVerts
          ((st.1.2.filter fun h => h.1.1 != g0.1.1).map fun h => (h.1.2.1, (h.1.2.2, true)))
          path0 g0.1.2.1 g0.1.2.2 := by
        have hg0_e : E[i0] = g0.1.2 := by simp [E, g0]
        refine ⟨hpath0.1, by simpa [hg0_e] using hpath0.2.1, by simpa [hg0_e] using hpath0.2.2.1,
          hpath0.2.2.2.1, fun uv huv => ?_⟩
        have hadj := hpath0.2.2.2.2 uv huv
        rw [hasEdge_iff] at hadj ⊢
        obtain ⟨we, hw_m, hw_end⟩ := hadj
        obtain ⟨e, he_er, rfl⟩ := List.mem_map.mp hw_m
        have he_ne_i0 : ∃ j, ∃ (hj : j < st.1.2.length), j ≠ i0 ∧ st.1.2[j].1.2 = e := by
          obtain ⟨k, hk_lt, hk_eq⟩ := List.mem_iff_getElem.mp he_er
          have hElen : E.length = st.1.2.length := List.length_map _
          rw [List.length_eraseIdx_of_lt hi0] at hk_lt
          rw [List.getElem_eraseIdx] at hk_eq
          split_ifs at hk_eq with hki
          · exact ⟨k, by omega, by omega, by simpa [E] using hk_eq⟩
          · exact ⟨k + 1, by omega, by omega, by simpa [E] using hk_eq⟩
        obtain ⟨j, hj, hji, hje⟩ := he_ne_i0
        have hne_id : st.1.2[j].1.1 ≠ g0.1.1 := fun heq => hji (congrArg Fin.val
          (List.nodup_iff_injective_getElem.mp hnd_a
            (a₁ := ⟨j, by simpa using hj⟩) (a₂ := ⟨i0, by simpa using hi0'⟩)
            (by simpa [g0] using heq)))
        refine ⟨(e.1, (e.2, true)), List.mem_map.mpr ⟨st.1.2[j],
          List.mem_filter.mpr ⟨List.getElem_mem hj, by simp [hne_id]⟩, by simp [hje]⟩, hw_end⟩
      have hbfs0 := bfsPath_isSome_of_path hnd_fv (sources := [g0.1.2.1]) (targets := [g0.1.2.2])
        (List.mem_singleton.mpr rfl) (List.mem_singleton.mpr rfl) hpath0_rest
      set cycOpt := st.1.2.findSome? fun g =>
        let rest := st.1.2.filter fun h => h.1.1 != g.1.1
        let edges : List WEdge := rest.map fun h => (h.1.2.1, (h.1.2.2, true))
        (bfsPath freeVerts edges [g.1.2.1] [g.1.2.2]).map fun path => (g, path)
      have hcyc_ne : cycOpt ≠ none := by
        intro hnone
        have h1 := List.findSome?_eq_none_iff.mp hnone g0 (List.getElem_mem hi0')
        obtain ⟨p0, hp0⟩ := hbfs0
        simp [hp0] at h1
      obtain ⟨⟨g0', path0'⟩, hcyc_eq⟩ := Option.ne_none_iff_exists'.mp hcyc_ne
      rw [hcyc_eq] at hget
      dsimp only at hget
      obtain ⟨g, hg'_mem, hmap_g⟩ := List.exists_of_findSome?_eq_some hcyc_eq
      obtain ⟨path, hbfs_g, hgp_eq⟩ := Option.map_eq_some_iff.mp hmap_g
      rcases Prod.mk.inj hgp_eq with ⟨rfl, rfl⟩
      obtain ⟨s, hs, t, ht, hsp, _, _⟩ := bfsPath_spec hnd_fv hbfs_g
      rw [List.mem_singleton] at hs ht; subst s; subst t
      set rest := st.1.2.filter fun h => h.1.1 != g.1.1
      set pathGates := (pathAdjPairs path).filterMap fun ab =>
        rest.find? fun h => sameUnorderedPair h.1.2.1 h.1.2.2 ab.1 ab.2
      set totalFlip := pathGates.foldl (fun acc h => acc != h.2.1.1) false
      set forcedVal := evalTT2 g.2 false totalFlip
      set pathAssign := pathGates.map fun h => (h.1.1, false)
      set finAssign := ((g.1.1, !forcedVal) :: pathAssign) ++ st.2.1
      have hpg_mem : ∀ h ∈ pathGates, h ∈ rest := fun h hh => by
        obtain ⟨ab, _, hfind⟩ := List.mem_filterMap.mp hh
        exact List.mem_of_find?_eq_some hfind
      obtain ⟨hjg, hug, hvg, hdg⟩ := hg_bnd g hg'_mem
      obtain ⟨_, _, _, hxorg⟩ := hall_xor g hg'_mem
      have hfin_ok : ∀ p ∈ finAssign, ∀ hp : p.1 < c.2.1,
          c.2.2.eval Boolean.interpretation x ⟨p.1, hp⟩ = p.2 :=
        hcons_assign finAssign
          (fun p hp => by
            simp only [finAssign, List.cons_append, List.mem_cons, List.mem_append] at hp
            rcases hp with rfl | hp | hp
            · exact hjg
            · obtain ⟨h, hh, rfl⟩ := List.mem_map.mp hp
              exact (hg_bnd h (List.mem_filter.mp (hpg_mem h hh)).1).1
            · exact hout_lt p hp)
          (fun p hp q hq heq => by
            simp only [finAssign, List.cons_append, List.mem_cons, List.mem_append] at hp hq
            rcases hp with rfl | hp | hp <;> rcases hq with rfl | hq | hq
            · rfl
            · obtain ⟨h, hh, rfl⟩ := List.mem_map.mp hq
              have hne : h.1.1 ≠ g.1.1 := by
                simpa using (List.mem_filter.mp (hpg_mem h hh)).2
              exact absurd heq.symm hne
            · exact absurd heq.symm (hdg q hq)
            · obtain ⟨h, hh, rfl⟩ := List.mem_map.mp hp
              have hne : h.1.1 ≠ g.1.1 := by
                simpa using (List.mem_filter.mp (hpg_mem h hh)).2
              exact absurd heq hne
            · obtain ⟨h1, _, rfl⟩ := List.mem_map.mp hp
              obtain ⟨h2, _, rfl⟩ := List.mem_map.mp hq; rfl
            · obtain ⟨h, hh, rfl⟩ := List.mem_map.mp hp
              exact absurd heq.symm ((hg_bnd h (List.mem_filter.mp (hpg_mem h hh)).1).2.2.2 q hq)
            · exact absurd heq (hdg p hp)
            · obtain ⟨h, hh, rfl⟩ := List.mem_map.mp hq
              exact absurd heq ((hg_bnd h (List.mem_filter.mp (hpg_mem h hh)).1).2.2.2 p hp)
            · exact huniq_out p hp q hq heq) hget
      have hpg_false : ∀ h ∈ pathGates, ∀ (hh_lt : h.1.1 < c.2.1),
          c.2.2.eval Boolean.interpretation x ⟨h.1.1, hh_lt⟩ = false := fun h hh hh_lt =>
        hfin_ok (h.1.1, false)
          (by simp only [finAssign, List.cons_append, List.mem_cons, List.mem_append, pathAssign]
              exact Or.inr (Or.inl (List.mem_map_of_mem hh))) hh_lt
      have hwalk : ∀ (l : List ℕ) (a b : ℕ) (ha : a < c.1) (hb : b < c.1),
          l.head? = some a → l.getLast? = some b →
          (∀ v ∈ l, v < c.1) →
          (∀ ab ∈ pathAdjPairs l, hasEdge (rest.map fun h => (h.1.2.1, (h.1.2.2, true)))
            ab.1 ab.2 = true) →
          (∀ ab ∈ pathAdjPairs l, ∀ h,
            (rest.find? fun h => sameUnorderedPair h.1.2.1 h.1.2.2 ab.1 ab.2) = some h →
            h ∈ pathGates) →
          ∀ init : Bool,
            let pgs := (pathAdjPairs l).filterMap fun ab =>
              rest.find? fun h => sameUnorderedPair h.1.2.1 h.1.2.2 ab.1 ab.2
            x ⟨b, hb⟩ = ((x ⟨a, ha⟩ != init) != pgs.foldl (fun acc h => acc != h.2.1.1) init) := by
        intro l
        induction l with
        | nil => intro a _ _ _ hh; simp at hh
        | cons u r ih =>
          intro a b ha hb hh hl hlt hadj hsub_pg init
          simp only [List.head?_cons, Option.some.injEq] at hh; subst hh
          cases r with
          | nil =>
            simp only [List.getLast?_singleton, Option.some.injEq] at hl; subst hl
            cases x ⟨u, ha⟩ <;> cases init <;> rfl
          | cons w s =>
            have hw_lt : w < c.1 := hlt w (by simp)
            have hab_edge := hadj (u, w) (by simp)
            rw [hasEdge_iff] at hab_edge
            obtain ⟨we, hm_e, hm_end⟩ := hab_edge
            obtain ⟨h0, hh0_rest, rfl⟩ := List.mem_map.mp hm_e
            have hsame0 : sameUnorderedPair h0.1.2.1 h0.1.2.2 u w = true := by
              rcases hm_end with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;>
                (dsimp only at e1 e2; simp [sameUnorderedPair, e1, e2])
            have hfind_ne : (rest.find? fun h => sameUnorderedPair h.1.2.1 h.1.2.2 u w) ≠ none :=
              fun hnone => absurd hsame0 (by simpa using List.find?_eq_none.mp hnone h0 hh0_rest)
            obtain ⟨h1, hh1_find⟩ := Option.ne_none_iff_exists'.mp hfind_ne
            have hh1_rest : h1 ∈ rest := List.mem_of_find?_eq_some hh1_find
            have hh1_act : h1 ∈ st.1.2 := (List.mem_filter.mp hh1_rest).1
            have hh1_same : sameUnorderedPair h1.1.2.1 h1.1.2.2 u w = true := by
              simpa using List.find?_some hh1_find
            obtain ⟨hj1, hu1, hv1, _⟩ := hg_bnd h1 hh1_act
            obtain ⟨_, _, _, hxor1⟩ := hall_xor h1 hh1_act
            have hh1_pg : h1 ∈ pathGates := hsub_pg (u, w) (by simp) h1 hh1_find
            have hh1_ev : evalTT2 h1.2 (x ⟨h1.1.2.1, hu1⟩) (x ⟨h1.1.2.2, hv1⟩) = false := by
              rw [← hg_ev h1 hh1_act hj1 hu1 hv1 x]; exact hpg_false h1 hh1_pg hj1
            have hstep_x : x ⟨w, hw_lt⟩ = (x ⟨u, ha⟩ != h1.2.1.1) := by
              have hiff :=
                (evalTT2_xor_iff hxor1 (x ⟨h1.1.2.1, hu1⟩) (x ⟨h1.1.2.2, hv1⟩)).mp hh1_ev
              simp only [sameUnorderedPair, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq]
                at hh1_same
              rcases hh1_same with ⟨e1, e2⟩ | ⟨e1, e2⟩
              · rw [show (⟨h1.1.2.1, hu1⟩ : Fin c.1) = ⟨u, ha⟩ from Fin.ext e1,
                  show (⟨h1.1.2.2, hv1⟩ : Fin c.1) = ⟨w, hw_lt⟩ from Fin.ext e2] at hiff
                exact hiff
              · rw [show (⟨h1.1.2.1, hu1⟩ : Fin c.1) = ⟨w, hw_lt⟩ from Fin.ext e1,
                  show (⟨h1.1.2.2, hv1⟩ : Fin c.1) = ⟨u, ha⟩ from Fin.ext e2] at hiff
                exact (by decide : ∀ a b d : Bool, a = (b != d) → b = (a != d)) _ _ _ hiff
            have hl' : (w :: s).getLast? = some b := by simpa [List.getLast?_cons_cons] using hl
            have hrec := ih w b hw_lt hb rfl hl' (fun v hv => hlt v (List.mem_cons_of_mem _ hv))
              (fun ab hab => hadj ab (by simp [hab]))
              (fun ab hab => hsub_pg ab (by simp [hab])) (init != h1.2.1.1)
            dsimp only at hrec ⊢
            simp only [pathAdjPairs_cons_cons, List.filterMap_cons, hh1_find, List.foldl_cons]
            rw [hrec, hstep_x]
            cases x ⟨u, ha⟩ <;> cases init <;> cases h1.2.1.1 <;>
              cases (((pathAdjPairs (w :: s)).filterMap fun ab =>
                rest.find? fun h => sameUnorderedPair h.1.2.1 h.1.2.2 ab.1 ab.2).foldl
                (fun acc h => acc != h.2.1.1) _) <;> rfl
      have hxb_eq : x ⟨g.1.2.2, hvg⟩ = (x ⟨g.1.2.1, hug⟩ != totalFlip) := by
        simpa [totalFlip, pathGates] using hwalk path g.1.2.1 g.1.2.2 hug hvg hsp.2.1 hsp.2.2.1
          (fun v hv => by
            have := List.mem_range.mp (List.mem_filter.mp (hsp.2.2.2.1 v hv)).1; omega)
          hsp.2.2.2.2 (fun ab hab h hfind => List.mem_filterMap.mpr ⟨ab, hab, hfind⟩) false
      have hg_actual : c.2.2.eval Boolean.interpretation x ⟨g.1.1, hjg⟩ = forcedVal := by
        rw [hg_ev g hg'_mem hjg hug hvg x, hxb_eq, evalTT2_xor_shift hxorg]
      have hg_wanted : c.2.2.eval Boolean.interpretation x ⟨g.1.1, hjg⟩ = !forcedVal :=
        hfin_ok (g.1.1, !forcedVal) List.mem_cons_self hjg
      rw [hg_actual] at hg_wanted
      cases forcedVal <;> simp at hg_wanted

/-- Correctness of `solveNC02Avoid` on every `NC⁰₂` circuit with `m > n`. -/
theorem solveNC02Avoid_avoids (c : MultiBooleanCircuit) (hm : c.1 < c.2.1) (hnc : IsNC0 2 c.2.2) :
    AvoidsRange c.2.2 Boolean.interpretation (solveNC02Avoid c) := by
  unfold solveNC02Avoid
  by_cases hn0 : c.1 = 0
  · simp only [hn0, beq_self_eq_true, ↓reduceIte]
    exact bruteForceAvoid_avoids Boolean.interpretation c (by omega) hm
  · simp only [beq_false_of_ne hn0, Bool.false_eq_true, ↓reduceIte]
    set init : NC2State := ((List.replicate c.1 none, extractAllGate2 c), ([], false))
    have hinv_k : ∀ k, NC2Inv c (nc2Step^[k] init) := fun k => by
      induction k with
      | zero => exact nc2Inv_init c (Nat.pos_of_ne_zero hn0) hm hnc
      | succ k ih => simpa only [Function.iterate_succ_apply'] using nc2Inv_step ih
    have hfp : nc2Step (nc2Step^[c.2.1] init) = nc2Step^[c.2.1] init := by
      have hprog : ∀ k, nc2Step (nc2Step^[k] init) = nc2Step^[k] init ∨
          (nc2Step^[k] init).1.2.length + k ≤ c.2.1 := fun k => by
        induction k with
        | zero => right; simp [init, extractAllGate2]
        | succ k ih =>
          rw [Function.iterate_succ_apply']
          rcases ih with hfix | hle
          · left; rw [hfix, hfix]
          · rcases nc2Step_fixed_progress (st := nc2Step^[k] init) with hdone | hlt | hfix
            · left; exact nc2Step_of_done hdone
            · right; omega
            · left; rw [hfix, hfix]
      rcases hprog c.2.1 with hfix | hle
      · exact hfix
      · exact nc2Step_of_done (by by_contra hnd; have := (hinv_k c.2.1).2.2.2.2.2.2.2 hnd; omega)
    exact nc2FinishAssign_avoids (hinv_k c.2.1) hfp

end Papers.arxiv_2503_17114
