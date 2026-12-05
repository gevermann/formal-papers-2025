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
public import Papers.arxiv_2505_00296.PolyTimeD1
public import CslibFrontier.Computability.Complexity.FineGrained.FunctionRates

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeTermination
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Single-Exponential Exact Algorithm in Vertices and Edges (`thm:exp-edge`)

This module formalizes **Theorem 5 (`thm:exp-edge`, `exact.tex:27`)**, Algorithm 1
(`exact.tex:61-94`), and the accompanying **Remark (`exact.tex:97`)**:
- `solveExactEdge`: an exact algorithm for **OHAAN** and **OHHAAN** that outputs an optimal
  allocation (minimizing envy, and breaking ties by maximizing happiness) whenever an allocation
  exists (`n ≤ m`), and `none` otherwise.
- `solveExactEdge_correct`: full correctness for both **OHAAN** (minimum envy) and **OHHAAN**
  (maximum happiness among minimum-envy allocations).
- `thm_exp_edge`: there exists a constant `e : ℕ` such that `solveExactEdge` runs in time
  `O(2 ^ (n + 2 * |E_A|) * (n + m + 1) ^ e)` on a native multi-tape Turing machine
  (`Cslib.Complexity.ComputableInTimeO`).
-/

public section

namespace Papers.arxiv_2505_00296

open Turing.MultiTapeTM Cslib.Complexity

/-! ## Algorithm 1: Single-Exponential Exact Algorithm in `n + 2|E_A|` -/

/-- Directed adjacency list `[(a', a) | a' < n, a < n, adj(a', a)]` from raw GHA input. -/
@[expose] def rawDirEdges (raw : GHAInstance.RawGHA) : List (ℕ × ℕ) :=
  let n := raw.1.1
  let adjB := raw.2.1
  (List.range n).flatMap fun a' =>
    ((List.range n).filter fun a => adjB.getD (a' * n + a) false).map fun a => (a', a)

/-- Feasibility check for assigning house `h` to agent `a` under guess `bits`. -/
@[expose] def exactEdgeRawFeas (raw : GHAInstance.RawGHA) (dirEdges : List (ℕ × ℕ))
    (bits : List Bool) (a h : ℕ) : Bool :=
  let n := raw.1.1
  let m := raw.1.2
  let prefB := raw.2.2
  (prefB.getD (a * m + h) false == bits.getD a false) &&
  (List.range dirEdges.length).all fun p =>
    let e := dirEdges.getD p (0, 0)
    if decide (e.2 = a) then
      if bits.getD (n + p) false then prefB.getD (e.1 * m + h) false
      else if !bits.getD e.1 false then !prefB.getD (e.1 * m + h) false
      else true
    else true

/-- Flat `m × m` cost matrix for `exactEdgeEvalGuess`. -/
@[expose] def exactEdgeRawCosts (raw : GHAInstance.RawGHA) (dirEdges : List (ℕ × ℕ))
    (bits : List Bool) : List ℕ :=
  let n := raw.1.1
  let m := raw.1.2
  (List.range m).flatMap fun a =>
    (List.range m).map fun h =>
      if decide (a < n) then if exactEdgeRawFeas raw dirEdges bits a h then 0 else 1 else 0

/-- Candidate allocation returned by the Hungarian solver for `exactEdgeEvalGuess`. -/
@[expose] def exactEdgeRawAlloc (raw : GHAInstance.RawGHA) (dirEdges : List (ℕ × ℕ))
    (bits : List Bool) : List ℕ :=
  (hungarianInstBounded raw.1.2 1 (exactEdgeRawCosts raw dirEdges bits)).assignment.take raw.1.1

/-- Evaluate a single `(C, E)` guess encoded in `bits` (length `n + dirEdges.length`) on `raw`.
Returns `some ((envyCount, happyCount), alloc)` if a feasible allocation exists, else `none`. -/
@[expose] def exactEdgeEvalGuess (raw : GHAInstance.RawGHA) (dirEdges : List (ℕ × ℕ))
    (bits : List Bool) : Option ((ℕ × ℕ) × List ℕ) :=
  let n := raw.1.1
  let valid : Bool :=
    (List.range dirEdges.length).all fun p =>
      !bits.getD (n + p) false || !bits.getD (dirEdges.getD p (0, 0)).1 false
  let alloc : List ℕ := exactEdgeRawAlloc raw dirEdges bits
  let allocFeas : Bool :=
    (List.range n).all fun a => exactEdgeRawFeas raw dirEdges bits a (alloc.getD a 0)
  if valid && allocFeas then
    let envyCnt :=
      ((List.range n).filter fun a' =>
        (List.range dirEdges.length).any fun p =>
          decide ((dirEdges.getD p (0, 0)).1 = a') && bits.getD (n + p) false).length
    let happyCnt := ((List.range n).filter fun a => bits.getD a false).length
    some ((envyCnt, happyCnt), alloc)
  else none

/-- Loop state body for Algorithm 1. -/
abbrev ExactEdgeBody :=
  GHAInstance.RawGHA × List (ℕ × ℕ) × Option (List Bool) × Option ((ℕ × ℕ) × List ℕ)

/-- Loop state for Algorithm 1 (`none` terminates `iterateWhile`). -/
abbrev ExactEdgeState := Option ExactEdgeBody

/-- Canonical encoding of `ExactEdgeBody`. -/
@[expose] def encExactEdgeBody : ExactEdgeBody ↪ List Bool :=
  encPair GHAInstance.encRawGHA
    (encPair (encList (encPair encUnary encUnary))
      (encPair (encOption encBits)
        (encOption (encPair (encPair encUnary encUnary) (encList encNat)))))

/-- Canonical encoding of `ExactEdgeState` (`none` encodes to `[]`). -/
@[expose] def encExactEdgeState : ExactEdgeState ↪ List Bool :=
  encOption encExactEdgeBody

/-- Initialize Algorithm 1 state from a `GHAInstance`. -/
@[expose] def exactEdgeInit (x : GHAInstance) : ExactEdgeState :=
  let raw := x.toRaw
  let dirEdges := rawDirEdges raw
  let n := raw.1.1
  let m := raw.1.2
  some (raw, dirEdges,
    if decide (n ≤ m) then some (List.replicate (n + dirEdges.length) false) else none,
    none)

/-- One iteration step of Algorithm 1. -/
@[expose] def exactEdgeStep (st : ExactEdgeState) : ExactEdgeState :=
  st.elim none fun body =>
    body.2.2.1.elim none fun bits =>
      let cand := exactEdgeEvalGuess body.1 body.2.1 bits
      some (body.1, body.2.1, nextBits bits, betterOHHAAN body.2.2.2 cand)

/-- Extract the optimal allocation from the final loop state of Algorithm 1. -/
@[expose] def exactEdgeFin (st : ExactEdgeState) : Option (List ℕ) :=
  st.elim none fun body =>
    body.2.2.2.elim none fun b => some b.2

/-- Exact number of rounds executed by Algorithm 1 on `x`. -/
@[expose] def exactEdgeRounds (x : GHAInstance) : ℕ :=
  if x.numAgents ≤ x.numHouses then
    2 ^ (x.numAgents + 2 * x.graph.edgeFinset.card)
  else 0

/-- **Algorithm 1 (`alg:exp-edge`, `exact.tex:61-94` + Remark `exact.tex:97`)**:
Computes an optimal allocation for **OHAAN** and **OHHAAN** (or `none` if `n > m`). -/
@[expose] def solveExactEdge (x : GHAInstance) : Option (List ℕ) :=
  exactEdgeFin (exactEdgeStep^[exactEdgeRounds x] (exactEdgeInit x))

/-! ## Correctness of Algorithm 1 (`exact.tex:30-54`, `exact.tex:97`) -/

private theorem length_rawDirEdges (x : GHAInstance) :
    (rawDirEdges x.toRaw).length = 2 * x.graph.edgeFinset.card := by
  unfold rawDirEdges
  simp only [GHAInstance.toRaw_eq]
  rw [List.length_flatMap]
  have hsum :
      ((List.range x.numAgents).map fun a' =>
        (((List.range x.numAgents).filter fun a =>
          x.adjBits.getD (a' * x.numAgents + a) false).map fun a => (a', a)).length).sum =
      ∑ a' : Fin x.numAgents, x.graph.degree a' := by
    have hrange : List.range x.numAgents = (List.finRange x.numAgents).map Fin.val :=
      List.ext_getElem (by simp) fun i hi _ => by simp
    rw [Fin.sum_univ_def, hrange, List.map_map]
    congr 1
    refine List.map_congr_left fun a' _ => ?_
    simp only [Function.comp_apply, List.length_map]
    rw [← SimpleGraph.card_neighborFinset_eq_degree, ← hrange]
    have hnodup : ((List.range x.numAgents).filter fun a =>
        x.adjBits.getD (a'.val * x.numAgents + a) false).Nodup :=
      List.Nodup.filter _ List.nodup_range
    rw [← List.toFinset_card_of_nodup hnodup]
    refine Finset.card_bij (fun a ha => (⟨a, List.mem_range.mp
        (List.mem_filter.mp (List.mem_toFinset.mp ha)).1⟩ : Fin x.numAgents)) ?_ ?_ ?_
    · intro a ha
      have hf := List.mem_filter.mp (List.mem_toFinset.mp ha)
      have ha_lt : a < x.numAgents := List.mem_range.mp hf.1
      rw [SimpleGraph.mem_neighborFinset]
      change x.adj a' ⟨a, ha_lt⟩ = true
      rw [← x.getD_adjBits a' ⟨a, ha_lt⟩]
      exact hf.2
    · intro a₁ _ a₂ _ h; exact Fin.mk.inj h
    · intro a ha
      rw [SimpleGraph.mem_neighborFinset] at ha
      refine ⟨a.val, List.mem_toFinset.mpr (List.mem_filter.mpr
        ⟨List.mem_range.mpr a.isLt, ?_⟩), Fin.ext rfl⟩
      rw [x.getD_adjBits a' a]
      exact ha
  rw [hsum, x.graph.sum_degrees_eq_twice_card_edges]

private theorem mem_rawDirEdges_iff (x : GHAInstance) (e : ℕ × ℕ) :
    e ∈ rawDirEdges x.toRaw ↔
      ∃ h1 : e.1 < x.numAgents, ∃ h2 : e.2 < x.numAgents,
        x.graph.Adj ⟨e.1, h1⟩ ⟨e.2, h2⟩ := by
  unfold rawDirEdges
  simp only [GHAInstance.toRaw_eq]
  simp only [List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range]
  constructor
  · rintro ⟨a', ha', a, ⟨ha, hadj⟩, rfl⟩
    refine ⟨ha', ha, ?_⟩
    change x.adj ⟨a', ha'⟩ ⟨a, ha⟩ = true
    rw [← x.getD_adjBits ⟨a', ha'⟩ ⟨a, ha⟩]
    exact hadj
  · rintro ⟨h1, h2, hadj⟩
    refine ⟨e.1, h1, e.2, ⟨h2, ?_⟩, rfl⟩
    rw [x.getD_adjBits ⟨e.1, h1⟩ ⟨e.2, h2⟩]
    exact hadj

/-- Helper: feasibility predicate for a guess `bits` on `x` at `(a, h)`. -/
private def exactEdgeFeas (x : GHAInstance) (bits : List Bool) (a hh : ℕ) : Bool :=
  let m := x.numHouses
  let dirEdges := rawDirEdges x.toRaw
  (x.prefBits.getD (a * m + hh) false == bits.getD a false) &&
  (List.range dirEdges.length).all fun p =>
    let ed := dirEdges.getD p (0, 0)
    if decide (ed.2 = a) then
      if bits.getD (x.numAgents + p) false then x.prefBits.getD (ed.1 * m + hh) false
      else if !bits.getD ed.1 false then !x.prefBits.getD (ed.1 * m + hh) false
      else true
    else true

/-- Helper: cost matrix for `exactEdgeEvalGuess`. -/
private def exactEdgeCosts (x : GHAInstance) (bits : List Bool) : List ℕ :=
  let n := x.numAgents
  let m := x.numHouses
  (List.range m).flatMap fun a =>
    (List.range m).map fun hh =>
      if decide (a < n) then if exactEdgeFeas x bits a hh then 0 else 1 else 0

private theorem exactEdgeCosts_spec (x : GHAInstance) (bits : List Bool)
    (u v : Fin x.numHouses) :
    (exactEdgeCosts x bits).getD (u.val * x.numHouses + v.val) 0 =
      if _ : u.val < x.numAgents then
        (if exactEdgeFeas x bits u.val v.val then 0 else 1)
      else 0 := by
  have hlen_c : (exactEdgeCosts x bits).length = x.numHouses * x.numHouses := by
    simp [exactEdgeCosts, List.length_flatMap]
  have hlt : u.val * x.numHouses + v.val < (exactEdgeCosts x bits).length := by
    rw [hlen_c]
    have : (u.val + 1) * x.numHouses ≤ x.numHouses * x.numHouses :=
      Nat.mul_le_mul_right x.numHouses u.isLt
    nlinarith [v.isLt]
  rw [List.getD_eq_getElem _ _ hlt]
  have hrow : ∀ a ∈ List.range x.numHouses,
      ((List.range x.numHouses).map fun hh =>
        if decide (a < x.numAgents) then if exactEdgeFeas x bits a hh then 0 else 1 else 0).length =
        x.numHouses := by
    intro a _; simp
  have hflat := getElem_flatMap_const_len (l := List.range x.numHouses)
    (f := fun a => (List.range x.numHouses).map fun hh =>
      if decide (a < x.numAgents) then if exactEdgeFeas x bits a hh then 0 else 1 else 0)
    (k := x.numHouses) hrow (i := u.val) (j := v.val) (by simp) v.isLt
  simp only [exactEdgeCosts] at hflat ⊢
  rw [hflat]
  simp only [List.getElem_map, List.getElem_range]
  by_cases hu : u.val < x.numAgents <;> simp [hu]

/-- Soundness of a single guess evaluation: if `exactEdgeEvalGuess` returns `some ((e, h), l)`,
then `l` decodes to a valid allocation `φ` with `envy = e` and `happiness = h`. -/
private theorem exactEdgeEvalGuess_sound (x : GHAInstance) (hnm : x.numAgents ≤ x.numHouses)
    (bits : List Bool) (e h : ℕ) (l : List ℕ)
    (heval : exactEdgeEvalGuess x.toRaw (rawDirEdges x.toRaw) bits = some ((e, h), l)) :
    ∃ hl : ValidAllocList x l,
      envy x.graph x.prefs (allocOfList hl) = e ∧
      happiness x.prefs (allocOfList hl) = h := by
  set dirEdges := rawDirEdges x.toRaw
  set alloc : List ℕ := (hungarianInstBounded x.numHouses 1 (exactEdgeCosts x bits)).assignment.take
    x.numAgents
  have heval' :
      (if ((List.range dirEdges.length).all fun p =>
            !bits.getD (x.numAgents + p) false || !bits.getD (dirEdges.getD p (0, 0)).1 false) &&
          ((List.range x.numAgents).all fun a => exactEdgeFeas x bits a (alloc.getD a 0)) then
        some ((((List.range x.numAgents).filter fun a' =>
            (List.range dirEdges.length).any fun p =>
              decide ((dirEdges.getD p (0, 0)).1 = a') && bits.getD (x.numAgents + p) false).length,
          ((List.range x.numAgents).filter fun a => bits.getD a false).length), alloc)
      else none) = some ((e, h), l) := heval
  split_ifs at heval' with hcond
  · simp only [Option.some.injEq, Prod.mk.injEq] at heval'
    obtain ⟨⟨he_eq, hh_eq⟩, hl_eq⟩ := heval'
    obtain ⟨hvalid, hallocFeas⟩ := Bool.and_eq_true_iff.mp hcond
    have hrect := hungarian_rectangular_optimal hnm
      (fun (a : Fin x.numAgents) (hh : Fin x.numHouses) =>
        if exactEdgeFeas x bits a.val hh.val then 0 else 1)
      1 (fun a hh => by split_ifs <;> omega) (exactEdgeCosts x bits) (exactEdgeCosts_spec x bits)
    have hval_alloc : ValidAllocList x alloc := ⟨hrect.1, hrect.2.1, hrect.2.2.1⟩
    subst hl_eq
    set φ := allocOfList hval_alloc
    have hfeas_all : ∀ a : Fin x.numAgents, exactEdgeFeas x bits a.val (φ a).val = true := by
      intro a
      have ha := List.all_eq_true.mp hallocFeas a.val (List.mem_range.mpr a.isLt)
      have hlt : a.val < alloc.length := hval_alloc.1.symm ▸ a.isLt
      rw [List.getD_eq_getElem alloc 0 hlt] at ha
      exact ha
    have hpref_iff : ∀ a : Fin x.numAgents, φ a ∈ x.prefs a ↔ bits.getD a.val false = true := by
      intro a
      have hf := (Bool.and_eq_true_iff.mp (hfeas_all a)).1
      rw [GHAInstance.mem_prefs_iff, ← x.getD_prefBits a (φ a)]
      simp only [beq_iff_eq] at hf
      rw [hf]
    refine ⟨hval_alloc, ?_, ?_⟩
    · have hedge_cond : ∀ (p : ℕ) (hp : p < dirEdges.length),
          let ed := dirEdges[p]'hp
          ∀ (h1 : ed.1 < x.numAgents) (h2 : ed.2 < x.numAgents),
            (bits.getD (x.numAgents + p) false = true →
              φ ⟨ed.2, h2⟩ ∈ x.prefs ⟨ed.1, h1⟩ ∧ bits.getD ed.1 false = false) ∧
            (bits.getD (x.numAgents + p) false = false → bits.getD ed.1 false = false →
              φ ⟨ed.2, h2⟩ ∉ x.prefs ⟨ed.1, h1⟩) := by
        intro p hp ed h1 h2
        have hv := List.all_eq_true.mp hvalid p (List.mem_range.mpr hp)
        have hget : dirEdges.getD p (0, 0) = ed := List.getD_eq_getElem dirEdges (0, 0) hp
        rw [hget] at hv
        have hf := List.all_eq_true.mp (Bool.and_eq_true_iff.mp (hfeas_all ⟨ed.2, h2⟩)).2 p
          (List.mem_range.mpr hp)
        rw [hget] at hf
        simp only [decide_true, ↓reduceIte] at hf
        constructor
        · intro hbp
          rw [hbp] at hv hf
          simp only [Bool.not_true, Bool.false_or, Bool.not_eq_true'] at hv
          simp only [↓reduceIte] at hf
          rw [GHAInstance.mem_prefs_iff, ← x.getD_prefBits ⟨ed.1, h1⟩ (φ ⟨ed.2, h2⟩)]
          exact ⟨hf, hv⟩
        · intro hbp hc1
          rw [hbp, hc1] at hf
          simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false, Bool.not_eq_true'] at hf
          rw [GHAInstance.mem_prefs_iff, ← x.getD_prefBits ⟨ed.1, h1⟩ (φ ⟨ed.2, h2⟩), hf]
          exact Bool.false_ne_true
      rw [← he_eq]
      rw [envy_eq_card]
      have hnod : ((List.range x.numAgents).filter fun a' =>
          (List.range dirEdges.length).any fun p =>
            decide ((dirEdges.getD p (0, 0)).1 = a') &&
              bits.getD (x.numAgents + p) false).Nodup :=
        List.Nodup.filter _ List.nodup_range
      rw [← List.toFinset_card_of_nodup hnod]
      refine Finset.card_bij (fun (a' : Fin x.numAgents) _ => a'.val) ?_
        (fun _ _ _ _ h => Fin.ext h) ?_
      · intro a' ha'
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, isEnvious_iff] at ha'
        obtain ⟨hnotp, a, hadj, hap⟩ := ha'
        have ha'_notC : bits.getD a'.val false = false :=
          Bool.eq_false_iff.mpr fun h => hnotp ((hpref_iff a').mpr h)
        have hmem : (a'.val, a.val) ∈ dirEdges :=
          (mem_rawDirEdges_iff x (a'.val, a.val)).mpr ⟨a'.isLt, a.isLt, hadj⟩
        obtain ⟨p, hp, hget⟩ := List.getElem_of_mem hmem
        rw [List.mem_toFinset, List.mem_filter, List.mem_range]
        refine ⟨a'.isLt, List.any_eq_true.mpr ⟨p, List.mem_range.mpr hp, ?_⟩⟩
        rw [Bool.and_eq_true, decide_eq_true_eq, List.getD_eq_getElem dirEdges (0, 0) hp, hget]
        refine ⟨rfl, ?_⟩
        by_contra hnb
        have hbf : bits.getD (x.numAgents + p) false = false := Bool.eq_false_iff.mpr hnb
        have h1 : dirEdges[p].1 < x.numAgents := by rw [hget]; exact a'.isLt
        have h2 : dirEdges[p].2 < x.numAgents := by rw [hget]; exact a.isLt
        have hno := (hedge_cond p hp h1 h2).2 hbf (by rw [hget]; exact ha'_notC)
        have ha_eq : (⟨dirEdges[p].2, h2⟩ : Fin x.numAgents) = a :=
          Fin.ext (by dsimp only; rw [hget])
        have ha'_eq : (⟨dirEdges[p].1, h1⟩ : Fin x.numAgents) = a' :=
          Fin.ext (by dsimp only; rw [hget])
        rw [ha_eq, ha'_eq] at hno
        exact hno hap
      · intro a' ha'
        rw [List.mem_toFinset, List.mem_filter, List.mem_range] at ha'
        obtain ⟨ha'_lt, hany⟩ := ha'
        obtain ⟨p, hp_mem, hp_cond⟩ := List.any_eq_true.mp hany
        have hp : p < dirEdges.length := List.mem_range.mp hp_mem
        rw [Bool.and_eq_true, decide_eq_true_eq, List.getD_eq_getElem dirEdges (0, 0) hp] at hp_cond
        obtain ⟨hfst, hbp⟩ := hp_cond
        obtain ⟨h1, h2, hadj⟩ := (mem_rawDirEdges_iff x dirEdges[p]).mp (List.getElem_mem hp)
        obtain ⟨hpref, hnotC⟩ := (hedge_cond p hp h1 h2).1 hbp
        refine ⟨⟨a', ha'_lt⟩, ?_, rfl⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, isEnvious_iff]
        have ha'_eq : (⟨dirEdges[p].1, h1⟩ : Fin x.numAgents) = ⟨a', ha'_lt⟩ := Fin.ext hfst
        rw [ha'_eq] at hadj hpref
        refine ⟨?_, ⟨dirEdges[p].2, h2⟩, hadj, hpref⟩
        intro hmem
        have ht := (hpref_iff ⟨a', ha'_lt⟩).mp hmem
        dsimp only at ht
        rw [← hfst] at ht
        rw [hnotC] at ht
        exact Bool.false_ne_true ht
    · rw [← hh_eq]
      rw [happiness_eq_card]
      have hnod : ((List.range x.numAgents).filter fun a => bits.getD a false).Nodup :=
        List.Nodup.filter _ List.nodup_range
      rw [← List.toFinset_card_of_nodup hnod]
      refine Finset.card_bij (fun (a : Fin x.numAgents) _ => a.val) ?_
        (fun _ _ _ _ h => Fin.ext h) ?_
      · intro a ha
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
        rw [List.mem_toFinset, List.mem_filter, List.mem_range]
        exact ⟨a.isLt, (hpref_iff a).mp ha⟩
      · intro a ha
        rw [List.mem_toFinset, List.mem_filter, List.mem_range] at ha
        refine ⟨⟨a, ha.1⟩, ?_, rfl⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact (hpref_iff ⟨a, ha.1⟩).mpr ha.2

/-- Completeness: every valid allocation `ψ` is witnessed by some `k < 2 ^ (n + 2 * |E_A|)`
whose `exactEdgeEvalGuess` produces `some ((envy ψ, happiness ψ), l)`. -/
private theorem exactEdgeEvalGuess_complete (x : GHAInstance)
    (ψ : Fin x.numAgents → Fin x.numHouses) (hψ : IsAllocation ψ) :
    ∃ k < 2 ^ (x.numAgents + 2 * x.graph.edgeFinset.card),
      ∃ l : List ℕ,
        exactEdgeEvalGuess x.toRaw (rawDirEdges x.toRaw)
          (bitsOfNat (x.numAgents + (rawDirEdges x.toRaw).length) k) =
          some ((envy x.graph x.prefs ψ, happiness x.prefs ψ), l) := by
  have hnm : x.numAgents ≤ x.numHouses := by
    simpa using Fintype.card_le_of_injective ψ hψ
  set dirEdges := rawDirEdges x.toRaw
  have hlen_dir : dirEdges.length = 2 * x.graph.edgeFinset.card := length_rawDirEdges x
  let f : Fin (x.numAgents + dirEdges.length) → Bool := fun i =>
    if hi : i.val < x.numAgents then x.pref ⟨i.val, hi⟩ (ψ ⟨i.val, hi⟩)
    else
      let p := i.val - x.numAgents
      let ed := dirEdges.getD p (0, 0)
      if h1 : ed.1 < x.numAgents then
        if h2 : ed.2 < x.numAgents then
          !x.pref ⟨ed.1, h1⟩ (ψ ⟨ed.1, h1⟩) && x.pref ⟨ed.1, h1⟩ (ψ ⟨ed.2, h2⟩)
        else false
      else false
  obtain ⟨k, hk_lt, hk_eq⟩ := exists_nat_bitsOfNat_eq (x.numAgents + dirEdges.length) f
  refine ⟨k, hlen_dir ▸ hk_lt, ?_⟩
  set bits := bitsOfNat (x.numAgents + dirEdges.length) k
  have hbits_C : ∀ a : Fin x.numAgents, bits.getD a.val false = x.pref a (ψ a) := by
    intro a
    have h := hk_eq ⟨a.val, by omega⟩
    simp only [f, a.isLt, ↓reduceDIte] at h
    exact h
  have hbits_E : ∀ (p : ℕ) (hp : p < dirEdges.length),
      let ed := dirEdges[p]'hp
      ∀ (h1 : ed.1 < x.numAgents) (h2 : ed.2 < x.numAgents),
        bits.getD (x.numAgents + p) false =
          (!x.pref ⟨ed.1, h1⟩ (ψ ⟨ed.1, h1⟩) && x.pref ⟨ed.1, h1⟩ (ψ ⟨ed.2, h2⟩)) := by
    intro p hp ed h1 h2
    have h := hk_eq ⟨x.numAgents + p, by omega⟩
    have hnot : ¬ (x.numAgents + p < x.numAgents) := by omega
    have hsub : x.numAgents + p - x.numAgents = p := by omega
    have hget : dirEdges.getD p (0, 0) = ed := List.getD_eq_getElem dirEdges (0, 0) hp
    simp only [f, hnot, ↓reduceDIte, hsub, hget, h1, h2] at h
    exact h
  set alloc : List ℕ := (hungarianInstBounded x.numHouses 1 (exactEdgeCosts x bits)).assignment.take
    x.numAgents
  have hvalid : ((List.range dirEdges.length).all fun p =>
      !bits.getD (x.numAgents + p) false ||
        !bits.getD (dirEdges.getD p (0, 0)).1 false) = true := by
    rw [List.all_eq_true]
    intro p hp_mem
    have hp : p < dirEdges.length := List.mem_range.mp hp_mem
    have hget : dirEdges.getD p (0, 0) = dirEdges[p]'hp := List.getD_eq_getElem dirEdges (0, 0) hp
    obtain ⟨h1, h2, _⟩ := (mem_rawDirEdges_iff x (dirEdges[p]'hp)).mp (List.getElem_mem hp)
    rw [hget, hbits_E p hp h1 h2, hbits_C ⟨dirEdges[p].1, h1⟩]
    cases x.pref ⟨dirEdges[p].1, h1⟩ (ψ ⟨dirEdges[p].1, h1⟩) <;> simp
  have hfeas_ψ : ∀ a : Fin x.numAgents, exactEdgeFeas x bits a.val (ψ a).val = true := by
    intro a
    simp only [exactEdgeFeas, Bool.and_eq_true, beq_iff_eq]
    refine ⟨?_, List.all_eq_true.mpr fun p hp_mem => ?_⟩
    · rw [x.getD_prefBits a (ψ a), hbits_C a]
    · have hp : p < dirEdges.length := List.mem_range.mp hp_mem
      have hget : dirEdges.getD p (0, 0) = dirEdges[p]'hp := List.getD_eq_getElem dirEdges (0, 0) hp
      rw [hget]
      by_cases heq : dirEdges[p].2 = a.val
      · simp only [heq, decide_true, ↓reduceIte]
        obtain ⟨h1, h2, _⟩ := (mem_rawDirEdges_iff x (dirEdges[p]'hp)).mp (List.getElem_mem hp)
        have ha_eq : (⟨dirEdges[p].2, h2⟩ : Fin x.numAgents) = a := Fin.ext heq
        rw [hbits_E p hp h1 h2, hbits_C ⟨dirEdges[p].1, h1⟩,
          x.getD_prefBits ⟨dirEdges[p].1, h1⟩ (ψ a), ha_eq]
        cases x.pref ⟨dirEdges[p].1, h1⟩ (ψ ⟨dirEdges[p].1, h1⟩) <;>
          cases x.pref ⟨dirEdges[p].1, h1⟩ (ψ a) <;> simp
      · simp [heq]
  have hrect := hungarian_rectangular_optimal hnm
    (fun (a : Fin x.numAgents) (hh : Fin x.numHouses) =>
      if exactEdgeFeas x bits a.val hh.val then 0 else 1)
    1 (fun a hh => by split_ifs <;> omega) (exactEdgeCosts x bits) (exactEdgeCosts_spec x bits)
  have hval_alloc : ValidAllocList x alloc := ⟨hrect.1, hrect.2.1, hrect.2.2.1⟩
  have hopt := (hrect.2.2.2 hval_alloc).2 ψ hψ
  have hψ_sum :
      ∑ a : Fin x.numAgents, (if exactEdgeFeas x bits a.val (ψ a).val then 0 else 1) = 0 :=
    Finset.sum_eq_zero fun a _ => by simp [hfeas_ψ a]
  rw [hψ_sum, Nat.le_zero, Finset.sum_eq_zero_iff] at hopt
  have hallocFeas : ((List.range x.numAgents).all fun a =>
      exactEdgeFeas x bits a (alloc.getD a 0)) = true := by
    rw [List.all_eq_true]
    intro a ha
    have ha_lt : a < x.numAgents := List.mem_range.mp ha
    have h0 := hopt ⟨a, ha_lt⟩ (Finset.mem_univ _)
    have hlt : a < alloc.length := hval_alloc.1.symm ▸ ha_lt
    rw [List.getD_eq_getElem alloc 0 hlt]
    have h0' : (if exactEdgeFeas x bits a (alloc[a]'hlt) = true then 0 else 1) = 0 := h0
    by_contra hnf
    rw [Bool.eq_false_iff.mpr hnf] at h0'
    simp at h0'
  refine ⟨alloc, ?_⟩
  change (if ((List.range dirEdges.length).all fun p =>
            !bits.getD (x.numAgents + p) false || !bits.getD (dirEdges.getD p (0, 0)).1 false) &&
          ((List.range x.numAgents).all fun a => exactEdgeFeas x bits a (alloc.getD a 0)) then
        some ((((List.range x.numAgents).filter fun a' =>
            (List.range dirEdges.length).any fun p =>
              decide ((dirEdges.getD p (0, 0)).1 = a') && bits.getD (x.numAgents + p) false).length,
          ((List.range x.numAgents).filter fun a => bits.getD a false).length), alloc)
      else none) = some ((envy x.graph x.prefs ψ, happiness x.prefs ψ), alloc)
  simp only [hvalid, hallocFeas, Bool.and_self, ↓reduceIte]
  congr 1; congr 1; congr 1
  · rw [envy_eq_card]
    have hnod : ((List.range x.numAgents).filter fun a' =>
        (List.range dirEdges.length).any fun p =>
          decide ((dirEdges.getD p (0, 0)).1 = a') &&
            bits.getD (x.numAgents + p) false).Nodup :=
      List.Nodup.filter _ List.nodup_range
    rw [← List.toFinset_card_of_nodup hnod]
    refine Finset.card_bij (fun a' ha' => (⟨a', List.mem_range.mp
        (List.mem_filter.mp (List.mem_toFinset.mp ha')).1⟩ : Fin x.numAgents)) ?_
      (fun _ _ _ _ h => Fin.mk.inj h) ?_
    · intro a' ha'
      rw [List.mem_toFinset, List.mem_filter, List.mem_range] at ha'
      obtain ⟨ha'_lt, hany⟩ := ha'
      obtain ⟨p, hp_mem, hp_cond⟩ := List.any_eq_true.mp hany
      have hp : p < dirEdges.length := List.mem_range.mp hp_mem
      rw [Bool.and_eq_true, decide_eq_true_eq, List.getD_eq_getElem dirEdges (0, 0) hp] at hp_cond
      obtain ⟨hfst, hbp⟩ := hp_cond
      obtain ⟨h1, h2, hadj⟩ := (mem_rawDirEdges_iff x dirEdges[p]).mp (List.getElem_mem hp)
      rw [hbits_E p hp h1 h2, Bool.and_eq_true, Bool.not_eq_true'] at hbp
      have ha'_eq : (⟨dirEdges[p].1, h1⟩ : Fin x.numAgents) = ⟨a', ha'_lt⟩ := Fin.ext hfst
      rw [ha'_eq] at hadj hbp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, isEnvious_iff,
        GHAInstance.mem_prefs_iff]
      exact ⟨by rw [hbp.1]; exact Bool.false_ne_true, ⟨dirEdges[p].2, h2⟩, hadj, hbp.2⟩
    · intro a' ha'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, isEnvious_iff,
        GHAInstance.mem_prefs_iff] at ha'
      obtain ⟨hnotp, a, hadj, hap⟩ := ha'
      have hf : x.pref a' (ψ a') = false := Bool.eq_false_iff.mpr hnotp
      have hmem : (a'.val, a.val) ∈ dirEdges :=
        (mem_rawDirEdges_iff x (a'.val, a.val)).mpr ⟨a'.isLt, a.isLt, hadj⟩
      obtain ⟨p, hp, hget⟩ := List.getElem_of_mem hmem
      refine ⟨a'.val, ?_, Fin.ext rfl⟩
      rw [List.mem_toFinset, List.mem_filter, List.mem_range]
      refine ⟨a'.isLt, List.any_eq_true.mpr ⟨p, List.mem_range.mpr hp, ?_⟩⟩
      rw [Bool.and_eq_true, decide_eq_true_eq, List.getD_eq_getElem dirEdges (0, 0) hp, hget]
      refine ⟨rfl, ?_⟩
      have h1 : dirEdges[p].1 < x.numAgents := by rw [hget]; exact a'.isLt
      have h2 : dirEdges[p].2 < x.numAgents := by rw [hget]; exact a.isLt
      rw [hbits_E p hp h1 h2]
      have ha'_eq : (⟨dirEdges[p].1, h1⟩ : Fin x.numAgents) = a' :=
        Fin.ext (by dsimp only; rw [hget])
      have ha_eq : (⟨dirEdges[p].2, h2⟩ : Fin x.numAgents) = a :=
        Fin.ext (by dsimp only; rw [hget])
      rw [ha'_eq, ha_eq, hf, hap]; rfl
  · rw [happiness_eq_card]
    have hnod : ((List.range x.numAgents).filter fun a => bits.getD a false).Nodup :=
      List.Nodup.filter _ List.nodup_range
    rw [← List.toFinset_card_of_nodup hnod]
    refine Finset.card_bij (fun a ha => (⟨a, List.mem_range.mp
        (List.mem_filter.mp (List.mem_toFinset.mp ha)).1⟩ : Fin x.numAgents)) ?_
      (fun _ _ _ _ h => Fin.mk.inj h) ?_
    · intro a ha
      rw [List.mem_toFinset, List.mem_filter, List.mem_range] at ha
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, isHappy_iff,
        GHAInstance.mem_prefs_iff]
      rw [← hbits_C ⟨a, ha.1⟩]
      exact ha.2
    · intro a ha
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, isHappy_iff,
        GHAInstance.mem_prefs_iff] at ha
      refine ⟨a.val, ?_, Fin.ext rfl⟩
      rw [List.mem_toFinset, List.mem_filter, List.mem_range]
      exact ⟨a.isLt, by rw [hbits_C a]; exact ha⟩

/-- Loop invariant for `exactEdgeStep` along the trajectory `0 ≤ j ≤ 2 ^ L`. -/
private def exactEdgeBestAt (x : GHAInstance) : ℕ → Option ((ℕ × ℕ) × List ℕ)
  | 0 => none
  | j + 1 =>
    betterOHHAAN (exactEdgeBestAt x j)
      (exactEdgeEvalGuess x.toRaw (rawDirEdges x.toRaw)
        (bitsOfNat (x.numAgents + (rawDirEdges x.toRaw).length) j))

private theorem exactEdgeStep_iterate_of_le (x : GHAInstance) (hnm : x.numAgents ≤ x.numHouses) :
    ∀ j ≤ 2 ^ (x.numAgents + 2 * x.graph.edgeFinset.card),
      exactEdgeStep^[j] (exactEdgeInit x) =
        some (x.toRaw, rawDirEdges x.toRaw,
          if j < 2 ^ (x.numAgents + 2 * x.graph.edgeFinset.card) then
            some (bitsOfNat (x.numAgents + (rawDirEdges x.toRaw).length) j)
          else none,
          exactEdgeBestAt x j) := by
  have hL : x.numAgents + (rawDirEdges x.toRaw).length =
      x.numAgents + 2 * x.graph.edgeFinset.card := by
    rw [length_rawDirEdges]
  intro j hj
  induction j with
  | zero =>
    have hpos : 0 < 2 ^ (x.numAgents + 2 * x.graph.edgeFinset.card) := Nat.two_pow_pos _
    simp only [Function.iterate_zero, id_eq, exactEdgeInit, GHAInstance.toRaw_eq, hnm, decide_true,
      ↓reduceIte, hpos, exactEdgeBestAt, bitsOfNat_zero]
  | succ j ih =>
    have hj_lt : j < 2 ^ (x.numAgents + 2 * x.graph.edgeFinset.card) := by omega
    rw [Function.iterate_succ_apply', ih (Nat.le_of_lt hj_lt)]
    simp only [hj_lt, ↓reduceIte, exactEdgeStep, Option.elim_some, exactEdgeBestAt]
    congr 1; congr 1; congr 1; congr 1
    by_cases hnext : j + 1 < 2 ^ (x.numAgents + 2 * x.graph.edgeFinset.card)
    · simp only [hnext, ↓reduceIte]
      exact nextBits_bitsOfNat_of_lt (hL.symm ▸ hnext)
    · simp only [hnext, ↓reduceIte]
      have hpow_eq : 2 ^ (x.numAgents + (rawDirEdges x.toRaw).length) =
          2 ^ (x.numAgents + 2 * x.graph.edgeFinset.card) := by rw [hL]
      have hlast : j = 2 ^ (x.numAgents + (rawDirEdges x.toRaw).length) - 1 := by omega
      rw [hlast]
      exact nextBits_bitsOfNat_last _

private theorem exactEdgeBestAt_sound (x : GHAInstance) (hnm : x.numAgents ≤ x.numHouses) :
    ∀ j v, exactEdgeBestAt x j = some v →
      ∃ hl : ValidAllocList x v.2,
        envy x.graph x.prefs (allocOfList hl) = v.1.1 ∧
        happiness x.prefs (allocOfList hl) = v.1.2 := by
  intro j
  induction j with
  | zero => intro v hv; simp [exactEdgeBestAt] at hv
  | succ j ih =>
    intro v hv
    exact betterOHHAAN_sound ih (fun w hw =>
      exactEdgeEvalGuess_sound x hnm _ w.1.1 w.1.2 w.2 hw) v hv

private theorem exactEdgeBestAt_le_of_lt (x : GHAInstance) {k j : ℕ} (hkj : k < j)
    {c : (ℕ × ℕ) × List ℕ}
    (heval : exactEdgeEvalGuess x.toRaw (rawDirEdges x.toRaw)
      (bitsOfNat (x.numAgents + (rawDirEdges x.toRaw).length) k) = some c) :
    ∃ r, exactEdgeBestAt x j = some r ∧
      (r.1.1 < c.1.1 ∨ (r.1.1 = c.1.1 ∧ c.1.2 ≤ r.1.2)) := by
  induction j with
  | zero => omega
  | succ j ih =>
    by_cases heq : k = j
    · subst heq
      exact betterOHHAAN_le heval
    · obtain ⟨r₀, hr₀, hcmp⟩ := ih (by omega)
      obtain ⟨r, hr, hcmp2⟩ := betterOHHAAN_mono hr₀
      refine ⟨r, hr, ?_⟩
      rcases hcmp with h1 | ⟨h1, h2⟩ <;> rcases hcmp2 with h3 | ⟨h3, h4⟩
      · exact Or.inl (lt_trans h3 h1)
      · exact Or.inl (by omega)
      · exact Or.inl (by omega)
      · exact Or.inr ⟨by omega, by omega⟩

/-- **Correctness of Algorithm 1 (`thm:exp-edge` + Remark, `exact.tex:27-99`)**:
- When `x.numAgents > x.numHouses`, `solveExactEdge x = none` (no allocation exists).
- When `x.numAgents ≤ x.numHouses`, `solveExactEdge x = some l`, where `l` encodes a valid
  allocation `φ : Fin x.numAgents → Fin x.numHouses` that minimizes envy over all allocations
  (**OHAAN**) and maximizes happiness among all minimum-envy allocations (**OHHAAN**). -/
theorem solveExactEdge_correct (x : GHAInstance) :
    match solveExactEdge x with
    | none => x.numHouses < x.numAgents
    | some l =>
      ∃ hl : ValidAllocList x l,
        let φ : Fin x.numAgents → Fin x.numHouses := allocOfList hl
        IsAllocation φ ∧
        (∀ ψ : Fin x.numAgents → Fin x.numHouses, IsAllocation ψ →
          envy x.graph x.prefs φ ≤ envy x.graph x.prefs ψ) ∧
        (∀ ψ : Fin x.numAgents → Fin x.numHouses, IsAllocation ψ →
          envy x.graph x.prefs ψ = envy x.graph x.prefs φ →
          happiness x.prefs ψ ≤ happiness x.prefs φ) := by
  unfold solveExactEdge exactEdgeRounds
  by_cases hnm : x.numAgents ≤ x.numHouses
  · simp only [hnm, ↓reduceIte]
    rw [exactEdgeStep_iterate_of_le x hnm _ le_rfl]
    simp only [lt_irrefl, ↓reduceIte, exactEdgeFin, Option.elim_some]
    let ψ₀ : Fin x.numAgents → Fin x.numHouses := fun a => ⟨a.val, lt_of_lt_of_le a.isLt hnm⟩
    have hψ₀ : IsAllocation ψ₀ := fun _ _ h => Fin.ext (Fin.mk.inj h)
    obtain ⟨k₀, hk₀, l₀, hl₀⟩ := exactEdgeEvalGuess_complete x ψ₀ hψ₀
    obtain ⟨r, hr, _⟩ := exactEdgeBestAt_le_of_lt x hk₀ hl₀
    rw [hr]
    dsimp only [Option.elim_some]
    obtain ⟨hl_val, henvy_r, hhappy_r⟩ := exactEdgeBestAt_sound x hnm _ r hr
    refine ⟨hl_val, allocOfList_injective hl_val, ?_, ?_⟩
    · intro ψ hψ
      obtain ⟨k, hk, l', hl'⟩ := exactEdgeEvalGuess_complete x ψ hψ
      obtain ⟨r', hr', hcmp⟩ := exactEdgeBestAt_le_of_lt x hk hl'
      have hrr : r' = r := Option.some.inj (hr'.symm.trans hr)
      subst hrr
      dsimp only at hcmp
      change envy x.graph x.prefs (allocOfList hl_val) ≤ _
      rw [henvy_r]
      rcases hcmp with h1 | ⟨h1, _⟩ <;> omega
    · intro ψ hψ heq
      obtain ⟨k, hk, l', hl'⟩ := exactEdgeEvalGuess_complete x ψ hψ
      obtain ⟨r', hr', hcmp⟩ := exactEdgeBestAt_le_of_lt x hk hl'
      have hrr : r' = r := Option.some.inj (hr'.symm.trans hr)
      subst hrr
      dsimp only at hcmp
      change envy x.graph x.prefs ψ = envy x.graph x.prefs (allocOfList hl_val) at heq
      change _ ≤ happiness x.prefs (allocOfList hl_val)
      rw [henvy_r] at heq
      rw [hhappy_r]
      rcases hcmp with h1 | ⟨_, h2⟩
      · omega
      · exact h2
  · simp only [hnm, ↓reduceIte, Function.iterate_zero, id_eq, exactEdgeInit, exactEdgeFin,
      Option.elim_some, Option.elim_none]
    omega

/-! ## Polynomial-Time Step & Complexity Bound (`2^{n + 2|E_A|} · (n + m)^{O(1)}`) -/

private theorem computableInPolyTime_rawDirEdges :
    ComputableInPolyTime rawDirEdges GHAInstance.encRawGHA
      (encList (encPair encUnary encUnary)) := by
  have hn : ComputableInPolyTime (fun r : GHAInstance.RawGHA => r.1.1)
      GHAInstance.encRawGHA encUnary := by fun_prop
  have hadj : ComputableInPolyTime (fun r : GHAInstance.RawGHA => r.2.1)
      GHAInstance.encRawGHA encBits := by fun_prop
  have hrng : ComputableInPolyTime (fun r : GHAInstance.RawGHA => List.range r.1.1)
      GHAInstance.encRawGHA (encList encUnary) := ComputableInPolyTime.range.comp hn
  unfold rawDirEdges
  refine ComputableInPolyTime.flatMapWithInput hrng ?_
  let encP := encPair GHAInstance.encRawGHA encUnary
  have hp_r : ComputableInPolyTime (fun p : GHAInstance.RawGHA × ℕ => p.1)
      encP GHAInstance.encRawGHA := ComputableInPolyTime.fst GHAInstance.encRawGHA encUnary
  have hp_a' : ComputableInPolyTime (fun p : GHAInstance.RawGHA × ℕ => p.2)
      encP encUnary := ComputableInPolyTime.snd GHAInstance.encRawGHA encUnary
  have hp_n := hn.comp hp_r
  have hp_adj := hadj.comp hp_r
  have hp_rng := ComputableInPolyTime.range.comp hp_n
  have hfilt : ComputableInPolyTime
      (fun p : GHAInstance.RawGHA × ℕ =>
        (List.range p.1.1.1).filter fun a => p.1.2.1.getD (p.2 * p.1.1.1 + a) false)
      encP (encList encUnary) := by
    refine ComputableInPolyTime.filterWithInput hp_rng ?_
    have hq_p := ComputableInPolyTime.fst encP encUnary
    have hq_a := ComputableInPolyTime.snd encP encUnary
    have hidx := ComputableInPolyTime.unary_add.comp
      ((ComputableInPolyTime.unary_mul.comp ((hp_a'.comp hq_p).prod (hp_n.comp hq_p))).prod hq_a)
    exact ComputableInPolyTime.bitsGetDWithInput (hp_adj.comp hq_p) hidx false
  refine ComputableInPolyTime.mapWithInput hfilt ?_
  exact (hp_a'.comp (ComputableInPolyTime.fst encP encUnary)).prod
    (ComputableInPolyTime.snd encP encUnary)

private theorem computableInPolyTime_exactEdgeInit :
    ComputableInPolyTime exactEdgeInit GHAInstance.encGHAInstance encExactEdgeState := by
  refine computableInPolyTime_of_rawGHA
    (f := fun raw : GHAInstance.RawGHA =>
      let dirEdges := rawDirEdges raw
      let n := raw.1.1
      let m := raw.1.2
      some (raw, dirEdges,
        if decide (n ≤ m) then some (List.replicate (n + dirEdges.length) false) else none,
        none)) ?_
  have hid : ComputableInPolyTime (fun r : GHAInstance.RawGHA => r)
      GHAInstance.encRawGHA GHAInstance.encRawGHA := ComputableInPolyTime.id'
  have hn : ComputableInPolyTime (fun r : GHAInstance.RawGHA => r.1.1)
      GHAInstance.encRawGHA encUnary := by fun_prop
  have hm : ComputableInPolyTime (fun r : GHAInstance.RawGHA => r.1.2)
      GHAInstance.encRawGHA encUnary := by fun_prop
  have hdir := computableInPolyTime_rawDirEdges
  have hdir_len : ComputableInPolyTime (fun r : GHAInstance.RawGHA => (rawDirEdges r).length)
      GHAInstance.encRawGHA encUnary :=
    (ComputableInPolyTime.length_list (encPair encUnary encUnary)).comp hdir
  have hL := ComputableInPolyTime.unary_add.comp (hn.prod hdir_len)
  have hrep : ComputableInPolyTime
      (fun r : GHAInstance.RawGHA => List.replicate (r.1.1 + (rawDirEdges r).length) false)
      GHAInstance.encRawGHA encBits :=
    (bits_encList_polyTime encBool).2.comp
      (ComputableInPolyTime.replicate hL (ComputableInPolyTime.const false))
  have hcur : ComputableInPolyTime
      (fun r : GHAInstance.RawGHA =>
        if decide (r.1.1 ≤ r.1.2) then
          some (List.replicate (r.1.1 + (rawDirEdges r).length) false)
        else none)
      GHAInstance.encRawGHA (encOption encBits) :=
    (ComputableInPolyTime.unary_le.comp (hn.prod hm)).ite
      ((ComputableInPolyTime.optionSome encBits).comp hrep) (ComputableInPolyTime.const none)
  exact (ComputableInPolyTime.optionSome encExactEdgeBody).comp
    (hid.prod (hdir.prod (hcur.prod (ComputableInPolyTime.const none))))

private theorem computableInPolyTime_exactEdgeEvalGuess :
    ComputableInPolyTime
      (fun q : (GHAInstance.RawGHA × List (ℕ × ℕ)) × List Bool =>
        exactEdgeEvalGuess q.1.1 q.1.2 q.2)
      (encPair (encPair GHAInstance.encRawGHA (encList (encPair encUnary encUnary))) encBits)
      (encOption (encPair (encPair encUnary encUnary) (encList encNat))) := by
  let encEdge := encPair encUnary encUnary
  let encRD := encPair GHAInstance.encRawGHA (encList encEdge)
  let encQ := encPair encRD encBits
  let encCand := encPair (encPair encUnary encUnary) (encList encNat)
  have hq_r : ComputableInPolyTime
      (fun q : (GHAInstance.RawGHA × List (ℕ × ℕ)) × List Bool => q.1.1)
      encQ GHAInstance.encRawGHA :=
    (ComputableInPolyTime.fst GHAInstance.encRawGHA (encList encEdge)).comp
      (ComputableInPolyTime.fst encRD encBits)
  have hq_dir : ComputableInPolyTime
      (fun q : (GHAInstance.RawGHA × List (ℕ × ℕ)) × List Bool => q.1.2)
      encQ (encList encEdge) :=
    (ComputableInPolyTime.snd GHAInstance.encRawGHA (encList encEdge)).comp
      (ComputableInPolyTime.fst encRD encBits)
  have hq_bits : ComputableInPolyTime
      (fun q : (GHAInstance.RawGHA × List (ℕ × ℕ)) × List Bool => q.2)
      encQ encBits := ComputableInPolyTime.snd encRD encBits
  have hq_n : ComputableInPolyTime
      (fun q : (GHAInstance.RawGHA × List (ℕ × ℕ)) × List Bool => q.1.1.1.1)
      encQ encUnary :=
    ((ComputableInPolyTime.fst encUnary encUnary).comp
      (ComputableInPolyTime.fst (encPair encUnary encUnary) (encPair encBits encBits))).comp hq_r
  have hq_m : ComputableInPolyTime
      (fun q : (GHAInstance.RawGHA × List (ℕ × ℕ)) × List Bool => q.1.1.1.2)
      encQ encUnary :=
    ((ComputableInPolyTime.snd encUnary encUnary).comp
      (ComputableInPolyTime.fst (encPair encUnary encUnary) (encPair encBits encBits))).comp hq_r
  have hq_pref : ComputableInPolyTime
      (fun q : (GHAInstance.RawGHA × List (ℕ × ℕ)) × List Bool => q.1.1.2.2)
      encQ encBits :=
    ((ComputableInPolyTime.snd encBits encBits).comp
      (ComputableInPolyTime.snd (encPair encUnary encUnary) (encPair encBits encBits))).comp hq_r
  have hq_dlen : ComputableInPolyTime
      (fun q : (GHAInstance.RawGHA × List (ℕ × ℕ)) × List Bool => q.1.2.length)
      encQ encUnary := (ComputableInPolyTime.length_list encEdge).comp hq_dir
  have hq_drng := ComputableInPolyTime.range.comp hq_dlen
  have hq_nrng := ComputableInPolyTime.range.comp hq_n
  have hq_mrng := ComputableInPolyTime.range.comp hq_m
  -- `valid`
  have hvalid : ComputableInPolyTime
      (fun q : (GHAInstance.RawGHA × List (ℕ × ℕ)) × List Bool =>
        (List.range q.1.2.length).all fun p =>
          !q.2.getD (q.1.1.1.1 + p) false || !q.2.getD (q.1.2.getD p (0, 0)).1 false)
      encQ encBool := by
    refine ComputableInPolyTime.allWithInput hq_drng ?_
    have hz_q := ComputableInPolyTime.fst encQ encUnary
    have hz_p := ComputableInPolyTime.snd encQ encUnary
    have hnp := ComputableInPolyTime.unary_add.comp ((hq_n.comp hz_q).prod hz_p)
    have hed := ComputableInPolyTime.listGetDWithInput (hq_dir.comp hz_q) hz_p (0, 0)
    have hed1 := (ComputableInPolyTime.fst encUnary encUnary).comp hed
    exact ComputableInPolyTime.bool_or'
      (ComputableInPolyTime.bool_not.comp
        (ComputableInPolyTime.bitsGetDWithInput (hq_bits.comp hz_q) hnp false))
      (ComputableInPolyTime.bool_not.comp
        (ComputableInPolyTime.bitsGetDWithInput (hq_bits.comp hz_q) hed1 false))
  -- `exactEdgeRawFeas`
  let encQAH := encPair encQ (encPair encUnary encUnary)
  have hfeas : ComputableInPolyTime
      (fun z : ((GHAInstance.RawGHA × List (ℕ × ℕ)) × List Bool) × (ℕ × ℕ) =>
        exactEdgeRawFeas z.1.1.1 z.1.1.2 z.1.2 z.2.1 z.2.2)
      encQAH encBool := by
    unfold exactEdgeRawFeas
    have hz_q := ComputableInPolyTime.fst encQ (encPair encUnary encUnary)
    have hz_a := (ComputableInPolyTime.fst encUnary encUnary).comp
      (ComputableInPolyTime.snd encQ (encPair encUnary encUnary))
    have hz_h := (ComputableInPolyTime.snd encUnary encUnary).comp
      (ComputableInPolyTime.snd encQ (encPair encUnary encUnary))
    have hz_pref := hq_pref.comp hz_q
    have hz_m := hq_m.comp hz_q
    have hz_bits := hq_bits.comp hz_q
    have hidx := ComputableInPolyTime.unary_add.comp
      ((ComputableInPolyTime.unary_mul.comp (hz_a.prod hz_m)).prod hz_h)
    have hp1 := ComputableInPolyTime.bitsGetDWithInput hz_pref hidx false
    have hc1 := ComputableInPolyTime.bitsGetDWithInput hz_bits hz_a false
    have hbeq : ComputableInPolyTime
        (fun z : ((GHAInstance.RawGHA × List (ℕ × ℕ)) × List Bool) × (ℕ × ℕ) =>
          z.1.1.1.2.2.getD (z.2.1 * z.1.1.1.1.2 + z.2.2) false == z.1.2.getD z.2.1 false)
        encQAH encBool := by
      have h := ComputableInPolyTime.bool_or'
        (ComputableInPolyTime.bool_and' hp1 hc1)
        (ComputableInPolyTime.bool_and'
          (ComputableInPolyTime.bool_not.comp hp1)
          (ComputableInPolyTime.bool_not.comp hc1))
      have heq :
          (fun z : ((GHAInstance.RawGHA × List (ℕ × ℕ)) × List Bool) × (ℕ × ℕ) =>
            ((z.1.1.1.2.2.getD (z.2.1 * z.1.1.1.1.2 + z.2.2) false && z.1.2.getD z.2.1 false) ||
              (!z.1.1.1.2.2.getD (z.2.1 * z.1.1.1.1.2 + z.2.2) false &&
                !z.1.2.getD z.2.1 false))) =
          (fun z : ((GHAInstance.RawGHA × List (ℕ × ℕ)) × List Bool) × (ℕ × ℕ) =>
            z.1.1.1.2.2.getD (z.2.1 * z.1.1.1.1.2 + z.2.2) false == z.1.2.getD z.2.1 false) := by
        funext z
        cases z.1.1.1.2.2.getD (z.2.1 * z.1.1.1.1.2 + z.2.2) false <;>
          cases z.1.2.getD z.2.1 false <;> rfl
      exact heq ▸ h
    have hall : ComputableInPolyTime
        (fun z : ((GHAInstance.RawGHA × List (ℕ × ℕ)) × List Bool) × (ℕ × ℕ) =>
          (List.range z.1.1.2.length).all fun p =>
            let e := z.1.1.2.getD p (0, 0)
            if decide (e.2 = z.2.1) then
              if z.1.2.getD (z.1.1.1.1.1 + p) false then
                z.1.1.1.2.2.getD (e.1 * z.1.1.1.1.2 + z.2.2) false
              else if !z.1.2.getD e.1 false then
                !z.1.1.1.2.2.getD (e.1 * z.1.1.1.1.2 + z.2.2) false
              else true
            else true)
        encQAH encBool := by
      refine ComputableInPolyTime.allWithInput (hq_drng.comp hz_q) ?_
      have hw_z := ComputableInPolyTime.fst encQAH encUnary
      have hw_p := ComputableInPolyTime.snd encQAH encUnary
      have hw_q := hz_q.comp hw_z
      have hed := ComputableInPolyTime.listGetDWithInput (hq_dir.comp hw_q) hw_p (0, 0)
      have hed1 := (ComputableInPolyTime.fst encUnary encUnary).comp hed
      have hed2 := (ComputableInPolyTime.snd encUnary encUnary).comp hed
      have hnp := ComputableInPolyTime.unary_add.comp ((hq_n.comp hw_q).prod hw_p)
      have hidx' := ComputableInPolyTime.unary_add.comp
        ((ComputableInPolyTime.unary_mul.comp (hed1.prod (hq_m.comp hw_q))).prod (hz_h.comp hw_z))
      have hpref' := ComputableInPolyTime.bitsGetDWithInput (hq_pref.comp hw_q) hidx' false
      have hbp := ComputableInPolyTime.bitsGetDWithInput (hq_bits.comp hw_q) hnp false
      have hb1 := ComputableInPolyTime.bitsGetDWithInput (hq_bits.comp hw_q) hed1 false
      exact (ComputableInPolyTime.unary_beq hed2 (hz_a.comp hw_z)).ite
        (hbp.ite hpref'
          ((ComputableInPolyTime.bool_not.comp hb1).ite
            (ComputableInPolyTime.bool_not.comp hpref')
            (ComputableInPolyTime.const true)))
        (ComputableInPolyTime.const true)
    exact ComputableInPolyTime.bool_and' hbeq hall
  -- `exactEdgeRawCosts`
  have hcosts : ComputableInPolyTime
      (fun q : (GHAInstance.RawGHA × List (ℕ × ℕ)) × List Bool =>
        exactEdgeRawCosts q.1.1 q.1.2 q.2)
      encQ (encList encNat) := by
    unfold exactEdgeRawCosts
    refine ComputableInPolyTime.flatMapWithInput hq_mrng ?_
    let encQA := encPair encQ encUnary
    refine ComputableInPolyTime.mapWithInput
      (hq_mrng.comp (ComputableInPolyTime.fst encQ encUnary)) ?_
    have hw_q := (ComputableInPolyTime.fst encQ encUnary).comp
      (ComputableInPolyTime.fst encQA encUnary)
    have hw_a := (ComputableInPolyTime.snd encQ encUnary).comp
      (ComputableInPolyTime.fst encQA encUnary)
    have hw_h := ComputableInPolyTime.snd encQA encUnary
    have hw_f := hfeas.comp (hw_q.prod (hw_a.prod hw_h))
    exact (ComputableInPolyTime.unary_lt.comp (hw_a.prod (hq_n.comp hw_q))).ite
      (hw_f.ite (ComputableInPolyTime.const 0) (ComputableInPolyTime.const 1))
      (ComputableInPolyTime.const 0)
  -- `exactEdgeRawAlloc`
  have halloc : ComputableInPolyTime
      (fun q : (GHAInstance.RawGHA × List (ℕ × ℕ)) × List Bool =>
        exactEdgeRawAlloc q.1.1 q.1.2 q.2)
      encQ (encList encNat) := by
    unfold exactEdgeRawAlloc
    have hass := computableInPolyTime_hungarianAssignment.comp
      ((hq_m.prod (ComputableInPolyTime.const 1)).prod hcosts)
    exact ComputableInPolyTime.listTakeWithInput hass hq_n
  -- `allocFeas`
  have hallocFeas : ComputableInPolyTime
      (fun q : (GHAInstance.RawGHA × List (ℕ × ℕ)) × List Bool =>
        (List.range q.1.1.1.1).all fun a =>
          exactEdgeRawFeas q.1.1 q.1.2 q.2 a ((exactEdgeRawAlloc q.1.1 q.1.2 q.2).getD a 0))
      encQ encBool := by
    refine ComputableInPolyTime.allWithInput hq_nrng ?_
    have hz_q := ComputableInPolyTime.fst encQ encUnary
    have hz_a := ComputableInPolyTime.snd encQ encUnary
    have hh_bin := ComputableInPolyTime.listGetDWithInput (halloc.comp hz_q) hz_a 0
    have hh_un := ComputableInPolyTime.binary_min_unary.comp ((hq_m.comp hz_q).prod hh_bin)
    have hcomp := hfeas.comp (hz_q.prod (hz_a.prod hh_un))
    have heq :
        (fun z : ((GHAInstance.RawGHA × List (ℕ × ℕ)) × List Bool) × ℕ =>
          exactEdgeRawFeas z.1.1.1 z.1.1.2 z.1.2 z.2
            (min z.1.1.1.1.2 ((exactEdgeRawAlloc z.1.1.1 z.1.1.2 z.1.2).getD z.2 0))) =
        (fun z : ((GHAInstance.RawGHA × List (ℕ × ℕ)) × List Bool) × ℕ =>
          exactEdgeRawFeas z.1.1.1 z.1.1.2 z.1.2 z.2
            ((exactEdgeRawAlloc z.1.1.1 z.1.1.2 z.1.2).getD z.2 0)) := by
      funext z
      congr 1
      set m := z.1.1.1.1.2
      set n := z.1.1.1.1.1
      set inst := hungarianInstBounded m 1 (exactEdgeRawCosts z.1.1.1 z.1.1.2 z.1.2)
      change min m ((inst.assignment.take n).getD z.2 0) = (inst.assignment.take n).getD z.2 0
      by_cases hlt : z.2 < (inst.assignment.take n).length
      · rw [List.getD_eq_getElem (inst.assignment.take n) 0 hlt]
        have hlt_m : z.2 < m := by
          have : (inst.assignment.take n).length ≤ m := by
            rw [List.length_take, inst.length_assignment]
            exact Nat.min_le_right _ _
          omega
        have hget : (inst.assignment.take n)[z.2]'hlt = (inst.assignedCol ⟨z.2, hlt_m⟩).val := by
          simp only [List.getElem_take]
          exact inst.getElem_assignment ⟨z.2, hlt_m⟩
        rw [hget]
        exact Nat.min_eq_right (Nat.le_of_lt (inst.assignedCol ⟨z.2, hlt_m⟩).isLt)
      · rw [List.getD_eq_default (inst.assignment.take n) 0 (Nat.le_of_not_lt hlt)]
        simp
    exact heq ▸ hcomp
  -- `envyCnt` and `happyCnt`
  have henvyCnt : ComputableInPolyTime
      (fun q : (GHAInstance.RawGHA × List (ℕ × ℕ)) × List Bool =>
        ((List.range q.1.1.1.1).filter fun a' =>
          (List.range q.1.2.length).any fun p =>
            decide ((q.1.2.getD p (0, 0)).1 = a') && q.2.getD (q.1.1.1.1 + p) false).length)
      encQ encUnary := by
    refine (ComputableInPolyTime.length_list encUnary).comp
      (ComputableInPolyTime.filterWithInput hq_nrng ?_)
    let encQA' := encPair encQ encUnary
    refine ComputableInPolyTime.anyWithInput
      (hq_drng.comp (ComputableInPolyTime.fst encQ encUnary)) ?_
    have hw_q := (ComputableInPolyTime.fst encQ encUnary).comp
      (ComputableInPolyTime.fst encQA' encUnary)
    have hw_a' := (ComputableInPolyTime.snd encQ encUnary).comp
      (ComputableInPolyTime.fst encQA' encUnary)
    have hw_p := ComputableInPolyTime.snd encQA' encUnary
    have hed1 := (ComputableInPolyTime.fst encUnary encUnary).comp
      (ComputableInPolyTime.listGetDWithInput (hq_dir.comp hw_q) hw_p (0, 0))
    have hnp := ComputableInPolyTime.unary_add.comp ((hq_n.comp hw_q).prod hw_p)
    exact ComputableInPolyTime.bool_and'
      (ComputableInPolyTime.unary_beq hed1 hw_a')
      (ComputableInPolyTime.bitsGetDWithInput (hq_bits.comp hw_q) hnp false)
  have hhappyCnt : ComputableInPolyTime
      (fun q : (GHAInstance.RawGHA × List (ℕ × ℕ)) × List Bool =>
        ((List.range q.1.1.1.1).filter fun a => q.2.getD a false).length)
      encQ encUnary := by
    refine (ComputableInPolyTime.length_list encUnary).comp
      (ComputableInPolyTime.filterWithInput hq_nrng ?_)
    exact ComputableInPolyTime.bitsGetDWithInput
      (hq_bits.comp (ComputableInPolyTime.fst encQ encUnary))
      (ComputableInPolyTime.snd encQ encUnary) false
  unfold exactEdgeEvalGuess
  exact (ComputableInPolyTime.bool_and' hvalid hallocFeas).ite
    ((ComputableInPolyTime.optionSome encCand).comp ((henvyCnt.prod hhappyCnt).prod halloc))
    (ComputableInPolyTime.const none)

private theorem computableInPolyTime_exactEdgeStep :
    ComputableInPolyTime exactEdgeStep encExactEdgeState encExactEdgeState := by
  let encEdge := encPair encUnary encUnary
  let encCand := encPair (encPair encUnary encUnary) (encList encNat)
  let encBody := encExactEdgeBody
  unfold exactEdgeStep
  refine ComputableInPolyTime.optionElimWithInput
    ComputableInPolyTime.id'
    (ComputableInPolyTime.const none) ?_
  let encSB := encPair encExactEdgeState encBody
  have hb_raw : ComputableInPolyTime (fun p : ExactEdgeState × ExactEdgeBody => p.2.1)
      encSB GHAInstance.encRawGHA :=
    (ComputableInPolyTime.fst GHAInstance.encRawGHA _).comp
      (ComputableInPolyTime.snd encExactEdgeState encBody)
  have hb_dir : ComputableInPolyTime (fun p : ExactEdgeState × ExactEdgeBody => p.2.2.1)
      encSB (encList encEdge) :=
    ((ComputableInPolyTime.fst (encList encEdge) _).comp
      (ComputableInPolyTime.snd GHAInstance.encRawGHA _)).comp
      (ComputableInPolyTime.snd encExactEdgeState encBody)
  have hb_cur : ComputableInPolyTime (fun p : ExactEdgeState × ExactEdgeBody => p.2.2.2.1)
      encSB (encOption encBits) :=
    ((ComputableInPolyTime.fst (encOption encBits) (encOption encCand)).comp
      ((ComputableInPolyTime.snd (encList encEdge) _).comp
        (ComputableInPolyTime.snd GHAInstance.encRawGHA _))).comp
      (ComputableInPolyTime.snd encExactEdgeState encBody)
  have hb_best : ComputableInPolyTime (fun p : ExactEdgeState × ExactEdgeBody => p.2.2.2.2)
      encSB (encOption encCand) :=
    ((ComputableInPolyTime.snd (encOption encBits) (encOption encCand)).comp
      ((ComputableInPolyTime.snd (encList encEdge) _).comp
        (ComputableInPolyTime.snd GHAInstance.encRawGHA _))).comp
      (ComputableInPolyTime.snd encExactEdgeState encBody)
  refine ComputableInPolyTime.optionElimWithInput hb_cur (ComputableInPolyTime.const none) ?_
  have hw_p := ComputableInPolyTime.fst encSB encBits
  have hw_bits := ComputableInPolyTime.snd encSB encBits
  have hcand := computableInPolyTime_exactEdgeEvalGuess.comp
    (((hb_raw.comp hw_p).prod (hb_dir.comp hw_p)).prod hw_bits)
  have hbest' := computableInPolyTime_betterOHHAAN.comp ((hb_best.comp hw_p).prod hcand)
  exact (ComputableInPolyTime.optionSome encBody).comp
    ((hb_raw.comp hw_p).prod
      ((hb_dir.comp hw_p).prod
        ((computableInPolyTime_nextBits.comp hw_bits).prod hbest')))

private theorem computableInPolyTime_exactEdgeFin :
    ComputableInPolyTime exactEdgeFin encExactEdgeState (encOption (encList encNat)) := by
  let encEdge := encPair encUnary encUnary
  let encCand := encPair (encPair encUnary encUnary) (encList encNat)
  unfold exactEdgeFin
  refine ComputableInPolyTime.optionElimWithInput
    ComputableInPolyTime.id' (ComputableInPolyTime.const none) ?_
  let encSB := encPair encExactEdgeState encExactEdgeBody
  have hb_best : ComputableInPolyTime (fun p : ExactEdgeState × ExactEdgeBody => p.2.2.2.2)
      encSB (encOption encCand) :=
    ((ComputableInPolyTime.snd (encOption encBits) (encOption encCand)).comp
      ((ComputableInPolyTime.snd (encList encEdge) _).comp
        (ComputableInPolyTime.snd GHAInstance.encRawGHA _))).comp
      (ComputableInPolyTime.snd encExactEdgeState encExactEdgeBody)
  refine ComputableInPolyTime.optionElimWithInput hb_best (ComputableInPolyTime.const none) ?_
  exact (ComputableInPolyTime.optionSome (encList encNat)).comp
    ((ComputableInPolyTime.snd (encPair encUnary encUnary) (encList encNat)).comp
      (ComputableInPolyTime.snd encSB encCand))

/-! ### Encoding-Length Bound Along the Trajectory -/

private theorem length_encExactEdgeState_le (x : GHAInstance) :
    ∀ j ≤ exactEdgeRounds x,
      (encExactEdgeState (exactEdgeStep^[j] (exactEdgeInit x))).length ≤
        200 * (x.numAgents + x.numHouses + 1) ^ 3 := by
  set n := x.numAgents
  set m := x.numHouses
  set S := n + m + 1
  have hS1 : 1 ≤ S := by omega
  have hS2 : S ^ 2 ≤ S ^ 3 := Nat.pow_le_pow_right hS1 (by decide)
  have hS0 : 1 ≤ S ^ 3 := Nat.one_le_pow 3 S hS1
  have hraw_len : (GHAInstance.encRawGHA x.toRaw).length ≤ 6 * S ^ 2 :=
    x.length_encGHAInstance_le
  have hdir_len_val : (rawDirEdges x.toRaw).length ≤ n * n := by
    have h1 := length_rawDirEdges x
    have h2 : 2 * x.graph.edgeFinset.card ≤ n * n := by
      rw [← x.graph.sum_degrees_eq_twice_card_edges]
      calc ∑ v : Fin n, x.graph.degree v
          ≤ ∑ _v : Fin n, n := Finset.sum_le_sum fun v _ =>
            (x.graph.degree_lt_card_verts v).le.trans_eq (Fintype.card_fin n)
        _ = n * n := by simp
    omega
  have hdir_enc :
      (encList (encPair encUnary encUnary) (rawDirEdges x.toRaw)).length ≤ 16 * S ^ 3 := by
    have h1 := length_encList_le_of_forall (enc := encPair encUnary encUnary)
      (rawDirEdges x.toRaw) (B := 3 * n + 2) (fun e he => by
        obtain ⟨h1, h2, _⟩ := (mem_rawDirEdges_iff x e).mp he
        rw [length_encPair, encUnary_apply, encUnary_apply, List.length_replicate,
          List.length_replicate]
        omega)
    have hS3 : n * n * (2 * (3 * n + 2) + 1) ≤ 16 * S ^ 3 := by
      have hnS : n + 1 ≤ S := by omega
      have h1 : n * n ≤ S * S := Nat.mul_le_mul (by omega) (by omega)
      have h2 : 2 * (3 * n + 2) + 1 ≤ 16 * S := by omega
      calc n * n * (2 * (3 * n + 2) + 1) ≤ (S * S) * (16 * S) := Nat.mul_le_mul h1 h2
        _ = 16 * S ^ 3 := by ring
    have hmul : (rawDirEdges x.toRaw).length * (2 * (3 * n + 2) + 1) ≤
        n * n * (2 * (3 * n + 2) + 1) :=
      Nat.mul_le_mul_right _ hdir_len_val
    omega
  intro j hj
  by_cases hnm : n ≤ m
  · have hr : exactEdgeRounds x = 2 ^ (n + 2 * x.graph.edgeFinset.card) := by
      unfold exactEdgeRounds; simp [n, m, hnm]
    rw [hr] at hj
    rw [exactEdgeStep_iterate_of_le x hnm j hj]
    simp only [encExactEdgeState, encOption_some, List.length_cons, encExactEdgeBody,
      length_encPair]
    have hbits_len :
        (encOption encBits (if j < 2 ^ (n + 2 * x.graph.edgeFinset.card) then
          some (bitsOfNat (n + (rawDirEdges x.toRaw).length) j) else none)).length ≤ 2 * S ^ 2 := by
      split_ifs
      · simp only [encOption_some, List.length_cons, encBits_apply, length_bitsOfNat]
        have hnS : n + 1 ≤ S := by omega
        nlinarith
      · simp
    have hbest_len :
        (encOption (encPair (encPair encUnary encUnary) (encList encNat))
          (exactEdgeBestAt x j)).length ≤ 16 * S ^ 2 := by
      cases hbj : exactEdgeBestAt x j with
      | none => simp
      | some v =>
        obtain ⟨hl_val, henvy_v, hhappy_v⟩ := exactEdgeBestAt_sound x hnm j v hbj
        have he_le : v.1.1 ≤ n := by
          rw [← henvy_v, envy_eq_card]
          exact (Finset.card_filter_le ..).trans_eq (Fintype.card_fin n)
        have hh_le : v.1.2 ≤ n := by
          rw [← hhappy_v, happiness_eq_card]
          exact (Finset.card_filter_le ..).trans_eq (Fintype.card_fin n)
        have hl_enc : (encList encNat v.2).length ≤ n * (2 * (m + 1) + 1) := by
          have h1 := length_encList_le_of_forall (enc := encNat) v.2 (B := m + 1) (fun a ha => by
            obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
            have hlt : v.2[i]'hi < m := hl_val.2.1 i hi
            have := length_encNat_le_add_one (v.2[i]'hi)
            omega)
          rwa [hl_val.1] at h1
        simp only [encOption_some, List.length_cons, length_encPair, encUnary_apply,
          List.length_replicate]
        have hSeq : S = n + m + 1 := rfl
        nlinarith
    nlinarith
  · have hr : exactEdgeRounds x = 0 := by
      unfold exactEdgeRounds; simp [n, m, hnm]
    have hj0 : j = 0 := by omega
    subst hj0
    simp only [Function.iterate_zero, id_eq, exactEdgeInit, GHAInstance.toRaw_eq]
    have hdec : decide (n ≤ m) = false := decide_eq_false hnm
    change (encExactEdgeState (some (x.toRaw, rawDirEdges x.toRaw,
      if decide (n ≤ m) then some (List.replicate (n + (rawDirEdges x.toRaw).length) false)
      else none, none))).length ≤ 200 * S ^ 3
    rw [hdec]
    simp only [Bool.false_eq_true, ↓reduceIte, encExactEdgeState, encOption_some, List.length_cons,
      encExactEdgeBody, length_encPair, encOption_none, List.length_nil]
    nlinarith

/-- **Theorem 5 (`thm:exp-edge`, `exact.tex:27`) + Remark (`exact.tex:97`)**:
`solveExactEdge` solves **OHAAN** and **OHHAAN** (outputting an optimal allocation) in time
`2^{n + 2|E_A|} · (n + m)^{O(1)}` on a native multi-tape Turing machine. -/
theorem thm_exp_edge :
    ∃ e : ℕ, ComputableInTimeO solveExactEdge GHAInstance.encGHAInstance
      (encOption (encList encNat))
      (fun x =>
        (2 : ℝ) ^ (x.numAgents + 2 * x.graph.edgeFinset.card) *
          ((x.numAgents + x.numHouses + 1 : ℕ) : ℝ) ^ e) := by
  have hiter := exists_computableInTimeAndSpace_iterateWhile
    computableInPolyTime_exactEdgeInit
    computableInPolyTime_exactEdgeStep
    computableInPolyTime_exactEdgeFin
    (r := exactEdgeRounds)
    (l := fun x => 200 * (x.numAgents + x.numHouses + 1) ^ 3)
    length_encExactEdgeState_le
    (fun x k hk => by
      by_cases hnm : x.numAgents ≤ x.numHouses
      · have hr : exactEdgeRounds x = 2 ^ (x.numAgents + 2 * x.graph.edgeFinset.card) := by
          simp [exactEdgeRounds, hnm]
        rw [hr] at hk
        rw [exactEdgeStep_iterate_of_le x hnm (k + 1) hk]
        simp [encExactEdgeState]
      · have hr : exactEdgeRounds x = 0 := by simp [exactEdgeRounds, hnm]
        omega)
    (fun x => by
      by_cases hnm : x.numAgents ≤ x.numHouses
      · have hr : exactEdgeRounds x = 2 ^ (x.numAgents + 2 * x.graph.edgeFinset.card) := by
          simp [exactEdgeRounds, hnm]
        rw [hr, Function.iterate_succ_apply', exactEdgeStep_iterate_of_le x hnm _ le_rfl]
        simp [exactEdgeStep, encExactEdgeState]
      · have hr : exactEdgeRounds x = 0 := by simp [exactEdgeRounds, hnm]
        rw [hr, Function.iterate_one]
        simp [exactEdgeInit, exactEdgeStep, GHAInstance.toRaw_eq, hnm, encExactEdgeState])
  obtain ⟨c, d, hcomp⟩ := hiter
  refine ⟨3 * d, c * 2 * 220 ^ d, _, _, fun x => ?_, hcomp⟩
  have hr_le : exactEdgeRounds x + 1 ≤ 2 * 2 ^ (x.numAgents + 2 * x.graph.edgeFinset.card) := by
    unfold exactEdgeRounds
    split_ifs
    · have : 1 ≤ 2 ^ (x.numAgents + 2 * x.graph.edgeFinset.card) := Nat.one_le_two_pow
      omega
    · have : 1 ≤ 2 ^ (x.numAgents + 2 * x.graph.edgeFinset.card) := Nat.one_le_two_pow
      omega
  have hlen_le :
      200 * (x.numAgents + x.numHouses + 1) ^ 3 + (GHAInstance.encGHAInstance x).length + 1 ≤
        220 * (x.numAgents + x.numHouses + 1) ^ 3 := by
    have h1 := x.length_encGHAInstance_le
    have hS1 : 1 ≤ x.numAgents + x.numHouses + 1 := by omega
    have hS2 : (x.numAgents + x.numHouses + 1) ^ 2 ≤ (x.numAgents + x.numHouses + 1) ^ 3 :=
      Nat.pow_le_pow_right hS1 (by decide)
    have hS0 : 1 ≤ (x.numAgents + x.numHouses + 1) ^ 3 :=
      Nat.one_le_pow 3 (x.numAgents + x.numHouses + 1) hS1
    nlinarith
  have hpow_le :
      (200 * (x.numAgents + x.numHouses + 1) ^ 3 + (GHAInstance.encGHAInstance x).length + 1) ^ d ≤
        220 ^ d * (x.numAgents + x.numHouses + 1) ^ (3 * d) := by
    calc (200 * (x.numAgents + x.numHouses + 1) ^ 3 +
            (GHAInstance.encGHAInstance x).length + 1) ^ d
        ≤ (220 * (x.numAgents + x.numHouses + 1) ^ 3) ^ d := Nat.pow_le_pow_left hlen_le d
      _ = 220 ^ d * ((x.numAgents + x.numHouses + 1) ^ 3) ^ d := Nat.mul_pow ..
      _ = 220 ^ d * (x.numAgents + x.numHouses + 1) ^ (3 * d) := by rw [← Nat.pow_mul]
  have hnat :
      c * (exactEdgeRounds x + 1) *
        (200 * (x.numAgents + x.numHouses + 1) ^ 3 +
          (GHAInstance.encGHAInstance x).length + 1) ^ d ≤
      c * 2 * 220 ^ d *
        (2 ^ (x.numAgents + 2 * x.graph.edgeFinset.card) *
          (x.numAgents + x.numHouses + 1) ^ (3 * d)) := by
    calc c * (exactEdgeRounds x + 1) *
          (200 * (x.numAgents + x.numHouses + 1) ^ 3 +
            (GHAInstance.encGHAInstance x).length + 1) ^ d
        ≤ c * (2 * 2 ^ (x.numAgents + 2 * x.graph.edgeFinset.card)) *
            (220 ^ d * (x.numAgents + x.numHouses + 1) ^ (3 * d)) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left c hr_le) hpow_le
      _ = c * 2 * 220 ^ d *
            (2 ^ (x.numAgents + 2 * x.graph.edgeFinset.card) *
              (x.numAgents + x.numHouses + 1) ^ (3 * d)) := by ring
  have hcast :
      ((c * (exactEdgeRounds x + 1) *
        (200 * (x.numAgents + x.numHouses + 1) ^ 3 +
          (GHAInstance.encGHAInstance x).length + 1) ^ d : ℕ) : ℝ) ≤
      ((c * 2 * 220 ^ d *
        (2 ^ (x.numAgents + 2 * x.graph.edgeFinset.card) *
          (x.numAgents + x.numHouses + 1) ^ (3 * d)) : ℕ) : ℝ) :=
    Nat.cast_le.mpr hnat
  have hnonneg : (0 : ℝ) ≤ ((c * 2 * 220 ^ d : ℕ) : ℝ) := Nat.cast_nonneg _
  have hcast' :
      ((c * (exactEdgeRounds x + 1) *
        (200 * (x.numAgents + x.numHouses + 1) ^ 3 +
          (GHAInstance.encGHAInstance x).length + 1) ^ d : ℕ) : ℝ) ≤
      ((c * 2 * 220 ^ d : ℕ) : ℝ) *
        ((2 : ℝ) ^ (x.numAgents + 2 * x.graph.edgeFinset.card) *
          ((x.numAgents + x.numHouses + 1 : ℕ) : ℝ) ^ (3 * d)) := by
    simpa [Nat.cast_mul, Nat.cast_pow] using hcast
  linarith

end Papers.arxiv_2505_00296

