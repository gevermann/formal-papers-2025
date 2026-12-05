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
public import Papers.arxiv_2505_00296.RadixCounter
public import Papers.arxiv_2505_00296.MinVertexCover
public import Papers.arxiv_2505_00296.VertexCoverEval
public import CslibFrontier.Computability.Complexity.FineGrained.FunctionRates

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeTermination
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# XP Algorithm Parameterized by Vertex Cover Number (`thm:xp-vc`, `vc.tex:12-89`)

This module formalizes **Theorem 7 (`thm:xp-vc`, `vc.tex:12`)**, **Algorithm 4 (`vc.tex:68-86`)**,
and the accompanying **Remark (`vc.tex:89`)**:
- `solveVcGivenCover`: Algorithm 4 taking an instance `x` and a vertex cover `S` of `x.graph`,
  enumerating `(φ|_S, C)` in `(2m)^{|S|}` guesses via `nextVcPair`.
- `solveVcXP`: unified two-phase algorithm on `x : GHAInstance` alone — Phase 1 (`MinVertexCover`)
  computes a minimum vertex cover `S*` of size `τ(G)` in `O(2^{τ(G)} · n^{O(1)})` time, and Phase 2
  runs Algorithm 4 on `S*` in `O((2m)^{τ(G)} · (n + m)^{O(1)})` time.
- `solveVcXP_correct` / `solveVcGivenCover_correct`: full correctness for both **OHAAN** and
  **OHHAAN** (outputting an optimal allocation whenever `n ≤ m`, and `none` otherwise).
- `thm_xp_vc`: `solveVcXP` runs in time `O((2 · max m 1)^{τ(G)} · (n + m + 1)^e)` on a native
  multi-tape Turing machine (`Cslib.Complexity.ComputableInTimeO`).
- `thm_xp_vc_of_cover`: corollary bounding the runtime by `O((2 · max m 1)^k · (n + m + 1)^e)` for
  any graph admitting a vertex cover of size `≤ k`.
-/

public section

namespace Papers.arxiv_2505_00296

open Turing.MultiTapeTM Cslib.Complexity

/-! ## Algorithm 4 (Given Cover) and Unified Two-Phase XP Algorithm (`thm:xp-vc`) -/

/-- Phase 2 loop state: `(vertex cover S, current (hs, cs) counter, best-so-far)`. -/
abbrev VCPhase2Body :=
  List ℕ × Option (List ℕ × List Bool) × Option ((ℕ × ℕ) × List ℕ)

/-- Unified two-phase XP loop body: `(raw, phase2Flag, phase1State, phase2Body)`. -/
abbrev VCXPBody :=
  GHAInstance.RawGHA × Bool × VCPhase1State × VCPhase2Body

/-- Unified two-phase XP loop state (`none` halts `iterateWhile`). -/
abbrev VCXPState := Option VCXPBody

/-- Canonical encoding of `VCPhase2Body`. -/
@[expose] def encVCPhase2Body : VCPhase2Body ↪ List Bool :=
  encPair (encList encUnary)
    (encPair (encOption (encPair (encList encUnary) encBits))
      (encOption (encPair (encPair encUnary encUnary) (encList encNat))))

/-- Canonical encoding of `VCXPBody`. -/
@[expose] def encVCXPBody : VCXPBody ↪ List Bool :=
  encPair GHAInstance.encRawGHA
    (encPair encBool (encPair encVCPhase1State encVCPhase2Body))

/-- Canonical encoding of `VCXPState`. -/
@[expose] def encVCXPState : VCXPState ↪ List Bool :=
  encOption encVCXPBody

/-- One step of Phase 2 (Algorithm 4) given `(raw, p2)`. -/
@[expose] def vcPhase2Step (raw : GHAInstance.RawGHA) (p2 : VCPhase2Body) : Option VCPhase2Body :=
  let S := p2.1
  let cur := p2.2.1
  let best := p2.2.2
  cur.elim none fun pair =>
    let cand := vcEvalGuess raw S pair.1 pair.2
    some (S, nextVcPair raw.1.2 pair, betterOHHAAN best cand)

/-- Initialize unified two-phase XP loop state from `x : GHAInstance`. -/
@[expose] def vcXPInit (x : GHAInstance) : VCXPState :=
  let raw := x.toRaw
  let n := raw.1.1
  let m := raw.1.2
  if decide (n ≤ m) then
    if decide (n = 0) then
      some (raw, true, (0, [], none), ([], none, some ((0, 0), [])))
    else
      some (raw, false, (0, [([], 0)], none), ([], none, none))
  else
    some (raw, true, (0, [], none), ([], none, none))

/-- One iteration step of the unified two-phase XP algorithm. -/
@[expose] def vcXPStep (st : VCXPState) : VCXPState :=
  st.elim none fun body =>
    let raw := body.1
    let phase2 := body.2.1
    let p1 := body.2.2.1
    let p2 := body.2.2.2
    if phase2 then
      (vcPhase2Step raw p2).elim none fun p2' => some (raw, true, p1, p2')
    else
      p1.2.2.elim
        (some (raw, false, vcPhase1Step raw p1, p2))
        (fun S =>
          some (raw, true, p1,
            (S, some (List.replicate S.length 0, List.replicate S.length false), none)))

/-- Extract the optimal allocation from the final XP loop state. -/
@[expose] def vcXPFin (st : VCXPState) : Option (List ℕ) :=
  st.elim none fun body =>
    body.2.2.2.2.2.elim none fun b => some b.2

/-- Exact number of rounds executed by `solveVcXP` on `x`. -/
noncomputable def vcXPRounds (x : GHAInstance) : ℕ :=
  if 0 < x.numAgents ∧ x.numAgents ≤ x.numHouses then
    vcPhase1TotalSteps x + 1 + (2 * x.numHouses) ^ minVertexCoverNum x.graph
  else 0

/-- **Unified XP Algorithm (`thm:xp-vc`, `vc.tex:12-89`)**: computes an optimal allocation for
**OHAAN** and **OHHAAN** on any `GHAInstance` (without requiring a vertex cover in the input). -/
noncomputable def solveVcXP (x : GHAInstance) : Option (List ℕ) :=
  vcXPFin (vcXPStep^[vcXPRounds x] (vcXPInit x))

/-- Initialize Algorithm 4 directly into Phase 2 with a given vertex cover `S`. -/
@[expose] def vcGivenCoverInit (x : GHAInstance) (S : List ℕ) : VCXPState :=
  let raw := x.toRaw
  let n := raw.1.1
  let m := raw.1.2
  if decide (n ≤ m) then
    if decide (n = 0) then
      some (raw, true, (0, [], none), (S, none, some ((0, 0), [])))
    else
      some (raw, true, (0, [], none),
        (S, some (List.replicate S.length 0, List.replicate S.length false), none))
  else
    some (raw, true, (0, [], none), (S, none, none))

/-- Exact number of rounds executed by Algorithm 4 given vertex cover `S`. -/
@[expose] def vcGivenCoverRounds (x : GHAInstance) (S : List ℕ) : ℕ :=
  if 0 < x.numAgents ∧ x.numAgents ≤ x.numHouses then (2 * x.numHouses) ^ S.length else 0

/-- **Algorithm 4 (`vc.tex:68-86`)**: computes an optimal allocation for **OHAAN** and **OHHAAN**
given an instance `x` and a vertex cover `S` of `x.graph`. -/
@[expose] def solveVcGivenCover (x : GHAInstance) (S : List ℕ) : Option (List ℕ) :=
  vcXPFin (vcXPStep^[vcGivenCoverRounds x S] (vcGivenCoverInit x S))

/-! ## Phase 2 Loop Invariant and Full Correctness -/

private def vcPhase2BestAt (x : GHAInstance) (S : List ℕ) : ℕ → Option ((ℕ × ℕ) × List ℕ)
  | 0 => none
  | j + 1 =>
    let pair := vcPairOfNat x.numHouses S.length j
    betterOHHAAN (vcPhase2BestAt x S j) (vcEvalGuess x.toRaw S pair.1 pair.2)

private theorem vcXPStep_phase2_iterate (x : GHAInstance) (hm : 0 < x.numHouses)
    (p1 : VCPhase1State) (S : List ℕ) :
    ∀ j ≤ (2 * x.numHouses) ^ S.length,
      vcXPStep^[j]
        (some (x.toRaw, true, p1,
          (S, some (List.replicate S.length 0, List.replicate S.length false), none))) =
      some (x.toRaw, true, p1,
        (S,
          if j < (2 * x.numHouses) ^ S.length then some (vcPairOfNat x.numHouses S.length j)
          else none,
          vcPhase2BestAt x S j)) := by
  intro j
  induction j with
  | zero =>
    intro _
    have hpos : 0 < (2 * x.numHouses) ^ S.length := Nat.pow_pos (by omega)
    simp [vcPhase2BestAt, hpos, vcPairOfNat_zero]
  | succ j ih =>
    intro hj
    rw [Function.iterate_succ_apply', ih (by omega)]
    have hj_lt : j < (2 * x.numHouses) ^ S.length := by omega
    simp only [hj_lt, ↓reduceIte, vcXPStep, Option.elim_some, vcPhase2Step]
    change some (x.toRaw, true, p1,
      (S, nextVcPair x.numHouses (vcPairOfNat x.numHouses S.length j),
        vcPhase2BestAt x S (j + 1))) = _
    by_cases hj1 : j + 1 < (2 * x.numHouses) ^ S.length
    · rw [nextVcPair_of_lt hm hj1]
      simp [hj1]
    · simp only [hj1, ↓reduceIte]
      have hlast : j = (2 * x.numHouses) ^ S.length - 1 := by omega
      rw [hlast, nextVcPair_last hm]

private theorem vcPhase2BestAt_sound (x : GHAInstance) (hnm : x.numAgents ≤ x.numHouses)
    (S : List ℕ) :
    ∀ j v, vcPhase2BestAt x S j = some v →
      ∃ hl : ValidAllocList x v.2,
        envy x.graph x.prefs (allocOfList hl) = v.1.1 ∧
        happiness x.prefs (allocOfList hl) = v.1.2 := by
  intro j
  induction j with
  | zero => intro v hv; simp [vcPhase2BestAt] at hv
  | succ j ih =>
    intro v hv
    unfold vcPhase2BestAt at hv
    exact betterOHHAAN_sound ih
      (fun w hw => vcEvalGuess_sound x hnm S _ _ w.1.1 w.1.2 w.2 hw) v hv

private theorem vcPhase2BestAt_mono (x : GHAInstance) (S : List ℕ) :
    ∀ j k v, j ≤ k → vcPhase2BestAt x S j = some v →
      ∃ w, vcPhase2BestAt x S k = some w ∧
        (w.1.1 < v.1.1 ∨ (w.1.1 = v.1.1 ∧ v.1.2 ≤ w.1.2)) := by
  intro j k v hjk hv
  induction k with
  | zero =>
    have hj0 : j = 0 := by omega
    subst hj0; exact ⟨v, hv, Or.inr ⟨rfl, le_rfl⟩⟩
  | succ k ih =>
    rcases Nat.eq_or_lt_of_le hjk with rfl | hlt
    · exact ⟨v, hv, Or.inr ⟨rfl, le_rfl⟩⟩
    · obtain ⟨w, hw, hrel⟩ := ih (by omega)
      unfold vcPhase2BestAt
      obtain ⟨w', hw', hrel'⟩ := betterOHHAAN_mono hw
      refine ⟨w', hw', ?_⟩
      rcases hrel with h1 | ⟨he1, hh1⟩ <;> rcases hrel' with h2 | ⟨he2, hh2⟩
      · exact Or.inl (lt_trans h2 h1)
      · exact Or.inl (he2 ▸ h1)
      · exact Or.inl (he1 ▸ h2)
      · exact Or.inr ⟨he2.trans he1, le_trans hh1 hh2⟩

private theorem vcPhase2BestAt_complete (x : GHAInstance) (hnm : x.numAgents ≤ x.numHouses)
    (hm : 0 < x.numHouses) (S : List ℕ) (hS : ValidVertexCoverList x S) :
    ∃ v, vcPhase2BestAt x S ((2 * x.numHouses) ^ S.length) = some v ∧
      ∃ hl : ValidAllocList x v.2,
        IsMinEnvy x.graph x.prefs (allocOfList hl) ∧
        IsOptimallyHappy x.graph x.prefs (allocOfList hl) := by
  let ψ₀ : Fin x.numAgents → Fin x.numHouses := fun a => ⟨a.val, lt_of_lt_of_le a.isLt hnm⟩
  have hψ₀ : IsAllocation ψ₀ := fun a b h => Fin.ext (Fin.mk.inj h)
  have hcomp_one : ∀ (ψ : Fin x.numAgents → Fin x.numHouses), IsAllocation ψ →
      ∃ v, vcPhase2BestAt x S ((2 * x.numHouses) ^ S.length) = some v ∧
        (v.1.1 < envy x.graph x.prefs ψ ∨
          (v.1.1 = envy x.graph x.prefs ψ ∧ happiness x.prefs ψ ≤ v.1.2)) := by
    intro ψ hψ
    let f : Fin S.length → Fin x.numHouses := fun i =>
      ψ ⟨S[i.val], hS.1 _ (List.getElem_mem i.isLt)⟩
    let g : Fin S.length → Bool := fun i =>
      decide (¬ IsEnvious x.graph x.prefs ψ ⟨S[i.val], hS.1 _ (List.getElem_mem i.isLt)⟩)
    obtain ⟨t, ht, hhs, hcs⟩ := exists_nat_vcPairOfNat_eq hm S.length f g
    obtain ⟨e, h, l, heval, hrel⟩ := vcEvalGuess_complete x hnm S hS ψ hψ _ _ hhs hcs
    have hstep : ∃ u, vcPhase2BestAt x S (t + 1) = some u ∧
        (u.1.1 < e ∨ (u.1.1 = e ∧ h ≤ u.1.2)) := by
      unfold vcPhase2BestAt
      exact betterOHHAAN_le heval
    obtain ⟨u, hu, hru⟩ := hstep
    obtain ⟨w, hw, hrw⟩ := vcPhase2BestAt_mono x S (t + 1) _ u ht hu
    refine ⟨w, hw, ?_⟩
    rcases hrel with h1 | ⟨he1, hh1⟩
    · rcases hru with h2 | ⟨he2, _⟩ <;> rcases hrw with h3 | ⟨he3, _⟩ <;> exact Or.inl (by omega)
    · rcases hru with h2 | ⟨he2, hh2⟩ <;> rcases hrw with h3 | ⟨he3, hh3⟩
      · exact Or.inl (by omega)
      · exact Or.inl (by omega)
      · exact Or.inl (by omega)
      · exact Or.inr ⟨by omega, by omega⟩
  obtain ⟨v, hv, _⟩ := hcomp_one ψ₀ hψ₀
  obtain ⟨hl, henvy, hhappy⟩ := vcPhase2BestAt_sound x hnm S _ v hv
  have hmin : IsMinEnvy x.graph x.prefs (allocOfList hl) := by
    refine ⟨allocOfList_injective hl, fun ψ hψ => ?_⟩
    obtain ⟨v', hv', hrel⟩ := hcomp_one ψ hψ
    rw [hv] at hv'; cases hv'
    rw [henvy]
    rcases hrel with hlt | ⟨heq, _⟩ <;> omega
  refine ⟨v, hv, hl, hmin, hmin, fun ψ hψ => ?_⟩
  obtain ⟨v', hv', hrel⟩ := hcomp_one ψ hψ.1
  rw [hv] at hv'; cases hv'
  have he_le : envy x.graph x.prefs ψ ≤ envy x.graph x.prefs (allocOfList hl) :=
    hψ.2 _ (allocOfList_injective hl)
  rw [henvy] at he_le
  rw [hhappy]
  rcases hrel with hlt | ⟨heq, hh⟩
  · omega
  · exact hh

private theorem vcXPStep_phase1_iterate (x : GHAInstance) :
    ∀ j ≤ vcPhase1TotalSteps x,
      vcXPStep^[j] (some (x.toRaw, false, (0, [([], 0)], none), ([], none, none))) =
      some (x.toRaw, false, (vcPhase1Step x.toRaw)^[j] (0, [([], 0)], none), ([], none, none)) := by
  obtain ⟨Sstar, stRest, _, _, _, hmid⟩ := vcPhase1_correct x
  intro j
  induction j with
  | zero => intro _; rfl
  | succ j ih =>
    intro hj
    rw [Function.iterate_succ_apply', ih (by omega), Function.iterate_succ_apply']
    have hnone := (hmid j (by omega)).2.1
    unfold vcXPStep
    simp [hnone]

private theorem empty_alloc_optimal (x : GHAInstance) (hn0 : x.numAgents = 0) :
    ∃ hl : ValidAllocList x [],
      IsMinEnvy x.graph x.prefs (allocOfList hl) ∧
      IsOptimallyHappy x.graph x.prefs (allocOfList hl) := by
  have hl : ValidAllocList x [] := ⟨by simp [hn0], by simp, by simp⟩
  have hmin : IsMinEnvy x.graph x.prefs (allocOfList hl) := by
    refine ⟨allocOfList_injective hl, fun ψ _ => ?_⟩
    have : envy x.graph x.prefs (allocOfList hl) = 0 := by
      rw [envy_eq_card]
      have hcard : (Finset.univ.filter fun a : Fin x.numAgents =>
          IsEnvious x.graph x.prefs (allocOfList hl) a).card ≤ x.numAgents :=
        (Finset.card_filter_le ..).trans_eq (Fintype.card_fin x.numAgents)
      omega
    omega
  refine ⟨hl, hmin, hmin, fun ψ _ => ?_⟩
  have : happiness x.prefs ψ = 0 := by
    rw [happiness_eq_card]
    have hcard : (Finset.univ.filter fun a : Fin x.numAgents => IsHappy x.prefs ψ a).card ≤
        x.numAgents := (Finset.card_filter_le ..).trans_eq (Fintype.card_fin x.numAgents)
    omega
  omega

/-- Correctness of **Algorithm 4 (`solveVcGivenCover`)** for both **OHAAN** and **OHHAAN**. -/
theorem solveVcGivenCover_correct (x : GHAInstance) (S : List ℕ) (hS : ValidVertexCoverList x S) :
    (x.numAgents ≤ x.numHouses →
      ∃ l, solveVcGivenCover x S = some l ∧ ∃ hl : ValidAllocList x l,
        IsMinEnvy x.graph x.prefs (allocOfList hl) ∧
        IsOptimallyHappy x.graph x.prefs (allocOfList hl)) ∧
    (x.numHouses < x.numAgents → solveVcGivenCover x S = none) := by
  constructor
  · intro hnm
    by_cases hn0 : x.numAgents = 0
    · have hr : vcGivenCoverRounds x S = 0 := by simp [vcGivenCoverRounds, hn0]
      unfold solveVcGivenCover
      rw [hr, Function.iterate_zero, id_eq]
      have hinit : vcGivenCoverInit x S =
          some (x.toRaw, true, (0, [], none), (S, none, some ((0, 0), []))) := by
        unfold vcGivenCoverInit; simp [GHAInstance.toRaw_eq, hn0]
      rw [hinit]
      exact ⟨[], rfl, empty_alloc_optimal x hn0⟩
    · have hpos : 0 < x.numAgents := Nat.pos_of_ne_zero hn0
      have hm : 0 < x.numHouses := lt_of_lt_of_le hpos hnm
      have hr : vcGivenCoverRounds x S = (2 * x.numHouses) ^ S.length := by
        unfold vcGivenCoverRounds; simp [hpos, hnm]
      have hinit : vcGivenCoverInit x S =
          some (x.toRaw, true, (0, [], none),
            (S, some (List.replicate S.length 0, List.replicate S.length false), none)) := by
        unfold vcGivenCoverInit; simp [GHAInstance.toRaw_eq, hnm, hn0]
      unfold solveVcGivenCover
      rw [hr, hinit, vcXPStep_phase2_iterate x hm (0, [], none) S _ le_rfl]
      obtain ⟨v, hv, hl, hmin, hopt⟩ := vcPhase2BestAt_complete x hnm hm S hS
      refine ⟨v.2, ?_, hl, hmin, hopt⟩
      simp [vcXPFin, hv]
  · intro hlt
    have hnot : ¬ x.numAgents ≤ x.numHouses := by omega
    have hr : vcGivenCoverRounds x S = 0 := by unfold vcGivenCoverRounds; simp [hnot]
    unfold solveVcGivenCover
    rw [hr, Function.iterate_zero, id_eq]
    simp [vcGivenCoverInit, vcXPFin, GHAInstance.toRaw_eq, hnot]

private theorem vcXPStep_phase1_trans (x : GHAInstance) (hnm : x.numAgents ≤ x.numHouses)
    (hn0 : x.numAgents ≠ 0) {Sstar : List ℕ} {stRest : List (List ℕ × ℕ)}
    (hP1_end : (vcPhase1Step x.toRaw)^[vcPhase1TotalSteps x] (0, [([], 0)], none) =
      (minVertexCoverNum x.graph, stRest, some Sstar)) :
    vcXPStep^[vcPhase1TotalSteps x + 1] (vcXPInit x) =
      some (x.toRaw, true, (minVertexCoverNum x.graph, stRest, some Sstar),
        (Sstar, some (List.replicate Sstar.length 0, List.replicate Sstar.length false),
          none)) := by
  have hinit : vcXPInit x = some (x.toRaw, false, (0, [([], 0)], none), ([], none, none)) := by
    unfold vcXPInit; simp [GHAInstance.toRaw_eq, hnm, hn0]
  rw [hinit, Function.iterate_succ_apply', vcXPStep_phase1_iterate x _ le_rfl, hP1_end]
  simp [vcXPStep]

/-- Correctness of **Theorem 7 (`solveVcXP`)** for both **OHAAN** and **OHHAAN**. -/
theorem solveVcXP_correct (x : GHAInstance) :
    (x.numAgents ≤ x.numHouses →
      ∃ l, solveVcXP x = some l ∧ ∃ hl : ValidAllocList x l,
        IsMinEnvy x.graph x.prefs (allocOfList hl) ∧
        IsOptimallyHappy x.graph x.prefs (allocOfList hl)) ∧
    (x.numHouses < x.numAgents → solveVcXP x = none) := by
  constructor
  · intro hnm
    by_cases hn0 : x.numAgents = 0
    · have hr : vcXPRounds x = 0 := by simp [vcXPRounds, hn0]
      unfold solveVcXP
      rw [hr, Function.iterate_zero, id_eq]
      have hinit : vcXPInit x =
          some (x.toRaw, true, (0, [], none), ([], none, some ((0, 0), []))) := by
        unfold vcXPInit; simp [GHAInstance.toRaw_eq, hn0]
      rw [hinit]
      exact ⟨[], rfl, empty_alloc_optimal x hn0⟩
    · have hpos : 0 < x.numAgents := Nat.pos_of_ne_zero hn0
      have hm : 0 < x.numHouses := lt_of_lt_of_le hpos hnm
      obtain ⟨Sstar, stRest, hSstar_val, hSstar_len, hP1_end, _⟩ := vcPhase1_correct x
      have hr : vcXPRounds x =
          vcPhase1TotalSteps x + 1 + (2 * x.numHouses) ^ Sstar.length := by
        unfold vcXPRounds; rw [hSstar_len]; simp [hpos, hnm]
      have htrans := vcXPStep_phase1_trans x hnm hn0 hP1_end
      unfold solveVcXP
      rw [hr, Nat.add_comm (vcPhase1TotalSteps x + 1) _, Function.iterate_add_apply, htrans,
        vcXPStep_phase2_iterate x hm _ Sstar _ le_rfl]
      obtain ⟨v, hv, hl, hmin, hopt⟩ := vcPhase2BestAt_complete x hnm hm Sstar hSstar_val
      refine ⟨v.2, ?_, hl, hmin, hopt⟩
      simp [vcXPFin, hv]
  · intro hlt
    have hnot : ¬ x.numAgents ≤ x.numHouses := by omega
    have hr : vcXPRounds x = 0 := by unfold vcXPRounds; simp [hnot]
    unfold solveVcXP
    rw [hr, Function.iterate_zero, id_eq]
    simp [vcXPInit, vcXPFin, GHAInstance.toRaw_eq, hnot]

/-! ## Polynomial-Time Step Complexity and Native Multi-Tape TM Runtime (`thm:xp-vc`) -/

private theorem computableInPolyTime_vcXPInit :
    ComputableInPolyTime vcXPInit GHAInstance.encGHAInstance encVCXPState := by
  have hraw : ComputableInPolyTime GHAInstance.toRaw GHAInstance.encGHAInstance
      GHAInstance.encRawGHA := ComputableInPolyTime.id'
  have hn : ComputableInPolyTime (fun x : GHAInstance => x.toRaw.1.1)
      GHAInstance.encGHAInstance encUnary :=
    ((ComputableInPolyTime.fst encUnary encUnary).comp
      (ComputableInPolyTime.fst (encPair encUnary encUnary) (encPair encBits encBits))).comp hraw
  have hm : ComputableInPolyTime (fun x : GHAInstance => x.toRaw.1.2)
      GHAInstance.encGHAInstance encUnary :=
    ((ComputableInPolyTime.snd encUnary encUnary).comp
      (ComputableInPolyTime.fst (encPair encUnary encUnary) (encPair encBits encBits))).comp hraw
  have hnm := ComputableInPolyTime.unary_le.comp (hn.prod hm)
  have hn0 := ComputableInPolyTime.unary_beq hn (ComputableInPolyTime.const 0)
  let mkState (flag : Bool) (p1 : VCPhase1State) (p2 : VCPhase2Body) :
      ComputableInPolyTime (fun x : GHAInstance => (some (x.toRaw, flag, p1, p2) : VCXPState))
        GHAInstance.encGHAInstance encVCXPState :=
    (ComputableInPolyTime.optionSome encVCXPBody).comp
      (hraw.prod ((ComputableInPolyTime.const flag).prod
        ((ComputableInPolyTime.const p1).prod (ComputableInPolyTime.const p2))))
  unfold vcXPInit
  exact hnm.ite
    (hn0.ite
      (mkState true (0, [], none) ([], none, some ((0, 0), [])))
      (mkState false (0, [([], 0)], none) ([], none, none)))
    (mkState true (0, [], none) ([], none, none))

private theorem computableInPolyTime_vcXPStep :
    ComputableInPolyTime vcXPStep encVCXPState encVCXPState := by
  let encPairC := encPair (encList encUnary) encBits
  let encCand := encPair (encPair encUnary encUnary) (encList encNat)
  unfold vcXPStep
  refine ComputableInPolyTime.optionElimWithInput
    ComputableInPolyTime.id' (ComputableInPolyTime.const none) ?_
  let encSB := encPair encVCXPState encVCXPBody
  have hb := ComputableInPolyTime.snd encVCXPState encVCXPBody
  have hb_raw : ComputableInPolyTime (fun p : VCXPState × VCXPBody => p.2.1)
      encSB GHAInstance.encRawGHA :=
    (ComputableInPolyTime.fst GHAInstance.encRawGHA _).comp hb
  have hb_rest := (ComputableInPolyTime.snd GHAInstance.encRawGHA _).comp hb
  have hb_flag : ComputableInPolyTime (fun p : VCXPState × VCXPBody => p.2.2.1)
      encSB encBool :=
    (ComputableInPolyTime.fst encBool _).comp hb_rest
  have hb_p12 := (ComputableInPolyTime.snd encBool _).comp hb_rest
  have hb_p1 : ComputableInPolyTime (fun p : VCXPState × VCXPBody => p.2.2.2.1)
      encSB encVCPhase1State :=
    (ComputableInPolyTime.fst encVCPhase1State encVCPhase2Body).comp hb_p12
  have hb_p2 : ComputableInPolyTime (fun p : VCXPState × VCXPBody => p.2.2.2.2)
      encSB encVCPhase2Body :=
    (ComputableInPolyTime.snd encVCPhase1State encVCPhase2Body).comp hb_p12
  have hp2_step : ComputableInPolyTime
      (fun p : VCXPState × VCXPBody => vcPhase2Step p.2.1 p.2.2.2.2)
      encSB (encOption encVCPhase2Body) := by
    have hS : ComputableInPolyTime (fun p : VCXPState × VCXPBody => p.2.2.2.2.1)
        encSB (encList encUnary) :=
      (ComputableInPolyTime.fst (encList encUnary) _).comp hb_p2
    have hcur : ComputableInPolyTime (fun p : VCXPState × VCXPBody => p.2.2.2.2.2.1)
        encSB (encOption encPairC) :=
      ((ComputableInPolyTime.fst (encOption encPairC) _).comp
        (ComputableInPolyTime.snd (encList encUnary) _)).comp hb_p2
    have hbest : ComputableInPolyTime (fun p : VCXPState × VCXPBody => p.2.2.2.2.2.2)
        encSB (encOption encCand) :=
      ((ComputableInPolyTime.snd (encOption encPairC) _).comp
        (ComputableInPolyTime.snd (encList encUnary) _)).comp hb_p2
    have hm : ComputableInPolyTime (fun p : VCXPState × VCXPBody => p.2.1.1.2)
        encSB encUnary :=
      ((ComputableInPolyTime.snd encUnary encUnary).comp
        (ComputableInPolyTime.fst (encPair encUnary encUnary) (encPair encBits encBits))).comp
        hb_raw
    unfold vcPhase2Step
    refine ComputableInPolyTime.optionElimWithInput hcur (ComputableInPolyTime.const none) ?_
    have hw_p := ComputableInPolyTime.fst encSB encPairC
    have hw_pair := ComputableInPolyTime.snd encSB encPairC
    have hcand := computableInPolyTime_vcEvalGuess.comp
      (((hb_raw.comp hw_p).prod (hS.comp hw_p)).prod hw_pair)
    have hnext := computableInPolyTime_nextVcPair.comp ((hm.comp hw_p).prod hw_pair)
    have hbest' := computableInPolyTime_betterOHHAAN.comp ((hbest.comp hw_p).prod hcand)
    exact (ComputableInPolyTime.optionSome encVCPhase2Body).comp
      ((hS.comp hw_p).prod (hnext.prod hbest'))
  have hbranch2 : ComputableInPolyTime
      (fun p : VCXPState × VCXPBody =>
        (vcPhase2Step p.2.1 p.2.2.2.2).elim none fun p2' => some (p.2.1, true, p.2.2.2.1, p2'))
      encSB encVCXPState := by
    refine ComputableInPolyTime.optionElimWithInput hp2_step (ComputableInPolyTime.const none) ?_
    have hw_p := ComputableInPolyTime.fst encSB encVCPhase2Body
    have hw_p2' := ComputableInPolyTime.snd encSB encVCPhase2Body
    exact (ComputableInPolyTime.optionSome encVCXPBody).comp
      ((hb_raw.comp hw_p).prod
        ((ComputableInPolyTime.const true).prod ((hb_p1.comp hw_p).prod hw_p2')))
  have hp1_found : ComputableInPolyTime (fun p : VCXPState × VCXPBody => p.2.2.2.1.2.2)
      encSB (encOption (encList encUnary)) :=
    ((ComputableInPolyTime.snd (encList (encPair (encList encUnary) encUnary)) _).comp
      (ComputableInPolyTime.snd encUnary _)).comp hb_p1
  have hbranch1 : ComputableInPolyTime
      (fun p : VCXPState × VCXPBody =>
        p.2.2.2.1.2.2.elim
          (some (p.2.1, false, vcPhase1Step p.2.1 p.2.2.2.1, p.2.2.2.2))
          (fun S =>
            some (p.2.1, true, p.2.2.2.1,
              (S, some (List.replicate S.length 0, List.replicate S.length false), none))))
      encSB encVCXPState := by
    refine ComputableInPolyTime.optionElimWithInput hp1_found ?_ ?_
    · have hp1' := computableInPolyTime_vcPhase1Step.comp (hb_raw.prod hb_p1)
      exact (ComputableInPolyTime.optionSome encVCXPBody).comp
        (hb_raw.prod ((ComputableInPolyTime.const false).prod (hp1'.prod hb_p2)))
    · have hw_p := ComputableInPolyTime.fst encSB (encList encUnary)
      have hw_S := ComputableInPolyTime.snd encSB (encList encUnary)
      have hlen := (ComputableInPolyTime.length_list encUnary).comp hw_S
      have hzeros : ComputableInPolyTime
          (fun w : (VCXPState × VCXPBody) × List ℕ => List.replicate w.2.length 0)
          (encPair encSB (encList encUnary)) (encList encUnary) :=
        ComputableInPolyTime.replicate hlen (ComputableInPolyTime.const 0)
      have hfls : ComputableInPolyTime
          (fun w : (VCXPState × VCXPBody) × List ℕ => List.replicate w.2.length false)
          (encPair encSB (encList encUnary)) encBits :=
        (bits_encList_polyTime encBool).2.comp
          (ComputableInPolyTime.replicate hlen (ComputableInPolyTime.const false))
      have hcur0 := (ComputableInPolyTime.optionSome encPairC).comp (hzeros.prod hfls)
      have hp2_0 : ComputableInPolyTime
          (fun w : (VCXPState × VCXPBody) × List ℕ =>
            (w.2, some (List.replicate w.2.length 0, List.replicate w.2.length false),
              (none : Option ((ℕ × ℕ) × List ℕ))))
          (encPair encSB (encList encUnary)) encVCPhase2Body :=
        hw_S.prod (hcur0.prod (ComputableInPolyTime.const (none : Option ((ℕ × ℕ) × List ℕ))))
      exact (ComputableInPolyTime.optionSome encVCXPBody).comp
        ((hb_raw.comp hw_p).prod
          ((ComputableInPolyTime.const true).prod ((hb_p1.comp hw_p).prod hp2_0)))
  exact hb_flag.ite hbranch2 hbranch1

private theorem computableInPolyTime_vcXPFin :
    ComputableInPolyTime vcXPFin encVCXPState (encOption (encList encNat)) := by
  let encCand := encPair (encPair encUnary encUnary) (encList encNat)
  unfold vcXPFin
  refine ComputableInPolyTime.optionElimWithInput
    ComputableInPolyTime.id' (ComputableInPolyTime.const none) ?_
  let encSB := encPair encVCXPState encVCXPBody
  have hb_best : ComputableInPolyTime
      (fun p : VCXPState × VCXPBody => p.2.2.2.2.2.2) encSB (encOption encCand) :=
    ((ComputableInPolyTime.snd (encOption (encPair (encList encUnary) encBits)) _).comp
      ((ComputableInPolyTime.snd (encList encUnary) _).comp
        ((ComputableInPolyTime.snd encVCPhase1State encVCPhase2Body).comp
          ((ComputableInPolyTime.snd encBool _).comp
            ((ComputableInPolyTime.snd GHAInstance.encRawGHA _).comp
              (ComputableInPolyTime.snd encVCXPState encVCXPBody))))))
  refine ComputableInPolyTime.optionElimWithInput hb_best (ComputableInPolyTime.const none) ?_
  exact (ComputableInPolyTime.optionSome (encList encNat)).comp
    ((ComputableInPolyTime.snd (encPair encUnary encUnary) (encList encNat)).comp
      (ComputableInPolyTime.snd encSB encCand))

/-! ### Encoding-Length Bound Along the Unified Trajectory -/

private theorem length_encVCXPState_le (x : GHAInstance) :
    ∀ j ≤ vcXPRounds x,
      (encVCXPState (vcXPStep^[j] (vcXPInit x))).length ≤
        300 * (x.numAgents + x.numHouses + 1) ^ 3 := by
  set S := x.numAgents + x.numHouses + 1
  have hS1 : 1 ≤ S := by omega
  have hS2 : S ^ 2 ≤ S ^ 3 := Nat.pow_le_pow_right hS1 (by decide)
  have hS0 : 1 ≤ S ^ 3 := Nat.one_le_pow 3 S hS1
  have hraw_len : (GHAInstance.encRawGHA x.toRaw).length ≤ 6 * S ^ 2 :=
    x.length_encGHAInstance_le
  have hS_enc : ∀ L : List ℕ, L.length ≤ x.numAgents → (∀ v ∈ L, v < x.numAgents) →
      (encList encUnary L).length ≤ 3 * S ^ 2 := by
    intro L hlen hmem
    have h1 := length_encList_le_of_forall (enc := encUnary) L (B := x.numAgents) (fun v hv => by
      rw [encUnary_apply, List.length_replicate]; exact le_of_lt (hmem v hv))
    have h2 : L.length * (2 * x.numAgents + 1) ≤ x.numAgents * (2 * x.numAgents + 1) :=
      Nat.mul_le_mul_right _ hlen
    have h3 : x.numAgents * (2 * x.numAgents + 1) ≤ 3 * S ^ 2 := by
      have : x.numAgents + 1 ≤ S := by omega
      nlinarith
    omega
  intro j hj
  by_cases hpos : 0 < x.numAgents ∧ x.numAgents ≤ x.numHouses
  · obtain ⟨hnpos, hnm⟩ := hpos
    have hn0 : ¬ x.numAgents = 0 := by omega
    have hmpos : 0 < x.numHouses := lt_of_lt_of_le hnpos hnm
    obtain ⟨Sstar, stRest, hSstar_val, hSstar_len, hP1_end, hP1_mid⟩ := vcPhase1_correct x
    have hk_le : minVertexCoverNum x.graph ≤ x.numAgents := minVertexCoverNum_le_card x.graph
    have hstRest_bnd := vcPhase1_end_stack_bound x Sstar stRest hP1_end hP1_mid
    have hr : vcXPRounds x = vcPhase1TotalSteps x + 1 + (2 * x.numHouses) ^ Sstar.length := by
      unfold vcXPRounds; rw [hSstar_len]; simp [hnpos, hnm]
    have hinit : vcXPInit x =
        some (x.toRaw, false, (0, [([], 0)], none), ([], none, none)) := by
      unfold vcXPInit; simp [GHAInstance.toRaw_eq, hnm, hn0]
    by_cases hj1 : j ≤ vcPhase1TotalSteps x
    · rw [hinit, vcXPStep_phase1_iterate x j hj1]
      have hp1_enc :
          (encVCPhase1State ((vcPhase1Step x.toRaw)^[j] (0, [([], 0)], none))).length ≤
            60 * S ^ 3 := by
        rcases lt_or_eq_of_le hj1 with hlt | rfl
        · have hm1 := hP1_mid j hlt
          exact length_encVCPhase1State_le x _ (by omega) (by omega)
            (fun f hf => ⟨(hm1.2.2.2 f hf).1, by have := (hm1.2.2.2 f hf).2; omega⟩)
            (fun _ h => by rw [hm1.2.1] at h; cases h)
        · rw [hP1_end]
          exact length_encVCPhase1State_le x _ hk_le hstRest_bnd.1 hstRest_bnd.2
            (fun L h => by
              simp only [Option.some.injEq] at h; subst h
              exact ⟨by omega, hSstar_val.1⟩)
      simp only [encVCXPState, encOption_some, List.length_cons, encVCXPBody, length_encPair,
        encBool_apply, encVCPhase2Body, encList_nil, encOption_none, List.length_nil]
      omega
    · set t := j - (vcPhase1TotalSteps x + 1)
      have ht_le : t ≤ (2 * x.numHouses) ^ Sstar.length := by omega
      have hsplit : j = t + (vcPhase1TotalSteps x + 1) := by omega
      have htrans := vcXPStep_phase1_trans x hnm hn0 hP1_end
      rw [hsplit, Function.iterate_add_apply, htrans,
        vcXPStep_phase2_iterate x hmpos _ Sstar t ht_le]
      have hp1_enc :
          (encVCPhase1State (minVertexCoverNum x.graph, stRest, some Sstar)).length ≤
            60 * S ^ 3 :=
        length_encVCPhase1State_le x _ hk_le hstRest_bnd.1 hstRest_bnd.2
          (fun L h => by
            simp only [Option.some.injEq] at h; subst h
            exact ⟨by omega, hSstar_val.1⟩)
      have hSstar_enc : (encList encUnary Sstar).length ≤ 3 * S ^ 2 :=
        hS_enc Sstar (by omega) hSstar_val.1
      have hcur_enc :
          (encOption (encPair (encList encUnary) encBits)
            (if t < (2 * x.numHouses) ^ Sstar.length then
              some (vcPairOfNat x.numHouses Sstar.length t)
             else none)).length ≤ 8 * S ^ 2 := by
        split_ifs
        · simp only [encOption_some, List.length_cons, length_encPair, vcPairOfNat_eq,
            encBits_apply, length_bitsOfNat]
          have hds_enc :
              (encList encUnary
                (digitsOfNat x.numHouses Sstar.length (t / 2 ^ Sstar.length))).length ≤
                3 * S ^ 2 := by
            have h1 := length_encList_le_of_forall (enc := encUnary)
              (digitsOfNat x.numHouses Sstar.length (t / 2 ^ Sstar.length)) (B := x.numHouses)
              (fun d hd => by
                rw [encUnary_apply, List.length_replicate]
                exact le_of_lt (lt_of_mem_digitsOfNat hmpos hd))
            rw [length_digitsOfNat] at h1
            have h2 : Sstar.length * (2 * x.numHouses + 1) ≤
                x.numAgents * (2 * x.numHouses + 1) := Nat.mul_le_mul_right _ (by omega)
            have h3 : x.numAgents * (2 * x.numHouses + 1) ≤ 3 * S ^ 2 := by
              have : x.numAgents + x.numHouses + 1 = S := rfl
              nlinarith
            omega
          have hS_le_S2 : S ≤ S ^ 2 := by nlinarith
          omega
        · simp
      have hbest_enc :
          (encOption (encPair (encPair encUnary encUnary) (encList encNat))
            (vcPhase2BestAt x Sstar t)).length ≤ 16 * S ^ 2 := by
        cases hbt : vcPhase2BestAt x Sstar t with
        | none => simp
        | some v =>
          obtain ⟨hl_val, henvy_v, hhappy_v⟩ := vcPhase2BestAt_sound x hnm Sstar t v hbt
          have he_le : v.1.1 ≤ x.numAgents := by
            rw [← henvy_v, envy_eq_card]
            exact (Finset.card_filter_le ..).trans_eq (Fintype.card_fin x.numAgents)
          have hh_le : v.1.2 ≤ x.numAgents := by
            rw [← hhappy_v, happiness_eq_card]
            exact (Finset.card_filter_le ..).trans_eq (Fintype.card_fin x.numAgents)
          have hl_enc : (encList encNat v.2).length ≤ 3 * S ^ 2 := by
            have h1 := length_encList_le_of_forall (enc := encNat) v.2 (B := x.numHouses + 1)
              (fun a ha => by
                obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
                have hlt : v.2[i]'hi < x.numHouses := hl_val.2.1 i hi
                have := length_encNat_le_add_one (v.2[i]'hi)
                omega)
            rw [hl_val.1] at h1
            have h2 : x.numAgents * (2 * (x.numHouses + 1) + 1) ≤ 3 * S ^ 2 := by
              have : x.numAgents + x.numHouses + 1 = S := rfl
              nlinarith
            omega
          simp only [encOption_some, List.length_cons, length_encPair, encUnary_apply,
            List.length_replicate]
          have hS_le_S2 : S ≤ S ^ 2 := by nlinarith
          omega
      simp only [encVCXPState, encOption_some, List.length_cons, encVCXPBody, length_encPair,
        encBool_apply, encVCPhase2Body, List.length_nil]
      omega
  · have hr : vcXPRounds x = 0 := by unfold vcXPRounds; simp [hpos]
    have hj0 : j = 0 := by omega
    subst hj0
    simp only [Function.iterate_zero, id_eq]
    by_cases hnm : x.numAgents ≤ x.numHouses
    · have hn0 : x.numAgents = 0 := by omega
      have hinit : vcXPInit x =
          some (x.toRaw, true, (0, [], none), ([], none, some ((0, 0), []))) := by
        unfold vcXPInit; simp [GHAInstance.toRaw_eq, hn0]
      rw [hinit]
      simp only [encVCXPState, encOption_some, List.length_cons, encVCXPBody, length_encPair,
        encBool_apply, encVCPhase1State_eq, encUnary_apply, List.length_replicate, encList_nil,
        encOption_none, encVCPhase2Body, List.length_nil]
      omega
    · have hinit : vcXPInit x =
          some (x.toRaw, true, (0, [], none), ([], none, none)) := by
        unfold vcXPInit; simp [GHAInstance.toRaw_eq, hnm]
      rw [hinit]
      simp only [encVCXPState, encOption_some, List.length_cons, encVCXPBody, length_encPair,
        encBool_apply, encVCPhase1State_eq, encUnary_apply, List.length_replicate, encList_nil,
        encOption_none, encVCPhase2Body, List.length_nil]
      omega

/-- **Theorem 7 (`thm:xp-vc`, `vc.tex:12`) + Remark (`vc.tex:89`)**:
`solveVcXP` solves **OHAAN** and **OHHAAN** (outputting an optimal allocation) in time
`O((2 · max m 1)^{τ(G)} · (n + m + 1)^e)` on a native multi-tape Turing machine, where
`τ(G) = minVertexCoverNum x.graph` is the vertex cover number of the agent graph. -/
theorem thm_xp_vc :
    ∃ e : ℕ, ComputableInTimeO solveVcXP GHAInstance.encGHAInstance
      (encOption (encList encNat))
      (fun x =>
        ((2 * max x.numHouses 1 : ℕ) : ℝ) ^ minVertexCoverNum x.graph *
          ((x.numAgents + x.numHouses + 1 : ℕ) : ℝ) ^ e) := by
  have hiter := exists_computableInTimeAndSpace_iterateWhile
    computableInPolyTime_vcXPInit
    computableInPolyTime_vcXPStep
    computableInPolyTime_vcXPFin
    (r := vcXPRounds)
    (l := fun x => 300 * (x.numAgents + x.numHouses + 1) ^ 3)
    length_encVCXPState_le
    (fun x k hk => by
      by_cases hpos : 0 < x.numAgents ∧ x.numAgents ≤ x.numHouses
      · obtain ⟨hnpos, hnm⟩ := hpos
        have hn0 : ¬ x.numAgents = 0 := by omega
        have hmpos : 0 < x.numHouses := lt_of_lt_of_le hnpos hnm
        obtain ⟨Sstar, stRest, _, hSstar_len, hP1_end, _⟩ := vcPhase1_correct x
        have hr : vcXPRounds x = vcPhase1TotalSteps x + 1 + (2 * x.numHouses) ^ Sstar.length := by
          unfold vcXPRounds; rw [hSstar_len]; simp [hnpos, hnm]
        have hinit : vcXPInit x =
            some (x.toRaw, false, (0, [([], 0)], none), ([], none, none)) := by
          unfold vcXPInit; simp [GHAInstance.toRaw_eq, hnm, hn0]
        by_cases hk1 : k + 1 ≤ vcPhase1TotalSteps x
        · rw [hinit, vcXPStep_phase1_iterate x (k + 1) hk1]; simp [encVCXPState]
        · have htrans := vcXPStep_phase1_trans x hnm hn0 hP1_end
          set t := k + 1 - (vcPhase1TotalSteps x + 1)
          have hsplit : k + 1 = t + (vcPhase1TotalSteps x + 1) := by omega
          rw [hsplit, Function.iterate_add_apply, htrans,
            vcXPStep_phase2_iterate x hmpos _ Sstar t (by omega)]
          simp [encVCXPState]
      · have hr : vcXPRounds x = 0 := by unfold vcXPRounds; simp [hpos]
        omega)
    (fun x => by
      by_cases hpos : 0 < x.numAgents ∧ x.numAgents ≤ x.numHouses
      · obtain ⟨hnpos, hnm⟩ := hpos
        have hn0 : ¬ x.numAgents = 0 := by omega
        have hmpos : 0 < x.numHouses := lt_of_lt_of_le hnpos hnm
        obtain ⟨Sstar, stRest, _, hSstar_len, hP1_end, _⟩ := vcPhase1_correct x
        have hr : vcXPRounds x = vcPhase1TotalSteps x + 1 + (2 * x.numHouses) ^ Sstar.length := by
          unfold vcXPRounds; rw [hSstar_len]; simp [hnpos, hnm]
        have hinit : vcXPInit x =
            some (x.toRaw, false, (0, [([], 0)], none), ([], none, none)) := by
          unfold vcXPInit; simp [GHAInstance.toRaw_eq, hnm, hn0]
        have htrans : vcXPStep^[vcPhase1TotalSteps x + 1] (vcXPInit x) =
            some (x.toRaw, true, (minVertexCoverNum x.graph, stRest, some Sstar),
              (Sstar, some (List.replicate Sstar.length 0, List.replicate Sstar.length false),
                none)) := by
          rw [hinit, Function.iterate_succ_apply', vcXPStep_phase1_iterate x _ le_rfl, hP1_end]
          simp [vcXPStep]
        rw [hr, Function.iterate_succ_apply', Nat.add_comm (vcPhase1TotalSteps x + 1) _,
          Function.iterate_add_apply, htrans, vcXPStep_phase2_iterate x hmpos _ Sstar _ le_rfl]
        simp [vcXPStep, vcPhase2Step, encVCXPState]
      · have hr : vcXPRounds x = 0 := by unfold vcXPRounds; simp [hpos]
        rw [hr, Function.iterate_one]
        by_cases hnm : x.numAgents ≤ x.numHouses
        · have hn0 : x.numAgents = 0 := by omega
          simp [vcXPInit, vcXPStep, vcPhase2Step, GHAInstance.toRaw_eq, hn0, encVCXPState]
        · simp [vcXPInit, vcXPStep, vcPhase2Step, GHAInstance.toRaw_eq, hnm, encVCXPState])
  obtain ⟨c, d, hcomp⟩ := hiter
  refine ⟨3 * d, c * 7 * 320 ^ d, _, _, fun x => ?_, hcomp⟩
  have hr_le : vcXPRounds x + 1 ≤ 7 * (2 * max x.numHouses 1) ^ minVertexCoverNum x.graph := by
    have hpow_ge1 : 1 ≤ (2 * max x.numHouses 1) ^ minVertexCoverNum x.graph :=
      Nat.one_le_pow _ _ (by omega)
    unfold vcXPRounds
    split_ifs with hpos
    · have hm1 : max x.numHouses 1 = x.numHouses := Nat.max_eq_left (by omega)
      rw [hm1] at hpow_ge1 ⊢
      have hp1 := vcPhase1TotalSteps_le x
      have h2le : 2 ^ minVertexCoverNum x.graph ≤ (2 * x.numHouses) ^ minVertexCoverNum x.graph :=
        Nat.pow_le_pow_left (by omega) _
      omega
    · omega
  have hlen_le :
      300 * (x.numAgents + x.numHouses + 1) ^ 3 + (GHAInstance.encGHAInstance x).length + 1 ≤
        320 * (x.numAgents + x.numHouses + 1) ^ 3 := by
    have h1 := x.length_encGHAInstance_le
    have hS1 : 1 ≤ x.numAgents + x.numHouses + 1 := by omega
    have hS2 : (x.numAgents + x.numHouses + 1) ^ 2 ≤ (x.numAgents + x.numHouses + 1) ^ 3 :=
      Nat.pow_le_pow_right hS1 (by decide)
    have hS0 : 1 ≤ (x.numAgents + x.numHouses + 1) ^ 3 :=
      Nat.one_le_pow 3 (x.numAgents + x.numHouses + 1) hS1
    nlinarith
  have hpow_le :
      (300 * (x.numAgents + x.numHouses + 1) ^ 3 + (GHAInstance.encGHAInstance x).length + 1) ^ d ≤
        320 ^ d * (x.numAgents + x.numHouses + 1) ^ (3 * d) := by
    calc (300 * (x.numAgents + x.numHouses + 1) ^ 3 +
            (GHAInstance.encGHAInstance x).length + 1) ^ d
        ≤ (320 * (x.numAgents + x.numHouses + 1) ^ 3) ^ d := Nat.pow_le_pow_left hlen_le d
      _ = 320 ^ d * ((x.numAgents + x.numHouses + 1) ^ 3) ^ d := Nat.mul_pow ..
      _ = 320 ^ d * (x.numAgents + x.numHouses + 1) ^ (3 * d) := by rw [← Nat.pow_mul]
  have hnat :
      c * (vcXPRounds x + 1) *
        (300 * (x.numAgents + x.numHouses + 1) ^ 3 +
          (GHAInstance.encGHAInstance x).length + 1) ^ d ≤
      c * 7 * 320 ^ d *
        ((2 * max x.numHouses 1) ^ minVertexCoverNum x.graph *
          (x.numAgents + x.numHouses + 1) ^ (3 * d)) := by
    calc c * (vcXPRounds x + 1) *
          (300 * (x.numAgents + x.numHouses + 1) ^ 3 +
            (GHAInstance.encGHAInstance x).length + 1) ^ d
        ≤ c * (7 * (2 * max x.numHouses 1) ^ minVertexCoverNum x.graph) *
            (320 ^ d * (x.numAgents + x.numHouses + 1) ^ (3 * d)) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left c hr_le) hpow_le
      _ = c * 7 * 320 ^ d *
            ((2 * max x.numHouses 1) ^ minVertexCoverNum x.graph *
              (x.numAgents + x.numHouses + 1) ^ (3 * d)) := by ring
  have hcast :
      ((c * (vcXPRounds x + 1) *
        (300 * (x.numAgents + x.numHouses + 1) ^ 3 +
          (GHAInstance.encGHAInstance x).length + 1) ^ d : ℕ) : ℝ) ≤
      ((c * 7 * 320 ^ d : ℕ) : ℝ) *
        (((2 * max x.numHouses 1 : ℕ) : ℝ) ^ minVertexCoverNum x.graph *
          ((x.numAgents + x.numHouses + 1 : ℕ) : ℝ) ^ (3 * d)) := by
    have h1 :
        ((c * (vcXPRounds x + 1) *
          (300 * (x.numAgents + x.numHouses + 1) ^ 3 +
            (GHAInstance.encGHAInstance x).length + 1) ^ d : ℕ) : ℝ) ≤
        ((c * 7 * 320 ^ d *
          ((2 * max x.numHouses 1) ^ minVertexCoverNum x.graph *
            (x.numAgents + x.numHouses + 1) ^ (3 * d)) : ℕ) : ℝ) :=
      Nat.cast_le.mpr hnat
    simpa [Nat.cast_mul, Nat.cast_pow] using h1
  have hnonneg : (0 : ℝ) ≤ ((c * 7 * 320 ^ d : ℕ) : ℝ) := Nat.cast_nonneg _
  dsimp only
  linarith

/-- Corollary of **Theorem 7**: for any family of instances equipped with a vertex cover bound
`k : GHAInstance → ℕ`, `solveVcXP` runs in time `O((2 · max m 1)^{k(x)} · (n + m + 1)^e)`. -/
theorem thm_xp_vc_of_cover (k : GHAInstance → ℕ)
    (hk : ∀ x, ∃ S : Finset (Fin x.numAgents),
      x.graph.IsVertexCover (S : Set (Fin x.numAgents)) ∧ S.card ≤ k x) :
    ∃ e : ℕ, ComputableInTimeO solveVcXP GHAInstance.encGHAInstance
      (encOption (encList encNat))
      (fun x =>
        ((2 * max x.numHouses 1 : ℕ) : ℝ) ^ k x *
          ((x.numAgents + x.numHouses + 1 : ℕ) : ℝ) ^ e) := by
  obtain ⟨e, C, t, M, hbound, hcomp⟩ := thm_xp_vc
  refine ⟨e, C, t, M, fun x => ?_, hcomp⟩
  obtain ⟨S, hS, hScard⟩ := hk x
  have hmin : minVertexCoverNum x.graph ≤ k x := (minVertexCoverNum_le hS).trans hScard
  have hbase : (1 : ℝ) ≤ ((2 * max x.numHouses 1 : ℕ) : ℝ) := by
    have : 1 ≤ 2 * max x.numHouses 1 := by omega
    exact_mod_cast this
  have hpow : ((2 * max x.numHouses 1 : ℕ) : ℝ) ^ minVertexCoverNum x.graph ≤
      ((2 * max x.numHouses 1 : ℕ) : ℝ) ^ k x :=
    pow_le_pow_right₀ hbase hmin
  have hC : (0 : ℝ) ≤ (C : ℝ) := Nat.cast_nonneg C
  have hle := hbound x
  dsimp only at hle ⊢
  have hmul :
      (C : ℝ) * (((2 * max x.numHouses 1 : ℕ) : ℝ) ^ minVertexCoverNum x.graph *
        ((x.numAgents + x.numHouses + 1 : ℕ) : ℝ) ^ e) ≤
      (C : ℝ) * (((2 * max x.numHouses 1 : ℕ) : ℝ) ^ k x *
        ((x.numAgents + x.numHouses + 1 : ℕ) : ℝ) ^ e) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hpow (by positivity)) hC
  linarith

end Papers.arxiv_2505_00296
