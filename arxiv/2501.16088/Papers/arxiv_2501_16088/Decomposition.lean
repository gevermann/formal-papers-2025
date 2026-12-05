module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marek Chalupa, Thomas A. Henzinger, Nicolas
   Mazzocchi, N. Ege Saraç, "Automating the Analysis of Quantitative Automata with QuAK",
   arXiv:2501.16088, https://arxiv.org/abs/2501.16088. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2501_16088.SafetyClosure

import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# General Nondeterministic Safety-Liveness Decomposition (`livenessComponentSub`)

This module formalizes the general finite-state safety-liveness decomposition for arbitrary
nondeterministic prefix-independent quantitative automata (`valLimInf`, `valLimSup`,
`valLimInfAvg`, `valLimSupAvg`), complementing `SafetyClosure.lean`:
* `OptCycleFamily`: canonical optimal cycle family at states lying on top-value-attaining cycles.
* `livenessComponentSub`: subset-guarded 3-part automaton tracking `(reachStates A u, q)` in the
  upper component and gating entry to the `topVal`-weighted middle component on
  `topQ q = maxTopOf topQ topA S`.
* `livenessComponentSub_sound` and `exists_optCycleFamily_four`: complete proof of
  `A(w) = min(SafetyCl(A)(w), C(w))` and `IsLive C` for all four prefix-independent value
  functions on arbitrary nondeterministic automata.
-/

public section

namespace Papers.arxiv_2501_16088

open Cslib Cslib.ωSequence Filter

variable {Sym Q : Type*}

section PrefixIndepDecomposition

/-- Snoc equation for `ωSequence.take`. -/
theorem take_succ_eq_append (w : ωSequence Sym) (i : ℕ) :
    w.take (i + 1) = w.take i ++ [w i] := by
  apply List.ext_getElem
  · simp
  · intro j hj1 _
    rw [getElem_take_eq]
    by_cases hj : j < i
    · rw [List.getElem_append_left (by rw [length_take_eq]; exact hj), getElem_take_eq]
    · have hji : j = i := by rw [length_take_eq] at hj1; omega
      subst hji
      rw [List.getElem_append_right (by rw [length_take_eq])]
      simp

/-- Specification of a canonical optimal cycle family at states that lie on a top-value-attaining
cycle for a prefix-independent value function `f`. -/
structure OptCycleFamily (A : QuantAutomaton Sym Q) (f : ωSequence ℚ → ℝ) (topQ : Q → ℚ) where
  /-- Set of states that anchor a canonical optimal cycle. -/
  optStates : Set Q
  /-- Canonical cycle starting and ending at each state `q ∈ optStates`. -/
  cyc : ∀ q, q ∈ optStates → Path A
  /-- Each canonical cycle starts at `q`. -/
  cyc_start : ∀ q hq, (cyc q hq).start = q
  /-- Each canonical cycle ends at `q`. -/
  cyc_finish : ∀ q hq, (cyc q hq).finish = q
  /-- Each canonical cycle has positive length. -/
  cyc_pos : ∀ q hq, 0 < (cyc q hq).length
  /-- Repeating the canonical cycle at `q` achieves value at least `topQ q`. -/
  cyc_val : ∀ q hq, (topQ q : ℝ) ≤ f (periodicWord (cyc q hq).weights (by
    intro h; have := congrArg List.length h
    rw [Path.weights_length] at this; exact Nat.ne_of_gt (cyc_pos q hq) this))
  /-- Every state can reach some `q_c ∈ optStates` without dropping its top value. -/
  lasso_exists : ∀ q : Q, ∃ (stem : Path A) (q_c : Q) (_ : q_c ∈ optStates),
    stem.start = q ∧ stem.finish = q_c ∧ topQ q ≤ topQ q_c

/-- Membership predicate `F.hasOpt q` abbreviating `q ∈ F.optStates`. -/
abbrev OptCycleFamily.hasOpt {A : QuantAutomaton Sym Q} {f : ωSequence ℚ → ℝ} {topQ : Q → ℚ}
    (F : OptCycleFamily A f topQ) (q : Q) : Prop :=
  q ∈ F.optStates

/-- Cycle length at state `q` (`1` when `¬ F.hasOpt q`). -/
noncomputable def OptCycleFamily.cycLen {A : QuantAutomaton Sym Q} {f : ωSequence ℚ → ℝ}
    {topQ : Q → ℚ} (F : OptCycleFamily A f topQ) (q : Q) : ℕ := by
  classical
  exact if hq : F.hasOpt q then (F.cyc q hq).length else 1

/-- Cycle length is always positive. -/
theorem OptCycleFamily.cycLen_pos {A : QuantAutomaton Sym Q} {f : ωSequence ℚ → ℝ} {topQ : Q → ℚ}
    (F : OptCycleFamily A f topQ) (q : Q) : 0 < F.cycLen q := by
  classical
  unfold OptCycleFamily.cycLen
  by_cases hq : F.hasOpt q
  · simp only [hq, ↓reduceDIte]; exact F.cyc_pos q hq
  · simp only [hq, ↓reduceDIte]; exact Nat.one_pos

/-- Cycle length equals `(F.cyc q hq).length` whenever `F.hasOpt q`. -/
theorem OptCycleFamily.cycLen_of_hasOpt {A : QuantAutomaton Sym Q} {f : ωSequence ℚ → ℝ}
    {topQ : Q → ℚ} (F : OptCycleFamily A f topQ) {q : Q} (hq : F.hasOpt q) :
    F.cycLen q = (F.cyc q hq).length := by
  classical
  unfold OptCycleFamily.cycLen
  simp only [hq, ↓reduceDIte]

/-- State space for the subset-guarded liveness component `livenessComponentSub`. -/
abbrev SubLiveState (Q : Type*) (L : Q → ℕ) :=
  (Finset Q × Q) ⊕ ((q : Q) × Fin (L q)) ⊕ Unit

/-- Maximum `topQ` value over a `Finset Q` (returning `topA` on `∅`). -/
noncomputable def maxTopOf (topQ : Q → ℚ) (topA : ℚ) (S : Finset Q) : ℚ := by
  classical
  exact if h : S.Nonempty then (S.image topQ).max' (h.image topQ) else topA

/-- `maxTopOf` on a nonempty `Finset Q` equals the maximum of `S.image topQ`. -/
theorem maxTopOf_eq_max' (topQ : Q → ℚ) (topA : ℚ) {S : Finset Q}
    (hS : S.Nonempty) : maxTopOf topQ topA S = (S.image topQ).max' (hS.image topQ) := by
  classical
  unfold maxTopOf
  simp only [hS, ↓reduceDIte]

/-- `maxTopOf` on a singleton `{q}` equals `topQ q`. -/
@[simp]
theorem maxTopOf_singleton (topQ : Q → ℚ) (topA : ℚ) (q : Q) :
    maxTopOf topQ topA {q} = topQ q := by
  classical
  unfold maxTopOf
  simp [Finset.singleton_nonempty]

/-- Subset-guarded 3-part liveness component `livenessComponentSub` for ANY nondeterministic
prefix-independent quantitative automaton. -/
noncomputable def livenessComponentSub [Fintype Sym] [Fintype Q] [Nonempty Sym] [DecidableEq Q]
    [DecidableEq Sym] (A : QuantAutomaton Sym Q) {f : ωSequence ℚ → ℝ} {topQ : Q → ℚ}
    (F : OptCycleFamily A f topQ) : QuantAutomaton Sym (SubLiveState Q F.cycLen) where
  init := Sum.inl ({A.init}, A.init)
  trans st a := by
    classical
    let topA := topQ A.init
    match st with
    | Sum.inr (Sum.inr ()) => exact {(A.minWeight, Sum.inr (Sum.inr ()))}
    | Sum.inr (Sum.inl ⟨q, idx⟩) =>
      if hq : F.hasOpt q then
        let c := F.cyc q hq
        have hi : idx.1 < c.word.length := by
          rw [c.word_length, ← F.cycLen_of_hasOpt hq]; exact idx.2
        if a = c.word[idx.1]'hi then
          exact {(topA, Sum.inr (Sum.inl ⟨q, ⟨(idx.1 + 1) % F.cycLen q,
            Nat.mod_lt _ (F.cycLen_pos q)⟩⟩))}
        else
          exact {(A.minWeight, Sum.inr (Sum.inr ()))}
      else
        exact {(A.minWeight, Sum.inr (Sum.inr ()))}
    | Sum.inl (S, q) =>
      let base : Finset (ℚ × SubLiveState Q F.cycLen) :=
        (A.trans q a).image fun p ↦ (p.1, Sum.inl (stepSet A S a, p.2))
      if hq : F.hasOpt q then
        let c := F.cyc q hq
        have h0 : 0 < c.word.length := by rw [c.word_length]; exact F.cyc_pos q hq
        if topQ q = maxTopOf topQ topA S ∧ a = c.word[0]'h0 then
          exact insert (topA, Sum.inr (Sum.inl ⟨q, ⟨1 % F.cycLen q,
            Nat.mod_lt _ (F.cycLen_pos q)⟩⟩)) base
        else
          exact base
      else
        exact base
  total st a := by
    classical
    match st with
    | Sum.inr (Sum.inr ()) => exact ⟨_, Finset.mem_singleton_self _⟩
    | Sum.inr (Sum.inl ⟨q, idx⟩) =>
      by_cases hq : F.hasOpt q
      · simp only [hq, ↓reduceDIte]
        split_ifs <;> exact ⟨_, Finset.mem_singleton_self _⟩
      · simp only [hq, ↓reduceDIte]; exact ⟨_, Finset.mem_singleton_self _⟩
    | Sum.inl (S, q) =>
      obtain ⟨⟨x, q'⟩, hx⟩ := A.total q a
      have hmem : (x, (Sum.inl (stepSet A S a, q') : SubLiveState Q F.cycLen)) ∈
          (A.trans q a).image fun p ↦ (p.1, (Sum.inl (stepSet A S a, p.2) :
            SubLiveState Q F.cycLen)) :=
        Finset.mem_image.2 ⟨(x, q'), hx, rfl⟩
      by_cases hq : F.hasOpt q
      · simp only [hq, ↓reduceDIte]
        split_ifs
        · exact ⟨_, Finset.mem_insert_of_mem hmem⟩
        · exact ⟨_, hmem⟩
      · simp only [hq, ↓reduceDIte]; exact ⟨_, hmem⟩

/-- Initial state of `livenessComponentSub A F`. -/
@[simp]
theorem livenessComponentSub_init [Fintype Sym] [Fintype Q] [Nonempty Sym] [DecidableEq Q]
    [DecidableEq Sym] (A : QuantAutomaton Sym Q) {f : ωSequence ℚ → ℝ} {topQ : Q → ℚ}
    (F : OptCycleFamily A f topQ) :
    (livenessComponentSub A F).init = Sum.inl ({A.init}, A.init) := by
  unfold livenessComponentSub; rfl

/-- Transitions out of the lower sink of `livenessComponentSub`. -/
theorem mem_livenessComponentSub_trans_lower [Fintype Sym] [Fintype Q] [Nonempty Sym]
    [DecidableEq Q] [DecidableEq Sym] (A : QuantAutomaton Sym Q) {f : ωSequence ℚ → ℝ}
    {topQ : Q → ℚ} (F : OptCycleFamily A f topQ) (a : Sym) (x : ℚ)
    (st' : SubLiveState Q F.cycLen) :
    (x, st') ∈ (livenessComponentSub A F).trans (Sum.inr (Sum.inr ())) a ↔
      x = A.minWeight ∧ st' = Sum.inr (Sum.inr ()) := by
  unfold livenessComponentSub
  simp only [Finset.mem_singleton, Prod.mk.injEq]

/-- Transitions out of a middle-component state of `livenessComponentSub`. -/
theorem mem_livenessComponentSub_trans_mid [Fintype Sym] [Fintype Q] [Nonempty Sym]
    [DecidableEq Q] [DecidableEq Sym] (A : QuantAutomaton Sym Q) {f : ωSequence ℚ → ℝ}
    {topQ : Q → ℚ} (F : OptCycleFamily A f topQ) (q : Q) (idx : Fin (F.cycLen q)) (a : Sym)
    (x : ℚ) (st' : SubLiveState Q F.cycLen) :
    (x, st') ∈ (livenessComponentSub A F).trans (Sum.inr (Sum.inl ⟨q, idx⟩)) a ↔
      (∃ hq : F.hasOpt q,
        a = (F.cyc q hq).word[idx.1]'(by
            rw [(F.cyc q hq).word_length, ← F.cycLen_of_hasOpt hq]; exact idx.2) ∧
        x = topQ A.init ∧
        st' = Sum.inr (Sum.inl ⟨q, ⟨(idx.1 + 1) % F.cycLen q, Nat.mod_lt _ (F.cycLen_pos q)⟩⟩)) ∨
      ((∀ hq : F.hasOpt q, a ≠ (F.cyc q hq).word[idx.1]'(by
            rw [(F.cyc q hq).word_length, ← F.cycLen_of_hasOpt hq]; exact idx.2)) ∧
        x = A.minWeight ∧ st' = Sum.inr (Sum.inr ())) := by
  classical
  unfold livenessComponentSub; dsimp only
  split_ifs with hq ha
  · simp only [Finset.mem_singleton, Prod.mk.injEq]
    constructor
    · intro h; left; exact ⟨hq, ha, h.1, h.2⟩
    · rintro (⟨_, _, h1, h2⟩ | ⟨hno, _⟩)
      · exact ⟨h1, h2⟩
      · exact absurd ha (hno hq)
  · simp only [Finset.mem_singleton, Prod.mk.injEq]
    constructor
    · intro h; right; exact ⟨fun _ ↦ ha, h.1, h.2⟩
    · rintro (⟨_, heq, _⟩ | ⟨_, h1, h2⟩)
      · exact absurd heq ha
      · exact ⟨h1, h2⟩
  · simp only [Finset.mem_singleton, Prod.mk.injEq]
    constructor
    · intro h; right; exact ⟨fun hq' ↦ absurd hq' hq, h.1, h.2⟩
    · rintro (⟨hq', _⟩ | ⟨_, h1, h2⟩)
      · exact absurd hq' hq
      · exact ⟨h1, h2⟩

/-- Transitions out of an upper-component state `Sum.inl (S, q)` of `livenessComponentSub`. -/
theorem mem_livenessComponentSub_trans_upper [Fintype Sym] [Fintype Q] [Nonempty Sym]
    [DecidableEq Q] [DecidableEq Sym] (A : QuantAutomaton Sym Q) {f : ωSequence ℚ → ℝ}
    {topQ : Q → ℚ} (F : OptCycleFamily A f topQ) (S : Finset Q) (q : Q) (a : Sym) (x : ℚ)
    (st' : SubLiveState Q F.cycLen) :
    (x, st') ∈ (livenessComponentSub A F).trans (Sum.inl (S, q)) a ↔
      (∃ q' : Q, (x, q') ∈ A.trans q a ∧ st' = Sum.inl (stepSet A S a, q')) ∨
      (∃ hq : F.hasOpt q,
        topQ q = maxTopOf topQ (topQ A.init) S ∧
        a = (F.cyc q hq).word[0]'(by rw [(F.cyc q hq).word_length]; exact F.cyc_pos q hq) ∧
        x = topQ A.init ∧
        st' = Sum.inr (Sum.inl ⟨q, ⟨1 % F.cycLen q, Nat.mod_lt _ (F.cycLen_pos q)⟩⟩)) := by
  classical
  unfold livenessComponentSub; dsimp only
  have hbase : ∀ p : ℚ × SubLiveState Q F.cycLen,
      p ∈ (A.trans q a).image (fun r ↦ (r.1, (Sum.inl (stepSet A S a, r.2) :
          SubLiveState Q F.cycLen))) ↔
        ∃ q' : Q, (p.1, q') ∈ A.trans q a ∧ p.2 = Sum.inl (stepSet A S a, q') := fun p ↦ by
    rw [Finset.mem_image]
    constructor
    · rintro ⟨⟨x', q'⟩, hx', heq⟩
      cases heq; exact ⟨q', hx', rfl⟩
    · rintro ⟨q', hx', h2⟩
      exact ⟨(p.1, q'), hx', Prod.ext rfl h2.symm⟩
  split_ifs with hq hg
  · rw [Finset.mem_insert, Prod.mk.injEq, hbase]
    constructor
    · rintro (⟨h1, h2⟩ | h)
      · right; exact ⟨hq, hg.1, hg.2, h1, h2⟩
      · left; exact h
    · rintro (h | ⟨_, _, _, h1, h2⟩)
      · right; exact h
      · left; exact ⟨h1, h2⟩
  · rw [hbase]
    constructor
    · intro h; left; exact h
    · rintro (h | ⟨_, h1, h2, _⟩)
      · exact h
      · exact absurd ⟨h1, h2⟩ hg
  · rw [hbase]
    constructor
    · intro h; left; exact h
    · rintro (h | ⟨hq', _⟩)
      · exact h
      · exact absurd hq' hq

/-- Helper 1: Every run of `A` lifts to an `upper`-only run of `livenessComponentSub A F`. -/
private theorem livenessComponentSub_ge_A [Fintype Sym] [Fintype Q] [Nonempty Sym] [DecidableEq Q]
    [DecidableEq Sym] (A : QuantAutomaton Sym Q) {f : ωSequence ℚ → ℝ} {topQ : Q → ℚ}
    (F : OptCycleFamily A f topQ)
    (hbC : ValBoundedOn (livenessComponentSub A F) f
      (livenessComponentSub A F).minWeight (livenessComponentSub A F).maxWeight)
    (w : ωSequence Sym) :
    A.val f w ≤ (livenessComponentSub A F).val f w := by
  refine A.val_le_of_forall_run fun ρ ↦ ?_
  let ρC : Run (livenessComponentSub A F) w :=
    ⟨⟨fun n ↦ Sum.inl (reachStates A (w.take n), ρ.states n)⟩, ρ.weights,
      by simp [ρ.init_eq],
      fun i ↦ by
        change (ρ.weights i, Sum.inl (reachStates A (w.take (i + 1)), ρ.states (i + 1))) ∈
          (livenessComponentSub A F).trans (Sum.inl (reachStates A (w.take i), ρ.states i)) (w i)
        rw [mem_livenessComponentSub_trans_upper]
        left
        refine ⟨ρ.states (i + 1), ρ.step i, ?_⟩
        rw [take_succ_eq_append, reachStates_concat]⟩
  exact (livenessComponentSub A F).le_val_of_run hbC ρC

/-- Helper 2: Every run of `livenessComponentSub A F` either has value `≤ A.val f w` or achieves
`topQ A.init` on a word where `realSafetyClosure (A.val f) w = A.val f w`. -/
private theorem livenessComponentSub_run_cases [Fintype Sym] [Fintype Q] [Nonempty Sym]
    [DecidableEq Q] [DecidableEq Sym] (A : QuantAutomaton Sym Q) {f : ωSequence ℚ → ℝ}
    (hb : ∀ q, ValBoundedOn (A.withInit q) f (A.withInit q).minWeight (A.withInit q).maxWeight)
    (hpi : IsPrefixIndep f) (hconst : ∀ c : ℚ, f (ωSequence.const c) = (c : ℝ))
    (topQ : Q → ℚ) (htopQ : ∀ q, (topQ q : ℝ) = (A.withInit q).topVal f)
    (F : OptCycleFamily A f topQ) (w : ωSequence Sym)
    (ρ : Run (livenessComponentSub A F) w) :
    (f ρ.weights ≤ A.val f w) ∨
    (f ρ.weights = (topQ A.init : ℝ) ∧ realSafetyClosure (A.val f) w = A.val f w) := by
  classical
  let C := livenessComponentSub A F
  let topA : ℚ := topQ A.init
  have hbA : ValBoundedOn A f A.minWeight A.maxWeight := by
    simpa [A.withInit_self] using hb A.init
  by_cases hlow : ∃ k, ρ.states k = Sum.inr (Sum.inr ())
  · left
    rcases hlow with ⟨k, hk⟩
    have hstay : ∀ n ≥ k, ρ.states n = Sum.inr (Sum.inr ()) ∧ ρ.weights n = A.minWeight := by
      intro n hn
      induction n with
      | zero =>
        have hk0 : k = 0 := Nat.eq_zero_of_le_zero hn
        subst hk0
        have hst := ρ.step 0
        rw [hk, mem_livenessComponentSub_trans_lower] at hst
        exact ⟨hk, hst.1⟩
      | succ t ih =>
        rcases Nat.eq_or_lt_of_le hn with rfl | hlt
        · have hst := ρ.step (t + 1)
          rw [hk, mem_livenessComponentSub_trans_lower] at hst
          exact ⟨hk, hst.1⟩
        · have ht := (ih (Nat.lt_succ_iff.1 hlt)).1
          have hst := ρ.step t
          rw [ht, mem_livenessComponentSub_trans_lower] at hst
          have hst1 := ρ.step (t + 1)
          rw [hst.2, mem_livenessComponentSub_trans_lower] at hst1
          exact ⟨hst.2, hst1.1⟩
    have hdrop : ρ.weights.drop k = ωSequence.const A.minWeight :=
      DFunLike.ext _ _ fun j ↦ (hstay (j + k) (Nat.le_add_left k j)).2
    have hfeq : f ρ.weights = (A.minWeight : ℝ) := by
      rw [← hpi.drop_eq ρ.weights _ _ (fun i ↦ (ρ.weight_bounds i).1)
        (fun i ↦ (ρ.weight_bounds i).2) k, hdrop, hconst]
    rw [hfeq]
    exact (A.val_mem_Icc hbA w).1
  · push Not at hlow
    by_cases hmid : ∃ k, ∃ p : (q : Q) × Fin (F.cycLen q), ρ.states k = Sum.inr (Sum.inl p)
    · right
      let N := Nat.find hmid
      have hN_spec : ∃ p, ρ.states N = Sum.inr (Sum.inl p) := Nat.find_spec hmid
      have hN_pos : 0 < N := by
        by_contra h0
        have hN0 : N = 0 := by omega
        rcases hN_spec with ⟨p, hp⟩
        rw [hN0, ρ.init_eq, livenessComponentSub_init] at hp
        cases hp
      let M := N - 1
      have hM1 : M + 1 = N := by omega
      have hup : ∀ n ≤ M, ∃ q : Q, ρ.states n = Sum.inl (reachStates A (w.take n), q) := by
        intro n hn
        induction n with
        | zero =>
          exact ⟨A.init, by simpa using ρ.init_eq⟩
        | succ t ih =>
          rcases ih (by omega) with ⟨qt, hqt⟩
          have hnot_mid : ¬ ∃ p, ρ.states (t + 1) = Sum.inr (Sum.inl p) :=
            Nat.find_min hmid (by omega)
          have htr := ρ.step t
          rw [hqt, mem_livenessComponentSub_trans_upper] at htr
          rcases htr with ⟨q', _, hst'⟩ | ⟨_, _, _, _, hst'⟩
          · refine ⟨q', ?_⟩
            rw [take_succ_eq_append, reachStates_concat]
            exact hst'
          · exact absurd ⟨_, hst'⟩ hnot_mid
      rcases hup M le_rfl with ⟨qM, hqM⟩
      rcases hN_spec with ⟨pN, hpN⟩
      have hjump := ρ.step M
      rw [hqM, hM1, hpN, mem_livenessComponentSub_trans_upper] at hjump
      rcases hjump with ⟨_, _, hno⟩ | ⟨hqM_opt, htopM, hwM, _, hpN_eq⟩
      · cases hno
      let c := F.cyc qM hqM_opt
      have hlen_c : F.cycLen qM = c.length := F.cycLen_of_hasOpt hqM_opt
      have hpos_c : 0 < c.length := F.cyc_pos qM hqM_opt
      have hstay_mid : ∀ k : ℕ,
          ρ.states (N + k) = Sum.inr (Sum.inl ⟨qM, ⟨(1 + k) % F.cycLen qM,
            Nat.mod_lt _ (F.cycLen_pos qM)⟩⟩) ∧
          ρ.weights (N + k) = topA ∧
          w (N + k) = c.word[(1 + k) % c.length]'(by
            rw [c.word_length]; exact Nat.mod_lt _ hpos_c) := by
        intro k
        induction k with
        | zero =>
          have hst0 : ρ.states (N + 0) =
              Sum.inr (Sum.inl ⟨qM, ⟨(1 + 0) % F.cycLen qM, Nat.mod_lt _ (F.cycLen_pos qM)⟩⟩) := by
            simpa [hpN_eq] using hpN
          have htr0 := ρ.step (N + 0)
          rw [hst0, mem_livenessComponentSub_trans_mid] at htr0
          rcases htr0 with ⟨_, hwa, hwt, _⟩ | ⟨_, _, hlo⟩
          · exact ⟨hst0, hwt, by rw [hwa]; congr 1; simp [hlen_c]⟩
          · exact absurd hlo (hlow (N + 1))
        | succ t ih =>
          have htr_t := ρ.step (N + t)
          rw [ih.1, mem_livenessComponentSub_trans_mid] at htr_t
          rcases htr_t with ⟨_, _, _, hnext⟩ | ⟨_, _, hlo⟩
          · have hnext_st : ρ.states (N + (t + 1)) =
                Sum.inr (Sum.inl ⟨qM, ⟨(1 + (t + 1)) % F.cycLen qM,
                  Nat.mod_lt _ (F.cycLen_pos qM)⟩⟩) := by
              have hmod : ((1 + t) % F.cycLen qM + 1) % F.cycLen qM =
                  (1 + (t + 1)) % F.cycLen qM := by
                rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
              convert hnext using 4
              exact Fin.ext hmod.symm
            have htr1 := ρ.step (N + (t + 1))
            rw [hnext_st, mem_livenessComponentSub_trans_mid] at htr1
            rcases htr1 with ⟨_, hwa, hwt, _⟩ | ⟨_, _, hlo⟩
            · exact ⟨hnext_st, hwt, by rw [hwa]; congr 1; simp [hlen_c]⟩
            · exact absurd hlo (hlow (N + (t + 1) + 1))
          · exact absurd hlo (hlow (N + t + 1))
      have hdrop_top : ρ.weights.drop N = ωSequence.const topA :=
        DFunLike.ext _ _ fun k ↦ by
          change ρ.weights (k + N) = topA
          rw [Nat.add_comm]; exact (hstay_mid k).2.1
      have hf_top : f ρ.weights = (topA : ℝ) := by
        rw [← hpi.drop_eq ρ.weights _ _ (fun i ↦ (ρ.weight_bounds i).1)
          (fun i ↦ (ρ.weight_bounds i).2) N, hdrop_top, hconst]
      -- Show `qM ∈ reachStates A (w.take M)` from the upper prefix
      have hqM_reach : qM ∈ reachStates A (w.take M) := by
        have hwalk : ∀ t (ht : t ≤ M), (hup t ht).choose ∈ reachStates A (w.take t) := by
          intro t ht
          induction t with
          | zero =>
            have h0 := (hup 0 (Nat.zero_le M)).choose_spec.symm.trans ρ.init_eq
            rw [livenessComponentSub_init] at h0
            have : (hup 0 (Nat.zero_le M)).choose = A.init :=
              congrArg Prod.snd (Sum.inl.inj h0)
            rw [this]; simp
          | succ s ih =>
            have htr := ρ.step s
            rw [(hup s (by omega)).choose_spec, (hup (s + 1) ht).choose_spec,
              mem_livenessComponentSub_trans_upper] at htr
            rcases htr with ⟨q', htrA, hst'⟩ | ⟨_, _, _, _, hno⟩
            · have hq' : q' = (hup (s + 1) ht).choose :=
                (congrArg Prod.snd (Sum.inl.inj hst')).symm
              have hmem : q' ∈ stepSet A (reachStates A (w.take s)) (w s) :=
                (mem_stepSet_iff A _ _ _).2 ⟨_, ih (by omega), ρ.weights s, htrA⟩
              rwa [← reachStates_concat, ← take_succ_eq_append, hq'] at hmem
            · cases hno
        have hMeq : (hup M le_rfl).choose = qM :=
          congrArg Prod.snd (Sum.inl.inj ((hup M le_rfl).choose_spec.symm.trans hqM))
        rw [← hMeq]; exact hwalk M le_rfl
      rcases (mem_reachStates_iff A (w.take M) qM).1 hqM_reach with ⟨pM, hinitM, hwordM, hfinM⟩
      have hw_tail : w.drop M = periodicWord c.word (by
          intro h; have := congrArg List.length h
          rw [c.word_length] at this; exact Nat.ne_of_gt hpos_c this) := by
        refine DFunLike.ext _ _ fun k ↦ ?_
        rw [periodicWord_apply]
        cases k with
        | zero =>
          change w (0 + M) = c.word[0 % c.word.length]'_
          simp only [Nat.zero_add, Nat.zero_mod]
          exact hwM
        | succ t =>
          change w (t + 1 + M) = c.word[(t + 1) % c.word.length]'_
          have h1 : t + 1 + M = N + t := by omega
          rw [h1, (hstay_mid t).2.2]
          congr 1; rw [c.word_length, Nat.add_comm 1 t]
      let ρcyc : Run (A.withInit pM.finish) (w.drop M) :=
        ⟨⟨fun k ↦ c.stateAt (k % c.length) (le_of_lt (Nat.mod_lt _ hpos_c))⟩,
          ⟨fun k ↦ c.weights[k % c.length]'(by rw [c.weights_length]; exact Nat.mod_lt _ hpos_c)⟩,
          by
            change c.stateAt (0 % c.length) _ = (A.withInit pM.finish).init
            rw [A.withInit_init, hfinM, c.stateAt_congr _ (Nat.zero_le _) (Nat.zero_mod _),
              Path.stateAt_zero, F.cyc_start],
          fun k ↦ by
            change (c.weights[k % c.length]'_, c.stateAt ((k + 1) % c.length) _) ∈
              (A.withInit pM.finish).trans (c.stateAt (k % c.length) _) (w.drop M k)
            rw [A.withInit_trans]
            have hstep := c.step_at (Nat.mod_lt k hpos_c)
            have hwk : w.drop M k = c.word[k % c.length]'(by
                rw [c.word_length]; exact Nat.mod_lt _ hpos_c) := by
              rw [hw_tail, periodicWord_apply]; congr 1; rw [c.word_length]
            rw [hwk]
            by_cases hwrap : k % c.length + 1 < c.length
            · have hmod : (k + 1) % c.length = k % c.length + 1 := by
                have hgt : 1 < c.length := by omega
                rw [Nat.add_mod, Nat.mod_eq_of_lt hgt, Nat.mod_eq_of_lt hwrap]
              rw [c.stateAt_congr _ (le_of_lt hwrap) hmod]
              exact hstep
            · have hlast : k % c.length + 1 = c.length := by have := Nat.mod_lt k hpos_c; omega
              have hmod0 : (k + 1) % c.length = 0 := by
                have h1 := Nat.div_add_mod k c.length
                have hmul : c.length * (k / c.length + 1) = c.length * (k / c.length) + c.length :=
                  by rw [Nat.mul_add, Nat.mul_one]
                exact Nat.mod_eq_zero_of_dvd ⟨k / c.length + 1, by omega⟩
              have hst_eq : c.stateAt ((k + 1) % c.length) (le_of_lt (Nat.mod_lt _ hpos_c)) =
                  c.stateAt (k % c.length + 1) (Nat.mod_lt _ hpos_c) := by
                rw [c.stateAt_congr _ (Nat.zero_le _) hmod0, Path.stateAt_zero, F.cyc_start,
                  c.stateAt_congr _ le_rfl hlast, Path.stateAt_length, F.cyc_finish]
              rwa [hst_eq]⟩
      let ρA := appendPathRun pM hinitM ρcyc
      have hw_eq : pM.word ++ω w.drop M = w := by rw [hwordM, take_append_drop_eq]
      let ρA' : Run A w := ⟨ρA.states, ρA.weights, ρA.init_eq, fun i ↦ by
        have h := ρA.step i
        rwa [show (pM.word ++ω w.drop M) i = w i from congrArg (fun s ↦ s i) hw_eq] at h⟩
      have hdropA : ρA'.weights.drop pM.length = periodicWord c.weights (by
          intro h; have := congrArg List.length h
          rw [c.weights_length] at this; exact Nat.ne_of_gt hpos_c this) := by
        have h1 := appendPathRun_weights_drop pM hinitM ρcyc
        refine DFunLike.ext _ _ fun k ↦ ?_
        have h2 := congrArg (fun s : ωSequence ℚ ↦ s k) h1
        rw [h2, periodicWord_apply]
        change c.weights[k % c.length]'_ = c.weights[k % c.weights.length]'_
        congr 1; rw [c.weights_length]
      have hA_ge : (topQ qM : ℝ) ≤ A.val f w := by
        have h1 := hpi.drop_eq ρA'.weights _ _ (fun i ↦ (ρA'.weight_bounds i).1)
          (fun i ↦ (ρA'.weight_bounds i).2) pM.length
        rw [hdropA] at h1
        exact le_trans (F.cyc_val qM hqM_opt) (h1 ▸ A.le_val_of_run hbA ρA')
      have hSC_le : realSafetyClosure (A.val f) w ≤ (topQ qM : ℝ) := by
        have h1 : realSafetyClosure (A.val f) w ≤
            ⨆ w' : ωSequence Sym, A.val f (w.take M ++ω w') := by
          rw [realSafetyClosure_eq_iInf_iSup]
          refine ciInf_le ⟨(A.minWeight : ℝ), Set.forall_mem_range.2 fun k ↦ ?_⟩ M
          have hbdd : BddAbove (Set.range fun w' : ωSequence Sym ↦ A.val f (w.take k ++ω w')) :=
            ⟨(A.maxWeight : ℝ), Set.forall_mem_range.2 fun w' ↦ (A.val_mem_Icc hbA _).2⟩
          exact le_trans (A.val_mem_Icc hbA (w.take k ++ω w)).1 (le_ciSup hbdd w)
        rw [iSup_val_append_eq_max_topVal A hb hpi topQ htopQ (w.take M)] at h1
        have hmax_eq : maxTopOf topQ topA (reachStates A (w.take M)) =
            ((reachStates A (w.take M)).image topQ).max'
              ((reachStates_nonempty A (w.take M)).image topQ) := by
          unfold maxTopOf; simp only [reachStates_nonempty A (w.take M), ↓reduceDIte]
        rw [← hmax_eq, ← htopM] at h1
        exact h1
      have hA_le_SC : A.val f w ≤ realSafetyClosure (A.val f) w := by
        have h := le_safetyClosure (A.toProperty f hbA) w
        have hcoe : (A.toProperty f hbA w).1 ≤ (safetyClosure (A.toProperty f hbA) w).1 := h
        rw [A.coe_toProperty, coe_safetyClosure_toProperty] at hcoe
        exact EReal.coe_le_coe_iff.1 hcoe
      exact ⟨hf_top, le_antisymm (le_trans hSC_le hA_ge) hA_le_SC⟩
    · left
      push Not at hmid
      have hup : ∀ n : ℕ, ∃ S q, ρ.states n = Sum.inl (S, q) := fun n ↦ by
        cases h : ρ.states n with
        | inl p => exact ⟨p.1, p.2, rfl⟩
        | inr r =>
          cases r with
          | inl p => exact absurd h (hmid n p)
          | inr u => cases u; exact absurd h (hlow n)
      let qA : ℕ → Q := fun n ↦ (hup n).choose_spec.choose
      have hqA_eq : ∀ n, ρ.states n = Sum.inl ((hup n).choose, qA n) :=
        fun n ↦ (hup n).choose_spec.choose_spec
      let ρA : Run A w :=
        ⟨⟨qA⟩, ρ.weights, by
            have h0 := (hqA_eq 0).symm.trans ρ.init_eq
            rw [livenessComponentSub_init] at h0
            exact congrArg Prod.snd (Sum.inl.inj h0),
          fun i ↦ by
            have htr := ρ.step i
            rw [hqA_eq i, hqA_eq (i + 1), mem_livenessComponentSub_trans_upper] at htr
            rcases htr with ⟨q', hx, hst'⟩ | ⟨_, _, _, _, hno⟩
            · have hq' : q' = qA (i + 1) := (congrArg Prod.snd (Sum.inl.inj hst')).symm
              change (ρ.weights i, qA (i + 1)) ∈ A.trans (qA i) (w i)
              rwa [← hq']
            · cases hno⟩
      exact A.le_val_of_run hbA ρA

/-- Helper 3: From every finite prefix `u`, `livenessComponentSub A F` has a continuation achieving
`topQ A.init`. -/
private theorem livenessComponentSub_pref_top [Fintype Sym] [Fintype Q] [Nonempty Sym]
    [DecidableEq Q] [DecidableEq Sym] (A : QuantAutomaton Sym Q) {f : ωSequence ℚ → ℝ}
    (hb : ∀ q, ValBoundedOn (A.withInit q) f (A.withInit q).minWeight (A.withInit q).maxWeight)
    (hpi : IsPrefixIndep f) (hconst : ∀ c : ℚ, f (ωSequence.const c) = (c : ℝ))
    (topQ : Q → ℚ) (htopQ : ∀ q, (topQ q : ℝ) = (A.withInit q).topVal f)
    (F : OptCycleFamily A f topQ)
    (hbC : ValBoundedOn (livenessComponentSub A F) f
      (livenessComponentSub A F).minWeight (livenessComponentSub A F).maxWeight)
    (u : List Sym) :
    ∃ w' : ωSequence Sym, (topQ A.init : ℝ) ≤ (livenessComponentSub A F).val f (u ++ω w') := by
  classical
  let C := livenessComponentSub A F
  let topA : ℚ := topQ A.init
  let S := reachStates A u
  have hSne : S.Nonempty := reachStates_nonempty A u
  obtain ⟨qOpt, hqOptMem, hqOptEq⟩ :=
    Finset.mem_image.1 (Finset.max'_mem (S.image topQ) (hSne.image topQ))
  rcases (mem_reachStates_iff A u qOpt).1 hqOptMem with ⟨p0, hinit0, hword0, hfin0⟩
  obtain ⟨stem, q_c, hqc_opt, hst_start, hst_fin, htop_ge⟩ := F.lasso_exists qOpt
  let p := p0.append stem (hfin0.trans hst_start.symm)
  have hp_init : p.start = A.init := by simp [p, hinit0]
  have hp_fin : p.finish = q_c := by simp [p, hst_fin]
  let u' := p.word
  let S' := reachStates A u'
  have hqc_S' : q_c ∈ S' := (mem_reachStates_iff A u' q_c).2 ⟨p, hp_init, rfl, hp_fin⟩
  have hmax_le : ∀ r ∈ S', topQ r ≤ topQ qOpt := by
    intro r hr
    rcases (mem_reachStates_iff A u' r).1 hr with ⟨pr, hr_init, hr_word, hr_fin⟩
    have hu_le : u.length ≤ pr.length := by
      rw [← pr.word_length, hr_word]
      simp only [u', p, Path.append_word, hword0, List.length_append]
      exact Nat.le_add_right _ _
    let pr0 := pr.take u.length hu_le
    have hpr0_word : pr0.word = u := by
      apply List.ext_getElem
      · rw [pr0.word_length, pr.take_length]
      · intro i hi1 hi2
        rw [pr.take_word_getElem u.length hu_le i hi1]
        simp [hr_word, u', p, Path.append_word, hword0, List.getElem_append_left hi2]
    have hmid_S : pr0.finish ∈ S :=
      (mem_reachStates_iff A u pr0.finish).2 ⟨pr0, by simp [pr0, hr_init], hpr0_word, rfl⟩
    have htop_drop : topQ r ≤ topQ pr0.finish := by
      have hmono : ∀ t (ht : u.length + t ≤ pr.length),
          topQ (pr.stateAt (u.length + t) ht) ≤ topQ (pr.stateAt u.length hu_le) := by
        intro t
        induction t with
        | zero => intro _; exact le_rfl
        | succ s ih =>
          intro hs
          have h1' : topQ (pr.stateAt (u.length + (s + 1)) hs) ≤
              topQ (pr.stateAt (u.length + s) (by omega)) := by
            have h1 := topVal_le_of_trans A hb hpi (pr.step_at (i := u.length + s) (by omega))
            rw [← htopQ, ← htopQ] at h1
            exact_mod_cast h1
          exact le_trans h1' (ih (by omega))
      have h2 := hmono (pr.length - u.length) (by omega)
      have hfin_eq : pr.stateAt (u.length + (pr.length - u.length)) (by omega) = r := by
        rw [pr.stateAt_congr _ le_rfl (by omega), Path.stateAt_length, hr_fin]
      rw [hfin_eq] at h2
      simpa [pr0] using h2
    have hmid_le : topQ pr0.finish ≤ topQ qOpt := by
      rw [hqOptEq]
      exact Finset.le_max' (S.image topQ) _ (Finset.mem_image.2 ⟨pr0.finish, hmid_S, rfl⟩)
    exact le_trans htop_drop hmid_le
  have hqc_max : topQ q_c = maxTopOf topQ topA S' := by
    unfold maxTopOf
    have hS'ne : S'.Nonempty := reachStates_nonempty A u'
    simp only [hS'ne, ↓reduceDIte]
    apply le_antisymm
    · exact Finset.le_max' _ _ (Finset.mem_image.2 ⟨q_c, hqc_S', rfl⟩)
    · exact Finset.max'_le _ _ _ fun y hy ↦ by
        rcases Finset.mem_image.1 hy with ⟨r, hr, rfl⟩
        exact le_trans (hmax_le r hr) htop_ge
  let c := F.cyc q_c hqc_opt
  have hc_pos := F.cyc_pos q_c hqc_opt
  have hlen_c : F.cycLen q_c = c.length := F.cycLen_of_hasOpt hqc_opt
  have hc_ne : c.word ≠ [] := fun h ↦ by
    have := congrArg List.length h; rw [c.word_length] at this; exact Nat.ne_of_gt hc_pos this
  let w' : ωSequence Sym := stem.word ++ω periodicWord c.word hc_ne
  have hword_tot : u ++ω w' = u' ++ω periodicWord c.word hc_ne := by
    refine DFunLike.ext _ _ fun k ↦ ?_
    simp only [w', u', p, Path.append_word, hword0]
    by_cases hk1 : k < u.length
    · rw [appendωSequence_get_lt u _ hk1,
        appendωSequence_get_lt (u ++ stem.word) _ (by simp; omega),
        List.getElem_append_left hk1]
    · push Not at hk1
      rw [appendωSequence_get_ge u _ hk1]
      by_cases hk2 : k - u.length < stem.word.length
      · rw [appendωSequence_get_lt stem.word _ hk2,
          appendωSequence_get_lt (u ++ stem.word) _ (by rw [List.length_append]; omega),
          List.getElem_append_right hk1]
      · push Not at hk2
        rw [appendωSequence_get_ge stem.word _ hk2,
          appendωSequence_get_ge (u ++ stem.word) _ (by rw [List.length_append]; omega)]
        simp [Nat.sub_sub]
  let wtot := u' ++ω periodicWord c.word hc_ne
  let ρC : Run C wtot :=
    ⟨⟨fun k ↦ if hk : k ≤ p.length then
        Sum.inl (reachStates A (wtot.take k), p.stateAt k hk)
      else
        Sum.inr (Sum.inl ⟨q_c, ⟨(k - p.length) % F.cycLen q_c,
          Nat.mod_lt _ (F.cycLen_pos q_c)⟩⟩)⟩,
     ⟨fun k ↦ if hk : k < p.length then
        p.weights[k]'(by rw [p.weights_length]; exact hk)
      else topA⟩,
     by
       change (if hk : 0 ≤ p.length then
         Sum.inl (reachStates A (wtot.take 0), p.stateAt 0 hk)
       else
         Sum.inr (Sum.inl ⟨q_c, ⟨(0 - p.length) % F.cycLen q_c,
           Nat.mod_lt _ (F.cycLen_pos q_c)⟩⟩)) = C.init
       simp only [Nat.zero_le, ↓reduceDIte, Path.stateAt_zero, hp_init, ωSequence.take_zero,
         reachStates_nil, C, livenessComponentSub_init],
     fun k ↦ by
       by_cases hk : k < p.length
       · have hk1 : k + 1 ≤ p.length := hk
         have hkle : k ≤ p.length := le_of_lt hk
         change (if h : k < p.length then _ else _, if h : k + 1 ≤ p.length then _ else _) ∈
           C.trans (if h : k ≤ p.length then _ else _) (wtot k)
         simp only [hk, hk1, hkle, ↓reduceDIte]
         rw [mem_livenessComponentSub_trans_upper]
         left
         have hwtot_k : wtot k = p.word[k]'(by rw [p.word_length]; exact hk) :=
           appendωSequence_get_lt p.word _ (by rw [p.word_length]; exact hk)
         refine ⟨p.stateAt (k + 1) hk1, hwtot_k ▸ p.step_at hk, ?_⟩
         rw [take_succ_eq_append, reachStates_concat]
       · push Not at hk
         have hnotlt : ¬ k < p.length := not_lt.2 hk
         have hnotle1 : ¬ k + 1 ≤ p.length := by omega
         change (if h : k < p.length then _ else _, if h : k + 1 ≤ p.length then _ else _) ∈
           C.trans (if h : k ≤ p.length then _ else _) (wtot k)
         simp only [hnotlt, hnotle1, ↓reduceDIte]
         by_cases heq : k = p.length
         · subst heq
           simp only [le_refl, ↓reduceDIte]
           have htake_u' : wtot.take p.length = u' := by
             apply List.ext_getElem
             · rw [length_take_eq, Path.word_length]
             · intro i _ hi2
               rw [getElem_take_eq]
               exact appendωSequence_get_lt u' _ hi2
           have hst_qc : p.stateAt p.length le_rfl = q_c := p.stateAt_length.trans hp_fin
           have hwtot_0 : wtot p.length = c.word[0]'(by rw [c.word_length]; exact hc_pos) := by
             have h1 : p.length = u'.length := p.word_length.symm
             rw [h1, appendωSequence_get_ge u' _ le_rfl, Nat.sub_self, periodicWord_apply]
             simp
           have h1sub : p.length + 1 - p.length = 1 := by omega
           rw [htake_u', hst_qc, h1sub, mem_livenessComponentSub_trans_upper]
           right
           exact ⟨hqc_opt, hqc_max, hwtot_0, rfl, rfl⟩
         · have hnotle : ¬ k ≤ p.length := by omega
           simp only [hnotle, ↓reduceDIte]
           rw [mem_livenessComponentSub_trans_mid]
           left
           have hwtot_k : wtot k = c.word[(k - p.length) % F.cycLen q_c]'(by
               rw [c.word_length, ← hlen_c]; exact Nat.mod_lt _ (F.cycLen_pos q_c)) := by
             have h1 : u'.length ≤ k := by rw [p.word_length]; exact hk
             rw [appendωSequence_get_ge u' _ h1, p.word_length, periodicWord_apply]
             congr 1; rw [c.word_length, hlen_c]
           have hmod : ((k - p.length) % F.cycLen q_c + 1) % F.cycLen q_c =
               (k + 1 - p.length) % F.cycLen q_c := by
             rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]; congr 1; omega
           refine ⟨hqc_opt, hwtot_k, rfl, ?_⟩
           congr 3; exact Fin.ext hmod.symm⟩
  have hdropC : ρC.weights.drop p.length = ωSequence.const topA :=
    DFunLike.ext _ _ fun j ↦ by
      change (if h : j + p.length < p.length then _ else topA) = topA
      have hnot : ¬ j + p.length < p.length := by omega
      simp only [hnot, ↓reduceDIte]
  have hvalC : f ρC.weights = (topA : ℝ) := by
    rw [← hpi.drop_eq ρC.weights _ _ (fun i ↦ (ρC.weight_bounds i).1)
      (fun i ↦ (ρC.weight_bounds i).2) p.length, hdropC, hconst]
  refine ⟨w', ?_⟩
  rw [hword_tot, ← hvalC]
  exact C.le_val_of_run hbC ρC

/-- Soundness and liveness of `livenessComponentSub` for ANY nondeterministic prefix-independent
quantitative automaton (`A(w) = min(SafetyCl(A)(w), C(w))` and `IsLive C`). -/
theorem livenessComponentSub_sound [Fintype Sym] [Fintype Q] [Nonempty Sym] [DecidableEq Q]
    [DecidableEq Sym] (A : QuantAutomaton Sym Q) {f : ωSequence ℚ → ℝ}
    (hb : ∀ q, ValBoundedOn (A.withInit q) f (A.withInit q).minWeight (A.withInit q).maxWeight)
    (hpi : IsPrefixIndep f) (hconst : ∀ c : ℚ, f (ωSequence.const c) = (c : ℝ))
    (topQ : Q → ℚ) (htopQ : ∀ q, (topQ q : ℝ) = (A.withInit q).topVal f)
    (F : OptCycleFamily A f topQ)
    (hbC : ValBoundedOn (livenessComponentSub A F) f
      (livenessComponentSub A F).minWeight (livenessComponentSub A F).maxWeight) :
    (∀ w, A.val f w =
      min (realSafetyClosure (A.val f) w) ((livenessComponentSub A F).val f w)) ∧
    IsLive ((livenessComponentSub A F).toProperty f hbC) ∧
    (∀ w, realSafetyClosure ((livenessComponentSub A F).val f) w =
      (livenessComponentSub A F).topVal f) := by
  let C := livenessComponentSub A F
  let topA : ℚ := topQ A.init
  have htopA_eq : (topA : ℝ) = A.topVal f := by rw [htopQ A.init, A.withInit_self]
  have hbA : ValBoundedOn A f A.minWeight A.maxWeight := by
    simpa [A.withInit_self] using hb A.init
  have hA_le_C := livenessComponentSub_ge_A A F hbC
  have hcases := livenessComponentSub_run_cases A hb hpi hconst topQ htopQ F
  have hdecomp : ∀ w, A.val f w = min (realSafetyClosure (A.val f) w) (C.val f w) := by
    intro w
    have hA_le_SC : A.val f w ≤ realSafetyClosure (A.val f) w := by
      have h := le_safetyClosure (A.toProperty f hbA) w
      have hcoe : (A.toProperty f hbA w).1 ≤ (safetyClosure (A.toProperty f hbA) w).1 := h
      rw [A.coe_toProperty, coe_safetyClosure_toProperty] at hcoe
      exact EReal.coe_le_coe_iff.1 hcoe
    by_cases heq : realSafetyClosure (A.val f) w = A.val f w
    · rw [heq, min_eq_left (hA_le_C w)]
    · have hC_le_A : C.val f w ≤ A.val f w :=
        C.val_le_of_forall_run fun ρ ↦ (hcases w ρ).resolve_right fun h ↦ heq h.2
      rw [le_antisymm hC_le_A (hA_le_C w), min_eq_right hA_le_SC]
  have hC_le_topA : ∀ w, C.val f w ≤ (topA : ℝ) := fun w ↦
    C.val_le_of_forall_run fun ρ ↦ by
      rcases hcases w ρ with h1 | ⟨h2, _⟩
      · rw [htopA_eq]; exact le_trans h1 (A.botVal_le_val_le_topVal hbA w).2
      · exact le_of_eq h2
  have hC_top : C.topVal f = (topA : ℝ) := by
    apply le_antisymm
    · rw [C.topVal_eq_sSup]
      refine csSup_le ⟨_, ωSequence.const (Classical.arbitrary Sym), rfl⟩ ?_
      rintro _ ⟨w, rfl⟩; exact hC_le_topA w
    · obtain ⟨w', hw'⟩ := livenessComponentSub_pref_top A hb hpi hconst topQ htopQ F hbC []
      exact le_trans hw' (C.botVal_le_val_le_topVal hbC _).2
  have hC_sc_top : ∀ w, realSafetyClosure (C.val f) w = C.topVal f := fun w ↦ by
    rw [hC_top]
    apply le_antisymm
    · have h := (safetyClosure (C.toProperty f hbC) w).2
      rw [coe_safetyClosure_toProperty] at h
      exact hC_top ▸ EReal.coe_le_coe_iff.1 h
    · rw [realSafetyClosure_eq_iInf_iSup]
      refine le_ciInf fun n ↦ ?_
      obtain ⟨w', hw'⟩ :=
        livenessComponentSub_pref_top A hb hpi hconst topQ htopQ F hbC (w.take n)
      have hbdd : BddAbove (Set.range fun w'' : ωSequence Sym ↦ C.val f (w.take n ++ω w'')) :=
        ⟨(C.maxWeight : ℝ), Set.forall_mem_range.2 fun w'' ↦ (C.val_mem_Icc hbC _).2⟩
      exact le_trans hw' (le_ciSup hbdd w')
  have hC_live : IsLive (C.toProperty f hbC) :=
    isLive_of_safetyClosure_eq_top fun w ↦ Subtype.ext <| by
      rw [coe_safetyClosure_toProperty]
      change (realSafetyClosure (C.val f) w : EReal) = (C.topVal f : EReal)
      rw [hC_sc_top w]
  exact ⟨hdecomp, hC_live, hC_sc_top⟩

/-- Helper: construct a canonical shortest-cycle `OptCycleFamily` from per-state lasso existence. -/
private theorem nonempty_optCycleFamily_of_lasso (A : QuantAutomaton Sym Q)
    (f : ωSequence ℚ → ℝ) (topQ : Q → ℚ)
    (hlasso : ∀ q : Q, ∃ (stem cyc : Path A) (hpos : 0 < cyc.length),
      stem.start = q ∧ stem.finish = cyc.start ∧ cyc.finish = cyc.start ∧
      topQ q ≤ topQ cyc.start ∧
      (topQ cyc.start : ℝ) ≤ f (periodicWord cyc.weights (by
        intro h; have := congrArg List.length h
        rw [Path.weights_length] at this; exact Nat.ne_of_gt hpos this))) :
    Nonempty (OptCycleFamily A f topQ) := by
  classical
  let optStates : Set Q := { q : Q | ∃ (cyc : Path A) (hpos : 0 < cyc.length),
    cyc.start = q ∧ cyc.finish = q ∧
    (topQ q : ℝ) ≤ f (periodicWord cyc.weights (by
      intro h; have := congrArg List.length h
      rw [Path.weights_length] at this; exact Nat.ne_of_gt hpos this)) }
  let hasLen : Q → ℕ → Prop := fun q L ↦
    0 < L ∧ ∃ (cyc : Path A) (hpos : 0 < cyc.length),
      cyc.start = q ∧ cyc.finish = q ∧ cyc.length = L ∧
      (topQ q : ℝ) ≤ f (periodicWord cyc.weights (by
        intro h; have := congrArg List.length h
        rw [Path.weights_length] at this; exact Nat.ne_of_gt hpos this))
  have hex : ∀ q, q ∈ optStates → ∃ L, hasLen q L := fun q hq ↦ by
    rcases hq with ⟨c, hpos, h1, h2, h3⟩
    exact ⟨c.length, hpos, c, hpos, h1, h2, rfl, h3⟩
  let pickCyc : ∀ q, q ∈ optStates → Path A :=
    fun q hq ↦ (Nat.find_spec (hex q hq)).2.choose
  have hpick_spec : ∀ q (hq : q ∈ optStates),
      ∃ hpos : 0 < (pickCyc q hq).length,
        (pickCyc q hq).start = q ∧ (pickCyc q hq).finish = q ∧
        (topQ q : ℝ) ≤ f (periodicWord (pickCyc q hq).weights (by
          intro h; have := congrArg List.length h
          rw [Path.weights_length] at this; exact Nat.ne_of_gt hpos this)) := fun q hq ↦ by
    rcases (Nat.find_spec (hex q hq)).2.choose_spec with ⟨hpos, h1, h2, _, h4⟩
    exact ⟨hpos, h1, h2, h4⟩
  refine ⟨⟨optStates, pickCyc,
    fun q hq ↦ (hpick_spec q hq).choose_spec.1,
    fun q hq ↦ (hpick_spec q hq).choose_spec.2.1,
    fun q hq ↦ (hpick_spec q hq).choose,
    fun q hq ↦ (hpick_spec q hq).choose_spec.2.2,
    fun q ↦ by
      obtain ⟨stem, cyc, hpos, h1, h2, h3, h4, h5⟩ := hlasso q
      exact ⟨stem, cyc.start, ⟨cyc, hpos, rfl, h3, h5⟩, h1, h2, h4⟩⟩⟩

/-- Helper: monotonic non-increase of `topQ` along any path of `A`. -/
private theorem topQ_finish_le_start [Fintype Sym] [Fintype Q] [Nonempty Sym]
    (A : QuantAutomaton Sym Q) {f : ωSequence ℚ → ℝ}
    (hb : ∀ q, ValBoundedOn (A.withInit q) f (A.withInit q).minWeight (A.withInit q).maxWeight)
    (hpi : IsPrefixIndep f) (topQ : Q → ℚ)
    (htopQ : ∀ q, (topQ q : ℝ) = (A.withInit q).topVal f) (p : Path A) :
    topQ p.finish ≤ topQ p.start := by
  have hmono : ∀ t (ht : t ≤ p.length), topQ (p.stateAt t ht) ≤ topQ p.start := by
    intro t
    induction t with
    | zero => intro _; rw [Path.stateAt_zero]
    | succ s ih =>
      intro hs
      have h1 := topVal_le_of_trans A hb hpi (p.step_at hs)
      rw [← htopQ, ← htopQ] at h1
      exact le_trans (by exact_mod_cast h1) (ih (Nat.le_of_succ_le hs))
  simpa using hmono p.length le_rfl

/-- Existence of a canonical `OptCycleFamily` for all four prefix-independent value functions
(`valLimInf`, `valLimSup`, `valLimInfAvg`, `valLimSupAvg`), choosing shortest optimal cycles. -/
theorem exists_optCycleFamily_four [Finite Sym] [Finite Q] [Nonempty Sym]
    (A : QuantAutomaton Sym Q) :
    (∃ topQ : Q → ℚ, (∀ q, (topQ q : ℝ) = (A.withInit q).topVal valLimInf) ∧
      Nonempty (OptCycleFamily A valLimInf topQ)) ∧
    (∃ topQ : Q → ℚ, (∀ q, (topQ q : ℝ) = (A.withInit q).topVal valLimSup) ∧
      Nonempty (OptCycleFamily A valLimSup topQ)) ∧
    (∃ topQ : Q → ℚ, (∀ q, (topQ q : ℝ) = (A.withInit q).topVal valLimInfAvg) ∧
      Nonempty (OptCycleFamily A valLimInfAvg topQ)) ∧
    (∃ topQ : Q → ℚ, (∀ q, (topQ q : ℝ) = (A.withInit q).topVal valLimSupAvg) ∧
      Nonempty (OptCycleFamily A valLimSupAvg topQ)) := by
  classical
  let _ := Fintype.ofFinite Sym
  let _ := Fintype.ofFinite Q
  have hnil_len : ∀ q : Q, (Path.nil (A.withInit q) q).length = 0 := fun q ↦ by
    rw [← Path.word_length, Path.nil_word]; rfl
  -- Helper: repeating a closed cycle `cyc` from `cyc.start` achieves `f (periodicWord cyc.weights)`
  have hcyc_le_top : ∀ (f : ωSequence ℚ → ℝ)
      (hbf : ∀ q, ValBoundedOn (A.withInit q) f (A.withInit q).minWeight (A.withInit q).maxWeight)
      (cyc : Path A) (hclosed : cyc.finish = cyc.start) (hpos : 0 < cyc.length),
      f (periodicWord cyc.weights (by
        intro h; have := congrArg List.length h
        rw [Path.weights_length] at this; exact Nat.ne_of_gt hpos this)) ≤
        (A.withInit cyc.start).topVal f := fun f hbf cyc hclosed hpos ↦ by
    let cyc0 := cyc.toWithInit cyc.start
    let ρL := lassoRun (Path.nil (A.withInit cyc.start) cyc.start) cyc0
      (by simp) (by simp [cyc0]) (by simp [cyc0, hclosed])
      (by simpa [cyc0] using hpos)
    have hw_eq : ρL.weights = periodicWord cyc.weights (by
        intro h; have := congrArg List.length h
        rw [Path.weights_length] at this; exact Nat.ne_of_gt hpos this) :=
      DFunLike.ext _ _ fun k ↦ by
        have h1 := lassoRun_weight_add (Path.nil (A.withInit cyc.start) cyc.start) cyc0
          (by simp) (by simp [cyc0]) (by simp [cyc0, hclosed])
          (by simpa [cyc0] using hpos) k
        simp only [hnil_len, Nat.zero_add] at h1
        rw [h1, periodicWord_apply]
        simp only [cyc0, Path.toWithInit_weights, Path.toWithInit_length, Path.weights_length]
    rw [← hw_eq]
    exact le_trans ((A.withInit cyc.start).le_val_of_run (hbf cyc.start) ρL)
      ((A.withInit cyc.start).botVal_le_val_le_topVal (hbf cyc.start) _).2
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- `valLimInf`
    let topQ : Q → ℚ := fun q ↦ (exists_rat_topVal_six (A.withInit q)).2.2.1.choose
    have htopQ : ∀ q, (topQ q : ℝ) = (A.withInit q).topVal valLimInf :=
      fun q ↦ (exists_rat_topVal_six (A.withInit q)).2.2.1.choose_spec.symm
    refine ⟨topQ, htopQ, nonempty_optCycleFamily_of_lasso A valLimInf topQ fun q ↦ ?_⟩
    obtain ⟨stem, cyc, hinit, hjoin, hclosed, hpos, hall⟩ :=
      exists_lasso_topVal_valLimInf (A.withInit q)
    let stem' := stem.ofWithInit
    let cyc' := cyc.ofWithInit
    have hpos' : 0 < cyc'.length := by simpa [cyc'] using hpos
    have hne' : cyc'.weights ≠ [] := fun h ↦ by
      have := congrArg List.length h
      rw [Path.weights_length] at this; exact Nat.ne_of_gt hpos' this
    have hval_ge : (topQ q : ℝ) ≤ valLimInf (periodicWord cyc'.weights hne') := by
      rw [valLimInf_eq]
      have hge_all : ∀ n, (topQ q : ℝ) ≤ ((periodicWord cyc'.weights hne' n : ℚ) : ℝ) := fun n ↦ by
        rw [periodicWord_apply, htopQ q]
        have hpos_w : 0 < cyc.weights.length := by rw [cyc.weights_length]; exact hpos
        have hi : n % cyc'.weights.length < cyc.weights.length := by
          simpa [cyc'] using Nat.mod_lt n hpos_w
        simpa [cyc'] using hall (n % cyc'.weights.length) hi
      have hmax : ∀ n, ((periodicWord cyc'.weights hne' n : ℚ) : ℝ) ≤ (A.maxWeight : ℝ) :=
        fun n ↦ by
        rw [periodicWord_apply]
        have hi : n % cyc'.weights.length < cyc'.length := by
          rw [← cyc'.weights_length]; exact Nat.mod_lt _ (by rw [cyc'.weights_length]; exact hpos')
        exact_mod_cast A.le_maxWeight_of_mem (A.mem_weightSet_of_trans (cyc'.step_at hi))
      have hb := isBoundedUnder_of_bounds hge_all hmax
      exact Filter.le_liminf_of_le hb.1.isCoboundedUnder_ge (Eventually.of_forall hge_all)
    have htop_le : topQ q ≤ topQ cyc'.start := by
      have h1 := le_trans hval_ge (hcyc_le_top valLimInf
        (fun r ↦ (valBoundedOn_six (A.withInit r)).2.2.1) cyc'
        (by simpa [cyc'] using hclosed) hpos')
      rw [← htopQ] at h1; exact_mod_cast h1
    have htop_ge : topQ cyc'.start ≤ topQ q := by
      have h1 := topQ_finish_le_start A (fun r ↦ (valBoundedOn_six (A.withInit r)).2.2.1)
        isPrefixIndep_valLimInf topQ htopQ stem'
      simpa [stem', cyc', hinit, hjoin] using h1
    have htop_eq : topQ cyc'.start = topQ q := le_antisymm htop_ge htop_le
    exact ⟨stem', cyc', hpos', by simpa [stem'] using hinit, by simpa [stem', cyc'] using hjoin,
      by simpa [cyc'] using hclosed, htop_le, htop_eq ▸ hval_ge⟩
  · -- `valLimSup`
    let topQ : Q → ℚ := fun q ↦ (exists_rat_topVal_six (A.withInit q)).2.2.2.1.choose
    have htopQ : ∀ q, (topQ q : ℝ) = (A.withInit q).topVal valLimSup :=
      fun q ↦ (exists_rat_topVal_six (A.withInit q)).2.2.2.1.choose_spec.symm
    refine ⟨topQ, htopQ, nonempty_optCycleFamily_of_lasso A valLimSup topQ fun q ↦ ?_⟩
    obtain ⟨stem, cyc, hinit, hjoin, hclosed, hpos, idx, hidx, hwt⟩ :=
      exists_lasso_topVal_valLimSup (A.withInit q)
    let stem' := stem.ofWithInit
    let cyc' := cyc.ofWithInit
    have hpos' : 0 < cyc'.length := by simpa [cyc'] using hpos
    have hidx' : idx < cyc'.weights.length := by simpa [cyc'] using hidx
    have hne' : cyc'.weights ≠ [] := fun h ↦ by
      have := congrArg List.length h
      rw [Path.weights_length] at this; exact Nat.ne_of_gt hpos' this
    have hval_ge : (topQ q : ℝ) ≤ valLimSup (periodicWord cyc'.weights hne') := by
      rw [valLimSup_eq]
      have hmin_all : ∀ n, (A.minWeight : ℝ) ≤ ((periodicWord cyc'.weights hne' n : ℚ) : ℝ) :=
        fun n ↦ by
        rw [periodicWord_apply]
        have hi : n % cyc'.weights.length < cyc'.length := by
          rw [← cyc'.weights_length]; exact Nat.mod_lt _ (by rw [cyc'.weights_length]; exact hpos')
        exact_mod_cast A.minWeight_le_of_mem (A.mem_weightSet_of_trans (cyc'.step_at hi))
      have hmax_all : ∀ n, ((periodicWord cyc'.weights hne' n : ℚ) : ℝ) ≤ (A.maxWeight : ℝ) :=
        fun n ↦ by
        rw [periodicWord_apply]
        have hi : n % cyc'.weights.length < cyc'.length := by
          rw [← cyc'.weights_length]; exact Nat.mod_lt _ (by rw [cyc'.weights_length]; exact hpos')
        exact_mod_cast A.le_maxWeight_of_mem (A.mem_weightSet_of_trans (cyc'.step_at hi))
      have hb := isBoundedUnder_of_bounds hmin_all hmax_all
      refine Filter.le_limsup_of_frequently_le (Filter.frequently_atTop.2 fun M ↦ ?_) hb.1
      refine ⟨M * cyc'.weights.length + idx, by
          have : M ≤ M * cyc'.weights.length :=
            Nat.le_mul_of_pos_right M (by rw [cyc'.weights_length]; exact hpos')
          omega, ?_⟩
      rw [periodicWord_apply, htopQ q]
      have hmod : (M * cyc'.weights.length + idx) % cyc'.weights.length = idx := by
        rw [Nat.add_mod, Nat.mul_mod_left, Nat.zero_add, Nat.mod_mod, Nat.mod_eq_of_lt hidx']
      have hget : cyc'.weights[(M * cyc'.weights.length + idx) % cyc'.weights.length]'(
          Nat.mod_lt _ (by rw [cyc'.weights_length]; exact hpos')) = cyc'.weights[idx]'hidx' := by
        congr 1
      rw [hget]
      simpa [cyc'] using le_of_eq hwt.symm
    have htop_le : topQ q ≤ topQ cyc'.start := by
      have h1 := le_trans hval_ge (hcyc_le_top valLimSup
        (fun r ↦ (valBoundedOn_six (A.withInit r)).2.2.2.1) cyc'
        (by simpa [cyc'] using hclosed) hpos')
      rw [← htopQ] at h1; exact_mod_cast h1
    have htop_ge : topQ cyc'.start ≤ topQ q := by
      have h1 := topQ_finish_le_start A (fun r ↦ (valBoundedOn_six (A.withInit r)).2.2.2.1)
        isPrefixIndep_valLimSup topQ htopQ stem'
      simpa [stem', cyc', hinit, hjoin] using h1
    have htop_eq : topQ cyc'.start = topQ q := le_antisymm htop_ge htop_le
    exact ⟨stem', cyc', hpos', by simpa [stem'] using hinit, by simpa [stem', cyc'] using hjoin,
      by simpa [cyc'] using hclosed, htop_le, htop_eq ▸ hval_ge⟩
  · -- `valLimInfAvg`
    let topQ : Q → ℚ := fun q ↦ (A.withInit q).maxMeanCycle
    have htopQ : ∀ q, (topQ q : ℝ) = (A.withInit q).topVal valLimInfAvg :=
      fun q ↦ (topVal_limitAvg_eq_maxMeanCycle (A.withInit q)).1.symm
    refine ⟨topQ, htopQ, nonempty_optCycleFamily_of_lasso A valLimInfAvg topQ fun q ↦ ?_⟩
    obtain ⟨_, _, stem, cyc, hinit, hjoin, hclosed, hpos, hmean⟩ :=
      topVal_limitAvg_eq_maxMeanCycle (A.withInit q)
    let stem' := stem.ofWithInit
    let cyc' := cyc.ofWithInit
    have hpos' : 0 < cyc'.length := by simpa [cyc'] using hpos
    let cyc0 := cyc'.toWithInit cyc'.start
    let ρL := lassoRun (Path.nil (A.withInit cyc'.start) cyc'.start) cyc0
      (by simp) (by simp [cyc0]) (by simp [cyc0, cyc', hclosed]) (by simpa [cyc0] using hpos')
    have hw_eq : ρL.weights = periodicWord cyc'.weights (by
        intro h; have := congrArg List.length h
        rw [Path.weights_length] at this; exact Nat.ne_of_gt hpos' this) :=
      DFunLike.ext _ _ fun k ↦ by
        have h1 := lassoRun_weight_add (Path.nil (A.withInit cyc'.start) cyc'.start) cyc0
          (by simp) (by simp [cyc0]) (by simp [cyc0, cyc', hclosed]) (by simpa [cyc0] using hpos') k
        simp only [hnil_len, Nat.zero_add] at h1
        rw [h1, periodicWord_apply]
        simp only [cyc0, Path.toWithInit_weights, Path.toWithInit_length, Path.weights_length]
    have hval_eq : valLimInfAvg (periodicWord cyc'.weights (by
        intro h; have := congrArg List.length h
        rw [Path.weights_length] at this; exact Nat.ne_of_gt hpos' this)) = (topQ q : ℝ) := by
      rw [← hw_eq, (lassoRun_valLimAvg _ cyc0 _ _ _ _).1]
      simpa [cyc0, cyc'] using hmean
    have htop_le : topQ q ≤ topQ cyc'.start := by
      have h1 := le_trans (le_of_eq hval_eq.symm) (hcyc_le_top valLimInfAvg
        (fun r ↦ (valBoundedOn_six (A.withInit r)).2.2.2.2.1) cyc'
        (by simpa [cyc'] using hclosed) hpos')
      rw [← htopQ] at h1; exact_mod_cast h1
    have htop_ge : topQ cyc'.start ≤ topQ q := by
      have h1 := topQ_finish_le_start A (fun r ↦ (valBoundedOn_six (A.withInit r)).2.2.2.2.1)
        isPrefixIndep_valLimInfAvg topQ htopQ stem'
      simpa [stem', cyc', hinit, hjoin] using h1
    have htop_eq : topQ cyc'.start = topQ q := le_antisymm htop_ge htop_le
    exact ⟨stem', cyc', hpos', by simpa [stem'] using hinit, by simpa [stem', cyc'] using hjoin,
      by simpa [cyc'] using hclosed, htop_le, by rw [htop_eq, hval_eq]⟩
  · -- `valLimSupAvg`
    let topQ : Q → ℚ := fun q ↦ (A.withInit q).maxMeanCycle
    have htopQ : ∀ q, (topQ q : ℝ) = (A.withInit q).topVal valLimSupAvg :=
      fun q ↦ (topVal_limitAvg_eq_maxMeanCycle (A.withInit q)).2.1.symm
    refine ⟨topQ, htopQ, nonempty_optCycleFamily_of_lasso A valLimSupAvg topQ fun q ↦ ?_⟩
    obtain ⟨_, _, stem, cyc, hinit, hjoin, hclosed, hpos, hmean⟩ :=
      topVal_limitAvg_eq_maxMeanCycle (A.withInit q)
    let stem' := stem.ofWithInit
    let cyc' := cyc.ofWithInit
    have hpos' : 0 < cyc'.length := by simpa [cyc'] using hpos
    let cyc0 := cyc'.toWithInit cyc'.start
    let ρL := lassoRun (Path.nil (A.withInit cyc'.start) cyc'.start) cyc0
      (by simp) (by simp [cyc0]) (by simp [cyc0, cyc', hclosed]) (by simpa [cyc0] using hpos')
    have hw_eq : ρL.weights = periodicWord cyc'.weights (by
        intro h; have := congrArg List.length h
        rw [Path.weights_length] at this; exact Nat.ne_of_gt hpos' this) :=
      DFunLike.ext _ _ fun k ↦ by
        have h1 := lassoRun_weight_add (Path.nil (A.withInit cyc'.start) cyc'.start) cyc0
          (by simp) (by simp [cyc0]) (by simp [cyc0, cyc', hclosed]) (by simpa [cyc0] using hpos') k
        simp only [hnil_len, Nat.zero_add] at h1
        rw [h1, periodicWord_apply]
        simp only [cyc0, Path.toWithInit_weights, Path.toWithInit_length, Path.weights_length]
    have hval_eq : valLimSupAvg (periodicWord cyc'.weights (by
        intro h; have := congrArg List.length h
        rw [Path.weights_length] at this; exact Nat.ne_of_gt hpos' this)) = (topQ q : ℝ) := by
      rw [← hw_eq, (lassoRun_valLimAvg _ cyc0 _ _ _ _).2]
      simpa [cyc0, cyc'] using hmean
    have htop_le : topQ q ≤ topQ cyc'.start := by
      have h1 := le_trans (le_of_eq hval_eq.symm) (hcyc_le_top valLimSupAvg
        (fun r ↦ (valBoundedOn_six (A.withInit r)).2.2.2.2.2) cyc'
        (by simpa [cyc'] using hclosed) hpos')
      rw [← htopQ] at h1; exact_mod_cast h1
    have htop_ge : topQ cyc'.start ≤ topQ q := by
      have h1 := topQ_finish_le_start A (fun r ↦ (valBoundedOn_six (A.withInit r)).2.2.2.2.2)
        isPrefixIndep_valLimSupAvg topQ htopQ stem'
      simpa [stem', cyc', hinit, hjoin] using h1
    have htop_eq : topQ cyc'.start = topQ q := le_antisymm htop_ge htop_le
    exact ⟨stem', cyc', hpos', by simpa [stem'] using hinit, by simpa [stem', cyc'] using hjoin,
      by simpa [cyc'] using hclosed, htop_le, by rw [htop_eq, hval_eq]⟩

/-- Every finite-state quantitative automaton `A` admits a finite-state safety-liveness
decomposition `A = min (Safe(A), C)` with `Safe(A)` expressing the safety closure of `A` and `C`
live, for all four prefix-independent value functions (`LimInf`, `LimSup`, `LimInfAvg`,
`LimSupAvg`). -/
theorem exists_safetyLiveness_decomp_prefixIndep_four.{u, v} {Sym : Type u} {Q : Type v}
    [Fintype Sym] [Finite Q] [Nonempty Sym] (A : QuantAutomaton Sym Q) :
    ∀ f ∈ ({valLimInf, valLimSup, valLimInfAvg, valLimSupAvg} : Set (ωSequence ℚ → ℝ)),
      ∃ (QB QC : Type v) (_ : Fintype QB) (_ : Fintype QC)
        (B : QuantAutomaton Sym QB) (C : QuantAutomaton Sym QC)
        (hbC : ValBoundedOn C f C.minWeight C.maxWeight),
        (∀ w, B.val f w = realSafetyClosure (A.val f) w) ∧
        (∀ w, A.val f w = min (B.val f w) (C.val f w)) ∧
        IsLive (C.toProperty f hbC) := by
  classical
  let _ : Fintype Q := Fintype.ofFinite Q
  obtain ⟨⟨top1, htop1, ⟨F1⟩⟩, ⟨top2, htop2, ⟨F2⟩⟩, ⟨top3, htop3, ⟨F3⟩⟩, ⟨top4, htop4, ⟨F4⟩⟩⟩ :=
    exists_optCycleFamily_four A
  intro f hf
  rcases hf with rfl | rfl | rfl | rfl
  · let B := safetyClosureAut A top1
    let C := livenessComponentSub A F1
    have hB : ∀ w, B.val valLimInf w = realSafetyClosure (A.val valLimInf) w := fun w ↦
      (safetyClosureAut_val_eq A (fun q ↦ (valBoundedOn_six (A.withInit q)).2.2.1)
        isPrefixIndep_valLimInf top1 htop1 w).2.1
    have hbC := (valBoundedOn_six C).2.2.1
    obtain ⟨hmin, hlive, _⟩ := livenessComponentSub_sound A
      (fun q ↦ (valBoundedOn_six (A.withInit q)).2.2.1) isPrefixIndep_valLimInf
      valLimInf_const top1 htop1 F1 hbC
    exact ⟨Q, SubLiveState Q F1.cycLen, inferInstance, inferInstance, B, C, hbC, hB,
      fun w ↦ by rw [hB w]; exact hmin w, hlive⟩
  · let B := safetyClosureAut A top2
    let C := livenessComponentSub A F2
    have hB : ∀ w, B.val valLimSup w = realSafetyClosure (A.val valLimSup) w := fun w ↦
      (safetyClosureAut_val_eq A (fun q ↦ (valBoundedOn_six (A.withInit q)).2.2.2.1)
        isPrefixIndep_valLimSup top2 htop2 w).2.2.1
    have hbC := (valBoundedOn_six C).2.2.2.1
    obtain ⟨hmin, hlive, _⟩ := livenessComponentSub_sound A
      (fun q ↦ (valBoundedOn_six (A.withInit q)).2.2.2.1) isPrefixIndep_valLimSup
      valLimSup_const top2 htop2 F2 hbC
    exact ⟨Q, SubLiveState Q F2.cycLen, inferInstance, inferInstance, B, C, hbC, hB,
      fun w ↦ by rw [hB w]; exact hmin w, hlive⟩
  · let B := safetyClosureAut A top3
    let C := livenessComponentSub A F3
    have hB : ∀ w, B.val valLimInfAvg w = realSafetyClosure (A.val valLimInfAvg) w := fun w ↦
      (safetyClosureAut_val_eq A (fun q ↦ (valBoundedOn_six (A.withInit q)).2.2.2.2.1)
        isPrefixIndep_valLimInfAvg top3 htop3 w).2.2.2.1
    have hbC := (valBoundedOn_six C).2.2.2.2.1
    obtain ⟨hmin, hlive, _⟩ := livenessComponentSub_sound A
      (fun q ↦ (valBoundedOn_six (A.withInit q)).2.2.2.2.1) isPrefixIndep_valLimInfAvg
      valLimInfAvg_const top3 htop3 F3 hbC
    exact ⟨Q, SubLiveState Q F3.cycLen, inferInstance, inferInstance, B, C, hbC, hB,
      fun w ↦ by rw [hB w]; exact hmin w, hlive⟩
  · let B := safetyClosureAut A top4
    let C := livenessComponentSub A F4
    have hB : ∀ w, B.val valLimSupAvg w = realSafetyClosure (A.val valLimSupAvg) w := fun w ↦
      (safetyClosureAut_val_eq A (fun q ↦ (valBoundedOn_six (A.withInit q)).2.2.2.2.2)
        isPrefixIndep_valLimSupAvg top4 htop4 w).2.2.2.2
    have hbC := (valBoundedOn_six C).2.2.2.2.2
    obtain ⟨hmin, hlive, _⟩ := livenessComponentSub_sound A
      (fun q ↦ (valBoundedOn_six (A.withInit q)).2.2.2.2.2) isPrefixIndep_valLimSupAvg
      valLimSupAvg_const top4 htop4 F4 hbC
    exact ⟨Q, SubLiveState Q F4.cycLen, inferInstance, inferInstance, B, C, hbC, hB,
      fun w ↦ by rw [hB w]; exact hmin w, hlive⟩

end PrefixIndepDecomposition

end Papers.arxiv_2501_16088
