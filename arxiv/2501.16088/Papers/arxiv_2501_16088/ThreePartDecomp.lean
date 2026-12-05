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

public import Papers.arxiv_2501_16088.Decomposition

import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Unguarded 3-Part Liveness Component (`main.tex:452`): Deterministic Soundness & Counterexample

This module formalizes the unguarded 3-part liveness component `livenessComponent3Part` described
in `main.tex:452`:
* For every deterministic prefix-independent quantitative automaton (`A.IsDeterministic`),
  `livenessComponent3Part` agrees pointwise with `livenessComponentSub`, yielding a sound
  safety-liveness decomposition (`livenessComponent3Part_det_sound`).
* For general nondeterministic automata, a 3-state counterexample `cexAutomaton` demonstrates that
  unguarded entry into the middle component breaks `A(w) = min(SafetyCl(A)(w), C(w))` across all
  four prefix-independent value functions (`valLimInf`, `valLimSup`, `valLimInfAvg`,
  `valLimSupAvg`), proven unconditionally in `cexAutomaton_fails_3part_all_four`.
-/

public section

namespace Papers.arxiv_2501_16088

open Cslib Cslib.ωSequence Filter

variable {Sym Q : Type*}

section ThreePart

/-- State space for the unguarded 3-part liveness component of `main.tex:452`. -/
abbrev ThreePartState (Q : Type*) (L : Q → ℕ) :=
  Q ⊕ ((q : Q) × Fin (L q)) ⊕ Unit

/-- Unguarded 3-part liveness component (`main.tex:452`): upper copy of `A`, middle `topA`-weighted
copy of an optimal cycle at each state `q`, lower `minWeight` sink. -/
noncomputable def livenessComponent3Part [Fintype Sym] [Fintype Q] [Nonempty Sym] [DecidableEq Sym]
    (A : QuantAutomaton Sym Q) {f : ωSequence ℚ → ℝ} {topQ : Q → ℚ}
    (F : OptCycleFamily A f topQ) : QuantAutomaton Sym (ThreePartState Q F.cycLen) where
  init := Sum.inl A.init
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
    | Sum.inl q =>
      let base : Finset (ℚ × ThreePartState Q F.cycLen) :=
        (A.trans q a).image fun p ↦ (p.1, Sum.inl p.2)
      if hq : F.hasOpt q then
        let c := F.cyc q hq
        have h0 : 0 < c.word.length := by rw [c.word_length]; exact F.cyc_pos q hq
        if a = c.word[0]'h0 then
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
    | Sum.inl q =>
      obtain ⟨⟨x, q'⟩, hx⟩ := A.total q a
      have hmem : (x, (Sum.inl q' : ThreePartState Q F.cycLen)) ∈
          (A.trans q a).image fun p ↦ (p.1, (Sum.inl p.2 : ThreePartState Q F.cycLen)) :=
        Finset.mem_image.2 ⟨(x, q'), hx, rfl⟩
      by_cases hq : F.hasOpt q
      · simp only [hq, ↓reduceDIte]
        split_ifs
        · exact ⟨_, Finset.mem_insert_of_mem hmem⟩
        · exact ⟨_, hmem⟩
      · simp only [hq, ↓reduceDIte]; exact ⟨_, hmem⟩

/-- Initial state of `livenessComponent3Part A F`. -/
@[simp]
theorem livenessComponent3Part_init [Fintype Sym] [Fintype Q] [Nonempty Sym] [DecidableEq Sym]
    (A : QuantAutomaton Sym Q) {f : ωSequence ℚ → ℝ} {topQ : Q → ℚ}
    (F : OptCycleFamily A f topQ) :
    (livenessComponent3Part A F).init = Sum.inl A.init := by
  unfold livenessComponent3Part; rfl

/-- Transitions out of the lower sink of `livenessComponent3Part`. -/
theorem mem_livenessComponent3Part_trans_lower [Fintype Sym] [Fintype Q] [Nonempty Sym]
    [DecidableEq Sym] (A : QuantAutomaton Sym Q) {f : ωSequence ℚ → ℝ} {topQ : Q → ℚ}
    (F : OptCycleFamily A f topQ) (a : Sym) (x : ℚ) (st' : ThreePartState Q F.cycLen) :
    (x, st') ∈ (livenessComponent3Part A F).trans (Sum.inr (Sum.inr ())) a ↔
      x = A.minWeight ∧ st' = Sum.inr (Sum.inr ()) := by
  unfold livenessComponent3Part
  simp only [Finset.mem_singleton, Prod.mk.injEq]

/-- Transitions out of a middle-component state of `livenessComponent3Part`. -/
theorem mem_livenessComponent3Part_trans_mid [Fintype Sym] [Fintype Q] [Nonempty Sym]
    [DecidableEq Sym] (A : QuantAutomaton Sym Q) {f : ωSequence ℚ → ℝ} {topQ : Q → ℚ}
    (F : OptCycleFamily A f topQ) (q : Q) (idx : Fin (F.cycLen q)) (a : Sym) (x : ℚ)
    (st' : ThreePartState Q F.cycLen) :
    (x, st') ∈ (livenessComponent3Part A F).trans (Sum.inr (Sum.inl ⟨q, idx⟩)) a ↔
      (∃ hq : F.hasOpt q,
        a = (F.cyc q hq).word[idx.1]'(by
            rw [(F.cyc q hq).word_length, ← F.cycLen_of_hasOpt hq]; exact idx.2) ∧
        x = topQ A.init ∧
        st' = Sum.inr (Sum.inl ⟨q, ⟨(idx.1 + 1) % F.cycLen q, Nat.mod_lt _ (F.cycLen_pos q)⟩⟩)) ∨
      ((∀ hq : F.hasOpt q, a ≠ (F.cyc q hq).word[idx.1]'(by
            rw [(F.cyc q hq).word_length, ← F.cycLen_of_hasOpt hq]; exact idx.2)) ∧
        x = A.minWeight ∧ st' = Sum.inr (Sum.inr ())) := by
  classical
  unfold livenessComponent3Part; dsimp only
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

/-- Transitions out of an upper-component state `Sum.inl q` of `livenessComponent3Part`. -/
theorem mem_livenessComponent3Part_trans_upper [Fintype Sym] [Fintype Q] [Nonempty Sym]
    [DecidableEq Sym] (A : QuantAutomaton Sym Q) {f : ωSequence ℚ → ℝ} {topQ : Q → ℚ}
    (F : OptCycleFamily A f topQ) (q : Q) (a : Sym) (x : ℚ) (st' : ThreePartState Q F.cycLen) :
    (x, st') ∈ (livenessComponent3Part A F).trans (Sum.inl q) a ↔
      (∃ q' : Q, (x, q') ∈ A.trans q a ∧ st' = Sum.inl q') ∨
      (∃ hq : F.hasOpt q,
        a = (F.cyc q hq).word[0]'(by rw [(F.cyc q hq).word_length]; exact F.cyc_pos q hq) ∧
        x = topQ A.init ∧
        st' = Sum.inr (Sum.inl ⟨q, ⟨1 % F.cycLen q, Nat.mod_lt _ (F.cycLen_pos q)⟩⟩)) := by
  classical
  unfold livenessComponent3Part; dsimp only
  have hbase : ∀ p : ℚ × ThreePartState Q F.cycLen,
      p ∈ (A.trans q a).image (fun r ↦ (r.1, (Sum.inl r.2 : ThreePartState Q F.cycLen))) ↔
        ∃ q' : Q, (p.1, q') ∈ A.trans q a ∧ p.2 = Sum.inl q' := fun p ↦ by
    rw [Finset.mem_image]
    constructor
    · rintro ⟨⟨x', q'⟩, hx', heq⟩
      cases heq; exact ⟨q', hx', rfl⟩
    · rintro ⟨q', hx', h2⟩
      exact ⟨(p.1, q'), hx', Prod.ext rfl h2.symm⟩
  split_ifs with hq ha
  · rw [Finset.mem_insert, Prod.mk.injEq, hbase]
    constructor
    · rintro (⟨h1, h2⟩ | h)
      · right; exact ⟨hq, ha, h1, h2⟩
      · left; exact h
    · rintro (h | ⟨_, _, h1, h2⟩)
      · right; exact h
      · left; exact ⟨h1, h2⟩
  · rw [hbase]
    constructor
    · intro h; left; exact h
    · rintro (h | ⟨_, heq, _⟩)
      · exact h
      · exact absurd heq ha
  · rw [hbase]
    constructor
    · intro h; left; exact h
    · rintro (h | ⟨hq', _⟩)
      · exact h
      · exact absurd hq' hq

/-- On deterministic automata, `reachStates A u` is always a singleton, so the subset guard is
automatically satisfied and `livenessComponent3Part` has the exact same values as
`livenessComponentSub` (`main.tex:452`). -/
theorem livenessComponent3Part_det_sound [Fintype Sym] [Fintype Q] [Nonempty Sym] [DecidableEq Q]
    [DecidableEq Sym] (A : QuantAutomaton Sym Q) (hdet : A.IsDeterministic) {f : ωSequence ℚ → ℝ}
    (hb : ∀ q, ValBoundedOn (A.withInit q) f (A.withInit q).minWeight (A.withInit q).maxWeight)
    (hpi : IsPrefixIndep f) (hconst : ∀ c : ℚ, f (ωSequence.const c) = (c : ℝ))
    (topQ : Q → ℚ) (htopQ : ∀ q, (topQ q : ℝ) = (A.withInit q).topVal f)
    (F : OptCycleFamily A f topQ)
    (hb3 : ValBoundedOn (livenessComponent3Part A F) f
      (livenessComponent3Part A F).minWeight (livenessComponent3Part A F).maxWeight)
    (hbS : ValBoundedOn (livenessComponentSub A F) f
      (livenessComponentSub A F).minWeight (livenessComponentSub A F).maxWeight) :
    (∀ w, (livenessComponent3Part A F).val f w = (livenessComponentSub A F).val f w) ∧
    (∀ w, A.val f w =
      min (realSafetyClosure (A.val f) w) ((livenessComponent3Part A F).val f w)) ∧
    IsLive ((livenessComponent3Part A F).toProperty f hb3) := by
  classical
  have hval_eq : ∀ w, (livenessComponent3Part A F).val f w =
      (livenessComponentSub A F).val f w := by
    intro w
    apply le_antisymm
    · refine (livenessComponent3Part A F).val_le_of_forall_run fun ρ ↦ ?_
      have hreach_eq : ∀ n q, ρ.states n = Sum.inl q → reachStates A (w.take n) = {q} := by
        intro n
        induction n with
        | zero =>
          intro q hq
          have h0 : q = A.init := Sum.inl.inj (hq.symm.trans (ρ.init_eq.trans
            (livenessComponent3Part_init A F)))
          subst h0; simp
        | succ t ih =>
          intro q hq
          have hprev : ∃ qt, ρ.states t = Sum.inl qt := by
            cases ht : ρ.states t with
            | inl qt => exact ⟨qt, rfl⟩
            | inr r =>
              exfalso
              have htr := ρ.step t
              rw [ht, hq] at htr
              cases r with
              | inr u =>
                cases u
                rw [mem_livenessComponent3Part_trans_lower] at htr
                cases htr.2
              | inl p =>
                rcases p with ⟨qp, idxp⟩
                rw [mem_livenessComponent3Part_trans_mid] at htr
                rcases htr with ⟨_, _, _, hno⟩ | ⟨_, _, hno⟩ <;> cases hno
          rcases hprev with ⟨qt, hqt⟩
          have hrt := ih qt hqt
          have htr := ρ.step t
          rw [hqt, hq, mem_livenessComponent3Part_trans_upper] at htr
          rcases htr with ⟨q', hx, hq'eq⟩ | ⟨_, _, _, hno⟩
          · have hq' : q' = q := (Sum.inl.inj hq'eq).symm
            rw [take_succ_eq_append, reachStates_concat, hrt]
            obtain ⟨p0, hp0⟩ := Finset.card_eq_one.1
              ((QuantAutomaton.isDeterministic_iff A).1 hdet qt (w t))
            have hp0_eq : (ρ.weights t, q) = p0 := Finset.mem_singleton.1 (hp0 ▸ hq' ▸ hx)
            ext r
            rw [mem_stepSet_iff, Finset.mem_singleton]
            constructor
            · rintro ⟨q0, hq0, x0, htr0⟩
              rw [Finset.mem_singleton.1 hq0, hp0, Finset.mem_singleton] at htr0
              exact congrArg Prod.snd (htr0.trans hp0_eq.symm)
            · rintro rfl
              exact ⟨qt, Finset.mem_singleton_self qt, ρ.weights t, hq' ▸ hx⟩
          · cases hno
      let liftSt : ℕ → SubLiveState Q F.cycLen := fun n ↦
        match ρ.states n with
        | Sum.inl q => Sum.inl (reachStates A (w.take n), q)
        | Sum.inr r => Sum.inr r
      let ρS : Run (livenessComponentSub A F) w :=
        ⟨⟨liftSt⟩, ρ.weights, by simp [liftSt, ρ.init_eq],
          fun i ↦ by
            have htr := ρ.step i
            cases hi : ρ.states i with
            | inr r =>
              cases r with
              | inr u =>
                cases u
                rw [hi, mem_livenessComponent3Part_trans_lower] at htr
                change (ρ.weights i, liftSt (i + 1)) ∈
                  (livenessComponentSub A F).trans (liftSt i) (w i)
                simp only [liftSt, hi, htr.2, mem_livenessComponentSub_trans_lower]
                exact ⟨htr.1, trivial⟩
              | inl p =>
                rcases p with ⟨qp, idxp⟩
                rw [hi, mem_livenessComponent3Part_trans_mid] at htr
                change (ρ.weights i, liftSt (i + 1)) ∈
                  (livenessComponentSub A F).trans (liftSt i) (w i)
                rcases htr with ⟨hq, ha, hx, hst'⟩ | ⟨hno, hx, hst'⟩
                · simp only [liftSt, hi, hst', mem_livenessComponentSub_trans_mid]
                  left; exact ⟨hq, ha, hx, trivial⟩
                · simp only [liftSt, hi, hst', mem_livenessComponentSub_trans_mid]
                  right; exact ⟨hno, hx, trivial⟩
            | inl q =>
              have hS_eq : reachStates A (w.take i) = {q} := hreach_eq i q hi
              have hmax_q : maxTopOf topQ (topQ A.init) (reachStates A (w.take i)) = topQ q := by
                rw [hS_eq, maxTopOf_singleton]
              rw [hi, mem_livenessComponent3Part_trans_upper] at htr
              change (ρ.weights i, liftSt (i + 1)) ∈
                (livenessComponentSub A F).trans (liftSt i) (w i)
              rcases htr with ⟨q', hx, hst'⟩ | ⟨hq, ha, hx, hst'⟩
              · simp only [liftSt, hi, hst', mem_livenessComponentSub_trans_upper]
                left
                refine ⟨q', hx, ?_⟩
                rw [take_succ_eq_append, reachStates_concat]
              · simp only [liftSt, hi, hst', mem_livenessComponentSub_trans_upper]
                right
                exact ⟨hq, hmax_q.symm, ha, hx, trivial⟩⟩
      exact (livenessComponentSub A F).le_val_of_run hbS ρS
    · refine (livenessComponentSub A F).val_le_of_forall_run fun ρ ↦ ?_
      let projSt : SubLiveState Q F.cycLen → ThreePartState Q F.cycLen
        | Sum.inl (_, q) => Sum.inl q
        | Sum.inr r => Sum.inr r
      let ρ3 : Run (livenessComponent3Part A F) w :=
        ⟨⟨fun n ↦ projSt (ρ.states n)⟩, ρ.weights, by simp [projSt, ρ.init_eq],
          fun i ↦ by
            have htr := ρ.step i
            cases hi : ρ.states i with
            | inr r =>
              cases r with
              | inr u =>
                cases u
                rw [hi, mem_livenessComponentSub_trans_lower] at htr
                change (ρ.weights i, projSt (ρ.states (i + 1))) ∈
                  (livenessComponent3Part A F).trans (projSt (ρ.states i)) (w i)
                simp only [projSt, hi, htr.2, mem_livenessComponent3Part_trans_lower]
                exact ⟨htr.1, trivial⟩
              | inl p =>
                rcases p with ⟨qp, idxp⟩
                rw [hi, mem_livenessComponentSub_trans_mid] at htr
                change (ρ.weights i, projSt (ρ.states (i + 1))) ∈
                  (livenessComponent3Part A F).trans (projSt (ρ.states i)) (w i)
                rcases htr with ⟨hq, ha, hx, hst'⟩ | ⟨hno, hx, hst'⟩
                · simp only [projSt, hi, hst', mem_livenessComponent3Part_trans_mid]
                  left; exact ⟨hq, ha, hx, trivial⟩
                · simp only [projSt, hi, hst', mem_livenessComponent3Part_trans_mid]
                  right; exact ⟨hno, hx, trivial⟩
            | inl p =>
              rcases p with ⟨S, q⟩
              rw [hi, mem_livenessComponentSub_trans_upper] at htr
              change (ρ.weights i, projSt (ρ.states (i + 1))) ∈
                (livenessComponent3Part A F).trans (projSt (ρ.states i)) (w i)
              rcases htr with ⟨q', hx, hst'⟩ | ⟨hq, _, ha, hx, hst'⟩
              · simp only [projSt, hi, hst', mem_livenessComponent3Part_trans_upper]
                left; exact ⟨q', hx, rfl⟩
              · simp only [projSt, hi, hst', mem_livenessComponent3Part_trans_upper]
                right; exact ⟨hq, ha, hx, trivial⟩⟩
      exact (livenessComponent3Part A F).le_val_of_run hb3 ρ3
  obtain ⟨hdecS, _, hscTopS⟩ := livenessComponentSub_sound A hb hpi hconst topQ htopQ F hbS
  have htop_eq : (livenessComponent3Part A F).topVal f = (livenessComponentSub A F).topVal f := by
    rw [QuantAutomaton.topVal_eq_sSup, QuantAutomaton.topVal_eq_sSup]
    congr 1; ext y; simp [hval_eq]
  have hsc_eq : ∀ w, realSafetyClosure ((livenessComponent3Part A F).val f) w =
      realSafetyClosure ((livenessComponentSub A F).val f) w := fun w ↦ by
    simp only [realSafetyClosure_eq_iInf_iSup, hval_eq]
  refine ⟨hval_eq, fun w ↦ by rw [hval_eq, hdecS], ?_⟩
  refine isLive_of_safetyClosure_eq_top fun w ↦ Subtype.ext ?_
  rw [coe_safetyClosure_toProperty]
  change (realSafetyClosure ((livenessComponent3Part A F).val f) w : EReal) =
    ((livenessComponent3Part A F).topVal f : EReal)
  rw [hsc_eq, htop_eq, hscTopS w]

/-! ### Nondeterministic Counterexample to the Unguarded 3-Part Construction (`main.tex:452`) -/

/-- Three-state nondeterministic quantitative automaton over `Bool` (`false` = `a`, `true` = `b`):
* `0 --a:0--> 1`, `0 --a:0--> 2`, `0 --b:0--> 2`
* `1 --a:0--> 1`, `1 --b:10--> 1`
* `2 --a:5--> 2`, `2 --b:0--> 2` -/
def cexAutomaton : QuantAutomaton Bool (Fin 3) where
  init := 0
  trans q a :=
    match q.1, a with
    | 0, false => {(0, 1), (0, 2)}
    | 0, true => {(0, 2)}
    | 1, false => {(0, 1)}
    | 1, true => {(10, 1)}
    | _, false => {(5, 2)}
    | _, true => {(0, 2)}
  total q a := by
    fin_cases q <;> cases a <;> simp

/-- Exact per-state top values of `cexAutomaton`: `topVal(0) = 10`, `topVal(1) = 10`,
`topVal(2) = 5` for any bounded prefix-independent value function agreeing with constants. -/
theorem cexAutomaton_topVals {f : ωSequence ℚ → ℝ}
    (hb : ∀ q : Fin 3, ValBoundedOn (cexAutomaton.withInit q) f
      (cexAutomaton.withInit q).minWeight (cexAutomaton.withInit q).maxWeight)
    (hpi : IsPrefixIndep f) (hconst : ∀ c : ℚ, f (ωSequence.const c) = (c : ℝ))
    (hmono_ub : ∀ (x : ωSequence ℚ) (m M : ℝ), (∀ n, m ≤ (x n : ℝ)) →
      (∀ n, (x n : ℝ) ≤ M) → f x ≤ M) :
    (cexAutomaton.withInit 0).topVal f = 10 ∧
    (cexAutomaton.withInit 1).topVal f = 10 ∧
    (cexAutomaton.withInit 2).topVal f = 5 := by
  have hwt_bd : ∀ (q : Fin 3) (w : ωSequence Bool) (ρ : Run (cexAutomaton.withInit q) w) (i : ℕ),
      (0 : ℝ) ≤ (ρ.weights i : ℝ) ∧ (ρ.weights i : ℝ) ≤ 10 := fun q w ρ i ↦ by
    have htr := ρ.step i
    rw [cexAutomaton.withInit_trans] at htr
    generalize hq : ρ.states i = st at htr
    generalize ha : w i = a at htr
    fin_cases st <;> cases a <;>
      simp only [cexAutomaton, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at htr
    · rcases htr with ⟨h1, _⟩ | ⟨h1, _⟩ <;> rw [h1] <;> norm_num
    · rw [htr.1]; norm_num
    · rw [htr.1]; norm_num
    · rw [htr.1]; norm_num
    · rw [htr.1]; norm_num
    · rw [htr.1]; norm_num
  have hstay2 : ∀ (w : ωSequence Bool) (ρ : Run (cexAutomaton.withInit 2) w) (i : ℕ),
      ρ.states i = 2 ∧ (ρ.weights i : ℝ) ≤ 5 := by
    intro w ρ i
    have hst : ∀ n, ρ.states n = 2 := fun n ↦ by
      induction n with
      | zero => simpa [QuantAutomaton.withInit_init] using ρ.init_eq
      | succ k ih =>
        have htr := ρ.step k
        rw [cexAutomaton.withInit_trans, ih] at htr
        generalize ha : w k = a at htr
        cases a <;> simp only [cexAutomaton, Finset.mem_singleton, Prod.mk.injEq] at htr <;>
          exact htr.2
    refine ⟨hst i, ?_⟩
    have htr := ρ.step i
    rw [cexAutomaton.withInit_trans, hst i] at htr
    generalize ha : w i = a at htr
    cases a <;> simp only [cexAutomaton, Finset.mem_singleton, Prod.mk.injEq] at htr <;>
      rw [htr.1] <;> norm_num
  have htop1 : (cexAutomaton.withInit 1).topVal f = 10 := by
    apply le_antisymm
    · rw [QuantAutomaton.topVal_eq_sSup]
      refine csSup_le ⟨_, ωSequence.const true, rfl⟩ ?_
      rintro _ ⟨w, rfl⟩
      refine (cexAutomaton.withInit 1).val_le_of_forall_run fun ρ ↦
        hmono_ub ρ.weights 0 10 (fun i ↦ (hwt_bd 1 w ρ i).1) (fun i ↦ (hwt_bd 1 w ρ i).2)
    · let ρ1 : Run (cexAutomaton.withInit 1) (ωSequence.const true) :=
        ⟨ωSequence.const 1, ωSequence.const 10, (cexAutomaton.withInit_init 1).symm, fun _ ↦ by
          rw [cexAutomaton.withInit_trans]; simp [cexAutomaton]⟩
      have h1 : f ρ1.weights = 10 := by simpa [ρ1] using hconst 10
      rw [← h1]
      exact le_trans ((cexAutomaton.withInit 1).le_val_of_run (hb 1) ρ1)
        ((cexAutomaton.withInit 1).botVal_le_val_le_topVal (hb 1) _).2
  have htop2 : (cexAutomaton.withInit 2).topVal f = 5 := by
    apply le_antisymm
    · rw [QuantAutomaton.topVal_eq_sSup]
      refine csSup_le ⟨_, ωSequence.const false, rfl⟩ ?_
      rintro _ ⟨w, rfl⟩
      refine (cexAutomaton.withInit 2).val_le_of_forall_run fun ρ ↦
        hmono_ub ρ.weights 0 5 (fun i ↦ (hwt_bd 2 w ρ i).1) (fun i ↦ (hstay2 w ρ i).2)
    · let ρ2 : Run (cexAutomaton.withInit 2) (ωSequence.const false) :=
        ⟨ωSequence.const 2, ωSequence.const 5, (cexAutomaton.withInit_init 2).symm, fun _ ↦ by
          rw [cexAutomaton.withInit_trans]; simp [cexAutomaton]⟩
      have h2 : f ρ2.weights = 5 := by simpa [ρ2] using hconst 5
      rw [← h2]
      exact le_trans ((cexAutomaton.withInit 2).le_val_of_run (hb 2) ρ2)
        ((cexAutomaton.withInit 2).botVal_le_val_le_topVal (hb 2) _).2
  have htop0 : (cexAutomaton.withInit 0).topVal f = 10 := by
    apply le_antisymm
    · rw [QuantAutomaton.topVal_eq_sSup]
      refine csSup_le ⟨_, ωSequence.const true, rfl⟩ ?_
      rintro _ ⟨w, rfl⟩
      refine (cexAutomaton.withInit 0).val_le_of_forall_run fun ρ ↦
        hmono_ub ρ.weights 0 10 (fun i ↦ (hwt_bd 0 w ρ i).1) (fun i ↦ (hwt_bd 0 w ρ i).2)
    · let w0 : ωSequence Bool := false ::ω ωSequence.const true
      let ρ0 : Run (cexAutomaton.withInit 0) w0 :=
        ⟨0 ::ω ωSequence.const 1, 0 ::ω ωSequence.const 10, (cexAutomaton.withInit_init 0).symm,
          fun i ↦ by
            cases i with
            | zero => rw [cexAutomaton.withInit_trans]; simp [cexAutomaton, w0]
            | succ k => rw [cexAutomaton.withInit_trans]; simp [cexAutomaton, w0]⟩
      have hdrop : ρ0.weights.drop 1 = ωSequence.const 10 := DFunLike.ext _ _ fun _ ↦ rfl
      have h0 : f ρ0.weights = 10 := by
        rw [← hpi.drop_eq ρ0.weights _ _ (fun i ↦ (ρ0.weight_bounds i).1)
          (fun i ↦ (ρ0.weight_bounds i).2) 1, hdrop]
        simpa using hconst 10
      rw [← h0]
      exact le_trans ((cexAutomaton.withInit 0).le_val_of_run (hb 0) ρ0)
        ((cexAutomaton.withInit 0).botVal_le_val_le_topVal (hb 0) w0).2
  exact ⟨htop0, htop1, htop2⟩

/-- Explicit disproof of the unguarded 3-part construction (`main.tex:452`) on the nondeterministic
automaton `cexAutomaton`. -/
theorem livenessComponent3Part_fails_nondet {f : ωSequence ℚ → ℝ}
    (hb : ∀ q : Fin 3, ValBoundedOn (cexAutomaton.withInit q) f
      (cexAutomaton.withInit q).minWeight (cexAutomaton.withInit q).maxWeight)
    (hpi : IsPrefixIndep f) (hconst : ∀ c : ℚ, f (ωSequence.const c) = (c : ℝ))
    (hmono_ub : ∀ (x : ωSequence ℚ) (m M : ℝ), (∀ n, m ≤ (x n : ℝ)) →
      (∀ n, (x n : ℝ) ≤ M) → f x ≤ M)
    (topQ : Fin 3 → ℚ) (htopQ : ∀ q, (topQ q : ℝ) = (cexAutomaton.withInit q).topVal f)
    (F : OptCycleFamily cexAutomaton f topQ)
    (h2opt : F.hasOpt 2)
    (h2cyc : (F.cyc 2 h2opt).length = 1 ∧
      (F.cyc 2 h2opt).word[0]'(by rw [(F.cyc 2 h2opt).word_length]; exact F.cyc_pos 2 h2opt) =
        false)
    (hb3 : ValBoundedOn (livenessComponent3Part cexAutomaton F) f
      (livenessComponent3Part cexAutomaton F).minWeight
      (livenessComponent3Part cexAutomaton F).maxWeight) :
    cexAutomaton.val f (ωSequence.const false) = 5 ∧
    realSafetyClosure (cexAutomaton.val f) (ωSequence.const false) = 10 ∧
    (livenessComponent3Part cexAutomaton F).val f (ωSequence.const false) = 10 ∧
    cexAutomaton.val f (ωSequence.const false) ≠
      min (realSafetyClosure (cexAutomaton.val f) (ωSequence.const false))
        ((livenessComponent3Part cexAutomaton F).val f (ωSequence.const false)) := by
  obtain ⟨ht0, _, _⟩ := cexAutomaton_topVals hb hpi hconst hmono_ub
  have htopQ0 : topQ 0 = 10 := by have := htopQ 0; rw [ht0] at this; exact_mod_cast this
  have hbA : ValBoundedOn cexAutomaton f cexAutomaton.minWeight cexAutomaton.maxWeight := by
    have hb0 := hb 0
    have hself : cexAutomaton.withInit 0 = cexAutomaton := cexAutomaton.withInit_self
    rwa [hself] at hb0
  have hA5 : cexAutomaton.val f (ωSequence.const false) = 5 := by
    apply le_antisymm
    · refine cexAutomaton.val_le_of_forall_run fun ρ ↦ ?_
      have htr0 := ρ.step 0
      rw [ρ.init_eq] at htr0
      change (ρ.weights 0, ρ.states 1) ∈ cexAutomaton.trans 0 false at htr0
      have htr0' : (ρ.weights 0 = 0 ∧ ρ.states 1 = 1) ∨ (ρ.weights 0 = 0 ∧ ρ.states 1 = 2) := by
        simpa [cexAutomaton] using htr0
      rcases htr0' with ⟨_, hq1⟩ | ⟨_, hq2⟩
      · have hall1 : ∀ k ≥ 1, ρ.states k = 1 ∧ ρ.weights k = 0 := by
          intro k hk
          induction k with
          | zero => omega
          | succ t ih =>
            rcases Nat.eq_or_lt_of_le hk with heq | hlt
            · have ht0 : t = 0 := by omega
              subst ht0
              have htr := ρ.step 1; rw [hq1] at htr
              have h1 : ρ.weights 1 = 0 ∧ ρ.states 2 = 1 := by
                simpa [cexAutomaton] using htr
              exact ⟨hq1, h1.1⟩
            · have ht := (ih (Nat.lt_succ_iff.1 hlt)).1
              have htr := ρ.step t; rw [ht] at htr
              have h1 : ρ.weights t = 0 ∧ ρ.states (t + 1) = 1 := by
                simpa [cexAutomaton] using htr
              have htr1 := ρ.step (t + 1); rw [h1.2] at htr1
              have h2 : ρ.weights (t + 1) = 0 ∧ ρ.states (t + 2) = 1 := by
                simpa [cexAutomaton] using htr1
              exact ⟨h1.2, h2.1⟩
        have hdrop : ρ.weights.drop 1 = ωSequence.const 0 :=
          DFunLike.ext _ _ fun k ↦ (hall1 (k + 1) (Nat.succ_le_succ (Nat.zero_le k))).2
        have hval0 : f ρ.weights = 0 := by
          rw [← hpi.drop_eq ρ.weights _ _ (fun i ↦ (ρ.weight_bounds i).1)
            (fun i ↦ (ρ.weight_bounds i).2) 1, hdrop]
          simpa using hconst 0
        linarith
      · have hall2 : ∀ k ≥ 1, ρ.states k = 2 ∧ ρ.weights k = 5 := by
          intro k hk
          induction k with
          | zero => omega
          | succ t ih =>
            rcases Nat.eq_or_lt_of_le hk with heq | hlt
            · have ht0 : t = 0 := by omega
              subst ht0
              have htr := ρ.step 1; rw [hq2] at htr
              have h1 : ρ.weights 1 = 5 ∧ ρ.states 2 = 2 := by
                simpa [cexAutomaton] using htr
              exact ⟨hq2, h1.1⟩
            · have ht := (ih (Nat.lt_succ_iff.1 hlt)).1
              have htr := ρ.step t; rw [ht] at htr
              have h1 : ρ.weights t = 5 ∧ ρ.states (t + 1) = 2 := by
                simpa [cexAutomaton] using htr
              have htr1 := ρ.step (t + 1); rw [h1.2] at htr1
              have h2 : ρ.weights (t + 1) = 5 ∧ ρ.states (t + 2) = 2 := by
                simpa [cexAutomaton] using htr1
              exact ⟨h1.2, h2.1⟩
        have hdrop : ρ.weights.drop 1 = ωSequence.const 5 :=
          DFunLike.ext _ _ fun k ↦ (hall2 (k + 1) (Nat.succ_le_succ (Nat.zero_le k))).2
        have hval5 : f ρ.weights = 5 := by
          rw [← hpi.drop_eq ρ.weights _ _ (fun i ↦ (ρ.weight_bounds i).1)
            (fun i ↦ (ρ.weight_bounds i).2) 1, hdrop]
          simpa using hconst 5
        linarith
    · let ρ2 : Run cexAutomaton (ωSequence.const false) :=
        ⟨0 ::ω ωSequence.const 2, 0 ::ω ωSequence.const 5, rfl, fun i ↦ by
          cases i with
          | zero => simp [cexAutomaton]
          | succ k => simp [cexAutomaton]⟩
      have hdrop : ρ2.weights.drop 1 = ωSequence.const 5 := DFunLike.ext _ _ fun _ ↦ rfl
      have hval5 : f ρ2.weights = 5 := by
        rw [← hpi.drop_eq ρ2.weights _ _ (fun i ↦ (ρ2.weight_bounds i).1)
          (fun i ↦ (ρ2.weight_bounds i).2) 1, hdrop]
        simpa using hconst 5
      rw [← hval5]
      exact cexAutomaton.le_val_of_run hbA ρ2
  have hSC10 : realSafetyClosure (cexAutomaton.val f) (ωSequence.const false) = 10 := by
    apply le_antisymm
    · have h := (safetyClosure (cexAutomaton.toProperty f hbA) (ωSequence.const false)).2
      rw [coe_safetyClosure_toProperty] at h
      have hle := EReal.coe_le_coe_iff.1 h
      have htop : cexAutomaton.topVal f = 10 := by rwa [← cexAutomaton.withInit_self]
      linarith
    · rw [realSafetyClosure_eq_iInf_iSup]
      refine le_ciInf fun n ↦ ?_
      have hbdd : BddAbove (Set.range fun w' : ωSequence Bool ↦
          cexAutomaton.val f ((ωSequence.const false).take n ++ω w')) :=
        ⟨(cexAutomaton.maxWeight : ℝ),
          Set.forall_mem_range.2 fun w' ↦ (cexAutomaton.val_mem_Icc hbA _).2⟩
      let w' : ωSequence Bool :=
        if n = 0 then false ::ω ωSequence.const true else ωSequence.const true
      let wtot := (ωSequence.const false).take n ++ω w'
      let N := max 1 n
      let ρ1 : Run cexAutomaton wtot :=
        ⟨0 ::ω ωSequence.const 1, ⟨fun i ↦ if i < N then 0 else 10⟩, rfl, fun i ↦ by
          by_cases hi : i < N
          · have hw_i : wtot i = false := by
              by_cases hn0 : n = 0
              · subst hn0
                have hi0 : i = 0 := by omega
                subst hi0; simp [wtot, w']
              · have hlen : i < ((ωSequence.const false).take n).length := by
                  rw [length_take_eq]; omega
                rw [appendωSequence_get_lt _ _ hlen, getElem_take_eq]; rfl
            change (if i < N then 0 else 10, (0 ::ω ωSequence.const 1) (i + 1)) ∈
              cexAutomaton.trans ((0 ::ω ωSequence.const 1) i) (wtot i)
            simp only [hi, ↓reduceIte, hw_i]
            cases i with
            | zero => simp [cexAutomaton]
            | succ k => simp [cexAutomaton]
          · push Not at hi
            have hnot : ¬ i < N := not_lt.2 hi
            have hw_i : wtot i = true := by
              have hlen : ((ωSequence.const false).take n).length ≤ i := by
                rw [length_take_eq]; omega
              rw [appendωSequence_get_ge _ _ hlen, length_take_eq]
              by_cases hn0 : n = 0
              · subst hn0
                cases i with
                | zero => omega
                | succ k => simp [w']
              · simp [w', hn0]
            change (if i < N then 0 else 10, (0 ::ω ωSequence.const 1) (i + 1)) ∈
              cexAutomaton.trans ((0 ::ω ωSequence.const 1) i) (wtot i)
            simp only [hnot, ↓reduceIte, hw_i]
            cases i with
            | zero => omega
            | succ k => simp [cexAutomaton]⟩
      have hdrop : ρ1.weights.drop N = ωSequence.const 10 :=
        DFunLike.ext _ _ fun k ↦ by
          change (if k + N < N then 0 else 10) = 10
          have hnot : ¬ k + N < N := by omega
          simp only [hnot, ↓reduceIte]
      have hval10 : f ρ1.weights = 10 := by
        rw [← hpi.drop_eq ρ1.weights _ _ (fun i ↦ (ρ1.weight_bounds i).1)
          (fun i ↦ (ρ1.weight_bounds i).2) N, hdrop]
        simpa using hconst 10
      exact le_trans (le_of_eq hval10.symm)
        (le_trans (cexAutomaton.le_val_of_run hbA ρ1) (le_ciSup hbdd w'))
  have hC10 : (livenessComponent3Part cexAutomaton F).val f (ωSequence.const false) = 10 := by
    let C3 := livenessComponent3Part cexAutomaton F
    have hlen2 : F.cycLen 2 = 1 := (F.cycLen_of_hasOpt h2opt).trans h2cyc.1
    have hidx0 : (⟨1 % F.cycLen 2, Nat.mod_lt _ (F.cycLen_pos 2)⟩ : Fin (F.cycLen 2)) =
        ⟨0, F.cycLen_pos 2⟩ := Fin.ext (by change 1 % F.cycLen 2 = 0; rw [hlen2])
    let mid2 : ThreePartState (Fin 3) F.cycLen := Sum.inr (Sum.inl ⟨2, ⟨0, F.cycLen_pos 2⟩⟩)
    let st3 : ℕ → ThreePartState (Fin 3) F.cycLen
      | 0 => Sum.inl 0
      | 1 => Sum.inl 2
      | _ + 2 => mid2
    let wt3 : ℕ → ℚ
      | 0 => 0
      | _ + 1 => 10
    let ρ3 : Run C3 (ωSequence.const false) :=
      ⟨⟨st3⟩, ⟨wt3⟩, (livenessComponent3Part_init cexAutomaton F).symm, fun i ↦ by
        cases i with
        | zero =>
          change (0, Sum.inl 2) ∈ C3.trans (Sum.inl 0) false
          rw [mem_livenessComponent3Part_trans_upper]
          left; exact ⟨2, by simp [cexAutomaton], rfl⟩
        | succ k =>
          cases k with
          | zero =>
            change (10, mid2) ∈ C3.trans (Sum.inl 2) false
            rw [mem_livenessComponent3Part_trans_upper]
            right
            refine ⟨h2opt, h2cyc.2.symm, htopQ0.symm, ?_⟩
            dsimp [mid2]; rw [hidx0]
          | succ m =>
            change (10, mid2) ∈ C3.trans mid2 false
            rw [mem_livenessComponent3Part_trans_mid]
            left
            refine ⟨h2opt, h2cyc.2.symm, htopQ0.symm, ?_⟩
            dsimp [mid2]; rw [show (⟨(0 + 1) % F.cycLen 2, _⟩ : Fin (F.cycLen 2)) =
              ⟨0, F.cycLen_pos 2⟩ from hidx0]⟩
    have hdrop3 : ρ3.weights.drop 1 = ωSequence.const 10 := DFunLike.ext _ _ fun _ ↦ rfl
    have hval10 : f ρ3.weights = 10 := by
      rw [← hpi.drop_eq ρ3.weights _ _ (fun i ↦ (ρ3.weight_bounds i).1)
        (fun i ↦ (ρ3.weight_bounds i).2) 1, hdrop3]
      simpa using hconst 10
    have hmin10 : (cexAutomaton.minWeight : ℝ) ≤ 10 := by
      exact_mod_cast cexAutomaton.minWeight_le_of_mem
        (cexAutomaton.mem_weightSet_of_trans (q := 1) (a := true) (x := 10) (q' := 1)
          (by simp [cexAutomaton]))
    apply le_antisymm
    · refine C3.val_le_of_forall_run fun ρ ↦ ?_
      have hwt_le : ∀ i, (ρ.weights i : ℝ) ≤ 10 := fun i ↦ by
        have htr := ρ.step i
        cases hs : ρ.states i with
        | inl q =>
          rw [hs, mem_livenessComponent3Part_trans_upper] at htr
          rcases htr with ⟨q', htr', _⟩ | ⟨_, _, hx, _⟩
          · fin_cases q
            · have h0 : (ρ.weights i = 0 ∧ q' = 1) ∨ (ρ.weights i = 0 ∧ q' = 2) := by
                simpa [cexAutomaton] using htr'
              rcases h0 with ⟨h1, _⟩ | ⟨h1, _⟩ <;> rw [h1] <;> norm_num
            · have h1 : ρ.weights i = 0 ∧ q' = 1 := by simpa [cexAutomaton] using htr'
              rw [h1.1]; norm_num
            · have h2 : ρ.weights i = 5 ∧ q' = 2 := by simpa [cexAutomaton] using htr'
              rw [h2.1]; norm_num
          · rw [hx]; change (topQ 0 : ℝ) ≤ 10; rw [htopQ0]; norm_num
        | inr r =>
          cases r with
          | inr u =>
            cases u
            rw [hs, mem_livenessComponent3Part_trans_lower] at htr
            rw [htr.1]; exact hmin10
          | inl p =>
            rcases p with ⟨qp, idxp⟩
            rw [hs, mem_livenessComponent3Part_trans_mid] at htr
            rcases htr with ⟨_, _, hx, _⟩ | ⟨_, hx, _⟩
            · rw [hx]; change (topQ 0 : ℝ) ≤ 10; rw [htopQ0]; norm_num
            · rw [hx]; exact hmin10
      exact hmono_ub ρ.weights C3.minWeight 10 (fun i ↦ (ρ.weight_bounds i).1) hwt_le
    · rw [← hval10]; exact C3.le_val_of_run hb3 ρ3
  refine ⟨hA5, hSC10, hC10, ?_⟩
  rw [hA5, hSC10, hC10]
  norm_num

/-- Concrete canonical optimal cycle family on `cexAutomaton` (`optStates = {1, 2}`, with the
length-1 `b:10` self-loop at state `1` and the length-1 `a:5` self-loop at state `2`). -/
def cexOptCycleFamily (f : ωSequence ℚ → ℝ) (hconst : ∀ c : ℚ, f (ωSequence.const c) = (c : ℝ)) :
    OptCycleFamily cexAutomaton f (fun q ↦ if q = 2 then 5 else 10) where
  optStates := {1, 2}
  cyc q hq :=
    if q = 1 then
      Path.single cexAutomaton (q := (1 : Fin 3)) (q' := 1) (a := true) (x := 10)
        (by simp [cexAutomaton])
    else
      Path.single cexAutomaton (q := (2 : Fin 3)) (q' := 2) (a := false) (x := 5)
        (by simp [cexAutomaton])
  cyc_start q hq := by
    rcases hq with rfl | rfl <;> simp
  cyc_finish q hq := by
    rcases hq with rfl | rfl <;> simp
  cyc_pos q hq := by
    rcases hq with rfl | rfl <;> simp
  cyc_val q hq := by
    rcases hq with rfl | rfl
    · have hper : periodicWord (Path.single cexAutomaton (q := (1 : Fin 3)) (q' := 1)
          (a := true) (x := 10) (by simp [cexAutomaton])).weights (by simp) =
          ωSequence.const 10 :=
        DFunLike.ext _ _ fun k ↦ by rw [periodicWord_apply]; simp
      simp only [show (1 : Fin 3) ≠ 2 by decide, ↓reduceIte, hper]
      simpa using le_of_eq (hconst 10).symm
    · have hper : periodicWord (Path.single cexAutomaton (q := (2 : Fin 3)) (q' := 2)
          (a := false) (x := 5) (by simp [cexAutomaton])).weights (by simp) =
          ωSequence.const 5 :=
        DFunLike.ext _ _ fun k ↦ by rw [periodicWord_apply]; simp
      simp only [show (2 : Fin 3) ≠ 1 by decide, ↓reduceIte, hper]
      simpa using le_of_eq (hconst 5).symm
  lasso_exists q := by
    fin_cases q
    · exact ⟨Path.single cexAutomaton (q := (0 : Fin 3)) (q' := 1) (a := false) (x := 0)
        (by simp [cexAutomaton]), 1, Or.inl rfl, by simp, by simp, by norm_num⟩
    · exact ⟨Path.nil cexAutomaton 1, 1, Or.inl rfl, by simp, by simp, by norm_num⟩
    · exact ⟨Path.nil cexAutomaton 2, 2, Or.inr rfl, by simp, by simp, by norm_num⟩

/-- Unconditional disproof of `livenessComponent3Part` (`main.tex:452`) on `cexAutomaton` for all
four prefix-independent value functions (`valLimInf`, `valLimSup`, `valLimInfAvg`, `valLimSupAvg`),
while `livenessComponentSub` succeeds on the exact same automaton and optimal cycle family. -/
theorem cexAutomaton_fails_3part_all_four :
    (cexAutomaton.val valLimInf (ωSequence.const false) ≠
      min (realSafetyClosure (cexAutomaton.val valLimInf) (ωSequence.const false))
        ((livenessComponent3Part cexAutomaton
          (cexOptCycleFamily valLimInf valLimInf_const)).val valLimInf (ωSequence.const false))) ∧
    (cexAutomaton.val valLimSup (ωSequence.const false) ≠
      min (realSafetyClosure (cexAutomaton.val valLimSup) (ωSequence.const false))
        ((livenessComponent3Part cexAutomaton
          (cexOptCycleFamily valLimSup valLimSup_const)).val valLimSup (ωSequence.const false))) ∧
    (cexAutomaton.val valLimInfAvg (ωSequence.const false) ≠
      min (realSafetyClosure (cexAutomaton.val valLimInfAvg) (ωSequence.const false))
        ((livenessComponent3Part cexAutomaton
          (cexOptCycleFamily valLimInfAvg valLimInfAvg_const)).val valLimInfAvg
          (ωSequence.const false))) ∧
    (cexAutomaton.val valLimSupAvg (ωSequence.const false) ≠
      min (realSafetyClosure (cexAutomaton.val valLimSupAvg) (ωSequence.const false))
        ((livenessComponent3Part cexAutomaton
          (cexOptCycleFamily valLimSupAvg valLimSupAvg_const)).val valLimSupAvg
          (ωSequence.const false))) := by
  have hub_li : ∀ (x : ωSequence ℚ) (m M : ℝ), (∀ n, m ≤ (x n : ℝ)) →
      (∀ n, (x n : ℝ) ≤ M) → valLimInf x ≤ M := fun x m M hm hM ↦
    le_trans (valLimInf_le_valLimSup hm hM) (le_trans (valLimSup_le_valSup hm hM) (valSup_le hM))
  have hub_ls : ∀ (x : ωSequence ℚ) (m M : ℝ), (∀ n, m ≤ (x n : ℝ)) →
      (∀ n, (x n : ℝ) ≤ M) → valLimSup x ≤ M := fun x m M hm hM ↦
    le_trans (valLimSup_le_valSup hm hM) (valSup_le hM)
  have hub_lia : ∀ (x : ωSequence ℚ) (m M : ℝ), (∀ n, m ≤ (x n : ℝ)) →
      (∀ n, (x n : ℝ) ≤ M) → valLimInfAvg x ≤ M := fun x m M hm hM ↦
    le_trans (valLimInfAvg_le_valLimSupAvg hm hM)
      (le_trans (valLimSupAvg_le_valLimSup hm hM) (hub_ls x m M hm hM))
  have hub_lsa : ∀ (x : ωSequence ℚ) (m M : ℝ), (∀ n, m ≤ (x n : ℝ)) →
      (∀ n, (x n : ℝ) ≤ M) → valLimSupAvg x ≤ M := fun x m M hm hM ↦
    le_trans (valLimSupAvg_le_valLimSup hm hM) (hub_ls x m M hm hM)
  have h2cyc : ∀ (f : ωSequence ℚ → ℝ) (hc : ∀ c : ℚ, f (ωSequence.const c) = (c : ℝ)),
      let F := cexOptCycleFamily f hc
      (F.cyc 2 (Or.inr rfl)).length = 1 ∧
        (F.cyc 2 (Or.inr rfl)).word[0]'(by
          rw [(F.cyc 2 (Or.inr rfl)).word_length]; exact F.cyc_pos 2 (Or.inr rfl)) = false := by
    intro f hc
    exact ⟨by simp [cexOptCycleFamily], by simp [cexOptCycleFamily]⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · have htop := cexAutomaton_topVals (fun q ↦ (valBoundedOn_six _).2.2.1)
      isPrefixIndep_valLimInf valLimInf_const hub_li
    exact (livenessComponent3Part_fails_nondet (fun q ↦ (valBoundedOn_six _).2.2.1)
      isPrefixIndep_valLimInf valLimInf_const hub_li (fun q ↦ if q = 2 then 5 else 10)
      (fun q ↦ by fin_cases q <;> simp [htop.1, htop.2.1, htop.2.2])
      (cexOptCycleFamily valLimInf valLimInf_const) (Or.inr rfl)
      (h2cyc valLimInf valLimInf_const) (valBoundedOn_six _).2.2.1).2.2.2
  · have htop := cexAutomaton_topVals (fun q ↦ (valBoundedOn_six _).2.2.2.1)
      isPrefixIndep_valLimSup valLimSup_const hub_ls
    exact (livenessComponent3Part_fails_nondet (fun q ↦ (valBoundedOn_six _).2.2.2.1)
      isPrefixIndep_valLimSup valLimSup_const hub_ls (fun q ↦ if q = 2 then 5 else 10)
      (fun q ↦ by fin_cases q <;> simp [htop.1, htop.2.1, htop.2.2])
      (cexOptCycleFamily valLimSup valLimSup_const) (Or.inr rfl)
      (h2cyc valLimSup valLimSup_const) (valBoundedOn_six _).2.2.2.1).2.2.2
  · have htop := cexAutomaton_topVals (fun q ↦ (valBoundedOn_six _).2.2.2.2.1)
      isPrefixIndep_valLimInfAvg valLimInfAvg_const hub_lia
    exact (livenessComponent3Part_fails_nondet (fun q ↦ (valBoundedOn_six _).2.2.2.2.1)
      isPrefixIndep_valLimInfAvg valLimInfAvg_const hub_lia (fun q ↦ if q = 2 then 5 else 10)
      (fun q ↦ by fin_cases q <;> simp [htop.1, htop.2.1, htop.2.2])
      (cexOptCycleFamily valLimInfAvg valLimInfAvg_const) (Or.inr rfl)
      (h2cyc valLimInfAvg valLimInfAvg_const) (valBoundedOn_six _).2.2.2.2.1).2.2.2
  · have htop := cexAutomaton_topVals (fun q ↦ (valBoundedOn_six _).2.2.2.2.2)
      isPrefixIndep_valLimSupAvg valLimSupAvg_const hub_lsa
    exact (livenessComponent3Part_fails_nondet (fun q ↦ (valBoundedOn_six _).2.2.2.2.2)
      isPrefixIndep_valLimSupAvg valLimSupAvg_const hub_lsa (fun q ↦ if q = 2 then 5 else 10)
      (fun q ↦ by fin_cases q <;> simp [htop.1, htop.2.1, htop.2.2])
      (cexOptCycleFamily valLimSupAvg valLimSupAvg_const) (Or.inr rfl)
      (h2cyc valLimSupAvg valLimSupAvg_const) (valBoundedOn_six _).2.2.2.2.2).2.2.2

end ThreePart

end Papers.arxiv_2501_16088
