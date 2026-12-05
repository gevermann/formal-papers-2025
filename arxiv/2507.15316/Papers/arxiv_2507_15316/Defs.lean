module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benedek Nagy, "A Myhill-Nerode Type
   Characterization of 2detLIN Languages", arXiv:2507.15316, https://arxiv.org/abs/2507.15316,
   DOI: https://doi.org/10.4204/EPTCS.422.6. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Computability.ContextFreeGrammar
public import Mathlib.Computability.DFA
public import Mathlib.Data.Set.Card

import Mathlib.Data.List.Basic

/-!
# Core Definitions for 2detLIN Languages and Border Classifications

This module defines the fundamental objects of Benedek Nagy,
*A Myhill-Nerode Type Characterization of 2detLIN Languages* (`arXiv:2507.15316`,
DOI `10.4204/EPTCS.422.6`), Sections 2–3:

- Linear (2-head) finite automata (`LinearAutomaton`), their single-step and multi-step
  computation relations (`Step`, `Steps`), traced head-labeled computations (`TraceSteps`),
  accepted languages (`language`), and the class `Is2detLIN`.
- Determinism (`IsStepDeterministic`, `IsOneHeadDeterministic`), reachability
  (`AllStatesReachable`), and completeness (`IsComplete`, `IsCompleteOneHead`).
- Prefix-suffix pairs (presus), two-sided language quotients (`twoSidedQuotient`),
  presu equivalence (`PresuEquiv`), pseudo border classifications (`IsPseudoBC`),
  border classifications (`IsBC`), completeness (`IsCompleteBC`), and crossing pairs
  (`HasCrossingPair`).
- Regular, linear, and $k$-rated linear grammars built directly on Mathlib's
  `ContextFreeGrammar`.
-/

public section

namespace Papers.arxiv_2507_15316

universe u v

/-! ### Linear Automata (2-head finite automata) -/

/-- Which of the two reading heads of a linear automaton performs a transition:
`left` is the first head (reading from the left end of the remaining word) and
`right` is the second head (reading from the right end). -/
inductive Head : Type
  | left
  | right
  deriving DecidableEq, Repr

/-- A 1-limited linear automaton (2-head finite automaton) `A = (Q, T, q₀, δ, F)` over
state type `Q` and input alphabet `T` (Section 2, `main.tex:172-178`).
`stepLeft q a` corresponds to `δ(q, a, λ)` and `stepRight q a` corresponds to `δ(q, λ, a)`. -/
@[ext]
structure LinearAutomaton (Q : Type v) (T : Type u) where
  /-- Initial state `q₀ ∈ Q`. -/
  start : Q
  /-- Transitions reading a letter `a` with the first (left) head: `δ(q, a, λ)`. -/
  stepLeft : Q → T → Set Q
  /-- Transitions reading a letter `a` with the second (right) head: `δ(q, λ, a)`. -/
  stepRight : Q → T → Set Q
  /-- Set of accepting (final) states `F ⊆ Q`. -/
  accept : Set Q

namespace LinearAutomaton

variable {Q : Type v} {T : Type u} (A : LinearAutomaton Q T)

/-- Single computation step `(q, w) ⇒ (q', w')` of a linear automaton (`main.tex:176-178`):
either the left head reads the first letter of `w`, or the right head reads the last letter. -/
def Step (c₁ c₂ : Q × List T) : Prop :=
  (∃ a : T, c₁.2 = a :: c₂.2 ∧ c₂.1 ∈ A.stepLeft c₁.1 a) ∨
  (∃ a : T, c₁.2 = c₂.2 ++ [a] ∧ c₂.1 ∈ A.stepRight c₁.1 a)

/-- Multi-step computation relation `(q, w) ⇒* (q', w')`, the reflexive-transitive closure
of `Step` (`main.tex:179-180`). -/
def Steps (c₁ c₂ : Q × List T) : Prop :=
  Relation.ReflTransGen A.Step c₁ c₂

/-- A head-traced computation `A.TraceSteps q₁ w₁ q₂ w₂ u v` records a computation
`(q₁, w₁) ⇒* (q₂, w₂)` during which the first (left) head consumes prefix `u` and the second
(right) head consumes suffix `v`, so that `w₁ = u ++ w₂ ++ v`. -/
inductive TraceSteps : Q → List T → Q → List T → List T → List T → Prop
  | refl (q : Q) (w : List T) : TraceSteps q w q w [] []
  | leftStep {q q' q₂ : Q} {a : T} {w₁ w₂ u v : List T} :
      q' ∈ A.stepLeft q a →
      TraceSteps q' w₁ q₂ w₂ u v →
      TraceSteps q (a :: w₁) q₂ w₂ (a :: u) v
  | rightStep {q q' q₂ : Q} {a : T} {w₁ w₂ u v : List T} :
      q' ∈ A.stepRight q a →
      TraceSteps q' w₁ q₂ w₂ u v →
      TraceSteps q (w₁ ++ [a]) q₂ w₂ u (v ++ [a])

/-- Language accepted by a linear automaton `A`:
`L(A) = { w ∈ T* | ∃ q ∈ F, (q₀, w) ⇒* (q, λ) }` (`main.tex:182-183`). -/
def language : Language T :=
  { w : List T | ∃ q ∈ A.accept, A.Steps (A.start, w) (q, []) }

/-- Language accepted by `A` starting from an arbitrary state `q`. -/
def acceptsFrom (q : Q) : Language T :=
  { w : List T | ∃ q' ∈ A.accept, A.Steps (q, w) (q', []) }

/-- Literal configuration-level determinism (`main.tex:201-203`): for every `q ∈ Q` and
`w ∈ T*`, there is at most one successor configuration `(q', w')` with `(q, w) ⇒ (q', w')`. -/
def IsStepDeterministic : Prop :=
  ∀ q w c₁ c₂, A.Step (q, w) c₁ → A.Step (q, w) c₂ → c₁ = c₂

/-- Structural one-head determinism (Proposition `linDET1head`, `main.tex:207-218`):
at every state `q`, either all left transitions are empty and every right transition has
at most one target, or all right transitions are empty and every left transition has
at most one target. -/
def IsOneHeadDeterministic : Prop :=
  ∀ q : Q,
    ((∀ a : T, A.stepLeft q a = ∅) ∧ ∀ a : T, (A.stepRight q a).Subsingleton) ∨
    ((∀ a : T, A.stepRight q a = ∅) ∧ ∀ a : T, (A.stepLeft q a).Subsingleton)

/-- Standing reachability assumption (`main.tex:199`): every state `q ∈ Q` is reachable
by completely reading some input word `w_q ∈ T*`. -/
def AllStatesReachable : Prop :=
  ∀ q : Q, ∃ w : List T, A.Steps (A.start, w) (q, [])

/-- Operational completeness (`main.tex:224-226`): every input word `w ∈ T*` can be
completely processed from the initial state to some state with empty remaining input. -/
def IsComplete : Prop :=
  ∀ w : List T, ∃ q : Q, A.Steps (A.start, w) (q, [])

/-- Structural complete one-head determinism (Proposition `Compl-linDET`, `main.tex:228-239`):
at every state `q`, exactly one head is active and its transition relation is single-valued
and total on `T`. -/
def IsCompleteOneHead : Prop :=
  ∀ q : Q,
    ((∀ a : T, A.stepLeft q a = ∅) ∧ ∀ a : T, ∃! q', q' ∈ A.stepRight q a) ∨
    ((∀ a : T, A.stepRight q a = ∅) ∧ ∀ a : T, ∃! q', q' ∈ A.stepLeft q a)

/-- Complement of a linear automaton: identical states, start state, and transitions,
with complemented accepting set `Q \ F` (`main.tex:759-760`). -/
@[expose, simps]
def compl : LinearAutomaton Q T where
  start := A.start
  stepLeft := A.stepLeft
  stepRight := A.stepRight
  accept := A.acceptᶜ

/-- Reindex the state space of a linear automaton along an equivalence `e : Q ≃ Q'`. -/
@[expose, simps]
def reindex {Q' : Type*} (e : Q ≃ Q') : LinearAutomaton Q' T where
  start := e A.start
  stepLeft q' a := e '' A.stepLeft (e.symm q') a
  stepRight q' a := e '' A.stepRight (e.symm q') a
  accept := e '' A.accept

/-! #### Basic API lemmas for `LinearAutomaton` -/

/-- Characterization of a single linear-automaton step. -/
theorem step_iff {q q' : Q} {w w' : List T} :
    A.Step (q, w) (q', w') ↔
      (∃ a : T, w = a :: w' ∧ q' ∈ A.stepLeft q a) ∨
      (∃ a : T, w = w' ++ [a] ∧ q' ∈ A.stepRight q a) := by
  rfl

/-- A left transition induces a single computation step consuming the first letter. -/
theorem step_left {q q' : Q} {a : T} {w : List T} (h : q' ∈ A.stepLeft q a) :
    A.Step (q, a :: w) (q', w) := by
  exact Or.inl ⟨a, rfl, h⟩

/-- A right transition induces a single computation step consuming the last letter. -/
theorem step_right {q q' : Q} {a : T} {w : List T} (h : q' ∈ A.stepRight q a) :
    A.Step (q, w ++ [a]) (q', w) := by
  exact Or.inr ⟨a, rfl, h⟩

/-- Every single step shortens the remaining word by exactly one symbol. -/
theorem step_length {c₁ c₂ : Q × List T} (h : A.Step c₁ c₂) :
    c₁.2.length = c₂.2.length + 1 := by
  rcases h with ⟨a, hw, _⟩ | ⟨a, hw, _⟩
  · simp [hw]
  · simp [hw]

/-- No computation step can proceed from an empty remaining word. -/
theorem not_step_nil (q : Q) (c : Q × List T) : ¬ A.Step (q, []) c := by
  intro h
  have hlen := A.step_length h
  simp at hlen

/-- Reflexivity of `Steps`. -/
theorem steps_refl (c : Q × List T) : A.Steps c c := by
  exact Relation.ReflTransGen.refl

/-- Single step lifts to `Steps`. -/
theorem steps_single {c₁ c₂ : Q × List T} (h : A.Step c₁ c₂) : A.Steps c₁ c₂ := by
  exact Relation.ReflTransGen.single h

/-- Transitivity of `Steps`. -/
theorem steps_trans {c₁ c₂ c₃ : Q × List T} (h₁ : A.Steps c₁ c₂) (h₂ : A.Steps c₂ c₃) :
    A.Steps c₁ c₃ := by
  exact Relation.ReflTransGen.trans h₁ h₂

/-- Prepending a single step to a multi-step computation. -/
theorem steps_head {c₁ c₂ c₃ : Q × List T} (h₁ : A.Step c₁ c₂) (h₂ : A.Steps c₂ c₃) :
    A.Steps c₁ c₃ := by
  exact Relation.ReflTransGen.head h₁ h₂

/-- Characterization of `Steps` as the reflexive-transitive closure of `Step`. -/
theorem steps_iff_reflTransGen {c₁ c₂ : Q × List T} :
    A.Steps c₁ c₂ ↔ Relation.ReflTransGen A.Step c₁ c₂ := by
  rfl

/-- Two automata with identical single-step relations have identical multi-step relations. -/
theorem steps_congr {A B : LinearAutomaton Q T}
    (h : ∀ c₁ c₂, A.Step c₁ c₂ ↔ B.Step c₁ c₂) {c₁ c₂ : Q × List T} :
    A.Steps c₁ c₂ ↔ B.Steps c₁ c₂ := by
  have hrel : A.Step = B.Step := funext fun x ↦ funext fun y ↦ propext (h x y)
  simp only [steps_iff_reflTransGen, hrel]

/-- Case analysis on the first step of a multi-step computation. -/
theorem steps_cases_head {c₁ c₂ : Q × List T} (h : A.Steps c₁ c₂) :
    c₁ = c₂ ∨ ∃ b, A.Step c₁ b ∧ A.Steps b c₂ :=
  Relation.ReflTransGen.cases_head h

/-- From an empty remaining word, only the zero-step computation exists. -/
theorem steps_nil_iff {q₁ q₂ : Q} {w₂ : List T} :
    A.Steps (q₁, []) (q₂, w₂) ↔ q₁ = q₂ ∧ w₂ = [] := by
  constructor
  · intro h
    rcases A.steps_cases_head h with heq | ⟨b, hstep, _⟩
    · rcases Prod.mk.inj heq with ⟨hq, hw⟩
      exact ⟨hq, hw.symm⟩
    · exact False.elim (A.not_step_nil q₁ b hstep)
  · rintro ⟨rfl, rfl⟩
    exact A.steps_refl _

/-- Multi-step computations never increase the length of the remaining word. -/
theorem steps_length_le {c₁ c₂ : Q × List T} (h : A.Steps c₁ c₂) :
    c₂.2.length ≤ c₁.2.length := by
  induction h with
  | refl => exact le_rfl
  | tail _ hstep ih =>
    have := A.step_length hstep
    omega

/-- Membership in `A.language`. -/
theorem mem_language_iff {w : List T} :
    w ∈ A.language ↔ ∃ q ∈ A.accept, A.Steps (A.start, w) (q, []) := by
  rfl

/-- Membership in `A.acceptsFrom q`. -/
theorem mem_acceptsFrom_iff {q : Q} {w : List T} :
    w ∈ A.acceptsFrom q ↔ ∃ q' ∈ A.accept, A.Steps (q, w) (q', []) := by
  rfl

/-- `A.acceptsFrom A.start` equals `A.language`. -/
theorem acceptsFrom_start : A.acceptsFrom A.start = A.language := by
  rfl

/-- Characterization of `IsStepDeterministic`. -/
theorem isStepDeterministic_iff :
    A.IsStepDeterministic ↔
      ∀ q w c₁ c₂, A.Step (q, w) c₁ → A.Step (q, w) c₂ → c₁ = c₂ := by
  rfl

/-- Characterization of `IsOneHeadDeterministic`. -/
theorem isOneHeadDeterministic_iff :
    A.IsOneHeadDeterministic ↔
      ∀ q : Q,
        ((∀ a : T, A.stepLeft q a = ∅) ∧ ∀ a : T, (A.stepRight q a).Subsingleton) ∨
        ((∀ a : T, A.stepRight q a = ∅) ∧ ∀ a : T, (A.stepLeft q a).Subsingleton) := by
  rfl

/-- Characterization of `AllStatesReachable`. -/
theorem allStatesReachable_iff :
    A.AllStatesReachable ↔ ∀ q : Q, ∃ w : List T, A.Steps (A.start, w) (q, []) := by
  rfl

/-- Characterization of `IsComplete`. -/
theorem isComplete_iff :
    A.IsComplete ↔ ∀ w : List T, ∃ q : Q, A.Steps (A.start, w) (q, []) := by
  rfl

/-- Characterization of `IsCompleteOneHead`. -/
theorem isCompleteOneHead_iff :
    A.IsCompleteOneHead ↔
      ∀ q : Q,
        ((∀ a : T, A.stepLeft q a = ∅) ∧ ∀ a : T, ∃! q', q' ∈ A.stepRight q a) ∨
        ((∀ a : T, A.stepRight q a = ∅) ∧ ∀ a : T, ∃! q', q' ∈ A.stepLeft q a) := by
  rfl

/-- A traced computation `TraceSteps q₁ w₁ q₂ w₂ u v` satisfies `w₁ = u ++ w₂ ++ v`. -/
theorem TraceSteps.word_eq {A : LinearAutomaton Q T} {q₁ q₂ : Q} {w₁ w₂ u v : List T}
    (h : A.TraceSteps q₁ w₁ q₂ w₂ u v) : w₁ = u ++ w₂ ++ v := by
  induction h with
  | refl => simp
  | leftStep _ _ ih =>
    simp [ih, List.cons_append]
  | rightStep _ _ ih =>
    simp [ih, List.append_assoc]

/-- A complete traced computation `TraceSteps q₁ w₁ q₂ [] u v` satisfies `w₁ = u ++ v`. -/
theorem TraceSteps.word_eq_of_nil {A : LinearAutomaton Q T} {q₁ q₂ : Q} {w₁ u v : List T}
    (h : A.TraceSteps q₁ w₁ q₂ [] u v) : w₁ = u ++ v := by
  simpa using h.word_eq

/-- Every traced computation forgets to a multi-step computation `Steps`. -/
theorem TraceSteps.toSteps {A : LinearAutomaton Q T} {q₁ q₂ : Q} {w₁ w₂ u v : List T}
    (h : A.TraceSteps q₁ w₁ q₂ w₂ u v) : A.Steps (q₁, w₁) (q₂, w₂) := by
  induction h with
  | refl => exact A.steps_refl _
  | leftStep ha _ ih => exact A.steps_head (A.step_left ha) ih
  | rightStep ha _ ih => exact A.steps_head (A.step_right ha) ih

/-- Sequential composition of traced computations concatenates left prefixes forward and
right suffixes in reverse order. -/
theorem TraceSteps.trans {A : LinearAutomaton Q T} {q₁ q₂ q₃ : Q}
    {w₁ w₂ w₃ u₁ v₁ u₂ v₂ : List T}
    (h₁ : A.TraceSteps q₁ w₁ q₂ w₂ u₁ v₁) (h₂ : A.TraceSteps q₂ w₂ q₃ w₃ u₂ v₂) :
    A.TraceSteps q₁ w₁ q₃ w₃ (u₁ ++ u₂) (v₂ ++ v₁) := by
  induction h₁ with
  | refl => simpa using h₂
  | leftStep ha _ ih =>
    simpa [List.cons_append] using TraceSteps.leftStep ha (ih h₂)
  | rightStep ha _ ih =>
    simpa [List.append_assoc] using TraceSteps.rightStep ha (ih h₂)

/-- Every multi-step computation lifts to a head-traced computation. -/
theorem exists_traceSteps_of_steps {q₁ q₂ : Q} {w₁ w₂ : List T}
    (h : A.Steps (q₁, w₁) (q₂, w₂)) :
    ∃ u v : List T, A.TraceSteps q₁ w₁ q₂ w₂ u v := by
  change Relation.ReflTransGen A.Step (q₁, w₁) (q₂, w₂) at h
  generalize hc₁ : (q₁, w₁) = c₁ at h
  generalize hc₂ : (q₂, w₂) = c₂ at h
  induction h generalizing q₁ w₁ q₂ w₂ with
  | refl =>
    rcases Prod.mk.inj (hc₁.trans hc₂.symm) with ⟨rfl, rfl⟩
    exact ⟨[], [], TraceSteps.refl _ _⟩
  | @tail b c h₁ hstep ih =>
    subst hc₂
    rcases b with ⟨qb, wb⟩
    obtain ⟨u₁, v₁, ht₁⟩ := ih hc₁ rfl
    rcases hstep with ⟨a, hwb, hmem⟩ | ⟨a, hwb, hmem⟩
    · subst hwb
      refine ⟨u₁ ++ [a], v₁, ?_⟩
      simpa using ht₁.trans (TraceSteps.leftStep hmem (TraceSteps.refl q₂ w₂))
    · subst hwb
      refine ⟨u₁, a :: v₁, ?_⟩
      simpa using ht₁.trans (TraceSteps.rightStep hmem (TraceSteps.refl q₂ w₂))

/-- Multi-step computations are equivalent to the existence of a traced computation. -/
theorem steps_iff_exists_traceSteps {q₁ q₂ : Q} {w₁ w₂ : List T} :
    A.Steps (q₁, w₁) (q₂, w₂) ↔ ∃ u v : List T, A.TraceSteps q₁ w₁ q₂ w₂ u v :=
  ⟨A.exists_traceSteps_of_steps, fun ⟨_, _, h⟩ ↦ h.toSteps⟩

/-- Complementing accepting states does not change single steps. -/
theorem step_compl_iff {c₁ c₂ : Q × List T} :
    A.compl.Step c₁ c₂ ↔ A.Step c₁ c₂ := by
  rfl

/-- Complementing accepting states does not change multi-step computations. -/
theorem steps_compl_iff {c₁ c₂ : Q × List T} :
    A.compl.Steps c₁ c₂ ↔ A.Steps c₁ c₂ := by
  rfl

/-- Complementing accepting states does not change traced computations. -/
theorem traceSteps_compl_iff {q₁ q₂ : Q} {w₁ w₂ u v : List T} :
    A.compl.TraceSteps q₁ w₁ q₂ w₂ u v ↔ A.TraceSteps q₁ w₁ q₂ w₂ u v := by
  constructor <;> intro h <;> induction h with
  | refl => exact TraceSteps.refl _ _
  | leftStep ha _ ih => exact TraceSteps.leftStep ha ih
  | rightStep ha _ ih => exact TraceSteps.rightStep ha ih

/-- Reindexing preserves single computation steps. -/
theorem step_reindex_iff {Q' : Type*} (e : Q ≃ Q') {q₁ q₂ : Q} {w₁ w₂ : List T} :
    (A.reindex e).Step (e q₁, w₁) (e q₂, w₂) ↔ A.Step (q₁, w₁) (q₂, w₂) := by
  simp [Step, reindex]

/-- Reindexing preserves multi-step computations. -/
theorem steps_reindex_iff {Q' : Type*} (e : Q ≃ Q') {q₁ q₂ : Q} {w₁ w₂ : List T} :
    (A.reindex e).Steps (e q₁, w₁) (e q₂, w₂) ↔ A.Steps (q₁, w₁) (q₂, w₂) := by
  constructor
  · intro h
    change Relation.ReflTransGen (A.reindex e).Step (e q₁, w₁) (e q₂, w₂) at h
    generalize hc₁ : (e q₁, w₁) = c₁ at h
    generalize hc₂ : (e q₂, w₂) = c₂ at h
    induction h generalizing q₁ w₁ q₂ w₂ with
    | refl =>
      have := hc₁.trans hc₂.symm
      rcases Prod.mk.inj this with ⟨hq, rfl⟩
      rw [e.injective hq]
      exact Relation.ReflTransGen.refl
    | @tail b c h₁ hstep ih =>
      subst hc₂
      rcases b with ⟨qb, wb⟩
      have hb : (qb, wb) = (e (e.symm qb), wb) := by simp
      rw [hb] at hstep
      have ih' := ih hc₁ hb.symm
      exact ih'.tail ((A.step_reindex_iff e).mp hstep)
  · intro h
    change Relation.ReflTransGen A.Step (q₁, w₁) (q₂, w₂) at h
    generalize hc₁ : (q₁, w₁) = c₁ at h
    generalize hc₂ : (q₂, w₂) = c₂ at h
    induction h generalizing q₁ w₁ q₂ w₂ with
    | refl =>
      rcases Prod.mk.inj (hc₁.trans hc₂.symm) with ⟨rfl, rfl⟩
      exact Relation.ReflTransGen.refl
    | @tail b c h₁ hstep ih =>
      subst hc₂
      rcases b with ⟨qb, wb⟩
      exact (ih hc₁ rfl).tail ((A.step_reindex_iff e).mpr hstep)

/-- Reindexing states preserves the accepted language. -/
theorem language_reindex {Q' : Type*} (e : Q ≃ Q') :
    (A.reindex e).language = A.language := by
  ext w
  constructor
  · rintro ⟨q', ⟨q, hq, rfl⟩, hsteps⟩
    exact ⟨q, hq, (A.steps_reindex_iff e).mp hsteps⟩
  · rintro ⟨q, hq, hsteps⟩
    exact ⟨e q, ⟨q, hq, rfl⟩, (A.steps_reindex_iff e).mpr hsteps⟩

/-- Reindexing states preserves structural one-head determinism. -/
theorem isOneHeadDeterministic_reindex {Q' : Type*} (e : Q ≃ Q')
    (h : A.IsOneHeadDeterministic) : (A.reindex e).IsOneHeadDeterministic := by
  intro q'
  rcases h (e.symm q') with ⟨hL, hR⟩ | ⟨hR, hL⟩
  · left
    refine ⟨fun a ↦ by simp [reindex, hL a], fun a q₁ hq₁ q₂ hq₂ ↦ ?_⟩
    rcases hq₁ with ⟨x₁, hx₁, rfl⟩
    rcases hq₂ with ⟨x₂, hx₂, rfl⟩
    exact congrArg e (hR a hx₁ hx₂)
  · right
    refine ⟨fun a ↦ by simp [reindex, hR a], fun a q₁ hq₁ q₂ hq₂ ↦ ?_⟩
    rcases hq₁ with ⟨x₁, hx₁, rfl⟩
    rcases hq₂ with ⟨x₂, hx₂, rfl⟩
    exact congrArg e (hL a hx₁ hx₂)

/-- Reindexing states preserves complete one-head determinism. -/
theorem isCompleteOneHead_reindex {Q' : Type*} (e : Q ≃ Q')
    (h : A.IsCompleteOneHead) : (A.reindex e).IsCompleteOneHead := by
  intro q'
  rcases h (e.symm q') with ⟨hL, hR⟩ | ⟨hR, hL⟩
  · left
    refine ⟨fun a ↦ by simp [reindex, hL a], fun a ↦ ?_⟩
    obtain ⟨x, hx, huniq⟩ := hR a
    refine ⟨e x, ⟨x, hx, rfl⟩, ?_⟩
    rintro y ⟨x', hx', rfl⟩
    exact congrArg e (huniq x' hx')
  · right
    refine ⟨fun a ↦ by simp [reindex, hR a], fun a ↦ ?_⟩
    obtain ⟨x, hx, huniq⟩ := hL a
    refine ⟨e x, ⟨x, hx, rfl⟩, ?_⟩
    rintro y ⟨x', hx', rfl⟩
    exact congrArg e (huniq x' hx')

end LinearAutomaton

/-- The language class `2detLIN` (`main.tex:193`): languages accepted by a deterministic
linear automaton with finitely many states. We state this using structural one-head
determinism and prove in `LinearAutomata.lean` that it is equivalent to both
configuration-level step determinism (`IsStepDeterministic`) and complete one-head
determinism (`IsCompleteOneHead`) over every alphabet `T`. -/
def Is2detLIN {T : Type u} (L : Language T) : Prop :=
  ∃ (Q : Type) (_ : Fintype Q) (A : LinearAutomaton Q T),
    A.IsOneHeadDeterministic ∧ A.language = L

/-- Characterization of `Is2detLIN`. -/
theorem is2detLIN_iff {T : Type u} {L : Language T} :
    Is2detLIN L ↔
      ∃ (Q : Type) (_ : Fintype Q) (A : LinearAutomaton Q T),
        A.IsOneHeadDeterministic ∧ A.language = L := by
  rfl

/-! ### Border Classifications and Presus -/

/-- A prefix-suffix pair (abbreviated *presu* in `main.tex:289`). -/
abbrev Presu (T : Type u) : Type u := List T × List T

/-- Two-sided quotient of a language `L` by a presu `(u, v)`:
the set of middle words `w` such that `u w v ∈ L`. -/
def twoSidedQuotient {T : Type u} (L : Language T) (p : Presu T) : Language T :=
  { w : List T | p.1 ++ w ++ p.2 ∈ L }

/-- Membership characterization of `twoSidedQuotient`. -/
theorem mem_twoSidedQuotient {T : Type u} {L : Language T} {p : Presu T} {w : List T} :
    w ∈ twoSidedQuotient L p ↔ p.1 ++ w ++ p.2 ∈ L := by
  rfl

/-- Presu equivalence with respect to a language `L` (`main.tex:290-291`):
`(u₁, v₁) ≡_L (u₂, v₂)` iff for all `w ∈ T*`, `u₁ w v₁ ∈ L ↔ u₂ w v₂ ∈ L`. -/
def PresuEquiv {T : Type u} (L : Language T) (p₁ p₂ : Presu T) : Prop :=
  ∀ w : List T, p₁.1 ++ w ++ p₁.2 ∈ L ↔ p₂.1 ++ w ++ p₂.2 ∈ L

/-- Characterization of `PresuEquiv`. -/
theorem presuEquiv_iff {T : Type u} {L : Language T} {p₁ p₂ : Presu T} :
    PresuEquiv L p₁ p₂ ↔ ∀ w : List T, p₁.1 ++ w ++ p₁.2 ∈ L ↔ p₂.1 ++ w ++ p₂.2 ∈ L := by
  rfl

/-- Two presus are `L`-equivalent iff their two-sided quotients coincide. -/
theorem presuEquiv_iff_twoSidedQuotient_eq {T : Type u} {L : Language T} {p₁ p₂ : Presu T} :
    PresuEquiv L p₁ p₂ ↔ twoSidedQuotient L p₁ = twoSidedQuotient L p₂ := by
  constructor
  · intro h
    exact Language.ext h
  · intro h w
    have := congrArg (w ∈ ·) h
    simpa [mem_twoSidedQuotient] using this

/-- Reflexivity of `PresuEquiv`. -/
theorem presuEquiv_refl {T : Type u} (L : Language T) (p : Presu T) :
    PresuEquiv L p p := by
  intro _
  rfl

/-- Symmetry of `PresuEquiv`. -/
theorem presuEquiv_symm {T : Type u} {L : Language T} {p₁ p₂ : Presu T}
    (h : PresuEquiv L p₁ p₂) : PresuEquiv L p₂ p₁ := by
  intro w
  exact (h w).symm

/-- Transitivity of `PresuEquiv`. -/
theorem presuEquiv_trans {T : Type u} {L : Language T} {p₁ p₂ p₃ : Presu T}
    (h₁ : PresuEquiv L p₁ p₂) (h₂ : PresuEquiv L p₂ p₃) : PresuEquiv L p₁ p₃ := by
  intro w
  exact (h₁ w).trans (h₂ w)

/-- Right-appending a letter to the prefix preserves `PresuEquiv`. -/
theorem presuEquiv_append_left {T : Type u} {L : Language T} {u₁ v₁ u₂ v₂ : List T}
    (h : PresuEquiv L (u₁, v₁) (u₂, v₂)) (a : T) :
    PresuEquiv L (u₁ ++ [a], v₁) (u₂ ++ [a], v₂) := by
  intro w
  simpa [List.append_assoc] using h (a :: w)

/-- Left-prepending a letter to the suffix preserves `PresuEquiv`. -/
theorem presuEquiv_cons_right {T : Type u} {L : Language T} {u₁ v₁ u₂ v₂ : List T}
    (h : PresuEquiv L (u₁, v₁) (u₂, v₂)) (a : T) :
    PresuEquiv L (u₁, a :: v₁) (u₂, a :: v₂) := by
  intro w
  simpa [List.append_assoc] using h (w ++ [a])

/-- The set of presus contained in a (pseudo) border classification `Ω`:
`p` appears in some class `C ∈ Ω` (`main.tex:294-295`). -/
def bcPresus {T : Type u} (Ω : Set (Set (Presu T))) : Set (Presu T) :=
  ⋃₀ Ω

/-- Membership in `bcPresus Ω`. -/
theorem mem_bcPresus_iff {T : Type u} {Ω : Set (Set (Presu T))} {p : Presu T} :
    p ∈ bcPresus Ω ↔ ∃ C ∈ Ω, p ∈ C := by
  rfl

/-- A *pseudo border classification* (pseudo BC) for a language `L` (`main.tex:294-295`):
a family of nonempty, pairwise disjoint classes of presus such that all presus within
each class are `L`-equivalent. -/
def IsPseudoBC {T : Type u} (L : Language T) (Ω : Set (Set (Presu T))) : Prop :=
  (∀ C ∈ Ω, C.Nonempty) ∧
  Ω.PairwiseDisjoint id ∧
  ∀ C ∈ Ω, ∀ p₁ ∈ C, ∀ p₂ ∈ C, PresuEquiv L p₁ p₂

/-- Characterization of `IsPseudoBC`. -/
theorem isPseudoBC_iff {T : Type u} {L : Language T} {Ω : Set (Set (Presu T))} :
    IsPseudoBC L Ω ↔
      (∀ C ∈ Ω, C.Nonempty) ∧
      Ω.PairwiseDisjoint id ∧
      ∀ C ∈ Ω, ∀ p₁ ∈ C, ∀ p₂ ∈ C, PresuEquiv L p₁ p₂ := by
  rfl

/-- A *border classification* (BC) for a language `L` (`main.tex:292-293`):
a family of nonempty equivalence classes of presus with respect to `L` (distinct classes
contain non-equivalent presus). -/
def IsBC {T : Type u} (L : Language T) (Ω : Set (Set (Presu T))) : Prop :=
  (∀ C ∈ Ω, C.Nonempty) ∧
  (∀ C ∈ Ω, ∀ p₁ ∈ C, ∀ p₂ ∈ C, PresuEquiv L p₁ p₂) ∧
  (∀ C₁ ∈ Ω, ∀ C₂ ∈ Ω, C₁ ≠ C₂ → ∀ p₁ ∈ C₁, ∀ p₂ ∈ C₂, ¬ PresuEquiv L p₁ p₂)

/-- Characterization of `IsBC`. -/
theorem isBC_iff {T : Type u} {L : Language T} {Ω : Set (Set (Presu T))} :
    IsBC L Ω ↔
      (∀ C ∈ Ω, C.Nonempty) ∧
      (∀ C ∈ Ω, ∀ p₁ ∈ C, ∀ p₂ ∈ C, PresuEquiv L p₁ p₂) ∧
      (∀ C₁ ∈ Ω, ∀ C₂ ∈ Ω, C₁ ≠ C₂ → ∀ p₁ ∈ C₁, ∀ p₂ ∈ C₂, ¬ PresuEquiv L p₁ p₂) := by
  rfl

/-- Every border classification is in particular a pseudo border classification. -/
theorem IsBC.isPseudoBC {T : Type u} {L : Language T} {Ω : Set (Set (Presu T))}
    (h : IsBC L Ω) : IsPseudoBC L Ω := by
  refine ⟨h.1, ?_, h.2.1⟩
  intro C₁ hC₁ C₂ hC₂ hne
  rw [Function.onFun, Set.disjoint_left]
  intro p hp₁ hp₂
  exact h.2.2 C₁ hC₁ C₂ hC₂ hne p hp₁ p hp₂ (presuEquiv_refl L p)

/-- Definition 1 (`main.tex:299-301`): a (pseudo) BC `Ω` is *complete* if for every word
`w ∈ T*`, `Ω` contains a unique presu `(u, v)` with `u ++ v = w`. -/
def IsCompleteBC {T : Type u} (Ω : Set (Set (Presu T))) : Prop :=
  ∀ w : List T, ∃! p : Presu T, p ∈ bcPresus Ω ∧ p.1 ++ p.2 = w

/-- Characterization of `IsCompleteBC`. -/
theorem isCompleteBC_iff {T : Type u} {Ω : Set (Set (Presu T))} :
    IsCompleteBC Ω ↔ ∀ w : List T, ∃! p : Presu T, p ∈ bcPresus Ω ∧ p.1 ++ p.2 = w := by
  rfl

/-- A *proper prefix* relation on words: `u₁` is a strict prefix of `u₂`. -/
def IsProperPrefix {T : Type u} (u₁ u₂ : List T) : Prop :=
  u₁ <+: u₂ ∧ u₁ ≠ u₂

/-- A *proper suffix* relation on words: `v₂` is a strict suffix of `v₁`. -/
def IsProperSuffix {T : Type u} (v₂ v₁ : List T) : Prop :=
  v₂ <:+ v₁ ∧ v₂ ≠ v₁

/-- `u₁` is a proper prefix of `u₂` iff `u₂ = u₁ ++ x` for some nonempty `x`. -/
theorem isProperPrefix_iff {T : Type u} {u₁ u₂ : List T} :
    IsProperPrefix u₁ u₂ ↔ ∃ x : List T, x ≠ [] ∧ u₁ ++ x = u₂ := by
  constructor
  · rintro ⟨⟨x, rfl⟩, hne⟩
    refine ⟨x, ?_, rfl⟩
    rintro rfl
    exact hne (List.append_nil u₁).symm
  · rintro ⟨x, hx, rfl⟩
    refine ⟨⟨x, rfl⟩, ?_⟩
    intro heq
    exact hx (by simpa using congrArg List.length heq)

/-- `v₂` is a proper suffix of `v₁` iff `v₁ = y ++ v₂` for some nonempty `y`. -/
theorem isProperSuffix_iff {T : Type u} {v₂ v₁ : List T} :
    IsProperSuffix v₂ v₁ ↔ ∃ y : List T, y ≠ [] ∧ y ++ v₂ = v₁ := by
  constructor
  · rintro ⟨⟨y, rfl⟩, hne⟩
    refine ⟨y, ?_, rfl⟩
    rintro rfl
    exact hne rfl
  · rintro ⟨y, hy, rfl⟩
    refine ⟨⟨y, rfl⟩, ?_⟩
    intro heq
    exact hy (by simpa using congrArg List.length heq)

/-- `u` is a proper prefix of `u ++ [a]`. -/
theorem isProperPrefix_append_singleton {T : Type u} (u : List T) (a : T) :
    IsProperPrefix u (u ++ [a]) :=
  isProperPrefix_iff.mpr ⟨[a], List.cons_ne_nil a [], rfl⟩

/-- `v` is a proper suffix of `a :: v`. -/
theorem isProperSuffix_cons {T : Type u} (a : T) (v : List T) :
    IsProperSuffix v (a :: v) :=
  isProperSuffix_iff.mpr ⟨[a], List.cons_ne_nil a [], rfl⟩

/-- A proper prefix is strictly shorter. -/
theorem isProperPrefix_length_lt {T : Type u} {u₁ u₂ : List T} (h : IsProperPrefix u₁ u₂) :
    u₁.length < u₂.length := by
  obtain ⟨x, hx, rfl⟩ := isProperPrefix_iff.mp h
  have : 0 < x.length := List.length_pos_iff.mpr hx
  simp [this]

/-- A proper suffix is strictly shorter. -/
theorem isProperSuffix_length_lt {T : Type u} {v₂ v₁ : List T} (h : IsProperSuffix v₂ v₁) :
    v₂.length < v₁.length := by
  obtain ⟨y, hy, rfl⟩ := isProperSuffix_iff.mp h
  have : 0 < y.length := List.length_pos_iff.mpr hy
  simp [this]

/-- Definition 2 (`main.tex:304-308`): a (pseudo) BC `Ω` has a *crossing pair* if it
contains both `(u₁, v₁)` and `(u₂, v₂)` where `u₁` is a proper prefix of `u₂` and `v₂`
is a proper suffix of `v₁`. -/
def HasCrossingPair {T : Type u} (Ω : Set (Set (Presu T))) : Prop :=
  ∃ p₁ ∈ bcPresus Ω, ∃ p₂ ∈ bcPresus Ω,
    IsProperPrefix p₁.1 p₂.1 ∧ IsProperSuffix p₂.2 p₁.2

/-- Characterization of `HasCrossingPair`. -/
theorem hasCrossingPair_iff {T : Type u} {Ω : Set (Set (Presu T))} :
    HasCrossingPair Ω ↔
      ∃ p₁ ∈ bcPresus Ω, ∃ p₂ ∈ bcPresus Ω,
        IsProperPrefix p₁.1 p₂.1 ∧ IsProperSuffix p₂.2 p₁.2 := by
  rfl

/-- Definition 3 (`main.tex:318-320`): the finite index of a (pseudo) BC `Ω`,
defined as the cardinality `Ω.ncard` of its set of classes. -/
noncomputable def bcIndex {T : Type u} (Ω : Set (Set (Presu T))) : ℕ :=
  Ω.ncard

/-- `bcIndex Ω` equals `Ω.ncard`. -/
theorem bcIndex_eq_ncard {T : Type u} (Ω : Set (Set (Presu T))) :
    bcIndex Ω = Ω.ncard := by
  rfl

/-! ### Regular, Linear, and `k`-Rated Linear Grammars -/

/-- A `ContextFreeGrammar` is *regular* (right-linear, `main.tex:162`) if every production
has the form `A → w` or `A → w B` with `w ∈ T*` and `B ∈ N`. -/
def IsRegularGrammar {T : Type u} (g : ContextFreeGrammar T) : Prop :=
  ∀ r ∈ g.rules,
    (∃ w : List T, r.output = w.map Symbol.terminal) ∨
    (∃ (w : List T) (B : g.NT), r.output = w.map Symbol.terminal ++ [Symbol.nonterminal B])

/-- Characterization of `IsRegularGrammar`. -/
theorem isRegularGrammar_iff {T : Type u} {g : ContextFreeGrammar T} :
    IsRegularGrammar g ↔
      ∀ r ∈ g.rules,
        (∃ w : List T, r.output = w.map Symbol.terminal) ∨
        (∃ (w : List T) (B : g.NT),
          r.output = w.map Symbol.terminal ++ [Symbol.nonterminal B]) := by
  rfl

/-- A `ContextFreeGrammar` is *linear* (`main.tex:163`) if every production has the form
`A → w` or `A → u B v` with `u, v, w ∈ T*` and `B ∈ N`. -/
def IsLinearGrammar {T : Type u} (g : ContextFreeGrammar T) : Prop :=
  ∀ r ∈ g.rules,
    (∃ w : List T, r.output = w.map Symbol.terminal) ∨
    (∃ (u v : List T) (B : g.NT),
      r.output = u.map Symbol.terminal ++ [Symbol.nonterminal B] ++ v.map Symbol.terminal)

/-- Characterization of `IsLinearGrammar`. -/
theorem isLinearGrammar_iff {T : Type u} {g : ContextFreeGrammar T} :
    IsLinearGrammar g ↔
      ∀ r ∈ g.rules,
        (∃ w : List T, r.output = w.map Symbol.terminal) ∨
        (∃ (u v : List T) (B : g.NT),
          r.output = u.map Symbol.terminal ++ [Symbol.nonterminal B] ++ v.map Symbol.terminal) := by
  rfl

/-- Every regular (right-linear) grammar is linear (`main.tex:164`). -/
theorem IsRegularGrammar.isLinearGrammar {T : Type u} {g : ContextFreeGrammar T}
    (h : IsRegularGrammar g) : IsLinearGrammar g := by
  intro r hr
  rcases h r hr with ⟨w, hw⟩ | ⟨w, B, hw⟩
  · exact Or.inl ⟨w, hw⟩
  · exact Or.inr ⟨w, [], B, by simpa using hw⟩

/-- A `ContextFreeGrammar` is *`(m, n)`-rated linear* (`main.tex:165`, rate `k = m / n` with
`n ≠ 0`) if every production is either terminating `A → w` or linear `A → u B v` with
`|u| = n` and `|v| = m`. -/
def IsRatedLinearGrammar {T : Type u} (m n : ℕ) (g : ContextFreeGrammar T) : Prop :=
  n ≠ 0 ∧
  ∀ r ∈ g.rules,
    (∃ w : List T, r.output = w.map Symbol.terminal) ∨
    (∃ (u v : List T) (B : g.NT),
      u.length = n ∧ v.length = m ∧
      r.output = u.map Symbol.terminal ++ [Symbol.nonterminal B] ++ v.map Symbol.terminal)

/-- Characterization of `IsRatedLinearGrammar`. -/
theorem isRatedLinearGrammar_iff {T : Type u} {m n : ℕ} {g : ContextFreeGrammar T} :
    IsRatedLinearGrammar m n g ↔
      n ≠ 0 ∧
      ∀ r ∈ g.rules,
        (∃ w : List T, r.output = w.map Symbol.terminal) ∨
        (∃ (u v : List T) (B : g.NT),
          u.length = n ∧ v.length = m ∧
          r.output = u.map Symbol.terminal ++ [Symbol.nonterminal B] ++ v.map Symbol.terminal) := by
  rfl

/-- Every `(m, n)`-rated linear grammar is linear. -/
theorem IsRatedLinearGrammar.isLinearGrammar {T : Type u} {m n : ℕ} {g : ContextFreeGrammar T}
    (h : IsRatedLinearGrammar m n g) : IsLinearGrammar g := by
  intro r hr
  rcases h.2 r hr with ⟨w, hw⟩ | ⟨u, v, B, _, _, hw⟩
  · exact Or.inl ⟨w, hw⟩
  · exact Or.inr ⟨u, v, B, hw⟩

/-- A language `L` is *`k`-rated linear* for rational `k = m / n` (`n ≠ 0`, `main.tex:165`)
if there exist `m', n' : ℕ` with `n' ≠ 0` and `m' * n = m * n'` (so `m' / n' = m / n`) and
an `(m', n')`-rated linear grammar generating `L`. -/
def IsKRatedLinear {T : Type u} (m n : ℕ) (L : Language T) : Prop :=
  n ≠ 0 ∧
  ∃ (m' n' : ℕ) (g : ContextFreeGrammar T),
    m' * n = m * n' ∧ IsRatedLinearGrammar m' n' g ∧ g.language = L

/-- Characterization of `IsKRatedLinear`. -/
theorem isKRatedLinear_iff {T : Type u} {m n : ℕ} {L : Language T} :
    IsKRatedLinear m n L ↔
      n ≠ 0 ∧
      ∃ (m' n' : ℕ) (g : ContextFreeGrammar T),
        m' * n = m * n' ∧ IsRatedLinearGrammar m' n' g ∧ g.language = L := by
  rfl

/-- A language is *fix-rated linear* (`main.tex:165`) if it is `k`-rated linear for some
nonnegative rational `k = m / n` (`n ≠ 0`). -/
def IsFixRatedLinear {T : Type u} (L : Language T) : Prop :=
  ∃ m n : ℕ, IsKRatedLinear m n L

/-- Characterization of `IsFixRatedLinear`. -/
theorem isFixRatedLinear_iff {T : Type u} {L : Language T} :
    IsFixRatedLinear L ↔ ∃ m n : ℕ, IsKRatedLinear m n L := by
  rfl

end Papers.arxiv_2507_15316

end
