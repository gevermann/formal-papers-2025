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

public import Papers.arxiv_2507_15316.Defs

import Mathlib.Data.Fintype.Option

/-!
# Structural Properties of Deterministic Linear Automata

This module formalizes Section 2 and Lemma `DETclaim` of Benedek Nagy,
*A Myhill-Nerode Type Characterization of 2detLIN Languages* (`arXiv:2507.15316`,
DOI `10.4204/EPTCS.422.6`):

- **Proposition 1 (`linDET1head`, `main.tex:207-218`)**: characterization of deterministic
  linear automata via one-head determinism for alphabets with at least two symbols
  (`isStepDeterministic_iff_isOneHeadDeterministic`), together with the explicit unary-alphabet
  counterexample (`linDET1head_unary_counterexample`).
- **Proposition 2 (`Compl-linDET`, `main.tex:228-239`)**: characterization of complete
  deterministic linear automata under the standing reachability assumption (`main.tex:199`),
  plus sink-state completion (`completeWithSink`, `main.tex:241`) and reachable-state
  restriction (`reachableRestriction`, `main.tex:199`).
- **Lemma 1 (`lemIMPORTANT`, `main.tex:252-259`)**: inserting an arbitrary middle word `w'`
  between the prefix `u` and suffix `v` read on `w = u v` reproduces the first `|w|` steps.
- **Lemma 3 (`DETclaim`, `main.tex:332-337`)**: uniqueness of the traced computation and
  induced presu `(u, v)` on every input word for a complete deterministic linear automaton.
- Constructor `LinearAutomaton.ofHeadStep` for deterministic complete linear automata and
  closure of `Is2detLIN` under complement.
-/

public section

namespace Papers.arxiv_2507_15316

universe u v

namespace LinearAutomaton

variable {Q : Type v} {T : Type u}

/-! ### Constructor from Total Head Assignment and Transition Function -/

/-- Construct a complete one-head deterministic linear automaton from a head assignment
`head : Q → Head`, a total next-state function `next : Q → T → Q`, an initial state, and
an accepting state set. -/
@[expose, simps]
def ofHeadStep (head : Q → Head) (next : Q → T → Q) (start : Q) (accept : Set Q) :
    LinearAutomaton Q T where
  start := start
  stepLeft q a := if head q = Head.left then {next q a} else ∅
  stepRight q a := if head q = Head.right then {next q a} else ∅
  accept := accept

/-- Every automaton built with `ofHeadStep` satisfies `IsCompleteOneHead`. -/
theorem isCompleteOneHead_ofHeadStep (head : Q → Head) (next : Q → T → Q)
    (start : Q) (accept : Set Q) :
    (ofHeadStep head next start accept).IsCompleteOneHead := by
  rw [isCompleteOneHead_iff]
  intro q
  cases hq : head q with
  | right =>
    left
    refine ⟨fun a ↦ by simp [ofHeadStep, hq], fun a ↦ ⟨next q a, ?_, ?_⟩⟩
    · simp [ofHeadStep, hq]
    · intro q' hq'
      simpa [ofHeadStep, hq] using hq'
  | left =>
    right
    refine ⟨fun a ↦ by simp [ofHeadStep, hq], fun a ↦ ⟨next q a, ?_, ?_⟩⟩
    · simp [ofHeadStep, hq]
    · intro q' hq'
      simpa [ofHeadStep, hq] using hq'

/-! ### Proposition 1 (`linDET1head`, `main.tex:207-218`) -/

/-- Structural one-head determinism implies configuration-level step determinism over
any alphabet `T`. -/
theorem IsOneHeadDeterministic.isStepDeterministic {A : LinearAutomaton Q T}
    (h : A.IsOneHeadDeterministic) : A.IsStepDeterministic := by
  rw [isOneHeadDeterministic_iff] at h
  rw [isStepDeterministic_iff]
  intro q w c₁ c₂ h₁ h₂
  rcases c₁ with ⟨q₁, w₁⟩
  rcases c₂ with ⟨q₂, w₂⟩
  rw [step_iff] at h₁ h₂
  rcases h q with ⟨hL, hR⟩ | ⟨hR, hL⟩
  · rcases h₁ with ⟨a₁, hw₁, hmem₁⟩ | ⟨a₁, hw₁, hmem₁⟩
    · simp [hL a₁] at hmem₁
    · rcases h₂ with ⟨a₂, hw₂, hmem₂⟩ | ⟨a₂, hw₂, hmem₂⟩
      · simp [hL a₂] at hmem₂
      · have heq : w₁ ++ [a₁] = w₂ ++ [a₂] := hw₁.symm.trans hw₂
        have hlen : w₁.length = w₂.length := by
          have := congrArg List.length heq
          simpa using this
        rcases List.append_inj heq hlen with ⟨hw, ha⟩
        have ha' : a₁ = a₂ := List.singleton_injective ha
        subst ha'
        exact Prod.ext (hR a₁ hmem₁ hmem₂) hw
  · rcases h₁ with ⟨a₁, hw₁, hmem₁⟩ | ⟨a₁, hw₁, hmem₁⟩
    · rcases h₂ with ⟨a₂, hw₂, hmem₂⟩ | ⟨a₂, hw₂, hmem₂⟩
      · have heq : a₁ :: w₁ = a₂ :: w₂ := hw₁.symm.trans hw₂
        rcases List.cons.inj heq with ⟨rfl, rfl⟩
        exact Prod.ext (hL a₁ hmem₁ hmem₂) rfl
      · simp [hR a₂] at hmem₂
    · simp [hR a₁] at hmem₁

/-- **Proposition 1 (`linDET1head`, `main.tex:207-218`)**: over any alphabet `T` with at
least two letters (`[Nontrivial T]`), a linear automaton is step-deterministic if and only if
at each state at most one head has defined transitions and every transition is at most
single-valued. -/
theorem isStepDeterministic_iff_isOneHeadDeterministic [Nontrivial T]
    (A : LinearAutomaton Q T) :
    A.IsStepDeterministic ↔ A.IsOneHeadDeterministic := by
  constructor
  · intro hdet
    rw [isStepDeterministic_iff] at hdet
    rw [isOneHeadDeterministic_iff]
    intro q
    have hLsub : ∀ a : T, (A.stepLeft q a).Subsingleton := by
      intro a q₁ hq₁ q₂ hq₂
      have := hdet q [a] (q₁, []) (q₂, []) (A.step_left hq₁) (A.step_left hq₂)
      exact (Prod.mk.inj this).1
    have hRsub : ∀ a : T, (A.stepRight q a).Subsingleton := by
      intro a q₁ hq₁ q₂ hq₂
      have := hdet q [a] (q₁, []) (q₂, [])
        (by simpa using A.step_right (w := []) hq₁)
        (by simpa using A.step_right (w := []) hq₂)
      exact (Prod.mk.inj this).1
    by_cases hL : ∀ a : T, A.stepLeft q a = ∅
    · exact Or.inl ⟨hL, hRsub⟩
    · right
      refine ⟨?_, hLsub⟩
      push Not at hL
      obtain ⟨a, ha⟩ := hL
      obtain ⟨q₁, hq₁⟩ := ha
      intro b
      by_contra hb
      obtain ⟨q₂, hq₂⟩ := Set.nonempty_iff_ne_empty.mpr hb
      by_cases hab : a = b
      · subst hab
        obtain ⟨c, hca⟩ := exists_ne a
        have hstep₁ : A.Step (q, [a, c, a]) (q₁, [c, a]) := A.step_left hq₁
        have hstep₂ : A.Step (q, [a, c, a]) (q₂, [a, c]) := A.step_right (w := [a, c]) hq₂
        have heq := (Prod.mk.inj (hdet q [a, c, a] _ _ hstep₁ hstep₂)).2
        exact hca (List.cons.inj heq).1
      · have hstep₁ : A.Step (q, [a, b]) (q₁, [b]) := A.step_left hq₁
        have hstep₂ : A.Step (q, [a, b]) (q₂, [a]) := A.step_right (w := [a]) hq₂
        have heq := (Prod.mk.inj (hdet q [a, b] _ _ hstep₁ hstep₂)).2
        exact hab (List.cons.inj heq).1.symm
  · exact IsOneHeadDeterministic.isStepDeterministic

/-- Counterexample showing that `[Nontrivial T]` is necessary for the forward direction of
Proposition 1 (`linDET1head`, `main.tex:207-218`): over the unary alphabet `Unit`, the
1-state reachable complete linear automaton with both `δ(q₀, a, λ) = {q₀}` and
`δ(q₀, λ, a) = {q₀}` is step-deterministic (and reachable and complete), yet violates
`IsOneHeadDeterministic`. -/
theorem linDET1head_unary_counterexample :
    ∃ A : LinearAutomaton Unit Unit,
      A.AllStatesReachable ∧ A.IsComplete ∧ A.IsStepDeterministic ∧
      ¬ A.IsOneHeadDeterministic := by
  let A : LinearAutomaton Unit Unit :=
    { start := ()
      stepLeft := fun _ _ ↦ Set.univ
      stepRight := fun _ _ ↦ Set.univ
      accept := Set.univ }
  refine ⟨A, ?_, ?_, ?_, ?_⟩
  · rw [allStatesReachable_iff]
    intro q
    exact ⟨[], by simpa [A] using A.steps_refl ((), [])⟩
  · rw [isComplete_iff]
    intro w
    refine ⟨(), ?_⟩
    induction w with
    | nil => exact A.steps_refl _
    | cons a w ih => exact A.steps_head (A.step_left (a := a) trivial) ih
  · rw [isStepDeterministic_iff]
    intro q w c₁ c₂ h₁ h₂
    rcases c₁ with ⟨q₁, w₁⟩
    rcases c₂ with ⟨q₂, w₂⟩
    have hw₁ : w.length = w₁.length + 1 := A.step_length h₁
    have hw₂ : w.length = w₂.length + 1 := A.step_length h₂
    have hlen : w₁.length = w₂.length := by omega
    have hw : w₁ = w₂ := List.ext_getElem hlen (fun _ _ _ ↦ Subsingleton.elim _ _)
    exact Prod.ext (Subsingleton.elim _ _) hw
  · rw [isOneHeadDeterministic_iff]
    intro h
    rcases h () with ⟨hL, _⟩ | ⟨hR, _⟩
    · have : () ∈ A.stepLeft () () := trivial
      simp [hL ()] at this
    · have : () ∈ A.stepRight () () := trivial
      simp [hR ()] at this

/-! ### Determinism Along Multi-Step Computations and Lemma 1 (`lemIMPORTANT`) -/

/-- **Lemma 1 (`lemIMPORTANT`, `main.tex:252-259`, trace lifting)**: if `A` has a traced
computation `(q₁, w) ⇒* (q₂, λ)` reading `u` by the left head and `v` by the right head,
then `u.length + v.length = w.length` and for every `w' ∈ T*`, `A` has a traced computation
`(q₁, u ++ w' ++ v) ⇒* (q₂, w')` reading `u` left and `v` right. -/
theorem TraceSteps.insert_middle {A : LinearAutomaton Q T} {q₁ q₂ : Q} {w u v : List T}
    (h : A.TraceSteps q₁ w q₂ [] u v) (w' : List T) :
    A.TraceSteps q₁ (u ++ w' ++ v) q₂ w' u v := by
  generalize hw₂ : ([] : List T) = r at h
  induction h with
  | refl q r =>
    simpa using TraceSteps.refl q w'
  | leftStep ha _ ih =>
    simpa [List.cons_append] using TraceSteps.leftStep ha (ih hw₂)
  | rightStep ha _ ih =>
    simpa [List.append_assoc] using TraceSteps.rightStep ha (ih hw₂)

/-- The total number of steps of a complete traced computation equals the word length. -/
theorem TraceSteps.length_eq {A : LinearAutomaton Q T} {q₁ q₂ : Q} {w u v : List T}
    (h : A.TraceSteps q₁ w q₂ [] u v) : u.length + v.length = w.length := by
  have hw := h.word_eq_of_nil
  simp [hw]

/-- In a step-deterministic automaton, two computations from the same configuration `c₁`
are linearly ordered by remaining word length. -/
theorem IsStepDeterministic.steps_prefix_unique {A : LinearAutomaton Q T}
    (hdet : A.IsStepDeterministic) {c₁ c₂ c₃ : Q × List T}
    (h₁₂ : A.Steps c₁ c₂) (h₁₃ : A.Steps c₁ c₃) (hlen : c₃.2.length ≤ c₂.2.length) :
    A.Steps c₂ c₃ := by
  rw [isStepDeterministic_iff] at hdet
  rw [steps_iff_reflTransGen] at h₁₂
  induction h₁₂ using Relation.ReflTransGen.head_induction_on with
  | refl => exact h₁₃
  | @head a b hab hrest ih =>
    rcases A.steps_cases_head h₁₃ with rfl | ⟨b', hab', hb'c₃⟩
    · have h1 := A.step_length hab
      have h2 := A.steps_length_le ((steps_iff_reflTransGen A).mpr hrest)
      omega
    · have hbb' : b = b' := hdet a.1 a.2 b b' hab hab'
      subst hbb'
      exact ih hb'c₃

/-- In a step-deterministic automaton, two computations from `c₁` ending with the same
remaining word length end in the same configuration. -/
theorem IsStepDeterministic.steps_eq_of_length_eq {A : LinearAutomaton Q T}
    (hdet : A.IsStepDeterministic) {c₁ c₂ c₃ : Q × List T}
    (h₁₂ : A.Steps c₁ c₂) (h₁₃ : A.Steps c₁ c₃) (hlen : c₂.2.length = c₃.2.length) :
    c₂ = c₃ := by
  have h₂₃ := hdet.steps_prefix_unique h₁₂ h₁₃ hlen.ge
  rcases A.steps_cases_head h₂₃ with rfl | ⟨b, hstep, hrest⟩
  · rfl
  · have h1 := A.step_length hstep
    have h2 := A.steps_length_le hrest
    omega

/-- In a step-deterministic automaton, the final state after completely reading a word `w`
from `q` is unique. -/
theorem IsStepDeterministic.final_state_unique {A : LinearAutomaton Q T}
    (hdet : A.IsStepDeterministic) {q q₁ q₂ : Q} {w : List T}
    (h₁ : A.Steps (q, w) (q₁, [])) (h₂ : A.Steps (q, w) (q₂, [])) : q₁ = q₂ :=
  (Prod.mk.inj (hdet.steps_eq_of_length_eq h₁ h₂ rfl)).1

/-- **Lemma 1 (`lemIMPORTANT`, `main.tex:252-259`)**: for a step-deterministic (in particular,
complete one-head deterministic) linear automaton `A`, if `(q₀, w) ⇒* (q, λ)` reads `u`
with the first head and `v` with the second head, then `u.length + v.length = w.length`,
`(q₀, u ++ w' ++ v) ⇒* (q, w')` for all `w' ∈ T*`, and `(q, w')` is the unique configuration
of remaining word length `w'.length` reachable from `(q₀, u ++ w' ++ v)`. -/
theorem lemIMPORTANT {A : LinearAutomaton Q T} (hdet : A.IsStepDeterministic)
    {w u v : List T} {q : Q} (ht : A.TraceSteps A.start w q [] u v) (w' : List T) :
    u.length + v.length = w.length ∧
    A.Steps (A.start, u ++ w' ++ v) (q, w') ∧
    ∀ c, A.Steps (A.start, u ++ w' ++ v) c → c.2.length = w'.length → c = (q, w') := by
  have hsteps : A.Steps (A.start, u ++ w' ++ v) (q, w') := (ht.insert_middle w').toSteps
  refine ⟨ht.length_eq, hsteps, fun c hc hlen ↦ ?_⟩
  exact hdet.steps_eq_of_length_eq hc hsteps hlen

/-- If a step-deterministic linear automaton reaches state `q` via traced computation
`(q₀, w) ⇒* (q, λ)` reading `(u, v)`, then the two-sided quotient of `A.language` by
`(u, v)` equals `A.acceptsFrom q`. -/
theorem IsStepDeterministic.twoSidedQuotient_eq_acceptsFrom {A : LinearAutomaton Q T}
    (hdet : A.IsStepDeterministic) {w u v : List T} {q : Q}
    (ht : A.TraceSteps A.start w q [] u v) :
    twoSidedQuotient A.language (u, v) = A.acceptsFrom q := by
  ext w'
  rw [mem_twoSidedQuotient, mem_language_iff, mem_acceptsFrom_iff]
  have hprefix : A.Steps (A.start, u ++ w' ++ v) (q, w') := (ht.insert_middle w').toSteps
  constructor
  · rintro ⟨q', hq', hrun⟩
    exact ⟨q', hq', hdet.steps_prefix_unique hprefix hrun (Nat.zero_le _)⟩
  · rintro ⟨q', hq', hrun⟩
    exact ⟨q', hq', A.steps_trans hprefix hrun⟩

/-! ### Proposition 2 (`Compl-linDET`, `main.tex:228-239`) -/

/-- Complete one-head determinism implies structural one-head determinism. -/
theorem IsCompleteOneHead.isOneHeadDeterministic {A : LinearAutomaton Q T}
    (h : A.IsCompleteOneHead) : A.IsOneHeadDeterministic := by
  rw [isCompleteOneHead_iff] at h
  rw [isOneHeadDeterministic_iff]
  intro q
  rcases h q with ⟨hL, hR⟩ | ⟨hR, hL⟩
  · refine Or.inl ⟨hL, fun a q₁ hq₁ q₂ hq₂ ↦ ?_⟩
    obtain ⟨q₀, _, huniq⟩ := hR a
    exact (huniq q₁ hq₁).trans (huniq q₂ hq₂).symm
  · refine Or.inr ⟨hR, fun a q₁ hq₁ q₂ hq₂ ↦ ?_⟩
    obtain ⟨q₀, _, huniq⟩ := hL a
    exact (huniq q₁ hq₁).trans (huniq q₂ hq₂).symm

/-- Complete one-head determinism implies configuration-level step determinism. -/
theorem IsCompleteOneHead.isStepDeterministic {A : LinearAutomaton Q T}
    (h : A.IsCompleteOneHead) : A.IsStepDeterministic :=
  h.isOneHeadDeterministic.isStepDeterministic

/-- From every state `q` and every word `w`, a complete one-head deterministic automaton
has a unique traced computation `(q, w) ⇒* (q', λ)`. -/
theorem IsCompleteOneHead.existsUnique_traceFrom {A : LinearAutomaton Q T}
    (h : A.IsCompleteOneHead) (q : Q) (w : List T) :
    ∃! t : Q × Presu T, A.TraceSteps q w t.1 [] t.2.1 t.2.2 := by
  rw [isCompleteOneHead_iff] at h
  induction hn : w.length generalizing q w with
  | zero =>
    have hw : w = [] := List.eq_nil_of_length_eq_zero hn
    subst hw
    refine ⟨(q, ([], [])), TraceSteps.refl q [], ?_⟩
    rintro ⟨q', u, v⟩ ht
    generalize hnil : ([] : List T) = w0 at ht
    cases ht with
    | refl =>
      subst hnil
      rfl
    | leftStep _ _ => simp at hnil
    | rightStep _ _ => simp at hnil
  | succ k ih =>
    rcases h q with ⟨hL, hR⟩ | ⟨hR, hL⟩
    · have hne : w ≠ [] := by
        intro hw
        simp [hw] at hn
      have hw_eq : w.dropLast ++ [w.getLast hne] = w := List.dropLast_append_getLast hne
      set w₁ := w.dropLast
      set a := w.getLast hne
      have hk : w₁.length = k := by
        simpa [hn] using congrArg List.length hw_eq
      obtain ⟨q₁, hq₁, hq₁_uniq⟩ := hR a
      obtain ⟨⟨q₂, u, v⟩, ht₁, ht₁_uniq⟩ := ih q₁ w₁ hk
      refine ⟨(q₂, (u, v ++ [a])), hw_eq ▸ TraceSteps.rightStep hq₁ ht₁, ?_⟩
      rintro ⟨q₂', u', v'⟩ ht'
      generalize hcur : w = wcur at ht'
      cases ht' with
      | refl => exact False.elim (hne hcur)
      | leftStep ha _ => simp [hL _] at ha
      | @rightStep _ q₁' _ a' w₁' _ _ v'' ha' hrest =>
        have heq : w₁' ++ [a'] = w₁ ++ [a] := hcur.symm.trans hw_eq.symm
        have hlen : w₁'.length = w₁.length := by
          have := congrArg List.length heq
          simpa using this
        rcases List.append_inj heq hlen with ⟨rfl, haeq⟩
        have haeq' : a' = a := List.singleton_injective haeq
        subst a'
        have hqq : q₁' = q₁ := hq₁_uniq q₁' ha'
        subst hqq
        have hrec := ht₁_uniq (q₂', (u', v'')) hrest
        rcases Prod.mk.inj hrec with ⟨rfl, hp⟩
        rcases Prod.mk.inj hp with ⟨rfl, rfl⟩
        rfl
    · cases w with
      | nil => simp at hn
      | cons a w₁ =>
        have hk : w₁.length = k := by simpa using hn
        obtain ⟨q₁, hq₁, hq₁_uniq⟩ := hL a
        obtain ⟨⟨q₂, u, v⟩, ht₁, ht₁_uniq⟩ := ih q₁ w₁ hk
        refine ⟨(q₂, (a :: u, v)), TraceSteps.leftStep hq₁ ht₁, ?_⟩
        rintro ⟨q₂', u', v'⟩ ht'
        generalize hcur : a :: w₁ = wcur at ht'
        cases ht' with
        | refl => simp at hcur
        | rightStep ha _ => simp [hR _] at ha
        | @leftStep _ q₁' _ a' w₁' _ u'' _ ha' hrest =>
          rcases List.cons.inj hcur with ⟨rfl, rfl⟩
          have hqq : q₁' = q₁ := hq₁_uniq q₁' ha'
          subst hqq
          have hrec := ht₁_uniq (q₂', (u'', v')) hrest
          rcases Prod.mk.inj hrec with ⟨rfl, hp⟩
          rcases Prod.mk.inj hp with ⟨rfl, rfl⟩
          rfl

/-- Complete one-head determinism implies operational completeness (`IsComplete`). -/
theorem IsCompleteOneHead.isComplete {A : LinearAutomaton Q T}
    (h : A.IsCompleteOneHead) : A.IsComplete := by
  rw [isComplete_iff]
  intro w
  obtain ⟨⟨q, _, _⟩, ht, _⟩ := h.existsUnique_traceFrom A.start w
  exact ⟨q, ht.toSteps⟩

/-- **Proposition 2 (`Compl-linDET`, `main.tex:228-239`)**: under structural one-head
determinism and the standing reachability assumption (`main.tex:199`), a linear automaton
is operationally complete if and only if at every state exactly one head is active and
its transition function is total and single-valued on `T`. -/
theorem isComplete_iff_isCompleteOneHead {A : LinearAutomaton Q T}
    (hdet : A.IsOneHeadDeterministic) (hreach : A.AllStatesReachable) :
    A.IsComplete ↔ A.IsCompleteOneHead := by
  constructor
  · intro hcomp
    have hstep_det := hdet.isStepDeterministic
    rw [isOneHeadDeterministic_iff] at hdet
    rw [allStatesReachable_iff] at hreach
    rw [isComplete_iff] at hcomp
    rw [isCompleteOneHead_iff]
    intro q
    obtain ⟨wq, hwq⟩ := hreach q
    obtain ⟨u, v, ht⟩ := A.exists_traceSteps_of_steps hwq
    have hex : ∀ a : T, (∃ q', q' ∈ A.stepLeft q a) ∨ (∃ q', q' ∈ A.stepRight q a) := by
      intro a
      obtain ⟨qf, hqf⟩ := hcomp (u ++ [a] ++ v)
      have hmid : A.Steps (A.start, u ++ [a] ++ v) (q, [a]) := (ht.insert_middle [a]).toSteps
      have hrest : A.Steps (q, [a]) (qf, []) :=
        hstep_det.steps_prefix_unique hmid hqf (Nat.zero_le _)
      rcases A.steps_cases_head hrest with heq | ⟨⟨q', w'⟩, hstep, _⟩
      · simp at heq
      · rw [step_iff] at hstep
        rcases hstep with ⟨b, hb, hmem⟩ | ⟨b, hb, hmem⟩
        · rcases List.cons.inj hb with ⟨rfl, _⟩
          exact Or.inl ⟨q', hmem⟩
        · have hb' : w' ++ [b] = [] ++ [a] := by simpa using hb.symm
          have hlen : w'.length = ([] : List T).length := by
            have := congrArg List.length hb'
            simpa using this
          rcases List.append_inj hb' hlen with ⟨_, hba⟩
          have : b = a := List.singleton_injective hba
          subst this
          exact Or.inr ⟨q', hmem⟩
    rcases hdet q with ⟨hL, hR⟩ | ⟨hR, hL⟩
    · left
      refine ⟨hL, fun a ↦ ?_⟩
      rcases hex a with ⟨q', hq'⟩ | ⟨q', hq'⟩
      · simp [hL a] at hq'
      · exact ⟨q', hq', fun q'' hq'' ↦ hR a hq'' hq'⟩
    · right
      refine ⟨hR, fun a ↦ ?_⟩
      rcases hex a with ⟨q', hq'⟩ | ⟨q', hq'⟩
      · exact ⟨q', hq', fun q'' hq'' ↦ hL a hq'' hq'⟩
      · simp [hR a] at hq'
  · exact IsCompleteOneHead.isComplete

/-- Corollary of Propositions 1 and 2 over alphabets with at least two symbols (`[Nontrivial T]`):
for a reachable step-deterministic linear automaton, `IsComplete ↔ IsCompleteOneHead`. -/
theorem isComplete_iff_isCompleteOneHead_of_stepDeterministic [Nontrivial T]
    {A : LinearAutomaton Q T}
    (hdet : A.IsStepDeterministic) (hreach : A.AllStatesReachable) :
    A.IsComplete ↔ A.IsCompleteOneHead :=
  isComplete_iff_isCompleteOneHead
    ((isStepDeterministic_iff_isOneHeadDeterministic A).mp hdet) hreach

/-! ### Lemma 3 (`DETclaim`, `main.tex:332-337`) and Prefix Compatibility -/

/-- **Lemma 3 (`DETclaim`, `main.tex:332-337`)**: by any complete deterministic linear
automaton `A`, every word `w ∈ T*` is processed in a unique way, yielding a unique presu
`(u, v)` with `u ++ v = w` such that `A` reads `u` by the first head and `v` by the
second head. -/
theorem IsCompleteOneHead.existsUnique_presu {A : LinearAutomaton Q T}
    (h : A.IsCompleteOneHead) (w : List T) :
    ∃! p : Presu T, p.1 ++ p.2 = w ∧ ∃ q : Q, A.TraceSteps A.start w q [] p.1 p.2 := by
  obtain ⟨⟨q₀, p₀⟩, ht₀, huniq⟩ := h.existsUnique_traceFrom A.start w
  refine ⟨p₀, ⟨ht₀.word_eq_of_nil.symm, q₀, ht₀⟩, ?_⟩
  rintro p ⟨_, q, ht⟩
  have heq := huniq (q, p) ht
  exact (Prod.mk.inj heq).2

/-- In a complete one-head deterministic automaton, two traced computations starting from the
same configuration `(q₀, w)` are prefixes of one another: the shorter trace extends to the
longer trace. -/
theorem IsCompleteOneHead.trace_prefix_compat {A : LinearAutomaton Q T}
    (h : A.IsCompleteOneHead) {q₀ q₁ q₂ : Q} {w w₁ w₂ u₁ v₁ u₂ v₂ : List T}
    (ht₁ : A.TraceSteps q₀ w q₁ w₁ u₁ v₁) (ht₂ : A.TraceSteps q₀ w q₂ w₂ u₂ v₂)
    (hlen : u₁.length + v₁.length ≤ u₂.length + v₂.length) :
    u₁ <+: u₂ ∧ v₁ <:+ v₂ := by
  rw [isCompleteOneHead_iff] at h
  induction ht₁ generalizing q₂ w₂ u₂ v₂ with
  | refl =>
    exact ⟨List.nil_prefix, List.nil_suffix⟩
  | @leftStep q q' q₁ a w₁' w₁ u₁' v₁ ha hrest ih =>
    generalize hcur : a :: w₁' = wcur at ht₂
    cases ht₂ with
    | refl =>
      simp at hlen
    | @leftStep _ q'' _ a' w₁'' _ u₂' v₂ ha' hrest' =>
      rcases List.cons.inj hcur with ⟨rfl, rfl⟩
      have hqq : q' = q'' := by
        rcases h q with ⟨hL, _⟩ | ⟨_, hL⟩
        · simp [hL a] at ha
        · obtain ⟨q₀, _, huniq⟩ := hL a
          exact (huniq q' ha).trans (huniq q'' ha').symm
      subst hqq
      have hlen' : u₁'.length + v₁.length ≤ u₂'.length + v₂.length := by
        simp only [List.length_cons] at hlen
        omega
      obtain ⟨hu, hv⟩ := ih hrest' hlen'
      exact ⟨List.cons_prefix_cons.mpr ⟨rfl, hu⟩, hv⟩
    | rightStep ha' _ =>
      rcases h q with ⟨hL, _⟩ | ⟨hR, _⟩
      · simp [hL a] at ha
      · simp [hR _] at ha'
  | @rightStep q q' q₁ a w₁' w₁ u₁ v₁' ha hrest ih =>
    generalize hcur : w₁' ++ [a] = wcur at ht₂
    cases ht₂ with
    | refl =>
      simp at hlen
    | leftStep ha' _ =>
      rcases h q with ⟨hL, _⟩ | ⟨hR, _⟩
      · simp [hL _] at ha'
      · simp [hR a] at ha
    | @rightStep _ q'' _ a' w₁'' _ u₂ v₂' ha' hrest' =>
      have hlenw : w₁''.length = w₁'.length := by
        have := congrArg List.length hcur
        simpa using this.symm
      rcases List.append_inj hcur.symm hlenw with ⟨rfl, haeq⟩
      have haeq' : a' = a := List.singleton_injective haeq
      subst a'
      have hqq : q' = q'' := by
        rcases h q with ⟨_, hR⟩ | ⟨hR, _⟩
        · obtain ⟨q₀, _, huniq⟩ := hR a
          exact (huniq q' ha).trans (huniq q'' ha').symm
        · simp [hR a] at ha
      subst hqq
      have hlen' : u₁.length + v₁'.length ≤ u₂.length + v₂'.length := by
        simp only [List.length_append, List.length_singleton] at hlen
        omega
      obtain ⟨hu, hv⟩ := ih hrest' hlen'
      obtain ⟨t, rfl⟩ := hv
      exact ⟨hu, ⟨t, by simp [List.append_assoc]⟩⟩

/-! ### Sink-State Completion (`main.tex:241`) and Reachable Restriction (`main.tex:199`) -/

/-- Sink-state completion of a one-head deterministic linear automaton `A` (`main.tex:241`):
adds a non-accepting sink state `none : Option Q` that reads from the left into itself,
and redirects every undefined transition of an active head at `some q` to `none`. -/
noncomputable def completeWithSink (A : LinearAutomaton Q T) : LinearAutomaton (Option Q) T := by
  classical
  exact
    { start := some A.start
      stepLeft := fun oq a ↦ match oq with
        | none => {none}
        | some q =>
          if ∀ b : T, A.stepLeft q b = ∅ then ∅
          else {if h : (A.stepLeft q a).Nonempty then some h.choose else none}
      stepRight := fun oq a ↦ match oq with
        | none => ∅
        | some q =>
          if ∀ b : T, A.stepLeft q b = ∅ then
            {if h : (A.stepRight q a).Nonempty then some h.choose else none}
          else ∅
      accept := some '' A.accept }

/-- `completeWithSink A` is always complete one-head deterministic. -/
theorem isCompleteOneHead_completeWithSink (A : LinearAutomaton Q T) :
    A.completeWithSink.IsCompleteOneHead := by
  classical
  rw [isCompleteOneHead_iff]
  rintro (_ | q)
  · right
    refine ⟨fun a ↦ rfl, fun a ↦ ⟨none, rfl, fun q' hq' ↦ hq'⟩⟩
  · by_cases hL : ∀ b : T, A.stepLeft q b = ∅
    · left
      refine ⟨fun a ↦ ?_, fun a ↦ ?_⟩
      · dsimp only [completeWithSink]
        split_ifs
        rfl
      · refine ⟨if h : (A.stepRight q a).Nonempty then some h.choose else none, ?_, ?_⟩
        · dsimp only [completeWithSink]
          split_ifs <;> rfl
        · intro q' hq'
          dsimp only [completeWithSink] at hq'
          split_ifs at hq' ⊢ <;> exact hq'
    · right
      refine ⟨fun a ↦ ?_, fun a ↦ ?_⟩
      · dsimp only [completeWithSink]
        split_ifs
        rfl
      · refine ⟨if h : (A.stepLeft q a).Nonempty then some h.choose else none, ?_, ?_⟩
        · dsimp only [completeWithSink]
          split_ifs <;> rfl
        · intro q' hq'
          dsimp only [completeWithSink] at hq'
          split_ifs at hq' ⊢ <;> exact hq'

private theorem completeWithSink_steps_none {A : LinearAutomaton Q T} {w : List T} {oq : Option Q}
    (h : A.completeWithSink.Steps (none, w) (oq, [])) : oq = none := by
  have hinv : ∀ {c₁ c₂ : Option Q × List T},
      A.completeWithSink.Steps c₁ c₂ → c₁.1 = none → c₂.1 = none := by
    intro c₁ c₂ hsteps
    rw [steps_iff_reflTransGen] at hsteps
    induction hsteps with
    | refl => exact id
    | @tail b c _ hstep ih =>
      intro hc₁
      have hb : b.1 = none := ih hc₁
      rcases b with ⟨ob, wb⟩
      rcases c with ⟨oc, wc⟩
      dsimp at hb ⊢
      subst hb
      rw [step_iff] at hstep
      rcases hstep with ⟨a, _, hmem⟩ | ⟨a, _, hmem⟩
      · simpa [completeWithSink] using hmem
      · simp [completeWithSink] at hmem
  exact hinv h rfl

/-- For any one-head deterministic linear automaton `A`, `completeWithSink A` accepts the
exact same language as `A` (`main.tex:241`). -/
theorem IsOneHeadDeterministic.language_completeWithSink {A : LinearAutomaton Q T}
    (hdet : A.IsOneHeadDeterministic) :
    A.completeWithSink.language = A.language := by
  classical
  rw [isOneHeadDeterministic_iff] at hdet
  have step_some : ∀ {q₁ q₂ : Q} {w₁ w₂ : List T},
      A.completeWithSink.Step (some q₁, w₁) (some q₂, w₂) ↔ A.Step (q₁, w₁) (q₂, w₂) := by
    intro q₁ q₂ w₁ w₂
    rw [step_iff, step_iff]
    rcases hdet q₁ with ⟨hL, hR⟩ | ⟨hR, hL⟩
    · constructor
      · rintro (⟨a, hw, hmem⟩ | ⟨a, hw, hmem⟩)
        · dsimp only [completeWithSink] at hmem
          split_ifs at hmem
          exact False.elim hmem
        · dsimp only [completeWithSink] at hmem
          split_ifs at hmem with hne
          · have hq₂ : q₂ = hne.choose := Option.some.inj hmem
            subst hq₂
            exact Or.inr ⟨a, hw, hne.choose_spec⟩
          · exact False.elim (Option.some_ne_none q₂ hmem)
      · rintro (⟨a, hw, hmem⟩ | ⟨a, hw, hmem⟩)
        · simp [hL a] at hmem
        · right
          refine ⟨a, hw, ?_⟩
          have hne : (A.stepRight q₁ a).Nonempty := ⟨q₂, hmem⟩
          dsimp only [completeWithSink]
          split_ifs
          exact congrArg some (hR a hmem hne.choose_spec)
    · by_cases hLall : ∀ a : T, A.stepLeft q₁ a = ∅
      · constructor
        · rintro (⟨a, _, hmem⟩ | ⟨a, _, hmem⟩)
          · dsimp only [completeWithSink] at hmem
            split_ifs at hmem
            exact False.elim hmem
          · dsimp only [completeWithSink] at hmem
            split_ifs at hmem with hne
            · obtain ⟨x, hx⟩ := hne
              simp [hR a] at hx
            · exact False.elim (Option.some_ne_none q₂ hmem)
        · rintro (⟨a, _, hmem⟩ | ⟨a, _, hmem⟩)
          · simp [hLall a] at hmem
          · simp [hR a] at hmem
      · constructor
        · rintro (⟨a, hw, hmem⟩ | ⟨a, hw, hmem⟩)
          · dsimp only [completeWithSink] at hmem
            split_ifs at hmem with hne
            · have hq₂ : q₂ = hne.choose := Option.some.inj hmem
              subst hq₂
              exact Or.inl ⟨a, hw, hne.choose_spec⟩
            · exact False.elim (Option.some_ne_none q₂ hmem)
          · dsimp only [completeWithSink] at hmem
            split_ifs at hmem
            exact False.elim hmem
        · rintro (⟨a, hw, hmem⟩ | ⟨a, hw, hmem⟩)
          · left
            refine ⟨a, hw, ?_⟩
            have hne : (A.stepLeft q₁ a).Nonempty := ⟨q₂, hmem⟩
            dsimp only [completeWithSink]
            split_ifs
            exact congrArg some (hL a hmem hne.choose_spec)
          · simp [hR a] at hmem
  ext w
  rw [mem_language_iff, mem_language_iff]
  constructor
  · rintro ⟨oq, ⟨q, hq, rfl⟩, hsteps⟩
    refine ⟨q, hq, ?_⟩
    suffices ∀ {q₁ q₂ : Q} {w₁ : List T},
        A.completeWithSink.Steps (some q₁, w₁) (some q₂, []) → A.Steps (q₁, w₁) (q₂, []) from
      this hsteps
    intro q₁ q₂ w₁ hs
    rw [steps_iff_reflTransGen] at hs
    generalize hc₁ : (some q₁, w₁) = c₁ at hs
    generalize hc₂ : (some q₂, []) = c₂ at hs
    induction hs using Relation.ReflTransGen.head_induction_on generalizing q₁ w₁ with
    | refl =>
      rcases Prod.mk.inj (hc₁.trans hc₂.symm) with ⟨hqeq, hweq⟩
      cases Option.some.inj hqeq
      subst hweq
      exact A.steps_refl _
    | @head a b hab hrest ih =>
      subst hc₁
      rcases b with ⟨ob, wb⟩
      cases ob with
      | none =>
        rw [← hc₂] at hrest
        have hnone := completeWithSink_steps_none ((steps_iff_reflTransGen _).mpr hrest)
        simp at hnone
      | some qb =>
        exact A.steps_head (step_some.mp hab) (ih rfl)
  · rintro ⟨q, hq, hsteps⟩
    refine ⟨some q, ⟨q, hq, rfl⟩, ?_⟩
    have hlift : ∀ {x y : Q × List T}, A.Steps x y →
        A.completeWithSink.Steps (some x.1, x.2) (some y.1, y.2) := by
      intro x y hxy
      rw [steps_iff_reflTransGen] at hxy
      induction hxy with
      | refl => exact A.completeWithSink.steps_refl _
      | @tail b c _ hst ihxy =>
        exact A.completeWithSink.steps_trans ihxy
          (A.completeWithSink.steps_single (step_some.mpr hst))
    exact hlift hsteps

/-- Restrict a linear automaton to its reachable states `{ q : Q // ∃ w, (q₀, w) ⇒* (q, λ) }`
(`main.tex:199`). -/
def reachableRestriction (A : LinearAutomaton Q T) :
    LinearAutomaton { q : Q // ∃ w : List T, A.Steps (A.start, w) (q, []) } T where
  start := ⟨A.start, ⟨[], A.steps_refl _⟩⟩
  stepLeft q a := { q' | q'.1 ∈ A.stepLeft q.1 a }
  stepRight q a := { q' | q'.1 ∈ A.stepRight q.1 a }
  accept := { q | q.1 ∈ A.accept }

private theorem reachableRestriction_steps_lift {A : LinearAutomaton Q T}
    {q₁ : { q : Q // ∃ w : List T, A.Steps (A.start, w) (q, []) }} {q₂ : Q} {w₁ w₂ : List T}
    (h : A.Steps (q₁.1, w₁) (q₂, w₂)) :
    ∃ hq₂ : ∃ w : List T, A.Steps (A.start, w) (q₂, []),
      A.reachableRestriction.Steps (q₁, w₁) (⟨q₂, hq₂⟩, w₂) := by
  rw [steps_iff_reflTransGen] at h
  generalize hc₁ : (q₁.1, w₁) = c₁ at h
  generalize hc₂ : (q₂, w₂) = c₂ at h
  induction h generalizing q₂ w₂ with
  | refl =>
    rcases Prod.mk.inj (hc₁.trans hc₂.symm) with ⟨rfl, rfl⟩
    exact ⟨q₁.2, A.reachableRestriction.steps_refl _⟩
  | @tail b c _ hstep ih =>
    subst hc₂
    rcases b with ⟨qb, wb⟩
    obtain ⟨hqb, hrb⟩ := ih rfl
    obtain ⟨ub, vb, htb⟩ := A.exists_traceSteps_of_steps hqb.choose_spec
    rw [step_iff] at hstep
    rcases hstep with ⟨a, hwb, hmem⟩ | ⟨a, hwb, hmem⟩
    · have hq₂ : ∃ w : List T, A.Steps (A.start, w) (q₂, []) := by
        refine ⟨ub ++ [a] ++ vb, ?_⟩
        exact A.steps_trans (htb.insert_middle [a]).toSteps
          (A.steps_single (A.step_left (w := []) hmem))
      refine ⟨hq₂, A.reachableRestriction.steps_trans hrb
        (A.reachableRestriction.steps_single ?_)⟩
      rw [step_iff]
      exact Or.inl ⟨a, hwb, hmem⟩
    · have hq₂ : ∃ w : List T, A.Steps (A.start, w) (q₂, []) := by
        refine ⟨ub ++ [a] ++ vb, ?_⟩
        exact A.steps_trans (htb.insert_middle [a]).toSteps
          (A.steps_single (by simpa using A.step_right (w := []) hmem))
      refine ⟨hq₂, A.reachableRestriction.steps_trans hrb
        (A.reachableRestriction.steps_single ?_)⟩
      rw [step_iff]
      exact Or.inr ⟨a, hwb, hmem⟩

private theorem reachableRestriction_steps_proj {A : LinearAutomaton Q T}
    {q₁ q₂ : { q : Q // ∃ w : List T, A.Steps (A.start, w) (q, []) }} {w₁ w₂ : List T}
    (h : A.reachableRestriction.Steps (q₁, w₁) (q₂, w₂)) :
    A.Steps (q₁.1, w₁) (q₂.1, w₂) := by
  rw [steps_iff_reflTransGen] at h
  generalize hc₁ : (q₁, w₁) = c₁ at h
  generalize hc₂ : (q₂, w₂) = c₂ at h
  induction h generalizing q₁ w₁ q₂ w₂ with
  | refl =>
    rcases Prod.mk.inj (hc₁.trans hc₂.symm) with ⟨rfl, rfl⟩
    exact A.steps_refl _
  | @tail b c _ hstep ih =>
    subst hc₂
    rcases b with ⟨qb, wb⟩
    rw [step_iff] at hstep
    have hstep' : A.Step (qb.1, wb) (q₂.1, w₂) := by
      rw [step_iff]
      rcases hstep with ⟨a, hw, hmem⟩ | ⟨a, hw, hmem⟩
      · exact Or.inl ⟨a, hw, hmem⟩
      · exact Or.inr ⟨a, hw, hmem⟩
    exact A.steps_trans (ih hc₁ rfl) (A.steps_single hstep')

/-- Left transitions of `A.reachableRestriction` are inherited from `A`. -/
theorem mem_reachableRestriction_stepLeft_iff (A : LinearAutomaton Q T)
    (q q' : { q : Q // ∃ w : List T, A.Steps (A.start, w) (q, []) }) (a : T) :
    q' ∈ A.reachableRestriction.stepLeft q a ↔ q'.1 ∈ A.stepLeft q.1 a := by
  rfl

/-- Right transitions of `A.reachableRestriction` are inherited from `A`. -/
theorem mem_reachableRestriction_stepRight_iff (A : LinearAutomaton Q T)
    (q q' : { q : Q // ∃ w : List T, A.Steps (A.start, w) (q, []) }) (a : T) :
    q' ∈ A.reachableRestriction.stepRight q a ↔ q'.1 ∈ A.stepRight q.1 a := by
  rfl

/-- Every state of `A.reachableRestriction` is reachable (`main.tex:199`). -/
theorem allStatesReachable_reachableRestriction (A : LinearAutomaton Q T) :
    A.reachableRestriction.AllStatesReachable := by
  rw [allStatesReachable_iff]
  intro q
  obtain ⟨w, hw⟩ := q.2
  obtain ⟨hq', hr⟩ := reachableRestriction_steps_lift (q₁ := A.reachableRestriction.start) hw
  exact ⟨w, hr⟩

/-- Restricting to reachable states preserves the accepted language from every reachable state. -/
theorem acceptsFrom_reachableRestriction (A : LinearAutomaton Q T)
    (q : { q : Q // ∃ w : List T, A.Steps (A.start, w) (q, []) }) :
    A.reachableRestriction.acceptsFrom q = A.acceptsFrom q.1 := by
  ext w
  rw [mem_acceptsFrom_iff, mem_acceptsFrom_iff]
  constructor
  · rintro ⟨q', hq', hsteps⟩
    exact ⟨q'.1, hq', reachableRestriction_steps_proj hsteps⟩
  · rintro ⟨q', hq', hsteps⟩
    obtain ⟨hq'', hr⟩ := reachableRestriction_steps_lift (q₁ := q) hsteps
    exact ⟨⟨q', hq''⟩, hq', hr⟩

/-- Reindexing states preserves the accepted language from each state. -/
theorem acceptsFrom_reindex {Q' : Type*} (A : LinearAutomaton Q T) (e : Q ≃ Q') (q' : Q') :
    (A.reindex e).acceptsFrom q' = A.acceptsFrom (e.symm q') := by
  ext w
  rw [mem_acceptsFrom_iff, mem_acceptsFrom_iff]
  constructor
  · rintro ⟨qf', ⟨qf, hqf, rfl⟩, hsteps⟩
    have hsteps' : (A.reindex e).Steps (e (e.symm q'), w) (e qf, []) := by simpa using hsteps
    exact ⟨qf, hqf, (A.steps_reindex_iff e).mp hsteps'⟩
  · rintro ⟨qf, hqf, hsteps⟩
    have hsteps' := (A.steps_reindex_iff e).mpr hsteps
    exact ⟨e qf, ⟨qf, hqf, rfl⟩, by simpa using hsteps'⟩

/-- Reindexing states preserves reachability of all states. -/
theorem AllStatesReachable.reindex {Q' : Type*} {A : LinearAutomaton Q T}
    (h : A.AllStatesReachable) (e : Q ≃ Q') : (A.reindex e).AllStatesReachable := by
  rw [allStatesReachable_iff] at h ⊢
  intro q'
  obtain ⟨w, hw⟩ := h (e.symm q')
  have hw' := (A.steps_reindex_iff e).mpr hw
  exact ⟨w, by simpa using hw'⟩

/-- Restricting to reachable states preserves the accepted language (`main.tex:199`). -/
theorem language_reachableRestriction (A : LinearAutomaton Q T) :
    A.reachableRestriction.language = A.language := by
  ext w
  rw [mem_language_iff, mem_language_iff]
  constructor
  · rintro ⟨q, hq, hsteps⟩
    exact ⟨q.1, hq, reachableRestriction_steps_proj hsteps⟩
  · rintro ⟨q, hq, hsteps⟩
    obtain ⟨hq', hr⟩ := reachableRestriction_steps_lift (q₁ := A.reachableRestriction.start) hsteps
    exact ⟨⟨q, hq'⟩, hq, hr⟩

/-- Restricting to reachable states preserves structural one-head determinism. -/
theorem IsOneHeadDeterministic.reachableRestriction {A : LinearAutomaton Q T}
    (h : A.IsOneHeadDeterministic) : A.reachableRestriction.IsOneHeadDeterministic := by
  rw [isOneHeadDeterministic_iff] at h ⊢
  intro q
  rcases h q.1 with ⟨hL, hR⟩ | ⟨hR, hL⟩
  · left
    refine ⟨fun a ↦ ?_, fun a q₁ hq₁ q₂ hq₂ ↦ Subtype.ext (hR a hq₁ hq₂)⟩
    ext q'
    simp [LinearAutomaton.reachableRestriction, hL a]
  · right
    refine ⟨fun a ↦ ?_, fun a q₁ hq₁ q₂ hq₂ ↦ Subtype.ext (hL a hq₁ hq₂)⟩
    ext q'
    simp [LinearAutomaton.reachableRestriction, hR a]

/-- Restricting to reachable states preserves complete one-head determinism. -/
theorem IsCompleteOneHead.reachableRestriction {A : LinearAutomaton Q T}
    (h : A.IsCompleteOneHead) : A.reachableRestriction.IsCompleteOneHead := by
  rw [isCompleteOneHead_iff] at h ⊢
  intro q
  obtain ⟨u, v, ht⟩ := A.exists_traceSteps_of_steps q.2.choose_spec
  rcases h q.1 with ⟨hL, hR⟩ | ⟨hR, hL⟩
  · left
    refine ⟨fun a ↦ ?_, fun a ↦ ?_⟩
    · ext q'
      simp [LinearAutomaton.reachableRestriction, hL a]
    · obtain ⟨q', hq', huniq⟩ := hR a
      have hreach : ∃ w : List T, A.Steps (A.start, w) (q', []) :=
        ⟨u ++ [a] ++ v, A.steps_trans (ht.insert_middle [a]).toSteps
          (A.steps_single (by simpa using A.step_right (w := []) hq'))⟩
      refine ⟨⟨q', hreach⟩, hq', fun q'' hq'' ↦ Subtype.ext (huniq q''.1 hq'')⟩
  · right
    refine ⟨fun a ↦ ?_, fun a ↦ ?_⟩
    · ext q'
      simp [LinearAutomaton.reachableRestriction, hR a]
    · obtain ⟨q', hq', huniq⟩ := hL a
      have hreach : ∃ w : List T, A.Steps (A.start, w) (q', []) :=
        ⟨u ++ [a] ++ v, A.steps_trans (ht.insert_middle [a]).toSteps
          (A.steps_single (A.step_left (w := []) hq'))⟩
      refine ⟨⟨q', hreach⟩, hq', fun q'' hq'' ↦ Subtype.ext (huniq q''.1 hq'')⟩

/-! ### Equivalences for `Is2detLIN` and Complementation -/

/-- Over any alphabet `T` (including unary or empty alphabets), `Is2detLIN` is equivalent
to acceptance by a finite complete one-head deterministic linear automaton (`main.tex:244`). -/
theorem is2detLIN_iff_completeOneHead {L : Language T} :
    Is2detLIN L ↔
      ∃ (Q : Type) (_ : Fintype Q) (A : LinearAutomaton Q T),
        A.IsCompleteOneHead ∧ A.language = L := by
  rw [is2detLIN_iff]
  constructor
  · rintro ⟨Q, hfin, A, hdet, rfl⟩
    exact ⟨Option Q, inferInstance, A.completeWithSink,
      A.isCompleteOneHead_completeWithSink, hdet.language_completeWithSink⟩
  · rintro ⟨Q, hfin, A, hcomp, rfl⟩
    exact ⟨Q, hfin, A, hcomp.isOneHeadDeterministic, rfl⟩

/-- `Is2detLIN` is equivalent to acceptance by a finite, complete, one-head deterministic
linear automaton whose states are all reachable (`main.tex:199,244`). -/
theorem is2detLIN_iff_completeOneHead_reachable {L : Language T} :
    Is2detLIN L ↔
      ∃ (Q : Type) (_ : Fintype Q) (A : LinearAutomaton Q T),
        A.IsCompleteOneHead ∧ A.AllStatesReachable ∧ A.language = L := by
  classical
  constructor
  · intro h
    obtain ⟨Q, hfin, A, hcomp, rfl⟩ := is2detLIN_iff_completeOneHead.mp h
    exact ⟨_, inferInstance, A.reachableRestriction, hcomp.reachableRestriction,
      A.allStatesReachable_reachableRestriction, A.language_reachableRestriction⟩
  · rintro ⟨Q, hfin, A, hcomp, _, rfl⟩
    exact is2detLIN_iff_completeOneHead.mpr ⟨Q, hfin, A, hcomp, rfl⟩

/-- Over any alphabet `T` (including unary alphabets), `Is2detLIN` is also equivalent to
acceptance by a finite step-deterministic linear automaton (`main.tex:201-203`). -/
theorem is2detLIN_iff_stepDeterministic {L : Language T} :
    Is2detLIN L ↔
      ∃ (Q : Type) (_ : Fintype Q) (A : LinearAutomaton Q T),
        A.IsStepDeterministic ∧ A.language = L := by
  classical
  rw [is2detLIN_iff]
  constructor
  · rintro ⟨Q, hfin, A, hdet, rfl⟩
    exact ⟨Q, hfin, A, hdet.isStepDeterministic, rfl⟩
  · rintro ⟨Q, hfin, A, hdet, rfl⟩
    by_cases hnt : Nontrivial T
    · exact ⟨Q, hfin, A, (isStepDeterministic_iff_isOneHeadDeterministic A).mp hdet, rfl⟩
    · have hsub : Subsingleton T := not_nontrivial_iff_subsingleton.mp hnt
      rw [isStepDeterministic_iff] at hdet
      let B : LinearAutomaton Q T :=
        { start := A.start
          stepLeft := A.stepLeft
          stepRight := fun q a ↦ if ∀ b : T, A.stepLeft q b = ∅ then A.stepRight q a else ∅
          accept := A.accept }
      have hstep_eq : ∀ c₁ c₂, B.Step c₁ c₂ ↔ A.Step c₁ c₂ := by
        intro ⟨q, w⟩ ⟨q', w'⟩
        rw [step_iff, step_iff]
        constructor
        · rintro (⟨a, hw, hmem⟩ | ⟨a, hw, hmem⟩)
          · exact Or.inl ⟨a, hw, hmem⟩
          · dsimp only [B] at hmem
            split_ifs at hmem with hL
            · exact Or.inr ⟨a, hw, hmem⟩
            · simp at hmem
        · rintro (⟨a, hw, hmem⟩ | ⟨a, hw, hmem⟩)
          · exact Or.inl ⟨a, hw, hmem⟩
          · by_cases hL : ∀ b : T, A.stepLeft q b = ∅
            · exact Or.inr ⟨a, hw, by dsimp only [B]; split_ifs; exact hmem⟩
            · push Not at hL
              obtain ⟨b, hb⟩ := hL
              obtain ⟨q₁, hq₁⟩ := hb
              have hba : b = a := Subsingleton.elim b a
              rw [hba] at hq₁
              have hlen : w.length = w'.length + 1 := by simp [hw]
              cases w with
              | nil => simp at hlen
              | cons c ws =>
                have hcb : c = a := Subsingleton.elim c a
                subst c
                have hws : ws = w' := List.ext_getElem (by simpa using hlen)
                  (fun _ _ _ ↦ Subsingleton.elim _ _)
                subst hws
                have hqeq := (Prod.mk.inj
                  (hdet q (a :: ws) (q₁, ws) (q', ws)
                    (A.step_left hq₁) ((A.step_iff).mpr (Or.inr ⟨a, hw, hmem⟩)))).1
                subst hqeq
                exact Or.inl ⟨a, rfl, hq₁⟩
      have hBdet : B.IsOneHeadDeterministic := by
        rw [isOneHeadDeterministic_iff]
        intro q
        by_cases hL : ∀ b : T, A.stepLeft q b = ∅
        · left
          refine ⟨hL, fun a q₁ hq₁ q₂ hq₂ ↦ ?_⟩
          dsimp only [B] at hq₁ hq₂
          split_ifs at hq₁ hq₂
          exact (Prod.mk.inj (hdet q [a] (q₁, []) (q₂, [])
            (by simpa using A.step_right (w := []) hq₁)
            (by simpa using A.step_right (w := []) hq₂))).1
        · right
          refine ⟨fun a ↦ by dsimp only [B]; split_ifs; rfl, fun a q₁ hq₁ q₂ hq₂ ↦ ?_⟩
          exact (Prod.mk.inj (hdet q [a] (q₁, []) (q₂, [])
            (A.step_left hq₁) (A.step_left hq₂))).1
      have hBlang : B.language = A.language := by
        ext w
        rw [mem_language_iff, mem_language_iff]
        simp only [B, steps_congr hstep_eq]
      exact ⟨Q, hfin, B, hBdet, hBlang⟩

/-- Complementing accepting states preserves complete one-head determinism. -/
theorem IsCompleteOneHead.compl {A : LinearAutomaton Q T} (h : A.IsCompleteOneHead) :
    A.compl.IsCompleteOneHead := by
  rw [isCompleteOneHead_iff] at h ⊢
  exact h

/-- For a complete one-head deterministic linear automaton `A`, complementing the accepting
states yields the complement language `A.languageᶜ` (`main.tex:759-760`). -/
theorem IsCompleteOneHead.language_compl {A : LinearAutomaton Q T} (h : A.IsCompleteOneHead) :
    A.compl.language = A.languageᶜ := by
  ext w
  have hcomp := (isComplete_iff A).mp h.isComplete
  obtain ⟨q, hq⟩ := hcomp w
  have hdet := h.isStepDeterministic
  change w ∈ A.compl.language ↔ w ∉ A.language
  rw [mem_language_iff, mem_language_iff]
  simp only [compl_start, compl_accept, Set.mem_compl_iff, steps_compl_iff]
  constructor
  · rintro ⟨q', hq'acc, hq'steps⟩ ⟨q'', hq''acc, hq''steps⟩
    have : q' = q'' := hdet.final_state_unique hq'steps hq''steps
    subst this
    exact hq'acc hq''acc
  · intro hnot
    refine ⟨q, ?_, hq⟩
    intro hacc
    exact hnot ⟨q, hacc, hq⟩

/-- Closure of `2detLIN` under complement (`main.tex:755-762`). -/
theorem is2detLIN_compl {L : Language T} (h : Is2detLIN L) : Is2detLIN Lᶜ := by
  obtain ⟨Q, hfin, A, hcomp, rfl⟩ := is2detLIN_iff_completeOneHead.mp h
  exact is2detLIN_iff_completeOneHead.mpr ⟨Q, hfin, A.compl, hcomp.compl, hcomp.language_compl⟩

end LinearAutomaton

end Papers.arxiv_2507_15316

end
