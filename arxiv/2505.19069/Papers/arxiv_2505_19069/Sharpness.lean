module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sebastian Stock, Michael Leuschel, Atif
   Mashkoor, "Failure divergence refinement for Event-B", arXiv:2505.19069,
   https://arxiv.org/abs/2505.19069. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_19069.Defs

/-!
# Failure Divergence Refinement for Event-B: Sharpness Witnesses

This module proves sharpness of the standing hypotheses in Propositions 1 and 2 of:

* Sebastian Stock, Michael Leuschel, and Atif Mashkoor,
  *Failure divergence refinement for Event-B*, `arXiv:2505.19069`, Sections 3–4.

## Main results

- `sharpness_divergence_free`: Sharpness of `C.divergence r.newEvents = ∅` in Propositions 1 and 2.
- `sharpness_finite_concrete`: Sharpness of `Finite S_C` in Propositions 1 and 2.
- `sharpness_concrete_init_nonempty`: Sharpness of `C.init.Nonempty` in Proposition 2.
- `sharpness_finite_abstract_infTraces`: Sharpness of `Finite S_A` for reverse infinite-trace
  inclusion under `TraceDivergenceRefines`.

All declarations are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

public section

namespace Papers.arxiv_2505_19069

open Cslib

/-! ## Sharpness of Remaining Hypotheses in Propositions 1 and 2 -/

/-- Events `{tau, act}` used for sharpness counterexamples (`tau ∈ 𝒩_C`, `act ↦ ()`). -/
inductive SkipActEvent : Type
  | tau
  | act
  deriving DecidableEq

/-- Event mapping sending `tau` to `skip` (`none`) and `act` to `()`. -/
def skipActMapping : EventMapping SkipActEvent Unit where
  eventMap e := match e with | .tau => none | .act => some ()
  surjective _ := ⟨.act, rfl⟩

/-- Abstract 2-state machine with a single transition `0 -()-> 1`. -/
def unitStepAbstract : Machine (Fin 2) Unit where
  Tr s _ s' := s.1 = 0 ∧ s'.1 = 1
  init := {⟨0, by omega⟩}

/-- `unitStepAbstract` is event deterministic. -/
private theorem unitStepAbstract_eventDeterministic : unitStepAbstract.EventDeterministic := by
  have hdet : unitStepAbstract.toLTS.Deterministic := by
    constructor
    intro s _ s₁ s₂ h₁ h₂
    exact Fin.ext (by rw [h₁.2, h₂.2])
  exact Machine.eventDeterministic_of_deterministic hdet Set.subsingleton_singleton

/-- **Sharpness of `divergence_C = ∅`** in Propositions 1 and 2: a 1-state concrete machine with a
`skip` self-loop satisfies `FailureRefines`, `TraceRefines`, `Finite S_C`, `C.init.Nonempty`, and
`A.EventDeterministic`, yet violates both Proposition 1 (no stable-ending trace in `Π`) and
Proposition 2 (`[()] ∈ traces(A) \ τ(traces(C))`). -/
theorem sharpness_divergence_free :
    ∃ (C : Machine Unit SkipActEvent),
      C.init.Nonempty ∧
      unitStepAbstract.EventDeterministic ∧
      TraceRefines skipActMapping unitStepAbstract C ∧
      FailureRefines skipActMapping unitStepAbstract C ∧
      C.divergence skipActMapping.newEvents ≠ ∅ ∧
      ({ π ∈ C.traces | skipActMapping.concealRename π = [] }.Nonempty ∧
        ¬ ∃ π ∈ { π ∈ C.traces | skipActMapping.concealRename π = [] },
            ∃ s₀ ∈ C.init, ∃ s, C.MTr s₀ π s ∧ s ∈ C.stable skipActMapping.newEvents) ∧
      ¬ (unitStepAbstract.traces ⊆ skipActMapping.concealRenameSet C.traces) := by
  let C : Machine Unit SkipActEvent :=
    { Tr := fun _ e _ ↦ e = .tau
      init := {()} }
  have hno_stab : ∀ s : Unit, s ∉ C.stable skipActMapping.newEvents := by
    intro s hstab
    rw [C.mem_stable_iff] at hstab
    exact hstab .tau ((skipActMapping.mem_newEvents_iff _).mpr rfl) () rfl
  have honly_tau : ∀ s₀ π s, C.MTr s₀ π s → ∀ e ∈ π, e ∈ skipActMapping.newEvents := by
    intro s₀ π s hmtr
    induction hmtr with
    | refl => intro _ h; exact absurd h List.not_mem_nil
    | stepL htr _ ih =>
      intro e he
      rcases List.mem_cons.mp he with rfl | htl
      · have htau : e = .tau := htr
        rw [htau]
        exact (skipActMapping.mem_newEvents_iff _).mpr rfl
      · exact ih e htl
  refine ⟨C, ⟨(), rfl⟩, unitStepAbstract_eventDeterministic, ?_, ?_, ?_, ⟨?_, ?_⟩, ?_⟩
  · rw [traceRefines_iff]
    intro π hπ
    rw [C.mem_traces_iff] at hπ
    obtain ⟨s₀, _, s, hmtr⟩ := hπ
    rw [skipActMapping.concealRename_eq_nil_of_mem_newEvents (honly_tau s₀ π s hmtr)]
    exact Machine.nil_mem_traces ⟨⟨0, by omega⟩, rfl⟩
  · rw [failureRefines_iff]
    intro σ X hfail
    rw [C.mem_failures_iff] at hfail
    obtain ⟨_, _, s, _, hstab, _⟩ := hfail
    exact absurd hstab (hno_stab s)
  · intro hemp
    have hmem : () ∈ C.divergence skipActMapping.newEvents :=
      (C.mem_divergence_iff _ _).mpr
        ⟨[.tau], List.cons_ne_nil _ _,
          fun e he ↦ by
            simp only [List.mem_singleton] at he
            exact he ▸ (skipActMapping.mem_newEvents_iff _).mpr rfl,
          LTS.MTr.single _ rfl⟩
    rw [hemp] at hmem
    exact hmem
  · exact ⟨[], (C.mem_traces_iff _).mpr ⟨(), rfl, (), .refl⟩, skipActMapping.concealRename_nil⟩
  · rintro ⟨_, _, _, _, s, _, hstab⟩
    exact hno_stab s hstab
  · intro hsub
    have hunit : [()] ∈ unitStepAbstract.traces :=
      (unitStepAbstract.mem_traces_iff _).mpr
        ⟨⟨0, by omega⟩, rfl, ⟨1, by omega⟩, LTS.MTr.single _ ⟨rfl, rfl⟩⟩
    have hmem := (skipActMapping.mem_concealRenameSet_iff _ _).mp (hsub hunit)
    obtain ⟨π, hπ, hτ⟩ := hmem
    rw [C.mem_traces_iff] at hπ
    obtain ⟨s₀, _, s, hmtr⟩ := hπ
    rw [skipActMapping.concealRename_eq_nil_of_mem_newEvents (honly_tau s₀ π s hmtr)] at hτ
    cases hτ

/-- **Sharpness of `Finite S_C`** in Propositions 1 and 2: an infinite-state concrete machine on
`ℕ` with `n -tau-> n + 1` has `divergence_C = ∅`, satisfies `FailureDivergenceRefines` and
`TraceDivergenceRefines` against `unitStepAbstract`, yet violates both Proposition 1 and
Proposition 2. -/
theorem sharpness_finite_concrete :
    ∃ (C : Machine ℕ SkipActEvent),
      C.init.Nonempty ∧
      unitStepAbstract.EventDeterministic ∧
      TraceDivergenceRefines skipActMapping unitStepAbstract C ∧
      FailureDivergenceRefines skipActMapping unitStepAbstract C ∧
      ({ π ∈ C.traces | skipActMapping.concealRename π = [] }.Nonempty ∧
        ¬ ∃ π ∈ { π ∈ C.traces | skipActMapping.concealRename π = [] },
            ∃ s₀ ∈ C.init, ∃ s, C.MTr s₀ π s ∧ s ∈ C.stable skipActMapping.newEvents) ∧
      ¬ (unitStepAbstract.traces ⊆ skipActMapping.concealRenameSet C.traces) := by
  let C : Machine ℕ SkipActEvent :=
    { Tr := fun n e m ↦ e = .tau ∧ m = n + 1
      init := {0} }
  have hno_stab : ∀ n : ℕ, n ∉ C.stable skipActMapping.newEvents := by
    intro n hstab
    rw [C.mem_stable_iff] at hstab
    exact hstab .tau ((skipActMapping.mem_newEvents_iff _).mpr rfl) (n + 1) ⟨rfl, rfl⟩
  have hmtr_add : ∀ n π m, C.MTr n π m →
      m = n + π.length ∧ ∀ e ∈ π, e ∈ skipActMapping.newEvents := by
    intro n π m hmtr
    induction hmtr with
    | refl => exact ⟨by simp, fun _ h ↦ absurd h List.not_mem_nil⟩
    | stepL htr _ ih =>
      refine ⟨by simp [ih.1, htr.2]; omega, ?_⟩
      intro e he
      rcases List.mem_cons.mp he with rfl | htl
      · have htau : e = .tau := htr.1
        rw [htau]
        exact (skipActMapping.mem_newEvents_iff _).mpr rfl
      · exact ih.2 e htl
  have hdiv : C.divergence skipActMapping.newEvents = ∅ := by
    ext n
    simp only [Set.mem_empty_iff_false, iff_false]
    intro hd
    rw [C.mem_divergence_iff] at hd
    obtain ⟨σ, hne, _, hmtr⟩ := hd
    have hlen : 0 < σ.length := List.length_pos_of_ne_nil hne
    have hadd := (hmtr_add n σ n hmtr).1
    omega
  have htr_ref : TraceRefines skipActMapping unitStepAbstract C := by
    rw [traceRefines_iff]
    intro π hπ
    rw [C.mem_traces_iff] at hπ
    obtain ⟨s₀, _, s, hmtr⟩ := hπ
    rw [skipActMapping.concealRename_eq_nil_of_mem_newEvents (hmtr_add s₀ π s hmtr).2]
    exact Machine.nil_mem_traces ⟨⟨0, by omega⟩, rfl⟩
  have hfail_ref : FailureRefines skipActMapping unitStepAbstract C := by
    rw [failureRefines_iff]
    intro σ X hfail
    rw [C.mem_failures_iff] at hfail
    obtain ⟨_, _, s, _, hstab, _⟩ := hfail
    exact absurd hstab (hno_stab s)
  refine ⟨C, ⟨0, rfl⟩, unitStepAbstract_eventDeterministic,
    (traceDivergenceRefines_iff _ _ _).mpr ⟨htr_ref, hdiv⟩,
    (failureDivergenceRefines_iff _ _ _).mpr ⟨hfail_ref, hdiv⟩,
    ⟨⟨[], (C.mem_traces_iff _).mpr ⟨0, rfl, 0, .refl⟩, skipActMapping.concealRename_nil⟩, ?_⟩,
    ?_⟩
  · rintro ⟨_, _, _, _, s, _, hstab⟩
    exact hno_stab s hstab
  · intro hsub
    have hunit : [()] ∈ unitStepAbstract.traces :=
      (unitStepAbstract.mem_traces_iff _).mpr
        ⟨⟨0, by omega⟩, rfl, ⟨1, by omega⟩, LTS.MTr.single _ ⟨rfl, rfl⟩⟩
    have hmem := (skipActMapping.mem_concealRenameSet_iff _ _).mp (hsub hunit)
    obtain ⟨π, hπ, hτ⟩ := hmem
    rw [C.mem_traces_iff] at hπ
    obtain ⟨s₀, _, s, hmtr⟩ := hπ
    rw [skipActMapping.concealRename_eq_nil_of_mem_newEvents (hmtr_add s₀ π s hmtr).2] at hτ
    cases hτ

/-- **Sharpness of `C.init.Nonempty`** in Proposition 2: a finite concrete machine with empty
initial set satisfies `FailureDivergenceRefines` vacuously while failing `traces(A) ⊆ τ(traces(C))`.
-/
theorem sharpness_concrete_init_nonempty :
    ∃ (C : Machine Unit Unit),
      unitStepAbstract.EventDeterministic ∧
      FailureDivergenceRefines (EventMapping.id Unit) unitStepAbstract C ∧
      ¬ (unitStepAbstract.traces ⊆ (EventMapping.id Unit).concealRenameSet C.traces) := by
  let C : Machine Unit Unit := { Tr := fun _ _ _ ↦ False, init := ∅ }
  refine ⟨C, unitStepAbstract_eventDeterministic, ?_, ?_⟩
  · rw [failureDivergenceRefines_iff]
    refine ⟨?_, by rw [EventMapping.newEvents_id, C.divergence_empty]⟩
    rw [failureRefines_iff]
    intro σ X hfail
    rw [C.mem_failures_iff] at hfail
    obtain ⟨_, hs₀, _⟩ := hfail
    exact hs₀.elim
  · intro hsub
    have hnil : [] ∈ unitStepAbstract.traces := Machine.nil_mem_traces ⟨⟨0, by omega⟩, rfl⟩
    have hmem := ((EventMapping.id Unit).mem_concealRenameSet_iff _ _).mp (hsub hnil)
    obtain ⟨π, hπ, _⟩ := hmem
    rw [C.mem_traces_iff] at hπ
    obtain ⟨_, hs₀, _⟩ := hπ
    exact hs₀.elim

/-- **Sharpness of `Finite S_A`** for reverse infinite-trace inclusion under
`TraceDivergenceRefines`: an infinite-state abstract machine with disjoint finite chains of every
length `n : ℕ` admits every finite trace `()^n` (so `A ⊑_td C` for the 1-state `()`-loop `C`),
yet `A` has no infinite trace. -/
theorem sharpness_finite_abstract_infTraces :
    ∃ (A : Machine (ℕ × ℕ) Unit) (C : Machine Unit Unit),
      TraceDivergenceRefines (EventMapping.id Unit) A C ∧
      ¬ ((EventMapping.id Unit).concealRenameInfSet C.infTraces ⊆ A.infTraces) := by
  let A : Machine (ℕ × ℕ) Unit :=
    { Tr := fun p _ q ↦ p.1 = q.1 ∧ p.2 = q.2 + 1
      init := { p | p.2 = p.1 } }
  let C : Machine Unit Unit :=
    { Tr := fun _ _ _ ↦ True
      init := {()} }
  have hreach : ∀ n k, A.MTr (n, k) (List.replicate k ()) (n, 0) := by
    intro n k
    induction k with
    | zero => exact .refl
    | succ k ih =>
      exact LTS.MTr.stepL (s2 := (n, k)) ⟨rfl, rfl⟩ ih
  have hlist_rep : ∀ σ : List Unit, σ = List.replicate σ.length () := by
    intro σ
    induction σ with
    | nil => rfl
    | cons u us ih =>
      cases u
      simp only [List.length_cons, List.replicate_succ]
      exact congrArg (List.cons ()) ih
  refine ⟨A, C, ?_, ?_⟩
  · rw [traceDivergenceRefines_iff]
    refine ⟨?_, by rw [EventMapping.newEvents_id, C.divergence_empty]⟩
    rw [traceRefines_iff]
    intro π _
    rw [EventMapping.concealRename_id, A.mem_traces_iff]
    refine ⟨(π.length, π.length), rfl, (π.length, 0), ?_⟩
    have hrep := hlist_rep π
    have hmtr := hreach π.length π.length
    rwa [← hrep] at hmtr
  · intro hsub
    have hc : ωSequence.const () ∈ C.infTraces :=
      (C.mem_infTraces_iff _).mpr ⟨ωSequence.const (), rfl, fun _ ↦ trivial⟩
    have hrel : (EventMapping.id Unit).ConcealRenameInf (ωSequence.const ()) (ωSequence.const ()) :=
      ((EventMapping.id Unit).concealRenameInf_iff _ _).mpr
        ⟨id, strictMono_id, fun _ ↦ EventMapping.eventMap_id _,
          fun k hk ↦ absurd rfl (hk k)⟩
    have hmem : ωSequence.const () ∈ A.infTraces :=
      hsub (((EventMapping.id Unit).mem_concealRenameInfSet_iff _ _).mpr
        ⟨ωSequence.const (), hc, hrel⟩)
    rw [A.mem_infTraces_iff] at hmem
    obtain ⟨ss, _, hexec⟩ := hmem
    have hdec : ∀ k, (ss 0).2 = (ss k).2 + k := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        have htr := (hexec k).2
        omega
    have hbad := hdec ((ss 0).2 + 1)
    omega

end Papers.arxiv_2505_19069
