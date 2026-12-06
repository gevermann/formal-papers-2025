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

public import Cslib.Foundations.Data.OmegaSequence.Flatten
public import Cslib.Foundations.Data.OmegaSequence.Init
public import Cslib.Foundations.Semantics.LTS.Basic
public import Cslib.Foundations.Semantics.LTS.OmegaExecution
import Mathlib.Data.List.Basic
import Mathlib.Data.Set.Basic
import Mathlib.Data.Set.Image
import Mathlib.Tactic.Push

/-!
# Failure Divergence Refinement for Event-B: Core Definitions

This module formalizes the foundational definitions of Event-B state spaces, event refinement
mappings, concealment and renaming on finite and infinite traces, enabled/refused events,
stable states, failure traces, abstract refusal translation, divergence, trace/failure/divergence
refinement, and event determinism from:

* Sebastian Stock, Michael Leuschel, and Atif Mashkoor,
  *Failure divergence refinement for Event-B*, `arXiv:2505.19069`, Sections 2–4.

An Event-B machine state space is built directly on top of `Cslib.LTS` by equipping a labelled
transition system `(S, E, Tr)` with a set of initial states `init : Set S`, reusing `Cslib.LTS.MTr`,
`Cslib.LTS.traces`, `Cslib.LTS.outgoingLabels`, `Cslib.LTS.Deterministic`, `Cslib.ωSequence`, and
`Cslib.LTS.OmegaExecution`.

## Main definitions

- `Machine`: State space `(S, E, δ, I)` of an Event-B machine (`def:machine`, `main.tex:258-266`).
- `EventMapping`: Refinement event mapping `(𝒩_C, ψ_{C,A})` with surjective
  `ψ_{C,A} : E_C \ 𝒩_C ↠ E_A` (`def:ref`, `main.tex:293-305`).
- `Machine.traces`: Set of finite traces starting from `M.init` (`eq:trace`, `main.tex:322-334`).
- `EventMapping.concealRename`, `EventMapping.concealRenameSet`: Concealment and renaming operator
  `τ_{C,A}` on finite traces and trace sets (`def:renaming`, `main.tex:358-370`).
- `TraceRefines`: Trace refinement `A ⊑_t C` (`def:trace_ref`, `main.tex:373-376`).
- `Machine.enabled`, `Machine.refusal`: Enabled and refused events at a state
  (`eq:definition_enabled`, `main.tex:401-406`).
- `Machine.stable`: Stable states having no outgoing new (`skip`-refining) events
  (`eq:definition_stable`, `main.tex:412-420`).
- `Machine.failures`: Failure traces `(σ, X)` ending in a stable state
  (`eq:definition_failure`, `main.tex:423-425`).
- `EventMapping.absRefusal`: Abstract refusal operator `AbsRefusal(X)`
  (`def:absRefusals`, `main.tex:439-443`).
- `FailureRefines`: Failure trace refinement `A ⊑_f C`
  (`def:failure_trace_ref`, `main.tex:446-448`).
- `Machine.divergence`, `TraceDivergenceRefines`, `FailureDivergenceRefines`: Divergent states
  (nonempty `skip`-refining loops), `A ⊑_td C`, and `A ⊑_fd C`
  (`eq:definition_convergent`, `main.tex:466-476`).
- `Machine.EventDeterministic`: Event determinism of an Event-B machine
  (`def:evdet`, `main.tex:628-631`).
- `Machine.infTraces`, `EventMapping.ConcealRenameInf`, `EventMapping.concealRenameInfSet`:
  Infinite traces `traces(M)_Δ` (`def:infi_traces`, `main.tex:641-647`) and infinite concealment
  and renaming (`def:prop:mainProp`, `main.tex:651-657`).

All declarations are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

public section

namespace Papers.arxiv_2505_19069

open Cslib

universe u v w z

/-! ## Event-B Machine State Spaces -/

/-- State space `(S, E, δ, I)` of an Event-B machine (`def:machine`, `main.tex:258-266`),
represented as a `Cslib.LTS S E` equipped with a set of initial states `init : Set S`.
The transition relation `(s ↦ s') ∈ δ(e)` is `M.Tr s e s'`. -/
@[ext]
structure Machine (S : Type u) (E : Type v) extends LTS S E where
  /-- The set `I ⊆ S` of initial states of the machine. -/
  init : Set S

namespace Machine

variable {S : Type u} {E : Type v}

/-- The set of finite traces `traces(M)` starting from an initial state of `M`
(`eq:trace`, `main.tex:322-334`). -/
def traces (M : Machine S E) : Set (List E) :=
  { σ | ∃ s₀ ∈ M.init, σ ∈ M.toLTS.traces s₀ }

/-- Characterization of membership in `Machine.traces` via `Cslib.LTS.MTr`. -/
theorem mem_traces_iff (M : Machine S E) (σ : List E) :
    σ ∈ M.traces ↔ ∃ s₀ ∈ M.init, ∃ s, M.MTr s₀ σ s :=
  Iff.rfl

/-- The empty trace belongs to `M.traces` whenever `M.init` is nonempty. -/
theorem nil_mem_traces {M : Machine S E} (h : M.init.Nonempty) : [] ∈ M.traces := by
  obtain ⟨s₀, hs₀⟩ := h
  exact ⟨s₀, hs₀, s₀, .refl⟩

/-- `M.traces` is prefix-closed with respect to list append. -/
theorem mem_traces_of_append_mem {M : Machine S E} {σ₁ σ₂ : List E}
    (h : σ₁ ++ σ₂ ∈ M.traces) : σ₁ ∈ M.traces := by
  obtain ⟨s₀, hs₀, s₂, hmtr⟩ := h
  obtain ⟨s₁, hmtr₁, _⟩ := hmtr.split
  exact ⟨s₀, hs₀, s₁, hmtr₁⟩

/-- Enabled events `enabled(s)` at state `s` (`eq:definition_enabled`, `main.tex:401-406`),
directly reusing `Cslib.LTS.outgoingLabels`. -/
def enabled (M : Machine S E) (s : S) : Set E :=
  M.toLTS.outgoingLabels s

/-- Characterization of membership in `Machine.enabled`. -/
theorem mem_enabled_iff (M : Machine S E) (s : S) (e : E) :
    e ∈ M.enabled s ↔ ∃ s', M.Tr s e s' :=
  Iff.rfl

/-- Refused events `refusal(s) = E \ enabled(s)` at state `s`
(`eq:definition_enabled`, `main.tex:401-406`). -/
def refusal (M : Machine S E) (s : S) : Set E :=
  (M.enabled s)ᶜ

/-- Characterization of membership in `Machine.refusal`. -/
theorem mem_refusal_iff (M : Machine S E) (s : S) (e : E) :
    e ∈ M.refusal s ↔ ∀ s', ¬ M.Tr s e s' := by
  change (¬ ∃ s', M.Tr s e s') ↔ _
  push Not
  rfl

/-- An event is not refused at `s` iff it is enabled at `s`. -/
@[simp]
theorem not_mem_refusal_iff (M : Machine S E) (s : S) (e : E) :
    e ∉ M.refusal s ↔ e ∈ M.enabled s :=
  not_not

/-- Complement of `refusal` recovers `enabled`. -/
@[simp]
theorem compl_refusal (M : Machine S E) (s : S) :
    (M.refusal s)ᶜ = M.enabled s :=
  compl_compl (M.enabled s)

/-- The set `stable_C` of stable states with respect to new (`skip`-refining) events `newEvents`
(`eq:definition_stable`, `main.tex:412-420`): states with no outgoing transition labelled by an
event in `newEvents`. -/
def stable (M : Machine S E) (newEvents : Set E) : Set S :=
  { s | ∀ e ∈ newEvents, e ∉ M.enabled s }

/-- Characterization of membership in `Machine.stable`. -/
theorem mem_stable_iff (M : Machine S E) (newEvents : Set E) (s : S) :
    s ∈ M.stable newEvents ↔ ∀ e ∈ newEvents, ∀ s', ¬ M.Tr s e s' := by
  simp only [stable, Set.mem_ofPred_eq, mem_enabled_iff, not_exists]

/-- When a machine introduces no new events (`newEvents = ∅`), every state is stable
(`main.tex:419`). -/
@[simp]
theorem stable_empty (M : Machine S E) : M.stable ∅ = Set.univ := by
  ext s
  simp [mem_stable_iff]

/-- Every state is stable when `newEvents = ∅`. -/
theorem mem_stable_empty (M : Machine S E) (s : S) : s ∈ M.stable ∅ := by
  simp

/-- A stable state refuses every new (`skip`-refining) event. -/
theorem newEvents_subset_refusal_of_stable {M : Machine S E} {newEvents : Set E} {s : S}
    (hs : s ∈ M.stable newEvents) : newEvents ⊆ M.refusal s :=
  fun _ he ↦ hs _ he

/-- The set `failure(M)` of failure traces of `M` relative to new events `newEvents`
(`eq:definition_failure`, `main.tex:423-425`): pairs `(σ, X)` for which there is an execution
from an initial state along `σ` ending in a stable state `s` with `X = refusal(s)`. -/
def failures (M : Machine S E) (newEvents : Set E) : Set (List E × Set E) :=
  { p | ∃ s₀ ∈ M.init, ∃ s, M.MTr s₀ p.1 s ∧ s ∈ M.stable newEvents ∧ p.2 = M.refusal s }

/-- Characterization of membership in `Machine.failures`. -/
theorem mem_failures_iff (M : Machine S E) (newEvents : Set E) (σ : List E) (X : Set E) :
    (σ, X) ∈ M.failures newEvents ↔
      ∃ s₀ ∈ M.init, ∃ s, M.MTr s₀ σ s ∧ s ∈ M.stable newEvents ∧ X = M.refusal s :=
  Iff.rfl

/-- Characterization of failure traces for a non-refining (abstract) machine where
`newEvents = ∅`. -/
theorem mem_failures_empty_iff (M : Machine S E) (σ : List E) (X : Set E) :
    (σ, X) ∈ M.failures ∅ ↔ ∃ s₀ ∈ M.init, ∃ s, M.MTr s₀ σ s ∧ X = M.refusal s := by
  simp [mem_failures_iff]

/-- The trace component of any failure trace belongs to `M.traces`. -/
theorem mem_traces_of_mem_failures {M : Machine S E} {newEvents : Set E}
    {σ : List E} {X : Set E} (h : (σ, X) ∈ M.failures newEvents) : σ ∈ M.traces := by
  obtain ⟨s₀, hs₀, s, hmtr, _, _⟩ := h
  exact ⟨s₀, hs₀, s, hmtr⟩

/-- The set `divergence_C` of divergent states of `M` relative to new events `newEvents`
(`eq:definition_convergent`, `main.tex:466-476`): states admitting a nonempty cycle of
transitions labelled exclusively by events in `newEvents`. -/
def divergence (M : Machine S E) (newEvents : Set E) : Set S :=
  { s | ∃ σ : List E, σ ≠ [] ∧ (∀ e ∈ σ, e ∈ newEvents) ∧ M.MTr s σ s }

/-- Characterization of membership in `Machine.divergence`. -/
theorem mem_divergence_iff (M : Machine S E) (newEvents : Set E) (s : S) :
    s ∈ M.divergence newEvents ↔
      ∃ σ : List E, σ ≠ [] ∧ (∀ e ∈ σ, e ∈ newEvents) ∧ M.MTr s σ s :=
  Iff.rfl

/-- Every divergent state is unstable. -/
theorem not_stable_of_mem_divergence {M : Machine S E} {newEvents : Set E} {s : S}
    (hd : s ∈ M.divergence newEvents) : s ∉ M.stable newEvents := by
  obtain ⟨σ, hne, hmem, hmtr⟩ := hd
  cases σ with
  | nil => exact absurd rfl hne
  | cons e es =>
    rw [LTS.MTr.cons_iff] at hmtr
    obtain ⟨s', htr, _⟩ := hmtr
    intro hstab
    exact hstab e (hmem e List.mem_cons_self) ⟨s', htr⟩

/-- When `newEvents = ∅`, no state is divergent. -/
@[simp]
theorem divergence_empty (M : Machine S E) : M.divergence ∅ = ∅ := by
  ext s
  simp only [mem_divergence_iff, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
  intro σ hne hmem _
  cases σ with
  | nil => exact hne rfl
  | cons e _ => exact hmem e List.mem_cons_self

/-- Under the literal Kleene-star reading `σ ∈ 𝒩_C*` (`main.tex:471`), allowing the empty
sequence `σ = []` makes every state trivially divergent (`M.MTr s [] s` holds for all `s`). -/
theorem divergence_star_eq_univ (M : Machine S E) (newEvents : Set E) :
    { s | ∃ σ : List E, (∀ e ∈ σ, e ∈ newEvents) ∧ M.MTr s σ s } = Set.univ :=
  Set.ext fun _ ↦
    ⟨fun _ ↦ trivial, fun _ ↦ ⟨[], fun _ h ↦ absurd h (List.not_mem_nil), .refl⟩⟩

/-- An Event-B machine `M` is **event deterministic** (`def:evdet`, `main.tex:628-631`) if
every trace `σ` determines a unique refusal set in `failure(M)` (taken with `newEvents = ∅`
for an abstract machine). -/
def EventDeterministic (M : Machine S E) : Prop :=
  ∀ σ X₁ X₂, (σ, X₁) ∈ M.failures ∅ → (σ, X₂) ∈ M.failures ∅ → X₁ = X₂

/-- Characterization of `Machine.EventDeterministic`. -/
theorem eventDeterministic_iff (M : Machine S E) :
    M.EventDeterministic ↔
      ∀ σ X₁ X₂, (σ, X₁) ∈ M.failures ∅ → (σ, X₂) ∈ M.failures ∅ → X₁ = X₂ :=
  Iff.rfl

/-- A deterministic machine (`Cslib.LTS.Deterministic`) with at most one initial state is
event deterministic (`main.tex:632`). -/
theorem eventDeterministic_of_deterministic {M : Machine S E} (hdet : M.toLTS.Deterministic)
    (hinit : M.init.Subsingleton) : M.EventDeterministic := by
  intro σ X₁ X₂ h₁ h₂
  obtain ⟨s₀, hs₀, s₁, hmtr₁, _, rfl⟩ := h₁
  obtain ⟨t₀, ht₀, s₂, hmtr₂, _, rfl⟩ := h₂
  have h0 : s₀ = t₀ := hinit hs₀ ht₀
  subst h0
  have hs : s₁ = s₂ := by
    let _ : M.toLTS.Deterministic := hdet
    exact LTS.Deterministic.eq_of_mTr hmtr₁ hmtr₂
  rw [hs]

/-- The set `traces(M)_Δ` of infinite traces of `M` starting from an initial state
(`def:infi_traces`, `main.tex:641-647`), defined via `Cslib.ωSequence` and
`Cslib.LTS.OmegaExecution`. -/
def infTraces (M : Machine S E) : Set (ωSequence E) :=
  { σ | ∃ ss : ωSequence S, ss 0 ∈ M.init ∧ M.toLTS.OmegaExecution ss σ }

/-- Characterization of membership in `Machine.infTraces`. -/
theorem mem_infTraces_iff (M : Machine S E) (σ : ωSequence E) :
    σ ∈ M.infTraces ↔ ∃ ss : ωSequence S, ss 0 ∈ M.init ∧ M.toLTS.OmegaExecution ss σ :=
  Iff.rfl

/-- Every finite prefix of an infinite trace of `M` is a finite trace of `M`. -/
theorem take_mem_traces_of_mem_infTraces {M : Machine S E} {σ : ωSequence E}
    (h : σ ∈ M.infTraces) (n : ℕ) : σ.take n ∈ M.traces := by
  obtain ⟨ss, hs₀, hexec⟩ := h
  have hmtr := hexec.extract_mTr (Nat.zero_le n)
  have htake : σ.extract 0 n = σ.take n := by
    simp [ωSequence.extract]
  rw [htake] at hmtr
  exact ⟨ss 0, hs₀, ss n, hmtr⟩

/-- Reachability from an initial state of `M`. -/
def CanReachInit (M : Machine S E) (s : S) : Prop :=
  ∃ s₀ ∈ M.init, M.toLTS.CanReach s₀ s

/-- Characterization of `CanReachInit`. -/
theorem canReachInit_iff (M : Machine S E) (s : S) :
    M.CanReachInit s ↔ ∃ s₀ ∈ M.init, ∃ σ, M.MTr s₀ σ s :=
  Iff.rfl

end Machine

/-! ## Event Refinement Mappings, Concealment, and Abstract Refusals -/

/-- Event refinement mapping `(𝒩_C, ψ_{C,A})` between concrete events `E_C` and abstract events
`E_A` (`def:ref`, `main.tex:293-305`):
- concrete events mapped to `none` form the set `𝒩_C` of new events refining invisible `skip`;
- concrete events mapped to `some a` refine the abstract event `ψ_{C,A}(e) = a`;
- `surjective` captures that `ψ_{C,A} : E_C \ 𝒩_C ↠ E_A` is a total surjection. -/
@[ext]
structure EventMapping (E_C : Type u) (E_A : Type v) where
  /-- Partial renaming function: `none` denotes a new (`skip`-refining) event in `𝒩_C`,
  and `some a` gives the refined abstract event `ψ_{C,A}(e) = a`. -/
  eventMap : E_C → Option E_A
  /-- Total surjectivity of `ψ_{C,A} : E_C \ 𝒩_C ↠ E_A`. -/
  surjective : ∀ a : E_A, ∃ e : E_C, eventMap e = some a

namespace EventMapping

variable {E_C : Type u} {E_A : Type v} {E_B : Type w}

/-- The identity event mapping with `𝒩_C = ∅` and `ψ = id`. -/
def id (E : Type u) : EventMapping E E where
  eventMap (e : E) := some e
  surjective (a : E) := ⟨a, rfl⟩

/-- Applying the identity event mapping yields `some e`. -/
@[simp]
theorem eventMap_id (e : E_C) : (EventMapping.id E_C).eventMap e = some e := by
  rfl

/-- The set `𝒩_C ⊆ E_C` of new events refining `skip` (`def:ref`, `main.tex:298`). -/
def newEvents (r : EventMapping E_C E_A) : Set E_C :=
  { e | r.eventMap e = none }

/-- The identity event mapping introduces no new (`skip`-refining) events. -/
@[simp]
theorem newEvents_id (E : Type u) : (EventMapping.id E).newEvents = ∅ := by
  ext e
  simp [newEvents, EventMapping.id]

/-- Characterization of membership in `EventMapping.newEvents`. -/
theorem mem_newEvents_iff (r : EventMapping E_C E_A) (e : E_C) :
    e ∈ r.newEvents ↔ r.eventMap e = none := by rfl

/-- An event is not a new event iff it maps to some abstract event. -/
theorem not_mem_newEvents_iff (r : EventMapping E_C E_A) (e : E_C) :
    e ∉ r.newEvents ↔ ∃ a, r.eventMap e = some a := by
  rw [r.mem_newEvents_iff]
  exact Option.ne_none_iff_exists'

/-- The total surjection `ψ_{C,A} : { e : E_C // e ∉ r.newEvents } → E_A`
(`def:ref`, `main.tex:302`). -/
def psi (r : EventMapping E_C E_A) (e : { e : E_C // e ∉ r.newEvents }) : E_A :=
  Option.get (r.eventMap e.1) (Option.isSome_iff_ne_none.mpr e.2)

/-- Applying `eventMap` to a non-new event yields `some (r.psi e)`. -/
@[simp]
theorem eventMap_coe_eq_some_psi (r : EventMapping E_C E_A)
    (e : { e : E_C // e ∉ r.newEvents }) :
    r.eventMap e.1 = some (r.psi e) := by
  change r.eventMap e.1 = some (Option.get (r.eventMap e.1) _)
  simp

/-- `r.psi` is surjective onto `E_A` (`def:ref`, `main.tex:302-303`). -/
theorem psi_surjective (r : EventMapping E_C E_A) : Function.Surjective r.psi := by
  intro a
  obtain ⟨e, he⟩ := r.surjective a
  have hne : e ∉ r.newEvents := by
    rw [mem_newEvents_iff, he]
    simp
  refine ⟨⟨e, hne⟩, ?_⟩
  have := r.eventMap_coe_eq_some_psi ⟨e, hne⟩
  rw [he] at this
  exact Option.some.inj this.symm

/-- Construct an `EventMapping` from an explicit set `N ⊆ E_C` and a total surjection
`ψ : { e // e ∉ N } → E_A`. -/
noncomputable def ofPartition (N : Set E_C) (ψ : { e : E_C // e ∉ N } → E_A)
    (hψ : Function.Surjective ψ) : EventMapping E_C E_A where
  eventMap e := by
    classical
    exact if h : e ∈ N then none else some (ψ ⟨e, h⟩)
  surjective a := by
    obtain ⟨⟨e, he⟩, rfl⟩ := hψ a
    refine ⟨e, ?_⟩
    simp [he]

/-- The new-event set of `ofPartition N ψ hψ` is `N`. -/
@[simp]
theorem newEvents_ofPartition (N : Set E_C) (ψ : { e : E_C // e ∉ N } → E_A)
    (hψ : Function.Surjective ψ) :
    (ofPartition N ψ hψ).newEvents = N := by
  ext e
  classical
  by_cases h : e ∈ N <;> simp [ofPartition, newEvents, h]

/-- The concealment and renaming operator `τ_{C,A}` on finite traces
(`def:renaming`, `main.tex:358-370`): removes events in `𝒩_C` and renames remaining events
by `ψ_{C,A}`. -/
def concealRename (r : EventMapping E_C E_A) (σ : List E_C) : List E_A :=
  σ.filterMap r.eventMap

/-- Clause 1 of `def:renaming` (`main.tex:363`): `τ_{C,A}(⟨⟩) = ⟨⟩`. -/
@[simp]
theorem concealRename_nil (r : EventMapping E_C E_A) :
    r.concealRename [] = [] := by rfl

/-- Clause 2 of `def:renaming` (`main.tex:364`): concealing a leading `skip`-refining event. -/
theorem concealRename_cons_new (r : EventMapping E_C E_A) {e : E_C} (he : e ∈ r.newEvents)
    (σ : List E_C) :
    r.concealRename (e :: σ) = r.concealRename σ := by
  simp [concealRename, (r.mem_newEvents_iff e).mp he]

/-- Clause 3 of `def:renaming` (`main.tex:365`): renaming a leading visible event. -/
theorem concealRename_cons_visible (r : EventMapping E_C E_A) {e : E_C} {a : E_A}
    (he : r.eventMap e = some a) (σ : List E_C) :
    r.concealRename (e :: σ) = a :: r.concealRename σ := by
  change List.filterMap r.eventMap (e :: σ) = a :: List.filterMap r.eventMap σ
  simp [he]

/-- `τ_{C,A}` distributes over trace concatenation. -/
@[simp]
theorem concealRename_append (r : EventMapping E_C E_A) (σ₁ σ₂ : List E_C) :
    r.concealRename (σ₁ ++ σ₂) = r.concealRename σ₁ ++ r.concealRename σ₂ :=
  List.filterMap_append (f := r.eventMap) (l := σ₁) (l' := σ₂)

/-- `τ_{C,A}` maps any trace consisting solely of `skip`-refining events to `[]`. -/
theorem concealRename_eq_nil_of_mem_newEvents (r : EventMapping E_C E_A) {ρ : List E_C}
    (hρ : ∀ e ∈ ρ, e ∈ r.newEvents) :
    r.concealRename ρ = [] := by
  induction ρ with
  | nil => rfl
  | cons e es ih =>
    rw [concealRename_cons_new r (hρ e List.mem_cons_self)]
    exact ih (fun x hx ↦ hρ x (List.mem_cons_of_mem e hx))

/-- `τ_{C,A}` on the identity event mapping is the identity on finite traces. -/
@[simp]
theorem concealRename_id (σ : List E_C) :
    (EventMapping.id E_C).concealRename σ = σ := by
  simp [EventMapping.id, concealRename]

/-- Lifting `τ_{C,A}` to a set of finite traces (`def:renaming`, `main.tex:369`). -/
def concealRenameSet (r : EventMapping E_C E_A) (T : Set (List E_C)) : Set (List E_A) :=
  r.concealRename '' T

/-- Characterization of membership in `concealRenameSet`. -/
theorem mem_concealRenameSet_iff (r : EventMapping E_C E_A) (T : Set (List E_C)) (σ : List E_A) :
    σ ∈ r.concealRenameSet T ↔ ∃ π ∈ T, r.concealRename π = σ := by rfl

/-- On the identity event mapping, `concealRenameSet` is the identity on trace sets. -/
@[simp]
theorem concealRenameSet_id (T : Set (List E_C)) :
    (EventMapping.id E_C).concealRenameSet T = T := by
  ext σ
  simp [mem_concealRenameSet_iff]

/-- Abstract refusal translation `AbsRefusal(X) = { y ∈ ψ_{C,A}[X] | ψ_{C,A}⁻¹[{y}] ⊆ X }`
(`def:absRefusals`, `main.tex:439-443`). -/
def absRefusal (r : EventMapping E_C E_A) (X : Set E_C) : Set E_A :=
  { y | (∃ e ∈ X, r.eventMap e = some y) ∧ ∀ e, r.eventMap e = some y → e ∈ X }

/-- Since `ψ_{C,A}` is surjective, an abstract event `y` belongs to `AbsRefusal(X)` iff every
concrete event refining `y` belongs to `X`. -/
theorem mem_absRefusal_iff (r : EventMapping E_C E_A) (X : Set E_C) (y : E_A) :
    y ∈ r.absRefusal X ↔ ∀ e, r.eventMap e = some y → e ∈ X := by
  constructor
  · exact fun h ↦ h.2
  · intro hall
    obtain ⟨e, he⟩ := r.surjective y
    exact ⟨⟨e, hall e he, he⟩, hall⟩

/-- `AbsRefusal` on the identity event mapping is the identity on refusal sets. -/
@[simp]
theorem absRefusal_id (X : Set E_C) :
    (EventMapping.id E_C).absRefusal X = X := by
  ext y
  simp [mem_absRefusal_iff, EventMapping.id]

/-- `AbsRefusal(X)` is invariant under removing `𝒩_C` from `X`, because the domain of `ψ_{C,A}`
is disjoint from `𝒩_C`. -/
theorem absRefusal_diff_newEvents (r : EventMapping E_C E_A) (X : Set E_C) :
    r.absRefusal (X \ r.newEvents) = r.absRefusal X := by
  ext y
  simp only [mem_absRefusal_iff, Set.mem_sdiff, mem_newEvents_iff]
  constructor
  · intro h e he
    exact (h e he).1
  · intro h e he
    refine ⟨h e he, ?_⟩
    rw [he]
    simp

/-- An abstract event `y` is not in `AbsRefusal(C.refusal s)` iff some concrete event refining `y`
is enabled at `s`. -/
theorem not_mem_absRefusal_refusal_iff {S_C : Type w} (r : EventMapping E_C E_A)
    (C : Machine S_C E_C) (s : S_C) (y : E_A) :
    y ∉ r.absRefusal (C.refusal s) ↔ ∃ e, r.eventMap e = some y ∧ e ∈ C.enabled s := by
  rw [r.mem_absRefusal_iff]
  push Not
  simp only [Machine.not_mem_refusal_iff]

/-- The complement of `AbsRefusal(C.refusal s)` is the renamed image of `C.enabled s`. -/
theorem compl_absRefusal_refusal {S_C : Type w} (r : EventMapping E_C E_A)
    (C : Machine S_C E_C) (s : S_C) :
    (r.absRefusal (C.refusal s))ᶜ = { y | ∃ e ∈ C.enabled s, r.eventMap e = some y } := by
  ext y
  change y ∉ r.absRefusal (C.refusal s) ↔ _
  rw [not_mem_absRefusal_refusal_iff]
  exact ⟨fun ⟨e, hm, he⟩ ↦ ⟨e, he, hm⟩, fun ⟨e, he, hm⟩ ↦ ⟨e, hm, he⟩⟩

/-! ## Concealment and Renaming on Infinite Traces -/

/-- Infinite-trace concealment and renaming relation (`def:prop:mainProp`, `main.tex:655`):
`r.ConcealRenameInf π σ` holds when the visible (non-`𝒩_C`) positions of the infinite concrete
trace `π` are enumerated in strictly increasing order by `idx : ℕ → ℕ`, and renaming those
visible events via `ψ_{C,A}` yields the infinite abstract trace `σ`. -/
def ConcealRenameInf (r : EventMapping E_C E_A)
    (π : ωSequence E_C) (σ : ωSequence E_A) : Prop :=
  ∃ idx : ℕ → ℕ, StrictMono idx ∧
    (∀ n, r.eventMap (π (idx n)) = some (σ n)) ∧
    (∀ k, (∀ n, k ≠ idx n) → π k ∈ r.newEvents)

/-- Characterization of `EventMapping.ConcealRenameInf`. -/
theorem concealRenameInf_iff (r : EventMapping E_C E_A)
    (π : ωSequence E_C) (σ : ωSequence E_A) :
    r.ConcealRenameInf π σ ↔
      ∃ idx : ℕ → ℕ, StrictMono idx ∧
        (∀ n, r.eventMap (π (idx n)) = some (σ n)) ∧
        (∀ k, (∀ n, k ≠ idx n) → π k ∈ r.newEvents) := by rfl

/-- Any two strictly increasing enumerations of the non-`𝒩_C` positions of `π` coincide. -/
private theorem strictMono_enum_eq {p : ℕ → Prop} {f g : ℕ → ℕ}
    (hf : StrictMono f) (hg : StrictMono g)
    (hfp : ∀ n, p (f n)) (hgp : ∀ n, p (g n))
    (hf_all : ∀ k, (∀ n, k ≠ f n) → ¬ p k)
    (hg_all : ∀ k, (∀ n, k ≠ g n) → ¬ p k) : f = g := by
  funext n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have hmem_f : ∃ m, g n = f m := by
      by_contra hnot
      push Not at hnot
      exact hf_all (g n) (fun m ↦ hnot m) (hgp n)
    have hmem_g : ∃ m, f n = g m := by
      by_contra hnot
      push Not at hnot
      exact hg_all (f n) (fun m ↦ hnot m) (hfp n)
    obtain ⟨m₁, hm₁⟩ := hmem_f
    obtain ⟨m₂, hm₂⟩ := hmem_g
    have hle₁ : n ≤ m₁ := by
      by_contra hlt
      push Not at hlt
      have hfg : f m₁ = g m₁ := ih m₁ hlt
      have hltg : g m₁ < g n := hg hlt
      omega
    have hle₂ : n ≤ m₂ := by
      by_contra hlt
      push Not at hlt
      have hfg : f m₂ = g m₂ := ih m₂ hlt
      have hltf : f m₂ < f n := hf hlt
      omega
    have h1 : f n ≤ g n := by
      rw [hm₁]
      exact hf.monotone hle₁
    have h2 : g n ≤ f n := by
      rw [hm₂]
      exact hg.monotone hle₂
    omega

/-- Infinite concealment and renaming is functional: each infinite concrete trace `π` maps to
at most one infinite abstract trace `σ`. -/
theorem ConcealRenameInf.unique {r : EventMapping E_C E_A} {π : ωSequence E_C}
    {σ₁ σ₂ : ωSequence E_A}
    (h₁ : r.ConcealRenameInf π σ₁) (h₂ : r.ConcealRenameInf π σ₂) : σ₁ = σ₂ := by
  obtain ⟨idx₁, hm₁, hev₁, hnew₁⟩ := h₁
  obtain ⟨idx₂, hm₂, hev₂, hnew₂⟩ := h₂
  have hidx : idx₁ = idx₂ :=
    strictMono_enum_eq (p := fun k ↦ π k ∉ r.newEvents) hm₁ hm₂
      (fun n h ↦ by rw [mem_newEvents_iff, hev₁ n] at h; simp at h)
      (fun n h ↦ by rw [mem_newEvents_iff, hev₂ n] at h; simp at h)
      (fun k hk h ↦ h (hnew₁ k hk))
      (fun k hk h ↦ h (hnew₂ k hk))
  subst hidx
  ext n
  have h := (hev₁ n).symm.trans (hev₂ n)
  exact Option.some.inj h

/-- Taking a finite prefix of `π` up to `idx n` and applying finite `concealRename` produces
`σ.take n`. -/
theorem concealRename_take_eq {r : EventMapping E_C E_A} {π : ωSequence E_C}
    {σ : ωSequence E_A} {idx : ℕ → ℕ}
    (hm : StrictMono idx)
    (hev : ∀ n, r.eventMap (π (idx n)) = some (σ n))
    (hnew : ∀ k, (∀ n, k ≠ idx n) → π k ∈ r.newEvents) :
    ∀ n, r.concealRename (π.take (idx n)) = σ.take n := by
  have haux : ∀ m n, (∀ j < n, idx j < m) → (∀ j ≥ n, m ≤ idx j) →
      r.concealRename (π.take m) = σ.take n := by
    intro m
    induction m with
    | zero =>
      intro n hlt _
      cases n with
      | zero => simp
      | succ n => exact absurd (hlt 0 (Nat.zero_lt_succ n)) (Nat.not_lt_zero _)
    | succ m ih =>
      intro n hlt hge
      rw [ωSequence.take_succ', concealRename_append]
      by_cases hex : ∃ j, m = idx j
      · obtain ⟨j, hj⟩ := hex
        have hjlt : j < n := by
          by_contra hnot
          push Not at hnot
          have := hge j hnot
          omega
        have hjeq : n = j + 1 := by
          by_contra hne
          have hlt' : j + 1 < n := by omega
          have h1 : idx j < idx (j + 1) := hm (Nat.lt_succ_self j)
          have h2 : idx (j + 1) < m + 1 := hlt (j + 1) hlt'
          omega
        subst hjeq
        have hprev : r.concealRename (π.take m) = σ.take j := by
          apply ih j
          · intro k hk
            have := hm hk
            omega
          · intro k hk
            have := hm.monotone hk
            omega
        rw [hprev, hj, concealRename_cons_visible r (hev j), concealRename_nil,
          ωSequence.take_succ']
      · push Not at hex
        have hmnew : π m ∈ r.newEvents := hnew m hex
        have hprev : r.concealRename (π.take m) = σ.take n := by
          apply ih n
          · intro j hj
            have h1 := hlt j hj
            have h2 := hex j
            omega
          · intro j hj
            have h1 := hge j hj
            have h2 := hex j
            omega
        rw [hprev, concealRename_cons_new r hmnew, concealRename_nil, List.append_nil]
  intro n
  exact haux (idx n) n (fun j hj ↦ hm hj) (fun j hj ↦ hm.monotone hj)

/-- Lifting `τ_{C,A}` to a set of infinite traces (`def:prop:mainProp`, `main.tex:655`). -/
def concealRenameInfSet (r : EventMapping E_C E_A) (T : Set (ωSequence E_C)) :
    Set (ωSequence E_A) :=
  { σ | ∃ π ∈ T, r.ConcealRenameInf π σ }

/-- Characterization of membership in `concealRenameInfSet`. -/
theorem mem_concealRenameInfSet_iff (r : EventMapping E_C E_A) (T : Set (ωSequence E_C))
    (σ : ωSequence E_A) :
    σ ∈ r.concealRenameInfSet T ↔ ∃ π ∈ T, r.ConcealRenameInf π σ := by rfl

/-- Flattening an ω-sequence of segments `ρ_k ++ [e_k]` (with `ρ_k` in `𝒩_C` and `e_k` mapping
to `σ k`) satisfies `ConcealRenameInf` with target `σ`. -/
theorem concealRenameInf_flatten [Inhabited E_C] (r : EventMapping E_C E_A)
    (w : ωSequence (List E_C)) (σ : ωSequence E_A)
    (hseg : ∀ k, ∃ ρ e, w k = ρ ++ [e] ∧ (∀ x ∈ ρ, x ∈ r.newEvents) ∧ r.eventMap e = some (σ k)) :
    r.ConcealRenameInf w.flatten σ := by
  have hpos : ∀ k, 0 < (w k).length := by
    intro k
    obtain ⟨ρ, e, hwk, _, _⟩ := hseg k
    rw [hwk, List.length_append]
    simp
  have hmono : StrictMono w.cumLen := ωSequence.cumLen_strictMono hpos
  let idx : ℕ → ℕ := fun k ↦ w.cumLen (k + 1) - 1
  have hidx_eq : ∀ k, ∀ ρ e, w k = ρ ++ [e] → idx k = w.cumLen k + ρ.length := by
    intro k ρ e hwk
    simp only [idx, ωSequence.cumLen_succ, hwk, List.length_append, List.length_singleton]
    omega
  refine ⟨idx, ?_, ?_, ?_⟩
  · intro a b hab
    obtain ⟨ρa, ea, hwa, _, _⟩ := hseg a
    obtain ⟨ρb, eb, hwb, _, _⟩ := hseg b
    rw [hidx_eq a ρa ea hwa, hidx_eq b ρb eb hwb]
    have h1 : w.cumLen (a + 1) ≤ w.cumLen b := hmono.monotone (Nat.succ_le_of_lt hab)
    have h2 : w.cumLen (a + 1) = w.cumLen a + (ρa.length + 1) := by
      simp [ωSequence.cumLen_succ, hwa]
    omega
  · intro k
    obtain ⟨ρ, e, hwk, _, he⟩ := hseg k
    have hlt : ρ.length < (w k).length := by simp [hwk]
    rw [hidx_eq k ρ e hwk, ωSequence.flatten_get_add w hlt hpos]
    have hget : (w k)[ρ.length]'hlt = e := by
      simp [hwk]
    rw [hget]
    exact he
  · intro m hm
    have hlb := Nat.segment_lower_bound hmono ωSequence.cumLen_zero m
    have hub := Nat.segment_upper_bound hmono ωSequence.cumLen_zero m
    set k := Nat.segment w.cumLen m
    obtain ⟨ρ, e, hwk, hρ, _⟩ := hseg k
    set j := m - w.cumLen k
    have hj_add : w.cumLen k + j = m := by omega
    have hj_lt : j < (w k).length := by
      have : w.cumLen (k + 1) = w.cumLen k + (w k).length := rfl
      omega
    have hj_ne : j ≠ ρ.length := by
      intro heq
      apply hm k
      rw [hidx_eq k ρ e hwk, ← heq, hj_add]
    have hj_lt_ρ : j < ρ.length := by
      rw [hwk, List.length_append, List.length_singleton] at hj_lt
      omega
    rw [← hj_add, ωSequence.flatten_get_add w hj_lt hpos]
    have hmem : (w k)[j]'hj_lt ∈ ρ := by
      have hget : (w k)[j]'hj_lt = ρ[j]'hj_lt_ρ := by
        simp [hwk, List.getElem_append_left hj_lt_ρ]
      rw [hget]
      exact List.getElem_mem hj_lt_ρ
    exact hρ _ hmem

end EventMapping

/-! ## Refinement Relations -/

section Refinements

variable {S_A : Type u} {E_A : Type v} {S_C : Type w} {E_C : Type z}

/-- Trace refinement `A ⊑_t C` (`def:trace_ref`, `main.tex:373-376`):
`τ_{C,A}(traces(C)) ⊆ traces(A)`. -/
def TraceRefines (r : EventMapping E_C E_A)
    (A : Machine S_A E_A) (C : Machine S_C E_C) : Prop :=
  r.concealRenameSet C.traces ⊆ A.traces

/-- Characterization of `TraceRefines` as a set inclusion. -/
theorem traceRefines_subset_iff (r : EventMapping E_C E_A)
    (A : Machine S_A E_A) (C : Machine S_C E_C) :
    TraceRefines r A C ↔ r.concealRenameSet C.traces ⊆ A.traces := by rfl

/-- Characterization of `TraceRefines` elementwise. -/
theorem traceRefines_iff (r : EventMapping E_C E_A)
    (A : Machine S_A E_A) (C : Machine S_C E_C) :
    TraceRefines r A C ↔ ∀ π ∈ C.traces, r.concealRename π ∈ A.traces := by
  rw [traceRefines_subset_iff r, EventMapping.concealRenameSet, Set.image_subset_iff]
  rfl

/-- Failure trace refinement `A ⊑_f C` (`def:failure_trace_ref`, `main.tex:446-448`):
every failure trace `(σ, X) ∈ failure(C)` maps to `(τ_{C,A}(σ), AbsRefusal(X)) ∈ failure(A)`. -/
def FailureRefines (r : EventMapping E_C E_A)
    (A : Machine S_A E_A) (C : Machine S_C E_C) : Prop :=
  ∀ σ X, (σ, X) ∈ C.failures r.newEvents →
    (r.concealRename σ, r.absRefusal X) ∈ A.failures ∅

/-- Characterization of `FailureRefines`. -/
theorem failureRefines_iff (r : EventMapping E_C E_A)
    (A : Machine S_A E_A) (C : Machine S_C E_C) :
    FailureRefines r A C ↔
      ∀ σ X, (σ, X) ∈ C.failures r.newEvents →
        (r.concealRename σ, r.absRefusal X) ∈ A.failures ∅ := by rfl

/-- Trace divergence refinement `A ⊑_td C` (`eq:definition_convergent`, `main.tex:474`):
`A ⊑_t C ∧ divergence_C = ∅`. -/
def TraceDivergenceRefines (r : EventMapping E_C E_A)
    (A : Machine S_A E_A) (C : Machine S_C E_C) : Prop :=
  TraceRefines r A C ∧ C.divergence r.newEvents = ∅

/-- Characterization of `TraceDivergenceRefines`. -/
theorem traceDivergenceRefines_iff (r : EventMapping E_C E_A)
    (A : Machine S_A E_A) (C : Machine S_C E_C) :
    TraceDivergenceRefines r A C ↔ TraceRefines r A C ∧ C.divergence r.newEvents = ∅ := by rfl

/-- Trace divergence refinement implies trace refinement. -/
theorem TraceDivergenceRefines.traceRefines {r : EventMapping E_C E_A}
    {A : Machine S_A E_A} {C : Machine S_C E_C}
    (h : TraceDivergenceRefines r A C) : TraceRefines r A C :=
  h.1

/-- Trace divergence refinement implies divergence freeness. -/
theorem TraceDivergenceRefines.divergence_eq_empty {r : EventMapping E_C E_A}
    {A : Machine S_A E_A} {C : Machine S_C E_C}
    (h : TraceDivergenceRefines r A C) : C.divergence r.newEvents = ∅ :=
  h.2

/-- Failure divergence refinement `A ⊑_fd C` (`eq:definition_convergent`, `main.tex:475`):
`A ⊑_f C ∧ divergence_C = ∅`. -/
def FailureDivergenceRefines (r : EventMapping E_C E_A)
    (A : Machine S_A E_A) (C : Machine S_C E_C) : Prop :=
  FailureRefines r A C ∧ C.divergence r.newEvents = ∅

/-- Characterization of `FailureDivergenceRefines`. -/
theorem failureDivergenceRefines_iff (r : EventMapping E_C E_A)
    (A : Machine S_A E_A) (C : Machine S_C E_C) :
    FailureDivergenceRefines r A C ↔ FailureRefines r A C ∧ C.divergence r.newEvents = ∅ := by rfl

/-- Failure divergence refinement implies failure trace refinement. -/
theorem FailureDivergenceRefines.failureRefines {r : EventMapping E_C E_A}
    {A : Machine S_A E_A} {C : Machine S_C E_C}
    (h : FailureDivergenceRefines r A C) : FailureRefines r A C :=
  h.1

/-- Failure divergence refinement implies divergence freeness. -/
theorem FailureDivergenceRefines.divergence_eq_empty {r : EventMapping E_C E_A}
    {A : Machine S_A E_A} {C : Machine S_C E_C}
    (h : FailureDivergenceRefines r A C) : C.divergence r.newEvents = ∅ :=
  h.2

end Refinements

end Papers.arxiv_2505_19069
