module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jhet Chan, "Gödel Mirror: A Formal System
   For Contradiction-Driven Recursion", arXiv:2509.16239, https://arxiv.org/abs/2509.16239.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Foundations.Relation.Defs
public import Cslib.Foundations.Relation.RelatesInSteps
public import Cslib.Foundations.Semantics.LTS.Basic
public import Cslib.Foundations.Semantics.LTS.Relation
public import Mathlib.Logic.Relation
import Cslib.Foundations.Relation.Confluence

/-!
# Gödel Mirror: Syntax, Operational Semantics, and Mirror-Completion

This module formalizes the core definitions of the Gödel Mirror term rewriting system from
Sections 3 and 6.1 of Jhet Chan, *Gödel Mirror: A Formal System for Contradiction-Driven
Recursion* (`arXiv:2509.16239`, `main.tex:87-157, 219-235`).

## Main definitions

- `MirrorSystem`: inductive syntax of Gödel Mirror terms (`main.tex:96-102`).
- `MirrorState` and `classify`: four-state classifier (`main.tex:112-116`).
- `IsParadox`: syntactic paradox predicate `∃ s, t = named s selfRef` (`main.tex:121`).
- `Step`: literal single-step operational semantics from Section 3.3 (`main.tex:129-154`),
  together with its computable partial function `step?`, multi-step transitive closure
  `MultiStep := Relation.TransGen Step`, and labelled transition system `mirrorLTS`.
- `StepRepaired`: companion operational semantics where `[Reduction-Reentry]` guards the outer
  redex (`¬ IsParadox (enter t)`, which holds unconditionally), matching the informal proof
  sketches of Section 5.3 (`main.tex:214`) and Section 7.3 (`main.tex:281`).
- `IsIrreducible` and `IsIrreducibleRepaired`: exact syntactic normal-form characterizations
  for `Step` and `StepRepaired`.
- `Subterm`, `ProperSubterm`, `HasParadoxSubterm`, `IsStratified`, and `complete`: subterm
  relations, stratification (no nested paradoxes), and Mirror-Completion (`main.tex:226-233`).

## Main results

- `step_rightUnique` and `step_confluent`: the literal single-step reduction `Step` is
  deterministic and therefore confluent (via `Cslib`'s `Relation.RightUnique.to_confluent`).
- `stepRepaired_rightUnique` and `stepRepaired_confluent`: the repaired single-step reduction
  `StepRepaired` is also deterministic and confluent, extending `Step`.
- `normal_base`, `normal_selfRef`: `base` and `selfRef` are irreducible values (`main.tex:156`).
- `not_step_selfRef`, `not_stepRepaired_selfRef`: `selfRef` never arises as the target of a step.
-/

public section

namespace Papers.arxiv_2509_16239

/-- Terms of the Gödel Mirror calculus (`main.tex:96-102`).
The constructor `selfRef` corresponds to `self_ref` in the source paper. -/
inductive MirrorSystem : Type where
  /-- Atomic irreducible base term (`base`). -/
  | base : MirrorSystem
  /-- Structural growth constructor (`node`). -/
  | node : MirrorSystem → MirrorSystem
  /-- Primitive self-reference marker (`self_ref`). -/
  | selfRef : MirrorSystem
  /-- Paradox encapsulation constructor (`cap`). -/
  | cap : MirrorSystem → MirrorSystem
  /-- Controlled re-entry constructor (`enter`). -/
  | enter : MirrorSystem → MirrorSystem
  /-- Labelled term (`named`). -/
  | named : String → MirrorSystem → MirrorSystem
  deriving DecidableEq, Repr

/-- Top-level state classification of Gödel Mirror terms (`main.tex:112-116`). -/
inductive MirrorState : Type where
  /-- Standard state (`Normal`). -/
  | normal : MirrorState
  /-- Self-referential paradox state (`Paradox`). -/
  | paradox : MirrorState
  /-- Encapsulated paradox state (`Integrate`). -/
  | integrate : MirrorState
  /-- Re-entering state (`Reentry`). -/
  | reentry : MirrorState
  deriving DecidableEq, Repr

/-- Top-level state classifier for `MirrorSystem` terms (`main.tex:109-117, 260, 277-284`). -/
@[expose] def classify : MirrorSystem → MirrorState
  | .named _ .selfRef => .paradox
  | .cap _ => .integrate
  | .enter _ => .reentry
  | _ => .normal

@[simp] theorem classify_base : classify .base = .normal := rfl
@[simp] theorem classify_node (t : MirrorSystem) : classify (.node t) = .normal := rfl
@[simp] theorem classify_selfRef : classify .selfRef = .normal := rfl
@[simp] theorem classify_cap (t : MirrorSystem) : classify (.cap t) = .integrate := rfl
@[simp] theorem classify_enter (t : MirrorSystem) : classify (.enter t) = .reentry := rfl
@[simp] theorem classify_named_selfRef (s : String) :
    classify (.named s .selfRef) = .paradox := rfl

/-- Syntactic paradox predicate (`main.tex:121`): `IsParadox t` holds iff `t = named s selfRef`
for some label `s : String`. -/
def IsParadox (t : MirrorSystem) : Prop :=
  ∃ s : String, t = .named s .selfRef

/-- Explicit characterization of `IsParadox` (`main.tex:121`). -/
theorem isParadox_iff {t : MirrorSystem} :
    IsParadox t ↔ ∃ s : String, t = .named s .selfRef :=
  Iff.rfl

@[simp] theorem not_isParadox_base : ¬ IsParadox .base := by
  rintro ⟨s, h⟩
  cases h

@[simp] theorem not_isParadox_node (t : MirrorSystem) : ¬ IsParadox (.node t) := by
  rintro ⟨s, h⟩
  cases h

@[simp] theorem not_isParadox_selfRef : ¬ IsParadox .selfRef := by
  rintro ⟨s, h⟩
  cases h

@[simp] theorem not_isParadox_cap (t : MirrorSystem) : ¬ IsParadox (.cap t) := by
  rintro ⟨s, h⟩
  cases h

@[simp] theorem not_isParadox_enter (t : MirrorSystem) : ¬ IsParadox (.enter t) := by
  rintro ⟨s, h⟩
  cases h

/-- Every `named s selfRef` term satisfies `IsParadox` (`main.tex:121`). -/
theorem isParadox_named_selfRef (s : String) : IsParadox (.named s .selfRef) :=
  ⟨s, rfl⟩

@[simp] theorem isParadox_named_iff {s : String} {t : MirrorSystem} :
    IsParadox (.named s t) ↔ t = .selfRef := by
  constructor
  · rintro ⟨s', h⟩
    cases h
    rfl
  · rintro rfl
    exact ⟨s, rfl⟩

instance instDecidablePredIsParadox : DecidablePred IsParadox := fun t ↦
  match t with
  | .named s .selfRef => isTrue (isParadox_named_selfRef s)
  | .named _ .base => isFalse (by simp)
  | .named _ (.node _) => isFalse (by simp)
  | .named _ (.cap _) => isFalse (by simp)
  | .named _ (.enter _) => isFalse (by simp)
  | .named _ (.named _ _) => isFalse (by simp)
  | .base => isFalse not_isParadox_base
  | .node _ => isFalse (not_isParadox_node _)
  | .selfRef => isFalse not_isParadox_selfRef
  | .cap _ => isFalse (not_isParadox_cap _)
  | .enter _ => isFalse (not_isParadox_enter _)

/-- A term is classified as `MirrorState.paradox` iff it satisfies `IsParadox`. -/
theorem classify_eq_paradox_iff {t : MirrorSystem} :
    classify t = .paradox ↔ IsParadox t := by
  cases t with
  | base => simp
  | node u => simp
  | selfRef => simp
  | cap u => simp
  | enter u => simp
  | named s u =>
    cases u <;> simp [classify]

/-- `classify (.named s t) = .normal` whenever `t ≠ .selfRef`. -/
theorem classify_named_of_ne_selfRef {s : String} {t : MirrorSystem} (ht : t ≠ .selfRef) :
    classify (.named s t) = .normal := by
  cases t with
  | selfRef => exact (ht rfl).elim
  | base => rfl
  | node _ => rfl
  | cap _ => rfl
  | enter _ => rfl
  | named _ _ => rfl

/-- Exact literal single-step operational semantics of Section 3.3 (`main.tex:129-154`).
Note that `[Reduction-Reentry]` literally carries the inner-term side condition
`¬ IsParadox t` on `enter t → node t` (`main.tex:142`). -/
inductive Step : MirrorSystem → MirrorSystem → Prop where
  /-- `[Reduction-Paradox]` (`main.tex:130-133`): a paradoxical term is encapsulated. -/
  | paradox {t : MirrorSystem} (h : IsParadox t) : Step t (.cap t)
  /-- `[Reduction-Integrate]` (`main.tex:135-138`): an encapsulated term prepares for re-entry. -/
  | integrate (t : MirrorSystem) : Step (.cap t) (.enter t)
  /-- `[Reduction-Reentry]` (`main.tex:140-143`): a re-entering term whose inner term is not a
  paradox becomes a `node`. -/
  | reentry {t : MirrorSystem} (h : ¬ IsParadox t) : Step (.enter t) (.node t)
  /-- `[Reduction-Node]` (`main.tex:145-148`): unbounded monotonic structural growth on `node`. -/
  | node (t : MirrorSystem) : Step (.node t) (.node (.node t))
  /-- `[Reduction-Named]` (`main.tex:150-153`): congruence under `named`. -/
  | named {s : String} {t t' : MirrorSystem} (h : Step t t') :
      Step (.named s t) (.named s t')

/-- Multi-step transitive reduction closure of `Step` (`main.tex:125`). -/
abbrev MultiStep : MirrorSystem → MirrorSystem → Prop :=
  Relation.TransGen Step

/-- Companion operational semantics in which `[Reduction-Reentry]` checks `¬ IsParadox (.enter t)`
(which holds unconditionally), matching the informal proof sketches of Section 5.3 (`main.tex:214`)
and Section 7.3 (`main.tex:281`). -/
inductive StepRepaired : MirrorSystem → MirrorSystem → Prop where
  /-- `[Reduction-Paradox]` (`main.tex:130-133`). -/
  | paradox {t : MirrorSystem} (h : IsParadox t) : StepRepaired t (.cap t)
  /-- `[Reduction-Integrate]` (`main.tex:135-138`). -/
  | integrate (t : MirrorSystem) : StepRepaired (.cap t) (.enter t)
  /-- Repaired `[Reduction-Reentry]`: `enter t → node t` unconditionally (since
  `¬ IsParadox (.enter t)` always holds). -/
  | reentry (t : MirrorSystem) : StepRepaired (.enter t) (.node t)
  /-- `[Reduction-Node]` (`main.tex:145-148`). -/
  | node (t : MirrorSystem) : StepRepaired (.node t) (.node (.node t))
  /-- `[Reduction-Named]` (`main.tex:150-153`). -/
  | named {s : String} {t t' : MirrorSystem} (h : StepRepaired t t') :
      StepRepaired (.named s t) (.named s t')

/-- Multi-step transitive reduction closure of `StepRepaired`. -/
abbrev MultiStepRepaired : MirrorSystem → MirrorSystem → Prop :=
  Relation.TransGen StepRepaired

/-- Every literal `Step` transition is also a `StepRepaired` transition. -/
theorem step_le_stepRepaired : Step ≤ StepRepaired := by
  intro t t' h
  induction h with
  | paradox hp => exact .paradox hp
  | integrate u => exact .integrate u
  | reentry _ => exact .reentry _
  | node u => exact .node u
  | named _ ih => exact .named ih

/-- `base` is an irreducible value under `Step` (`main.tex:156`). -/
theorem normal_base : Relation.Normal Step .base := by
  rintro ⟨t', h⟩
  cases h with
  | paradox hp => exact not_isParadox_base hp

/-- `selfRef` is an irreducible value under `Step` (`main.tex:156`). -/
theorem normal_selfRef : Relation.Normal Step .selfRef := by
  rintro ⟨t', h⟩
  cases h with
  | paradox hp => exact not_isParadox_selfRef hp

/-- `base` is irreducible under `StepRepaired`. -/
theorem normal_base_repaired : Relation.Normal StepRepaired .base := by
  rintro ⟨t', h⟩
  cases h with
  | paradox hp => exact not_isParadox_base hp

/-- `selfRef` is irreducible under `StepRepaired`. -/
theorem normal_selfRef_repaired : Relation.Normal StepRepaired .selfRef := by
  rintro ⟨t', h⟩
  cases h with
  | paradox hp => exact not_isParadox_selfRef hp

/-- No term reduces to `selfRef` in one `Step`. -/
theorem not_step_selfRef (t : MirrorSystem) : ¬ Step t .selfRef := by
  intro h
  cases h

/-- No term reduces to `selfRef` in one `StepRepaired`. -/
theorem not_stepRepaired_selfRef (t : MirrorSystem) : ¬ StepRepaired t .selfRef := by
  intro h
  cases h

/-- Computable partial single-step function implementing literal `Step`. -/
def step? : MirrorSystem → Option MirrorSystem
  | .base => none
  | .selfRef => none
  | .node t => some (.node (.node t))
  | .cap t => some (.enter t)
  | .enter t => if IsParadox t then none else some (.node t)
  | .named s .selfRef => some (.cap (.named s .selfRef))
  | .named s t => (step? t).map (.named s)

private lemma step?_named_of_ne_selfRef {s : String} {u : MirrorSystem} (hu : u ≠ .selfRef) :
    step? (.named s u) = (step? u).map (.named s) := by
  cases u with
  | selfRef => exact (hu rfl).elim
  | base => rfl
  | node _ => rfl
  | cap _ => rfl
  | enter _ => rfl
  | named _ _ => rfl

/-- `Step t t'` holds iff the computable function `step?` evaluates to `some t'`. -/
theorem step_iff_step?_eq_some {t t' : MirrorSystem} :
    Step t t' ↔ step? t = some t' := by
  induction t generalizing t' with
  | base =>
    constructor
    · intro h
      exact (normal_base ⟨t', h⟩).elim
    · simp [step?]
  | selfRef =>
    constructor
    · intro h
      exact (normal_selfRef ⟨t', h⟩).elim
    · simp [step?]
  | node u _ =>
    constructor
    · intro h
      cases h with
      | paradox hp => exact (not_isParadox_node u hp).elim
      | node => rfl
    · intro h
      simp only [step?, Option.some.injEq] at h
      subst h
      exact .node u
  | cap u _ =>
    constructor
    · intro h
      cases h with
      | paradox hp => exact (not_isParadox_cap u hp).elim
      | integrate => rfl
    · intro h
      simp only [step?, Option.some.injEq] at h
      subst h
      exact .integrate u
  | enter u _ =>
    constructor
    · intro h
      cases h with
      | paradox hp => exact (not_isParadox_enter u hp).elim
      | reentry hnp => simp [step?, hnp]
    · intro h
      by_cases hp : IsParadox u
      · simp [step?, hp] at h
      · simp only [step?, hp, ↓reduceIte, Option.some.injEq] at h
        subst h
        exact .reentry hp
  | named s u ih =>
    by_cases hu : u = .selfRef
    · subst hu
      constructor
      · intro h
        cases h with
        | paradox => rfl
        | named hs => exact (normal_selfRef ⟨_, hs⟩).elim
      · intro h
        simp only [step?, Option.some.injEq] at h
        subst h
        exact .paradox (isParadox_named_selfRef s)
    · rw [step?_named_of_ne_selfRef hu]
      constructor
      · intro h
        cases h with
        | paradox hp => exact (hu (isParadox_named_iff.mp hp)).elim
        | named hs =>
          rw [ih.mp hs]
          rfl
      · intro h
        simp only [Option.map_eq_some_iff] at h
        rcases h with ⟨u', hu', rfl⟩
        exact .named (ih.mpr hu')

instance instDecidableRelStep : DecidableRel Step := fun t t' ↦
  decidable_of_iff (step? t = some t') step_iff_step?_eq_some.symm

/-- Determinism of the literal single-step semantics (`main.tex:89, 156`). -/
theorem step_rightUnique : Relator.RightUnique Step := by
  intro t t₁ t₂ h₁ h₂
  rw [step_iff_step?_eq_some] at h₁ h₂
  exact Option.some.inj (h₁.symm.trans h₂)

/-- Confluence of `Step`, derived from determinism via `Cslib`. -/
theorem step_confluent : Relation.Confluent Step :=
  Relation.RightUnique.to_confluent step_rightUnique

/-- Deterministic labelled transition system view of literal `Step` (`main.tex:156`)
using `Cslib.LTS.Relation.toLTS`. -/
def mirrorLTS : Cslib.LTS MirrorSystem Unit :=
  Cslib.LTS.Relation.toLTS Step ()

/-- `mirrorLTS` is deterministic in the sense of `Cslib.LTS.Deterministic`. -/
instance instDeterministicMirrorLTS : mirrorLTS.Deterministic where
  deterministic t μ t₁ t₂ h₁ h₂ := by
    cases μ
    exact step_rightUnique h₁ h₂

/-- Computable partial single-step function implementing `StepRepaired`. -/
def stepRepaired? : MirrorSystem → Option MirrorSystem
  | .base => none
  | .selfRef => none
  | .node t => some (.node (.node t))
  | .cap t => some (.enter t)
  | .enter t => some (.node t)
  | .named s .selfRef => some (.cap (.named s .selfRef))
  | .named s t => (stepRepaired? t).map (.named s)

private lemma stepRepaired?_named_of_ne_selfRef {s : String} {u : MirrorSystem}
    (hu : u ≠ .selfRef) : stepRepaired? (.named s u) = (stepRepaired? u).map (.named s) := by
  cases u with
  | selfRef => exact (hu rfl).elim
  | base => rfl
  | node _ => rfl
  | cap _ => rfl
  | enter _ => rfl
  | named _ _ => rfl

/-- `StepRepaired t t'` holds iff `stepRepaired? t = some t'`. -/
theorem stepRepaired_iff_eq_some {t t' : MirrorSystem} :
    StepRepaired t t' ↔ stepRepaired? t = some t' := by
  induction t generalizing t' with
  | base =>
    constructor
    · intro h
      exact (normal_base_repaired ⟨t', h⟩).elim
    · simp [stepRepaired?]
  | selfRef =>
    constructor
    · intro h
      exact (normal_selfRef_repaired ⟨t', h⟩).elim
    · simp [stepRepaired?]
  | node u _ =>
    constructor
    · intro h
      cases h with
      | paradox hp => exact (not_isParadox_node u hp).elim
      | node => rfl
    · intro h
      simp only [stepRepaired?, Option.some.injEq] at h
      subst h
      exact .node u
  | cap u _ =>
    constructor
    · intro h
      cases h with
      | paradox hp => exact (not_isParadox_cap u hp).elim
      | integrate => rfl
    · intro h
      simp only [stepRepaired?, Option.some.injEq] at h
      subst h
      exact .integrate u
  | enter u _ =>
    constructor
    · intro h
      cases h with
      | paradox hp => exact (not_isParadox_enter u hp).elim
      | reentry => rfl
    · intro h
      simp only [stepRepaired?, Option.some.injEq] at h
      subst h
      exact .reentry u
  | named s u ih =>
    by_cases hu : u = .selfRef
    · subst hu
      constructor
      · intro h
        cases h with
        | paradox => rfl
        | named hs => exact (normal_selfRef_repaired ⟨_, hs⟩).elim
      · intro h
        simp only [stepRepaired?, Option.some.injEq] at h
        subst h
        exact .paradox (isParadox_named_selfRef s)
    · rw [stepRepaired?_named_of_ne_selfRef hu]
      constructor
      · intro h
        cases h with
        | paradox hp => exact (hu (isParadox_named_iff.mp hp)).elim
        | named hs =>
          rw [ih.mp hs]
          rfl
      · intro h
        simp only [Option.map_eq_some_iff] at h
        rcases h with ⟨u', hu', rfl⟩
        exact .named (ih.mpr hu')

instance instDecidableRelStepRepaired : DecidableRel StepRepaired := fun t t' ↦
  decidable_of_iff (stepRepaired? t = some t') stepRepaired_iff_eq_some.symm

/-- Determinism of `StepRepaired`. -/
theorem stepRepaired_rightUnique : Relator.RightUnique StepRepaired := by
  intro t t₁ t₂ h₁ h₂
  rw [stepRepaired_iff_eq_some] at h₁ h₂
  exact Option.some.inj (h₁.symm.trans h₂)

/-- Confluence of `StepRepaired`, derived from determinism via `Cslib`. -/
theorem stepRepaired_confluent : Relation.Confluent StepRepaired :=
  Relation.RightUnique.to_confluent stepRepaired_rightUnique

/-- Immediate syntactic child relation: `DirectSubterm s t` holds when `s` is the immediate
argument of the top-level constructor of `t`. -/
inductive DirectSubterm : MirrorSystem → MirrorSystem → Prop where
  /-- `t` is the direct subterm of `node t`. -/
  | node (t : MirrorSystem) : DirectSubterm t (.node t)
  /-- `t` is the direct subterm of `cap t`. -/
  | cap (t : MirrorSystem) : DirectSubterm t (.cap t)
  /-- `t` is the direct subterm of `enter t`. -/
  | enter (t : MirrorSystem) : DirectSubterm t (.enter t)
  /-- `t` is the direct subterm of `named s t`. -/
  | named (s : String) (t : MirrorSystem) : DirectSubterm t (.named s t)

/-- Syntactic subterm relation (reflexive-transitive closure of `DirectSubterm`). -/
abbrev Subterm : MirrorSystem → MirrorSystem → Prop :=
  Relation.ReflTransGen DirectSubterm

/-- Proper syntactic subterm relation (transitive closure of `DirectSubterm`). -/
abbrev ProperSubterm : MirrorSystem → MirrorSystem → Prop :=
  Relation.TransGen DirectSubterm

/-- `HasParadoxSubterm t` holds iff `t` contains a subterm satisfying `IsParadox`
(`main.tex:228-230`). -/
def HasParadoxSubterm (t : MirrorSystem) : Prop :=
  ∃ p : MirrorSystem, Subterm p t ∧ IsParadox p

/-- Explicit characterization of `HasParadoxSubterm`. -/
theorem hasParadoxSubterm_iff {t : MirrorSystem} :
    HasParadoxSubterm t ↔ ∃ p : MirrorSystem, Subterm p t ∧ IsParadox p :=
  Iff.rfl

/-- A term `t` is stratified (`main.tex:240`) iff it contains no nested paradoxes:
no paradoxical subterm of `t` properly contains another paradoxical subterm. -/
def IsStratified (t : MirrorSystem) : Prop :=
  ∀ p q : MirrorSystem, Subterm p t → ProperSubterm q p → IsParadox p → ¬ IsParadox q

/-- Explicit characterization of `IsStratified`. -/
theorem isStratified_iff {t : MirrorSystem} :
    IsStratified t ↔
      ∀ p q : MirrorSystem, Subterm p t → ProperSubterm q p → IsParadox p → ¬ IsParadox q :=
  Iff.rfl

/-- Mirror-Completion procedure `C(t)` from Section 6.1 (`main.tex:226-233`):
replaces every paradoxical subterm `p = named s selfRef` with its resolved form `node p`,
and leaves paradox-free terms unchanged. -/
@[expose] def complete : MirrorSystem → MirrorSystem
  | .base => .base
  | .selfRef => .selfRef
  | .node t => .node (complete t)
  | .cap t => .cap (complete t)
  | .enter t => .enter (complete t)
  | .named s .selfRef => .node (.named s .selfRef)
  | .named s t => .named s (complete t)

@[simp] theorem complete_base : complete .base = .base := rfl
@[simp] theorem complete_selfRef : complete .selfRef = .selfRef := rfl
@[simp] theorem complete_node (t : MirrorSystem) :
    complete (.node t) = .node (complete t) := rfl
@[simp] theorem complete_cap (t : MirrorSystem) :
    complete (.cap t) = .cap (complete t) := rfl
@[simp] theorem complete_enter (t : MirrorSystem) :
    complete (.enter t) = .enter (complete t) := rfl
@[simp] theorem complete_named_selfRef (s : String) :
    complete (.named s .selfRef) = .node (.named s .selfRef) := rfl

/-- On non-`selfRef` inner terms, `complete` commutes with `named s`. -/
theorem complete_named_of_ne_selfRef {s : String} {t : MirrorSystem} (ht : t ≠ .selfRef) :
    complete (.named s t) = .named s (complete t) := by
  cases t with
  | selfRef => exact (ht rfl).elim
  | base => rfl
  | node _ => rfl
  | cap _ => rfl
  | enter _ => rfl
  | named _ _ => rfl

/-- `complete` agrees with `node` on paradoxical terms (`main.tex:231`: `C(p) := node(p)`). -/
theorem complete_of_isParadox {p : MirrorSystem} (hp : IsParadox p) :
    complete p = .node p := by
  rcases hp with ⟨s, rfl⟩
  rfl

/-- `complete t = .selfRef` holds iff `t = .selfRef`. -/
theorem complete_eq_selfRef_iff {t : MirrorSystem} :
    complete t = .selfRef ↔ t = .selfRef := by
  cases t with
  | base => simp
  | selfRef => simp
  | node _ => simp
  | cap _ => simp
  | enter _ => simp
  | named s u =>
    cases u <;> simp [complete]

/-- `complete t` is never a paradoxical term. -/
theorem not_isParadox_complete (t : MirrorSystem) : ¬ IsParadox (complete t) := by
  cases t with
  | base => simp
  | selfRef => simp
  | node _ => simp
  | cap _ => simp
  | enter _ => simp
  | named s u =>
    by_cases hu : u = .selfRef
    · subst hu
      simp
    · rw [complete_named_of_ne_selfRef hu, isParadox_named_iff, complete_eq_selfRef_iff]
      exact hu

/-- Exact syntactic characterization of irreducible (normal) terms under literal `Step`. -/
inductive IsIrreducible : MirrorSystem → Prop where
  /-- `base` is irreducible. -/
  | base : IsIrreducible .base
  /-- `selfRef` is irreducible. -/
  | selfRef : IsIrreducible .selfRef
  /-- Under literal `[Reduction-Reentry]` (`main.tex:142`), `enter t` is stuck when
  `IsParadox t`. -/
  | enterParadox {t : MirrorSystem} (h : IsParadox t) : IsIrreducible (.enter t)
  /-- `named s t` is irreducible when `t ≠ .selfRef` and `t` is irreducible. -/
  | named {s : String} {t : MirrorSystem} (hne : t ≠ .selfRef) (ht : IsIrreducible t) :
      IsIrreducible (.named s t)

/-- Exact syntactic characterization of irreducible (normal) terms under `StepRepaired`. -/
inductive IsIrreducibleRepaired : MirrorSystem → Prop where
  /-- `base` is irreducible. -/
  | base : IsIrreducibleRepaired .base
  /-- `selfRef` is irreducible. -/
  | selfRef : IsIrreducibleRepaired .selfRef
  /-- `named s t` is irreducible when `t ≠ .selfRef` and `t` is irreducible. -/
  | named {s : String} {t : MirrorSystem} (hne : t ≠ .selfRef) (ht : IsIrreducibleRepaired t) :
      IsIrreducibleRepaired (.named s t)

end Papers.arxiv_2509_16239
