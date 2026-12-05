module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jos C. M. Baeten, Bas Luttik, "The Queue
   Automaton Revisited", arXiv:2502.08345, https://arxiv.org/abs/2502.08345. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Foundations.Semantics.LTS.Basic
public import Cslib.Foundations.Semantics.LTS.HasTau
public import Mathlib.Computability.Language
public import Mathlib.Data.Fintype.Option

import Mathlib.Data.Set.Finite.Basic
import Mathlib.Logic.Relation
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Labelled Transition Systems, Process Graphs, and Bisimilarity

This module formalizes Section 2 (Preliminaries) of Baeten and Luttik,
*The Queue Automaton Revisited* (`arXiv:2502.08345`), built on top of `Cslib.LTS`, `Cslib.HasTau`,
and Mathlib's `Language`.

## Main definitions

- `ActTau`: visible actions `A` extended with the silent action `τ`, with a `Cslib.HasTau` instance.
- `TermLTS` / `ProcessGraph`: labelled transition system with explicit termination predicate `↓`
  (extending `Cslib.LTS`) and designated initial state `↑` (Definition 1, `def:tsspace`).
- `TermLTS.MultiStep`, `TermLTS.TauSteps`, `TermLTS.OptStep`, `TermLTS.Reachable`,
  `ProcessGraph.language`: multi-step traces, `τ`-reachability, optional-`τ` steps, and accepted
  language.
- `TermLTS.IsStrongBisim`, `TermLTS.StrongBisim` (Definition 2).
- `TermLTS.IsBranchingBisim`, `TermLTS.BranchingBisim`, `TermLTS.IsInert` (Definition 3).
- `ProcessGraph.StrongBisim`, `ProcessGraph.BranchingBisim`, `Process`, `IsRegular`.
- `TermLTS.IsDeterministic`, `ProcessGraph.IsDeterministic` (Definition 4).

## Main results

- `TermLTS.strongBisim_equivalence` and `TermLTS.branchingBisim_equivalence`: Theorem 1 — strong
  bisimilarity and branching bisimilarity are equivalence relations on labelled transition systems.
- `ProcessGraph.BranchingBisim.language_eq`: branching bisimilar process graphs accept the same
  language.
- `branchingBisim_het_iff_sum`: heterogeneous branching bisimilarity between two process graphs
  agrees with homogeneous branching bisimilarity on their disjoint-union LTS.
-/

public section

namespace Papers.arxiv_2502_08345

universe u v w

/-- Actions over an alphabet `A` extended with the silent/unobservable action `τ` (`𝒜_τ`). -/
inductive ActTau (A : Type v) : Type v where
  /-- An observable action `a ∈ 𝒜`. -/
  | act (a : A) : ActTau A
  /-- The silent (unobservable) action `τ`. -/
  | tau : ActTau A
  deriving DecidableEq

/-- `ActTau A` carries a canonical `Cslib.HasTau` instance with `τ := ActTau.tau`. -/
instance instHasTauActTau {A : Type v} : Cslib.HasTau (ActTau A) where
  τ := ActTau.tau

@[simp]
theorem actTau_tau_eq {A : Type v} : (Cslib.HasTau.τ : ActTau A) = ActTau.tau := rfl

instance instFintypeActTau {A : Type v} [Fintype A] : Fintype (ActTau A) :=
  Fintype.ofEquiv (Option A)
    { toFun := fun o ↦ o.elim ActTau.tau ActTau.act
      invFun := fun
        | .act a => some a
        | .tau => none
      left_inv := fun o ↦ by cases o <;> rfl
      right_inv := fun a ↦ by cases a <;> rfl }

instance instNonemptyActTau {A : Type v} : Nonempty (ActTau A) := ⟨.tau⟩

/-- A labelled transition system with explicit termination predicate `↓`
(Definition 1, `def:tsspace`), extending `Cslib.LTS`. -/
@[ext]
structure TermLTS (State : Type u) (A : Type v) extends Cslib.LTS State (ActTau A) where
  /-- The set (predicate) of final, accepting, or terminating states `↓`. -/
  Term : State → Prop

/-- A process graph is a labelled transition system with a designated initial state `↑`
(Definition 1, `def:tsspace`). -/
structure ProcessGraph (A : Type v) where
  /-- The state space `𝒮`. -/
  State : Type u
  /-- The underlying labelled transition system with termination. -/
  lts : TermLTS State A
  /-- The initial (root) state `↑`. -/
  init : State

namespace TermLTS

variable {State : Type u} {A : Type v} (L : TermLTS State A)

/-- Silent multi-step reachability `s ↠_ε t`, defined via `Cslib.LTS.τSTr`. -/
def TauSteps (s t : State) : Prop :=
  L.toLTS.τSTr s t

/-- Reflexivity of `TauSteps`. -/
theorem TauSteps.refl (s : State) : L.TauSteps s s :=
  Relation.ReflTransGen.refl

/-- Single `τ`-step lifts to `TauSteps`. -/
theorem TauSteps.single {s t : State} (h : L.Tr s .tau t) : L.TauSteps s t :=
  Relation.ReflTransGen.single h

/-- Transitivity of `TauSteps`. -/
theorem TauSteps.trans {s t u : State} (h₁ : L.TauSteps s t) (h₂ : L.TauSteps t u) :
    L.TauSteps s u :=
  Relation.ReflTransGen.trans h₁ h₂

/-- Head extension of `TauSteps`. -/
theorem TauSteps.head {s t u : State} (h₁ : L.Tr s .tau t) (h₂ : L.TauSteps t u) :
    L.TauSteps s u :=
  Relation.ReflTransGen.head h₁ h₂

/-- Tail extension of `TauSteps`. -/
theorem TauSteps.tail {s t u : State} (h₁ : L.TauSteps s t) (h₂ : L.Tr t .tau u) :
    L.TauSteps s u :=
  Relation.ReflTransGen.tail h₁ h₂

/-- Induction principle for `TauSteps`. -/
theorem TauSteps.rec_tail {motive : State → State → Prop}
    (refl : ∀ s, motive s s)
    (tail : ∀ {s t u}, L.TauSteps s t → L.Tr t .tau u → motive s t → motive s u)
    {s t : State} (h : L.TauSteps s t) : motive s t := by
  induction h with
  | refl => exact refl _
  | tail hst htu ih => exact tail hst htu ih

/-- Optional-`τ` transition `s →^(a) t`: either `s →^a t`, or `a = τ` and `s = t`. -/
def OptStep (s : State) (a : ActTau A) (t : State) : Prop :=
  L.Tr s a t ∨ (a = .tau ∧ s = t)

/-- Any real transition is an optional-`τ` transition. -/
theorem OptStep.of_tr {s t : State} {a : ActTau A} (h : L.Tr s a t) : L.OptStep s a t :=
  Or.inl h

/-- Staying put is an optional-`τ` transition for `a = τ`. -/
theorem OptStep.refl_tau (s : State) : L.OptStep s .tau s :=
  Or.inr ⟨rfl, rfl⟩

/-- Characterisation of `OptStep`. -/
theorem optStep_iff {s t : State} {a : ActTau A} :
    L.OptStep s a t ↔ L.Tr s a t ∨ (a = .tau ∧ s = t) := Iff.rfl

/-- Observable multi-step transition relation `s ↠_w t` for `w ∈ 𝒜*` (Section 2). -/
inductive MultiStep : State → List A → State → Prop where
  | refl (s : State) : MultiStep s [] s
  | act {s t u : State} {a : A} {w : List A} :
      L.Tr s (.act a) t → MultiStep t w u → MultiStep s (a :: w) u
  | tau {s t u : State} {w : List A} :
      L.Tr s .tau t → MultiStep t w u → MultiStep s w u

/-- Multi-step composition along concatenated observable words. -/
theorem MultiStep.trans {s t u : State} {w₁ w₂ : List A}
    (h₁ : L.MultiStep s w₁ t) (h₂ : L.MultiStep t w₂ u) : L.MultiStep s (w₁ ++ w₂) u := by
  induction h₁ with
  | refl => simpa using h₂
  | act hstep _ ih => exact .act hstep (ih h₂)
  | tau hstep _ ih => exact .tau hstep (ih h₂)

/-- `s ↠_ε t` coincides with `TauSteps s t`. -/
theorem multiStep_nil_iff {s t : State} : L.MultiStep s [] t ↔ L.TauSteps s t := by
  constructor
  · intro h
    generalize hw : ([] : List A) = w at h
    induction h with
    | refl => exact .refl L _
    | act => cases hw
    | tau hstep _ ih => exact .head L hstep (ih hw)
  · intro h
    induction h with
    | refl => exact .refl _
    | tail _ hstep ih => exact ih.trans L (.tau hstep (.refl _))

/-- Prepending `TauSteps` to a `MultiStep` preserves the observable word. -/
theorem MultiStep.of_tauSteps_left {s t u : State} {w : List A}
    (h₁ : L.TauSteps s t) (h₂ : L.MultiStep t w u) : L.MultiStep s w u := by
  simpa using (L.multiStep_nil_iff.mpr h₁).trans L h₂

/-- Appending `TauSteps` to a `MultiStep` preserves the observable word. -/
theorem MultiStep.of_tauSteps_right {s t u : State} {w : List A}
    (h₁ : L.MultiStep s w t) (h₂ : L.TauSteps t u) : L.MultiStep s w u := by
  simpa using h₁.trans L (L.multiStep_nil_iff.mpr h₂)

/-- Single observable transition lifts to `MultiStep`. -/
theorem MultiStep.single_act {s t : State} {a : A} (h : L.Tr s (.act a) t) :
    L.MultiStep s [a] t :=
  .act h (.refl t)

/-- Reachability `s ↠ t`: there exists `w ∈ 𝒜*` with `s ↠_w t`. -/
@[expose] def Reachable (s t : State) : Prop :=
  ∃ w : List A, L.MultiStep s w t

/-- Every state is reachable from itself. -/
theorem Reachable.refl (s : State) : L.Reachable s s := ⟨[], .refl s⟩

/-- Reachability is transitive. -/
theorem Reachable.trans {s t u : State} (h₁ : L.Reachable s t) (h₂ : L.Reachable t u) :
    L.Reachable s u := by
  rcases h₁ with ⟨w₁, hw₁⟩
  rcases h₂ with ⟨w₂, hw₂⟩
  exact ⟨w₁ ++ w₂, hw₁.trans L hw₂⟩

/-- Strong bisimulation on a labelled transition system (Definition 2). -/
@[expose] def IsStrongBisim (R : State → State → Prop) : Prop :=
  (∀ ⦃s t⦄, R s t → R t s) ∧
  ∀ ⦃s t⦄, R s t →
    (∀ a s', L.Tr s a s' → ∃ t', L.Tr t a t' ∧ R s' t') ∧
    (L.Term s → L.Term t)

/-- Strong bisimilarity `s ⟷ t` on a labelled transition system (Definition 2). -/
@[expose] def StrongBisim (s t : State) : Prop :=
  ∃ R, L.IsStrongBisim R ∧ R s t

/-- Branching bisimulation on a labelled transition system (Definition 3). -/
@[expose] def IsBranchingBisim (R : State → State → Prop) : Prop :=
  (∀ ⦃s t⦄, R s t → R t s) ∧
  ∀ ⦃s t⦄, R s t →
    (∀ a s', L.Tr s a s' →
      ∃ t' t'', L.TauSteps t t'' ∧ L.OptStep t'' a t' ∧ R s t'' ∧ R s' t') ∧
    (L.Term s → ∃ t', L.TauSteps t t' ∧ L.Term t')

/-- Branching bisimilarity `s ⟷_b t` on a labelled transition system (Definition 3). -/
@[expose] def BranchingBisim (s t : State) : Prop :=
  ∃ R, L.IsBranchingBisim R ∧ R s t

/-- A `τ`-step `s →^τ t` is inert iff `s ⟷_b t` (Definition 3). -/
@[expose] def IsInert (s t : State) : Prop :=
  L.Tr s .tau t ∧ L.BranchingBisim s t

/-- Determinism of a labelled transition system (Definition 4):
at most one successor per label (matching `Cslib.LTS.Deterministic`) and `τ`-exclusivity. -/
structure IsDeterministic : Prop where
  /-- For every state `s` and label `a ∈ 𝒜_τ`, there is at most one `t` with `s →^a t`. -/
  det : L.toLTS.Deterministic
  /-- Whenever `s →^τ t`, no visible action `a ∈ 𝒜` can be taken from `s`. -/
  tau_exclusive : ∀ s t, L.Tr s .tau t → ∀ (a : A) u, ¬ L.Tr s (.act a) u

/-- Language accepted from a state `s` in `L`. -/
@[expose] def languageFrom (s : State) : Language A :=
  { w : List A | ∃ t, L.MultiStep s w t ∧ L.Term t }

/-- A word `w` belongs to `L.languageFrom s` iff `s` can reach some terminating state via `w`. -/
theorem mem_languageFrom_iff {s : State} {w : List A} :
    w ∈ L.languageFrom s ↔ ∃ t, L.MultiStep s w t ∧ L.Term t := Iff.rfl

private theorem tauSteps_match_of_branching {R : State → State → Prop} (hR : L.IsBranchingBisim R)
    {s s' t : State} (hst : R s t) (hτ : L.TauSteps s s') :
    ∃ t', L.TauSteps t t' ∧ R s' t' := by
  induction hτ generalizing t with
  | refl => exact ⟨t, .refl L t, hst⟩
  | @tail u v _ hstep ih =>
    obtain ⟨t₁, ht₁, huv⟩ := ih hst
    obtain ⟨t', t'', ht'', hopt, _, hv⟩ := (hR.2 huv).1 .tau v hstep
    refine ⟨t', ht₁.trans L (ht''.trans L ?_), hv⟩
    rcases hopt with htr | ⟨_, rfl⟩
    · exact .single L htr
    · exact .refl L t''

/-- Theorem 1 (strong bisimilarity): strong bisimilarity is an equivalence relation. -/
theorem strongBisim_equivalence : Equivalence L.StrongBisim := by
  refine ⟨?_, ?_, ?_⟩
  · intro s
    refine ⟨Eq, ⟨fun _ _ h ↦ h.symm, ?_⟩, rfl⟩
    rintro x _ rfl
    exact ⟨fun a s' h ↦ ⟨s', h, rfl⟩, id⟩
  · rintro s t ⟨R, hR, hst⟩
    exact ⟨R, hR, hR.1 hst⟩
  · rintro s u t ⟨R₁, hR₁, hsu⟩ ⟨R₂, hR₂, hut⟩
    let R : State → State → Prop := fun x y ↦ (∃ z, R₁ x z ∧ R₂ z y) ∨ (∃ z, R₂ x z ∧ R₁ z y)
    refine ⟨R, ⟨?_, ?_⟩, Or.inl ⟨u, hsu, hut⟩⟩
    · rintro x y (⟨z, h₁, h₂⟩ | ⟨z, h₁, h₂⟩)
      · exact Or.inr ⟨z, hR₂.1 h₂, hR₁.1 h₁⟩
      · exact Or.inl ⟨z, hR₁.1 h₂, hR₂.1 h₁⟩
    · rintro x y (⟨z, h₁, h₂⟩ | ⟨z, h₁, h₂⟩)
      · refine ⟨fun a x' hx ↦ ?_, fun hx ↦ (hR₂.2 h₂).2 ((hR₁.2 h₁).2 hx)⟩
        obtain ⟨z', hz, hxz⟩ := (hR₁.2 h₁).1 a x' hx
        obtain ⟨y', hy, hzy⟩ := (hR₂.2 h₂).1 a z' hz
        exact ⟨y', hy, Or.inl ⟨z', hxz, hzy⟩⟩
      · refine ⟨fun a x' hx ↦ ?_, fun hx ↦ (hR₁.2 h₂).2 ((hR₂.2 h₁).2 hx)⟩
        obtain ⟨z', hz, hxz⟩ := (hR₂.2 h₁).1 a x' hx
        obtain ⟨y', hy, hzy⟩ := (hR₁.2 h₂).1 a z' hz
        exact ⟨y', hy, Or.inr ⟨z', hxz, hzy⟩⟩

private theorem branching_comp_step {R₁ R₂ : State → State → Prop}
    (hR₁ : L.IsBranchingBisim R₁) (hR₂ : L.IsBranchingBisim R₂)
    {x z y : State} (h₁ : R₁ x z) (h₂ : R₂ z y) :
    (∀ a x', L.Tr x a x' →
      ∃ y' y'', L.TauSteps y y'' ∧ L.OptStep y'' a y' ∧
        (∃ w, R₁ x w ∧ R₂ w y'') ∧ (∃ w, R₁ x' w ∧ R₂ w y')) ∧
    (L.Term x → ∃ y', L.TauSteps y y' ∧ L.Term y') := by
  refine ⟨?_, ?_⟩
  · intro a x' hx
    obtain ⟨z', z'', hz'', hopt, hxz'', hx'z'⟩ := (hR₁.2 h₁).1 a x' hx
    obtain ⟨y₁, hy₁, hz''y₁⟩ := L.tauSteps_match_of_branching hR₂ h₂ hz''
    rcases hopt with htr | ⟨rfl, rfl⟩
    · obtain ⟨y', y'', hy'', hopt', hz''y'', hz'y'⟩ := (hR₂.2 hz''y₁).1 a z' htr
      exact ⟨y', y'', hy₁.trans L hy'', hopt', ⟨z'', hxz'', hz''y''⟩, ⟨z', hx'z', hz'y'⟩⟩
    · exact ⟨y₁, y₁, hy₁, .refl_tau L y₁, ⟨z'', hxz'', hz''y₁⟩, ⟨z'', hx'z', hz''y₁⟩⟩
  · intro hx
    obtain ⟨z', hz', hz't⟩ := (hR₁.2 h₁).2 hx
    obtain ⟨y₁, hy₁, hz'y₁⟩ := L.tauSteps_match_of_branching hR₂ h₂ hz'
    obtain ⟨y', hy', hy't⟩ := (hR₂.2 hz'y₁).2 hz't
    exact ⟨y', hy₁.trans L hy', hy't⟩

/-- Theorem 1 (branching bisimilarity): branching bisimilarity is an equivalence relation. -/
theorem branchingBisim_equivalence : Equivalence L.BranchingBisim := by
  refine ⟨?_, ?_, ?_⟩
  · intro s
    refine ⟨Eq, ⟨fun _ _ h ↦ h.symm, ?_⟩, rfl⟩
    rintro x _ rfl
    exact ⟨fun a s' h ↦ ⟨s', x, .refl L x, .of_tr L h, rfl, rfl⟩, fun hx ↦ ⟨x, .refl L x, hx⟩⟩
  · rintro s t ⟨R, hR, hst⟩
    exact ⟨R, hR, hR.1 hst⟩
  · rintro s u t ⟨R₁, hR₁, hsu⟩ ⟨R₂, hR₂, hut⟩
    let R : State → State → Prop := fun x y ↦ (∃ z, R₁ x z ∧ R₂ z y) ∨ (∃ z, R₂ x z ∧ R₁ z y)
    refine ⟨R, ⟨?_, ?_⟩, Or.inl ⟨u, hsu, hut⟩⟩
    · rintro x y (⟨z, h₁, h₂⟩ | ⟨z, h₁, h₂⟩)
      · exact Or.inr ⟨z, hR₂.1 h₂, hR₁.1 h₁⟩
      · exact Or.inl ⟨z, hR₁.1 h₂, hR₂.1 h₁⟩
    · rintro x y (⟨z, h₁, h₂⟩ | ⟨z, h₁, h₂⟩)
      · obtain ⟨hstep, hterm⟩ := L.branching_comp_step hR₁ hR₂ h₁ h₂
        exact ⟨fun a x' hx ↦ by
          obtain ⟨y', y'', hy'', hopt, hxy'', hx'y'⟩ := hstep a x' hx
          exact ⟨y', y'', hy'', hopt, Or.inl hxy'', Or.inl hx'y'⟩, hterm⟩
      · obtain ⟨hstep, hterm⟩ := L.branching_comp_step hR₂ hR₁ h₁ h₂
        exact ⟨fun a x' hx ↦ by
          obtain ⟨y', y'', hy'', hopt, hxy'', hx'y'⟩ := hstep a x' hx
          exact ⟨y', y'', hy'', hopt, Or.inr hxy'', Or.inr hx'y'⟩, hterm⟩

/-- Disjoint union of two labelled transition systems over the same action alphabet `A`. -/
def sum {S₁ : Type u} {S₂ : Type w} (L₁ : TermLTS S₁ A) (L₂ : TermLTS S₂ A) :
    TermLTS (S₁ ⊕ S₂) A where
  Tr s a t :=
    match s, t with
    | .inl s₁, .inl t₁ => L₁.Tr s₁ a t₁
    | .inr s₂, .inr t₂ => L₂.Tr s₂ a t₂
    | _, _ => False
  Term s :=
    match s with
    | .inl s₁ => L₁.Term s₁
    | .inr s₂ => L₂.Term s₂

/-- Characterisation of `TauSteps` starting in the left component of `L₁.sum L₂`. -/
theorem sum_tauSteps_inl_iff {S₁ : Type u} {S₂ : Type w}
    {L₁ : TermLTS S₁ A} {L₂ : TermLTS S₂ A} {s₁ : S₁} {y : S₁ ⊕ S₂} :
    (L₁.sum L₂).TauSteps (.inl s₁) y ↔ ∃ t₁, y = .inl t₁ ∧ L₁.TauSteps s₁ t₁ := by
  constructor
  · intro h
    generalize hx : (Sum.inl s₁ : S₁ ⊕ S₂) = x at h
    induction h generalizing s₁ with
    | refl => exact ⟨s₁, hx.symm, .refl L₁ s₁⟩
    | @tail u v _ hstep ih =>
      obtain ⟨u₁, rfl, hu₁⟩ := ih hx
      cases v with
      | inl v₁ => exact ⟨v₁, rfl, hu₁.tail L₁ hstep⟩
      | inr v₂ => exact False.elim hstep
  · rintro ⟨t₁, rfl, h⟩
    induction h with
    | refl => exact .refl _ _
    | tail _ hstep ih => exact ih.tail _ hstep

/-- Characterisation of `TauSteps` starting in the right component of `L₁.sum L₂`. -/
theorem sum_tauSteps_inr_iff {S₁ : Type u} {S₂ : Type w}
    {L₁ : TermLTS S₁ A} {L₂ : TermLTS S₂ A} {s₂ : S₂} {y : S₁ ⊕ S₂} :
    (L₁.sum L₂).TauSteps (.inr s₂) y ↔ ∃ t₂, y = .inr t₂ ∧ L₂.TauSteps s₂ t₂ := by
  constructor
  · intro h
    generalize hx : (Sum.inr s₂ : S₁ ⊕ S₂) = x at h
    induction h generalizing s₂ with
    | refl => exact ⟨s₂, hx.symm, .refl L₂ s₂⟩
    | @tail u v _ hstep ih =>
      obtain ⟨u₂, rfl, hu₂⟩ := ih hx
      cases v with
      | inl v₁ => exact False.elim hstep
      | inr v₂ => exact ⟨v₂, rfl, hu₂.tail L₂ hstep⟩
  · rintro ⟨t₂, rfl, h⟩
    induction h with
    | refl => exact .refl _ _
    | tail _ hstep ih => exact ih.tail _ hstep

end TermLTS

/-! ## Heterogeneous strong and branching bisimulation between two LTSs -/

/-- Heterogeneous strong bisimulation between `L₁` and `L₂` over the same action alphabet `A`. -/
structure IsStrongBisimHet {S₁ : Type u} {S₂ : Type w} {A : Type v}
    (L₁ : TermLTS S₁ A) (L₂ : TermLTS S₂ A) (R : S₁ → S₂ → Prop) : Prop where
  /-- Forward transition transfer. -/
  fwd_tr : ∀ ⦃s₁ s₂⦄, R s₁ s₂ → ∀ a s₁', L₁.Tr s₁ a s₁' → ∃ s₂', L₂.Tr s₂ a s₂' ∧ R s₁' s₂'
  /-- Backward transition transfer. -/
  bwd_tr : ∀ ⦃s₁ s₂⦄, R s₁ s₂ → ∀ a s₂', L₂.Tr s₂ a s₂' → ∃ s₁', L₁.Tr s₁ a s₁' ∧ R s₁' s₂'
  /-- Forward termination transfer. -/
  fwd_term : ∀ ⦃s₁ s₂⦄, R s₁ s₂ → L₁.Term s₁ → L₂.Term s₂
  /-- Backward termination transfer. -/
  bwd_term : ∀ ⦃s₁ s₂⦄, R s₁ s₂ → L₂.Term s₂ → L₁.Term s₁

/-- Heterogeneous branching bisimulation between `L₁` and `L₂` over the same action alphabet `A`. -/
structure IsBranchingBisimHet {S₁ : Type u} {S₂ : Type w} {A : Type v}
    (L₁ : TermLTS S₁ A) (L₂ : TermLTS S₂ A) (R : S₁ → S₂ → Prop) : Prop where
  /-- Forward branching transition transfer. -/
  fwd_tr : ∀ ⦃s₁ s₂⦄, R s₁ s₂ → ∀ a s₁', L₁.Tr s₁ a s₁' →
    ∃ s₂' s₂'', L₂.TauSteps s₂ s₂'' ∧ L₂.OptStep s₂'' a s₂' ∧ R s₁ s₂'' ∧ R s₁' s₂'
  /-- Backward branching transition transfer. -/
  bwd_tr : ∀ ⦃s₁ s₂⦄, R s₁ s₂ → ∀ a s₂', L₂.Tr s₂ a s₂' →
    ∃ s₁' s₁'', L₁.TauSteps s₁ s₁'' ∧ L₁.OptStep s₁'' a s₁' ∧ R s₁'' s₂ ∧ R s₁' s₂'
  /-- Forward termination transfer (modulo `τ`-steps). -/
  fwd_term : ∀ ⦃s₁ s₂⦄, R s₁ s₂ → L₁.Term s₁ → ∃ s₂', L₂.TauSteps s₂ s₂' ∧ L₂.Term s₂'
  /-- Backward termination transfer (modulo `τ`-steps). -/
  bwd_term : ∀ ⦃s₁ s₂⦄, R s₁ s₂ → L₂.Term s₂ → ∃ s₁', L₁.TauSteps s₁ s₁' ∧ L₁.Term s₁'

/-- Any heterogeneous strong bisimulation is a heterogeneous branching bisimulation. -/
theorem IsStrongBisimHet.toBranching {S₁ : Type u} {S₂ : Type w} {A : Type v}
    {L₁ : TermLTS S₁ A} {L₂ : TermLTS S₂ A} {R : S₁ → S₂ → Prop}
    (hR : IsStrongBisimHet L₁ L₂ R) : IsBranchingBisimHet L₁ L₂ R where
  fwd_tr _ _ h a s₁' htr := by
    obtain ⟨s₂', htr', hr'⟩ := hR.fwd_tr h a s₁' htr
    exact ⟨s₂', _, .refl L₂ _, .of_tr L₂ htr', h, hr'⟩
  bwd_tr _ _ h a s₂' htr := by
    obtain ⟨s₁', htr', hr'⟩ := hR.bwd_tr h a s₂' htr
    exact ⟨s₁', _, .refl L₁ _, .of_tr L₁ htr', h, hr'⟩
  fwd_term _ _ h ht := ⟨_, .refl L₂ _, hR.fwd_term h ht⟩
  bwd_term _ _ h ht := ⟨_, .refl L₁ _, hR.bwd_term h ht⟩

/-- Flipping a heterogeneous branching bisimulation yields one in the opposite direction. -/
theorem IsBranchingBisimHet.symm {S₁ : Type u} {S₂ : Type w} {A : Type v}
    {L₁ : TermLTS S₁ A} {L₂ : TermLTS S₂ A} {R : S₁ → S₂ → Prop}
    (hR : IsBranchingBisimHet L₁ L₂ R) :
    IsBranchingBisimHet L₂ L₁ (fun s₂ s₁ ↦ R s₁ s₂) where
  fwd_tr _ _ h a s₂' htr := hR.bwd_tr h a s₂' htr
  bwd_tr _ _ h a s₁' htr := hR.fwd_tr h a s₁' htr
  fwd_term _ _ h ht := hR.bwd_term h ht
  bwd_term _ _ h ht := hR.fwd_term h ht

/-- Forward `TauSteps` transfer along a heterogeneous branching bisimulation. -/
theorem IsBranchingBisimHet.fwd_tauSteps {S₁ : Type u} {S₂ : Type w} {A : Type v}
    {L₁ : TermLTS S₁ A} {L₂ : TermLTS S₂ A} {R : S₁ → S₂ → Prop}
    (hR : IsBranchingBisimHet L₁ L₂ R) {s₁ s₁' : S₁} {s₂ : S₂}
    (h : R s₁ s₂) (hτ : L₁.TauSteps s₁ s₁') : ∃ s₂', L₂.TauSteps s₂ s₂' ∧ R s₁' s₂' := by
  induction hτ generalizing s₂ with
  | refl => exact ⟨s₂, .refl L₂ s₂, h⟩
  | @tail u v _ hstep ih =>
    obtain ⟨t₁, ht₁, huv⟩ := ih h
    obtain ⟨t', t'', ht'', hopt, _, hv⟩ := hR.fwd_tr huv .tau v hstep
    refine ⟨t', ht₁.trans L₂ (ht''.trans L₂ ?_), hv⟩
    rcases hopt with htr | ⟨_, rfl⟩
    · exact .single L₂ htr
    · exact .refl L₂ t''

/-- Backward `TauSteps` transfer along a heterogeneous branching bisimulation. -/
theorem IsBranchingBisimHet.bwd_tauSteps {S₁ : Type u} {S₂ : Type w} {A : Type v}
    {L₁ : TermLTS S₁ A} {L₂ : TermLTS S₂ A} {R : S₁ → S₂ → Prop}
    (hR : IsBranchingBisimHet L₁ L₂ R) {s₁ : S₁} {s₂ s₂' : S₂}
    (h : R s₁ s₂) (hτ : L₂.TauSteps s₂ s₂') : ∃ s₁', L₁.TauSteps s₁ s₁' ∧ R s₁' s₂' :=
  hR.symm.fwd_tauSteps h hτ

/-- Composition of heterogeneous branching bisimulations is a heterogeneous branching
bisimulation. -/
theorem IsBranchingBisimHet.comp {S₁ : Type u} {S₂ : Type w} {S₃ : Type*} {A : Type v}
    {L₁ : TermLTS S₁ A} {L₂ : TermLTS S₂ A} {L₃ : TermLTS S₃ A}
    {R₁ : S₁ → S₂ → Prop} {R₂ : S₂ → S₃ → Prop}
    (hR₁ : IsBranchingBisimHet L₁ L₂ R₁) (hR₂ : IsBranchingBisimHet L₂ L₃ R₂) :
    IsBranchingBisimHet L₁ L₃ (fun s₁ s₃ ↦ ∃ s₂, R₁ s₁ s₂ ∧ R₂ s₂ s₃) where
  fwd_tr := by
    rintro s₁ s₃ ⟨s₂, h₁, h₂⟩ a s₁' htr
    obtain ⟨s₂', s₂'', hs₂'', hopt, h₁'', h₁'⟩ := hR₁.fwd_tr h₁ a s₁' htr
    obtain ⟨t₁, ht₁, h₂t₁⟩ := hR₂.fwd_tauSteps h₂ hs₂''
    rcases hopt with htr₂ | ⟨rfl, rfl⟩
    · obtain ⟨s₃', s₃'', hs₃'', hopt', h₂'', h₂'⟩ := hR₂.fwd_tr h₂t₁ a s₂' htr₂
      exact ⟨s₃', s₃'', ht₁.trans L₃ hs₃'', hopt', ⟨s₂'', h₁'', h₂''⟩, ⟨s₂', h₁', h₂'⟩⟩
    · exact ⟨t₁, t₁, ht₁, .refl_tau L₃ t₁, ⟨s₂'', h₁'', h₂t₁⟩, ⟨s₂'', h₁', h₂t₁⟩⟩
  bwd_tr := by
    rintro s₁ s₃ ⟨s₂, h₁, h₂⟩ a s₃' htr
    obtain ⟨s₂', s₂'', hs₂'', hopt, h₂'', h₂'⟩ := hR₂.bwd_tr h₂ a s₃' htr
    obtain ⟨t₁, ht₁, h₁t₁⟩ := hR₁.bwd_tauSteps h₁ hs₂''
    rcases hopt with htr₂ | ⟨rfl, rfl⟩
    · obtain ⟨s₁', s₁'', hs₁'', hopt', h₁'', h₁'⟩ := hR₁.bwd_tr h₁t₁ a s₂' htr₂
      exact ⟨s₁', s₁'', ht₁.trans L₁ hs₁'', hopt', ⟨s₂'', h₁'', h₂''⟩, ⟨s₂', h₁', h₂'⟩⟩
    · exact ⟨t₁, t₁, ht₁, .refl_tau L₁ t₁, ⟨s₂'', h₁t₁, h₂''⟩, ⟨s₂'', h₁t₁, h₂'⟩⟩
  fwd_term := by
    rintro s₁ s₃ ⟨s₂, h₁, h₂⟩ ht
    obtain ⟨s₂', hs₂', ht₂⟩ := hR₁.fwd_term h₁ ht
    obtain ⟨t₁, ht₁, h₂t₁⟩ := hR₂.fwd_tauSteps h₂ hs₂'
    obtain ⟨s₃', hs₃', ht₃⟩ := hR₂.fwd_term h₂t₁ ht₂
    exact ⟨s₃', ht₁.trans L₃ hs₃', ht₃⟩
  bwd_term := by
    rintro s₁ s₃ ⟨s₂, h₁, h₂⟩ ht
    obtain ⟨s₂', hs₂', ht₂⟩ := hR₂.bwd_term h₂ ht
    obtain ⟨t₁, ht₁, h₁t₁⟩ := hR₁.bwd_tauSteps h₁ hs₂'
    obtain ⟨s₁', hs₁', ht₁'⟩ := hR₁.bwd_term h₁t₁ ht₂
    exact ⟨s₁', ht₁.trans L₁ hs₁', ht₁'⟩

/-- Forward `MultiStep` transfer along a heterogeneous branching bisimulation. -/
theorem IsBranchingBisimHet.fwd_multiStep {S₁ : Type u} {S₂ : Type w} {A : Type v}
    {L₁ : TermLTS S₁ A} {L₂ : TermLTS S₂ A} {R : S₁ → S₂ → Prop}
    (hR : IsBranchingBisimHet L₁ L₂ R) {s₁ s₁' : S₁} {s₂ : S₂} {w : List A}
    (h : R s₁ s₂) (hm : L₁.MultiStep s₁ w s₁') :
    ∃ s₂', L₂.MultiStep s₂ w s₂' ∧ R s₁' s₂' := by
  induction hm generalizing s₂ with
  | refl => exact ⟨s₂, .refl s₂, h⟩
  | @act x y z a w htr _ ih =>
    obtain ⟨t', t'', ht'', hopt, _, hyt'⟩ := hR.fwd_tr h (.act a) y htr
    rcases hopt with htr₂ | ⟨heq, _⟩
    · obtain ⟨s₂', hm₂, hzs₂'⟩ := ih hyt'
      exact ⟨s₂', .of_tauSteps_left L₂ ht'' (.act htr₂ hm₂), hzs₂'⟩
    · cases heq
  | @tau x y z w htr _ ih =>
    obtain ⟨t', t'', ht'', hopt, _, hyt'⟩ := hR.fwd_tr h .tau y htr
    have ht' : L₂.TauSteps s₂ t' := by
      rcases hopt with htr₂ | ⟨_, rfl⟩
      · exact ht''.tail L₂ htr₂
      · exact ht''
    obtain ⟨s₂', hm₂, hzs₂'⟩ := ih hyt'
    exact ⟨s₂', .of_tauSteps_left L₂ ht' hm₂, hzs₂'⟩

/-- Synced/transient helper for constructing heterogeneous branching bisimulations where transient
states in `L₂` are non-terminating and execute only inert `τ`-steps converging to a synced state. -/
theorem IsBranchingBisimHet.of_synced {S₁ : Type u} {S₂ : Type w} {A : Type v}
    {L₁ : TermLTS S₁ A} {L₂ : TermLTS S₂ A}
    (Sync Trans : S₁ → S₂ → Prop)
    (hsync_fwd : ∀ ⦃s₁ s₂⦄, Sync s₁ s₂ → ∀ a s₁', L₁.Tr s₁ a s₁' →
      ∃ s₂', L₂.Tr s₂ a s₂' ∧ (Sync s₁' s₂' ∨ Trans s₁' s₂'))
    (hsync_bwd : ∀ ⦃s₁ s₂⦄, Sync s₁ s₂ → ∀ a s₂', L₂.Tr s₂ a s₂' →
      (∃ s₁', L₁.Tr s₁ a s₁' ∧ (Sync s₁' s₂' ∨ Trans s₁' s₂')) ∨
      (a = .tau ∧ (Sync s₁ s₂' ∨ Trans s₁ s₂')))
    (hsync_term : ∀ ⦃s₁ s₂⦄, Sync s₁ s₂ → (L₁.Term s₁ ↔ L₂.Term s₂))
    (htrans_not_term : ∀ ⦃s₁ s₂⦄, Trans s₁ s₂ → ¬ L₂.Term s₂)
    (htrans_bwd : ∀ ⦃s₁ s₂⦄, Trans s₁ s₂ → ∀ a s₂', L₂.Tr s₂ a s₂' →
      a = .tau ∧ (Sync s₁ s₂' ∨ Trans s₁ s₂'))
    (htrans_conv : ∀ ⦃s₁ s₂⦄, Trans s₁ s₂ →
      ∃ s₂', L₂.TauSteps s₂ s₂' ∧ Sync s₁ s₂') :
    IsBranchingBisimHet L₁ L₂ (fun s₁ s₂ ↦ Sync s₁ s₂ ∨ Trans s₁ s₂) where
  fwd_tr := by
    rintro s₁ s₂ (hs | ht) a s₁' htr
    · obtain ⟨s₂', htr₂, hr'⟩ := hsync_fwd hs a s₁' htr
      exact ⟨s₂', s₂, .refl L₂ s₂, .of_tr L₂ htr₂, Or.inl hs, hr'⟩
    · obtain ⟨s₂'', hτ, hs''⟩ := htrans_conv ht
      obtain ⟨s₂', htr₂, hr'⟩ := hsync_fwd hs'' a s₁' htr
      exact ⟨s₂', s₂'', hτ, .of_tr L₂ htr₂, Or.inl hs'', hr'⟩
  bwd_tr := by
    rintro s₁ s₂ (hs | ht) a s₂' htr
    · rcases hsync_bwd hs a s₂' htr with ⟨s₁', htr₁, hr'⟩ | ⟨rfl, hr'⟩
      · exact ⟨s₁', s₁, .refl L₁ s₁, .of_tr L₁ htr₁, Or.inl hs, hr'⟩
      · exact ⟨s₁, s₁, .refl L₁ s₁, .refl_tau L₁ s₁, Or.inl hs, hr'⟩
    · obtain ⟨rfl, hr'⟩ := htrans_bwd ht a s₂' htr
      exact ⟨s₁, s₁, .refl L₁ s₁, .refl_tau L₁ s₁, Or.inr ht, hr'⟩
  fwd_term := by
    rintro s₁ s₂ (hs | ht) hterm
    · exact ⟨s₂, .refl L₂ s₂, (hsync_term hs).mp hterm⟩
    · obtain ⟨s₂', hτ, hs'⟩ := htrans_conv ht
      exact ⟨s₂', hτ, (hsync_term hs').mp hterm⟩
  bwd_term := by
    rintro s₁ s₂ (hs | ht) hterm
    · exact ⟨s₁, .refl L₁ s₁, (hsync_term hs).mpr hterm⟩
    · exact False.elim (htrans_not_term ht hterm)

/-- Heterogeneous branching bisimilarity between `s₁ ∈ L₁` and `s₂ ∈ L₂` coincides with
homogeneous branching bisimilarity between `.inl s₁` and `.inr s₂` in `L₁.sum L₂`. -/
theorem branchingBisim_het_iff_sum {S₁ : Type u} {S₂ : Type w} {A : Type v}
    {L₁ : TermLTS S₁ A} {L₂ : TermLTS S₂ A} {s₁ : S₁} {s₂ : S₂} :
    (∃ R, IsBranchingBisimHet L₁ L₂ R ∧ R s₁ s₂) ↔
      (L₁.sum L₂).BranchingBisim (.inl s₁) (.inr s₂) := by
  constructor
  · rintro ⟨R, hR, hst⟩
    let S : (S₁ ⊕ S₂) → (S₁ ⊕ S₂) → Prop := fun x y ↦
      match x, y with
      | .inl a, .inr b => R a b
      | .inr b, .inl a => R a b
      | _, _ => False
    refine ⟨S, ⟨?_, ?_⟩, hst⟩
    · intro x y h
      cases x <;> cases y <;> exact h
    · intro x y h
      cases x with
      | inl x₁ =>
        cases y with
        | inl y₁ => exact False.elim h
        | inr y₂ =>
          refine ⟨fun a x' hx ↦ ?_, fun ht ↦ ?_⟩
          · cases x' with
            | inl x₁' =>
              obtain ⟨y₂', y₂'', hy'', hopt, hxy'', hx'y'⟩ := hR.fwd_tr h a x₁' hx
              refine ⟨.inr y₂', .inr y₂'',
                (TermLTS.sum_tauSteps_inr_iff).mpr ⟨y₂'', rfl, hy''⟩, ?_, hxy'', hx'y'⟩
              rcases hopt with htr | ⟨rfl, rfl⟩
              · exact .of_tr _ htr
              · exact .refl_tau _ _
            | inr x₂' => exact False.elim hx
          · obtain ⟨y₂', hy', hy't⟩ := hR.fwd_term h ht
            exact ⟨.inr y₂', (TermLTS.sum_tauSteps_inr_iff).mpr ⟨y₂', rfl, hy'⟩, hy't⟩
      | inr x₂ =>
        cases y with
        | inl y₁ =>
          refine ⟨fun a x' hx ↦ ?_, fun ht ↦ ?_⟩
          · cases x' with
            | inl x₁' => exact False.elim hx
            | inr x₂' =>
              obtain ⟨y₁', y₁'', hy'', hopt, hxy'', hx'y'⟩ := hR.bwd_tr h a x₂' hx
              refine ⟨.inl y₁', .inl y₁'',
                (TermLTS.sum_tauSteps_inl_iff).mpr ⟨y₁'', rfl, hy''⟩, ?_, hxy'', hx'y'⟩
              rcases hopt with htr | ⟨rfl, rfl⟩
              · exact .of_tr _ htr
              · exact .refl_tau _ _
          · obtain ⟨y₁', hy', hy't⟩ := hR.bwd_term h ht
            exact ⟨.inl y₁', (TermLTS.sum_tauSteps_inl_iff).mpr ⟨y₁', rfl, hy'⟩, hy't⟩
        | inr y₂ => exact False.elim h
  · rintro ⟨S, hS, hst⟩
    let R : S₁ → S₂ → Prop := fun x y ↦ S (.inl x) (.inr y)
    refine ⟨R, ⟨?_, ?_, ?_, ?_⟩, hst⟩
    · intro x y h a x' hx
      obtain ⟨y', y'', hy'', hopt, hxy'', hx'y'⟩ := (hS.2 h).1 a (.inl x') hx
      obtain ⟨y₂'', rfl, hy₂''⟩ := TermLTS.sum_tauSteps_inr_iff.mp hy''
      rcases hopt with htr | ⟨rfl, rfl⟩
      · cases y' with
        | inl _ => exact False.elim htr
        | inr y₂' => exact ⟨y₂', y₂'', hy₂'', .of_tr L₂ htr, hxy'', hx'y'⟩
      · exact ⟨y₂'', y₂'', hy₂'', .refl_tau L₂ y₂'', hxy'', hx'y'⟩
    · intro x y h a y' hy
      obtain ⟨x', x'', hx'', hopt, hyx'', hy'x'⟩ := (hS.2 (hS.1 h)).1 a (.inr y') hy
      obtain ⟨x₁'', rfl, hx₁''⟩ := TermLTS.sum_tauSteps_inl_iff.mp hx''
      rcases hopt with htr | ⟨rfl, rfl⟩
      · cases x' with
        | inl x₁' => exact ⟨x₁', x₁'', hx₁'', .of_tr L₁ htr, hS.1 hyx'', hS.1 hy'x'⟩
        | inr _ => exact False.elim htr
      · exact ⟨x₁'', x₁'', hx₁'', .refl_tau L₁ x₁'', hS.1 hyx'', hS.1 hy'x'⟩
    · intro x y h ht
      obtain ⟨y', hy', hy't⟩ := (hS.2 h).2 ht
      obtain ⟨y₂', rfl, hy₂'⟩ := TermLTS.sum_tauSteps_inr_iff.mp hy'
      exact ⟨y₂', hy₂', hy't⟩
    · intro x y h ht
      obtain ⟨x', hx', hx't⟩ := (hS.2 (hS.1 h)).2 ht
      obtain ⟨x₁', rfl, hx₁'⟩ := TermLTS.sum_tauSteps_inl_iff.mp hx'
      exact ⟨x₁', hx₁', hx't⟩

/-! ## Process graphs, processes, regularity, and language invariance -/

namespace ProcessGraph

variable {A : Type v}

/-- Language accepted by a process graph `G`: `{ w ∈ 𝒜* | ∃ s, ↑ ↠_w s ∧ s ↓ }`. -/
@[expose] def language (G : ProcessGraph.{u, v} A) : Language A :=
  G.lts.languageFrom G.init

/-- Membership in `G.language`. -/
theorem mem_language_iff (G : ProcessGraph.{u, v} A) {w : List A} :
    w ∈ G.language ↔ ∃ s, G.lts.MultiStep G.init w s ∧ G.lts.Term s := Iff.rfl

/-- Strong bisimilarity of two process graphs over the same action alphabet `A`. -/
def StrongBisim (G₁ : ProcessGraph.{u, v} A) (G₂ : ProcessGraph.{w, v} A) : Prop :=
  ∃ R, IsStrongBisimHet G₁.lts G₂.lts R ∧ R G₁.init G₂.init

/-- Construct `StrongBisim` from a heterogeneous strong bisimulation on initial states. -/
theorem StrongBisim.of_het {G₁ : ProcessGraph.{u, v} A} {G₂ : ProcessGraph.{w, v} A}
    {R : G₁.State → G₂.State → Prop}
    (hR : IsStrongBisimHet G₁.lts G₂.lts R) (hinit : R G₁.init G₂.init) :
    G₁.StrongBisim G₂ :=
  ⟨R, hR, hinit⟩

/-- Branching bisimilarity of two process graphs over the same action alphabet `A`. -/
def BranchingBisim (G₁ : ProcessGraph.{u, v} A) (G₂ : ProcessGraph.{w, v} A) : Prop :=
  ∃ R, IsBranchingBisimHet G₁.lts G₂.lts R ∧ R G₁.init G₂.init

/-- Construct `BranchingBisim` from a heterogeneous branching bisimulation on initial states. -/
theorem BranchingBisim.of_het {G₁ : ProcessGraph.{u, v} A} {G₂ : ProcessGraph.{w, v} A}
    {R : G₁.State → G₂.State → Prop}
    (hR : IsBranchingBisimHet G₁.lts G₂.lts R) (hinit : R G₁.init G₂.init) :
    G₁.BranchingBisim G₂ :=
  ⟨R, hR, hinit⟩

/-- Extract a heterogeneous branching bisimulation witness from `BranchingBisim`. -/
theorem BranchingBisim.exists_het {G₁ : ProcessGraph.{u, v} A} {G₂ : ProcessGraph.{w, v} A}
    (h : G₁.BranchingBisim G₂) :
    ∃ R, IsBranchingBisimHet G₁.lts G₂.lts R ∧ R G₁.init G₂.init := h

/-- Strong bisimilarity implies branching bisimilarity. -/
theorem StrongBisim.toBranching {G₁ : ProcessGraph.{u, v} A} {G₂ : ProcessGraph.{w, v} A}
    (h : G₁.StrongBisim G₂) : G₁.BranchingBisim G₂ := by
  rcases h with ⟨R, hR, hinit⟩
  exact ⟨R, hR.toBranching, hinit⟩

/-- Reflexivity of branching bisimilarity on process graphs. -/
theorem BranchingBisim.refl (G : ProcessGraph.{u, v} A) : G.BranchingBisim G :=
  ⟨Eq, ⟨by rintro x _ rfl a s' htr; exact ⟨s', x, .refl _ x, .of_tr _ htr, rfl, rfl⟩,
    by rintro x _ rfl a s' htr; exact ⟨s', x, .refl _ x, .of_tr _ htr, rfl, rfl⟩,
    by rintro x _ rfl ht; exact ⟨x, .refl _ x, ht⟩,
    by rintro x _ rfl ht; exact ⟨x, .refl _ x, ht⟩⟩, rfl⟩

/-- Symmetry of branching bisimilarity on process graphs. -/
theorem BranchingBisim.symm {G₁ : ProcessGraph.{u, v} A} {G₂ : ProcessGraph.{w, v} A}
    (h : G₁.BranchingBisim G₂) : G₂.BranchingBisim G₁ := by
  rcases h with ⟨R, hR, hinit⟩
  exact ⟨fun y x ↦ R x y, hR.symm, hinit⟩

/-- Transitivity of branching bisimilarity across process graphs. -/
theorem BranchingBisim.trans {G₁ : ProcessGraph.{u, v} A} {G₂ : ProcessGraph.{w, v} A}
    {G₃ : ProcessGraph.{_, v} A} (h₁ : G₁.BranchingBisim G₂) (h₂ : G₂.BranchingBisim G₃) :
    G₁.BranchingBisim G₃ := by
  rcases h₁ with ⟨R₁, hR₁, hi₁⟩
  rcases h₂ with ⟨R₂, hR₂, hi₂⟩
  exact ⟨fun x z ↦ ∃ y, R₁ x y ∧ R₂ y z, hR₁.comp hR₂, ⟨G₂.init, hi₁, hi₂⟩⟩

/-- Branching bisimilar process graphs accept the exact same language. -/
theorem BranchingBisim.language_eq {G₁ : ProcessGraph.{u, v} A} {G₂ : ProcessGraph.{w, v} A}
    (h : G₁.BranchingBisim G₂) : G₁.language = G₂.language := by
  rcases h with ⟨R, hR, hinit⟩
  ext w
  constructor
  · rintro ⟨s₁, hm₁, ht₁⟩
    obtain ⟨s₂, hm₂, hs⟩ := hR.fwd_multiStep hinit hm₁
    obtain ⟨s₂', hτ, ht₂⟩ := hR.fwd_term hs ht₁
    exact ⟨s₂', hm₂.of_tauSteps_right G₂.lts hτ, ht₂⟩
  · rintro ⟨s₂, hm₂, ht₂⟩
    obtain ⟨s₁, hm₁, hs⟩ := hR.symm.fwd_multiStep hinit hm₂
    obtain ⟨s₁', hτ, ht₁⟩ := hR.bwd_term hs ht₂
    exact ⟨s₁', hm₁.of_tauSteps_right G₁.lts hτ, ht₁⟩

/-- Determinism of a process graph (Definition 4). -/
@[expose] def IsDeterministic (G : ProcessGraph.{u, v} A) : Prop :=
  G.lts.IsDeterministic

/-- Reindexing a process graph along a universe lift preserves strong bisimilarity. -/
def ulift (G : ProcessGraph.{u, v} A) : ProcessGraph.{max u w, v} A where
  State := ULift.{w, u} G.State
  lts :=
    { Tr := fun s a t ↦ G.lts.Tr s.down a t.down
      Term := fun s ↦ G.lts.Term s.down }
  init := ULift.up G.init

/-- Lifting the state universe produces a strongly bisimilar process graph. -/
theorem ulift_strongBisim (G : ProcessGraph.{u, v} A) :
    G.StrongBisim (ulift.{u, v, w} G) := by
  refine ⟨fun s t ↦ t = ULift.up s, ⟨?_, ?_, ?_, ?_⟩, rfl⟩
  · rintro s _ rfl a s' htr
    exact ⟨ULift.up s', htr, rfl⟩
  · rintro s _ rfl a ⟨s'⟩ htr
    exact ⟨s', htr, rfl⟩
  · rintro s _ rfl ht
    exact ht
  · rintro s _ rfl ht
    exact ht

/-- Restricting a process graph to its reachable states. -/
def reachablePart (G : ProcessGraph.{u, v} A) : ProcessGraph.{u, v} A where
  State := { s : G.State // G.lts.Reachable G.init s }
  lts :=
    { Tr := fun s a t ↦ G.lts.Tr s.val a t.val
      Term := fun s ↦ G.lts.Term s.val }
  init := ⟨G.init, .refl G.lts G.init⟩

/-- A process graph is strongly bisimilar to its reachable-state restriction. -/
theorem reachablePart_strongBisim (G : ProcessGraph.{u, v} A) :
    G.StrongBisim G.reachablePart := by
  refine ⟨fun s t ↦ s = t.val, ⟨?_, ?_, ?_, ?_⟩, rfl⟩
  · rintro _ ⟨t, ht⟩ rfl a s' htr
    have hs' : G.lts.Reachable G.init s' := by
      rcases ht with ⟨w, hw⟩
      cases a with
      | act x => exact ⟨w ++ [x], hw.trans G.lts (.single_act G.lts htr)⟩
      | tau => exact ⟨w, hw.of_tauSteps_right G.lts (.single G.lts htr)⟩
    exact ⟨⟨s', hs'⟩, htr, rfl⟩
  · rintro _ ⟨t, ht⟩ rfl a s' htr
    exact ⟨s'.val, htr, rfl⟩
  · rintro _ ⟨t, _⟩ rfl ht
    exact ht
  · rintro _ ⟨t, _⟩ rfl ht
    exact ht

/-- Mapping visible actions along `f : A → B` on a process graph. -/
@[expose] def mapAct {B : Type w} (G : ProcessGraph.{u, v} A) (f : A → B) :
    ProcessGraph.{u, w} B where
  State := G.State
  lts :=
    { Tr := fun s b t ↦
        match b with
        | .tau => G.lts.Tr s .tau t
        | .act y => ∃ x, f x = y ∧ G.lts.Tr s (.act x) t
      Term := G.lts.Term }
  init := G.init

/-- Mapping visible actions preserves branching bisimilarity. -/
theorem BranchingBisim.mapAct {B : Type w} {G₁ : ProcessGraph.{u, v} A}
    {G₂ : ProcessGraph.{_, v} A} (f : A → B) (h : G₁.BranchingBisim G₂) :
    (G₁.mapAct f).BranchingBisim (G₂.mapAct f) := by
  rcases h with ⟨R, hR, hinit⟩
  refine ⟨R, ⟨?_, ?_, hR.fwd_term, hR.bwd_term⟩, hinit⟩
  · intro s₁ s₂ hs b s₁' htr
    cases b with
    | tau =>
      obtain ⟨s₂', s₂'', hs₂'', hopt, h₁, h₂⟩ := hR.fwd_tr hs .tau s₁' htr
      refine ⟨s₂', s₂'', hs₂'', ?_, h₁, h₂⟩
      rcases hopt with h' | ⟨_, rfl⟩
      · exact .of_tr _ h'
      · exact .refl_tau _ _
    | act y =>
      rcases htr with ⟨x, rfl, htr⟩
      obtain ⟨s₂', s₂'', hs₂'', hopt, h₁, h₂⟩ := hR.fwd_tr hs (.act x) s₁' htr
      rcases hopt with h' | ⟨heq, _⟩
      · exact ⟨s₂', s₂'', hs₂'', .of_tr _ ⟨x, rfl, h'⟩, h₁, h₂⟩
      · cases heq
  · intro s₁ s₂ hs b s₂' htr
    cases b with
    | tau =>
      obtain ⟨s₁', s₁'', hs₁'', hopt, h₁, h₂⟩ := hR.bwd_tr hs .tau s₂' htr
      refine ⟨s₁', s₁'', hs₁'', ?_, h₁, h₂⟩
      rcases hopt with h' | ⟨_, rfl⟩
      · exact .of_tr _ h'
      · exact .refl_tau _ _
    | act y =>
      rcases htr with ⟨x, rfl, htr⟩
      obtain ⟨s₁', s₁'', hs₁'', hopt, h₁, h₂⟩ := hR.bwd_tr hs (.act x) s₂' htr
      rcases hopt with h' | ⟨heq, _⟩
      · exact ⟨s₁', s₁'', hs₁'', .of_tr _ ⟨x, rfl, h'⟩, h₁, h₂⟩
      · cases heq

/-- Setoid of branching bisimilarity on process graphs in universe `u`. -/
def branchingSetoid (A : Type v) : Setoid (ProcessGraph.{u, v} A) where
  r := BranchingBisim
  iseqv := ⟨BranchingBisim.refl, BranchingBisim.symm, BranchingBisim.trans⟩

/-- A process is a branching bisimilarity equivalence class of process graphs (Section 2). -/
def Process (A : Type v) : Type (max (u + 1) v) :=
  Quotient (branchingSetoid.{u, v} A)

/-- The process (branching bisimilarity equivalence class) of a process graph. -/
def toProcess (G : ProcessGraph.{u, v} A) : Process.{u, v} A :=
  Quotient.mk (branchingSetoid.{u, v} A) G

/-- Two process graphs define the same process iff they are branching bisimilar. -/
theorem toProcess_eq_iff {G₁ G₂ : ProcessGraph.{u, v} A} :
    G₁.toProcess = G₂.toProcess ↔ G₁.BranchingBisim G₂ :=
  Quotient.eq (r := branchingSetoid.{u, v} A)

/-- A process graph is finite if it has finitely many states and finitely many transitions. -/
@[expose] def IsFinite (G : ProcessGraph.{u, v} A) : Prop :=
  Finite G.State ∧ { t : G.State × ActTau A × G.State | G.lts.Tr t.1 t.2.1 t.2.2 }.Finite

/-- A process graph is regular if its branching bisimilarity equivalence class contains a finite
process graph (Section 2). -/
@[expose] def IsRegular (G : ProcessGraph.{u, v} A) : Prop :=
  ∃ G' : ProcessGraph.{0, v} A, G'.IsFinite ∧ G.BranchingBisim G'

/-- Regularity is invariant under branching bisimilarity. -/
theorem IsRegular.of_branchingBisim {G₁ : ProcessGraph.{u, v} A}
    {G₂ : ProcessGraph.{w, v} A} (h : G₁.BranchingBisim G₂) (hreg : G₂.IsRegular) :
    G₁.IsRegular := by
  rcases hreg with ⟨G', hfin, hbb⟩
  exact ⟨G', hfin, h.trans hbb⟩

/-- Finite process graphs (in any universe) are regular. -/
theorem IsFinite.isRegular {G : ProcessGraph.{u, v} A} (hfin : G.IsFinite) :
    G.IsRegular := by
  classical
  have : Finite G.State := hfin.1
  let _ : Fintype G.State := Fintype.ofFinite G.State
  let e : G.State ≃ Fin (Fintype.card G.State) := Fintype.equivFin G.State
  let G' : ProcessGraph.{0, v} A :=
    { State := Fin (Fintype.card G.State)
      lts :=
        { Tr := fun s a t ↦ G.lts.Tr (e.symm s) a (e.symm t)
          Term := fun s ↦ G.lts.Term (e.symm s) }
      init := e G.init }
  refine ⟨G', ⟨inferInstance, ?_⟩, ?_⟩
  · have hsub : { t : G'.State × ActTau A × G'.State | G'.lts.Tr t.1 t.2.1 t.2.2 } ⊆
        (fun t : G.State × ActTau A × G.State ↦ (e t.1, t.2.1, e t.2.2)) ''
          { t : G.State × ActTau A × G.State | G.lts.Tr t.1 t.2.1 t.2.2 } := by
      rintro ⟨s, a, t⟩ htr
      exact ⟨(e.symm s, a, e.symm t), htr, by simp⟩
    exact (hfin.2.image _).subset hsub
  · refine (IsStrongBisimHet.toBranching (R := fun s t ↦ t = e s) ?_) |> fun h ↦ ⟨_, h, rfl⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · rintro s _ rfl a s' htr
      exact ⟨e s', by simpa [G'] using htr, rfl⟩
    · rintro s _ rfl a t' htr
      exact ⟨e.symm t', by simpa [G'] using htr, by simp⟩
    · rintro s _ rfl ht
      simpa [G'] using ht
    · rintro s _ rfl ht
      simpa [G'] using ht

end ProcessGraph

end Papers.arxiv_2502_08345
