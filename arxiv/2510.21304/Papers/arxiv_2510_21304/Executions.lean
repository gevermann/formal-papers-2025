module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hagit Attiya, Constantin Enea, Enrique
   Román-Calvo, "Arbitration-Free Consistency is Available (and Vice Versa)", arXiv:2510.21304,
   https://arxiv.org/abs/2510.21304. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Foundations.Relation.Defs
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Logic.Equiv.Defs

import Mathlib.Data.Set.Finite.Lattice

/-!
# Abstract Executions and Histories for Distributed Storage

This module formalizes Section 3 (*Abstracting Storage Executions*) of Attiya, Enea, and
Román-Calvo, *Arbitration-Free Consistency is Available (and Vice Versa)* (`arXiv:2510.21304`).

## Main definitions

- `Event`: operation invocation events (either the distinguished initial event `Event.init` or an
  operation invocation carrying identifier, replica, operation, and partial written-value map).
- `History`: finite event sets equipped with strict session order `so` and per-object read-from
  sets `wr` whose union `so ∪ wr` is acyclic (Definition 3.2).
- `AbstractExecution`: histories extended with an asymmetric receive-before relation `rb` closed
  under `rb ; so*` and a strict total arbitration order `ar` satisfying `so ∪ wr ⊆ rb ⊆ ar`
  (Definition 3.4).
- `Context`: finite event sets equipped with `rb` and strict total `ar` used to evaluate read
  specifications `rspec`.

## Main results

- `AbstractExecution.rb_transGen_sub_ar`: the transitive closure `rb⁺` is contained in `ar`.
- `AbstractExecution.rb_acyclic`: receive-before `rb` is acyclic.
- `AbstractExecution.init_ar`, `AbstractExecution.init_rb`: `Event.init` precedes every other event
  under both `rb` and `ar`.
- `AbstractExecution.context`: restricting an abstract execution to any subset of its events yields
  a valid `Context`.
-/

public section

namespace Papers.arxiv_2510_21304

universe u₁ u₂ u₃ u₄ u₅

/-- An event in a distributed storage execution: either the unique initialization event `init`
(writing initial values to all objects) or an operation invocation `invoke id rep op wval`. -/
inductive Event (Id : Type u₁) (Rep : Type u₂) (Op : Type u₃) (Obj : Type u₄) (Val : Type u₅)
    where
  /-- The unique initial event present in every history, preceding all other events. -/
  | init
  /-- An operation invocation with unique identifier, replica, operation, and written values. -/
  | invoke (id : Id) (rep : Rep) (op : Op) (wval : Obj → Option Val)

namespace Event

variable {Id : Type u₁} {Rep : Type u₂} {Op : Type u₃} {Obj : Type u₄} {Val : Type u₅}

/-- The optional identifier of an event (`none` for `init`, `some id` for invocations). -/
def id? : Event Id Rep Op Obj Val → Option Id
  | init => none
  | invoke i _ _ _ => some i

/-- The optional replica of an event (`none` for `init`, `some r` for invocations). -/
def rep? : Event Id Rep Op Obj Val → Option Rep
  | init => none
  | invoke _ r _ _ => some r

/-- The optional operation of an event (`none` for `init`, `some o` for invocations). -/
def op? : Event Id Rep Op Obj Val → Option Op
  | init => none
  | invoke _ _ o _ => some o

/-- The written value of an event on object `x`, using `initVal` for `Event.init`. -/
def wvalOf (initVal : Obj → Val) : Event Id Rep Op Obj Val → Obj → Option Val
  | init, x => some (initVal x)
  | invoke _ _ _ w, x => w x

/-- Predicate expressing that event `e` writes to object `x`. The initial event writes every
object; an invocation writes `x` iff its written-value map is defined at `x`. -/
def writes : Event Id Rep Op Obj Val → Obj → Prop
  | init, _ => True
  | invoke _ _ _ w, x => (w x).isSome

@[simp]
theorem id?_init : (Event.init : Event Id Rep Op Obj Val).id? = none := by rfl

@[simp]
theorem id?_invoke (i : Id) (r : Rep) (o : Op) (w : Obj → Option Val) :
    (Event.invoke i r o w).id? = some i := by rfl

@[simp]
theorem rep?_init : (Event.init : Event Id Rep Op Obj Val).rep? = none := by rfl

@[simp]
theorem rep?_invoke (i : Id) (r : Rep) (o : Op) (w : Obj → Option Val) :
    (Event.invoke i r o w).rep? = some r := by rfl

@[simp]
theorem op?_init : (Event.init : Event Id Rep Op Obj Val).op? = none := by rfl

@[simp]
theorem op?_invoke (i : Id) (r : Rep) (o : Op) (w : Obj → Option Val) :
    (Event.invoke i r o w).op? = some o := by rfl

@[simp]
theorem wvalOf_init (initVal : Obj → Val) (x : Obj) :
    (Event.init : Event Id Rep Op Obj Val).wvalOf initVal x = some (initVal x) := by rfl

@[simp]
theorem wvalOf_invoke (initVal : Obj → Val) (i : Id) (r : Rep) (o : Op)
    (w : Obj → Option Val) (x : Obj) :
    (Event.invoke i r o w).wvalOf initVal x = w x := by rfl

@[simp]
theorem writes_init (x : Obj) : (Event.init : Event Id Rep Op Obj Val).writes x := by trivial

@[simp]
theorem writes_invoke (i : Id) (r : Rep) (o : Op) (w : Obj → Option Val) (x : Obj) :
    (Event.invoke i r o w).writes x ↔ (w x).isSome := by rfl

/-- Characterization of `Event.writes` in terms of `Event.wvalOf`. -/
theorem writes_iff_wvalOf_isSome (initVal : Obj → Val) (e : Event Id Rep Op Obj Val) (x : Obj) :
    e.writes x ↔ (e.wvalOf initVal x).isSome := by
  cases e <;> simp

/-- Characterization of `Event.writes` as existence of a written value. -/
theorem writes_iff_exists_wvalOf (initVal : Obj → Val) (e : Event Id Rep Op Obj Val) (x : Obj) :
    e.writes x ↔ ∃ v, e.wvalOf initVal x = some v := by
  rw [writes_iff_wvalOf_isSome, Option.isSome_iff_exists]

/-- An event is `Event.init` iff its identifier is `none`. -/
theorem id?_eq_none_iff (e : Event Id Rep Op Obj Val) : e.id? = none ↔ e = Event.init := by
  cases e <;> simp

/-- An event is `Event.init` iff its replica is `none`. -/
theorem rep?_eq_none_iff (e : Event Id Rep Op Obj Val) : e.rep? = none ↔ e = Event.init := by
  cases e <;> simp

/-- Two invocations with the same replica have matching `rep?`. -/
theorem rep?_ne_of_ne_init {e : Event Id Rep Op Obj Val} (h : e ≠ Event.init) :
    ∃ r, e.rep? = some r := by
  cases e with
  | init => exact absurd rfl h
  | invoke _ r _ _ => exact ⟨r, rfl⟩

/-- Renaming objects on an event using an operation-action `actOp` and object bijection `σ`. -/
def renameObj (actOp : Equiv.Perm Obj → Op → Op) (σ : Equiv.Perm Obj) :
    Event Id Rep Op Obj Val → Event Id Rep Op Obj Val
  | init => init
  | invoke i r o w => invoke i r (actOp σ o) (fun x ↦ w (σ.symm x))

@[simp]
theorem renameObj_init (actOp : Equiv.Perm Obj → Op → Op) (σ : Equiv.Perm Obj) :
    (Event.init : Event Id Rep Op Obj Val).renameObj actOp σ = Event.init := by rfl

@[simp]
theorem renameObj_invoke (actOp : Equiv.Perm Obj → Op → Op) (σ : Equiv.Perm Obj)
    (i : Id) (r : Rep) (o : Op) (w : Obj → Option Val) :
    (Event.invoke i r o w).renameObj actOp σ =
      Event.invoke i r (actOp σ o) (fun x ↦ w (σ.symm x)) := by rfl

@[simp]
theorem renameObj_writes (actOp : Equiv.Perm Obj → Op → Op) (σ : Equiv.Perm Obj)
    (e : Event Id Rep Op Obj Val) (x : Obj) :
    (e.renameObj actOp σ).writes (σ x) ↔ e.writes x := by
  cases e <;> simp

end Event

/-- A distributed storage history `h = (E, so, wr)` (Definition 3.2 of `arXiv:2510.21304`). -/
@[ext]
structure History (Id : Type u₁) (Rep : Type u₂) (Op : Type u₃)
    (Obj : Type u₄) (Val : Type u₅) where
  /-- Finite set of events occurring in the history. -/
  events : Set (Event Id Rep Op Obj Val)
  /-- The event set is finite. -/
  events_finite : events.Finite
  /-- The unique initial event belongs to the history. -/
  init_mem : Event.init ∈ events
  /-- Event identifiers are unique within the history. -/
  unique_id : ∀ e₁ ∈ events, ∀ e₂ ∈ events, e₁.id? = e₂.id? → e₁ = e₂
  /-- Strict partial session order (`so`) ordering events at the same replica. -/
  so : Event Id Rep Op Obj Val → Event Id Rep Op Obj Val → Prop
  /-- Session order relates only events in the history. -/
  so_domain : ∀ a b, so a b → a ∈ events ∧ b ∈ events
  /-- Session order is irreflexive. -/
  so_irrefl : ∀ a, ¬ so a a
  /-- Session order is transitive. -/
  so_trans : ∀ a b c, so a b → so b c → so a c
  /-- The initial event precedes every other event in session order. -/
  so_init : ∀ e ∈ events, e ≠ Event.init → so Event.init e
  /-- Non-initial events related by session order execute on the same replica. -/
  so_same_rep : ∀ a b, so a b → a ≠ Event.init → a.rep? = b.rep?
  /-- Distinct non-initial events on the same replica are totally ordered by `so`. -/
  so_total_rep : ∀ a ∈ events, ∀ b ∈ events, a ≠ Event.init → b ≠ Event.init →
    a ≠ b → a.rep? = b.rep? → so a b ∨ so b a
  /-- Inverse write-read relation `wr x e = wr_x⁻¹(e)`: the writes to `x` read by `e`. -/
  wr : Obj → Event Id Rep Op Obj Val → Set (Event Id Rep Op Obj Val)
  /-- Read-from sets are subsets of the history's events. -/
  wr_subset : ∀ x e, wr x e ⊆ events
  /-- Only events present in the history can have nonempty read-from sets. -/
  wr_target_mem : ∀ x e w, w ∈ wr x e → e ∈ events
  /-- Every event read from for object `x` actually writes `x`. -/
  wr_writes : ∀ x e w, w ∈ wr x e → w.writes x
  /-- The initial event reads nothing. -/
  wr_init : ∀ x, wr x Event.init = ∅
  /-- The combined relation `so ∪ wr` is acyclic. -/
  so_wr_acyclic : Relation.Acyclic (fun a b ↦ so a b ∨ ∃ x, a ∈ wr x b)

namespace History

variable {Id : Type u₁} {Rep : Type u₂} {Op : Type u₃} {Obj : Type u₄} {Val : Type u₅}

/-- The binary write-read relation `wrRel h a b` holds iff `a ∈ h.wr x b` for some object `x`. -/
def wrRel (h : History Id Rep Op Obj Val) (a b : Event Id Rep Op Obj Val) : Prop :=
  ∃ x, a ∈ h.wr x b

/-- Characterization of `History.wrRel`. -/
theorem wrRel_iff (h : History Id Rep Op Obj Val) (a b : Event Id Rep Op Obj Val) :
    h.wrRel a b ↔ ∃ x, a ∈ h.wr x b := by rfl

/-- No event precedes `Event.init` in session order. -/
theorem not_so_init (h : History Id Rep Op Obj Val) (a : Event Id Rep Op Obj Val) :
    ¬ h.so a Event.init := by
  intro hso
  by_cases ha : a = Event.init
  · subst ha
    exact h.so_irrefl Event.init hso
  · have hmem := (h.so_domain a Event.init hso).1
    exact h.so_irrefl Event.init (h.so_trans Event.init a Event.init (h.so_init a hmem ha) hso)

/-- Session order is asymmetric. -/
theorem so_asymm (h : History Id Rep Op Obj Val) {a b : Event Id Rep Op Obj Val}
    (hab : h.so a b) : ¬ h.so b a := fun hba ↦ h.so_irrefl a (h.so_trans a b a hab hba)

/-- The history consisting solely of `Event.init`. -/
def empty : History Id Rep Op Obj Val where
  events := {Event.init}
  events_finite := Set.finite_singleton Event.init
  init_mem := rfl
  unique_id := by
    intro e₁ h₁ e₂ h₂ _
    rw [Set.mem_singleton_iff] at h₁ h₂
    exact h₁.trans h₂.symm
  so := fun _ _ ↦ False
  so_domain := fun _ _ h ↦ h.elim
  so_irrefl := fun _ h ↦ h
  so_trans := fun _ _ _ h _ ↦ h.elim
  so_init := by
    intro e he hne
    rw [Set.mem_singleton_iff] at he
    exact (hne he).elim
  so_same_rep := fun _ _ h _ ↦ h.elim
  so_total_rep := by
    intro a ha _ _ hne
    rw [Set.mem_singleton_iff] at ha
    exact (hne ha).elim
  wr := fun _ _ ↦ ∅
  wr_subset := fun _ _ ↦ Set.empty_subset _
  wr_target_mem := fun _ _ _ h ↦ h.elim
  wr_writes := fun _ _ _ h ↦ h.elim
  wr_init := fun _ ↦ rfl
  so_wr_acyclic := ⟨by
    intro a h
    cases h with
    | single hr => rcases hr with hfalse | ⟨_, hfalse⟩ <;> exact hfalse
    | tail _ hr => rcases hr with hfalse | ⟨_, hfalse⟩ <;> exact hfalse⟩

end History

/-- An abstract execution `ξ = (h, rb, ar)` extending a history `h` with receive-before `rb` and
strict total arbitration order `ar` (Definition 3.4 of `arXiv:2510.21304`). -/
@[ext]
structure AbstractExecution (Id : Type u₁) (Rep : Type u₂) (Op : Type u₃)
    (Obj : Type u₄) (Val : Type u₅) extends History Id Rep Op Obj Val where
  /-- Asymmetric, irreflexive receive-before relation abstracting inter-replica propagation. -/
  rb : Event Id Rep Op Obj Val → Event Id Rep Op Obj Val → Prop
  /-- Strict total arbitration order over all events in the execution. -/
  ar : Event Id Rep Op Obj Val → Event Id Rep Op Obj Val → Prop
  /-- Receive-before relates only events in the execution. -/
  rb_domain : ∀ a b, rb a b → a ∈ events ∧ b ∈ events
  /-- Receive-before is asymmetric (hence irreflexive). -/
  rb_asymm : ∀ a b, rb a b → ¬ rb b a
  /-- Propagated updates are not forgotten within the same replica: `rb ; so ⊆ rb`. -/
  rb_so_closed : ∀ a b c, rb a b → so b c → rb a c
  /-- Session order is contained in receive-before: `so ⊆ rb`. -/
  so_sub_rb : ∀ a b, so a b → rb a b
  /-- Write-read dependencies are contained in receive-before: `wr ⊆ rb`. -/
  wr_sub_rb : ∀ x a b, a ∈ wr x b → rb a b
  /-- Arbitration relates only events in the execution. -/
  ar_domain : ∀ a b, ar a b → a ∈ events ∧ b ∈ events
  /-- Arbitration is irreflexive. -/
  ar_irrefl : ∀ a, ¬ ar a a
  /-- Arbitration is transitive. -/
  ar_trans : ∀ a b c, ar a b → ar b c → ar a c
  /-- Arbitration is total on the execution's events. -/
  ar_total : ∀ a ∈ events, ∀ b ∈ events, a ≠ b → ar a b ∨ ar b a
  /-- Receive-before is contained in arbitration: `rb ⊆ ar`. -/
  rb_sub_ar : ∀ a b, rb a b → ar a b

/-- A finite operation context `(E, rb⁺, ar)` used to evaluate read specifications `rspec`
(Definition 7.4 of `arXiv:2510.21304`), where `rbTrans` is the ambient transitive receive-before
order `rb⁺` and `ar` is the ambient strict total arbitration order. -/
@[ext]
structure Context (Id : Type u₁) (Rep : Type u₂) (Op : Type u₃)
    (Obj : Type u₄) (Val : Type u₅) where
  /-- Finite set of visible events in the context. -/
  events : Set (Event Id Rep Op Obj Val)
  /-- The context event set is finite. -/
  events_finite : events.Finite
  /-- Ambient transitive receive-before order `rb⁺`. -/
  rbTrans : Event Id Rep Op Obj Val → Event Id Rep Op Obj Val → Prop
  /-- Transitive receive-before is transitive. -/
  rbTrans_trans : ∀ a b c, rbTrans a b → rbTrans b c → rbTrans a c
  /-- Ambient strict total arbitration order `ar`. -/
  ar : Event Id Rep Op Obj Val → Event Id Rep Op Obj Val → Prop
  /-- Transitive receive-before is contained in arbitration. -/
  rbTrans_sub_ar : ∀ a b, rbTrans a b → ar a b
  /-- Arbitration is irreflexive. -/
  ar_irrefl : ∀ a, ¬ ar a a
  /-- Arbitration is transitive. -/
  ar_trans : ∀ a b c, ar a b → ar b c → ar a c
  /-- Arbitration is total on the context's events. -/
  ar_total : ∀ a ∈ events, ∀ b ∈ events, a ≠ b → ar a b ∨ ar b a

namespace Context

variable {Id : Type u₁} {Rep : Type u₂} {Op : Type u₃} {Obj : Type u₄} {Val : Type u₅}

/-- The empty context. -/
def empty : Context Id Rep Op Obj Val where
  events := ∅
  events_finite := Set.finite_empty
  rbTrans := fun _ _ ↦ False
  rbTrans_trans := fun _ _ _ h _ ↦ h.elim
  ar := fun _ _ ↦ False
  rbTrans_sub_ar := fun _ _ h ↦ h.elim
  ar_irrefl := fun _ h ↦ h
  ar_trans := fun _ _ _ h _ ↦ h.elim
  ar_total := fun _ ha _ _ _ ↦ ha.elim

/-- `rbTrans` in a context is irreflexive. -/
theorem rbTrans_irrefl (c : Context Id Rep Op Obj Val) (a : Event Id Rep Op Obj Val) :
    ¬ c.rbTrans a a := fun h ↦ c.ar_irrefl a (c.rbTrans_sub_ar a a h)

end Context

namespace AbstractExecution

variable {Id : Type u₁} {Rep : Type u₂} {Op : Type u₃} {Obj : Type u₄} {Val : Type u₅}

/-- Receive-before is irreflexive. -/
theorem rb_irrefl (ξ : AbstractExecution Id Rep Op Obj Val) (a : Event Id Rep Op Obj Val) :
    ¬ ξ.rb a a := fun h ↦ ξ.rb_asymm a a h h

/-- Arbitration is asymmetric. -/
theorem ar_asymm (ξ : AbstractExecution Id Rep Op Obj Val) {a b : Event Id Rep Op Obj Val}
    (hab : ξ.ar a b) : ¬ ξ.ar b a := fun hba ↦ ξ.ar_irrefl a (ξ.ar_trans a b a hab hba)

/-- Session order is contained in arbitration: `so ⊆ ar`. -/
theorem so_sub_ar (ξ : AbstractExecution Id Rep Op Obj Val) {a b : Event Id Rep Op Obj Val}
    (h : ξ.so a b) : ξ.ar a b := ξ.rb_sub_ar a b (ξ.so_sub_rb a b h)

/-- Write-read dependencies are contained in arbitration: `wr ⊆ ar`. -/
theorem wr_sub_ar (ξ : AbstractExecution Id Rep Op Obj Val) {x : Obj}
    {a b : Event Id Rep Op Obj Val} (h : a ∈ ξ.wr x b) : ξ.ar a b :=
  ξ.rb_sub_ar a b (ξ.wr_sub_rb x a b h)

/-- The transitive closure `rb⁺` is contained in `ar`. -/
theorem rb_transGen_sub_ar (ξ : AbstractExecution Id Rep Op Obj Val)
    {a b : Event Id Rep Op Obj Val} (h : Relation.TransGen ξ.rb a b) : ξ.ar a b := by
  induction h with
  | single hrb => exact ξ.rb_sub_ar _ _ hrb
  | tail _ hrb ih => exact ξ.ar_trans _ _ _ ih (ξ.rb_sub_ar _ _ hrb)

/-- Receive-before is acyclic. -/
theorem rb_acyclic (ξ : AbstractExecution Id Rep Op Obj Val) : Relation.Acyclic ξ.rb :=
  ⟨fun a h ↦ ξ.ar_irrefl a (ξ.rb_transGen_sub_ar h)⟩

/-- The initial event precedes every other event in receive-before. -/
theorem init_rb (ξ : AbstractExecution Id Rep Op Obj Val) {e : Event Id Rep Op Obj Val}
    (he : e ∈ ξ.events) (hne : e ≠ Event.init) : ξ.rb Event.init e :=
  ξ.so_sub_rb _ _ (ξ.so_init e he hne)

/-- The initial event precedes every other event in arbitration. -/
theorem init_ar (ξ : AbstractExecution Id Rep Op Obj Val) {e : Event Id Rep Op Obj Val}
    (he : e ∈ ξ.events) (hne : e ≠ Event.init) : ξ.ar Event.init e :=
  ξ.rb_sub_ar _ _ (ξ.init_rb he hne)

/-- No event precedes `Event.init` in arbitration. -/
theorem not_ar_init (ξ : AbstractExecution Id Rep Op Obj Val) (a : Event Id Rep Op Obj Val) :
    ¬ ξ.ar a Event.init := by
  intro har
  by_cases ha : a = Event.init
  · subst ha
    exact ξ.ar_irrefl Event.init har
  · exact ξ.ar_irrefl Event.init
      (ξ.ar_trans Event.init a Event.init (ξ.init_ar (ξ.ar_domain a Event.init har).1 ha) har)

/-- Restrict an abstract execution `ξ` to any subset `S ⊆ ξ.events` to form a `Context`. -/
def toContext (ξ : AbstractExecution Id Rep Op Obj Val) (S : Set (Event Id Rep Op Obj Val))
    (hS : S ⊆ ξ.events) : Context Id Rep Op Obj Val where
  events := S
  events_finite := ξ.events_finite.subset hS
  rbTrans := Relation.TransGen ξ.rb
  rbTrans_trans := fun _ _ _ h₁ h₂ ↦ Relation.TransGen.trans h₁ h₂
  ar := ξ.ar
  rbTrans_sub_ar := fun _ _ h ↦ ξ.rb_transGen_sub_ar h
  ar_irrefl := ξ.ar_irrefl
  ar_trans := ξ.ar_trans
  ar_total := fun a ha b hb hne ↦ ξ.ar_total a (hS ha) b (hS hb) hne

@[simp]
theorem toContext_events (ξ : AbstractExecution Id Rep Op Obj Val)
    (S : Set (Event Id Rep Op Obj Val)) (hS : S ⊆ ξ.events) :
    (ξ.toContext S hS).events = S := by rfl

@[simp]
theorem toContext_rbTrans (ξ : AbstractExecution Id Rep Op Obj Val)
    (S : Set (Event Id Rep Op Obj Val)) (hS : S ⊆ ξ.events) :
    (ξ.toContext S hS).rbTrans = Relation.TransGen ξ.rb := by rfl

@[simp]
theorem toContext_ar (ξ : AbstractExecution Id Rep Op Obj Val)
    (S : Set (Event Id Rep Op Obj Val)) (hS : S ⊆ ξ.events) :
    (ξ.toContext S hS).ar = ξ.ar := by rfl

/-- The empty abstract execution consisting solely of `Event.init`. -/
def empty : AbstractExecution Id Rep Op Obj Val where
  toHistory := History.empty
  rb := fun _ _ ↦ False
  ar := fun _ _ ↦ False
  rb_domain := fun _ _ h ↦ h.elim
  rb_asymm := fun _ _ h ↦ h.elim
  rb_so_closed := fun _ _ _ h _ ↦ h.elim
  so_sub_rb := fun _ _ h ↦ h
  wr_sub_rb := fun _ _ _ h ↦ h.elim
  ar_domain := fun _ _ h ↦ h.elim
  ar_irrefl := fun _ h ↦ h
  ar_trans := fun _ _ _ h _ ↦ h.elim
  ar_total := by
    intro a ha b hb hne
    rw [History.empty] at ha hb
    simp only [Set.mem_singleton_iff] at ha hb
    exact (hne (ha.trans hb.symm)).elim
  rb_sub_ar := fun _ _ h ↦ h

end AbstractExecution

end Papers.arxiv_2510_21304
