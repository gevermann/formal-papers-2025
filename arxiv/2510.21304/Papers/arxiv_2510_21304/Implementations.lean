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

public import Cslib.Foundations.Semantics.LTS.Basic
public import Papers.arxiv_2510_21304.Specs

import Mathlib.Data.Set.Finite.List
import Mathlib.Tactic.Basic
import Mathlib.Tactic.Push

/-!
# Programs, Storage Implementations, and Availability

This module formalizes Section 5 (labeled transition systems for programs and storage
implementations, asymmetric parallel composition `I ∥ P`, trace-induced histories and executions,
and Definition 5.1 availability) from Attiya, Enea, and Román-Calvo, *Arbitration-Free Consistency
is Available (and Vice Versa)* (`arXiv:2510.21304`), built directly on `Cslib.LTS`.

## Main definitions

- `ImplAction`: actions of a storage implementation (`exec`, `send`, `recv`, `internal`).
- `actionStep`, `actionPrecedes`, `TraceWellFormed`: message-passing causal order and trace
  well-formedness.
- `traceHistory`, `traceRb`, `traceDefaultExec`, `IsInducedExec`: history and receive-before
  induced by a trace of `I ∥ P`.
- `Program`, `StorageImpl`, `asymmetricParallel`: client programs, storage implementations, and
  their asymmetric parallel composition on `Cslib.LTS`.
- `IsAvailable`, `IsValidImpl`, `IsAvailableImpl`: availability (Definition 5.1) and storage
  implementation validity.

## Main results

- `traceRb_eq_traceSo_of_no_recv`, `IsInducedExec.rb_eq_so_of_no_recv`: on any receive-free trace,
  the induced receive-before relation equals session order (`rb = so`).
- `exists_terminal_no_recv_trace`: Step 1 engine — every available implementation admits a
  receive-free terminating trace for every finite program.
- `IsValidImpl.of_weaker`, `IsValidImpl.of_modelEquiv`: validity preservation under consistency
  model weakening (via Lemma 7.11) and `ModelEquiv`.
-/

public section

namespace Papers.arxiv_2510_21304

universe u₁ u₂ u₃ u₄ u₅

/-- Actions of a distributed storage implementation (Section 5 of `arXiv:2510.21304`). -/
inductive ImplAction (Id : Type u₁) (Rep : Type u₂) (Op : Type u₃)
    (Obj : Type u₄) (Val : Type u₅) (Msg : Type (max u₁ u₂ u₃ u₄ u₅)) where
  /-- Execute a client operation invocation event `e` with read-from provenance `wrMap`. -/
  | exec (e : Event Id Rep Op Obj Val) (wrMap : Obj → Set (Event Id Rep Op Obj Val))
  /-- Replica `r` sends network message `m`. -/
  | send (r : Rep) (m : Msg)
  /-- Replica `r` receives network message `m`. -/
  | recv (r : Rep) (m : Msg)
  /-- Replica `r` performs a local internal step. -/
  | internal (r : Rep)

namespace ImplAction

variable {Id : Type u₁} {Rep : Type u₂} {Op : Type u₃} {Obj : Type u₄} {Val : Type u₅}
  {Msg : Type (max u₁ u₂ u₃ u₄ u₅)}

/-- The replica performing an implementation action (if any). -/
def rep? : ImplAction Id Rep Op Obj Val Msg → Option Rep
  | .exec e _ => e.rep?
  | .send r _ => some r
  | .recv r _ => some r
  | .internal r => some r

@[simp]
theorem rep?_exec (e : Event Id Rep Op Obj Val) (w : Obj → Set (Event Id Rep Op Obj Val)) :
    (ImplAction.exec (Msg := Msg) e w).rep? = e.rep? := by rfl

@[simp]
theorem rep?_send (r : Rep) (m : Msg) :
    (ImplAction.send (Id := Id) (Op := Op) (Obj := Obj) (Val := Val) r m).rep? = some r := by rfl

@[simp]
theorem rep?_recv (r : Rep) (m : Msg) :
    (ImplAction.recv (Id := Id) (Op := Op) (Obj := Obj) (Val := Val) r m).rep? = some r := by rfl

@[simp]
theorem rep?_internal (r : Rep) :
    (ImplAction.internal (Id := Id) (Op := Op) (Obj := Obj) (Val := Val) (Msg := Msg) r).rep? =
      some r := by rfl

/-- Predicate identifying network `recv` actions. -/
def isRecv : ImplAction Id Rep Op Obj Val Msg → Prop
  | .recv _ _ => True
  | _ => False

@[simp]
theorem isRecv_exec (e : Event Id Rep Op Obj Val) (w : Obj → Set (Event Id Rep Op Obj Val)) :
    ¬ (ImplAction.exec (Msg := Msg) e w).isRecv := by intro h; exact h

@[simp]
theorem isRecv_send (r : Rep) (m : Msg) :
    ¬ (ImplAction.send (Id := Id) (Op := Op) (Obj := Obj) (Val := Val) r m).isRecv := by
  intro h; exact h

@[simp]
theorem isRecv_recv (r : Rep) (m : Msg) :
    (ImplAction.recv (Id := Id) (Op := Op) (Obj := Obj) (Val := Val) r m).isRecv := by trivial

@[simp]
theorem isRecv_internal (r : Rep) :
    ¬ (ImplAction.internal (Id := Id) (Op := Op) (Obj := Obj) (Val := Val) (Msg := Msg) r).isRecv :=
  by intro h; exact h

/-- Extract the executed event of an action, if it is an `exec` action. -/
def event? : ImplAction Id Rep Op Obj Val Msg → Option (Event Id Rep Op Obj Val)
  | .exec e _ => some e
  | _ => none

/-- The chronological list of executed client events in a trace `t`. -/
def execEvents (t : List (ImplAction Id Rep Op Obj Val Msg)) : List (Event Id Rep Op Obj Val) :=
  t.filterMap event?

@[simp]
theorem execEvents_nil : execEvents ([] : List (ImplAction Id Rep Op Obj Val Msg)) = [] := by rfl

@[simp]
theorem execEvents_cons_exec (e : Event Id Rep Op Obj Val)
    (w : Obj → Set (Event Id Rep Op Obj Val)) (t : List (ImplAction Id Rep Op Obj Val Msg)) :
    execEvents (.exec e w :: t) = e :: execEvents t := by rfl

@[simp]
theorem execEvents_cons_send (r : Rep) (m : Msg) (t : List (ImplAction Id Rep Op Obj Val Msg)) :
    execEvents (.send r m :: t) = execEvents t := by rfl

@[simp]
theorem execEvents_cons_recv (r : Rep) (m : Msg) (t : List (ImplAction Id Rep Op Obj Val Msg)) :
    execEvents (.recv r m :: t) = execEvents t := by rfl

@[simp]
theorem execEvents_cons_internal (r : Rep) (t : List (ImplAction Id Rep Op Obj Val Msg)) :
    execEvents (.internal r :: t) = execEvents t := by rfl

theorem execEvents_append (t₁ t₂ : List (ImplAction Id Rep Op Obj Val Msg)) :
    execEvents (t₁ ++ t₂) = execEvents t₁ ++ execEvents t₂ :=
  List.filterMap_append

theorem mem_execEvents_iff {t : List (ImplAction Id Rep Op Obj Val Msg)}
    {e : Event Id Rep Op Obj Val} :
    e ∈ execEvents t ↔ ∃ (i : Fin t.length) (wrMap : Obj → Set (Event Id Rep Op Obj Val)),
      t[i] = .exec e wrMap := by
  unfold execEvents
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨a, ha, he⟩
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
    cases h : t[i] with
    | exec e' wrMap =>
      rw [h] at he
      simp only [event?, Option.some.injEq] at he
      subst he
      exact ⟨⟨i, hi⟩, wrMap, h⟩
    | send _ _ => rw [h] at he; simp [event?] at he
    | recv _ _ => rw [h] at he; simp [event?] at he
    | internal _ => rw [h] at he; simp [event?] at he
  · rintro ⟨i, wrMap, hi⟩
    refine ⟨.exec e wrMap, ?_, rfl⟩
    rw [← hi]
    exact List.getElem_mem i.isLt

end ImplAction

section TraceSemantics

variable {Id : Type u₁} {Rep : Type u₂} {Op : Type u₃} {Obj : Type u₄} {Val : Type u₅}
  {Msg : Type (max u₁ u₂ u₃ u₄ u₅)}

/-- Single-step causal precedence between two positions in a trace `t`: either same-replica
program order (`i < j` on the same replica) or message delivery (`send r₁ m` before `recv r₂ m`). -/
def actionStep (t : List (ImplAction Id Rep Op Obj Val Msg)) (i j : Fin t.length) : Prop :=
  i.val < j.val ∧
    ((∃ r, (t[i]).rep? = some r ∧ (t[j]).rep? = some r) ∨
     (∃ r₁ r₂ m, t[i] = .send r₁ m ∧ t[j] = .recv r₂ m))

/-- Causal precedence `actionPrecedes t i j` is the transitive closure of `actionStep t`. -/
def actionPrecedes (t : List (ImplAction Id Rep Op Obj Val Msg)) :
    Fin t.length → Fin t.length → Prop :=
  Relation.TransGen (actionStep t)

/-- Causal precedence strictly increases trace index. -/
theorem actionPrecedes_lt {t : List (ImplAction Id Rep Op Obj Val Msg)} {i j : Fin t.length}
    (h : actionPrecedes t i j) : i.val < j.val := by
  induction h with
  | single hs => exact hs.1
  | tail _ hs ih => exact lt_trans ih hs.1

/-- Causal precedence is irreflexive. -/
theorem actionPrecedes_irrefl {t : List (ImplAction Id Rep Op Obj Val Msg)} (i : Fin t.length) :
    ¬ actionPrecedes t i i :=
  fun h ↦ Nat.lt_irrefl _ (actionPrecedes_lt h)

/-- On a receive-free trace, causal precedence coincides with same-replica trace order. -/
theorem actionPrecedes_no_recv_iff {t : List (ImplAction Id Rep Op Obj Val Msg)}
    (hnr : ∀ a ∈ t, ¬ a.isRecv) {i j : Fin t.length} :
    actionPrecedes t i j ↔
      i.val < j.val ∧ ∃ r, (t[i]).rep? = some r ∧ (t[j]).rep? = some r := by
  constructor
  · intro h
    induction h with
    | @single b hs =>
      rcases hs.2 with hrep | ⟨r₁, r₂, m, _, hrecv⟩
      · exact ⟨hs.1, hrep⟩
      · exfalso
        have hmem : t[b] ∈ t := List.getElem_mem b.isLt
        rw [hrecv] at hmem
        exact hnr _ hmem (ImplAction.isRecv_recv r₂ m)
    | @tail b c _ hs ih =>
      rcases ih with ⟨hlt₁, r, hri, hrb⟩
      rcases hs.2 with ⟨r', hrb', hrc⟩ | ⟨r₁, r₂, m, _, hrecv⟩
      · rw [hrb] at hrb'
        have hrr' : r = r' := Option.some.inj hrb'
        subst hrr'
        exact ⟨lt_trans hlt₁ hs.1, r, hri, hrc⟩
      · exfalso
        have hmem : t[c] ∈ t := List.getElem_mem c.isLt
        rw [hrecv] at hmem
        exact hnr _ hmem (ImplAction.isRecv_recv r₂ m)
  · rintro ⟨hlt, hrep⟩
    exact Relation.TransGen.single ⟨hlt, Or.inl hrep⟩

/-- Structural well-formedness of an implementation trace `t` (Section 5):
all executed events are non-initial with unique IDs, and every read-from write either is
`Event.init` or causally precedes the reading event in `t`. -/
structure TraceWellFormed (t : List (ImplAction Id Rep Op Obj Val Msg)) : Prop where
  /-- Executed events are client invocations, never `Event.init`. -/
  no_init : ∀ (i : Fin t.length) (e : Event Id Rep Op Obj Val)
      (wrMap : Obj → Set (Event Id Rep Op Obj Val)),
      t[i] = .exec e wrMap → e ≠ Event.init
  /-- Distinct `exec` positions in `t` have distinct event IDs. -/
  unique_ids : ∀ (i j : Fin t.length) (e₁ e₂ : Event Id Rep Op Obj Val)
      (w₁ w₂ : Obj → Set (Event Id Rep Op Obj Val)),
      t[i] = .exec e₁ w₁ → t[j] = .exec e₂ w₂ → e₁.id? = e₂.id? → i = j
  /-- Every read-from edge `w ∈ wrMap x` writes `x` and either is `Event.init` or causally
  precedes the reading event in `t`. -/
  wr_causal : ∀ (i : Fin t.length) (e : Event Id Rep Op Obj Val)
      (wrMap : Obj → Set (Event Id Rep Op Obj Val)),
      t[i] = .exec e wrMap → ∀ x w, w ∈ wrMap x →
        w.writes x ∧ (w = Event.init ∨
          ∃ (j : Fin t.length) (wrMap' : Obj → Set (Event Id Rep Op Obj Val)),
            t[j] = .exec w wrMap' ∧ actionPrecedes t j i)

/-- Helper: event set of a trace (`Event.init` plus all executed events). -/
def traceEvents (t : List (ImplAction Id Rep Op Obj Val Msg)) : Set (Event Id Rep Op Obj Val) :=
  { e | e = Event.init ∨ e ∈ ImplAction.execEvents t }

/-- Characterization of membership in `traceEvents`. -/
theorem mem_traceEvents_iff {t : List (ImplAction Id Rep Op Obj Val Msg)}
    {e : Event Id Rep Op Obj Val} :
    e ∈ traceEvents t ↔ e = Event.init ∨ e ∈ ImplAction.execEvents t := by rfl

/-- Helper: trace index rank (`0` for `Event.init`, `i.val + 1` for `t[i] = .exec e _`). -/
private theorem traceEvents_finite (t : List (ImplAction Id Rep Op Obj Val Msg)) :
    (traceEvents t).Finite := by
  have hEq : traceEvents t = insert Event.init { e | e ∈ ImplAction.execEvents t } := by
    ext e
    simp [traceEvents]
  rw [hEq]
  exact Set.Finite.insert Event.init (ImplAction.execEvents t).finite_toSet

/-- Helper: session order induced by a trace `t`. -/
def traceSo (t : List (ImplAction Id Rep Op Obj Val Msg))
    (a b : Event Id Rep Op Obj Val) : Prop :=
  (a = Event.init ∧ b ∈ traceEvents t ∧ b ≠ Event.init) ∨
  ∃ (i j : Fin t.length) (w₁ w₂ : Obj → Set (Event Id Rep Op Obj Val)) (r : Rep),
    i.val < j.val ∧ t[i] = .exec a w₁ ∧ t[j] = .exec b w₂ ∧
      a.rep? = some r ∧ b.rep? = some r

/-- Characterization of `traceSo`. -/
theorem traceSo_iff {t : List (ImplAction Id Rep Op Obj Val Msg)}
    {a b : Event Id Rep Op Obj Val} :
    traceSo t a b ↔
      (a = Event.init ∧ b ∈ traceEvents t ∧ b ≠ Event.init) ∨
      ∃ (i j : Fin t.length) (w₁ w₂ : Obj → Set (Event Id Rep Op Obj Val)) (r : Rep),
        i.val < j.val ∧ t[i] = .exec a w₁ ∧ t[j] = .exec b w₂ ∧
          a.rep? = some r ∧ b.rep? = some r := by rfl

/-- Helper: write-read relation induced by a trace `t`. -/
def traceWr (t : List (ImplAction Id Rep Op Obj Val Msg)) (x : Obj)
    (e : Event Id Rep Op Obj Val) : Set (Event Id Rep Op Obj Val) :=
  { w | ∃ (i : Fin t.length) (wrMap : Obj → Set (Event Id Rep Op Obj Val)),
      t[i] = .exec e wrMap ∧ w ∈ wrMap x }

/-- Characterization of membership in `traceWr`. -/
theorem mem_traceWr_iff {t : List (ImplAction Id Rep Op Obj Val Msg)} {x : Obj}
    {e w : Event Id Rep Op Obj Val} :
    w ∈ traceWr t x e ↔
      ∃ (i : Fin t.length) (wrMap : Obj → Set (Event Id Rep Op Obj Val)),
        t[i] = .exec e wrMap ∧ w ∈ wrMap x := by rfl

/-- Helper: strict total trace-order extending `traceRb` (used to build a default execution). -/
def traceOrder (t : List (ImplAction Id Rep Op Obj Val Msg))
    (a b : Event Id Rep Op Obj Val) : Prop :=
  (a = Event.init ∧ b ∈ traceEvents t ∧ b ≠ Event.init) ∨
  ∃ (i j : Fin t.length) (w₁ w₂ : Obj → Set (Event Id Rep Op Obj Val)),
    i.val < j.val ∧ t[i] = .exec a w₁ ∧ t[j] = .exec b w₂

/-- Characterization of `traceOrder`. -/
theorem traceOrder_iff {t : List (ImplAction Id Rep Op Obj Val Msg)}
    {a b : Event Id Rep Op Obj Val} :
    traceOrder t a b ↔
      (a = Event.init ∧ b ∈ traceEvents t ∧ b ≠ Event.init) ∨
      ∃ (i j : Fin t.length) (w₁ w₂ : Obj → Set (Event Id Rep Op Obj Val)),
        i.val < j.val ∧ t[i] = .exec a w₁ ∧ t[j] = .exec b w₂ := by rfl

/-- Helper: receive-before relation induced by a trace `t`. -/
def traceRb (t : List (ImplAction Id Rep Op Obj Val Msg))
    (a b : Event Id Rep Op Obj Val) : Prop :=
  (a = Event.init ∧ b ∈ traceEvents t ∧ b ≠ Event.init) ∨
  ∃ (i j : Fin t.length) (w₁ w₂ : Obj → Set (Event Id Rep Op Obj Val)),
    t[i] = .exec a w₁ ∧ t[j] = .exec b w₂ ∧ actionPrecedes t i j

/-- `traceOrder` is irreflexive on well-formed traces. -/
theorem traceOrder_irrefl {t : List (ImplAction Id Rep Op Obj Val Msg)} (ht : TraceWellFormed t)
    (a : Event Id Rep Op Obj Val) : ¬ traceOrder t a a := by
  rintro (⟨rfl, _, hne⟩ | ⟨i, j, w₁, w₂, hlt, hi, hj⟩)
  · exact hne rfl
  · have hij : i = j := ht.unique_ids i j a a w₁ w₂ hi hj rfl
    subst hij
    exact Nat.lt_irrefl _ hlt

/-- `traceOrder` is transitive on well-formed traces. -/
theorem traceOrder_trans {t : List (ImplAction Id Rep Op Obj Val Msg)} (ht : TraceWellFormed t)
    {a b c : Event Id Rep Op Obj Val} (hab : traceOrder t a b) (hbc : traceOrder t b c) :
    traceOrder t a c := by
  rcases hab with ⟨rfl, _, hne⟩ | ⟨i, j, w₁, w₂, hlt₁, hi, hj⟩
  · rcases hbc with ⟨rfl, _, _⟩ | ⟨j, k, w₂, w₃, _, _, hk⟩
    · exact (hne rfl).elim
    · exact Or.inl ⟨rfl, Or.inr (ImplAction.mem_execEvents_iff.mpr ⟨k, w₃, hk⟩),
        ht.no_init k c w₃ hk⟩
  · rcases hbc with ⟨hbinit, _, _⟩ | ⟨j', k, w₂', w₃, hlt₂, hj', hk⟩
    · exact (ht.no_init j b w₂ hj hbinit).elim
    · have hjj' : j = j' := ht.unique_ids j j' b b w₂ w₂' hj hj' rfl
      subst hjj'
      exact Or.inr ⟨i, k, w₁, w₃, lt_trans hlt₁ hlt₂, hi, hk⟩

/-- `traceRb` is contained in `traceOrder`. -/
theorem traceRb_sub_traceOrder {t : List (ImplAction Id Rep Op Obj Val Msg)}
    {a b : Event Id Rep Op Obj Val} (h : traceRb t a b) : traceOrder t a b := by
  rcases h with hinit | ⟨i, j, w₁, w₂, hi, hj, hprec⟩
  · exact Or.inl hinit
  · exact Or.inr ⟨i, j, w₁, w₂, actionPrecedes_lt hprec, hi, hj⟩

/-- `traceSo` is contained in `traceRb`. -/
theorem traceSo_sub_traceRb {t : List (ImplAction Id Rep Op Obj Val Msg)}
    {a b : Event Id Rep Op Obj Val} (h : traceSo t a b) : traceRb t a b := by
  rcases h with hinit | ⟨i, j, w₁, w₂, r, hlt, hi, hj, ha, hb⟩
  · exact Or.inl hinit
  · refine Or.inr ⟨i, j, w₁, w₂, hi, hj, Relation.TransGen.single ⟨hlt, Or.inl ⟨r, ?_, ?_⟩⟩⟩
    · rw [hi]; exact ha
    · rw [hj]; exact hb

/-- On a receive-free trace, `traceRb` equals `traceSo`. -/
theorem traceRb_eq_traceSo_of_no_recv {t : List (ImplAction Id Rep Op Obj Val Msg)}
    (hnr : ∀ a ∈ t, ¬ a.isRecv) : traceRb t = traceSo t := by
  funext a b
  apply propext
  constructor
  · intro h
    rcases h with hinit | ⟨i, j, w₁, w₂, hi, hj, hprec⟩
    · exact Or.inl hinit
    · obtain ⟨hlt, r, hri, hrj⟩ := (actionPrecedes_no_recv_iff hnr).mp hprec
      rw [hi, ImplAction.rep?_exec] at hri
      rw [hj, ImplAction.rep?_exec] at hrj
      exact Or.inr ⟨i, j, w₁, w₂, r, hlt, hi, hj, hri, hrj⟩
  · exact traceSo_sub_traceRb

/-- The `History` induced by a well-formed implementation trace `t` (Section 5). -/
def traceHistory (t : List (ImplAction Id Rep Op Obj Val Msg)) (ht : TraceWellFormed t) :
    History Id Rep Op Obj Val where
  events := traceEvents t
  events_finite := traceEvents_finite t
  init_mem := Or.inl rfl
  unique_id := by
    intro e₁ he₁ e₂ he₂ hid
    rcases he₁ with rfl | he₁
    · rcases he₂ with rfl | he₂
      · rfl
      · obtain ⟨j, w₂, hj⟩ := ImplAction.mem_execEvents_iff.mp he₂
        cases e₂ with
        | init => exact (ht.no_init j Event.init w₂ hj rfl).elim
        | invoke i₂ r₂ op₂ wv₂ => simp at hid
    · obtain ⟨i, w₁, hi⟩ := ImplAction.mem_execEvents_iff.mp he₁
      rcases he₂ with rfl | he₂
      · cases e₁ with
        | init => exact (ht.no_init i Event.init w₁ hi rfl).elim
        | invoke i₁ r₁ op₁ wv₁ => simp at hid
      · obtain ⟨j, w₂, hj⟩ := ImplAction.mem_execEvents_iff.mp he₂
        have hij : i = j := ht.unique_ids i j e₁ e₂ w₁ w₂ hi hj hid
        subst hij
        rw [hi] at hj
        exact (ImplAction.exec.inj hj).1
  so := traceSo t
  so_domain := by
    rintro a b (⟨rfl, hb, _⟩ | ⟨i, j, w₁, w₂, _, _, hi, hj, _, _⟩)
    · exact ⟨Or.inl rfl, hb⟩
    · exact ⟨Or.inr (ImplAction.mem_execEvents_iff.mpr ⟨i, w₁, hi⟩),
        Or.inr (ImplAction.mem_execEvents_iff.mpr ⟨j, w₂, hj⟩)⟩
  so_irrefl := fun a h ↦ traceOrder_irrefl ht a (traceRb_sub_traceOrder (traceSo_sub_traceRb h))
  so_trans := by
    intro a b c hab hbc
    rcases hab with ⟨rfl, _, hne⟩ | ⟨i, j, w₁, w₂, r, hlt₁, hi, hj, ha, hb⟩
    · rcases hbc with ⟨rfl, _, _⟩ | ⟨j, k, w₂, w₃, _, _, _, hk, _, _⟩
      · exact (hne rfl).elim
      · exact Or.inl ⟨rfl, Or.inr (ImplAction.mem_execEvents_iff.mpr ⟨k, w₃, hk⟩),
          ht.no_init k c w₃ hk⟩
    · rcases hbc with ⟨hbinit, _, _⟩ | ⟨j', k, w₂', w₃, r', hlt₂, hj', hk, hb', hc⟩
      · exact (ht.no_init j b w₂ hj hbinit).elim
      · have hjj' : j = j' := ht.unique_ids j j' b b w₂ w₂' hj hj' rfl
        subst hjj'
        rw [hb] at hb'
        have hrr' : r = r' := Option.some.inj hb'
        subst hrr'
        exact Or.inr ⟨i, k, w₁, w₃, r, lt_trans hlt₁ hlt₂, hi, hk, ha, hc⟩
  so_init := fun e he hne ↦ Or.inl ⟨rfl, he, hne⟩
  so_same_rep := by
    intro a b hab hane
    rcases hab with ⟨rfl, _, _⟩ | ⟨_, _, _, _, r, _, _, _, ha, hb⟩
    · exact (hane rfl).elim
    · rw [ha, hb]
  so_total_rep := by
    intro a ha b hb hane hbne hne hrep
    have ha' : a ∈ ImplAction.execEvents t := ha.resolve_left hane
    have hb' : b ∈ ImplAction.execEvents t := hb.resolve_left hbne
    obtain ⟨i, w₁, hi⟩ := ImplAction.mem_execEvents_iff.mp ha'
    obtain ⟨j, w₂, hj⟩ := ImplAction.mem_execEvents_iff.mp hb'
    cases a with
    | init => exact (hane rfl).elim
    | invoke i₁ r₁ op₁ wv₁ =>
      have har : (Event.invoke i₁ r₁ op₁ wv₁).rep? = some r₁ := Event.rep?_invoke _ _ _ _
      have hbr : b.rep? = some r₁ := hrep.symm.trans har
      have hij_ne : i ≠ j := by
        intro hij; subst hij; rw [hi] at hj; exact hne (ImplAction.exec.inj hj).1
      rcases lt_or_gt_of_ne hij_ne with hlt | hgt
      · exact Or.inl (Or.inr ⟨i, j, w₁, w₂, r₁, hlt, hi, hj, har, hbr⟩)
      · exact Or.inr (Or.inr ⟨j, i, w₂, w₁, r₁, hgt, hj, hi, hbr, har⟩)
  wr := traceWr t
  wr_subset := by
    intro x e w ⟨i, wrMap, hi, hw⟩
    rcases (ht.wr_causal i e wrMap hi x w hw).2 with rfl | ⟨j, wrMap', hj, _⟩
    · exact Or.inl rfl
    · exact Or.inr (ImplAction.mem_execEvents_iff.mpr ⟨j, wrMap', hj⟩)
  wr_target_mem := fun x e w ⟨i, wrMap, hi, _⟩ ↦
    Or.inr (ImplAction.mem_execEvents_iff.mpr ⟨i, wrMap, hi⟩)
  wr_writes := fun x e w ⟨i, wrMap, hi, hw⟩ ↦ (ht.wr_causal i e wrMap hi x w hw).1
  wr_init := by
    intro x
    ext w
    simp only [traceWr, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨i, wrMap, hi, _⟩
    exact ht.no_init i Event.init wrMap hi rfl
  so_wr_acyclic := by
    constructor
    intro a h
    have hord : ∀ b, Relation.TransGen (fun u v ↦ traceSo t u v ∨ ∃ x, u ∈ traceWr t x v) a b →
        traceOrder t a b := by
      intro b htg
      induction htg with
      | single hstep =>
        rcases hstep with hso | hwr
        · exact traceRb_sub_traceOrder (traceSo_sub_traceRb hso)
        · obtain ⟨x, i, wrMap, hi, hw⟩ := hwr
          rcases (ht.wr_causal i _ wrMap hi x _ hw).2 with rfl | ⟨j, wrMap', hj, hprec⟩
          · exact Or.inl ⟨rfl, Or.inr (ImplAction.mem_execEvents_iff.mpr ⟨i, wrMap, hi⟩),
              ht.no_init i _ wrMap hi⟩
          · exact Or.inr ⟨j, i, wrMap', wrMap, actionPrecedes_lt hprec, hj, hi⟩
      | tail _ hstep ih =>
        apply traceOrder_trans ht ih
        rcases hstep with hso | hwr
        · exact traceRb_sub_traceOrder (traceSo_sub_traceRb hso)
        · obtain ⟨x, i, wrMap, hi, hw⟩ := hwr
          rcases (ht.wr_causal i _ wrMap hi x _ hw).2 with rfl | ⟨j, wrMap', hj, hprec⟩
          · exact Or.inl ⟨rfl, Or.inr (ImplAction.mem_execEvents_iff.mpr ⟨i, wrMap, hi⟩),
              ht.no_init i _ wrMap hi⟩
          · exact Or.inr ⟨j, i, wrMap', wrMap, actionPrecedes_lt hprec, hj, hi⟩
    exact traceOrder_irrefl ht a (hord a h)

@[simp]
theorem traceHistory_events (t : List (ImplAction Id Rep Op Obj Val Msg)) (ht : TraceWellFormed t) :
    (traceHistory t ht).events = traceEvents t := by rfl

@[simp]
theorem traceHistory_so (t : List (ImplAction Id Rep Op Obj Val Msg)) (ht : TraceWellFormed t) :
    (traceHistory t ht).so = traceSo t := by rfl

@[simp]
theorem traceHistory_wr (t : List (ImplAction Id Rep Op Obj Val Msg)) (ht : TraceWellFormed t) :
    (traceHistory t ht).wr = traceWr t := by rfl

/-- The canonical abstract execution induced by a well-formed trace `t`, taking
`ar := traceOrder t`. -/
def traceDefaultExec (t : List (ImplAction Id Rep Op Obj Val Msg)) (ht : TraceWellFormed t) :
    AbstractExecution Id Rep Op Obj Val where
  toHistory := traceHistory t ht
  rb := traceRb t
  rb_domain := by
    rintro a b (⟨rfl, hb, _⟩ | ⟨i, j, w₁, w₂, hi, hj, _⟩)
    · exact ⟨Or.inl rfl, hb⟩
    · exact ⟨Or.inr (ImplAction.mem_execEvents_iff.mpr ⟨i, w₁, hi⟩),
        Or.inr (ImplAction.mem_execEvents_iff.mpr ⟨j, w₂, hj⟩)⟩
  rb_asymm := fun a b hab hba ↦
    traceOrder_irrefl ht a (traceOrder_trans ht (traceRb_sub_traceOrder hab)
      (traceRb_sub_traceOrder hba))
  rb_so_closed := by
    intro a b c hab hbc
    rcases hab with ⟨rfl, _, hne⟩ | ⟨i, j, w₁, w₂, hi, hj, hprec⟩
    · rcases hbc with ⟨rfl, _, _⟩ | ⟨j, k, _, w₃, _, _, _, hk, _, _⟩
      · exact (hne rfl).elim
      · exact Or.inl ⟨rfl, Or.inr (ImplAction.mem_execEvents_iff.mpr ⟨k, w₃, hk⟩),
          ht.no_init k c w₃ hk⟩
    · rcases hbc with ⟨hbinit, _, _⟩ | ⟨j', k, w₂', w₃, r, hlt, hj', hk, hbr, hcr⟩
      · exact (ht.no_init j b w₂ hj hbinit).elim
      · have hjj' : j = j' := ht.unique_ids j j' b b w₂ w₂' hj hj' rfl
        subst hjj'
        refine Or.inr ⟨i, k, w₁, w₃, hi, hk, Relation.TransGen.tail hprec ⟨hlt, Or.inl ⟨r, ?_, ?_⟩⟩⟩
        · rw [hj']; exact hbr
        · rw [hk]; exact hcr
  so_sub_rb := fun _ _ h ↦ traceSo_sub_traceRb h
  wr_sub_rb := by
    intro x w e ⟨i, wrMap, hi, hw⟩
    rcases (ht.wr_causal i e wrMap hi x w hw).2 with rfl | ⟨j, wrMap', hj, hprec⟩
    · exact Or.inl ⟨rfl, Or.inr (ImplAction.mem_execEvents_iff.mpr ⟨i, wrMap, hi⟩),
        ht.no_init i e wrMap hi⟩
    · exact Or.inr ⟨j, i, wrMap', wrMap, hj, hi, hprec⟩
  ar := traceOrder t
  ar_domain := by
    rintro a b (⟨rfl, hb, _⟩ | ⟨i, j, w₁, w₂, _, hi, hj⟩)
    · exact ⟨Or.inl rfl, hb⟩
    · exact ⟨Or.inr (ImplAction.mem_execEvents_iff.mpr ⟨i, w₁, hi⟩),
        Or.inr (ImplAction.mem_execEvents_iff.mpr ⟨j, w₂, hj⟩)⟩
  ar_irrefl := traceOrder_irrefl ht
  ar_trans := fun _ _ _ ↦ traceOrder_trans ht
  ar_total := by
    intro a ha b hb hne
    by_cases hainit : a = Event.init
    · subst hainit
      exact Or.inl (Or.inl ⟨rfl, hb, hne.symm⟩)
    · by_cases hbinit : b = Event.init
      · subst hbinit
        exact Or.inr (Or.inl ⟨rfl, ha, hainit⟩)
      · obtain ⟨i, w₁, hi⟩ := ImplAction.mem_execEvents_iff.mp (ha.resolve_left hainit)
        obtain ⟨j, w₂, hj⟩ := ImplAction.mem_execEvents_iff.mp (hb.resolve_left hbinit)
        have hij_ne : i ≠ j := by
          intro hij; subst hij; rw [hi] at hj; exact hne (ImplAction.exec.inj hj).1
        rcases lt_or_gt_of_ne hij_ne with hlt | hgt
        · exact Or.inl (Or.inr ⟨i, j, w₁, w₂, hlt, hi, hj⟩)
        · exact Or.inr (Or.inr ⟨j, i, w₂, w₁, hgt, hj, hi⟩)
  rb_sub_ar := fun _ _ h ↦ traceRb_sub_traceOrder h

@[simp]
theorem traceDefaultExec_toHistory (t : List (ImplAction Id Rep Op Obj Val Msg))
    (ht : TraceWellFormed t) : (traceDefaultExec t ht).toHistory = traceHistory t ht := by rfl

@[simp]
theorem traceDefaultExec_rb (t : List (ImplAction Id Rep Op Obj Val Msg))
    (ht : TraceWellFormed t) : (traceDefaultExec t ht).rb = traceRb t := by rfl

@[simp]
theorem traceDefaultExec_ar (t : List (ImplAction Id Rep Op Obj Val Msg))
    (ht : TraceWellFormed t) : (traceDefaultExec t ht).ar = traceOrder t := by rfl

/-- An abstract execution `ξ` is induced by a well-formed trace `t` iff its history is
`traceHistory t ht` and its receive-before relation is `traceRb t` (allowing any strict total
arbitration order `ξ.ar ⊇ traceRb t`). -/
def IsInducedExec (t : List (ImplAction Id Rep Op Obj Val Msg)) (ht : TraceWellFormed t)
    (ξ : AbstractExecution Id Rep Op Obj Val) : Prop :=
  ξ.toHistory = traceHistory t ht ∧ ξ.rb = traceRb t

/-- Characterization of `IsInducedExec`. -/
theorem isInducedExec_iff {t : List (ImplAction Id Rep Op Obj Val Msg)} {ht : TraceWellFormed t}
    {ξ : AbstractExecution Id Rep Op Obj Val} :
    IsInducedExec t ht ξ ↔ ξ.toHistory = traceHistory t ht ∧ ξ.rb = traceRb t := by rfl

/-- `traceDefaultExec` is always an induced execution of `t`. -/
theorem isInducedExec_traceDefaultExec (t : List (ImplAction Id Rep Op Obj Val Msg))
    (ht : TraceWellFormed t) : IsInducedExec t ht (traceDefaultExec t ht) :=
  ⟨rfl, rfl⟩

/-- If `ξ` is induced by a receive-free trace `t`, then `ξ.rb = ξ.so` (Step 2 prerequisite). -/
theorem IsInducedExec.rb_eq_so_of_no_recv {t : List (ImplAction Id Rep Op Obj Val Msg)}
    {ht : TraceWellFormed t} {ξ : AbstractExecution Id Rep Op Obj Val}
    (hind : IsInducedExec t ht ξ) (hnr : ∀ a ∈ t, ¬ a.isRecv) : ξ.rb = ξ.so := by
  have h1 : ξ.rb = traceRb t := hind.2
  have h2 : ξ.so = traceSo t := by
    change ξ.toHistory.so = (traceHistory t ht).so
    rw [hind.1]
  rw [h1, h2]
  exact traceRb_eq_traceSo_of_no_recv hnr

end TraceSemantics

section ProgramsAndImpls

variable {Id : Type u₁} {Rep : Type u₂} {Op : Type u₃} {Obj : Type u₄} {Val : Type u₅}

/-- A well-formed finite client program over an operation specification `O`, formalized on
`Cslib.LTS` (Section 5 of `arXiv:2510.21304`). -/
structure Program (O : OpSpec Id Rep Op Obj Val) where
  /-- Program control state space. -/
  State : Type (max u₁ u₂ u₃ u₄ u₅)
  /-- Underlying `Cslib.LTS` whose labels are operation invocation events. -/
  lts : Cslib.LTS State (Event Id Rep Op Obj Val)
  /-- Initial program state. -/
  init : State
  /-- Every program transition emits an invocation of an allowed operation (never `Event.init`). -/
  only_invoke : ∀ q e q', lts.Tr q e q' →
      ∃ i r op w, e = Event.invoke i r op w ∧ op ∈ O.allowedOps
  /-- Output-receptivity: the program accepts any written-value map returned by the storage. -/
  receptive : ∀ q i r op w q', lts.Tr q (Event.invoke i r op w) q' →
      ∀ w', ∃ q'', lts.Tr q (Event.invoke i r op w') q''
  /-- Event IDs are unique along every program trace starting from `init`. -/
  unique_ids : ∀ ts ∈ lts.traces init, (ts.map Event.id?).Nodup
  /-- Finiteness: there is a global upper bound on trace lengths from `init`. -/
  isFinite : ∃ B : ℕ, ∀ ts ∈ lts.traces init, ts.length ≤ B

/-- Asymmetric parallel composition `I ∥ P` on `Cslib.LTS` (Section 5):
`exec e wrMap` transitions synchronize with `P` on event `e`, while `send`, `recv`, and `internal`
transitions advance only the storage implementation `I`. -/
def asymmetricParallel {IState PState : Type (max u₁ u₂ u₃ u₄ u₅)}
    {Msg : Type (max u₁ u₂ u₃ u₄ u₅)}
    (Ilts : Cslib.LTS IState (ImplAction Id Rep Op Obj Val Msg))
    (Plts : Cslib.LTS PState (Event Id Rep Op Obj Val)) :
    Cslib.LTS (IState × PState) (ImplAction Id Rep Op Obj Val Msg) where
  Tr := fun ⟨s, q⟩ a ⟨s', q'⟩ ↦
    match a with
    | .exec e wrMap => Ilts.Tr s (.exec e wrMap) s' ∧ Plts.Tr q e q'
    | .send r m => Ilts.Tr s (.send r m) s' ∧ q' = q
    | .recv r m => Ilts.Tr s (.recv r m) s' ∧ q' = q
    | .internal r => Ilts.Tr s (.internal r) s' ∧ q' = q

/-- Characterization of an `exec` transition in `asymmetricParallel`. -/
theorem asymmetricParallel_tr_exec {IState PState Msg : Type (max u₁ u₂ u₃ u₄ u₅)}
    {Ilts : Cslib.LTS IState (ImplAction Id Rep Op Obj Val Msg)}
    {Plts : Cslib.LTS PState (Event Id Rep Op Obj Val)}
    {s s' : IState} {q q' : PState} {e : Event Id Rep Op Obj Val}
    {wrMap : Obj → Set (Event Id Rep Op Obj Val)} :
    (asymmetricParallel Ilts Plts).Tr (s, q) (.exec e wrMap) (s', q') ↔
      Ilts.Tr s (.exec e wrMap) s' ∧ Plts.Tr q e q' := by rfl

/-- Projecting a multi-step trace of `I ∥ P` onto `P` yields `P.MTr` along `execEvents t`. -/
theorem asymmetricParallel_proj_program {IState PState : Type (max u₁ u₂ u₃ u₄ u₅)}
    {Msg : Type (max u₁ u₂ u₃ u₄ u₅)}
    {Ilts : Cslib.LTS IState (ImplAction Id Rep Op Obj Val Msg)}
    {Plts : Cslib.LTS PState (Event Id Rep Op Obj Val)}
    {s s' : IState} {q q' : PState} {t : List (ImplAction Id Rep Op Obj Val Msg)}
    (h : (asymmetricParallel Ilts Plts).MTr (s, q) t (s', q')) :
    Plts.MTr q (ImplAction.execEvents t) q' := by
  generalize hsq : (s, q) = sq at h
  generalize hsq' : (s', q') = sq' at h
  induction h generalizing s q s' q' with
  | refl =>
    cases hsq; cases hsq'
    exact .refl
  | @stepL sq₁ a sq₂ t' sq₃ hstep hrest ih =>
    subst hsq
    rcases sq₂ with ⟨s₂, q₂⟩
    cases a with
    | exec e wrMap =>
      exact .stepL hstep.2 (ih rfl hsq')
    | send r m =>
      rcases hstep with ⟨_, rfl⟩
      exact ih rfl hsq'
    | recv r m =>
      rcases hstep with ⟨_, rfl⟩
      exact ih rfl hsq'
    | internal r =>
      rcases hstep with ⟨_, rfl⟩
      exact ih rfl hsq'

/-- Projecting a multi-step trace of `I ∥ P` onto `I` yields `I.MTr` along `t`. -/
theorem asymmetricParallel_proj_impl {IState PState : Type (max u₁ u₂ u₃ u₄ u₅)}
    {Msg : Type (max u₁ u₂ u₃ u₄ u₅)}
    {Ilts : Cslib.LTS IState (ImplAction Id Rep Op Obj Val Msg)}
    {Plts : Cslib.LTS PState (Event Id Rep Op Obj Val)}
    {s s' : IState} {q q' : PState} {t : List (ImplAction Id Rep Op Obj Val Msg)}
    (h : (asymmetricParallel Ilts Plts).MTr (s, q) t (s', q')) :
    Ilts.MTr s t s' := by
  generalize hsq : (s, q) = sq at h
  generalize hsq' : (s', q') = sq' at h
  induction h generalizing s q s' q' with
  | refl =>
    cases hsq; cases hsq'
    exact .refl
  | @stepL sq₁ a sq₂ t' sq₃ hstep hrest ih =>
    subst hsq
    rcases sq₂ with ⟨s₂, q₂⟩
    cases a with
    | exec e wrMap => exact .stepL hstep.1 (ih rfl hsq')
    | send r m => exact .stepL hstep.1 (ih rfl hsq')
    | recv r m => exact .stepL hstep.1 (ih rfl hsq')
    | internal r => exact .stepL hstep.1 (ih rfl hsq')

/-- A distributed storage implementation (Section 5 of `arXiv:2510.21304`) on `Cslib.LTS`. -/
structure StorageImpl (Id : Type u₁) (Rep : Type u₂) (Op : Type u₃)
    (Obj : Type u₄) (Val : Type u₅) where
  /-- Implementation global state space. -/
  State : Type (max u₁ u₂ u₃ u₄ u₅)
  /-- Network message type. -/
  Msg : Type (max u₁ u₂ u₃ u₄ u₅)
  /-- Underlying `Cslib.LTS` over `ImplAction`. -/
  lts : Cslib.LTS State (ImplAction Id Rep Op Obj Val Msg)
  /-- Initial storage state. -/
  init : State
  /-- Physical causality of read-from provenance along every implementation trace:
  every `w ∈ wrMap x` writes `x` and either is `Event.init` or causally precedes the reading event
  in the trace. -/
  wr_causal : ∀ t ∈ lts.traces init,
      ∀ (i : Fin t.length) (e : Event Id Rep Op Obj Val)
        (wrMap : Obj → Set (Event Id Rep Op Obj Val)),
        t[i] = .exec e wrMap → ∀ x w, w ∈ wrMap x →
          w.writes x ∧ (w = Event.init ∨
            ∃ (j : Fin t.length) (wrMap' : Obj → Set (Event Id Rep Op Obj Val)),
              t[j] = .exec w wrMap' ∧ actionPrecedes t j i)

/-- Every trace of `I ∥ P` (for any well-formed program `P` over `O`) satisfies
`TraceWellFormed`. -/
theorem traceWellFormed_of_parallel {O : OpSpec Id Rep Op Obj Val}
    (I : StorageImpl Id Rep Op Obj Val) (P : Program O)
    {t : List (ImplAction Id Rep Op Obj Val I.Msg)}
    (ht : t ∈ (asymmetricParallel I.lts P.lts).traces (I.init, P.init)) :
    TraceWellFormed t := by
  obtain ⟨⟨s', q'⟩, hmtr⟩ := ht
  have hI : t ∈ I.lts.traces I.init := ⟨s', asymmetricParallel_proj_impl hmtr⟩
  have hP : ImplAction.execEvents t ∈ P.lts.traces P.init :=
    ⟨q', asymmetricParallel_proj_program hmtr⟩
  have hnodup : ((ImplAction.execEvents t).map Event.id?).Nodup := P.unique_ids _ hP
  -- Helper lemma: `execEvents t` preserves `Nodup` of `id?` across distinct `exec` indices.
  have hmap_inj : ∀ (l : List (ImplAction Id Rep Op Obj Val I.Msg)),
      ((ImplAction.execEvents l).map Event.id?).Nodup →
      ∀ (i j : Fin l.length) (e₁ e₂ : Event Id Rep Op Obj Val)
        (w₁ w₂ : Obj → Set (Event Id Rep Op Obj Val)),
        l[i] = .exec e₁ w₁ → l[j] = .exec e₂ w₂ → e₁.id? = e₂.id? → i = j := by
    intro l
    induction l with
    | nil => intro _ i; exact Fin.elim0 i
    | cons a ls ih =>
      intro hnd i j e₁ e₂ w₁ w₂ hi hj hid
      cases a with
      | exec e₀ w₀ =>
        simp only [ImplAction.execEvents_cons_exec, List.map_cons, List.nodup_cons] at hnd
        cases i using Fin.cases with
        | zero =>
          cases j using Fin.cases with
          | zero => rfl
          | succ j' =>
            have he₁ : e₀ = e₁ := (ImplAction.exec.inj hi).1
            have hmem : e₂ ∈ ImplAction.execEvents ls :=
              ImplAction.mem_execEvents_iff.mpr ⟨j', w₂, hj⟩
            have hmem_id : e₀.id? ∈ (ImplAction.execEvents ls).map Event.id? := by
              rw [he₁, hid]
              exact List.mem_map_of_mem hmem
            exact (hnd.1 hmem_id).elim
        | succ i' =>
          cases j using Fin.cases with
          | zero =>
            have he₂ : e₀ = e₂ := (ImplAction.exec.inj hj).1
            have hmem : e₁ ∈ ImplAction.execEvents ls :=
              ImplAction.mem_execEvents_iff.mpr ⟨i', w₁, hi⟩
            have hmem_id : e₀.id? ∈ (ImplAction.execEvents ls).map Event.id? := by
              rw [he₂, ← hid]
              exact List.mem_map_of_mem hmem
            exact (hnd.1 hmem_id).elim
          | succ j' =>
            exact congrArg Fin.succ (ih hnd.2 i' j' e₁ e₂ w₁ w₂ hi hj hid)
      | send r m =>
        simp only [ImplAction.execEvents_cons_send] at hnd
        cases i using Fin.cases with
        | zero => cases hi
        | succ i' =>
          cases j using Fin.cases with
          | zero => cases hj
          | succ j' => exact congrArg Fin.succ (ih hnd i' j' e₁ e₂ w₁ w₂ hi hj hid)
      | recv r m =>
        simp only [ImplAction.execEvents_cons_recv] at hnd
        cases i using Fin.cases with
        | zero => cases hi
        | succ i' =>
          cases j using Fin.cases with
          | zero => cases hj
          | succ j' => exact congrArg Fin.succ (ih hnd i' j' e₁ e₂ w₁ w₂ hi hj hid)
      | internal r =>
        simp only [ImplAction.execEvents_cons_internal] at hnd
        cases i using Fin.cases with
        | zero => cases hi
        | succ i' =>
          cases j using Fin.cases with
          | zero => cases hj
          | succ j' => exact congrArg Fin.succ (ih hnd i' j' e₁ e₂ w₁ w₂ hi hj hid)
  have hno_init : ∀ (ts : List (Event Id Rep Op Obj Val)) (q₀ q₁ : P.State),
      P.lts.MTr q₀ ts q₁ → ∀ e ∈ ts, e ≠ Event.init := by
    intro ts q₀ q₁ hmtrP
    induction hmtrP with
    | refl => intro _ h; exact (List.not_mem_nil h).elim
    | stepL htr _ ih =>
      intro e he
      rcases List.mem_cons.mp he with rfl | htail
      · obtain ⟨i, r, op, w, rfl, _⟩ := P.only_invoke _ _ _ htr
        intro h; cases h
      · exact ih e htail
  refine ⟨?_, hmap_inj t hnodup, I.wr_causal t hI⟩
  · intro i e wrMap hi
    exact hno_init _ _ _ hP.choose_spec e (ImplAction.mem_execEvents_iff.mpr ⟨i, wrMap, hi⟩)

/-- **Definition 5.1 (Availability)**: A storage implementation `I` is *available* w.r.t. `O` iff
for every well-formed finite program `P` over `O`, every state `(s, q)` reachable in `I ∥ P`, and
every replica `r` with an enabled operation in `P` at `q`, there exists a finite receive-free
transition sequence from `(s, q)` in `I ∥ P` that executes an operation on replica `r`. -/
def IsAvailable (O : OpSpec Id Rep Op Obj Val) (I : StorageImpl Id Rep Op Obj Val) : Prop :=
  ∀ (P : Program O) (s : I.State) (q : P.State),
    (asymmetricParallel I.lts P.lts).CanReach (I.init, P.init) (s, q) →
    ∀ (r : Rep), (∃ i op w q', P.lts.Tr q (Event.invoke i r op w) q') →
    ∃ (μs : List (ImplAction Id Rep Op Obj Val I.Msg)) (s' : I.State) (q' : P.State)
      (e : Event Id Rep Op Obj Val),
      (asymmetricParallel I.lts P.lts).MTr (s, q) μs (s', q') ∧
      (∀ a ∈ μs, ¬ a.isRecv) ∧
      ImplAction.execEvents μs = [e] ∧
      e.rep? = some r

/-- Characterization of `IsAvailable`. -/
theorem isAvailable_iff {O : OpSpec Id Rep Op Obj Val} {I : StorageImpl Id Rep Op Obj Val} :
    IsAvailable O I ↔
      ∀ (P : Program O) (s : I.State) (q : P.State),
        (asymmetricParallel I.lts P.lts).CanReach (I.init, P.init) (s, q) →
        ∀ (r : Rep), (∃ i op w q', P.lts.Tr q (Event.invoke i r op w) q') →
        ∃ (μs : List (ImplAction Id Rep Op Obj Val I.Msg)) (s' : I.State) (q' : P.State)
          (e : Event Id Rep Op Obj Val),
          (asymmetricParallel I.lts P.lts).MTr (s, q) μs (s', q') ∧
          (∀ a ∈ μs, ¬ a.isRecv) ∧
          ImplAction.execEvents μs = [e] ∧
          e.rep? = some r := by rfl

/-- Validity of a storage implementation `I` w.r.t. `(CMod, OpSpec)` (Section 5): every finite
trace `t` of `I ∥ P` (for every well-formed finite program `P` over `O`) admits an induced abstract
execution `ξ` valid w.r.t. `(CMod, OpSpec)`. -/
def IsValidImpl (C : ConsistencyModel) (O : OpSpec Id Rep Op Obj Val)
    (I : StorageImpl Id Rep Op Obj Val) : Prop :=
  ∀ (P : Program O) (t : List (ImplAction Id Rep Op Obj Val I.Msg))
    (ht : t ∈ (asymmetricParallel I.lts P.lts).traces (I.init, P.init)),
    ∃ ξ : AbstractExecution Id Rep Op Obj Val,
      IsInducedExec t (traceWellFormed_of_parallel I P ht) ξ ∧ OpSpec.IsValidExec C O ξ

/-- Characterization of `IsValidImpl`. -/
theorem isValidImpl_iff {C : ConsistencyModel} {O : OpSpec Id Rep Op Obj Val}
    {I : StorageImpl Id Rep Op Obj Val} :
    IsValidImpl C O I ↔
      ∀ (P : Program O) (t : List (ImplAction Id Rep Op Obj Val I.Msg))
        (ht : t ∈ (asymmetricParallel I.lts P.lts).traces (I.init, P.init)),
        ∃ ξ : AbstractExecution Id Rep Op Obj Val,
          IsInducedExec t (traceWellFormed_of_parallel I P ht) ξ ∧ OpSpec.IsValidExec C O ξ := by
  rfl

/-- A storage implementation is an available `(CMod, OpSpec)`-implementation when it is both
valid w.r.t. `(CMod, OpSpec)` and available w.r.t. `O`. -/
def IsAvailableImpl (C : ConsistencyModel) (O : OpSpec Id Rep Op Obj Val)
    (I : StorageImpl Id Rep Op Obj Val) : Prop :=
  IsValidImpl C O I ∧ IsAvailable O I

/-- Characterization of `IsAvailableImpl`. -/
theorem isAvailableImpl_iff {C : ConsistencyModel} {O : OpSpec Id Rep Op Obj Val}
    {I : StorageImpl Id Rep Op Obj Val} :
    IsAvailableImpl C O I ↔ IsValidImpl C O I ∧ IsAvailable O I := by rfl

/-- **Step 1 of Lemma 8.2 (`lemma:program-a-la-decker:trace-without-receive`)**:
If `I` is available w.r.t. `O`, then for every well-formed finite program `P` over `O`, there
exists a finite receive-free trace `t` of `I ∥ P` reaching a terminal state of `P`. -/
theorem exists_terminal_no_recv_trace {O : OpSpec Id Rep Op Obj Val}
    {I : StorageImpl Id Rep Op Obj Val} (hAv : IsAvailable O I) (P : Program O) :
    ∃ (t : List (ImplAction Id Rep Op Obj Val I.Msg)) (s : I.State) (q : P.State),
      (asymmetricParallel I.lts P.lts).MTr (I.init, P.init) t (s, q) ∧
      P.lts.IsTerminal q ∧
      (∀ a ∈ t, ¬ a.isRecv) := by
  obtain ⟨B, hB⟩ := P.isFinite
  suffices hstep : ∀ (k : ℕ) (t : List (ImplAction Id Rep Op Obj Val I.Msg))
      (s : I.State) (q : P.State),
      (asymmetricParallel I.lts P.lts).MTr (I.init, P.init) t (s, q) →
      (∀ a ∈ t, ¬ a.isRecv) →
      B - (ImplAction.execEvents t).length ≤ k →
      ∃ (t' : List (ImplAction Id Rep Op Obj Val I.Msg)) (s' : I.State) (q' : P.State),
        (asymmetricParallel I.lts P.lts).MTr (I.init, P.init) t' (s', q') ∧
        P.lts.IsTerminal q' ∧
        (∀ a ∈ t', ¬ a.isRecv) by
    exact hstep B [] I.init P.init .refl (fun _ h ↦ (List.not_mem_nil h).elim) (by simp)
  intro k
  induction k with
  | zero =>
    intro t s q hmtr hnr hrem
    by_cases hterm : P.lts.IsTerminal q
    · exact ⟨t, s, q, hmtr, hterm, hnr⟩
    · exfalso
      have ⟨e, q₁, htr⟩ : ∃ e q₁, P.lts.Tr q e q₁ := by
        by_contra hall
        push Not at hall
        exact hterm hall
      obtain ⟨i, r, op, w, rfl, _⟩ := P.only_invoke q e q₁ htr
      obtain ⟨μs, s', q', e', hmtr', hnr', hexec, _⟩ :=
        hAv P s q ⟨t, hmtr⟩ r ⟨i, op, w, q₁, htr⟩
      have hcomb : (asymmetricParallel I.lts P.lts).MTr (I.init, P.init) (t ++ μs) (s', q') :=
        hmtr.comp _ hmtr'
      have hP_tr : ImplAction.execEvents (t ++ μs) ∈ P.lts.traces P.init :=
        ⟨q', asymmetricParallel_proj_program hcomb⟩
      have hle_B := hB _ hP_tr
      rw [ImplAction.execEvents_append, hexec, List.length_append, List.length_singleton] at hle_B
      omega
  | succ k ih =>
    intro t s q hmtr hnr hrem
    by_cases hterm : P.lts.IsTerminal q
    · exact ⟨t, s, q, hmtr, hterm, hnr⟩
    · have ⟨e, q₁, htr⟩ : ∃ e q₁, P.lts.Tr q e q₁ := by
        by_contra hall
        push Not at hall
        exact hterm hall
      obtain ⟨i, r, op, w, rfl, _⟩ := P.only_invoke q e q₁ htr
      obtain ⟨μs, s', q', e', hmtr', hnr', hexec, _⟩ :=
        hAv P s q ⟨t, hmtr⟩ r ⟨i, op, w, q₁, htr⟩
      have hcomb : (asymmetricParallel I.lts P.lts).MTr (I.init, P.init) (t ++ μs) (s', q') :=
        hmtr.comp _ hmtr'
      have hnr_comb : ∀ a ∈ t ++ μs, ¬ a.isRecv := by
        intro a ha
        rcases List.mem_append.mp ha with h1 | h2
        · exact hnr a h1
        · exact hnr' a h2
      have hlen : (ImplAction.execEvents (t ++ μs)).length = (ImplAction.execEvents t).length + 1 :=
        by rw [ImplAction.execEvents_append, hexec, List.length_append, List.length_singleton]
      exact ih (t ++ μs) s' q' hcomb hnr_comb (by omega)

/-- Monotonicity of implementation validity under consistency model weakening (via Lemma 7.11). -/
theorem IsValidImpl.of_weaker {C₁ C₂ : ConsistencyModel} {O : OpSpec Id Rep Op Obj Val}
    {I : StorageImpl Id Rep Op Obj Val}
    (hRVC : ConsistencyModel.IncludesRVC.{u₁, u₂, u₃, u₄, u₅} C₁)
    (hWeaker : ConsistencyModel.WeakerThan.{u₁, u₂, u₃, u₄, u₅} C₁ C₂)
    (hValid : IsValidImpl C₂ O I) : IsValidImpl C₁ O I := by
  intro P t ht
  obtain ⟨ξ, hind, hξ⟩ := hValid P t ht
  exact ⟨ξ, hind, hξ.of_weaker hRVC hWeaker⟩

/-- Invariance of implementation validity under `OpSpec.ModelEquiv`. -/
theorem IsValidImpl.of_modelEquiv {C₁ C₂ : ConsistencyModel} {O : OpSpec Id Rep Op Obj Val}
    {I : StorageImpl Id Rep Op Obj Val} (hEq : O.ModelEquiv C₁ C₂) (hValid : IsValidImpl C₁ O I) :
    IsValidImpl C₂ O I := by
  intro P t ht
  obtain ⟨ξ, hind, hξ⟩ := hValid P t ht
  exact ⟨ξ, hind, (hEq.iff ξ).mp hξ⟩

end ProgramsAndImpls

end Papers.arxiv_2510_21304
