module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ion Chirica, Mário Pereira, "Unfolding
   Iterators: Specification and Verification of Higher-Order Iterators, in OCaml",
   arXiv:2506.20310, https://arxiv.org/abs/2506.20310. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.DataStructure.StateTransition.Hoare

/-!
# Generic First-Order Cursors and Unfolded Fold Semantics

This module formalizes the generic first-order cursor abstraction from Section 4 (`sec:spec`,
`main.tex:769-871`) and the pure relational equivalence between higher-order `fold` and unfolded
first-order cursor loops from Section 6 (`sec:translation`, `main.tex:1052-1165`) and Section 8
(`main.tex:1668-1675`) of Chirica & Pereira (`arXiv:2506.20310`).

We model the abstract WhyML cursor type (`main.tex:785-790`) directly over upstream
`Cslib.DataStructure.StateTransitionSpec` and verify cursor loop clients using
`Cslib.DataStructure.StateTransitionSpec.Hoare` and `Cslib.DataStructure.StateTransitionImpl`.

## Main definitions

* `CursorSpec`: pair of `permitted` and `complete` predicates over visited element sequences.
* `CursorState`: runtime cursor state carrying `visited : List α` and the embedded type invariant
  `spec.permitted visited`.
* `CursorOp`, `CursorOp.Result`, `CursorSpec.toStateTransitionSpec`: relational
  `StateTransitionSpec` for `has_next` and `next`.
* `CursorSpec.Progress`, `CursorSpec.IsVariant`, `CursorSpec.ConformingList`: liveness,
  termination measure, and conforming traversal order predicates.
* `cursorFoldClient`: adaptive `StateTransitionSpec.Client` implementing the unfolded `while` loop.
* `CursorFoldRel`: fuel-free big-step relational semantics of the unfolded cursor `while` loop.
* `listCursorImpl`: concrete `StateTransitionImpl` realizing any conforming list `xs`.

## Main results

* `CursorSpec.total_of_progress`: `Progress` implies `StateTransitionSpec.Total`.
* `cursorFold_hoare`: Hoare-triple soundness of the unfolded cursor loop under an invariant and
  termination variant.
* `cursorFoldClient_clientRun_eq_foldl`: every valid `ClientRun` returns `suf.foldl f acc`.
* `cursorFoldRel_hoare`, `cursorFoldRel_exists_of_variant`: partial correctness and termination of
  fuel-free `CursorFoldRel`.
* `cursorFoldRel_iff_conformingList`, `cursorFoldRel_iff_clientRun`: relational equivalence
  between higher-order `List.foldl`, fuel-free cursor execution, and adaptive `ClientRun`.
* `foldl_satisfies_of_cursor_invariant`: any higher-order `fold` over a conforming traversal
  order satisfies every postcondition proved via cursor loop invariants.
-/

public section

namespace Papers.arxiv_2506_20310

open Cslib.DataStructure

universe u v

/-- Abstract first-order cursor specification parameterized by `permitted` and `complete` predicates
over the sequence of visited elements (`main.tex:615-637, 785-790`). -/
@[ext]
structure CursorSpec (α : Type u) where
  /-- Predicate characterizing valid sequences of visited elements. -/
  permitted : List α → Prop
  /-- Predicate characterizing completed sequences of visited elements. -/
  complete : List α → Prop

/-- Runtime cursor state embedding the WhyML type invariant `spec.permitted visited`
(`main.tex:785-790`). -/
@[ext]
structure CursorState {α : Type u} (spec : CursorSpec α) where
  /-- Sequence of elements produced by the cursor so far. -/
  visited : List α
  /-- Embedded cursor type invariant: the visited sequence is always permitted. -/
  permitted_visited : spec.permitted visited

namespace CursorState

/-- Construct the initial cursor state with `visited = []` (`main.tex:817, 1101`). -/
def init {α : Type u} {spec : CursorSpec α} (h : spec.permitted []) : CursorState spec :=
  ⟨[], h⟩

/-- The initial cursor state has an empty visited sequence. -/
@[simp]
theorem visited_init {α : Type u} {spec : CursorSpec α} (h : spec.permitted []) :
    (CursorState.init h).visited = [] := by rfl

end CursorState

/-- Generic cursor operations (`main.tex:776-778`): `hasNext` tests whether iteration has not
yet completed, and `next` produces the next element. -/
inductive CursorOp : Type
  /-- Test whether iteration can continue (`¬ complete visited`). -/
  | hasNext
  /-- Advance the cursor and yield the next element. -/
  | next
  deriving DecidableEq

/-- Observation type returned by each `CursorOp`, universe-polymorphic in `α`. -/
abbrev CursorOp.Result (α : Type u) : CursorOp → Type u
  | .hasNext => ULift.{u} Bool
  | .next => α

namespace CursorSpec

variable {α : Type u} (spec : CursorSpec α)

/-- Relational transition step for a cursor specification. -/
abbrev cursorStep (s : CursorState spec) :
    (o : CursorOp) → CursorState spec → CursorOp.Result α o → Prop
  | .hasNext, s', b => s' = s ∧ (b.down = true ↔ ¬ spec.complete s.visited)
  | .next, s', x => s'.visited = s.visited ++ [x]

/-- Relational `Cslib.DataStructure.StateTransitionSpec` induced by `spec`:
* states are `CursorState spec`, enforcing `spec.permitted visited`;
* `hasNext` is always admissible and returns `true` iff `¬ spec.complete s.visited`;
* `next` requires `¬ spec.complete s.visited` and transitions to any state appending `x` while
  maintaining `spec.permitted`. -/
abbrev toStateTransitionSpec : StateTransitionSpec.{u, 0, u} where
  State := CursorState spec
  Op := CursorOp
  Result := CursorOp.Result α
  valid s
    | .hasNext => True
    | .next => ¬ spec.complete s.visited
  step := spec.cursorStep

/-- `hasNext` is always admissible on any cursor state. -/
theorem toStateTransitionSpec_valid_hasNext (s : CursorState spec) :
    spec.toStateTransitionSpec.valid s .hasNext ↔ True := Iff.rfl

/-- `next` is admissible iff iteration is not yet complete. -/
theorem toStateTransitionSpec_valid_next (s : CursorState spec) :
    spec.toStateTransitionSpec.valid s .next ↔ ¬ spec.complete s.visited := Iff.rfl

/-- `hasNext` leaves the cursor unchanged and reports `¬ spec.complete s.visited`. -/
theorem toStateTransitionSpec_step_hasNext (s s' : CursorState spec) (b : ULift.{u} Bool) :
    spec.toStateTransitionSpec.step s .hasNext s' b ↔
      s' = s ∧ (b.down = true ↔ ¬ spec.complete s.visited) := Iff.rfl

/-- `next` appends the returned element `x` to `visited` while preserving `spec.permitted`. -/
theorem toStateTransitionSpec_step_next (s s' : CursorState spec) (x : α) :
    spec.toStateTransitionSpec.step s .next s' x ↔ s'.visited = s.visited ++ [x] := Iff.rfl

/-- Liveness property of a cursor specification: every permitted incomplete visited sequence
admits at least one permitted next element. -/
def Progress : Prop :=
  ∀ v, spec.permitted v → ¬ spec.complete v → ∃ x, spec.permitted (v ++ [x])

/-- Characterization of `CursorSpec.Progress`. -/
theorem progress_iff :
    spec.Progress ↔
      ∀ v, spec.permitted v → ¬ spec.complete v → ∃ x, spec.permitted (v ++ [x]) := Iff.rfl

/-- A cursor specification satisfying `Progress` induces a `StateTransitionSpec.Total` machine. -/
theorem total_of_progress (hp : spec.Progress) : spec.toStateTransitionSpec.Total where
  step_total s op hv := by
    classical
    cases op with
    | hasNext =>
      refine ⟨s, ULift.up (decide (¬ spec.complete s.visited)), rfl, ?_⟩
      simp only [decide_eq_true_eq]
    | next =>
      obtain ⟨x, hx⟩ := hp s.visited s.permitted_visited hv
      exact ⟨⟨s.visited ++ [x], hx⟩, x, rfl⟩

/-- Termination variant condition (`main.tex:842, 1031, 1140`): `conv` strictly decreases on every
permitted extension of a permitted incomplete sequence. -/
def IsVariant (conv : List α → ℕ) : Prop :=
  ∀ v x, spec.permitted v → ¬ spec.complete v → spec.permitted (v ++ [x]) →
    conv (v ++ [x]) < conv v

/-- Characterization of `CursorSpec.IsVariant`. -/
theorem isVariant_iff (conv : List α → ℕ) :
    spec.IsVariant conv ↔
      ∀ v x, spec.permitted v → ¬ spec.complete v → spec.permitted (v ++ [x]) →
        conv (v ++ [x]) < conv v := Iff.rfl

/-- A traversal sequence `xs` conforms to `spec` when every prefix of `xs` is permitted, no strict
prefix is complete, and the complete sequence `xs` satisfies `spec.complete`. -/
def ConformingList (xs : List α) : Prop :=
  (∀ i ≤ xs.length, spec.permitted (xs.take i)) ∧
  (∀ i < xs.length, ¬ spec.complete (xs.take i)) ∧
  spec.complete xs

/-- Characterization of `CursorSpec.ConformingList`. -/
theorem conformingList_iff (xs : List α) :
    spec.ConformingList xs ↔
      (∀ i ≤ xs.length, spec.permitted (xs.take i)) ∧
      (∀ i < xs.length, ¬ spec.complete (xs.take i)) ∧
      spec.complete xs := Iff.rfl

/-- Any conforming list has `spec.permitted []`. -/
theorem permitted_nil_of_conformingList {xs : List α} (h : spec.ConformingList xs) :
    spec.permitted [] := by
  simpa only [List.take_zero] using h.1 0 (Nat.zero_le _)

/-- Any conforming list itself satisfies `spec.permitted xs`. -/
theorem permitted_of_conformingList {xs : List α} (h : spec.ConformingList xs) :
    spec.permitted xs := by
  simpa only [List.take_length] using h.1 xs.length (le_refl _)

end CursorSpec

/-- Adaptive `StateTransitionSpec.Client` implementing the unfolded `while has_next c do ...`
loop for a pure `fold` with fuel `fuel`, consumer `f`, and accumulator `acc`
(`main.tex:1126-1154`). -/
@[expose] def cursorFoldClient {α : Type u} {β : Type v} (spec : CursorSpec α)
    (f : β → α → β) : ℕ → β → spec.toStateTransitionSpec.Client β
  | 0, acc => .pure acc
  | n + 1, acc =>
    .liftBind .hasNext fun b =>
      if b.down then
        .liftBind .next fun x => cursorFoldClient spec f n (f acc x)
      else
        .pure acc

/-- **Hoare-Triple Soundness of Unfolded Pure `fold`** (`main.tex:1112-1158`):
if `conv` is a valid termination variant (`spec.IsVariant conv`) and the consumer `f` preserves
the loop invariant `inv` on every permitted next element, then running `cursorFoldClient` with
fuel `fuel + 1` from any state satisfying `inv acc s.visited ∧ conv s.visited ≤ fuel` is
demonically admissible and establishes `inv res s'.visited ∧ spec.complete s'.visited`. -/
theorem cursorFold_hoare {α : Type u} {β : Type v} (spec : CursorSpec α)
    (f : β → α → β) (inv : β → List α → Prop) (conv : List α → ℕ)
    (hvar : spec.IsVariant conv)
    (hstep : ∀ a v x, spec.permitted v → ¬ spec.complete v → spec.permitted (v ++ [x]) →
      inv a v → inv (f a x) (v ++ [x])) :
    ∀ (fuel : ℕ) (acc : β),
      spec.toStateTransitionSpec.Hoare
        (fun s => inv acc s.visited ∧ conv s.visited ≤ fuel)
        (cursorFoldClient spec f (fuel + 1) acc)
        (fun res s' => inv res s'.visited ∧ spec.complete s'.visited)
  | 0, acc => by
    intro s ⟨hinv, hconv⟩
    dsimp only [cursorFoldClient]
    refine ⟨(StateTransitionSpec.demonicValid_liftBind_iff s CursorOp.hasNext _).mpr
      ⟨trivial, fun s₁ b hstep₁ => ?_⟩, ?_⟩
    · rcases hstep₁ with ⟨hs₁, hb⟩
      subst s₁
      cases hbval : b.down with
      | false => exact .pure s acc
      | true =>
        have hnc : ¬ spec.complete s.visited := hb.mp hbval
        refine (StateTransitionSpec.demonicValid_liftBind_iff s CursorOp.next _).mpr
          ⟨hnc, fun s₂ x hstep₂ => ?_⟩
        have hlt := hvar s.visited x s.permitted_visited hnc
          (hstep₂ ▸ s₂.permitted_visited)
        omega
    · intro res s' tr hrun
      obtain ⟨_, b, s₁, tr', hstep₁, hrest, _⟩ :=
        (StateTransitionSpec.clientRun_liftBind_iff s CursorOp.hasNext _ res s' tr).mp hrun
      rcases hstep₁ with ⟨hs₁, hb⟩
      subst s₁
      cases hbval : b.down with
      | false =>
        rw [hbval] at hrest
        obtain ⟨rfl, hs', _⟩ :=
          (StateTransitionSpec.clientRun_pure_iff s acc res s' tr').mp hrest
        subst s'
        have hc : spec.complete s.visited := by
          by_contra hnc
          exact Bool.false_ne_true (hbval.symm.trans (hb.mpr hnc))
        exact ⟨hinv, hc⟩
      | true =>
        rw [hbval] at hrest
        obtain ⟨_, x, s₂, _, hstep₂, _, _⟩ :=
          (StateTransitionSpec.clientRun_liftBind_iff s CursorOp.next _ res s' tr').mp hrest
        have hnc : ¬ spec.complete s.visited := hb.mp hbval
        have hlt := hvar s.visited x s.permitted_visited hnc
          (hstep₂ ▸ s₂.permitted_visited)
        omega
  | n + 1, acc => by
    intro s ⟨hinv, hconv⟩
    dsimp only [cursorFoldClient]
    refine ⟨(StateTransitionSpec.demonicValid_liftBind_iff s CursorOp.hasNext _).mpr
      ⟨trivial, fun s₁ b hstep₁ => ?_⟩, ?_⟩
    · rcases hstep₁ with ⟨hs₁, hb⟩
      subst s₁
      cases hbval : b.down with
      | false => exact .pure s acc
      | true =>
        have hnc : ¬ spec.complete s.visited := hb.mp hbval
        refine (StateTransitionSpec.demonicValid_liftBind_iff s CursorOp.next _).mpr
          ⟨hnc, fun s₂ x hstep₂ => ?_⟩
        have hperm₂ : spec.permitted (s.visited ++ [x]) := hstep₂ ▸ s₂.permitted_visited
        have hinv₂ : inv (f acc x) s₂.visited := hstep₂ ▸ hstep acc s.visited x
          s.permitted_visited hnc hperm₂ hinv
        have hlt : conv s₂.visited < conv s.visited :=
          hstep₂ ▸ hvar s.visited x s.permitted_visited hnc hperm₂
        exact (cursorFold_hoare spec f inv conv hvar hstep n (f acc x) s₂
          ⟨hinv₂, Nat.le_of_lt_succ (lt_of_lt_of_le hlt hconv)⟩).1
    · intro res s' tr hrun
      obtain ⟨_, b, s₁, tr', hstep₁, hrest, _⟩ :=
        (StateTransitionSpec.clientRun_liftBind_iff s CursorOp.hasNext _ res s' tr).mp hrun
      rcases hstep₁ with ⟨hs₁, hb⟩
      subst s₁
      cases hbval : b.down with
      | false =>
        rw [hbval] at hrest
        obtain ⟨rfl, hs', _⟩ :=
          (StateTransitionSpec.clientRun_pure_iff s acc res s' tr').mp hrest
        subst s'
        have hc : spec.complete s.visited := by
          by_contra hnc
          exact Bool.false_ne_true (hbval.symm.trans (hb.mpr hnc))
        exact ⟨hinv, hc⟩
      | true =>
        rw [hbval] at hrest
        obtain ⟨_, x, s₂, tr₂, hstep₂, hrest₂, _⟩ :=
          (StateTransitionSpec.clientRun_liftBind_iff s CursorOp.next _ res s' tr').mp hrest
        have hnc : ¬ spec.complete s.visited := hb.mp hbval
        have hperm₂ : spec.permitted (s.visited ++ [x]) := hstep₂ ▸ s₂.permitted_visited
        have hinv₂ : inv (f acc x) s₂.visited := hstep₂ ▸ hstep acc s.visited x
          s.permitted_visited hnc hperm₂ hinv
        have hlt : conv s₂.visited < conv s.visited :=
          hstep₂ ▸ hvar s.visited x s.permitted_visited hnc hperm₂
        exact (cursorFold_hoare spec f inv conv hvar hstep n (f acc x) s₂
          ⟨hinv₂, Nat.le_of_lt_succ (lt_of_lt_of_le hlt hconv)⟩).2 res s' tr₂ hrest₂

/-- Hoare-triple corollary starting from a freshly created cursor (`visited = []`). -/
theorem cursorFold_from_init_hoare {α : Type u} {β : Type v} (spec : CursorSpec α)
    (f : β → α → β) (x₀ : β) (inv : β → List α → Prop) (conv : List α → ℕ)
    (hvar : spec.IsVariant conv) (hinit : inv x₀ [])
    (hstep : ∀ a v x, spec.permitted v → ¬ spec.complete v → spec.permitted (v ++ [x]) →
      inv a v → inv (f a x) (v ++ [x])) :
    spec.toStateTransitionSpec.Hoare
      (fun s => s.visited = [])
      (cursorFoldClient spec f (conv [] + 1) x₀)
      (fun res s' => inv res s'.visited ∧ spec.complete s'.visited) := by
  refine StateTransitionSpec.Hoare.consequence
    (cursorFold_hoare spec f inv conv hvar hstep (conv []) x₀) ?_ (fun _ _ h => h)
  intro s hs
  rw [hs]
  exact ⟨hinit, le_refl _⟩

/-- Every valid `ClientRun` of `cursorFoldClient` appends a list `suf` of elements to `s.visited`,
computes `suf.foldl f acc`, and visits only permitted prefixes (with all strict prefixes
incomplete). -/
theorem cursorFoldClient_clientRun_eq_foldl {α : Type u} {β : Type v} (spec : CursorSpec α)
    (f : β → α → β) :
    ∀ (fuel : ℕ) (s : CursorState spec) (acc : β) (res : β) (s' : CursorState spec)
      (tr : spec.toStateTransitionSpec.Transcript),
      spec.toStateTransitionSpec.ClientRun s (cursorFoldClient spec f fuel acc) res s' tr →
      ∃ suf : List α,
        s'.visited = s.visited ++ suf ∧
        res = suf.foldl f acc ∧
        (∀ i ≤ suf.length, spec.permitted (s.visited ++ suf.take i)) ∧
        (∀ i < suf.length, ¬ spec.complete (s.visited ++ suf.take i))
  | 0, s, acc, res, s', tr, hrun => by
    dsimp only [cursorFoldClient] at hrun
    obtain ⟨rfl, hs', _⟩ := (StateTransitionSpec.clientRun_pure_iff s acc res s' tr).mp hrun
    subst s'
    refine ⟨[], (List.append_nil _).symm, rfl, ?_, ?_⟩
    · intro i hi
      have hi0 : i = 0 := Nat.eq_zero_of_le_zero hi
      subst hi0
      simpa only [List.take_zero, List.append_nil] using s.permitted_visited
    · intro i hi
      exact absurd hi (Nat.not_lt_zero i)
  | n + 1, s, acc, res, s', tr, hrun => by
    dsimp only [cursorFoldClient] at hrun
    obtain ⟨_, b, s₁, tr', hstep₁, hrest, _⟩ :=
      (StateTransitionSpec.clientRun_liftBind_iff s CursorOp.hasNext _ res s' tr).mp hrun
    rcases hstep₁ with ⟨hs₁, _⟩
    subst s₁
    cases hbval : b.down with
    | false =>
      rw [hbval] at hrest
      obtain ⟨rfl, hs', _⟩ := (StateTransitionSpec.clientRun_pure_iff s acc res s' tr').mp hrest
      subst s'
      refine ⟨[], (List.append_nil _).symm, rfl, ?_, ?_⟩
      · intro i hi
        have hi0 : i = 0 := Nat.eq_zero_of_le_zero hi
        subst hi0
        simpa only [List.take_zero, List.append_nil] using s.permitted_visited
      · intro i hi
        exact absurd hi (Nat.not_lt_zero i)
    | true =>
      rw [hbval] at hrest
      obtain ⟨hnc, x, s₂, tr₂, hstep₂, hrest₂, _⟩ :=
        (StateTransitionSpec.clientRun_liftBind_iff s CursorOp.next _ res s' tr').mp hrest
      obtain ⟨suf, hvis, hres, hperm, hincomp⟩ :=
        cursorFoldClient_clientRun_eq_foldl spec f n s₂ (f acc x) res s' tr₂ hrest₂
      refine ⟨x :: suf, ?_, hres, ?_, ?_⟩
      · rw [hvis, hstep₂, List.append_assoc, List.singleton_append]
      · intro i hi
        cases i with
        | zero =>
          simpa only [List.take_zero, List.append_nil] using s.permitted_visited
        | succ k =>
          have hk : k ≤ suf.length := Nat.le_of_succ_le_succ hi
          have hp := hperm k hk
          rw [hstep₂, List.append_assoc, List.singleton_append] at hp
          exact hp
      · intro i hi
        cases i with
        | zero =>
          simpa only [List.take_zero, List.append_nil] using hnc
        | succ k =>
          have hk : k < suf.length := Nat.lt_of_succ_lt_succ hi
          have hi' := hincomp k hk
          rw [hstep₂, List.append_assoc, List.singleton_append] at hi'
          exact hi'

/-- Fuel-free big-step relational semantics of the unfolded cursor loop
`while has_next c do let x = next c; acc := f acc x done` (`main.tex:1133-1149`). -/
inductive CursorFoldRel {α : Type u} {β : Type v} (spec : CursorSpec α)
    (f : β → α → β) : CursorState spec → β → CursorState spec → β → Prop
  /-- Exit the loop once `spec.complete s.visited` holds. -/
  | stop (s : CursorState spec) (acc : β) (hc : spec.complete s.visited) :
      CursorFoldRel spec f s acc s acc
  /-- Execute one iteration: advance `visited` by a permitted element `x`, update `acc`, and
  continue. -/
  | step {s s₁ s₂ : CursorState spec} {acc res : β} {x : α}
      (hnc : ¬ spec.complete s.visited)
      (hvis : s₁.visited = s.visited ++ [x])
      (hrest : CursorFoldRel spec f s₁ (f acc x) s₂ res) :
      CursorFoldRel spec f s acc s₂ res

/-- Partial correctness of fuel-free `CursorFoldRel` under a loop invariant `inv`. -/
theorem cursorFoldRel_hoare {α : Type u} {β : Type v} {spec : CursorSpec α}
    {f : β → α → β} {inv : β → List α → Prop}
    (hstep : ∀ a v x, spec.permitted v → ¬ spec.complete v → spec.permitted (v ++ [x]) →
      inv a v → inv (f a x) (v ++ [x]))
    {s s' : CursorState spec} {acc res : β}
    (hrel : CursorFoldRel spec f s acc s' res) (hinit : inv acc s.visited) :
    inv res s'.visited ∧ spec.complete s'.visited := by
  induction hrel with
  | stop s acc hc => exact ⟨hinit, hc⟩
  | @step s s₁ _ acc _ x hnc hvis _ ih =>
    have hperm₁ : spec.permitted (s.visited ++ [x]) := hvis ▸ s₁.permitted_visited
    exact ih (hvis ▸ hstep acc s.visited x s.permitted_visited hnc hperm₁ hinit)

/-- Termination of fuel-free `CursorFoldRel`: under `Progress` and a termination variant `conv`,
every starting cursor state and accumulator admits a terminating execution. -/
theorem cursorFoldRel_exists_of_variant {α : Type u} {β : Type v} {spec : CursorSpec α}
    (f : β → α → β) {conv : List α → ℕ}
    (hprog : spec.Progress) (hvar : spec.IsVariant conv) :
    ∀ (s : CursorState spec) (acc : β), ∃ s' res, CursorFoldRel spec f s acc s' res := by
  suffices h : ∀ (n : ℕ) (s : CursorState spec) (acc : β),
      conv s.visited ≤ n → ∃ s' res, CursorFoldRel spec f s acc s' res by
    intro s acc
    exact h (conv s.visited) s acc (le_refl _)
  intro n
  induction n with
  | zero =>
    intro s acc hle
    classical
    by_cases hc : spec.complete s.visited
    · exact ⟨s, acc, .stop s acc hc⟩
    · obtain ⟨x, hx⟩ := hprog s.visited s.permitted_visited hc
      have hlt := hvar s.visited x s.permitted_visited hc hx
      omega
  | succ k ih =>
    intro s acc hle
    classical
    by_cases hc : spec.complete s.visited
    · exact ⟨s, acc, .stop s acc hc⟩
    · obtain ⟨x, hx⟩ := hprog s.visited s.permitted_visited hc
      have hlt := hvar s.visited x s.permitted_visited hc hx
      let s₁ : CursorState spec := ⟨s.visited ++ [x], hx⟩
      obtain ⟨s₂, res, hrest⟩ := ih s₁ (f acc x) (Nat.le_of_lt_succ (lt_of_lt_of_le hlt hle))
      exact ⟨s₂, res, .step hc rfl hrest⟩

/-- Helper lemma relating a suffix of a conforming list to a `CursorFoldRel` execution. -/
private theorem cursorFoldRel_of_suffix {α : Type u} {β : Type v} {spec : CursorSpec α}
    (f : β → α → β) (s₀ : CursorState spec) (acc : β) (suf : List α)
    (hperm : ∀ i ≤ suf.length, spec.permitted (s₀.visited ++ suf.take i))
    (hincomp : ∀ i < suf.length, ¬ spec.complete (s₀.visited ++ suf.take i))
    (hcomp : spec.complete (s₀.visited ++ suf)) :
    ∃ s' : CursorState spec,
      s'.visited = s₀.visited ++ suf ∧ CursorFoldRel spec f s₀ acc s' (suf.foldl f acc) := by
  induction suf generalizing s₀ acc with
  | nil =>
    rw [List.append_nil] at hcomp
    exact ⟨s₀, (List.append_nil _).symm, .stop s₀ acc hcomp⟩
  | cons x rest ih =>
    have hnc : ¬ spec.complete s₀.visited := by
      simpa only [List.take_zero, List.append_nil] using hincomp 0 (Nat.zero_lt_succ _)
    have hxperm : spec.permitted (s₀.visited ++ [x]) := by
      simpa only [List.take_succ_cons, List.take_zero] using
        hperm 1 (Nat.succ_le_succ (Nat.zero_le _))
    let s₁ : CursorState spec := ⟨s₀.visited ++ [x], hxperm⟩
    have hperm' : ∀ i ≤ rest.length, spec.permitted (s₁.visited ++ rest.take i) := by
      intro i hi
      have hp := hperm (i + 1) (Nat.succ_le_succ hi)
      simpa only [s₁, List.take_succ_cons, List.append_assoc, List.singleton_append] using hp
    have hincomp' : ∀ i < rest.length, ¬ spec.complete (s₁.visited ++ rest.take i) := by
      intro i hi
      have hni := hincomp (i + 1) (Nat.succ_lt_succ hi)
      simpa only [s₁, List.take_succ_cons, List.append_assoc, List.singleton_append] using hni
    have hcomp' : spec.complete (s₁.visited ++ rest) := by
      simpa only [s₁, List.append_assoc, List.singleton_append] using hcomp
    obtain ⟨s', hvis', hrel'⟩ := ih s₁ (f acc x) hperm' hincomp' hcomp'
    refine ⟨s', ?_, .step hnc rfl hrel'⟩
    simpa only [s₁, List.append_assoc, List.singleton_append] using hvis'

/-- Any `CursorFoldRel` execution yields a suffix `suf` computing `suf.foldl f acc`. -/
private theorem cursorFoldRel_to_suffix {α : Type u} {β : Type v} {spec : CursorSpec α}
    {f : β → α → β} {s s' : CursorState spec} {acc res : β}
    (hrel : CursorFoldRel spec f s acc s' res) :
    ∃ suf : List α,
      s'.visited = s.visited ++ suf ∧
      res = suf.foldl f acc ∧
      (∀ i ≤ suf.length, spec.permitted (s.visited ++ suf.take i)) ∧
      (∀ i < suf.length, ¬ spec.complete (s.visited ++ suf.take i)) ∧
      spec.complete s'.visited := by
  induction hrel with
  | stop s acc hc =>
    refine ⟨[], (List.append_nil _).symm, rfl, ?_, ?_, hc⟩
    · intro i hi
      have hi0 : i = 0 := Nat.eq_zero_of_le_zero hi
      subst hi0
      simpa only [List.take_zero, List.append_nil] using s.permitted_visited
    · intro i hi
      exact absurd hi (Nat.not_lt_zero i)
  | @step s s₁ _ acc _ x hnc hvis _ ih =>
    obtain ⟨suf, hvis₂, hres, hperm, hincomp, hcomp⟩ := ih
    refine ⟨x :: suf, ?_, hres, ?_, ?_, hcomp⟩
    · rw [hvis₂, hvis, List.append_assoc, List.singleton_append]
    · intro i hi
      cases i with
      | zero => simpa only [List.take_zero, List.append_nil] using s.permitted_visited
      | succ k =>
        have hp := hperm k (Nat.le_of_succ_le_succ hi)
        rw [hvis, List.append_assoc, List.singleton_append] at hp
        exact hp
    · intro i hi
      cases i with
      | zero => simpa only [List.take_zero, List.append_nil] using hnc
      | succ k =>
        have hni := hincomp k (Nat.lt_of_succ_lt_succ hi)
        rw [hvis, List.append_assoc, List.singleton_append] at hni
        exact hni

/-- **Relational Equivalence between Higher-Order `List.foldl` and Unfolded Cursor Execution**
(`main.tex:1112-1158, 1668-1675`): starting from an empty visited sequence, a cursor loop
terminates at `(s', res)` iff `s'.visited` is a `ConformingList` and `res = s'.visited.foldl f x₀`.
-/
theorem cursorFoldRel_iff_conformingList {α : Type u} {β : Type v} {spec : CursorSpec α}
    (f : β → α → β) {s₀ s' : CursorState spec} (hinit : s₀.visited = []) (x₀ res : β) :
    CursorFoldRel spec f s₀ x₀ s' res ↔
      spec.ConformingList s'.visited ∧ res = s'.visited.foldl f x₀ := by
  constructor
  · intro hrel
    obtain ⟨suf, hvis, hres, hperm, hincomp, hcomp⟩ := cursorFoldRel_to_suffix hrel
    simp only [hinit, List.nil_append] at hvis hperm hincomp
    subst hvis
    exact ⟨⟨hperm, hincomp, hcomp⟩, hres⟩
  · rintro ⟨⟨hperm, hincomp, hcomp⟩, rfl⟩
    have hperm' : ∀ i ≤ s'.visited.length, spec.permitted (s₀.visited ++ s'.visited.take i) := by
      simpa only [hinit, List.nil_append] using hperm
    have hincomp' : ∀ i < s'.visited.length, ¬ spec.complete (s₀.visited ++ s'.visited.take i) := by
      simpa only [hinit, List.nil_append] using hincomp
    have hcomp' : spec.complete (s₀.visited ++ s'.visited) := by
      simpa only [hinit, List.nil_append] using hcomp
    obtain ⟨s₁, hvis₁, hrel⟩ := cursorFoldRel_of_suffix f s₀ x₀ s'.visited hperm' hincomp' hcomp'
    have hsEq : s₁ = s' := CursorState.ext (by simpa only [hinit, List.nil_append] using hvis₁)
    exact hsEq ▸ hrel

/-- Helper converting a fuel-free `CursorFoldRel` into a `ClientRun` once fuel exceeds `conv`. -/
private theorem clientRun_of_cursorFoldRel {α : Type u} {β : Type v} {spec : CursorSpec α}
    {f : β → α → β} {conv : List α → ℕ} (hvar : spec.IsVariant conv)
    {s s' : CursorState spec} {acc res : β} (hrel : CursorFoldRel spec f s acc s' res) :
    ∀ {fuel : ℕ}, conv s.visited < fuel →
      ∃ tr,
        spec.toStateTransitionSpec.ClientRun s (cursorFoldClient spec f fuel acc) res s' tr := by
  induction hrel with
  | stop s acc hc =>
    intro fuel hfuel
    cases fuel with
    | zero => exact absurd hfuel (Nat.not_lt_zero _)
    | succ n =>
      dsimp only [cursorFoldClient]
      refine ⟨[⟨CursorOp.hasNext, ULift.up false, s⟩], ?_⟩
      refine StateTransitionSpec.ClientRun.liftBind (D := spec.toStateTransitionSpec)
        CursorOp.hasNext _ (ULift.up false) trivial ⟨rfl, ?_⟩ ?_
      · exact ⟨fun h => absurd h Bool.false_ne_true, fun hnc => absurd hc hnc⟩
      · exact StateTransitionSpec.ClientRun.pure (D := spec.toStateTransitionSpec) s acc
  | @step s s₁ _ acc _ x hnc hvis _ ih =>
    intro fuel hfuel
    cases fuel with
    | zero => exact absurd hfuel (Nat.not_lt_zero _)
    | succ n =>
      dsimp only [cursorFoldClient]
      have hlt : conv s₁.visited < conv s.visited :=
        hvis ▸ hvar s.visited x s.permitted_visited hnc (hvis ▸ s₁.permitted_visited)
      have hn : conv s₁.visited < n := lt_of_lt_of_le hlt (Nat.le_of_lt_succ hfuel)
      obtain ⟨tr, htr⟩ := ih hn
      refine ⟨⟨CursorOp.hasNext, ULift.up true, s⟩ :: ⟨CursorOp.next, x, s₁⟩ :: tr, ?_⟩
      refine StateTransitionSpec.ClientRun.liftBind (D := spec.toStateTransitionSpec)
        CursorOp.hasNext _ (ULift.up true) trivial
        ⟨rfl, ⟨fun _ => hnc, fun _ => rfl⟩⟩ ?_
      exact StateTransitionSpec.ClientRun.liftBind (D := spec.toStateTransitionSpec)
        CursorOp.next _ x hnc hvis htr

/-- **Equivalence between Fuel-Free `CursorFoldRel` and Adaptive `StateTransitionSpec.ClientRun`**:
whenever `conv` is a valid variant and `conv s.visited < fuel`, the relational cursor loop agrees
exactly with `ClientRun` of `cursorFoldClient`. -/
theorem cursorFoldRel_iff_clientRun {α : Type u} {β : Type v} {spec : CursorSpec α}
    (f : β → α → β) {conv : List α → ℕ} (hvar : spec.IsVariant conv)
    {s s' : CursorState spec} {acc res : β} {fuel : ℕ} (hfuel : conv s.visited < fuel) :
    CursorFoldRel spec f s acc s' res ↔
      ∃ tr,
        spec.toStateTransitionSpec.ClientRun s (cursorFoldClient spec f fuel acc) res s' tr := by
  constructor
  · intro hrel
    exact clientRun_of_cursorFoldRel hvar hrel hfuel
  · rintro ⟨tr, hrun⟩
    obtain ⟨suf, hvis, hres, hperm, hincomp⟩ :=
      cursorFoldClient_clientRun_eq_foldl spec f fuel s acc res s' tr hrun
    have hcomp : spec.complete s'.visited := by
      cases fuel with
      | zero => exact absurd hfuel (Nat.not_lt_zero _)
      | succ n =>
        have hhoare := cursorFold_hoare spec f (fun _ _ => True) conv hvar
          (fun _ _ _ _ _ _ _ => trivial) n acc s ⟨trivial, Nat.le_of_lt_succ hfuel⟩
        exact (hhoare.2 res s' tr hrun).2
    rw [hvis] at hcomp
    obtain ⟨s₁, hvis₁, hrel⟩ := cursorFoldRel_of_suffix f s acc suf hperm hincomp hcomp
    have hsEq : s₁ = s' := CursorState.ext (hvis₁.trans hvis.symm)
    rw [hres, ← hsEq]
    exact hrel

/-- **Fundamental Unfolding Soundness Theorem**:
for any higher-order `fold` whose traversal order `xs` conforms to `spec`, any invariant `inv`
established on `(x₀, [])` and preserved on every permitted incomplete step holds on
`(xs.foldl f x₀, xs)` together with `spec.complete xs`. -/
theorem foldl_satisfies_of_cursor_invariant {α : Type u} {β : Type v} {spec : CursorSpec α}
    (f : β → α → β) (x₀ : β) (inv : β → List α → Prop)
    (hinit : inv x₀ [])
    (hstep : ∀ a v x, spec.permitted v → ¬ spec.complete v → spec.permitted (v ++ [x]) →
      inv a v → inv (f a x) (v ++ [x]))
    {xs : List α} (hxs : spec.ConformingList xs) :
    inv (xs.foldl f x₀) xs ∧ spec.complete xs := by
  let s₀ : CursorState spec := CursorState.init (spec.permitted_nil_of_conformingList hxs)
  let s' : CursorState spec := ⟨xs, spec.permitted_of_conformingList hxs⟩
  have hrel : CursorFoldRel spec f s₀ x₀ s' (xs.foldl f x₀) :=
    (cursorFoldRel_iff_conformingList f rfl x₀ (xs.foldl f x₀)).mpr ⟨hxs, rfl⟩
  exact cursorFoldRel_hoare hstep hrel hinit

/-- Concrete execution semantics of a list-backed cursor whose backend state is
`(visited, remaining)`. -/
def listCursorExec {α : Type u} (spec : CursorSpec α) :
    Execution spec.toStateTransitionSpec (List α × List α) PUnit.{u + 1}
  | (v, r), .hasNext, b, c', _ => c' = (v, r) ∧ b = ULift.up (!r.isEmpty)
  | (v, x :: r), .next, y, c', _ => y = x ∧ c' = (v ++ [x], r)
  | (_, []), .next, _, _, _ => False

/-- Any `ConformingList xs` yields a concrete `StateTransitionImpl` of
`spec.toStateTransitionSpec`, enabling `StateTransitionSpec.Hoare.realize` transport of all
verified cursor clients to concrete executions. -/
def listCursorImpl {α : Type u} (spec : CursorSpec α) {xs : List α}
    (hxs : spec.ConformingList xs) :
    StateTransitionImpl spec.toStateTransitionSpec (listCursorExec spec) where
  rep s c := s.visited = c.1 ∧ c.1 ++ c.2 = xs
  total := by
    intro s ⟨v, r⟩ op ⟨hv, hcat⟩ hvalid
    cases op with
    | hasNext =>
      exact ⟨ULift.up (!r.isEmpty), (v, r), PUnit.unit, rfl, rfl⟩
    | next =>
      cases r with
      | nil =>
        rw [List.append_nil] at hcat
        have hcomp : spec.complete s.visited := by
          rw [hv, hcat]
          exact hxs.2.2
        exact absurd hcomp hvalid
      | cons x rest =>
        exact ⟨x, (v ++ [x], rest), PUnit.unit, rfl, rfl⟩
  correct := by
    intro s ⟨v, r⟩ op a ⟨v', r'⟩ _ ⟨hv, hcat⟩ hvalid hexec
    dsimp only at hv hcat
    cases op with
    | hasNext =>
      rcases hexec with ⟨hc, rfl⟩
      rcases Prod.mk.inj hc with ⟨hv', hr'⟩
      subst v'
      subst r'
      refine ⟨s, ⟨rfl, ?_⟩, hv, hcat⟩
      cases r with
      | nil =>
        rw [List.append_nil] at hcat
        have hcomp : spec.complete s.visited := by
          rw [hv, hcat]
          exact hxs.2.2
        exact ⟨fun h => absurd h Bool.false_ne_true, fun hnc => absurd hcomp hnc⟩
      | cons x rest =>
        have hlen : v.length < xs.length := by
          rw [← hcat, List.length_append, List.length_cons]
          omega
        have htake : xs.take v.length = v := by
          rw [← hcat, List.take_left]
        have hnc : ¬ spec.complete s.visited := by
          rw [hv, ← htake]
          exact hxs.2.1 v.length hlen
        exact ⟨fun _ => hnc, fun _ => rfl⟩
    | next =>
      cases r with
      | nil => exact False.elim hexec
      | cons x rest =>
        change a = x ∧ (v', r') = (v ++ [x], rest) at hexec
        rcases hexec with ⟨ha, hc⟩
        rcases Prod.mk.inj hc with ⟨hv', hr'⟩
        subst v'
        subst r'
        have hcat' : (v ++ [x]) ++ rest = xs := by
          simpa only [List.append_assoc, List.singleton_append] using hcat
        have hlen : (v ++ [x]).length ≤ xs.length := by
          calc (v ++ [x]).length
              ≤ (v ++ [x]).length + rest.length := Nat.le_add_right _ _
            _ = ((v ++ [x]) ++ rest).length := List.length_append.symm
            _ = xs.length := congrArg List.length hcat'
        have htake : xs.take (v ++ [x]).length = v ++ [x] := by
          rw [← hcat', List.take_left]
        have hperm : spec.permitted (v ++ [x]) := by
          rw [← htake]
          exact hxs.1 (v ++ [x]).length hlen
        refine ⟨⟨v ++ [x], hperm⟩, ?_, rfl, hcat'⟩
        have ha' : (a : α) = x := ha
        exact ha'.symm ▸ congrArg (· ++ [x]) hv.symm

/-- Representation invariant of `listCursorImpl`. -/
theorem listCursorImpl_rep {α : Type u} (spec : CursorSpec α) {xs : List α}
    (hxs : spec.ConformingList xs) (s : CursorState spec) (c : List α × List α) :
    (listCursorImpl spec hxs).rep s c ↔ s.visited = c.1 ∧ c.1 ++ c.2 = xs := by rfl

end Papers.arxiv_2506_20310

end
