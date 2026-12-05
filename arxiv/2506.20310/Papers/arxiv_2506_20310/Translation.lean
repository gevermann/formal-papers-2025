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

public import Papers.arxiv_2506_20310.Cursor

/-!
# Higher-Order Iterator Translation, Effect Isolation, Degeneracy, and Nesting

This module formalizes Sections 5 and 6 (`sec:hoi-spec`, `sec:translation`, `main.tex:872-1199`)
and the stateful mutability framework of Section 7 (`main.tex:1200-1265`) of Chirica & Pereira
(`arXiv:2506.20310`).

## Main definitions

* `liftRightClient`: embeds an effectful client `E.Client β` into the right component of
  `StateTransitionSpec.product D E`.
* `statefulCursorFoldClient`: unfolded first-order cursor loop whose consumer function performs
  side effects in an external `StateTransitionSpec` `E` (`main.tex:989-996, 1112-1158`).
* `exceptCursorFoldClient`: exception-aware unfolded cursor loop returning `Except ε β`
  (`main.tex:992-993`).
* `cursorIterClient`, `cursorMapClient`, `cursorFilterClient`, `statefulCursorMapClient`,
  `statefulCursorFilterClient`: `iter`, `map`, and `filter` expressed directly as degenerate
  instances of `fold` (`main.tex:938-941, 1063-1071`).
* `FoldDecl`, `FoldCall`: formal models of Gospel interface declarations (`main.tex:1073-1110`)
  and client calls (`main.tex:1112-1158`) together with their cursor translations.
* `nestedCursorFoldClient`, `IterContext`: two-level and arbitrary-depth nested iteration with
  outer invariant-argument propagation (`main.tex:1166-1199`).
* `RefOp`, `refSpec`, `CounterOp`, `counterSpec`: canonical mutable reference and counter
  `StateTransitionSpec`s for stateful case studies.

## Main results

* `hoare_liftRight`: frame / effect-isolation rule for right-embedded consumer effects.
* `statefulCursorFold_hoare`, `statefulCursorFold_from_init_hoare`: Hoare soundness of stateful
  unfolded iteration, isolating consumer side effects (Aspect 1) and verifying step-by-step
  invariant preservation (Aspect 3).
* `exceptCursorFold_hoare`, `exceptCursorFold_no_raise`: exception soundness and non-raising
  guarantee (Aspect 2: only consumer exceptions may be raised).
* `cursorIter_hoare`, `cursorMap_hoare`, `cursorFilter_hoare`, `cursorMap_eq_map`,
  `cursorFilter_eq_filter`: soundness and exact equivalence of degenerate `iter`/`map`/`filter`.
* `foldCall_translate_sound`: end-to-end soundness of translating `FoldCall` to cursor loops.
* `nestedCursorFold_hoare`, `nestedContext_hoare`: soundness of nested invariant propagation.
-/

public section

namespace Papers.arxiv_2506_20310

open Cslib.DataStructure

universe u v w y

/-! ### Framing and Stateful Unfolded Cursor Iteration -/

/-- Lift an adaptive client of `E` into the right component of `StateTransitionSpec.product D E`,
leaving the left component (`D.State`) strictly untouched. -/
@[expose] def liftRightClient {D E : StateTransitionSpec.{u, v, w}} {β : Type y} :
    E.Client β → (product D E).Client β
  | .pure a => .pure a
  | .liftBind o k => .liftBind (.inr o) fun r => liftRightClient (k r)

/-- Every `ClientRun` of `liftRightClient p` leaves the left component `s.1` unchanged and
projects to a valid `ClientRun` of `p` on `E`. -/
theorem clientRun_liftRight_proj {D E : StateTransitionSpec.{u, v, w}} {β : Type y}
    (p : E.Client β) (s s' : D.State × E.State) (res : β)
    (tr : (product D E).Transcript)
    (hrun : (product D E).ClientRun s (liftRightClient p) res s' tr) :
    s'.1 = s.1 ∧ ∃ trE, E.ClientRun s.2 p res s'.2 trE := by
  induction p generalizing s tr with
  | pure a =>
    dsimp only [liftRightClient] at hrun
    obtain ⟨hres, hs', _⟩ := (StateTransitionSpec.clientRun_pure_iff s a res s' tr).mp hrun
    subst hres
    subst s'
    exact ⟨rfl, [], .pure s.2 res⟩
  | liftBind o k ih =>
    dsimp only [liftRightClient] at hrun
    obtain ⟨hv, r, s₁, tr', hstep, hrest, _⟩ :=
      (StateTransitionSpec.clientRun_liftBind_iff s (Sum.inr o) _ res s' tr).mp hrun
    rcases hstep with ⟨hs1, hstepE⟩
    obtain ⟨hs'1, trE, hrunE⟩ := ih r s₁ tr' hrest
    exact ⟨hs'1.trans hs1, ⟨o, r, s₁.2⟩ :: trE, .liftBind o k r hv hstepE hrunE⟩

/-- Lifting preserves demonic admissibility on the right component of `product D E`. -/
private theorem demonicValid_liftRight {D E : StateTransitionSpec.{u, v, w}} {β : Type y}
    (p : E.Client β) (s : D.State × E.State) (hvE : E.DemonicValid s.2 p) :
    (product D E).DemonicValid s (liftRightClient p) := by
  induction p generalizing s with
  | pure a => exact StateTransitionSpec.DemonicValid.pure (D := product D E) s a
  | liftBind o k ih =>
    dsimp only [liftRightClient]
    obtain ⟨hvo, hvk⟩ := (StateTransitionSpec.demonicValid_liftBind_iff s.2 o k).mp hvE
    refine (StateTransitionSpec.demonicValid_liftBind_iff (D := product D E) s (Sum.inr o) _).mpr
      ⟨hvo, fun s₁ r hstep => ?_⟩
    exact ih r s₁ (hvk s₁.2 r hstep.2)

/-- **Frame / Effect-Isolation Rule (`main.tex:990-991`)**:
lifting an `E.Hoare` specification into `product D E` preserves any predicate `P` on the left
component (`D.State`) identically (`s'.1 = s.1`). -/
theorem hoare_liftRight {D E : StateTransitionSpec.{u, v, w}} {β : Type y}
    {P : D.State → Prop} {pre : E.State → Prop} {post : β → E.State → Prop}
    {p : E.Client β} (hp : E.Hoare pre p post) :
    (product D E).Hoare
      (fun s => P s.1 ∧ pre s.2)
      (liftRightClient p)
      (fun res s' => P s'.1 ∧ post res s'.2) := by
  intro s ⟨hP, hpre⟩
  obtain ⟨hvE, hpostE⟩ := hp s.2 hpre
  refine ⟨demonicValid_liftRight p s hvE, ?_⟩
  intro res s' tr hrun
  obtain ⟨hs'1, trE, hrunE⟩ := clientRun_liftRight_proj p s s' res tr hrun
  exact ⟨hs'1.symm ▸ hP, hpostE res s'.2 trE hrunE⟩

/-- Unfolded first-order cursor loop whose consumer `f : β → α → E.Client β` may perform side
effects in an external `StateTransitionSpec` `E` (`main.tex:989-996, 1112-1158, 1200-1247`). -/
@[expose] def statefulCursorFoldClient {α : Type u} {β : Type y}
    (spec : CursorSpec α) (E : StateTransitionSpec.{u, 0, u})
    (f : β → α → E.Client β) : ℕ → β → (product spec.toStateTransitionSpec E).Client β
  | 0, acc => .pure acc
  | n + 1, acc =>
    .liftBind (.inl CursorOp.hasNext) fun b =>
      if b.down then
        .liftBind (.inl CursorOp.next) fun x =>
          (liftRightClient (f acc x)).bind fun acc' =>
            statefulCursorFoldClient spec E f n acc'
      else
        .pure acc

/-- **Hoare-Triple Soundness of Stateful Unfolded Iteration** (`main.tex:989-996, 1200-1247`):
combines termination via `conv`, side-effect isolation on `product spec.toStateTransitionSpec E`
(Aspect 1), and step-by-step invariant preservation by the consumer `f` (Aspect 3). -/
theorem statefulCursorFold_hoare {α : Type u} {β : Type y}
    (spec : CursorSpec α) (E : StateTransitionSpec.{u, 0, u})
    (f : β → α → E.Client β) (inv : β → List α → E.State → Prop) (conv : List α → ℕ)
    (hvar : spec.IsVariant conv)
    (hstep : ∀ a v x, spec.permitted v → ¬ spec.complete v → spec.permitted (v ++ [x]) →
      E.Hoare (fun e => inv a v e) (f a x) (fun a' e' => inv a' (v ++ [x]) e')) :
    ∀ (fuel : ℕ) (acc : β),
      (product spec.toStateTransitionSpec E).Hoare
        (fun s => inv acc s.1.visited s.2 ∧ conv s.1.visited ≤ fuel)
        (statefulCursorFoldClient spec E f (fuel + 1) acc)
        (fun res s' => inv res s'.1.visited s'.2 ∧ spec.complete s'.1.visited)
  | 0, acc => by
    intro s ⟨hinv, hconv⟩
    have hvar' := (spec.isVariant_iff conv).mp hvar
    dsimp only [statefulCursorFoldClient]
    refine ⟨(StateTransitionSpec.demonicValid_liftBind_iff s (Sum.inl CursorOp.hasNext) _).mpr
      ⟨trivial, fun s₁ b hstep₁ => ?_⟩, ?_⟩
    · rcases hstep₁ with ⟨⟨hs₁, hb⟩, he₁⟩
      have hsEq : s₁ = s := Prod.ext hs₁ he₁
      subst s₁
      cases hbval : b.down with
      | false => exact .pure s acc
      | true =>
        have hnc : ¬ spec.complete s.1.visited := hb.mp hbval
        refine (StateTransitionSpec.demonicValid_liftBind_iff s (Sum.inl CursorOp.next) _).mpr
          ⟨hnc, fun s₂ x hstep₂ => ?_⟩
        rcases hstep₂ with ⟨hvis₂, _⟩
        change α at x
        have hlt := hvar' s.1.visited x s.1.permitted_visited hnc
          (hvis₂ ▸ s₂.1.permitted_visited)
        omega
    · intro res s' tr hrun
      obtain ⟨_, b, s₁, tr', hstep₁, hrest, _⟩ :=
        (StateTransitionSpec.clientRun_liftBind_iff s (Sum.inl CursorOp.hasNext) _ res s' tr).mp
          hrun
      rcases hstep₁ with ⟨⟨hs₁, hb⟩, he₁⟩
      have hsEq : s₁ = s := Prod.ext hs₁ he₁
      subst s₁
      cases hbval : b.down with
      | false =>
        simp only [hbval, Bool.false_eq_true, ite_false] at hrest
        obtain ⟨rfl, hs', _⟩ :=
          (StateTransitionSpec.clientRun_pure_iff s acc res s' tr').mp hrest
        subst s'
        have hc : spec.complete s.1.visited := by
          by_contra hnc
          exact Bool.false_ne_true (hbval.symm.trans (hb.mpr hnc))
        exact ⟨hinv, hc⟩
      | true =>
        simp only [hbval, ite_true] at hrest
        obtain ⟨_, x, s₂, _, hstep₂, _, _⟩ :=
          (StateTransitionSpec.clientRun_liftBind_iff s (Sum.inl CursorOp.next) _ res s' tr').mp
            hrest
        rcases hstep₂ with ⟨hvis₂, _⟩
        change α at x
        have hnc : ¬ spec.complete s.1.visited := hb.mp hbval
        have hlt := hvar' s.1.visited x s.1.permitted_visited hnc
          (hvis₂ ▸ s₂.1.permitted_visited)
        omega
  | n + 1, acc => by
    intro s ⟨hinv, hconv⟩
    have hvar' := (spec.isVariant_iff conv).mp hvar
    dsimp only [statefulCursorFoldClient]
    refine ⟨(StateTransitionSpec.demonicValid_liftBind_iff s (Sum.inl CursorOp.hasNext) _).mpr
      ⟨trivial, fun s₁ b hstep₁ => ?_⟩, ?_⟩
    · rcases hstep₁ with ⟨⟨hs₁, hb⟩, he₁⟩
      have hsEq : s₁ = s := Prod.ext hs₁ he₁
      subst s₁
      cases hbval : b.down with
      | false => exact .pure s acc
      | true =>
        have hnc : ¬ spec.complete s.1.visited := hb.mp hbval
        refine (StateTransitionSpec.demonicValid_liftBind_iff s (Sum.inl CursorOp.next) _).mpr
          ⟨hnc, fun s₂ x hstep₂ => ?_⟩
        rcases hstep₂ with ⟨hvis₂, he₂⟩
        change α at x
        have hperm₂ : spec.permitted (s.1.visited ++ [x]) := hvis₂ ▸ s₂.1.permitted_visited
        have hlt : conv s₂.1.visited < conv s.1.visited :=
          hvis₂ ▸ hvar' s.1.visited x s.1.permitted_visited hnc hperm₂
        have hbody : (product spec.toStateTransitionSpec E).Hoare
            (fun u => u.1 = s₂.1 ∧ inv acc s.1.visited u.2)
            (liftRightClient (f acc x))
            (fun acc' u' => u'.1 = s₂.1 ∧ inv acc' (s.1.visited ++ [x]) u'.2) :=
          hoare_liftRight (D := spec.toStateTransitionSpec) (P := fun c => c = s₂.1)
            (hstep acc s.1.visited x s.1.permitted_visited hnc hperm₂)
        have hcont : ∀ acc', (product spec.toStateTransitionSpec E).Hoare
            (fun u' => u'.1 = s₂.1 ∧ inv acc' (s.1.visited ++ [x]) u'.2)
            (statefulCursorFoldClient spec E f (n + 1) acc')
            (fun res s' => inv res s'.1.visited s'.2 ∧ spec.complete s'.1.visited) := by
          intro acc'
          refine StateTransitionSpec.Hoare.consequence
            (statefulCursorFold_hoare spec E f inv conv hvar hstep n acc') ?_ (fun _ _ h => h)
          intro u' ⟨hu1, hinv'⟩
          rw [hu1, hvis₂]
          exact ⟨hinv', Nat.le_of_lt_succ (lt_of_lt_of_le (hvis₂ ▸ hlt) hconv)⟩
        exact (StateTransitionSpec.Hoare.bind hbody hcont s₂ ⟨rfl, he₂.symm ▸ hinv⟩).1
    · intro res s' tr hrun
      obtain ⟨_, b, s₁, tr', hstep₁, hrest, _⟩ :=
        (StateTransitionSpec.clientRun_liftBind_iff s (Sum.inl CursorOp.hasNext) _ res s' tr).mp
          hrun
      rcases hstep₁ with ⟨⟨hs₁, hb⟩, he₁⟩
      have hsEq : s₁ = s := Prod.ext hs₁ he₁
      subst s₁
      cases hbval : b.down with
      | false =>
        simp only [hbval, Bool.false_eq_true, ite_false] at hrest
        obtain ⟨rfl, hs', _⟩ :=
          (StateTransitionSpec.clientRun_pure_iff s acc res s' tr').mp hrest
        subst s'
        have hc : spec.complete s.1.visited := by
          by_contra hnc
          exact Bool.false_ne_true (hbval.symm.trans (hb.mpr hnc))
        exact ⟨hinv, hc⟩
      | true =>
        simp only [hbval, ite_true] at hrest
        obtain ⟨_, x, s₂, tr₂, hstep₂, hrest₂, _⟩ :=
          (StateTransitionSpec.clientRun_liftBind_iff s (Sum.inl CursorOp.next) _ res s' tr').mp
            hrest
        rcases hstep₂ with ⟨hvis₂, he₂⟩
        change α at x
        have hnc : ¬ spec.complete s.1.visited := hb.mp hbval
        have hperm₂ : spec.permitted (s.1.visited ++ [x]) := hvis₂ ▸ s₂.1.permitted_visited
        have hlt : conv s₂.1.visited < conv s.1.visited :=
          hvis₂ ▸ hvar' s.1.visited x s.1.permitted_visited hnc hperm₂
        have hbody : (product spec.toStateTransitionSpec E).Hoare
            (fun u => u.1 = s₂.1 ∧ inv acc s.1.visited u.2)
            (liftRightClient (f acc x))
            (fun acc' u' => u'.1 = s₂.1 ∧ inv acc' (s.1.visited ++ [x]) u'.2) :=
          hoare_liftRight (D := spec.toStateTransitionSpec) (P := fun c => c = s₂.1)
            (hstep acc s.1.visited x s.1.permitted_visited hnc hperm₂)
        have hcont : ∀ acc', (product spec.toStateTransitionSpec E).Hoare
            (fun u' => u'.1 = s₂.1 ∧ inv acc' (s.1.visited ++ [x]) u'.2)
            (statefulCursorFoldClient spec E f (n + 1) acc')
            (fun res s' => inv res s'.1.visited s'.2 ∧ spec.complete s'.1.visited) := by
          intro acc'
          refine StateTransitionSpec.Hoare.consequence
            (statefulCursorFold_hoare spec E f inv conv hvar hstep n acc') ?_ (fun _ _ h => h)
          intro u' ⟨hu1, hinv'⟩
          rw [hu1, hvis₂]
          exact ⟨hinv', Nat.le_of_lt_succ (lt_of_lt_of_le (hvis₂ ▸ hlt) hconv)⟩
        exact (StateTransitionSpec.Hoare.bind hbody hcont s₂ ⟨rfl, he₂.symm ▸ hinv⟩).2
          res s' tr₂ hrest₂

/-- Stateful Hoare corollary starting from a freshly created cursor (`visited = []`). -/
theorem statefulCursorFold_from_init_hoare {α : Type u} {β : Type y}
    (spec : CursorSpec α) (E : StateTransitionSpec.{u, 0, u})
    (f : β → α → E.Client β) (x₀ : β) (preE : E.State → Prop)
    (inv : β → List α → E.State → Prop) (conv : List α → ℕ)
    (hvar : spec.IsVariant conv)
    (hinit : ∀ e, preE e → inv x₀ [] e)
    (hstep : ∀ a v x, spec.permitted v → ¬ spec.complete v → spec.permitted (v ++ [x]) →
      E.Hoare (fun e => inv a v e) (f a x) (fun a' e' => inv a' (v ++ [x]) e')) :
    (product spec.toStateTransitionSpec E).Hoare
      (fun s => s.1.visited = [] ∧ preE s.2)
      (statefulCursorFoldClient spec E f (conv [] + 1) x₀)
      (fun res s' => inv res s'.1.visited s'.2 ∧ spec.complete s'.1.visited) := by
  refine StateTransitionSpec.Hoare.consequence
    (statefulCursorFold_hoare spec E f inv conv hvar hstep (conv []) x₀) ?_ (fun _ _ h => h)
  intro s ⟨hvis, hpre⟩
  rw [hvis]
  exact ⟨hinit s.2 hpre, le_refl _⟩

/-- **Aspect (1) — Pure Consumers Perform Zero Side Effects (`main.tex:990-991`)**:
if the consumer function performs no `E`-operations (`f a x = .pure (g a x)`), then the external
state `e : E.State` is preserved identically (`s'.2 = e₀`). -/
theorem statefulCursorFold_pure_preserves_state {α : Type u} {β : Type y}
    (spec : CursorSpec α) (E : StateTransitionSpec.{u, 0, u})
    (g : β → α → β) (x₀ : β) (e₀ : E.State) (conv : List α → ℕ)
    (hvar : spec.IsVariant conv) :
    (product spec.toStateTransitionSpec E).Hoare
      (fun s => s.1.visited = [] ∧ s.2 = e₀)
      (statefulCursorFoldClient spec E (fun a x => .pure (g a x)) (conv [] + 1) x₀)
      (fun _ s' => s'.2 = e₀ ∧ spec.complete s'.1.visited) := by
  refine statefulCursorFold_from_init_hoare spec E (fun a x => .pure (g a x)) x₀
    (fun e => e = e₀) (fun _ _ e => e = e₀) conv hvar (fun _ h => h) ?_
  intro a v x _ _ _
  exact StateTransitionSpec.Hoare.pure _ (g a x) _ (fun _ h => h)

/-! ### Aspect (2): Exception-Aware Unfolded Iteration (`main.tex:992-993`) -/

/-- Exception-aware unfolded cursor loop: if the consumer returns `.error err`, iteration aborts
immediately propagating `err`; otherwise it continues with the updated accumulator. -/
@[expose] def exceptCursorFoldClient {α : Type u} {β : Type y} {ε : Type y}
    (spec : CursorSpec α) (E : StateTransitionSpec.{u, 0, u})
    (f : β → α → E.Client (Except ε β)) :
    ℕ → β → (product spec.toStateTransitionSpec E).Client (Except ε β)
  | 0, acc => .pure (.ok acc)
  | n + 1, acc =>
    .liftBind (.inl CursorOp.hasNext) fun b =>
      if b.down then
        .liftBind (.inl CursorOp.next) fun x =>
          (liftRightClient (f acc x)).bind fun
            | .ok acc' => exceptCursorFoldClient spec E f n acc'
            | .error err => .pure (.error err)
      else
        .pure (.ok acc)

/-- **Aspect (2) — Exception Soundness (`main.tex:992-993`)**:
every normal termination satisfies `inv ∧ complete`, and every exceptional termination satisfies
the consumer's exceptional postcondition `exnPost`. -/
theorem exceptCursorFold_hoare {α : Type u} {β : Type y} {ε : Type y}
    (spec : CursorSpec α) (E : StateTransitionSpec.{u, 0, u})
    (f : β → α → E.Client (Except ε β))
    (inv : β → List α → E.State → Prop)
    (exnPost : ε → List α → E.State → Prop)
    (conv : List α → ℕ)
    (hvar : spec.IsVariant conv)
    (hstep : ∀ a v x, spec.permitted v → ¬ spec.complete v → spec.permitted (v ++ [x]) →
      E.Hoare (fun e => inv a v e) (f a x) (fun
        | .ok a', e' => inv a' (v ++ [x]) e'
        | .error err, e' => exnPost err (v ++ [x]) e')) :
    ∀ (fuel : ℕ) (acc : β),
      (product spec.toStateTransitionSpec E).Hoare
        (fun s => inv acc s.1.visited s.2 ∧ conv s.1.visited ≤ fuel)
        (exceptCursorFoldClient spec E f (fuel + 1) acc)
        (fun
          | .ok res, s' => inv res s'.1.visited s'.2 ∧ spec.complete s'.1.visited
          | .error err, s' => exnPost err s'.1.visited s'.2)
  | 0, acc => by
    intro s ⟨hinv, hconv⟩
    have hvar' := (spec.isVariant_iff conv).mp hvar
    dsimp only [exceptCursorFoldClient]
    refine ⟨(StateTransitionSpec.demonicValid_liftBind_iff s (Sum.inl CursorOp.hasNext) _).mpr
      ⟨trivial, fun s₁ b hstep₁ => ?_⟩, ?_⟩
    · rcases hstep₁ with ⟨⟨hs₁, hb⟩, he₁⟩
      have hsEq : s₁ = s := Prod.ext hs₁ he₁
      subst s₁
      cases hbval : b.down with
      | false => exact .pure s (Except.ok acc)
      | true =>
        have hnc : ¬ spec.complete s.1.visited := hb.mp hbval
        refine (StateTransitionSpec.demonicValid_liftBind_iff s (Sum.inl CursorOp.next) _).mpr
          ⟨hnc, fun s₂ x hstep₂ => ?_⟩
        rcases hstep₂ with ⟨hvis₂, _⟩
        change α at x
        have hlt := hvar' s.1.visited x s.1.permitted_visited hnc
          (hvis₂ ▸ s₂.1.permitted_visited)
        omega
    · intro res s' tr hrun
      obtain ⟨_, b, s₁, tr', hstep₁, hrest, _⟩ :=
        (StateTransitionSpec.clientRun_liftBind_iff s (Sum.inl CursorOp.hasNext) _ res s' tr).mp
          hrun
      rcases hstep₁ with ⟨⟨hs₁, hb⟩, he₁⟩
      have hsEq : s₁ = s := Prod.ext hs₁ he₁
      subst s₁
      cases hbval : b.down with
      | false =>
        simp only [hbval, Bool.false_eq_true, ite_false] at hrest
        obtain ⟨rfl, hs', _⟩ :=
          (StateTransitionSpec.clientRun_pure_iff s (Except.ok acc) res s' tr').mp hrest
        subst s'
        have hc : spec.complete s.1.visited := by
          by_contra hnc
          exact Bool.false_ne_true (hbval.symm.trans (hb.mpr hnc))
        exact ⟨hinv, hc⟩
      | true =>
        simp only [hbval, ite_true] at hrest
        obtain ⟨_, x, s₂, _, hstep₂, _, _⟩ :=
          (StateTransitionSpec.clientRun_liftBind_iff s (Sum.inl CursorOp.next) _ res s' tr').mp
            hrest
        rcases hstep₂ with ⟨hvis₂, _⟩
        change α at x
        have hnc : ¬ spec.complete s.1.visited := hb.mp hbval
        have hlt := hvar' s.1.visited x s.1.permitted_visited hnc
          (hvis₂ ▸ s₂.1.permitted_visited)
        omega
  | n + 1, acc => by
    intro s ⟨hinv, hconv⟩
    have hvar' := (spec.isVariant_iff conv).mp hvar
    dsimp only [exceptCursorFoldClient]
    refine ⟨(StateTransitionSpec.demonicValid_liftBind_iff s (Sum.inl CursorOp.hasNext) _).mpr
      ⟨trivial, fun s₁ b hstep₁ => ?_⟩, ?_⟩
    · rcases hstep₁ with ⟨⟨hs₁, hb⟩, he₁⟩
      have hsEq : s₁ = s := Prod.ext hs₁ he₁
      subst s₁
      cases hbval : b.down with
      | false => exact .pure s (Except.ok acc)
      | true =>
        have hnc : ¬ spec.complete s.1.visited := hb.mp hbval
        refine (StateTransitionSpec.demonicValid_liftBind_iff s (Sum.inl CursorOp.next) _).mpr
          ⟨hnc, fun s₂ x hstep₂ => ?_⟩
        rcases hstep₂ with ⟨hvis₂, he₂⟩
        change α at x
        have hperm₂ : spec.permitted (s.1.visited ++ [x]) := hvis₂ ▸ s₂.1.permitted_visited
        have hlt : conv s₂.1.visited < conv s.1.visited :=
          hvis₂ ▸ hvar' s.1.visited x s.1.permitted_visited hnc hperm₂
        have hbody : (product spec.toStateTransitionSpec E).Hoare
            (fun u => u.1 = s₂.1 ∧ inv acc s.1.visited u.2)
            (liftRightClient (f acc x))
            (fun (r : Except ε β) u' => u'.1 = s₂.1 ∧ match r, u'.2 with
              | .ok a', e' => inv a' (s.1.visited ++ [x]) e'
              | .error err, e' => exnPost err (s.1.visited ++ [x]) e') :=
          hoare_liftRight (D := spec.toStateTransitionSpec) (P := fun c => c = s₂.1)
            (hstep acc s.1.visited x s.1.permitted_visited hnc hperm₂)
        have hcont : ∀ (r : Except ε β), (product spec.toStateTransitionSpec E).Hoare
            (fun u' => u'.1 = s₂.1 ∧ match r, u'.2 with
              | .ok a', e' => inv a' (s.1.visited ++ [x]) e'
              | .error err, e' => exnPost err (s.1.visited ++ [x]) e')
            (match r with
              | .ok a' => exceptCursorFoldClient spec E f (n + 1) a'
              | .error err => .pure (.error err))
            (fun
              | .ok res, s' => inv res s'.1.visited s'.2 ∧ spec.complete s'.1.visited
              | .error err, s' => exnPost err s'.1.visited s'.2) := by
          intro r
          cases r with
          | ok a' =>
            refine StateTransitionSpec.Hoare.consequence
              (exceptCursorFold_hoare spec E f inv exnPost conv hvar hstep n a')
              ?_ (fun _ _ h => h)
            intro u' ⟨hu1, hinv'⟩
            rw [hu1, hvis₂]
            exact ⟨hinv', Nat.le_of_lt_succ (lt_of_lt_of_le (hvis₂ ▸ hlt) hconv)⟩
          | error err =>
            refine StateTransitionSpec.Hoare.pure _ (Except.error err) _ ?_
            intro u' ⟨hu1, hexn⟩
            dsimp only
            rw [hu1, hvis₂]
            exact hexn
        exact (StateTransitionSpec.Hoare.bind hbody hcont s₂ ⟨rfl, he₂.symm ▸ hinv⟩).1
    · intro res s' tr hrun
      obtain ⟨_, b, s₁, tr', hstep₁, hrest, _⟩ :=
        (StateTransitionSpec.clientRun_liftBind_iff s (Sum.inl CursorOp.hasNext) _ res s' tr).mp
          hrun
      rcases hstep₁ with ⟨⟨hs₁, hb⟩, he₁⟩
      have hsEq : s₁ = s := Prod.ext hs₁ he₁
      subst s₁
      cases hbval : b.down with
      | false =>
        simp only [hbval, Bool.false_eq_true, ite_false] at hrest
        obtain ⟨rfl, hs', _⟩ :=
          (StateTransitionSpec.clientRun_pure_iff s (Except.ok acc) res s' tr').mp hrest
        subst s'
        have hc : spec.complete s.1.visited := by
          by_contra hnc
          exact Bool.false_ne_true (hbval.symm.trans (hb.mpr hnc))
        exact ⟨hinv, hc⟩
      | true =>
        simp only [hbval, ite_true] at hrest
        obtain ⟨_, x, s₂, tr₂, hstep₂, hrest₂, _⟩ :=
          (StateTransitionSpec.clientRun_liftBind_iff s (Sum.inl CursorOp.next) _ res s' tr').mp
            hrest
        rcases hstep₂ with ⟨hvis₂, he₂⟩
        change α at x
        have hnc : ¬ spec.complete s.1.visited := hb.mp hbval
        have hperm₂ : spec.permitted (s.1.visited ++ [x]) := hvis₂ ▸ s₂.1.permitted_visited
        have hlt : conv s₂.1.visited < conv s.1.visited :=
          hvis₂ ▸ hvar' s.1.visited x s.1.permitted_visited hnc hperm₂
        have hbody : (product spec.toStateTransitionSpec E).Hoare
            (fun u => u.1 = s₂.1 ∧ inv acc s.1.visited u.2)
            (liftRightClient (f acc x))
            (fun (r : Except ε β) u' => u'.1 = s₂.1 ∧ match r, u'.2 with
              | .ok a', e' => inv a' (s.1.visited ++ [x]) e'
              | .error err, e' => exnPost err (s.1.visited ++ [x]) e') :=
          hoare_liftRight (D := spec.toStateTransitionSpec) (P := fun c => c = s₂.1)
            (hstep acc s.1.visited x s.1.permitted_visited hnc hperm₂)
        have hcont : ∀ (r : Except ε β), (product spec.toStateTransitionSpec E).Hoare
            (fun u' => u'.1 = s₂.1 ∧ match r, u'.2 with
              | .ok a', e' => inv a' (s.1.visited ++ [x]) e'
              | .error err, e' => exnPost err (s.1.visited ++ [x]) e')
            (match r with
              | .ok a' => exceptCursorFoldClient spec E f (n + 1) a'
              | .error err => .pure (.error err))
            (fun
              | .ok res, s' => inv res s'.1.visited s'.2 ∧ spec.complete s'.1.visited
              | .error err, s' => exnPost err s'.1.visited s'.2) := by
          intro r
          cases r with
          | ok a' =>
            refine StateTransitionSpec.Hoare.consequence
              (exceptCursorFold_hoare spec E f inv exnPost conv hvar hstep n a')
              ?_ (fun _ _ h => h)
            intro u' ⟨hu1, hinv'⟩
            rw [hu1, hvis₂]
            exact ⟨hinv', Nat.le_of_lt_succ (lt_of_lt_of_le (hvis₂ ▸ hlt) hconv)⟩
          | error err =>
            refine StateTransitionSpec.Hoare.pure _ (Except.error err) _ ?_
            intro u' ⟨hu1, hexn⟩
            dsimp only
            rw [hu1, hvis₂]
            exact hexn
        exact (StateTransitionSpec.Hoare.bind hbody hcont s₂ ⟨rfl, he₂.symm ▸ hinv⟩).2
          res s' tr₂ hrest₂

/-- Corollary of Aspect (2): if the consumer never raises an exception, then the unfolded loop
never raises an exception (`res.isOk`). -/
theorem exceptCursorFold_no_raise {α : Type u} {β : Type y} {ε : Type y}
    (spec : CursorSpec α) (E : StateTransitionSpec.{u, 0, u})
    (f : β → α → E.Client (Except ε β))
    (inv : β → List α → E.State → Prop) (conv : List α → ℕ)
    (hvar : spec.IsVariant conv)
    (hstep : ∀ a v x, spec.permitted v → ¬ spec.complete v → spec.permitted (v ++ [x]) →
      E.Hoare (fun e => inv a v e) (f a x) (fun
        | .ok a', e' => inv a' (v ++ [x]) e'
        | .error _, _ => False))
    (fuel : ℕ) (acc : β) :
    (product spec.toStateTransitionSpec E).Hoare
      (fun s => inv acc s.1.visited s.2 ∧ conv s.1.visited ≤ fuel)
      (exceptCursorFoldClient spec E f (fuel + 1) acc)
      (fun res s' => ∃ a, res = .ok a ∧ inv a s'.1.visited s'.2 ∧ spec.complete s'.1.visited) := by
  refine StateTransitionSpec.Hoare.consequence
    (exceptCursorFold_hoare spec E f inv (fun _ _ _ => False) conv hvar hstep fuel acc)
    (fun _ h => h) ?_
  intro res s' h
  cases res with
  | ok a => exact ⟨a, rfl, h.1, h.2⟩
  | error _ => exact False.elim h

/-! ### Degeneracy of `iter`, `map`, and `filter` into `fold` (`main.tex:938-941, 1063-1071`) -/

/-- `iter` expressed as a degenerate stateful `fold` with `PUnit` accumulator
(`main.tex:1065-1066`). -/
@[expose] def cursorIterClient {α : Type u}
    (spec : CursorSpec α) (E : StateTransitionSpec.{u, 0, u})
    (body : α → E.Client PUnit.{u + 1}) (fuel : ℕ) :
    (product spec.toStateTransitionSpec E).Client PUnit.{u + 1} :=
  statefulCursorFoldClient spec E (fun _ x => body x) fuel PUnit.unit

/-- Hoare soundness for `iter`, obtained directly from `statefulCursorFold_from_init_hoare`. -/
theorem cursorIter_hoare {α : Type u}
    (spec : CursorSpec α) (E : StateTransitionSpec.{u, 0, u})
    (body : α → E.Client PUnit.{u + 1}) (preE : E.State → Prop)
    (inv : List α → E.State → Prop) (conv : List α → ℕ)
    (hvar : spec.IsVariant conv)
    (hinit : ∀ e, preE e → inv [] e)
    (hstep : ∀ v x, spec.permitted v → ¬ spec.complete v → spec.permitted (v ++ [x]) →
      E.Hoare (fun e => inv v e) (body x) (fun _ e' => inv (v ++ [x]) e')) :
    (product spec.toStateTransitionSpec E).Hoare
      (fun s => s.1.visited = [] ∧ preE s.2)
      (cursorIterClient spec E body (conv [] + 1))
      (fun _ s' => inv s'.1.visited s'.2 ∧ spec.complete s'.1.visited) :=
  statefulCursorFold_from_init_hoare spec E (fun _ x => body x) PUnit.unit preE
    (fun _ v e => inv v e) conv hvar hinit (fun _ v x hp hnc hp' => hstep v x hp hnc hp')

/-- Pure `map` expressed as a degenerate `fold` accumulating `acc ++ [g x]`
(`main.tex:1067-1069`). -/
@[expose] def cursorMapClient {α : Type u} {β : Type v}
    (spec : CursorSpec α) (g : α → β) (fuel : ℕ) :
    spec.toStateTransitionSpec.Client (List β) :=
  cursorFoldClient spec (fun acc x => acc ++ [g x]) fuel []

/-- Degeneracy identity: folding `fun acc x ↦ acc ++ [g x]` from `[]` equals `List.map g`. -/
theorem foldl_map_eq {α : Type u} {β : Type v} (g : α → β) (xs : List α) :
    xs.foldl (fun acc x => acc ++ [g x]) [] = xs.map g := by
  suffices h : ∀ (acc : List β), xs.foldl (fun a x => a ++ [g x]) acc = acc ++ xs.map g by
    simpa only [List.nil_append] using h []
  induction xs with
  | nil => intro acc; simp only [List.foldl_nil, List.map_nil, List.append_nil]
  | cons x rest ih =>
    intro acc
    simp only [List.foldl_cons, List.map_cons, ih, List.append_assoc, List.singleton_append]

/-- Hoare soundness of `cursorMapClient`: computes `s'.visited.map g` upon completion. -/
theorem cursorMap_hoare {α : Type u} {β : Type v}
    (spec : CursorSpec α) (g : α → β) (conv : List α → ℕ) (hvar : spec.IsVariant conv) :
    spec.toStateTransitionSpec.Hoare
      (fun s => s.visited = [])
      (cursorMapClient spec g (conv [] + 1))
      (fun res s' => res = s'.visited.map g ∧ spec.complete s'.visited) := by
  refine cursorFold_from_init_hoare spec (fun acc x => acc ++ [g x]) []
    (fun a v => a = v.map g) conv hvar rfl ?_
  intro a v x _ _ _ ha
  rw [ha, List.map_append, List.map_cons, List.map_nil]

/-- Pure `filter` expressed as a degenerate `fold` appending `x` when `p x` holds
(`main.tex:1069-1071`). -/
@[expose] def cursorFilterClient {α : Type u}
    (spec : CursorSpec α) (p : α → Bool) (fuel : ℕ) :
    spec.toStateTransitionSpec.Client (List α) :=
  cursorFoldClient spec (fun acc x => if p x then acc ++ [x] else acc) fuel []

/-- Degeneracy identity: folding conditional append from `[]` equals `List.filter p`. -/
theorem foldl_filter_eq {α : Type u} (p : α → Bool) (xs : List α) :
    xs.foldl (fun acc x => if p x then acc ++ [x] else acc) [] = xs.filter p := by
  suffices h : ∀ (acc : List α),
      xs.foldl (fun a x => if p x then a ++ [x] else a) acc = acc ++ xs.filter p by
    simpa only [List.nil_append] using h []
  induction xs with
  | nil => intro acc; simp only [List.foldl_nil, List.filter_nil, List.append_nil]
  | cons x rest ih =>
    intro acc
    simp only [List.foldl_cons, List.filter_cons]
    cases hp : p x with
    | true =>
      simp only [ite_true, ih, List.append_assoc, List.singleton_append]
    | false =>
      simp only [Bool.false_eq_true, ite_false, ih]

/-- Hoare soundness of `cursorFilterClient`: computes `s'.visited.filter p` upon completion. -/
theorem cursorFilter_hoare {α : Type u}
    (spec : CursorSpec α) (p : α → Bool) (conv : List α → ℕ) (hvar : spec.IsVariant conv) :
    spec.toStateTransitionSpec.Hoare
      (fun s => s.visited = [])
      (cursorFilterClient spec p (conv [] + 1))
      (fun res s' => res = s'.visited.filter p ∧ spec.complete s'.visited) := by
  refine cursorFold_from_init_hoare spec (fun acc x => if p x then acc ++ [x] else acc) []
    (fun a v => a = v.filter p) conv hvar rfl ?_
  intro a v x _ _ _ ha
  rw [ha, List.filter_append, List.filter_cons, List.filter_nil]
  cases p x with
  | true => simp only [ite_true]
  | false => simp only [Bool.false_eq_true, ite_false, List.append_nil]

/-- Stateful `map` expressed as a degenerate stateful `fold` (`main.tex:1067-1069, 1503`). -/
@[expose] def statefulCursorMapClient {α : Type u} {β : Type y}
    (spec : CursorSpec α) (E : StateTransitionSpec.{u, 0, u})
    (g : α → E.Client β) (fuel : ℕ) :
    (product spec.toStateTransitionSpec E).Client (List β) :=
  statefulCursorFoldClient spec E
    (fun acc x => (g x).bind fun y => .pure (acc ++ [y])) fuel []

/-- Stateful `filter` expressed as a degenerate stateful `fold` (`main.tex:1069-1071, 1501`). -/
@[expose] def statefulCursorFilterClient {α : Type u}
    (spec : CursorSpec α) (E : StateTransitionSpec.{u, 0, u})
    (p : α → E.Client Bool) (fuel : ℕ) :
    (product spec.toStateTransitionSpec E).Client (List α) :=
  statefulCursorFoldClient spec E
    (fun acc x => (p x).bind fun b => .pure (if b then acc ++ [x] else acc)) fuel []

/-! ### Translation Schemas for Declarations and Calls (`main.tex:1073-1158`) -/

/-- Formal model of a Gospel higher-order `fold` interface declaration (`main.tex:1080-1084`),
parameterized by collection structure `S` and element type `α`. -/
@[ext]
structure FoldDecl (S : Type u) (α : Type v) where
  /-- Predicate `permitted(collection, v)` characterizing valid visited sequences. -/
  permitted : S → List α → Prop
  /-- Predicate `complete(collection, v)` characterizing completed visited sequences. -/
  complete : S → List α → Prop

/-- **Declaration Translation Schema** (§6.1, `main.tex:1096-1105`):
translates a Gospel `FoldDecl` and collection value `col : S` into the generated WhyML cursor
specification `Fold.create col`. -/
def FoldDecl.translate {S : Type u} {α : Type v} (decl : FoldDecl S α) (col : S) :
    CursorSpec α where
  permitted := decl.permitted col
  complete := decl.complete col

/-- The translated cursor's `permitted` predicate is `decl.permitted col`. -/
@[simp]
theorem FoldDecl.translate_permitted {S : Type u} {α : Type v} (decl : FoldDecl S α) (col : S) :
    (decl.translate col).permitted = decl.permitted col := by rfl

/-- The translated cursor's `complete` predicate is `decl.complete col`. -/
@[simp]
theorem FoldDecl.translate_complete {S : Type u} {α : Type v} (decl : FoldDecl S α) (col : S) :
    (decl.translate col).complete = decl.complete col := by rfl

/-- Formal model of a Gospel-annotated higher-order `fold` call (`main.tex:1117-1119`). -/
structure FoldCall (S : Type u) (α : Type v) (β : Type w) where
  /-- Interface declaration for the higher-order `fold`. -/
  decl : FoldDecl S α
  /-- Collection argument `~collection`. -/
  col : S
  /-- Initial accumulator value `x₀`. -/
  initAcc : β
  /-- Consumer function `(fun a e -> ...)`. -/
  consumer : β → α → β
  /-- User-supplied loop invariant `~inv`. -/
  inv : β → List α → Prop
  /-- User-supplied convergence measure `~convergence`. -/
  convergence : S → List α → ℕ

/-- **Call Translation Schema** (§6.2, `main.tex:1126-1154`):
unfolds a `FoldCall` into its first-order cursor `while`-loop client. -/
@[expose] def FoldCall.translate {S : Type u} {α : Type v} {β : Type w}
    (call : FoldCall S α β) :
    (call.decl.translate call.col).toStateTransitionSpec.Client β :=
  cursorFoldClient (call.decl.translate call.col) call.consumer
    (call.convergence call.col [] + 1) call.initAcc

/-- **End-to-End Translation Soundness** (§6.1–6.2, `main.tex:1073-1158`):
if the user-supplied `convergence` decreases along permitted cursor steps, `inv` holds initially,
and `consumer` preserves `inv` at each step, then (1) the unfolded cursor client satisfies the
Hoare triple establishing `inv ∧ complete`, and (2) every conforming higher-order traversal `xs`
satisfies `inv (xs.foldl consumer initAcc) xs ∧ complete xs`. -/
theorem foldCall_translate_sound {S : Type u} {α : Type v} {β : Type w}
    (call : FoldCall S α β)
    (hvar : (call.decl.translate call.col).IsVariant (call.convergence call.col))
    (hinit : call.inv call.initAcc [])
    (hstep : ∀ a v x,
      call.decl.permitted call.col v →
      ¬ call.decl.complete call.col v →
      call.decl.permitted call.col (v ++ [x]) →
      call.inv a v → call.inv (call.consumer a x) (v ++ [x])) :
    (call.decl.translate call.col).toStateTransitionSpec.Hoare
      (fun s => s.visited = [])
      call.translate
      (fun res s' => call.inv res s'.visited ∧ call.decl.complete call.col s'.visited) ∧
    ∀ xs, (call.decl.translate call.col).ConformingList xs →
      call.inv (xs.foldl call.consumer call.initAcc) xs ∧
        call.decl.complete call.col xs := by
  refine ⟨?_, ?_⟩
  · exact cursorFold_from_init_hoare (call.decl.translate call.col) call.consumer call.initAcc
      call.inv (call.convergence call.col) hvar hinit hstep
  · intro xs hxs
    exact foldl_satisfies_of_cursor_invariant call.consumer call.initAcc call.inv hinit hstep hxs

/-! ### Nested Iteration and Invariant Propagation (`main.tex:1166-1199`) -/

/-- **Two-Level Nested Iteration Soundness** (§6.3, `main.tex:1166-1191`):
when an outer `fold` over `outerSpec` runs an inner `fold` over `innerSpec x` on each outer
element `x` (after `next` has already updated the outer visited sequence to `v ++ [x]`, matching
`main.tex:1147-1148`), propagating the outer `(a, v ++ [x])` arguments into the inner invariant
`innerInv` re-establishes `outerInv` upon inner completion and yields `outerInv ∧ outerComplete`
for every nested conforming traversal. -/
theorem nestedCursorFold_sound {α : Type u} {γ : Type v} {β : Type w}
    (outerSpec : CursorSpec α)
    (innerSpec : α → CursorSpec γ)
    (x₀ : β)
    (initInner : β → α → β)
    (innerStep : α → β → γ → β)
    (outerInv : β → List α → Prop)
    (innerInv : α → β → List γ → β → List α → Prop)
    (hinitOuter : outerInv x₀ [])
    (hinitInner : ∀ a v x,
      outerSpec.permitted v → ¬ outerSpec.complete v → outerSpec.permitted (v ++ [x]) →
      outerInv a v → innerInv x (initInner a x) [] a (v ++ [x]))
    (hstepInner : ∀ a v x,
      outerSpec.permitted v → ¬ outerSpec.complete v → outerSpec.permitted (v ++ [x]) →
      outerInv a v →
      ∀ a' v' y,
        (innerSpec x).permitted v' → ¬ (innerSpec x).complete v' →
        (innerSpec x).permitted (v' ++ [y]) →
        innerInv x a' v' a (v ++ [x]) →
        innerInv x (innerStep x a' y) (v' ++ [y]) a (v ++ [x]))
    (hfinishInner : ∀ a v x a' v',
      outerSpec.permitted v → ¬ outerSpec.complete v → outerSpec.permitted (v ++ [x]) →
      outerInv a v → (innerSpec x).permitted v' → (innerSpec x).complete v' →
      innerInv x a' v' a (v ++ [x]) → outerInv a' (v ++ [x]))
    {outerXs : List α} (hOuter : outerSpec.ConformingList outerXs)
    {innerXs : α → List γ} (hInner : ∀ x ∈ outerXs, (innerSpec x).ConformingList (innerXs x)) :
    outerInv
      (outerXs.foldl (fun a x => (innerXs x).foldl (innerStep x) (initInner a x)) x₀)
      outerXs ∧ outerSpec.complete outerXs := by
  obtain ⟨hOuterPerm, hOuterIncomp, hOuterComp⟩ :=
    (outerSpec.conformingList_iff outerXs).mp hOuter
  let invStrong : β → List α → Prop :=
    fun a v => outerInv a v ∧ ∀ z ∈ v, z ∈ outerXs
  have hstrong :
      invStrong
        (outerXs.foldl (fun a x => (innerXs x).foldl (innerStep x) (initInner a x)) x₀)
        outerXs ∧ outerSpec.complete outerXs := by
    suffices hpref : ∀ i ≤ outerXs.length,
        invStrong
          ((outerXs.take i).foldl
            (fun a x => (innerXs x).foldl (innerStep x) (initInner a x)) x₀)
          (outerXs.take i) by
      refine ⟨?_, hOuterComp⟩
      simpa only [List.take_length] using hpref outerXs.length (le_refl _)
    intro i hi
    induction i with
    | zero =>
      simp only [List.take_zero, List.foldl_nil]
      exact ⟨hinitOuter, fun _ h => absurd h (List.not_mem_nil)⟩
    | succ k ih =>
      have hklt : k < outerXs.length := Nat.lt_of_succ_le hi
      have ⟨hinvk, hmemk⟩ := ih (Nat.le_of_lt hklt)
      have htakeSucc : outerXs.take (k + 1) = outerXs.take k ++ [outerXs[k]] :=
        List.take_add_one.trans (by simp [List.getElem?_eq_getElem hklt])
      rw [htakeSucc, List.foldl_append, List.foldl_cons, List.foldl_nil]
      set a := (outerXs.take k).foldl
        (fun a x => (innerXs x).foldl (innerStep x) (initInner a x)) x₀
      set v := outerXs.take k
      set x := outerXs[k]
      have hpv : outerSpec.permitted v := hOuterPerm k (Nat.le_of_lt hklt)
      have hncv : ¬ outerSpec.complete v := hOuterIncomp k hklt
      have hpvx : outerSpec.permitted (v ++ [x]) := htakeSucc ▸ hOuterPerm (k + 1) hi
      have hxMem : x ∈ outerXs := List.getElem_mem hklt
      have hinnerConf : (innerSpec x).ConformingList (innerXs x) := hInner x hxMem
      have ⟨hinnerRes, hinnerComp⟩ :=
        foldl_satisfies_of_cursor_invariant (innerStep x) (initInner a x)
          (fun a' v' => innerInv x a' v' a (v ++ [x]))
          (hinitInner a v x hpv hncv hpvx hinvk)
          (hstepInner a v x hpv hncv hpvx hinvk)
          hinnerConf
      refine ⟨hfinishInner a v x _ (innerXs x) hpv hncv hpvx hinvk
        ((innerSpec x).permitted_of_conformingList hinnerConf) hinnerComp hinnerRes, ?_⟩
      intro z hz
      rcases List.mem_append.mp hz with hz' | hz'
      · exact hmemk z hz'
      · rcases List.mem_singleton.mp hz' with rfl
        exact hxMem
  exact ⟨hstrong.1.1, hstrong.2⟩

/-- Snapshot of one enclosing iteration level's arguments propagated to nested inner invariants
(`main.tex:1192-1198`): an optional accumulator value (present for `fold`/`map`/`filter`,
absent for `iter`) together with the enclosing visited sequence. -/
@[ext]
structure EnclosingFrame (α : Type u) (β : Type v) where
  /-- Enclosing accumulator value, `none` for accumulator-free `iter` (`main.tex:1183-1184`). -/
  acc? : Option β
  /-- Enclosing sequence of visited elements. -/
  visited : List α

/-- **Arbitrary-Depth Nested Invariant Propagation** (§6.3, `main.tex:1192-1198`):
given partial-application arguments `partialArgs` (`∂̄`) and a stack `frames` of enclosing
iteration frames (`⊕_{i=0}^l (!a_i)? (v_i)`), an inner cursor loop whose invariant `I` receives
`partialArgs` and `frames` preserves all outer-level frame context across the entire inner
execution. -/
theorem nestedStack_hoare {P : Type w} {α₀ : Type u} {β₀ : Type v} {γ : Type u} {δ : Type v}
    (innerSpec : CursorSpec γ) (f : δ → γ → δ) (d₀ : δ)
    (partialArgs : P) (frames : List (EnclosingFrame α₀ β₀))
    (inv : P → List (EnclosingFrame α₀ β₀) → δ → List γ → Prop)
    (conv : List γ → ℕ)
    (hvar : innerSpec.IsVariant conv)
    (hinit : inv partialArgs frames d₀ [])
    (hstep : ∀ d v y,
      innerSpec.permitted v → ¬ innerSpec.complete v → innerSpec.permitted (v ++ [y]) →
      inv partialArgs frames d v → inv partialArgs frames (f d y) (v ++ [y])) :
    innerSpec.toStateTransitionSpec.Hoare
      (fun s => s.visited = [])
      (cursorFoldClient innerSpec f (conv [] + 1) d₀)
      (fun res s' => inv partialArgs frames res s'.visited ∧ innerSpec.complete s'.visited) :=
  cursorFold_from_init_hoare innerSpec f d₀ (inv partialArgs frames) conv hvar hinit hstep

/-! ### Canonical Mutable Reference and Counter Specifications -/

/-- Operations on an abstract mutable reference cell storing a value of type `σ`
(`main.tex:691, 1204, 1543-1545`). -/
inductive RefOp (σ : Type) : Type
  /-- Read the current contents (`!r`). -/
  | get
  /-- Write a new value (`r := v`). -/
  | set (val : σ)
  deriving DecidableEq

/-- Result type of a mutable reference operation. -/
abbrev RefOp.Result (σ : Type) : RefOp σ → Type
  | .get => σ
  | .set _ => PUnit

/-- Deterministic `StateTransitionSpec` of a mutable reference cell `σ ref`. -/
abbrev refSpec (σ : Type) : StateTransitionSpec.{0, 0, 0} :=
  StateTransitionSpec.ofFn (State := σ) (Op := RefOp σ) (Result := RefOp.Result σ)
    fun s o => match o with
      | .get => (s, s)
      | .set v => (v, PUnit.unit)

/-- Hoare rule for reading a mutable reference (`!r`). -/
theorem refSpec_hoare_get {σ : Type} (pre : σ → Prop) (post : σ → σ → Prop)
    (h : ∀ s, pre s → post s s) :
    (refSpec σ).Hoare pre (.liftBind RefOp.get .pure) post :=
  StateTransitionSpec.Hoare.call_ofFn (D := refSpec σ) pre RefOp.get post fun s hs =>
    ⟨trivial, h s hs⟩

/-- Hoare rule for writing a mutable reference (`r := v`). -/
theorem refSpec_hoare_set {σ : Type} (v : σ) (pre : σ → Prop) (post : PUnit → σ → Prop)
    (h : ∀ s, pre s → post PUnit.unit v) :
    (refSpec σ).Hoare pre (.liftBind (RefOp.set v) .pure) post :=
  StateTransitionSpec.Hoare.call_ofFn (D := refSpec σ) pre (RefOp.set v) post fun s hs =>
    ⟨trivial, h s hs⟩

/-- Universe-polymorphic counter operations (`!c` and `c := !c + 1`), useful at any element
universe `u` (`main.tex:1501, 1503, 1527`). -/
inductive CounterOp : Type
  /-- Read the current counter value. -/
  | get
  /-- Increment the counter by `1`. -/
  | inc
  deriving DecidableEq

/-- Result type of a universe-polymorphic counter operation. -/
abbrev CounterOp.Result : CounterOp → Type u
  | .get => ULift.{u} ℕ
  | .inc => ULift.{u} PUnit

/-- Deterministic `StateTransitionSpec` of an integer counter at universe `u`. -/
abbrev counterSpec : StateTransitionSpec.{u, 0, u} :=
  StateTransitionSpec.ofFn (State := ULift.{u} ℕ) (Op := CounterOp)
    (Result := CounterOp.Result.{u})
    fun s o => match o with
      | .get => (s, s)
      | .inc => (ULift.up (s.down + 1), ULift.up PUnit.unit)

/-- Hoare rule for incrementing a `counterSpec`. -/
theorem counterSpec_hoare_inc (pre : ULift.{u} ℕ → Prop)
    (post : ULift.{u} PUnit → ULift.{u} ℕ → Prop)
    (h : ∀ s, pre s → post (ULift.up PUnit.unit) (ULift.up (s.down + 1))) :
    counterSpec.{u}.Hoare pre (.liftBind CounterOp.inc .pure) post :=
  StateTransitionSpec.Hoare.call_ofFn (D := counterSpec.{u}) pre CounterOp.inc post fun s hs =>
    ⟨trivial, h s hs⟩

end Papers.arxiv_2506_20310

end
