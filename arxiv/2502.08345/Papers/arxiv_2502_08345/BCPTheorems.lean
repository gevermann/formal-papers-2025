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

public import Papers.arxiv_2502_08345.QueueSpec

import Mathlib.Basic.Finite.Prod
import Mathlib.Basic.Finite.Sum
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Set.Finite.Basic

/-!
# Theorem 5 and Theorem 4 of `BCP_τ` Process Algebra

This module formalizes Theorem 5 (and its converse) and the completeness half of Theorem 4 from
Section 5 of Baeten and Luttik, *The Queue Automaton Revisited* (`arXiv:2502.08345`).

## Main results

- `executable_regular_comm_queue`: Theorem 5 — every executable process `p` is branching
  bisimilar to `τ_𝒞(∂_i(∂_o(q ∥ Q^{io})))` for a regular process `q` communicating with the
  literal Example 6 queue `Q^{io}`.
- `regular_comm_queue_isExecutable`: converse of Theorem 5 (remark following Theorem 5).
- `executable_exists_bcp`, `isExecutable_iff_bcp`: Theorem 4 — exact characterization of
  executable processes by finite `BCP_τ` specifications with standard communication.
- `nonvacuity_wwQueueAutomaton`, `nonvacuity_example6_bool`: unconditional non-degenerate
  non-vacuity witnesses.
-/

public section

namespace Papers.arxiv_2502_08345

universe u v

/-! ## Positive FIFO operational invariant for literal Example 6 `Q^{io}` -/

section QueueExprInvariants

variable {Ext D X : Type u}

/-- Structural invariant describing all reachable expressions of Example 6's queue `Q^{xy}`
holding FIFO contents `q : List D` (left = newest/enqueue end, right = oldest/dequeue end).
Flag `true` restricts to top-level/left-pipe queue expressions (never a bare `1 + y!d.Q^{zy}`
cell), which can always accept `x?d`. -/
private inductive QueueExpr (emb : QueueVar.{u} → X) :
    Bool → QueuePort.{u} → QueuePort.{u} → List D →
      BCPExpr Ext QueuePort.{u} (Option D) X → Prop where
  | empty {x y} (hxy : x ≠ y) (b : Bool) :
      QueueExpr emb b x y [] (.var (emb (QueueVar.ofPorts x y hxy)))
  | head {x y} (hxy : x ≠ y) (d : D) :
      QueueExpr emb false x y [d]
        (.choice .one (.pref (.act (.send y (some d))) (.var (emb (QueueVar.ofPorts x y hxy)))))
  | pipe {x y} (hxy : x ≠ y) (b : Bool) {q₁ q₂ e₁ e₂} :
      QueueExpr emb true x (QueuePort.other x y) q₁ e₁ →
      QueueExpr emb false (QueuePort.other x y) y q₂ e₂ →
      QueueExpr emb b x y (q₁ ++ q₂) (.abstr (.encap (QueuePort.other x y) (.par e₁ e₂)))

private theorem queueEqOf_ofPorts [Finite D] (emb : QueueVar.{u} → X)
    {x y : QueuePort.{u}} (hxy : x ≠ y) :
    queueEqOf (Ext := Ext) (D := D) emb (QueueVar.ofPorts x y hxy) =
      .choice .one
        (.choice (.pref (.act (.send y none)) (.var (emb (QueueVar.ofPorts x y hxy))))
          (BCPExpr.bigSum ((finElems D).map fun d ↦
            .pref (.act (.recv x (some d)))
              (.abstr (.encap (QueuePort.other x y)
                (.par (.var (emb (QueueVar.ofPorts x (QueuePort.other x y)
                  (QueuePort.other_ne_left hxy).symm)))
                  (.choice .one (.pref (.act (.send y (some d)))
                    (.var (emb (QueueVar.ofPorts (QueuePort.other x y) y
                      (QueuePort.other_ne_right hxy)))))))))))) := by
  cases x <;> cases y <;> first | exact absurd rfl hxy | rfl

private theorem QueueExpr.term [Finite D] {emb : QueueVar.{u} → X}
    {Γ : BCPSpec Ext QueuePort.{u} (Option D) X}
    (hΓ : ∀ v, Γ (emb v) = queueEqOf emb v) {b : Bool}
    {x y : QueuePort.{u}} {q : List D} {e : BCPExpr Ext QueuePort.{u} (Option D) X}
    (h : QueueExpr emb b x y q e) : BCPTerm Γ e := by
  induction h with
  | empty hxy _ =>
    exact .var (by rw [hΓ]; exact .choiceL .one)
  | head _ _ => exact .choiceL .one
  | pipe _ _ _ _ ih₁ ih₂ => exact .abstr (.encap (.par ih₁ ih₂))

private theorem QueueExpr.step_classify [Finite D] {emb : QueueVar.{u} → X}
    {Γ : BCPSpec Ext QueuePort.{u} (Option D) X}
    (hΓ : ∀ v, Γ (emb v) = queueEqOf emb v) {b : Bool}
    {x y : QueuePort.{u}} {q : List D} {e : BCPExpr Ext QueuePort.{u} (Option D) X}
    (h : QueueExpr emb b x y q e) :
    ∀ {a e'}, BCPStep Γ e a e' →
      (a = .tau ∧ QueueExpr emb b x y q e') ∨
      (∃ d, a = .act (.recv x (some d)) ∧ QueueExpr emb b x y (d :: q) e') ∨
      (∃ d q', a = .act (.send y (some d)) ∧ q = q' ++ [d] ∧ QueueExpr emb b x y q' e') ∨
      (a = .act (.send y none) ∧ QueueExpr emb b x y q e') := by
  induction h with
  | @empty x y hxy b =>
    intro a e' hst
    cases hst with
    | var hst' =>
      rw [hΓ, queueEqOf_ofPorts] at hst'
      cases hst' with
      | choiceL h1 => cases h1
      | choiceR h2 =>
        cases h2 with
        | choiceL h3 =>
          cases h3
          exact Or.inr (Or.inr (Or.inr ⟨rfl, .empty hxy b⟩))
        | choiceR h4 =>
          obtain ⟨t, ht, hst''⟩ := bcpStep_bigSum_iff.mp h4
          rcases List.mem_map.mp ht with ⟨d, _, rfl⟩
          cases hst''
          refine Or.inr (Or.inl ⟨d, rfl, ?_⟩)
          have hxz : x ≠ QueuePort.other x y := (QueuePort.other_ne_left hxy).symm
          have hzy : QueuePort.other x y ≠ y := QueuePort.other_ne_right hxy
          exact .pipe hxy b (.empty hxz true) (.head hzy d)
  | @head x y hxy d =>
    intro a e' hst
    cases hst with
    | choiceL h1 => cases h1
    | choiceR h2 =>
      cases h2
      exact Or.inr (Or.inr (Or.inl ⟨d, [], rfl, rfl, .empty hxy false⟩))
  | @pipe x y hxy b q₁ q₂ e₁ e₂ h₁ h₂ ih₁ ih₂ =>
    intro a e' hst
    have hxz : x ≠ QueuePort.other x y := (QueuePort.other_ne_left hxy).symm
    have hzy : QueuePort.other x y ≠ y := QueuePort.other_ne_right hxy
    cases hst with
    | abstrComm hst' =>
      cases hst' with
      | encap hpar _ =>
        cases hpar with
        | parL hL =>
          rcases ih₁ hL with ⟨hc, _⟩ | ⟨_, hc, _⟩ | ⟨_, _, hc, _, _⟩ | ⟨hc, _⟩ <;> cases hc
        | parR hR =>
          rcases ih₂ hR with ⟨hc, _⟩ | ⟨_, hc, _⟩ | ⟨_, _, hc, _, _⟩ | ⟨hc, _⟩ <;> cases hc
        | @commLR _ _ c d p' q' hL hR =>
          rcases ih₁ hL with ⟨hc, _⟩ | ⟨_, hc, _⟩ | ⟨d₁, q₁', hc₁, hq₁, hp'⟩ | ⟨hc₁, _⟩
          · cases hc
          · cases hc
          · cases hc₁
            rcases ih₂ hR with ⟨hc, _⟩ | ⟨d₂, hc₂, hq'⟩ | ⟨_, _, hc, _, _⟩ | ⟨hc, _⟩
            · cases hc
            · cases hc₂
              refine Or.inl ⟨rfl, ?_⟩
              have heq : q₁' ++ (d₁ :: q₂) = q₁ ++ q₂ := by
                rw [hq₁, List.append_assoc, List.singleton_append]
              rw [← heq]
              exact .pipe hxy b hp' hq'
            · cases hc
            · cases hc
          · cases hc₁
            rcases ih₂ hR with ⟨hc, _⟩ | ⟨_, hc, _⟩ | ⟨_, _, hc, _, _⟩ | ⟨hc, _⟩ <;> cases hc
        | @commRL _ _ c d p' q' hL hR =>
          rcases ih₁ hL with ⟨hc, _⟩ | ⟨_, hc₁, _⟩ | ⟨_, _, hc, _, _⟩ | ⟨hc, _⟩
          · cases hc
          · cases hc₁
            rcases ih₂ hR with ⟨hc, _⟩ | ⟨_, hc, _⟩ | ⟨_, _, hc₂, _, _⟩ | ⟨hc₂, _⟩
            · cases hc
            · cases hc
            · exact absurd (BCPAct.send.inj (ActTau.act.inj hc₂)).1 hxy
            · exact absurd (BCPAct.send.inj (ActTau.act.inj hc₂)).1 hxy
          · cases hc
          · cases hc
    | abstrOther hst' hnc =>
      cases hst' with
      | encap hpar hguard =>
        cases hpar with
        | parL hL =>
          rcases ih₁ hL with ⟨rfl, hp'⟩ | ⟨d, rfl, hp'⟩ | ⟨d, _, rfl, _, _⟩ | ⟨rfl, _⟩
          · exact Or.inl ⟨rfl, .pipe hxy b hp' h₂⟩
          · exact Or.inr (Or.inl ⟨d, rfl, .pipe hxy b hp' h₂⟩)
          · exact absurd rfl (hguard (some d)).1
          · exact absurd rfl (hguard none).1
        | parR hR =>
          rcases ih₂ hR with ⟨rfl, hq'⟩ | ⟨d, rfl, _⟩ | ⟨d, q₂', rfl, hq₂, hq'⟩ | ⟨rfl, hq'⟩
          · exact Or.inl ⟨rfl, .pipe hxy b h₁ hq'⟩
          · exact absurd rfl (hguard (some d)).2
          · refine Or.inr (Or.inr (Or.inl ⟨d, q₁ ++ q₂', rfl, ?_, .pipe hxy b h₁ hq'⟩))
            rw [hq₂, List.append_assoc]
          · exact Or.inr (Or.inr (Or.inr ⟨rfl, .pipe hxy b h₁ hq'⟩))
        | commLR _ _ => exact absurd rfl (hnc _ _)
        | commRL _ _ => exact absurd rfl (hnc _ _)

private theorem QueueExpr.step_recv [Finite D] {emb : QueueVar.{u} → X}
    {Γ : BCPSpec Ext QueuePort.{u} (Option D) X}
    (hΓ : ∀ v, Γ (emb v) = queueEqOf emb v)
    {x y : QueuePort.{u}} {q : List D} {e : BCPExpr Ext QueuePort.{u} (Option D) X}
    (h : QueueExpr emb true x y q e) (d : D) :
    ∃ e', BCPStep Γ e (.act (.recv x (some d))) e' ∧ QueueExpr emb true x y (d :: q) e' := by
  have hgo : ∀ {b x y q e}, QueueExpr emb b x y q e → b = true →
      ∃ e', BCPStep Γ e (.act (.recv x (some d))) e' ∧ QueueExpr emb true x y (d :: q) e' := by
    intro b x y q e hq hb
    induction hq with
    | @empty x y hxy _ =>
      have hxz : x ≠ QueuePort.other x y := (QueuePort.other_ne_left hxy).symm
      have hzy : QueuePort.other x y ≠ y := QueuePort.other_ne_right hxy
      refine ⟨_, ?_, .pipe hxy true (.empty hxz true) (.head hzy d)⟩
      refine .var ?_
      rw [hΓ, queueEqOf_ofPorts]
      refine .choiceR (.choiceR (bcpStep_bigSum_iff.mpr ?_))
      exact ⟨_, List.mem_map.mpr ⟨d, mem_finElems d, rfl⟩, .pref _ _⟩
    | head _ _ => cases hb
    | @pipe x y hxy _ q₁ q₂ e₁ e₂ _ h₂ ih₁ _ =>
      have hxz : x ≠ QueuePort.other x y := (QueuePort.other_ne_left hxy).symm
      obtain ⟨e₁', hst₁, hq₁'⟩ := ih₁ rfl
      refine ⟨.abstr (.encap (QueuePort.other x y) (.par e₁' e₂)), ?_, .pipe hxy true hq₁' h₂⟩
      refine .abstrOther (.encap (.parL hst₁) fun d' ↦ ⟨?_, ?_⟩) (fun _ _ h' ↦ by cases h')
      · intro h'; cases h'
      · intro h'; exact hxz (BCPAct.recv.inj (ActTau.act.inj h')).1
  exact hgo h rfl

private theorem tauSteps_abstr_encap_parL {C : Type u} {Γ : BCPSpec Ext C D X} {c : C}
    {e₁ e₁' e₂ : BCPExpr Ext C D X} {p₀ : BCPExpr Ext C D X}
    (hτ : (Γ.toProcessGraph p₀).lts.TauSteps e₁ e₁') :
    (Γ.toProcessGraph p₀).lts.TauSteps
      (.abstr (.encap c (.par e₁ e₂))) (.abstr (.encap c (.par e₁' e₂))) :=
  TermLTS.TauSteps.rec_tail (Γ.toProcessGraph p₀).lts
    (motive := fun s t ↦ (Γ.toProcessGraph p₀).lts.TauSteps
      (.abstr (.encap c (.par s e₂))) (.abstr (.encap c (.par t e₂))))
    (fun s ↦ TermLTS.TauSteps.refl _ _)
    (fun _ hstep ih ↦ ih.tail _ (.abstrOther (.encap (.parL hstep)
      fun _ ↦ ⟨(fun h ↦ by cases h), (fun h ↦ by cases h)⟩) (fun _ _ h ↦ by cases h)))
    hτ

private theorem tauSteps_abstr_encap_parR {C : Type u} {Γ : BCPSpec Ext C D X} {c : C}
    {e₁ e₂ e₂' : BCPExpr Ext C D X} {p₀ : BCPExpr Ext C D X}
    (hτ : (Γ.toProcessGraph p₀).lts.TauSteps e₂ e₂') :
    (Γ.toProcessGraph p₀).lts.TauSteps
      (.abstr (.encap c (.par e₁ e₂))) (.abstr (.encap c (.par e₁ e₂'))) :=
  TermLTS.TauSteps.rec_tail (Γ.toProcessGraph p₀).lts
    (motive := fun s t ↦ (Γ.toProcessGraph p₀).lts.TauSteps
      (.abstr (.encap c (.par e₁ s))) (.abstr (.encap c (.par e₁ t))))
    (fun s ↦ TermLTS.TauSteps.refl _ _)
    (fun _ hstep ih ↦ ih.tail _ (.abstrOther (.encap (.parR hstep)
      fun _ ↦ ⟨(fun h ↦ by cases h), (fun h ↦ by cases h)⟩) (fun _ _ h ↦ by cases h)))
    hτ

private theorem QueueExpr.recv_then_send_of_nil [Finite D] {emb : QueueVar.{u} → X}
    {Γ : BCPSpec Ext QueuePort.{u} (Option D) X}
    (hΓ : ∀ v, Γ (emb v) = queueEqOf emb v) {p₀ : BCPExpr Ext QueuePort.{u} (Option D) X}
    {b : Bool} {x y : QueuePort.{u}} {e : BCPExpr Ext QueuePort.{u} (Option D) X}
    (h : QueueExpr emb b x y [] e) (d : D) :
    ∃ e₁ e₂ e₃,
      BCPStep Γ e (.act (.recv x (some d))) e₁ ∧
      (Γ.toProcessGraph p₀).lts.TauSteps e₁ e₂ ∧
      BCPStep Γ e₂ (.act (.send y (some d))) e₃ ∧
      QueueExpr emb b x y [] e₃ := by
  have hgo : ∀ {b x y q e}, QueueExpr emb b x y q e → q = [] →
      ∃ e₁ e₂ e₃,
        BCPStep Γ e (.act (.recv x (some d))) e₁ ∧
        (Γ.toProcessGraph p₀).lts.TauSteps e₁ e₂ ∧
        BCPStep Γ e₂ (.act (.send y (some d))) e₃ ∧
        QueueExpr emb b x y [] e₃ := by
    intro b x y q e hq hnil
    induction hq with
    | @empty x y hxy b =>
      have hxz : x ≠ QueuePort.other x y := (QueuePort.other_ne_left hxy).symm
      have hzy : QueuePort.other x y ≠ y := QueuePort.other_ne_right hxy
      let e₁ : BCPExpr Ext QueuePort.{u} (Option D) X := .abstr (.encap (QueuePort.other x y)
        (.par (.var (emb (QueueVar.ofPorts x (QueuePort.other x y) hxz)))
          (.choice .one (.pref (.act (.send y (some d)))
            (.var (emb (QueueVar.ofPorts (QueuePort.other x y) y hzy)))))))
      let e₃ : BCPExpr Ext QueuePort.{u} (Option D) X := .abstr (.encap (QueuePort.other x y)
        (.par (.var (emb (QueueVar.ofPorts x (QueuePort.other x y) hxz)))
          (.var (emb (QueueVar.ofPorts (QueuePort.other x y) y hzy)))))
      refine ⟨e₁, e₁, e₃, ?_, .refl _ _, ?_, .pipe hxy b (.empty hxz true) (.empty hzy false)⟩
      · refine .var ?_
        rw [hΓ, queueEqOf_ofPorts]
        refine .choiceR (.choiceR (bcpStep_bigSum_iff.mpr ?_))
        exact ⟨_, List.mem_map.mpr ⟨d, mem_finElems d, rfl⟩, .pref _ _⟩
      · refine .abstrOther (.encap (.parR (.choiceR (.pref _ _))) fun d' ↦ ⟨?_, ?_⟩)
          (fun _ _ h' ↦ by cases h')
        · intro h'; exact hzy (BCPAct.send.inj (ActTau.act.inj h')).1.symm
        · intro h'; cases h'
    | head _ _ => cases hnil
    | @pipe x y hxy b q₁ q₂ e₁ e₂ _ _ ih₁ ih₂ =>
      obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.mp hnil
      have hxz : x ≠ QueuePort.other x y := (QueuePort.other_ne_left hxy).symm
      have hzy : QueuePort.other x y ≠ y := QueuePort.other_ne_right hxy
      obtain ⟨a₁, a₂, a₃, ha_in, ha_τ, ha_out, ha_end⟩ := ih₁ rfl
      obtain ⟨b₁, b₂, b₃, hb_in, hb_τ, hb_out, hb_end⟩ := ih₂ rfl
      refine ⟨.abstr (.encap (QueuePort.other x y) (.par a₁ e₂)),
              .abstr (.encap (QueuePort.other x y) (.par a₃ b₂)),
              .abstr (.encap (QueuePort.other x y) (.par a₃ b₃)), ?_, ?_, ?_,
              .pipe hxy b ha_end hb_end⟩
      · refine .abstrOther (.encap (.parL ha_in) fun _ ↦ ⟨(fun h ↦ by cases h), ?_⟩)
          (fun _ _ h ↦ by cases h)
        intro h; exact hxz (BCPAct.recv.inj (ActTau.act.inj h)).1
      · have hτ1 := tauSteps_abstr_encap_parL (p₀ := p₀) (c := QueuePort.other x y) (e₂ := e₂) ha_τ
        have hcomm : BCPStep Γ (.abstr (.encap (QueuePort.other x y) (.par a₂ e₂))) .tau
            (.abstr (.encap (QueuePort.other x y) (.par a₃ b₁))) :=
          .abstrComm (.encap (.commLR ha_out hb_in)
            fun _ ↦ ⟨(fun h ↦ by cases h), (fun h ↦ by cases h)⟩)
        have hτ2 := tauSteps_abstr_encap_parR (p₀ := p₀) (c := QueuePort.other x y) (e₁ := a₃) hb_τ
        exact (hτ1.tail _ hcomm).trans _ hτ2
      · refine .abstrOther (.encap (.parR hb_out) fun _ ↦ ⟨?_, (fun h ↦ by cases h)⟩)
          (fun _ _ h ↦ by cases h)
        intro h; exact hzy (BCPAct.send.inj (ActTau.act.inj h)).1.symm
  exact hgo h rfl

private theorem QueueExpr.step_send_tau [Finite D] {emb : QueueVar.{u} → X}
    {Γ : BCPSpec Ext QueuePort.{u} (Option D) X}
    (hΓ : ∀ v, Γ (emb v) = queueEqOf emb v) {p₀ : BCPExpr Ext QueuePort.{u} (Option D) X}
    {b : Bool} {x y : QueuePort.{u}} {q q' : List D} {d : D}
    {e : BCPExpr Ext QueuePort.{u} (Option D) X}
    (h : QueueExpr emb b x y q e) (hq : q = q' ++ [d]) :
    ∃ e₁ e',
      (Γ.toProcessGraph p₀).lts.TauSteps e e₁ ∧
      BCPStep Γ e₁ (.act (.send y (some d))) e' ∧
      QueueExpr emb b x y q' e' := by
  induction h generalizing q' with
  | empty _ _ => simp at hq
  | @head x y hxy d' =>
    have hq' : q' = [] := by
      have hlen := congrArg List.length hq
      simp only [List.length_cons, List.length_nil, List.length_append] at hlen
      exact List.eq_nil_of_length_eq_zero (by omega)
    subst hq'
    have hd : d' = d := by simpa using hq
    subst hd
    exact ⟨_, _, .refl _ _, .choiceR (.pref _ _), .empty hxy false⟩
  | @pipe x y hxy b q₁ q₂ e₁ e₂ h₁ h₂ ih₁ ih₂ =>
    have hzy : QueuePort.other x y ≠ y := QueuePort.other_ne_right hxy
    cases q₂ using List.reverseRecOn with
    | nil =>
      rw [List.append_nil] at hq
      obtain ⟨a₁, a', ha_τ, ha_out, ha_end⟩ := ih₁ hq
      obtain ⟨b₁, b₂, b₃, hb_in, hb_τ, hb_out, hb_end⟩ :=
        QueueExpr.recv_then_send_of_nil hΓ (p₀ := p₀) h₂ d
      refine ⟨.abstr (.encap (QueuePort.other x y) (.par a' b₂)),
              .abstr (.encap (QueuePort.other x y) (.par a' b₃)), ?_, ?_,
              by simpa using QueueExpr.pipe hxy b ha_end hb_end⟩
      · have hτ1 := tauSteps_abstr_encap_parL (p₀ := p₀) (c := QueuePort.other x y) (e₂ := e₂) ha_τ
        have hcomm : BCPStep Γ (.abstr (.encap (QueuePort.other x y) (.par a₁ e₂))) .tau
            (.abstr (.encap (QueuePort.other x y) (.par a' b₁))) :=
          .abstrComm (.encap (.commLR ha_out hb_in)
            fun _ ↦ ⟨(fun h ↦ by cases h), (fun h ↦ by cases h)⟩)
        have hτ2 := tauSteps_abstr_encap_parR (p₀ := p₀) (c := QueuePort.other x y) (e₁ := a') hb_τ
        exact (hτ1.tail _ hcomm).trans _ hτ2
      · refine .abstrOther (.encap (.parR hb_out) fun _ ↦ ⟨?_, (fun h ↦ by cases h)⟩)
          (fun _ _ h ↦ by cases h)
        intro h; exact hzy (BCPAct.send.inj (ActTau.act.inj h)).1.symm
    | append_singleton q₂' d₂ =>
      rw [← List.append_assoc] at hq
      have hd : d₂ = d := (List.cons.inj (List.append_inj_right' hq rfl)).1
      have hq' : q' = q₁ ++ q₂' := (List.append_inj_left' hq rfl).symm
      subst hd; subst hq'
      obtain ⟨b₁, b', hb_τ, hb_out, hb_end⟩ := ih₂ rfl
      refine ⟨.abstr (.encap (QueuePort.other x y) (.par e₁ b₁)),
              .abstr (.encap (QueuePort.other x y) (.par e₁ b')),
              tauSteps_abstr_encap_parR (p₀ := p₀) (c := QueuePort.other x y) (e₁ := e₁) hb_τ, ?_,
              .pipe hxy b h₁ hb_end⟩
      refine .abstrOther (.encap (.parR hb_out) fun _ ↦ ⟨?_, (fun h ↦ by cases h)⟩)
        (fun _ _ h ↦ by cases h)
      intro h; exact hzy (BCPAct.send.inj (ActTau.act.inj h)).1.symm

end QueueExprInvariants

/-! ## Theorem 5: Every executable process is a regular process communicating with `Q^{io}` -/

section Theorem5

private inductive RegState (S D : Type u) : Type u where
  | main (s : S) (hd : Option D) : RegState S D
  | enq (s : S) (hd d : D) : RegState S D
  | deqPush (s : S) : RegState S D
  | deqPeek (s : S) : RegState S D
  | deqRot (s : S) (hd : D) : RegState S D
  | deqRotPut (s : S) (hd x : D) : RegState S D
  deriving DecidableEq

private instance instFiniteRegState {S D : Type u} [Finite S] [Finite D] :
    Finite (RegState S D) := by
  let f : (S × Option D) ⊕ (S × D × D) ⊕ S ⊕ S ⊕ (S × D) ⊕ (S × D × D) → RegState S D := fun
    | .inl (s, hd) => .main s hd
    | .inr (.inl (s, hd, d)) => .enq s hd d
    | .inr (.inr (.inl s)) => .deqPush s
    | .inr (.inr (.inr (.inl s))) => .deqPeek s
    | .inr (.inr (.inr (.inr (.inl (s, hd))))) => .deqRot s hd
    | .inr (.inr (.inr (.inr (.inr (s, hd, x))))) => .deqRotPut s hd x
  exact Finite.of_surjective f fun
    | .main s hd => ⟨.inl (s, hd), rfl⟩
    | .enq s hd d => ⟨.inr (.inl (s, hd, d)), rfl⟩
    | .deqPush s => ⟨.inr (.inr (.inl s)), rfl⟩
    | .deqPeek s => ⟨.inr (.inr (.inr (.inl s))), rfl⟩
    | .deqRot s hd => ⟨.inr (.inr (.inr (.inr (.inl (s, hd))))), rfl⟩
    | .deqRotPut s hd x => ⟨.inr (.inr (.inr (.inr (.inr (s, hd, x))))), rfl⟩

private def joinHead {D : Type*} (r : List D) : Option D → List D
  | none => []
  | some d => r ++ [d]

private def mapExtAct {A C D : Type u} : ActTau A → ActTau (BCPAct A C D)
  | .tau => .tau
  | .act a => .act (.ext a)

private theorem tauSteps_wrapR {A D X : Type u} {Γ : BCPSpec A QueuePort.{u} (Option D) X}
    {regE qE qE' p₀ : BCPExpr A QueuePort.{u} (Option D) X}
    (hτ : (Γ.toProcessGraph p₀).lts.TauSteps qE qE') :
    (Γ.toProcessGraph p₀).lts.TauSteps
      (.abstr (.encap .i (.encap .o (.par regE qE))))
      (.abstr (.encap .i (.encap .o (.par regE qE')))) :=
  TermLTS.TauSteps.rec_tail (Γ.toProcessGraph p₀).lts
    (motive := fun s t ↦ (Γ.toProcessGraph p₀).lts.TauSteps
      (.abstr (.encap .i (.encap .o (.par regE s))))
      (.abstr (.encap .i (.encap .o (.par regE t)))))
    (fun s ↦ TermLTS.TauSteps.refl _ _)
    (fun _ hstep ih ↦ ih.tail _ (.abstrOther (.encap (.encap (.parR hstep)
      fun _ ↦ ⟨(fun h ↦ by cases h), (fun h ↦ by cases h)⟩)
      fun _ ↦ ⟨(fun h ↦ by cases h), (fun h ↦ by cases h)⟩) (fun _ _ h ↦ by cases h)))
    hτ

private theorem list_eq_append_none_of_cons {α β : Type*} {f : α → β} {l : List α}
    {q' : List (Option β)} (h : none :: l.map (fun a ↦ some (f a)) = q' ++ [none]) :
    l = [] ∧ q' = [] := by
  cases l using List.reverseRecOn with
  | nil =>
    simp only [List.map_nil] at h
    have hlen := congrArg List.length h
    simp only [List.length_cons, List.length_nil, List.length_append] at hlen
    exact ⟨rfl, List.eq_nil_of_length_eq_zero (by omega)⟩
  | append_singleton l' x =>
    simp only [List.map_append, List.map_singleton, ← List.cons_append] at h
    cases (List.cons.inj (List.append_inj_right' h rfl)).1

private theorem list_eq_append_some_of_cons {α β : Type*} {f : α → β} (hf : Function.Injective f)
    {l : List α} {q' : List (Option β)} {e : α}
    (h : none :: l.map (fun a ↦ some (f a)) = q' ++ [some (f e)]) :
    ∃ r', l = r' ++ [e] ∧ q' = none :: r'.map (fun a ↦ some (f a)) := by
  cases l using List.reverseRecOn with
  | nil =>
    simp only [List.map_nil] at h
    have hlast := congrArg List.getLast? h; simp at hlast
  | append_singleton l' x =>
    simp only [List.map_append, List.map_singleton, ← List.cons_append] at h
    have hx : x = e := hf (Option.some.inj (List.cons.inj (List.append_inj_right' h rfl)).1)
    have hq' : q' = none :: l'.map (fun a ↦ some (f a)) := (List.append_inj_left' h rfl).symm
    exact ⟨l', by rw [hx], hq'⟩

private theorem list_rot_eq_append_none {α β : Type*} {f : α → β} {l₁ l₂ : List α}
    {q' : List (Option β)}
    (h : l₂.map (fun a ↦ some (f a)) ++ [none] ++ l₁.map (fun a ↦ some (f a)) = q' ++ [none]) :
    l₁ = [] ∧ q' = l₂.map (fun a ↦ some (f a)) := by
  cases l₁ using List.reverseRecOn with
  | nil =>
    simp only [List.map_nil, List.append_nil] at h
    exact ⟨rfl, (List.append_inj_left' h rfl).symm⟩
  | append_singleton l₁' x =>
    simp only [List.map_append, List.map_singleton, ← List.append_assoc] at h
    cases (List.cons.inj (List.append_inj_right' h rfl)).1

private theorem list_rot_eq_append_some {α β : Type*} {f : α → β} (hf : Function.Injective f)
    {l₁ l₂ : List α} {q' : List (Option β)} {x : α}
    (h : l₂.map (fun a ↦ some (f a)) ++ [none] ++ l₁.map (fun a ↦ some (f a)) =
      q' ++ [some (f x)]) :
    ∃ l₁', l₁ = l₁' ++ [x] ∧
      q' = l₂.map (fun a ↦ some (f a)) ++ [none] ++ l₁'.map (fun a ↦ some (f a)) := by
  cases l₁ using List.reverseRecOn with
  | nil =>
    have hlast := congrArg List.getLast? h
    simp at hlast
  | append_singleton l₁' y =>
    simp only [List.map_append, List.map_singleton, ← List.append_assoc] at h
    have hy : y = x := hf (Option.some.inj (List.cons.inj (List.append_inj_right' h rfl)).1)
    have hq' : q' = l₂.map (fun a ↦ some (f a)) ++ [none] ++ l₁'.map (fun a ↦ some (f a)) :=
      (List.append_inj_left' h rfl).symm
    exact ⟨l₁', by rw [hy], hq'⟩

/-- Theorem 5 (`main.tex:949-951`): Every executable process `G` is branching bisimilar (via
`BCPAct.ext`) to `τ_𝒞(∂_i(∂_o(q ∥ Q^{io})))` for a regular `BCP_τ` process `q` communicating
with the literal Example 6 queue `Q^{io}`. -/
theorem executable_regular_comm_queue {A : Type v} (G : ProcessGraph.{u, v} A)
    (hG : IsExecutable G) :
    ∃ (D X : Type v) (_ : Finite D) (_ : Finite X)
      (Γ : BCPSpec A QueuePort.{v} (Option D) (X ⊕ QueueVar.{v}))
      (q : BCPExpr A QueuePort.{v} (Option D) (X ⊕ QueueVar.{v})),
      (∀ v, Γ (.inr v) = queueEqOf Sum.inr v) ∧
      (Γ.toProcessGraph q).IsRegular ∧
      (G.mapAct BCPAct.ext).BranchingBisim
        (Γ.toProcessGraph (.abstr (.encap .i (.encap .o (.par q (.var (.inr .io))))))) := by
  classical
  -- Step 1: Obtain a normal-form queue automaton `Q` branching bisimilar to `G`.
  obtain ⟨Q₀, hGQ₀⟩ := (isExecutable_iff_isQueueAutomatonProcess G).mp hG
  obtain ⟨Q, hNF, hQ₀Q, _⟩ := Q₀.exists_normalForm_branchingBisim
  have hGQ : G.BranchingBisim Q.toProcessGraph := hGQ₀.trans hQ₀Q
  let _ : Finite Q.State := Q.stateFinite
  let _ : Finite Q.Data := Q.dataFinite
  let _ : Finite A := Q.actFinite
  -- Lift `Q.State` and `Q.Data` to universe `v`.
  let S := ULift.{v, 0} Q.State
  let D₀ := ULift.{v, 0} Q.Data
  let D := Option D₀
  let X := RegState S D₀
  let sD : Q.Data → D := fun d ↦ some (ULift.up d)
  let _ : Finite Q.transitions := Q.transitions_finite.to_subtype
  let trList : List (QATransition Q.State A Q.Data) := (finElems Q.transitions).map Subtype.val
  have htr_mem : ∀ u, u ∈ trList ↔ u ∈ Q.transitions := fun u ↦ by
    constructor
    · intro h; rcases List.mem_map.mp h with ⟨⟨v, hv⟩, _, rfl⟩; exact hv
    · intro h
      exact List.mem_map.mpr
        ⟨(⟨u, h⟩ : Q.transitions), mem_finElems (⟨u, h⟩ : Q.transitions), rfl⟩
  let dataList : List D₀ := finElems D₀
  let regEdges : X → List (ActTau (BCPAct A QueuePort.{v} (Option D)) × X) := fun
    | .main ⟨s⟩ none =>
      (trList.filterMap fun u ↦
        if u.src = s ∧ u.head = .empty ∧ u.enq = [] then
          some (mapExtAct u.act, .main ⟨u.dst⟩ none)
        else none) ++
      (trList.filterMap fun u ↦
        match u.head, u.enq with
        | .any, [d] =>
          if u.src = s then some (mapExtAct u.act, .main ⟨u.dst⟩ (some ⟨d⟩)) else none
        | _, _ => none)
    | .main ⟨s⟩ (some ⟨e⟩) =>
      (trList.filterMap fun u ↦
        match u.head, u.enq with
        | .any, [d] =>
          if u.src = s then some (mapExtAct u.act, .enq ⟨u.dst⟩ ⟨e⟩ ⟨d⟩) else none
        | _, _ => none) ++
      (trList.filterMap fun u ↦
        if u.src = s ∧ u.head = .elem e ∧ u.enq = [] then
          some (mapExtAct u.act, .deqPush ⟨u.dst⟩)
        else none)
    | .enq t e d => [(.act (.send .i (some (some d))), .main t (some e))]
    | .deqPush t => [(.act (.send .i (some none)), .deqPeek t)]
    | .deqPeek t =>
      (.act (.recv .o (some none)), .main t none) ::
        dataList.map fun e ↦ (.act (.recv .o (some (some e))), .deqRot t e)
    | .deqRot t e =>
      (.act (.recv .o (some none)), .main t (some e)) ::
        dataList.map fun x ↦ (.act (.recv .o (some (some x))), .deqRotPut t e x)
    | .deqRotPut t e x => [(.act (.send .i (some (some x))), .deqRot t e)]
  let regFinal : X → Bool := fun
    | .main ⟨s⟩ _ => decide (Q.final s)
    | _ => false
  let Γ : BCPSpec A QueuePort.{v} (Option D) (X ⊕ QueueVar.{v}) := fun
    | .inl r =>
      .choice (if regFinal r then .one else .zero)
        (BCPExpr.bigSum ((regEdges r).map fun e ↦ .pref e.1 (.var (.inl e.2))))
    | .inr v => queueEqOf Sum.inr v
  have hΓq : ∀ v, Γ (.inr v) = queueEqOf Sum.inr v := fun _ ↦ rfl
  let qInit : BCPExpr A QueuePort.{v} (Option D) (X ⊕ QueueVar.{v}) :=
    .var (.inl (.main ⟨Q.init⟩ none))
  let sysInit : BCPExpr A QueuePort.{v} (Option D) (X ⊕ QueueVar.{v}) :=
    .abstr (.encap .i (.encap .o (.par qInit (.var (.inr .io)))))
  -- Characterize steps and termination of `.var (.inl r)`.
  have hRegStep : ∀ r a e', BCPStep Γ (.var (.inl r)) a e' ↔
      ∃ r', (a, r') ∈ regEdges r ∧ e' = .var (.inl r') := by
    intro r a e'
    constructor
    · intro hst
      cases hst with
      | var hst' =>
        cases hst' with
        | choiceL h1 => split_ifs at h1 <;> cases h1
        | choiceR h2 =>
          obtain ⟨t, ht, hst''⟩ := bcpStep_bigSum_iff.mp h2
          rcases List.mem_map.mp ht with ⟨⟨a', r'⟩, hm, rfl⟩
          cases hst''
          exact ⟨r', hm, rfl⟩
    · rintro ⟨r', hm, rfl⟩
      refine .var (.choiceR (bcpStep_bigSum_iff.mpr ?_))
      exact ⟨_, List.mem_map.mpr ⟨(a, r'), hm, rfl⟩, .pref _ _⟩
  have hRegTerm : ∀ r, BCPTerm Γ (.var (.inl r)) ↔ regFinal r = true := by
    intro r
    constructor
    · intro ht
      cases ht with
      | var ht' =>
        cases ht' with
        | choiceL h1 =>
          cases hf : regFinal r
          · rw [hf] at h1; simp only [Bool.false_eq_true, ↓reduceIte] at h1; cases h1
          · rfl
        | choiceR h2 =>
          obtain ⟨t, ht'', hterm⟩ := bcpTerm_bigSum_iff.mp h2
          rcases List.mem_map.mp ht'' with ⟨_, _, rfl⟩
          cases hterm
    · intro hf
      refine .var (.choiceL ?_)
      simp only [hf, ↓reduceIte]; exact .one
  -- Step 2: Prove `(Γ.toProcessGraph qInit).IsRegular`.
  have hReg : (Γ.toProcessGraph qInit).IsRegular := by
    let Greg : ProcessGraph.{v, v} (BCPAct A QueuePort.{v} (Option D)) :=
      { State := X
        lts := { Tr := fun r a r' ↦ (a, r') ∈ regEdges r, Term := fun r ↦ regFinal r = true }
        init := .main ⟨Q.init⟩ none }
    let _ : Fintype (BCPAct A QueuePort.{v} (Option D)) := Fintype.ofFinite _
    have hFin : Greg.IsFinite := ⟨inferInstance, Set.toFinite _⟩
    have hStrong : (Γ.toProcessGraph qInit).StrongBisim Greg := by
      refine ProcessGraph.StrongBisim.of_het (R := fun e r ↦ e = .var (.inl r)) ⟨?_, ?_, ?_, ?_⟩ rfl
      · rintro _ r rfl a e' hst
        obtain ⟨r', hm, rfl⟩ := (hRegStep r a e').mp hst
        exact ⟨r', hm, rfl⟩
      · rintro _ r rfl a r' hm
        exact ⟨.var (.inl r'), (hRegStep r a _).mpr ⟨r', hm, rfl⟩, rfl⟩
      · rintro _ r rfl ht; exact (hRegTerm r).mp ht
      · rintro _ r rfl ht; exact (hRegTerm r).mpr ht
    exact ProcessGraph.IsRegular.of_branchingBisim hStrong.toBranching hFin.isRegular
  -- Step 3: Prove `(Q.toProcessGraph.mapAct BCPAct.ext).BranchingBisim (Γ.toProcessGraph sysInit)`.
  let wrap (r : X) (qE : BCPExpr A QueuePort.{v} (Option D) (X ⊕ QueueVar.{v})) :=
    BCPExpr.abstr (.encap .i (.encap .o (.par (.var (.inl r)) qE)))
  let Sync : (Q.State × List Q.Data) → BCPExpr A QueuePort.{v} (Option D) (X ⊕ QueueVar.{v}) →
      Prop := fun ⟨s, q⟩ ex ↦
    ∃ r h qE, q = joinHead r h ∧ (h = none → r = []) ∧
      ex = wrap (.main ⟨s⟩ (h.map ULift.up)) qE ∧ QueueExpr Sum.inr true .i .o (r.map sD) qE
  let Trans : (Q.State × List Q.Data) → BCPExpr A QueuePort.{v} (Option D) (X ⊕ QueueVar.{v}) →
      Prop := fun ⟨s, q⟩ ex ↦
    (∃ r e d qE, q = (d :: r) ++ [e] ∧ ex = wrap (.enq ⟨s⟩ ⟨e⟩ ⟨d⟩) qE ∧
      QueueExpr Sum.inr true .i .o (r.map sD) qE) ∨
    (∃ qE, ex = wrap (.deqPush ⟨s⟩) qE ∧ QueueExpr Sum.inr true .i .o (q.map sD) qE) ∨
    (∃ qE, ex = wrap (.deqPeek ⟨s⟩) qE ∧ QueueExpr Sum.inr true .i .o (none :: q.map sD) qE) ∨
    (∃ l₁ l₂ e qE, q = (l₁ ++ l₂) ++ [e] ∧ ex = wrap (.deqRot ⟨s⟩ ⟨e⟩) qE ∧
      QueueExpr Sum.inr true .i .o (l₂.map sD ++ [none] ++ l₁.map sD) qE) ∨
    (∃ l₁ l₂ e x qE, q = (l₁ ++ [x] ++ l₂) ++ [e] ∧ ex = wrap (.deqRotPut ⟨s⟩ ⟨e⟩ ⟨x⟩) qE ∧
      QueueExpr Sum.inr true .i .o (l₂.map sD ++ [none] ++ l₁.map sD) qE)
  -- Helper: every edge from a `main` state is labeled `mapExtAct a₀` (never port/comm).
  have hMainAct : ∀ {s hd a r'}, (a, r') ∈ regEdges (.main s hd) → ∃ a₀, a = mapExtAct a₀ := by
    rintro ⟨s⟩ hd a r' hm
    cases hd with
    | none =>
      simp only [regEdges, List.mem_append, List.mem_filterMap] at hm
      rcases hm with ⟨u, _, hu⟩ | ⟨u, _, hu⟩
      · split_ifs at hu with h1
        · exact ⟨u.act, (Prod.mk.inj (Option.some.inj hu)).1.symm⟩
      · cases hh : u.head with
        | empty | elem _ => rw [hh] at hu; cases hu
        | any =>
          cases he : u.enq with
          | nil => rw [hh, he] at hu; cases hu
          | cons d rest =>
            cases rest with
            | cons _ _ => rw [hh, he] at hu; cases hu
            | nil =>
              rw [hh, he] at hu; dsimp only at hu
              split_ifs at hu with h1
              · exact ⟨u.act, (Prod.mk.inj (Option.some.inj hu)).1.symm⟩
    | some e =>
      rcases e with ⟨e⟩
      simp only [regEdges, List.mem_append, List.mem_filterMap] at hm
      rcases hm with ⟨u, _, hu⟩ | ⟨u, _, hu⟩
      · cases hh : u.head with
        | empty | elem _ => rw [hh] at hu; cases hu
        | any =>
          cases he : u.enq with
          | nil => rw [hh, he] at hu; cases hu
          | cons d rest =>
            cases rest with
            | cons _ _ => rw [hh, he] at hu; cases hu
            | nil =>
              rw [hh, he] at hu; dsimp only at hu
              split_ifs at hu with h1
              · exact ⟨u.act, (Prod.mk.inj (Option.some.inj hu)).1.symm⟩
      · split_ifs at hu with h1
        · exact ⟨u.act, (Prod.mk.inj (Option.some.inj hu)).1.symm⟩
  -- Helper classifying every transition from `wrap r qE` where `QueueExpr ... ql qE`.
  have hWrapStep : ∀ {r ql qE a ex'}, QueueExpr Sum.inr true .i .o ql qE →
      BCPStep Γ (wrap r qE) a ex' →
      (a = .tau ∧ ∃ qE', ex' = wrap r qE' ∧ QueueExpr Sum.inr true .i .o ql qE') ∨
      (∃ r', (a, r') ∈ regEdges r ∧ (∀ c d, a ≠ .act (.comm c d)) ∧
        (∀ d, a ≠ .act (.send .i d) ∧ a ≠ .act (.recv .i d)) ∧
        (∀ d, a ≠ .act (.send .o d) ∧ a ≠ .act (.recv .o d)) ∧
        ex' = wrap r' qE) ∨
      (a = .tau ∧ ∃ r' d qE', (.act (.send .i (some d)), r') ∈ regEdges r ∧
        ex' = wrap r' qE' ∧ QueueExpr Sum.inr true .i .o (d :: ql) qE') ∨
      (a = .tau ∧ ∃ r' d ql' qE', (.act (.recv .o (some d)), r') ∈ regEdges r ∧
        ql = ql' ++ [d] ∧ ex' = wrap r' qE' ∧ QueueExpr Sum.inr true .i .o ql' qE') ∨
      (a = .tau ∧ ∃ r' qE', (.act (.recv .o none), r') ∈ regEdges r ∧
        ex' = wrap r' qE' ∧ QueueExpr Sum.inr true .i .o ql qE') := by
    intro r ql qE a ex' hQ hst
    cases hst with
    | abstrComm hst' =>
      cases hst' with
      | encap hst'' _ =>
        cases hst'' with
        | encap hpar _ =>
          cases hpar with
          | parL hL =>
            obtain ⟨r', hm, rfl⟩ := (hRegStep r _ _).mp hL
            exfalso
            cases r with
            | main s hd =>
              obtain ⟨a₀, ha₀⟩ := hMainAct hm
              cases a₀ <;> cases ha₀
            | enq _ _ _ | deqPush _ | deqRotPut _ _ _ => simp [regEdges] at hm
            | deqPeek _ | deqRot _ _ =>
              simp only [regEdges, List.mem_cons, List.mem_map, Prod.mk.injEq] at hm
              rcases hm with ⟨hc, _⟩ | ⟨_, _, hc, _⟩ <;> cases hc
          | parR hR =>
            rcases hQ.step_classify hΓq hR with
              ⟨hc, _⟩ | ⟨_, hc, _⟩ | ⟨_, _, hc, _, _⟩ | ⟨hc, _⟩ <;> cases hc
          | commLR hL hR =>
            obtain ⟨r', hm, rfl⟩ := (hRegStep r _ _).mp hL
            rcases hQ.step_classify hΓq hR with
              ⟨hc, _⟩ | ⟨d, hc, hq'⟩ | ⟨_, _, hc, _, _⟩ | ⟨hc, _⟩
            · cases hc
            · cases hc
              exact Or.inr (Or.inr (Or.inl ⟨rfl, r', d, _, hm, rfl, hq'⟩))
            · cases hc
            · cases hc
          | commRL hL hR =>
            obtain ⟨r', hm, rfl⟩ := (hRegStep r _ _).mp hL
            rcases hQ.step_classify hΓq hR with
              ⟨hc, _⟩ | ⟨_, hc, _⟩ | ⟨d, ql', hc, hql, hq'⟩ | ⟨hc, hq'⟩
            · cases hc
            · cases hc
            · cases hc
              exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, r', d, ql', _, hm, hql, rfl, hq'⟩)))
            · cases hc
              exact Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, r', _, hm, rfl, hq'⟩)))
    | abstrOther hst' hnc =>
      cases hst' with
      | encap hst'' hi =>
        cases hst'' with
        | encap hpar ho =>
          cases hpar with
          | parL hL =>
            obtain ⟨r', hm, rfl⟩ := (hRegStep r _ _).mp hL
            exact Or.inr (Or.inl ⟨r', hm, hnc, hi, ho, rfl⟩)
          | parR hR =>
            rcases hQ.step_classify hΓq hR with
              ⟨rfl, hq'⟩ | ⟨d, rfl, _⟩ | ⟨d, _, rfl, _, _⟩ | ⟨rfl, _⟩
            · exact Or.inl ⟨rfl, _, rfl, hq'⟩
            · exact absurd rfl (hi (some d)).2
            · exact absurd rfl (ho (some d)).1
            · exact absurd rfl (ho none).1
          | commLR _ _ => exact absurd rfl (hnc _ _)
          | commRL _ _ => exact absurd rfl (hnc _ _)
  have hBisimQ :
      (Q.toProcessGraph.mapAct BCPAct.ext).BranchingBisim (Γ.toProcessGraph sysInit) := by
    refine ProcessGraph.BranchingBisim.of_het
      (IsBranchingBisimHet.of_synced Sync Trans ?_ ?_ ?_ ?_ ?_ ?_)
      (Or.inl ⟨[], none, .var (.inr .io), rfl, fun _ ↦ rfl, rfl, .empty (by decide) true⟩)
    · -- hsync_fwd
      rintro ⟨s, q⟩ _ ⟨r, h, qE, rfl, hnil, rfl, hQ⟩ a ⟨t, q'⟩ htr
      have htr' : ∃ u ∈ Q.transitions, u.src = s ∧ mapExtAct u.act = a ∧ u.dst = t ∧
          stepQueue u.head u.enq (joinHead r h) q' := by
        cases a with
        | tau =>
          rcases htr with ⟨u, hu, hs, ha, hd, hsq⟩
          exact ⟨u, hu, hs, by rw [ha]; rfl, hd, hsq⟩
        | act b =>
          rcases htr with ⟨x, rfl, u, hu, hs, ha, hd, hsq⟩
          exact ⟨u, hu, hs, by rw [ha]; rfl, hd, hsq⟩
      obtain ⟨u, hu, rfl, rfl, rfl, hsq⟩ := htr'
      have hguard : (∀ c d,
            mapExtAct (C := QueuePort.{v}) (D := Option D) u.act ≠ .act (.comm c d)) ∧
          (∀ d, mapExtAct (C := QueuePort.{v}) (D := Option D) u.act ≠ .act (.send .i d) ∧
            mapExtAct (C := QueuePort.{v}) (D := Option D) u.act ≠ .act (.recv .i d)) ∧
          (∀ d, mapExtAct (C := QueuePort.{v}) (D := Option D) u.act ≠ .act (.send .o d) ∧
            mapExtAct (C := QueuePort.{v}) (D := Option D) u.act ≠ .act (.recv .o d)) := by
        cases u.act <;> refine ⟨(fun _ _ h' ↦ by cases h'),
          (fun _ ↦ ⟨(fun h' ↦ by cases h'), (fun h' ↦ by cases h')⟩),
          (fun _ ↦ ⟨(fun h' ↦ by cases h'), (fun h' ↦ by cases h')⟩)⟩
      rcases hNF u hu with ⟨hhead, d, henq⟩ | ⟨henq, hhead | ⟨d, hhead⟩⟩
      · -- Enqueue `a[*/d]`
        rw [hhead, henq, stepQueue_any_iff] at hsq
        cases h with
        | none =>
          have hr : r = [] := hnil rfl; subst hr
          simp only [joinHead, List.singleton_append] at hsq; subst hsq
          have hm : (mapExtAct u.act, .main ⟨u.dst⟩ (some ⟨d⟩)) ∈
              regEdges (.main ⟨u.src⟩ none) := by
            simp only [regEdges, List.mem_append, List.mem_filterMap]
            exact Or.inr ⟨u, (htr_mem u).mpr hu, by simp [hhead, henq]⟩
          refine ⟨wrap (.main ⟨u.dst⟩ (some ⟨d⟩)) qE, ?_,
            Or.inl ⟨[], some d, qE, rfl, (fun h' ↦ by cases h'), rfl, hQ⟩⟩
          exact .abstrOther (.encap (.encap (.parL ((hRegStep _ _ _).mpr ⟨_, hm, rfl⟩))
            hguard.2.2) hguard.2.1) hguard.1
        | some e =>
          simp only [joinHead, List.singleton_append, ← List.cons_append] at hsq; subst hsq
          have hm : (mapExtAct u.act, .enq ⟨u.dst⟩ ⟨e⟩ ⟨d⟩) ∈
              regEdges (.main ⟨u.src⟩ (some ⟨e⟩)) := by
            simp only [regEdges, List.mem_append, List.mem_filterMap]
            exact Or.inl ⟨u, (htr_mem u).mpr hu, by simp [hhead, henq]⟩
          refine ⟨wrap (.enq ⟨u.dst⟩ ⟨e⟩ ⟨d⟩) qE, ?_,
            Or.inr (Or.inl ⟨r, e, d, qE, rfl, rfl, hQ⟩)⟩
          exact .abstrOther (.encap (.encap (.parL ((hRegStep _ _ _).mpr ⟨_, hm, rfl⟩))
            hguard.2.2) hguard.2.1) hguard.1
      · -- Empty test `a[ε/ε]`
        rw [hhead, henq] at hsq; rcases hsq with ⟨hq0, rfl⟩
        cases h with
        | none =>
          have hm : (mapExtAct u.act, .main ⟨u.dst⟩ none) ∈ regEdges (.main ⟨u.src⟩ none) := by
            simp only [regEdges, List.mem_append, List.mem_filterMap]
            exact Or.inl ⟨u, (htr_mem u).mpr hu, by simp [hhead, henq]⟩
          refine ⟨wrap (.main ⟨u.dst⟩ none) qE, ?_,
            Or.inl ⟨[], none, qE, rfl, fun _ ↦ rfl, rfl, by simpa [hnil rfl] using hQ⟩⟩
          exact .abstrOther (.encap (.encap (.parL ((hRegStep _ _ _).mpr ⟨_, hm, rfl⟩))
            hguard.2.2) hguard.2.1) hguard.1
        | some e => simp [joinHead] at hq0
      · -- Dequeue `a[d/ε]`
        rw [hhead, henq] at hsq; rcases hsq with ⟨ζ, hq0, hζeq⟩; subst hζeq
        cases h with
        | none => simp [joinHead] at hq0
        | some e =>
          simp only [joinHead] at hq0
          have he : e = d := (List.cons.inj (List.append_inj_right' hq0 rfl)).1
          have hζ : r = q' := List.append_inj_left' hq0 rfl
          subst he; subst hζ
          have hm : (mapExtAct u.act, .deqPush ⟨u.dst⟩) ∈
              regEdges (.main ⟨u.src⟩ (some ⟨e⟩)) := by
            simp only [regEdges, List.mem_append, List.mem_filterMap]
            exact Or.inr ⟨u, (htr_mem u).mpr hu, by simp [hhead, henq]⟩
          refine ⟨wrap (.deqPush ⟨u.dst⟩) qE, ?_,
            Or.inr (Or.inr (Or.inl ⟨qE, rfl, hQ⟩))⟩
          exact .abstrOther (.encap (.encap (.parL ((hRegStep _ _ _).mpr ⟨_, hm, rfl⟩))
            hguard.2.2) hguard.2.1) hguard.1
    · -- hsync_bwd
      rintro ⟨s, q⟩ _ ⟨r, h, qE, rfl, hnil, rfl, hQ⟩ a ex' hst
      rcases hWrapStep hQ hst with
        ⟨rfl, qE', rfl, hQ'⟩ | ⟨r', hm, _, _, _, rfl⟩ |
        ⟨rfl, r', d, qE', hm, rfl, _⟩ | ⟨rfl, r', d, ql', qE', hm, _, rfl, _⟩ |
        ⟨rfl, r', qE', hm, rfl, _⟩
      · exact Or.inr ⟨rfl, Or.inl ⟨r, h, qE', rfl, hnil, rfl, hQ'⟩⟩
      · -- Main state step from `regEdges`
        have hlift : ∀ {u : QATransition Q.State A Q.Data} {q'},
            u ∈ Q.transitions → u.src = s → stepQueue u.head u.enq (joinHead r h) q' →
            (Q.toProcessGraph.mapAct (BCPAct.ext (C := QueuePort.{v}) (D := Option D))).lts.Tr
              (s, joinHead r h) (mapExtAct u.act) (u.dst, q') := by
          intro u q' hu hs hsq
          cases ha : u.act with
          | tau => exact ⟨u, hu, hs, ha, rfl, hsq⟩
          | act x => exact ⟨x, rfl, u, hu, hs, ha, rfl, hsq⟩
        cases h with
        | none =>
          have hr : r = [] := hnil rfl; subst hr
          simp only [regEdges, Option.map_none, List.mem_append, List.mem_filterMap] at hm
          rcases hm with ⟨u, hu, hcond⟩ | ⟨u, hu, hcond⟩
          · split_ifs at hcond with h1
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hcond)
            refine Or.inl ⟨(u.dst, []),
              hlift ((htr_mem u).mp hu) h1.1
                (by simp [h1.2.1, h1.2.2, stepQueue_empty_iff, joinHead]),
              Or.inl ⟨[], none, qE, rfl, fun _ ↦ rfl, rfl, hQ⟩⟩
          · cases hh : u.head with
            | empty | elem _ => rw [hh] at hcond; cases hcond
            | any =>
              cases he : u.enq with
              | nil => rw [hh, he] at hcond; cases hcond
              | cons d rest =>
                cases rest with
                | cons _ _ => rw [hh, he] at hcond; cases hcond
                | nil =>
                  rw [hh, he] at hcond; dsimp only at hcond
                  split_ifs at hcond with h1
                  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hcond)
                  refine Or.inl ⟨(u.dst, [d]),
                    hlift ((htr_mem u).mp hu) h1 (by simp [hh, he, stepQueue_any_iff, joinHead]),
                    Or.inl ⟨[], some d, qE, rfl, (fun h' ↦ by cases h'), rfl, hQ⟩⟩
        | some e =>
          simp only [regEdges, Option.map_some, List.mem_append, List.mem_filterMap] at hm
          rcases hm with ⟨u, hu, hcond⟩ | ⟨u, hu, hcond⟩
          · cases hh : u.head with
            | empty | elem _ => rw [hh] at hcond; cases hcond
            | any =>
              cases he : u.enq with
              | nil => rw [hh, he] at hcond; cases hcond
              | cons d rest =>
                cases rest with
                | cons _ _ => rw [hh, he] at hcond; cases hcond
                | nil =>
                  rw [hh, he] at hcond; dsimp only at hcond
                  split_ifs at hcond with h1
                  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hcond)
                  refine Or.inl ⟨(u.dst, (d :: r) ++ [e]),
                    hlift ((htr_mem u).mp hu) h1 (by simp [hh, he, stepQueue_any_iff, joinHead]),
                    Or.inr (Or.inl ⟨r, e, d, qE, rfl, rfl, hQ⟩)⟩
          · split_ifs at hcond with h1
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hcond)
            refine Or.inl ⟨(u.dst, r),
              hlift ((htr_mem u).mp hu) h1.1
                (by simp [h1.2.1, h1.2.2, stepQueue_elem_iff, joinHead]),
              Or.inr (Or.inr (Or.inl ⟨qE, rfl, hQ⟩))⟩
      · obtain ⟨a₀, ha₀⟩ := hMainAct hm; cases a₀ <;> cases ha₀
      · obtain ⟨a₀, ha₀⟩ := hMainAct hm; cases a₀ <;> cases ha₀
      · obtain ⟨a₀, ha₀⟩ := hMainAct hm; cases a₀ <;> cases ha₀
    · -- hsync_term
      rintro ⟨s, q⟩ _ ⟨r, h, qE, rfl, _, rfl, hQ⟩
      constructor
      · intro hf
        have hfs : Q.final s := hf
        refine .abstr (.encap (.encap (.par ((hRegTerm _).mpr ?_) (hQ.term hΓq))))
        cases h <;> simp [regFinal, hfs]
      · intro ht
        cases ht with
        | abstr ht1 => cases ht1 with
          | encap ht2 => cases ht2 with
            | encap ht3 => cases ht3 with
              | par hL _ =>
                have hf := (hRegTerm _).mp hL
                change Q.final s
                cases h <;> simpa [regFinal] using hf
    · -- htrans_not_term
      rintro ⟨s, q⟩ _ ht hterm
      have extractL : ∀ {r qE}, BCPTerm Γ (wrap r qE) → regFinal r = true := by
        intro r qE htm
        cases htm with | abstr h1 => cases h1 with | encap h2 => cases h2 with
          | encap h3 => cases h3 with | par hL _ => exact (hRegTerm r).mp hL
      rcases ht with ⟨_, _, _, _, _, rfl, _⟩ | ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩ |
        ⟨_, _, _, _, _, rfl, _⟩ | ⟨_, _, _, _, _, _, rfl, _⟩ <;>
        have h := extractL hterm <;> cases h
    · -- htrans_bwd
      rintro ⟨s, q⟩ _ ht a ex' hst
      rcases ht with ⟨r, e, d, qE, rfl, rfl, hQ⟩ | ⟨qE, rfl, hQ⟩ | ⟨qE, rfl, hQ⟩ |
        ⟨l₁, l₂, e, qE, rfl, rfl, hQ⟩ | ⟨l₁, l₂, e, x, qE, rfl, rfl, hQ⟩
      · -- enq
        rcases hWrapStep hQ hst with
          ⟨rfl, qE', rfl, hQ'⟩ | ⟨r', hm, _, hi, _, _⟩ | ⟨rfl, r', d', qE', hm, rfl, hQ'⟩ |
          ⟨rfl, r', _, _, _, hm, _, _, _⟩ | ⟨rfl, r', _, hm, _, _⟩
        · exact ⟨rfl, Or.inr (Or.inl ⟨r, e, d, qE', rfl, rfl, hQ'⟩)⟩
        · simp only [regEdges, List.mem_singleton, Prod.mk.injEq] at hm
          exact absurd hm.1 (hi _).1
        · simp only [regEdges, List.mem_singleton, Prod.mk.injEq, ActTau.act.injEq,
            BCPAct.send.injEq, Option.some.injEq, true_and] at hm
          rcases hm with ⟨rfl, rfl⟩
          exact ⟨rfl, Or.inl ⟨d :: r, some e, qE', rfl, (fun h' ↦ by cases h'), rfl, hQ'⟩⟩
        · simp [regEdges] at hm
        · simp [regEdges] at hm
      · -- deqPush
        rcases hWrapStep hQ hst with
          ⟨rfl, qE', rfl, hQ'⟩ | ⟨r', hm, _, hi, _, _⟩ | ⟨rfl, r', d', qE', hm, rfl, hQ'⟩ |
          ⟨rfl, r', _, _, _, hm, _, _, _⟩ | ⟨rfl, r', _, hm, _, _⟩
        · exact ⟨rfl, Or.inr (Or.inr (Or.inl ⟨qE', rfl, hQ'⟩))⟩
        · simp only [regEdges, List.mem_singleton, Prod.mk.injEq] at hm
          exact absurd hm.1 (hi _).1
        · simp only [regEdges, List.mem_singleton, Prod.mk.injEq, ActTau.act.injEq,
            BCPAct.send.injEq, Option.some.injEq, true_and] at hm
          rcases hm with ⟨rfl, rfl⟩
          exact ⟨rfl, Or.inr (Or.inr (Or.inr (Or.inl ⟨qE', rfl, hQ'⟩)))⟩
        · simp [regEdges] at hm
        · simp [regEdges] at hm
      · -- deqPeek
        rcases hWrapStep hQ hst with
          ⟨rfl, qE', rfl, hQ'⟩ | ⟨r', hm, _, _, ho, _⟩ | ⟨rfl, r', _, _, hm, _, _⟩ |
          ⟨rfl, r', d', ql', qE', hm, hql, rfl, hQ'⟩ | ⟨rfl, r', _, hm, _, _⟩
        · exact ⟨rfl, Or.inr (Or.inr (Or.inr (Or.inl ⟨qE', rfl, hQ'⟩)))⟩
        · simp only [regEdges, List.mem_cons, List.mem_map, Prod.mk.injEq] at hm
          rcases hm with ⟨ha, _⟩ | ⟨_, _, ha, _⟩
          · exact absurd ha (ho _).2
          · exact absurd ha.symm (ho _).2
        · simp [regEdges] at hm
        · simp only [regEdges, List.mem_cons, List.mem_map, Prod.mk.injEq] at hm
          rcases hm with ⟨hc, rfl⟩ | ⟨⟨e⟩, _, hc, rfl⟩
          · cases Option.some.inj (BCPAct.recv.inj (ActTau.act.inj hc)).2
            obtain ⟨rfl, rfl⟩ := list_eq_append_none_of_cons (f := ULift.up) hql
            exact ⟨rfl, Or.inl ⟨[], none, qE', rfl, fun _ ↦ rfl, rfl, hQ'⟩⟩
          · cases Option.some.inj (BCPAct.recv.inj (ActTau.act.inj hc)).2
            obtain ⟨r', rfl, rfl⟩ :=
              list_eq_append_some_of_cons (f := ULift.up) ULift.up_injective hql
            exact ⟨rfl, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
              ⟨r', [], e, qE', by simp, rfl, by simpa using hQ'⟩))))⟩
        · simp only [regEdges, List.mem_cons, List.mem_map, Prod.mk.injEq] at hm
          rcases hm with ⟨hc, _⟩ | ⟨_, _, hc, _⟩ <;> cases hc
      · -- deqRot
        rcases hWrapStep hQ hst with
          ⟨rfl, qE', rfl, hQ'⟩ | ⟨r', hm, _, _, ho, _⟩ | ⟨rfl, r', _, _, hm, _, _⟩ |
          ⟨rfl, r', d', ql', qE', hm, hql, rfl, hQ'⟩ | ⟨rfl, r', _, hm, _, _⟩
        · exact ⟨rfl, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨l₁, l₂, e, qE', rfl, rfl, hQ'⟩))))⟩
        · simp only [regEdges, List.mem_cons, List.mem_map, Prod.mk.injEq] at hm
          rcases hm with ⟨ha, _⟩ | ⟨_, _, ha, _⟩
          · exact absurd ha (ho _).2
          · exact absurd ha.symm (ho _).2
        · simp [regEdges] at hm
        · simp only [regEdges, List.mem_cons, List.mem_map, Prod.mk.injEq] at hm
          rcases hm with ⟨hc, rfl⟩ | ⟨⟨x⟩, _, hc, rfl⟩
          · cases Option.some.inj (BCPAct.recv.inj (ActTau.act.inj hc)).2
            obtain ⟨rfl, rfl⟩ := list_rot_eq_append_none (f := ULift.up) hql
            exact ⟨rfl, Or.inl ⟨l₂, some e, qE', by simp [joinHead],
              (fun h' ↦ by cases h'), rfl, hQ'⟩⟩
          · cases Option.some.inj (BCPAct.recv.inj (ActTau.act.inj hc)).2
            obtain ⟨l₁', rfl, rfl⟩ :=
              list_rot_eq_append_some (f := ULift.up) ULift.up_injective hql
            exact ⟨rfl, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
              ⟨l₁', l₂, e, x, qE', by simp [List.append_assoc], rfl, hQ'⟩))))⟩
        · simp only [regEdges, List.mem_cons, List.mem_map, Prod.mk.injEq] at hm
          rcases hm with ⟨hc, _⟩ | ⟨_, _, hc, _⟩ <;> cases hc
      · -- deqRotPut
        rcases hWrapStep hQ hst with
          ⟨rfl, qE', rfl, hQ'⟩ | ⟨r', hm, _, hi, _, _⟩ | ⟨rfl, r', d', qE', hm, rfl, hQ'⟩ |
          ⟨rfl, r', _, _, _, hm, _, _, _⟩ | ⟨rfl, r', _, hm, _, _⟩
        · exact ⟨rfl, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
            ⟨l₁, l₂, e, x, qE', rfl, rfl, hQ'⟩))))⟩
        · simp only [regEdges, List.mem_singleton, Prod.mk.injEq] at hm
          exact absurd hm.1 (hi _).1
        · simp only [regEdges, List.mem_singleton, Prod.mk.injEq, ActTau.act.injEq,
            BCPAct.send.injEq, Option.some.injEq, true_and] at hm
          rcases hm with ⟨rfl, rfl⟩
          exact ⟨rfl, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
            ⟨l₁, x :: l₂, e, qE', by simp [List.append_assoc], rfl,
              by simpa [List.append_assoc] using hQ'⟩))))⟩
        · simp [regEdges] at hm
        · simp [regEdges] at hm
    · -- htrans_conv
      have hcommI : ∀ {r r' d qE qE'},
          (.act (.send .i (some d)), r') ∈ regEdges r →
          BCPStep Γ qE (.act (.recv .i (some d))) qE' →
          BCPStep Γ (wrap r qE) .tau (wrap r' qE') := fun hm hq ↦
        .abstrComm (.encap (.encap (.commLR ((hRegStep _ _ _).mpr ⟨_, hm, rfl⟩) hq)
          fun _ ↦ ⟨(fun h ↦ by cases h), (fun h ↦ by cases h)⟩)
          fun _ ↦ ⟨(fun h ↦ by cases h), (fun h ↦ by cases h)⟩)
      have hcommO : ∀ {r r' d qE qE'},
          (.act (.recv .o (some d)), r') ∈ regEdges r →
          BCPStep Γ qE (.act (.send .o (some d))) qE' →
          BCPStep Γ (wrap r qE) .tau (wrap r' qE') := fun hm hq ↦
        .abstrComm (.encap (.encap (.commRL ((hRegStep _ _ _).mpr ⟨_, hm, rfl⟩) hq)
          fun _ ↦ ⟨(fun h ↦ by cases h), (fun h ↦ by cases h)⟩)
          fun _ ↦ ⟨(fun h ↦ by cases h), (fun h ↦ by cases h)⟩)
      have hRotConv : ∀ (s : Q.State) (e : Q.Data) (l₁ l₂ : List Q.Data) qE,
          QueueExpr Sum.inr true .i .o (l₂.map sD ++ [none] ++ l₁.map sD) qE →
          ∃ ex', (Γ.toProcessGraph sysInit).lts.TauSteps (wrap (.deqRot ⟨s⟩ ⟨e⟩) qE) ex' ∧
            Sync (s, (l₁ ++ l₂) ++ [e]) ex' := by
        intro s e l₁
        induction l₁ using List.reverseRecOn with
        | nil =>
          intro l₂ qE hQ
          obtain ⟨qE₁, qE', hτ, hout, hQ'⟩ :=
            hQ.step_send_tau hΓq (p₀ := sysInit) (q' := l₂.map sD) (d := none) (by simp)
          refine ⟨wrap (.main ⟨s⟩ (some ⟨e⟩)) qE',
            (tauSteps_wrapR (p₀ := sysInit) hτ).tail _
              (hcommO (by simp [regEdges]) hout),
            ⟨l₂, some e, qE', by simp [joinHead], (fun h' ↦ by cases h'), rfl, hQ'⟩⟩
        | append_singleton l₁' x ih =>
          intro l₂ qE hQ
          obtain ⟨qE₁, qE₂, hτ1, hout, hQ₂⟩ :=
            hQ.step_send_tau hΓq (p₀ := sysInit)
              (q' := l₂.map sD ++ [none] ++ l₁'.map sD) (d := some ⟨x⟩)
              (by simp [List.map_append, List.append_assoc, sD])
          have hstep1 : BCPStep Γ (wrap (.deqRot ⟨s⟩ ⟨e⟩) qE₁) .tau
              (wrap (.deqRotPut ⟨s⟩ ⟨e⟩ ⟨x⟩) qE₂) :=
            hcommO (by
              simp only [regEdges, List.mem_cons, List.mem_map]
              exact Or.inr ⟨ULift.up x, mem_finElems (ULift.up x), rfl⟩) hout
          obtain ⟨qE₃, hin, hQ₃⟩ := hQ₂.step_recv hΓq (some ⟨x⟩)
          have hstep2 : BCPStep Γ (wrap (.deqRotPut ⟨s⟩ ⟨e⟩ ⟨x⟩) qE₂) .tau
              (wrap (.deqRot ⟨s⟩ ⟨e⟩) qE₃) :=
            hcommI (by simp [regEdges]) hin
          obtain ⟨ex', hrest, hsync⟩ := ih (x :: l₂) qE₃ (by simpa [List.append_assoc] using hQ₃)
          refine ⟨ex', (((tauSteps_wrapR (p₀ := sysInit) hτ1).tail _ hstep1).tail _ hstep2).trans _
            hrest, by simpa [List.append_assoc] using hsync⟩
      have hPeekConv : ∀ (s : Q.State) (q : List Q.Data) qE,
          QueueExpr Sum.inr true .i .o (none :: q.map sD) qE →
          ∃ ex', (Γ.toProcessGraph sysInit).lts.TauSteps (wrap (.deqPeek ⟨s⟩) qE) ex' ∧
            Sync (s, q) ex' := by
        intro s q qE hQ
        cases q using List.reverseRecOn with
        | nil =>
          obtain ⟨qE₁, qE', hτ, hout, hQ'⟩ :=
            hQ.step_send_tau hΓq (p₀ := sysInit) (q' := []) (d := none) rfl
          refine ⟨wrap (.main ⟨s⟩ none) qE',
            (tauSteps_wrapR (p₀ := sysInit) hτ).tail _ (hcommO (by simp [regEdges]) hout),
            ⟨[], none, qE', rfl, fun _ ↦ rfl, rfl, hQ'⟩⟩
        | append_singleton r' e =>
          obtain ⟨qE₁, qE₂, hτ1, hout, hQ₂⟩ :=
            hQ.step_send_tau hΓq (p₀ := sysInit) (q' := none :: r'.map sD) (d := some ⟨e⟩)
              (by simp [List.map_append, sD])
          have hstep1 : BCPStep Γ (wrap (.deqPeek ⟨s⟩) qE₁) .tau (wrap (.deqRot ⟨s⟩ ⟨e⟩) qE₂) :=
            hcommO (by
              simp only [regEdges, List.mem_cons, List.mem_map]
              exact Or.inr ⟨ULift.up e, mem_finElems (ULift.up e), rfl⟩) hout
          obtain ⟨ex', hrest, hsync⟩ := hRotConv s e r' [] qE₂ (by simpa using hQ₂)
          exact ⟨ex', ((tauSteps_wrapR (p₀ := sysInit) hτ1).tail _ hstep1).trans _ hrest,
            by simpa using hsync⟩
      rintro ⟨s, q⟩ _ ht
      rcases ht with ⟨r, e, d, qE, rfl, rfl, hQ⟩ | ⟨qE, rfl, hQ⟩ | ⟨qE, rfl, hQ⟩ |
        ⟨l₁, l₂, e, qE, rfl, rfl, hQ⟩ | ⟨l₁, l₂, e, x, qE, rfl, rfl, hQ⟩
      · -- enq
        obtain ⟨qE', hin, hQ'⟩ := hQ.step_recv hΓq (some ⟨d⟩)
        exact ⟨wrap (.main ⟨s⟩ (some ⟨e⟩)) qE',
          .single _ (hcommI (by simp [regEdges]) hin),
          ⟨d :: r, some e, qE', rfl, (fun h' ↦ by cases h'), rfl, hQ'⟩⟩
      · -- deqPush
        obtain ⟨qE', hin, hQ'⟩ := hQ.step_recv hΓq none
        obtain ⟨ex', hrest, hsync⟩ := hPeekConv s q qE' hQ'
        exact ⟨ex', hrest.head _ (hcommI (by simp [regEdges]) hin), hsync⟩
      · -- deqPeek
        exact hPeekConv s q qE hQ
      · -- deqRot
        exact hRotConv s e l₁ l₂ qE hQ
      · -- deqRotPut
        obtain ⟨qE', hin, hQ'⟩ := hQ.step_recv hΓq (some ⟨x⟩)
        obtain ⟨ex', hrest, hsync⟩ :=
          hRotConv s e l₁ (x :: l₂) qE' (by simpa [List.append_assoc] using hQ')
        exact ⟨ex', hrest.head _ (hcommI (by simp [regEdges]) hin),
          by simpa [List.append_assoc] using hsync⟩
  exact ⟨D, X, inferInstance, inferInstance, Γ, qInit, hΓq, hReg,
    (ProcessGraph.BranchingBisim.mapAct BCPAct.ext hGQ).trans hBisimQ⟩

/-- Converse of Theorem 5 (`main.tex:965`): any `BCP_τ` expression of the form
`τ_𝒞(∂_i(∂_o(q ∥ Q^{io})))` over a finite recursive specification is executable. -/
theorem regular_comm_queue_isExecutable {Ext D X : Type u}
    [Finite Ext] [Finite D] [Finite X]
    (Γ : BCPSpec Ext QueuePort.{u} (Option D) (X ⊕ QueueVar.{u}))
    (q : BCPExpr Ext QueuePort.{u} (Option D) (X ⊕ QueueVar.{u})) :
    IsExecutable
      (Γ.toProcessGraph (.abstr (.encap .i (.encap .o (.par q (.var (.inr .io))))))) :=
  bcp_isExecutable ⟨.send .i none⟩ Γ
    (.abstr (.encap .i (.encap .o (.par q (.var (.inr .io))))))

end Theorem5

/-! ## Theorem 4 (Part 2 and full characterization) -/

/-- Theorem 4 (Part 2, `main.tex:924-926`): For every executable process `G`, there exists a finite
`BCP_τ` recursive specification `Γ` and expression `p` whose process is branching bisimilar to
`G` (embedded via `BCPAct.ext`). -/
theorem executable_exists_bcp {A : Type v} (G : ProcessGraph.{u, v} A) (hG : IsExecutable G) :
    ∃ (C D X : Type v) (_ : Finite C) (_ : Finite D) (_ : Finite X)
      (Γ : BCPSpec A C D X) (p : BCPExpr A C D X),
      (G.mapAct BCPAct.ext).BranchingBisim (Γ.toProcessGraph p) := by
  obtain ⟨D, X, _, _, Γ, q, _, _, hbb⟩ := executable_regular_comm_queue G hG
  exact ⟨QueuePort.{v}, Option D, X ⊕ QueueVar.{v}, inferInstance, inferInstance, inferInstance,
    Γ, .abstr (.encap .i (.encap .o (.par q (.var (.inr .io))))), hbb⟩

/-- Pulling back executability along the injective embedding `BCPAct.ext`. -/
private theorem isExecutable_of_mapAct_ext {A C D : Type v} [Finite A] [Nonempty A]
    {G : ProcessGraph.{u, v} A} (h : IsExecutable (G.mapAct (BCPAct.ext (C := C) (D := D)))) :
    IsExecutable G := by
  classical
  obtain ⟨M, hbb⟩ := h
  obtain ⟨R, hR, hinit⟩ := hbb.exists_het
  let keepTr : Set (RTMTransition M.State (BCPAct A C D) M.Data) :=
    { u ∈ M.transitions | u.act = .tau ∨ ∃ a : A, u.act = .act (.ext a) }
  let projAct : ActTau (BCPAct A C D) → ActTau A
    | .tau => .tau
    | .act (.ext a) => .act a
    | .act _ => .tau
  let projTr : RTMTransition M.State (BCPAct A C D) M.Data → RTMTransition M.State A M.Data :=
    fun u ↦ ⟨u.src, projAct u.act, u.read, u.write, u.dir, u.dst⟩
  let M' : ReactiveTuringMachine.{0, v} A :=
    { State := M.State
      Data := M.Data
      stateFinite := M.stateFinite
      stateNonempty := M.stateNonempty
      actFinite := inferInstance
      actNonempty := inferInstance
      dataFinite := M.dataFinite
      dataNonempty := M.dataNonempty
      transitions := projTr '' keepTr
      init := M.init
      final := M.final }
  have htau_M' : ∀ {s₂ t}, M.toProcessGraph.lts.TauSteps s₂ t →
      M'.toProcessGraph.lts.TauSteps s₂ t := fun hτ ↦
    TermLTS.TauSteps.rec_tail M.toProcessGraph.lts
      (motive := fun s t ↦ M'.toProcessGraph.lts.TauSteps s t)
      (fun s ↦ TermLTS.TauSteps.refl _ _)
      (fun _ hstep ih ↦ by
        obtain ⟨u, hu, hsrc, hact, hdst, hhd, htp⟩ := hstep
        exact ih.tail _ ⟨projTr u, ⟨u, ⟨hu, Or.inl hact⟩, rfl⟩, hsrc,
          by simp [projTr, hact, projAct], hdst, hhd, htp⟩)
      hτ
  have htau_G : ∀ {s₁ t}, (G.mapAct (BCPAct.ext (C := C) (D := D))).lts.TauSteps s₁ t →
      G.lts.TauSteps s₁ t := fun hτ ↦
    TermLTS.TauSteps.rec_tail (G.mapAct (BCPAct.ext (C := C) (D := D))).lts
      (motive := fun s t ↦ G.lts.TauSteps s t)
      (fun s ↦ TermLTS.TauSteps.refl _ _)
      (fun _ hstep ih ↦ ih.tail _ hstep)
      hτ
  refine ⟨M', ProcessGraph.BranchingBisim.of_het (R := R) ⟨?_, ?_, ?_, ?_⟩ hinit⟩
  · -- fwd_tr
    intro s₁ s₂ hs a s₁' htr
    have htrMap : (G.mapAct (BCPAct.ext (C := C) (D := D))).lts.Tr s₁ (mapExtAct a) s₁' := by
      cases a with
      | tau => exact htr
      | act x => exact ⟨x, rfl, htr⟩
    obtain ⟨s₂', s₂'', hs₂'', hopt, h1, h2⟩ := hR.fwd_tr hs (mapExtAct a) s₁' htrMap
    refine ⟨s₂', s₂'', htau_M' hs₂'', ?_, h1, h2⟩
    rcases (TermLTS.optStep_iff _).mp hopt with hstep | ⟨heq, rfl⟩
    · rcases hstep with ⟨u, hu, hsrc, hact, hdst, hhd, htp⟩
      have hkeep : u ∈ keepTr := by
        cases a with
        | tau => exact ⟨hu, Or.inl hact⟩
        | act x => exact ⟨hu, Or.inr ⟨x, hact⟩⟩
      have hpa : projAct u.act = a := by
        cases a <;> simp [hact, mapExtAct, projAct]
      exact .of_tr _ ⟨projTr u, ⟨u, hkeep, rfl⟩, hsrc, hpa, hdst, hhd, htp⟩
    · cases a with
      | tau => exact .refl_tau _ _
      | act _ => cases heq
  · -- bwd_tr
    rintro s₁ s₂ hs a s₂' ⟨_, ⟨u, ⟨hu, hkind⟩, rfl⟩, hsrc, hact, hdst, hhd, htp⟩
    have hact_eq : u.act = mapExtAct a := by
      dsimp only [projTr] at hact
      rcases hkind with hτ | ⟨b, hb⟩
      · rw [hτ] at hact; cases hact; exact hτ
      · rw [hb] at hact; cases hact; exact hb
    have hstepM : M.toProcessGraph.lts.Tr s₂ (mapExtAct a) s₂' :=
      ⟨u, hu, hsrc, hact_eq, hdst, hhd, htp⟩
    obtain ⟨s₁', s₁'', hs₁'', hopt, h1, h2⟩ := hR.bwd_tr hs (mapExtAct a) s₂' hstepM
    refine ⟨s₁', s₁'', htau_G hs₁'', ?_, h1, h2⟩
    rcases (TermLTS.optStep_iff _).mp hopt with hstep | ⟨heq, rfl⟩
    · cases a with
      | tau => exact .of_tr _ hstep
      | act x =>
        rcases hstep with ⟨y, hy, htr⟩
        cases BCPAct.ext.inj hy
        exact .of_tr _ htr
    · cases a with
      | tau => exact .refl_tau _ _
      | act _ => cases heq
  · -- fwd_term
    intro s₁ s₂ hs ht
    obtain ⟨s₂', hs₂', ht₂⟩ := hR.fwd_term hs ht
    exact ⟨s₂', htau_M' hs₂', ht₂⟩
  · -- bwd_term
    intro s₁ s₂ hs ht
    obtain ⟨s₁', hs₁', ht₁⟩ := hR.bwd_term hs ht
    exact ⟨s₁', htau_G hs₁', ht₁⟩

/-- Full Theorem 4 (`main.tex:924-926`): A process `G` over a finite non-empty alphabet `A` is
executable if and only if its embedding `G.mapAct BCPAct.ext` is branching bisimilar to the
process of some `BCP_τ` expression over a finite recursive specification with standard
communication. -/
theorem isExecutable_iff_bcp {A : Type v} [Finite A] [Nonempty A]
    (G : ProcessGraph.{u, v} A) :
    IsExecutable G ↔
      ∃ (C D X : Type v) (_ : Finite C) (_ : Finite D) (_ : Finite X)
        (Γ : BCPSpec A C D X) (p : BCPExpr A C D X),
        (G.mapAct BCPAct.ext).BranchingBisim (Γ.toProcessGraph p) := by
  constructor
  · exact executable_exists_bcp G
  · rintro ⟨C, D, X, _, _, _, Γ, p, hbb⟩
    exact isExecutable_of_mapAct_ext
      (IsExecutable.of_branchingBisim hbb (bcp_isExecutable ⟨.ext (Classical.arbitrary A)⟩ Γ p))

/-! ## Unconditional non-degenerate non-vacuity witnesses -/

/-- Non-vacuity witness: Example 1's queue automaton `wwQueueAutomaton` is executable, satisfies
Theorem 5 (regular control communicating with `Q^{io}`), and admits a finite `BCP_τ`
specification (Theorem 4). -/
theorem nonvacuity_wwQueueAutomaton :
    IsExecutable wwQueueAutomaton.toProcessGraph ∧
    (∃ (D X : Type) (_ : Finite D) (_ : Finite X)
      (Γ : BCPSpec Bool QueuePort.{0} (Option D) (X ⊕ QueueVar.{0}))
      (q : BCPExpr Bool QueuePort.{0} (Option D) (X ⊕ QueueVar.{0})),
      (∀ v, Γ (.inr v) = queueEqOf Sum.inr v) ∧
      (Γ.toProcessGraph q).IsRegular ∧
      (wwQueueAutomaton.toProcessGraph.mapAct BCPAct.ext).BranchingBisim
        (Γ.toProcessGraph (.abstr (.encap .i (.encap .o (.par q (.var (.inr .io)))))))) := by
  have hExec : IsExecutable wwQueueAutomaton.toProcessGraph :=
    (isExecutable_iff_isQueueAutomatonProcess _).mpr ⟨wwQueueAutomaton, .refl _⟩
  exact ⟨hExec, executable_regular_comm_queue _ hExec⟩

/-- Non-vacuity witness: Example 6's `queueBCPSpec Bool Bool` satisfies `bcp_isExecutable`,
`regular_comm_queue_isExecutable`, and the counterexample
`example6_queueSpec_not_branchingBisim_example3`. -/
theorem nonvacuity_example6_bool :
    IsExecutable ((queueBCPSpec Bool Bool).toProcessGraph (.var .io)) ∧
    ¬ ((queueBCPSpec Bool Bool).toProcessGraph (.var .io)).BranchingBisim
        ((fifoQueueAlwaysTerm Bool).toProcessGraph.mapAct ioToBCPAct) :=
  ⟨bcp_isExecutable ⟨.send .i none⟩ (queueBCPSpec Bool Bool) (.var .io),
   (example6_queueSpec_not_branchingBisim_example3 Bool Bool).1⟩

end Papers.arxiv_2502_08345
