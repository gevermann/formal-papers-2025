module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: František Mráz, Friedrich Otto, "On
   Repetitive Finite Automata with Translucent Words", arXiv:2507.15315,
   https://arxiv.org/abs/2507.15315, DOI: https://doi.org/10.4204/EPTCS.422.5. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_15315.Defs

import Mathlib.Tactic.Linarith

/-!
# Repetitive Automata for `L_{2lin}`, `L_{2lin1}`, and `L_lin`

Formalizes the three Section 2 language-acceptance results of František Mráz and Friedrich Otto,
*On Repetitive Finite Automata with Translucent Words* (`arXiv:2507.15315`):

* `Papers.arxiv_2507_15315.propL2lin`: Lemma `PropL2lin` (`main.tex:471-473`), showing
  `L_{2lin} = { a^{2n} b^{2n} | n ≥ 1 } ∈ L(RDFAwtw)`.
* `Papers.arxiv_2507_15315.propL2n1lin`: Lemma `PropL2n1lin` (`main.tex:492-494`), showing
  `L_{2lin1} = { a^{2n+1} b^{2n+1} | n ≥ 0 } ∈ L(RDFAwtw)`.
* `Papers.arxiv_2507_15315.corLin`: Corollary `CorLin` (`main.tex:499-501`), showing
  `L_lin = { a^n b^n | n ≥ 1 } ∈ L(RNFAwtw)`.
-/

public section

namespace Papers.arxiv_2507_15315

open scoped Computability

/-! ### Prefix code helpers over `BinChar` -/

private theorem isPrefixCode_aa_bb : IsPrefixCode ({[.a, .a], [.b, .b]} : Language BinChar) := by
  rw [isPrefixCode_iff]
  refine ⟨by rintro u (rfl | rfl) <;> simp, ?_⟩
  rintro u (rfl | rfl) v (rfl | rfl) hp
  · rfl
  · cases hp with | intro t ht => simp at ht
  · cases hp with | intro t ht => simp at ht
  · rfl

private theorem isPrefixCode_aa_ab : IsPrefixCode ({[.a, .a], [.a, .b]} : Language BinChar) := by
  rw [isPrefixCode_iff]
  refine ⟨by rintro u (rfl | rfl) <;> simp, ?_⟩
  rintro u (rfl | rfl) v (rfl | rfl) hp
  · rfl
  · cases hp with | intro t ht => simp at ht
  · cases hp with | intro t ht => simp at ht
  · rfl

private theorem isPrefixCode_aa_ab_bb :
    IsPrefixCode ({[.a, .a], [.a, .b], [.b, .b]} : Language BinChar) := by
  rw [isPrefixCode_iff]
  refine ⟨by rintro u (rfl | rfl | rfl) <;> simp, ?_⟩
  rintro u (rfl | rfl | rfl) v (rfl | rfl | rfl) hp <;>
    first | rfl | (cases hp with | intro t ht => simp at ht)

private theorem replicate_even_mem_aa_bb (c : BinChar) (n : ℕ) :
    List.replicate (2 * n) c ∈ ({[.a, .a], [.b, .b]} : Language BinChar)∗ := by
  induction n with
  | zero => exact Language.nil_mem_kstar _
  | succ n ih =>
    rw [show 2 * (n + 1) = 2 + 2 * n by omega, List.replicate_add]
    cases c
    · exact append_mem_kstar (mem_kstar_of_mem (Or.inl rfl)) ih
    · exact append_mem_kstar (mem_kstar_of_mem (Or.inr rfl)) ih

private theorem replicate_even_a_mem_aa_ab (n : ℕ) :
    List.replicate (2 * n) .a ∈ ({[.a, .a], [.a, .b]} : Language BinChar)∗ := by
  induction n with
  | zero => exact Language.nil_mem_kstar _
  | succ n ih =>
    rw [show 2 * (n + 1) = 2 + 2 * n by omega, List.replicate_add]
    exact append_mem_kstar (mem_kstar_of_mem (Or.inl rfl)) ih

private theorem replicate_odd_a_b_mem_aa_ab (n : ℕ) :
    List.replicate (2 * n + 1) .a ++ [.b] ∈ ({[.a, .a], [.a, .b]} : Language BinChar)∗ := by
  rw [show 2 * n + 1 = 2 * n + 1 from rfl, List.replicate_add, List.append_assoc]
  exact append_mem_kstar (replicate_even_a_mem_aa_ab n) (mem_kstar_of_mem (Or.inr rfl))

private theorem replicate_even_a_mem_aa_ab_bb (n : ℕ) :
    List.replicate (2 * n) .a ∈ ({[.a, .a], [.a, .b], [.b, .b]} : Language BinChar)∗ := by
  induction n with
  | zero => exact Language.nil_mem_kstar _
  | succ n ih =>
    rw [show 2 * (n + 1) = 2 + 2 * n by omega, List.replicate_add]
    exact append_mem_kstar (mem_kstar_of_mem (Or.inl rfl)) ih

private theorem replicate_even_b_mem_aa_ab_bb (n : ℕ) :
    List.replicate (2 * n) .b ∈ ({[.a, .a], [.a, .b], [.b, .b]} : Language BinChar)∗ := by
  induction n with
  | zero => exact Language.nil_mem_kstar _
  | succ n ih =>
    rw [show 2 * (n + 1) = 2 + 2 * n by omega, List.replicate_add]
    exact append_mem_kstar (mem_kstar_of_mem (Or.inr (Or.inr rfl))) ih

/-- Any word in `{aa, bb}*` decomposes either as `a^{2n} b^{2m}` or as
`a^{2n} b^{2m} (a :: r)` with `m ≥ 1`, or starts with `b`. -/
private theorem classify_aa_bb_kstar :
    ∀ {w : List BinChar}, w ∈ ({[.a, .a], [.b, .b]} : Language BinChar)∗ →
      (∃ r, w = .b :: r) ∨
      (∃ n m, w = List.replicate (2 * n) .a ++ List.replicate (2 * m) .b) ∨
      (∃ n m r, 1 ≤ m ∧ w = List.replicate (2 * n) .a ++ List.replicate (2 * m) .b ++ .a :: r) := by
  intro w hw
  rw [Language.mem_kstar] at hw
  rcases hw with ⟨S, rfl, hS⟩
  induction S with
  | nil => exact Or.inr (Or.inl ⟨0, 0, rfl⟩)
  | cons x S' ih =>
    have hx : x = [.a, .a] ∨ x = [.b, .b] := hS x List.mem_cons_self
    have hS' : ∀ y ∈ S', y ∈ ({[.a, .a], [.b, .b]} : Language BinChar) :=
      fun y hy ↦ hS y (List.mem_cons_of_mem x hy)
    rcases hx with rfl | rfl
    · rcases ih hS' with ⟨r, hr⟩ | ⟨n, m, hm⟩ | ⟨n, m, r, hm, heq⟩
      · -- `S'.flatten = .b :: r`, which is in `{aa, bb}*`, so split its leading even `b`-run
        have hks : S'.flatten ∈ ({[.a, .a], [.b, .b]} : Language BinChar)∗ :=
          Language.join_mem_kstar hS'
        -- Actually better: separate `S'` into leading `[.b, .b]`s followed by the rest!
        have hb_split : ∀ (T : List (List BinChar)),
            (∀ y ∈ T, y = [.a, .a] ∨ y = [.b, .b]) →
            (∃ m, T.flatten = List.replicate (2 * m) .b) ∨
            (∃ m r, T.flatten = List.replicate (2 * m) .b ++ .a :: r) := by
          intro T
          induction T with
          | nil => intro _; exact Or.inl ⟨0, rfl⟩
          | cons y T' ihT =>
            intro hT
            rcases hT y List.mem_cons_self with rfl | rfl
            · exact Or.inr ⟨0, .a :: T'.flatten, by simp⟩
            · rcases ihT (fun z hz ↦ hT z (List.mem_cons_of_mem _ hz)) with
                ⟨m, hm'⟩ | ⟨m, r', hr'⟩
              · exact Or.inl ⟨m + 1, by
                  rw [List.flatten_cons, hm', show 2 * (m + 1) = 2 + 2 * m by omega,
                    List.replicate_add]; rfl⟩
              · exact Or.inr ⟨m + 1, r', by
                  rw [List.flatten_cons, hr', show 2 * (m + 1) = 2 + 2 * m by omega,
                    List.replicate_add, List.append_assoc]; rfl⟩
        rcases hb_split S' hS' with ⟨m, hm'⟩ | ⟨m, r', hr'⟩
        · exact Or.inr (Or.inl ⟨1, m, by rw [List.flatten_cons, hm']; rfl⟩)
        · have hmpos : 1 ≤ m := by
            cases m with
            | zero => rw [hr'] at hr; simp at hr
            | succ m => omega
          exact Or.inr (Or.inr ⟨1, m, r', hmpos, by
            rw [List.flatten_cons, hr', show 2 * 1 = 2 by rfl, List.append_assoc]; rfl⟩)
      · exact Or.inr (Or.inl ⟨n + 1, m, by
          rw [List.flatten_cons, hm, show 2 * (n + 1) = 2 + 2 * n by omega,
            List.replicate_add, List.append_assoc]; rfl⟩)
      · exact Or.inr (Or.inr ⟨n + 1, m, r, hm, by
          rw [List.flatten_cons, heq, show 2 * (n + 1) = 2 + 2 * n by omega,
            List.replicate_add, List.append_assoc, List.append_assoc]; rfl⟩)
    · exact Or.inl ⟨.b :: S'.flatten, rfl⟩

/-! ### Lemma `PropL2lin`: an 8-state `RDFAwtw` accepting `L_{2lin}` -/

/-- States of the 8-state `RDFAwtw` accepting `L_{2lin} = { a^{2n} b^{2n} | n ≥ 1 }`. -/
inductive L2LinState : Type where
  /-- Initial sentinel check: verifies `w ∈ {aa, bb}*` and moves to `q0`. -/
  | qInit : L2LinState
  /-- Reads first `a` of a pair (`τ = ∅`). -/
  | q0 : L2LinState
  /-- Skips `{aa, ab}*` and deletes one `b`. -/
  | q1 : L2LinState
  /-- Skips `{aa, ab}*` and deletes a second `b` (to `q3`), or on `◁` moves to `q4`. -/
  | q2 : L2LinState
  /-- Reads second `a` of a pair (`τ = ∅`) and loops back to `q0`. -/
  | q3 : L2LinState
  /-- Final verifier for exact word `ab`: reads `a` (`τ = ∅`). -/
  | q4 : L2LinState
  /-- Final verifier: reads `b` (`τ = ∅`). -/
  | q5 : L2LinState
  /-- Final verifier: accepts only `[]` (`τ = ∅`). -/
  | q6 : L2LinState
deriving DecidableEq

/-- `Fintype` instance for `L2LinState`. -/
instance instFintypeL2LinState : Fintype L2LinState where
  elems := {.qInit, .q0, .q1, .q2, .q3, .q4, .q5, .q6}
  complete x := by cases x <;> simp

/-- An 8-state `RDFAwtw` accepting `L_{2lin} = { a^{2n} b^{2n} | n ≥ 1 }`. -/
def automaton2Lin : RNFAwtw L2LinState BinChar where
  init := {.qInit}
  tau
    | .qInit => {[.a, .a], [.b, .b]}
    | .q1 => {[.a, .a], [.a, .b]}
    | .q2 => {[.a, .a], [.a, .b]}
    | _ => 0
  delta
    | .q0, .a => {.q1}
    | .q1, .b => {.q2}
    | .q2, .b => {.q3}
    | .q3, .a => {.q0}
    | .q4, .a => {.q5}
    | .q5, .b => {.q6}
    | _, _ => ∅
  sentinel
    | .qInit => .goto {.q0}
    | .q2 => .goto {.q4}
    | .q6 => .accept
    | _ => .reject
  tau_finite
    | .qInit => (Set.finite_singleton _).union (Set.finite_singleton _)
    | .q1 => (Set.finite_singleton _).union (Set.finite_singleton _)
    | .q2 => (Set.finite_singleton _).union (Set.finite_singleton _)
    | .q0 | .q3 | .q4 | .q5 | .q6 => Set.finite_empty
  tau_prefixCode
    | .qInit => isPrefixCode_aa_bb
    | .q1 => isPrefixCode_aa_ab
    | .q2 => isPrefixCode_aa_ab
    | .q0 | .q3 | .q4 | .q5 | .q6 => IsPrefixCode.empty
  tau_disjoint_readable q u hu c hne := by
    cases q with
    | qInit => simp at hne
    | q1 =>
      rcases hu with rfl | rfl <;> (cases c <;> simp at hne ⊢)
    | q2 =>
      rcases hu with rfl | rfl <;> (cases c <;> simp at hne ⊢)
    | q0 | q3 | q4 | q5 | q6 => exact hu.elim

theorem automaton2Lin_isDeterministic : automaton2Lin.IsDeterministic := by
  rw [RNFAwtw.isDeterministic_iff]
  refine ⟨⟨.qInit, rfl, fun _ h ↦ h⟩, ?_, ?_⟩
  · intro q c
    cases q <;> cases c <;> simp [automaton2Lin, Set.subsingleton_singleton]
  · intro q S hS
    cases q <;> simp only [automaton2Lin, SentinelAction.goto.injEq, reduceCtorEq] at hS
    · subst hS; exact Set.subsingleton_singleton
    · subst hS; exact Set.subsingleton_singleton

private theorem automaton2Lin_q4_iff (w : List BinChar) :
    automaton2Lin.Steps (.state .q4 w) .accept ↔ w = [.a, .b] := by
  constructor
  · intro h
    rw [RNFAwtw.steps_iff_exists_stepsN] at h
    rcases h with ⟨m, hm⟩
    cases m with
    | zero => rw [RNFAwtw.stepsN_zero_iff] at hm; cases hm
    | succ m₁ =>
      rw [RNFAwtw.stepsN_succ_iff] at hm
      rcases hm with ⟨c₁, hs₁, hm₁⟩
      cases hs₁ with
      | @read _ q₁ _ u₁ v₁ d₁ hw₁ hu₁ hq₁ =>
        have : u₁ = [] := by
          have ht : automaton2Lin.tau .q4 = 0 := rfl
          rw [ht, kstar_zero_eq_one, Language.mem_one] at hu₁; exact hu₁
        subst this
        cases d₁ with
        | b => simp [automaton2Lin] at hq₁
        | a =>
          have : q₁ = .q5 := hq₁; subst this
          cases m₁ with
          | zero => rw [RNFAwtw.stepsN_zero_iff] at hm₁; cases hm₁
          | succ m₂ =>
            rw [RNFAwtw.stepsN_succ_iff] at hm₁
            rcases hm₁ with ⟨c₂, hs₂, hm₂⟩
            cases hs₂ with
            | @read _ q₂ _ u₂ v₂ d₂ hw₂ hu₂ hq₂ =>
              have : u₂ = [] := by
                have ht : automaton2Lin.tau .q5 = 0 := rfl
                rw [ht, kstar_zero_eq_one, Language.mem_one] at hu₂; exact hu₂
              subst this
              cases d₂ with
              | a => simp [automaton2Lin] at hq₂
              | b =>
                have : q₂ = .q6 := hq₂; subst this
                cases m₂ with
                | zero => rw [RNFAwtw.stepsN_zero_iff] at hm₂; cases hm₂
                | succ m₃ =>
                  rw [RNFAwtw.stepsN_succ_iff] at hm₂
                  rcases hm₂ with ⟨c₃, hs₃, hm₃⟩
                  cases hs₃ with
                  | read _ _ hq₃ => cases ‹BinChar› <;> simp [automaton2Lin] at hq₃
                  | rejectRead _ _ _ _ =>
                    cases (automaton2Lin.steps_from_reject_iff).mp
                      ((automaton2Lin.steps_iff_exists_stepsN).mpr ⟨m₃, hm₃⟩)
                  | acceptSentinel hw₃ _ =>
                    have ht : automaton2Lin.tau .q6 = 0 := rfl
                    rw [ht, kstar_zero_eq_one, Language.mem_one] at hw₃
                    simp only [List.nil_append] at hw₁ hw₂ hw₃
                    rw [hw₁, hw₂, hw₃]
                  | rejectSentinel _ hrej => simp [automaton2Lin] at hrej
                  | gotoSentinel _ hgoto _ => simp [automaton2Lin] at hgoto
            | rejectRead _ _ _ _ =>
              cases (automaton2Lin.steps_from_reject_iff).mp
                ((automaton2Lin.steps_iff_exists_stepsN).mpr ⟨m₂, hm₂⟩)
            | acceptSentinel _ hacc => simp [automaton2Lin] at hacc
            | rejectSentinel _ _ =>
              cases (automaton2Lin.steps_from_reject_iff).mp
                ((automaton2Lin.steps_iff_exists_stepsN).mpr ⟨m₂, hm₂⟩)
            | gotoSentinel _ hgoto _ => simp [automaton2Lin] at hgoto
      | rejectRead _ _ _ _ =>
        cases (automaton2Lin.steps_from_reject_iff).mp
          ((automaton2Lin.steps_iff_exists_stepsN).mpr ⟨m₁, hm₁⟩)
      | acceptSentinel _ hacc => simp [automaton2Lin] at hacc
      | rejectSentinel _ _ =>
        cases (automaton2Lin.steps_from_reject_iff).mp
          ((automaton2Lin.steps_iff_exists_stepsN).mpr ⟨m₁, hm₁⟩)
      | gotoSentinel _ hgoto _ => simp [automaton2Lin] at hgoto
  · rintro rfl
    refine automaton2Lin.steps_head
      (RNFAwtw.Step.read (u := []) (a := .a) rfl (Language.nil_mem_kstar _) rfl) ?_
    refine automaton2Lin.steps_head
      (RNFAwtw.Step.read (u := []) (a := .b) rfl (Language.nil_mem_kstar _) rfl) ?_
    exact automaton2Lin.steps_single
      (RNFAwtw.Step.acceptSentinel (Language.nil_mem_kstar _) rfl)

private theorem automaton2Lin_q0_step (w : List BinChar) :
    automaton2Lin.Step (.state .q0 (.a :: w)) (.state .q1 w) :=
  RNFAwtw.Step.read (u := []) (a := .a) rfl (Language.nil_mem_kstar _) rfl

private theorem automaton2Lin_q3_step (w : List BinChar) :
    automaton2Lin.Step (.state .q3 (.a :: w)) (.state .q0 w) :=
  RNFAwtw.Step.read (u := []) (a := .a) rfl (Language.nil_mem_kstar _) rfl

private theorem automaton2Lin_q1_del_b (k m : ℕ) (r : List BinChar) :
    automaton2Lin.Step
      (.state .q1 (List.replicate (2 * k + 1) .a ++ List.replicate (m + 2) .b ++ r))
      (.state .q2 (List.replicate (2 * k + 1) .a ++ List.replicate (m + 1) .b ++ r)) := by
  have hw : List.replicate (2 * k + 1) .a ++ List.replicate (m + 2) .b ++ r =
      (List.replicate (2 * k + 1) .a ++ [.b]) ++ .b :: (List.replicate m .b ++ r) := by
    have hb : List.replicate (m + 2) BinChar.b = .b :: .b :: List.replicate m .b := by
      rw [show m + 2 = (m + 1) + 1 by omega, List.replicate_succ, List.replicate_succ]
    rw [hb]; simp [List.append_assoc]
  have hw' : (List.replicate (2 * k + 1) .a ++ [.b]) ++ (List.replicate m .b ++ r) =
      List.replicate (2 * k + 1) .a ++ List.replicate (m + 1) .b ++ r := by
    have hb : List.replicate (m + 1) BinChar.b = .b :: List.replicate m .b := List.replicate_succ
    rw [hb]; simp [List.append_assoc]
  rw [← hw']
  exact RNFAwtw.Step.read hw (replicate_odd_a_b_mem_aa_ab k) rfl

private theorem automaton2Lin_q2_del_b (k m : ℕ) (r : List BinChar) :
    automaton2Lin.Step
      (.state .q2 (List.replicate (2 * k + 1) .a ++ List.replicate (m + 2) .b ++ r))
      (.state .q3 (List.replicate (2 * k + 1) .a ++ List.replicate (m + 1) .b ++ r)) := by
  have hw : List.replicate (2 * k + 1) .a ++ List.replicate (m + 2) .b ++ r =
      (List.replicate (2 * k + 1) .a ++ [.b]) ++ .b :: (List.replicate m .b ++ r) := by
    have hb : List.replicate (m + 2) BinChar.b = .b :: .b :: List.replicate m .b := by
      rw [show m + 2 = (m + 1) + 1 by omega, List.replicate_succ, List.replicate_succ]
    rw [hb]; simp [List.append_assoc]
  have hw' : (List.replicate (2 * k + 1) .a ++ [.b]) ++ (List.replicate m .b ++ r) =
      List.replicate (2 * k + 1) .a ++ List.replicate (m + 1) .b ++ r := by
    have hb : List.replicate (m + 1) BinChar.b = .b :: List.replicate m .b := List.replicate_succ
    rw [hb]; simp [List.append_assoc]
  rw [← hw']
  exact RNFAwtw.Step.read hw (replicate_odd_a_b_mem_aa_ab k) rfl

private theorem automaton2Lin_q0_reject_b (r : List BinChar) :
    ¬ automaton2Lin.Steps (.state .q0 (.b :: r)) .accept := by
  refine automaton2Lin_isDeterministic.not_steps_accept_of_steps_reject ?_
  exact automaton2Lin.steps_single
    (RNFAwtw.Step.rejectRead (u := []) (a := .b) (v := r) rfl (Language.nil_mem_kstar _) rfl
      fun _ hx _ ↦ hx.elim)

private theorem automaton2Lin_q0_reject_nil :
    ¬ automaton2Lin.Steps (.state .q0 []) .accept := by
  refine automaton2Lin_isDeterministic.not_steps_accept_of_steps_reject ?_
  exact automaton2Lin.steps_single (RNFAwtw.Step.rejectSentinel (Language.nil_mem_kstar _) rfl)

/-- Soundness for words containing an extra `a` after the first `b`-block: `q0` never accepts
`a^{2n} b^m (a :: r)` for any `m ≥ 1`. -/
private theorem automaton2Lin_q0_not_accept_extra_a :
    ∀ (n m : ℕ) (r : List BinChar), 1 ≤ m →
      ¬ automaton2Lin.Steps
        (.state .q0 (List.replicate (2 * n) .a ++ List.replicate m .b ++ .a :: r)) .accept := by
  intro n
  induction n with
  | zero =>
    intro m r hm
    cases m with
    | zero => omega
    | succ m' =>
      simpa [List.replicate_succ] using automaton2Lin_q0_reject_b (List.replicate m' .b ++ .a :: r)
  | succ n ih =>
    intro m r hm hacc
    have hstep0 : automaton2Lin.Step
        (.state .q0 (List.replicate (2 * (n + 1)) .a ++ List.replicate m .b ++ .a :: r))
        (.state .q1 (List.replicate (2 * n + 1) .a ++ List.replicate m .b ++ .a :: r)) := by
      rw [show 2 * (n + 1) = (2 * n + 1) + 1 by omega, List.replicate_succ, List.cons_append,
        List.cons_append]
      exact automaton2Lin_q0_step _
    have hq1 := automaton2Lin_isDeterministic.steps_of_steps_accept
      (automaton2Lin.steps_single hstep0) hacc
    -- Helper: from `q1` or `q2` with `m = 1`, any `read` step deletes a `b` inside `r`, keeping
    -- `a^{2n+1} b (a :: r')` intact!
    have hbarrier : ∀ {q q' : L2LinState} (hq : q = .q1 ∨ q = .q2)
        {r₀ w' : List BinChar},
        automaton2Lin.Step (.state q (List.replicate (2 * n + 1) .a ++ [.b] ++ .a :: r₀))
          (.state q' w') →
        (q = .q2 ∧ q' = .q4 ∧ w' = List.replicate (2 * n + 1) .a ++ [.b] ++ .a :: r₀) ∨
        (∃ r₁, w' = List.replicate (2 * n + 1) .a ++ [.b] ++ .a :: r₁ ∧
          ((q = .q1 ∧ q' = .q2) ∨ (q = .q2 ∧ q' = .q3))) := by
      intro q q' hq r₀ w' hst
      have htau_q : automaton2Lin.tau q = {[.a, .a], [.a, .b]} := by
        rcases hq with rfl | rfl <;> rfl
      cases hst with
      | @read _ _ _ u v d hw hu hq' =>
        have hd_b : d = .b ∧ ((q = .q1 ∧ q' = .q2) ∨ (q = .q2 ∧ q' = .q3)) := by
          rcases hq with rfl | rfl
          · cases d with
            | a => exact hq'.elim
            | b => exact ⟨rfl, Or.inl ⟨rfl, hq'⟩⟩
          · cases d with
            | a => exact hq'.elim
            | b => exact ⟨rfl, Or.inr ⟨rfl, hq'⟩⟩
        obtain ⟨rfl, hqq'⟩ := hd_b
        have hpref : List.replicate (2 * n + 1) .a ++ [.b] ∈
            ({[.a, .a], [.a, .b]} : Language BinChar)∗ :=
          replicate_odd_a_b_mem_aa_ab n
        have hu' : u ∈ ({[.a, .a], [.a, .b]} : Language BinChar)∗ := htau_q ▸ hu
        -- Since `a^{2n+1} b ∈ {aa, ab}*` and `u ∈ {aa, ab}*` is followed by `b` (not a prefix of
        -- any word in `{aa, ab}`), `a^{2n+1} b` must be a prefix of `u`!
        have hlen_le : (List.replicate (2 * n + 1) BinChar.a ++ [BinChar.b]).length ≤ u.length := by
          by_contra hlt
          have hu_pref : u <+: List.replicate (2 * n + 1) .a ++ [.b] := by
            have ht := congrArg (List.take u.length) hw.symm
            rw [List.take_left, List.take_append_of_le_length (by omega)] at ht
            exact ht ▸ List.take_prefix u.length _
          rcases hu_pref with ⟨t, ht⟩
          have ht_ne : t ≠ [] := by
            intro h0; subst h0; rw [List.append_nil] at ht; have := congrArg List.length ht; omega
          have ht_ks : t ∈ ({[.a, .a], [.a, .b]} : Language BinChar)∗ :=
            isPrefixCode_aa_ab.kstar_append_cancel_left hu' (ht ▸ hpref)
          rcases mem_kstar_iff_nil_or_cons.mp ht_ks with h0 | ⟨x, hx, t', _, hxt⟩
          · exact ht_ne h0
          · have hhead := congrArg (fun l ↦ l[u.length]?) hw.symm
            rw [List.getElem?_append_right le_rfl, Nat.sub_self, List.getElem?_cons_zero,
              ← ht, List.append_assoc, List.getElem?_append_right le_rfl, Nat.sub_self,
              ← hxt, List.append_assoc] at hhead
            rcases hx with rfl | rfl <;> simp at hhead
        have hu_split : ∃ u', u = List.replicate (2 * n + 1) .a ++ [.b] ++ u' := by
          have ht := congrArg
            (List.take (List.replicate (2 * n + 1) BinChar.a ++ [BinChar.b]).length) hw
          rw [List.take_left, List.take_append_of_le_length hlen_le] at ht
          refine ⟨u.drop (List.replicate (2 * n + 1) BinChar.a ++ [BinChar.b]).length, ?_⟩
          conv_lhs => rw [← List.take_append_drop
            (List.replicate (2 * n + 1) BinChar.a ++ [BinChar.b]).length u]
          rw [← ht]
        rcases hu_split with ⟨u', rfl⟩
        simp only [List.append_assoc] at hw
        have har : .a :: r₀ = u' ++ .b :: v :=
          List.append_cancel_left (List.append_cancel_left hw)
        cases u' with
        | nil => simp at har
        | cons c u'' =>
          simp only [List.cons_append, List.cons.injEq] at har
          obtain ⟨rfl, hr₀⟩ := har
          exact Or.inr ⟨u'' ++ v, by simp [List.append_assoc], hqq'⟩
      | gotoSentinel hw hgoto hq' =>
        rcases hq with rfl | rfl
        · simp [automaton2Lin] at hgoto
        · simp only [automaton2Lin, SentinelAction.goto.injEq] at hgoto
          subst hgoto
          have hq4 : q' = .q4 := hq'
          exact Or.inl ⟨rfl, hq4, rfl⟩
    -- Now split on `m ≥ 3`, `m = 2`, `m = 1`!
    by_cases hm3 : 3 ≤ m
    · have hm_eq : m = (m - 2) + 2 := by omega
      rw [hm_eq] at hq1
      have hq2 := automaton2Lin_isDeterministic.steps_of_steps_accept
        (automaton2Lin.steps_single (automaton2Lin_q1_del_b n (m - 2) (.a :: r))) hq1
      have hm1_eq : m - 2 + 1 = (m - 3) + 2 := by omega
      rw [hm1_eq] at hq2
      have hq3 := automaton2Lin_isDeterministic.steps_of_steps_accept
        (automaton2Lin.steps_single (automaton2Lin_q2_del_b n (m - 3) (.a :: r))) hq2
      have hq0' : automaton2Lin.Steps
          (.state .q0 (List.replicate (2 * n) .a ++ List.replicate (m - 2) .b ++ .a :: r))
          .accept := by
        rw [show m - 3 + 1 = m - 2 by omega] at hq3
        have hs3 : automaton2Lin.Step
            (.state .q3 (List.replicate (2 * n + 1) .a ++ List.replicate (m - 2) .b ++ .a :: r))
            (.state .q0 (List.replicate (2 * n) .a ++ List.replicate (m - 2) .b ++ .a :: r)) := by
          rw [show 2 * n + 1 = (2 * n) + 1 by omega, List.replicate_succ, List.cons_append,
            List.cons_append]
          exact automaton2Lin_q3_step _
        exact automaton2Lin_isDeterministic.steps_of_steps_accept
          (automaton2Lin.steps_single hs3) hq3
      exact ih (m - 2) r (by omega) hq0'
    · by_cases hm2 : m = 2
      · subst hm2
        have hq2 := automaton2Lin_isDeterministic.steps_of_steps_accept
          (automaton2Lin.steps_single (automaton2Lin_q1_del_b n 0 (.a :: r))) hq1
        rw [RNFAwtw.steps_iff_exists_stepsN] at hq2
        rcases hq2 with ⟨t, ht⟩
        cases t with
        | zero => rw [RNFAwtw.stepsN_zero_iff] at ht; cases ht
        | succ t' =>
          rw [RNFAwtw.stepsN_succ_iff] at ht
          rcases ht with ⟨cfg, hst, ht'⟩
          cases cfg with
          | accept => cases hst with | acceptSentinel _ hacc => simp [automaton2Lin] at hacc
          | reject =>
            cases (automaton2Lin.steps_from_reject_iff).mp
              ((automaton2Lin.steps_iff_exists_stepsN).mpr ⟨t', ht'⟩)
          | state q' w' =>
            rcases hbarrier (Or.inr rfl) hst with ⟨_, rfl, rfl⟩ | ⟨r₁, rfl, hqq'⟩
            · have hlen := (automaton2Lin_q4_iff _).mp
                ((automaton2Lin.steps_iff_exists_stepsN).mpr ⟨t', ht'⟩)
              have := congrArg List.length hlen
              simp at this
              omega
            · have hq3 : q' = .q3 := by rcases hqq' with ⟨h, _⟩ | ⟨_, h⟩ <;> [cases h; exact h]
              subst hq3
              have hs3 : automaton2Lin.Step
                  (.state .q3 (List.replicate (2 * n + 1) .a ++ [.b] ++ .a :: r₁))
                  (.state .q0 (List.replicate (2 * n) .a ++ [.b] ++ .a :: r₁)) := by
                rw [show 2 * n + 1 = (2 * n) + 1 by omega, List.replicate_succ, List.cons_append,
                  List.cons_append]
                exact automaton2Lin_q3_step _
              have hq0' := automaton2Lin_isDeterministic.steps_of_steps_accept
                (automaton2Lin.steps_single hs3)
                ((automaton2Lin.steps_iff_exists_stepsN).mpr ⟨t', ht'⟩)
              exact ih 1 r₁ le_rfl hq0'
      · have hm1 : m = 1 := by omega
        subst hm1
        rw [RNFAwtw.steps_iff_exists_stepsN] at hq1
        rcases hq1 with ⟨t₁, ht₁⟩
        cases t₁ with
        | zero => rw [RNFAwtw.stepsN_zero_iff] at ht₁; cases ht₁
        | succ t₁' =>
          rw [RNFAwtw.stepsN_succ_iff] at ht₁
          rcases ht₁ with ⟨cfg₁, hst₁, ht₁'⟩
          cases cfg₁ with
          | accept => cases hst₁ with | acceptSentinel _ hacc => simp [automaton2Lin] at hacc
          | reject =>
            cases (automaton2Lin.steps_from_reject_iff).mp
              ((automaton2Lin.steps_iff_exists_stepsN).mpr ⟨t₁', ht₁'⟩)
          | state q₁ w₁ =>
            rcases hbarrier (Or.inl rfl) hst₁ with ⟨h, _, _⟩ | ⟨r₁, rfl, hqq₁⟩
            · cases h
            · have hq2 : q₁ = .q2 := by rcases hqq₁ with ⟨_, h⟩ | ⟨h, _⟩ <;> [exact h; cases h]
              subst hq2
              cases t₁' with
              | zero => rw [RNFAwtw.stepsN_zero_iff] at ht₁'; cases ht₁'
              | succ t₂' =>
                rw [RNFAwtw.stepsN_succ_iff] at ht₁'
                rcases ht₁' with ⟨cfg₂, hst₂, ht₂'⟩
                cases cfg₂ with
                | accept => cases hst₂ with | acceptSentinel _ hacc => simp [automaton2Lin] at hacc
                | reject =>
                  cases (automaton2Lin.steps_from_reject_iff).mp
                    ((automaton2Lin.steps_iff_exists_stepsN).mpr ⟨t₂', ht₂'⟩)
                | state q₂ w₂ =>
                  rcases hbarrier (Or.inr rfl) hst₂ with ⟨_, rfl, rfl⟩ | ⟨r₂, rfl, hqq₂⟩
                  · have hlen := (automaton2Lin_q4_iff _).mp
                      ((automaton2Lin.steps_iff_exists_stepsN).mpr ⟨t₂', ht₂'⟩)
                    have := congrArg List.length hlen
                    simp at this
                    omega
                  · have hq3 : q₂ = .q3 := by
                      rcases hqq₂ with ⟨h, _⟩ | ⟨_, h⟩ <;> [cases h; exact h]
                    subst hq3
                    have hs3 : automaton2Lin.Step
                        (.state .q3 (List.replicate (2 * n + 1) .a ++ [.b] ++ .a :: r₂))
                        (.state .q0 (List.replicate (2 * n) .a ++ [.b] ++ .a :: r₂)) := by
                      rw [show 2 * n + 1 = (2 * n) + 1 by omega, List.replicate_succ,
                        List.cons_append, List.cons_append]
                      exact automaton2Lin_q3_step _
                    have hq0' := automaton2Lin_isDeterministic.steps_of_steps_accept
                      (automaton2Lin.steps_single hs3)
                      ((automaton2Lin.steps_iff_exists_stepsN).mpr ⟨t₂', ht₂'⟩)
                    exact ih 1 r₂ le_rfl hq0'

private theorem automaton2Lin_q0_anbm_iff :
    ∀ n m : ℕ,
      automaton2Lin.Steps (.state .q0 (List.replicate (2 * n) .a ++ List.replicate (2 * m) .b))
        .accept ↔ 1 ≤ n ∧ n = m := by
  intro n
  induction n with
  | zero =>
    intro m
    simp only [Nat.mul_zero, List.replicate_zero, List.nil_append, show ¬(1 ≤ 0) by omega,
      false_and, iff_false]
    cases m with
    | zero => exact automaton2Lin_q0_reject_nil
    | succ m' =>
      rw [show 2 * (m' + 1) = (2 * m' + 1) + 1 by omega, List.replicate_succ]
      exact automaton2Lin_q0_reject_b _
  | succ n ih =>
    intro m
    have hstep0 : automaton2Lin.Step
        (.state .q0 (List.replicate (2 * (n + 1)) .a ++ List.replicate (2 * m) .b))
        (.state .q1 (List.replicate (2 * n + 1) .a ++ List.replicate (2 * m) .b)) := by
      rw [show 2 * (n + 1) = (2 * n + 1) + 1 by omega, List.replicate_succ, List.cons_append]
      exact automaton2Lin_q0_step _
    cases m with
    | zero =>
      simp only [Nat.mul_zero, List.replicate_zero, List.append_nil] at hstep0
      simp only [Nat.mul_zero, List.replicate_zero, List.append_nil, Nat.succ_ne_zero, and_false,
        iff_false]
      intro hacc
      have hq1 := automaton2Lin_isDeterministic.steps_of_steps_accept
        (automaton2Lin.steps_single hstep0) hacc
      have hrej : automaton2Lin.Step (.state .q1 (List.replicate (2 * n + 1) .a)) .reject := by
        refine RNFAwtw.Step.rejectRead (u := List.replicate (2 * n) .a) (a := .a) (v := [])
          (by rw [List.replicate_succ']) (replicate_even_a_mem_aa_ab n) rfl ?_
        rintro x (rfl | rfl) hp <;> (have := hp.length_le; simp at this)
      exact automaton2Lin_isDeterministic.not_steps_accept_of_steps_reject
        (automaton2Lin.steps_single hrej) hq1
    | succ m' =>
      have hstep1 : automaton2Lin.Step
          (.state .q1 (List.replicate (2 * n + 1) .a ++ List.replicate (2 * (m' + 1)) .b))
          (.state .q2 (List.replicate (2 * n + 1) .a ++ List.replicate (2 * m' + 1) .b)) := by
        simpa [show 2 * (m' + 1) = 2 * m' + 2 by omega] using
          automaton2Lin_q1_del_b n (2 * m') []
      cases m' with
      | zero =>
        have hstep2 : automaton2Lin.Step
            (.state .q2 (List.replicate (2 * n + 1) .a ++ [.b]))
            (.state .q4 (List.replicate (2 * n + 1) .a ++ [.b])) :=
          RNFAwtw.Step.gotoSentinel (S := {.q4}) (replicate_odd_a_b_mem_aa_ab n) rfl rfl
        have hreach : automaton2Lin.Steps
            (.state .q0 (List.replicate (2 * (n + 1)) .a ++ List.replicate 2 .b))
            (.state .q4 (List.replicate (2 * n + 1) .a ++ [.b])) :=
          automaton2Lin.steps_head hstep0 (automaton2Lin.steps_head hstep1
            (automaton2Lin.steps_single hstep2))
        constructor
        · intro hacc
          have hq4 := automaton2Lin_isDeterministic.steps_of_steps_accept hreach hacc
          have heq := (automaton2Lin_q4_iff _).mp hq4
          have hlen := congrArg List.length heq
          simp at hlen
          omega
        · rintro ⟨_, hn⟩
          have hn0 : n = 0 := by omega
          subst hn0
          exact automaton2Lin.steps_trans hreach ((automaton2Lin_q4_iff _).mpr rfl)
      | succ m'' =>
        have hstep2 : automaton2Lin.Step
            (.state .q2 (List.replicate (2 * n + 1) .a ++ List.replicate (2 * (m'' + 1) + 1) .b))
            (.state .q3 (List.replicate (2 * n + 1) .a ++ List.replicate (2 * (m'' + 1)) .b)) := by
          simpa [show 2 * (m'' + 1) + 1 = (2 * m'' + 1) + 2 by omega,
            show 2 * (m'' + 1) = (2 * m'' + 1) + 1 by omega] using
            automaton2Lin_q2_del_b n (2 * m'' + 1) []
        have hstep3 : automaton2Lin.Step
            (.state .q3 (List.replicate (2 * n + 1) .a ++ List.replicate (2 * (m'' + 1)) .b))
            (.state .q0 (List.replicate (2 * n) .a ++ List.replicate (2 * (m'' + 1)) .b)) := by
          rw [show 2 * n + 1 = (2 * n) + 1 by omega, List.replicate_succ, List.cons_append]
          exact automaton2Lin_q3_step _
        have hreach : automaton2Lin.Steps
            (.state .q0 (List.replicate (2 * (n + 1)) .a ++ List.replicate (2 * (m'' + 2)) .b))
            (.state .q0 (List.replicate (2 * n) .a ++ List.replicate (2 * (m'' + 1)) .b)) :=
          automaton2Lin.steps_head hstep0 (automaton2Lin.steps_head hstep1
            (automaton2Lin.steps_head hstep2 (automaton2Lin.steps_single hstep3)))
        constructor
        · intro hacc
          have hq0' := automaton2Lin_isDeterministic.steps_of_steps_accept hreach hacc
          obtain ⟨_, heq⟩ := (ih (m'' + 1)).mp hq0'
          omega
        · rintro ⟨_, heq⟩
          have hn1 : 1 ≤ n := by omega
          exact automaton2Lin.steps_trans hreach ((ih (m'' + 1)).mpr ⟨hn1, by omega⟩)

theorem automaton2Lin_language : automaton2Lin.language = lang2Lin := by
  ext w
  rw [RNFAwtw.mem_language_iff, mem_lang2Lin_iff]
  constructor
  · rintro ⟨q₀, hq₀, hst⟩
    have : q₀ = .qInit := hq₀; subst this
    rw [RNFAwtw.steps_iff_exists_stepsN] at hst
    rcases hst with ⟨t, ht⟩
    cases t with
    | zero => rw [RNFAwtw.stepsN_zero_iff] at ht; cases ht
    | succ t' =>
      rw [RNFAwtw.stepsN_succ_iff] at ht
      rcases ht with ⟨cfg, hstep, ht'⟩
      cases hstep with
      | read _ _ hq' => cases ‹BinChar› <;> simp [automaton2Lin] at hq'
      | rejectRead _ _ _ _ =>
        cases (automaton2Lin.steps_from_reject_iff).mp
          ((automaton2Lin.steps_iff_exists_stepsN).mpr ⟨t', ht'⟩)
      | acceptSentinel _ hacc => simp [automaton2Lin] at hacc
      | rejectSentinel _ hrej => simp [automaton2Lin] at hrej
      | gotoSentinel hw hgoto hq' =>
        simp only [automaton2Lin, SentinelAction.goto.injEq] at hgoto
        subst hgoto
        have hq0 : _ = L2LinState.q0 := hq'
        subst hq0
        have hq0_acc : automaton2Lin.Steps (.state .q0 w) .accept :=
          (automaton2Lin.steps_iff_exists_stepsN).mpr ⟨t', ht'⟩
        rcases classify_aa_bb_kstar hw with ⟨r, rfl⟩ | ⟨n, m, rfl⟩ | ⟨n, m, r, hm, rfl⟩
        · exact absurd hq0_acc (automaton2Lin_q0_reject_b r)
        · obtain ⟨hn, rfl⟩ := (automaton2Lin_q0_anbm_iff n m).mp hq0_acc
          exact ⟨n, hn, rfl⟩
        · exact absurd hq0_acc (automaton2Lin_q0_not_accept_extra_a n (2 * m) r (by omega))
  · rintro ⟨n, hn, rfl⟩
    refine ⟨.qInit, rfl, ?_⟩
    have hks : List.replicate (2 * n) .a ++ List.replicate (2 * n) .b ∈
        (automaton2Lin.tau .qInit)∗ :=
      append_mem_kstar (replicate_even_a_mem_aa_bb n) (replicate_even_b_mem_aa_bb n)
    refine automaton2Lin.steps_head (RNFAwtw.Step.gotoSentinel (S := {.q0}) hks rfl rfl) ?_
    exact (automaton2Lin_q0_anbm_iff n n).mpr ⟨hn, rfl⟩
  where
    replicate_even_a_mem_aa_bb (n : ℕ) := replicate_even_mem_aa_bb .a n
    replicate_even_b_mem_aa_bb (n : ℕ) := replicate_even_mem_aa_bb .b n

/-- **Lemma `PropL2lin`** (`main.tex:471-473`): the language
`L_{2lin} = { a^{2n} b^{2n} | n ≥ 1 }` is accepted by a repetitive `DFAwtw`. -/
theorem propL2lin : lang2Lin ∈ ClassRDFAwtw BinChar :=
  (mem_classRDFAwtw_iff).mpr ⟨L2LinState, inferInstance, automaton2Lin,
    automaton2Lin_isDeterministic, automaton2Lin_language⟩

/-! ### Lemma `PropL2n1lin`: an 11-state `RDFAwtw` accepting `L_{2lin1}` -/

/-- States of the 11-state `RDFAwtw` accepting `L_{2lin1} = { a^{2n+1} b^{2n+1} | n ≥ 0 }`, built
by prefixing `automaton2Lin` with 3 states `pInit`, `p0`, `p1`. -/
inductive L2Lin1State : Type where
  /-- Initial sentinel check: verifies `w ∈ {aa, ab, bb}*` and moves to `p0`. -/
  | pInit : L2Lin1State
  /-- Skips `{aa, ab}*` and deletes one `b` (to `p1`), or on `◁` jumps to `rest .q4` (`ab`). -/
  | p0 : L2Lin1State
  /-- Reads leading `a` (`τ = ∅`) and jumps to `rest .qInit` (`automaton2Lin`). -/
  | p1 : L2Lin1State
  /-- Embedded state of `automaton2Lin`. -/
  | rest (s : L2LinState) : L2Lin1State
deriving DecidableEq

/-- `Fintype` instance for `L2Lin1State`. -/
instance instFintypeL2Lin1State : Fintype L2Lin1State :=
  Fintype.ofEquiv (Fin 3 ⊕ L2LinState)
    { toFun
        | .inl 0 => .pInit
        | .inl 1 => .p0
        | .inl 2 => .p1
        | .inr s => .rest s
      invFun
        | .pInit => .inl 0
        | .p0 => .inl 1
        | .p1 => .inl 2
        | .rest s => .inr s
      left_inv := by rintro (⟨_ | _ | _ | k, hk⟩ | s) <;> [rfl; rfl; rfl; omega; rfl]
      right_inv := by rintro (_ | _ | _ | s) <;> rfl }

/-- An 11-state `RDFAwtw` accepting `L_{2lin1} = { a^{2n+1} b^{2n+1} | n ≥ 0 }`. -/
def automaton2Lin1 : RNFAwtw L2Lin1State BinChar where
  init := {.pInit}
  tau
    | .pInit => {[.a, .a], [.a, .b], [.b, .b]}
    | .p0 => {[.a, .a], [.a, .b]}
    | .p1 => 0
    | .rest s => automaton2Lin.tau s
  delta
    | .p0, .b => {.p1}
    | .p1, .a => {.rest .qInit}
    | .rest s, c => L2Lin1State.rest '' automaton2Lin.delta s c
    | _, _ => ∅
  sentinel
    | .pInit => .goto {.p0}
    | .p0 => .goto {.rest .q4}
    | .p1 => .reject
    | .rest s => match automaton2Lin.sentinel s with
      | .accept => .accept
      | .reject => .reject
      | .goto S => .goto (L2Lin1State.rest '' S)
  tau_finite
    | .pInit => Set.Finite.insert _ (Set.Finite.insert _ (Set.finite_singleton _))
    | .p0 => Set.Finite.insert _ (Set.finite_singleton _)
    | .p1 => Set.finite_empty
    | .rest s => automaton2Lin.tau_finite s
  tau_prefixCode
    | .pInit => isPrefixCode_aa_ab_bb
    | .p0 => isPrefixCode_aa_ab
    | .p1 => IsPrefixCode.empty
    | .rest s => automaton2Lin.tau_prefixCode s
  tau_disjoint_readable q u hu c hne := by
    cases q with
    | pInit => simp at hne
    | p0 => rcases hu with rfl | rfl <;> (cases c <;> simp at hne ⊢)
    | p1 => exact hu.elim
    | rest s =>
      rcases hne with ⟨_, s', hs', rfl⟩
      exact automaton2Lin.tau_disjoint_readable s u hu c ⟨s', hs'⟩

theorem automaton2Lin1_isDeterministic : automaton2Lin1.IsDeterministic := by
  rw [RNFAwtw.isDeterministic_iff]
  have hdet := (RNFAwtw.isDeterministic_iff automaton2Lin).mp automaton2Lin_isDeterministic
  refine ⟨⟨.pInit, rfl, fun _ h ↦ h⟩, ?_, ?_⟩
  · intro q c
    cases q with
    | pInit | p0 | p1 => cases c <;> simp [automaton2Lin1, Set.subsingleton_singleton]
    | rest s =>
      intro x hx y hy
      rcases hx with ⟨x₀, hx₀, rfl⟩
      rcases hy with ⟨y₀, hy₀, rfl⟩
      rw [hdet.2.1 s c hx₀ hy₀]
  · intro q S hS
    cases q with
    | pInit =>
      simp only [automaton2Lin1, SentinelAction.goto.injEq] at hS
      subst hS; exact Set.subsingleton_singleton
    | p0 =>
      simp only [automaton2Lin1, SentinelAction.goto.injEq] at hS
      subst hS; exact Set.subsingleton_singleton
    | p1 => simp [automaton2Lin1] at hS
    | rest s =>
      simp only [automaton2Lin1] at hS
      cases hs : automaton2Lin.sentinel s with
      | accept => simp [hs] at hS
      | reject => simp [hs] at hS
      | goto S₀ =>
        simp only [hs, SentinelAction.goto.injEq] at hS
        subst hS
        intro x hx y hy
        rcases hx with ⟨x₀, hx₀, rfl⟩
        rcases hy with ⟨y₀, hy₀, rfl⟩
        rw [hdet.2.2 s S₀ hs hx₀ hy₀]

private theorem automaton2Lin1_rest_iff (s : L2LinState) (w : List BinChar) :
    automaton2Lin1.Steps (.state (.rest s) w) .accept ↔
      automaton2Lin.Steps (.state s w) .accept := by
  constructor
  · intro h
    rw [RNFAwtw.steps_iff_exists_stepsN] at h
    rcases h with ⟨n, hn⟩
    induction n generalizing s w with
    | zero => rw [RNFAwtw.stepsN_zero_iff] at hn; cases hn
    | succ n ih =>
      rw [RNFAwtw.stepsN_succ_iff] at hn
      rcases hn with ⟨c, hs, hn'⟩
      cases hs with
      | read hw hu hq' =>
        rcases hq' with ⟨s', hs', rfl⟩
        exact automaton2Lin.steps_head (RNFAwtw.Step.read hw hu hs') (ih _ _ hn')
      | rejectRead _ _ _ _ =>
        cases (automaton2Lin1.steps_from_reject_iff).mp
          ((automaton2Lin1.steps_iff_exists_stepsN).mpr ⟨n, hn'⟩)
      | acceptSentinel hw hacc =>
        cases hsent : automaton2Lin.sentinel s <;> simp [automaton2Lin1, hsent] at hacc
        exact automaton2Lin.steps_single (RNFAwtw.Step.acceptSentinel hw hsent)
      | rejectSentinel _ _ =>
        cases (automaton2Lin1.steps_from_reject_iff).mp
          ((automaton2Lin1.steps_iff_exists_stepsN).mpr ⟨n, hn'⟩)
      | gotoSentinel hw hgoto hq' =>
        cases hsent : automaton2Lin.sentinel s with
        | accept => simp [automaton2Lin1, hsent] at hgoto
        | reject => simp [automaton2Lin1, hsent] at hgoto
        | goto S₀ =>
          simp only [automaton2Lin1, hsent, SentinelAction.goto.injEq] at hgoto
          subst hgoto
          rcases hq' with ⟨s', hs', rfl⟩
          exact automaton2Lin.steps_head (RNFAwtw.Step.gotoSentinel hw hsent hs') (ih _ _ hn')
  · intro h
    rw [RNFAwtw.steps_iff_exists_stepsN] at h
    rcases h with ⟨n, hn⟩
    induction n generalizing s w with
    | zero => rw [RNFAwtw.stepsN_zero_iff] at hn; cases hn
    | succ n ih =>
      rw [RNFAwtw.stepsN_succ_iff] at hn
      rcases hn with ⟨c, hs, hn'⟩
      cases hs with
      | read hw hu hq' =>
        exact automaton2Lin1.steps_head (RNFAwtw.Step.read hw hu ⟨_, hq', rfl⟩) (ih _ _ hn')
      | rejectRead _ _ _ _ =>
        cases (automaton2Lin.steps_from_reject_iff).mp
          ((automaton2Lin.steps_iff_exists_stepsN).mpr ⟨n, hn'⟩)
      | acceptSentinel hw hacc =>
        exact automaton2Lin1.steps_single
          (RNFAwtw.Step.acceptSentinel hw (by simp [automaton2Lin1, hacc]))
      | rejectSentinel _ _ =>
        cases (automaton2Lin.steps_from_reject_iff).mp
          ((automaton2Lin.steps_iff_exists_stepsN).mpr ⟨n, hn'⟩)
      | gotoSentinel hw hgoto hq' =>
        exact automaton2Lin1.steps_head
          (RNFAwtw.Step.gotoSentinel (S := L2Lin1State.rest '' _) hw
            (by simp [automaton2Lin1, hgoto]) ⟨_, hq', rfl⟩)
          (ih _ _ hn')

/-- Key preimage lemma for `pInit` + `p0`: if `w = u ++ .b :: v ∈ {aa, ab, bb}*` with
`u ∈ {aa, ab}*` and `u ++ v = a^{2k+1} b^m`, then `w = a^{2k+1} b^{m+1}`. -/
private theorem preimage_p0_unique :
    ∀ (k m : ℕ) (u v : List BinChar),
      u ∈ ({[.a, .a], [.a, .b]} : Language BinChar)∗ →
      u ++ .b :: v ∈ ({[.a, .a], [.a, .b], [.b, .b]} : Language BinChar)∗ →
      u ++ v = List.replicate (2 * k + 1) .a ++ List.replicate m .b →
      u ++ .b :: v = List.replicate (2 * k + 1) .a ++ List.replicate (m + 1) .b := by
  intro k
  induction k with
  | zero =>
    intro m u v hu hw huv
    rcases mem_kstar_iff_nil_or_cons.mp hu with rfl | ⟨x, hx, u', hu', rfl⟩
    · exfalso
      rw [List.nil_append] at hw huv
      rw [huv] at hw
      rcases mem_kstar_iff_nil_or_cons.mp hw with h0 | ⟨y, hy, _, _, heq⟩
      · cases h0
      · rcases hy with rfl | rfl | rfl <;> simp at heq
    · rcases hx with rfl | rfl
      · exfalso
        simp only [Nat.mul_zero, zero_add, List.replicate_one, List.cons_append, List.nil_append,
          List.cons.injEq, true_and] at huv
        cases m <;> simp [List.replicate_succ] at huv
      · rw [List.append_assoc, List.cons_append, List.cons_append, List.nil_append] at huv
        cases m with
        | zero => simp at huv
        | succ m' =>
          simp only [Nat.mul_zero, zero_add, List.replicate_succ, List.replicate_zero,
            List.cons_append, List.nil_append, List.cons.injEq, true_and] at huv
          cases mem_kstar_iff_nil_or_cons.mp hu' with
          | inl h0 =>
            subst h0
            rw [List.nil_append] at huv
            rw [List.append_nil, List.cons_append, List.cons_append, List.nil_append, huv]
            simp only [Nat.mul_zero, zero_add, List.replicate_succ, List.replicate_zero,
              List.cons_append, List.nil_append]
          | inr hex =>
            exfalso
            rcases hex with ⟨y, hy, u'', _, rfl⟩
            rcases hy with rfl | rfl <;>
              (cases m' <;> simp [List.replicate_succ] at huv)
  | succ k ih =>
    intro m u v hu hw huv
    rcases mem_kstar_iff_nil_or_cons.mp hu with rfl | ⟨x, hx, u', hu', rfl⟩
    · exfalso
      rw [List.nil_append] at hw huv
      rw [huv] at hw
      rcases mem_kstar_iff_nil_or_cons.mp hw with h0 | ⟨y, hy, _, _, heq⟩
      · cases h0
      · rcases hy with rfl | rfl | rfl <;>
          simp [show 2 * (k + 1) + 1 = (2 * k + 1) + 2 by omega, List.replicate_succ] at heq
    · rcases hx with rfl | rfl
      · have hw' : u' ++ .b :: v ∈ ({[.a, .a], [.a, .b], [.b, .b]} : Language BinChar)∗ := by
          rw [List.append_assoc] at hw
          exact isPrefixCode_aa_ab_bb.kstar_append_cancel_left
            (mem_kstar_of_mem (Or.inl rfl)) hw
        have huv' : u' ++ v = List.replicate (2 * k + 1) .a ++ List.replicate m .b := by
          rw [show 2 * (k + 1) + 1 = (2 * k + 1) + 2 by omega, List.replicate_succ,
            List.replicate_succ] at huv
          simpa [List.append_assoc] using huv
        have hres := ih m u' v hu' hw' huv'
        have ha : List.replicate (2 * (k + 1) + 1) BinChar.a =
            .a :: .a :: List.replicate (2 * k + 1) .a := by
          rw [show 2 * (k + 1) + 1 = (2 * k + 1 + 1) + 1 by omega, List.replicate_succ,
            List.replicate_succ]
        rw [List.append_assoc, hres, ha]
        simp
      · exfalso
        rw [show 2 * (k + 1) + 1 = (2 * k + 1) + 2 by omega, List.replicate_succ,
          List.replicate_succ] at huv
        simp at huv

theorem automaton2Lin1_language : automaton2Lin1.language = lang2Lin1 := by
  ext w
  rw [RNFAwtw.mem_language_iff, mem_lang2Lin1_iff]
  constructor
  · rintro ⟨q₀, hq₀, hst⟩
    have : q₀ = .pInit := hq₀; subst this
    rw [RNFAwtw.steps_iff_exists_stepsN] at hst
    rcases hst with ⟨t, ht⟩
    cases t with
    | zero => rw [RNFAwtw.stepsN_zero_iff] at ht; cases ht
    | succ t₁ =>
      rw [RNFAwtw.stepsN_succ_iff] at ht
      rcases ht with ⟨cfg₁, hstep₁, ht₁⟩
      cases hstep₁ with
      | read _ _ hq' => cases ‹BinChar› <;> simp [automaton2Lin1] at hq'
      | rejectRead _ _ _ _ =>
        cases (automaton2Lin1.steps_from_reject_iff).mp
          ((automaton2Lin1.steps_iff_exists_stepsN).mpr ⟨t₁, ht₁⟩)
      | acceptSentinel _ hacc => simp [automaton2Lin1] at hacc
      | rejectSentinel _ hrej => simp [automaton2Lin1] at hrej
      | gotoSentinel hw_init hgoto hq' =>
        simp only [automaton2Lin1, SentinelAction.goto.injEq] at hgoto
        subst hgoto
        have : _ = L2Lin1State.p0 := hq'; subst this
        cases t₁ with
        | zero => rw [RNFAwtw.stepsN_zero_iff] at ht₁; cases ht₁
        | succ t₂ =>
          rw [RNFAwtw.stepsN_succ_iff] at ht₁
          rcases ht₁ with ⟨cfg₂, hstep₂, ht₂⟩
          cases hstep₂ with
          | @read _ q₂ _ u v d hw₂ hu₂ hq₂ =>
            cases d with
            | a => simp [automaton2Lin1] at hq₂
            | b =>
              have : q₂ = .p1 := hq₂; subst this
              cases t₂ with
              | zero => rw [RNFAwtw.stepsN_zero_iff] at ht₂; cases ht₂
              | succ t₃ =>
                rw [RNFAwtw.stepsN_succ_iff] at ht₂
                rcases ht₂ with ⟨cfg₃, hstep₃, ht₃⟩
                cases hstep₃ with
                | @read _ q₃ _ u₃ v₃ d₃ hw₃ hu₃ hq₃ =>
                  have hu₃0 : u₃ = [] := by
                    have ht : automaton2Lin1.tau .p1 = 0 := rfl
                    rw [ht, kstar_zero_eq_one, Language.mem_one] at hu₃; exact hu₃
                  subst hu₃0
                  cases d₃ with
                  | b => simp [automaton2Lin1] at hq₃
                  | a =>
                    have : q₃ = .rest .qInit := hq₃; subst this
                    have hrest : automaton2Lin.Steps (.state .qInit v₃) .accept :=
                      (automaton2Lin1_rest_iff .qInit v₃).mp
                        ((automaton2Lin1.steps_iff_exists_stepsN).mpr ⟨t₃, ht₃⟩)
                    have hv₃ : v₃ ∈ lang2Lin := by
                      rw [← automaton2Lin_language, RNFAwtw.mem_language_iff]
                      exact ⟨.qInit, rfl, hrest⟩
                    rcases (mem_lang2Lin_iff).mp hv₃ with ⟨n, _, hv₃eq⟩
                    have huv : u ++ v =
                        List.replicate (2 * n + 1) .a ++ List.replicate (2 * n) .b := by
                      rw [List.nil_append] at hw₃
                      rw [hw₃, hv₃eq, show 2 * n + 1 = (2 * n) + 1 by omega, List.replicate_succ,
                        List.cons_append]
                    have hw_res := preimage_p0_unique n (2 * n) u v hu₂ (hw₂ ▸ hw_init) huv
                    exact ⟨n, hw₂.trans hw_res⟩
                | rejectRead _ _ _ _ =>
                  cases (automaton2Lin1.steps_from_reject_iff).mp
                    ((automaton2Lin1.steps_iff_exists_stepsN).mpr ⟨t₃, ht₃⟩)
                | acceptSentinel _ hacc => simp [automaton2Lin1] at hacc
                | rejectSentinel _ _ =>
                  cases (automaton2Lin1.steps_from_reject_iff).mp
                    ((automaton2Lin1.steps_iff_exists_stepsN).mpr ⟨t₃, ht₃⟩)
                | gotoSentinel _ hgoto _ => simp [automaton2Lin1] at hgoto
          | rejectRead _ _ _ _ =>
            cases (automaton2Lin1.steps_from_reject_iff).mp
              ((automaton2Lin1.steps_iff_exists_stepsN).mpr ⟨t₂, ht₂⟩)
          | acceptSentinel _ hacc => simp [automaton2Lin1] at hacc
          | rejectSentinel _ hrej => simp [automaton2Lin1] at hrej
          | gotoSentinel _ hgoto₂ hq₂ =>
            simp only [automaton2Lin1, SentinelAction.goto.injEq] at hgoto₂
            subst hgoto₂
            have : _ = L2Lin1State.rest .q4 := hq₂; subst this
            have hq4 := (automaton2Lin1_rest_iff .q4 w).mp
              ((automaton2Lin1.steps_iff_exists_stepsN).mpr ⟨t₂, ht₂⟩)
            exact ⟨0, (automaton2Lin_q4_iff w).mp hq4⟩
  · rintro ⟨n, rfl⟩
    refine ⟨.pInit, rfl, ?_⟩
    have hks : List.replicate (2 * n + 1) .a ++ List.replicate (2 * n + 1) .b ∈
        (automaton2Lin1.tau .pInit)∗ := by
      have heq : List.replicate (2 * n + 1) BinChar.a ++ List.replicate (2 * n + 1) BinChar.b =
          List.replicate (2 * n) BinChar.a ++
            ([BinChar.a, BinChar.b] ++ List.replicate (2 * n) BinChar.b) := by
        rw [List.replicate_succ', List.replicate_succ]
        simp [List.append_assoc]
      rw [heq]
      exact append_mem_kstar (replicate_even_a_mem_aa_ab_bb n)
        (append_mem_kstar (mem_kstar_of_mem (Or.inr (Or.inl rfl)))
          (replicate_even_b_mem_aa_ab_bb n))
    refine automaton2Lin1.steps_head (RNFAwtw.Step.gotoSentinel (S := {.p0}) hks rfl rfl) ?_
    cases n with
    | zero =>
      refine automaton2Lin1.steps_head
        (RNFAwtw.Step.gotoSentinel (S := {.rest .q4}) (mem_kstar_of_mem (Or.inr rfl)) rfl rfl) ?_
      exact (automaton2Lin1_rest_iff .q4 [.a, .b]).mpr ((automaton2Lin_q4_iff _).mpr rfl)
    | succ k =>
      have hw : List.replicate (2 * (k + 1) + 1) BinChar.a ++
            List.replicate (2 * (k + 1) + 1) BinChar.b =
          (List.replicate (2 * (k + 1) + 1) BinChar.a ++ [BinChar.b]) ++
            BinChar.b :: List.replicate (2 * k + 1) BinChar.b := by
        have hb : List.replicate (2 * (k + 1) + 1) BinChar.b =
            .b :: .b :: List.replicate (2 * k + 1) .b := by
          rw [show 2 * (k + 1) + 1 = (2 * k + 1 + 1) + 1 by omega, List.replicate_succ,
            List.replicate_succ]
        rw [hb]; simp [List.append_assoc]
      have hw1 : (List.replicate (2 * (k + 1) + 1) BinChar.a ++ [BinChar.b]) ++
            List.replicate (2 * k + 1) BinChar.b =
          BinChar.a :: (List.replicate (2 * (k + 1)) BinChar.a ++
            List.replicate (2 * (k + 1)) BinChar.b) := by
        have ha : List.replicate (2 * (k + 1) + 1) BinChar.a =
            .a :: List.replicate (2 * (k + 1)) .a := List.replicate_succ
        have hb : List.replicate (2 * (k + 1)) BinChar.b =
            .b :: List.replicate (2 * k + 1) .b := by
          rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, List.replicate_succ]
        rw [ha, hb]; simp [List.append_assoc]
      refine automaton2Lin1.steps_head
        (RNFAwtw.Step.read hw (replicate_odd_a_b_mem_aa_ab (k + 1)) rfl) ?_
      rw [hw1]
      refine automaton2Lin1.steps_head
        (RNFAwtw.Step.read (u := []) (a := .a) rfl (Language.nil_mem_kstar _) rfl) ?_
      rw [List.nil_append]
      refine (automaton2Lin1_rest_iff .qInit _).mpr ?_
      have hmem : List.replicate (2 * (k + 1)) .a ++ List.replicate (2 * (k + 1)) .b ∈
          automaton2Lin.language := by
        rw [automaton2Lin_language, mem_lang2Lin_iff]
        exact ⟨k + 1, by omega, rfl⟩
      rcases (RNFAwtw.mem_language_iff automaton2Lin).mp hmem with ⟨q₀, hq₀, hst⟩
      have : q₀ = .qInit := hq₀; subst this
      exact hst

/-- **Lemma `PropL2n1lin`** (`main.tex:492-494`): the language
`L_{2lin1} = { a^{2n+1} b^{2n+1} | n ≥ 0 }` is accepted by a repetitive `DFAwtw`. -/
theorem propL2n1lin : lang2Lin1 ∈ ClassRDFAwtw BinChar :=
  (mem_classRDFAwtw_iff).mpr ⟨L2Lin1State, inferInstance, automaton2Lin1,
    automaton2Lin1_isDeterministic, automaton2Lin1_language⟩

/-! ### Corollary `CorLin`: `L_lin = { a^n b^n | n ≥ 1 } ∈ L(RNFAwtw)` -/

/-- **Corollary `CorLin`** (`main.tex:499-501`): the deterministic linear language
`L_lin = { a^n b^n | n ≥ 1 }` is accepted by a repetitive `NFAwtw`, obtained as the disjoint union
of the `RDFAwtw`s for `L_{2lin}` and `L_{2lin1}`. -/
theorem corLin : langLin ∈ ClassRNFAwtw BinChar := by
  have hunion : langLin = lang2Lin + lang2Lin1 := by
    ext w
    rw [Language.mem_add, mem_langLin_iff, mem_lang2Lin_iff, mem_lang2Lin1_iff]
    constructor
    · rintro ⟨n, hn, rfl⟩
      rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · exact Or.inl ⟨k, by omega, by rw [two_mul]⟩
      · exact Or.inr ⟨k, rfl⟩
    · rintro (⟨k, hk, rfl⟩ | ⟨k, rfl⟩)
      · exact ⟨2 * k, by omega, rfl⟩
      · exact ⟨2 * k + 1, by omega, rfl⟩
  rw [hunion]
  exact classRNFAwtw_add (classRDFAwtw_subset_classRNFAwtw BinChar propL2lin)
    (classRDFAwtw_subset_classRNFAwtw BinChar propL2n1lin)

end Papers.arxiv_2507_15315
