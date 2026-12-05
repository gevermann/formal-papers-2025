module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benedek Nagy, "A Myhill-Nerode Type
   Characterization of 2detLIN Languages", arXiv:2507.15316, https://arxiv.org/abs/2507.15316,
   DOI: https://doi.org/10.4204/EPTCS.422.6. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2507_15316.KRatedLinear

import Mathlib.Data.Fintype.Card

/-!
# Worked Examples (Examples 3 and 4)

This module formalizes Examples 3 and 4 from Benedek Nagy,
*A Myhill-Nerode Type Characterization of 2detLIN Languages* (`arXiv:2507.15316`,
DOI `10.4204/EPTCS.422.6`):

- **Example 3 (`main.tex:574-610`)**: `L = {1^n 0^{3n}}` over `Bool`, its 7-state reachable
  complete deterministic linear automaton `threeRatedAutomaton`, a disproof showing that the
  literal printed classes `C₂, C₅` of `main.tex:580,583` fail completeness and crossing-freeness
  (on words `0` and `11000`), and the repaired index-6 BC matching Algorithm 1 on
  `threeRatedAutomaton`.
- **Example 4 (`main.tex:615-639`)**: even-length palindromes over `Bool`, the exact 10-state
  reachable complete deterministic linear automaton `evenPalindromeAutomaton`, and the exact
  characterization of all 10 states' middle-word languages `L₁..L₈` (showing classes `C₁` and
  `C₃` each have both a left-head state and a right-head state).
-/

public section

namespace Papers.arxiv_2507_15316

/-! ### Private `ofHeadStep` Acceptance-Step Lemmas -/

private theorem mem_zero_lang_iff (w : List Bool) : w ∈ (0 : Language Bool) ↔ False := Iff.rfl

private theorem ofHeadStep_acceptsFrom_nil {Q T : Type*}
    (head : Q → Head) (step : Q → T → Q) (start : Q) (accept : Set Q) (q : Q) :
    [] ∈ (LinearAutomaton.ofHeadStep head step start accept).acceptsFrom q ↔ q ∈ accept := by
  let A := LinearAutomaton.ofHeadStep head step start accept
  have hdet :=
    (LinearAutomaton.isCompleteOneHead_ofHeadStep head step start accept).isStepDeterministic
  rw [LinearAutomaton.mem_acceptsFrom_iff]
  constructor
  · rintro ⟨q', hq', hsteps⟩
    have hqeq : q' = q := hdet.final_state_unique hsteps (A.steps_refl _)
    exact hqeq ▸ hq'
  · intro hq
    exact ⟨q, hq, A.steps_refl _⟩

private theorem ofHeadStep_acceptsFrom_left {Q T : Type*}
    (head : Q → Head) (step : Q → T → Q) (start : Q) (accept : Set Q)
    (q : Q) (hq : head q = Head.left) (a : T) (w : List T) :
    (a :: w) ∈ (LinearAutomaton.ofHeadStep head step start accept).acceptsFrom q ↔
      w ∈ (LinearAutomaton.ofHeadStep head step start accept).acceptsFrom (step q a) := by
  let A := LinearAutomaton.ofHeadStep head step start accept
  have hdet :=
    (LinearAutomaton.isCompleteOneHead_ofHeadStep head step start accept).isStepDeterministic
  have h1 : A.Step (q, a :: w) (step q a, w) :=
    A.step_left (by simp [A, hq])
  rw [LinearAutomaton.mem_acceptsFrom_iff, LinearAutomaton.mem_acceptsFrom_iff]
  constructor
  · rintro ⟨q', hq', hsteps⟩
    rcases A.steps_cases_head hsteps with heq | ⟨b, hstep, hrest⟩
    · exact False.elim (List.cons_ne_nil a w (Prod.mk.inj heq).2)
    · have hb := (LinearAutomaton.isStepDeterministic_iff A).mp hdet q (a :: w) b _ hstep h1
      exact ⟨q', hq', hb ▸ hrest⟩
  · rintro ⟨q', hq', hsteps⟩
    exact ⟨q', hq', A.steps_head h1 hsteps⟩

private theorem ofHeadStep_acceptsFrom_right {Q T : Type*}
    (head : Q → Head) (step : Q → T → Q) (start : Q) (accept : Set Q)
    (q : Q) (hq : head q = Head.right) (w : List T) (a : T) :
    (w ++ [a]) ∈ (LinearAutomaton.ofHeadStep head step start accept).acceptsFrom q ↔
      w ∈ (LinearAutomaton.ofHeadStep head step start accept).acceptsFrom (step q a) := by
  let A := LinearAutomaton.ofHeadStep head step start accept
  have hdet :=
    (LinearAutomaton.isCompleteOneHead_ofHeadStep head step start accept).isStepDeterministic
  have h1 : A.Step (q, w ++ [a]) (step q a, w) :=
    A.step_right (by simp [A, hq])
  rw [LinearAutomaton.mem_acceptsFrom_iff, LinearAutomaton.mem_acceptsFrom_iff]
  constructor
  · rintro ⟨q', hq', hsteps⟩
    rcases A.steps_cases_head hsteps with heq | ⟨b, hstep, hrest⟩
    · exact False.elim
        (List.append_ne_nil_of_right_ne_nil w (List.cons_ne_nil a []) (Prod.mk.inj heq).2)
    · have hb := (LinearAutomaton.isStepDeterministic_iff A).mp hdet q (w ++ [a]) b _ hstep h1
      exact ⟨q', hq', hb ▸ hrest⟩
  · rintro ⟨q', hq', hsteps⟩
    exact ⟨q', hq', A.steps_head h1 hsteps⟩

/-! ### Example 3 (`main.tex:574-610`): `{1^n 0^{3n}}`, Literal BC Disproof & Repair -/

/-- The `3`-rated linear language `{1^n 0^{3n} | n ∈ ℕ}` over `Bool` (`false` = `0`,
`true` = `1`, `main.tex:575`). -/
def threeRatedLang : Language Bool :=
  { w | ∃ n : ℕ, w = List.replicate n true ++ List.replicate (3 * n) false }

/-- The 7 reachable states `q₁, q₅, q₆, p₁, p₂, p₃, p₄` of the automaton in Example 3
(`main.tex:597-609`). -/
inductive ThreeRatedState : Type
  | q1 | q5 | q6 | p1 | p2 | p3 | p4
  deriving DecidableEq

/-- Equivalence `ThreeRatedState ≃ Fin 7` providing `Fintype ThreeRatedState`. -/
def threeRatedStateEquivFin7 : ThreeRatedState ≃ Fin 7 where
  toFun
    | .q1 => 0 | .q5 => 1 | .q6 => 2 | .p1 => 3 | .p2 => 4 | .p3 => 5 | .p4 => 6
  invFun
    | ⟨0, _⟩ => .q1 | ⟨1, _⟩ => .q5 | ⟨2, _⟩ => .q6 | ⟨3, _⟩ => .p1
    | ⟨4, _⟩ => .p2 | ⟨5, _⟩ => .p3 | ⟨6, _⟩ => .p4
  left_inv s := by cases s <;> rfl
  right_inv i := by fin_cases i <;> rfl

instance instFintypeThreeRatedState : Fintype ThreeRatedState :=
  Fintype.ofEquiv (Fin 7) threeRatedStateEquivFin7.symm

/-- Head-direction map for `threeRatedAutomaton`. -/
private def threeRatedHead : ThreeRatedState → Head
  | .q1 | .q5 | .q6 => Head.left
  | .p1 | .p2 | .p3 | .p4 => Head.right

/-- Transition function for `threeRatedAutomaton` (`false` = `0`, `true` = `1`). -/
private def threeRatedStep : ThreeRatedState → Bool → ThreeRatedState
  | .q1, false => .q6 | .q1, true => .p2
  | .q5, false => .q6 | .q5, true => .p3
  | .q6, _ => .q6
  | .p1, false => .q5 | .p1, true => .q6
  | .p2, false => .p3 | .p2, true => .q6
  | .p3, false => .p4 | .p3, true => .q6
  | .p4, false => .p1 | .p4, true => .q6

/-- The 7-state reachable complete deterministic linear automaton of Example 3
(`main.tex:597-609`, `false` = `0`, `true` = `1`). -/
def threeRatedAutomaton : LinearAutomaton ThreeRatedState Bool :=
  LinearAutomaton.ofHeadStep threeRatedHead threeRatedStep .q1 { s | s = .q1 ∨ s = .p1 }

/-- Expected middle-word language for each state of `threeRatedAutomaton`. -/
def threeRatedStateLang : ThreeRatedState → Language Bool
  | .q1 => threeRatedLang
  | .p1 => threeRatedLang
  | .p2 => { w | ∃ n : ℕ, w = List.replicate n true ++ List.replicate (3 * (n + 1)) false }
  | .p3 => { w | ∃ n : ℕ, w = List.replicate n true ++ List.replicate (3 * n + 2) false }
  | .p4 => { w | ∃ n : ℕ, w = List.replicate n true ++ List.replicate (3 * n + 1) false }
  | .q5 => { w | ∃ n : ℕ, w = List.replicate (n + 1) true ++ List.replicate (3 * n + 2) false }
  | .q6 => 0

private theorem threeRatedAutomaton_acceptsFrom (s : ThreeRatedState) (w : List Bool) :
    w ∈ threeRatedAutomaton.acceptsFrom s ↔ w ∈ threeRatedStateLang s := by
  induction hlen : w.length using Nat.strong_induction_on generalizing s w with
  | ind len ih =>
    cases w with
    | nil =>
      dsimp only [threeRatedAutomaton]
      rw [ofHeadStep_acceptsFrom_nil]
      cases s with
      | q1 | p1 =>
        simp only [threeRatedStateLang, threeRatedLang, Set.mem_ofPred_eq, true_or, or_true,
          true_iff]
        exact ⟨0, rfl⟩
      | q6 =>
        simp [threeRatedStateLang]
      | q5 | p2 | p3 | p4 =>
        simp only [threeRatedStateLang, Set.mem_ofPred_eq, reduceCtorEq, or_self, false_iff]
        rintro ⟨n, hn⟩
        have := congrArg List.length hn
        simp at this
    | cons a w' =>
      have hlt : w'.length < len := by simp only [List.length_cons] at hlen; omega
      have hne : a :: w' ≠ [] := List.cons_ne_nil _ _
      have hsplit : (a :: w').dropLast ++ [(a :: w').getLast hne] = a :: w' :=
        List.dropLast_append_getLast hne
      set wl := (a :: w').dropLast
      set b := (a :: w').getLast hne
      have hlt_l : wl.length < len := by
        have := congrArg List.length hsplit
        simp only [List.length_append, List.length_cons] at this
        simp only [List.length_cons] at hlen
        omega
      cases s with
      | q1 =>
        dsimp only [threeRatedAutomaton]
        rw [ofHeadStep_acceptsFrom_left threeRatedHead threeRatedStep .q1 _ .q1 rfl a w']
        change w' ∈ threeRatedAutomaton.acceptsFrom (threeRatedStep .q1 a) ↔ _
        rw [ih w'.length hlt _ w' rfl]
        cases a with
        | false =>
          simp only [threeRatedStep, threeRatedStateLang, mem_zero_lang_iff, false_iff,
            threeRatedLang]
          rintro ⟨n, hn⟩
          cases n with
          | zero => simp at hn
          | succ n' => simp [List.replicate_succ] at hn
        | true =>
          simp only [threeRatedStep, threeRatedStateLang, threeRatedLang]
          constructor
          · rintro ⟨n, rfl⟩
            exact ⟨n + 1, by simp [List.replicate_succ]⟩
          · rintro ⟨n, hn⟩
            cases n with
            | zero => simp at hn
            | succ n' =>
              simp only [List.replicate_succ, List.cons_append, List.cons.injEq, true_and] at hn
              exact ⟨n', hn⟩
      | q5 =>
        dsimp only [threeRatedAutomaton]
        rw [ofHeadStep_acceptsFrom_left threeRatedHead threeRatedStep .q1 _ .q5 rfl a w']
        change w' ∈ threeRatedAutomaton.acceptsFrom (threeRatedStep .q5 a) ↔ _
        rw [ih w'.length hlt _ w' rfl]
        cases a with
        | false =>
          simp only [threeRatedStep, threeRatedStateLang, mem_zero_lang_iff, false_iff]
          rintro ⟨n, hn⟩
          simp [List.replicate_succ] at hn
        | true =>
          simp only [threeRatedStep, threeRatedStateLang]
          constructor
          · rintro ⟨n, rfl⟩
            exact ⟨n, by simp [List.replicate_succ]⟩
          · rintro ⟨n, hn⟩
            simp only [List.replicate_succ, List.cons_append, List.cons.injEq, true_and] at hn
            exact ⟨n, hn⟩
      | q6 =>
        dsimp only [threeRatedAutomaton]
        rw [ofHeadStep_acceptsFrom_left threeRatedHead threeRatedStep .q1 _ .q6 rfl a w']
        change w' ∈ threeRatedAutomaton.acceptsFrom .q6 ↔ _
        rw [ih w'.length hlt _ w' rfl]
        simp [threeRatedStateLang]
      | p1 =>
        rw [← hsplit]
        dsimp only [threeRatedAutomaton]
        rw [ofHeadStep_acceptsFrom_right threeRatedHead threeRatedStep .q1 _ .p1 rfl wl b]
        change wl ∈ threeRatedAutomaton.acceptsFrom (threeRatedStep .p1 b) ↔ _
        rw [ih wl.length hlt_l _ wl rfl]
        cases b with
        | false =>
          simp only [threeRatedStep, threeRatedStateLang, threeRatedLang]
          constructor
          · rintro ⟨n, hwl⟩
            refine ⟨n + 1, ?_⟩
            have h3 : 3 * (n + 1) = (3 * n + 2) + 1 := by omega
            rw [hwl, h3, List.replicate_succ' (n := 3 * n + 2), List.append_assoc]
          · rintro ⟨n, hn⟩
            cases n with
            | zero =>
              have := congrArg List.length hn
              simp at this
            | succ n' =>
              have h3 : 3 * (n' + 1) = (3 * n' + 2) + 1 := by omega
              rw [h3, List.replicate_succ' (n := 3 * n' + 2), ← List.append_assoc] at hn
              exact ⟨n', List.append_cancel_right hn⟩
        | true =>
          simp only [threeRatedStep, threeRatedStateLang, mem_zero_lang_iff, false_iff,
            threeRatedLang]
          rintro ⟨n, hn⟩
          cases n with
          | zero =>
            have := congrArg List.length hn; simp at this
          | succ n' =>
            have h3 : 3 * (n' + 1) = (3 * n' + 2) + 1 := by omega
            rw [h3, List.replicate_succ' (n := 3 * n' + 2), ← List.append_assoc] at hn
            have hlast := congrArg List.getLast? hn
            simp at hlast
      | p2 =>
        rw [← hsplit]
        dsimp only [threeRatedAutomaton]
        rw [ofHeadStep_acceptsFrom_right threeRatedHead threeRatedStep .q1 _ .p2 rfl wl b]
        change wl ∈ threeRatedAutomaton.acceptsFrom (threeRatedStep .p2 b) ↔ _
        rw [ih wl.length hlt_l _ wl rfl]
        cases b with
        | false =>
          simp only [threeRatedStep, threeRatedStateLang]
          constructor
          · rintro ⟨n, hwl⟩
            refine ⟨n, ?_⟩
            have h3 : 3 * (n + 1) = (3 * n + 2) + 1 := by omega
            rw [hwl, h3, List.replicate_succ' (n := 3 * n + 2), List.append_assoc]
          · rintro ⟨n, hn⟩
            have h3 : 3 * (n + 1) = (3 * n + 2) + 1 := by omega
            rw [h3, List.replicate_succ' (n := 3 * n + 2), ← List.append_assoc] at hn
            exact ⟨n, List.append_cancel_right hn⟩
        | true =>
          simp only [threeRatedStep, threeRatedStateLang, mem_zero_lang_iff, false_iff]
          rintro ⟨n, hn⟩
          have h3 : 3 * (n + 1) = (3 * n + 2) + 1 := by omega
          rw [h3, List.replicate_succ' (n := 3 * n + 2), ← List.append_assoc] at hn
          have hlast := congrArg List.getLast? hn
          simp at hlast
      | p3 =>
        rw [← hsplit]
        dsimp only [threeRatedAutomaton]
        rw [ofHeadStep_acceptsFrom_right threeRatedHead threeRatedStep .q1 _ .p3 rfl wl b]
        change wl ∈ threeRatedAutomaton.acceptsFrom (threeRatedStep .p3 b) ↔ _
        rw [ih wl.length hlt_l _ wl rfl]
        cases b with
        | false =>
          simp only [threeRatedStep, threeRatedStateLang]
          constructor
          · rintro ⟨n, hwl⟩
            exact ⟨n, by rw [hwl, List.replicate_succ' (n := 3 * n + 1), List.append_assoc]⟩
          · rintro ⟨n, hn⟩
            rw [List.replicate_succ' (n := 3 * n + 1), ← List.append_assoc] at hn
            exact ⟨n, List.append_cancel_right hn⟩
        | true =>
          simp only [threeRatedStep, threeRatedStateLang, mem_zero_lang_iff, false_iff]
          rintro ⟨n, hn⟩
          rw [List.replicate_succ' (n := 3 * n + 1), ← List.append_assoc] at hn
          have hlast := congrArg List.getLast? hn
          simp at hlast
      | p4 =>
        rw [← hsplit]
        dsimp only [threeRatedAutomaton]
        rw [ofHeadStep_acceptsFrom_right threeRatedHead threeRatedStep .q1 _ .p4 rfl wl b]
        change wl ∈ threeRatedAutomaton.acceptsFrom (threeRatedStep .p4 b) ↔ _
        rw [ih wl.length hlt_l _ wl rfl]
        cases b with
        | false =>
          simp only [threeRatedStep, threeRatedStateLang, threeRatedLang]
          constructor
          · rintro ⟨n, hwl⟩
            exact ⟨n, by rw [hwl, List.replicate_succ' (n := 3 * n), List.append_assoc]⟩
          · rintro ⟨n, hn⟩
            rw [List.replicate_succ' (n := 3 * n), ← List.append_assoc] at hn
            exact ⟨n, List.append_cancel_right hn⟩
        | true =>
          simp only [threeRatedStep, threeRatedStateLang, mem_zero_lang_iff, false_iff]
          rintro ⟨n, hn⟩
          rw [List.replicate_succ' (n := 3 * n), ← List.append_assoc] at hn
          have hlast := congrArg List.getLast? hn
          simp at hlast

/-- **Example 3a (`main.tex:574-610`)**: `threeRatedAutomaton` is complete, one-head
deterministic, all-states-reachable, and accepts `{1^n 0^{3n}}`, which is `3`-rated linear. -/
theorem threeRatedAutomaton_spec :
    threeRatedAutomaton.IsCompleteOneHead ∧
    threeRatedAutomaton.AllStatesReachable ∧
    threeRatedAutomaton.language = threeRatedLang ∧
    IsKRatedLinear 3 1 threeRatedLang := by
  have hcomp : threeRatedAutomaton.IsCompleteOneHead :=
    LinearAutomaton.isCompleteOneHead_ofHeadStep _ _ _ _
  have hlang : threeRatedAutomaton.language = threeRatedLang := by
    rw [← threeRatedAutomaton.acceptsFrom_start]
    exact Language.ext fun w ↦ threeRatedAutomaton_acceptsFrom .q1 w
  have hreach : threeRatedAutomaton.AllStatesReachable := by
    rw [LinearAutomaton.allStatesReachable_iff]
    have hL : ∀ (q : ThreeRatedState) (a : Bool) (q' : ThreeRatedState) (w : List Bool),
        q' ∈ threeRatedAutomaton.stepLeft q a → threeRatedAutomaton.Steps (q, a :: w) (q', w) :=
      fun _ _ _ _ h ↦ threeRatedAutomaton.steps_head (threeRatedAutomaton.step_left h)
        (threeRatedAutomaton.steps_refl _)
    have hR : ∀ (q : ThreeRatedState) (a : Bool) (q' : ThreeRatedState) (w : List Bool),
        q' ∈ threeRatedAutomaton.stepRight q a →
        threeRatedAutomaton.Steps (q, w ++ [a]) (q', w) :=
      fun _ _ _ _ h ↦ threeRatedAutomaton.steps_head (threeRatedAutomaton.step_right h)
        (threeRatedAutomaton.steps_refl _)
    have s_p2 : ∀ w, threeRatedAutomaton.Steps (.q1, true :: w) (.p2, w) :=
      fun w ↦ hL .q1 true .p2 w
        (by simp [threeRatedAutomaton, threeRatedHead, threeRatedStep])
    have s_p3 : ∀ w, threeRatedAutomaton.Steps (.q1, true :: (w ++ [false])) (.p3, w) :=
      fun w ↦ threeRatedAutomaton.steps_trans (s_p2 (w ++ [false])) (hR .p2 false .p3 w
        (by simp [threeRatedAutomaton, threeRatedHead, threeRatedStep]))
    have s_p4 : ∀ w,
        threeRatedAutomaton.Steps (.q1, true :: ((w ++ [false]) ++ [false])) (.p4, w) :=
      fun w ↦ threeRatedAutomaton.steps_trans (s_p3 (w ++ [false])) (hR .p3 false .p4 w
        (by simp [threeRatedAutomaton, threeRatedHead, threeRatedStep]))
    have s_p1 : ∀ w,
        threeRatedAutomaton.Steps
          (.q1, true :: (((w ++ [false]) ++ [false]) ++ [false])) (.p1, w) :=
      fun w ↦ threeRatedAutomaton.steps_trans (s_p4 (w ++ [false])) (hR .p4 false .p1 w
        (by simp [threeRatedAutomaton, threeRatedHead, threeRatedStep]))
    intro s
    cases s with
    | q1 => exact ⟨[], threeRatedAutomaton.steps_refl _⟩
    | q6 =>
      exact ⟨[false], hL .q1 false .q6 []
        (by simp [threeRatedAutomaton, threeRatedHead, threeRatedStep])⟩
    | p2 => exact ⟨[true], s_p2 []⟩
    | p3 => exact ⟨[true, false], s_p3 []⟩
    | p4 => exact ⟨[true, false, false], s_p4 []⟩
    | p1 => exact ⟨[true, false, false, false], s_p1 []⟩
    | q5 =>
      exact ⟨[true, false, false, false, false],
        threeRatedAutomaton.steps_trans (s_p1 [false]) (hR .p1 false .q5 []
          (by simp [threeRatedAutomaton, threeRatedHead, threeRatedStep]))⟩
  classical
  let g : ContextFreeGrammar Bool :=
    { NT := Unit
      initial := ()
      rules :=
        { ⟨(), []⟩,
          ⟨(), [Symbol.terminal true, Symbol.nonterminal (),
                Symbol.terminal false, Symbol.terminal false, Symbol.terminal false]⟩ } }
  have hg_rated : IsRatedLinearGrammar 3 1 g := by
    rw [isRatedLinearGrammar_iff]
    refine ⟨by decide, fun r hr ↦ ?_⟩
    simp only [g, Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with rfl | rfl
    · exact Or.inl ⟨[], rfl⟩
    · exact Or.inr ⟨[true], [false, false, false], (), rfl, rfl, rfl⟩
  have hg_lang : g.language = threeRatedLang := by
    ext w
    rw [mem_language_iff_exists_linDerives hg_rated.isLinearGrammar]
    constructor
    · rintro ⟨r, hd⟩
      generalize hA : g.initial = A at hd
      clear hA
      induction hd with
      | @term _ w₀ hr =>
        simp only [g, Finset.mem_insert, Finset.mem_singleton, ContextFreeRule.mk.injEq,
          true_and] at hr
        rcases hr with h | h
        · exact ⟨0, List.map_injective_iff.mpr (fun _ _ ↦ Symbol.terminal.inj) h⟩
        · have hmem : Symbol.nonterminal () ∈ w₀.map Symbol.terminal := by rw [h]; simp
          simp at hmem
      | @step r' _ B u mid v hr _ ih =>
        cases B
        obtain ⟨n, rfl⟩ := ih
        simp only [g, Finset.mem_insert, Finset.mem_singleton, ContextFreeRule.mk.injEq,
          true_and] at hr
        rcases hr with h | h
        · have hlen := congrArg List.length h; simp at hlen
        · have hu1 : u = [true] := by
            cases u with
            | nil => simp at h
            | cons a u' =>
              cases u' with
              | nil =>
                simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append,
                  List.cons.injEq, Symbol.terminal.injEq] at h
                rw [h.1]
              | cons b u'' =>
                simp only [List.map_cons, List.cons_append, List.cons.injEq] at h
                cases h.2.1
          subst hu1
          simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append,
            List.cons.injEq, true_and] at h
          have hv3 : v = [false, false, false] :=
            List.map_injective_iff.mpr (fun _ _ ↦ Symbol.terminal.inj) h
          subst hv3
          refine ⟨n + 1, ?_⟩
          have h3 : 3 * (n + 1) = 3 * n + 3 := by omega
          rw [List.replicate_succ, h3, List.replicate_add]
          simp [List.append_assoc]
    · rintro ⟨n, rfl⟩
      induction n with
      | zero => exact ⟨0, LinDerives.term (by simp [g])⟩
      | succ n ih =>
        obtain ⟨r, hr⟩ := ih
        have hrule : ⟨(), [true].map Symbol.terminal ++ [Symbol.nonterminal ()] ++
            [false, false, false].map Symbol.terminal⟩ ∈ g.rules := by simp [g]
        refine ⟨r + 1, ?_⟩
        have hcat : [true] ++ (List.replicate n true ++ List.replicate (3 * n) false) ++
            [false, false, false] =
            List.replicate (n + 1) true ++ List.replicate (3 * (n + 1)) false := by
          have h3 : 3 * (n + 1) = 3 * n + 3 := by omega
          rw [List.replicate_succ, h3, List.replicate_add]
          simp [List.append_assoc]
        exact hcat ▸ LinDerives.step hrule hr
  exact ⟨hcomp, hreach, hlang, isKRatedLinear_iff.mpr ⟨by decide, 3, 1, g, rfl, hg_rated, hg_lang⟩⟩

/-- Verbatim `C₁` printed in Example 3 (`main.tex:579`). -/
def example3LiteralC1 : Set (Presu Bool) :=
  { p | ∃ n : ℕ, p = (List.replicate n true, List.replicate (3 * n) false) }

/-- Verbatim `C₂` printed in Example 3 (`main.tex:580`): `{(1^{n+1}, 0^{3n}) | n ∈ ℕ}`. -/
def example3LiteralC2 : Set (Presu Bool) :=
  { p | ∃ n : ℕ, p = (List.replicate (n + 1) true, List.replicate (3 * n) false) }

/-- Verbatim `C₃` printed in Example 3 (`main.tex:581`): `{(1^{n+1}, 0^{3n+1}) | n ∈ ℕ}`. -/
def example3LiteralC3 : Set (Presu Bool) :=
  { p | ∃ n : ℕ, p = (List.replicate (n + 1) true, List.replicate (3 * n + 1) false) }

/-- Verbatim `C₄` printed in Example 3 (`main.tex:582`): `{(1^{n+1}, 0^{3n+2}) | n ∈ ℕ}`. -/
def example3LiteralC4 : Set (Presu Bool) :=
  { p | ∃ n : ℕ, p = (List.replicate (n + 1) true, List.replicate (3 * n + 2) false) }

/-- Verbatim `C₅` printed in Example 3 (`main.tex:583`): `{(1^n, 0^{3n+1}) | n ∈ ℕ}`. -/
def example3LiteralC5 : Set (Presu Bool) :=
  { p | ∃ n : ℕ, p = (List.replicate n true, List.replicate (3 * n + 1) false) }

/-- Verbatim `C₆` printed in Example 3 (`main.tex:584-589`). -/
def example3LiteralC6 : Set (Presu Bool) :=
  { p | ∃ w : List Bool, p = (false :: w, []) } ∪
  { p | ∃ w : List Bool, p = (true :: w, [true]) } ∪
  { p | ∃ (m : ℕ) (w : List Bool),
      p = (List.replicate (m + 1) true ++ w, true :: List.replicate (3 * m + 1) false) } ∪
  { p | ∃ (m : ℕ) (w : List Bool),
      p = (List.replicate (m + 1) true ++ w, true :: List.replicate (3 * m + 2) false) } ∪
  { p | ∃ (m : ℕ) (w : List Bool), 0 < m ∧
      p = (List.replicate m true ++ w, true :: List.replicate (3 * m) false) } ∪
  { p | ∃ (m : ℕ) (w : List Bool), 0 < m ∧
      p = (List.replicate m true ++ false :: w, List.replicate (3 * m + 1) false) }

/-- Verbatim 6-class family printed in Example 3 (`main.tex:579-590`). -/
def example3LiteralBC : Set (Set (Presu Bool)) :=
  {example3LiteralC1, example3LiteralC2, example3LiteralC3,
    example3LiteralC4, example3LiteralC5, example3LiteralC6}

/-- **Disproof of literal printed BC in Example 3 (`main.tex:579-591`)**: with
`C₂ = {(1^{n+1}, 0^{3n}) | n ∈ ℕ}` and `C₅ = {(1^n, 0^{3n+1}) | n ∈ ℕ}` as literally printed,
`example3LiteralBC` is neither complete (word `0` has both `(λ, 0) ∈ C₅` and `(0, λ) ∈ C₆`,
and `(11, 000) ∈ C₂` crosses `(1, 0000) ∈ C₅`) nor crossing-free (`(λ, 0) ∈ C₅` and
`(0, λ) ∈ C₆` form a crossing pair). -/
theorem example3_literalBC_not_complete_and_has_crossing :
    ¬ IsCompleteBC example3LiteralBC ∧ HasCrossingPair example3LiteralBC := by
  have h5 : ([], [false]) ∈ bcPresus example3LiteralBC :=
    mem_bcPresus_iff.mpr ⟨example3LiteralC5, by simp [example3LiteralBC], ⟨0, rfl⟩⟩
  have h6 : ([false], []) ∈ bcPresus example3LiteralBC :=
    mem_bcPresus_iff.mpr ⟨example3LiteralC6, by simp [example3LiteralBC],
      Or.inl (Or.inl (Or.inl (Or.inl (Or.inl ⟨[], rfl⟩))))⟩
  refine ⟨?_, ?_⟩
  · intro hcomp
    obtain ⟨_, _, huniq⟩ := (isCompleteBC_iff.mp hcomp) [false]
    have heq := (huniq ([], [false]) ⟨h5, rfl⟩).trans (huniq ([false], []) ⟨h6, rfl⟩).symm
    exact List.cons_ne_nil false [] (Prod.mk.inj heq).1.symm
  · rw [hasCrossingPair_iff]
    refine ⟨([], [false]), h5, ([false], []), h6, ?_, ?_⟩
    · exact isProperPrefix_iff.mpr ⟨[false], by decide, rfl⟩
    · exact isProperSuffix_iff.mpr ⟨[false], by decide, rfl⟩

/-- Repaired BC for Example 3 (`main.tex:579-590`) obtained by merging the Algorithm 1
pseudo BC of `threeRatedAutomaton` (matching `C₂' = {(1, λ)}` and
`C₅' = {(1^{n+1}, 0^{3n+4}) | n ∈ ℕ}`). -/
def example3RepairedBC : Set (Set (Presu Bool)) :=
  mergePseudoBC threeRatedLang (algo1PseudoBC threeRatedAutomaton)

/-- **Repaired Example 3 BC**: merging the Algorithm 1 pseudo BC of `threeRatedAutomaton`
produces a complete, crossing-free BC for `{1^n 0^{3n}}` of index `6`. -/
theorem example3_repairedBC_spec :
    IsBC threeRatedLang example3RepairedBC ∧
    IsCompleteBC example3RepairedBC ∧
    ¬ HasCrossingPair example3RepairedBC ∧
    example3RepairedBC.Finite ∧
    example3RepairedBC.ncard = 6 := by
  have hcomp := threeRatedAutomaton_spec.1
  have hreach := threeRatedAutomaton_spec.2.1
  have hlang := threeRatedAutomaton_spec.2.2.1
  obtain ⟨hpBC, hcompP, _, hfinP⟩ := claim1_algo1 hcomp
  have hncP := claim2_algo1_no_crossing hcomp
  have hBC : IsBC threeRatedLang example3RepairedBC :=
    isBC_mergePseudoBC threeRatedLang (algo1PseudoBC threeRatedAutomaton)
  have hcompBC : IsCompleteBC example3RepairedBC :=
    (isCompleteBC_mergePseudoBC_iff threeRatedLang _).mpr hcompP
  have hncBC : ¬ HasCrossingPair example3RepairedBC := by
    rw [example3RepairedBC, hasCrossingPair_mergePseudoBC_iff]
    exact hncP
  have hfinBC : example3RepairedBC.Finite := by
    obtain ⟨f, hsurj⟩ := exists_surjOn_mergePseudoBC (hlang ▸ hpBC)
    exact ((hfinP (Finite.of_fintype _)).1.image f).subset hsurj
  -- Pairwise language comparison of the 7 states: only `(q1, p1)` share a language.
  have hstate_eq_iff : ∀ s₁ s₂ : ThreeRatedState,
      threeRatedAutomaton.acceptsFrom s₁ = threeRatedAutomaton.acceptsFrom s₂ ↔
        (s₁ = s₂ ∨ (s₁ = .q1 ∧ s₂ = .p1) ∨ (s₁ = .p1 ∧ s₂ = .q1)) := by
    have hq1_0 : [] ∈ threeRatedStateLang .q1 := ⟨0, rfl⟩
    have hp2_3 : [false, false, false] ∈ threeRatedStateLang .p2 := ⟨0, rfl⟩
    have hp3_2 : [false, false] ∈ threeRatedStateLang .p3 := ⟨0, rfl⟩
    have hp4_1 : [false] ∈ threeRatedStateLang .p4 := ⟨0, rfl⟩
    have hq5_12 : [true, false, false] ∈ threeRatedStateLang .q5 := ⟨0, rfl⟩
    have hnot_nil : ∀ s : ThreeRatedState, s ≠ .q1 → s ≠ .p1 → [] ∉ threeRatedStateLang s := by
      intro s h1 h2 hmem
      cases s with
      | q1 => exact h1 rfl
      | p1 => exact h2 rfl
      | p2 => obtain ⟨n, hn⟩ := hmem; have := congrArg List.length hn; simp at this
      | p3 => obtain ⟨n, hn⟩ := hmem; have := congrArg List.length hn; simp at this
      | p4 => obtain ⟨n, hn⟩ := hmem; have := congrArg List.length hn; simp at this
      | q5 => obtain ⟨n, hn⟩ := hmem; have := congrArg List.length hn; simp at this
      | q6 => exact (mem_zero_lang_iff _).mp hmem
    have hnot_f3 : ∀ s : ThreeRatedState, s ≠ .p2 →
        [false, false, false] ∉ threeRatedStateLang s := by
      intro s hs hmem
      cases s with
      | p2 => exact hs rfl
      | q1 | p1 =>
        obtain ⟨n, hn⟩ := hmem; cases n with
        | zero => simp at hn
        | succ n' => simp [List.replicate_succ] at hn
      | p3 =>
        obtain ⟨n, hn⟩ := hmem; cases n with
        | zero => simp at hn
        | succ n' => simp [List.replicate_succ] at hn
      | p4 =>
        obtain ⟨n, hn⟩ := hmem; cases n with
        | zero => simp at hn
        | succ n' => simp [List.replicate_succ] at hn
      | q5 => obtain ⟨n, hn⟩ := hmem; simp [List.replicate_succ] at hn
      | q6 => exact (mem_zero_lang_iff _).mp hmem
    have hnot_f2 : ∀ s : ThreeRatedState, s ≠ .p3 →
        [false, false] ∉ threeRatedStateLang s := by
      intro s hs hmem
      cases s with
      | p3 => exact hs rfl
      | q1 | p1 =>
        obtain ⟨n, hn⟩ := hmem; cases n with
        | zero => simp at hn
        | succ n' => simp [List.replicate_succ] at hn
      | p2 =>
        obtain ⟨n, hn⟩ := hmem; cases n with
        | zero => simp at hn
        | succ n' => simp [List.replicate_succ] at hn
      | p4 =>
        obtain ⟨n, hn⟩ := hmem; cases n with
        | zero => simp at hn
        | succ n' => simp [List.replicate_succ] at hn
      | q5 => obtain ⟨n, hn⟩ := hmem; simp [List.replicate_succ] at hn
      | q6 => exact (mem_zero_lang_iff _).mp hmem
    have hnot_f1 : ∀ s : ThreeRatedState, s ≠ .p4 → [false] ∉ threeRatedStateLang s := by
      intro s hs hmem
      cases s with
      | p4 => exact hs rfl
      | q1 | p1 =>
        obtain ⟨n, hn⟩ := hmem; cases n with
        | zero => simp at hn
        | succ n' => simp [List.replicate_succ] at hn
      | p2 =>
        obtain ⟨n, hn⟩ := hmem; cases n with
        | zero => simp at hn
        | succ n' => simp [List.replicate_succ] at hn
      | p3 =>
        obtain ⟨n, hn⟩ := hmem; cases n with
        | zero => simp at hn
        | succ n' => simp [List.replicate_succ] at hn
      | q5 => obtain ⟨n, hn⟩ := hmem; simp [List.replicate_succ] at hn
      | q6 => exact (mem_zero_lang_iff _).mp hmem
    have hnot_tf2 : ∀ s : ThreeRatedState, s ≠ .q5 →
        [true, false, false] ∉ threeRatedStateLang s := by
      intro s hs hmem
      cases s with
      | q5 => exact hs rfl
      | q1 | p1 =>
        obtain ⟨n, hn⟩ := hmem
        have := congrArg List.length hn
        simp only [List.length_cons, List.length_nil, List.length_append,
          List.length_replicate] at this
        omega
      | p2 =>
        obtain ⟨n, hn⟩ := hmem
        cases n with
        | zero => simp at hn
        | succ n' =>
          have := congrArg List.length hn
          simp only [List.length_cons, List.length_nil, List.length_append,
            List.length_replicate] at this
          omega
      | p3 =>
        obtain ⟨n, hn⟩ := hmem
        have := congrArg List.length hn
        simp only [List.length_cons, List.length_nil, List.length_append,
          List.length_replicate] at this
        omega
      | p4 =>
        obtain ⟨n, hn⟩ := hmem
        have := congrArg List.length hn
        simp only [List.length_cons, List.length_nil, List.length_append,
          List.length_replicate] at this
        omega
      | q6 => exact (mem_zero_lang_iff _).mp hmem
    intro s₁ s₂
    constructor
    · intro heq
      have hL : threeRatedStateLang s₁ = threeRatedStateLang s₂ := by
        ext w
        rw [← threeRatedAutomaton_acceptsFrom, ← threeRatedAutomaton_acceptsFrom, heq]
      cases s₁ with
      | q1 =>
        cases s₂ with
        | q1 => exact Or.inl rfl
        | p1 => exact Or.inr (Or.inl ⟨rfl, rfl⟩)
        | q5 | q6 | p2 | p3 | p4 =>
          exact False.elim (hnot_nil _ (by decide) (by decide) (hL ▸ hq1_0))
      | p1 =>
        cases s₂ with
        | p1 => exact Or.inl rfl
        | q1 => exact Or.inr (Or.inr ⟨rfl, rfl⟩)
        | q5 | q6 | p2 | p3 | p4 =>
          exact False.elim (hnot_nil _ (by decide) (by decide) (hL ▸ hq1_0))
      | p2 =>
        cases s₂ with
        | p2 => exact Or.inl rfl
        | q1 | p1 | q5 | q6 | p3 | p4 =>
          exact False.elim (hnot_f3 _ (by decide) (hL ▸ hp2_3))
      | p3 =>
        cases s₂ with
        | p3 => exact Or.inl rfl
        | q1 | p1 | q5 | q6 | p2 | p4 =>
          exact False.elim (hnot_f2 _ (by decide) (hL ▸ hp3_2))
      | p4 =>
        cases s₂ with
        | p4 => exact Or.inl rfl
        | q1 | p1 | q5 | q6 | p2 | p3 =>
          exact False.elim (hnot_f1 _ (by decide) (hL ▸ hp4_1))
      | q5 =>
        cases s₂ with
        | q5 => exact Or.inl rfl
        | q1 | p1 | q6 | p2 | p3 | p4 =>
          exact False.elim (hnot_tf2 _ (by decide) (hL ▸ hq5_12))
      | q6 =>
        cases s₂ with
        | q6 => exact Or.inl rfl
        | q1 | p1 => exact False.elim (hnot_nil .q6 (by decide) (by decide) (hL.symm ▸ hq1_0))
        | p2 => exact False.elim (hnot_f3 .q6 (by decide) (hL.symm ▸ hp2_3))
        | p3 => exact False.elim (hnot_f2 .q6 (by decide) (hL.symm ▸ hp3_2))
        | p4 => exact False.elim (hnot_f1 .q6 (by decide) (hL.symm ▸ hp4_1))
        | q5 => exact False.elim (hnot_tf2 .q6 (by decide) (hL.symm ▸ hq5_12))
    · rintro (rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · rfl
      · ext w; rw [threeRatedAutomaton_acceptsFrom, threeRatedAutomaton_acceptsFrom]; rfl
      · ext w; rw [threeRatedAutomaton_acceptsFrom, threeRatedAutomaton_acceptsFrom]; rfl
  let sixStates : Fin 6 → ThreeRatedState
    | ⟨0, _⟩ => .q1
    | ⟨1, _⟩ => .p2
    | ⟨2, _⟩ => .p3
    | ⟨3, _⟩ => .p4
    | ⟨4, _⟩ => .q5
    | ⟨5, _⟩ => .q6
  have hcls_nonempty : ∀ s : ThreeRatedState, (algo1Class threeRatedAutomaton s).Nonempty := by
    intro s
    obtain ⟨w, hw⟩ := (LinearAutomaton.allStatesReachable_iff threeRatedAutomaton).mp hreach s
    obtain ⟨u, v, ht⟩ := threeRatedAutomaton.exists_traceSteps_of_steps hw
    exact ⟨(u, v), (mem_algo1Class_iff threeRatedAutomaton s (u, v)).mpr
      (by simpa [ht.word_eq_of_nil] using ht)⟩
  have hpeq_state : ∀ {s₁ s₂ : ThreeRatedState} {p₁ p₂ : Presu Bool},
      p₁ ∈ algo1Class threeRatedAutomaton s₁ → p₂ ∈ algo1Class threeRatedAutomaton s₂ →
      (PresuEquiv threeRatedLang p₁ p₂ ↔
        threeRatedAutomaton.acceptsFrom s₁ = threeRatedAutomaton.acceptsFrom s₂) := by
    intro s₁ s₂ p₁ p₂ hp₁ hp₂
    have ht₁ := (mem_algo1Class_iff threeRatedAutomaton s₁ p₁).mp hp₁
    have ht₂ := (mem_algo1Class_iff threeRatedAutomaton s₂ p₂).mp hp₂
    rw [presuEquiv_iff_twoSidedQuotient_eq, ← hlang,
      hcomp.isStepDeterministic.twoSidedQuotient_eq_acceptsFrom ht₁,
      hcomp.isStepDeterministic.twoSidedQuotient_eq_acceptsFrom ht₂]
  let repPresu (s : ThreeRatedState) : Presu Bool := (hcls_nonempty s).choose
  have hrep_mem (s : ThreeRatedState) : repPresu s ∈ algo1Class threeRatedAutomaton s :=
    (hcls_nonempty s).choose_spec
  let f : Fin 6 → Set (Presu Bool) := fun i ↦
    { p' ∈ bcPresus (algo1PseudoBC threeRatedAutomaton) |
      PresuEquiv threeRatedLang (repPresu (sixStates i)) p' }
  have hrange : example3RepairedBC = Set.range f := by
    ext E
    rw [example3RepairedBC, mem_mergePseudoBC_iff]
    constructor
    · rintro ⟨p, hp, rfl⟩
      obtain ⟨C, hC, hpC⟩ := mem_bcPresus_iff.mp hp
      obtain ⟨s, rfl, _⟩ := (mem_algo1PseudoBC_iff threeRatedAutomaton C).mp hC
      have hex : ∃ i : Fin 6,
          threeRatedAutomaton.acceptsFrom (sixStates i) = threeRatedAutomaton.acceptsFrom s := by
        cases s
        · exact ⟨0, rfl⟩
        · exact ⟨4, rfl⟩
        · exact ⟨5, rfl⟩
        · exact ⟨0, (hstate_eq_iff .q1 .p1).mpr (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩
        · exact ⟨1, rfl⟩
        · exact ⟨2, rfl⟩
        · exact ⟨3, rfl⟩
      obtain ⟨i, hi⟩ := hex
      refine ⟨i, ?_⟩
      have hpeq_ip : PresuEquiv threeRatedLang (repPresu (sixStates i)) p :=
        (hpeq_state (hrep_mem (sixStates i)) hpC).mpr hi
      ext p'
      simp only [f, Set.mem_ofPred_eq, and_congr_right_iff]
      intro _
      exact ⟨fun h ↦ presuEquiv_trans (presuEquiv_symm hpeq_ip) h,
        fun h ↦ presuEquiv_trans hpeq_ip h⟩
    · rintro ⟨i, rfl⟩
      have hmem : repPresu (sixStates i) ∈ bcPresus (algo1PseudoBC threeRatedAutomaton) :=
        mem_bcPresus_iff.mpr ⟨algo1Class threeRatedAutomaton (sixStates i),
          (mem_algo1PseudoBC_iff _ _).mpr ⟨sixStates i, rfl, hcls_nonempty _⟩,
          hrep_mem (sixStates i)⟩
      exact ⟨repPresu (sixStates i), hmem, rfl⟩
  have hfinj : Function.Injective f := by
    intro i j hij
    have hmem_j : repPresu (sixStates j) ∈ f j :=
      ⟨mem_bcPresus_iff.mpr ⟨algo1Class threeRatedAutomaton (sixStates j),
          (mem_algo1PseudoBC_iff _ _).mpr ⟨sixStates j, rfl, hcls_nonempty _⟩,
          hrep_mem (sixStates j)⟩,
        presuEquiv_refl _ _⟩
    rw [← hij] at hmem_j
    have heq := (hpeq_state (hrep_mem (sixStates i)) (hrep_mem (sixStates j))).mp hmem_j.2
    have hst := (hstate_eq_iff (sixStates i) (sixStates j)).mp heq
    fin_cases i <;> fin_cases j <;> simp_all [sixStates]
  have hncard : example3RepairedBC.ncard = 6 := by
    rw [hrange, Set.ncard_range_of_injective hfinj, Nat.card_eq_fintype_card, Fintype.card_fin]
  exact ⟨hBC, hcompBC, hncBC, hfinBC, hncard⟩

/-! ### Example 4 (`main.tex:615-639`): Even-Length Palindromes over `{a, b}` -/

/-- The language of even-length palindromes over `Bool` (`false` = `a`, `true` = `b`,
`main.tex:616`). -/
def evenPalindromeLang : Language Bool :=
  { w | w = w.reverse ∧ Even w.length }

/-- The 10 states `q₁, p₁, p₂, q₃, p₃, p₄, p₅, q₆, q₇, q₈` of Example 4 (`main.tex:620`). -/
inductive EvenPalState : Type
  | q1 | p1 | p2 | q3 | p3 | p4 | p5 | q6 | q7 | q8
  deriving DecidableEq

/-- Equivalence `EvenPalState ≃ Fin 10` providing `Fintype EvenPalState`. -/
def evenPalStateEquivFin10 : EvenPalState ≃ Fin 10 where
  toFun
    | .q1 => 0 | .p1 => 1 | .p2 => 2 | .q3 => 3 | .p3 => 4
    | .p4 => 5 | .p5 => 6 | .q6 => 7 | .q7 => 8 | .q8 => 9
  invFun
    | ⟨0, _⟩ => .q1 | ⟨1, _⟩ => .p1 | ⟨2, _⟩ => .p2 | ⟨3, _⟩ => .q3 | ⟨4, _⟩ => .p3
    | ⟨5, _⟩ => .p4 | ⟨6, _⟩ => .p5 | ⟨7, _⟩ => .q6 | ⟨8, _⟩ => .q7 | ⟨9, _⟩ => .q8
  left_inv s := by cases s <;> rfl
  right_inv i := by fin_cases i <;> rfl

instance instFintypeEvenPalState : Fintype EvenPalState :=
  Fintype.ofEquiv (Fin 10) evenPalStateEquivFin10.symm

/-- Head-direction map for `evenPalindromeAutomaton`. -/
private def evenPalHead : EvenPalState → Head
  | .q1 | .q3 | .q6 | .q7 | .q8 => Head.left
  | .p1 | .p2 | .p3 | .p4 | .p5 => Head.right

/-- Transition function for `evenPalindromeAutomaton` (`false` = `a`, `true` = `b`). -/
private def evenPalStep : EvenPalState → Bool → EvenPalState
  | .q1, false => .p2 | .q1, true => .q3
  | .p1, false => .q8 | .p1, true => .q6
  | .p2, false => .q1 | .p2, true => .q7
  | .q3, false => .p4 | .q3, true => .p5
  | .p3, false => .q7 | .p3, true => .p1
  | .p4, false => .q7 | .p4, true => .p2
  | .p5, false => .q7 | .p5, true => .p3
  | .q6, false => .q7 | .q6, true => .p1
  | .q7, _ => .q7
  | .q8, false => .p1 | .q8, true => .q7

/-- The 10-state complete deterministic linear automaton of Example 4 (`main.tex:618-626`,
`false` = `a`, `true` = `b`). -/
def evenPalindromeAutomaton : LinearAutomaton EvenPalState Bool :=
  LinearAutomaton.ofHeadStep evenPalHead evenPalStep .q1 { s | s = .q1 ∨ s = .p1 ∨ s = .p5 }

/-- The eight middle-word languages `L₁..L₈` listed in Example 4 (`main.tex:630-637`). -/
def evenPalStateLang : EvenPalState → Language Bool
  | .q1 => evenPalindromeLang
  | .p1 => evenPalindromeLang
  | .p2 => { w | ∃ u ∈ evenPalindromeLang, w = u ++ [false] }
  | .q3 => { w | ∃ u ∈ evenPalindromeLang, w = u ++ [true] }
  | .p3 => { w | ∃ u ∈ evenPalindromeLang, w = u ++ [true] }
  | .p4 => { w | ∃ u ∈ evenPalindromeLang, w = u ++ [false, true] }
  | .p5 => { w | w = [] ∨ ∃ u ∈ evenPalindromeLang, w = u ++ [true, true] }
  | .q6 => { w | ∃ u ∈ evenPalindromeLang, w = true :: u }
  | .q7 => 0
  | .q8 => { w | ∃ u ∈ evenPalindromeLang, w = false :: u }

private theorem cons_mem_evenPalindromeLang_iff (a : Bool) (w : List Bool) :
    (a :: w) ∈ evenPalindromeLang ↔ ∃ u ∈ evenPalindromeLang, w = u ++ [a] := by
  constructor
  · rintro ⟨hrev, heven⟩
    cases w with
    | nil =>
      simp only [List.length_singleton] at heven
      obtain ⟨k, hk⟩ := heven
      omega
    | cons b w' =>
      have hne : b :: w' ≠ [] := List.cons_ne_nil _ _
      have hsplit : (b :: w').dropLast ++ [(b :: w').getLast hne] = b :: w' :=
        List.dropLast_append_getLast hne
      set u := (b :: w').dropLast
      set c := (b :: w').getLast hne
      have hcat : a :: (u ++ [c]) = a :: b :: w' := congrArg (List.cons a) hsplit
      have hrev' : a :: (u ++ [c]) = (a :: (u ++ [c])).reverse := hcat ▸ hrev
      rw [List.reverse_cons, List.reverse_append, List.reverse_singleton,
        List.singleton_append, List.cons_append] at hrev'
      rcases List.cons.inj hrev' with ⟨hac, hurev⟩
      have hurev' : u ++ [a] = u.reverse ++ [a] := by
        simpa [List.append_assoc, hac] using hurev
      have hu_pal : u = u.reverse := List.append_cancel_right hurev'
      have hu_even : Even u.length := by
        have hlen := congrArg List.length hcat
        simp only [List.length_cons, List.length_append, List.length_nil] at hlen
        obtain ⟨k, hk⟩ := heven
        simp only [List.length_cons] at hk
        exact ⟨k - 1, by omega⟩
      exact ⟨u, ⟨hu_pal, hu_even⟩, by rw [hac]; exact hsplit.symm⟩
  · rintro ⟨u, ⟨hu_pal, hu_even⟩, rfl⟩
    refine ⟨?_, ?_⟩
    · simp [← hu_pal]
    · obtain ⟨k, hk⟩ := hu_even
      exact ⟨k + 1, by simp [hk]; omega⟩

private theorem append_singleton_mem_evenPalindromeLang_iff (w : List Bool) (a : Bool) :
    (w ++ [a]) ∈ evenPalindromeLang ↔ ∃ u ∈ evenPalindromeLang, w = a :: u := by
  constructor
  · intro h
    have hrev : (w ++ [a]).reverse ∈ evenPalindromeLang := h.1 ▸ h
    simp only [List.reverse_append, List.reverse_singleton, List.singleton_append] at hrev
    obtain ⟨u, ⟨hu_pal, hu_even⟩, hu_eq⟩ := (cons_mem_evenPalindromeLang_iff a w.reverse).mp hrev
    have hw : w = a :: u.reverse := by
      have := congrArg List.reverse hu_eq
      simpa using this
    exact ⟨u, ⟨hu_pal, hu_even⟩, by simpa [← hu_pal] using hw⟩
  · rintro ⟨u, ⟨hu_pal, hu_even⟩, rfl⟩
    have := (cons_mem_evenPalindromeLang_iff a (u ++ [a])).mpr ⟨u, ⟨hu_pal, hu_even⟩, rfl⟩
    simpa [List.cons_append] using this

/-- **Example 4 (`main.tex:615-639`)**: `evenPalindromeAutomaton` is complete, one-head
deterministic, all-states-reachable, accepts `evenPalindromeLang`, and every state's
`acceptsFrom` language equals the exact language `L₁..L₈` listed in `main.tex:630-637`
(in particular `q₁` and `p₁` share `L₁`, and `q₃` and `p₃` share `L₃`). -/
theorem evenPalindromeAutomaton_spec :
    evenPalindromeAutomaton.IsCompleteOneHead ∧
    evenPalindromeAutomaton.AllStatesReachable ∧
    evenPalindromeAutomaton.language = evenPalindromeLang ∧
    (∀ s : EvenPalState, evenPalindromeAutomaton.acceptsFrom s = evenPalStateLang s) := by
  have hcomp : evenPalindromeAutomaton.IsCompleteOneHead :=
    LinearAutomaton.isCompleteOneHead_ofHeadStep _ _ _ _
  have hacc : ∀ (s : EvenPalState) (w : List Bool),
      w ∈ evenPalindromeAutomaton.acceptsFrom s ↔ w ∈ evenPalStateLang s := by
    intro s w
    induction hlen : w.length using Nat.strong_induction_on generalizing s w with
    | ind len ih =>
      cases w with
      | nil =>
        dsimp only [evenPalindromeAutomaton]
        rw [ofHeadStep_acceptsFrom_nil]
        cases s with
        | q1 | p1 =>
          simp only [evenPalStateLang, evenPalindromeLang, Set.mem_ofPred_eq, true_or, or_true,
            true_iff]
          exact ⟨rfl, ⟨0, rfl⟩⟩
        | p5 =>
          simp only [evenPalStateLang, Set.mem_ofPred_eq, or_true, true_iff]
          exact Or.inl rfl
        | q7 =>
          simp [evenPalStateLang]
        | p2 | q3 | p3 | p4 | q6 | q8 =>
          simp only [evenPalStateLang, Set.mem_ofPred_eq, reduceCtorEq, or_self, false_iff]
          rintro ⟨u, _, hu⟩
          have := congrArg List.length hu
          simp at this
      | cons a w' =>
        have hlt : w'.length < len := by simp only [List.length_cons] at hlen; omega
        have hne : a :: w' ≠ [] := List.cons_ne_nil _ _
        have hsplit : (a :: w').dropLast ++ [(a :: w').getLast hne] = a :: w' :=
          List.dropLast_append_getLast hne
        set wl := (a :: w').dropLast
        set b := (a :: w').getLast hne
        have hlt_l : wl.length < len := by
          have := congrArg List.length hsplit
          simp only [List.length_append, List.length_cons] at this
          simp only [List.length_cons] at hlen
          omega
        cases s with
        | q1 =>
          dsimp only [evenPalindromeAutomaton]
          rw [ofHeadStep_acceptsFrom_left evenPalHead evenPalStep .q1 _ .q1 rfl a w']
          change w' ∈ evenPalindromeAutomaton.acceptsFrom (evenPalStep .q1 a) ↔ _
          rw [ih w'.length hlt _ w' rfl]
          cases a with
          | false => exact (cons_mem_evenPalindromeLang_iff false w').symm
          | true => exact (cons_mem_evenPalindromeLang_iff true w').symm
        | p1 =>
          rw [← hsplit]
          dsimp only [evenPalindromeAutomaton]
          rw [ofHeadStep_acceptsFrom_right evenPalHead evenPalStep .q1 _ .p1 rfl wl b]
          change wl ∈ evenPalindromeAutomaton.acceptsFrom (evenPalStep .p1 b) ↔ _
          rw [ih wl.length hlt_l _ wl rfl]
          cases b with
          | false => exact (append_singleton_mem_evenPalindromeLang_iff wl false).symm
          | true => exact (append_singleton_mem_evenPalindromeLang_iff wl true).symm
        | p2 =>
          rw [← hsplit]
          dsimp only [evenPalindromeAutomaton]
          rw [ofHeadStep_acceptsFrom_right evenPalHead evenPalStep .q1 _ .p2 rfl wl b]
          change wl ∈ evenPalindromeAutomaton.acceptsFrom (evenPalStep .p2 b) ↔ _
          rw [ih wl.length hlt_l _ wl rfl]
          cases b with
          | false =>
            simp only [evenPalStep, evenPalStateLang]
            exact ⟨fun h ↦ ⟨wl, h, rfl⟩, fun ⟨u, hu, heq⟩ ↦ List.append_cancel_right heq ▸ hu⟩
          | true =>
            simp only [evenPalStep, evenPalStateLang, mem_zero_lang_iff, false_iff]
            rintro ⟨u, _, heq⟩
            have hlast := congrArg List.getLast? heq
            simp at hlast
        | q3 =>
          dsimp only [evenPalindromeAutomaton]
          rw [ofHeadStep_acceptsFrom_left evenPalHead evenPalStep .q1 _ .q3 rfl a w']
          change w' ∈ evenPalindromeAutomaton.acceptsFrom (evenPalStep .q3 a) ↔ _
          rw [ih w'.length hlt _ w' rfl]
          cases a with
          | false =>
            simp only [evenPalStep, evenPalStateLang]
            constructor
            · rintro ⟨u, hu, rfl⟩
              refine ⟨false :: u ++ [false], ?_, by simp [List.append_assoc]⟩
              exact (cons_mem_evenPalindromeLang_iff false (u ++ [false])).mpr ⟨u, hu, rfl⟩
            · rintro ⟨p, hp, hpeq⟩
              cases p with
              | nil => simp at hpeq
              | cons c p' =>
                rcases List.cons.inj hpeq with ⟨rfl, hw'⟩
                obtain ⟨u, hu, rfl⟩ := (cons_mem_evenPalindromeLang_iff false p').mp hp
                exact ⟨u, hu, by simpa [List.append_assoc] using hw'⟩
          | true =>
            simp only [evenPalStep, evenPalStateLang]
            constructor
            · rintro (rfl | ⟨u, hu, rfl⟩)
              · exact ⟨[], ⟨rfl, ⟨0, rfl⟩⟩, rfl⟩
              · refine ⟨true :: u ++ [true], ?_, by simp [List.append_assoc]⟩
                exact (cons_mem_evenPalindromeLang_iff true (u ++ [true])).mpr ⟨u, hu, rfl⟩
            · rintro ⟨p, hp, hpeq⟩
              cases p with
              | nil =>
                simp only [List.nil_append, List.cons.injEq, true_and] at hpeq
                exact Or.inl hpeq
              | cons c p' =>
                rcases List.cons.inj hpeq with ⟨rfl, hw'⟩
                obtain ⟨u, hu, rfl⟩ := (cons_mem_evenPalindromeLang_iff true p').mp hp
                exact Or.inr ⟨u, hu, by simpa [List.append_assoc] using hw'⟩
        | p3 =>
          rw [← hsplit]
          dsimp only [evenPalindromeAutomaton]
          rw [ofHeadStep_acceptsFrom_right evenPalHead evenPalStep .q1 _ .p3 rfl wl b]
          change wl ∈ evenPalindromeAutomaton.acceptsFrom (evenPalStep .p3 b) ↔ _
          rw [ih wl.length hlt_l _ wl rfl]
          cases b with
          | false =>
            simp only [evenPalStep, evenPalStateLang, mem_zero_lang_iff, false_iff]
            rintro ⟨u, _, heq⟩
            have hlast := congrArg List.getLast? heq
            simp at hlast
          | true =>
            simp only [evenPalStep, evenPalStateLang]
            exact ⟨fun h ↦ ⟨wl, h, rfl⟩, fun ⟨u, hu, heq⟩ ↦ List.append_cancel_right heq ▸ hu⟩
        | p4 =>
          rw [← hsplit]
          dsimp only [evenPalindromeAutomaton]
          rw [ofHeadStep_acceptsFrom_right evenPalHead evenPalStep .q1 _ .p4 rfl wl b]
          change wl ∈ evenPalindromeAutomaton.acceptsFrom (evenPalStep .p4 b) ↔ _
          rw [ih wl.length hlt_l _ wl rfl]
          cases b with
          | false =>
            simp only [evenPalStep, evenPalStateLang, mem_zero_lang_iff, false_iff]
            rintro ⟨u, _, heq⟩
            have hlast := congrArg List.getLast? heq
            simp at hlast
          | true =>
            simp only [evenPalStep, evenPalStateLang]
            constructor
            · rintro ⟨u, hu, hwl⟩
              exact ⟨u, hu, by rw [hwl]; simp [List.append_assoc]⟩
            · rintro ⟨u, hu, heq⟩
              have heq' : wl ++ [true] = (u ++ [false]) ++ [true] := by
                simpa [List.append_assoc] using heq
              exact ⟨u, hu, List.append_cancel_right heq'⟩
        | p5 =>
          rw [← hsplit]
          dsimp only [evenPalindromeAutomaton]
          rw [ofHeadStep_acceptsFrom_right evenPalHead evenPalStep .q1 _ .p5 rfl wl b]
          change wl ∈ evenPalindromeAutomaton.acceptsFrom (evenPalStep .p5 b) ↔ _
          rw [ih wl.length hlt_l _ wl rfl]
          cases b with
          | false =>
            simp only [evenPalStep, evenPalStateLang, mem_zero_lang_iff, false_iff]
            rintro (hnil | ⟨u, _, heq⟩)
            · exact List.append_ne_nil_of_right_ne_nil wl (List.cons_ne_nil false []) hnil
            · have hlast := congrArg List.getLast? heq
              simp at hlast
          | true =>
            simp only [evenPalStep, evenPalStateLang]
            constructor
            · rintro ⟨u, hu, hwl⟩
              exact Or.inr ⟨u, hu, by rw [hwl]; simp [List.append_assoc]⟩
            · rintro (hnil | ⟨u, hu, heq⟩)
              · exact False.elim
                  (List.append_ne_nil_of_right_ne_nil wl (List.cons_ne_nil true []) hnil)
              · have heq' : wl ++ [true] = (u ++ [true]) ++ [true] := by
                  simpa [List.append_assoc] using heq
                exact ⟨u, hu, List.append_cancel_right heq'⟩
        | q6 =>
          dsimp only [evenPalindromeAutomaton]
          rw [ofHeadStep_acceptsFrom_left evenPalHead evenPalStep .q1 _ .q6 rfl a w']
          change w' ∈ evenPalindromeAutomaton.acceptsFrom (evenPalStep .q6 a) ↔ _
          rw [ih w'.length hlt _ w' rfl]
          cases a with
          | false =>
            simp only [evenPalStep, evenPalStateLang, mem_zero_lang_iff, false_iff]
            rintro ⟨u, _, heq⟩
            exact Bool.noConfusion (List.cons.inj heq).1
          | true =>
            simp only [evenPalStep, evenPalStateLang]
            exact ⟨fun h ↦ ⟨w', h, rfl⟩, fun ⟨u, hu, heq⟩ ↦ (List.cons.inj heq).2 ▸ hu⟩
        | q7 =>
          dsimp only [evenPalindromeAutomaton]
          rw [ofHeadStep_acceptsFrom_left evenPalHead evenPalStep .q1 _ .q7 rfl a w']
          change w' ∈ evenPalindromeAutomaton.acceptsFrom .q7 ↔ _
          rw [ih w'.length hlt _ w' rfl]
          simp [evenPalStateLang]
        | q8 =>
          dsimp only [evenPalindromeAutomaton]
          rw [ofHeadStep_acceptsFrom_left evenPalHead evenPalStep .q1 _ .q8 rfl a w']
          change w' ∈ evenPalindromeAutomaton.acceptsFrom (evenPalStep .q8 a) ↔ _
          rw [ih w'.length hlt _ w' rfl]
          cases a with
          | false =>
            simp only [evenPalStep, evenPalStateLang]
            exact ⟨fun h ↦ ⟨w', h, rfl⟩, fun ⟨u, hu, heq⟩ ↦ (List.cons.inj heq).2 ▸ hu⟩
          | true =>
            simp only [evenPalStep, evenPalStateLang, mem_zero_lang_iff, false_iff]
            rintro ⟨u, _, heq⟩
            exact Bool.noConfusion (List.cons.inj heq).1
  have hacc_eq : ∀ s : EvenPalState, evenPalindromeAutomaton.acceptsFrom s = evenPalStateLang s :=
    fun s ↦ Language.ext fun w ↦ hacc s w
  have hlang : evenPalindromeAutomaton.language = evenPalindromeLang := by
    rw [← evenPalindromeAutomaton.acceptsFrom_start]
    exact hacc_eq .q1
  have hreach : evenPalindromeAutomaton.AllStatesReachable := by
    rw [LinearAutomaton.allStatesReachable_iff]
    have hL : ∀ (q : EvenPalState) (a : Bool) (q' : EvenPalState) (w : List Bool),
        q' ∈ evenPalindromeAutomaton.stepLeft q a →
        evenPalindromeAutomaton.Steps (q, a :: w) (q', w) :=
      fun _ _ _ _ h ↦ evenPalindromeAutomaton.steps_head (evenPalindromeAutomaton.step_left h)
        (evenPalindromeAutomaton.steps_refl _)
    have hR : ∀ (q : EvenPalState) (a : Bool) (q' : EvenPalState) (w : List Bool),
        q' ∈ evenPalindromeAutomaton.stepRight q a →
        evenPalindromeAutomaton.Steps (q, w ++ [a]) (q', w) :=
      fun _ _ _ _ h ↦ evenPalindromeAutomaton.steps_head (evenPalindromeAutomaton.step_right h)
        (evenPalindromeAutomaton.steps_refl _)
    have step_q3 : ∀ w, evenPalindromeAutomaton.Steps (.q1, true :: w) (.q3, w) :=
      fun w ↦ hL .q1 true .q3 w
        (by simp [evenPalindromeAutomaton, evenPalHead, evenPalStep])
    have step_p5 : ∀ w, evenPalindromeAutomaton.Steps (.q1, true :: true :: w) (.p5, w) :=
      fun w ↦ evenPalindromeAutomaton.steps_trans (step_q3 (true :: w)) (hL .q3 true .p5 w
        (by simp [evenPalindromeAutomaton, evenPalHead, evenPalStep]))
    have step_p3 : ∀ w,
        evenPalindromeAutomaton.Steps (.q1, true :: true :: (w ++ [true])) (.p3, w) :=
      fun w ↦ evenPalindromeAutomaton.steps_trans (step_p5 (w ++ [true])) (hR .p5 true .p3 w
        (by simp [evenPalindromeAutomaton, evenPalHead, evenPalStep]))
    have step_p1 : ∀ w,
        evenPalindromeAutomaton.Steps (.q1, true :: true :: ((w ++ [true]) ++ [true])) (.p1, w) :=
      fun w ↦ evenPalindromeAutomaton.steps_trans (step_p3 (w ++ [true])) (hR .p3 true .p1 w
        (by simp [evenPalindromeAutomaton, evenPalHead, evenPalStep]))
    intro s
    cases s with
    | q1 => exact ⟨[], evenPalindromeAutomaton.steps_refl _⟩
    | p2 =>
      exact ⟨[false], hL .q1 false .p2 []
        (by simp [evenPalindromeAutomaton, evenPalHead, evenPalStep])⟩
    | q3 => exact ⟨[true], step_q3 []⟩
    | p4 =>
      exact ⟨[true, false], evenPalindromeAutomaton.steps_trans (step_q3 [false])
        (hL .q3 false .p4 []
          (by simp [evenPalindromeAutomaton, evenPalHead, evenPalStep]))⟩
    | p5 => exact ⟨[true, true], step_p5 []⟩
    | p3 => exact ⟨[true, true, true], step_p3 []⟩
    | p1 => exact ⟨[true, true, true, true], step_p1 []⟩
    | q6 =>
      exact ⟨[true, true, true, true, true], evenPalindromeAutomaton.steps_trans (step_p1 [true])
        (hR .p1 true .q6 []
          (by simp [evenPalindromeAutomaton, evenPalHead, evenPalStep]))⟩
    | q8 =>
      exact ⟨[true, true, false, true, true], evenPalindromeAutomaton.steps_trans (step_p1 [false])
        (hR .p1 false .q8 []
          (by simp [evenPalindromeAutomaton, evenPalHead, evenPalStep]))⟩
    | q7 =>
      exact ⟨[false, true], evenPalindromeAutomaton.steps_trans
        (hL .q1 false .p2 [true]
          (by simp [evenPalindromeAutomaton, evenPalHead, evenPalStep]))
        (hR .p2 true .q7 []
          (by simp [evenPalindromeAutomaton, evenPalHead, evenPalStep]))⟩
  exact ⟨hcomp, hreach, hlang, hacc_eq⟩

end Papers.arxiv_2507_15316

end
