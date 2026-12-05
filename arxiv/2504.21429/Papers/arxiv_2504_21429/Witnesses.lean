module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Quentin Aristote, "Active Learning of
   Upward-Closed Sets of Words", arXiv:2504.21429, https://arxiv.org/abs/2504.21429, DOI:
   https://doi.org/10.4230/LIPIcs.CALCO.2025.16. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2504_21429.MonoidQuotients

import Mathlib.Tactic.FinCases

/-!
# Concrete Non-Degenerate Witnesses for `arxiv-2504.21429`

This file provides unconditional, non-degenerate, intended-domain witnesses exercising the main
structures and theorems of the formalization:

1. **Figure 1(a) (`fig:qo-automata:compact`, `main.tex` lines 442–445)**: the `(n + 1)`-state
   minimal quasi-ordered automaton `compactLengthQOAutomaton` recognizing `↑(Σ^n) = {w | n ≤ |w|}`
   over any nonempty quasi-ordered alphabet `α`.
2. **Figure 1(b) (`fig:qo-automata:example`, `main.tex` lines 451–454)**: the 7-state minimal
   quasi-ordered automaton `exampleFig1bQOAutomaton` recognizing `↑{a, bb, ccc}` over the 3-letter
   discrete alphabet `DiscreteLetter 3`.
3. **Non-discrete quasi-ordered alphabet (`Fin 2` with `0 ≤ 1`)**:
   - Positive witness: 2-state minimal QO-automaton for `U = ↑{[0]}` (`{w | w ≠ []}`), exercising
     `decideUpwardClosedM`, `qoActiveLearn_spec`, `qoActiveLearn_poly_complexity`,
     `learnMinimalQOAutomatonFromStarOracle_spec`, `minimalBasisWordsViaActiveLearning`, and
     `generalizedVJWordsByRewriting_isMinimalBasis`.
   - Negative witness: 3-state minimal DFA for non-upwards-closed `L = {[0]}` on `Fin 2`, where
     `decideUpwardClosedM` produces an explicit violation pair `(w, w')` with `w ⪯* w'`, `w ∈ L`,
     and `w' ∉ L`.
4. **Valk–Jantzen witness on `ℕ²`** (`Fin 2 → ℕ`): `U = ↑{(2, 0), (1, 1), (0, 3)}` with an explicit
   computable ideal-intersection oracle, exercising `valkJantzen_isMinimalBasis` and
   `finiteBasisMonoid_isBasis`.
-/

public section

namespace Papers.arxiv_2504_21429

universe u

/-! ### Figure 1(a): `(n + 1)`-state minimal QO-automaton for `↑(Σ^n)` -/

/-- **Figure 1(a) (`fig:qo-automata:compact`, `main.tex` lines 442–445)**: the `(n + 1)`-state
quasi-ordered automaton recognizing `{w : List α | n ≤ w.length} = ↑(Σ^n)`. -/
def compactLengthQOAutomaton (α : Type u) [Preorder α] (n : ℕ) : FinQOAutomaton α where
  toFinDFA :=
    { numStates := n + 1
      start := ⟨0, Nat.succ_pos n⟩
      step := fun q _ => ⟨min (q.val + 1) n, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩
      acceptBool := fun q => decide (q.val = n) }
  order :=
    { leBool := fun q₁ q₂ => decide (q₁.val ≤ q₂.val)
      leBool_refl := fun q => by simp
      leBool_trans := fun _ _ _ h12 h23 => by
        simp only [decide_eq_true_eq] at h12 h23 ⊢; exact h12.trans h23
      step_mono_bool := fun _ _ q₁ q₂ _ hq => by
        simp only [decide_eq_true_eq] at hq ⊢; omega
      le_step_bool := fun _ q => by
        simp only [decide_eq_true_eq]; omega
      accept_upper_bool := fun q₁ q₂ hq hacc => by
        simp only [decide_eq_true_eq] at hq hacc ⊢; omega }

private lemma compactLengthQOAutomaton_evalFrom {α : Type u} [Preorder α] (n : ℕ)
    (q : Fin (compactLengthQOAutomaton α n).toFinDFA.numStates) (w : List α) :
    ((compactLengthQOAutomaton α n).toFinDFA.toDFA.evalFrom q w).val =
      min (q.val + w.length) n := by
  induction w generalizing q with
  | nil =>
    rw [DFA.evalFrom_nil]
    simp only [List.length_nil, Nat.add_zero]
    have hq : q.val ≤ n := Nat.lt_succ_iff.mp q.isLt
    exact (Nat.min_eq_left hq).symm
  | cons a w ih =>
    rw [DFA.evalFrom_cons, FinDFA.toDFA_step, ih]
    change min (min (q.val + 1) n + w.length) n = min (q.val + (w.length + 1)) n
    omega

/-- `compactLengthQOAutomaton α n` has `n + 1` states, recognizes `{w : List α | n ≤ w.length}`,
and is minimal whenever `α` is nonempty (`fig:qo-automata:compact`). -/
theorem compactLengthQOAutomaton_spec {α : Type u} [Preorder α] [Nonempty α] (n : ℕ) :
    (compactLengthQOAutomaton α n).toFinDFA.toDFA.accepts = {w : List α | n ≤ w.length} ∧
      DFAIsMinimal (compactLengthQOAutomaton α n).toFinDFA.toDFA ∧
      (compactLengthQOAutomaton α n).toFinDFA.numStates = n + 1 := by
  obtain ⟨a₀⟩ := ‹Nonempty α›
  refine ⟨?_, ⟨?_, ?_⟩, rfl⟩
  · ext w
    rw [DFA.mem_accepts, DFA.eval, FinDFA.toDFA_start, FinDFA.mem_toDFA_accept]
    have hev := compactLengthQOAutomaton_evalFrom (α := α) n
      (compactLengthQOAutomaton α n).toFinDFA.start w
    change decide (((compactLengthQOAutomaton α n).toFinDFA.toDFA.evalFrom
      (compactLengthQOAutomaton α n).toFinDFA.start w).val = n) = true ↔ n ≤ w.length
    rw [hev, decide_eq_true_eq]
    change min (0 + w.length) n = n ↔ n ≤ w.length
    omega
  · intro q
    refine ⟨List.replicate q.val a₀, ?_⟩
    apply Fin.ext
    rw [DFA.eval, FinDFA.toDFA_start, compactLengthQOAutomaton_evalFrom, List.length_replicate]
    have hq : q.val ≤ n := Nat.lt_succ_iff.mp q.isLt
    change min (0 + q.val) n = q.val
    omega
  · intro q₁ q₂ hacc
    have hiff : ∀ w : List α,
        min (q₁.val + w.length) n = n ↔ min (q₂.val + w.length) n = n := by
      intro w
      have hw : w ∈ (compactLengthQOAutomaton α n).toFinDFA.toDFA.acceptsFrom q₁ ↔
          w ∈ (compactLengthQOAutomaton α n).toFinDFA.toDFA.acceptsFrom q₂ := by rw [hacc]
      rw [DFA.mem_acceptsFrom, DFA.mem_acceptsFrom, FinDFA.mem_toDFA_accept,
        FinDFA.mem_toDFA_accept] at hw
      have h1 := compactLengthQOAutomaton_evalFrom (α := α) n q₁ w
      have h2 := compactLengthQOAutomaton_evalFrom (α := α) n q₂ w
      change decide (((compactLengthQOAutomaton α n).toFinDFA.toDFA.evalFrom q₁ w).val = n) =
        true ↔
        decide (((compactLengthQOAutomaton α n).toFinDFA.toDFA.evalFrom q₂ w).val = n) =
          true at hw
      rw [h1, h2, decide_eq_true_eq, decide_eq_true_eq] at hw
      exact hw
    have h1 := hiff (List.replicate (n - q₁.val) a₀)
    have h2 := hiff (List.replicate (n - q₂.val) a₀)
    simp only [List.length_replicate] at h1 h2
    have hq₁ : q₁.val ≤ n := Nat.lt_succ_iff.mp q₁.isLt
    have hq₂ : q₂.val ≤ n := Nat.lt_succ_iff.mp q₂.isLt
    exact Fin.ext (by omega)

/-! ### Figure 1(b): 7-state minimal QO-automaton for `↑{a, bb, ccc}` -/

/-- Transition function for `↑{a, bb, ccc}` on `DiscreteLetter 3`:
states `0..5` encode `(bSeen ∈ {0, 1}, cSeen ∈ {0, 1, 2})` via `3 * bSeen + cSeen`,
and state `6` is the unique accepting state (`fig:qo-automata:example`, `main.tex:451–454`). -/
private def fig1bStep (q : Fin 7) (x : DiscreteLetter 3) : Fin 7 :=
  if h6 : q.val = 6 then ⟨6, by omega⟩
  else
    let b := q.val / 3
    let c := q.val % 3
    match x.val.val with
    | 0 => ⟨6, by omega⟩
    | 1 => if hb : b = 0 then ⟨3 + c, by have := q.isLt; dsimp only [b, c] at hb ⊢; omega⟩
           else ⟨6, by omega⟩
    | _ => if hc : c < 2 then
             ⟨3 * b + (c + 1), by have := q.isLt; dsimp only [b, c] at hc ⊢; omega⟩
           else ⟨6, by omega⟩

private def fig1bLeBool (q₁ q₂ : Fin 7) : Bool :=
  if q₂.val = 6 then true
  else if q₁.val = 6 then false
  else decide (q₁.val / 3 ≤ q₂.val / 3 ∧ q₁.val % 3 ≤ q₂.val % 3)

private def fig1bState (a b c : ℕ) : Fin 7 :=
  if h : 1 ≤ a ∨ 2 ≤ b ∨ 3 ≤ c then ⟨6, by omega⟩
  else ⟨3 * b + c, by omega⟩

private lemma fig1bStep_fig1bState (a b c : ℕ) (x : DiscreteLetter 3) :
    fig1bStep (fig1bState a b c) x =
      fig1bState
        (a + if x.val.val = 0 then 1 else 0)
        (b + if x.val.val = 1 then 1 else 0)
        (c + if x.val.val = 2 then 1 else 0) := by
  rcases x with ⟨x⟩
  by_cases h : 1 ≤ a ∨ 2 ≤ b ∨ 3 ≤ c
  · have h' : 1 ≤ a + (if x.val = 0 then 1 else 0) ∨
        2 ≤ b + (if x.val = 1 then 1 else 0) ∨
        3 ≤ c + (if x.val = 2 then 1 else 0) := by omega
    simp only [fig1bState, h, h', ↓reduceDIte, fig1bStep]
  · push Not at h
    have ha : a = 0 := by omega
    subst ha
    have hb : b = 0 ∨ b = 1 := by omega
    have hc : c = 0 ∨ c = 1 ∨ c = 2 := by omega
    rcases hb with rfl | rfl <;> rcases hc with rfl | rfl | rfl <;> fin_cases x <;> decide

/-- **Figure 1(b) (`fig:qo-automata:example`, `main.tex` lines 451–454)**: the 7-state minimal
quasi-ordered automaton recognizing `↑{a, bb, ccc}` over the 3-letter discrete alphabet `{a, b, c}`
(encoded as `DiscreteLetter 3` with `0 = a`, `1 = b`, `2 = c`). -/
def exampleFig1bQOAutomaton : FinQOAutomaton (DiscreteLetter 3) where
  toFinDFA :=
    { numStates := 7
      start := ⟨0, by omega⟩
      step := fig1bStep
      acceptBool := fun q => decide (q.val = 6) }
  order :=
    { leBool := fig1bLeBool
      leBool_refl := fun q => by
        have h : ∀ q : Fin 7, fig1bLeBool q q = true := by decide
        exact h q
      leBool_trans := fun q₁ q₂ q₃ h12 h23 => by
        have h : ∀ q₁ q₂ q₃ : Fin 7,
            fig1bLeBool q₁ q₂ = true → fig1bLeBool q₂ q₃ = true →
            fig1bLeBool q₁ q₃ = true := by decide
        exact h q₁ q₂ q₃ h12 h23
      step_mono_bool := fun a₁ a₂ q₁ q₂ ha hq => by
        have hEq : a₁ = a₂ := ha
        subst hEq
        rcases a₁ with ⟨a⟩
        have h : ∀ (a : Fin 3) (q₁ q₂ : Fin 7),
            fig1bLeBool q₁ q₂ = true →
            fig1bLeBool (fig1bStep q₁ ⟨a⟩) (fig1bStep q₂ ⟨a⟩) = true := by decide
        exact h a q₁ q₂ hq
      le_step_bool := fun a q => by
        rcases a with ⟨a⟩
        have h : ∀ (a : Fin 3) (q : Fin 7),
            fig1bLeBool q (fig1bStep q ⟨a⟩) = true := by decide
        exact h a q
      accept_upper_bool := fun q₁ q₂ hq hacc => by
        have h : ∀ q₁ q₂ : Fin 7,
            fig1bLeBool q₁ q₂ = true → decide (q₁.val = 6) = true →
            decide (q₂.val = 6) = true := by decide
        exact h q₁ q₂ hq hacc }

private lemma fig1b_foldl_fig1bState (a b c : ℕ) (w : List (DiscreteLetter 3)) :
    List.foldl fig1bStep (fig1bState a b c) w =
      fig1bState (a + parikh w ⟨0, by omega⟩) (b + parikh w ⟨1, by omega⟩)
        (c + parikh w ⟨2, by omega⟩) := by
  induction w generalizing a b c with
  | nil =>
    simp [parikh_apply]
  | cons x w ih =>
    rw [List.foldl_cons, fig1bStep_fig1bState, ih]
    rcases x with ⟨x⟩
    have h0 : parikh (⟨x⟩ :: w) ⟨0, by omega⟩ =
        (if x.val = 0 then 1 else 0) + parikh w ⟨0, by omega⟩ := by
      simp only [parikh_apply, List.count_cons]; fin_cases x <;> simp [Nat.add_comm]
    have h1 : parikh (⟨x⟩ :: w) ⟨1, by omega⟩ =
        (if x.val = 1 then 1 else 0) + parikh w ⟨1, by omega⟩ := by
      simp only [parikh_apply, List.count_cons]; fin_cases x <;> simp [Nat.add_comm]
    have h2 : parikh (⟨x⟩ :: w) ⟨2, by omega⟩ =
        (if x.val = 2 then 1 else 0) + parikh w ⟨2, by omega⟩ := by
      simp only [parikh_apply, List.count_cons]; fin_cases x <;> simp [Nat.add_comm]
    rw [h0, h1, h2, Nat.add_assoc, Nat.add_assoc, Nat.add_assoc]

private lemma fig1b_evalFrom_eq_foldl
    (q : Fin exampleFig1bQOAutomaton.toFinDFA.numStates) (w : List (DiscreteLetter 3)) :
    (exampleFig1bQOAutomaton.toFinDFA.toDFA.evalFrom q w).val =
      (List.foldl fig1bStep ⟨q.val, q.isLt⟩ w).val := by
  induction w generalizing q with
  | nil => rw [DFA.evalFrom_nil]; rfl
  | cons x w ih =>
    rw [DFA.evalFrom_cons, FinDFA.toDFA_step, List.foldl_cons]
    exact ih (exampleFig1bQOAutomaton.toFinDFA.step q x)

/-- `exampleFig1bQOAutomaton` has 7 states, recognizes `↑{a, bb, ccc}`, and is minimal
(`fig:qo-automata:example`). -/
theorem exampleFig1bQOAutomaton_spec :
    exampleFig1bQOAutomaton.toFinDFA.toDFA.accepts =
      {w : List (DiscreteLetter 3) |
        1 ≤ parikh w ⟨0, by omega⟩ ∨ 2 ≤ parikh w ⟨1, by omega⟩ ∨
        3 ≤ parikh w ⟨2, by omega⟩} ∧
    DFAIsMinimal exampleFig1bQOAutomaton.toFinDFA.toDFA ∧
    exampleFig1bQOAutomaton.toFinDFA.numStates = 7 := by
  let a : DiscreteLetter 3 := ⟨⟨0, by omega⟩⟩
  let b : DiscreteLetter 3 := ⟨⟨1, by omega⟩⟩
  let c : DiscreteLetter 3 := ⟨⟨2, by omega⟩⟩
  refine ⟨?_, ⟨?_, ?_⟩, rfl⟩
  · ext w
    rw [DFA.mem_accepts, DFA.eval, FinDFA.toDFA_start, FinDFA.mem_toDFA_accept]
    have hVal := fig1b_evalFrom_eq_foldl exampleFig1bQOAutomaton.toFinDFA.start w
    have hStart : (⟨exampleFig1bQOAutomaton.toFinDFA.start.val,
        exampleFig1bQOAutomaton.toFinDFA.start.isLt⟩ : Fin 7) = fig1bState 0 0 0 := rfl
    rw [hStart, fig1b_foldl_fig1bState] at hVal
    change decide ((exampleFig1bQOAutomaton.toFinDFA.toDFA.evalFrom
      exampleFig1bQOAutomaton.toFinDFA.start w).val = 6) = true ↔ _
    rw [hVal, decide_eq_true_eq]
    simp only [Nat.zero_add, fig1bState]
    split_ifs with hc
    · exact ⟨fun _ => hc, fun _ => rfl⟩
    · refine ⟨fun h6 => ?_, fun h' => absurd h' hc⟩
      push Not at hc
      change 3 * parikh w ⟨1, by omega⟩ + parikh w ⟨2, by omega⟩ = 6 at h6
      omega
  · intro q
    have hEval : ∀ w : List (DiscreteLetter 3),
        (exampleFig1bQOAutomaton.toFinDFA.toDFA.eval w).val =
        (List.foldl fig1bStep ⟨0, by omega⟩ w).val :=
      fun w => by
        rw [DFA.eval, FinDFA.toDFA_start]
        exact fig1b_evalFrom_eq_foldl exampleFig1bQOAutomaton.toFinDFA.start w
    fin_cases q
    · exact ⟨[], Fin.ext (by rw [hEval]; decide)⟩
    · exact ⟨[c], Fin.ext (by rw [hEval]; decide)⟩
    · exact ⟨[c, c], Fin.ext (by rw [hEval]; decide)⟩
    · exact ⟨[b], Fin.ext (by rw [hEval]; decide)⟩
    · exact ⟨[b, c], Fin.ext (by rw [hEval]; decide)⟩
    · exact ⟨[b, c, c], Fin.ext (by rw [hEval]; decide)⟩
    · exact ⟨[a], Fin.ext (by rw [hEval]; decide)⟩
  · intro q₁ q₂ hacc
    have htest : ∀ w : List (DiscreteLetter 3),
        decide ((List.foldl fig1bStep ⟨q₁.val, q₁.isLt⟩ w).val = 6) =
        decide ((List.foldl fig1bStep ⟨q₂.val, q₂.isLt⟩ w).val = 6) := by
      intro w
      have hw : w ∈ exampleFig1bQOAutomaton.toFinDFA.toDFA.acceptsFrom q₁ ↔
          w ∈ exampleFig1bQOAutomaton.toFinDFA.toDFA.acceptsFrom q₂ := by rw [hacc]
      rw [DFA.mem_acceptsFrom, DFA.mem_acceptsFrom, FinDFA.mem_toDFA_accept,
        FinDFA.mem_toDFA_accept] at hw
      change decide ((exampleFig1bQOAutomaton.toFinDFA.toDFA.evalFrom q₁ w).val = 6) = true ↔
        decide ((exampleFig1bQOAutomaton.toFinDFA.toDFA.evalFrom q₂ w).val = 6) = true at hw
      rw [fig1b_evalFrom_eq_foldl, fig1b_evalFrom_eq_foldl] at hw
      cases h1 : decide ((List.foldl fig1bStep ⟨q₁.val, q₁.isLt⟩ w).val = 6) <;>
      cases h2 : decide ((List.foldl fig1bStep ⟨q₂.val, q₂.isLt⟩ w).val = 6) <;> simp_all
    have hSep : ∀ r₁ r₂ : Fin 7,
        (decide ((List.foldl fig1bStep r₁ []).val = 6) =
          decide ((List.foldl fig1bStep r₂ []).val = 6)) →
        (decide ((List.foldl fig1bStep r₁ [b]).val = 6) =
          decide ((List.foldl fig1bStep r₂ [b]).val = 6)) →
        (decide ((List.foldl fig1bStep r₁ [c]).val = 6) =
          decide ((List.foldl fig1bStep r₂ [c]).val = 6)) →
        (decide ((List.foldl fig1bStep r₁ [c, c]).val = 6) =
          decide ((List.foldl fig1bStep r₂ [c, c]).val = 6)) →
        r₁ = r₂ := by decide
    have hEq := hSep ⟨q₁.val, q₁.isLt⟩ ⟨q₂.val, q₂.isLt⟩
      (htest []) (htest [b]) (htest [c]) (htest [c, c])
    exact Fin.ext (congrArg Fin.val hEq)

/-! ### Positive & negative `decideUpwardClosedM` witnesses on non-discrete `(Fin 2, ≤)` -/

/-- 3-state minimal DFA on the non-discrete quasi-ordered alphabet `(Fin 2, ≤)` recognizing the
non-upwards-closed singleton language `{[0]}`. -/
def nonUpwardClosedSingletonDFA : FinDFA (Fin 2) where
  numStates := 3
  start := ⟨0, by omega⟩
  step := fun q a =>
    if q.val = 0 ∧ a.val = 0 then ⟨1, by omega⟩ else ⟨2, by omega⟩
  acceptBool := fun q => decide (q.val = 1)

/-- Negative witness for `decideUpwardClosedM`
(`prop:minimal-DFA-quasi-ordered-iff-language-upwards-closed`):
on the reachable minimal 3-state DFA `nonUpwardClosedSingletonDFA` over `(Fin 2, ≤)`,
`decideUpwardClosedM` returns `Sum.inr (w, w')` with `w ⪯* w'`, `w ∈ L`, `w' ∉ L`. -/
theorem decideUpwardClosedM_negative_witness :
    ∃ w w' : List (Fin 2),
      (decideUpwardClosedM nonUpwardClosedSingletonDFA).ret = Sum.inr (w, w') ∧
      List.SublistForall₂ (· ≤ ·) w w' ∧
      w ∈ nonUpwardClosedSingletonDFA.toDFA.accepts ∧
      w' ∉ nonUpwardClosedSingletonDFA.toDFA.accepts := by
  have hReach : DFAIsReachable nonUpwardClosedSingletonDFA.toDFA := by
    intro q
    fin_cases q
    · exact ⟨[], by rw [DFA.eval, FinDFA.toDFA_start, DFA.evalFrom_nil]; rfl⟩
    · exact ⟨[⟨0, by omega⟩], by
        rw [DFA.eval, FinDFA.toDFA_start, DFA.evalFrom_cons, FinDFA.toDFA_step,
          DFA.evalFrom_nil]; rfl⟩
    · exact ⟨[⟨1, by omega⟩], by
        rw [DFA.eval, FinDFA.toDFA_start, DFA.evalFrom_cons, FinDFA.toDFA_step,
          DFA.evalFrom_nil]; rfl⟩
  have hSpec := decideUpwardClosedM_spec nonUpwardClosedSingletonDFA hReach
  cases hRes : (decideUpwardClosedM nonUpwardClosedSingletonDFA).ret with
  | inr ww =>
    rcases ww with ⟨w, w'⟩
    simp only [hRes] at hSpec
    exact ⟨w, w', rfl, hSpec.1, hSpec.2.1, hSpec.2.2.1⟩
  | inl qo =>
    simp only [hRes] at hSpec
    have hUp := hSpec.2
    have h0Acc : ([⟨0, by omega⟩] : List (Fin 2)) ∈ nonUpwardClosedSingletonDFA.toDFA.accepts := by
      rw [DFA.mem_accepts, DFA.eval, FinDFA.toDFA_start, DFA.evalFrom_cons, FinDFA.toDFA_step,
        DFA.evalFrom_nil, FinDFA.mem_toDFA_accept]
      rfl
    have hSub : List.SublistForall₂ (· ≤ ·)
        ([⟨0, by omega⟩] : List (Fin 2)) ([⟨1, by omega⟩] : List (Fin 2)) :=
      List.SublistForall₂.cons (by decide) List.SublistForall₂.nil
    have h1Mem := hUp hSub ⟨[⟨0, by omega⟩], h0Acc, rfl⟩
    rcases h1Mem with ⟨z, hz, heq⟩
    have hz' : z = [⟨1, by omega⟩] := congrArg Subword.toList heq
    have h1Acc : ([⟨1, by omega⟩] : List (Fin 2)) ∈ nonUpwardClosedSingletonDFA.toDFA.accepts :=
      hz' ▸ hz
    rw [DFA.mem_accepts, DFA.eval, FinDFA.toDFA_start, DFA.evalFrom_cons, FinDFA.toDFA_step,
      DFA.evalFrom_nil, FinDFA.mem_toDFA_accept] at h1Acc
    exact absurd h1Acc (by decide)

/-- Positive witness for `decideUpwardClosedM`, `qoActiveLearn`,
`learnMinimalQOAutomatonFromStarOracle`, `minimalBasisWordsViaActiveLearning`, and
`generalizedVJWordsByRewriting` on the non-discrete quasi-ordered alphabet `(Fin 2, ≤)` with
`U = ↑{[0]} = {w | w ≠ []}`. -/
theorem activeLearning_nonDiscrete_witness :
    let U : Language (Fin 2) := {w : List (Fin 2) | w ≠ []}
    ∃ (hU : IsUpperSet (Subword.ofList '' (U : Set (List (Fin 2)))))
      (O : StarProduct (Fin 2) → Bool)
      (hO : ∀ P : StarProduct (Fin 2),
        O P = true ↔ ∃ w : List (Fin 2), w ∈ U ∧ w ∈ StarProduct.lang P),
      (learnMinimalQOAutomatonFromStarOracle hU O hO).toFinDFA.toDFA.accepts = U ∧
      (learnMinimalQOAutomatonFromStarOracle hU O hO).toFinDFA.numStates = 2 ∧
      IsMinimalBasis (Subword.ofList '' (U : Set (List (Fin 2))))
        (Subword.ofList '' {w | w ∈ minimalBasisWordsViaActiveLearning hU O hO}) ∧
      IsMinimalBasis (Subword.ofList '' (U : Set (List (Fin 2))))
        (Subword.ofList '' {w | w ∈ generalizedVJWordsByRewriting hU O hO}) := by
  let U : Language (Fin 2) := {w : List (Fin 2) | w ≠ []}
  have hU : IsUpperSet (Subword.ofList '' (U : Set (List (Fin 2)))) := by
    rintro ⟨u⟩ ⟨v⟩ huv ⟨u', hu', heq⟩
    have huu' : u' = u := congrArg Subword.toList heq
    rw [huu'] at hu'
    refine ⟨v, ?_, rfl⟩
    intro hv0
    subst hv0
    cases huv
    exact hu' rfl
  let O : StarProduct (Fin 2) → Bool := fun P => !P.isEmpty
  have hO : ∀ P : StarProduct (Fin 2), O P = true ↔
      ∃ w : List (Fin 2), w ∈ U ∧ w ∈ StarProduct.lang P := by
    intro P
    cases P with
    | nil =>
      simp only [O, List.isEmpty_nil, Bool.not_true, Bool.false_eq_true, false_iff, not_exists,
        not_and]
      intro w hwU hwP
      rw [StarProduct.lang_nil] at hwP
      exact hwU ((Language.mem_one w).mp hwP)
    | cons A P =>
      simp only [O, List.isEmpty_cons, Bool.not_false, true_iff]
      have hNilP : ([] : List (Fin 2)) ∈ StarProduct.lang P := by
        have hI := StarProduct.isIdeal P
        obtain ⟨_, ⟨v, hv, rfl⟩⟩ := hI.Nonempty
        exact StarProduct.mem_lang_of_sublistForall₂ List.SublistForall₂.nil hv
      cases A with
      | opt a =>
        refine ⟨[a], List.cons_ne_nil a [], ?_⟩
        rw [StarProduct.lang_cons]
        exact Language.mem_mul.mpr ⟨[a], (AtomicExpr.mem_lang_opt (a := a) (w := [a])).mpr
          (Or.inr ⟨a, le_rfl, rfl⟩), [], hNilP, List.append_nil _⟩
      | star S hne hlow =>
        obtain ⟨a, haS⟩ := hne
        refine ⟨[a], List.cons_ne_nil a [], ?_⟩
        rw [StarProduct.lang_cons]
        refine Language.mem_mul.mpr ⟨[a], ?_, [], hNilP, List.append_nil _⟩
        exact (AtomicExpr.mem_lang_star (S := S) (hne := ⟨a, haS⟩) (hlower := hlow) (w := [a])).mpr
          (fun b hb => by simp only [List.mem_singleton] at hb; rwa [hb])
  obtain ⟨hAcc, hMin, _, _⟩ := learnMinimalQOAutomatonFromStarOracle_spec hU O hO
  have hCard2 : (learnMinimalQOAutomatonFromStarOracle hU O hO).toFinDFA.numStates = 2 := by
    obtain ⟨hC_acc, hC_min, _⟩ := compactLengthQOAutomaton_spec (α := Fin 2) 1
    have hUeq : ({w : List (Fin 2) | 1 ≤ w.length} : Language (Fin 2)) = U := by
      ext w; cases w <;> simp [U]
    have h1 := card_le_of_isMinimal hMin (hC_acc.trans (hUeq.trans hAcc.symm))
    have h2 := card_le_of_isMinimal hC_min (hAcc.trans (hUeq.symm.trans hC_acc.symm))
    simp only [Fintype.card_fin] at h1 h2
    change (learnMinimalQOAutomatonFromStarOracle hU O hO).toFinDFA.numStates ≤ 2 at h1
    change 2 ≤ (learnMinimalQOAutomatonFromStarOracle hU O hO).toFinDFA.numStates at h2
    omega
  exact ⟨hU, O, hO, hAcc, hCard2,
    (minimalBasisWordsViaActiveLearning_isMinimalBasis hU O hO).1,
    (generalizedVJWordsByRewriting_isMinimalBasis hU O hO).1⟩

/-! ### Concrete Valk–Jantzen witness on `ℕ²` (`U = ↑{(2, 0), (1, 1), (0, 3)}`) -/

/-- Three-element antichain basis `{(2, 0), (1, 1), (0, 3)}` in `ℕ²` (`Fin 2 → ℕ`). -/
def nat2WitnessBasis : List (Fin 2 → ℕ) :=
  [![2, 0], ![1, 1], ![0, 3]]

private def memVJIdealBool {k : ℕ} (x : Fin k → ℕ) (z : Fin k → WithTop ℕ+) : Bool :=
  (List.finRange k).all fun i =>
    match z i with
    | ⊤ => true
    | WithTop.some n => decide (x i < n.val)

private lemma memVJIdealBool_eq_true_iff {k : ℕ} (x : Fin k → ℕ) (z : Fin k → WithTop ℕ+) :
    memVJIdealBool x z = true ↔ x ∈ vjIdeal z := by
  rw [mem_vjIdeal]
  simp only [memVJIdealBool, List.all_eq_true, List.mem_finRange, true_implies]
  constructor
  · intro h i
    have hi := h i
    cases hz : z i with
    | top => trivial
    | coe n =>
      rw [hz] at hi
      exact of_decide_eq_true hi
  · intro h i
    have hi := h i
    cases hz : z i with
    | top => rfl
    | coe n =>
      rw [hz] at hi
      exact decide_eq_true hi

/-- Concrete non-degenerate witness for **Theorem `thm:vj`** (Valk–Jantzen 1985 via $L^*$):
for `U = ↑{(2, 0), (1, 1), (0, 3)} ⊆ ℕ²`, `valkJantzen` returns a duplicate-free inclusion-minimal
finite basis of `U` whose set of elements equals `{(2, 0), (1, 1), (0, 3)}`. -/
theorem valkJantzen_nat2_witness :
    let U : Set (Fin 2 → ℕ) :=
      (upperClosure {x : Fin 2 → ℕ | x ∈ nat2WitnessBasis} : Set (Fin 2 → ℕ))
    ∃ (hU : IsUpperSet U)
      (O : (Fin 2 → WithTop ℕ+) → Bool)
      (hO : ∀ z : Fin 2 → WithTop ℕ+, O z = true ↔ (U ∩ vjIdeal z).Nonempty),
      IsMinimalBasis U {x | x ∈ valkJantzen hU O hO} ∧
      (valkJantzen hU O hO).Nodup ∧
      {x | x ∈ valkJantzen hU O hO} = {x | x ∈ nat2WitnessBasis} := by
  let U : Set (Fin 2 → ℕ) :=
    (upperClosure {x : Fin 2 → ℕ | x ∈ nat2WitnessBasis} : Set (Fin 2 → ℕ))
  have hU : IsUpperSet U := (upperClosure {x : Fin 2 → ℕ | x ∈ nat2WitnessBasis}).upper
  let O : (Fin 2 → WithTop ℕ+) → Bool :=
    fun z => nat2WitnessBasis.any (fun b => memVJIdealBool b z)
  have hO : ∀ z : Fin 2 → WithTop ℕ+, O z = true ↔ (U ∩ vjIdeal z).Nonempty := by
    intro z
    simp only [O, List.any_eq_true, memVJIdealBool_eq_true_iff]
    constructor
    · rintro ⟨b, hbB, hbI⟩
      exact ⟨b, subset_upperClosure hbB, hbI⟩
    · rintro ⟨x, hxU, hxI⟩
      obtain ⟨b, hbB, hbx⟩ := mem_upperClosure.mp hxU
      exact ⟨b, hbB, (vjIdeal_isIdeal z).IsLowerSet hbx hxI⟩
  obtain ⟨hMinB, hNodup⟩ := valkJantzen_isMinimalBasis hU O hO
  obtain ⟨hBasis, hAnti⟩ := isMinimalBasis_iff_isBasis_antichain.mp hMinB
  have hEqBasis : {x | x ∈ valkJantzen hU O hO} = {x | x ∈ nat2WitnessBasis} := by
    have hNatAnti : IsAntichain (· ≤ ·) {x : Fin 2 → ℕ | x ∈ nat2WitnessBasis} := by
      intro x hx y hy hne hxy
      simp only [Set.mem_ofPred_eq, nat2WitnessBasis, List.mem_cons, List.not_mem_nil,
        or_false] at hx hy
      rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
      · exact hne rfl
      · have := hxy 0; simp at this
      · have := hxy 0; simp at this
      · have := hxy 1; simp at this
      · exact hne rfl
      · have := hxy 0; simp at this
      · have := hxy 1; simp at this
      · have := hxy 1; simp at this
      · exact hne rfl
    ext x
    rw [isBasis_iff] at hBasis
    constructor
    · intro hx
      have hxU : x ∈ U := by rw [← hBasis]; exact subset_upperClosure hx
      obtain ⟨b, hbNat, hbx⟩ := mem_upperClosure.mp hxU
      have hbU : b ∈ U := subset_upperClosure hbNat
      rw [← hBasis] at hbU
      obtain ⟨y, hyB, hyb⟩ := mem_upperClosure.mp hbU
      have hEqxy : y = x := by
        by_contra hne
        exact hAnti hyB hx hne (hyb.trans hbx)
      rw [hEqxy] at hyb
      have hEqxb : x = b := le_antisymm hyb hbx
      rwa [hEqxb]
    · intro hxNat
      have hxU : x ∈ U := subset_upperClosure hxNat
      rw [← hBasis] at hxU
      obtain ⟨b, hbB, hbx⟩ := mem_upperClosure.mp hxU
      have hbU : b ∈ U := by rw [← hBasis]; exact subset_upperClosure hbB
      obtain ⟨y, hyNat, hyb⟩ := mem_upperClosure.mp hbU
      have hEqyx : y = x := by
        by_contra hne
        exact hNatAnti hyNat hxNat hne (hyb.trans hbx)
      rw [hEqyx] at hyb
      have hEqxb : x = b := le_antisymm hyb hbx
      rwa [hEqxb]
  exact ⟨hU, O, hO, hMinB, hNodup, hEqBasis⟩

end Papers.arxiv_2504_21429

end
