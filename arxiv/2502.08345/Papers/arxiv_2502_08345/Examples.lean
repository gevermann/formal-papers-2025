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

public import Papers.arxiv_2502_08345.RTMEquiv

import Mathlib.Basic.Finite.Prod
import Mathlib.Basic.Finite.Sum
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Finite.Range

/-!
# Examples of Queue Automata and Infinitely Branching Quotient

This module formalizes the concrete queue-automaton examples in Sections 3 and 4 of Baeten and
Luttik, *The Queue Automaton Revisited* (`arXiv:2502.08345`):

## Main definitions

- `wwQueueAutomaton`: Example 1 (`exaww`, `fig:ww`) — queue automaton accepting `{ww | w ∈ {a,b}*}`.
- `anbncnQueueAutomaton`: Example 2 (`fig:anbncn`) — queue automaton accepting
  `{a^n b^n c^n | n > 0}`.
- `fifoQueueAlwaysTerm`, `fifoQueueEmptyTerm`: Example 3 (`queueqa`, `fig:queue`) — queue automata
  of the FIFO queue itself (always-terminating and empty-terminating variants).
- `dupFuncQA`: Example 4 (`fig:fwww`) — deterministic queue automaton computing `f(w) = ww`.
- `CompSym`, `compareQA`: Example 5 (`fig:comp`) — deterministic `τ`-free queue automaton
  comparing equal-length binary numbers.
- `infBranchQA`: Figure `infbranch` — boundedly branching queue automaton whose branching
  bisimilarity quotient is infinitely branching.

## Main results

- `wwQueueAutomaton_language`: `ℒ(wwQueueAutomaton) = {w ++ w | w : List Bool}`.
- `anbncnQueueAutomaton_language`: `ℒ(anbncnQueueAutomaton) = {a^n b^n c^n | n > 0}`.
- `fifoQueueEmptyTerm_tau_inert`: the `τ[ε/ε]` transition in the empty-terminating FIFO queue is
  inert.
- `dupFuncQA_computes`: `dupFuncQA` is deterministic and computes `w ↦ w ++ w` on `Bool*`.
- `compareQA_deterministic`, `compareQA_no_tau`, `compareQA_compares`: `compareQA` is
  deterministic, has no `τ`-transitions, and compares equal-length binary strings.
- `infBranchQA_quotient_infinitely_branching`: in `infBranchQA`, every `(0, 1^n)` is branching
  bisimilar to `(0, [])`, while the `a`-successors `(1, 1^n)` are pairwise non-branching-bisimilar.
-/

public section

namespace Papers.arxiv_2502_08345

universe u

/-! ## Example 1 (`exaww`, Figure `fig:ww`): `{ww | w ∈ {a, b}*}` -/

/-- Transitions of Example 1 (`fig:ww`) over alphabet `Bool` (`false = a`, `true = b`). -/
@[expose] def wwTransitions : Set (QATransition (Fin 3) Bool Bool) :=
  { ⟨0, .act false, .any, [false], 0⟩,
    ⟨0, .act true, .any, [true], 0⟩,
    ⟨0, .act false, .elem false, [], 1⟩,
    ⟨0, .act true, .elem true, [], 1⟩,
    ⟨0, .tau, .empty, [], 1⟩,
    ⟨1, .act false, .elem false, [], 1⟩,
    ⟨1, .act true, .elem true, [], 1⟩,
    ⟨1, .tau, .empty, [], 2⟩ }

/-- Example 1 (`exaww`, `fig:ww`): Queue automaton for `{ww | w ∈ {a, b}*}`. -/
abbrev wwQueueAutomaton : QueueAutomaton.{0, 0} Bool where
  State := Fin 3
  Data := Bool
  stateFinite := inferInstance
  stateNonempty := ⟨0⟩
  actFinite := inferInstance
  actNonempty := ⟨false⟩
  dataFinite := inferInstance
  dataNonempty := ⟨false⟩
  transitions := wwTransitions
  transitions_finite := by
    unfold wwTransitions
    exact Set.toFinite _
  init := 0
  final s := s = 2

private theorem ww_step_s0 (w q : List Bool) :
    wwQueueAutomaton.toProcessGraph.lts.MultiStep (0, q) w (0, w.reverse ++ q) := by
  induction w generalizing q with
  | nil => exact .refl _
  | cons x w ih =>
    have htr : wwQueueAutomaton.toProcessGraph.lts.Tr (0, q) (.act x) (0, x :: q) := by
      cases x
      · exact ⟨⟨0, .act false, .any, [false], 0⟩, by simp [wwQueueAutomaton, wwTransitions],
          rfl, rfl, rfl, rfl⟩
      · exact ⟨⟨0, .act true, .any, [true], 0⟩, by simp [wwQueueAutomaton, wwTransitions],
          rfl, rfl, rfl, rfl⟩
    simpa [List.reverse_cons, List.append_assoc] using TermLTS.MultiStep.act htr (ih (x :: q))

private theorem ww_step_s1 (w : List Bool) :
    wwQueueAutomaton.toProcessGraph.lts.MultiStep (1, w.reverse) w (1, []) := by
  induction w with
  | nil => exact .refl _
  | cons x w ih =>
    have htr : wwQueueAutomaton.toProcessGraph.lts.Tr
        (1, (x :: w).reverse) (.act x) (1, w.reverse) := by
      cases x
      · exact ⟨⟨1, .act false, .elem false, [], 1⟩, by simp [wwQueueAutomaton, wwTransitions],
          rfl, rfl, rfl, ⟨w.reverse, by simp, rfl⟩⟩
      · exact ⟨⟨1, .act true, .elem true, [], 1⟩, by simp [wwQueueAutomaton, wwTransitions],
          rfl, rfl, rfl, ⟨w.reverse, by simp, rfl⟩⟩
    exact TermLTS.MultiStep.act htr ih

private theorem ww_sound_s1 {p p' : Fin 3 × List Bool} {u : List Bool}
    (hm : wwQueueAutomaton.toProcessGraph.lts.MultiStep p u p') (hp' : p'.1 = 2) :
    (p.1 = 2 → u = []) ∧
    (p.1 = 1 → u = p.2.reverse) ∧
    (p.1 = 0 → ∃ w, u = w ++ p.2.reverse ++ w) := by
  induction hm with
  | refl s =>
    refine ⟨fun _ ↦ rfl, fun h1 ↦ ?_, fun h0 ↦ ?_⟩
    · rw [h1] at hp'; cases hp'
    · rw [h0] at hp'; cases hp'
  | @act s t z a w htr _ ih =>
    obtain ⟨ih2, ih1, ih0⟩ := ih hp'
    rcases htr with ⟨tr, hmem, hsrc, hact, hdst, hsq⟩
    simp only [wwQueueAutomaton, wwTransitions, Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rcases ActTau.act.inj hact with rfl
      refine ⟨fun h ↦ (by rw [← hsrc] at h; cases h),
        fun h ↦ (by rw [← hsrc] at h; cases h), fun _ ↦ ?_⟩
      obtain ⟨w', hw'⟩ := ih0 hdst.symm
      rw [hsq] at hw'
      exact ⟨false :: w', by simpa [List.append_assoc] using congrArg (List.cons false) hw'⟩
    · rcases ActTau.act.inj hact with rfl
      refine ⟨fun h ↦ (by rw [← hsrc] at h; cases h),
        fun h ↦ (by rw [← hsrc] at h; cases h), fun _ ↦ ?_⟩
      obtain ⟨w', hw'⟩ := ih0 hdst.symm
      rw [hsq] at hw'
      exact ⟨true :: w', by simpa [List.append_assoc] using congrArg (List.cons true) hw'⟩
    · rcases ActTau.act.inj hact with rfl; rcases hsq with ⟨ζ, hs2, ht2⟩
      refine ⟨fun h ↦ (by rw [← hsrc] at h; cases h),
        fun h ↦ (by rw [← hsrc] at h; cases h), fun _ ↦ ?_⟩
      have hw := ih1 hdst.symm
      rw [ht2] at hw
      exact ⟨[], by simp [hs2, hw]⟩
    · rcases ActTau.act.inj hact with rfl; rcases hsq with ⟨ζ, hs2, ht2⟩
      refine ⟨fun h ↦ (by rw [← hsrc] at h; cases h),
        fun h ↦ (by rw [← hsrc] at h; cases h), fun _ ↦ ?_⟩
      have hw := ih1 hdst.symm
      rw [ht2] at hw
      exact ⟨[], by simp [hs2, hw]⟩
    · cases hact
    · rcases ActTau.act.inj hact with rfl; rcases hsq with ⟨ζ, hs2, ht2⟩
      refine ⟨fun h ↦ (by rw [← hsrc] at h; cases h), fun _ ↦ ?_,
        fun h ↦ (by rw [← hsrc] at h; cases h)⟩
      have hw := ih1 hdst.symm
      rw [ht2] at hw
      simp [hs2, hw]
    · rcases ActTau.act.inj hact with rfl; rcases hsq with ⟨ζ, hs2, ht2⟩
      refine ⟨fun h ↦ (by rw [← hsrc] at h; cases h), fun _ ↦ ?_,
        fun h ↦ (by rw [← hsrc] at h; cases h)⟩
      have hw := ih1 hdst.symm
      rw [ht2] at hw
      simp [hs2, hw]
    · cases hact
  | @tau s t z w htr _ ih =>
    obtain ⟨ih2, ih1, _⟩ := ih hp'
    rcases htr with ⟨tr, hmem, hsrc, hact, hdst, hsq⟩
    simp only [wwQueueAutomaton, wwTransitions, Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · cases hact
    · cases hact
    · cases hact
    · cases hact
    · rcases hsq with ⟨hs2, ht2⟩
      refine ⟨fun h ↦ (by rw [← hsrc] at h; cases h),
        fun h ↦ (by rw [← hsrc] at h; cases h), fun _ ↦ ?_⟩
      have hw := ih1 hdst.symm
      rw [ht2] at hw
      exact ⟨[], by simp [hs2, hw]⟩
    · cases hact
    · cases hact
    · rcases hsq with ⟨hs2, _⟩
      refine ⟨fun h ↦ (by rw [← hsrc] at h; cases h), fun _ ↦ ?_,
        fun h ↦ (by rw [← hsrc] at h; cases h)⟩
      rw [hs2, ih2 hdst.symm]; rfl

/-- Example 1 (`exaww`, `fig:ww`): `wwQueueAutomaton` accepts `{ww | w ∈ {a, b}*}`. -/
theorem wwQueueAutomaton_language :
    wwQueueAutomaton.language = { u : List Bool | ∃ w : List Bool, u = w ++ w } := by
  ext u
  constructor
  · rintro ⟨p', hm, hp'⟩
    obtain ⟨w, hw⟩ := (ww_sound_s1 hm hp').2.2 rfl
    have hinit : wwQueueAutomaton.toProcessGraph.init = (0, []) := rfl
    rw [hinit] at hw; exact ⟨w, by simpa using hw⟩
  · rintro ⟨w, rfl⟩
    refine ⟨(2, []), ?_, rfl⟩
    have h0 := ww_step_s0 w []
    simp only [List.append_nil] at h0
    have hfin : wwQueueAutomaton.toProcessGraph.lts.Tr (1, []) .tau (2, []) :=
      ⟨⟨1, .tau, .empty, [], 2⟩, by simp [wwQueueAutomaton, wwTransitions], rfl, rfl, rfl,
        ⟨rfl, rfl⟩⟩
    cases w with
    | nil =>
      have h01 : wwQueueAutomaton.toProcessGraph.lts.Tr (0, []) .tau (1, []) :=
        ⟨⟨0, .tau, .empty, [], 1⟩, by simp [wwQueueAutomaton, wwTransitions], rfl, rfl, rfl,
          ⟨rfl, rfl⟩⟩
      exact .tau h01 (.tau hfin (.refl _))
    | cons x w' =>
      have h01 : wwQueueAutomaton.toProcessGraph.lts.Tr (0, (x :: w').reverse) (.act x)
          (1, w'.reverse) := by
        cases x
        · exact ⟨⟨0, .act false, .elem false, [], 1⟩, by simp [wwQueueAutomaton, wwTransitions],
            rfl, rfl, rfl, ⟨w'.reverse, by simp, rfl⟩⟩
        · exact ⟨⟨0, .act true, .elem true, [], 1⟩, by simp [wwQueueAutomaton, wwTransitions],
            rfl, rfl, rfl, ⟨w'.reverse, by simp, rfl⟩⟩
      have h12 := (ww_step_s1 w').trans _ (.tau hfin (.refl _))
      simp only [List.append_nil] at h12
      have hmid : wwQueueAutomaton.toProcessGraph.lts.MultiStep (0, (x :: w').reverse) (x :: w')
          (2, []) := .act h01 h12
      exact h0.trans _ hmid

/-! ## Example 2 (Figure `fig:anbncn`): `{a^n b^n c^n | n > 0}` -/

/-- Transitions of Example 2 (`fig:anbncn`):
actions `0 = a, 1 = b, 2 = c`, data `false = 1, true = 2`. -/
@[expose] def anbncnTransitions : Set (QATransition (Fin 4) (Fin 3) Bool) :=
  { ⟨0, .act 0, .any, [false], 0⟩,
    ⟨0, .act 1, .elem false, [true], 1⟩,
    ⟨1, .act 1, .elem false, [true], 1⟩,
    ⟨1, .act 2, .elem true, [], 2⟩,
    ⟨2, .act 2, .elem true, [], 2⟩,
    ⟨2, .tau, .empty, [], 3⟩ }

/-- Example 2 (`fig:anbncn`): Queue automaton for `{a^n b^n c^n | n > 0}`. -/
abbrev anbncnQueueAutomaton : QueueAutomaton.{0, 0} (Fin 3) where
  State := Fin 4
  Data := Bool
  stateFinite := inferInstance
  stateNonempty := ⟨0⟩
  actFinite := inferInstance
  actNonempty := ⟨0⟩
  dataFinite := inferInstance
  dataNonempty := ⟨false⟩
  transitions := anbncnTransitions
  transitions_finite := by
    unfold anbncnTransitions
    exact Set.toFinite _
  init := 0
  final s := s = 3

private theorem anbncn_s0 (n k : ℕ) :
    anbncnQueueAutomaton.toProcessGraph.lts.MultiStep
      (0, List.replicate k false) (List.replicate n 0) (0, List.replicate (n + k) false) := by
  induction n generalizing k with
  | zero => simp only [Fin.isValue, List.replicate_zero, zero_add]; exact .refl _
  | succ n ih =>
    have htr : anbncnQueueAutomaton.toProcessGraph.lts.Tr
        (0, List.replicate k false) (.act 0) (0, List.replicate (k + 1) false) :=
      ⟨⟨0, .act 0, .any, [false], 0⟩, by simp [anbncnQueueAutomaton, anbncnTransitions],
        rfl, rfl, rfl, by simp [List.replicate_succ]⟩
    have hrest := ih (k + 1)
    rw [show n + (k + 1) = n + 1 + k by omega] at hrest
    exact .act htr hrest

private theorem anbncn_s1 (i j : ℕ) :
    anbncnQueueAutomaton.toProcessGraph.lts.MultiStep
      (1, List.replicate j true ++ List.replicate i false) (List.replicate i 1)
      (1, List.replicate (j + i) true) := by
  induction i generalizing j with
  | zero => simp only [List.replicate_zero, List.append_nil, add_zero]; exact .refl _
  | succ i ih =>
    have htr : anbncnQueueAutomaton.toProcessGraph.lts.Tr
        (1, List.replicate j true ++ List.replicate (i + 1) false) (.act 1)
        (1, List.replicate (j + 1) true ++ List.replicate i false) :=
      ⟨⟨1, .act 1, .elem false, [true], 1⟩, by simp [anbncnQueueAutomaton, anbncnTransitions],
        rfl, rfl, rfl, ⟨List.replicate j true ++ List.replicate i false,
          by simp [List.replicate_succ', List.append_assoc],
          by simp [List.replicate_succ]⟩⟩
    have hrest := ih (j + 1)
    rw [show j + 1 + i = j + (i + 1) by omega] at hrest
    exact .act htr hrest

private theorem anbncn_s2 (n : ℕ) :
    anbncnQueueAutomaton.toProcessGraph.lts.MultiStep
      (2, List.replicate n true) (List.replicate n 2) (2, []) := by
  induction n with
  | zero => exact .refl _
  | succ n ih =>
    have htr : anbncnQueueAutomaton.toProcessGraph.lts.Tr
        (2, List.replicate (n + 1) true) (.act 2) (2, List.replicate n true) :=
      ⟨⟨2, .act 2, .elem true, [], 2⟩, by simp [anbncnQueueAutomaton, anbncnTransitions],
        rfl, rfl, rfl, ⟨List.replicate n true, by simp [List.replicate_succ'], rfl⟩⟩
    exact .act htr ih

private theorem replicate_append_false_inj {j i : ℕ} {ζ : List Bool}
    (h : List.replicate j true ++ List.replicate i false = ζ ++ [false]) :
    ∃ i', i = i' + 1 ∧ ζ = List.replicate j true ++ List.replicate i' false := by
  cases i with
  | zero =>
    simp only [List.replicate_zero, List.append_nil] at h
    cases j with
    | zero => simp at h
    | succ j' =>
      rw [List.replicate_succ'] at h
      have hbad := (List.cons.inj (List.append_inj_right' h rfl)).1
      cases hbad
  | succ i' =>
    rw [List.replicate_succ', ← List.append_assoc] at h
    exact ⟨i', rfl, (List.append_inj_left' h rfl).symm⟩

private theorem replicate_append_true_inj {j i : ℕ} {ζ : List Bool}
    (h : List.replicate j true ++ List.replicate i false = ζ ++ [true]) :
    i = 0 ∧ ∃ j', j = j' + 1 ∧ ζ = List.replicate j' true := by
  cases i with
  | zero =>
    simp only [List.replicate_zero, List.append_nil] at h
    cases j with
    | zero => simp at h
    | succ j' =>
      rw [List.replicate_succ'] at h
      exact ⟨rfl, j', rfl, (List.append_inj_left' h rfl).symm⟩
  | succ i' =>
    rw [List.replicate_succ', ← List.append_assoc] at h
    have hbad := (List.cons.inj (List.append_inj_right' h rfl)).1
    cases hbad

private theorem anbncn_sound {p p' : Fin 4 × List Bool} {u : List (Fin 3)}
    (hm : anbncnQueueAutomaton.toProcessGraph.lts.MultiStep p u p') (hp' : p'.1 = 3) :
    (p.1 = 3 → u = []) ∧
    (p.1 = 2 → ∀ m, p.2 = List.replicate m true → u = List.replicate m 2) ∧
    (p.1 = 1 → ∀ j i, p.2 = List.replicate j true ++ List.replicate i false →
      u = List.replicate i 1 ++ List.replicate (j + i) 2 ∧ 0 < j + i) ∧
    (p.1 = 0 → ∀ k, p.2 = List.replicate k false →
      ∃ m, 0 < k + m ∧
        u = List.replicate m 0 ++ List.replicate (k + m) 1 ++ List.replicate (k + m) 2) := by
  induction hm with
  | refl s =>
    refine ⟨fun _ ↦ rfl, fun h2 ↦ (by rw [h2] at hp'; cases hp'),
      fun h1 ↦ (by rw [h1] at hp'; cases hp'), fun h0 ↦ (by rw [h0] at hp'; cases hp')⟩
  | @act s t z a w htr _ ih =>
    obtain ⟨ih3, ih2, ih1, ih0⟩ := ih hp'
    rcases htr with ⟨tr, hmem, hsrc, hact, hdst, hsq⟩
    simp only [anbncnQueueAutomaton, anbncnTransitions, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl
    · rcases ActTau.act.inj hact with rfl
      refine ⟨fun h ↦ (by rw [← hsrc] at h; cases h),
        fun h ↦ (by rw [← hsrc] at h; cases h), fun h ↦ (by rw [← hsrc] at h; cases h),
        fun _ k hk ↦ ?_⟩
      obtain ⟨m, hpos, hw⟩ := ih0 hdst.symm (k + 1)
        (by rw [stepQueue_any_iff] at hsq; simp [hsq, hk, List.replicate_succ])
      refine ⟨m + 1, by omega, ?_⟩
      have hkm : k + 1 + m = k + (m + 1) := by omega
      rw [hkm] at hw
      simp [hw, List.replicate_succ]
    · rcases ActTau.act.inj hact with rfl; rcases hsq with ⟨ζ, hs2, ht2⟩
      refine ⟨fun h ↦ (by rw [← hsrc] at h; cases h),
        fun h ↦ (by rw [← hsrc] at h; cases h), fun h ↦ (by rw [← hsrc] at h; cases h),
        fun _ k hk ↦ ?_⟩
      rw [hk] at hs2
      cases k with
      | zero => simp at hs2
      | succ k' =>
        rw [List.replicate_succ'] at hs2
        have hζ := List.append_inj_left' hs2 rfl
        have ⟨hw, _⟩ := ih1 hdst.symm 1 k' (by simp [ht2, ← hζ])
        refine ⟨0, by omega, ?_⟩
        rw [show 1 + k' = k' + 1 by omega] at hw
        simp [hw, List.replicate_succ]
    · rcases ActTau.act.inj hact with rfl; rcases hsq with ⟨ζ, hs2, ht2⟩
      refine ⟨fun h ↦ (by rw [← hsrc] at h; cases h),
        fun h ↦ (by rw [← hsrc] at h; cases h), fun _ j i hij ↦ ?_,
        fun h ↦ (by rw [← hsrc] at h; cases h)⟩
      rw [hij] at hs2
      obtain ⟨i', rfl, rfl⟩ := replicate_append_false_inj hs2
      have ⟨hw, hpos⟩ := ih1 hdst.symm (j + 1) i' (by simp [ht2, List.replicate_succ])
      have hji : j + 1 + i' = j + (i' + 1) := by omega
      rw [hji] at hw hpos
      exact ⟨by simp [hw, List.replicate_succ], hpos⟩
    · rcases ActTau.act.inj hact with rfl; rcases hsq with ⟨ζ, hs2, ht2⟩
      refine ⟨fun h ↦ (by rw [← hsrc] at h; cases h),
        fun h ↦ (by rw [← hsrc] at h; cases h), fun _ j i hij ↦ ?_,
        fun h ↦ (by rw [← hsrc] at h; cases h)⟩
      rw [hij] at hs2
      obtain ⟨rfl, j', rfl, rfl⟩ := replicate_append_true_inj hs2
      have hw := ih2 hdst.symm j' (by simp [ht2])
      exact ⟨by simp [hw, List.replicate_succ], by omega⟩
    · rcases ActTau.act.inj hact with rfl; rcases hsq with ⟨ζ, hs2, ht2⟩
      refine ⟨fun h ↦ (by rw [← hsrc] at h; cases h), fun _ m hm ↦ ?_,
        fun h ↦ (by rw [← hsrc] at h; cases h), fun h ↦ (by rw [← hsrc] at h; cases h)⟩
      rw [hm] at hs2
      cases m with
      | zero => simp at hs2
      | succ m' =>
        rw [List.replicate_succ'] at hs2
        have hζ := List.append_inj_left' hs2 rfl
        have hw := ih2 hdst.symm m' (by simp [ht2, ← hζ])
        simp [hw, List.replicate_succ]
    · cases hact
  | @tau s t z w htr _ ih =>
    obtain ⟨ih3, _, _, _⟩ := ih hp'
    rcases htr with ⟨tr, hmem, hsrc, hact, hdst, hsq⟩
    simp only [anbncnQueueAutomaton, anbncnTransitions, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl
    · cases hact
    · cases hact
    · cases hact
    · cases hact
    · cases hact
    · rcases hsq with ⟨hs2, _⟩
      refine ⟨fun h ↦ (by rw [← hsrc] at h; cases h), fun _ m hm ↦ ?_,
        fun h ↦ (by rw [← hsrc] at h; cases h), fun h ↦ (by rw [← hsrc] at h; cases h)⟩
      rw [hs2] at hm
      cases m with
      | zero => exact ih3 hdst.symm
      | succ m' => simp at hm

/-- Example 2 (`fig:anbncn`): `anbncnQueueAutomaton` accepts `{a^n b^n c^n | n > 0}`. -/
theorem anbncnQueueAutomaton_language :
    anbncnQueueAutomaton.language =
      { u : List (Fin 3) | ∃ n : ℕ, 0 < n ∧
        u = List.replicate n 0 ++ List.replicate n 1 ++ List.replicate n 2 } := by
  ext u
  constructor
  · rintro ⟨p', hm, hp'⟩
    obtain ⟨m, hpos, hu⟩ := (anbncn_sound hm hp').2.2.2 rfl 0 rfl
    exact ⟨m, by omega, by simpa using hu⟩
  · rintro ⟨n, hn, rfl⟩
    cases n with
    | zero => omega
    | succ m =>
      refine ⟨(3, []), ?_, rfl⟩
      have h0 : anbncnQueueAutomaton.toProcessGraph.lts.MultiStep
          (0, []) (List.replicate (m + 1) 0) (0, List.replicate (m + 1) false) := by
        simpa using anbncn_s0 (m + 1) 0
      have h01 : anbncnQueueAutomaton.toProcessGraph.lts.Tr
          (0, List.replicate (m + 1) false) (.act 1)
          (1, List.replicate 1 true ++ List.replicate m false) :=
        ⟨⟨0, .act 1, .elem false, [true], 1⟩, by simp [anbncnQueueAutomaton, anbncnTransitions],
          rfl, rfl, rfl, ⟨List.replicate m false, by simp [List.replicate_succ'], rfl⟩⟩
      have h1 := anbncn_s1 m 1
      rw [show 1 + m = m + 1 by omega] at h1
      have h12 : anbncnQueueAutomaton.toProcessGraph.lts.Tr
          (1, List.replicate (m + 1) true) (.act 2) (2, List.replicate m true) :=
        ⟨⟨1, .act 2, .elem true, [], 2⟩, by simp [anbncnQueueAutomaton, anbncnTransitions],
          rfl, rfl, rfl, ⟨List.replicate m true, by simp [List.replicate_succ'], rfl⟩⟩
      have h2 := anbncn_s2 m
      have h23 : anbncnQueueAutomaton.toProcessGraph.lts.Tr (2, []) .tau (3, []) :=
        ⟨⟨2, .tau, .empty, [], 3⟩, by simp [anbncnQueueAutomaton, anbncnTransitions],
          rfl, rfl, rfl, ⟨rfl, rfl⟩⟩
      have htail : anbncnQueueAutomaton.toProcessGraph.lts.MultiStep
          (0, List.replicate (m + 1) false)
          (List.replicate (m + 1) 1 ++ List.replicate (m + 1) 2) (3, []) := by
        have hstep1 : anbncnQueueAutomaton.toProcessGraph.lts.MultiStep
            (0, List.replicate (m + 1) false) (List.replicate (m + 1) 1)
            (1, List.replicate (m + 1) true) := by
          simpa [List.replicate_succ] using TermLTS.MultiStep.act h01 h1
        have hstep2 : anbncnQueueAutomaton.toProcessGraph.lts.MultiStep
            (1, List.replicate (m + 1) true) (List.replicate (m + 1) 2) (3, []) := by
          simpa [List.replicate_succ] using
            TermLTS.MultiStep.act h12 (h2.trans _ (.tau h23 (.refl _)))
        exact hstep1.trans _ hstep2
      have hinit : anbncnQueueAutomaton.toProcessGraph.init = (0, []) := rfl
      rw [hinit]; simpa [List.append_assoc] using h0.trans _ htail

/-! ## Example 3 (`queueqa`, Figure `fig:queue`): Queue automata of the FIFO queue -/

instance instFiniteIOAction {D : Type u} [Finite D] : Finite (IOAction D) := by
  let f : D ⊕ D ⊕ ULift.{u, 0} Unit → IOAction D := fun
    | .inl d => .inp d
    | .inr (.inl d) => .out d
    | .inr (.inr _) => .outEmpty
  exact Finite.of_surjective f fun
    | .inp d => ⟨.inl d, rfl⟩
    | .out d => ⟨.inr (.inl d), rfl⟩
    | .outEmpty => ⟨.inr (.inr ⟨()⟩), rfl⟩

/-- Example 3 (`fig:queue`, left): Always-terminating FIFO queue automaton over finite `D`. -/
abbrev fifoQueueAlwaysTerm (D : Type u) [Finite D] [Nonempty D] :
    QueueAutomaton.{u, u} (IOAction D) where
  State := ULift.{u, 0} Unit
  Data := D
  stateFinite := inferInstance
  stateNonempty := ⟨⟨()⟩⟩
  actFinite := inferInstance
  actNonempty := ⟨.outEmpty⟩
  dataFinite := inferInstance
  dataNonempty := inferInstance
  transitions :=
    ((fun d : D ↦ (⟨⟨()⟩, .act (.inp d), .any, [d], ⟨()⟩⟩ :
        QATransition (ULift Unit) (IOAction D) D)) '' Set.univ) ∪
    ((fun d : D ↦ (⟨⟨()⟩, .act (.out d), .elem d, [], ⟨()⟩⟩ :
        QATransition (ULift Unit) (IOAction D) D)) '' Set.univ) ∪
    { ⟨⟨()⟩, .act .outEmpty, .empty, [], ⟨()⟩⟩ }
  transitions_finite :=
    ((Set.finite_univ.image _).union (Set.finite_univ.image _)).union (Set.finite_singleton _)
  init := ⟨()⟩
  final _ := True

/-- Example 3 (`fig:queue`, right): Empty-terminating FIFO queue automaton over finite `D`.
State `false` is `s1` (initial and accepting); state `true` is `s2` (non-accepting). -/
abbrev fifoQueueEmptyTerm (D : Type u) [Finite D] [Nonempty D] :
    QueueAutomaton.{u, u} (IOAction D) where
  State := ULift.{u, 0} Bool
  Data := D
  stateFinite := inferInstance
  stateNonempty := ⟨⟨false⟩⟩
  actFinite := inferInstance
  actNonempty := ⟨.outEmpty⟩
  dataFinite := inferInstance
  dataNonempty := inferInstance
  transitions :=
    { ⟨⟨false⟩, .act .outEmpty, .empty, [], ⟨false⟩⟩,
      ⟨⟨true⟩, .tau, .empty, [], ⟨false⟩⟩ } ∪
    ((fun d : D ↦ (⟨⟨false⟩, .act (.inp d), .any, [d], ⟨true⟩⟩ :
        QATransition (ULift Bool) (IOAction D) D)) '' Set.univ) ∪
    ((fun d : D ↦ (⟨⟨true⟩, .act (.inp d), .any, [d], ⟨true⟩⟩ :
        QATransition (ULift Bool) (IOAction D) D)) '' Set.univ) ∪
    ((fun d : D ↦ (⟨⟨true⟩, .act (.out d), .elem d, [], ⟨true⟩⟩ :
        QATransition (ULift Bool) (IOAction D) D)) '' Set.univ)
  transitions_finite :=
    ((((Set.finite_singleton _).union (Set.finite_singleton _)).union
      (Set.finite_univ.image _)).union (Set.finite_univ.image _)).union (Set.finite_univ.image _)
  init := ⟨false⟩
  final s := s = ⟨false⟩

/-- Both FIFO queue automata of Example 3 are already in normal form (Remark after Def. 8). -/
theorem fifoQueueAlwaysTerm_isNormalForm (D : Type u) [Finite D] [Nonempty D] :
    (fifoQueueAlwaysTerm D).IsNormalForm := by
  intro u hu
  rcases hu with (⟨d, _, rfl⟩ | ⟨d, _, rfl⟩) | rfl
  · exact Or.inl ⟨rfl, d, rfl⟩
  · exact Or.inr ⟨rfl, Or.inr ⟨d, rfl⟩⟩
  · exact Or.inr ⟨rfl, Or.inl rfl⟩

/-- The empty-terminating FIFO queue automaton of Example 3 is in normal form. -/
theorem fifoQueueEmptyTerm_isNormalForm (D : Type u) [Finite D] [Nonempty D] :
    (fifoQueueEmptyTerm D).IsNormalForm := by
  intro u hu
  rcases hu with (((rfl | rfl) | ⟨d, _, rfl⟩) | ⟨d, _, rfl⟩) | ⟨d, _, rfl⟩
  · exact Or.inr ⟨rfl, Or.inl rfl⟩
  · exact Or.inr ⟨rfl, Or.inl rfl⟩
  · exact Or.inl ⟨rfl, d, rfl⟩
  · exact Or.inl ⟨rfl, d, rfl⟩
  · exact Or.inr ⟨rfl, Or.inr ⟨d, rfl⟩⟩

/-- In the empty-terminating FIFO queue of Example 3, the `τ[ε/ε]` transition
`(s2, []) →^τ (s1, [])` is inert. -/
theorem fifoQueueEmptyTerm_tau_inert (D : Type u) [Finite D] [Nonempty D] :
    (fifoQueueEmptyTerm D).toProcessGraph.lts.IsInert (⟨true⟩, []) (⟨false⟩, []) := by
  have htr : (fifoQueueEmptyTerm D).toProcessGraph.lts.Tr (⟨true⟩, []) .tau (⟨false⟩, []) :=
    ⟨⟨⟨true⟩, .tau, .empty, [], ⟨false⟩⟩, Or.inl (Or.inl (Or.inl (Or.inr rfl))),
      rfl, rfl, rfl, ⟨rfl, rfl⟩⟩
  refine ⟨htr, ?_⟩
  let R : (ULift Bool × List D) → (ULift Bool × List D) → Prop :=
    fun p q ↦
      p = q ∨ (p = (⟨true⟩, []) ∧ q = (⟨false⟩, [])) ∨ (p = (⟨false⟩, []) ∧ q = (⟨true⟩, []))
  refine ⟨R, ⟨?_, ?_⟩, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
  · rintro p q (rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact Or.inl rfl
    · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
    · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
  · rintro p q (rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact ⟨fun a p' h ↦ ⟨p', p, .refl _ _, .of_tr _ h, Or.inl rfl, Or.inl rfl⟩,
        fun ht ↦ ⟨p, .refl _ _, ht⟩⟩
    · refine ⟨fun a p' h ↦ ?_, fun ht ↦ by simp [fifoQueueEmptyTerm] at ht⟩
      rcases h with ⟨tr, hmem, hsrc, hact, hdst, hsq⟩
      rcases hmem with (((rfl | rfl) | ⟨d, _, rfl⟩) | ⟨d, _, rfl⟩) | ⟨d, _, rfl⟩
      · cases hsrc
      · rcases hact with rfl; rcases hsq with ⟨_, hp'2⟩
        have hp' : p' = (⟨false⟩, []) := Prod.ext hdst.symm hp'2
        rw [hp']
        exact ⟨(⟨false⟩, []), (⟨false⟩, []), .refl _ _, .refl_tau _ _,
          Or.inr (Or.inl ⟨rfl, rfl⟩), Or.inl rfl⟩
      · cases hsrc
      · rcases hact with rfl
        have hstep : (fifoQueueEmptyTerm D).toProcessGraph.lts.Tr
            (⟨false⟩, []) (.act (.inp d)) (⟨true⟩, [d]) :=
          ⟨⟨⟨false⟩, .act (.inp d), .any, [d], ⟨true⟩⟩, Or.inl (Or.inl (Or.inr ⟨d, trivial, rfl⟩)),
            rfl, rfl, rfl, rfl⟩
        have hp' : p' = (⟨true⟩, [d]) :=
          Prod.ext hdst.symm (by simpa using stepQueue_any_iff.mp hsq)
        rw [hp']
        exact ⟨(⟨true⟩, [d]), (⟨false⟩, []), .refl _ _, .of_tr _ hstep,
          Or.inr (Or.inl ⟨rfl, rfl⟩), Or.inl rfl⟩
      · rcases hsq with ⟨ζ, hbad, _⟩; simp at hbad
    · refine ⟨fun a p' h ↦ ?_, fun _ ↦ ⟨(⟨false⟩, []), .single _ htr, rfl⟩⟩
      rcases h with ⟨tr, hmem, hsrc, hact, hdst, hsq⟩
      rcases hmem with (((rfl | rfl) | ⟨d, _, rfl⟩) | ⟨d, _, rfl⟩) | ⟨d, _, rfl⟩
      · rcases hact with rfl; rcases hsq with ⟨_, hp'2⟩
        have hp' : p' = (⟨false⟩, []) := Prod.ext hdst.symm hp'2
        rw [hp']
        exact ⟨(⟨false⟩, []), (⟨false⟩, []), .single _ htr, .of_tr _
          ⟨⟨⟨false⟩, .act .outEmpty, .empty, [], ⟨false⟩⟩, Or.inl (Or.inl (Or.inl (Or.inl rfl))),
            rfl, rfl, rfl, ⟨rfl, rfl⟩⟩, Or.inl rfl, Or.inl rfl⟩
      · cases hsrc
      · rcases hact with rfl
        have hp' : p' = (⟨true⟩, [d]) :=
          Prod.ext hdst.symm (by simpa using stepQueue_any_iff.mp hsq)
        rw [hp']
        have hstep : (fifoQueueEmptyTerm D).toProcessGraph.lts.Tr
            (⟨true⟩, []) (.act (.inp d)) (⟨true⟩, [d]) :=
          ⟨⟨⟨true⟩, .act (.inp d), .any, [d], ⟨true⟩⟩, Or.inl (Or.inr ⟨d, trivial, rfl⟩),
            rfl, rfl, rfl, rfl⟩
        exact ⟨(⟨true⟩, [d]), (⟨true⟩, []), .refl _ _, .of_tr _ hstep,
          Or.inr (Or.inr ⟨rfl, rfl⟩), Or.inl rfl⟩
      · cases hsrc
      · cases hsrc

/-! ## Example 4 (Figure `fig:fwww`): Queue automaton computing `f(w) = ww` -/

/-- Transitions of Example 4 (`fig:fwww`). -/
@[expose] def dupFuncTransitions : Set (QATransition (Fin 4) (IOAction Bool) (Option Bool)) :=
  { ⟨0, .act (.inp false), .any, [some false], 0⟩,
    ⟨0, .act (.inp true), .any, [some true], 0⟩,
    ⟨0, .act (.out false), .elem (some false), [some false, none], 1⟩,
    ⟨0, .act (.out true), .elem (some true), [some true, none], 1⟩,
    ⟨0, .act .outEmpty, .empty, [], 3⟩,
    ⟨1, .act (.out false), .elem (some false), [some false], 1⟩,
    ⟨1, .act (.out true), .elem (some true), [some true], 1⟩,
    ⟨1, .tau, .elem none, [], 2⟩,
    ⟨2, .act (.out false), .elem (some false), [], 2⟩,
    ⟨2, .act (.out true), .elem (some true), [], 2⟩,
    ⟨2, .tau, .empty, [], 3⟩ }

/-- Example 4 (`fig:fwww`): Deterministic queue automaton computing `f(w) = ww` on `{a, b}*`. -/
abbrev dupFuncQA : QueueAutomaton.{0, 0} (IOAction Bool) where
  State := Fin 4
  Data := Option Bool
  stateFinite := inferInstance
  stateNonempty := ⟨0⟩
  actFinite := inferInstance
  actNonempty := ⟨.outEmpty⟩
  dataFinite := inferInstance
  dataNonempty := ⟨none⟩
  transitions := dupFuncTransitions
  transitions_finite := by
    unfold dupFuncTransitions
    exact Set.toFinite _
  init := 0
  final s := s = 3

/-- Input projection for `IOAction D`. -/
@[expose] def ioInputOf {D : Type u} : IOAction D → Option D
  | .inp d => some d
  | .out _ => none
  | .outEmpty => none

/-- Output projection for `IOAction D` (`o!ε` projects to `[]`). -/
@[expose] def ioOutputOf {D : Type u} : IOAction D → Option (List D)
  | .inp _ => none
  | .out d => some [d]
  | .outEmpty => some []

/-- Example 4 (`fig:fwww`): `dupFuncQA` is deterministic (Definition 4). -/
theorem dupFuncQA_deterministic : dupFuncQA.toProcessGraph.IsDeterministic := by
  refine ⟨⟨fun s a t₁ t₂ h₁ h₂ ↦ ?_⟩, fun s t hτ a u hu ↦ ?_⟩
  · rcases h₁ with ⟨tr₁, hm₁, hs₁, ha₁, hd₁, hq₁⟩
    rcases h₂ with ⟨tr₂, hm₂, hs₂, ha₂, hd₂, hq₂⟩
    simp only [dupFuncQA, dupFuncTransitions, Set.mem_insert_iff, Set.mem_singleton_iff] at hm₁ hm₂
    rcases hm₁ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases hm₂ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    first
      | (rw [← hs₁] at hs₂; cases hs₂; done)
      | (rw [← ha₁] at ha₂; cases ha₂; done)
      | (dsimp only at hs₁ hs₂ ha₁ ha₂ hd₁ hd₂ hq₁ hq₂;
         refine Prod.ext (hd₁.symm.trans hd₂) ?_;
         first
           | exact (stepQueue_any_iff.mp hq₁).trans (stepQueue_any_iff.mp hq₂).symm
           | (rcases stepQueue_elem_iff.mp hq₁ with ⟨ζ₁, h₁', h₁''⟩;
              rcases stepQueue_elem_iff.mp hq₂ with ⟨ζ₂, h₂', h₂''⟩;
              rw [h₁'] at h₂'; have hζ := List.append_inj_left' h₂' rfl;
              rw [h₁'', h₂'', hζ])
           | (rcases stepQueue_empty_iff.mp hq₁ with ⟨_, h₁''⟩;
              rcases stepQueue_empty_iff.mp hq₂ with ⟨_, h₂''⟩;
              exact h₁''.trans h₂''.symm))
  · rcases hτ with ⟨tr₁, hm₁, hs₁, ha₁, _, hq₁⟩
    rcases hu with ⟨tr₂, hm₂, hs₂, ha₂, _, hq₂⟩
    simp only [dupFuncQA, dupFuncTransitions, Set.mem_insert_iff, Set.mem_singleton_iff] at hm₁ hm₂
    rcases hm₁ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      cases ha₁
    all_goals rcases hm₂ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      cases ha₂
    all_goals (rw [← hs₁] at hs₂; cases hs₂)
    · rcases hq₁ with ⟨ζ₁, h₁', _⟩; rcases hq₂ with ⟨ζ₂, h₂', _⟩
      rw [h₁'] at h₂'; cases (List.cons.inj (List.append_inj_right' h₂' rfl)).1
    · rcases hq₁ with ⟨ζ₁, h₁', _⟩; rcases hq₂ with ⟨ζ₂, h₂', _⟩
      rw [h₁'] at h₂'; cases (List.cons.inj (List.append_inj_right' h₂' rfl)).1
    · rcases hq₁ with ⟨h₁', _⟩; rcases hq₂ with ⟨ζ₂, h₂', _⟩
      rw [h₁'] at h₂'; simp at h₂'
    · rcases hq₁ with ⟨h₁', _⟩; rcases hq₂ with ⟨ζ₂, h₂', _⟩
      rw [h₁'] at h₂'; simp at h₂'

private theorem dupFunc_s0_steps (w q : List Bool) :
    dupFuncQA.toProcessGraph.lts.MultiStep
      (0, q.map some) (w.map .inp) (0, (w.reverse ++ q).map some) := by
  induction w generalizing q with
  | nil => exact .refl _
  | cons x w ih =>
    have htr : dupFuncQA.toProcessGraph.lts.Tr (0, q.map some) (.act (.inp x))
        (0, (x :: q).map some) := by
      cases x
      · exact ⟨⟨0, .act (.inp false), .any, [some false], 0⟩,
          by simp [dupFuncQA, dupFuncTransitions], rfl, rfl, rfl, rfl⟩
      · exact ⟨⟨0, .act (.inp true), .any, [some true], 0⟩,
          by simp [dupFuncQA, dupFuncTransitions], rfl, rfl, rfl, rfl⟩
    simpa [List.reverse_cons, List.append_assoc] using TermLTS.MultiStep.act htr (ih (x :: q))

private theorem dupFunc_s1_steps (r₁ r₂ : List Bool) :
    dupFuncQA.toProcessGraph.lts.MultiStep
      (1, r₂.map some ++ [none] ++ r₁.map some) (r₁.reverse.map .out)
      (1, (r₁ ++ r₂).map some ++ [none]) := by
  induction r₁ using List.reverseRecOn generalizing r₂ with
  | nil =>
    simp only [List.map_nil, List.append_nil, List.reverse_nil, List.nil_append]
    exact .refl _
  | append_singleton r₁' x ih =>
    have htr : dupFuncQA.toProcessGraph.lts.Tr
        (1, r₂.map some ++ [none] ++ (r₁' ++ [x]).map some) (.act (.out x))
        (1, (x :: r₂).map some ++ [none] ++ r₁'.map some) := by
      cases x
      · exact ⟨⟨1, .act (.out false), .elem (some false), [some false], 1⟩,
          by simp [dupFuncQA, dupFuncTransitions], rfl, rfl, rfl,
          ⟨r₂.map some ++ [none] ++ r₁'.map some, by simp [List.append_assoc],
            by simp [List.append_assoc]⟩⟩
      · exact ⟨⟨1, .act (.out true), .elem (some true), [some true], 1⟩,
          by simp [dupFuncQA, dupFuncTransitions], rfl, rfl, rfl,
          ⟨r₂.map some ++ [none] ++ r₁'.map some, by simp [List.append_assoc],
            by simp [List.append_assoc]⟩⟩
    simpa [List.reverse_append, List.append_assoc] using TermLTS.MultiStep.act htr (ih (x :: r₂))

private theorem dupFunc_s2_steps (r : List Bool) :
    dupFuncQA.toProcessGraph.lts.MultiStep (2, r.map some) (r.reverse.map .out) (2, []) := by
  induction r using List.reverseRecOn with
  | nil => exact .refl _
  | append_singleton r' x ih =>
    have htr : dupFuncQA.toProcessGraph.lts.Tr
        (2, (r' ++ [x]).map some) (.act (.out x)) (2, r'.map some) := by
      cases x
      · exact ⟨⟨2, .act (.out false), .elem (some false), [], 2⟩,
          by simp [dupFuncQA, dupFuncTransitions], rfl, rfl, rfl, ⟨r'.map some, by simp, rfl⟩⟩
      · exact ⟨⟨2, .act (.out true), .elem (some true), [], 2⟩,
          by simp [dupFuncQA, dupFuncTransitions], rfl, rfl, rfl, ⟨r'.map some, by simp, rfl⟩⟩
    simpa [List.reverse_append] using TermLTS.MultiStep.act htr ih

private theorem dupFunc_sound {p p' : Fin 4 × List (Option Bool)} {u : List (IOAction Bool)}
    (hm : dupFuncQA.toProcessGraph.lts.MultiStep p u p') (hp' : p'.1 = 3) :
    (p.1 = 3 → u = []) ∧
    (p.1 = 2 → ∀ r : List Bool, p.2 = r.map some →
      u.filterMap ioInputOf = [] ∧ (u.filterMap ioOutputOf).flatten = r.reverse) ∧
    (p.1 = 1 → ∀ r₁ r₂ : List Bool, p.2 = r₂.map some ++ [none] ++ r₁.map some →
      u.filterMap ioInputOf = [] ∧
        (u.filterMap ioOutputOf).flatten = r₁.reverse ++ r₂.reverse ++ r₁.reverse) ∧
    (p.1 = 0 → ∀ r : List Bool, p.2 = r.map some →
      (u.filterMap ioOutputOf).flatten =
        (r.reverse ++ u.filterMap ioInputOf) ++ (r.reverse ++ u.filterMap ioInputOf)) := by
  induction hm with
  | refl s =>
    refine ⟨fun _ ↦ rfl, fun h ↦ (by rw [h] at hp'; cases hp'),
      fun h ↦ (by rw [h] at hp'; cases hp'), fun h ↦ (by rw [h] at hp'; cases hp')⟩
  | @act s t z a w htr _ ih =>
    obtain ⟨ih3, ih2, ih1, ih0⟩ := ih hp'
    rcases htr with ⟨tr, hmem, hsrc, hact, hdst, hsq⟩
    simp only [dupFuncQA, dupFuncTransitions, Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rcases ActTau.act.inj hact with rfl
      refine ⟨fun h ↦ (by rw [← hsrc] at h; cases h),
        fun h ↦ (by rw [← hsrc] at h; cases h),
        fun h ↦ (by rw [← hsrc] at h; cases h), fun _ r hr ↦ ?_⟩
      have h0 := ih0 hdst.symm (false :: r) (by rw [stepQueue_any_iff] at hsq; simp [hsq, hr])
      simpa [List.filterMap, ioInputOf, ioOutputOf, List.append_assoc] using h0
    · rcases ActTau.act.inj hact with rfl
      refine ⟨fun h ↦ (by rw [← hsrc] at h; cases h),
        fun h ↦ (by rw [← hsrc] at h; cases h),
        fun h ↦ (by rw [← hsrc] at h; cases h), fun _ r hr ↦ ?_⟩
      have h0 := ih0 hdst.symm (true :: r) (by rw [stepQueue_any_iff] at hsq; simp [hsq, hr])
      simpa [List.filterMap, ioInputOf, ioOutputOf, List.append_assoc] using h0
    · rcases ActTau.act.inj hact with rfl; rcases hsq with ⟨ζ, hs2, ht2⟩
      refine ⟨fun h ↦ (by rw [← hsrc] at h; cases h),
        fun h ↦ (by rw [← hsrc] at h; cases h),
        fun h ↦ (by rw [← hsrc] at h; cases h), fun _ r hr ↦ ?_⟩
      rw [hr] at hs2
      cases r using List.reverseRecOn with
      | nil => simp at hs2
      | append_singleton r' x =>
        simp only [List.map_append, List.map_singleton] at hs2
        have hx := Option.some.inj (List.cons.inj (List.append_inj_right' hs2 rfl)).1
        have hζ := List.append_inj_left' hs2 rfl
        subst hx
        have ⟨hin, hout⟩ := ih1 hdst.symm r' [false] (by simp [ht2, ← hζ])
        simp [List.filterMap, ioInputOf, ioOutputOf, hin, hout, List.append_assoc]
    · rcases ActTau.act.inj hact with rfl; rcases hsq with ⟨ζ, hs2, ht2⟩
      refine ⟨fun h ↦ (by rw [← hsrc] at h; cases h),
        fun h ↦ (by rw [← hsrc] at h; cases h),
        fun h ↦ (by rw [← hsrc] at h; cases h), fun _ r hr ↦ ?_⟩
      rw [hr] at hs2
      cases r using List.reverseRecOn with
      | nil => simp at hs2
      | append_singleton r' x =>
        simp only [List.map_append, List.map_singleton] at hs2
        have hx := Option.some.inj (List.cons.inj (List.append_inj_right' hs2 rfl)).1
        have hζ := List.append_inj_left' hs2 rfl
        subst hx
        have ⟨hin, hout⟩ := ih1 hdst.symm r' [true] (by simp [ht2, ← hζ])
        simp [List.filterMap, ioInputOf, ioOutputOf, hin, hout, List.append_assoc]
    · rcases ActTau.act.inj hact with rfl; rcases hsq with ⟨hs2, _⟩
      refine ⟨fun h ↦ (by rw [← hsrc] at h; cases h),
        fun h ↦ (by rw [← hsrc] at h; cases h),
        fun h ↦ (by rw [← hsrc] at h; cases h), fun _ r hr ↦ ?_⟩
      rw [hs2] at hr
      have hrnil : r = [] := List.map_eq_nil_iff.mp hr.symm
      rw [hrnil, ih3 hdst.symm]; rfl
    · rcases ActTau.act.inj hact with rfl; rcases hsq with ⟨ζ, hs2, ht2⟩
      refine ⟨fun h ↦ (by rw [← hsrc] at h; cases h),
        fun h ↦ (by rw [← hsrc] at h; cases h),
        fun _ r₁ r₂ hr ↦ ?_, fun h ↦ (by rw [← hsrc] at h; cases h)⟩
      rw [hr] at hs2
      cases r₁ using List.reverseRecOn with
      | nil =>
        simp only [List.map_nil, List.append_nil] at hs2
        cases (List.cons.inj (List.append_inj_right' hs2 rfl)).1
      | append_singleton r₁' x =>
        have hs2' : (r₂.map some ++ [none] ++ r₁'.map some) ++ [some x] = ζ ++ [some false] := by
          simpa [List.append_assoc] using hs2
        have hx := Option.some.inj (List.cons.inj (List.append_inj_right' hs2' rfl)).1
        have hζ := List.append_inj_left' hs2' rfl
        subst hx
        have ⟨hin, hout⟩ := ih1 hdst.symm r₁' (false :: r₂) (by simp [ht2, ← hζ, List.append_assoc])
        exact ⟨by simp [List.filterMap, ioInputOf, hin],
          by simp [List.filterMap, ioOutputOf, hout, List.append_assoc]⟩
    · rcases ActTau.act.inj hact with rfl; rcases hsq with ⟨ζ, hs2, ht2⟩
      refine ⟨fun h ↦ (by rw [← hsrc] at h; cases h),
        fun h ↦ (by rw [← hsrc] at h; cases h),
        fun _ r₁ r₂ hr ↦ ?_, fun h ↦ (by rw [← hsrc] at h; cases h)⟩
      rw [hr] at hs2
      cases r₁ using List.reverseRecOn with
      | nil =>
        simp only [List.map_nil, List.append_nil] at hs2
        cases (List.cons.inj (List.append_inj_right' hs2 rfl)).1
      | append_singleton r₁' x =>
        have hs2' : (r₂.map some ++ [none] ++ r₁'.map some) ++ [some x] = ζ ++ [some true] := by
          simpa [List.append_assoc] using hs2
        have hx := Option.some.inj (List.cons.inj (List.append_inj_right' hs2' rfl)).1
        have hζ := List.append_inj_left' hs2' rfl
        subst hx
        have ⟨hin, hout⟩ := ih1 hdst.symm r₁' (true :: r₂) (by simp [ht2, ← hζ, List.append_assoc])
        exact ⟨by simp [List.filterMap, ioInputOf, hin],
          by simp [List.filterMap, ioOutputOf, hout, List.append_assoc]⟩
    · cases hact
    · rcases ActTau.act.inj hact with rfl; rcases hsq with ⟨ζ, hs2, ht2⟩
      refine ⟨fun h ↦ (by rw [← hsrc] at h; cases h), fun _ r hr ↦ ?_,
        fun h ↦ (by rw [← hsrc] at h; cases h), fun h ↦ (by rw [← hsrc] at h; cases h)⟩
      rw [hr] at hs2
      cases r using List.reverseRecOn with
      | nil => simp at hs2
      | append_singleton r' x =>
        simp only [List.map_append, List.map_singleton] at hs2
        have hx := Option.some.inj (List.cons.inj (List.append_inj_right' hs2 rfl)).1
        have hζ := List.append_inj_left' hs2 rfl
        subst hx
        have ⟨hin, hout⟩ := ih2 hdst.symm r' (by simp [ht2, ← hζ])
        exact ⟨by simp [List.filterMap, ioInputOf, hin],
          by simp [List.filterMap, ioOutputOf, hout]⟩
    · rcases ActTau.act.inj hact with rfl; rcases hsq with ⟨ζ, hs2, ht2⟩
      refine ⟨fun h ↦ (by rw [← hsrc] at h; cases h), fun _ r hr ↦ ?_,
        fun h ↦ (by rw [← hsrc] at h; cases h), fun h ↦ (by rw [← hsrc] at h; cases h)⟩
      rw [hr] at hs2
      cases r using List.reverseRecOn with
      | nil => simp at hs2
      | append_singleton r' x =>
        simp only [List.map_append, List.map_singleton] at hs2
        have hx := Option.some.inj (List.cons.inj (List.append_inj_right' hs2 rfl)).1
        have hζ := List.append_inj_left' hs2 rfl
        subst hx
        have ⟨hin, hout⟩ := ih2 hdst.symm r' (by simp [ht2, ← hζ])
        exact ⟨by simp [List.filterMap, ioInputOf, hin],
          by simp [List.filterMap, ioOutputOf, hout]⟩
    · cases hact
  | @tau s t z w htr _ ih =>
    obtain ⟨ih3, ih2, _, _⟩ := ih hp'
    rcases htr with ⟨tr, hmem, hsrc, hact, hdst, hsq⟩
    simp only [dupFuncQA, dupFuncTransitions, Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · cases hact
    · cases hact
    · cases hact
    · cases hact
    · cases hact
    · cases hact
    · cases hact
    · rcases hsq with ⟨ζ, hs2, ht2⟩
      refine ⟨fun h ↦ (by rw [← hsrc] at h; cases h),
        fun h ↦ (by rw [← hsrc] at h; cases h),
        fun _ r₁ r₂ hr ↦ ?_, fun h ↦ (by rw [← hsrc] at h; cases h)⟩
      rw [hr] at hs2
      cases r₁ using List.reverseRecOn with
      | nil =>
        simp only [List.map_nil, List.append_nil] at hs2
        have hζ := List.append_inj_left' hs2 rfl
        have ⟨hin, hout⟩ := ih2 hdst.symm r₂ (by simp [ht2, ← hζ])
        exact ⟨hin, by simp [hout]⟩
      | append_singleton r₁' x =>
        have hs2' : (r₂.map some ++ [none] ++ r₁'.map some) ++ [some x] = ζ ++ [none] := by
          simpa [List.append_assoc] using hs2
        cases (List.cons.inj (List.append_inj_right' hs2' rfl)).1
    · cases hact
    · cases hact
    · rcases hsq with ⟨hs2, _⟩
      refine ⟨fun h ↦ (by rw [← hsrc] at h; cases h), fun _ r hr ↦ ?_,
        fun h ↦ (by rw [← hsrc] at h; cases h), fun h ↦ (by rw [← hsrc] at h; cases h)⟩
      rw [hs2] at hr
      have hrnil : r = [] := List.map_eq_nil_iff.mp hr.symm
      rw [hrnil, ih3 hdst.symm]; exact ⟨rfl, rfl⟩

/-- Example 4 (`fig:fwww`): `dupFuncQA` computes `f(w) = ww` on `{a, b}*`. -/
theorem dupFuncQA_computes :
    dupFuncQA.ComputesFunction ioInputOf ioOutputOf Set.univ (fun w : List Bool ↦ w ++ w) := by
  refine ⟨⟨dupFuncQA_deterministic, fun w _ a _ ↦ ?_⟩, fun w _ ↦ ⟨?_, ?_⟩⟩
  · cases a <;> simp [ioInputOf, ioOutputOf]
  · cases w with
    | nil =>
      refine ⟨[.outEmpty], ⟨(3, []), .single_act _ ⟨⟨0, .act .outEmpty, .empty, [], 3⟩,
        by simp [dupFuncQA, dupFuncTransitions], rfl, rfl, rfl, ⟨rfl, rfl⟩⟩, rfl⟩, rfl, rfl⟩
    | cons x w' =>
      let u : List (IOAction Bool) :=
        (x :: w').map .inp ++ [.out x] ++ w'.map .out ++ (x :: w').map .out
      refine ⟨u, ⟨(3, []), ?_, rfl⟩, ?_, ?_⟩
      · have h0 : dupFuncQA.toProcessGraph.lts.MultiStep
            (0, []) ((x :: w').map .inp) (0, (w'.reverse ++ [x]).map some) := by
          simpa [List.reverse_cons] using dupFunc_s0_steps (x :: w') []
        have h01 : dupFuncQA.toProcessGraph.lts.Tr
            (0, (w'.reverse ++ [x]).map some) (.act (.out x))
            (1, [x].map some ++ [none] ++ w'.reverse.map some) := by
          cases x
          · exact ⟨⟨0, .act (.out false), .elem (some false), [some false, none], 1⟩,
              by simp [dupFuncQA, dupFuncTransitions], rfl, rfl, rfl,
              ⟨w'.reverse.map some, by simp, by simp⟩⟩
          · exact ⟨⟨0, .act (.out true), .elem (some true), [some true, none], 1⟩,
              by simp [dupFuncQA, dupFuncTransitions], rfl, rfl, rfl,
              ⟨w'.reverse.map some, by simp, by simp⟩⟩
        have h1 : dupFuncQA.toProcessGraph.lts.MultiStep
            (1, [x].map some ++ [none] ++ w'.reverse.map some) (w'.map .out)
            (1, (w'.reverse ++ [x]).map some ++ [none]) := by
          simpa using dupFunc_s1_steps w'.reverse [x]
        have h12 : dupFuncQA.toProcessGraph.lts.Tr
            (1, (w'.reverse ++ [x]).map some ++ [none]) .tau (2, (w'.reverse ++ [x]).map some) :=
          ⟨⟨1, .tau, .elem none, [], 2⟩, by simp [dupFuncQA, dupFuncTransitions],
            rfl, rfl, rfl, ⟨(w'.reverse ++ [x]).map some, rfl, rfl⟩⟩
        have h2 : dupFuncQA.toProcessGraph.lts.MultiStep
            (2, (w'.reverse ++ [x]).map some) ((x :: w').map .out) (2, []) := by
          simpa [List.reverse_append] using dupFunc_s2_steps (w'.reverse ++ [x])
        have h23 : dupFuncQA.toProcessGraph.lts.Tr (2, []) .tau (3, []) :=
          ⟨⟨2, .tau, .empty, [], 3⟩, by simp [dupFuncQA, dupFuncTransitions],
            rfl, rfl, rfl, ⟨rfl, rfl⟩⟩
        have htail := h1.trans _ (.tau h12 (h2.trans _ (.tau h23 (.refl _))))
        have hmid : dupFuncQA.toProcessGraph.lts.MultiStep (0, (w'.reverse ++ [x]).map some)
            ([.out x] ++ w'.map .out ++ (x :: w').map .out) (3, []) := by
          simpa [List.append_assoc] using TermLTS.MultiStep.act h01 htail
        have hinit : dupFuncQA.toProcessGraph.init = (0, []) := rfl
        rw [hinit]; simpa [u, List.append_assoc] using h0.trans _ hmid
      · have hfm_inp : ∀ l : List Bool, (l.map IOAction.inp).filterMap ioInputOf = l := by
          intro l; induction l with
          | nil => rfl
          | cons b bs ih => simp [ioInputOf, ih]
        have hfm_out : ∀ l : List Bool, (l.map IOAction.out).filterMap ioInputOf = [] := by
          intro l; induction l with
          | nil => rfl
          | cons b bs ih => simp [List.filterMap, ioInputOf, ih]
        simp only [u, List.filterMap_append, hfm_inp, hfm_out, List.filterMap, ioInputOf,
          List.append_nil]
      · have hfm_inp : ∀ l : List Bool, (l.map IOAction.inp).filterMap ioOutputOf = [] := by
          intro l; induction l with
          | nil => rfl
          | cons b bs ih => simp [List.filterMap, ioOutputOf, ih]
        have hfm_out : ∀ l : List Bool,
            ((l.map IOAction.out).filterMap ioOutputOf).flatten = l := by
          intro l; induction l with
          | nil => rfl
          | cons b bs ih =>
            simp only [List.map_cons, List.filterMap_cons, ioOutputOf, List.flatten_cons,
              List.singleton_append, ih]
        simp only [u, List.filterMap_append, List.flatten_append, hfm_inp, hfm_out,
          List.filterMap, ioOutputOf, List.nil_append, List.flatten_cons,
          List.singleton_append]
  · rintro u ⟨p', hm, hp'⟩ hin
    have h0 := (dupFunc_sound hm hp').2.2.2 rfl [] rfl
    simpa [hin] using h0

/-! ## Example 5 (Figure `fig:comp`): Comparing equal-length binary numbers -/

/-- Data alphabet for Example 5 (`fig:comp`): `{0, 1, >, yes, no}`. -/
inductive CompSym : Type where
  | b0 : CompSym
  | b1 : CompSym
  | gt : CompSym
  | yes : CompSym
  | no : CompSym
  deriving DecidableEq

instance instFiniteCompSym : Finite CompSym := by
  let f : Fin 5 → CompSym := fun
    | ⟨0, _⟩ => .b0
    | ⟨1, _⟩ => .b1
    | ⟨2, _⟩ => .gt
    | ⟨3, _⟩ => .yes
    | ⟨4, _⟩ => .no
  exact Finite.of_surjective f fun
    | .b0 => ⟨0, rfl⟩
    | .b1 => ⟨1, rfl⟩
    | .gt => ⟨2, rfl⟩
    | .yes => ⟨3, rfl⟩
    | .no => ⟨4, rfl⟩

/-- Transitions of Example 5 (`fig:comp`). -/
@[expose] def compareTransitions : Set (QATransition (Fin 5) (IOAction CompSym) CompSym) :=
  { ⟨0, .act (.inp .b0), .any, [.b0], 0⟩,
    ⟨0, .act (.inp .b1), .any, [.b1], 0⟩,
    ⟨0, .act (.inp .gt), .any, [], 1⟩,
    ⟨1, .act (.inp .b0), .elem .b0, [], 1⟩,
    ⟨1, .act (.inp .b1), .elem .b1, [], 1⟩,
    ⟨1, .act (.inp .b0), .elem .b1, [], 4⟩,
    ⟨1, .act (.inp .b1), .elem .b0, [], 2⟩,
    ⟨1, .act (.out .no), .empty, [], 3⟩,
    ⟨4, .act (.out .yes), .any, [], 3⟩,
    ⟨2, .act (.out .no), .any, [], 3⟩ }

/-- Example 5 (`fig:comp`): Deterministic `τ`-free queue automaton comparing binary numbers. -/
abbrev compareQA : QueueAutomaton.{0, 0} (IOAction CompSym) where
  State := Fin 5
  Data := CompSym
  stateFinite := inferInstance
  stateNonempty := ⟨0⟩
  actFinite := inferInstance
  actNonempty := ⟨.outEmpty⟩
  dataFinite := inferInstance
  dataNonempty := ⟨.b0⟩
  transitions := compareTransitions
  transitions_finite := by
    unfold compareTransitions
    exact Set.toFinite _
  init := 0
  final s := s = 3

/-- Example 5 (`fig:comp`): `compareQA` has no `τ`-transitions. -/
theorem compareQA_no_tau : ∀ u ∈ compareQA.transitions, u.act ≠ .tau := by
  intro u hu
  simp only [compareQA, compareTransitions, Set.mem_insert_iff, Set.mem_singleton_iff] at hu
  rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    intro h <;> cases h

/-- Example 5 (`fig:comp`): `compareQA` is deterministic (Definition 4). -/
theorem compareQA_deterministic : compareQA.toProcessGraph.IsDeterministic := by
  refine ⟨⟨fun s a t₁ t₂ h₁ h₂ ↦ ?_⟩, fun s t hτ _ _ _ ↦ ?_⟩
  · rcases h₁ with ⟨tr₁, hm₁, hs₁, ha₁, hd₁, hq₁⟩
    rcases h₂ with ⟨tr₂, hm₂, hs₂, ha₂, hd₂, hq₂⟩
    simp only [compareQA, compareTransitions, Set.mem_insert_iff, Set.mem_singleton_iff] at hm₁ hm₂
    rcases hm₁ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases hm₂ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    first
      | (rw [← hs₁] at hs₂; cases hs₂; done)
      | (rw [← ha₁] at ha₂; cases ha₂; done)
      | (dsimp only at hs₁ hs₂ ha₁ ha₂ hd₁ hd₂ hq₁ hq₂;
         first
           | (rcases stepQueue_elem_iff.mp hq₁ with ⟨ζ₁, h₁', h₁''⟩;
              rcases stepQueue_elem_iff.mp hq₂ with ⟨ζ₂, h₂', h₂''⟩;
              rw [h₁'] at h₂';
              first
                | (cases (List.cons.inj (List.append_inj_right' h₂' rfl)).1; done)
                | (have hζ := List.append_inj_left' h₂' rfl;
                   exact Prod.ext (hd₁.symm.trans hd₂) (by rw [h₁'', h₂'', hζ])))
           | (rcases stepQueue_empty_iff.mp hq₁ with ⟨_, h₁''⟩;
              rcases stepQueue_empty_iff.mp hq₂ with ⟨_, h₂''⟩;
              exact Prod.ext (hd₁.symm.trans hd₂) (h₁''.trans h₂''.symm))
           | exact Prod.ext (hd₁.symm.trans hd₂)
               ((stepQueue_any_iff.mp hq₁).trans (stepQueue_any_iff.mp hq₂).symm))
  · rcases hτ with ⟨tr, hmem, _, ha, _, _⟩
    exact compareQA_no_tau tr hmem ha

/-- Convert a Boolean bit (`false = 0`, `true = 1`) into `CompSym`. -/
@[expose] def boolToCompSym (b : Bool) : CompSym := if b then .b1 else .b0

/-- Big-endian numeric value of a binary digit list. -/
@[expose] def binVal : List Bool → ℕ
  | [] => 0
  | b :: l => (if b then 2 ^ l.length else 0) + binVal l

private theorem compare_load (x q : List CompSym) (hx : ∀ c ∈ x, c = .b0 ∨ c = .b1) :
    compareQA.toProcessGraph.lts.MultiStep (0, q) (x.map .inp) (0, x.reverse ++ q) := by
  induction x generalizing q with
  | nil => exact .refl _
  | cons c x ih =>
    have hc := hx c (List.mem_cons_self ..)
    have htr : compareQA.toProcessGraph.lts.Tr (0, q) (.act (.inp c)) (0, c :: q) := by
      rcases hc with rfl | rfl
      · exact ⟨⟨0, .act (.inp .b0), .any, [.b0], 0⟩, by simp [compareQA, compareTransitions],
          rfl, rfl, rfl, rfl⟩
      · exact ⟨⟨0, .act (.inp .b1), .any, [.b1], 0⟩, by simp [compareQA, compareTransitions],
          rfl, rfl, rfl, rfl⟩
    simpa [List.reverse_cons, List.append_assoc] using
      TermLTS.MultiStep.act htr (ih (c :: q) fun y hy ↦ hx y (List.mem_cons_of_mem _ hy))

private theorem binVal_lt_two_pow (l : List Bool) : binVal l < 2 ^ l.length := by
  induction l with
  | nil => simp [binVal]
  | cons b l ih =>
    simp only [binVal, List.length_cons, pow_succ]
    cases b <;> simp <;> omega

private theorem compare_from_s1 (x y : List Bool) (hlen : x.length = y.length) :
    ∃ pfx : List Bool, pfx <+: y ∧
      compareQA.toProcessGraph.lts.MultiStep
        (1, (x.map boolToCompSym).reverse)
        ((pfx.map boolToCompSym).map .inp ++ [.out (if binVal y < binVal x then .yes else .no)])
        (3, (x.drop pfx.length).map boolToCompSym |>.reverse) := by
  induction x generalizing y with
  | nil =>
    cases y with
    | nil =>
      refine ⟨[], List.nil_prefix, ?_⟩
      simpa [binVal] using TermLTS.MultiStep.single_act compareQA.toProcessGraph.lts
        ⟨⟨1, .act (.out .no), .empty, [], 3⟩, by simp [compareQA, compareTransitions],
          rfl, rfl, rfl, ⟨rfl, rfl⟩⟩
    | cons _ _ => simp at hlen
  | cons bx x' ih =>
    cases y with
    | nil => simp at hlen
    | cons by_ y' =>
      have hlen' : x'.length = y'.length := Nat.succ.inj hlen
      cases bx <;> cases by_
      · -- 0 vs 0: match and recurse
        have hstep : compareQA.toProcessGraph.lts.Tr
            (1, ((false :: x').map boolToCompSym).reverse) (.act (.inp .b0))
            (1, (x'.map boolToCompSym).reverse) :=
          ⟨⟨1, .act (.inp .b0), .elem .b0, [], 1⟩, by simp [compareQA, compareTransitions],
            rfl, rfl, rfl, ⟨(x'.map boolToCompSym).reverse, by simp [boolToCompSym], rfl⟩⟩
        obtain ⟨pfx, hpfx, hm⟩ := ih y' hlen'
        refine ⟨false :: pfx, List.cons_prefix_cons.mpr ⟨rfl, hpfx⟩, ?_⟩
        simpa [binVal, boolToCompSym, hlen'] using TermLTS.MultiStep.act hstep hm
      · -- 0 vs 1: x < y, output no immediately!
        have hlt : ¬ binVal (true :: y') < binVal (false :: x') := by
          have hx := binVal_lt_two_pow x'
          rw [hlen'] at hx
          simp only [binVal, Bool.false_eq_true, ↓reduceIte, zero_add]
          omega
        refine ⟨[true], ⟨y', rfl⟩, ?_⟩
        have h12 : compareQA.toProcessGraph.lts.Tr
            (1, ((false :: x').map boolToCompSym).reverse) (.act (.inp .b1))
            (2, (x'.map boolToCompSym).reverse) :=
          ⟨⟨1, .act (.inp .b1), .elem .b0, [], 2⟩, by simp [compareQA, compareTransitions],
            rfl, rfl, rfl, ⟨(x'.map boolToCompSym).reverse, by simp [boolToCompSym], rfl⟩⟩
        have h23 : compareQA.toProcessGraph.lts.Tr
            (2, (x'.map boolToCompSym).reverse) (.act (.out .no))
            (3, (x'.map boolToCompSym).reverse) :=
          ⟨⟨2, .act (.out .no), .any, [], 3⟩, by simp [compareQA, compareTransitions],
            rfl, rfl, rfl, rfl⟩
        simpa [hlt, boolToCompSym] using TermLTS.MultiStep.act h12 (.single_act _ h23)
      · -- 1 vs 0: x > y, output yes immediately!
        have hgt : binVal (false :: y') < binVal (true :: x') := by
          have hy := binVal_lt_two_pow y'
          simp only [binVal, hlen', Bool.false_eq_true, ↓reduceIte, zero_add]
          omega
        refine ⟨[false], ⟨y', rfl⟩, ?_⟩
        have h14 : compareQA.toProcessGraph.lts.Tr
            (1, ((true :: x').map boolToCompSym).reverse) (.act (.inp .b0))
            (4, (x'.map boolToCompSym).reverse) :=
          ⟨⟨1, .act (.inp .b0), .elem .b1, [], 4⟩, by simp [compareQA, compareTransitions],
            rfl, rfl, rfl, ⟨(x'.map boolToCompSym).reverse, by simp [boolToCompSym], rfl⟩⟩
        have h43 : compareQA.toProcessGraph.lts.Tr
            (4, (x'.map boolToCompSym).reverse) (.act (.out .yes))
            (3, (x'.map boolToCompSym).reverse) :=
          ⟨⟨4, .act (.out .yes), .any, [], 3⟩, by simp [compareQA, compareTransitions],
            rfl, rfl, rfl, rfl⟩
        simpa [hgt, boolToCompSym] using TermLTS.MultiStep.act h14 (.single_act _ h43)
      · -- 1 vs 1: match and recurse
        have hstep : compareQA.toProcessGraph.lts.Tr
            (1, ((true :: x').map boolToCompSym).reverse) (.act (.inp .b1))
            (1, (x'.map boolToCompSym).reverse) :=
          ⟨⟨1, .act (.inp .b1), .elem .b1, [], 1⟩, by simp [compareQA, compareTransitions],
            rfl, rfl, rfl, ⟨(x'.map boolToCompSym).reverse, by simp [boolToCompSym], rfl⟩⟩
        obtain ⟨pfx, hpfx, hm⟩ := ih y' hlen'
        refine ⟨true :: pfx, List.cons_prefix_cons.mpr ⟨rfl, hpfx⟩, ?_⟩
        simpa [binVal, boolToCompSym, hlen'] using TermLTS.MultiStep.act hstep hm

/-- Example 5 (`fig:comp`): For any equal-length binary strings `x, y`, `compareQA` accepts a
prefix `x > pfx` (stopping as soon as `x` and `y` differ) and outputs `yes` iff
`binVal x > binVal y` and `no` otherwise. -/
theorem compareQA_compares (x y : List Bool) (hlen : x.length = y.length) :
    ∃ pfx : List Bool, pfx <+: y ∧
      ((x.map boolToCompSym).map .inp ++ [.inp .gt] ++ (pfx.map boolToCompSym).map .inp ++
        [.out (if binVal y < binVal x then .yes else .no)]) ∈ compareQA.language := by
  obtain ⟨pfx, hpfx, h13⟩ := compare_from_s1 x y hlen
  refine ⟨pfx, hpfx, (3, (x.drop pfx.length).map boolToCompSym |>.reverse), ?_, rfl⟩
  have h0 := compare_load (x.map boolToCompSym) [] (by
    intro c hc; rcases List.mem_map.mp hc with ⟨b, _, rfl⟩
    cases b <;> simp [boolToCompSym])
  simp only [List.append_nil] at h0
  have hgt : compareQA.toProcessGraph.lts.Tr
      (0, (x.map boolToCompSym).reverse) (.act (.inp .gt))
      (1, (x.map boolToCompSym).reverse) :=
    ⟨⟨0, .act (.inp .gt), .any, [], 1⟩, by simp [compareQA, compareTransitions],
      rfl, rfl, rfl, rfl⟩
  have hinit : compareQA.toProcessGraph.init = (0, []) := rfl
  rw [hinit]; simpa [List.append_assoc] using h0.trans _ (.act hgt h13)

/-! ## Figure `infbranch`: Queue automaton whose branching-bisimilarity quotient is
infinitely branching -/

/-- Transitions of Figure `infbranch`. -/
@[expose] def infBranchTransitions : Set (QATransition (Fin 3) Unit Unit) :=
  { ⟨0, .tau, .any, [()], 0⟩,
    ⟨0, .tau, .elem (), [], 0⟩,
    ⟨0, .act (), .elem (), [], 1⟩,
    ⟨1, .act (), .elem (), [], 1⟩,
    ⟨1, .tau, .empty, [], 2⟩ }

/-- Figure `infbranch`: Boundedly branching queue automaton whose minimal branching-bisimilarity
quotient is infinitely branching. -/
abbrev infBranchQA : QueueAutomaton.{0, 0} Unit where
  State := Fin 3
  Data := Unit
  stateFinite := inferInstance
  stateNonempty := ⟨0⟩
  actFinite := inferInstance
  actNonempty := ⟨()⟩
  dataFinite := inferInstance
  dataNonempty := ⟨()⟩
  transitions := infBranchTransitions
  transitions_finite := by
    unfold infBranchTransitions
    exact Set.toFinite _
  init := 0
  final s := s = 2

private theorem infBranch_tau_s0 (q₁ q₂ : List Unit) :
    infBranchQA.toProcessGraph.lts.TauSteps (0, q₁) (0, q₂) := by
  have hdown : ∀ q : List Unit, infBranchQA.toProcessGraph.lts.TauSteps (0, q) (0, []) := by
    intro q
    induction q using List.reverseRecOn with
    | nil => exact .refl _ _
    | append_singleton q' x ih =>
      have hst : infBranchQA.toProcessGraph.lts.Tr (0, q' ++ [x]) .tau (0, q') :=
        ⟨⟨0, .tau, .elem (), [], 0⟩, by simp [infBranchQA, infBranchTransitions],
          rfl, rfl, rfl, ⟨q', rfl, rfl⟩⟩
      exact ih.head _ hst
  have hup : ∀ q : List Unit, infBranchQA.toProcessGraph.lts.TauSteps (0, []) (0, q) := by
    intro q
    induction q with
    | nil => exact .refl _ _
    | cons x q' ih =>
      have hst : infBranchQA.toProcessGraph.lts.Tr (0, q') .tau (0, () :: q') :=
        ⟨⟨0, .tau, .any, [()], 0⟩, by simp [infBranchQA, infBranchTransitions],
          rfl, rfl, rfl, rfl⟩
      exact ih.tail _ hst
  exact (hdown q₁).trans _ (hup q₂)

private theorem infBranch_s1_lang (q : List Unit) :
    infBranchQA.toProcessGraph.lts.languageFrom (1, q) = {List.replicate q.length ()} := by
  ext w
  constructor
  · rintro ⟨p', hm, hp'⟩
    have haux : ∀ {p z : Fin 3 × List Unit} {u : List Unit},
        infBranchQA.toProcessGraph.lts.MultiStep p u z → z.1 = 2 →
        (p.1 = 2 → u = []) ∧ (p.1 = 1 → u = List.replicate p.2.length ()) := by
      intro p z u hm' hz
      induction hm' with
      | refl s =>
        exact ⟨fun _ ↦ rfl, fun h1 ↦ (by rw [h1] at hz; cases hz)⟩
      | @act s t z a v htr _ ih =>
        obtain ⟨_, ih1⟩ := ih hz
        rcases htr with ⟨tr, hm, hsrc, hact, hdst, hsq⟩
        simp only [infBranchQA, infBranchTransitions, Set.mem_insert_iff,
          Set.mem_singleton_iff] at hm
        rcases hm with rfl | rfl | rfl | rfl | rfl
        · cases hact
        · cases hact
        · exact ⟨fun h ↦ (by rw [← hsrc] at h; cases h),
            fun h ↦ (by rw [← hsrc] at h; cases h)⟩
        · rcases ActTau.act.inj hact with rfl; rcases hsq with ⟨ζ, hs2, ht2⟩
          refine ⟨fun h ↦ (by rw [← hsrc] at h; cases h), fun _ ↦ ?_⟩
          have hv := ih1 hdst.symm
          rw [ht2] at hv
          simp [hs2, hv, List.replicate_succ]
        · cases hact
      | @tau s t z v htr _ ih =>
        obtain ⟨ih2, _⟩ := ih hz
        rcases htr with ⟨tr, hm, hsrc, hact, hdst, hsq⟩
        simp only [infBranchQA, infBranchTransitions, Set.mem_insert_iff,
          Set.mem_singleton_iff] at hm
        rcases hm with rfl | rfl | rfl | rfl | rfl
        · exact ⟨fun h ↦ (by rw [← hsrc] at h; cases h),
            fun h ↦ (by rw [← hsrc] at h; cases h)⟩
        · exact ⟨fun h ↦ (by rw [← hsrc] at h; cases h),
            fun h ↦ (by rw [← hsrc] at h; cases h)⟩
        · cases hact
        · cases hact
        · rcases hsq with ⟨hs2, _⟩
          refine ⟨fun h ↦ (by rw [← hsrc] at h; cases h), fun _ ↦ ?_⟩
          rw [hs2, ih2 hdst.symm]; rfl
    exact Set.mem_singleton_iff.mpr ((haux hm hp').2 rfl)
  · intro hw
    change w = List.replicate q.length () at hw
    subst hw
    refine ⟨(2, []), ?_, rfl⟩
    have h12 : infBranchQA.toProcessGraph.lts.Tr (1, []) .tau (2, []) :=
      ⟨⟨1, .tau, .empty, [], 2⟩, by simp [infBranchQA, infBranchTransitions],
        rfl, rfl, rfl, ⟨rfl, rfl⟩⟩
    have hloop : ∀ r : List Unit,
        infBranchQA.toProcessGraph.lts.MultiStep (1, r) (List.replicate r.length ()) (1, []) := by
      intro r
      induction r using List.reverseRecOn with
      | nil => exact .refl _
      | append_singleton r' x ih =>
        have hst : infBranchQA.toProcessGraph.lts.Tr (1, r' ++ [x]) (.act ()) (1, r') :=
          ⟨⟨1, .act (), .elem (), [], 1⟩, by simp [infBranchQA, infBranchTransitions],
            rfl, rfl, rfl, ⟨r', rfl, rfl⟩⟩
        simpa [List.replicate_succ] using TermLTS.MultiStep.act hst ih
    simpa using (hloop q).trans _ (.tau h12 (.refl _))

/-- Figure `infbranch`: Every `(0, 1^n)` is branching bisimilar to `(0, [])` and transitions via
`a` to `(1, 1^n)`, while the states `(1, 1^n)` for `n : ℕ` are pairwise non-branching-bisimilar.
Hence the quotient by branching bisimilarity is infinitely branching at the initial state. -/
theorem infBranchQA_quotient_infinitely_branching :
    (∀ n : ℕ, infBranchQA.toProcessGraph.lts.BranchingBisim (0, []) (0, List.replicate n ())) ∧
    (∀ n : ℕ, infBranchQA.toProcessGraph.lts.Tr (0, List.replicate (n + 1) ()) (.act ())
      (1, List.replicate n ())) ∧
    (∀ n m : ℕ, n ≠ m →
      ¬ infBranchQA.toProcessGraph.lts.BranchingBisim
        (1, List.replicate n ()) (1, List.replicate m ())) := by
  refine ⟨?_, ?_, ?_⟩
  · intro n
    let R : (Fin 3 × List Unit) → (Fin 3 × List Unit) → Prop :=
      fun p q ↦ p = q ∨ (p.1 = 0 ∧ q.1 = 0)
    refine ⟨R, ⟨?_, ?_⟩, Or.inr ⟨rfl, rfl⟩⟩
    · rintro p q (rfl | ⟨h1, h2⟩)
      · exact Or.inl rfl
      · exact Or.inr ⟨h2, h1⟩
    · rintro p q (rfl | ⟨hp0, hq0⟩)
      · exact ⟨fun a p' h ↦ ⟨p', p, .refl _ _, .of_tr _ h, Or.inl rfl, Or.inl rfl⟩,
          fun ht ↦ ⟨p, .refl _ _, ht⟩⟩
      · refine ⟨fun a p' h ↦ ?_, fun ht ↦ ?_⟩
        · rcases p with ⟨s, qp⟩; rcases q with ⟨t, qq⟩
          simp only at hp0 hq0; subst hp0; subst hq0
          exact ⟨p', (0, qp), infBranch_tau_s0 qq qp, .of_tr _ h, Or.inr ⟨rfl, rfl⟩, Or.inl rfl⟩
        · have hp2 : p.1 = 2 := ht
          rw [hp0] at hp2; cases hp2
  · intro n
    exact ⟨⟨0, .act (), .elem (), [], 1⟩, by simp [infBranchQA, infBranchTransitions],
      rfl, rfl, rfl, ⟨List.replicate n (), by simp [List.replicate_succ'], rfl⟩⟩
  · intro n m hne hbb
    have hpg :
        (ProcessGraph.mk _ infBranchQA.toProcessGraph.lts (1, List.replicate n ())).BranchingBisim
        (ProcessGraph.mk _ infBranchQA.toProcessGraph.lts (1, List.replicate m ())) := by
      rcases hbb with ⟨R, hR, hnm⟩
      exact ProcessGraph.BranchingBisim.of_het
        ⟨fun _ _ h a s' htr ↦ (hR.2 h).1 a s' htr,
         fun _ _ h a s' htr ↦ by
           obtain ⟨t', t'', ht'', hopt, h1, h2⟩ := (hR.2 (hR.1 h)).1 a s' htr
           exact ⟨t', t'', ht'', hopt, hR.1 h1, hR.1 h2⟩,
         fun _ _ h ht ↦ (hR.2 h).2 ht,
         fun _ _ h ht ↦ (hR.2 (hR.1 h)).2 ht⟩ hnm
    have hlang := hpg.language_eq
    change infBranchQA.toProcessGraph.lts.languageFrom (1, List.replicate n ()) =
      infBranchQA.toProcessGraph.lts.languageFrom (1, List.replicate m ()) at hlang
    rw [infBranch_s1_lang, infBranch_s1_lang] at hlang
    simp only [List.length_replicate] at hlang
    have heq : List.replicate n () = List.replicate m () := by
      have hmem : List.replicate n () ∈ ({List.replicate m ()} : Language Unit) := by
        rw [← hlang]; rfl
      exact hmem
    exact hne (by simpa using congrArg List.length heq)

end Papers.arxiv_2502_08345
