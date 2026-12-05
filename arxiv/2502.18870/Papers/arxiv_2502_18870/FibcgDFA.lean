module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rob Burns, "Chung-Graham and Zeckendorf
   representations", arXiv:2502.18870, https://arxiv.org/abs/2502.18870. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_18870.Addition

import Mathlib.Data.Nat.Fib.Basic

/-!
# Explicit 9-State `fibcg` Conversion Automaton

This module formalizes the explicit 9-state deterministic finite automaton `fibcg` (with dead state
`none`) converting between least-significant-digit-first Zeckendorf and Chung–Graham representations
from Figure `\ref{fibcg}` of Section 2 of Rob Burns, *Chung-Graham and Zeckendorf representations*
(`arXiv:2502.18870`), and proves that its accepted language coincides with `fibcgLanguage`.

## Main declarations

* `Papers.arxiv_2502_18870.fibcgStep`, `Papers.arxiv_2502_18870.fibcgStep_def`: transition
  function of the explicit 9-state (+ dead state `none`) `fibcg` automaton.
* `Papers.arxiv_2502_18870.fibcgDFA`, `Papers.arxiv_2502_18870.fibcgDFA_def`,
  `Papers.arxiv_2502_18870.fibcgDFA_start`, `Papers.arxiv_2502_18870.fibcgDFA_step`,
  `Papers.arxiv_2502_18870.fibcgDFA_accept`: the explicit `DFA (Fin 2 × Fin 3) (Option (Fin 9))`
  from Figure 2 (`fibcg.png`).
* `Papers.arxiv_2502_18870.fibcgDFA_accepts_eq`: proof that `fibcgDFA.accepts = fibcgLanguage`
  under standard Lean axioms.

## Source correspondence

* Section 2 (Figure `\ref{fibcg}`, `fibcg`): `fibcgStep`, `fibcgDFA`, `fibcgDFA_accepts_eq`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2502_18870

/-! ### Explicit 9-state `fibcg` DFA (Figure `\ref{fibcg}`) -/

/-- Transition function of the explicit 9-state (+ dead state `none`) `fibcg` conversion DFA over
`Fin 2 × Fin 3` from Figure 2 (`fibcg.png`). -/
def fibcgStep (q : Option (Fin 9)) (a : Fin 2 × Fin 3) : Option (Fin 9) :=
  match q, a with
  | some 0, (0, 0) => some 1
  | some 0, (1, 1) => some 1
  | some 0, (1, 0) => some 2
  | some 0, (0, 1) => some 3
  | some 0, (0, 2) => some 4
  | some 1, (0, 0) => some 5
  | some 2, (0, 0) => some 6
  | some 3, (1, 0) => some 6
  | some 4, (1, 0) => some 8
  | some 4, (0, 0) => some 7
  | some 5, (0, 0) => some 1
  | some 5, (1, 1) => some 1
  | some 5, (1, 0) => some 2
  | some 6, (0, 1) => some 3
  | some 6, (0, 2) => some 4
  | some 7, (0, 1) => some 4
  | some 7, (0, 0) => some 3
  | some 8, (0, 0) => some 1
  | _, _ => none

/-- Definitional unfolding of `fibcgStep`. -/
theorem fibcgStep_def (q : Option (Fin 9)) (a : Fin 2 × Fin 3) :
    fibcgStep q a =
      match q, a with
      | some 0, (0, 0) => some 1
      | some 0, (1, 1) => some 1
      | some 0, (1, 0) => some 2
      | some 0, (0, 1) => some 3
      | some 0, (0, 2) => some 4
      | some 1, (0, 0) => some 5
      | some 2, (0, 0) => some 6
      | some 3, (1, 0) => some 6
      | some 4, (1, 0) => some 8
      | some 4, (0, 0) => some 7
      | some 5, (0, 0) => some 1
      | some 5, (1, 1) => some 1
      | some 5, (1, 0) => some 2
      | some 6, (0, 1) => some 3
      | some 6, (0, 2) => some 4
      | some 7, (0, 1) => some 4
      | some 7, (0, 0) => some 3
      | some 8, (0, 0) => some 1
      | _, _ => none := by
  rfl

/-- The explicit 9-state (+ dead state `none`) `fibcg` DFA over `Fin 2 × Fin 3` from
Figure 2 (`fibcg.png`), starting at `some 0` and accepting `{some 0, some 1, some 5, some 8}`. -/
def fibcgDFA : DFA (Fin 2 × Fin 3) (Option (Fin 9)) where
  step := fibcgStep
  start := some 0
  accept := {some 0, some 1, some 5, some 8}

/-- Definitional unfolding of `fibcgDFA`. -/
theorem fibcgDFA_def :
    fibcgDFA = ⟨fibcgStep, some 0, {some 0, some 1, some 5, some 8}⟩ := by
  rfl

/-- The start state of `fibcgDFA` is `some 0`. -/
@[simp, grind =]
theorem fibcgDFA_start : fibcgDFA.start = some 0 := by
  rfl

/-- The transition function of `fibcgDFA` is `fibcgStep`. -/
@[simp, grind =]
theorem fibcgDFA_step : fibcgDFA.step = fibcgStep := by
  rfl

/-- The accepting set of `fibcgDFA` is `{some 0, some 1, some 5, some 8}`. -/
@[simp, grind =]
theorem fibcgDFA_accept : fibcgDFA.accept = {some 0, some 1, some 5, some 8} := by
  rfl

/-! ### Finite-digit case helpers and soundness invariant -/

private lemma fin2_cases (a : Fin 2) : a = 0 ∨ a = 1 := by
  rcases a with ⟨_ | _ | n, ha⟩
  · exact Or.inl rfl
  · exact Or.inr rfl
  · omega

private lemma fin3_cases (a : Fin 3) : a = 0 ∨ a = 1 ∨ a = 2 := by
  rcases a with ⟨_ | _ | _ | n, ha⟩
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)
  · omega

private lemma fin9_cases (q : Fin 9) :
    q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 ∨ q = 6 ∨ q = 7 ∨ q = 8 := by
  rcases q with ⟨_ | _ | _ | _ | _ | _ | _ | _ | _ | n, hq⟩
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr (Or.inl rfl))
  · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))))
  · omega

private lemma isValidZeckWord_append_singleton {u : List (Fin 2)} {a : Fin 2}
    (hu : IsValidZeckWord u) (h : a = 0 ∨ u.getLast? ≠ some 1) :
    IsValidZeckWord (u ++ [a]) := by
  rcases h with rfl | hlast
  · exact (isValidZeckWord_append_zero u).mpr hu
  · intro i hi ⟨h1, h2⟩
    have hi1 : i + 1 < u.length + 1 := by simpa using hi
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi1) with hlt | heq
    · rw [List.getElem_append_left (by omega)] at h1
      rw [List.getElem_append_left hlt] at h2
      exact hu i hlt ⟨h1, h2⟩
    · have hi_lt : i < u.length := by omega
      rw [List.getElem_append_left hi_lt] at h1
      have hgl : u.getLast? = some u[i] := by
        rw [List.getLast?_eq_getElem?]
        have hlen : u.length - 1 = i := by omega
        rw [hlen, List.getElem?_eq_getElem hi_lt]
      exact hlast (hgl.trans (congrArg some h1))

private def fibcgInv (w : List (Fin 2 × Fin 3)) (q : Fin 9) : Prop :=
  let u := w.map Prod.fst
  let x := w.map Prod.snd
  let L := w.length
  let diff : ℤ := (finWordEval x : ℤ) - (finWordEval u : ℤ)
  IsValidZeckWord u ∧
    match q with
    | 0 => L = 0 ∧ diff = 0 ∧ u.getLast? ≠ some 1 ∧ cgvalDFA.eval x = .evenClosed
    | 1 => diff = 0 ∧ cgvalDFA.eval x = .oddClosed
    | 2 => diff = -(Nat.fib (L + 1) : ℤ) ∧ cgvalDFA.eval x = .oddClosed
    | 3 => diff = (Nat.fib L : ℤ) ∧ u.getLast? ≠ some 1 ∧ cgvalDFA.eval x = .oddClosed
    | 4 => diff = (Nat.fib (L + 2) : ℤ) ∧ u.getLast? ≠ some 1 ∧ cgvalDFA.eval x = .oddUnclosed
    | 5 => diff = 0 ∧ u.getLast? ≠ some 1 ∧ cgvalDFA.eval x = .evenClosed
    | 6 => diff = -(Nat.fib L : ℤ) ∧ cgvalDFA.eval x = .evenClosed
    | 7 => diff = (Nat.fib (L + 1) : ℤ) ∧ cgvalDFA.eval x = .evenUnclosed
    | 8 => diff = 0 ∧ cgvalDFA.eval x = .evenUnclosed

private lemma fibcgInv_step {w : List (Fin 2 × Fin 3)} {q q' : Fin 9} {a : Fin 2} {b : Fin 3}
    (hq : fibcgInv w q) (hstep : fibcgStep (some q) (a, b) = some q') :
    fibcgInv (w ++ [(a, b)]) q' := by
  have hfib1 : Nat.fib (w.length + 2) = Nat.fib w.length + Nat.fib (w.length + 1) :=
    Nat.fib_add_two
  have hfib2 : Nat.fib (w.length + 3) = Nat.fib (w.length + 1) + Nat.fib (w.length + 2) :=
    Nat.fib_add_two
  have hcg : cgvalDFA.eval (w.map Prod.snd ++ [b]) = cgvalStep (cgvalDFA.eval (w.map Prod.snd)) b :=
    DFA.eval_append_singleton cgvalDFA (w.map Prod.snd) b
  have hdiff :
      (finWordEval (w.map Prod.snd ++ [b]) : ℤ) - (finWordEval (w.map Prod.fst ++ [a]) : ℤ) =
        ((finWordEval (w.map Prod.snd) : ℤ) - (finWordEval (w.map Prod.fst) : ℤ)) +
          ((b : ℤ) - (a : ℤ)) * (Nat.fib (w.length + 2) : ℤ) := by
    simp only [finWordEval_append_singleton, List.length_map, Nat.cast_add, Nat.cast_mul]
    ring
  rcases fin9_cases q with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases fin2_cases a with rfl | rfl <;>
    rcases fin3_cases b with rfl | rfl | rfl <;>
    dsimp [fibcgStep] at hstep <;>
    cases hstep <;>
    simp only [fibcgInv, List.map_append, List.map_cons, List.map_nil, List.length_append,
      List.length_singleton, hdiff, hcg]
  · rcases hq with ⟨hu, _, hd, _, hcx⟩
    exact ⟨isValidZeckWord_append_singleton hu (Or.inl rfl), by omega, by rw [hcx]; rfl⟩
  · rcases hq with ⟨hu, hL, hd, _, hcx⟩
    refine ⟨isValidZeckWord_append_singleton hu (Or.inl rfl), ?_, by simp, by rw [hcx]; rfl⟩
    have hf1 : Nat.fib (w.length + 1) = 1 := by rw [hL]; decide
    have hf2 : Nat.fib (w.length + 2) = 1 := by rw [hL]; decide
    omega
  · rcases hq with ⟨hu, hL, hd, _, hcx⟩
    refine ⟨isValidZeckWord_append_singleton hu (Or.inl rfl), ?_, by simp, by rw [hcx]; rfl⟩
    have hf2 : Nat.fib (w.length + 2) = 1 := by rw [hL]; decide
    have hf3 : Nat.fib (w.length + 1 + 2) = 2 := by rw [hL]; decide
    omega
  · rcases hq with ⟨hu, _, hd, hlast, hcx⟩
    refine ⟨isValidZeckWord_append_singleton hu (Or.inr hlast), ?_, by rw [hcx]; rfl⟩
    rw [show w.length + 1 + 1 = w.length + 2 by omega]; omega
  · rcases hq with ⟨hu, _, hd, hlast, hcx⟩
    exact ⟨isValidZeckWord_append_singleton hu (Or.inr hlast), by omega, by rw [hcx]; rfl⟩
  · rcases hq with ⟨hu, hd, hcx⟩
    exact ⟨isValidZeckWord_append_singleton hu (Or.inl rfl), by omega, by simp, by rw [hcx]; rfl⟩
  · rcases hq with ⟨hu, hd, hcx⟩
    exact ⟨isValidZeckWord_append_singleton hu (Or.inl rfl), by omega, by rw [hcx]; rfl⟩
  · rcases hq with ⟨hu, hd, hlast, hcx⟩
    exact ⟨isValidZeckWord_append_singleton hu (Or.inr hlast), by omega, by rw [hcx]; rfl⟩
  · rcases hq with ⟨hu, hd, _, hcx⟩
    refine ⟨isValidZeckWord_append_singleton hu (Or.inl rfl), ?_, by rw [hcx]; rfl⟩
    rw [show w.length + 1 + 1 = w.length + 2 by omega]; omega
  · rcases hq with ⟨hu, hd, hlast, hcx⟩
    exact ⟨isValidZeckWord_append_singleton hu (Or.inr hlast), by omega, by rw [hcx]; rfl⟩
  · rcases hq with ⟨hu, hd, _, hcx⟩
    exact ⟨isValidZeckWord_append_singleton hu (Or.inl rfl), by omega, by rw [hcx]; rfl⟩
  · rcases hq with ⟨hu, hd, hlast, hcx⟩
    refine ⟨isValidZeckWord_append_singleton hu (Or.inr hlast), ?_, by rw [hcx]; rfl⟩
    rw [show w.length + 1 + 1 = w.length + 2 by omega]; omega
  · rcases hq with ⟨hu, hd, hlast, hcx⟩
    exact ⟨isValidZeckWord_append_singleton hu (Or.inr hlast), by omega, by rw [hcx]; rfl⟩
  · rcases hq with ⟨hu, hd, hcx⟩
    exact ⟨isValidZeckWord_append_singleton hu (Or.inl rfl), by omega, by simp, by rw [hcx]; rfl⟩
  · rcases hq with ⟨hu, hd, hcx⟩
    refine ⟨isValidZeckWord_append_singleton hu (Or.inl rfl), ?_, by simp, by rw [hcx]; rfl⟩
    rw [show w.length + 1 + 2 = w.length + 3 by omega]; omega
  · rcases hq with ⟨hu, hd, hcx⟩
    exact ⟨isValidZeckWord_append_singleton hu (Or.inl rfl), by omega, by simp, by rw [hcx]; rfl⟩
  · rcases hq with ⟨hu, hd, hcx⟩
    refine ⟨isValidZeckWord_append_singleton hu (Or.inl rfl), ?_, by simp, by rw [hcx]; rfl⟩
    rw [show w.length + 1 + 2 = w.length + 3 by omega]; omega
  · rcases hq with ⟨hu, hd, hcx⟩
    exact ⟨isValidZeckWord_append_singleton hu (Or.inl rfl), by omega, by rw [hcx]; rfl⟩

private lemma fibcgInv_of_eval_eq_some (w : List (Fin 2 × Fin 3)) {q : Fin 9}
    (hq : fibcgDFA.eval w = some q) : fibcgInv w q := by
  induction w using List.reverseRecOn generalizing q with
  | nil =>
    have h0 : q = 0 := by simpa [DFA.eval_nil] using hq.symm
    subst h0
    exact ⟨isValidZeckWord_nil, rfl, rfl, by simp, rfl⟩
  | append_singleton w p ih =>
    rcases p with ⟨a, b⟩
    rw [DFA.eval_append_singleton, fibcgDFA_step] at hq
    cases hw : fibcgDFA.eval w with
    | none => simp [hw, fibcgStep] at hq
    | some q₀ =>
      rw [hw] at hq
      exact fibcgInv_step (ih hw) hq

private lemma isValidCGWord_of_cgval_ne_dead {x : List (Fin 3)} (h : cgvalDFA.eval x ≠ .dead) :
    IsValidCGWord x :=
  (mem_cgvalDFA_accepts_iff x).mp h

private lemma mem_fibcgLanguage_of_mem_accepts {w : List (Fin 2 × Fin 3)}
    (hw : w ∈ fibcgDFA.accepts) : w ∈ fibcgLanguage := by
  rw [DFA.mem_accepts, fibcgDFA_accept] at hw
  have hmem : ∀ q : Fin 9, fibcgDFA.eval w = some q →
      (q = 0 ∨ q = 1 ∨ q = 5 ∨ q = 8) → w ∈ fibcgLanguage := by
    intro q hev hq
    have hinv := fibcgInv_of_eval_eq_some w hev
    rw [fibcgLanguage_def]
    rcases hq with rfl | rfl | rfl | rfl
    · rcases hinv with ⟨hu, _, hd, _, hcx⟩
      exact ⟨hu, isValidCGWord_of_cgval_ne_dead (by simp [hcx]), by omega⟩
    · rcases hinv with ⟨hu, hd, hcx⟩
      exact ⟨hu, isValidCGWord_of_cgval_ne_dead (by simp [hcx]), by omega⟩
    · rcases hinv with ⟨hu, hd, _, hcx⟩
      exact ⟨hu, isValidCGWord_of_cgval_ne_dead (by simp [hcx]), by omega⟩
    · rcases hinv with ⟨hu, hd, hcx⟩
      exact ⟨hu, isValidCGWord_of_cgval_ne_dead (by simp [hcx]), by omega⟩
  rcases hw with h0 | h1 | h5 | h8
  · exact hmem 0 h0 (Or.inl rfl)
  · exact hmem 1 h1 (Or.inr (Or.inl rfl))
  · exact hmem 5 h5 (Or.inr (Or.inr (Or.inl rfl)))
  · exact hmem 8 h8 (Or.inr (Or.inr (Or.inr rfl)))

/-! ### Completeness via reachable states along `cgvalDFA` -/

private def FibcgReachable (x : List (Fin 3)) (q : Fin 9) : Prop :=
  ∃ u : List (Fin 2), u.length = x.length ∧ fibcgDFA.eval (List.zip u x) = some q

private lemma fibcgReachable_step {x : List (Fin 3)} {q q' : Fin 9} {a : Fin 2} {b : Fin 3}
    (hr : FibcgReachable x q) (hstep : fibcgStep (some q) (a, b) = some q') :
    FibcgReachable (x ++ [b]) q' := by
  rcases hr with ⟨u, hlen, hev⟩
  refine ⟨u ++ [a], by simp [hlen], ?_⟩
  have hzip : List.zip (u ++ [a]) (x ++ [b]) = List.zip u x ++ [(a, b)] :=
    List.zip_append hlen
  rw [hzip, DFA.eval_append_singleton, fibcgDFA_step, hev, hstep]

private lemma fibcgReachable_of_cgvalDFA (x : List (Fin 3)) :
    match cgvalDFA.eval x with
    | .evenClosed => FibcgReachable x 0 ∨ (FibcgReachable x 5 ∧ FibcgReachable x 6)
    | .oddClosed => FibcgReachable x 1 ∧ (FibcgReachable x 2 ∨ FibcgReachable x 3)
    | .oddUnclosed => FibcgReachable x 4
    | .evenUnclosed => FibcgReachable x 7 ∧ FibcgReachable x 8
    | .dead => True := by
  induction x using List.reverseRecOn with
  | nil => exact Or.inl ⟨[], rfl, rfl⟩
  | append_singleton x b ih =>
    have hcg : cgvalDFA.eval (x ++ [b]) = cgvalStep (cgvalDFA.eval x) b :=
      DFA.eval_append_singleton cgvalDFA x b
    rw [hcg]
    cases hx : cgvalDFA.eval x <;> rw [hx] at ih
    · rcases fin3_cases b with rfl | rfl | rfl
      · rcases ih with h0 | ⟨h5, _⟩
        · exact ⟨fibcgReachable_step h0 (a := 0) rfl,
            Or.inl (fibcgReachable_step h0 (a := 1) rfl)⟩
        · exact ⟨fibcgReachable_step h5 (a := 0) rfl,
            Or.inl (fibcgReachable_step h5 (a := 1) rfl)⟩
      · rcases ih with h0 | ⟨h5, h6⟩
        · exact ⟨fibcgReachable_step h0 (a := 1) rfl,
            Or.inr (fibcgReachable_step h0 (a := 0) rfl)⟩
        · exact ⟨fibcgReachable_step h5 (a := 1) rfl,
            Or.inr (fibcgReachable_step h6 (a := 0) rfl)⟩
      · rcases ih with h0 | ⟨_, h6⟩
        · exact fibcgReachable_step h0 (a := 0) rfl
        · exact fibcgReachable_step h6 (a := 0) rfl
    · rcases fin3_cases b with rfl | rfl | rfl
      · exact ⟨fibcgReachable_step ih.2 (a := 0) rfl,
          Or.inr (fibcgReachable_step ih.1 (a := 0) rfl)⟩
      · exact fibcgReachable_step ih.1 (a := 0) rfl
      · trivial
    · rcases fin3_cases b with rfl | rfl | rfl
      · rcases ih with ⟨h1, h2 | h3⟩
        · exact Or.inr ⟨fibcgReachable_step h1 (a := 0) rfl,
            fibcgReachable_step h2 (a := 0) rfl⟩
        · exact Or.inr ⟨fibcgReachable_step h1 (a := 0) rfl,
            fibcgReachable_step h3 (a := 1) rfl⟩
      · trivial
      · trivial
    · rcases fin3_cases b with rfl | rfl | rfl
      · exact ⟨fibcgReachable_step ih (a := 0) rfl, fibcgReachable_step ih (a := 1) rfl⟩
      · trivial
      · trivial
    · trivial

private lemma zip_map_fst_snd {α β : Type*} (w : List (α × β)) :
    List.zip (w.map Prod.fst) (w.map Prod.snd) = w := by
  induction w with
  | nil => rfl
  | cons p w ih => simp [ih]

/-- The explicit 9-state DFA `fibcgDFA` from Figure 2 (`fibcg.png`) recognizes `fibcgLanguage`. -/
theorem fibcgDFA_accepts_eq : fibcgDFA.accepts = fibcgLanguage := by
  ext w
  refine ⟨mem_fibcgLanguage_of_mem_accepts, fun hw ↦ ?_⟩
  rw [fibcgLanguage_def] at hw
  rcases hw with ⟨hu, hx, heval⟩
  set u := w.map Prod.fst
  set x := w.map Prod.snd
  have hlen : u.length = x.length := by simp [u, x]
  have hcg_ne : cgvalDFA.eval x ≠ .dead := (mem_cgvalDFA_accepts_iff x).mpr hx
  have hreach := fibcgReachable_of_cgvalDFA x
  have haccept_ex : ∃ u' : List (Fin 2), u'.length = x.length ∧
      List.zip u' x ∈ fibcgDFA.accepts := by
    cases hst : cgvalDFA.eval x <;> rw [hst] at hreach
    · rcases hreach with ⟨u', hlu, hev⟩ | ⟨⟨u', hlu, hev⟩, _⟩
      · exact ⟨u', hlu, by simp [DFA.mem_accepts, hev]⟩
      · exact ⟨u', hlu, by simp [DFA.mem_accepts, hev]⟩
    · rcases hreach.2 with ⟨u', hlu, hev⟩
      exact ⟨u', hlu, by simp [DFA.mem_accepts, hev]⟩
    · rcases hreach.1 with ⟨u', hlu, hev⟩
      exact ⟨u', hlu, by simp [DFA.mem_accepts, hev]⟩
    · rcases hreach with ⟨u', hlu, hev⟩
      have hinv := fibcgInv_of_eval_eq_some (List.zip u' x) hev
      rcases hinv with ⟨_, hd, _, _⟩
      rw [map_snd_zip_eq hlu, List.length_zip, hlu, min_self] at hd
      have hlt := finWordEval_lt_fib_of_isValidZeckWord hu
      rw [hlen] at hlt
      omega
    · exact False.elim (hcg_ne hst)
  rcases haccept_ex with ⟨u', hlu, hacc⟩
  have hlang' := mem_fibcgLanguage_of_mem_accepts hacc
  rw [mem_fibcgLanguage_iff hlu] at hlang'
  have hu_eq : u' = u := by
    rw [eq_zeckendorfWord_of_isValidZeckWord hlang'.1,
      eq_zeckendorfWord_of_isValidZeckWord hu, hlang'.2.2, ← heval, hlu, hlen]
  have hzip_eq : List.zip u' x = w := by
    rw [hu_eq]
    exact zip_map_fst_snd w
  rwa [← hzip_eq]

end Papers.arxiv_2502_18870
