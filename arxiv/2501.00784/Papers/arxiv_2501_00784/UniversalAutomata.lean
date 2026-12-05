module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jeffrey Shallit, "Cloitre's Self-Generating
   Sequence", arXiv:2501.00784v1, https://arxiv.org/abs/2501.00784v1. Original paper copyright (c)
   2025 Jeffrey Shallit, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2501_00784.MultiTrackEngine

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Section 7 Universal Multi-Track Automata (Part 1: `p_n` through `s_n`)

This module formalizes the first half of the Section 7 (`cloitre.tex:599-605`) universal
multi-track finite automaton constructions from Jeffrey Shallit, *Cloitre's Self-Generating
Sequence* (`arXiv:2501.00784v1`), under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`):

1. Reusable multi-track building-block recognizers (`hasMultiTrackDFA_eq_const`,
   `hasMultiTrackDFA_linEq_two`, `hasMultiTrackDFA_linLe_two`, `hasMultiTrackDFA_ge_const`,
   `hasMultiTrackDFA_genEps_val`, `hasMultiTrackDFA_mod2_eq`).
2. Universal multi-track DFAOs (`TauCeti.DFAO (Bool × Fin 2) (Fin N) α`):
   `universal_dfao_infPaperfolding`, `universal_dfao_genQ`, `universal_dfao_genD`,
   `universal_dfao_genDPrime`, `universal_dfao_genBSeq`.
3. Universal multi-track synchronized DFAs (`DFA (Bool × Fin 2 × Fin 2) (Fin N)`):
   `universal_dfa_genEPrime`, `universal_dfa_genSPrime`, `universal_dfa_genESeq`,
   `universal_dfa_genSSeq`.

The remaining second-level run and discrepancy automata (`genRSeq`, `genSigmaSeq`, `genGSeq`,
`genHSeq`, `genWSeq`) and the full infinite-prefix / finite-word Table 1 theorems live in
`UniversalRunAutomata.lean`.

## Main declarations

- `Papers.arxiv_2501_00784.universal_dfao_infPaperfolding`, `universal_dfao_genQ`,
  `universal_dfao_genD`, `universal_dfao_genDPrime`, `universal_dfao_genBSeq`.
- `Papers.arxiv_2501_00784.universal_dfa_genEPrime`, `universal_dfa_genSPrime`,
  `universal_dfa_genESeq`, `universal_dfa_genSSeq`.

## Source correspondence

- Section 7 (`cloitre.tex`, lines 594–605): single finite automata computing
  every Table 1 sequence analogue simultaneously over all finite unfolding words `f`.

## Formalization Notes

None in this module; Section 7 boundary discrepancies for Theorem 1 and OEIS A091960 are
documented in `GeneralPaperfolding.lean` and `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2501_00784

/-! ### 1. Multi-Track Building-Block Combinators and Modulo-3 Case Helpers -/

/-- Constant false relation is multi-track DFA recognizable. -/
theorem hasMultiTrackDFA_false (m : ℕ) :
    HasMultiTrackDFA m (fun _ _ ↦ False) :=
  (HasMultiTrackDFA.true m).not.congr fun _ _ _ ↦ by simp

/-- Constant closed proposition `P` is multi-track DFA recognizable. -/
theorem hasMultiTrackDFA_prop (m : ℕ) (P : Prop) :
    HasMultiTrackDFA m (fun _ _ ↦ P) := by
  by_cases h : P
  · exact (HasMultiTrackDFA.true m).congr fun _ _ _ ↦ by simp [h]
  · exact (hasMultiTrackDFA_false m).congr fun _ _ _ ↦ by simp [h]

/-- Finite existential disjunction `∃ j : Fin K, P j fBits x` preserves `HasMultiTrackDFA`. -/
theorem hasMultiTrackDFA_exists_fin {m K : ℕ}
    {P : Fin K → List Bool → (Fin m → ℕ) → Prop}
    (h : ∀ j : Fin K, HasMultiTrackDFA m (P j)) :
    HasMultiTrackDFA m (fun fBits x ↦ ∃ j : Fin K, P j fBits x) := by
  induction K with
  | zero =>
    refine (hasMultiTrackDFA_false m).congr fun _ _ _ ↦ ?_
    simp
  | succ K ih =>
    have h0 := h 0
    have hsucc : HasMultiTrackDFA m (fun fBits x ↦ ∃ j : Fin K, P j.succ fBits x) :=
      ih fun j ↦ h j.succ
    refine (h0.or hsucc).congr fun fBits x _ ↦ ?_
    constructor
    · rintro (hP | ⟨j, hP⟩)
      · exact ⟨0, hP⟩
      · exact ⟨j.succ, hP⟩
    · rintro ⟨j, hP⟩
      cases j using Fin.cases with
      | zero => exact Or.inl hP
      | succ j' => exact Or.inr ⟨j', hP⟩

/-- Track equality to a constant `x i = c` is multi-track DFA recognizable. -/
theorem hasMultiTrackDFA_eq_const (m : ℕ) (i : Fin m) (c : ℕ) :
    HasMultiTrackDFA m (fun _ x ↦ x i = c) :=
  ((HasMultiTrackDFA.linearEq 1 0 0 c).comap ![i, i]).congr fun _ _ _ ↦ by simp

/-- Equality `x i = x j` between two tracks is multi-track DFA recognizable. -/
theorem hasMultiTrackDFA_eq_two (m : ℕ) (i j : Fin m) :
    HasMultiTrackDFA m (fun _ x ↦ x i = x j) :=
  ((HasMultiTrackDFA.linearEq 1 0 1 0).comap ![i, j]).congr fun _ _ _ ↦ by simp

/-- Ordering `x i ≤ x j` between two tracks is multi-track DFA recognizable. -/
theorem hasMultiTrackDFA_le_two (m : ℕ) (i j : Fin m) :
    HasMultiTrackDFA m (fun _ x ↦ x i ≤ x j) :=
  (HasMultiTrackDFA.le.comap ![i, j]).congr fun _ _ _ ↦ by simp

/-- Linear equation `a * x i + b = c * x j + d` on tracks `i, j` is multi-track DFA
recognizable. -/
theorem hasMultiTrackDFA_linEq_two (m : ℕ) (i j : Fin m) (a b c d : ℕ) :
    HasMultiTrackDFA m (fun _ x ↦ a * x i + b = c * x j + d) :=
  ((HasMultiTrackDFA.linearEq a b c d).comap ![i, j]).congr fun _ _ _ ↦ by simp

/-- Linear inequality `a * x i + b ≤ c * x j + d` on tracks `i, j` is multi-track DFA
recognizable. -/
theorem hasMultiTrackDFA_linLe_two (m : ℕ) (i j : Fin m) (a b c d : ℕ) :
    HasMultiTrackDFA m (fun _ x ↦ a * x i + b ≤ c * x j + d) :=
  ((HasMultiTrackDFA.linLe a b c d).comap ![i, j]).congr fun _ _ _ ↦ by simp

/-- Lower bound `c ≤ x i` on track `i` is multi-track DFA recognizable. -/
theorem hasMultiTrackDFA_ge_const (m : ℕ) (i : Fin m) (c : ℕ) :
    HasMultiTrackDFA m (fun _ x ↦ c ≤ x i) :=
  (hasMultiTrackDFA_linLe_two m i i 0 c 1 0).congr fun _ _ _ ↦ by simp

/-- Predicate `genQ (ofFoldBits fBits) (x i) = 1` on track `i` is multi-track DFA
recognizable. -/
theorem hasMultiTrackDFA_genQ_at (m : ℕ) (i : Fin m) :
    HasMultiTrackDFA m (fun fBits x ↦ genQ (ofFoldBits fBits) (x i) = 1) :=
  (hasMultiTrackDFA_genQ_eq_one.comap ![i]).congr fun _ _ _ ↦ by simp

/-- Predicate `genEps (ofFoldBits fBits) (x i) = 1` on track `i` is multi-track DFA
recognizable. -/
theorem hasMultiTrackDFA_genEps_at (m : ℕ) (i : Fin m) :
    HasMultiTrackDFA m (fun fBits x ↦ genEps (ofFoldBits fBits) (x i) = 1) :=
  (hasMultiTrackDFA_genEps_eq_one.comap ![i]).congr fun _ _ _ ↦ by simp

/-- Predicate `genEps (ofFoldBits fBits) (x i) = e.1` for `e : Fin 2` is multi-track DFA
recognizable. -/
theorem hasMultiTrackDFA_genEps_val (m : ℕ) (i : Fin m) (e : Fin 2) :
    HasMultiTrackDFA m (fun fBits x ↦ genEps (ofFoldBits fBits) (x i) = e.1) := by
  fin_cases e
  · refine (hasMultiTrackDFA_genEps_at m i).not.congr fun fBits x _ ↦ ?_
    have := genEps_le_one (ofFoldBits fBits) (x i)
    dsimp only
    omega
  · exact hasMultiTrackDFA_genEps_at m i

/-- Predicate `2 * x i < 2 ^ fBits.length ∧ genEps (ofFoldBits fBits) (2 * x i) = u.1` is
multi-track DFA recognizable. -/
theorem hasMultiTrackDFA_genEps_two_mul (m : ℕ) (i : Fin m) (u : Fin 2) :
    HasMultiTrackDFA m (fun fBits x ↦
      2 * x i < 2 ^ fBits.length ∧ genEps (ofFoldBits fBits) (2 * x i) = u.1) := by
  have h := ((hasMultiTrackDFA_linEq_two (m + 1) 0 i.succ 1 0 2 0).and
    (hasMultiTrackDFA_genEps_val (m + 1) 0 u)).exists_lt
  refine h.congr fun fBits x _ ↦ ?_
  simp only [Fin.cons_zero, Fin.cons_succ, one_mul, add_zero]
  constructor
  · rintro ⟨s, hs_lt, hs_eq, he⟩
    rw [← hs_eq]
    exact ⟨hs_lt, he⟩
  · rintro ⟨hlt, he⟩
    exact ⟨2 * x i, hlt, rfl, he⟩

/-- Predicate `2 * x i + 1 < 2 ^ fBits.length ∧ genEps (ofFoldBits fBits) (2 * x i + 1) = v.1`
is multi-track DFA recognizable. -/
theorem hasMultiTrackDFA_genEps_two_mul_add_one (m : ℕ) (i : Fin m) (v : Fin 2) :
    HasMultiTrackDFA m (fun fBits x ↦
      2 * x i + 1 < 2 ^ fBits.length ∧ genEps (ofFoldBits fBits) (2 * x i + 1) = v.1) := by
  have h := ((hasMultiTrackDFA_linEq_two (m + 1) 0 i.succ 1 0 2 1).and
    (hasMultiTrackDFA_genEps_val (m + 1) 0 v)).exists_lt
  refine h.congr fun fBits x _ ↦ ?_
  simp only [Fin.cons_zero, Fin.cons_succ, one_mul, add_zero]
  constructor
  · rintro ⟨s, hs_lt, hs_eq, he⟩
    rw [← hs_eq]
    exact ⟨hs_lt, he⟩
  · rintro ⟨hlt, he⟩
    exact ⟨2 * x i + 1, hlt, rfl, he⟩

/-- Parity check `x i % 2 = r` (`r ≤ 1`) is multi-track DFA recognizable. -/
theorem hasMultiTrackDFA_mod2_eq (m : ℕ) (i : Fin m) (r : ℕ) (hr : r ≤ 1) :
    HasMultiTrackDFA m (fun _ x ↦ x i % 2 = r) := by
  have h0 := (hasMultiTrackDFA_linEq_two (m + 1) 0 i.succ 2 r 1 0).exists_lt
  refine h0.congr fun fBits x hx ↦ ?_
  have hxi := hx i
  simp only [Fin.cons_zero, Fin.cons_succ, one_mul, add_zero]
  constructor
  · rintro ⟨t, _, ht⟩; omega
  · intro hm; exact ⟨x i / 2, by omega, by omega⟩

/-- Modulo-`3` partition starting at `1`: `n = 0` or `n = 3*q + 1/2/3`. -/
theorem nat_cases_mod3_ge1 (n : ℕ) :
    n = 0 ∨ ∃ q, n = 3 * q + 1 ∨ n = 3 * q + 2 ∨ n = 3 * q + 3 := by
  rcases (by omega : n = 0 ∨ 1 ≤ n) with rfl | hn1
  · exact Or.inl rfl
  · refine Or.inr ⟨(n - 1) / 3, ?_⟩
    have hdiv := Nat.div_add_mod (n - 1) 3
    rcases (by omega : (n - 1) % 3 = 0 ∨ (n - 1) % 3 = 1 ∨ (n - 1) % 3 = 2) with h | h | h
    · left; omega
    · right; left; omega
    · right; right; omega

/-- Modulo-`3` partition starting at `2`: `n = 0`, `n = 1`, or `n = 3*q + 2/3/4`. -/
theorem nat_cases_mod3_ge2 (n : ℕ) :
    n = 0 ∨ n = 1 ∨ ∃ q, n = 3 * q + 2 ∨ n = 3 * q + 3 ∨ n = 3 * q + 4 := by
  rcases (by omega : n = 0 ∨ n = 1 ∨ 2 ≤ n) with rfl | rfl | hn2
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · refine Or.inr (Or.inr ⟨(n - 2) / 3, ?_⟩)
    have hdiv := Nat.div_add_mod (n - 2) 3
    rcases (by omega : (n - 2) % 3 = 0 ∨ (n - 2) % 3 = 1 ∨ (n - 2) % 3 = 2) with h | h | h
    · left; omega
    · right; left; omega
    · right; right; omega

private lemma nat_cases_mod3_ge3 (n : ℕ) :
    n = 0 ∨ n = 1 ∨ n = 2 ∨ ∃ q, n = 3 * q + 3 ∨ n = 3 * q + 4 ∨ n = 3 * q + 5 := by
  rcases (by omega : n = 0 ∨ n = 1 ∨ n = 2 ∨ 3 ≤ n) with rfl | rfl | rfl | hn3
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr (Or.inl rfl))
  · refine Or.inr (Or.inr (Or.inr ⟨(n - 3) / 3, ?_⟩))
    have hdiv := Nat.div_add_mod (n - 3) 3
    rcases (by omega : (n - 3) % 3 = 0 ∨ (n - 3) % 3 = 1 ∨ (n - 3) % 3 = 2) with h | h | h
    · left; omega
    · right; left; omega
    · right; right; omega

/-! ### 2. Universal DFAOs for `infPaperfolding`, `genQ`, `genD`, and `genDPrime` -/

/-- **Universal multi-track DFAO for `infPaperfolding`**: a single finite `TauCeti.DFAO`
computes `infPaperfolding (ofFoldBits fBits) n` simultaneously over all finite unfolding words
`fBits` and `n < 2 ^ fBits.length` (including `n = 0`). -/
theorem universal_dfao_infPaperfolding :
    ∃ (N : ℕ) (M : TauCeti.DFAO (Bool × Fin 2) (Fin N) ℤ),
      ∀ (fBits : List Bool) (n : ℕ), n < 2 ^ fBits.length →
        M.output (M.eval (fBits.zip (Computability.paddedDigits 2 n fBits.length))) =
          infPaperfolding (ofFoldBits fBits) n := by
  let val : Fin 2 → ℤ := ![1, -1]
  refine hasMultiTrackDFA_to_dfao (fun fBits n ↦ infPaperfolding (ofFoldBits fBits) n) val
    (fun fBits n _ ↦ ?_) (fun j ↦ ?_)
  · rcases infPaperfolding_mem_pm_one (ofFoldBits_mem fBits) n with h | h
    · exact ⟨0, by simp [val, h]⟩
    · exact ⟨1, by simp [val, h]⟩
  · fin_cases j
    · refine hasMultiTrackDFA_genQ_eq_one.not.congr fun fBits x _ ↦ ?_
      rcases eq_or_ne (x 0) 0 with h0 | hn0
      · simp [val, h0]
      · rcases infPaperfolding_mem_pm_one (ofFoldBits_mem fBits) (x 0) with hp | hp <;>
          simp [val, genQ_def, hn0, hp]
    · refine hasMultiTrackDFA_genQ_eq_one.congr fun fBits x _ ↦ ?_
      rcases eq_or_ne (x 0) 0 with h0 | hn0
      · simp [val, h0]
      · rcases infPaperfolding_mem_pm_one (ofFoldBits_mem fBits) (x 0) with hp | hp <;>
          simp [val, genQ_def, hn0, hp]

/-- **Universal multi-track DFAO for `genQ`**: a single finite `TauCeti.DFAO` computes
`genQ (ofFoldBits fBits) n` simultaneously over all finite unfolding words `fBits` and all
`n < 2 ^ fBits.length`. -/
theorem universal_dfao_genQ :
    ∃ (N : ℕ) (M : TauCeti.DFAO (Bool × Fin 2) (Fin N) ℕ),
      ∀ (fBits : List Bool) (n : ℕ), n < 2 ^ fBits.length →
        M.output (M.eval (fBits.zip (Computability.paddedDigits 2 n fBits.length))) =
          genQ (ofFoldBits fBits) n := by
  let val : Fin 2 → ℕ := ![0, 1]
  refine hasMultiTrackDFA_to_dfao (fun fBits n ↦ genQ (ofFoldBits fBits) n) val
    (fun fBits n _ ↦ ?_) (fun j ↦ ?_)
  · rcases genQ_eq_zero_or_one (ofFoldBits fBits) n with h | h
    · exact ⟨0, by simp [val, h]⟩
    · exact ⟨1, by simp [val, h]⟩
  · fin_cases j
    · refine hasMultiTrackDFA_genQ_eq_one.not.congr fun fBits x _ ↦ ?_
      rcases genQ_eq_zero_or_one (ofFoldBits fBits) (x 0) with h | h <;> simp [val, h]
    · exact hasMultiTrackDFA_genQ_eq_one

private lemma genD_mem_pm_one_zero (f : ℕ → ℤ) (n : ℕ) :
    genD f n = 0 ∨ genD f n = 1 ∨ genD f n = -1 := by
  have h := genDPrime_eq_zero_or_one f n
  rw [genDPrime_def] at h
  omega

/-- **Universal multi-track DFAO for `genD`**: a single finite `TauCeti.DFAO` computes
`genD (ofFoldBits fBits) n` simultaneously over all `fBits` and `n < 2 ^ fBits.length`. -/
theorem universal_dfao_genD :
    ∃ (N : ℕ) (M : TauCeti.DFAO (Bool × Fin 2) (Fin N) ℤ),
      ∀ (fBits : List Bool) (n : ℕ), n < 2 ^ fBits.length →
        M.output (M.eval (fBits.zip (Computability.paddedDigits 2 n fBits.length))) =
          genD (ofFoldBits fBits) n := by
  have h_one : HasMultiTrackDFA 1 (fun fBits x ↦ genD (ofFoldBits fBits) (x 0) = 1) := by
    have hstep : HasMultiTrackDFA 1 (fun fBits x ↦
        ∃ m < 2 ^ fBits.length, m + 1 = x 0 ∧ 1 ≤ m ∧
          genQ (ofFoldBits fBits) (x 0) = 1 ∧ genQ (ofFoldBits fBits) m ≠ 1) :=
      ((((hasMultiTrackDFA_linEq_two 2 0 1 1 1 1 0).and
          (hasMultiTrackDFA_ge_const 2 0 1)).and
        ((hasMultiTrackDFA_genQ_at 2 1).and (hasMultiTrackDFA_genQ_at 2 0).not)).exists_lt).congr
        fun _ _ _ ↦ by simp [and_assoc]
    refine ((hasMultiTrackDFA_eq_const 1 0 1).or hstep).congr fun fBits x hx ↦ ?_
    have hx0 := hx 0
    rcases lt_trichotomy (x 0) 1 with h0 | h1 | h2
    · obtain h0' : x 0 = 0 := Nat.lt_one_iff.mp h0
      rw [h0', genD_zero]
      constructor
      · rintro (hc | ⟨m, _, hm, _⟩) <;> omega
      · intro h; omega
    · simp [h1]
    · have hex : (∃ m < 2 ^ fBits.length, m + 1 = x 0 ∧ 1 ≤ m ∧
          genQ (ofFoldBits fBits) (x 0) = 1 ∧ genQ (ofFoldBits fBits) m ≠ 1) ↔
          genQ (ofFoldBits fBits) (x 0) = 1 ∧ genQ (ofFoldBits fBits) (x 0 - 1) ≠ 1 := by
        constructor
        · rintro ⟨m, _, hm, _, hq⟩
          have hm_eq : m = x 0 - 1 := by omega
          rw [← hm_eq]; exact hq
        · rintro ⟨hq1, hq2⟩
          exact ⟨x 0 - 1, by omega, by omega, by omega, hq1, hq2⟩
      rw [hex, genD_eq_sub _ h2]
      rcases genQ_eq_zero_or_one (ofFoldBits fBits) (x 0) with hq1 | hq1 <;>
        rcases genQ_eq_zero_or_one (ofFoldBits fBits) (x 0 - 1) with hq2 | hq2 <;>
        simp [hq1, hq2] <;> omega
  have h_neg : HasMultiTrackDFA 1 (fun fBits x ↦ genD (ofFoldBits fBits) (x 0) = -1) := by
    have hstep : HasMultiTrackDFA 1 (fun fBits x ↦
        ∃ m < 2 ^ fBits.length, m + 1 = x 0 ∧ 1 ≤ m ∧
          genQ (ofFoldBits fBits) (x 0) ≠ 1 ∧ genQ (ofFoldBits fBits) m = 1) :=
      ((((hasMultiTrackDFA_linEq_two 2 0 1 1 1 1 0).and
          (hasMultiTrackDFA_ge_const 2 0 1)).and
        ((hasMultiTrackDFA_genQ_at 2 1).not.and (hasMultiTrackDFA_genQ_at 2 0))).exists_lt).congr
        fun _ _ _ ↦ by simp [and_assoc]
    refine hstep.congr fun fBits x hx ↦ ?_
    have hx0 := hx 0
    rcases lt_trichotomy (x 0) 1 with h0 | h1 | h2
    · obtain h0' : x 0 = 0 := Nat.lt_one_iff.mp h0
      rw [h0', genD_zero]
      constructor
      · rintro ⟨m, _, hm, _⟩; omega
      · intro h; omega
    · rw [h1, genD_one]
      constructor
      · rintro ⟨m, _, hm, hm1, _⟩; omega
      · intro h; omega
    · have hex : (∃ m < 2 ^ fBits.length, m + 1 = x 0 ∧ 1 ≤ m ∧
          genQ (ofFoldBits fBits) (x 0) ≠ 1 ∧ genQ (ofFoldBits fBits) m = 1) ↔
          genQ (ofFoldBits fBits) (x 0) ≠ 1 ∧ genQ (ofFoldBits fBits) (x 0 - 1) = 1 := by
        constructor
        · rintro ⟨m, _, hm, _, hq⟩
          have hm_eq : m = x 0 - 1 := by omega
          rw [← hm_eq]; exact hq
        · rintro ⟨hq1, hq2⟩
          exact ⟨x 0 - 1, by omega, by omega, by omega, hq1, hq2⟩
      rw [hex, genD_eq_sub _ h2]
      rcases genQ_eq_zero_or_one (ofFoldBits fBits) (x 0) with hq1 | hq1 <;>
        rcases genQ_eq_zero_or_one (ofFoldBits fBits) (x 0 - 1) with hq2 | hq2 <;>
        simp [hq1, hq2]
  let val : Fin 3 → ℤ := ![0, 1, -1]
  refine hasMultiTrackDFA_to_dfao (fun fBits n ↦ genD (ofFoldBits fBits) n) val
    (fun fBits n _ ↦ ?_) (fun j ↦ ?_)
  · rcases genD_mem_pm_one_zero (ofFoldBits fBits) n with h | h | h
    · exact ⟨0, by simp [val, h]⟩
    · exact ⟨1, by simp [val, h]⟩
    · exact ⟨2, by simp [val, h]⟩
  · fin_cases j
    · refine (h_one.or h_neg).not.congr fun fBits x _ ↦ ?_
      rcases genD_mem_pm_one_zero (ofFoldBits fBits) (x 0) with h | h | h <;> simp [val, h]
    · exact h_one
    · exact h_neg

/-- **Universal multi-track DFAO for `genDPrime`**: a single finite `TauCeti.DFAO` computes
`genDPrime (ofFoldBits fBits) n` simultaneously over all `fBits` and `n < 2 ^ fBits.length`. -/
theorem universal_dfao_genDPrime :
    ∃ (N : ℕ) (M : TauCeti.DFAO (Bool × Fin 2) (Fin N) ℕ),
      ∀ (fBits : List Bool) (n : ℕ), n < 2 ^ fBits.length →
        M.output (M.eval (fBits.zip (Computability.paddedDigits 2 n fBits.length))) =
          genDPrime (ofFoldBits fBits) n := by
  have h_one : HasMultiTrackDFA 1 (fun fBits x ↦ genDPrime (ofFoldBits fBits) (x 0) = 1) := by
    have hstep : HasMultiTrackDFA 1 (fun fBits x ↦
        ∃ m < 2 ^ fBits.length, m + 1 = x 0 ∧ 1 ≤ m ∧
          ¬ (genQ (ofFoldBits fBits) (x 0) = 1 ↔ genQ (ofFoldBits fBits) m = 1)) :=
      ((((hasMultiTrackDFA_linEq_two 2 0 1 1 1 1 0).and
          (hasMultiTrackDFA_ge_const 2 0 1)).and
        ((hasMultiTrackDFA_genQ_at 2 1).iff (hasMultiTrackDFA_genQ_at 2 0)).not).exists_lt).congr
        fun _ _ _ ↦ by simp [and_assoc]
    refine ((hasMultiTrackDFA_eq_const 1 0 1).or hstep).congr fun fBits x hx ↦ ?_
    have hx0 := hx 0
    rcases lt_trichotomy (x 0) 1 with h0 | h1 | h2
    · obtain h0' : x 0 = 0 := Nat.lt_one_iff.mp h0
      rw [h0', genDPrime_zero]
      constructor
      · rintro (hc | ⟨m, _, hm, _⟩) <;> omega
      · intro h; omega
    · simp [h1]
    · have hex : (∃ m < 2 ^ fBits.length, m + 1 = x 0 ∧ 1 ≤ m ∧
          ¬ (genQ (ofFoldBits fBits) (x 0) = 1 ↔ genQ (ofFoldBits fBits) m = 1)) ↔
          ¬ (genQ (ofFoldBits fBits) (x 0) = 1 ↔ genQ (ofFoldBits fBits) (x 0 - 1) = 1) := by
        constructor
        · rintro ⟨m, _, hm, _, hq⟩
          have hm_eq : m = x 0 - 1 := by omega
          rw [← hm_eq]; exact hq
        · intro hq
          exact ⟨x 0 - 1, by omega, by omega, by omega, hq⟩
      rw [hex, genDPrime_def, genD_eq_sub _ h2]
      rcases genQ_eq_zero_or_one (ofFoldBits fBits) (x 0) with hq1 | hq1 <;>
        rcases genQ_eq_zero_or_one (ofFoldBits fBits) (x 0 - 1) with hq2 | hq2 <;>
        simp [hq1, hq2] <;> omega
  let val : Fin 2 → ℕ := ![0, 1]
  refine hasMultiTrackDFA_to_dfao (fun fBits n ↦ genDPrime (ofFoldBits fBits) n) val
    (fun fBits n _ ↦ ?_) (fun j ↦ ?_)
  · rcases genDPrime_eq_zero_or_one (ofFoldBits fBits) n with h | h
    · exact ⟨0, by simp [val, h]⟩
    · exact ⟨1, by simp [val, h]⟩
  · fin_cases j
    · refine h_one.not.congr fun fBits x _ ↦ ?_
      rcases genDPrime_eq_zero_or_one (ofFoldBits fBits) (x 0) with h | h <;> simp [val, h]
    · exact h_one

/-! ### 3. Universal Automata for `genEPrime`, `genSPrime`, and `genBSeq` -/

private lemma hasMultiTrackDFA_mod3_const (a b : ℕ) :
    HasMultiTrackDFA 2 (fun fBits x ↦
      ∃ q < 2 ^ fBits.length, 3 * q + a = x 0 ∧ 4 * q + b = x 1) :=
  (((hasMultiTrackDFA_linEq_two 3 0 1 3 a 1 0).and
    (hasMultiTrackDFA_linEq_two 3 0 2 4 b 1 0)).exists_lt).congr fun _ _ _ ↦ by
      have h1 : (1 : Fin 3) = Fin.succ 0 := rfl
      have h2 : (2 : Fin 3) = Fin.succ 1 := rfl
      simp only [Fin.cons_zero, h1, h2, Fin.cons_succ, one_mul, add_zero]

private lemma hasMultiTrackDFA_mod3_eps (a b : ℕ) :
    HasMultiTrackDFA 2 (fun fBits x ↦
      ∃ e : Fin 2, ∃ q < 2 ^ fBits.length,
        3 * q + a = x 0 ∧ genEps (ofFoldBits fBits) q = e.1 ∧ 4 * q + (b - e.1) = x 1) :=
  hasMultiTrackDFA_exists_fin fun e ↦
    ((((hasMultiTrackDFA_linEq_two 3 0 1 3 a 1 0).and
        (hasMultiTrackDFA_genEps_val 3 0 e)).and
      (hasMultiTrackDFA_linEq_two 3 0 2 4 (b - e.1) 1 0)).exists_lt).congr fun _ _ _ ↦ by
        have h1 : (1 : Fin 3) = Fin.succ 0 := rfl
        have h2 : (2 : Fin 3) = Fin.succ 1 := rfl
        simp only [Fin.cons_zero, h1, h2, Fin.cons_succ, one_mul, add_zero, and_assoc]

/-- Graph relation `x 1 = genEPrime (ofFoldBits fBits) (x 0)` is multi-track DFA
recognizable. -/
theorem hasMultiTrackDFA_genEPrime :
    HasMultiTrackDFA 2 (fun fBits x ↦ x 1 = genEPrime (ofFoldBits fBits) (x 0)) := by
  have h01 := hasMultiTrackDFA_foldBit_eq_foldBit 2 0 1
  have h_zero := (hasMultiTrackDFA_eq_const 2 0 0).and (hasMultiTrackDFA_eq_const 2 1 0)
  have h_one := (hasMultiTrackDFA_eq_const 2 0 1).and (hasMultiTrackDFA_eq_const 2 1 1)
  have h_eq := h_zero.or (h_one.or
    ((hasMultiTrackDFA_mod3_const 2 2).or
      ((hasMultiTrackDFA_mod3_eps 3 4).or (hasMultiTrackDFA_mod3_eps 4 5))))
  have h_ne := h_zero.or
    ((hasMultiTrackDFA_mod3_const 1 2).or
      ((hasMultiTrackDFA_mod3_eps 2 4).or (hasMultiTrackDFA_mod3_eps 3 5)))
  refine ((h01.and h_eq).or (h01.not.and h_ne)).congr fun fBits x hx ↦ ?_
  have hx0 := hx 0
  have hf := ofFoldBits_mem fBits
  by_cases hfeq : ofFoldBits fBits 0 = ofFoldBits fBits 1
  · simp only [hfeq, true_and, not_true_eq_false, false_and, or_false]
    rcases nat_cases_mod3_ge2 (x 0) with h0 | h1 | ⟨q, hq | hq | hq⟩
    · rw [h0, genEPrime_zero]
      constructor
      · rintro (⟨_, hy⟩ | ⟨hx1, _⟩ | ⟨q', _, hq', _⟩ |
            ⟨e, q', _, hq', _⟩ | ⟨e, q', _, hq', _⟩) <;> omega
      · intro hy; exact Or.inl ⟨rfl, hy⟩
    · rw [h1, genEPrime_one_of_eq hf hfeq]
      constructor
      · rintro (⟨hx0', _⟩ | ⟨_, hy⟩ | ⟨q', _, hq', _⟩ |
            ⟨e, q', _, hq', _⟩ | ⟨e, q', _, hq', _⟩) <;> omega
      · intro hy; exact Or.inr (Or.inl ⟨rfl, hy⟩)
    · rw [hq, genEPrime_three_mul_add_two_of_eq hf hfeq]
      constructor
      · rintro (⟨hx0', _⟩ | ⟨hx0', _⟩ | ⟨q', _, hq', hy'⟩ |
            ⟨e, q', _, hq', _⟩ | ⟨e, q', _, hq', _⟩) <;> omega
      · intro hy; exact Or.inr (Or.inr (Or.inl ⟨q, by omega, rfl, hy.symm⟩))
    · rw [hq, genEPrime_three_mul_add_three_of_eq hf hfeq]
      have he := genEps_le_one (ofFoldBits fBits) q
      constructor
      · rintro (⟨hx0', _⟩ | ⟨hx0', _⟩ | ⟨q', _, hq', _⟩ |
            ⟨e, q', _, hq', he', hy'⟩ | ⟨e, q', _, hq', _⟩)
        · omega
        · omega
        · omega
        · have hqq : q' = q := by omega
          rw [hqq] at he'; omega
        · omega
      · intro hy
        refine Or.inr (Or.inr (Or.inr (Or.inl
          ⟨⟨genEps (ofFoldBits fBits) q, by omega⟩, q, by omega, rfl, rfl, ?_⟩)))
        dsimp only; omega
    · rw [hq, genEPrime_three_mul_add_four_of_eq hf hfeq]
      have he := genEps_le_one (ofFoldBits fBits) q
      constructor
      · rintro (⟨hx0', _⟩ | ⟨hx0', _⟩ | ⟨q', _, hq', _⟩ |
            ⟨e, q', _, hq', _⟩ | ⟨e, q', _, hq', he', hy'⟩)
        · omega
        · omega
        · omega
        · omega
        · have hqq : q' = q := by omega
          rw [hqq] at he'; omega
      · intro hy
        refine Or.inr (Or.inr (Or.inr (Or.inr
          ⟨⟨genEps (ofFoldBits fBits) q, by omega⟩, q, by omega, rfl, rfl, ?_⟩)))
        dsimp only; omega
  · simp only [hfeq, false_and, not_false_eq_true, true_and, false_or]
    rcases nat_cases_mod3_ge1 (x 0) with h0 | ⟨q, hq | hq | hq⟩
    · rw [h0, genEPrime_zero]
      constructor
      · rintro (⟨_, hy⟩ | ⟨q', _, hq', _⟩ |
            ⟨e, q', _, hq', _⟩ | ⟨e, q', _, hq', _⟩) <;> omega
      · intro hy; exact Or.inl ⟨rfl, hy⟩
    · rw [hq, genEPrime_three_mul_add_one_of_ne hf hfeq]
      constructor
      · rintro (⟨hx0', _⟩ | ⟨q', _, hq', hy'⟩ |
            ⟨e, q', _, hq', _⟩ | ⟨e, q', _, hq', _⟩) <;> omega
      · intro hy; exact Or.inr (Or.inl ⟨q, by omega, rfl, hy.symm⟩)
    · rw [hq, genEPrime_three_mul_add_two_of_ne hf hfeq]
      have he := genEps_le_one (ofFoldBits fBits) q
      constructor
      · rintro (⟨hx0', _⟩ | ⟨q', _, hq', _⟩ |
            ⟨e, q', _, hq', he', hy'⟩ | ⟨e, q', _, hq', _⟩)
        · omega
        · omega
        · have hqq : q' = q := by omega
          rw [hqq] at he'; omega
        · omega
      · intro hy
        refine Or.inr (Or.inr (Or.inl
          ⟨⟨genEps (ofFoldBits fBits) q, by omega⟩, q, by omega, rfl, rfl, ?_⟩))
        dsimp only; omega
    · rw [hq, genEPrime_three_mul_add_three_of_ne hf hfeq]
      have he := genEps_le_one (ofFoldBits fBits) q
      constructor
      · rintro (⟨hx0', _⟩ | ⟨q', _, hq', _⟩ |
            ⟨e, q', _, hq', _⟩ | ⟨e, q', _, hq', he', hy'⟩)
        · omega
        · omega
        · omega
        · have hqq : q' = q := by omega
          rw [hqq] at he'; omega
      · intro hy
        refine Or.inr (Or.inr (Or.inr
          ⟨⟨genEps (ofFoldBits fBits) q, by omega⟩, q, by omega, rfl, rfl, ?_⟩))
        dsimp only; omega

/-- **Universal multi-track synchronized DFA for `genEPrime`**: a single finite `DFA` recognizes
`y = genEPrime (ofFoldBits fBits) n` simultaneously over all `fBits` and `n, y < 2 ^ fBits.length`.
-/
theorem universal_dfa_genEPrime :
    ∃ (N : ℕ) (M : DFA (Bool × Fin 2 × Fin 2) (Fin N)),
      ∀ (fBits : List Bool) (n y : ℕ), n < 2 ^ fBits.length → y < 2 ^ fBits.length →
        (fBits.zip (Computability.pairedDigits 2 n y fBits.length) ∈ M.accepts ↔
          y = genEPrime (ofFoldBits fBits) n) :=
  hasMultiTrackDFA_to_paired_dfa (fun fBits n ↦ genEPrime (ofFoldBits fBits) n)
    hasMultiTrackDFA_genEPrime

/-- **Universal multi-track synchronized DFA for `genSPrime`**: a single finite `DFA` recognizes
`y = genSPrime (ofFoldBits fBits) n` simultaneously over all `fBits` and `n, y < 2 ^ fBits.length`.
-/
theorem universal_dfa_genSPrime :
    ∃ (N : ℕ) (M : DFA (Bool × Fin 2 × Fin 2) (Fin N)),
      ∀ (fBits : List Bool) (n y : ℕ), n < 2 ^ fBits.length → y < 2 ^ fBits.length →
        (fBits.zip (Computability.pairedDigits 2 n y fBits.length) ∈ M.accepts ↔
          y = genSPrime (ofFoldBits fBits) n) := by
  have hzero := (hasMultiTrackDFA_eq_const 2 0 0).and (hasMultiTrackDFA_eq_const 2 1 0)
  have hstep1 : HasMultiTrackDFA 3 (fun fBits y ↦
      ∃ z < 2 ^ fBits.length, z + 1 = y 2 ∧ z = genEPrime (ofFoldBits fBits) (y 0)) :=
    (((hasMultiTrackDFA_linEq_two 4 0 3 1 1 1 0).and
      (hasMultiTrackDFA_genEPrime.comap ![1, 0])).exists_lt).congr fun _ _ _ ↦ by
        simp only [Fin.cons_zero, show (3 : Fin 4) = Fin.succ 2 from rfl, Fin.cons_succ,
          one_mul, add_zero, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
          Function.comp_apply]
        rfl
  have hstep : HasMultiTrackDFA 2 (fun fBits x ↦
      ∃ m < 2 ^ fBits.length, m + 1 = x 0 ∧ ∃ z < 2 ^ fBits.length,
        z + 1 = x 1 ∧ z = genEPrime (ofFoldBits fBits) m) :=
    (((hasMultiTrackDFA_linEq_two 3 0 1 1 1 1 0).and hstep1).exists_lt).congr fun _ _ _ ↦ by
      simp only [Fin.cons_zero, show (2 : Fin 3) = Fin.succ 1 from rfl, Fin.cons_succ,
        one_mul, add_zero]
      rfl
  have hSPrime : HasMultiTrackDFA 2 (fun fBits x ↦ x 1 = genSPrime (ofFoldBits fBits) (x 0)) := by
    refine (hzero.or hstep).congr fun fBits x hx ↦ ?_
    have hx0 := hx 0
    have hx1 := hx 1
    rcases eq_or_ne (x 0) 0 with h0 | hn0
    · rw [h0, genSPrime_zero]
      constructor
      · rintro (⟨_, hy⟩ | ⟨m, _, hm, _⟩) <;> omega
      · intro hy; exact Or.inl ⟨rfl, hy⟩
    · obtain ⟨m, hm⟩ : ∃ m, m + 1 = x 0 := ⟨x 0 - 1, by omega⟩
      rw [← hm, genSPrime_succ]
      constructor
      · rintro (⟨hx0', _⟩ | ⟨m', _, hm', z, _, hz, hze⟩)
        · omega
        · have hm_eq : m' = m := by omega
          rw [hm_eq] at hze
          omega
      · intro hy
        exact Or.inr ⟨m, by omega, rfl, genEPrime (ofFoldBits fBits) m, by omega, by omega, rfl⟩
  exact hasMultiTrackDFA_to_paired_dfa (fun fBits n ↦ genSPrime (ofFoldBits fBits) n) hSPrime

private lemma hasMultiTrackDFA_mod3_eps_1 (a : ℕ) (e : Fin 2) :
    HasMultiTrackDFA 1 (fun fBits x ↦
      ∃ q < 2 ^ fBits.length, 3 * q + a = x 0 ∧ genEps (ofFoldBits fBits) q = e.1) :=
  (((hasMultiTrackDFA_linEq_two 2 0 1 3 a 1 0).and
    (hasMultiTrackDFA_genEps_val 2 0 e)).exists_lt).congr
    fun _ _ _ ↦ by simp

private lemma hasMultiTrackDFA_mod3_1 (a : ℕ) :
    HasMultiTrackDFA 1 (fun fBits x ↦ ∃ q < 2 ^ fBits.length, 3 * q + a = x 0) :=
  ((hasMultiTrackDFA_linEq_two 2 0 1 3 a 1 0).exists_lt).congr
    fun _ _ _ ↦ by simp

/-- **Universal multi-track DFAO for `genBSeq`**: a single finite `TauCeti.DFAO` computes
`genBSeq (ofFoldBits fBits) n` simultaneously over all `fBits` and `n < 2 ^ fBits.length`. -/
theorem universal_dfao_genBSeq :
    ∃ (N : ℕ) (M : TauCeti.DFAO (Bool × Fin 2) (Fin N) ℕ),
      ∀ (fBits : List Bool) (n : ℕ), n < 2 ^ fBits.length →
        M.output (M.eval (fBits.zip (Computability.paddedDigits 2 n fBits.length))) =
          genBSeq (ofFoldBits fBits) n := by
  have h01 := hasMultiTrackDFA_foldBit_eq_foldBit 1 0 1
  have h_eq_branch := (hasMultiTrackDFA_eq_const 1 0 1).or
    ((hasMultiTrackDFA_eq_const 1 0 2).or
      ((hasMultiTrackDFA_mod3_eps_1 3 1).or
        ((hasMultiTrackDFA_mod3_1 4).or (hasMultiTrackDFA_mod3_eps_1 5 0))))
  have h_ne_branch := (hasMultiTrackDFA_mod3_eps_1 2 1).or
    ((hasMultiTrackDFA_mod3_1 3).or (hasMultiTrackDFA_mod3_eps_1 4 0))
  have h_one : HasMultiTrackDFA 1 (fun fBits x ↦ genBSeq (ofFoldBits fBits) (x 0) = 1) := by
    refine ((h01.and h_eq_branch).or (h01.not.and h_ne_branch)).congr fun fBits x hx ↦ ?_
    have hx0 := hx 0
    have hf := ofFoldBits_mem fBits
    by_cases hfeq : ofFoldBits fBits 0 = ofFoldBits fBits 1
    · simp only [hfeq, true_and, not_true_eq_false, false_and, or_false]
      rcases nat_cases_mod3_ge3 (x 0) with h0 | h1 | h2 | ⟨q, hq | hq | hq⟩
      · rw [h0, genBSeq_zero]
        constructor
        · rintro (hx1 | hx2 | ⟨q', _, hq', _⟩ | ⟨q', _, hq'⟩ | ⟨q', _, hq', _⟩) <;> omega
        · intro hc; omega
      · rw [h1, genBSeq_one_of_eq hf hfeq]
        exact ⟨fun _ ↦ rfl, fun _ ↦ Or.inl rfl⟩
      · rw [h2, genBSeq_two_of_eq hf hfeq]
        exact ⟨fun _ ↦ rfl, fun _ ↦ Or.inr (Or.inl rfl)⟩
      · rw [hq, genBSeq_three_mul_add_three_of_eq hf hfeq]
        have he := genEps_le_one (ofFoldBits fBits) q
        constructor
        · rintro (hx1 | hx2 | ⟨q', _, hq', he'⟩ | ⟨q', _, hq'⟩ | ⟨q', _, hq', _⟩)
          · omega
          · omega
          · have hqq : q' = q := by omega
            rw [hqq] at he'
            dsimp only [Fin.val_one] at he'
            omega
          · omega
          · omega
        · intro hb
          refine Or.inr (Or.inr (Or.inl ⟨q, by omega, rfl, ?_⟩))
          dsimp only [Fin.val_one]; omega
      · rw [hq, genBSeq_three_mul_add_four_of_eq hf hfeq]
        exact ⟨fun _ ↦ rfl, fun _ ↦ Or.inr (Or.inr (Or.inr (Or.inl ⟨q, by omega, rfl⟩)))⟩
      · rw [hq, genBSeq_three_mul_add_five_of_eq hf hfeq]
        have he := genEps_le_one (ofFoldBits fBits) q
        constructor
        · rintro (hx1 | hx2 | ⟨q', _, hq', _⟩ | ⟨q', _, hq'⟩ | ⟨q', _, hq', he'⟩)
          · omega
          · omega
          · omega
          · omega
          · have hqq : q' = q := by omega
            rw [hqq] at he'
            dsimp only [Fin.val_zero] at he'
            omega
        · intro hb
          refine Or.inr (Or.inr (Or.inr (Or.inr ⟨q, by omega, rfl, ?_⟩)))
          dsimp only [Fin.val_zero]; omega
    · simp only [hfeq, false_and, not_false_eq_true, true_and, false_or]
      rcases nat_cases_mod3_ge2 (x 0) with h0 | h1 | ⟨q, hq | hq | hq⟩
      · rw [h0, genBSeq_zero]
        constructor
        · rintro (⟨q', _, hq', _⟩ | ⟨q', _, hq'⟩ | ⟨q', _, hq', _⟩) <;> omega
        · intro hc; omega
      · rw [h1, genBSeq_one_of_ne hf hfeq]
        constructor
        · rintro (⟨q', _, hq', _⟩ | ⟨q', _, hq'⟩ | ⟨q', _, hq', _⟩) <;> omega
        · intro hc; omega
      · rw [hq, genBSeq_three_mul_add_two_of_ne hf hfeq]
        have he := genEps_le_one (ofFoldBits fBits) q
        constructor
        · rintro (⟨q', _, hq', he'⟩ | ⟨q', _, hq'⟩ | ⟨q', _, hq', _⟩)
          · have hqq : q' = q := by omega
            rw [hqq] at he'
            dsimp only [Fin.val_one] at he'
            omega
          · omega
          · omega
        · intro hb
          refine Or.inl ⟨q, by omega, rfl, ?_⟩
          dsimp only [Fin.val_one]; omega
      · rw [hq, genBSeq_three_mul_add_three_of_ne hf hfeq]
        exact ⟨fun _ ↦ rfl, fun _ ↦ Or.inr (Or.inl ⟨q, by omega, rfl⟩)⟩
      · rw [hq, genBSeq_three_mul_add_four_of_ne hf hfeq]
        have he := genEps_le_one (ofFoldBits fBits) q
        constructor
        · rintro (⟨q', _, hq', _⟩ | ⟨q', _, hq'⟩ | ⟨q', _, hq', he'⟩)
          · omega
          · omega
          · have hqq : q' = q := by omega
            rw [hqq] at he'
            dsimp only [Fin.val_zero] at he'
            omega
        · intro hb
          refine Or.inr (Or.inr ⟨q, by omega, rfl, ?_⟩)
          dsimp only [Fin.val_zero]; omega
  let val : Fin 3 → ℕ := ![0, 1, 2]
  refine hasMultiTrackDFA_to_dfao (fun fBits n ↦ genBSeq (ofFoldBits fBits) n) val
    (fun fBits n _ ↦ ?_) (fun j ↦ ?_)
  · rcases eq_or_ne n 0 with rfl | hn0
    · exact ⟨0, by simp [val]⟩
    · rcases genBSeq_eq_one_or_two (ofFoldBits fBits) (ofFoldBits_mem fBits)
        (Nat.pos_of_ne_zero hn0) with h | h
      · exact ⟨1, by simp [val, h]⟩
      · exact ⟨2, by simp [val, h]⟩
  · fin_cases j
    · refine (hasMultiTrackDFA_eq_const 1 0 0).congr fun fBits x _ ↦ ?_
      rcases eq_or_ne (x 0) 0 with h0 | hn0
      · simp [val, h0]
      · rcases genBSeq_eq_one_or_two (ofFoldBits fBits) (ofFoldBits_mem fBits)
          (Nat.pos_of_ne_zero hn0) with hb | hb <;> simp [val, hn0, hb]
    · exact h_one
    · refine ((hasMultiTrackDFA_eq_const 1 0 0).or h_one).not.congr fun fBits x _ ↦ ?_
      rcases eq_or_ne (x 0) 0 with h0 | hn0
      · simp [val, h0]
      · rcases genBSeq_eq_one_or_two (ofFoldBits fBits) (ofFoldBits_mem fBits)
          (Nat.pos_of_ne_zero hn0) with hb | hb <;> simp [val, hn0, hb]

/-! ### 4. Universal Synchronized DFAs for `genESeq` and `genSSeq` -/

/-- Block offset within the `6`-element run-endpoint structure of `genESeq`, parameterized by
`u, v : Fin 2` and `rem : Fin 3`. -/
def offVal (u v : Fin 2) (rem : Fin 3) : ℕ :=
  if u.1 = 0 then
    if v.1 = 0 then (if rem.1 = 0 then 2 else if rem.1 = 1 then 4 else 5)
    else (if rem.1 = 0 then 2 else if rem.1 = 1 then 6 else 7)
  else
    if v.1 = 0 then (if rem.1 = 0 then 3 else if rem.1 = 1 then 5 else 7)
    else (if rem.1 = 0 then 3 else if rem.1 = 1 then 4 else 6)

/-- Definitional unfolding of `offVal`. -/
theorem offVal_def (u v : Fin 2) (rem : Fin 3) :
    offVal u v rem =
      if u.1 = 0 then
        if v.1 = 0 then (if rem.1 = 0 then 2 else if rem.1 = 1 then 4 else 5)
        else (if rem.1 = 0 then 2 else if rem.1 = 1 then 6 else 7)
      else
        if v.1 = 0 then (if rem.1 = 0 then 3 else if rem.1 = 1 then 5 else 7)
        else (if rem.1 = 0 then 3 else if rem.1 = 1 then 4 else 6) := (rfl)

private lemma hasMultiTrackDFA_genESeq_block (c0 base : Fin 2) :
    HasMultiTrackDFA 2 (fun fBits x ↦
      ∃ u v : Fin 2, ∃ rem : Fin 3, ∃ r < 2 ^ fBits.length,
        3 * r + (c0.1 + rem.1 + 1) = x 0 ∧
        2 * r < 2 ^ fBits.length ∧ genEps (ofFoldBits fBits) (2 * r) = u.1 ∧
        2 * r + 1 < 2 ^ fBits.length ∧ genEps (ofFoldBits fBits) (2 * r + 1) = v.1 ∧
        6 * r + (base.1 + offVal u v rem) = x 1) := by
  refine hasMultiTrackDFA_exists_fin fun u ↦ ?_
  refine hasMultiTrackDFA_exists_fin fun v ↦ ?_
  refine hasMultiTrackDFA_exists_fin fun rem ↦ ?_
  exact ((((hasMultiTrackDFA_linEq_two 3 0 1 3 (c0.1 + rem.1 + 1) 1 0).and
      (hasMultiTrackDFA_genEps_two_mul 3 0 u)).and
    ((hasMultiTrackDFA_genEps_two_mul_add_one 3 0 v).and
      (hasMultiTrackDFA_linEq_two 3 0 2 6 (base.1 + offVal u v rem) 1 0))).exists_lt).congr
    fun _ _ _ ↦ by
      simp only [Fin.cons_zero, show (2 : Fin 3) = Fin.succ 1 from rfl, Fin.cons_succ,
        one_mul, add_zero, and_assoc]
      rfl

/-- Graph relation `x 1 = genESeq (ofFoldBits fBits) (x 0)` is multi-track DFA
recognizable. -/
theorem hasMultiTrackDFA_genESeq :
    HasMultiTrackDFA 2 (fun fBits x ↦ x 1 = genESeq (ofFoldBits fBits) (x 0)) := by
  have h01 := hasMultiTrackDFA_foldBit_eq_foldBit 2 0 1
  have h02 := hasMultiTrackDFA_foldBit_eq_foldBit 2 0 2
  have hzero := (hasMultiTrackDFA_eq_const 2 0 0).and (hasMultiTrackDFA_eq_const 2 1 0)
  have h_case (c0 base : Fin 2) :
      HasMultiTrackDFA 2 (fun fBits x ↦
        (x 0 = 0 ∧ x 1 = 0) ∨
        (c0.1 = 1 ∧ x 0 = 1 ∧ x 1 = 1 + base.1) ∨
        (∃ u v : Fin 2, ∃ rem : Fin 3, ∃ r < 2 ^ fBits.length,
          3 * r + (c0.1 + rem.1 + 1) = x 0 ∧
          2 * r < 2 ^ fBits.length ∧ genEps (ofFoldBits fBits) (2 * r) = u.1 ∧
          2 * r + 1 < 2 ^ fBits.length ∧ genEps (ofFoldBits fBits) (2 * r + 1) = v.1 ∧
          6 * r + (base.1 + offVal u v rem) = x 1)) :=
    hzero.or (((hasMultiTrackDFA_prop 2 (c0.1 = 1)).and
      ((hasMultiTrackDFA_eq_const 2 0 1).and (hasMultiTrackDFA_eq_const 2 1 (1 + base.1)))).or
      (hasMultiTrackDFA_genESeq_block c0 base))
  have h_c1b1 := (h02.and h01).and (h_case 1 1)
  have h_c1b0 := (h02.and h01.not).and (h_case 1 0)
  have h_c0b1 := (h02.not.and h01).and (h_case 0 1)
  have h_c0b0 := (h02.not.and h01.not).and (h_case 0 0)
  refine ((h_c1b1.or h_c1b0).or (h_c0b1.or h_c0b0)).congr fun fBits x hx ↦ ?_
  have hx0 := hx 0
  have hf := ofFoldBits_mem fBits
  have hmain : ∀ (c0 base : Fin 2),
      (ofFoldBits fBits 0 = ofFoldBits fBits 2 ↔ c0 = 1) →
      (ofFoldBits fBits 0 = ofFoldBits fBits 1 ↔ base = 1) →
      (((x 0 = 0 ∧ x 1 = 0) ∨
        (c0.1 = 1 ∧ x 0 = 1 ∧ x 1 = 1 + base.1) ∨
        (∃ u v : Fin 2, ∃ rem : Fin 3, ∃ r < 2 ^ fBits.length,
          3 * r + (c0.1 + rem.1 + 1) = x 0 ∧
          2 * r < 2 ^ fBits.length ∧ genEps (ofFoldBits fBits) (2 * r) = u.1 ∧
          2 * r + 1 < 2 ^ fBits.length ∧ genEps (ofFoldBits fBits) (2 * r + 1) = v.1 ∧
          6 * r + (base.1 + offVal u v rem) = x 1)) ↔
        x 1 = genESeq (ofFoldBits fBits) (x 0)) := by
    intro c0 base hc0_iff hb_iff
    rcases eq_or_ne (x 0) 0 with h0 | hn0
    · rw [h0, genESeq_zero]
      constructor
      · rintro (⟨_, hy⟩ | ⟨_, hx1, _⟩ | ⟨u, v, rem, r, _, hr, _⟩) <;> omega
      · intro hy; exact Or.inl ⟨rfl, hy⟩
    · have hpos : 1 ≤ x 0 := Nat.pos_of_ne_zero hn0
      rw [genESeq_eq_block hf hpos]
      by_cases hspec : c0.1 = 1 ∧ x 0 = 1
      · have hspec' : ofFoldBits fBits 0 = ofFoldBits fBits 2 ∧ x 0 = 1 :=
          ⟨hc0_iff.mpr (by ext; exact hspec.1), hspec.2⟩
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd hspec' h)]
        have hbase_eq :
            (if ofFoldBits fBits 0 = ofFoldBits fBits 1 then 2 else 1) = 1 + base.1 := by
          by_cases h1 : ofFoldBits fBits 0 = ofFoldBits fBits 1
          · have hb1 : base = 1 := hb_iff.mp h1; simp [h1, hb1]
          · have hb0 : base = 0 := by
              fin_cases base
              · rfl
              · exact absurd (hb_iff.mpr rfl) h1
            simp [h1, hb0]
        rw [hbase_eq]
        constructor
        · rintro (⟨hx0', _⟩ | ⟨_, _, hy⟩ | ⟨u, v, rem, r, _, hr, _⟩)
          · omega
          · exact hy
          · omega
        · intro hy; exact Or.inr (Or.inl ⟨hspec.1, hspec.2, hy⟩)
      · have hspec' : ¬ (ofFoldBits fBits 0 = ofFoldBits fBits 2 ∧ x 0 = 1) := by
          rintro ⟨h02', hx1⟩
          exact hspec ⟨congrArg Fin.val (hc0_iff.mp h02'), hx1⟩
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hspec')]
        dsimp only
        have hc0_val : (if ofFoldBits fBits 0 = ofFoldBits fBits 2 then 1 else 0) = c0.1 := by
          by_cases h02' : ofFoldBits fBits 0 = ofFoldBits fBits 2
          · have hc1 : c0 = 1 := hc0_iff.mp h02'; simp [h02', hc1]
          · have hc0' : c0 = 0 := by
              fin_cases c0
              · rfl
              · exact absurd (hc0_iff.mpr rfl) h02'
            simp [h02', hc0']
        have hbase_val :
            (if ofFoldBits fBits 0 = ofFoldBits fBits 1 then 1 else 0) = base.1 := by
          by_cases h01' : ofFoldBits fBits 0 = ofFoldBits fBits 1
          · have hb1 : base = 1 := hb_iff.mp h01'; simp [h01', hb1]
          · have hb0 : base = 0 := by
              fin_cases base
              · rfl
              · exact absurd (hb_iff.mpr rfl) h01'
            simp [h01', hb0]
        rw [hc0_val, hbase_val]
        set m : ℕ := x 0 - 1 - c0.1
        set r : ℕ := m / 3
        have hc0_le : c0.1 ≤ 1 := Nat.le_of_lt_succ c0.isLt
        have hge : 1 + c0.1 ≤ x 0 := by omega
        have hdiv : 3 * r + m % 3 = m := Nat.div_add_mod m 3
        have hrem : m % 3 < 3 := Nat.mod_lt m (by omega)
        have heu : genEps (ofFoldBits fBits) (2 * r) ≤ 1 := genEps_le_one _ _
        have hev : genEps (ofFoldBits fBits) (2 * r + 1) ≤ 1 := genEps_le_one _ _
        let u0 : Fin 2 := ⟨genEps (ofFoldBits fBits) (2 * r), by omega⟩
        let v0 : Fin 2 := ⟨genEps (ofFoldBits fBits) (2 * r + 1), by omega⟩
        let rem0 : Fin 3 := ⟨m % 3, hrem⟩
        have hoff :
            (if genEps (ofFoldBits fBits) (2 * r) = 0 then
              if genEps (ofFoldBits fBits) (2 * r + 1) = 0 then
                (if m % 3 = 0 then 2 else if m % 3 = 1 then 4 else 5)
              else (if m % 3 = 0 then 2 else if m % 3 = 1 then 6 else 7)
            else
              if genEps (ofFoldBits fBits) (2 * r + 1) = 0 then
                (if m % 3 = 0 then 3 else if m % 3 = 1 then 5 else 7)
              else (if m % 3 = 0 then 3 else if m % 3 = 1 then 4 else 6)) =
              offVal u0 v0 rem0 := rfl
        rw [hoff]
        constructor
        · rintro (⟨hx0', _⟩ | ⟨hc1, hx1, _⟩ |
              ⟨u, v, rem, r', _, hr', _, hu', _, hv', hy'⟩)
          · omega
          · exact absurd ⟨hc1, hx1⟩ hspec
          · have hrm : r' = r ∧ rem.1 = rem0.1 := by
              have hrem_lt : rem.1 < 3 := rem.isLt
              have hrem0_lt : rem0.1 < 3 := rem0.isLt
              dsimp only [rem0] at hrem0_lt ⊢
              omega
            rcases hrm with ⟨rfl, hrem_eq⟩
            have hu_eq : u = u0 := Fin.ext (by simpa [u0] using hu'.symm)
            have hv_eq : v = v0 := Fin.ext (by simpa [v0] using hv'.symm)
            have hrem_ext : rem = rem0 := Fin.ext hrem_eq
            rw [hu_eq, hv_eq, hrem_ext] at hy'
            omega
        · intro hy
          refine Or.inr (Or.inr ⟨u0, v0, rem0, r, by omega, ?_, by omega, rfl,
            by omega, rfl, ?_⟩)
          · dsimp only [rem0]; omega
          · omega
  by_cases h02' : ofFoldBits fBits 0 = ofFoldBits fBits 2 <;>
    by_cases h01' : ofFoldBits fBits 0 = ofFoldBits fBits 1
  · simp only [eq_true h02', eq_true h01', true_and, not_true_eq_false, false_and, or_false]
    exact hmain 1 1 (by simp [h02']) (by simp [h01'])
  · simp only [eq_true h02', eq_false h01', true_and, not_true_eq_false, not_false_eq_true,
      false_and, or_false, false_or]
    exact hmain 1 0 (by simp [h02']) (by simp [h01'])
  · simp only [eq_false h02', eq_true h01', false_and, not_true_eq_false, not_false_eq_true,
      true_and, or_false, false_or]
    exact hmain 0 1 (by simp [h02']) (by simp [h01'])
  · simp only [eq_false h02', eq_false h01', false_and, not_false_eq_true, true_and, false_or]
    exact hmain 0 0 (by simp [h02']) (by simp [h01'])

/-- **Universal multi-track synchronized DFA for `genESeq`**: a single finite `DFA` recognizes
`y = genESeq (ofFoldBits fBits) n` simultaneously over all `fBits` and `n, y < 2 ^ fBits.length`.
-/
theorem universal_dfa_genESeq :
    ∃ (N : ℕ) (M : DFA (Bool × Fin 2 × Fin 2) (Fin N)),
      ∀ (fBits : List Bool) (n y : ℕ), n < 2 ^ fBits.length → y < 2 ^ fBits.length →
        (fBits.zip (Computability.pairedDigits 2 n y fBits.length) ∈ M.accepts ↔
          y = genESeq (ofFoldBits fBits) n) :=
  hasMultiTrackDFA_to_paired_dfa (fun fBits n ↦ genESeq (ofFoldBits fBits) n)
    hasMultiTrackDFA_genESeq

/-- **Universal multi-track synchronized DFA for `genSSeq`**: a single finite `DFA` recognizes
`y = genSSeq (ofFoldBits fBits) n` simultaneously over all `fBits` and `n, y < 2 ^ fBits.length`.
-/
theorem universal_dfa_genSSeq :
    ∃ (N : ℕ) (M : DFA (Bool × Fin 2 × Fin 2) (Fin N)),
      ∀ (fBits : List Bool) (n y : ℕ), n < 2 ^ fBits.length → y < 2 ^ fBits.length →
        (fBits.zip (Computability.pairedDigits 2 n y fBits.length) ∈ M.accepts ↔
          y = genSSeq (ofFoldBits fBits) n) := by
  have hzero := (hasMultiTrackDFA_eq_const 2 0 0).and (hasMultiTrackDFA_eq_const 2 1 0)
  have hstep1 : HasMultiTrackDFA 3 (fun fBits y ↦
      ∃ z < 2 ^ fBits.length, z + 1 = y 2 ∧ z = genESeq (ofFoldBits fBits) (y 0)) :=
    (((hasMultiTrackDFA_linEq_two 4 0 3 1 1 1 0).and
      (hasMultiTrackDFA_genESeq.comap ![1, 0])).exists_lt).congr fun _ _ _ ↦ by
        simp only [Fin.cons_zero, show (3 : Fin 4) = Fin.succ 2 from rfl, Fin.cons_succ,
          one_mul, add_zero, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
          Function.comp_apply]
        rfl
  have hstep : HasMultiTrackDFA 2 (fun fBits x ↦
      ∃ m < 2 ^ fBits.length, m + 1 = x 0 ∧ ∃ z < 2 ^ fBits.length,
        z + 1 = x 1 ∧ z = genESeq (ofFoldBits fBits) m) :=
    (((hasMultiTrackDFA_linEq_two 3 0 1 1 1 1 0).and hstep1).exists_lt).congr fun _ _ _ ↦ by
      simp only [Fin.cons_zero, show (2 : Fin 3) = Fin.succ 1 from rfl, Fin.cons_succ,
        one_mul, add_zero]
      rfl
  have hSSeq : HasMultiTrackDFA 2 (fun fBits x ↦ x 1 = genSSeq (ofFoldBits fBits) (x 0)) := by
    refine (hzero.or hstep).congr fun fBits x hx ↦ ?_
    have hx0 := hx 0
    have hx1 := hx 1
    rcases eq_or_ne (x 0) 0 with h0 | hn0
    · rw [h0, genSSeq_zero]
      constructor
      · rintro (⟨_, hy⟩ | ⟨m, _, hm, _⟩) <;> omega
      · intro hy; exact Or.inl ⟨rfl, hy⟩
    · obtain ⟨m, hm⟩ : ∃ m, m + 1 = x 0 := ⟨x 0 - 1, by omega⟩
      rw [← hm, genSSeq_succ]
      constructor
      · rintro (⟨hx0', _⟩ | ⟨m', _, hm', z, _, hz, hze⟩)
        · omega
        · have hm_eq : m' = m := by omega
          rw [hm_eq] at hze
          omega
      · intro hy
        exact Or.inr ⟨m, by omega, rfl, genESeq (ofFoldBits fBits) m, by omega, by omega, rfl⟩
  exact hasMultiTrackDFA_to_paired_dfa (fun fBits n ↦ genSSeq (ofFoldBits fBits) n) hSSeq

end Papers.arxiv_2501_00784
