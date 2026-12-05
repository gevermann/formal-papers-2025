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

public import Papers.arxiv_2502_18870.Synchronisation
public import Papers.arxiv_2502_18870.FibcgDFA
public import Mathlib.NumberTheory.Real.GoldenRatio

import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Golden-Ratio Beatty Synchronisation in Zeckendorf and Chung–Graham Form

Formalizes Section 4's golden-ratio Beatty sequence `goldenBeatty n = ⌊φ n⌋` (Shallit 2022,
Theorem 10.11.1, under standard Lean axioms), the 8-state DFA `phinlsdDFA` (`\ref{phinlsd}`),
the 11-state Figure `\ref{cgphin}` DFA `cgphinFig6DFA`, the full synchronising DFA `cgphinDFA`,
and the Walnut `cgphin` equivalence from Rob Burns, *Chung-Graham and Zeckendorf representations*
(`arXiv:2502.18870`).

## Main declarations

* `Papers.arxiv_2502_18870.goldenBeatty`, `Papers.arxiv_2502_18870.goldenBeatty_def`,
  `Papers.arxiv_2502_18870.goldenBeatty_eq_finWordEvalFrom_sub_one_of_even`,
  `Papers.arxiv_2502_18870.goldenBeatty_eq_finWordEvalFrom_of_odd`,
  `Papers.arxiv_2502_18870.altOnes`,
  `Papers.arxiv_2502_18870.finWordEval_altOnes_eq_fib_sub_one`.
* `Papers.arxiv_2502_18870.phinlsdStep`, `Papers.arxiv_2502_18870.phinlsdDFA`,
  `Papers.arxiv_2502_18870.phinlsdDFA_accepts_eq`,
  `Papers.arxiv_2502_18870.isFibonacciSynchronised_goldenBeatty`,
  `Papers.arxiv_2502_18870.isChungGrahamSynchronised_goldenBeatty`.
* `Papers.arxiv_2502_18870.cgphinStep`, `Papers.arxiv_2502_18870.cgphinFig6DFA`,
  `Papers.arxiv_2502_18870.cgphinDFA`,
  `Papers.arxiv_2502_18870.cgphinFig6DFA_accepts_eq_walnut`,
  `Papers.arxiv_2502_18870.mem_cgphinFig6DFA_accepts_iff`,
  `Papers.arxiv_2502_18870.cgphinDFA_eq_preimage_append`,
  `Papers.arxiv_2502_18870.cgphinDFA_accepts_eq`,
  `Papers.arxiv_2502_18870.cgphinFig6DFA_ne_cgSyncLanguage`.

## Source correspondence & errata

Section 4 (`\ref{phinlsd}`, `\ref{cgphin}`): all declarations in this module. Figure
`\ref{cgphin}` (`cgphinFig6DFA`) omits state `9` from its accepting set; see
`cgphinFig6DFA_ne_cgSyncLanguage` and `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2502_18870

/-! ### Golden-ratio Beatty sequence and Shallit's Theorem 10.11.1 -/

/-- The lower Wythoff / golden-ratio Beatty sequence `n ↦ ⌊Real.goldenRatio * n⌋₊`. -/
noncomputable def goldenBeatty (n : ℕ) : ℕ := ⌊Real.goldenRatio * (n : ℝ)⌋₊

/-- Definitional unfolding of `goldenBeatty`. -/
theorem goldenBeatty_def (n : ℕ) :
    goldenBeatty n = ⌊Real.goldenRatio * (n : ℝ)⌋₊ := by rfl

/-- At `n = 0`, `goldenBeatty 0 = 0`. -/
@[simp, grind =]
theorem goldenBeatty_zero : goldenBeatty 0 = 0 := by rw [goldenBeatty_def]; simp

/-- At `n = 1`, `goldenBeatty 1 = 1` since `1 < φ < 2`. -/
theorem goldenBeatty_one : goldenBeatty 1 = 1 := by
  rw [goldenBeatty_def, Nat.cast_one, mul_one, Nat.floor_eq_iff (le_of_lt Real.goldenRatio_pos)]
  exact ⟨by norm_num; exact le_of_lt Real.one_lt_goldenRatio,
    by norm_num; exact Real.goldenRatio_lt_two⟩

private noncomputable def rConst : ℝ := -Real.goldenConj

private lemma rConst_props :
    0 < rConst ∧ rConst < 1 ∧ rConst ^ 2 + rConst = 1 ∧ rConst * (1 + rConst) = 1 := by
  have hsq := Real.goldenConj_sq; rw [show rConst = -Real.goldenConj from rfl]
  exact ⟨by linarith [Real.goldenConj_neg], by linarith [Real.neg_one_lt_goldenConj],
    by nlinarith, by nlinarith⟩

private noncomputable def psiSumFrom (offset : ℕ) : List (Fin 2) → ℝ
  | [] => 0 | a :: w => (a : ℝ) * Real.goldenConj ^ (offset + 2) + psiSumFrom (offset + 1) w

private noncomputable def altSum : List (Fin 2) → ℝ
  | [] => 0 | a :: w => (a : ℝ) - rConst * altSum w

private lemma goldenRatio_mul_finWordEvalFrom (offset : ℕ) (w : List (Fin 2)) :
    Real.goldenRatio * (finWordEvalFrom offset w : ℝ) =
      (finWordEvalFrom (offset + 1) w : ℝ) - psiSumFrom offset w := by
  induction w generalizing offset with
  | nil => simp [psiSumFrom]
  | cons a w ih =>
    simp only [finWordEvalFrom_cons, Nat.cast_add, Nat.cast_mul, psiSumFrom]
    have hfib := Real.fib_succ_sub_goldenRatio_mul_fib (offset + 2)
    have hrec := ih (offset + 1); rw [show offset + 1 + 1 = offset + 2 by omega] at hrec
    rw [show offset + 1 + 2 = offset + 3 by omega]; nlinarith

private lemma psiSumFrom_eq_altSum (offset : ℕ) (w : List (Fin 2)) :
    psiSumFrom offset w = (-1 : ℝ) ^ offset * rConst ^ (offset + 2) * altSum w := by
  induction w generalizing offset with
  | nil => simp [psiSumFrom, altSum]
  | cons a w ih =>
    simp only [psiSumFrom, altSum, ih]
    have hpsi : Real.goldenConj = -rConst := by rw [rConst]; ring
    have h1 : (-rConst) ^ (offset + 2) = (-1 : ℝ) ^ offset * rConst ^ (offset + 2) := by
      rw [neg_eq_neg_one_mul, mul_pow, pow_add]; norm_num
    have h2 : (-1 : ℝ) ^ (offset + 1) = -((-1 : ℝ) ^ offset) := by rw [pow_succ]; ring
    rw [hpsi, h1, h2]; ring

private lemma finWordEvalFrom_replicate_zero_append {k : ℕ} [NeZero k] (offset m : ℕ)
    (w : List (Fin k)) : finWordEvalFrom offset (List.replicate m (0 : Fin k) ++ w) =
      finWordEvalFrom (offset + m) w := by
  rw [finWordEvalFrom_append, finWordEvalFrom_replicate_zero, zero_add, List.length_replicate]

private lemma psiSumFrom_replicate_zero_append (offset m : ℕ) (w : List (Fin 2)) :
    psiSumFrom offset (List.replicate m (0 : Fin 2) ++ w) = psiSumFrom (offset + m) w := by
  induction m generalizing offset with
  | zero => simp
  | succ m ih =>
    simp only [List.replicate_succ, List.cons_append, psiSumFrom, Fin.val_zero, Nat.cast_zero,
      zero_mul, zero_add, ih, show offset + 1 + m = offset + (m + 1) by omega]

private lemma altSum_bounds_of_isValidZeckWord (w : List (Fin 2)) (hw : IsValidZeckWord w) :
    (-1 < altSum w ∧ altSum w < 1 + rConst) ∧ (∀ w', w = 1 :: w' → 0 < altSum w) := by
  obtain ⟨hr, _, _, hmul⟩ := rConst_props
  induction hlen : w.length using Nat.strong_induction_on generalizing w with
  | ind n ih =>
    rcases w with _ | ⟨a, w'⟩
    · exact ⟨⟨by norm_num [altSum], by linarith [show altSum [] = 0 by rfl]⟩,
        fun _ h ↦ by cases h⟩
    · have hw' := ((isValidZeckWord_cons_iff a w').mp hw).2
      obtain rfl | rfl : a = 0 ∨ a = 1 := by omega
      · have ih' := (ih w'.length (by simp [← hlen]) w' hw' rfl).1
        have hal : altSum (0 :: w') = -rConst * altSum w' := by simp [altSum]
        exact ⟨⟨by nlinarith, by nlinarith⟩, fun _ h ↦ by cases h⟩
      · rcases w' with _ | ⟨b, w''⟩
        · have hal : altSum [1] = 1 := by simp [altSum]
          exact ⟨⟨by linarith, by linarith⟩, fun _ _ ↦ by linarith⟩
        · have hnot := ((isValidZeckWord_cons_iff 1 (b :: w'')).mp hw).1 b (by simp)
          obtain rfl : b = 0 :=
            Fin.ext (by by_contra hb; exact hnot ⟨rfl, Fin.ext (by omega)⟩)
          have hw'' := ((isValidZeckWord_cons_iff 0 w'').mp hw').2
          have ih'' := (ih w''.length (by simp [← hlen]) w'' hw'' rfl).1
          have hal : altSum (1 :: 0 :: w'') = 1 + rConst ^ 2 * altSum w'' := by
            simp only [altSum, Fin.val_one, Nat.cast_one, Fin.val_zero, Nat.cast_zero]; ring
          have hr2 := sq_pos_of_pos hr
          exact ⟨⟨by nlinarith, by nlinarith⟩, fun _ _ ↦ by rw [hal]; nlinarith⟩

private lemma goldenRatio_mul_prefix (k : ℕ) {w' : List (Fin 2)}
    (hw : IsValidZeckWord (List.replicate k 0 ++ (1 :: w'))) :
    Real.goldenRatio * (finWordEval (List.replicate k 0 ++ (1 :: w')) : ℝ) =
      (finWordEvalFrom 1 (List.replicate k 0 ++ (1 :: w')) : ℝ) -
        (-1 : ℝ) ^ k * (rConst ^ (k + 2) * altSum (1 :: w')) ∧
      0 < rConst ^ (k + 2) * altSum (1 :: w') ∧ rConst ^ (k + 2) * altSum (1 :: w') < 1 := by
  obtain ⟨hr, hr1, _, hmul⟩ := rConst_props
  have hb := altSum_bounds_of_isValidZeckWord (1 :: w') (isValidZeckWord_of_append_left hw)
  have hp : 0 < rConst ^ (k + 2) := pow_pos hr _
  have hk : rConst ^ k ≤ 1 := pow_le_one₀ (le_of_lt hr) (le_of_lt hr1)
  have hle : rConst ^ (k + 2) ≤ rConst ^ 2 := by rw [pow_add]; nlinarith [sq_pos_of_pos hr]
  have h1 := mul_lt_mul_of_pos_left hb.1.2 hp
  have h2 := mul_le_mul_of_nonneg_right hle (by linarith : 0 ≤ 1 + rConst)
  have h3 : rConst ^ 2 * (1 + rConst) = rConst := by nlinarith
  have hm := goldenRatio_mul_finWordEvalFrom 0 (List.replicate k 0 ++ (1 :: w'))
  rw [← finWordEval_def, zero_add, psiSumFrom_replicate_zero_append, zero_add,
    psiSumFrom_eq_altSum, mul_assoc] at hm
  exact ⟨hm, mul_pos hp (hb.2 w' rfl), by linarith⟩

/-- Shallit (2022) Theorem 10.11.1 (even leading-zero prefix): if `w = 0^k ++ (1 :: w')` is a
valid Zeckendorf word with `Even k`, then `⌊φ * finWordEval w⌋ = finWordEvalFrom 1 w - 1`. -/
theorem goldenBeatty_eq_finWordEvalFrom_sub_one_of_even {k : ℕ} {w' : List (Fin 2)}
    (hw : IsValidZeckWord (List.replicate k 0 ++ (1 :: w'))) (hk : Even k) :
    goldenBeatty (finWordEval (List.replicate k 0 ++ (1 :: w'))) =
      finWordEvalFrom 1 (List.replicate k 0 ++ (1 :: w')) - 1 := by
  obtain ⟨heq, _, _⟩ := goldenRatio_mul_prefix k hw; rw [hk.neg_one_pow, one_mul] at heq
  have hge1 : 1 ≤ finWordEvalFrom 1 (List.replicate k 0 ++ (1 :: w')) := by
    rw [finWordEvalFrom_replicate_zero_append, finWordEvalFrom_cons, Fin.val_one, one_mul]
    exact le_add_of_le_of_nonneg (Nat.fib_pos.mpr (by omega)) (Nat.zero_le _)
  rw [goldenBeatty_def, Nat.floor_eq_iff (by positivity), Nat.cast_sub hge1, Nat.cast_one]
  exact ⟨by linarith, by linarith⟩

/-- Shallit (2022) Theorem 10.11.1 (odd leading-zero prefix): if `w = 0^k ++ (1 :: w')` is a valid
Zeckendorf word with `Odd k`, then `⌊φ * finWordEval w⌋ = finWordEvalFrom 1 w`. -/
theorem goldenBeatty_eq_finWordEvalFrom_of_odd {k : ℕ} {w' : List (Fin 2)}
    (hw : IsValidZeckWord (List.replicate k 0 ++ (1 :: w'))) (hk : Odd k) :
    goldenBeatty (finWordEval (List.replicate k 0 ++ (1 :: w'))) =
      finWordEvalFrom 1 (List.replicate k 0 ++ (1 :: w')) := by
  obtain ⟨heq, _, _⟩ := goldenRatio_mul_prefix k hw; rw [hk.neg_one_pow, neg_one_mul] at heq
  rw [goldenBeatty_def, Nat.floor_eq_iff (by positivity)]; exact ⟨by linarith, by linarith⟩

/-- Alternating `[1, 0, 1, 0, ..., 1]` word of length `2 * m + 1`. -/
def altOnes : ℕ → List (Fin 2)
  | 0 => [1] | m + 1 => altOnes m ++ [0, 1]

/-- Definitional unfolding of `altOnes`. -/
theorem altOnes_def (m : ℕ) :
    altOnes m = match m with | 0 => [1] | m + 1 => altOnes m ++ [0, 1] := by cases m <;> rfl

/-- Length of `altOnes m` is `2 * m + 1`. -/
@[simp, grind =]
theorem length_altOnes (m : ℕ) : (altOnes m).length = 2 * m + 1 := by
  induction m with | zero => rfl | succ m ih => simp [altOnes, ih]; omega

/-- Telescoping Fibonacci identity: `finWordEval (altOnes m) = Nat.fib (2 * m + 3) - 1`. -/
theorem finWordEval_altOnes_eq_fib_sub_one (m : ℕ) :
    finWordEval (altOnes m) = Nat.fib (2 * m + 3) - 1 := by
  induction m with
  | zero => decide
  | succ m ih =>
    have hf := Nat.fib_pos.mpr (by omega : 0 < 2 * m + 3)
    have hrec : Nat.fib (2 * (m + 1) + 3) = Nat.fib (2 * m + 3) + Nat.fib (2 * m + 4) := by
      rw [show 2 * (m + 1) + 3 = (2 * m + 3) + 2 by omega, Nat.fib_add_two]
    rw [altOnes, finWordEval_def, finWordEvalFrom_append, ← finWordEval_def, ih,
      length_altOnes, zero_add]
    simp [finWordEvalFrom_cons, show 2 * m + 1 + 1 + 2 = 2 * m + 4 by omega]; omega

/-! ### Explicit Figure `\ref{phinlsd}` automaton `phinlsdDFA` -/

/-- Transition function of the explicit 8-state (+ dead state `none`) DFA `phinlsd` over
`Fin 2 × Fin 2` from Figure 5 (`phinlsd.png`). -/
def phinlsdStep (q : Option (Fin 8)) (a : Fin 2 × Fin 2) : Option (Fin 8) :=
  match q, a with
  | some 0, (0, 0) => some 1 | some 0, (0, 1) => some 2 | some 0, (1, 1) => some 3
  | some 1, (0, 0) => some 4 | some 1, (1, 0) => some 5 | some 2, (0, 0) => some 6
  | some 3, (0, 0) => some 7 | some 4, (0, 0) => some 1 | some 5, (0, 1) => some 7
  | some 6, (0, 1) => some 2 | some 6, (1, 1) => some 3 | some 7, (0, 0) => some 7
  | some 7, (1, 0) => some 5 | _, _ => none

/-- Definitional unfolding of `phinlsdStep`. -/
theorem phinlsdStep_def (q : Option (Fin 8)) (a : Fin 2 × Fin 2) :
    phinlsdStep q a =
      match q, a with
      | some 0, (0, 0) => some 1 | some 0, (0, 1) => some 2 | some 0, (1, 1) => some 3
      | some 1, (0, 0) => some 4 | some 1, (1, 0) => some 5 | some 2, (0, 0) => some 6
      | some 3, (0, 0) => some 7 | some 4, (0, 0) => some 1 | some 5, (0, 1) => some 7
      | some 6, (0, 1) => some 2 | some 6, (1, 1) => some 3 | some 7, (0, 0) => some 7
      | some 7, (1, 0) => some 5 | _, _ => none := by rfl

/-- The explicit 8-state (+ dead state `none`) DFA `phinlsd` from Figure 5 (`phinlsd.png`). -/
def phinlsdDFA : DFA (Fin 2 × Fin 2) (Option (Fin 8)) where
  step := phinlsdStep; start := some 0; accept := {some 0, some 1, some 3, some 4, some 7}

/-- Definitional unfolding of `phinlsdDFA`. -/
theorem phinlsdDFA_def :
    phinlsdDFA = ⟨phinlsdStep, some 0, {some 0, some 1, some 3, some 4, some 7}⟩ := by rfl
/-- The start state of `phinlsdDFA` is `some 0`. -/
@[simp, grind =] theorem phinlsdDFA_start : phinlsdDFA.start = some 0 := by rfl
/-- The transition function of `phinlsdDFA` is `phinlsdStep`. -/
@[simp, grind =] theorem phinlsdDFA_step : phinlsdDFA.step = phinlsdStep := by rfl
/-- The accepting set of `phinlsdDFA` is `{some 0, some 1, some 3, some 4, some 7}`. -/
@[simp, grind =]
theorem phinlsdDFA_accept : phinlsdDFA.accept = {some 0, some 1, some 3, some 4, some 7} := by rfl

private lemma fin2_cases (a : Fin 2) : a = 0 ∨ a = 1 := by omega
private lemma fin8_cases (q : Fin 8) :
    q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 ∨ q = 6 ∨ q = 7 := by omega
private lemma getLast?_replicate_zero (n : ℕ) : (List.replicate n (0 : Fin 2)).getLast? ≠ some 1 :=
  fun h ↦ by have := List.mem_of_getLast? h; simp at this

private lemma not_isValidZeckWord_append_one_of_getLast {u : List (Fin 2)}
    (hlast : u.getLast? = some 1) : ¬ IsValidZeckWord (u ++ [1]) := by
  intro hu
  have hpos : 0 < u.length := List.length_pos_iff.mpr (by intro h; simp [h] at hlast)
  rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at hlast
  have hbad := hu (u.length - 1) (by simp; omega)
  simp only [List.getElem_append_left (by omega : u.length - 1 < u.length),
    Option.some.inj hlast, show u.length - 1 + 1 = u.length by omega,
    List.getElem_append_right le_rfl, Nat.sub_self, List.getElem_singleton, and_self,
    not_true_eq_false] at hbad

private lemma isValidZeckWord_append_singleton {u : List (Fin 2)} {a : Fin 2}
    (hu : IsValidZeckWord u) (h : a = 0 ∨ u.getLast? ≠ some 1) :
    IsValidZeckWord (u ++ [a]) := by
  rcases h with rfl | hlast; · exact (isValidZeckWord_append_zero u).mpr hu
  rcases fin2_cases a with rfl | rfl; · exact (isValidZeckWord_append_zero u).mpr hu
  intro i hi ⟨h1, h2⟩; have hi1 : i + 1 < u.length + 1 := by simpa using hi
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi1) with hlt | heq
  · rw [List.getElem_append_left (by omega)] at h1; rw [List.getElem_append_left hlt] at h2
    exact hu i hlt ⟨h1, h2⟩
  · have hi_lt : i < u.length := by omega
    rw [List.getElem_append_left hi_lt] at h1
    have hgl : u.getLast? = some u[i] := by
      rw [List.getLast?_eq_getElem?, show u.length - 1 = i by omega,
        List.getElem?_eq_getElem hi_lt]
    exact hlast (hgl.trans (congrArg some h1))

private lemma goldenBeatty_append_of_nonzero {u : List (Fin 2)} {a : Fin 2}
    (hu : IsValidZeckWord u) (h : IsValidZeckWord (u ++ [a]))
    (h1 : ∃ k u', u = List.replicate k 0 ++ (1 :: u')) :
    goldenBeatty (finWordEval (u ++ [a])) =
      goldenBeatty (finWordEval u) + (a : ℕ) * Nat.fib (u.length + 3) := by
  rcases h1 with ⟨k, u', rfl⟩
  have ha : List.replicate k (0 : Fin 2) ++ (1 :: u') ++ [a] =
      List.replicate k 0 ++ (1 :: (u' ++ [a])) := by simp
  have hev : finWordEvalFrom 1 (List.replicate k 0 ++ (1 :: (u' ++ [a]))) =
      finWordEvalFrom 1 (List.replicate k 0 ++ (1 :: u')) +
        (a : ℕ) * Nat.fib ((List.replicate k 0 ++ (1 :: u')).length + 3) := by
    rw [← ha, finWordEvalFrom_append]; simp [finWordEvalFrom_cons,
      show 1 + (k + (u'.length + 1)) + 2 = k + (u'.length + 1) + 3 by omega]
  rcases Nat.even_or_odd k with hk | hk
  · have hge1 : 1 ≤ finWordEvalFrom 1 (List.replicate k 0 ++ (1 :: u')) := by
      rw [finWordEvalFrom_replicate_zero_append, finWordEvalFrom_cons, Fin.val_one, one_mul]
      exact le_add_of_le_of_nonneg (Nat.fib_pos.mpr (by omega)) (Nat.zero_le _)
    rw [ha, goldenBeatty_eq_finWordEvalFrom_sub_one_of_even (ha ▸ h) hk,
      goldenBeatty_eq_finWordEvalFrom_sub_one_of_even hu hk, hev]
    simp only [List.length_append, List.length_replicate, List.length_cons] at hge1 ⊢; omega
  · rw [ha, goldenBeatty_eq_finWordEvalFrom_of_odd (ha ▸ h) hk,
      goldenBeatty_eq_finWordEvalFrom_of_odd hu hk, hev]

private def HasOnePrefix (u : List (Fin 2)) : Prop :=
  ∃ k u', u = List.replicate k 0 ++ (1 :: u')

private lemma goldenBeatty_replicate_zero_append_one {n : ℕ}
    (h : IsValidZeckWord (List.replicate n (0 : Fin 2) ++ [1])) :
    (Odd n → goldenBeatty (finWordEval (List.replicate n (0 : Fin 2) ++ [1])) =
        Nat.fib (n + 3)) ∧
    (Even n → goldenBeatty (finWordEval (List.replicate n (0 : Fin 2) ++ [1])) =
        Nat.fib (n + 3) - 1) := by
  have hev : finWordEvalFrom 1 (List.replicate n (0 : Fin 2) ++ [1]) = Nat.fib (n + 3) := by
    rw [finWordEvalFrom_replicate_zero_append, finWordEvalFrom_cons, finWordEvalFrom_nil]
    simp [show 1 + n + 2 = n + 3 by omega]
  exact ⟨fun ho ↦ (goldenBeatty_eq_finWordEvalFrom_of_odd h ho).trans hev,
    fun he ↦ (goldenBeatty_eq_finWordEvalFrom_sub_one_of_even h he).trans (by rw [hev])⟩

private lemma phinlsdInv_step_zero_to_7 {u v : List (Fin 2)} {b : Fin 2}
    (hu : IsValidZeckWord u) (hv : IsValidZeckWord v) (hb : b = 0 ∨ v.getLast? ≠ some 1)
    (hpref : HasOnePrefix u)
    (hbeat : goldenBeatty (finWordEval u) = finWordEval v + (b : ℕ) * Nat.fib (v.length + 2)) :
    IsValidZeckWord (u ++ [0]) ∧ IsValidZeckWord (v ++ [b]) ∧
      (u ++ [0]).getLast? ≠ some 1 ∧ HasOnePrefix (u ++ [0]) ∧
      goldenBeatty (finWordEval (u ++ [0])) = finWordEval (v ++ [b]) := by
  have hu' := (isValidZeckWord_append_zero _).mpr hu; rcases hpref with ⟨k, u', hku⟩
  refine ⟨hu', isValidZeckWord_append_singleton hv hb, by simp,
    ⟨k, u' ++ [0], by rw [hku]; simp⟩, ?_⟩
  rw [goldenBeatty_append_of_nonzero hu hu' ⟨k, u', hku⟩, finWordEval_append_singleton]
  simp [hbeat]

private def PhinlsdInv (w : List (Fin 2 × Fin 2)) (q : Fin 8) : Prop :=
  let u := w.map Prod.fst; let v := w.map Prod.snd; let L := w.length
  IsValidZeckWord u ∧ IsValidZeckWord v ∧
    match q with
    | 0 => L = 0
    | 1 => Odd L ∧ u = List.replicate L 0 ∧ v = List.replicate L 0
    | 2 => Odd L ∧ u = List.replicate L 0 ∧ v.getLast? = some 1 ∧
        finWordEval v = Nat.fib (L + 2) - 1
    | 3 => u.getLast? = some 1 ∧ v.getLast? = some 1 ∧ HasOnePrefix u ∧
        goldenBeatty (finWordEval u) = finWordEval v
    | 4 => Even L ∧ 0 < L ∧ u = List.replicate L 0 ∧ v = List.replicate L 0
    | 5 => u.getLast? = some 1 ∧ v.getLast? ≠ some 1 ∧ HasOnePrefix u ∧
        goldenBeatty (finWordEval u) = finWordEval v + Nat.fib (L + 2)
    | 6 => Even L ∧ 0 < L ∧ u = List.replicate L 0 ∧ v.getLast? ≠ some 1 ∧
        finWordEval v = Nat.fib (L + 1) - 1
    | 7 => u.getLast? ≠ some 1 ∧ HasOnePrefix u ∧ goldenBeatty (finWordEval u) = finWordEval v

private lemma phinlsdInv_step {w : List (Fin 2 × Fin 2)} {q q' : Fin 8} {a b : Fin 2}
    (hq : PhinlsdInv w q) (hstep : phinlsdStep (some q) (a, b) = some q') :
    PhinlsdInv (w ++ [(a, b)]) q' := by
  have hfib1 : Nat.fib (w.length + 3) = Nat.fib (w.length + 1) + Nat.fib (w.length + 2) :=
    Nat.fib_add_two
  rcases fin8_cases q with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases fin2_cases a with rfl | rfl <;> rcases fin2_cases b with rfl | rfl <;>
    dsimp [phinlsdStep] at hstep <;> cases hstep <;>
    simp only [PhinlsdInv, List.map_append, List.map_singleton, List.length_append,
      List.length_singleton] at hq ⊢
  · obtain rfl : w = [] := List.eq_nil_of_length_eq_zero hq.2.2
    exact ⟨by decide, by decide, by decide, rfl, rfl⟩
  · obtain rfl : w = [] := List.eq_nil_of_length_eq_zero hq.2.2
    exact ⟨by decide, by decide, by decide, rfl, rfl, rfl⟩
  · obtain rfl : w = [] := List.eq_nil_of_length_eq_zero hq.2.2
    exact ⟨by decide, by decide, rfl, rfl, ⟨0, [], rfl⟩, goldenBeatty_one⟩
  · rcases hq with ⟨hu, hv, hodd, hu0, hv0⟩
    exact ⟨(isValidZeckWord_append_zero _).mpr hu, (isValidZeckWord_append_zero _).mpr hv,
      hodd.add_one, Nat.zero_lt_succ _, by rw [hu0, ← List.replicate_succ'],
      by rw [hv0, ← List.replicate_succ']⟩
  · rcases hq with ⟨hu, hv, hodd, hu0, hv0⟩
    have hu' := isValidZeckWord_append_singleton (a := 1) hu
      (Or.inr (hu0 ▸ getLast?_replicate_zero _))
    refine ⟨hu', (isValidZeckWord_append_zero _).mpr hv, by simp, by simp,
      ⟨w.length, [], by rw [hu0]⟩, ?_⟩
    rw [hu0, (goldenBeatty_replicate_zero_append_one (hu0 ▸ hu')).1 hodd, hv0,
      finWordEval_append_singleton, finWordEval_replicate_zero]; simp
  · rcases hq with ⟨hu, hv, hodd, hu0, _, hev⟩
    exact ⟨(isValidZeckWord_append_zero _).mpr hu, (isValidZeckWord_append_zero _).mpr hv,
      hodd.add_one, Nat.zero_lt_succ _, by rw [hu0, ← List.replicate_succ'], by simp,
      by simpa [finWordEval_append_singleton] using hev⟩
  · rcases hq with ⟨hu, hv, _, _, hpref, hbeat⟩
    exact phinlsdInv_step_zero_to_7 hu hv (Or.inl rfl) hpref (by simpa using hbeat)
  · rcases hq with ⟨hu, hv, heven, _, hu0, hv0⟩
    exact ⟨(isValidZeckWord_append_zero _).mpr hu, (isValidZeckWord_append_zero _).mpr hv,
      heven.add_one, by rw [hu0, ← List.replicate_succ'], by rw [hv0, ← List.replicate_succ']⟩
  · rcases hq with ⟨hu, hv, _, hvlast, hpref, hbeat⟩
    exact phinlsdInv_step_zero_to_7 hu hv (Or.inr hvlast) hpref (by simpa using hbeat)
  · rcases hq with ⟨hu, hv, heven, _, hu0, hvlast, hev⟩
    have hf := Nat.fib_pos.mpr (by omega : 0 < w.length + 1)
    refine ⟨(isValidZeckWord_append_zero _).mpr hu,
      isValidZeckWord_append_singleton hv (Or.inr hvlast), heven.add_one,
      by rw [hu0, ← List.replicate_succ'], by simp, ?_⟩
    rw [finWordEval_append_singleton, List.length_map, hev,
      show w.length + 1 + 2 = w.length + 3 by omega]; simp only [Fin.val_one, one_mul]; omega
  · rcases hq with ⟨hu, hv, heven, _, hu0, hvlast, hev⟩
    have hu' := isValidZeckWord_append_singleton (a := 1) hu
      (Or.inr (hu0 ▸ getLast?_replicate_zero _))
    have hf := Nat.fib_pos.mpr (by omega : 0 < w.length + 1)
    refine ⟨hu', isValidZeckWord_append_singleton hv (Or.inr hvlast), by simp, by simp,
      ⟨w.length, [], by rw [hu0]⟩, ?_⟩
    rw [hu0, (goldenBeatty_replicate_zero_append_one (hu0 ▸ hu')).2 heven,
      finWordEval_append_singleton, List.length_map, hev]; simp only [Fin.val_one, one_mul]; omega
  · rcases hq with ⟨hu, hv, _, hpref, hbeat⟩
    exact phinlsdInv_step_zero_to_7 hu hv (Or.inl rfl) hpref (by simpa using hbeat)
  · rcases hq with ⟨hu, hv, hulast, ⟨k, u', hku⟩, hbeat⟩
    have hu' := isValidZeckWord_append_singleton (a := 1) hu (Or.inr hulast)
    refine ⟨hu', (isValidZeckWord_append_zero _).mpr hv, by simp, by simp,
      ⟨k, u' ++ [1], by rw [hku]; simp⟩, ?_⟩
    rw [goldenBeatty_append_of_nonzero hu hu' ⟨k, u', hku⟩, finWordEval_append_singleton,
      List.length_map]; simp [hbeat]

private lemma phinlsdInv_of_eval_eq_some (w : List (Fin 2 × Fin 2)) {q : Fin 8}
    (hq : phinlsdDFA.eval w = some q) : PhinlsdInv w q := by
  induction w using List.reverseRecOn generalizing q with
  | nil => obtain rfl : q = 0 := by simpa [DFA.eval_nil] using hq.symm
           exact ⟨isValidZeckWord_nil, isValidZeckWord_nil, rfl⟩
  | append_singleton w p ih =>
    rcases p with ⟨a, b⟩; rw [DFA.eval_append_singleton, phinlsdDFA_step] at hq
    cases hw : phinlsdDFA.eval w with
    | none => simp [hw, phinlsdStep] at hq
    | some q₀ => rw [hw] at hq; exact phinlsdInv_step (ih hw) hq

private lemma mem_fibSyncLanguage_of_mem_phinlsd {w : List (Fin 2 × Fin 2)}
    (hw : w ∈ phinlsdDFA.accepts) : w ∈ fibSyncLanguage goldenBeatty := by
  rw [DFA.mem_accepts, phinlsdDFA_accept] at hw
  cases hq : phinlsdDFA.eval w; · simp [hq] at hw
  have hinv := phinlsdInv_of_eval_eq_some w hq; rw [hq] at hw; rw [fibSyncLanguage_def]
  rcases hw with h | h | h | h | h <;> cases Option.some.inj h
  · obtain rfl : w = [] := List.eq_nil_of_length_eq_zero hinv.2.2
    exact ⟨hinv.1, hinv.2.1, by simp⟩
  · rcases hinv with ⟨hu, hv, _, hu0, hv0⟩; exact ⟨hu, hv, by simp [hu0, hv0]⟩
  · rcases hinv with ⟨hu, hv, _, _, _, hbeat⟩; exact ⟨hu, hv, hbeat⟩
  · rcases hinv with ⟨hu, hv, _, _, hu0, hv0⟩; exact ⟨hu, hv, by simp [hu0, hv0]⟩
  · rcases hinv with ⟨hu, hv, _, _, hbeat⟩; exact ⟨hu, hv, hbeat⟩

private def PhinlsdReachable (u : List (Fin 2)) (q : Fin 8) : Prop :=
  ∃ v : List (Fin 2), v.length = u.length ∧ phinlsdDFA.eval (List.zip u v) = some q

private lemma phinlsdReachable_step {u : List (Fin 2)} {q q' : Fin 8} {a b : Fin 2}
    (hr : PhinlsdReachable u q) (hstep : phinlsdStep (some q) (a, b) = some q') :
    PhinlsdReachable (u ++ [a]) q' := by
  rcases hr with ⟨v, hlen, hev⟩
  have hzip : List.zip (u ++ [a]) (v ++ [b]) = List.zip u v ++ [(a, b)] :=
    List.zip_append hlen.symm
  exact ⟨v ++ [b], by simp [hlen], by rw [hzip, DFA.eval_append_singleton, phinlsdDFA_step, hev,
    hstep]⟩

private lemma phinlsdReachable_of_isValidZeckWord {u : List (Fin 2)} (hu : IsValidZeckWord u) :
    ((u.length = 0 ∧ PhinlsdReachable u 0) ∨
      (Odd u.length ∧ PhinlsdReachable u 1 ∧ PhinlsdReachable u 2) ∨
      (Even u.length ∧ 0 < u.length ∧ PhinlsdReachable u 4 ∧ PhinlsdReachable u 6)) ∨
    ((u.getLast? ≠ some 1 ∧ PhinlsdReachable u 7) ∨
      (u.getLast? = some 1 ∧ (PhinlsdReachable u 3 ∨ PhinlsdReachable u 5))) := by
  induction u using List.reverseRecOn with
  | nil => exact Or.inl (Or.inl ⟨rfl, ⟨[], rfl, rfl⟩⟩)
  | append_singleton u a ih =>
    let S {q q' a} (b : Fin 2) := @phinlsdReachable_step u q q' a b
    have hu0 := isValidZeckWord_of_append_right hu
    rcases ih hu0 with (⟨hL, r0⟩ | ⟨hodd, r1, r2⟩ | ⟨heven, _, r4, r6⟩) |
      (⟨_, r7⟩ | ⟨hlast, hr⟩)
    · obtain rfl : u = [] := List.eq_nil_of_length_eq_zero hL
      rcases fin2_cases a with rfl | rfl
      · exact Or.inl (Or.inr (Or.inl ⟨by simp, S 0 r0 rfl, S 1 r0 rfl⟩))
      · exact Or.inr (Or.inr ⟨by simp, Or.inl (S 1 r0 rfl)⟩)
    · rcases fin2_cases a with rfl | rfl
      · exact Or.inl (Or.inr (Or.inr ⟨by simp [hodd.add_one], by simp, S 0 r1 rfl, S 0 r2 rfl⟩))
      · exact Or.inr (Or.inr ⟨by simp, Or.inr (S 0 r1 rfl)⟩)
    · rcases fin2_cases a with rfl | rfl
      · exact Or.inl (Or.inr (Or.inl ⟨by simp [heven.add_one], S 0 r4 rfl, S 1 r6 rfl⟩))
      · exact Or.inr (Or.inr ⟨by simp, Or.inl (S 1 r6 rfl)⟩)
    · rcases fin2_cases a with rfl | rfl
      · exact Or.inr (Or.inl ⟨by simp, S 0 r7 rfl⟩)
      · exact Or.inr (Or.inr ⟨by simp, Or.inr (S 0 r7 rfl)⟩)
    · rcases fin2_cases a with rfl | rfl
      · rcases hr with r3 | r5
        · exact Or.inr (Or.inl ⟨by simp, S 0 r3 rfl⟩)
        · exact Or.inr (Or.inl ⟨by simp, S 1 r5 rfl⟩)
      · exact False.elim (not_isValidZeckWord_append_one_of_getLast hlast hu)

private lemma zip_map_fst_snd {α β : Type*} (w : List (α × β)) :
    List.zip (w.map Prod.fst) (w.map Prod.snd) = w := by
  induction w with | nil => rfl | cons p w ih => simp [ih]

/-- The explicit 8-state DFA `phinlsdDFA` from Figure 5 (`phinlsd.png`) recognizes
`fibSyncLanguage goldenBeatty`. -/
@[simp, grind =]
theorem phinlsdDFA_accepts_eq : phinlsdDFA.accepts = fibSyncLanguage goldenBeatty := by
  ext w; refine ⟨mem_fibSyncLanguage_of_mem_phinlsd, fun hw ↦ ?_⟩
  rw [fibSyncLanguage_def] at hw; rcases hw with ⟨hu, hv, hev⟩
  set u := w.map Prod.fst; set v := w.map Prod.snd
  have huv_len : u.length = v.length := by simp [u, v]
  have hacc_ex : ∃ v' : List (Fin 2), v'.length = u.length ∧
      List.zip u v' ∈ phinlsdDFA.accepts := by
    rcases phinlsdReachable_of_isValidZeckWord hu with
      (⟨_, ⟨v', hlen, heval⟩⟩ | ⟨_, ⟨v', hlen, heval⟩, _⟩ | ⟨_, _, ⟨v', hlen, heval⟩, _⟩) |
      (⟨_, ⟨v', hlen, heval⟩⟩ | ⟨_, ⟨v', hlen, heval⟩ | ⟨v', hlen, heval⟩⟩)
    all_goals try (refine ⟨v', hlen, ?_⟩; rw [DFA.mem_accepts, heval]; simp; done)
    have hinv := phinlsdInv_of_eval_eq_some (List.zip u v') heval
    rcases hinv with ⟨_, _, _, _, _, hbeat⟩
    rw [map_fst_zip_eq hlen.symm, map_snd_zip_eq hlen.symm, List.length_zip, hlen,
      min_self] at hbeat
    have hlt : finWordEval v < Nat.fib (u.length + 2) :=
      huv_len ▸ finWordEval_lt_fib_of_isValidZeckWord hv
    omega
  rcases hacc_ex with ⟨v', hlen, hacc⟩
  have hlang' := mem_fibSyncLanguage_of_mem_phinlsd hacc
  rw [mem_fibSyncLanguage_iff hlen.symm] at hlang'
  have hv_eq : v' = v := by
    rw [eq_zeckendorfWord_of_isValidZeckWord hlang'.2.1,
      eq_zeckendorfWord_of_isValidZeckWord hv, ← hlang'.2.2, hev, hlen, huv_len]
  rw [← show List.zip u v' = w from hv_eq ▸ zip_map_fst_snd w]; exact hacc

/-- `goldenBeatty` is Fibonacci-synchronised, witnessed explicitly by `phinlsdDFA`. -/
theorem isFibonacciSynchronised_goldenBeatty : IsFibonacciSynchronised goldenBeatty := by
  rw [isFibonacciSynchronised_def]; exact ⟨_, inferInstance, phinlsdDFA, phinlsdDFA_accepts_eq⟩

/-- `goldenBeatty` is Chung–Graham-synchronised. -/
theorem isChungGrahamSynchronised_goldenBeatty : IsChungGrahamSynchronised goldenBeatty :=
  isChungGrahamSynchronised_of_isFibonacciSynchronised isFibonacciSynchronised_goldenBeatty

/-! ### Figure `\ref{cgphin}` DFA (`cgphinFig6DFA`), `cgphinDFA`, and Walnut equivalence -/

/-- Transition function of the explicit 11-state (+ dead state `none`) DFA over `Fin 3 × Fin 3`
from Figure 6 (`cgphin.png`). -/
def cgphinStep (q : Option (Fin 11)) (a : Fin 3 × Fin 3) : Option (Fin 11) :=
  match q, a with
  | some 0, (0, 0) => some 1 | some 0, (1, 1) => some 1 | some 0, (0, 1) => some 4
  | some 0, (2, 0) => some 3 | some 0, (1, 0) => some 2 | some 1, (0, 0) => some 1
  | some 2, (0, 0) => some 5 | some 3, (0, 0) => some 6 | some 4, (0, 0) => some 7
  | some 5, (1, 1) => some 2 | some 5, (2, 1) => some 3 | some 5, (0, 2) => some 8
  | some 5, (1, 2) => some 9 | some 6, (0, 0) => some 2 | some 6, (1, 0) => some 3
  | some 6, (0, 1) => some 1 | some 7, (1, 1) => some 1 | some 7, (2, 0) => some 3
  | some 7, (1, 0) => some 2 | some 7, (0, 1) => some 4 | some 8, (0, 0) => some 10
  | some 9, (0, 0) => some 1 | some 10, (1, 0) => some 2 | some 10, (0, 1) => some 8
  | some 10, (2, 0) => some 3 | some 10, (1, 1) => some 9 | _, _ => none

/-- Definitional unfolding of `cgphinStep`. -/
theorem cgphinStep_def (q : Option (Fin 11)) (a : Fin 3 × Fin 3) :
    cgphinStep q a =
      match q, a with
      | some 0, (0, 0) => some 1 | some 0, (1, 1) => some 1 | some 0, (0, 1) => some 4
      | some 0, (2, 0) => some 3 | some 0, (1, 0) => some 2 | some 1, (0, 0) => some 1
      | some 2, (0, 0) => some 5 | some 3, (0, 0) => some 6 | some 4, (0, 0) => some 7
      | some 5, (1, 1) => some 2 | some 5, (2, 1) => some 3 | some 5, (0, 2) => some 8
      | some 5, (1, 2) => some 9 | some 6, (0, 0) => some 2 | some 6, (1, 0) => some 3
      | some 6, (0, 1) => some 1 | some 7, (1, 1) => some 1 | some 7, (2, 0) => some 3
      | some 7, (1, 0) => some 2 | some 7, (0, 1) => some 4 | some 8, (0, 0) => some 10
      | some 9, (0, 0) => some 1 | some 10, (1, 0) => some 2 | some 10, (0, 1) => some 8
      | some 10, (2, 0) => some 3 | some 10, (1, 1) => some 9 | _, _ => none := by rfl

/-- Literal Figure 6 (`cgphin.png`) DFA (`accept := {some 0, some 1}`). -/
def cgphinFig6DFA : DFA (Fin 3 × Fin 3) (Option (Fin 11)) where
  step := cgphinStep; start := some 0; accept := {some 0, some 1}

/-- Definitional unfolding of `cgphinFig6DFA`. -/
theorem cgphinFig6DFA_def : cgphinFig6DFA = ⟨cgphinStep, some 0, {some 0, some 1}⟩ := by rfl
/-- The start state of `cgphinFig6DFA` is `some 0`. -/
@[simp, grind =] theorem cgphinFig6DFA_start : cgphinFig6DFA.start = some 0 := by rfl
/-- The transition function of `cgphinFig6DFA` is `cgphinStep`. -/
@[simp, grind =] theorem cgphinFig6DFA_step : cgphinFig6DFA.step = cgphinStep := by rfl
/-- The accepting set of `cgphinFig6DFA` is `{some 0, some 1}`. -/
@[simp, grind =] theorem cgphinFig6DFA_accept : cgphinFig6DFA.accept = {some 0, some 1} := by rfl

/-- Full Chung–Graham synchronising DFA for `goldenBeatty` (`{some 0, some 1, some 9}`). -/
def cgphinDFA : DFA (Fin 3 × Fin 3) (Option (Fin 11)) where
  step := cgphinStep; start := some 0; accept := {some 0, some 1, some 9}

/-- Definitional unfolding of `cgphinDFA`. -/
theorem cgphinDFA_def : cgphinDFA = ⟨cgphinStep, some 0, {some 0, some 1, some 9}⟩ := by rfl
/-- The start state of `cgphinDFA` is `some 0`. -/
@[simp, grind =] theorem cgphinDFA_start : cgphinDFA.start = some 0 := by rfl
/-- The transition function of `cgphinDFA` is `cgphinStep`. -/
@[simp, grind =] theorem cgphinDFA_step : cgphinDFA.step = cgphinStep := by rfl
/-- The accepting set of `cgphinDFA` is `{some 0, some 1, some 9}`. -/
@[simp, grind =] theorem cgphinDFA_accept : cgphinDFA.accept = {some 0, some 1, some 9} := by rfl

private def fibcgStepLocal (q : Option (Fin 9)) (a : Fin 2 × Fin 3) : Option (Fin 9) :=
  match q, a with
  | some 0, (0, 0) => some 1 | some 0, (1, 1) => some 1 | some 0, (1, 0) => some 2
  | some 0, (0, 1) => some 3 | some 0, (0, 2) => some 4 | some 1, (0, 0) => some 5
  | some 2, (0, 0) => some 6 | some 3, (1, 0) => some 6 | some 4, (1, 0) => some 8
  | some 4, (0, 0) => some 7 | some 5, (0, 0) => some 1 | some 5, (1, 1) => some 1
  | some 5, (1, 0) => some 2 | some 6, (0, 1) => some 3 | some 6, (0, 2) => some 4
  | some 7, (0, 1) => some 4 | some 7, (0, 0) => some 3 | some 8, (0, 0) => some 1
  | _, _ => none

private lemma fibcgStepLocal_eq (q : Option (Fin 9)) (a : Fin 2 × Fin 3) :
    fibcgStepLocal q a = fibcgStep q a := by
  rw [fibcgStep_def]; rcases a with ⟨a1, a2⟩; rcases q with _ | q; · rfl
  have hq : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 ∨ q = 6 ∨ q = 7 ∨ q = 8 := by omega
  have h1 : a1 = 0 ∨ a1 = 1 := by omega
  have h2 : a2 = 0 ∨ a2 = 1 ∨ a2 = 2 := by omega
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl | rfl <;> rfl

private def sub60 (s : Fin 60) : List (Fin 8 × Fin 9 × Fin 9) :=
  match s.val with
  | 0 => [(0, 0, 0)] | 1 => [(1, 1, 1), (2, 1, 2), (3, 2, 2)] | 3 => [(1, 1, 4)] | 11 => []
  | 2 => [(1, 1, 3), (2, 1, 1), (3, 2, 1)] | 4 => [(1, 3, 1), (2, 3, 2), (3, 1, 2)]
  | 5 => [(1, 3, 3), (2, 3, 1), (3, 1, 1)] | 6 => [(1, 3, 4)] | 9 => [(1, 4, 4)]
  | 10 => [(4, 5, 5), (6, 5, 6), (7, 6, 6)] | 17 => [(4, 7, 5), (5, 8, 5), (6, 7, 6)]
  | 7 => [(1, 4, 1), (2, 4, 2)] | 8 => [(1, 4, 3), (2, 4, 1)] | 12 => [(6, 5, 5), (7, 6, 5)]
  | 14 => [(5, 6, 5), (7, 5, 6)] | 19 => [(4, 7, 7), (5, 8, 7)] | 25 => [(2, 1, 2), (3, 2, 2)]
  | 26 => [(2, 1, 1), (3, 2, 1)] | 27 => [(3, 1, 2), (7, 3, 1)] | 31 => [(5, 2, 3), (7, 1, 3)]
  | 32 => [(5, 2, 4), (7, 1, 4)] | 34 => [(5, 1, 3), (7, 3, 1)] | 37 => [(5, 2, 1), (7, 1, 1)]
  | 39 => [(1, 3, 1), (7, 1, 2)] | 49 => [(5, 8, 7), (7, 7, 7)] | 50 => [(6, 5, 6), (7, 6, 6)]
  | 51 => [(5, 8, 5), (7, 7, 5)] | 53 => [(7, 5, 7), (7, 6, 8)] | 56 => [(5, 8, 6), (7, 7, 6)]
  | 57 => [(4, 7, 5), (5, 8, 5)] | 59 => [(7, 1, 2), (7, 3, 1)] | 13 => [(4, 5, 7)]
  | 15 => [(7, 5, 5)] | 16 => [(5, 6, 7)] | 18 => [(6, 7, 5)] | 20 => [(1, 1, 1)]
  | 21 => [(7, 3, 3)] | 22 => [(7, 3, 4)] | 23 => [(7, 4, 3)] | 24 => [(7, 4, 4)]
  | 28 => [(3, 1, 1)] | 29 => [(7, 4, 1)] | 30 => [(1, 1, 3)] | 33 => [(7, 3, 2)]
  | 35 => [(5, 1, 4)] | 36 => [(7, 4, 2)] | 38 => [(5, 1, 1)] | 40 => [(7, 1, 1)]
  | 41 => [(1, 4, 1)] | 42 => [(2, 3, 2)] | 43 => [(2, 3, 1)] | 44 => [(2, 4, 2)]
  | 45 => [(2, 4, 1)] | 46 => [(1, 3, 3)] | 47 => [(1, 4, 3)] | 48 => [(4, 5, 5)]
  | 52 => [(7, 6, 6)] | 54 => [(5, 6, 6)] | 55 => [(7, 5, 8)] | 58 => [(6, 7, 6)] | _ => []

private def toFig6 : Fin 60 → Option (Fin 11)
  | 0 => some 0 | 1 => some 1 | 2 => some 4 | 4 => some 2 | 5 => some 1 | 7 => some 3
  | 10 => some 1 | 12 => some 7 | 14 => some 5 | 15 => some 1 | 17 => some 6 | 20 => some 1
  | 26 => some 4 | 27 => some 2 | 28 => some 1 | 29 => some 3 | 32 => some 8 | 34 => some 2
  | 35 => some 9 | 37 => some 1 | 39 => some 2 | 40 => some 1 | 41 => some 3 | 48 => some 1
  | 51 => some 6 | 53 => some 10 | 55 => some 1 | 57 => some 6 | 59 => some 2 | _ => none

private def step60 (s : Fin 60) (uv : Fin 3 × Fin 3) : Fin 60 :=
  match s, uv with
  | 0, (0, 0) => 1 | 0, (0, 1) => 2 | 0, (0, 2) => 3 | 0, (1, 0) => 4 | 0, (1, 1) => 5
  | 0, (1, 2) => 6 | 0, (2, 0) => 7 | 0, (2, 1) => 8 | 0, (2, 2) => 9 | 1, (0, 0) => 10
  | 2, (0, 0) => 12 | 3, (0, 0) => 13 | 4, (0, 0) => 14 | 5, (0, 0) => 15 | 6, (0, 0) => 16
  | 7, (0, 0) => 17 | 8, (0, 0) => 18 | 9, (0, 0) => 19 | 10, (0, 0) => 20 | 10, (1, 1) => 21
  | 10, (1, 2) => 22 | 10, (2, 1) => 23 | 10, (2, 2) => 24 | 12, (0, 0) => 25 | 12, (0, 1) => 26
  | 12, (1, 0) => 27 | 12, (1, 1) => 28 | 12, (2, 0) => 29 | 13, (0, 0) => 30 | 13, (0, 1) => 3
  | 14, (0, 1) => 31 | 14, (0, 2) => 32 | 14, (1, 0) => 33 | 14, (1, 1) => 34 | 14, (1, 2) => 35
  | 14, (2, 0) => 36 | 14, (2, 1) => 29 | 15, (0, 0) => 37 | 15, (1, 0) => 38 | 17, (0, 0) => 39
  | 17, (0, 1) => 40 | 17, (1, 0) => 41 | 18, (0, 0) => 42 | 18, (0, 1) => 43 | 18, (1, 0) => 44
  | 18, (1, 1) => 45 | 19, (0, 0) => 46 | 19, (0, 1) => 6 | 19, (1, 0) => 47 | 19, (1, 1) => 9
  | 20, (0, 0) => 48 | 22, (0, 0) => 16 | 24, (0, 0) => 49 | 25, (0, 0) => 50 | 26, (0, 0) => 12
  | 27, (0, 0) => 14 | 28, (0, 0) => 15 | 29, (0, 0) => 51 | 31, (0, 0) => 52 | 32, (0, 0) => 53
  | 33, (0, 0) => 54 | 34, (0, 0) => 14 | 35, (0, 0) => 55 | 36, (0, 0) => 56 | 37, (0, 0) => 15
  | 39, (0, 0) => 14 | 40, (0, 0) => 15 | 41, (0, 0) => 57 | 44, (0, 0) => 58 | 45, (0, 0) => 18
  | 48, (0, 0) => 20 | 49, (0, 0) => 21 | 49, (0, 1) => 22 | 49, (1, 0) => 23 | 49, (1, 1) => 24
  | 50, (1, 1) => 21 | 50, (1, 2) => 22 | 50, (2, 1) => 23 | 50, (2, 2) => 24 | 51, (0, 0) => 59
  | 51, (0, 1) => 40 | 51, (1, 0) => 29 | 52, (1, 1) => 21 | 52, (1, 2) => 22 | 52, (2, 1) => 23
  | 52, (2, 2) => 24 | 53, (0, 0) => 31 | 53, (0, 1) => 32 | 53, (1, 0) => 34 | 53, (1, 1) => 35
  | 53, (2, 0) => 29 | 55, (0, 0) => 37 | 55, (1, 0) => 38 | 56, (0, 1) => 21 | 56, (0, 2) => 22
  | 56, (1, 1) => 23 | 56, (1, 2) => 24 | 57, (0, 0) => 39 | 57, (0, 1) => 40 | 57, (1, 0) => 41
  | 59, (0, 0) => 14 | _, _ => 11

private def dfa60 : DFA (Fin 3 × Fin 3) (Fin 60) where
  step := step60; start := 0; accept := { s | toFig6 s = some 0 ∨ toFig6 s = some 1 }

private def tripleStep (t : Fin 8 × Fin 9 × Fin 9) (uv : Fin 3 × Fin 3) (xy : Fin 2 × Fin 2) :
    Option (Fin 8 × Fin 9 × Fin 9) :=
  match phinlsdStep (some t.1) xy, fibcgStepLocal (some t.2.1) (xy.1, uv.1),
      fibcgStepLocal (some t.2.2) (xy.2, uv.2) with
  | some q0, some q1, some q2 => some (q0, q1, q2) | _, _, _ => none

private def isAcceptTriple (t : Fin 8 × Fin 9 × Fin 9) : Bool :=
  (t.1 == 0 || t.1 == 1 || t.1 == 3 || t.1 == 4 || t.1 == 7) &&
  (t.2.1 == 0 || t.2.1 == 1 || t.2.1 == 5 || t.2.1 == 8) &&
  (t.2.2 == 0 || t.2.2 == 1 || t.2.2 == 5 || t.2.2 == 8)

private def allFin2Pairs : List (Fin 2 × Fin 2) := [(0, 0), (0, 1), (1, 0), (1, 1)]
private lemma mem_allFin2Pairs (xy : Fin 2 × Fin 2) : xy ∈ allFin2Pairs := by decide +revert
private lemma toFig6_step60 (s : Fin 60) (uv : Fin 3 × Fin 3) :
    toFig6 (step60 s uv) = cgphinStep (toFig6 s) uv := by decide +revert
private lemma toFig6_accept_iff (s : Fin 60) :
    (toFig6 s == some 0 || toFig6 s == some 1) = (sub60 s).any isAcceptTriple := by decide +revert
private lemma sub60_step_fwd (s : Fin 60) (uv : Fin 3 × Fin 3) :
    (sub60 s).all (fun t ↦ allFin2Pairs.all (fun xy ↦ match tripleStep t uv xy with
      | none => true | some t' => t' ∈ sub60 (step60 s uv))) = true := by decide +revert
private lemma sub60_step_bwd (s : Fin 60) (uv : Fin 3 × Fin 3) :
    (sub60 (step60 s uv)).all (fun t' ↦ (sub60 s).any (fun t ↦
      allFin2Pairs.any (fun xy ↦ tripleStep t uv xy == some t'))) = true := by decide +revert

private lemma toFig6_eval_dfa60 (p : List (Fin 3 × Fin 3)) :
    toFig6 (dfa60.eval p) = cgphinFig6DFA.eval p := by
  induction p using List.reverseRecOn with
  | nil => rfl
  | append_singleton p uv ih =>
    rw [DFA.eval_append_singleton, DFA.eval_append_singleton]
    exact (toFig6_step60 (dfa60.eval p) uv).trans (by rw [ih]; rfl)
private lemma some_of_fibcgStep_eq_some {q : Option (Fin 9)} {a : Fin 2 × Fin 3} {r : Fin 9}
    (h : fibcgStep q a = some r) : ∃ q', q = some q' := by
  cases q with | none => rw [fibcgStep_def] at h; cases h | some q' => exact ⟨q', rfl⟩
private lemma some_of_mem_fibcg_accept {w : List (Fin 2 × Fin 3)} (h : w ∈ fibcgLanguage) :
    ∃ q, fibcgDFA.eval w = some q ∧ some q ∈ fibcgDFA.accept := by
  rw [← fibcgDFA_accepts_eq, DFA.mem_accepts] at h
  cases he : fibcgDFA.eval w with | none => simp [he] at h | some q => exact ⟨q, rfl, he ▸ h⟩
private lemma mem_sub60_eval_iff (p : List (Fin 3 × Fin 3)) (t' : Fin 8 × Fin 9 × Fin 9) :
    t' ∈ sub60 (dfa60.eval p) ↔
      ∃ xy : List (Fin 2 × Fin 2), p.length = xy.length ∧ phinlsdDFA.eval xy = some t'.1 ∧
        fibcgDFA.eval ((List.zip p xy).map fun q ↦ (q.2.1, q.1.1)) = some t'.2.1 ∧
        fibcgDFA.eval ((List.zip p xy).map fun q ↦ (q.2.2, q.1.2)) = some t'.2.2 := by
  induction p using List.reverseRecOn generalizing t' with
  | nil =>
    have hsub0 : sub60 0 = [(0, 0, 0)] := rfl
    simp only [DFA.eval_nil, dfa60, hsub0, List.mem_singleton, List.length_nil]
    constructor
    · rintro rfl; exact ⟨[], rfl, rfl, by simp [fibcgDFA_start], by simp [fibcgDFA_start]⟩
    · rintro ⟨xy, hl, h0, h1, h2⟩; obtain rfl : xy = [] := List.eq_nil_of_length_eq_zero hl.symm
      simp [fibcgDFA_start] at h0 h1 h2; exact Prod.ext h0.symm (Prod.ext h1.symm h2.symm)
  | append_singleton p uv ih =>
    rw [DFA.eval_append_singleton]; change t' ∈ sub60 (step60 (dfa60.eval p) uv) ↔ _
    constructor
    · intro ht'
      obtain ⟨t, ht, hxy⟩ :=
        List.any_eq_true.mp (List.all_eq_true.mp (sub60_step_bwd (dfa60.eval p) uv) t' ht')
      obtain ⟨a, _, ha⟩ := List.any_eq_true.mp hxy
      obtain ⟨xy, hlen, h0, h1, h2⟩ := (ih t).mp ht; have htr := beq_iff_eq.mp ha
      have hzip : List.zip (p ++ [uv]) (xy ++ [a]) = List.zip p xy ++ [(uv, a)] :=
        List.zip_append hlen
      dsimp only [tripleStep] at htr; rw [fibcgStepLocal_eq, fibcgStepLocal_eq] at htr
      cases h0s : phinlsdStep (some t.1) a <;> cases h1s : fibcgStep (some t.2.1) (a.1, uv.1) <;>
        cases h2s : fibcgStep (some t.2.2) (a.2, uv.2) <;>
        rw [h0s, h1s, h2s] at htr <;> cases htr
      refine ⟨xy ++ [a], by simp [hlen], ?_, ?_, ?_⟩ <;>
        simp [DFA.eval_append_singleton, hzip, phinlsdDFA_step, fibcgDFA_step, h0, h1, h2,
          h0s, h1s, h2s]
    · rintro ⟨xy', hlen', h0', h1', h2'⟩
      rcases xy'.eq_nil_or_concat with rfl | ⟨xy, a, rfl⟩; · simp at hlen'
      rw [List.concat_eq_append] at hlen' h0' h1' h2'
      have hlen : p.length = xy.length := by simpa using hlen'
      have hzip : List.zip (p ++ [uv]) (xy ++ [a]) = List.zip p xy ++ [(uv, a)] :=
        List.zip_append hlen
      rw [DFA.eval_append_singleton, phinlsdDFA_step] at h0'
      rw [hzip, List.map_append, List.map_singleton, DFA.eval_append_singleton,
        fibcgDFA_step] at h1' h2'
      obtain ⟨q0, hp0⟩ : ∃ q0, phinlsdDFA.eval xy = some q0 := by
        cases h : phinlsdDFA.eval xy <;> [simp [h, phinlsdStep] at h0'; exact ⟨_, rfl⟩]
      obtain ⟨q1, hp1⟩ := some_of_fibcgStep_eq_some h1'
      obtain ⟨q2, hp2⟩ := some_of_fibcgStep_eq_some h2'
      rw [hp0] at h0'; rw [hp1] at h1'; rw [hp2] at h2'
      have ht := (ih (q0, q1, q2)).mpr ⟨xy, hlen, hp0, hp1, hp2⟩
      have htr : tripleStep (q0, q1, q2) uv a = some t' := by
        dsimp only [tripleStep]; rw [fibcgStepLocal_eq, fibcgStepLocal_eq, h0', h1', h2']
      simpa [htr] using List.all_eq_true.mp (List.all_eq_true.mp
        (sub60_step_fwd (dfa60.eval p) uv) (q0, q1, q2) ht) a (mem_allFin2Pairs a)

private lemma isAcceptTriple_iff (t : Fin 8 × Fin 9 × Fin 9) :
    isAcceptTriple t = true ↔
      some t.1 ∈ phinlsdDFA.accept ∧ some t.2.1 ∈ fibcgDFA.accept ∧
        some t.2.2 ∈ fibcgDFA.accept := by
  rw [phinlsdDFA_accept, fibcgDFA_accept]
  simp only [isAcceptTriple, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq,
    Set.mem_insert_iff, Set.mem_singleton_iff, Option.some.injEq]; tauto

/-- Exact Walnut subset-construction equivalence for Figure 6 (`cgphinFig6DFA`). -/
theorem cgphinFig6DFA_accepts_eq_walnut :
    cgphinFig6DFA.accepts =
      { p | ∃ xy : List (Fin 2 × Fin 2), p.length = xy.length ∧
        xy ∈ fibSyncLanguage goldenBeatty ∧
        ((List.zip p xy).map fun q ↦ (q.2.1, q.1.1)) ∈ fibcgLanguage ∧
        ((List.zip p xy).map fun q ↦ (q.2.2, q.1.2)) ∈ fibcgLanguage } := by
  ext p; rw [DFA.mem_accepts, ← toFig6_eval_dfa60, cgphinFig6DFA_accept]
  rw [show (toFig6 (dfa60.eval p) ∈ ({some 0, some 1} : Set (Option (Fin 11)))) ↔
      (toFig6 (dfa60.eval p) == some 0 || toFig6 (dfa60.eval p) == some 1) = true by
    simp [Bool.or_eq_true, beq_iff_eq], toFig6_accept_iff, List.any_eq_true]
  constructor
  · rintro ⟨t, ht, hta⟩
    obtain ⟨xy, hlen, h0, h1, h2⟩ := (mem_sub60_eval_iff p t).mp ht
    obtain ⟨ha0, ha1, ha2⟩ := (isAcceptTriple_iff t).mp hta
    exact ⟨xy, hlen, by rw [← phinlsdDFA_accepts_eq, DFA.mem_accepts, h0]; exact ha0,
      by rw [← fibcgDFA_accepts_eq, DFA.mem_accepts, h1]; exact ha1,
      by rw [← fibcgDFA_accepts_eq, DFA.mem_accepts, h2]; exact ha2⟩
  · rintro ⟨xy, hlen, h0, h1, h2⟩
    rw [← phinlsdDFA_accepts_eq, DFA.mem_accepts] at h0
    obtain ⟨q0, hp0⟩ : ∃ q0, phinlsdDFA.eval xy = some q0 := by
      cases h : phinlsdDFA.eval xy <;> [simp [h] at h0; exact ⟨_, rfl⟩]
    obtain ⟨q1, hp1, ha1⟩ := some_of_mem_fibcg_accept h1
    obtain ⟨q2, hp2, ha2⟩ := some_of_mem_fibcg_accept h2
    exact ⟨(q0, q1, q2), (mem_sub60_eval_iff p (q0, q1, q2)).mpr ⟨xy, hlen, hp0, hp1, hp2⟩,
      (isAcceptTriple_iff (q0, q1, q2)).mpr ⟨hp0 ▸ h0, ha1, ha2⟩⟩

/-- Exact characterization of `cgphinFig6DFA.accepts` via `cgSyncLanguage goldenBeatty` and the
length-bounded evaluation constraint `< Nat.fib (p.length + 2)`. -/
theorem mem_cgphinFig6DFA_accepts_iff (p : List (Fin 3 × Fin 3)) :
    p ∈ cgphinFig6DFA.accepts ↔
      p ∈ cgSyncLanguage goldenBeatty ∧
      finWordEval (p.map Prod.fst) < Nat.fib (p.length + 2) ∧
      finWordEval (p.map Prod.snd) < Nat.fib (p.length + 2) := by
  rw [cgphinFig6DFA_accepts_eq_walnut]; exact walnut_cgSync_iff goldenBeatty p

private lemma cgphinDFA_accept_iff_step_zero (q : Option (Fin 11)) :
    q ∈ cgphinDFA.accept ↔ cgphinStep q (0, 0) ∈ cgphinFig6DFA.accept := by
  rw [cgphinDFA_accept, cgphinFig6DFA_accept]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; revert q; decide

/-- Appending a single trailing `(0, 0)` relates `cgphinDFA` and `cgphinFig6DFA`. -/
theorem cgphinDFA_eq_preimage_append :
    cgphinDFA.accepts = { p | p ++ [((0, 0) : Fin 3 × Fin 3)] ∈ cgphinFig6DFA.accepts } := by
  ext p; change cgphinDFA.eval p ∈ cgphinDFA.accept ↔
    cgphinFig6DFA.eval (p ++ [((0, 0) : Fin 3 × Fin 3)]) ∈ cgphinFig6DFA.accept
  rw [DFA.eval_append_singleton, cgphinFig6DFA_step]
  exact cgphinDFA_accept_iff_step_zero (cgphinFig6DFA.eval p)

/-- The explicit 11-state DFA `cgphinDFA` recognizes `cgSyncLanguage goldenBeatty`. -/
@[simp, grind =]
theorem cgphinDFA_accepts_eq : cgphinDFA.accepts = cgSyncLanguage goldenBeatty := by
  ext p; rw [cgphinDFA_eq_preimage_append]
  change p ++ [((0, 0) : Fin 3 × Fin 3)] ∈ cgphinFig6DFA.accepts ↔ p ∈ cgSyncLanguage goldenBeatty
  rw [mem_cgphinFig6DFA_accepts_iff, cgSyncLanguage_def]
  have h1 : (p ++ [((0, 0) : Fin 3 × Fin 3)]).map Prod.fst =
      p.map Prod.fst ++ List.replicate 1 (0 : Fin 3) := by simp [List.replicate_one]
  have h2 : (p ++ [((0, 0) : Fin 3 × Fin 3)]).map Prod.snd =
      p.map Prod.snd ++ List.replicate 1 (0 : Fin 3) := by simp [List.replicate_one]
  constructor
  · rintro ⟨⟨hu, hv, heq⟩, _, _⟩
    simp only [h1, h2, isValidCGWord_append_replicate_zero,
      finWordEval_append_replicate_zero] at hu hv heq
    exact ⟨hu, hv, heq⟩
  · rintro ⟨hu, hv, heq⟩
    exact ⟨⟨by rwa [h1, isValidCGWord_append_replicate_zero],
        by rwa [h2, isValidCGWord_append_replicate_zero],
        by rwa [h1, h2, finWordEval_append_replicate_zero, finWordEval_append_replicate_zero]⟩,
      by simpa [h1, finWordEval_append_replicate_zero] using
        finWordEval_lt_fib_add_three_of_isValidCGWord hu,
      by simpa [h2, finWordEval_append_replicate_zero] using
        finWordEval_lt_fib_add_three_of_isValidCGWord hv⟩

/-- Figure 6 (`cgphinFig6DFA`) strictly differs from `cgSyncLanguage goldenBeatty`:
`[(1, 0), (0, 0), (1, 2)]` (`(4, 6)` with `⌊4 φ⌋ = 6 ≥ F_5`) is in `cgSyncLanguage goldenBeatty`
yet reaches non-accepting state `some 9` in `cgphinFig6DFA`. -/
theorem cgphinFig6DFA_ne_cgSyncLanguage :
    ([(1, 0), (0, 0), (1, 2)] : List (Fin 3 × Fin 3)) ∈ cgSyncLanguage goldenBeatty ∧
      ([(1, 0), (0, 0), (1, 2)] : List (Fin 3 × Fin 3)) ∉ cgphinFig6DFA.accepts ∧
      cgphinFig6DFA.accepts ≠ cgSyncLanguage goldenBeatty := by
  have hev : cgphinFig6DFA.eval [(1, 0), (0, 0), (1, 2)] = some 9 := by
    simp [DFA.eval, cgphinFig6DFA_start, cgphinFig6DFA_step, cgphinStep]
  have hout : ([(1, 0), (0, 0), (1, 2)] : List (Fin 3 × Fin 3)) ∉ cgphinFig6DFA.accepts := by
    rw [DFA.mem_accepts, cgphinFig6DFA_accept, hev]; simp
  refine ⟨?_, hout, fun h ↦ hout (h ▸ ?_)⟩ <;> (rw [← cgphinDFA_accepts_eq, DFA.mem_accepts,
    cgphinDFA_accept, show cgphinDFA.eval _ = some 9 from hev]; simp)

end Papers.arxiv_2502_18870
