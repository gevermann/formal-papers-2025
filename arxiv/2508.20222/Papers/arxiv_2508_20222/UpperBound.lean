module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivan Bortnovskyi, Michael Lucas, Steven J.
   Miller, Iana Vranesko, Ren Watson, Cameron White, "The Ordered Zeckendorf Game",
   arXiv:2508.20222, https://arxiv.org/abs/2508.20222. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.NumberTheory.Real.GoldenRatio
public import Papers.arxiv_2508_20222.Game

import PaperLib.NumberTheory.Additive.FibonacciPartition.Asymptotics

/-!
# The Ordered Zeckendorf Game: Refined Logarithmic Upper Bound

This module formalizes the refined upper bound on the maximal game length $M(n)$ of
Bortnovskyi, Lucas, Miller, Vranesko, Watson, and White (*The Ordered Zeckendorf Game*,
`arXiv:2508.20222`, Section 3).

The proof decomposes plays into switch and non-switch (merge and split) moves:
1. `HasStepCounts` tracks switch and non-switch move counts separately and is equivalent to
   `Play`.
2. A self-contained potential `splitMergePotential` bounds the total number of split and merge
   moves in any play from `initialState n` by `3 * n` (hence at most `3 * n + 1`).
3. A stone-manipulation potential `stonePotential` satisfies
   `stonePotential t + 4 * monovariant t ≤ stonePotential s + 4 * monovariant s` on all
   non-switch moves and drops `monovariant` by at least `1` (hence `4 * monovariant` by `4`) on
   every switch move, giving `stonePotential t + 4 * sw ≤ 2 * n * (n - 1)`.
4. Evaluating `stonePotential` at the terminal state `orderedZeckendorf n` yields an explicit
   `(1 / 8) * n * log_φ n` saving over `n ^ 2 / 2` up to a linear term `O(n)`, implying the
   asymptotic bound `M(n) ≤ n ^ 2 / 2 - (1 / 32) * n * log_φ n + o(n * log_φ n)` and the
   corresponding eventual inequality.

## Main declarations

- `Papers.arxiv_2508_20222.HasStepCounts`, `HasStepCounts.play`,
  `exists_hasStepCounts_iff_play`, `sumFib_eq_of_hasStepCounts`: switch vs non-switch play
  decomposition.
- `Papers.arxiv_2508_20222.splitMergePotential`, `splitMergePotential_initialState`,
  `nonSwitchCount_le`: self-contained `3 * n` upper bound on split and merge moves.
- `Papers.arxiv_2508_20222.stonePotential`, `stonePotential_initialState`,
  `four_mul_switchCount_add_stonePotential_le`: stone-manipulation potential and joint switch
  bound `stonePotential t + 4 * sw ≤ 2 * n * (n - 1)`.
- `Papers.arxiv_2508_20222.stonePotential_orderedZeckendorf_ge`,
  `maxGameLength_le_real_sub_one_eighth`, `maxGameLength_le_eventually`,
  `refined_upper_bound_termination`: terminal potential lower bound and refined upper bound on
  maximal game length.

## Source correspondence

- `finilized.tex` (up to `\end{document}` at line 602):
  - Theorem (`\label{thm:refined-upper-bound-termination}`, lines 268-273, proof lines 466-494):
    `HasStepCounts`, `nonSwitchCount_le` (self-contained proof of the `3n + 1` bound cited at
    line 491), `stonePotential`, `four_mul_switchCount_add_stonePotential_le`,
    `stonePotential_orderedZeckendorf_ge`, `maxGameLength_le_real_sub_one_eighth`,
    `maxGameLength_le_eventually`, `refined_upper_bound_termination`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2508_20222

open Nat List

/-! ### Switch and non-switch move decomposition -/

/-- An explicit sequence of legal moves from `s` to `t`, counting switch moves (`sw`) and
non-switch merge/split moves (`nsw`) separately. -/
inductive HasStepCounts : List ℕ → List ℕ → ℕ → ℕ → Prop
  | refl (s : List ℕ) : HasStepCounts s s 0 0
  | stepSwitch {s u t : List ℕ} {p sw nsw : ℕ} :
      StepAt .switch p s u → HasStepCounts u t sw nsw → HasStepCounts s t (sw + 1) nsw
  | stepNonSwitch {k : MoveKind} {s u t : List ℕ} {p sw nsw : ℕ} :
      k ≠ .switch → StepAt k p s u → HasStepCounts u t sw nsw →
        HasStepCounts s t sw (nsw + 1)

/-- Any `HasStepCounts` sequence produces a `Play` of total length `sw + nsw`. -/
theorem HasStepCounts.play {s t : List ℕ} {sw nsw : ℕ} (h : HasStepCounts s t sw nsw) :
    Play s t (sw + nsw) := by
  induction h with
  | refl s => exact Play.refl s
  | @stepSwitch s u t p sw nsw hstep _ ih =>
    rw [show sw + 1 + nsw = sw + nsw + 1 by omega]
    exact Play.step ⟨.switch, p, hstep⟩ ih
  | @stepNonSwitch k s u t p sw nsw _ hstep _ ih =>
    rw [show sw + (nsw + 1) = sw + nsw + 1 by omega]
    exact Play.step ⟨k, p, hstep⟩ ih

/-- A `Play` of length `len` exists from `s` to `t` if and only if there exist switch and
non-switch counts summing to `len` witnessed by `HasStepCounts`. -/
theorem exists_hasStepCounts_iff_play {s t : List ℕ} {len : ℕ} :
    (∃ sw nsw, sw + nsw = len ∧ HasStepCounts s t sw nsw) ↔ Play s t len := by
  constructor
  · rintro ⟨sw, nsw, rfl, h⟩
    exact h.play
  · intro h
    induction h with
    | refl s => exact ⟨0, 0, rfl, HasStepCounts.refl s⟩
    | @step s u t len hmove _ ih =>
      rcases ih with ⟨sw, nsw, hlen, hsc⟩
      rw [move_def] at hmove
      rcases hmove with ⟨k, p, hstep⟩
      by_cases hk : k = .switch
      · subst hk
        exact ⟨sw + 1, nsw, by omega, HasStepCounts.stepSwitch hstep hsc⟩
      · exact ⟨sw, nsw + 1, by omega, HasStepCounts.stepNonSwitch hk hstep hsc⟩

/-- Any `HasStepCounts` sequence preserves the total Fibonacci sum `sumFib`. -/
theorem sumFib_eq_of_hasStepCounts {s t : List ℕ} {sw nsw : ℕ}
    (h : HasStepCounts s t sw nsw) : sumFib t = sumFib s :=
  sumFib_eq_of_reflTransGen (play_iff_reflTransGen.mp ⟨sw + nsw, h.play⟩)

/-! ### Self-contained `3n` bound on split and merge moves -/

/-- Potential `3 * |s| + ∑_{i ∈ s, i ≥ 2} i` that is invariant under switches and strictly
decreases under every split or merge move. -/
def splitMergePotential (s : List ℕ) : ℕ :=
  3 * s.length + (s.map fun i ↦ if i ≤ 1 then 0 else i).sum

theorem splitMergePotential_def (s : List ℕ) :
    splitMergePotential s = 3 * s.length + (s.map fun i ↦ if i ≤ 1 then 0 else i).sum :=
  rfl

@[simp, grind =]
theorem splitMergePotential_nil : splitMergePotential [] = 0 := rfl

@[simp, grind =]
theorem splitMergePotential_cons (a : ℕ) (s : List ℕ) :
    splitMergePotential (a :: s) =
      3 + (if a ≤ 1 then 0 else a) + splitMergePotential s := by
  simp only [splitMergePotential, List.length_cons, List.map_cons, List.sum_cons]
  ring

@[simp, grind =]
theorem splitMergePotential_append (s₁ s₂ : List ℕ) :
    splitMergePotential (s₁ ++ s₂) = splitMergePotential s₁ + splitMergePotential s₂ := by
  simp only [splitMergePotential, List.length_append, List.map_append, List.sum_append]
  ring

@[simp]
theorem splitMergePotential_initialState (n : ℕ) :
    splitMergePotential (initialState n) = 3 * n := by
  simp [splitMergePotential_def, initialState_def]

/-- Switch moves leave `splitMergePotential` unchanged. -/
theorem splitMergePotential_eq_of_stepAt_switch {p : ℕ} {s t : List ℕ}
    (hstep : StepAt .switch p s t) :
    splitMergePotential t = splitMergePotential s := by
  rcases hstep with ⟨pre, post, i, j, -, -, -, rfl, rfl⟩
  simp only [splitMergePotential_append, splitMergePotential_cons, splitMergePotential_nil]
  ring

/-- Every non-switch (merge or split) move decreases `splitMergePotential` by at least `1`. -/
theorem splitMergePotential_add_one_le_of_stepAt {k : MoveKind} {p : ℕ} {s t : List ℕ}
    (hk : k ≠ .switch) (hstep : StepAt k p s t) :
    splitMergePotential t + 1 ≤ splitMergePotential s := by
  cases k with
  | merge =>
    rcases hstep with ⟨pre, post, i, hi, -, rfl, rfl⟩
    simp only [splitMergePotential_append, splitMergePotential_cons, splitMergePotential_nil]
    split_ifs <;> omega
  | mergeOnes =>
    rcases hstep with ⟨pre, post, -, rfl, rfl⟩
    simp only [splitMergePotential_append, splitMergePotential_cons, splitMergePotential_nil]
    split_ifs <;> omega
  | split =>
    rcases hstep with ⟨pre, post, i, hi, -, rfl, rfl⟩
    simp only [splitMergePotential_append, splitMergePotential_cons, splitMergePotential_nil]
    split_ifs <;> omega
  | splitTwos =>
    rcases hstep with ⟨pre, post, -, rfl, rfl⟩
    simp only [splitMergePotential_append, splitMergePotential_cons, splitMergePotential_nil]
    split_ifs <;> omega
  | switch => exact absurd rfl hk

/-- Along any play `s →* t`, the final `splitMergePotential` plus the non-switch move count is at
most the initial `splitMergePotential`. -/
theorem splitMergePotential_add_nonSwitchCount_le {s t : List ℕ} {sw nsw : ℕ}
    (h : HasStepCounts s t sw nsw) :
    splitMergePotential t + nsw ≤ splitMergePotential s := by
  induction h with
  | refl => simp
  | stepSwitch hstep _ ih =>
    rw [splitMergePotential_eq_of_stepAt_switch hstep] at ih
    exact ih
  | stepNonSwitch hk hstep _ ih =>
    have hdec := splitMergePotential_add_one_le_of_stepAt hk hstep
    omega

/-- Any play starting from `initialState n` performs at most `3 * n` non-switch (split and
merge) moves. -/
theorem nonSwitchCount_le {n : ℕ} {t : List ℕ} {sw nsw : ℕ}
    (h : HasStepCounts (initialState n) t sw nsw) : nsw ≤ 3 * n := by
  have h1 := splitMergePotential_add_nonSwitchCount_le h
  rw [splitMergePotential_initialState] at h1
  omega

/-! ### Stone-manipulation potential and joint switch bound -/

/-- Stone-manipulation potential `∑_{i ∈ s} (i - 1) F_i`. -/
def stonePotential (s : List ℕ) : ℕ :=
  (s.map fun i ↦ (i - 1) * paperFib i).sum

theorem stonePotential_def (s : List ℕ) :
    stonePotential s = (s.map fun i ↦ (i - 1) * paperFib i).sum :=
  rfl

@[simp, grind =]
theorem stonePotential_nil : stonePotential [] = 0 := rfl

@[simp, grind =]
theorem stonePotential_cons (a : ℕ) (s : List ℕ) :
    stonePotential (a :: s) = (a - 1) * paperFib a + stonePotential s := by
  simp [stonePotential]

@[simp, grind =]
theorem stonePotential_append (s₁ s₂ : List ℕ) :
    stonePotential (s₁ ++ s₂) = stonePotential s₁ + stonePotential s₂ := by
  simp [stonePotential]

@[simp]
theorem stonePotential_initialState (n : ℕ) : stonePotential (initialState n) = 0 := by
  simp [stonePotential_def, initialState_def]

/-- Switch moves preserve `stonePotential`. -/
theorem stonePotential_eq_of_stepAt_switch {p : ℕ} {s t : List ℕ}
    (hstep : StepAt .switch p s t) :
    stonePotential t = stonePotential s := by
  rcases hstep with ⟨pre, post, i, j, -, -, -, rfl, rfl⟩
  simp only [stonePotential_append, stonePotential_cons, stonePotential_nil]
  ring

private lemma paperFib_succ_le_two_mul {i : ℕ} (hi : 1 ≤ i) :
    paperFib (i + 1) ≤ 2 * paperFib i := by
  rcases eq_or_lt_of_le hi with rfl | hi2
  · simp
  · have hrec := paperFib_add_one hi2
    have hmono : paperFib (i - 1) ≤ paperFib i := paperFib_le_iff.mpr (by omega)
    omega

/-- Every legal move satisfies `stonePotential t + 4 * monovariant t ≤ stonePotential s + 4 *
monovariant s`. -/
theorem stonePotential_add_four_mul_monovariant_le_of_stepAt {k : MoveKind} {p : ℕ}
    {s t : List ℕ} (hstep : StepAt k p s t) :
    stonePotential t + 4 * monovariant t ≤ stonePotential s + 4 * monovariant s := by
  cases k with
  | merge =>
    rcases hstep with ⟨pre, post, i, hi, -, rfl, rfl⟩
    have hfib := paperFib_add_two hi
    have hle := paperFib_succ_le_two_mul hi
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hi
    simp only [stonePotential_append, stonePotential_cons, stonePotential_nil, monovariant_append,
      monovariant_cons, monovariant_nil, sumFib_append, sumFib_cons, sumFib_nil,
      List.length_cons, List.length_nil, add_zero, zero_add]
    have hm : m + 1 + 1 - 1 = m + 1 ∧ m + 1 + 2 - 1 = m + 2 ∧ m + 1 - 1 = m := by omega
    rw [hm.1, hm.2.1, hm.2.2]
    nlinarith
  | mergeOnes =>
    rcases hstep with ⟨pre, post, -, rfl, rfl⟩
    simp only [stonePotential_append, stonePotential_cons, stonePotential_nil, monovariant_append,
      monovariant_cons, monovariant_nil, sumFib_append, sumFib_cons, sumFib_nil,
      List.length_cons, List.length_nil, paperFib_one, paperFib_two, add_zero, zero_add]
    norm_num
    linarith
  | split =>
    rcases hstep with ⟨pre, post, i, hi, -, rfl, rfl⟩
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 3 ≤ i)
    have h1 := paperFib_add_one (i := m + 3) (by omega)
    have h2 := paperFib_add_one (i := m + 2) (by omega)
    have hle := paperFib_succ_le_two_mul (i := m + 2) (by omega)
    rw [show m + 3 - 1 = m + 2 by omega] at h1
    rw [show m + 2 + 1 = m + 3 by omega, show m + 2 - 1 = m + 1 by omega] at h2
    rw [show m + 2 + 1 = m + 3 by omega] at hle
    simp only [stonePotential_append, stonePotential_cons, stonePotential_nil, monovariant_append,
      monovariant_cons, monovariant_nil, sumFib_append, sumFib_cons, sumFib_nil,
      List.length_cons, List.length_nil, add_zero, zero_add]
    rw [show m + 3 - 2 = m + 1 by omega, show m + 1 - 1 = m by omega,
      show m + 3 + 1 - 1 = m + 3 by omega, show m + 3 - 1 = m + 2 by omega]
    nlinarith
  | splitTwos =>
    rcases hstep with ⟨pre, post, -, rfl, rfl⟩
    simp only [stonePotential_append, stonePotential_cons, stonePotential_nil, monovariant_append,
      monovariant_cons, monovariant_nil, sumFib_append, sumFib_cons, sumFib_nil,
      List.length_cons, List.length_nil, paperFib_one, paperFib_two, paperFib_three,
      add_zero, zero_add]
    norm_num
    linarith
  | switch =>
    have hsw := stonePotential_eq_of_stepAt_switch hstep
    have hlt := monovariant_lt_of_move ⟨.switch, p, hstep⟩
    omega

/-- Along any play `s →* t` with `sw` switch moves,
`stonePotential t + 4 * monovariant t + 4 * sw ≤ stonePotential s + 4 * monovariant s`. -/
theorem stonePotential_add_four_mul_monovariant_add_four_mul_switchCount_le
    {s t : List ℕ} {sw nsw : ℕ} (h : HasStepCounts s t sw nsw) :
    stonePotential t + 4 * monovariant t + 4 * sw ≤
      stonePotential s + 4 * monovariant s := by
  induction h with
  | refl => simp
  | @stepSwitch s u t p sw nsw hstep _ ih =>
    have hsw := stonePotential_eq_of_stepAt_switch hstep
    have hlt := monovariant_lt_of_move ⟨.switch, p, hstep⟩
    omega
  | stepNonSwitch _ hstep _ ih =>
    have hle := stonePotential_add_four_mul_monovariant_le_of_stepAt hstep
    omega

/-- Any play from `initialState n` to `t` with `sw` switch moves satisfies
`stonePotential t + 4 * sw ≤ 2 * n * (n - 1)`. -/
theorem four_mul_switchCount_add_stonePotential_le {n : ℕ} {t : List ℕ} {sw nsw : ℕ}
    (h : HasStepCounts (initialState n) t sw nsw) :
    stonePotential t + 4 * sw ≤ 2 * n * (n - 1) := by
  have hcomb := stonePotential_add_four_mul_monovariant_add_four_mul_switchCount_le h
  rw [stonePotential_initialState, zero_add] at hcomb
  have hsum : sumFib t = n := by
    simpa [sumFib_initialState] using sumFib_eq_of_hasStepCounts h
  have ht : n ≤ monovariant t := le_monovariant_of_sumFib_eq hsum
  have hinit : 2 * monovariant (initialState n) = n * (n + 1) := by
    rw [monovariant_initialState]
    exact Nat.mul_div_cancel' (Nat.even_mul_succ_self n).two_dvd
  cases n with
  | zero =>
    have h0 : monovariant (initialState 0) = 0 := by omega
    omega
  | succ m =>
    have h4 : 4 * monovariant (initialState (m + 1)) =
        2 * (m + 1) * m + 4 * (m + 1) := by
      have hmul : 2 * ((m + 1) * (m + 1 + 1)) = 2 * (m + 1) * m + 4 * (m + 1) := by ring
      linarith
    have hsub : m + 1 - 1 = m := by omega
    rw [hsub]
    omega

/-! ### Terminal potential lower bound and refined upper bound on `M(n)` -/

private lemma mem_le_sum_nat {l : List ℕ} {a : ℕ} (ha : a ∈ l) : a ≤ l.sum := by
  induction l with
  | nil => simp at ha
  | cons x xs ih =>
    simp only [List.mem_cons, List.sum_cons] at ha ⊢
    rcases ha with rfl | hmem
    · exact Nat.le_add_right _ _
    · exact (ih hmem).trans (Nat.le_add_left _ _)

/-- Lower bound on `stonePotential (orderedZeckendorf n)` for all `n ≥ 1`:
`((log ((n : ℝ) / 2) / log φ) - 1) * ((n : ℝ) / 2) ≤ stonePotential (orderedZeckendorf n)`. -/
theorem stonePotential_orderedZeckendorf_ge {n : ℕ} (hn : 1 ≤ n) :
    (Real.log ((n : ℝ) / 2) / Real.log Real.goldenRatio - 1) * ((n : ℝ) / 2) ≤
      (stonePotential (orderedZeckendorf n) : ℝ) := by
  let k : ℕ := Nat.greatestFib n
  let l : ℕ := k - 1
  have hk_mem : k ∈ n.zeckendorf := by
    rw [Nat.zeckendorf_of_pos hn]
    exact List.mem_cons_self
  have hk2 : 2 ≤ k := (Nat.isZeckendorfRep_zeckendorf n).two_le_of_mem hk_mem
  have hl1 : 1 ≤ l := by omega
  have hl_mem : l ∈ orderedZeckendorf n := by
    rw [orderedZeckendorf_def, List.mem_map]
    exact ⟨k, List.mem_reverse.mpr hk_mem, rfl⟩
  have hpot_nat : (l - 1) * paperFib l ≤ stonePotential (orderedZeckendorf n) := by
    rw [stonePotential_def]
    exact mem_le_sum_nat (List.mem_map.mpr ⟨l, hl_mem, rfl⟩)
  have hlt_fib : n < Nat.fib (k + 1) := by
    rw [← Nat.sum_zeckendorf_fib n]
    refine (Nat.isZeckendorfRep_zeckendorf n).sum_fib_lt ?_
    rw [Nat.zeckendorf_of_pos hn, List.cons_append, List.head?_cons]
    intro a ha
    simp only [Option.mem_some_iff] at ha
    subst ha
    exact Nat.lt_succ_self _
  have hfib_lt_two : n < 2 * paperFib l := by
    have hfl : paperFib (l + 1) = Nat.fib (k + 1) := by
      rw [paperFib_eq_fib (by omega : 1 ≤ l + 1), show l + 1 + 1 = k + 1 by omega]
    exact hlt_fib.trans_le (hfl ▸ paperFib_succ_le_two_mul hl1)
  have hfib_le_phi : (paperFib l : ℝ) ≤ Real.goldenRatio ^ l := by
    rw [paperFib_eq_fib hl1]
    simpa using PaperLib.Nat.fib_le_goldenRatio_pow_sub_one (n := l + 1) (by omega)
  have hn2_pos : (0 : ℝ) < (n : ℝ) / 2 := by positivity
  have hn2_lt_fib : (n : ℝ) / 2 < (paperFib l : ℝ) := by
    have hcast : (n : ℝ) < 2 * (paperFib l : ℝ) := by exact_mod_cast hfib_lt_two
    linarith
  have hn2_lt_phi : (n : ℝ) / 2 < Real.goldenRatio ^ l := hn2_lt_fib.trans_le hfib_le_phi
  have hlog_le : Real.log ((n : ℝ) / 2) ≤ (l : ℝ) * Real.log Real.goldenRatio := by
    simpa [Real.log_pow] using Real.log_le_log hn2_pos hn2_lt_phi.le
  have hlogφ : 0 < Real.log Real.goldenRatio := Real.log_pos Real.one_lt_goldenRatio
  have hl_ge : Real.log ((n : ℝ) / 2) / Real.log Real.goldenRatio ≤ (l : ℝ) :=
    (div_le_iff₀ hlogφ).mpr hlog_le
  have hl1_real : (1 : ℝ) ≤ (l : ℝ) := by exact_mod_cast hl1
  have hcast_sub : ((l - 1 : ℕ) : ℝ) = (l : ℝ) - 1 := by
    rw [Nat.cast_sub hl1, Nat.cast_one]
  have hpot_real : ((l : ℝ) - 1) * (paperFib l : ℝ) ≤
      (stonePotential (orderedZeckendorf n) : ℝ) := by
    rw [← hcast_sub]
    exact_mod_cast hpot_nat
  have h1 : (Real.log ((n : ℝ) / 2) / Real.log Real.goldenRatio - 1) * ((n : ℝ) / 2) ≤
      ((l : ℝ) - 1) * ((n : ℝ) / 2) :=
    mul_le_mul_of_nonneg_right (by linarith) hn2_pos.le
  have h2 : ((l : ℝ) - 1) * ((n : ℝ) / 2) ≤ ((l : ℝ) - 1) * (paperFib l : ℝ) :=
    mul_le_mul_of_nonneg_left hn2_lt_fib.le (by linarith)
  exact h1.trans (h2.trans hpot_real)

/-- Concrete finite upper bound on `M(n)` with a `-(1 / 8) * n * log_φ n` saving for every
`n : ℕ`. -/
theorem maxGameLength_le_real_sub_one_eighth (n : ℕ) :
    (maxGameLength n : ℝ) ≤
      (n : ℝ) ^ 2 / 2 -
        (1 / 8 : ℝ) * (n : ℝ) * (Real.log n / Real.log Real.goldenRatio) +
        (21 / 8 + Real.log 2 / (8 * Real.log Real.goldenRatio)) * (n : ℝ) := by
  cases n with
  | zero =>
    have h0 : maxGameLength 0 = 0 := by
      have h := maxGameLength_le 0
      omega
    simp [h0]
  | succ m =>
    have hn : 1 ≤ m + 1 := by omega
    obtain ⟨hplay, _⟩ := maxGameLength_characterization (m + 1)
    obtain ⟨sw, nsw, hlen, hsc⟩ := exists_hasStepCounts_iff_play.mpr hplay
    have hnsw : nsw ≤ 3 * (m + 1) := nonSwitchCount_le hsc
    have hsw : stonePotential (orderedZeckendorf (m + 1)) + 4 * sw ≤
        2 * (m + 1) * (m + 1 - 1) :=
      four_mul_switchCount_add_stonePotential_le hsc
    have hpot := stonePotential_orderedZeckendorf_ge hn
    have hsw_real : (stonePotential (orderedZeckendorf (m + 1)) : ℝ) + 4 * (sw : ℝ) ≤
        2 * ((m + 1 : ℕ) : ℝ) * (((m + 1 : ℕ) : ℝ) - 1) := by
      have hcast : ((m + 1 - 1 : ℕ) : ℝ) = ((m + 1 : ℕ) : ℝ) - 1 := by
        rw [Nat.cast_sub hn, Nat.cast_one]
      rw [← hcast]
      exact_mod_cast hsw
    have hnsw_real : (nsw : ℝ) ≤ 3 * ((m + 1 : ℕ) : ℝ) := by exact_mod_cast hnsw
    have hlen_real : (maxGameLength (m + 1) : ℝ) = (sw : ℝ) + (nsw : ℝ) := by
      exact_mod_cast hlen.symm
    have hlog_div : Real.log (((m + 1 : ℕ) : ℝ) / 2) / Real.log Real.goldenRatio =
        Real.log ((m + 1 : ℕ) : ℝ) / Real.log Real.goldenRatio -
          Real.log 2 / Real.log Real.goldenRatio := by
      rw [Real.log_div (by positivity) two_ne_zero, sub_div]
    rw [hlog_div] at hpot
    have hcomb : 4 * (maxGameLength (m + 1) : ℝ) ≤
        2 * ((m + 1 : ℕ) : ℝ) * (((m + 1 : ℕ) : ℝ) - 1) -
          (Real.log ((m + 1 : ℕ) : ℝ) / Real.log Real.goldenRatio -
            Real.log 2 / Real.log Real.goldenRatio - 1) * (((m + 1 : ℕ) : ℝ) / 2) +
          12 * ((m + 1 : ℕ) : ℝ) := by
      linarith
    have hid : 2 * ((m + 1 : ℕ) : ℝ) * (((m + 1 : ℕ) : ℝ) - 1) -
          (Real.log ((m + 1 : ℕ) : ℝ) / Real.log Real.goldenRatio -
            Real.log 2 / Real.log Real.goldenRatio - 1) * (((m + 1 : ℕ) : ℝ) / 2) +
          12 * ((m + 1 : ℕ) : ℝ) =
        4 * (((m + 1 : ℕ) : ℝ) ^ 2 / 2 -
          (1 / 8 : ℝ) * ((m + 1 : ℕ) : ℝ) *
            (Real.log ((m + 1 : ℕ) : ℝ) / Real.log Real.goldenRatio) +
          (21 / 8 + Real.log 2 / (8 * Real.log Real.goldenRatio)) * ((m + 1 : ℕ) : ℝ)) := by
      ring
    linarith

/-- For all sufficiently large `n`, `M(n) ≤ n ^ 2 / 2 - (1 / 32) * n * log_φ n`. -/
theorem maxGameLength_le_eventually :
    ∀ᶠ n : ℕ in Filter.atTop, (maxGameLength n : ℝ) ≤
      (n : ℝ) ^ 2 / 2 - (1 / 32 : ℝ) * (n : ℝ) * (Real.log n / Real.log Real.goldenRatio) := by
  let C : ℝ := 21 / 8 + Real.log 2 / (8 * Real.log Real.goldenRatio)
  have hC : C = 21 / 8 + Real.log 2 / (8 * Real.log Real.goldenRatio) := rfl
  have hlogφ : 0 < Real.log Real.goldenRatio := Real.log_pos Real.one_lt_goldenRatio
  have hlog_ev : ∀ᶠ n : ℕ in Filter.atTop,
      (32 / 3 : ℝ) * Real.log Real.goldenRatio * C ≤ Real.log (n : ℝ) :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop _
  filter_upwards [hlog_ev] with n hn
  have hbound := maxGameLength_le_real_sub_one_eighth n
  rw [← hC] at hbound
  have hC_le : C ≤ (3 / 32 : ℝ) * (Real.log (n : ℝ) / Real.log Real.goldenRatio) := by
    have hdiv : (32 / 3 : ℝ) * C ≤ Real.log (n : ℝ) / Real.log Real.goldenRatio := by
      rw [le_div_iff₀ hlogφ]
      linarith
    linarith
  have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have hmul : C * (n : ℝ) ≤
      (3 / 32 : ℝ) * (n : ℝ) * (Real.log (n : ℝ) / Real.log Real.goldenRatio) := by
    calc
      C * (n : ℝ) ≤
          ((3 / 32 : ℝ) * (Real.log (n : ℝ) / Real.log Real.goldenRatio)) * (n : ℝ) :=
        mul_le_mul_of_nonneg_right hC_le hn0
      _ = (3 / 32 : ℝ) * (n : ℝ) * (Real.log (n : ℝ) / Real.log Real.goldenRatio) := by ring
  linarith

/-- The maximal game length satisfies
`M(n) ≤ n ^ 2 / 2 - (1 / 32) * n * log_φ n + o(n * log_φ n)` as `n → ∞`. -/
theorem refined_upper_bound_termination :
    ∃ err : ℕ → ℝ,
      err =o[Filter.atTop] (fun n ↦ (n : ℝ) * (Real.log n / Real.log Real.goldenRatio)) ∧
      ∀ n : ℕ, (maxGameLength n : ℝ) ≤
        (n : ℝ) ^ 2 / 2 - (1 / 32 : ℝ) * (n : ℝ) * (Real.log n / Real.log Real.goldenRatio) +
          err n := by
  let C : ℝ := 21 / 8 + Real.log 2 / (8 * Real.log Real.goldenRatio)
  have hC : C = 21 / 8 + Real.log 2 / (8 * Real.log Real.goldenRatio) := rfl
  refine ⟨fun n ↦ C * (n : ℝ), ?_, fun n ↦ ?_⟩
  · rw [Asymptotics.isLittleO_iff]
    intro c hc
    have hlogφ : 0 < Real.log Real.goldenRatio := Real.log_pos Real.one_lt_goldenRatio
    have hlog_ev : ∀ᶠ n : ℕ in Filter.atTop,
        |C| * Real.log Real.goldenRatio / c ≤ Real.log (n : ℝ) :=
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop _
    filter_upwards [hlog_ev] with n hn
    have hC_le : |C| ≤ c * (Real.log (n : ℝ) / Real.log Real.goldenRatio) := by
      have h1 : |C| * Real.log Real.goldenRatio ≤ c * Real.log (n : ℝ) := by
        linarith [(div_le_iff₀ hc).mp hn]
      rw [← mul_div_assoc, le_div_iff₀ hlogφ]
      exact h1
    have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    have hlogn : 0 ≤ Real.log (n : ℝ) / Real.log Real.goldenRatio :=
      div_nonneg (Real.log_natCast_nonneg n) hlogφ.le
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hn0, Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg hn0 hlogn)]
    calc
      |C| * (n : ℝ) ≤ (c * (Real.log (n : ℝ) / Real.log Real.goldenRatio)) * (n : ℝ) :=
        mul_le_mul_of_nonneg_right hC_le hn0
      _ = c * ((n : ℝ) * (Real.log (n : ℝ) / Real.log Real.goldenRatio)) := by ring
  · have hbound := maxGameLength_le_real_sub_one_eighth n
    rw [← hC] at hbound
    have hlogφ : 0 < Real.log Real.goldenRatio := Real.log_pos Real.one_lt_goldenRatio
    have hterm : 0 ≤ (n : ℝ) * (Real.log (n : ℝ) / Real.log Real.goldenRatio) :=
      mul_nonneg (Nat.cast_nonneg n) (div_nonneg (Real.log_natCast_nonneg n) hlogφ.le)
    dsimp only
    linarith

end Papers.arxiv_2508_20222
