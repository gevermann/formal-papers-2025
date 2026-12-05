module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stanislav Volkov, Magnus Wiktorsson, "First
   to reach $n$ game", arXiv:2506.08782 (v4), https://arxiv.org/abs/2506.08782v4. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Percolation.BernoulliProduct
public import Mathlib.Data.Nat.Choose.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Card

/-!
# Core Definitions and Exact Path Probabilities for the First-to-Reach-$n$ Game

This module formalizes the mathematical setup, stopping time, outcome random variables, and
exact finite-path probability mass functions from Section 1 of Volkov and Wiktorsson,
*First to reach $n$ game* (`arXiv:2506.08782v4`).

## Main declarations

- `Papers.arxiv_2506_08782.GamePath`: sample space $\Omega_n = \{0, 1\}^{2n - 1}$ of round
  outcomes (`true` for a Player 1 round win, `false` for a Player 2 round win).
- `Papers.arxiv_2506_08782.roundMeasure`, `Papers.arxiv_2506_08782.constRoundMeasure`:
  inhomogeneous and homogeneous Bernoulli product probability measures on `GamePath n`.
- `Papers.arxiv_2506_08782.wins1Before`, `Papers.arxiv_2506_08782.wins2Before`,
  `Papers.arxiv_2506_08782.winDiff`: cumulative round wins and score difference $X_k$.
- `Papers.arxiv_2506_08782.stoppingRound`: stopping round $\tau$ at which one player first
  accumulates $n$ round wins.
- `Papers.arxiv_2506_08782.player1Wins`, `Papers.arxiv_2506_08782.player2Wins`,
  `Papers.arxiv_2506_08782.opponentWins`, `Papers.arxiv_2506_08782.netProfit`: match winner
  predicates, loser's win count $W_{n,p}$, and Player 1's net profit $Z_{n,p}$.
- `Papers.arxiv_2506_08782.constRoundMeasure_real_player1Wins_and_opponentWins`,
  `Papers.arxiv_2506_08782.constRoundMeasure_real_player2Wins_and_opponentWins`,
  `Papers.arxiv_2506_08782.constRoundMeasure_real_opponentWins`,
  `Papers.arxiv_2506_08782.sum_choose_mul_pow_add_pow_eq_one`,
  `Papers.arxiv_2506_08782.expected_netProfit_eq_sum`: exact path-counting PMFs and the
  binomial sum formula for $\mathbb{E}[Z_{n,p}]$.

## Axioms

All results in this module are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

public section

namespace Papers.arxiv_2506_08782

open MeasureTheory ProbabilityTheory
open scoped BigOperators

/-! ### Sample space and Bernoulli round product measures -/

section MeasureSetup

/-- Sample space of round outcomes for a first-to-reach-$n$ match of at most $2n - 1$ rounds:
`true` denotes a win by Player 1 and `false` denotes a win by Player 2. -/
abbrev GamePath (n : ℕ) : Type := Fin (2 * n - 1) → Bool

/-- Inhomogeneous Bernoulli product probability measure on `GamePath n` in which Player 1 wins
round $i$ with probability clamped from `p i` to $[0, 1]$. -/
@[expose] noncomputable def roundMeasure (p : ℕ → ℝ) (n : ℕ) : Measure (GamePath n) :=
  bernoulliProdMeasure (fun i : Fin (2 * n - 1) ↦ Set.projIcc 0 1 zero_le_one (p i.val))

/-- Definitional expansion of `roundMeasure`. -/
theorem roundMeasure_def (p : ℕ → ℝ) (n : ℕ) :
    roundMeasure p n =
      bernoulliProdMeasure (fun i : Fin (2 * n - 1) ↦ Set.projIcc 0 1 zero_le_one (p i.val)) :=
  rfl

/-- `roundMeasure p n` is a probability measure. -/
instance instIsProbabilityMeasureRoundMeasure (p : ℕ → ℝ) (n : ℕ) :
    IsProbabilityMeasure (roundMeasure p n) := by
  rw [roundMeasure_def]; infer_instance

/-- Homogeneous Bernoulli product probability measure on `GamePath n` with constant round win
probability $p \in [0, 1]$ for Player 1. -/
@[expose] noncomputable def constRoundMeasure (p : ℝ) (n : ℕ) : Measure (GamePath n) :=
  roundMeasure (fun _ ↦ p) n

/-- Definitional expansion of `constRoundMeasure`. -/
theorem constRoundMeasure_def (p : ℝ) (n : ℕ) :
    constRoundMeasure p n = roundMeasure (fun _ ↦ p) n := rfl

/-- `constRoundMeasure p n` is a probability measure. -/
instance instIsProbabilityMeasureConstRoundMeasure (p : ℝ) (n : ℕ) :
    IsProbabilityMeasure (constRoundMeasure p n) := by
  rw [constRoundMeasure_def]; infer_instance

/-- Under `constRoundMeasure p n` with $p \in [0, 1]$, every sample path $\omega$ has probability
$p^{N_1(\omega)} (1 - p)^{N_2(\omega)}$. -/
theorem constRoundMeasure_singleton {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (n : ℕ)
    (ω : GamePath n) :
    (constRoundMeasure p n).real {ω} =
      p ^ (Finset.univ.filter (fun i ↦ ω i = true)).card *
        (1 - p) ^ (Finset.univ.filter (fun i ↦ ω i = false)).card := by
  rw [constRoundMeasure_def, roundMeasure_def, bernoulliProdMeasure_real_singleton]
  have hp : ((Set.projIcc 0 1 zero_le_one p : unitInterval) : ℝ) = p :=
    congrArg Subtype.val (Set.projIcc_of_mem zero_le_one ⟨hp0, hp1⟩)
  simp_rw [hp]
  have hprod :
      (∏ i : Fin (2 * n - 1), if ω i then p else 1 - p) =
        (∏ i ∈ Finset.univ.filter (fun i : Fin (2 * n - 1) ↦ ω i = true), p) *
          (∏ i ∈ Finset.univ.filter (fun i : Fin (2 * n - 1) ↦ ¬(ω i = true)), (1 - p)) := by
    simpa using (Finset.prod_ite (s := (Finset.univ : Finset (Fin (2 * n - 1))))
      (p := fun i ↦ ω i = true) (f := fun _ ↦ p) (g := fun _ ↦ 1 - p))
  rw [hprod, Finset.prod_const, Finset.prod_const]
  have hfalse :
      Finset.univ.filter (fun i : Fin (2 * n - 1) ↦ ¬(ω i = true)) =
        Finset.univ.filter (fun i : Fin (2 * n - 1) ↦ ω i = false) := by
    ext i; simp
  rw [hfalse]

/-- Finite-set probability formula under `constRoundMeasure p n` for $p \in [0, 1]$. -/
theorem constRoundMeasure_real_apply_finset {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (n : ℕ)
    (A : Finset (GamePath n)) :
    (constRoundMeasure p n).real (A : Set (GamePath n)) =
      ∑ ω ∈ A,
        p ^ (Finset.univ.filter (fun i ↦ ω i = true)).card *
          (1 - p) ^ (Finset.univ.filter (fun i ↦ ω i = false)).card := by
  have hU : (A : Set (GamePath n)) = ⋃ ω ∈ A, ({ω} : Set (GamePath n)) := by ext ω; simp
  rw [hU, measureReal_biUnion_finset
    (fun ω _ ω' _ hne ↦ Set.disjoint_singleton.mpr hne) (fun ω _ ↦ measurableSet_singleton ω)]
  exact Finset.sum_congr rfl fun ω _ ↦ constRoundMeasure_singleton hp0 hp1 n ω

/-- Expectation formula over `GamePath n` with respect to `constRoundMeasure p n`. -/
theorem integral_constRoundMeasure (p : ℝ) (n : ℕ) (f : GamePath n → ℝ) :
    ∫ ω, f ω ∂constRoundMeasure p n =
      ∑ ω : GamePath n, (constRoundMeasure p n).real {ω} * f ω := by
  rw [constRoundMeasure_def, roundMeasure_def, integral_bernoulliProdMeasure_fintype, tsum_fintype]
  refine Finset.sum_congr rfl fun ω _ ↦ ?_
  rw [bernoulliProdMeasure_real_singleton]

end MeasureSetup

/-! ### Cumulative round wins and score difference -/

section CumulativeWins

/-- Number of rounds strictly before index `k` (i.e. among rounds `0, ..., k - 1`) won by
Player 1 along path `ω`. -/
@[expose] def wins1Before {n : ℕ} (ω : GamePath n) (k : ℕ) : ℕ :=
  ((Finset.univ : Finset (Fin (2 * n - 1))).filter (fun i ↦ i.val < k ∧ ω i = true)).card

/-- Number of rounds strictly before index `k` (i.e. among rounds `0, ..., k - 1`) won by
Player 2 along path `ω`. -/
@[expose] def wins2Before {n : ℕ} (ω : GamePath n) (k : ℕ) : ℕ :=
  ((Finset.univ : Finset (Fin (2 * n - 1))).filter (fun i ↦ i.val < k ∧ ω i = false)).card

/-- Score difference $X_k$ between Player 1 and Player 2 after the first `k` rounds. -/
@[expose] def winDiff {n : ℕ} (ω : GamePath n) (k : ℕ) : ℤ :=
  (wins1Before ω k : ℤ) - (wins2Before ω k : ℤ)

/-- Definitional expansion of `wins1Before`. -/
theorem wins1Before_def {n : ℕ} (ω : GamePath n) (k : ℕ) :
    wins1Before ω k =
      ((Finset.univ : Finset (Fin (2 * n - 1))).filter (fun i ↦ i.val < k ∧ ω i = true)).card :=
  rfl

/-- Definitional expansion of `wins2Before`. -/
theorem wins2Before_def {n : ℕ} (ω : GamePath n) (k : ℕ) :
    wins2Before ω k =
      ((Finset.univ : Finset (Fin (2 * n - 1))).filter (fun i ↦ i.val < k ∧ ω i = false)).card :=
  rfl

/-- Definitional expansion of `winDiff`. -/
theorem winDiff_def {n : ℕ} (ω : GamePath n) (k : ℕ) :
    winDiff ω k = (wins1Before ω k : ℤ) - (wins2Before ω k : ℤ) := rfl

/-- Before round `0`, Player 1 has zero wins. -/
@[simp]
theorem wins1Before_zero {n : ℕ} (ω : GamePath n) : wins1Before ω 0 = 0 := by
  simp [wins1Before_def]

/-- Before round `0`, Player 2 has zero wins. -/
@[simp]
theorem wins2Before_zero {n : ℕ} (ω : GamePath n) : wins2Before ω 0 = 0 := by
  simp [wins2Before_def]

/-- Before round `0`, the score difference $X_0$ is zero. -/
@[simp]
theorem winDiff_zero {n : ℕ} (ω : GamePath n) : winDiff ω 0 = 0 := by
  simp [winDiff_def]

private lemma card_filter_bool_partition {α : Type*} (s : Finset α) (p : α → Bool) :
    (s.filter (fun x ↦ p x = true)).card + (s.filter (fun x ↦ p x = false)).card = s.card := by
  classical
  rw [← Finset.card_union_of_disjoint]
  · congr 1
    ext x
    cases h : p x <;> simp [h]
  · rw [Finset.disjoint_filter]
    intro x _ h1 h2
    simp [h1] at h2

private lemma card_filter_lt_fin (m k : ℕ) :
    ((Finset.univ : Finset (Fin m)).filter (fun i ↦ i.val < k)).card = min k m := by
  have hbij :
      ((Finset.univ : Finset (Fin m)).filter (fun i ↦ i.val < k)).card =
        (Finset.range (min k m)).card := by
    refine Finset.card_bij (fun i _ ↦ i.val) ?_ ?_ ?_
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      simp [hi, i.isLt]
    · intro i₁ _ i₂ _ h
      exact Fin.ext h
    · intro x hx
      simp only [Finset.mem_range, lt_min_iff] at hx
      exact ⟨⟨x, hx.2⟩, by simp [hx.1], rfl⟩
  rw [hbij, Finset.card_range]

/-- The total number of wins accumulated by both players before round `k` equals
`min k (2 * n - 1)`. -/
theorem wins1Before_add_wins2Before {n : ℕ} (ω : GamePath n) (k : ℕ) :
    wins1Before ω k + wins2Before ω k = min k (2 * n - 1) := by
  rw [wins1Before_def, wins2Before_def]
  let S := (Finset.univ : Finset (Fin (2 * n - 1))).filter (fun i ↦ i.val < k)
  have h1 :
      (Finset.univ : Finset (Fin (2 * n - 1))).filter (fun i ↦ i.val < k ∧ ω i = true) =
        S.filter (fun i ↦ ω i = true) := by
    ext i; simp [S]
  have h2 :
      (Finset.univ : Finset (Fin (2 * n - 1))).filter (fun i ↦ i.val < k ∧ ω i = false) =
        S.filter (fun i ↦ ω i = false) := by
    ext i; simp [S]
  rw [h1, h2, card_filter_bool_partition]
  exact card_filter_lt_fin (2 * n - 1) k

/-- One-step recurrence for `wins1Before`. -/
theorem wins1Before_succ {n : ℕ} (ω : GamePath n) (k : ℕ) :
    wins1Before ω (k + 1) =
      wins1Before ω k + if hk : k < 2 * n - 1 then if ω ⟨k, hk⟩ = true then 1 else 0 else 0 := by
  rw [wins1Before_def, wins1Before_def]
  have hsplit :
      (Finset.univ : Finset (Fin (2 * n - 1))).filter (fun i ↦ i.val < k + 1 ∧ ω i = true) =
        ((Finset.univ : Finset (Fin (2 * n - 1))).filter (fun i ↦ i.val < k ∧ ω i = true)) ∪
          ((Finset.univ : Finset (Fin (2 * n - 1))).filter (fun i ↦ i.val = k ∧ ω i = true)) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
      Nat.lt_succ_iff_lt_or_eq, or_and_right]
  rw [hsplit, Finset.card_union_of_disjoint]
  · congr 1
    split_ifs with hk hω
    · have hsing :
          (Finset.univ : Finset (Fin (2 * n - 1))).filter (fun i ↦ i.val = k ∧ ω i = true) =
            {⟨k, hk⟩} := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        exact ⟨fun ⟨hi, _⟩ ↦ Fin.ext hi, fun h ↦ h ▸ ⟨rfl, hω⟩⟩
      rw [hsing, Finset.card_singleton]
    · have hemp :
          (Finset.univ : Finset (Fin (2 * n - 1))).filter (fun i ↦ i.val = k ∧ ω i = true) = ∅ := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false,
          not_and]
        intro hi htrue
        exact hω ((Fin.ext hi : i = ⟨k, hk⟩) ▸ htrue)
      rw [hemp, Finset.card_empty]
    · have hemp :
          (Finset.univ : Finset (Fin (2 * n - 1))).filter (fun i ↦ i.val = k ∧ ω i = true) = ∅ := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false,
          not_and]
        intro hi; omega
      rw [hemp, Finset.card_empty]
  · rw [Finset.disjoint_filter]
    intro i _ h1 h2; omega

/-- One-step recurrence for `wins2Before`. -/
theorem wins2Before_succ {n : ℕ} (ω : GamePath n) (k : ℕ) :
    wins2Before ω (k + 1) =
      wins2Before ω k + if hk : k < 2 * n - 1 then if ω ⟨k, hk⟩ = false then 1 else 0 else 0 := by
  rw [wins2Before_def, wins2Before_def]
  have hsplit :
      (Finset.univ : Finset (Fin (2 * n - 1))).filter (fun i ↦ i.val < k + 1 ∧ ω i = false) =
        ((Finset.univ : Finset (Fin (2 * n - 1))).filter (fun i ↦ i.val < k ∧ ω i = false)) ∪
          ((Finset.univ : Finset (Fin (2 * n - 1))).filter (fun i ↦ i.val = k ∧ ω i = false)) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
      Nat.lt_succ_iff_lt_or_eq, or_and_right]
  rw [hsplit, Finset.card_union_of_disjoint]
  · congr 1
    split_ifs with hk hω
    · have hsing :
          (Finset.univ : Finset (Fin (2 * n - 1))).filter (fun i ↦ i.val = k ∧ ω i = false) =
            {⟨k, hk⟩} := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        exact ⟨fun ⟨hi, _⟩ ↦ Fin.ext hi, fun h ↦ h ▸ ⟨rfl, hω⟩⟩
      rw [hsing, Finset.card_singleton]
    · have hemp :
          (Finset.univ : Finset (Fin (2 * n - 1))).filter (fun i ↦ i.val = k ∧ ω i = false) =
            ∅ := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false,
          not_and]
        intro hi hfalse
        exact hω ((Fin.ext hi : i = ⟨k, hk⟩) ▸ hfalse)
      rw [hemp, Finset.card_empty]
    · have hemp :
          (Finset.univ : Finset (Fin (2 * n - 1))).filter (fun i ↦ i.val = k ∧ ω i = false) =
            ∅ := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false,
          not_and]
        intro hi; omega
      rw [hemp, Finset.card_empty]
  · rw [Finset.disjoint_filter]
    intro i _ h1 h2; omega

/-- `wins1Before ω` is monotone in the round index. -/
theorem wins1Before_mono {n : ℕ} (ω : GamePath n) : Monotone (wins1Before ω) := by
  refine monotone_nat_of_le_succ fun k ↦ ?_
  rw [wins1Before_succ]
  exact Nat.le_add_right _ _

/-- `wins2Before ω` is monotone in the round index. -/
theorem wins2Before_mono {n : ℕ} (ω : GamePath n) : Monotone (wins2Before ω) := by
  refine monotone_nat_of_le_succ fun k ↦ ?_
  rw [wins2Before_succ]
  exact Nat.le_add_right _ _

/-- Each round increases `wins1Before ω` by at most `1`. -/
theorem wins1Before_le_succ {n : ℕ} (ω : GamePath n) (k : ℕ) :
    wins1Before ω (k + 1) ≤ wins1Before ω k + 1 := by
  rw [wins1Before_succ]
  split_ifs <;> omega

/-- Each round increases `wins2Before ω` by at most `1`. -/
theorem wins2Before_le_succ {n : ℕ} (ω : GamePath n) (k : ℕ) :
    wins2Before ω (k + 1) ≤ wins2Before ω k + 1 := by
  rw [wins2Before_succ]
  split_ifs <;> omega

/-- One-step increment of the score difference $X_{k + 1} - X_k$ for $k < 2n - 1$. -/
theorem winDiff_succ {n : ℕ} (ω : GamePath n) {k : ℕ} (hk : k < 2 * n - 1) :
    winDiff ω (k + 1) = winDiff ω k + if ω ⟨k, hk⟩ = true then 1 else -1 := by
  rw [winDiff_def, winDiff_def, wins1Before_succ, wins2Before_succ, dite_eq_left hk,
    dite_eq_left hk]
  cases ω ⟨k, hk⟩ <;> simp <;> omega

end CumulativeWins

/-! ### Stopping round -/

section StoppingRound

private lemma exists_eq_of_le_step_one {f : ℕ → ℕ} (h0 : f 0 = 0)
    (hstep : ∀ k, f (k + 1) ≤ f k + 1) {m target : ℕ} (hm : target ≤ f m) :
    ∃ k ≤ m, f k = target := by
  induction m with
  | zero =>
    rw [h0] at hm
    exact ⟨0, le_rfl, by omega⟩
  | succ m ih =>
    by_cases hle : target ≤ f m
    · obtain ⟨k, hkm, hfk⟩ := ih hle
      exact ⟨k, Nat.le_succ_of_le hkm, hfk⟩
    · have hstepm := hstep m
      exact ⟨m + 1, le_rfl, by omega⟩

/-- For $n \ge 1$, some round $k \le 2n - 1$ satisfies $W_1(k) = n$ or $W_2(k) = n$. -/
lemma exists_wins_eq_target_le {n : ℕ} (hn : 1 ≤ n) (ω : GamePath n) :
    ∃ k ≤ 2 * n - 1, wins1Before ω k = n ∨ wins2Before ω k = n := by
  have hsum := wins1Before_add_wins2Before ω (2 * n - 1)
  rw [min_self] at hsum
  have hor : n ≤ wins1Before ω (2 * n - 1) ∨ n ≤ wins2Before ω (2 * n - 1) := by omega
  rcases hor with h1 | h2
  · obtain ⟨k, hk, hfk⟩ :=
      exists_eq_of_le_step_one (wins1Before_zero ω) (wins1Before_le_succ ω) h1
    exact ⟨k, hk, Or.inl hfk⟩
  · obtain ⟨k, hk, hfk⟩ :=
      exists_eq_of_le_step_one (wins2Before_zero ω) (wins2Before_le_succ ω) h2
    exact ⟨k, hk, Or.inr hfk⟩

/-- For $n \ge 1$, there exists a round $k$ at which one player has won $n$ rounds. -/
lemma exists_wins_eq_target {n : ℕ} (hn : 1 ≤ n) (ω : GamePath n) :
    ∃ k, wins1Before ω k = n ∨ wins2Before ω k = n := by
  obtain ⟨k, _, hk⟩ := exists_wins_eq_target_le hn ω
  exact ⟨k, hk⟩

/-- Stopping round $\tau$: the first round $k \le 2n - 1$ at which either player has won $n$
rounds (returning $0$ in the degenerate case $n = 0$). -/
@[expose] def stoppingRound (n : ℕ) (ω : GamePath n) : ℕ :=
  if hn : 1 ≤ n then
    Nat.find (exists_wins_eq_target hn ω)
  else 0

/-- Definitional expansion of `stoppingRound`. -/
theorem stoppingRound_def (n : ℕ) (ω : GamePath n) :
    stoppingRound n ω =
      if hn : 1 ≤ n then Nat.find (exists_wins_eq_target hn ω) else 0 :=
  rfl

/-- At `stoppingRound n ω` (for $n \ge 1$), at least one player has won $n$ rounds. -/
theorem wins1Before_or_wins2Before_stoppingRound {n : ℕ} (hn : 1 ≤ n) (ω : GamePath n) :
    wins1Before ω (stoppingRound n ω) = n ∨ wins2Before ω (stoppingRound n ω) = n := by
  simp only [stoppingRound, dite_eq_left hn]
  exact Nat.find_spec (exists_wins_eq_target hn ω)

/-- The match terminates in at most $2n - 1$ rounds: `stoppingRound n ω ≤ 2 * n - 1`. -/
theorem stoppingRound_le {n : ℕ} (hn : 1 ≤ n) (ω : GamePath n) :
    stoppingRound n ω ≤ 2 * n - 1 := by
  simp only [stoppingRound, dite_eq_left hn]
  obtain ⟨k, hkle, hk⟩ := exists_wins_eq_target_le hn ω
  exact le_trans (Nat.find_min' (exists_wins_eq_target hn ω) hk) hkle

/-- The match takes at least $n$ rounds: `n ≤ stoppingRound n ω`. -/
theorem ge_stoppingRound {n : ℕ} (hn : 1 ≤ n) (ω : GamePath n) :
    n ≤ stoppingRound n ω := by
  have hsum := wins1Before_add_wins2Before ω (stoppingRound n ω)
  rw [min_eq_left (stoppingRound_le hn ω)] at hsum
  rcases wins1Before_or_wins2Before_stoppingRound hn ω with h1 | h2 <;> omega

/-- Strictly before `stoppingRound n ω`, Player 1 has strictly fewer than $n$ wins. -/
theorem wins1Before_lt_of_lt_stoppingRound {n : ℕ} (hn : 1 ≤ n) (ω : GamePath n) {k : ℕ}
    (hk : k < stoppingRound n ω) :
    wins1Before ω k < n := by
  have hk' : k < Nat.find (exists_wins_eq_target hn ω) := by
    simpa [stoppingRound, dite_eq_left hn] using hk
  have hne : wins1Before ω k ≠ n := fun heq ↦
    Nat.find_min (exists_wins_eq_target hn ω) hk' (Or.inl heq)
  by_contra hnot
  push Not at hnot
  obtain ⟨k₀, hk₀k, hk₀⟩ :=
    exists_eq_of_le_step_one (wins1Before_zero ω) (wins1Before_le_succ ω) hnot
  rcases lt_or_eq_of_le hk₀k with hlt | rfl
  · exact Nat.find_min (exists_wins_eq_target hn ω) (lt_trans hlt hk') (Or.inl hk₀)
  · exact hne hk₀

/-- Strictly before `stoppingRound n ω`, Player 2 has strictly fewer than $n$ wins. -/
theorem wins2Before_lt_of_lt_stoppingRound {n : ℕ} (hn : 1 ≤ n) (ω : GamePath n) {k : ℕ}
    (hk : k < stoppingRound n ω) :
    wins2Before ω k < n := by
  have hk' : k < Nat.find (exists_wins_eq_target hn ω) := by
    simpa [stoppingRound, dite_eq_left hn] using hk
  have hne : wins2Before ω k ≠ n := fun heq ↦
    Nat.find_min (exists_wins_eq_target hn ω) hk' (Or.inr heq)
  by_contra hnot
  push Not at hnot
  obtain ⟨k₀, hk₀k, hk₀⟩ :=
    exists_eq_of_le_step_one (wins2Before_zero ω) (wins2Before_le_succ ω) hnot
  rcases lt_or_eq_of_le hk₀k with hlt | rfl
  · exact Nat.find_min (exists_wins_eq_target hn ω) (lt_trans hlt hk') (Or.inr hk₀)
  · exact hne hk₀

/-- At `stoppingRound n ω`, Player 1 has at most $n$ wins. -/
theorem wins1Before_stoppingRound_le {n : ℕ} (hn : 1 ≤ n) (ω : GamePath n) :
    wins1Before ω (stoppingRound n ω) ≤ n := by
  rcases Nat.eq_zero_or_pos (stoppingRound n ω) with h0 | hpos
  · rw [h0, wins1Before_zero]; exact Nat.zero_le n
  · have hprev := wins1Before_lt_of_lt_stoppingRound hn ω (Nat.sub_lt hpos Nat.one_pos)
    have hstep := wins1Before_le_succ ω (stoppingRound n ω - 1)
    rw [Nat.sub_add_cancel hpos] at hstep
    omega

/-- At `stoppingRound n ω`, Player 2 has at most $n$ wins. -/
theorem wins2Before_stoppingRound_le {n : ℕ} (hn : 1 ≤ n) (ω : GamePath n) :
    wins2Before ω (stoppingRound n ω) ≤ n := by
  rcases Nat.eq_zero_or_pos (stoppingRound n ω) with h0 | hpos
  · rw [h0, wins2Before_zero]; exact Nat.zero_le n
  · have hprev := wins2Before_lt_of_lt_stoppingRound hn ω (Nat.sub_lt hpos Nat.one_pos)
    have hstep := wins2Before_le_succ ω (stoppingRound n ω - 1)
    rw [Nat.sub_add_cancel hpos] at hstep
    omega

end StoppingRound

/-! ### Match winner, loser's wins $W_{n,p}$, and net profit $Z_{n,p}$ -/

section MatchOutcome

/-- Event that Player 1 is the first to reach $n$ wins. -/
@[expose] def player1Wins (n : ℕ) (ω : GamePath n) : Prop :=
  wins1Before ω (stoppingRound n ω) = n

/-- Event that Player 2 is the first to reach $n$ wins. -/
@[expose] def player2Wins (n : ℕ) (ω : GamePath n) : Prop :=
  wins2Before ω (stoppingRound n ω) = n

/-- Definitional expansion of `player1Wins`. -/
theorem player1Wins_def (n : ℕ) (ω : GamePath n) :
    player1Wins n ω ↔ wins1Before ω (stoppingRound n ω) = n := Iff.rfl

/-- Definitional expansion of `player2Wins`. -/
theorem player2Wins_def (n : ℕ) (ω : GamePath n) :
    player2Wins n ω ↔ wins2Before ω (stoppingRound n ω) = n := Iff.rfl

/-- Decidability of `player1Wins n ω`. -/
instance instDecidablePlayer1Wins (n : ℕ) (ω : GamePath n) :
    Decidable (player1Wins n ω) :=
  decidable_of_iff (wins1Before ω (stoppingRound n ω) = n) (player1Wins_def n ω).symm

/-- Decidability of `player2Wins n ω`. -/
instance instDecidablePlayer2Wins (n : ℕ) (ω : GamePath n) :
    Decidable (player2Wins n ω) :=
  decidable_of_iff (wins2Before ω (stoppingRound n ω) = n) (player2Wins_def n ω).symm

/-- For $n \ge 1$, Player 2 wins the match if and only if Player 1 does not. -/
theorem player2Wins_iff_not_player1Wins {n : ℕ} (hn : 1 ≤ n) (ω : GamePath n) :
    player2Wins n ω ↔ ¬ player1Wins n ω := by
  rw [player1Wins_def, player2Wins_def]
  have hor := wins1Before_or_wins2Before_stoppingRound hn ω
  have hsum := wins1Before_add_wins2Before ω (stoppingRound n ω)
  rw [min_eq_left (stoppingRound_le hn ω)] at hsum
  have hle := stoppingRound_le hn ω
  omega

/-- Number of wins $W_{n,p} \in \{0, \dots, n - 1\}$ accumulated by the losing player at the
stopping round. -/
@[expose] def opponentWins (n : ℕ) (ω : GamePath n) : ℕ :=
  if player1Wins n ω then wins2Before ω (stoppingRound n ω)
  else wins1Before ω (stoppingRound n ω)

/-- Net profit $Z_{n,p} \in [-n, n]$ of Player 1 at the end of the match. -/
@[expose] def netProfit (n : ℕ) (ω : GamePath n) : ℤ :=
  if player1Wins n ω then (n : ℤ) - (opponentWins n ω : ℤ)
  else (opponentWins n ω : ℤ) - (n : ℤ)

/-- Definitional expansion of `opponentWins`. -/
theorem opponentWins_def (n : ℕ) (ω : GamePath n) :
    opponentWins n ω =
      if player1Wins n ω then wins2Before ω (stoppingRound n ω)
      else wins1Before ω (stoppingRound n ω) := rfl

/-- Definitional expansion of `netProfit`. -/
theorem netProfit_def (n : ℕ) (ω : GamePath n) :
    netProfit n ω =
      if player1Wins n ω then (n : ℤ) - (opponentWins n ω : ℤ)
      else (opponentWins n ω : ℤ) - (n : ℤ) := rfl

/-- The losing player accumulates strictly fewer than $n$ wins: $W_{n,p} < n$. -/
theorem opponentWins_lt {n : ℕ} (hn : 1 ≤ n) (ω : GamePath n) :
    opponentWins n ω < n := by
  rw [opponentWins_def]
  split_ifs with h1
  · have h2 : ¬ player2Wins n ω := by rwa [player2Wins_iff_not_player1Wins hn ω, not_not]
    rw [player2Wins_def] at h2
    have hle := wins2Before_stoppingRound_le hn ω
    omega
  · rw [player1Wins_def] at h1
    have hle := wins1Before_stoppingRound_le hn ω
    omega

/-- The stopping round equals $n + W_{n,p}$. -/
theorem stoppingRound_eq_add_opponentWins {n : ℕ} (hn : 1 ≤ n) (ω : GamePath n) :
    stoppingRound n ω = n + opponentWins n ω := by
  have hsum := wins1Before_add_wins2Before ω (stoppingRound n ω)
  rw [min_eq_left (stoppingRound_le hn ω)] at hsum
  rw [opponentWins_def]
  split_ifs with h1
  · rw [player1Wins_def] at h1
    omega
  · have h2 : player2Wins n ω := (player2Wins_iff_not_player1Wins hn ω).mpr h1
    rw [player2Wins_def] at h2
    omega

/-- The score difference at the stopping round $X_\tau$ equals Player 1's net profit $Z_{n,p}$. -/
theorem winDiff_stoppingRound_eq_netProfit {n : ℕ} (hn : 1 ≤ n) (ω : GamePath n) :
    winDiff ω (stoppingRound n ω) = netProfit n ω := by
  rw [winDiff_def, netProfit_def, opponentWins_def]
  split_ifs with h1
  · rw [player1Wins_def] at h1
    omega
  · have h2 : player2Wins n ω := (player2Wins_iff_not_player1Wins hn ω).mpr h1
    rw [player2Wins_def] at h2
    omega

/-- The integer magnitude of Player 1's net profit equals $n - W_{n,p}$. -/
theorem natAbs_netProfit_eq {n : ℕ} (hn : 1 ≤ n) (ω : GamePath n) :
    (netProfit n ω).natAbs = n - opponentWins n ω := by
  have hlt := opponentWins_lt hn ω
  rw [netProfit_def]
  split_ifs <;> omega

/-- The absolute net profit satisfies $|Z_{n,p}| = 2n - \tau$. -/
theorem abs_netProfit_eq_two_mul_sub_stoppingRound {n : ℕ} (hn : 1 ≤ n) (ω : GamePath n) :
    |(netProfit n ω : ℝ)| = 2 * (n : ℝ) - (stoppingRound n ω : ℝ) := by
  have habs : |(netProfit n ω : ℝ)| = ((netProfit n ω).natAbs : ℝ) := by
    rw [← Int.cast_abs, Int.abs_eq_natAbs]
    rfl
  rw [habs, natAbs_netProfit_eq hn ω]
  have hlt := opponentWins_lt hn ω
  have htau := stoppingRound_eq_add_opponentWins hn ω
  have hnat : n - opponentWins n ω + stoppingRound n ω = 2 * n := by omega
  have hreal : ((n - opponentWins n ω : ℕ) : ℝ) + (stoppingRound n ω : ℝ) = 2 * (n : ℝ) := by
    exact_mod_cast hnat
  linarith

end MatchOutcome

/-! ### Exact path-counting PMFs and expected net profit -/

section PathPMF

private def prefixFinset (n k : ℕ) : Finset (Fin (2 * n - 1)) :=
  (Finset.univ : Finset (Fin (2 * n - 1))).filter (fun i ↦ i.val < n + k - 1)

private lemma card_prefixFinset {n k : ℕ} (hn : 1 ≤ n) (hk : k < n) :
    (prefixFinset n k).card = n + k - 1 := by
  rw [prefixFinset, card_filter_lt_fin]
  omega

private lemma player1Wins_and_opponentWins_iff {n k : ℕ} (hn : 1 ≤ n) (hk : k < n)
    (ω : GamePath n) :
    (player1Wins n ω ∧ opponentWins n ω = k) ↔
      ((prefixFinset n k).filter (fun i ↦ ω i = true)).card = n - 1 ∧
        ω ⟨n + k - 1, by omega⟩ = true := by
  have hlast_lt : n + k - 1 < 2 * n - 1 := by omega
  have hfilt_eq :
      ((prefixFinset n k).filter (fun i ↦ ω i = true)).card = wins1Before ω (n + k - 1) := by
    rw [wins1Before_def, prefixFinset]
    congr 1
    ext i
    simp
  constructor
  · rintro ⟨h1, hopp⟩
    have htau : stoppingRound n ω = n + k := by
      rw [stoppingRound_eq_add_opponentWins hn ω, hopp]
    have hlt_prev : wins1Before ω (n + k - 1) < n := by
      apply wins1Before_lt_of_lt_stoppingRound hn ω
      omega
    have hsucc := wins1Before_succ ω (n + k - 1)
    have hnk : n + k - 1 + 1 = n + k := by omega
    rw [hnk, dite_eq_left hlast_lt] at hsucc
    have h1' : wins1Before ω (n + k) = n := by simpa [player1Wins_def, htau] using h1
    rw [h1'] at hsucc
    have hw_last : ω ⟨n + k - 1, hlast_lt⟩ = true := by
      by_contra hfalse
      rw [ite_eq_right hfalse] at hsucc
      omega
    rw [ite_eq_left hw_last] at hsucc
    have hpre : wins1Before ω (n + k - 1) = n - 1 := by omega
    exact ⟨hfilt_eq.trans hpre, hw_last⟩
  · rintro ⟨hpre, hw_last⟩
    have hpre' : wins1Before ω (n + k - 1) = n - 1 := hfilt_eq.symm.trans hpre
    have hsum_prev := wins1Before_add_wins2Before ω (n + k - 1)
    rw [min_eq_left (by omega : n + k - 1 ≤ 2 * n - 1), hpre'] at hsum_prev
    have hw2_prev : wins2Before ω (n + k - 1) = k := by omega
    have hsucc1 := wins1Before_succ ω (n + k - 1)
    have hnk : n + k - 1 + 1 = n + k := by omega
    rw [hnk, dite_eq_left hlast_lt, ite_eq_left hw_last, hpre'] at hsucc1
    have hw1_nk : wins1Before ω (n + k) = n := by omega
    have hsucc2 := wins2Before_succ ω (n + k - 1)
    rw [hnk, dite_eq_left hlast_lt] at hsucc2
    have hnot_false : ¬(ω ⟨n + k - 1, hlast_lt⟩ = false) := by simp [hw_last]
    rw [ite_eq_right hnot_false, hw2_prev] at hsucc2
    have hw2_nk : wins2Before ω (n + k) = k := by omega
    have htau : stoppingRound n ω = n + k := by
      simp only [stoppingRound, dite_eq_left hn, Nat.find_eq_iff]
      refine ⟨Or.inl hw1_nk, fun m hm ↦ ?_⟩
      push Not
      have hm_le : m ≤ n + k - 1 := by omega
      have hm1 : wins1Before ω m ≤ n - 1 := hpre' ▸ wins1Before_mono ω hm_le
      have hm2 : wins2Before ω m ≤ k := hw2_prev ▸ wins2Before_mono ω hm_le
      omega
    have h1 : player1Wins n ω := by rw [player1Wins_def, htau]; exact hw1_nk
    refine ⟨h1, ?_⟩
    rw [opponentWins_def, ite_eq_left h1, htau]
    exact hw2_nk

private def pathDecompEquiv {n k : ℕ} (hn : 1 ≤ n) (hk : k < n) :
    {ω : GamePath n //
        ((prefixFinset n k).filter (fun i ↦ ω i = true)).card = n - 1 ∧
          ω ⟨n + k - 1, by omega⟩ = true} ≃
      {S : Finset (Fin (2 * n - 1)) // S ∈ (prefixFinset n k).powersetCard (n - 1)} ×
        ({i : Fin (2 * n - 1) // n + k ≤ i.val} → Bool) where
  toFun ω :=
    (⟨(prefixFinset n k).filter (fun i ↦ ω.1 i = true),
      Finset.mem_powersetCard.mpr ⟨Finset.filter_subset _ _, ω.2.1⟩⟩,
     fun j ↦ ω.1 j.1)
  invFun sg :=
    ⟨fun i ↦
      if h1 : i.val < n + k - 1 then decide (i ∈ sg.1.1)
      else if h2 : i.val = n + k - 1 then true
      else sg.2 ⟨i, by omega⟩,
     by
      have hS := Finset.mem_powersetCard.mp sg.1.2
      have hfilt :
          (prefixFinset n k).filter
              (fun i ↦
                (if h1 : i.val < n + k - 1 then decide (i ∈ sg.1.1)
                 else if h2 : i.val = n + k - 1 then true
                 else sg.2 ⟨i, by omega⟩) = true) = sg.1.1 := by
        ext i
        simp only [Finset.mem_filter, prefixFinset, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨hi, hdec⟩
          rw [dite_eq_left hi, decide_eq_true_eq] at hdec
          exact hdec
        · intro hi
          have hipre : i ∈ prefixFinset n k := hS.1 hi
          simp only [prefixFinset, Finset.mem_filter, Finset.mem_univ, true_and] at hipre
          refine ⟨hipre, ?_⟩
          rw [dite_eq_left hipre, decide_eq_true_eq]
          exact hi
      refine ⟨by rw [hfilt]; exact hS.2, ?_⟩
      have hnotlt : ¬(n + k - 1 < n + k - 1) := lt_irrefl _
      dsimp only
      rw [dite_eq_right hnotlt, dite_eq_left rfl]⟩
  left_inv ω := by
    apply Subtype.ext
    funext i
    by_cases h1 : i.val < n + k - 1
    · simp [prefixFinset, h1]
    · by_cases h2 : i.val = n + k - 1
      · have hi : i = ⟨n + k - 1, by omega⟩ := Fin.ext h2
        dsimp only
        rw [dite_eq_right h1, dite_eq_left h2, hi]
        exact ω.2.2.symm
      · simp [h1, h2]
  right_inv sg := by
    refine Prod.ext (Subtype.ext (Finset.ext fun i ↦ ?_)) (funext fun j ↦ ?_)
    · have hS := Finset.mem_powersetCard.mp sg.1.2
      simp only [Finset.mem_filter, prefixFinset, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hi, hdec⟩
        rw [dite_eq_left hi, decide_eq_true_eq] at hdec
        exact hdec
      · intro hi
        have hipre : i ∈ prefixFinset n k := hS.1 hi
        simp only [prefixFinset, Finset.mem_filter, Finset.mem_univ, true_and] at hipre
        refine ⟨hipre, ?_⟩
        rw [dite_eq_left hipre, decide_eq_true_eq]
        exact hi
    · have hj1 : ¬(j.1.val < n + k - 1) := by omega
      have hj2 : ¬(j.1.val = n + k - 1) := by omega
      simp [hj1, hj2]

private lemma card_true_pathDecompEquiv_symm {n k : ℕ} (hn : 1 ≤ n) (hk : k < n)
    (S : {S : Finset (Fin (2 * n - 1)) // S ∈ (prefixFinset n k).powersetCard (n - 1)})
    (g : {i : Fin (2 * n - 1) // n + k ≤ i.val} → Bool) :
    ((Finset.univ : Finset (Fin (2 * n - 1))).filter
        (fun i ↦ ((pathDecompEquiv hn hk).symm (S, g)).1 i = true)).card =
      n + (Finset.univ.filter (fun j ↦ g j = true)).card := by
  let ω := ((pathDecompEquiv hn hk).symm (S, g)).1
  have hlast_lt : n + k - 1 < 2 * n - 1 := by omega
  let idxLast : Fin (2 * n - 1) := ⟨n + k - 1, hlast_lt⟩
  let sufFinset : Finset (Fin (2 * n - 1)) :=
    Finset.univ.filter (fun i ↦ n + k ≤ i.val)
  have hpart :
      (Finset.univ : Finset (Fin (2 * n - 1))) =
        (prefixFinset n k ∪ {idxLast}) ∪ sufFinset := by
    ext i
    simp only [Finset.mem_univ, Finset.mem_union, prefixFinset, Finset.mem_filter, true_and,
      Finset.mem_singleton, sufFinset, Fin.ext_iff, idxLast, true_iff]
    omega
  have hdisj1 : Disjoint (prefixFinset n k) {idxLast} := by
    rw [Finset.disjoint_singleton_right]
    simp [prefixFinset, idxLast]
  have hdisj2 : Disjoint (prefixFinset n k ∪ {idxLast}) sufFinset := by
    rw [Finset.disjoint_left]
    intro i hi1 hi2
    simp only [Finset.mem_union, prefixFinset, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_singleton, Fin.ext_iff, idxLast, sufFinset] at hi1 hi2
    omega
  rw [hpart, Finset.filter_union,
    Finset.card_union_of_disjoint (hdisj2.mono (Finset.filter_subset _ _)
      (Finset.filter_subset _ _)),
    Finset.filter_union,
    Finset.card_union_of_disjoint (hdisj1.mono (Finset.filter_subset _ _)
      (Finset.filter_subset _ _))]
  have hc1 : ((prefixFinset n k).filter (fun i ↦ ω i = true)).card = n - 1 :=
    ((pathDecompEquiv hn hk).symm (S, g)).2.1
  have hc2 : (({idxLast} : Finset (Fin (2 * n - 1))).filter (fun i ↦ ω i = true)).card = 1 := by
    have hlast_true : ω idxLast = true := ((pathDecompEquiv hn hk).symm (S, g)).2.2
    rw [Finset.filter_singleton, ite_eq_left hlast_true, Finset.card_singleton]
  have hc3 :
      (sufFinset.filter (fun i ↦ ω i = true)).card =
        (Finset.univ.filter (fun j ↦ g j = true)).card := by
    refine Finset.card_bij (fun i hi ↦
      ⟨i, (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).2⟩) ?_ ?_ ?_
    · intro i hi
      simp only [Finset.mem_filter, sufFinset, Finset.mem_univ, true_and] at hi ⊢
      have hj1 : ¬(i.val < n + k - 1) := by omega
      have hj2 : ¬(i.val = n + k - 1) := by omega
      simpa [ω, pathDecompEquiv, hj1, hj2] using hi.2
    · intro i₁ _ i₂ _ h
      exact congrArg Subtype.val h
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      refine ⟨j.1, ?_, Subtype.ext rfl⟩
      have hj1 : ¬(j.1.val < n + k - 1) := by omega
      have hj2 : ¬(j.1.val = n + k - 1) := by omega
      simp [ω, pathDecompEquiv, sufFinset, j.2, hj1, hj2, hj]
  rw [hc1, hc2, hc3]
  omega

private lemma card_false_pathDecompEquiv_symm {n k : ℕ} (hn : 1 ≤ n) (hk : k < n)
    (S : {S : Finset (Fin (2 * n - 1)) // S ∈ (prefixFinset n k).powersetCard (n - 1)})
    (g : {i : Fin (2 * n - 1) // n + k ≤ i.val} → Bool) :
    ((Finset.univ : Finset (Fin (2 * n - 1))).filter
        (fun i ↦ ((pathDecompEquiv hn hk).symm (S, g)).1 i = false)).card =
      k + (Finset.univ.filter (fun j ↦ g j = false)).card := by
  let ω := ((pathDecompEquiv hn hk).symm (S, g)).1
  have htot :
      ((Finset.univ : Finset (Fin (2 * n - 1))).filter (fun i ↦ ω i = true)).card +
        ((Finset.univ : Finset (Fin (2 * n - 1))).filter (fun i ↦ ω i = false)).card =
      2 * n - 1 := by
    rw [card_filter_bool_partition, Finset.card_univ, Fintype.card_fin]
  have hgtot :
      (Finset.univ.filter (fun j ↦ g j = true)).card +
        (Finset.univ.filter (fun j ↦ g j = false)).card =
      Fintype.card {i : Fin (2 * n - 1) // n + k ≤ i.val} := by
    rw [card_filter_bool_partition, Finset.card_univ]
  have hcard_suf :
      Fintype.card {i : Fin (2 * n - 1) // n + k ≤ i.val} = (2 * n - 1) - (n + k) := by
    rw [Fintype.card_subtype]
    have hcompl :
        ((Finset.univ : Finset (Fin (2 * n - 1))).filter (fun i ↦ i.val < n + k)).card +
          ((Finset.univ : Finset (Fin (2 * n - 1))).filter (fun i ↦ n + k ≤ i.val)).card =
        2 * n - 1 := by
      have huniv :
          ((Finset.univ : Finset (Fin (2 * n - 1))).filter (fun i ↦ i.val < n + k)) ∪
            ((Finset.univ : Finset (Fin (2 * n - 1))).filter (fun i ↦ n + k ≤ i.val)) =
          (Finset.univ : Finset (Fin (2 * n - 1))) := by
        ext i
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        omega
      rw [← Finset.card_union_of_disjoint, huniv, Finset.card_univ, Fintype.card_fin]
      rw [Finset.disjoint_filter]; intro i _ h1 h2; omega
    rw [card_filter_lt_fin, min_eq_left (by omega : n + k ≤ 2 * n - 1)] at hcompl
    omega
  have htrue := card_true_pathDecompEquiv_symm hn hk S g
  dsimp only [ω] at htot htrue
  omega

/-- Exact joint probability that Player 1 wins the match and Player 2 accumulates $k < n$ wins:
$\mathbb{P}(Z_{n,p} = n - k) = \binom{n + k - 1}{k} p^n (1 - p)^k$. -/
theorem constRoundMeasure_real_player1Wins_and_opponentWins {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {n k : ℕ} (hn : 1 ≤ n) (hk : k < n) :
    (constRoundMeasure p n).real {ω | player1Wins n ω ∧ opponentWins n ω = k} =
      (Nat.choose (n + k - 1) k : ℝ) * p ^ n * (1 - p) ^ k := by
  let E : Finset (GamePath n) :=
    Finset.univ.filter (fun ω ↦ player1Wins n ω ∧ opponentWins n ω = k)
  have hE : (E : Set (GamePath n)) = {ω | player1Wins n ω ∧ opponentWins n ω = k} := by
    ext ω; simp [E]
  rw [← hE, constRoundMeasure_real_apply_finset hp0 hp1 n E]
  have hsub :
      (∑ ω ∈ E,
        p ^ (Finset.univ.filter (fun i ↦ ω i = true)).card *
          (1 - p) ^ (Finset.univ.filter (fun i ↦ ω i = false)).card) =
      ∑ ω : {ω : GamePath n //
          ((prefixFinset n k).filter (fun i ↦ ω i = true)).card = n - 1 ∧
            ω ⟨n + k - 1, by omega⟩ = true},
        p ^ (Finset.univ.filter (fun i ↦ ω.1 i = true)).card *
          (1 - p) ^ (Finset.univ.filter (fun i ↦ ω.1 i = false)).card := by
    refine Finset.sum_bij
      (fun ω hω ↦
        ⟨ω, (player1Wins_and_opponentWins_iff hn hk ω).mp (Finset.mem_filter.mp hω).2⟩)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ h ↦ congrArg Subtype.val h)
      (fun ω _ ↦ ⟨ω.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (player1Wins_and_opponentWins_iff hn hk ω.1).mpr ω.2⟩, Subtype.ext rfl⟩)
      (fun _ _ ↦ rfl)
  rw [hsub, Fintype.sum_equiv (pathDecompEquiv hn hk)
    (fun ω ↦
      p ^ (Finset.univ.filter (fun i ↦ ω.1 i = true)).card *
        (1 - p) ^ (Finset.univ.filter (fun i ↦ ω.1 i = false)).card)
    (fun sg ↦
      p ^ (Finset.univ.filter (fun i ↦ ((pathDecompEquiv hn hk).symm sg).1 i = true)).card *
        (1 - p) ^
          (Finset.univ.filter (fun i ↦ ((pathDecompEquiv hn hk).symm sg).1 i = false)).card)
    (fun ω ↦ by rw [Equiv.symm_apply_apply])]
  rw [Fintype.sum_prod_type]
  have hterm :
      ∀ (S : {S : Finset (Fin (2 * n - 1)) // S ∈ (prefixFinset n k).powersetCard (n - 1)})
        (g : {i : Fin (2 * n - 1) // n + k ≤ i.val} → Bool),
      p ^ (Finset.univ.filter (fun i ↦ ((pathDecompEquiv hn hk).symm (S, g)).1 i = true)).card *
          (1 - p) ^
            (Finset.univ.filter
              (fun i ↦ ((pathDecompEquiv hn hk).symm (S, g)).1 i = false)).card =
        (p ^ n * (1 - p) ^ k) *
          (p ^ (Finset.univ.filter (fun j ↦ g j = true)).card *
            (1 - p) ^ (Finset.univ.filter (fun j ↦ g j = false)).card) := by
    intro S g
    rw [card_true_pathDecompEquiv_symm hn hk S g, card_false_pathDecompEquiv_symm hn hk S g,
      pow_add, pow_add]
    ring
  simp_rw [hterm]
  rw [← Finset.mul_sum, ← Finset.sum_mul, Finset.sum_const, nsmul_eq_mul]
  have hgsum :
      (∑ g : {i : Fin (2 * n - 1) // n + k ≤ i.val} → Bool,
        p ^ (Finset.univ.filter (fun j ↦ g j = true)).card *
          (1 - p) ^ (Finset.univ.filter (fun j ↦ g j = false)).card) = 1 := by
    have hprod :
        ∀ g : {i : Fin (2 * n - 1) // n + k ≤ i.val} → Bool,
        p ^ (Finset.univ.filter (fun j ↦ g j = true)).card *
            (1 - p) ^ (Finset.univ.filter (fun j ↦ g j = false)).card =
          ∏ j, if g j then p else 1 - p := by
      intro g
      have hite :
          (∏ j : {i : Fin (2 * n - 1) // n + k ≤ i.val}, if g j then p else 1 - p) =
            (∏ j ∈ Finset.univ.filter (fun j ↦ g j = true), p) *
              (∏ j ∈ Finset.univ.filter (fun j ↦ ¬(g j = true)), (1 - p)) := by
        simpa using (Finset.prod_ite (s := Finset.univ)
          (p := fun j : {i : Fin (2 * n - 1) // n + k ≤ i.val} ↦ g j = true)
          (f := fun _ ↦ p) (g := fun _ ↦ 1 - p))
      rw [hite, Finset.prod_const, Finset.prod_const]
      have hf :
          Finset.univ.filter (fun j : {i : Fin (2 * n - 1) // n + k ≤ i.val} ↦ ¬(g j = true)) =
            Finset.univ.filter (fun j ↦ g j = false) := by
        ext j; simp
      rw [hf]
    simp_rw [hprod]
    rw [← Fintype.prod_sum (fun (_ : {i : Fin (2 * n - 1) // n + k ≤ i.val}) (b : Bool) ↦
      if b then p else 1 - p)]
    simp
  rw [hgsum, mul_one, Finset.card_univ, Fintype.card_coe, Finset.card_powersetCard,
    card_prefixFinset hn hk]
  have hchoose : Nat.choose (n + k - 1) (n - 1) = Nat.choose (n + k - 1) k := by
    have hsymm := Nat.choose_symm (by omega : n - 1 ≤ n + k - 1)
    have hsubk : n + k - 1 - (n - 1) = k := by omega
    rw [hsubk] at hsymm
    exact hsymm.symm
  rw [hchoose]
  ring

private lemma wins1Before_flipConfig {n : ℕ} (ω : GamePath n) (m : ℕ) :
    wins1Before (flipConfig ω) m = wins2Before ω m := by
  simp [wins1Before_def, wins2Before_def, flipConfig_apply]

private lemma wins2Before_flipConfig {n : ℕ} (ω : GamePath n) (m : ℕ) :
    wins2Before (flipConfig ω) m = wins1Before ω m := by
  simp [wins1Before_def, wins2Before_def, flipConfig_apply]

private lemma stoppingRound_flipConfig (n : ℕ) (ω : GamePath n) :
    stoppingRound n (flipConfig ω) = stoppingRound n ω := by
  by_cases hn : 1 ≤ n
  · simp only [stoppingRound, dite_eq_left hn, wins1Before_flipConfig,
      wins2Before_flipConfig, or_comm]
  · simp only [stoppingRound, dite_eq_right hn]

private lemma player1Wins_flipConfig_iff (n : ℕ) (ω : GamePath n) :
    player1Wins n (flipConfig ω) ↔ player2Wins n ω := by
  simp [player1Wins_def, player2Wins_def, wins1Before_flipConfig, stoppingRound_flipConfig]

private lemma opponentWins_flipConfig {n : ℕ} (hn : 1 ≤ n) (ω : GamePath n) :
    opponentWins n (flipConfig ω) = opponentWins n ω := by
  rw [opponentWins_def, opponentWins_def, stoppingRound_flipConfig, wins1Before_flipConfig,
    wins2Before_flipConfig]
  by_cases h1 : player1Wins n ω
  · have h2 : ¬ player2Wins n ω := by rwa [player2Wins_iff_not_player1Wins hn ω, not_not]
    rw [ite_eq_right (mt (player1Wins_flipConfig_iff n ω).mp h2), ite_eq_left h1]
  · have h2 : player2Wins n ω := (player2Wins_iff_not_player1Wins hn ω).mpr h1
    rw [ite_eq_left ((player1Wins_flipConfig_iff n ω).mpr h2), ite_eq_right h1]

/-- Exact joint probability that Player 2 wins the match and Player 1 accumulates $k < n$ wins:
$\mathbb{P}(Z_{n,p} = k - n) = \binom{n + k - 1}{k} (1 - p)^n p^k$. -/
theorem constRoundMeasure_real_player2Wins_and_opponentWins {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {n k : ℕ} (hn : 1 ≤ n) (hk : k < n) :
    (constRoundMeasure p n).real {ω | player2Wins n ω ∧ opponentWins n ω = k} =
      (Nat.choose (n + k - 1) k : ℝ) * (1 - p) ^ n * p ^ k := by
  have hpre :
      {ω : GamePath n | player2Wins n ω ∧ opponentWins n ω = k} =
        flipConfig ⁻¹' {ω : GamePath n | player1Wins n ω ∧ opponentWins n ω = k} := by
    ext ω
    simp [player1Wins_flipConfig_iff, opponentWins_flipConfig hn]
  have hmap :
      (constRoundMeasure p n).map flipConfig = constRoundMeasure (1 - p) n := by
    have h1 :
        constRoundMeasure p n =
          bernoulliHomMeasure (Fin (2 * n - 1)) (Set.projIcc 0 1 zero_le_one p) := rfl
    have h2 :
        constRoundMeasure (1 - p) n =
          bernoulliHomMeasure (Fin (2 * n - 1)) (Set.projIcc 0 1 zero_le_one (1 - p)) := rfl
    have hsymm :
        unitInterval.symm (Set.projIcc 0 1 zero_le_one p) =
          Set.projIcc 0 1 zero_le_one (1 - p) := by
      ext
      have hp : ((Set.projIcc 0 1 zero_le_one p : unitInterval) : ℝ) = p :=
        congrArg Subtype.val (Set.projIcc_of_mem zero_le_one ⟨hp0, hp1⟩)
      have h1p : ((Set.projIcc 0 1 zero_le_one (1 - p) : unitInterval) : ℝ) = 1 - p :=
        congrArg Subtype.val (Set.projIcc_of_mem zero_le_one ⟨by linarith, by linarith⟩)
      simp [unitInterval.symm, hp, h1p]
    rw [h1, h2, map_flipConfig_bernoulliHomMeasure, hsymm]
  have hmeas : MeasurableSet {ω : GamePath n | player1Wins n ω ∧ opponentWins n ω = k} :=
    (Set.to_countable _).measurableSet
  rw [hpre, ← map_measureReal_apply measurable_flipConfig hmeas, hmap,
    constRoundMeasure_real_player1Wins_and_opponentWins (by linarith) (by linarith) hn hk]
  ring

/-- Exact probability mass function of the losing player's win count $W_{n,p}$:
$\mathbb{P}(W_{n,p} = k) = \binom{n + k - 1}{k} (p^n (1 - p)^k + (1 - p)^n p^k)$ for $k < n$. -/
theorem constRoundMeasure_real_opponentWins {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {n k : ℕ} (hn : 1 ≤ n) (hk : k < n) :
    (constRoundMeasure p n).real {ω | opponentWins n ω = k} =
      (Nat.choose (n + k - 1) k : ℝ) * (p ^ n * (1 - p) ^ k + (1 - p) ^ n * p ^ k) := by
  have hunion :
      {ω : GamePath n | opponentWins n ω = k} =
        {ω : GamePath n | player1Wins n ω ∧ opponentWins n ω = k} ∪
          {ω : GamePath n | player2Wins n ω ∧ opponentWins n ω = k} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_union, player2Wins_iff_not_player1Wins hn ω]
    tauto
  have hdisj :
      Disjoint {ω : GamePath n | player1Wins n ω ∧ opponentWins n ω = k}
        {ω : GamePath n | player2Wins n ω ∧ opponentWins n ω = k} := by
    rw [Set.disjoint_left]
    intro ω h1 h2
    exact ((player2Wins_iff_not_player1Wins hn ω).mp h2.1) h1.1
  rw [hunion, measureReal_union hdisj (Set.to_countable _).measurableSet,
    constRoundMeasure_real_player1Wins_and_opponentWins hp0 hp1 hn hk,
    constRoundMeasure_real_player2Wins_and_opponentWins hp0 hp1 hn hk]
  ring

/-- The probabilities $\mathbb{P}(W_{n,p} = k)$ for $k = 0, \dots, n - 1$ sum to $1$. -/
theorem sum_choose_mul_pow_add_pow_eq_one {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {n : ℕ} (hn : 1 ≤ n) :
    ∑ k ∈ Finset.range n,
      (Nat.choose (n + k - 1) k : ℝ) * (p ^ n * (1 - p) ^ k + (1 - p) ^ n * p ^ k) = 1 := by
  have hterm :
      ∀ k ∈ Finset.range n,
        (Nat.choose (n + k - 1) k : ℝ) * (p ^ n * (1 - p) ^ k + (1 - p) ^ n * p ^ k) =
          (constRoundMeasure p n).real {ω | opponentWins n ω = k} := fun k hk ↦
    (constRoundMeasure_real_opponentWins hp0 hp1 hn (Finset.mem_range.mp hk)).symm
  rw [Finset.sum_congr rfl hterm]
  have huniv :
      (Set.univ : Set (GamePath n)) =
        ⋃ k ∈ Finset.range n, {ω : GamePath n | opponentWins n ω = k} := by
    ext ω
    simp [opponentWins_lt hn ω]
  rw [← measureReal_biUnion_finset
    (fun k₁ _ k₂ _ hne ↦ Set.disjoint_left.mpr fun ω h1 h2 ↦ by
      simp only [Set.mem_ofPred_eq] at h1 h2
      exact hne (h1.symm.trans h2))
    (fun _ _ ↦ (Set.to_countable _).measurableSet), ← huniv, probReal_univ]

/-- Exact binomial sum formula for the expected net profit $\mathbb{E}[Z_{n,p}]$:
$\mathbb{E}[Z_{n,p}] = \sum_{k = 0}^{n - 1} (n - k) \binom{n + k - 1}{k}
  (p^n (1 - p)^k - (1 - p)^n p^k)$. -/
theorem expected_netProfit_eq_sum {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {n : ℕ} (hn : 1 ≤ n) :
    ∫ ω, (netProfit n ω : ℝ) ∂constRoundMeasure p n =
      ∑ k ∈ Finset.range n,
        ((n : ℝ) - (k : ℝ)) * (Nat.choose (n + k - 1) k : ℝ) *
          (p ^ n * (1 - p) ^ k - (1 - p) ^ n * p ^ k) := by
  rw [integral_constRoundMeasure]
  rw [← Finset.sum_fiberwise_of_maps_to
    (g := opponentWins n) (t := Finset.range n)
    (fun ω _ ↦ Finset.mem_range.mpr (opponentWins_lt hn ω))]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk_lt : k < n := Finset.mem_range.mp hk
  let Fk : Finset (GamePath n) :=
    Finset.univ.filter (fun ω ↦ opponentWins n ω = k)
  let Fk1 : Finset (GamePath n) :=
    Finset.univ.filter (fun ω ↦ player1Wins n ω ∧ opponentWins n ω = k)
  let Fk2 : Finset (GamePath n) :=
    Finset.univ.filter (fun ω ↦ player2Wins n ω ∧ opponentWins n ω = k)
  have hsplit : Fk = Fk1 ∪ Fk2 := by
    ext ω
    simp only [Fk, Fk1, Fk2, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
      player2Wins_iff_not_player1Wins hn ω]
    tauto
  have hdisj : Disjoint Fk1 Fk2 := by
    rw [Finset.disjoint_filter]
    intro ω _ h1 h2
    exact ((player2Wins_iff_not_player1Wins hn ω).mp h2.1) h1.1
  change ∑ ω ∈ Fk, (constRoundMeasure p n).real {ω} * (netProfit n ω : ℝ) = _
  rw [hsplit, Finset.sum_union hdisj]
  have hs1 :
      ∑ ω ∈ Fk1, (constRoundMeasure p n).real {ω} * (netProfit n ω : ℝ) =
        ((n : ℝ) - (k : ℝ)) *
          ((constRoundMeasure p n).real {ω | player1Wins n ω ∧ opponentWins n ω = k}) := by
    have h1 :
        ∀ ω ∈ Fk1,
          (constRoundMeasure p n).real {ω} * (netProfit n ω : ℝ) =
            (constRoundMeasure p n).real {ω} * ((n : ℝ) - (k : ℝ)) := by
      intro ω hω
      have hω' : player1Wins n ω ∧ opponentWins n ω = k :=
        (Finset.mem_filter.mp hω).2
      rw [netProfit_def, ite_eq_left hω'.1, hω'.2]
      push_cast
      ring
    rw [Finset.sum_congr rfl h1, ← Finset.sum_mul, mul_comm]
    congr 1
    have hset :
        (Fk1 : Set (GamePath n)) = {ω | player1Wins n ω ∧ opponentWins n ω = k} := by
      ext ω; simp [Fk1]
    rw [← hset, constRoundMeasure_real_apply_finset hp0 hp1 n Fk1]
    refine Finset.sum_congr rfl fun ω _ ↦ ?_
    rw [constRoundMeasure_singleton hp0 hp1 n ω]
  have hs2 :
      ∑ ω ∈ Fk2, (constRoundMeasure p n).real {ω} * (netProfit n ω : ℝ) =
        ((k : ℝ) - (n : ℝ)) *
          ((constRoundMeasure p n).real {ω | player2Wins n ω ∧ opponentWins n ω = k}) := by
    have h2 :
        ∀ ω ∈ Fk2,
          (constRoundMeasure p n).real {ω} * (netProfit n ω : ℝ) =
            (constRoundMeasure p n).real {ω} * ((k : ℝ) - (n : ℝ)) := by
      intro ω hω
      have hω' : player2Wins n ω ∧ opponentWins n ω = k :=
        (Finset.mem_filter.mp hω).2
      have hnot1 : ¬ player1Wins n ω := (player2Wins_iff_not_player1Wins hn ω).mp hω'.1
      rw [netProfit_def, ite_eq_right hnot1, hω'.2]
      push_cast
      ring
    rw [Finset.sum_congr rfl h2, ← Finset.sum_mul, mul_comm]
    congr 1
    have hset :
        (Fk2 : Set (GamePath n)) = {ω | player2Wins n ω ∧ opponentWins n ω = k} := by
      ext ω; simp [Fk2]
    rw [← hset, constRoundMeasure_real_apply_finset hp0 hp1 n Fk2]
    refine Finset.sum_congr rfl fun ω _ ↦ ?_
    rw [constRoundMeasure_singleton hp0 hp1 n ω]
  rw [hs1, hs2, constRoundMeasure_real_player1Wins_and_opponentWins hp0 hp1 hn hk_lt,
    constRoundMeasure_real_player2Wins_and_opponentWins hp0 hp1 hn hk_lt]
  ring

end PathPMF

end Papers.arxiv_2506_08782
