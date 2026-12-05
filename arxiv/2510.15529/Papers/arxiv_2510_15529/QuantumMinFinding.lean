module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Josh Cudby, Sergii Strelchuk,
   "Parameterized quantum algorithms for closest string problems", arXiv:2510.15529,
   https://arxiv.org/abs/2510.15529. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_15529.QuantumSearch
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Dürr–Høyer Quantum Minimum and Maximum Finding (Theorem 2)

This module formalizes **Theorem 2 (`main.tex:291-294`, Dürr–Høyer 1999)** unconditionally under
standard Lean axioms, built directly on `bbhtStageRun` and `bbhtStageRun_uniform_marked` from
`Papers.arxiv_2510_15529.QuantumSearch`.

* Adaptive BBHT expected query count (`bbhtAdaptiveExp_summable_and_le`: `≤ 180 √(N / t) + 180`).
* Exact finite-budget truncated Dürr–Høyer failure probability (`dhTruncFailProb`) and exact
  finite-budget Markov inequality (`budget_mul_dhTruncFailProb_le`).
* Rank-order expected-query closed form handling arbitrary ties (`durrHoyerExp_le_dhBound`,
  `dhBound_le_sqrt`: `≤ 1080 √N`).
* High-probability `O(√N log(1/η))` quantum minimum and maximum finding (`quantum_min_finding`,
  `quantum_max_finding`).
-/

public section

namespace Papers.arxiv_2510_15529

open Cslib.Quantum Cslib.BitString Finset

/-! ### Section 3: Dürr–Høyer Quantum Minimum/Maximum Finding (Theorem 2, `main.tex:291-294`) -/

/-- Comparison oracle marking all indices `i` strictly better than the current threshold `y`. -/
noncomputable def betterOracle {N : ℕ} (f : Fin N → ℝ) (y : Fin N) : Fin N → Bool :=
  fun i => decide (f i < f y)

/-- `weight (betterOracle f y) = 0` iff `y` achieves the global minimum of `f`. -/
theorem weight_betterOracle_eq_zero_iff {N : ℕ} (f : Fin N → ℝ) (y : Fin N) :
    weight (betterOracle f y) = 0 ↔ ∀ j : Fin N, f y ≤ f j := by
  simp only [weight, card_eq_zero, eq_empty_iff_forall_notMem, mem_filter, mem_univ, true_and,
    betterOracle, decide_eq_true_eq, not_lt]

/-- Moving to a strictly better index `z` (`f z < f y`) strictly decreases `weight (betterOracle)`.
-/
theorem weight_betterOracle_lt {N : ℕ} {f : Fin N → ℝ} {y z : Fin N} (h : f z < f y) :
    weight (betterOracle f z) < weight (betterOracle f y) := by
  refine card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩)
  · intro i hi
    simp only [mem_filter, mem_univ, true_and, betterOracle, decide_eq_true_eq] at hi ⊢
    exact hi.trans h
  · intro heq
    have hz : z ∈ univ.filter fun i : Fin N => betterOracle f y i = true := by
      simp [betterOracle, h]
    rw [← heq] at hz
    simp [betterOracle] at hz

/-- Query cost of adaptive BBHT stage `s`: 3 sweeps of `[bbhtStageRun 1, bbhtStageRun (2^s)]`. -/
def bbhtStageCost (s : ℕ) : ℕ := 3 * 2 ^ s + 9

/-- Cumulative query cost of adaptive BBHT stages `0, ..., s`. -/
def bbhtPrefixCost (s : ℕ) : ℕ := ∑ j ∈ range (s + 1), bbhtStageCost j

private theorem bbhtPrefixCost_ge (s : ℕ) : 9 * (s + 1) ≤ bbhtPrefixCost s := by
  unfold bbhtPrefixCost
  calc 9 * (s + 1) = ∑ _j ∈ range (s + 1), 9 := by simp [mul_comm]
    _ ≤ ∑ j ∈ range (s + 1), bbhtStageCost j :=
        sum_le_sum fun j _ => by unfold bbhtStageCost; omega

/-- Failure probability of adaptive BBHT stage `s` (3 independent sweeps at scale `2 ^ s`). -/
noncomputable def bbhtStageFailProb (N : ℕ) (hN : 0 < N) (x : Fin N → Bool) (s : ℕ) : ℝ :=
  ((1 - (bbhtStageRun N hN (2 ^ s) 1 Nat.zero_lt_one Nat.one_le_two_pow).markedProb x) *
    (1 - (bbhtStageRun N hN (2 ^ s) (2 ^ s) (by positivity) le_rfl).markedProb x)) ^ 3

private theorem bbhtStageFailProb_nonneg {N : ℕ} (hN : 0 < N) (x : Fin N → Bool) (s : ℕ) :
    0 ≤ bbhtStageFailProb N hN x s := by
  unfold bbhtStageFailProb
  have h1 := QuantumQueryRun.markedProb_le_one
    (bbhtStageRun N hN (2 ^ s) 1 Nat.zero_lt_one Nat.one_le_two_pow) x
  have h2 := QuantumQueryRun.markedProb_le_one
    (bbhtStageRun N hN (2 ^ s) (2 ^ s) (by positivity) le_rfl) x
  exact pow_nonneg (mul_nonneg (by linarith) (by linarith)) 3

private theorem bbhtStageFailProb_le_one {N : ℕ} (hN : 0 < N) (x : Fin N → Bool) (s : ℕ) :
    bbhtStageFailProb N hN x s ≤ 1 := by
  unfold bbhtStageFailProb
  have h1 := QuantumQueryRun.markedProb_le_one (bbhtStageRun N hN (2 ^ s) 1 Nat.zero_lt_one
    Nat.one_le_two_pow) x
  have h2 := QuantumQueryRun.markedProb_le_one (bbhtStageRun N hN (2 ^ s) (2 ^ s)
    (by positivity) le_rfl) x
  have h1n := QuantumQueryRun.markedProb_nonneg (bbhtStageRun N hN (2 ^ s) 1 Nat.zero_lt_one
    Nat.one_le_two_pow) x
  have h2n := QuantumQueryRun.markedProb_nonneg (bbhtStageRun N hN (2 ^ s) (2 ^ s)
    (by positivity) le_rfl) x
  exact pow_le_one₀ (mul_nonneg (by linarith) (by linarith)) (by nlinarith)

private theorem bbhtStageFailProb_le_27_64 {N : ℕ} (hN : 0 < N) {x : Fin N → Bool}
    (hx0 : 0 < weight x) {s : ℕ}
    (hs : Real.sqrt ((N : ℝ) / (2 * (weight x : ℝ))) ≤ (2 ^ s : ℝ)) :
    bbhtStageFailProb N hN x s ≤ 27 / 64 := by
  unfold bbhtStageFailProb
  have h1 := QuantumQueryRun.markedProb_le_one (bbhtStageRun N hN (2 ^ s) 1 Nat.zero_lt_one
    Nat.one_le_two_pow) x
  have h2 := QuantumQueryRun.markedProb_le_one (bbhtStageRun N hN (2 ^ s) (2 ^ s)
    (by positivity) le_rfl) x
  have h1n := QuantumQueryRun.markedProb_nonneg (bbhtStageRun N hN (2 ^ s) 1 Nat.zero_lt_one
    Nat.one_le_two_pow) x
  have h2n := QuantumQueryRun.markedProb_nonneg (bbhtStageRun N hN (2 ^ s) (2 ^ s)
    (by positivity) le_rfl) x
  have hprod : (1 - (bbhtStageRun N hN (2 ^ s) 1 Nat.zero_lt_one
        Nat.one_le_two_pow).markedProb x) *
      (1 - (bbhtStageRun N hN (2 ^ s) (2 ^ s) (by positivity) le_rfl).markedProb x) ≤ 3 / 4 := by
    by_cases hbig : N < 2 * weight x
    · have hp1 := @bbhtStageRun_one_markedProb_gt_half N (2 ^ s) hN Nat.one_le_two_pow x hbig
      nlinarith
    · push Not at hbig
      have hs' : Real.sqrt ((N : ℝ) / (2 * (weight x : ℝ))) ≤ ((2 ^ s : ℕ) : ℝ) := by
        simpa using hs
      have hp2 := bbhtStageRun_markedProb_ge_quarter hN (by positivity) le_rfl hx0 hbig hs'
      nlinarith
  calc _ ≤ (3 / 4 : ℝ) ^ 3 := pow_le_pow_left₀ (mul_nonneg (by linarith) (by linarith)) hprod 3
    _ = 27 / 64 := by norm_num

/-- Probability that adaptive BBHT fails all stages `0, ..., s - 1` and reaches stage `s`. -/
noncomputable def bbhtReachProb (N : ℕ) (hN : 0 < N) (x : Fin N → Bool) (s : ℕ) : ℝ :=
  ∏ j ∈ range s, bbhtStageFailProb N hN x j

private theorem bbhtReachProb_nonneg {N : ℕ} (hN : 0 < N) (x : Fin N → Bool) (s : ℕ) :
    0 ≤ bbhtReachProb N hN x s :=
  prod_nonneg fun j _ => bbhtStageFailProb_nonneg hN x j

private theorem bbhtReachProb_le_one {N : ℕ} (hN : 0 < N) (x : Fin N → Bool) (s : ℕ) :
    bbhtReachProb N hN x s ≤ 1 := by
  induction s with
  | zero => simp [bbhtReachProb]
  | succ k ih =>
    unfold bbhtReachProb at ih ⊢
    rw [prod_range_succ]
    have hnn := bbhtStageFailProb_nonneg hN x k
    have hle := bbhtStageFailProb_le_one hN x k
    have hknn := prod_nonneg fun j (_ : j ∈ range k) => bbhtStageFailProb_nonneg hN x j
    nlinarith

/-- Expected query count of adaptive BBHT on oracle `x`. -/
noncomputable def bbhtAdaptiveExp (N : ℕ) (hN : 0 < N) (x : Fin N → Bool) : ℝ :=
  ∑' s : ℕ, bbhtReachProb N hN x s * (bbhtStageCost s : ℝ)

/-- Adaptive BBHT expected queries are finite and bounded by `180 √(N / t) + 180` whenever
`t = weight x > 0`. -/
theorem bbhtAdaptiveExp_summable_and_le {N : ℕ} (hN : 0 < N) {x : Fin N → Bool}
    (hx0 : 0 < weight x) :
    Summable (fun s : ℕ => bbhtReachProb N hN x s * (bbhtStageCost s : ℝ)) ∧
    bbhtAdaptiveExp N hN x ≤ 180 * Real.sqrt ((N : ℝ) / (weight x : ℝ)) + 180 := by
  set s₀ := Nat.clog 2 ⌈Real.sqrt ((N : ℝ) / (2 * (weight x : ℝ)))⌉₊
  have hs₀_ge : Real.sqrt ((N : ℝ) / (2 * (weight x : ℝ))) ≤ (2 ^ s₀ : ℝ) := by
    have h1 : ⌈Real.sqrt ((N : ℝ) / (2 * (weight x : ℝ)))⌉₊ ≤ 2 ^ s₀ :=
      Nat.le_pow_clog (by norm_num) _
    exact (Nat.le_ceil _).trans (by exact_mod_cast h1)
  have htail_bound : ∀ k : ℕ,
      bbhtReachProb N hN x (k + s₀) * (bbhtStageCost (k + s₀) : ℝ) ≤
        (12 * (2 ^ s₀ : ℝ)) * (27 / 32 : ℝ) ^ k := by
    intro k
    have hreach : bbhtReachProb N hN x (k + s₀) ≤ (27 / 64 : ℝ) ^ k := by
      rw [Nat.add_comm k s₀]
      unfold bbhtReachProb
      rw [prod_range_add]
      have hpre : ∏ j ∈ range s₀, bbhtStageFailProb N hN x j ≤ 1 := bbhtReachProb_le_one hN x s₀
      have hpost : ∏ j ∈ range k, bbhtStageFailProb N hN x (s₀ + j) ≤ (27 / 64 : ℝ) ^ k := by
        induction k with
        | zero => simp
        | succ m ih =>
          rw [prod_range_succ, pow_succ]
          have h1 : bbhtStageFailProb N hN x (s₀ + m) ≤ 27 / 64 :=
            bbhtStageFailProb_le_27_64 hN hx0
              (hs₀_ge.trans (pow_le_pow_right₀ (by norm_num) (Nat.le_add_right s₀ m)))
          have hnn := bbhtStageFailProb_nonneg hN x (s₀ + m)
          have hmnn := prod_nonneg fun j (_ : j ∈ range m) =>
            bbhtStageFailProb_nonneg hN x (s₀ + j)
          nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 27 / 64) m]
      have hpost_nn := prod_nonneg fun j (_ : j ∈ range k) =>
        bbhtStageFailProb_nonneg hN x (s₀ + j)
      have hpre_nn := prod_nonneg fun j (_ : j ∈ range s₀) => bbhtStageFailProb_nonneg hN x j
      nlinarith
    have hcost : (bbhtStageCost (k + s₀) : ℝ) ≤ 12 * (2 ^ s₀ : ℝ) * (2 : ℝ) ^ k := by
      unfold bbhtStageCost
      push_cast
      rw [pow_add]
      have h1 : (1 : ℝ) ≤ (2 ^ s₀ : ℝ) * (2 : ℝ) ^ k := by
        have : (1 : ℝ) ≤ (2 : ℝ) ^ s₀ := one_le_pow₀ (by norm_num)
        have : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
        nlinarith
      linarith
    calc bbhtReachProb N hN x (k + s₀) * (bbhtStageCost (k + s₀) : ℝ)
        ≤ (27 / 64 : ℝ) ^ k * (12 * (2 ^ s₀ : ℝ) * (2 : ℝ) ^ k) :=
          mul_le_mul hreach hcost (by positivity) (by positivity)
      _ = (12 * (2 ^ s₀ : ℝ)) * ((27 / 64 : ℝ) * 2) ^ k := by rw [mul_pow]; ring
      _ = (12 * (2 ^ s₀ : ℝ)) * (27 / 32 : ℝ) ^ k := by norm_num
  have hgeom : Summable (fun k : ℕ => (12 * (2 ^ s₀ : ℝ)) * (27 / 32 : ℝ) ^ k) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  have htail_sum : Summable (fun k : ℕ =>
      bbhtReachProb N hN x (k + s₀) * (bbhtStageCost (k + s₀) : ℝ)) :=
    Summable.of_nonneg_of_le (fun k => mul_nonneg (bbhtReachProb_nonneg hN x _) (by positivity))
      htail_bound hgeom
  have hfull_sum : Summable (fun s : ℕ => bbhtReachProb N hN x s * (bbhtStageCost s : ℝ)) :=
    (summable_nat_add_iff s₀).mp htail_sum
  refine ⟨hfull_sum, ?_⟩
  unfold bbhtAdaptiveExp
  rw [← hfull_sum.sum_add_tsum_nat_add s₀]
  have hpre_le : ∑ s ∈ range s₀, bbhtReachProb N hN x s * (bbhtStageCost s : ℝ) ≤
      12 * (2 ^ s₀ : ℝ) := by
    calc ∑ s ∈ range s₀, bbhtReachProb N hN x s * (bbhtStageCost s : ℝ)
        ≤ ∑ s ∈ range s₀, (bbhtStageCost s : ℝ) :=
          sum_le_sum fun s _ =>
            mul_le_of_le_one_left (by positivity) (bbhtReachProb_le_one hN x s)
      _ = 3 * (∑ s ∈ range s₀, (2 : ℝ) ^ s) + 9 * (s₀ : ℝ) := by
          simp only [bbhtStageCost, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
            sum_add_distrib, ← mul_sum, sum_const, card_range, nsmul_eq_mul]; ring
      _ ≤ 3 * (2 ^ s₀ : ℝ) + 9 * (2 ^ s₀ : ℝ) := by
          have hsum2 : ∑ s ∈ range s₀, (2 : ℝ) ^ s = (2 : ℝ) ^ s₀ - 1 := by
            have := geom_sum_eq (by norm_num : (2 : ℝ) ≠ 1) s₀
            linarith
          have hs₀_le : (s₀ : ℝ) ≤ (2 : ℝ) ^ s₀ := by
            exact_mod_cast (Nat.lt_two_pow_self (n := s₀)).le
          linarith
      _ = 12 * (2 ^ s₀ : ℝ) := by ring
  have htail_le : ∑' k : ℕ, bbhtReachProb N hN x (k + s₀) * (bbhtStageCost (k + s₀) : ℝ) ≤
      (384 / 5 : ℝ) * (2 ^ s₀ : ℝ) := by
    calc ∑' k : ℕ, bbhtReachProb N hN x (k + s₀) * (bbhtStageCost (k + s₀) : ℝ)
        ≤ ∑' k : ℕ, (12 * (2 ^ s₀ : ℝ)) * (27 / 32 : ℝ) ^ k :=
          htail_sum.tsum_le_tsum htail_bound hgeom
      _ = (12 * (2 ^ s₀ : ℝ)) * (1 - 27 / 32 : ℝ)⁻¹ := by
          rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
      _ = (384 / 5 : ℝ) * (2 ^ s₀ : ℝ) := by ring
  have h2s₀_le : (2 ^ s₀ : ℝ) ≤ 2 * Real.sqrt ((N : ℝ) / (weight x : ℝ)) + 2 := by
    by_cases hs₀0 : s₀ = 0
    · rw [hs₀0, pow_zero]; linarith [Real.sqrt_nonneg ((N : ℝ) / (weight x : ℝ))]
    · have hlt : 2 ^ (s₀ - 1) < ⌈Real.sqrt ((N : ℝ) / (2 * (weight x : ℝ)))⌉₊ := by
        have hpos : 0 < s₀ := Nat.pos_of_ne_zero hs₀0
        exact (Nat.lt_clog_iff_pow_lt (by norm_num : 1 < 2)).mp (Nat.sub_lt hpos Nat.zero_lt_one)
      have hceil : (⌈Real.sqrt ((N : ℝ) / (2 * (weight x : ℝ)))⌉₊ : ℝ) <
          Real.sqrt ((N : ℝ) / (2 * (weight x : ℝ))) + 1 :=
        Nat.ceil_lt_add_one (by positivity)
      have hcast : ((2 ^ (s₀ - 1) : ℕ) : ℝ) <
          Real.sqrt ((N : ℝ) / (2 * (weight x : ℝ))) + 1 :=
        lt_trans (by exact_mod_cast hlt) hceil
      have hpow_eq : ((2 ^ s₀ : ℕ) : ℝ) = 2 * ((2 ^ (s₀ - 1) : ℕ) : ℝ) := by
        have : s₀ = (s₀ - 1) + 1 := by omega
        conv_lhs => rw [this, pow_succ]
        push_cast; ring
      have hsqrt_le : Real.sqrt ((N : ℝ) / (2 * (weight x : ℝ))) ≤
          Real.sqrt ((N : ℝ) / (weight x : ℝ)) := by
        apply Real.sqrt_le_sqrt
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have : (0 : ℝ) ≤ (N : ℝ) * (weight x : ℝ) := by positivity
        linarith
      push_cast at hcast hpow_eq ⊢
      linarith
  have hsum_cast : (∑ i ∈ range s₀, bbhtReachProb N hN x i * (bbhtStageCost i : ℝ)) +
      (∑' i : ℕ, bbhtReachProb N hN x (i + s₀) * (bbhtStageCost (i + s₀) : ℝ)) ≤
      (12 + 384 / 5 : ℝ) * (2 ^ s₀ : ℝ) := by
    linarith [hpre_le, htail_le]
  have hpow_nn : (0 : ℝ) ≤ (2 ^ s₀ : ℝ) := by positivity
  linarith

/-- Number of adaptive BBHT stages whose cumulative cost fits within budget `B`. -/
noncomputable def dhStageCount (B : ℕ) : ℕ :=
  Nat.find (⟨B, lt_of_lt_of_le (by omega) (bbhtPrefixCost_ge B)⟩ : ∃ s, B < bbhtPrefixCost s)

private theorem dhStageCount_lt {B s : ℕ} (hs : s < dhStageCount B) :
    bbhtPrefixCost s ≤ B := by
  unfold dhStageCount at hs
  exact not_lt.mp (Nat.find_min (⟨B, lt_of_lt_of_le (by omega) (bbhtPrefixCost_ge B)⟩ :
    ∃ s, B < bbhtPrefixCost s) hs)

private theorem lt_bbhtPrefixCost_dhStageCount (B : ℕ) : B < bbhtPrefixCost (dhStageCount B) := by
  unfold dhStageCount
  exact Nat.find_spec (⟨B, lt_of_lt_of_le (by omega) (bbhtPrefixCost_ge B)⟩ :
    ∃ s, B < bbhtPrefixCost s)

/-- Exact recursive expected query count of the Dürr–Høyer algorithm starting from threshold `y`
(justified by exact marked-item uniformity `bbhtStageRun_uniform_marked`). -/
noncomputable def durrHoyerExp (N : ℕ) (hN : 0 < N) (f : Fin N → ℝ) (y : Fin N) : ℝ :=
  if weight (betterOracle f y) = 0 then 0
  else
    bbhtAdaptiveExp N hN (betterOracle f y) +
      (weight (betterOracle f y) : ℝ)⁻¹ *
        ∑ z ∈ univ.filter (fun i : Fin N => f i < f y),
          if _hlt : f z < f y then durrHoyerExp N hN f z else 0
termination_by weight (betterOracle f y)
decreasing_by exact weight_betterOracle_lt _hlt

/-- Exact failure probability of a budget-`B` truncated Dürr–Høyer run starting from `y` to reach a
global minimum (`weight (betterOracle f ·) = 0`). -/
noncomputable def dhTruncFailProb (N : ℕ) (hN : 0 < N) (f : Fin N → ℝ) (y : Fin N) (B : ℕ) : ℝ :=
  if weight (betterOracle f y) = 0 then 0
  else
    let x := betterOracle f y
    let K := dhStageCount B
    bbhtReachProb N hN x K +
      ∑ s ∈ range K, bbhtReachProb N hN x s * (1 - bbhtStageFailProb N hN x s) *
        ((weight x : ℝ)⁻¹ *
          ∑ z ∈ univ.filter (fun i : Fin N => f i < f y),
            if _hlt : f z < f y then dhTruncFailProb N hN f z (B - bbhtPrefixCost s) else 0)
termination_by weight (betterOracle f y)
decreasing_by exact weight_betterOracle_lt _hlt

private theorem sum_reach_diff_eq {N : ℕ} (hN : 0 < N) (x : Fin N → Bool) (K : ℕ) :
    ∑ s ∈ range K, bbhtReachProb N hN x s * (1 - bbhtStageFailProb N hN x s) =
      1 - bbhtReachProb N hN x K := by
  induction K with
  | zero => simp [bbhtReachProb]
  | succ k ih =>
    rw [sum_range_succ, ih]
    have hsucc : bbhtReachProb N hN x (k + 1) =
        bbhtReachProb N hN x k * bbhtStageFailProb N hN x k := prod_range_succ _ k
    linarith

private theorem sum_reach_abel {N : ℕ} (hN : 0 < N) (x : Fin N → Bool) (K : ℕ) :
    (∑ s ∈ range K, bbhtReachProb N hN x s * (1 - bbhtStageFailProb N hN x s) *
        (bbhtPrefixCost s : ℝ)) +
      bbhtReachProb N hN x K * (bbhtPrefixCost K : ℝ) =
    ∑ s ∈ range (K + 1), bbhtReachProb N hN x s * (bbhtStageCost s : ℝ) := by
  induction K with
  | zero => simp [bbhtReachProb, bbhtPrefixCost]
  | succ k ih =>
    have hreach : bbhtReachProb N hN x (k + 1) =
        bbhtReachProb N hN x k * bbhtStageFailProb N hN x k := prod_range_succ _ k
    have hpref : (bbhtPrefixCost (k + 1) : ℝ) =
        (bbhtPrefixCost k : ℝ) + (bbhtStageCost (k + 1) : ℝ) := by
      unfold bbhtPrefixCost; rw [sum_range_succ]; push_cast; rfl
    rw [sum_range_succ, sum_range_succ (n := k + 1), ← ih, hreach, hpref]
    ring

/-- `dhTruncFailProb` lies in `[0, 1]`. -/
theorem dhTruncFailProb_mem_Icc {N : ℕ} (hN : 0 < N) (f : Fin N → ℝ) (y : Fin N) (B : ℕ) :
    0 ≤ dhTruncFailProb N hN f y B ∧ dhTruncFailProb N hN f y B ≤ 1 := by
  induction hr : weight (betterOracle f y) using Nat.strong_induction_on generalizing y B with
  | ind r ih =>
    unfold dhTruncFailProb
    split_ifs with h0
    · exact ⟨le_rfl, zero_le_one⟩
    · set x := betterOracle f y; set K := dhStageCount B
      set S := univ.filter (fun i : Fin N => f i < f y)
      have hcard : S.card = weight x := rfl
      have hw_pos : (0 : ℝ) < weight x := Nat.cast_pos.mpr (Nat.pos_of_ne_zero h0)
      have havg_nn : ∀ s ∈ range K, 0 ≤ (weight x : ℝ)⁻¹ * ∑ z ∈ S,
          (if hlt : f z < f y then dhTruncFailProb N hN f z (B - bbhtPrefixCost s) else 0) :=
        fun s _ => mul_nonneg (by positivity) (sum_nonneg fun z hz => by
          have hlt : f z < f y := (mem_filter.mp hz).2
          simp only [hlt, ↓reduceDIte]; exact (ih _ (hr ▸ weight_betterOracle_lt hlt) z _ rfl).1)
      have havg_le : ∀ s ∈ range K, (weight x : ℝ)⁻¹ * ∑ z ∈ S,
          (if hlt : f z < f y then dhTruncFailProb N hN f z (B - bbhtPrefixCost s) else 0) ≤ 1 :=
        fun s _ => calc _ ≤ (weight x : ℝ)⁻¹ * ∑ _z ∈ S, (1 : ℝ) :=
            mul_le_mul_of_nonneg_left (sum_le_sum fun z hz => by
              have hlt : f z < f y := (mem_filter.mp hz).2
              simp only [hlt, ↓reduceDIte]
              exact (ih _ (hr ▸ weight_betterOracle_lt hlt) z _ rfl).2) (by positivity)
          _ = 1 := by rw [sum_const, nsmul_eq_mul, mul_one, hcard, inv_mul_cancel₀ hw_pos.ne']
      refine ⟨add_nonneg (bbhtReachProb_nonneg hN x K) (sum_nonneg fun s hs =>
          mul_nonneg (mul_nonneg (bbhtReachProb_nonneg hN x s)
            (by linarith [bbhtStageFailProb_le_one hN x s])) (havg_nn s hs)), ?_⟩
      calc _ ≤ bbhtReachProb N hN x K +
            ∑ s ∈ range K, bbhtReachProb N hN x s * (1 - bbhtStageFailProb N hN x s) * 1 :=
          add_le_add le_rfl (sum_le_sum fun s hs => mul_le_mul_of_nonneg_left (havg_le s hs)
            (mul_nonneg (bbhtReachProb_nonneg hN x s)
              (by linarith [bbhtStageFailProb_le_one hN x s])))
        _ = 1 := by simp only [mul_one, sum_reach_diff_eq hN x K]; ring

/-- Exact finite-budget Markov inequality for Dürr–Høyer:
`B * dhTruncFailProb N hN f y B ≤ durrHoyerExp N hN f y`. -/
theorem budget_mul_dhTruncFailProb_le {N : ℕ} (hN : 0 < N) (f : Fin N → ℝ) (y : Fin N) (B : ℕ) :
    (B : ℝ) * dhTruncFailProb N hN f y B ≤ durrHoyerExp N hN f y := by
  induction hr : weight (betterOracle f y) using Nat.strong_induction_on generalizing y B with
  | ind r ih =>
    unfold dhTruncFailProb durrHoyerExp
    split_ifs with h0
    · simp
    · set x := betterOracle f y
      set K := dhStageCount B
      have hx0 : 0 < weight x := Nat.pos_of_ne_zero h0
      have hw_pos : (0 : ℝ) < weight x := Nat.cast_pos.mpr hx0
      have hcard : (univ.filter fun i : Fin N => f i < f y).card = weight x := rfl
      rw [mul_add, mul_sum]
      have hterm_split : ∀ s ∈ range K,
          (B : ℝ) * (bbhtReachProb N hN x s * (1 - bbhtStageFailProb N hN x s) *
            ((weight x : ℝ)⁻¹ * ∑ z ∈ univ.filter (fun i : Fin N => f i < f y),
              if hlt : f z < f y then dhTruncFailProb N hN f z (B - bbhtPrefixCost s) else 0)) ≤
          bbhtReachProb N hN x s * (1 - bbhtStageFailProb N hN x s) * (bbhtPrefixCost s : ℝ) +
            bbhtReachProb N hN x s * (1 - bbhtStageFailProb N hN x s) *
              ((weight x : ℝ)⁻¹ * ∑ z ∈ univ.filter (fun i : Fin N => f i < f y),
                if hlt : f z < f y then durrHoyerExp N hN f z else 0) := by
        intro s hs
        have hs_le : bbhtPrefixCost s ≤ B := dhStageCount_lt (mem_range.mp hs)
        have hB_eq : (B : ℝ) = (bbhtPrefixCost s : ℝ) + ((B - bbhtPrefixCost s : ℕ) : ℝ) := by
          exact_mod_cast (Nat.add_sub_of_le hs_le).symm
        have hcoef : 0 ≤ bbhtReachProb N hN x s * (1 - bbhtStageFailProb N hN x s) :=
          mul_nonneg (bbhtReachProb_nonneg hN x s) (by linarith [bbhtStageFailProb_le_one hN x s])
        have havg_le1 : (weight x : ℝ)⁻¹ * ∑ z ∈ univ.filter (fun i : Fin N => f i < f y),
            (if hlt : f z < f y then dhTruncFailProb N hN f z (B - bbhtPrefixCost s) else 0) ≤
              1 := by
          calc _ ≤ (weight x : ℝ)⁻¹ *
                ∑ _z ∈ univ.filter (fun i : Fin N => f i < f y), (1 : ℝ) := by
                refine mul_le_mul_of_nonneg_left (sum_le_sum fun z hz => ?_) (by positivity)
                have hlt : f z < f y := (mem_filter.mp hz).2
                simp only [hlt, ↓reduceDIte]
                exact (dhTruncFailProb_mem_Icc hN f z _).2
            _ = 1 := by rw [sum_const, nsmul_eq_mul, mul_one, hcard, inv_mul_cancel₀ hw_pos.ne']
        have hrem_le : ((B - bbhtPrefixCost s : ℕ) : ℝ) *
            ((weight x : ℝ)⁻¹ * ∑ z ∈ univ.filter (fun i : Fin N => f i < f y),
              if hlt : f z < f y then dhTruncFailProb N hN f z (B - bbhtPrefixCost s) else 0) ≤
            (weight x : ℝ)⁻¹ * ∑ z ∈ univ.filter (fun i : Fin N => f i < f y),
              if hlt : f z < f y then durrHoyerExp N hN f z else 0 := by
          rw [mul_left_comm, mul_sum]
          refine mul_le_mul_of_nonneg_left (sum_le_sum fun z hz => ?_) (by positivity)
          have hlt : f z < f y := (mem_filter.mp hz).2
          simp only [hlt, ↓reduceDIte]
          exact ih _ (hr ▸ weight_betterOracle_lt hlt) z _ rfl
        rw [hB_eq, add_mul]
        have h1 : (bbhtPrefixCost s : ℝ) * (bbhtReachProb N hN x s *
            (1 - bbhtStageFailProb N hN x s) * ((weight x : ℝ)⁻¹ *
              ∑ z ∈ univ.filter (fun i : Fin N => f i < f y),
                if hlt : f z < f y then dhTruncFailProb N hN f z (B - bbhtPrefixCost s) else 0)) ≤
            bbhtReachProb N hN x s * (1 - bbhtStageFailProb N hN x s) *
              (bbhtPrefixCost s : ℝ) := by
          have := mul_le_mul_of_nonneg_left havg_le1
            (mul_nonneg hcoef (Nat.cast_nonneg (bbhtPrefixCost s)))
          linarith
        have h2 : ((B - bbhtPrefixCost s : ℕ) : ℝ) * (bbhtReachProb N hN x s *
            (1 - bbhtStageFailProb N hN x s) * ((weight x : ℝ)⁻¹ *
              ∑ z ∈ univ.filter (fun i : Fin N => f i < f y),
                if hlt : f z < f y then dhTruncFailProb N hN f z (B - bbhtPrefixCost s) else 0)) ≤
            bbhtReachProb N hN x s * (1 - bbhtStageFailProb N hN x s) *
              ((weight x : ℝ)⁻¹ * ∑ z ∈ univ.filter (fun i : Fin N => f i < f y),
                if hlt : f z < f y then durrHoyerExp N hN f z else 0) := by
          have := mul_le_mul_of_nonneg_left hrem_le hcoef
          linarith
        linarith
      have hB_lt : (B : ℝ) ≤ (bbhtPrefixCost K : ℝ) := by
        exact_mod_cast (lt_bbhtPrefixCost_dhStageCount B).le
      have hfirst : (B : ℝ) * bbhtReachProb N hN x K +
          ∑ s ∈ range K, bbhtReachProb N hN x s * (1 - bbhtStageFailProb N hN x s) *
            (bbhtPrefixCost s : ℝ) ≤ bbhtAdaptiveExp N hN x := by
        have h1 : (B : ℝ) * bbhtReachProb N hN x K ≤
            bbhtReachProb N hN x K * (bbhtPrefixCost K : ℝ) := by
          rw [mul_comm (bbhtReachProb N hN x K)]
          exact mul_le_mul_of_nonneg_right hB_lt (bbhtReachProb_nonneg hN x K)
        have habel := sum_reach_abel hN x K
        have hsumm := (bbhtAdaptiveExp_summable_and_le hN hx0).1
        have htsum : ∑ s ∈ range (K + 1), bbhtReachProb N hN x s * (bbhtStageCost s : ℝ) ≤
            bbhtAdaptiveExp N hN x :=
          hsumm.sum_le_tsum (range (K + 1)) fun s _ =>
            mul_nonneg (bbhtReachProb_nonneg hN x s) (by positivity)
        linarith
      have hrec_nn : 0 ≤ (weight x : ℝ)⁻¹ * ∑ z ∈ univ.filter (fun i : Fin N => f i < f y),
          if hlt : f z < f y then durrHoyerExp N hN f z else 0 := by
        refine mul_nonneg (by positivity) (sum_nonneg fun z hz => ?_)
        have hlt : f z < f y := (mem_filter.mp hz).2
        simp only [hlt, ↓reduceDIte]
        have h0z := ih _ (hr ▸ weight_betterOracle_lt hlt) z 0 rfl
        simp only [Nat.cast_zero, zero_mul] at h0z
        exact h0z
      have hsecond : ∑ s ∈ range K, bbhtReachProb N hN x s * (1 - bbhtStageFailProb N hN x s) *
          ((weight x : ℝ)⁻¹ * ∑ z ∈ univ.filter (fun i : Fin N => f i < f y),
            if hlt : f z < f y then durrHoyerExp N hN f z else 0) ≤
          (weight x : ℝ)⁻¹ * ∑ z ∈ univ.filter (fun i : Fin N => f i < f y),
            if hlt : f z < f y then durrHoyerExp N hN f z else 0 := by
        rw [← sum_mul, sum_reach_diff_eq hN x K]
        exact mul_le_of_le_one_left hrec_nn (by linarith [bbhtReachProb_nonneg hN x K])
      have hsum_le := sum_le_sum hterm_split
      rw [sum_add_distrib] at hsum_le
      linarith

/-- Rank-indexed closed-form upper bound for Dürr–Høyer expected query count:
`dhBound N 0 = 0`, `dhBound N (r + 1) = c(r + 1) + ∑_{j = 1}^r c(j) / (j + 1)`. -/
noncomputable def dhStepCost (N r : ℕ) : ℝ :=
  180 * Real.sqrt ((N : ℝ) / (r : ℝ)) + 180

/-- Closed-form Dürr–Høyer rank upper bound. -/
noncomputable def dhBound (N : ℕ) : ℕ → ℝ
  | 0 => 0
  | r + 1 => dhStepCost N (r + 1) + ∑ j ∈ range r, dhStepCost N (j + 1) / ((j + 2 : ℕ) : ℝ)

private theorem dhBound_recurrence (N r : ℕ) :
    dhBound N (r + 1) =
      dhStepCost N (r + 1) + ((r + 1 : ℝ))⁻¹ * ∑ j ∈ range (r + 1), dhBound N j := by
  suffices hsum : ∀ m : ℕ,
      ((m + 1 : ℝ))⁻¹ * ∑ j ∈ range (m + 1), dhBound N j =
        ∑ j ∈ range m, dhStepCost N (j + 1) / ((j + 2 : ℕ) : ℝ) by
    rw [hsum r]; rfl
  intro m
  induction m with
  | zero => simp [dhBound]
  | succ k ih =>
    have hk1 : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hk2 : ((k + 2 : ℕ) : ℝ) ≠ 0 := by positivity
    have hbd : dhBound N (k + 1) = dhStepCost N (k + 1) +
        ((k + 1 : ℝ))⁻¹ * ∑ j ∈ range (k + 1), dhBound N j := by
      rw [ih]; rfl
    rw [show ∑ j ∈ range (k + 2), dhBound N j =
        (∑ j ∈ range (k + 1), dhBound N j) + dhBound N (k + 1) from sum_range_succ _ (k + 1),
      hbd,
      show ∑ j ∈ range (k + 1), dhStepCost N (j + 1) / ((j + 2 : ℕ) : ℝ) =
        (∑ j ∈ range k, dhStepCost N (j + 1) / ((j + 2 : ℕ) : ℝ)) +
          dhStepCost N (k + 1) / ((k + 2 : ℕ) : ℝ) from sum_range_succ _ k,
      ← ih]
    set S := ∑ j ∈ range (k + 1), dhBound N j
    push_cast at hk1 hk2 ⊢
    field_simp [hk1, hk2]
    ring

private theorem dhBound_mono (N : ℕ) {a b : ℕ} (hab : a ≤ b) : dhBound N a ≤ dhBound N b := by
  suffices hstep : ∀ k : ℕ, dhBound N k ≤ dhBound N (k + 1) by
    induction hab with
    | refl => exact le_rfl
    | step _ ih => exact ih.trans (hstep _)
  intro k
  cases k with
  | zero => simp only [dhBound, range_zero, sum_empty, add_zero, dhStepCost]; positivity
  | succ r =>
    simp only [dhBound, sum_range_succ]
    suffices hdiff : 0 ≤ dhStepCost N (r + 2) - dhStepCost N (r + 1) +
        dhStepCost N (r + 1) / ((r + 2 : ℕ) : ℝ) by linarith
    unfold dhStepCost
    have hr1 : (0 : ℝ) < (r + 1 : ℝ) := by positivity
    have hr2 : (0 : ℝ) < (r + 2 : ℝ) := by positivity
    have hsqrt_ineq : 0 ≤ Real.sqrt ((N : ℝ) / (r + 2 : ℝ)) - Real.sqrt ((N : ℝ) / (r + 1 : ℝ)) +
        Real.sqrt ((N : ℝ) / (r + 1 : ℝ)) / (r + 2 : ℝ) := by
      rw [Real.sqrt_div (Nat.cast_nonneg N), Real.sqrt_div (Nat.cast_nonneg N)]
      have hs1 : Real.sqrt (r + 1 : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hr1).ne'
      have hs2 : Real.sqrt (r + 2 : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hr2).ne'
      have hfactor : Real.sqrt N / Real.sqrt (r + 2) - Real.sqrt N / Real.sqrt (r + 1) +
          Real.sqrt N / Real.sqrt (r + 1) / (r + 2) =
          Real.sqrt N * (1 / Real.sqrt (r + 2) - 1 / Real.sqrt (r + 1) +
            1 / ((r + 2) * Real.sqrt (r + 1))) := by
        field_simp [hs1, hs2, hr2.ne']
      rw [hfactor]
      refine mul_nonneg (Real.sqrt_nonneg _) ?_
      have hnum : (0 : ℝ) ≤ Real.sqrt ((r + 1 : ℝ) * (r + 2 : ℝ)) - (r + 1 : ℝ) := by
        have hsq : (r + 1 : ℝ) ^ 2 ≤ (r + 1 : ℝ) * (r + 2 : ℝ) := by nlinarith
        have := Real.sqrt_le_sqrt hsq
        rw [Real.sqrt_sq hr1.le] at this
        linarith
      have hrew : 1 / Real.sqrt (r + 2) - 1 / Real.sqrt (r + 1) +
          1 / ((r + 2) * Real.sqrt (r + 1)) =
          (Real.sqrt ((r + 1 : ℝ) * (r + 2 : ℝ)) - (r + 1 : ℝ)) /
            ((r + 2 : ℝ) * Real.sqrt (r + 1 : ℝ)) := by
        rw [Real.sqrt_mul hr1.le]
        have hsq2 : Real.sqrt (r + 2 : ℝ) * Real.sqrt (r + 2 : ℝ) = (r + 2 : ℝ) :=
          Real.mul_self_sqrt hr2.le
        field_simp [hs1, hs2, hr2.ne']
        calc (r + 2 : ℝ) * (Real.sqrt (r + 1) - Real.sqrt (r + 2)) + Real.sqrt (r + 2)
            = (Real.sqrt (r + 2) * Real.sqrt (r + 2)) * Real.sqrt (r + 1) -
                (r + 2 : ℝ) * Real.sqrt (r + 2) + Real.sqrt (r + 2) := by rw [hsq2]; ring
          _ = Real.sqrt (r + 2) * (Real.sqrt (r + 2) * Real.sqrt (r + 1) - (r + 1 : ℝ)) := by ring
      rw [hrew]
      exact div_nonneg hnum (by positivity)
    push_cast
    have hsplit_eq : (180 * Real.sqrt ((N : ℝ) / ((r : ℝ) + 1)) + 180) / ((r : ℝ) + 2) =
        180 * (Real.sqrt ((N : ℝ) / ((r : ℝ) + 1)) / ((r : ℝ) + 2)) + 180 / ((r : ℝ) + 2) := by
      ring
    have hconst : (0 : ℝ) ≤ 180 / ((r : ℝ) + 2) := by positivity
    linarith

private theorem exists_sorted_nodup_list {α : Type*} (S : Finset α) (f : α → ℝ) :
    ∃ l : List α, l.Nodup ∧ (∀ x, x ∈ l ↔ x ∈ S) ∧ l.Pairwise (fun a b => f a ≤ f b) := by
  classical
  induction hn : S.card using Nat.strong_induction_on generalizing S with
  | ind n ih =>
    by_cases hS : S.Nonempty
    · obtain ⟨m, hmS, hmin⟩ := S.exists_min_image f hS
      have hcard : (S.erase m).card < n := by rw [← hn]; exact card_erase_lt_of_mem hmS
      obtain ⟨l, hnodup, hmem, hpair⟩ := ih _ hcard (S.erase m) rfl
      refine ⟨m :: l, List.nodup_cons.mpr ⟨fun hm => (mem_erase.mp ((hmem m).mp hm)).1 rfl, hnodup⟩,
        fun x => ?_, List.pairwise_cons.mpr ⟨fun y hy => hmin y (mem_of_mem_erase ((hmem y).mp hy)),
          hpair⟩⟩
      simp only [List.mem_cons, hmem, mem_erase]
      exact ⟨fun h => h.elim (fun heq => heq ▸ hmS) (fun h => h.2),
        fun hx => if hxm : x = m then Or.inl hxm else Or.inr ⟨hxm, hx⟩⟩
    · rw [not_nonempty_iff_eq_empty] at hS
      subst hS
      exact ⟨[], List.nodup_nil, by simp, List.Pairwise.nil⟩

/-- Expected query count of Dürr–Høyer is bounded by `dhBound N (weight (betterOracle f y))` for
every function `f : Fin N → ℝ` (including arbitrary ties). -/
theorem durrHoyerExp_le_dhBound {N : ℕ} (hN : 0 < N) (f : Fin N → ℝ) (y : Fin N) :
    durrHoyerExp N hN f y ≤ dhBound N (weight (betterOracle f y)) := by
  induction hr : weight (betterOracle f y) using Nat.strong_induction_on generalizing y with
  | ind r ih =>
    unfold durrHoyerExp
    split_ifs with h0
    · rw [← hr, h0]; simp [dhBound]
    · set x := betterOracle f y
      have hx0 : 0 < weight x := Nat.pos_of_ne_zero h0
      have hr_pos : 0 < r := hr ▸ hx0
      obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
      rw [dhBound_recurrence N r']
      have hstep : bbhtAdaptiveExp N hN x ≤ dhStepCost N (r' + 1) := by
        have h := (bbhtAdaptiveExp_summable_and_le hN hx0).2
        unfold dhStepCost
        rw [← hr]; exact_mod_cast h
      set S := univ.filter (fun i : Fin N => f i < f y)
      have hScard : S.card = r' + 1 := hr
      obtain ⟨l, hnodup, hmem, hpair⟩ := exists_sorted_nodup_list S f
      have hlen : l.length = r' + 1 := by
        rw [← List.toFinset_card_of_nodup hnodup, ← hScard]
        congr 1; ext z; simp [hmem]
      have hsum_eq : ∑ z ∈ S, (if hlt : f z < f y then durrHoyerExp N hN f z else 0) =
          ∑ j : Fin l.length, durrHoyerExp N hN f l[j.1] := by
        symm
        refine Finset.sum_bij (fun (j : Fin l.length) _ => l[j.1]) ?_ ?_ ?_ ?_
        · intro j _; exact (hmem _).mp (List.getElem_mem j.2)
        · intro j₁ _ j₂ _ heq
          exact Fin.ext ((List.Nodup.getElem_inj_iff hnodup).mp heq)
        · intro z hz
          obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem ((hmem z).mpr hz)
          exact ⟨⟨k, hk⟩, mem_univ _, rfl⟩
        · intro j _
          have hlt : f l[j.1] < f y := (mem_filter.mp ((hmem _).mp (List.getElem_mem j.2))).2
          simp only [hlt, ↓reduceDIte]
      have hrank_le : ∀ j : Fin l.length, weight (betterOracle f l[j.1]) ≤ j.1 := by
        intro j
        have hsub : (univ.filter fun i : Fin N => betterOracle f l[j.1] i = true) ⊆
            (range j.1).image (fun k => if hk : k < l.length then l[k] else y) := by
          intro u hu
          have hfu : f u < f l[j.1] := by simpa [betterOracle] using (mem_filter.mp hu).2
          have hfj : f l[j.1] < f y := (mem_filter.mp ((hmem _).mp (List.getElem_mem j.2))).2
          have hu_l : u ∈ l := (hmem u).mpr (mem_filter.mpr ⟨mem_univ u, hfu.trans hfj⟩)
          obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hu_l
          have hkj : k < j.1 := by
            by_contra hge
            push Not at hge
            rcases eq_or_lt_of_le hge with rfl | hlt_jk
            · exact lt_irrefl _ hfu
            · have hle := List.pairwise_iff_getElem.mp hpair j.1 k j.2 hk hlt_jk
              linarith
          exact mem_image.mpr ⟨k, mem_range.mpr hkj, by simp [hk]⟩
        exact (card_le_card hsub).trans ((card_image_le).trans (by simp))
      have hsum_le : ∑ z ∈ S, (if hlt : f z < f y then durrHoyerExp N hN f z else 0) ≤
          ∑ j ∈ range (r' + 1), dhBound N j := by
        rw [hsum_eq, ← hlen, ← Fin.sum_univ_eq_sum_range (dhBound N) l.length]
        refine sum_le_sum fun j _ => ?_
        have hlt_y : f l[j.1] < f y := (mem_filter.mp ((hmem _).mp (List.getElem_mem j.2))).2
        have hih := ih _ (hr ▸ weight_betterOracle_lt hlt_y) l[j.1] rfl
        exact hih.trans (dhBound_mono N (hrank_le j))
      have hcast_w : (weight x : ℝ) = (r' + 1 : ℝ) := by exact_mod_cast hr
      rw [hcast_w]
      have hmul := mul_le_mul_of_nonneg_left hsum_le (by positivity : (0 : ℝ) ≤ ((r' + 1 : ℝ))⁻¹)
      linarith

/-- Explicit `O(√N)` upper bound on `dhBound N r` for every `r ≤ N` (`1 ≤ N`). -/
theorem dhBound_le_sqrt {N r : ℕ} (hN : 0 < N) (hr : r ≤ N) :
    dhBound N r ≤ 1080 * Real.sqrt N := by
  have hN_ge1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hsqrt_ge1 : (1 : ℝ) ≤ Real.sqrt N := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hN_ge1
  cases r with
  | zero => simp only [dhBound]; positivity
  | succ m =>
    unfold dhBound
    have hfirst : dhStepCost N (m + 1) ≤ 180 * Real.sqrt N + 180 := by
      unfold dhStepCost
      have hdiv : (N : ℝ) / ((m + 1 : ℕ) : ℝ) ≤ N :=
        div_le_self (Nat.cast_nonneg N) (by exact_mod_cast Nat.succ_pos m)
      linarith [Real.sqrt_le_sqrt hdiv]
    have hsum1 : ∑ j ∈ range m, Real.sqrt ((N : ℝ) / ((j + 1 : ℕ) : ℝ)) / ((j + 2 : ℕ) : ℝ) ≤
        2 * Real.sqrt N := by
      have htele_aux : ∀ n : ℕ,
          ∑ j ∈ range n, (1 / Real.sqrt (j + 1 : ℝ) - 1 / Real.sqrt (j + 2 : ℝ)) =
            1 - 1 / Real.sqrt (n + 1 : ℝ) := by
        intro n
        induction n with
        | zero => simp
        | succ t ih =>
          rw [sum_range_succ, ih]
          push_cast
          have : (t : ℝ) + 1 + 1 = (t : ℝ) + 2 := by ring
          rw [this]; ring
      have htele : ∑ j ∈ range m,
          (2 * Real.sqrt N * (1 / Real.sqrt (j + 1 : ℝ) - 1 / Real.sqrt (j + 2 : ℝ))) =
          2 * Real.sqrt N * (1 - 1 / Real.sqrt (m + 1 : ℝ)) := by
        rw [← mul_sum, htele_aux]
      have hterm : ∀ j ∈ range m,
          Real.sqrt ((N : ℝ) / ((j + 1 : ℕ) : ℝ)) / ((j + 2 : ℕ) : ℝ) ≤
            2 * Real.sqrt N * (1 / Real.sqrt (j + 1 : ℝ) - 1 / Real.sqrt (j + 2 : ℝ)) := by
        intro j _
        rw [Real.sqrt_div (Nat.cast_nonneg N)]
        have hj1 : (0 : ℝ) < (j + 1 : ℝ) := by positivity
        have hj2 : (0 : ℝ) < (j + 2 : ℝ) := by positivity
        have hs1 : 0 < Real.sqrt (j + 1 : ℝ) := Real.sqrt_pos.mpr hj1
        have hs2 : 0 < Real.sqrt (j + 2 : ℝ) := Real.sqrt_pos.mpr hj2
        have hle_s : Real.sqrt (j + 1 : ℝ) ≤ Real.sqrt (j + 2 : ℝ) :=
          Real.sqrt_le_sqrt (by linarith)
        have hdiff_id : (1 / Real.sqrt (j + 1 : ℝ) - 1 / Real.sqrt (j + 2 : ℝ)) *
            (Real.sqrt (j + 1 : ℝ) * Real.sqrt (j + 2 : ℝ) *
              (Real.sqrt (j + 1 : ℝ) + Real.sqrt (j + 2 : ℝ))) = 1 := by
          have hsq1 : Real.sqrt (j + 1 : ℝ) ^ 2 = (j + 1 : ℝ) := Real.sq_sqrt hj1.le
          have hsq2 : Real.sqrt (j + 2 : ℝ) ^ 2 = (j + 2 : ℝ) := Real.sq_sqrt hj2.le
          field_simp [hs1.ne', hs2.ne']
          nlinarith [hsq1, hsq2]
        have hden : Real.sqrt (j + 1 : ℝ) * Real.sqrt (j + 2 : ℝ) *
            (Real.sqrt (j + 1 : ℝ) + Real.sqrt (j + 2 : ℝ)) ≤
            2 * (Real.sqrt (j + 1 : ℝ) * (j + 2 : ℝ)) := by
          have hsq2 : Real.sqrt (j + 2 : ℝ) * Real.sqrt (j + 2 : ℝ) = (j + 2 : ℝ) :=
            Real.mul_self_sqrt hj2.le
          have hmul : Real.sqrt (j + 2 : ℝ) * (Real.sqrt (j + 1 : ℝ) + Real.sqrt (j + 2 : ℝ)) ≤
              2 * (j + 2 : ℝ) := by nlinarith [hsq2, hs2, hle_s]
          have := mul_le_mul_of_nonneg_left hmul hs1.le
          linarith
        have hinv : 1 / (Real.sqrt (j + 1 : ℝ) * (j + 2 : ℝ)) ≤
            2 * (1 / Real.sqrt (j + 1 : ℝ) - 1 / Real.sqrt (j + 2 : ℝ)) := by
          have hpos_d : 0 < Real.sqrt (j + 1 : ℝ) * Real.sqrt (j + 2 : ℝ) *
              (Real.sqrt (j + 1 : ℝ) + Real.sqrt (j + 2 : ℝ)) := by positivity
          have h1 : 1 / (2 * (Real.sqrt (j + 1 : ℝ) * (j + 2 : ℝ))) ≤
              1 / (Real.sqrt (j + 1 : ℝ) * Real.sqrt (j + 2 : ℝ) *
                (Real.sqrt (j + 1 : ℝ) + Real.sqrt (j + 2 : ℝ))) :=
            one_div_le_one_div_of_le hpos_d hden
          have h2 : 1 / (Real.sqrt (j + 1 : ℝ) * Real.sqrt (j + 2 : ℝ) *
                (Real.sqrt (j + 1 : ℝ) + Real.sqrt (j + 2 : ℝ))) =
              1 / Real.sqrt (j + 1 : ℝ) - 1 / Real.sqrt (j + 2 : ℝ) := by
            rw [div_eq_iff hpos_d.ne']; linarith [hdiff_id]
          rw [h2] at h1
          have h3 : 1 / (Real.sqrt (j + 1 : ℝ) * (j + 2 : ℝ)) =
              2 * (1 / (2 * (Real.sqrt (j + 1 : ℝ) * (j + 2 : ℝ)))) := by
            field_simp [hs1.ne', hj2.ne']
          linarith
        have hrew : Real.sqrt N / Real.sqrt ((j + 1 : ℕ) : ℝ) / ((j + 2 : ℕ) : ℝ) =
            Real.sqrt N * (1 / (Real.sqrt (j + 1 : ℝ) * (j + 2 : ℝ))) := by
          push_cast; field_simp [hs1.ne', hj2.ne']
        rw [hrew]
        have := mul_le_mul_of_nonneg_left hinv (Real.sqrt_nonneg N)
        linarith
      calc _ ≤ ∑ j ∈ range m,
              2 * Real.sqrt N * (1 / Real.sqrt (j + 1 : ℝ) - 1 / Real.sqrt (j + 2 : ℝ)) :=
            sum_le_sum hterm
        _ = 2 * Real.sqrt N * (1 - 1 / Real.sqrt (m + 1 : ℝ)) := htele
        _ ≤ 2 * Real.sqrt N := by
            have : 0 ≤ 1 / Real.sqrt (m + 1 : ℝ) := by positivity
            nlinarith [Real.sqrt_nonneg N]
    have hsum2 : ∑ j ∈ range m, (1 : ℝ) / ((j + 2 : ℕ) : ℝ) ≤ 2 * Real.sqrt N := by
      have hterm : ∀ j ∈ range m,
          (1 : ℝ) / ((j + 2 : ℕ) : ℝ) ≤ Real.log (j + 2 : ℝ) - Real.log (j + 1 : ℝ) := by
        intro j _
        have hj1 : (0 : ℝ) < (j + 1 : ℝ) := by positivity
        have hj2 : (0 : ℝ) < (j + 2 : ℝ) := by positivity
        have hexp : ((j + 1 : ℝ) / (j + 2 : ℝ)) ≤ Real.exp (-(1 / (j + 2 : ℝ))) := by
          have := Real.add_one_le_exp (-(1 / (j + 2 : ℝ)))
          have hrew : -(1 / (j + 2 : ℝ)) + 1 = (j + 1 : ℝ) / (j + 2 : ℝ) := by
            field_simp [hj2.ne']; ring
          linarith
        have hlog := Real.log_le_log (by positivity) hexp
        rw [Real.log_div hj1.ne' hj2.ne', Real.log_exp] at hlog
        push_cast; linarith
      have htele_aux : ∀ n : ℕ, ∑ j ∈ range n, (Real.log (j + 2 : ℝ) - Real.log (j + 1 : ℝ)) =
          Real.log (n + 1 : ℝ) := by
        intro n
        induction n with
        | zero => simp
        | succ t ih =>
          rw [sum_range_succ, ih]; push_cast
          have : (t : ℝ) + 1 + 1 = (t : ℝ) + 2 := by ring
          rw [this]; ring
      have htele := htele_aux m
      have hlog_le : Real.log (m + 1 : ℝ) ≤ 2 * Real.sqrt N := by
        have hm1_le : (m + 1 : ℝ) ≤ N := by exact_mod_cast hr
        have h1 : Real.log (m + 1 : ℝ) ≤ Real.log N :=
          Real.log_le_log (by positivity) hm1_le
        have h2 : Real.log (Real.sqrt N) ≤ Real.sqrt N - 1 :=
          Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr (by exact_mod_cast hN))
        rw [Real.log_sqrt (Nat.cast_nonneg N)] at h2
        linarith
      exact (sum_le_sum hterm).trans (htele.le.trans hlog_le)
    have hsplit : ∑ j ∈ range m, dhStepCost N (j + 1) / ((j + 2 : ℕ) : ℝ) =
        180 * (∑ j ∈ range m, Real.sqrt ((N : ℝ) / ((j + 1 : ℕ) : ℝ)) / ((j + 2 : ℕ) : ℝ)) +
        180 * (∑ j ∈ range m, (1 : ℝ) / ((j + 2 : ℕ) : ℝ)) := by
      simp only [dhStepCost, add_div, sum_add_distrib, mul_div_assoc, ← mul_sum]
      congr 1
      rw [mul_sum]
      refine sum_congr rfl fun j _ => by ring
    linarith

/-- **Theorem 2 (Dürr–Høyer Quantum Minimum Finding, `main.tex:291-294`)**:
for any `N ≥ 1`, function `f : Fin N → ℝ`, starting index `y₀ : Fin N`, and error `0 < η`,
running `R = ⌈2 log(1/η)⌉₊` independent budget-`B = ⌈2160 √N⌉₊` truncated Dürr–Høyer searches
(total query budget `O(√N log(1/η))`) fails to return a global minimum (`∀ j, f y ≤ f j`) with
probability at most `η`. -/
theorem quantum_min_finding {N : ℕ} (hN : 0 < N) (f : Fin N → ℝ) (y₀ : Fin N)
    {η : ℝ} (hη : 0 < η) :
    let B := ⌈2160 * Real.sqrt N⌉₊
    let R := ⌈2 * Real.log (1 / η)⌉₊
    R * B ≤ ⌈2 * Real.log (1 / η)⌉₊ * ⌈2160 * Real.sqrt N⌉₊ ∧
      (dhTruncFailProb N hN f y₀ B) ^ R ≤ η := by
  intro B R
  refine ⟨le_rfl, ?_⟩
  have hsingle : dhTruncFailProb N hN f y₀ B ≤ 1 / 2 := by
    have hmk := budget_mul_dhTruncFailProb_le hN f y₀ B
    have hexp := (durrHoyerExp_le_dhBound hN f y₀).trans
      (dhBound_le_sqrt hN (weight_le_length (betterOracle f y₀)))
    have hB_ge : 2160 * Real.sqrt N ≤ (B : ℝ) := Nat.le_ceil _
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 2)]
    have hnn := (dhTruncFailProb_mem_Icc hN f y₀ B).1
    have hsqrt_pos : 0 < Real.sqrt N := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hN)
    nlinarith
  have hhalf_exp : (1 / 2 : ℝ) ≤ Real.exp (-1 / 2) := by
    linarith [Real.add_one_le_exp (-1 / 2)]
  calc (dhTruncFailProb N hN f y₀ B) ^ R
      ≤ (Real.exp (-1 / 2)) ^ R :=
        pow_le_pow_left₀ (dhTruncFailProb_mem_Icc hN f y₀ B).1 (hsingle.trans hhalf_exp) R
    _ = Real.exp (-(R : ℝ) / 2) := by rw [← Real.exp_nat_mul]; congr 1; ring
    _ ≤ Real.exp (-Real.log (1 / η)) := by
        apply Real.exp_le_exp.mpr
        have hR : 2 * Real.log (1 / η) ≤ (R : ℝ) := Nat.le_ceil _
        linarith
    _ = η := by rw [Real.exp_neg, Real.exp_log (by positivity), one_div, inv_inv]

/-- **Theorem 2 (Dürr–Høyer Quantum Maximum Finding, `main.tex:291-294`)**:
equivalent maximum-finding version obtained by applying `quantum_min_finding` to `-f`. -/
theorem quantum_max_finding {N : ℕ} (hN : 0 < N) (f : Fin N → ℝ) (y₀ : Fin N)
    {η : ℝ} (hη : 0 < η) :
    let B := ⌈2160 * Real.sqrt N⌉₊
    let R := ⌈2 * Real.log (1 / η)⌉₊
    R * B ≤ ⌈2 * Real.log (1 / η)⌉₊ * ⌈2160 * Real.sqrt N⌉₊ ∧
      (dhTruncFailProb N hN (fun i => -f i) y₀ B) ^ R ≤ η ∧
      (∀ y, weight (betterOracle (fun i => -f i) y) = 0 ↔ ∀ j : Fin N, f j ≤ f y) := by
  refine ⟨le_rfl, (quantum_min_finding hN (fun i => -f i) y₀ hη).2, fun y => ?_⟩
  rw [weight_betterOracle_eq_zero_iff]
  constructor <;> intro h j <;> linarith [h j]

end Papers.arxiv_2510_15529
