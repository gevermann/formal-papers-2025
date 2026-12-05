module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paul Alexander Bilokon, "On the Density of
   Prime Imbalances in the Unit Interval", arXiv:2506.12063 (v1),
   https://arxiv.org/abs/2506.12063. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import «Papers».arxiv_2506_12063.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.Topology.MetricSpace.Basic

import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ClassicalPNT
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Density of Prime Imbalances in the Open Unit Interval

This module formalizes the short-interval prime approximation bridge, the targeted construction
lemma, the direct search guarantee, the constructive density theorem (together with a terminating
computable search algorithm over rational targets), and the main density theorem from
Paul Alexander Bilokon, *On the Density of Prime Imbalances in the Unit Interval*
(`arXiv:2506.12063v1`).

## Main declarations

- `Papers.arxiv_2506_12063.exists_prime_in_rel_interval_explicit`: explicit threshold from the
  classical Prime Number Theorem guaranteeing a prime `p` with `|p - x| ≤ δ * x`
- `Papers.arxiv_2506_12063.targeted_construction_for_large_prime` and
  `Papers.arxiv_2506_12063.targeted_construction`: targeted search near `q * (1 + t) / (1 - t)`
  (Lemma 2)
- `Papers.arxiv_2506_12063.direct_search_guarantee`: existence of `N₀` such that the truncated
  set `S_{N₀}` meets `(t - ε, t + ε)` (Lemma 3)
- `Papers.arxiv_2506_12063.findPrimeImbalance`,
  `Papers.arxiv_2506_12063.findPrimeImbalance_sound`, and
  `Papers.arxiv_2506_12063.findPrimeImbalance_complete`: terminating bounded prime-pair search
  algorithm for rational targets `t` and tolerances `ε`
- `Papers.arxiv_2506_12063.constructive_density`: constructive approximation of any `t ∈ (0, 1)`
  within `ε > 0` by prime imbalances (Theorem 3)
- `Papers.arxiv_2506_12063.primeImbalances_dense_Ioo` and
  `Papers.arxiv_2506_12063.primeImbalances_closure_eq`: topological density of `S` in `(0, 1)`
  and identification `closure S = [0, 1]` (Theorem 1)

## Source correspondence

- Lemma 2, `main__2_.tex` lines 61–79
- Lemma 3, `main__2_.tex` lines 81–93
- Theorem 3, `main__2_.tex` lines 95–109
- Theorem 1, `main__2_.tex` lines 33–35, 111–113

## Formalization notes

- See `README.md#formalization-notes` for formalization notes on the short-interval prime
  existence step in Lemma 2 and the average-spacing heuristic in Lemma 3.
-/

public section

namespace Papers.arxiv_2506_12063

private lemma exists_prime_in_Ioc_of_theta_lt {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (htheta : Chebyshev.theta a < Chebyshev.theta b) :
    ∃ p : ℕ, p.Prime ∧ a < (p : ℝ) ∧ (p : ℝ) ≤ b := by
  by_contra hno
  push Not at hno
  have hb : 0 ≤ b := ha.trans hab
  have hsub : (Finset.Icc 0 ⌊b⌋₊).filter Nat.Prime ⊆ (Finset.Icc 0 ⌊a⌋₊).filter Nat.Prime := by
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_Icc, zero_le, true_and] at hp ⊢
    refine ⟨Nat.le_floor ?_, hp.2⟩
    have hpb : (p : ℝ) ≤ b := (Nat.cast_le.mpr hp.1).trans (Nat.floor_le hb)
    exact le_of_not_gt fun hap ↦ not_lt_of_ge hpb (hno p hp.2 hap)
  have hle : Chebyshev.theta b ≤ Chebyshev.theta a := by
    rw [Chebyshev.theta_eq_sum_Icc, Chebyshev.theta_eq_sum_Icc]
    refine Finset.sum_le_sum_of_subset_of_nonneg hsub ?_
    intro p hp _
    simp only [Finset.mem_filter] at hp
    exact Real.log_nonneg (by exact_mod_cast hp.2.one_lt.le)
  linarith

/-- Explicit quantitative threshold from the de la Vallée Poussin Prime Number Theorem
(`|ϑ(x) - x| ≤ C * x * exp(-c * √(log x))`) guaranteeing that for any `δ ∈ (0, 1 / 2]` and any
`x ≥ max 4 (2 * exp(((max 0 (log (2 * C / δ)) + 1) / c) ^ 2))`, there exists a prime `p` with
`x * (1 - δ) < p ≤ x * (1 + δ)` and `|p - x| ≤ δ * x`. -/
theorem exists_prime_in_rel_interval_explicit {c C : ℝ} (hc : 0 < c) (hC : 0 < C)
    (hpnt : ∀ y : ℝ, 2 ≤ y →
      |Chebyshev.theta y - y| ≤ C * y * Real.exp (-c * Real.sqrt (Real.log y)))
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2) {x : ℝ} (hx4 : 4 ≤ x)
    (hx_large : 2 * Real.exp (((max 0 (Real.log (2 * C / δ)) + 1) / c) ^ 2) ≤ x) :
    ∃ p : ℕ, p.Prime ∧ x * (1 - δ) < (p : ℝ) ∧ (p : ℝ) ≤ x * (1 + δ) ∧
      |(p : ℝ) - x| ≤ δ * x := by
  have hx_pos : 0 < x := by linarith
  have hhalf_ge2 : 2 ≤ x / 2 := by linarith
  have ha_ge_half : x / 2 ≤ x * (1 - δ) := by nlinarith
  have ha_ge2 : 2 ≤ x * (1 - δ) := hhalf_ge2.trans ha_ge_half
  have hab : x * (1 - δ) ≤ x * (1 + δ) := by nlinarith
  have hb_ge2 : 2 ≤ x * (1 + δ) := ha_ge2.trans hab
  set L : ℝ := (max 0 (Real.log (2 * C / δ)) + 1) / c
  have hL_pos : 0 < L := by
    have : 0 ≤ max 0 (Real.log (2 * C / δ)) := le_max_left 0 _
    positivity
  have hL_sq : L ^ 2 ≤ Real.log (x / 2) := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    linarith
  have hL_le_sqrt : L ≤ Real.sqrt (Real.log (x / 2)) :=
    Real.le_sqrt_of_sq_le hL_sq
  have hcL : max 0 (Real.log (2 * C / δ)) + 1 ≤ c * Real.sqrt (Real.log (x / 2)) := by
    calc
      max 0 (Real.log (2 * C / δ)) + 1 = c * L := by
        dsimp only [L]
        field_simp
      _ ≤ c * Real.sqrt (Real.log (x / 2)) := mul_le_mul_of_nonneg_left hL_le_sqrt hc.le
  have hexp_half : 2 * C * Real.exp (-c * Real.sqrt (Real.log (x / 2))) < δ := by
    have hlog_lt : Real.log (2 * C / δ) < c * Real.sqrt (Real.log (x / 2)) := by
      linarith [le_max_right (0 : ℝ) (Real.log (2 * C / δ))]
    have hexp_lt : Real.exp (-c * Real.sqrt (Real.log (x / 2))) < (2 * C / δ)⁻¹ := by
      rw [← Real.exp_log (by positivity : 0 < 2 * C / δ), ← Real.exp_neg]
      exact Real.exp_lt_exp.mpr (by linarith)
    have hinv : (2 * C / δ)⁻¹ = δ / (2 * C) := inv_div (2 * C) δ
    rw [hinv] at hexp_lt
    calc
      2 * C * Real.exp (-c * Real.sqrt (Real.log (x / 2))) < 2 * C * (δ / (2 * C)) :=
        mul_lt_mul_of_pos_left hexp_lt (by positivity)
      _ = δ := by field_simp
  have hexp_a : Real.exp (-c * Real.sqrt (Real.log (x * (1 - δ)))) ≤
      Real.exp (-c * Real.sqrt (Real.log (x / 2))) := by
    apply Real.exp_le_exp.mpr
    have hsq : Real.sqrt (Real.log (x / 2)) ≤ Real.sqrt (Real.log (x * (1 - δ))) :=
      Real.sqrt_le_sqrt (Real.log_le_log (by linarith) ha_ge_half)
    nlinarith
  have hexp_b : Real.exp (-c * Real.sqrt (Real.log (x * (1 + δ)))) ≤
      Real.exp (-c * Real.sqrt (Real.log (x / 2))) := by
    apply Real.exp_le_exp.mpr
    have hsq : Real.sqrt (Real.log (x / 2)) ≤ Real.sqrt (Real.log (x * (1 + δ))) :=
      Real.sqrt_le_sqrt (Real.log_le_log (by linarith) (ha_ge_half.trans hab))
    nlinarith
  have ha_err : Chebyshev.theta (x * (1 - δ)) ≤
      x * (1 - δ) + C * (x * (1 - δ)) * Real.exp (-c * Real.sqrt (Real.log (x / 2))) := by
    have h1 := (abs_le.mp (hpnt (x * (1 - δ)) ha_ge2)).2
    have h2 : C * (x * (1 - δ)) * Real.exp (-c * Real.sqrt (Real.log (x * (1 - δ)))) ≤
        C * (x * (1 - δ)) * Real.exp (-c * Real.sqrt (Real.log (x / 2))) :=
      mul_le_mul_of_nonneg_left hexp_a (by positivity)
    linarith
  have hb_err : x * (1 + δ) - C * (x * (1 + δ)) * Real.exp (-c * Real.sqrt (Real.log (x / 2))) ≤
      Chebyshev.theta (x * (1 + δ)) := by
    have h1 := (abs_le.mp (hpnt (x * (1 + δ)) hb_ge2)).1
    have h2 : C * (x * (1 + δ)) * Real.exp (-c * Real.sqrt (Real.log (x * (1 + δ)))) ≤
        C * (x * (1 + δ)) * Real.exp (-c * Real.sqrt (Real.log (x / 2))) :=
      mul_le_mul_of_nonneg_left hexp_b (by positivity)
    linarith
  have htheta_lt : Chebyshev.theta (x * (1 - δ)) < Chebyshev.theta (x * (1 + δ)) := by
    have hsum : C * (x * (1 - δ)) * Real.exp (-c * Real.sqrt (Real.log (x / 2))) +
        C * (x * (1 + δ)) * Real.exp (-c * Real.sqrt (Real.log (x / 2))) =
        x * (2 * C * Real.exp (-c * Real.sqrt (Real.log (x / 2)))) := by ring
    have hbound : x * (2 * C * Real.exp (-c * Real.sqrt (Real.log (x / 2)))) < x * δ :=
      mul_lt_mul_of_pos_left hexp_half hx_pos
    nlinarith
  obtain ⟨p, hp, hpa, hpb⟩ :=
    exists_prime_in_Ioc_of_theta_lt (by linarith) hab htheta_lt
  refine ⟨p, hp, hpa, hpb, abs_le.mpr ⟨by linarith, by linarith⟩⟩

/-- Short-interval prime existence from the classical de la Vallée Poussin Prime Number Theorem:
for every `δ ∈ (0, 1 / 2]`, there exists `X₀ ≥ 4` such that every `x ≥ X₀` admits a prime `p`
with `x * (1 - δ) < p ≤ x * (1 + δ)` and `|p - x| ≤ δ * x`. -/
theorem exists_prime_in_rel_interval {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2) :
    ∃ X₀ : ℝ, 4 ≤ X₀ ∧ ∀ x : ℝ, X₀ ≤ x →
      ∃ p : ℕ, p.Prime ∧ x * (1 - δ) < (p : ℝ) ∧ (p : ℝ) ≤ x * (1 + δ) ∧
        |(p : ℝ) - x| ≤ δ * x := by
  obtain ⟨c, C, hc, hC, hpnt⟩ := Chebyshev.exists_abs_theta_sub_self_le_exp_sqrt_log
  refine ⟨max 4 (2 * Real.exp (((max 0 (Real.log (2 * C / δ)) + 1) / c) ^ 2)),
    le_max_left 4 _, fun x hx ↦ ?_⟩
  exact exists_prime_in_rel_interval_explicit hc hC hpnt hδ0 hδ1
    ((le_max_left 4 _).trans hx) ((le_max_right 4 _).trans hx)

/-- **Targeted Construction (Large-`q` form)**: for any `t ∈ (0, 1)` and `ε > 0`, setting
`r = (1 + t) / (1 - t)` and `δ = min (ε / 3) ((r - 1) / (2 * r))`, for every sufficiently large
prime `q` there exists a prime `p > q` with `|p - q * r| ≤ δ * (q * r)` and
`|(p - q) / (p + q) - t| < ε`. -/
theorem targeted_construction_for_large_prime {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ Q₀ : ℕ, 2 ≤ Q₀ ∧ ∀ q : ℕ, q.Prime → Q₀ ≤ q →
      ∃ p : ℕ, p.Prime ∧ q < p ∧
        |(p : ℝ) - (q : ℝ) * targetPrimeRatio t| ≤
          min (ε / 3) ((targetPrimeRatio t - 1) / (2 * targetPrimeRatio t)) *
            ((q : ℝ) * targetPrimeRatio t) ∧
        |primeImbalance p q - t| < ε := by
  obtain ⟨c, C, hc, hC, hpnt⟩ := Chebyshev.exists_abs_theta_sub_self_le_exp_sqrt_log
  set r : ℝ := targetPrimeRatio t
  have hr1 : 1 < r := one_lt_targetPrimeRatio ht
  have hr0 : 0 < r := zero_lt_one.trans hr1
  set δ : ℝ := min (ε / 3) ((r - 1) / (2 * r))
  have hδ0 : 0 < δ := lt_min (by positivity) (div_pos (by linarith) (by positivity))
  have hδ_half : δ ≤ 1 / 2 := by
    calc
      δ ≤ (r - 1) / (2 * r) := min_le_right _ _
      _ ≤ 1 / 2 := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          linarith
  set X₀ : ℝ := max 4 (2 * Real.exp (((max 0 (Real.log (2 * C / δ)) + 1) / c) ^ 2))
  refine ⟨max 2 ⌈X₀⌉₊, le_max_left 2 _, ?_⟩
  intro q hq hqQ
  have hq_ge_ceil : ⌈X₀⌉₊ ≤ q := (le_max_right 2 _).trans hqQ
  have hX₀_le_q : X₀ ≤ (q : ℝ) := (Nat.le_ceil X₀).trans (Nat.cast_le.mpr hq_ge_ceil)
  have hqr_ge_X₀ : X₀ ≤ (q : ℝ) * r := by
    nlinarith [show (0 : ℝ) < X₀ from lt_of_lt_of_le (by norm_num) (le_max_left 4 _)]
  have hqr4 : 4 ≤ (q : ℝ) * r := (le_max_left 4 _).trans hqr_ge_X₀
  have hqr_large : 2 * Real.exp (((max 0 (Real.log (2 * C / δ)) + 1) / c) ^ 2) ≤ (q : ℝ) * r :=
    (le_max_right 4 _).trans hqr_ge_X₀
  obtain ⟨p, hp, hpa, _, hp_err⟩ :=
    exists_prime_in_rel_interval_explicit hc hC hpnt hδ0 hδ_half hqr4 hqr_large
  have hqp_real : (q : ℝ) < (p : ℝ) := by
    have hδ_le_r : δ ≤ (r - 1) / (2 * r) := min_le_right _ _
    have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq.pos
    have h1 : (q : ℝ) < (q : ℝ) * r * (1 - δ) := by
      have : 1 < r * (1 - δ) := by
        have hmul : δ * (2 * r) ≤ r - 1 := (le_div_iff₀ (by positivity)).mp hδ_le_r
        linarith
      nlinarith
    exact h1.trans hpa
  have hqp : q < p := Nat.cast_lt.mp hqp_real
  have himb_lt : |primeImbalance p q - t| < ε := by
    have h3δ : 3 * δ ≤ ε := by
      have : δ ≤ ε / 3 := min_le_left _ _
      linarith
    exact (abs_primeImbalance_sub_target_lt hq.pos ht hδ0 hp_err).trans_le h3δ
  exact ⟨p, hp, hqp, hp_err, himb_lt⟩

/-- **Targeted Construction** (`Lemma 2`): for any `t ∈ (0, 1)` (in
particular `t ≠ 1`) and any `ε > 0`, for all sufficiently large `N` there exist primes `p > q`
with `q ≤ N` such that `|(p - q) / (p + q) - t| < ε`. -/
theorem targeted_construction {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q ≤ N ∧ q < p ∧ |primeImbalance p q - t| < ε := by
  obtain ⟨Q₀, _, hQ₀⟩ := targeted_construction_for_large_prime ht hε
  obtain ⟨q₀, hq₀Q, hq₀p⟩ := Nat.exists_infinite_primes Q₀
  refine ⟨q₀, fun N hN ↦ ?_⟩
  obtain ⟨p, hp, hqp, _, himb⟩ := hQ₀ q₀ hq₀p hq₀Q
  exact ⟨p, q₀, hp, hq₀p, hN, hqp, himb⟩

/-- **Direct Search Guarantee** (`Lemma 3`): for any `t ∈ (0, 1)` and
`ε > 0`, there exists `N₀` such that among all prime pairs `(p, q)` with `p, q ≤ N₀` and `p > q`
(equivalently, in the truncated set `S_{N₀}`), at least one satisfies
`|(p - q) / (p + q) - t| < ε`. -/
theorem direct_search_guarantee {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∃ p q : ℕ,
      p.Prime ∧ q.Prime ∧ p ≤ N₀ ∧ q ≤ N₀ ∧ q < p ∧ |primeImbalance p q - t| < ε := by
  obtain ⟨M₀, hM₀⟩ := targeted_construction ht hε
  obtain ⟨p, q, hp, hq, _, hqp, himb⟩ := hM₀ M₀ le_rfl
  exact ⟨p, p, q, hp, hq, le_rfl, hqp.le, hqp, himb⟩

/-- Truncated-set formulation of `direct_search_guarantee`: there exists `N₀` such that
`S_{N₀}` contains an element within `ε` of `t`. -/
theorem exists_mem_truncatedPrimeImbalances_dist_lt {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∃ s ∈ truncatedPrimeImbalances N₀, |s - t| < ε := by
  obtain ⟨N₀, p, q, hp, hq, hpN, hqN, hqp, himb⟩ := direct_search_guarantee ht hε
  exact ⟨N₀, primeImbalance p q, ⟨p, q, hp, hq, hpN, hqN, hqp, rfl⟩, himb⟩

/-- **Constructive Density** (`Theorem 3`): for any `t ∈ (0, 1)` and
any `ε > 0`, there exist primes `p > q` such that `|(p - q) / (p + q) - t| < ε`. -/
theorem constructive_density {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q < p ∧ |primeImbalance p q - t| < ε := by
  obtain ⟨_, p, q, hp, hq, _, _, hqp, himb⟩ := direct_search_guarantee ht hε
  exact ⟨p, q, hp, hq, hqp, himb⟩

/-- Computable bounded search procedure over all pairs `(p, q)` with `p, q ≤ N`, returning the
first prime pair `p > q` satisfying `|(p - q) / (p + q) - t| < ε` over rational parameters. -/
def findPrimeImbalance (N : ℕ) (t ε : ℚ) : Option (ℕ × ℕ) :=
  ((List.range (N + 1)).flatMap fun p ↦ (List.range (N + 1)).map fun q ↦ (p, q)).find?
    fun pq : ℕ × ℕ ↦
      decide (pq.1.Prime ∧ pq.2.Prime ∧ pq.2 < pq.1 ∧
        |((pq.1 : ℚ) - (pq.2 : ℚ)) / ((pq.1 : ℚ) + (pq.2 : ℚ)) - t| < ε)

/-- Soundness of `findPrimeImbalance`: any returned pair `(p, q)` consists of primes `q < p ≤ N`
whose normalized imbalance approximates `t` within `ε`. -/
theorem findPrimeImbalance_sound {N : ℕ} {t ε : ℚ} {p q : ℕ}
    (h : findPrimeImbalance N t ε = some (p, q)) :
    p.Prime ∧ q.Prime ∧ p ≤ N ∧ q ≤ N ∧ q < p ∧ |primeImbalance p q - (t : ℝ)| < (ε : ℝ) := by
  have hmem := List.mem_of_find?_eq_some h
  have hpred := List.find?_some h
  simp only [List.mem_flatMap, List.mem_range, List.mem_map, Prod.mk.injEq] at hmem
  simp only [decide_eq_true_eq] at hpred
  obtain ⟨p', hp'N, q', hq'N, hp_eq, hq_eq⟩ := hmem
  subst hp_eq hq_eq
  rcases hpred with ⟨hp, hq, hqp, hrat⟩
  refine ⟨hp, hq, Nat.lt_succ_iff.mp hp'N, Nat.lt_succ_iff.mp hq'N, hqp, ?_⟩
  have hcast : ((|((p' : ℚ) - (q' : ℚ)) / ((p' : ℚ) + (q' : ℚ)) - t| : ℚ) : ℝ) < (ε : ℝ) :=
    Rat.cast_lt.mpr hrat
  simpa [primeImbalance_def] using hcast

/-- Completeness of `findPrimeImbalance`: for every rational `t ∈ (0, 1)` and `ε > 0`, there
exists a search bound `N₀` beyond which `findPrimeImbalance N t ε` always succeeds. -/
theorem findPrimeImbalance_complete {t ε : ℚ} (ht0 : 0 < t) (ht1 : t < 1) (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → (findPrimeImbalance N t ε).isSome = true := by
  have ht_real : (t : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨Rat.cast_pos.mpr ht0, by exact_mod_cast ht1⟩
  have hε_real : (0 : ℝ) < (ε : ℝ) := Rat.cast_pos.mpr hε
  obtain ⟨N₀, p, q, hp, hq, hpN₀, hqN₀, hqp, himb⟩ := direct_search_guarantee ht_real hε_real
  refine ⟨N₀, fun N hN ↦ ?_⟩
  rw [findPrimeImbalance, List.find?_isSome]
  refine ⟨(p, q), ?_, ?_⟩
  · simp only [List.mem_flatMap, List.mem_range, List.mem_map, Prod.mk.injEq]
    exact ⟨p, Nat.lt_succ_of_le (hpN₀.trans hN), q, Nat.lt_succ_of_le (hqN₀.trans hN), rfl, rfl⟩
  · simp only [decide_eq_true_eq]
    refine ⟨hp, hq, hqp, ?_⟩
    rw [← Rat.cast_lt (K := ℝ)]
    simpa [primeImbalance_def] using himb

/-- **Main Theorem** (`Theorem 1`): the set
`S = {(p - q) / (p + q) : p > q prime}` is dense in the open unit interval `(0, 1)`. -/
theorem primeImbalances_dense_Ioo : Set.Ioo (0 : ℝ) 1 ⊆ closure primeImbalances := by
  intro t ht
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨p, q, hp, hq, hqp, himb⟩ := constructive_density ht hε
  refine ⟨primeImbalance p q, primeImbalance_mem_primeImbalances hp hq hqp, ?_⟩
  rwa [Real.dist_eq, abs_sub_comm]

/-- **Main Theorem (Subspace `Dense` form)** (`Theorem 1`): viewed as a subset
of the open unit interval `(0, 1)` with the subspace topology, `primeImbalances` is topologically
`Dense`. -/
theorem dense_primeImbalances_Ioo :
    Dense ((Subtype.val : Set.Ioo (0 : ℝ) 1 → ℝ) ⁻¹' primeImbalances) := by
  rw [dense_iff_inter_open]
  rintro U ⟨V, hV_open, rfl⟩ ⟨⟨t, ht⟩, htV⟩
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hV_open t htV
  obtain ⟨p, q, hp, hq, hqp, himb⟩ := constructive_density ht hε
  refine ⟨⟨primeImbalance p q, primeImbalance_mem_Ioo hq.pos hqp⟩,
    ⟨hball (by simpa [Metric.mem_ball, Real.dist_eq] using himb),
     primeImbalance_mem_primeImbalances hp hq hqp⟩⟩

/-- Corollary of `primeImbalances_dense_Ioo` and `primeImbalances_subset_Ioo`: the closure of `S`
in `ℝ` is the closed unit interval `[0, 1]`. -/
theorem primeImbalances_closure_eq : closure primeImbalances = Set.Icc (0 : ℝ) 1 := by
  apply Set.Subset.antisymm
  · rw [← isClosed_Icc.closure_eq]
    exact closure_mono (primeImbalances_subset_Ioo.trans Set.Ioo_subset_Icc_self)
  · calc
      Set.Icc (0 : ℝ) 1 = closure (Set.Ioo (0 : ℝ) 1) := (closure_Ioo zero_ne_one).symm
      _ ⊆ closure (closure primeImbalances) := closure_mono primeImbalances_dense_Ioo
      _ = closure primeImbalances := closure_closure

end Papers.arxiv_2506_12063
