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
public import «Papers».arxiv_2506_12063.Density
public import Mathlib.Analysis.SpecialFunctions.Exp

import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ClassicalPNT
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Positivity

/-!
# Computational Examples and Search Complexity Bounds for Prime Imbalances

This module formalizes the worked numerical examples from Section 4 and the search complexity
analysis from Section 5 of Paul Alexander Bilokon, *On the Density of Prime Imbalances in the Unit
Interval* (`arXiv:2506.12063v1`).

## Main declarations

- `Papers.arxiv_2506_12063.example1_first_candidate` and
  `Papers.arxiv_2506_12063.example1_witness`: verification of Remark 1 (`t = 1 / 3`, `ε = 0.01`,
  rejected candidate `(37, 17)`, and successful prime pair `(59, 29)`)
- `Papers.arxiv_2506_12063.example2_rejected_candidates` and
  `Papers.arxiv_2506_12063.example2_witness`: verification of Remark 2 (`t = 0.1`, `ε = 0.01`,
  five rejected prime pairs, and successful prime pair `(181, 151)`)
- `Papers.arxiv_2506_12063.primeImbalance_search_bound_of_pnt` and
  `Papers.arxiv_2506_12063.primeImbalance_search_bound_of_pnt_uniform`: pointwise and uniform
  unconditional complexity bounds `max p q ≤ C₁ * exp(C₂ * (log (1 / ε)) ^ 2)` via the
  classical Prime Number Theorem (replacing the unproved `O((1 / ε) * log (1 / ε))` claim of
  `Theorem 4`)
- `Papers.arxiv_2506_12063.primeImbalance_lower_bound_near_one`: lower bound `p > 4 / (3 * ε) - 2`
  for `t ∈ (0, 1)` and `ε = (1 - t) / 2`
- `Papers.arxiv_2506_12063.primeImbalance_lower_bound_at_one_third` and
  `Papers.arxiv_2506_12063.not_complexity_proof_bound_sqrt_log`: lower bound `p > 1 / (3 * ε)`
  at `t = 1 / 3` and unconditional refutation of the `O((1 / √ε) * log (1 / ε))` worst-case
  bound claimed in the proof of `Theorem 4` (`\label{thm:complexity}`, line 176)
- `Papers.arxiv_2506_12063.lemma2_proof_algebra_counterexample`: counterexample to the
  intermediate algebraic identities on lines 73–74 in the proof of `Lemma 2`
- `Papers.arxiv_2506_12063.average_spacing_not_imply_dense_counterexample`: counterexample to the
  average-spacing density heuristic in the proof of `Lemma 3`

## Source correspondence

- Remark (Example 1), `main__2_.tex` lines 119–136
- Remark (Example 2), `main__2_.tex` lines 138–162
- Theorem 4, `main__2_.tex` lines 168–179

## Formalization Notes

- See `README.md#formalization-notes` for details on `Theorem 4`,
  including the disproof `not_complexity_proof_bound_sqrt_log` of the proof's worst-case
  `O((1 / √ε) * log (1 / ε))` claim and the unconditional PNT upper bounds, as well as the
  counterexamples `lemma2_proof_algebra_counterexample` and
  `average_spacing_not_imply_dense_counterexample`.
-/

public section

namespace Papers.arxiv_2506_12063

/-- **Example 1 (Target ratio and first candidate)**: for `t = 1 / 3`, the target ratio is
`r = 2`, and the candidate prime pair `(p, q) = (37, 17)` yields imbalance `10 / 27` with error
`1 / 27 > 1 / 100`. -/
theorem example1_first_candidate :
    targetPrimeRatio (1 / 3 : ℝ) = 2 ∧
      Nat.Prime 37 ∧ Nat.Prime 17 ∧ (17 : ℕ) < 37 ∧
        primeImbalance 37 17 = 10 / 27 ∧
        (1 : ℝ) / 100 < |primeImbalance 37 17 - 1 / 3| := by
  refine ⟨?_, by norm_num, by norm_num, by decide, ?_, ?_⟩
  · rw [targetPrimeRatio_def]
    norm_num
  · rw [primeImbalance_def]
    norm_num
  · rw [primeImbalance_def]
    norm_num

/-- **Example 1 (Successful witness)**: for `t = 1 / 3` and `ε = 1 / 100`, the prime pair
`(p, q) = (59, 29)` satisfies `|(59 - 29) / (59 + 29) - 1 / 3| = 1 / 132 < 1 / 100`, placing
`15 / 44` inside `truncatedPrimeImbalances 59`. -/
theorem example1_witness :
    Nat.Prime 59 ∧ Nat.Prime 29 ∧ (29 : ℕ) < 59 ∧
      primeImbalance 59 29 = 15 / 44 ∧
      |primeImbalance 59 29 - 1 / 3| = 1 / 132 ∧
      |primeImbalance 59 29 - 1 / 3| < (1 : ℝ) / 100 ∧
      primeImbalance 59 29 ∈ truncatedPrimeImbalances 59 := by
  have hp59 : Nat.Prime 59 := by norm_num
  have hp29 : Nat.Prime 29 := by norm_num
  refine ⟨hp59, hp29, by decide, ?_, ?_, ?_, ?_⟩
  · rw [primeImbalance_def]
    norm_num
  · rw [primeImbalance_def]
    norm_num
  · rw [primeImbalance_def]
    norm_num
  · exact ⟨59, 29, hp59, hp29, le_rfl, by decide, by decide, rfl⟩

/-- **Example 2 (Target ratio and intermediate rejected candidates)**: for `t = 1 / 10` and
`ε = 1 / 100`, the target ratio is `r = 11 / 9`, and the five intermediate prime pairs
`(13, 11)`, `(53, 41)`, `(73, 61)`, `(89, 71)`, and `(127, 101)` each have approximation error
strictly greater than `1 / 100`. -/
theorem example2_rejected_candidates :
    targetPrimeRatio (1 / 10 : ℝ) = 11 / 9 ∧
      (1 : ℝ) / 100 < |primeImbalance 13 11 - 1 / 10| ∧
      (1 : ℝ) / 100 < |primeImbalance 53 41 - 1 / 10| ∧
      (1 : ℝ) / 100 < |primeImbalance 73 61 - 1 / 10| ∧
      (1 : ℝ) / 100 < |primeImbalance 89 71 - 1 / 10| ∧
      (1 : ℝ) / 100 < |primeImbalance 127 101 - 1 / 10| := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [targetPrimeRatio_def]
    norm_num
  · rw [primeImbalance_def]
    norm_num
  · rw [primeImbalance_def]
    norm_num
  · rw [primeImbalance_def]
    norm_num
  · rw [primeImbalance_def]
    norm_num
  · rw [primeImbalance_def]
    norm_num

/-- **Example 2 (Successful witness)**: for `t = 1 / 10` and `ε = 1 / 100`, the prime pair
`(p, q) = (181, 151)` satisfies `|(181 - 151) / (181 + 151) - 1 / 10| = 4 / 415 < 1 / 100`,
placing `15 / 166` inside `truncatedPrimeImbalances 181`. -/
theorem example2_witness :
    Nat.Prime 181 ∧ Nat.Prime 151 ∧ (151 : ℕ) < 181 ∧
      primeImbalance 181 151 = 15 / 166 ∧
      |primeImbalance 181 151 - 1 / 10| = 4 / 415 ∧
      |primeImbalance 181 151 - 1 / 10| < (1 : ℝ) / 100 ∧
      primeImbalance 181 151 ∈ truncatedPrimeImbalances 181 := by
  have hp181 : Nat.Prime 181 := by norm_num
  have hp151 : Nat.Prime 151 := by norm_num
  refine ⟨hp181, hp151, by decide, ?_, ?_, ?_, ?_⟩
  · rw [primeImbalance_def]
    norm_num
  · rw [primeImbalance_def]
    norm_num
  · rw [primeImbalance_def]
    norm_num
  · exact ⟨181, 151, hp181, hp151, le_rfl, by decide, by decide, rfl⟩

/-- **Unconditional Search Complexity Bound (via Classical PNT)**: for every fixed `t ∈ (0, 1)`,
there exist constants `C₁, C₂ > 0` and `ε₀ ∈ (0, exp (-1)]` such that for all `ε ∈ (0, ε₀]`, there
exist primes `p > q` with `|(p - q) / (p + q) - t| < ε` and
`max p q ≤ C₁ * exp (C₂ * (log (1 / ε)) ^ 2)`. -/
theorem primeImbalance_search_bound_of_pnt {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ C₁ C₂ ε₀ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧ 0 < ε₀ ∧ ε₀ ≤ Real.exp (-1) ∧
      ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
        ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q < p ∧ |primeImbalance p q - t| < ε ∧
          ((max p q : ℕ) : ℝ) ≤ C₁ * Real.exp (C₂ * (Real.log (1 / ε)) ^ 2) := by
  obtain ⟨c, C, hc, hC, hpnt⟩ := Chebyshev.exists_abs_theta_sub_self_le_exp_sqrt_log
  set r : ℝ := targetPrimeRatio t
  have hr1 : 1 < r := one_lt_targetPrimeRatio ht
  have hr0 : 0 < r := zero_lt_one.trans hr1
  set ε₀ : ℝ := min (Real.exp (-1)) (3 * (r - 1) / (2 * r))
  have hε₀_pos : 0 < ε₀ := lt_min (Real.exp_pos _) (by positivity)
  set A : ℝ := max 0 (Real.log (6 * C)) + 2
  have hA_pos : 0 < A := by
    have : 0 ≤ max 0 (Real.log (6 * C)) := le_max_left 0 _
    linarith
  set C₂ : ℝ := (A / c) ^ 2
  have hC₂_pos : 0 < C₂ := sq_pos_of_pos (div_pos hA_pos hc)
  set C₁ : ℝ := 20 * r
  refine ⟨C₁, C₂, ε₀, by positivity, hC₂_pos, hε₀_pos, min_le_left _ _, ?_⟩
  intro ε hε0 hε_le
  have hε_exp : ε ≤ Real.exp (-1) := hε_le.trans (min_le_left _ _)
  have hε_r : ε ≤ 3 * (r - 1) / (2 * r) := hε_le.trans (min_le_right _ _)
  have hlog_inv_ge1 : 1 ≤ Real.log (1 / ε) := by
    rw [Real.le_log_iff_exp_le (one_div_pos.mpr hε0)]
    rw [one_div, le_inv_comm₀ (Real.exp_pos _) hε0, ← Real.exp_neg]
    exact hε_exp
  set δ : ℝ := ε / 3
  have hδ0 : 0 < δ := by positivity
  have hδ_r : δ ≤ (r - 1) / (2 * r) := by
    have hmul : ε * (2 * r) ≤ 3 * (r - 1) := (le_div_iff₀ (by positivity)).mp hε_r
    dsimp only [δ]
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    linarith
  have hδ_half : δ ≤ 1 / 2 := by
    calc
      δ ≤ (r - 1) / (2 * r) := hδ_r
      _ ≤ 1 / 2 := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          linarith
  set L : ℝ := (max 0 (Real.log (2 * C / δ)) + 1) / c
  have hL_le : L ≤ (A / c) * Real.log (1 / ε) := by
    have h2C_eq : 2 * C / δ = 6 * C * (1 / ε) := by
      dsimp only [δ]
      field_simp
      norm_num
    have hlog_prod : Real.log (2 * C / δ) = Real.log (6 * C) + Real.log (1 / ε) := by
      rw [h2C_eq, Real.log_mul (by positivity) (one_div_pos.mpr hε0).ne']
    have hmax_le : max 0 (Real.log (2 * C / δ)) + 1 ≤ A * Real.log (1 / ε) := by
      have hnonneg_max : 0 ≤ max 0 (Real.log (6 * C)) := le_max_left 0 _
      have hmul_max : max 0 (Real.log (6 * C)) ≤ max 0 (Real.log (6 * C)) * Real.log (1 / ε) :=
        le_mul_of_one_le_right hnonneg_max hlog_inv_ge1
      have hle_mul : Real.log (6 * C) ≤ max 0 (Real.log (6 * C)) * Real.log (1 / ε) :=
        (le_max_right _ _).trans hmul_max
      have hA_eq : A * Real.log (1 / ε) =
          (max 0 (Real.log (6 * C)) * Real.log (1 / ε) + Real.log (1 / ε)) +
            Real.log (1 / ε) := by
        dsimp only [A]
        ring
      have h1 : Real.log (2 * C / δ) + 1 ≤ A * Real.log (1 / ε) := by
        rw [hlog_prod, hA_eq]
        exact add_le_add (add_le_add_left hle_mul _) hlog_inv_ge1
      have h2 : 0 + 1 ≤ A * Real.log (1 / ε) := by
        have hpos_prod : 0 ≤ max 0 (Real.log (6 * C)) * Real.log (1 / ε) := by positivity
        linarith
      rw [← max_add_add_right]
      exact max_le h2 h1
    calc
      L = (max 0 (Real.log (2 * C / δ)) + 1) / c := rfl
      _ ≤ (A * Real.log (1 / ε)) / c := div_le_div_of_nonneg_right hmax_le hc.le
      _ = (A / c) * Real.log (1 / ε) := by ring
  have hL_nonneg : 0 ≤ L := by
    have : 0 ≤ max 0 (Real.log (2 * C / δ)) := le_max_left 0 _
    positivity
  have hL_sq : L ^ 2 ≤ C₂ * (Real.log (1 / ε)) ^ 2 := by
    calc
      L ^ 2 ≤ ((A / c) * Real.log (1 / ε)) ^ 2 := sq_le_sq.mpr (by
        rw [abs_of_nonneg hL_nonneg, abs_of_nonneg (by positivity)]
        exact hL_le)
      _ = C₂ * (Real.log (1 / ε)) ^ 2 := by
        dsimp only [C₂]
        ring
  set X₀ : ℝ := max 4 (2 * Real.exp (L ^ 2))
  have hX₀_nonneg : 0 ≤ X₀ := le_trans (by norm_num) (le_max_left 4 _)
  set M : ℕ := max 2 ⌈X₀⌉₊
  obtain ⟨q, hq, hMq, hq2M⟩ := bertrand_postulate (le_max_left 2 ⌈X₀⌉₊)
  have hX₀_le_M : X₀ ≤ (M : ℝ) :=
    (Nat.le_ceil X₀).trans (Nat.cast_le.mpr (le_max_right 2 _))
  have hX₀_lt_q : X₀ < (q : ℝ) := hX₀_le_M.trans_lt (Nat.cast_lt.mpr hMq)
  have hqr_ge_X₀ : X₀ ≤ (q : ℝ) * r := by
    have hX₀_pos : 0 < X₀ := lt_of_lt_of_le (by norm_num) (le_max_left 4 _)
    nlinarith
  obtain ⟨p, hp, hpa, hpb, hp_err⟩ :=
    exists_prime_in_rel_interval_explicit hc hC hpnt hδ0 hδ_half
      ((le_max_left 4 _).trans hqr_ge_X₀) ((le_max_right 4 _).trans hqr_ge_X₀)
  have hqp_real : (q : ℝ) < (p : ℝ) := by
    have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq.pos
    have hmul : δ * (2 * r) ≤ r - 1 := (le_div_iff₀ (by positivity)).mp hδ_r
    have h1 : (q : ℝ) < (q : ℝ) * r * (1 - δ) := by nlinarith
    exact h1.trans hpa
  have hqp : q < p := Nat.cast_lt.mp hqp_real
  have himb_lt : |primeImbalance p q - t| < ε := by
    have h3δ : 3 * δ = ε := by
      dsimp only [δ]
      ring
    linarith [abs_primeImbalance_sub_target_lt hq.pos ht hδ0 hp_err]
  have hp_bound : (p : ℝ) ≤ C₁ * Real.exp (C₂ * (Real.log (1 / ε)) ^ 2) := by
    have hexp_ge1 : 1 ≤ Real.exp (C₂ * (Real.log (1 / ε)) ^ 2) :=
      Real.one_le_exp (by positivity)
    have hX₀_bound : X₀ ≤ 4 * Real.exp (C₂ * (Real.log (1 / ε)) ^ 2) := by
      apply max_le
      · linarith
      · have h1 := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hL_sq) (by norm_num : (0 : ℝ) ≤ 2)
        linarith
    have hM_bound : (M : ℝ) ≤ 5 * Real.exp (C₂ * (Real.log (1 / ε)) ^ 2) := by
      have hceil_lt : (⌈X₀⌉₊ : ℝ) < X₀ + 1 := Nat.ceil_lt_add_one hX₀_nonneg
      have hM_le : (M : ℝ) ≤ max 2 (X₀ + 1) := by
        dsimp only [M]
        rw [Nat.cast_max]
        exact max_le_max (by norm_num) hceil_lt.le
      have hmax_le : max (2 : ℝ) (X₀ + 1) ≤ 5 * Real.exp (C₂ * (Real.log (1 / ε)) ^ 2) := by
        apply max_le
        · linarith
        · linarith
      exact hM_le.trans hmax_le
    have hq_bound : (q : ℝ) ≤ 10 * Real.exp (C₂ * (Real.log (1 / ε)) ^ 2) := by
      have hq2M' : (q : ℝ) ≤ 2 * (M : ℝ) := by exact_mod_cast hq2M.le
      linarith
    have hp_le_2qr : (p : ℝ) ≤ 2 * ((q : ℝ) * r) := by nlinarith
    calc
      (p : ℝ) ≤ 2 * ((q : ℝ) * r) := hp_le_2qr
      _ ≤ 2 * ((10 * Real.exp (C₂ * (Real.log (1 / ε)) ^ 2)) * r) := by gcongr
      _ = C₁ * Real.exp (C₂ * (Real.log (1 / ε)) ^ 2) := by
          dsimp only [C₁]
          ring
  refine ⟨p, q, hp, hq, hqp, himb_lt, ?_⟩
  rw [Nat.max_eq_left hqp.le]
  exact hp_bound

/-- **Lower bound as `t → 1⁻`**: for any `t ∈ (0, 1)` and `ε = (1 - t) / 2`, every prime `q` and
natural number `p` satisfying `|(p - q) / (p + q) - t| < ε` must have `p > 4 / (3 * ε) - 2`. In
particular, no uniform bound `N(ε)` can be `o(1 / ε)` (such as `O((1 / √ε) * log (1 / ε))`). -/
theorem primeImbalance_lower_bound_near_one {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1)
    {p q : ℕ} (hq : q.Prime)
    (himb : |primeImbalance p q - t| < (1 - t) / 2) :
    4 / (3 * ((1 - t) / 2)) - 2 < (p : ℝ) := by
  have ht_hi := ht.2
  set ε : ℝ := (1 - t) / 2
  have hε : 0 < ε := by
    dsimp only [ε]
    linarith
  have hq2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq.two_le
  have hpq_pos : (0 : ℝ) < (p : ℝ) + (q : ℝ) := by positivity
  have hlt1 : 1 - 3 * ε < primeImbalance p q := by
    have h1 := (abs_lt.mp himb).1
    dsimp only [ε] at h1 ⊢
    linarith
  have hfrac : 2 * (q : ℝ) / ((p : ℝ) + (q : ℝ)) < 3 * ε := by
    rw [primeImbalance_def] at hlt1
    have hsplit : ((p : ℝ) - (q : ℝ)) / ((p : ℝ) + (q : ℝ)) =
        1 - 2 * (q : ℝ) / ((p : ℝ) + (q : ℝ)) := by
      field_simp
      ring
    linarith
  have hmul : 2 * (q : ℝ) < 3 * ε * ((p : ℝ) + (q : ℝ)) :=
    (div_lt_iff₀ hpq_pos).mp hfrac
  have hp_gt : 4 < 3 * ε * ((p : ℝ) + 2) := by
    nlinarith
  rw [sub_lt_iff_lt_add, div_lt_iff₀' (by positivity)]
  linarith

/-- **Uniform Unconditional Search Complexity Bound (via Classical PNT)**: there exist absolute
constants `C₁, C₂ > 0` (independent of `t`) such that for every `t ∈ (0, 1)` and every
`ε ∈ (0, exp (-1)]`, there exist primes `p > q` with `|(p - q) / (p + q) - t| < ε` and
`max p q ≤ C₁ * exp (C₂ * (log (1 / ε)) ^ 2)`. -/
theorem primeImbalance_search_bound_of_pnt_uniform :
    ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧
      ∀ t : ℝ, t ∈ Set.Ioo (0 : ℝ) 1 →
      ∀ ε : ℝ, 0 < ε → ε ≤ Real.exp (-1) →
        ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q < p ∧ |primeImbalance p q - t| < ε ∧
          ((max p q : ℕ) : ℝ) ≤ C₁ * Real.exp (C₂ * (Real.log (1 / ε)) ^ 2) := by
  obtain ⟨c, C, hc, hC, hpnt⟩ := Chebyshev.exists_abs_theta_sub_self_le_exp_sqrt_log
  set A : ℝ := max 0 (Real.log (12 * C)) + 2
  have hA_pos : 0 < A := by
    have : 0 ≤ max 0 (Real.log (12 * C)) := le_max_left 0 _
    linarith
  set C₂' : ℝ := (A / c) ^ 2
  have hC₂'_nonneg : 0 ≤ C₂' := sq_nonneg _
  refine ⟨80, C₂' + 1, by norm_num, by positivity, ?_⟩
  intro t ht ε hε0 hε_exp
  have hexp_neg1_lt : Real.exp (-1) < 1 / 2 := by
    rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos 1) (by norm_num)]
    linarith [Real.exp_one_gt_d9]
  have hε_half : ε < 1 / 2 := hε_exp.trans_lt hexp_neg1_lt
  set t' : ℝ := max (ε / 2) (min t (1 - ε / 2))
  have ht'_lo : ε / 2 ≤ t' := le_max_left _ _
  have ht'_hi : t' ≤ 1 - ε / 2 := max_le (by linarith) (min_le_right _ _)
  have ht'_mem : t' ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have htt'_abs : |t' - t| ≤ ε / 2 := by
    rw [abs_sub_le_iff]
    constructor
    · have hmin : min t (1 - ε / 2) ≤ t := min_le_left _ _
      have hmax : t' ≤ max (ε / 2) t := max_le_max_left _ hmin
      have hle_sum : max (ε / 2) t ≤ t + ε / 2 := max_le (by linarith [ht.1]) (by linarith)
      linarith
    · have hmin : min t (1 - ε / 2) ≤ t' := le_max_right _ _
      rcases le_total t (1 - ε / 2) with hle | hle
      · rw [min_eq_left hle] at hmin
        linarith
      · rw [min_eq_right hle] at hmin
        linarith [ht.2]
  set r : ℝ := targetPrimeRatio t'
  have hr1 : 1 < r := one_lt_targetPrimeRatio ht'_mem
  have hr0 : 0 < r := zero_lt_one.trans hr1
  have hr_le : r ≤ 4 / ε := by
    have h1t : ε / 2 ≤ 1 - t' := by linarith
    have ht1 : 1 + t' ≤ 2 := by linarith [ht'_mem.2]
    dsimp only [r]
    rw [targetPrimeRatio_def, div_le_div_iff₀ (by linarith [ht'_mem.2]) hε0]
    nlinarith
  set δ : ℝ := ε / 6
  have hδ0 : 0 < δ := by positivity
  have hδ_r : δ ≤ (r - 1) / (2 * r) := by
    have h1t : 0 < 1 - t' := by linarith [ht'_mem.2]
    have h1pt : 0 < 1 + t' := by linarith [ht'_mem.1]
    have hratio : (r - 1) / (2 * r) = t' / (1 + t') := by
      dsimp only [r]
      rw [targetPrimeRatio_def]
      field_simp
      ring
    rw [hratio]
    dsimp only [δ]
    rw [div_le_div_iff₀ (by norm_num) h1pt]
    nlinarith
  have hδ_half : δ ≤ 1 / 2 := by
    dsimp only [δ]
    linarith
  have hlog_inv_ge1 : 1 ≤ Real.log (1 / ε) := by
    rw [Real.le_log_iff_exp_le (one_div_pos.mpr hε0), one_div,
      le_inv_comm₀ (Real.exp_pos _) hε0, ← Real.exp_neg]
    exact hε_exp
  set L : ℝ := (max 0 (Real.log (2 * C / δ)) + 1) / c
  have hL_le : L ≤ (A / c) * Real.log (1 / ε) := by
    have h2C_eq : 2 * C / δ = 12 * C * (1 / ε) := by
      dsimp only [δ]
      field_simp
      norm_num
    have hlog_prod : Real.log (2 * C / δ) = Real.log (12 * C) + Real.log (1 / ε) := by
      rw [h2C_eq, Real.log_mul (by positivity) (one_div_pos.mpr hε0).ne']
    have hmax_le : max 0 (Real.log (2 * C / δ)) + 1 ≤ A * Real.log (1 / ε) := by
      have hnonneg_max : 0 ≤ max 0 (Real.log (12 * C)) := le_max_left 0 _
      have hmul_max : max 0 (Real.log (12 * C)) ≤
          max 0 (Real.log (12 * C)) * Real.log (1 / ε) :=
        le_mul_of_one_le_right hnonneg_max hlog_inv_ge1
      have hle_mul : Real.log (12 * C) ≤ max 0 (Real.log (12 * C)) * Real.log (1 / ε) :=
        (le_max_right _ _).trans hmul_max
      have hA_eq : A * Real.log (1 / ε) =
          (max 0 (Real.log (12 * C)) * Real.log (1 / ε) + Real.log (1 / ε)) +
            Real.log (1 / ε) := by
        dsimp only [A]
        ring
      have h1 : Real.log (2 * C / δ) + 1 ≤ A * Real.log (1 / ε) := by
        rw [hlog_prod, hA_eq]
        exact add_le_add (add_le_add_left hle_mul _) hlog_inv_ge1
      have h2 : 0 + 1 ≤ A * Real.log (1 / ε) := by
        have hpos_prod : 0 ≤ max 0 (Real.log (12 * C)) * Real.log (1 / ε) := by positivity
        linarith
      rw [← max_add_add_right]
      exact max_le h2 h1
    calc
      L = (max 0 (Real.log (2 * C / δ)) + 1) / c := rfl
      _ ≤ (A * Real.log (1 / ε)) / c := div_le_div_of_nonneg_right hmax_le hc.le
      _ = (A / c) * Real.log (1 / ε) := by ring
  have hL_nonneg : 0 ≤ L := by
    have : 0 ≤ max 0 (Real.log (2 * C / δ)) := le_max_left 0 _
    positivity
  have hL_sq : L ^ 2 ≤ C₂' * (Real.log (1 / ε)) ^ 2 := by
    calc
      L ^ 2 ≤ ((A / c) * Real.log (1 / ε)) ^ 2 := sq_le_sq.mpr (by
        rw [abs_of_nonneg hL_nonneg, abs_of_nonneg (by positivity)]
        exact hL_le)
      _ = C₂' * (Real.log (1 / ε)) ^ 2 := by
          dsimp only [C₂']
          ring
  set X₀ : ℝ := max 4 (2 * Real.exp (L ^ 2))
  have hX₀_nonneg : 0 ≤ X₀ := le_trans (by norm_num) (le_max_left 4 _)
  set M : ℕ := max 2 ⌈X₀⌉₊
  obtain ⟨q, hq, hMq, hq2M⟩ := bertrand_postulate (le_max_left 2 ⌈X₀⌉₊)
  have hX₀_le_M : X₀ ≤ (M : ℝ) :=
    (Nat.le_ceil X₀).trans (Nat.cast_le.mpr (le_max_right 2 _))
  have hX₀_lt_q : X₀ < (q : ℝ) := hX₀_le_M.trans_lt (Nat.cast_lt.mpr hMq)
  have hqr_ge_X₀ : X₀ ≤ (q : ℝ) * r := by
    have hX₀_pos : 0 < X₀ := lt_of_lt_of_le (by norm_num) (le_max_left 4 _)
    nlinarith
  obtain ⟨p, hp, hpa, hpb, hp_err⟩ :=
    exists_prime_in_rel_interval_explicit hc hC hpnt hδ0 hδ_half
      ((le_max_left 4 _).trans hqr_ge_X₀) ((le_max_right 4 _).trans hqr_ge_X₀)
  have hqp_real : (q : ℝ) < (p : ℝ) := by
    have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq.pos
    have hmul : δ * (2 * r) ≤ r - 1 := (le_div_iff₀ (by positivity)).mp hδ_r
    have h1 : (q : ℝ) < (q : ℝ) * r * (1 - δ) := by nlinarith
    exact h1.trans hpa
  have hqp : q < p := Nat.cast_lt.mp hqp_real
  have himb_t' : |primeImbalance p q - t'| < 3 * δ :=
    abs_primeImbalance_sub_target_lt hq.pos ht'_mem hδ0 hp_err
  have himb_lt : |primeImbalance p q - t| < ε := by
    have htri : |primeImbalance p q - t| ≤ |primeImbalance p q - t'| + |t' - t| := by
      have hsub : primeImbalance p q - t = (primeImbalance p q - t') + (t' - t) := by ring
      rw [hsub]
      exact abs_add_le _ _
    have h3δ : 3 * δ = ε / 2 := by
      dsimp only [δ]
      ring
    linarith
  have hp_bound : (p : ℝ) ≤ 80 * Real.exp ((C₂' + 1) * (Real.log (1 / ε)) ^ 2) := by
    have hexp_ge1 : 1 ≤ Real.exp (C₂' * (Real.log (1 / ε)) ^ 2) :=
      Real.one_le_exp (by positivity)
    have hX₀_bound : X₀ ≤ 4 * Real.exp (C₂' * (Real.log (1 / ε)) ^ 2) := by
      apply max_le
      · linarith
      · have h1 := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hL_sq) (by norm_num : (0 : ℝ) ≤ 2)
        linarith
    have hM_bound : (M : ℝ) ≤ 5 * Real.exp (C₂' * (Real.log (1 / ε)) ^ 2) := by
      have hceil_lt : (⌈X₀⌉₊ : ℝ) < X₀ + 1 := Nat.ceil_lt_add_one hX₀_nonneg
      have hM_le : (M : ℝ) ≤ max 2 (X₀ + 1) := by
        dsimp only [M]
        rw [Nat.cast_max]
        exact max_le_max (by norm_num) hceil_lt.le
      have hmax_le : max (2 : ℝ) (X₀ + 1) ≤ 5 * Real.exp (C₂' * (Real.log (1 / ε)) ^ 2) :=
        max_le (by linarith) (by linarith)
      exact hM_le.trans hmax_le
    have hq_bound : (q : ℝ) ≤ 10 * Real.exp (C₂' * (Real.log (1 / ε)) ^ 2) := by
      have hq2M' : (q : ℝ) ≤ 2 * (M : ℝ) := by exact_mod_cast hq2M.le
      linarith
    have hp_le_2qr : (p : ℝ) ≤ 2 * ((q : ℝ) * r) := by nlinarith
    have hinv_le_exp : 1 / ε ≤ Real.exp ((Real.log (1 / ε)) ^ 2) := by
      have hlog_le_sq : Real.log (1 / ε) ≤ (Real.log (1 / ε)) ^ 2 := by
        nlinarith
      calc
        1 / ε = Real.exp (Real.log (1 / ε)) := (Real.exp_log (one_div_pos.mpr hε0)).symm
        _ ≤ Real.exp ((Real.log (1 / ε)) ^ 2) := Real.exp_le_exp.mpr hlog_le_sq
    calc
      (p : ℝ) ≤ 2 * ((q : ℝ) * r) := hp_le_2qr
      _ ≤ 2 * ((10 * Real.exp (C₂' * (Real.log (1 / ε)) ^ 2)) * (4 / ε)) := by gcongr
      _ = 80 * (Real.exp (C₂' * (Real.log (1 / ε)) ^ 2) * (1 / ε)) := by ring
      _ ≤ 80 * (Real.exp (C₂' * (Real.log (1 / ε)) ^ 2) * Real.exp ((Real.log (1 / ε)) ^ 2)) := by
          gcongr
      _ = 80 * Real.exp ((C₂' + 1) * (Real.log (1 / ε)) ^ 2) := by
          rw [← Real.exp_add]
          ring_nf
  refine ⟨p, q, hp, hq, hqp, himb_lt, ?_⟩
  rw [Nat.max_eq_left hqp.le]
  exact hp_bound

/-- **Elementary lower bound at `t = 1 / 3`**: since `2 * q` is never prime for prime `q`, every
pair of primes `p > q` satisfies `|(p - q) / (p + q) - 1 / 3| ≥ 2 / (3 * (p + q)) > 1 / (3 * p)`.
Consequently, any approximation within `ε` requires `p > 1 / (3 * ε)`. -/
theorem primeImbalance_lower_bound_at_one_third {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hqp : q < p) {ε : ℝ} (himb : |primeImbalance p q - 1 / 3| < ε) :
    1 / (3 * ε) < (p : ℝ) := by
  have hε : 0 < ε := lt_of_le_of_lt (abs_nonneg _) himb
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  have hpq_pos : (0 : ℝ) < (p : ℝ) + (q : ℝ) := by positivity
  have hp_ne : p ≠ 2 * q := by
    rintro rfl
    have h2eq : 2 = 2 * q := (hp.eq_one_or_self_of_dvd 2 ⟨q, rfl⟩).resolve_left (by decide)
    have hq2 : 2 ≤ q := hq.two_le
    omega
  have habs_p2q : (1 : ℝ) ≤ |(p : ℝ) - 2 * (q : ℝ)| := by
    rcases lt_or_gt_of_ne hp_ne with hlt | hgt
    · have h1 : (p : ℝ) + 1 ≤ 2 * (q : ℝ) := by exact_mod_cast (by omega : p + 1 ≤ 2 * q)
      rw [abs_of_neg (by linarith)]
      linarith
    · have h1 : 2 * (q : ℝ) + 1 ≤ (p : ℝ) := by exact_mod_cast (by omega : 2 * q + 1 ≤ p)
      rw [abs_of_pos (by linarith)]
      linarith
  have hdiff : primeImbalance p q - 1 / 3 =
      2 * ((p : ℝ) - 2 * (q : ℝ)) / (3 * ((p : ℝ) + (q : ℝ))) := by
    rw [primeImbalance_def]
    field_simp
    ring
  have habs_eq : |primeImbalance p q - 1 / 3| =
      2 * |(p : ℝ) - 2 * (q : ℝ)| / (3 * ((p : ℝ) + (q : ℝ))) := by
    have hden_pos : (0 : ℝ) < 3 * ((p : ℝ) + (q : ℝ)) := by positivity
    rw [hdiff, abs_div, abs_mul, abs_of_pos (by norm_num), abs_of_pos hden_pos]
  have hlow1 : 2 / (3 * ((p : ℝ) + (q : ℝ))) ≤ |primeImbalance p q - 1 / 3| := by
    rw [habs_eq]
    have hnum : (2 : ℝ) ≤ 2 * |(p : ℝ) - 2 * (q : ℝ)| := by linarith
    exact div_le_div_of_nonneg_right hnum (by positivity)
  have hpq_lt : (p : ℝ) + (q : ℝ) < 2 * (p : ℝ) := by
    have hqp' : (q : ℝ) < (p : ℝ) := Nat.cast_lt.mpr hqp
    linarith
  have hlow2 : 1 / (3 * (p : ℝ)) < 2 / (3 * ((p : ℝ) + (q : ℝ))) := by
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have hlt_eps : 1 / (3 * (p : ℝ)) < ε := lt_of_lt_of_le hlow2 hlow1 |>.trans himb
  have hmul : 1 < ε * (3 * (p : ℝ)) := (div_lt_iff₀ (by positivity)).mp hlt_eps
  rw [div_lt_iff₀' (by positivity)]
  linarith

/-- **Disproof of the worst-case bound `O((1 / √ε) * log (1 / ε))`** (`Theorem 4` proof,
`main__2_.tex` line 176): even at the fixed target
`t = 1 / 3 ∈ (0, 1)`, no constants `C, ε₀` can guarantee primes `p > q` with
`|(p - q) / (p + q) - 1 / 3| < ε` and `max p q ≤ C * ((1 / √ε) * log (1 / ε))` for all
`ε ∈ (0, ε₀]`. -/
theorem not_complexity_proof_bound_sqrt_log :
    ¬ ∃ C ε₀ : ℝ, 0 < ε₀ ∧
      ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
        ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q < p ∧
          |primeImbalance p q - 1 / 3| < ε ∧
          ((max p q : ℕ) : ℝ) ≤ C * ((1 / Real.sqrt ε) * Real.log (1 / ε)) := by
  rintro ⟨C, ε₀, hε₀, h⟩
  set M : ℝ := max C 1
  have hM1 : 1 ≤ M := le_max_right C 1
  have hCM : C ≤ M := le_max_left C 1
  set u : ℝ := max (max (1 / ε₀) 2) (12 * M + 1)
  have hu2 : 2 ≤ u := (le_max_right _ 2).trans (le_max_left _ _)
  have hu_pos : 0 < u := by linarith
  have hu_eps : 1 / ε₀ ≤ u := (le_max_left _ 2).trans (le_max_left _ _)
  have hu_M : 12 * M + 1 ≤ u := le_max_right _ _
  set ε : ℝ := 1 / u ^ 4
  have hε_pos : 0 < ε := by positivity
  have hu_ge1 : 1 ≤ u := by linarith
  have hu_le_u4 : u ≤ u ^ 4 := by
    calc
      u = u * 1 := by ring
      _ ≤ u * u ^ 3 := mul_le_mul_of_nonneg_left (one_le_pow₀ hu_ge1) hu_pos.le
      _ = u ^ 4 := by ring
  have hε_le : ε ≤ ε₀ := by
    dsimp only [ε]
    rw [div_le_iff₀ (by positivity)]
    calc
      1 ≤ ε₀ * u := (div_le_iff₀' hε₀).mp hu_eps
      _ ≤ ε₀ * u ^ 4 := mul_le_mul_of_nonneg_left hu_le_u4 hε₀.le
  obtain ⟨p, q, hp, hq, hqp, himb, hp_ub⟩ := h ε hε_pos hε_le
  have hp_lb : 1 / (3 * ε) < (p : ℝ) := primeImbalance_lower_bound_at_one_third hp hq hqp himb
  have hsqrt_inv : 1 / Real.sqrt ε = u ^ 2 := by
    have hε_eq : ε = (1 / u ^ 2) ^ 2 := by
      dsimp only [ε]
      ring
    rw [hε_eq, Real.sqrt_sq (by positivity), one_div_one_div]
  have hinv_eq : 1 / ε = u ^ 4 := by
    dsimp only [ε]
    rw [one_div_one_div]
  have hlog_le : Real.log (1 / ε) ≤ 4 * u := by
    rw [hinv_eq, Real.log_pow]
    have hlog_u : Real.log u ≤ u - 1 := Real.log_le_sub_one_of_pos hu_pos
    norm_num
    linarith
  have hp_le_max : (p : ℝ) ≤ ((max p q : ℕ) : ℝ) := by
    exact_mod_cast le_max_left p q
  have hrhs_nonneg : 0 ≤ (1 / Real.sqrt ε) * Real.log (1 / ε) := by
    have hlog_nonneg : 0 ≤ Real.log (1 / ε) := by
      rw [hinv_eq]
      exact Real.log_nonneg (one_le_pow₀ hu_ge1)
    positivity
  have hp_ub' : (p : ℝ) ≤ 4 * M * u ^ 3 := by
    calc
      (p : ℝ) ≤ ((max p q : ℕ) : ℝ) := hp_le_max
      _ ≤ C * ((1 / Real.sqrt ε) * Real.log (1 / ε)) := hp_ub
      _ ≤ M * ((1 / Real.sqrt ε) * Real.log (1 / ε)) :=
          mul_le_mul_of_nonneg_right hCM hrhs_nonneg
      _ ≤ M * (u ^ 2 * (4 * u)) := by
          rw [hsqrt_inv]
          gcongr
      _ = 4 * M * u ^ 3 := by ring
  have h1_div_3eps : 1 / (3 * ε) = u ^ 4 / 3 := by
    dsimp only [ε]
    field_simp
  have hcontra : 4 * M * u ^ 3 < u ^ 4 / 3 := by
    have hpos3 : 0 < u ^ 3 := by positivity
    nlinarith
  linarith

/-- **Counterexample to the intermediate algebraic identities in the proof of Lemma 2**
(`main__2_.tex` lines 73–74): at the valid prime pair
`(p, q) = (3, 2)` and target `t = 1 / 3 ∈ (0, 1)` (`r = targetPrimeRatio (1 / 3) = 2`), the
true error is `|(3 - 2) / (3 + 2) - 1 / 3| = 2 / 15`, whereas the expressions on lines 73 and 74
evaluate to `1 / 3` and `7 / 15`, respectively. -/
theorem lemma2_proof_algebra_counterexample :
    let p : ℕ := 3
    let q : ℕ := 2
    let t : ℝ := 1 / 3
    let r : ℝ := targetPrimeRatio t
    p.Prime ∧ q.Prime ∧ q < p ∧ t ∈ Set.Ioo (0 : ℝ) 1 ∧
      |primeImbalance p q - t| = 2 / 15 ∧
      |((p : ℝ) - (q : ℝ) * r) * ((q : ℝ) + (q : ℝ) * r) +
        ((q : ℝ) * r) * ((q : ℝ) - (p : ℝ))| /
        (((p : ℝ) + (q : ℝ)) * ((q : ℝ) * r + (q : ℝ))) ≠
          |primeImbalance p q - t| ∧
      ((q : ℝ) * |(p : ℝ) - (q : ℝ) * r|) /
        (((p : ℝ) + (q : ℝ)) * ((q : ℝ) * r + (q : ℝ))) *
          |2 * ((q : ℝ) * r) + (q : ℝ) - (p : ℝ)| ≠
          |primeImbalance p q - t| := by
  intro p q t r
  have hp : p.Prime := by norm_num
  have hq : q.Prime := by norm_num
  have hqp : q < p := by decide
  have ht : t ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hr : r = 2 := by
    dsimp only [r, t]
    rw [targetPrimeRatio_def]
    norm_num
  have himb : |primeImbalance p q - t| = 2 / 15 := by
    dsimp only [p, q, t]
    rw [primeImbalance_def]
    norm_num
  refine ⟨hp, hq, hqp, ht, himb, ?_, ?_⟩
  · rw [hr, himb]
    dsimp only [p, q]
    norm_num
  · rw [hr, himb]
    dsimp only [p, q]
    norm_num

/-- **Counterexample to the average-spacing heuristic**: for any
`M ≥ 2`, the `M`-element subset `{k / (2 * M) : 1 ≤ k ≤ M}` of `(0, 1)` has consecutive spacing
`1 / (2 * M)`, yet every element is bounded away from `3 / 4` by at least `1 / 4`. Thus a
cardinality or average-spacing bound alone does not imply `ε`-density in `(0, 1)` without
equidistribution. -/
theorem average_spacing_not_imply_dense_counterexample {M : ℕ} (hM : 2 ≤ M) :
    let A : Set ℝ := {x : ℝ | ∃ k : ℕ, 1 ≤ k ∧ k ≤ M ∧ x = (k : ℝ) / (2 * (M : ℝ))}
    A ⊆ Set.Ioo (0 : ℝ) 1 ∧ ∀ x ∈ A, (1 : ℝ) / 4 ≤ |x - 3 / 4| := by
  intro A
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  refine ⟨?_, ?_⟩
  · rintro x ⟨k, hk1, hkM, rfl⟩
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
    have hk_le : (k : ℝ) ≤ (M : ℝ) := Nat.cast_le.mpr hkM
    refine ⟨div_pos hk_pos (by positivity), ?_⟩
    rw [div_lt_one (by positivity)]
    linarith
  · rintro x ⟨k, _, hkM, rfl⟩
    have hk_le : (k : ℝ) ≤ (M : ℝ) := Nat.cast_le.mpr hkM
    have hx_le : (k : ℝ) / (2 * (M : ℝ)) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    rw [abs_of_neg (by linarith)]
    linarith

end Papers.arxiv_2506_12063
