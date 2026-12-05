module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adi Glücksam, Leticia Pardo-Simón,
   "Simply Connected Wandering Domains of Small Order Entire Functions", arXiv:2511.23343v1,
   https://arxiv.org/abs/2511.23343. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_23343.Parameters

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Papers.arxiv_2511_23343.BaseCollar

/-!
# Inductive Step Auxiliary Estimates (`arXiv:2511.23343v1`, Section 4.3 Part 2)

Provides scale-sequence tail-sum/product estimates, the bundled threshold environment `ScaleEnv`,
and the core analytic lemmas for Proposition 4.6, `(S_d)(i)`, and `(S_c)(iii)` in Section 4.3
Part 2 of Adi Glücksam and Leticia Pardo-Simón, *"Simply Connected Wandering Domains of Small
Order Entire Functions"* (`arXiv:2511.23343v1`), proved under standard Lean axioms.

## Main declarations

* `ScaleEnv`, `exists_scaleEnv_threshold`: unified threshold bundle for admissible scale sequences.
* `deriv_sub_norm_lt_of_sa`, `iterate_approx_riemannMapInv`: Cauchy derivative difference and
  iterated approximation bounds.
* `prop_4_6_step_part3`, `prop_4_6_core`: intertwined induction for Proposition 4.6 `(1)`–`(3)`.

## Source correspondence

Supports Section 4.3 Part 2 (lines 1273–1400) of `arXiv:2511.23343v1`.
-/

namespace Papers.arxiv_2511_23343

open Complex Metric Set
open scoped Real

public section

/-! ### Part 1: Elementary product, tail-sum, and scale-sequence helpers -/

private lemma one_sub_sum_le_prod_one_sub (s : Finset ℕ) (a : ℕ → ℝ)
    (ha : ∀ x ∈ s, 0 ≤ a x ∧ a x ≤ 1) :
    1 - ∑ x ∈ s, a x ≤ ∏ x ∈ s, (1 - a x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    have hxs : ∀ y ∈ s, 0 ≤ a y ∧ a y ≤ 1 := fun y hy ↦ ha y (Finset.mem_insert_of_mem hy)
    have hx0 : 0 ≤ a x := (ha x (Finset.mem_insert_self x s)).1
    have hx1 : a x ≤ 1 := (ha x (Finset.mem_insert_self x s)).2
    have hsum_nn : 0 ≤ ∑ y ∈ s, a y := Finset.sum_nonneg fun y hy ↦ (hxs y hy).1
    rw [Finset.sum_insert hx, Finset.prod_insert hx]
    have hih := ih hxs
    have hmul : (1 - a x) * (1 - ∑ y ∈ s, a y) ≤ (1 - a x) * ∏ y ∈ s, (1 - a y) :=
      mul_le_mul_of_nonneg_left hih (sub_nonneg.mpr hx1)
    nlinarith only [hmul, mul_nonneg hx0 hsum_nn]

private lemma geom_half_step (a : ℕ → ℝ) (k₀ : ℕ)
    (hstep : ∀ m, k₀ ≤ m → a (m + 1) ≤ a m / 2) :
    ∀ n : ℕ, a (k₀ + n) ≤ (1 / 2 : ℝ) ^ n * a k₀ := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 := hstep (k₀ + n) (Nat.le_add_right k₀ n)
    rw [show k₀ + (n + 1) = (k₀ + n) + 1 by omega, pow_succ]
    linarith only [h1, ih]

private lemma sum_Icc_geom_half_lt (a : ℕ → ℝ) (k₀ n : ℕ) (_h0 : 0 < a k₀)
    (hstep : ∀ m, k₀ ≤ m → a (m + 1) ≤ a m / 2) :
    ∑ m ∈ Finset.Icc k₀ (k₀ + n), a m ≤ (2 - (1 / 2 : ℝ) ^ n) * a k₀ := by
  induction n with
  | zero =>
    simp only [add_zero, Finset.Icc_self, Finset.sum_singleton, pow_zero]
    linarith
  | succ n ih =>
    have hmem : k₀ + (n + 1) ∉ Finset.Icc k₀ (k₀ + n) := by simp
    have hIcc : Finset.Icc k₀ (k₀ + (n + 1)) = insert (k₀ + (n + 1)) (Finset.Icc k₀ (k₀ + n)) := by
      ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert hmem]
    have hterm := geom_half_step a k₀ hstep (n + 1)
    have hpow : (1 / 2 : ℝ) ^ (n + 1) * a k₀ = (1 / 2 : ℝ) ^ n * a k₀ / 2 := by
      rw [pow_succ]; ring
    have hexp1 : (2 - (1 / 2 : ℝ) ^ n) * a k₀ = 2 * a k₀ - (1 / 2 : ℝ) ^ n * a k₀ := by ring
    have hexp2 : (2 - (1 / 2 : ℝ) ^ (n + 1)) * a k₀ =
        2 * a k₀ - (1 / 2 : ℝ) ^ (n + 1) * a k₀ := by ring
    linarith only [ih, hterm, hpow, hexp1, hexp2]

/-- Strict geometric tail bound for `∑ m ∈ Finset.Icc a b, 1 / τ (m + 1)`. -/
theorem sum_Icc_inv_tau_lt {α : ℝ} {τ : ℕ → ℝ} (hτ : IsAdmissibleScaleSeq α τ)
    (hpow4 : ∀ k ≥ 1, τ k ^ 4 ≤ τ (k + 1)) (hτ1 : 2 < τ 1) {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) :
    ∑ m ∈ Finset.Icc a b, 1 / τ (m + 1) < 2 / τ (a + 1) := by
  have hpos : 0 < 1 / τ (a + 1) := by
    have := one_lt_tau hτ (by omega : 1 ≤ a + 1); positivity
  have hstep : ∀ m, a ≤ m → 1 / τ (m + 1 + 1) ≤ (1 / τ (m + 1)) / 2 := fun m hm ↦ by
    have hm1 : 1 ≤ m + 1 := by omega
    have htm_gt2 : 2 < τ (m + 1) := lt_of_lt_of_le hτ1 (tau_mono hτ le_rfl hm1)
    have htm2_gt1 := one_lt_tau hτ (by omega : 1 ≤ m + 1 + 1)
    have h4 := hpow4 (m + 1) hm1
    have hsq : 4 < τ (m + 1) ^ 2 := by nlinarith only [htm_gt2]
    have h4_eq : τ (m + 1) ^ 4 = τ (m + 1) ^ 2 * τ (m + 1) ^ 2 := by ring
    rw [div_div, one_div_le_one_div (by linarith) (by linarith)]
    nlinarith only [h4, hsq, h4_eq, htm_gt2]
  have hle := sum_Icc_geom_half_lt (fun m ↦ 1 / τ (m + 1)) a (b - a) hpos hstep
  rw [show a + (b - a) = b by omega] at hle
  have hpow_pos : (0 : ℝ) < (1 / 2 : ℝ) ^ (b - a) := by positivity
  have hlt : (2 - (1 / 2 : ℝ) ^ (b - a)) * (1 / τ (a + 1)) < 2 * (1 / τ (a + 1)) :=
    mul_lt_mul_of_pos_right (by linarith) hpos
  exact hle.trans_lt (by simpa [div_eq_mul_inv] using hlt)

/-- Non-strict geometric tail bound for `∑ m ∈ Finset.Icc a b, 1 / τ (m + 1)`. -/
theorem sum_Icc_inv_tau_le {α : ℝ} {τ : ℕ → ℝ} (hτ : IsAdmissibleScaleSeq α τ)
    (hpow4 : ∀ k ≥ 1, τ k ^ 4 ≤ τ (k + 1)) (hτ1 : 2 < τ 1) {a b : ℕ} (ha : 1 ≤ a) :
    ∑ m ∈ Finset.Icc a b, 1 / τ (m + 1) ≤ 2 / τ (a + 1) := by
  by_cases hab : a ≤ b
  · exact (sum_Icc_inv_tau_lt hτ hpow4 hτ1 ha hab).le
  · rw [Finset.Icc_eq_empty hab, Finset.sum_empty]
    have := one_lt_tau hτ (by omega : 1 ≤ a + 1); positivity

/-- Geometric tail bound for `∑ ℓ ∈ Finset.Icc a b, 3 ^ ℓ / τ (ℓ + 1)`. -/
theorem sum_Icc_three_pow_div_tau_le {α : ℝ} {τ : ℕ → ℝ} (hτ : IsAdmissibleScaleSeq α τ)
    (hpow4 : ∀ k ≥ 1, τ k ^ 4 ≤ τ (k + 1)) (hτ1 : 6 < τ 1) {a b : ℕ} (ha : 1 ≤ a) :
    ∑ ℓ ∈ Finset.Icc a b, (3 : ℝ) ^ ℓ / τ (ℓ + 1) ≤ 2 * (3 : ℝ) ^ a / τ (a + 1) := by
  by_cases hab : a ≤ b
  · have hpos : 0 < (3 : ℝ) ^ a / τ (a + 1) := by
      have := one_lt_tau hτ (by omega : 1 ≤ a + 1); positivity
    have hstep : ∀ m, a ≤ m →
        (3 : ℝ) ^ (m + 1) / τ (m + 1 + 1) ≤ ((3 : ℝ) ^ m / τ (m + 1)) / 2 := fun m hm ↦ by
      have hm1 : 1 ≤ m + 1 := by omega
      have htm_gt6 : 6 < τ (m + 1) := lt_of_lt_of_le hτ1 (tau_mono hτ le_rfl hm1)
      have htm2_gt1 := one_lt_tau hτ (by omega : 1 ≤ m + 1 + 1)
      have h4 := hpow4 (m + 1) hm1
      have hsq : 36 < τ (m + 1) ^ 2 := by nlinarith only [htm_gt6]
      have hcube : 6 < τ (m + 1) ^ 3 := by
        rw [show τ (m + 1) ^ 3 = τ (m + 1) ^ 2 * τ (m + 1) by ring]
        nlinarith only [hsq, htm_gt6]
      have h6le : 6 * τ (m + 1) ≤ τ (m + 1 + 1) := by
        rw [show τ (m + 1) ^ 4 = τ (m + 1) ^ 3 * τ (m + 1) by ring] at h4
        nlinarith only [h4, hcube, htm_gt6]
      rw [div_div, pow_succ, div_le_div_iff₀ (by linarith) (by linarith)]
      have h3p : (0 : ℝ) < (3 : ℝ) ^ m := by positivity
      nlinarith only [h6le, h3p]
    have hle := sum_Icc_geom_half_lt (fun m ↦ (3 : ℝ) ^ m / τ (m + 1)) a (b - a) hpos hstep
    rw [show a + (b - a) = b by omega] at hle
    have hpow_nn : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (b - a) := by positivity
    have hmul : (2 - (1 / 2 : ℝ) ^ (b - a)) * ((3 : ℝ) ^ a / τ (a + 1)) ≤
        2 * ((3 : ℝ) ^ a / τ (a + 1)) :=
      mul_le_mul_of_nonneg_right (by linarith) hpos.le
    exact hle.trans (by simpa [mul_div_assoc] using hmul)
  · rw [Finset.Icc_eq_empty hab, Finset.sum_empty]
    have := one_lt_tau hτ (by omega : 1 ≤ a + 1); positivity

private lemma sum_Icc_three_pow_inv_le (n : ℕ) :
    ∑ ℓ ∈ Finset.Icc 1 n, ((1 / 3 : ℝ) ^ ℓ) ≤ 1 / 2 := by
  have hexact : ∀ k : ℕ, ∑ ℓ ∈ Finset.Icc 1 k, (1 / 3 : ℝ) ^ ℓ =
      (1 / 2 : ℝ) * (1 - (1 / 3 : ℝ) ^ k) := by
    intro k
    induction k with
    | zero => simp
    | succ m ihm =>
      have hI : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hI, Finset.sum_insert (by simp), ihm, pow_succ]; ring
  rw [hexact n]
  have : (0 : ℝ) ≤ (1 / 3 : ℝ) ^ n := by positivity
  linarith

/-- Bundled quantitative bounds satisfied by any admissible scale sequence `τ` with `τ 1`
exceeding a threshold depending only on `U` and `α`. -/
structure ScaleEnv (U : Set ℂ) (α : ℝ) (τ : ℕ → ℝ) : Prop where
  admissible : IsAdmissibleScaleSeq α τ
  pow4 : ∀ k ≥ 1, τ k ^ 4 ≤ τ (k + 1)
  three_log : ∀ k ≥ 1,
    (3 : ℝ) ^ k / τ k * Real.log (τ k) ^ 2 < collarRadius τ k ∧
    (3 : ℝ) ^ k / τ k * Real.log (τ k) ^ 3 < collarRadius τ k
  rho_ext : collarRadius τ 0 < riemannExtRadius U
  rho_small : collarRadius τ 0 < 1 / 16
  log_gt_40 : 40 < Real.log (τ 1)
  log_gt_4C : 4 * domainLipConst U < Real.log (τ 1)
  two_exp_neg_lt : ∀ k ≥ 1, 2 * Real.exp (-τ k ^ α) < 1 / τ (k + 1)

/-- Threshold existence for `ScaleEnv U α τ`. -/
theorem exists_scaleEnv_threshold {U : Set ℂ} (hU : IsNormalizedAnalyticDomain U)
    {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ T > 0, ∀ τ : ℕ → ℝ, IsAdmissibleScaleSeq α τ → T < τ 1 → ScaleEnv U α τ := by
  obtain ⟨T4, hT4, hpow4⟩ := tau_pow_growth α 4
  obtain ⟨T3, hT3, h3log⟩ := tau_three_pow_mul_log_lt_collarRadius hα
  obtain ⟨Text, hText, hext⟩ := collarRadius_zero_lt_riemannExtRadius hU α
  let T16 : ℝ := Real.exp (Real.exp 16)
  let T40 : ℝ := Real.exp 40
  let T4C : ℝ := Real.exp (4 * domainLipConst U)
  let Tα : ℝ := (2 : ℝ) ^ (7 / α)
  let T := max (max (max T4 T3) (max Text T16)) (max (max T40 T4C) Tα)
  refine ⟨T, lt_of_lt_of_le hT4 (le_trans (le_max_left _ _) (le_trans (le_max_left _ _)
    (le_max_left _ _))), fun τ hτ hT ↦ ?_⟩
  simp only [T, max_lt_iff] at hT
  rcases hT with ⟨⟨⟨hT4', hT3'⟩, ⟨hText', hT16'⟩⟩, ⟨⟨hT40', hT4C'⟩, hTα'⟩⟩
  have hτ1_pos : 0 < τ 1 := lt_trans zero_lt_one (one_lt_tau hτ le_rfl)
  refine ⟨hτ, fun k hk ↦ (hpow4 τ hτ hT4' k hk).1, fun k hk ↦ h3log τ hτ hT3' k hk,
    hext τ hτ hText', ?_, (Real.lt_log_iff_exp_lt hτ1_pos).mpr hT40',
    (Real.lt_log_iff_exp_lt hτ1_pos).mpr hT4C', ?_⟩
  · have h1 := (Real.lt_log_iff_exp_lt hτ1_pos).mpr hT16'
    have h2 := (Real.lt_log_iff_exp_lt (lt_trans (Real.exp_pos _) h1)).mpr h1
    rw [collarRadius_apply, zero_add]
    exact one_div_lt_one_div_of_lt (by norm_num) h2
  · intro k hk
    have hτk_pos : 0 < τ k := lt_trans zero_lt_one (one_lt_tau hτ hk)
    have hτk1_pos : 0 < τ (k + 1) := lt_trans zero_lt_one (one_lt_tau hτ (by omega))
    have hτk_gt_Tα : (2 : ℝ) ^ (7 / α) < τ k := lt_of_lt_of_le hTα' (tau_mono hτ le_rfl hk)
    have hpow_7 : 2 ≤ τ k ^ (α / 7) := by
      have h := Real.rpow_le_rpow (by positivity) hτk_gt_Tα.le (show 0 ≤ α / 7 by linarith [hα.1])
      rw [← Real.rpow_mul (by positivity), show (7 / α) * (α / 7) = 1 by field_simp [hα.1.ne'],
        Real.rpow_one] at h
      exact h
    have hpow_67 : 2 ≤ τ k ^ (6 * α / 7) := by
      have hτk_ge1 : 1 ≤ τ k := (one_lt_tau hτ hk).le
      exact hpow_7.trans (Real.rpow_le_rpow_of_exponent_le hτk_ge1 (by linarith [hα.1]))
    have hsplit : τ k ^ α = τ k ^ (6 * α / 7) * τ k ^ (α / 7) := by
      rw [← Real.rpow_add hτk_pos]; congr 1; ring
    have hlog2 : Real.log 2 < 2 := by linarith only [Real.log_two_lt_d9]
    have hexp_diff : Real.log 2 + τ k ^ (α / 7) < τ k ^ α := by
      rw [hsplit]; nlinarith only [hpow_7, hpow_67, hlog2]
    have hc1 : τ (k + 1) ≤ Real.exp (τ k ^ (α / 7)) := by
      have h11 := ((isAdmissibleScaleSeq_iff α τ).1 hτ).2.2.1 k hk
      have hle : τ (k + 1) ≤ τ (k + 1) ^ 11 :=
        le_self_pow₀ (one_lt_tau hτ (by omega)).le (by decide)
      exact hle.trans h11
    have h2tau : 2 * τ (k + 1) < Real.exp (τ k ^ α) := by
      calc 2 * τ (k + 1) ≤ 2 * Real.exp (τ k ^ (α / 7)) := by linarith
        _ = Real.exp (Real.log 2 + τ k ^ (α / 7)) := by
            rw [Real.exp_add, Real.exp_log (by norm_num)]
        _ < Real.exp (τ k ^ α) := Real.exp_lt_exp.mpr hexp_diff
    rw [Real.exp_neg, lt_div_iff₀ hτk1_pos, mul_assoc, mul_comm (Real.exp (τ k ^ α))⁻¹, ← mul_assoc,
      ← div_eq_mul_inv, div_lt_one (Real.exp_pos _)]
    exact h2tau

/-- Under `ScaleEnv`, `100 < τ k` for all `k ≥ 1`. -/
theorem ScaleEnv.tau_gt_100 {U : Set ℂ} {α : ℝ} {τ : ℕ → ℝ}
    (hs : ScaleEnv U α τ) {k : ℕ} (hk : 1 ≤ k) : 100 < τ k := by
  have hτ1_pos : 0 < τ 1 := lt_trans zero_lt_one (one_lt_tau hs.admissible le_rfl)
  have h1 : Real.exp 40 < τ 1 := (Real.lt_log_iff_exp_lt hτ1_pos).mp hs.log_gt_40
  have h2 : (100 : ℝ) < Real.exp 40 := by
    have hsum := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 40) 3
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, pow_zero,
      pow_one, Nat.factorial, Nat.cast_one, div_one] at hsum
    norm_num at hsum; linarith
  exact (h2.trans h1).trans_le (tau_mono hs.admissible le_rfl hk)

/-- Under `ScaleEnv`, `40 < Real.log (τ k)` for all `k ≥ 1`. -/
theorem ScaleEnv.log_gt_40_k {U : Set ℂ} {α : ℝ} {τ : ℕ → ℝ}
    (hs : ScaleEnv U α τ) {k : ℕ} (hk : 1 ≤ k) : 40 < Real.log (τ k) :=
  hs.log_gt_40.trans_le (Real.log_le_log (lt_trans zero_lt_one (one_lt_tau hs.admissible le_rfl))
    (tau_mono hs.admissible le_rfl hk))

/-- Under `ScaleEnv`, `Real.log (τ k) ^ p / τ k < 1 / 48` for `p ≤ 3` and `k ≥ 1`. -/
theorem ScaleEnv.log_pow_div_tau_lt {U : Set ℂ} {α : ℝ} {τ : ℕ → ℝ}
    (hs : ScaleEnv U α τ) {p k : ℕ} (hp3 : p ≤ 3) (hk : 1 ≤ k) :
    Real.log (τ k) ^ p / τ k < 1 / 48 := by
  have hlog1 : 1 ≤ Real.log (τ k) := by linarith only [hs.log_gt_40_k hk]
  have hτk_pos : 0 < τ k := by linarith only [hs.tau_gt_100 hk]
  have hpow : Real.log (τ k) ^ p ≤ Real.log (τ k) ^ 3 := pow_le_pow_right₀ hlog1 hp3
  have h3k : (3 : ℝ) ≤ (3 : ℝ) ^ k :=
    (by norm_num : (3 : ℝ) = 3 ^ 1).trans_le (pow_le_pow_right₀ (by norm_num) hk)
  have h3log := (hs.three_log k hk).2
  have hρ : collarRadius τ k < 1 / 16 :=
    (collarRadius_anti hs.admissible (Nat.zero_le k)).trans_lt hs.rho_small
  have h1 : 3 * (Real.log (τ k) ^ p / τ k) ≤ (3 : ℝ) ^ k / τ k * Real.log (τ k) ^ 3 := by
    rw [div_mul_eq_mul_div, mul_div_assoc']
    exact div_le_div_of_nonneg_right
      (mul_le_mul h3k hpow (by positivity) (by positivity)) hτk_pos.le
  linarith only [h1, h3log, hρ]

/-- Under `ScaleEnv`, `∑ ℓ ∈ Finset.Icc ν k, 1 / τ (ℓ + 1) < Real.log (τ ν) ^ p / (2 * τ ν)`. -/
theorem ScaleEnv.sum_inv_tau_lt_half_log {U : Set ℂ} {α : ℝ} {τ : ℕ → ℝ}
    (hs : ScaleEnv U α τ) {p ν k : ℕ} (hν : 1 ≤ ν) :
    ∑ ℓ ∈ Finset.Icc ν k, 1 / τ (ℓ + 1) < Real.log (τ ν) ^ p / (2 * τ ν) := by
  have hτν_gt := hs.tau_gt_100 hν
  have hlog_gt := hs.log_gt_40_k hν
  have hsum := sum_Icc_inv_tau_le hs.admissible hs.pow4 (by linarith [hs.tau_gt_100 le_rfl])
    (b := k) hν
  have h4 := hs.pow4 ν hν
  have hlog_p : 1 ≤ Real.log (τ ν) ^ p := one_le_pow₀ (by linarith only [hlog_gt])
  have hsq : 10000 < τ ν ^ 2 := by nlinarith only [hτν_gt]
  have h4_eq : τ ν ^ 4 = τ ν ^ 2 * τ ν ^ 2 := by ring
  have hstep : 2 / τ (ν + 1) < 1 / (2 * τ ν) := by
    rw [div_lt_div_iff₀ (by linarith [hs.tau_gt_100 (by omega : 1 ≤ ν + 1)]) (by linarith)]
    nlinarith only [h4, hsq, h4_eq, hτν_gt]
  have hstep2 : 1 / (2 * τ ν) ≤ Real.log (τ ν) ^ p / (2 * τ ν) :=
    div_le_div_of_nonneg_right hlog_p (by linarith)
  exact hsum.trans_lt (hstep.trans_le hstep2)

/-- Under `ScaleEnv`, `3 ^ k / τ k < collarRadius τ k / 1600` for `k ≥ 1`. -/
theorem ScaleEnv.three_pow_div_tau_lt {U : Set ℂ} {α : ℝ} {τ : ℕ → ℝ}
    (hs : ScaleEnv U α τ) {k : ℕ} (hk : 1 ≤ k) :
    (3 : ℝ) ^ k / τ k < collarRadius τ k / 1600 := by
  have hlog := hs.log_gt_40_k hk
  have hsq : 1600 < Real.log (τ k) ^ 2 := by nlinarith only [hlog]
  have h3 := (hs.three_log k hk).1
  have hpos : 0 < (3 : ℝ) ^ k / τ k := by
    have := hs.tau_gt_100 hk; positivity
  nlinarith only [hsq, h3, hpos]

/-- Under `ScaleEnv`, the finite distortion product `∏ ℓ ∈ Finset.Icc 1 n, (1 - 2 log^p(τ_ℓ)/τ_ℓ)`
is at least `3 / 4`. -/
theorem ScaleEnv.prod_one_sub_ge {U : Set ℂ} {α : ℝ} {τ : ℕ → ℝ}
    (hs : ScaleEnv U α τ) {p : ℕ} (hp3 : p ≤ 3) (n : ℕ) :
    (3 / 4 : ℝ) ≤ ∏ ℓ ∈ Finset.Icc 1 n, (1 - 2 * Real.log (τ ℓ) ^ p / τ ℓ) := by
  have ha : ∀ ℓ ∈ Finset.Icc 1 n,
      0 ≤ 2 * Real.log (τ ℓ) ^ p / τ ℓ ∧ 2 * Real.log (τ ℓ) ^ p / τ ℓ ≤ 1 := by
    intro ℓ hℓ
    have hℓ1 : 1 ≤ ℓ := (Finset.mem_Icc.mp hℓ).1
    have hτℓ := hs.tau_gt_100 hℓ1
    have hlog := hs.log_gt_40_k hℓ1
    have hlt := hs.log_pow_div_tau_lt hp3 hℓ1
    exact ⟨by positivity, by linarith only [hlt, mul_div_assoc (2 : ℝ) (Real.log (τ ℓ) ^ p) (τ ℓ)]⟩
  have hprod := one_sub_sum_le_prod_one_sub (Finset.Icc 1 n)
    (fun ℓ ↦ 2 * Real.log (τ ℓ) ^ p / τ ℓ) ha
  have hterm : ∀ ℓ ∈ Finset.Icc 1 n,
      2 * Real.log (τ ℓ) ^ p / τ ℓ ≤ (1 / 8 : ℝ) * (1 / 3 : ℝ) ^ ℓ := by
    intro ℓ hℓ
    have hℓ1 : 1 ≤ ℓ := (Finset.mem_Icc.mp hℓ).1
    have hτℓ : 0 < τ ℓ := by linarith only [hs.tau_gt_100 hℓ1]
    have hlog1 : 1 ≤ Real.log (τ ℓ) := by linarith only [hs.log_gt_40_k hℓ1]
    have hpow : Real.log (τ ℓ) ^ p ≤ Real.log (τ ℓ) ^ 3 := pow_le_pow_right₀ hlog1 hp3
    have h3 := (hs.three_log ℓ hℓ1).2
    have hρ : collarRadius τ ℓ < 1 / 16 :=
      (collarRadius_anti hs.admissible (Nat.zero_le ℓ)).trans_lt hs.rho_small
    have h3p : (0 : ℝ) < (3 : ℝ) ^ ℓ := by positivity
    have hbound : Real.log (τ ℓ) ^ 3 / τ ℓ < (1 / 16 : ℝ) / (3 : ℝ) ^ ℓ := by
      rw [lt_div_iff₀ h3p]
      have hrew : Real.log (τ ℓ) ^ 3 / τ ℓ * (3 : ℝ) ^ ℓ =
          (3 : ℝ) ^ ℓ / τ ℓ * Real.log (τ ℓ) ^ 3 := by ring
      rw [hrew]; exact h3.trans hρ
    have hle1 : 2 * Real.log (τ ℓ) ^ p / τ ℓ ≤ 2 * (Real.log (τ ℓ) ^ 3 / τ ℓ) := by
      rw [mul_div_assoc]
      exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hpow hτℓ.le) (by norm_num)
    have heq : (1 / 8 : ℝ) * (1 / 3 : ℝ) ^ ℓ = 2 * ((1 / 16 : ℝ) / (3 : ℝ) ^ ℓ) := by
      rw [one_div_pow]; ring
    linarith only [hle1, hbound, heq]
  have hsum_le : ∑ ℓ ∈ Finset.Icc 1 n, 2 * Real.log (τ ℓ) ^ p / τ ℓ ≤ 1 / 16 := by
    calc ∑ ℓ ∈ Finset.Icc 1 n, 2 * Real.log (τ ℓ) ^ p / τ ℓ
        ≤ ∑ ℓ ∈ Finset.Icc 1 n, (1 / 8 : ℝ) * (1 / 3 : ℝ) ^ ℓ := Finset.sum_le_sum hterm
      _ = (1 / 8 : ℝ) * ∑ ℓ ∈ Finset.Icc 1 n, (1 / 3 : ℝ) ^ ℓ := by rw [Finset.mul_sum]
      _ ≤ (1 / 8 : ℝ) * (1 / 2 : ℝ) :=
          mul_le_mul_of_nonneg_left (sum_Icc_three_pow_inv_le n) (by norm_num)
      _ = 1 / 16 := by norm_num
  linarith only [hprod, hsum_le]

/-- Nesting of closed collar domains `closure U_k ⊆ closure U_j` for `j ≤ k`. -/
theorem ScaleEnv.closure_collarDomain_mono {U : Set ℂ} (hU : IsNormalizedAnalyticDomain U)
    {α : ℝ} {τ : ℕ → ℝ} (hs : ScaleEnv U α τ) {j k : ℕ} (hjk : j ≤ k) :
    closure (collarDomain U τ k) ⊆ closure (collarDomain U τ j) := by
  rw [closure_collarDomain hU hs.admissible hs.rho_ext k,
    closure_collarDomain hU hs.admissible hs.rho_ext j]
  exact Set.image_mono (Metric.closedBall_subset_closedBall
    (by linarith only [collarRadius_anti hs.admissible hjk]))

/-- Bound `‖riemannMapInv U z‖ ≤ 1 + collarRadius τ k` on `closure U_k`. -/
theorem ScaleEnv.norm_riemannMapInv_le {U : Set ℂ} (hU : IsNormalizedAnalyticDomain U)
    {α : ℝ} {τ : ℕ → ℝ} (hs : ScaleEnv U α τ) (k : ℕ) {z : ℂ}
    (hz : z ∈ closure (collarDomain U τ k)) :
    ‖riemannMapInv U z‖ ≤ 1 + collarRadius τ k := by
  rw [closure_collarDomain hU hs.admissible hs.rho_ext k] at hz
  obtain ⟨ξ, hξ, rfl⟩ := hz
  have hξ_ball : ξ ∈ Metric.ball (0 : ℂ) (1 + 2 * riemannExtRadius U) :=
    Metric.closedBall_subset_ball (by
      linarith only [collarRadius_anti hs.admissible (Nat.zero_le k), hs.rho_ext,
        riemannExtRadius_pos hU]) hξ
  rw [riemannMapInv_leftInv hU hξ_ball]
  exact mem_closedBall_zero_iff.mp hξ

/-- Uniform norm bound `‖z‖ ≤ 2 * domainLipConst U` on `closure U_k`. -/
theorem ScaleEnv.norm_le_of_mem_closure_collarDomain {U : Set ℂ}
    (hU : IsNormalizedAnalyticDomain U) {α : ℝ} {τ : ℕ → ℝ} (hs : ScaleEnv U α τ) (k : ℕ)
    {z : ℂ} (hz : z ∈ closure (collarDomain U τ k)) :
    ‖z‖ ≤ 2 * domainLipConst U := by
  rw [closure_collarDomain hU hs.admissible hs.rho_ext k] at hz
  obtain ⟨ξ, hξ, rfl⟩ := hz
  have hξ_ext : ξ ∈ Metric.closedBall (0 : ℂ) (1 + riemannExtRadius U) :=
    Metric.closedBall_subset_closedBall
      (by linarith only [collarRadius_anti hs.admissible (Nat.zero_le k), hs.rho_ext]) hξ
  have h0_ext : (0 : ℂ) ∈ Metric.closedBall (0 : ℂ) (1 + riemannExtRadius U) :=
    Metric.mem_closedBall_self (by linarith only [riemannExtRadius_pos hU])
  have hlip := norm_riemannMapExt_sub_le hU hξ_ext h0_ext
  rw [riemannMapExt_zero hU, sub_zero, sub_zero] at hlip
  have hξ_le : ‖ξ‖ ≤ 2 := (mem_closedBall_zero_iff.mp hξ).trans
    (by linarith only [collarRadius_lt_one hs.admissible k])
  have hC_nn : 0 ≤ domainLipConst U := by linarith only [two_le_domainLipConst hU]
  exact hlip.trans (by nlinarith only [hξ_le, hC_nn])

/-- Under `ScaleEnv`, `4 * domainLipConst U < τ k` for all `k ≥ 1`. -/
theorem ScaleEnv.four_domainLipConst_lt_tau {U : Set ℂ} {α : ℝ} {τ : ℕ → ℝ}
    (hs : ScaleEnv U α τ) {k : ℕ} (hk : 1 ≤ k) :
    4 * domainLipConst U < τ k := by
  have hτ1_pos : 0 < τ 1 := lt_trans zero_lt_one (one_lt_tau hs.admissible le_rfl)
  have h1 : Real.exp (4 * domainLipConst U) < τ 1 :=
    (Real.lt_log_iff_exp_lt hτ1_pos).mp hs.log_gt_4C
  have h2 : 4 * domainLipConst U < Real.exp (4 * domainLipConst U) :=
    lt_of_lt_of_le (lt_add_one _) (Real.add_one_le_exp _)
  exact (h2.trans h1).trans_le (tau_mono hs.admissible le_rfl hk)

/-! ### Part 2: Cauchy derivative, iterate approximation, and Proposition 4.6 core -/

/-- Strict Cauchy derivative difference bound on a ball of radius `3 / 2`. -/
theorem deriv_sub_norm_lt_of_sa {f g : ℂ → ℂ} {R M : ℝ} {w : ℂ}
    (hf : Differentiable ℂ f) (hg : Differentiable ℂ g)
    (hM : 0 < M) (hsub : Metric.closedBall w (3 / 2) ⊆ Metric.closedBall (0 : ℂ) R)
    (hsa : ∀ z ∈ Metric.closedBall (0 : ℂ) R, ‖f z - g z‖ < M) :
    ‖deriv f w - deriv g w‖ < M := by
  have hdiff : DifferentiableOn ℂ (fun ζ ↦ f ζ - g ζ) (Metric.closedBall w (3 / 2)) :=
    (hf.sub hg).differentiableOn
  have hc := norm_deriv_le_div_of_norm_le_sphere (by norm_num : (0 : ℝ) < 3 / 2) hdiff
    (fun ζ hζ ↦ (hsa ζ (hsub (Metric.sphere_subset_closedBall hζ))).le)
  have hd : deriv (fun ζ ↦ f ζ - g ζ) w = deriv f w - deriv g w :=
    ((hf w).hasDerivAt.sub (hg w).hasDerivAt).deriv
  rw [hd] at hc
  exact hc.trans_lt (by rw [div_lt_iff₀ (by norm_num)]; linarith)

/-- On `closure U_{r + 1}`, `(f (k - 1))^[r] z` stays within `2 * 3 ^ r / τ r` of
`riemannMapInv U z + τ r` for every `1 ≤ r ≤ k - 1`. -/
theorem iterate_approx_riemannMapInv {U : Set ℂ} (hU : IsNormalizedAnalyticDomain U)
    {α : ℝ} {τ : ℕ → ℝ} (hs : ScaleEnv U α τ) {k : ℕ} (hk : 2 ≤ k) {f : ℕ → ℂ → ℂ}
    (hsc1 : ∀ z ∈ closure (collarDomain U τ 1),
      ‖f 1 z - (riemannMapInv U z + (τ 1 : ℂ))‖ < 1 / τ 2 ^ 2)
    (hsc2 : ∀ m, 2 ≤ m → m ≤ k - 1 → ∀ j, 1 ≤ j → j ≤ m - 1 → ∀ ν, 1 ≤ ν → ν ≤ j + 1 →
      ∀ z ∈ closure (collarDomain U τ (ν + 1)),
        ‖(f m)^[ν] z - (f j)^[ν] z‖ < (3 : ℝ) ^ ν * ∑ r ∈ Finset.Icc (j + 1) m, 1 / τ (r + 1))
    (hsc3 : ∀ m, 1 ≤ m → m ≤ k - 1 → ∀ z ∈ closure (collarDomain U τ (m + 1)),
      ‖(f m)^[m + 1] z - (riemannMapInv U z + (τ (m + 1) : ℂ))‖ < (3 : ℝ) ^ (m + 1) / τ (m + 1))
    {r : ℕ} (hr1 : 1 ≤ r) (hrk : r ≤ k - 1) {z : ℂ}
    (hz : z ∈ closure (collarDomain U τ (r + 1))) :
    ‖(f (k - 1))^[r] z - (riemannMapInv U z + (τ r : ℂ))‖ < 2 * (3 : ℝ) ^ r / τ r := by
  have hτ1_gt2 : 2 < τ 1 := by linarith only [hs.tau_gt_100 le_rfl]
  by_cases hr_eq : r = 1
  · subst hr_eq
    have hz1 : z ∈ closure (collarDomain U τ 1) :=
      hs.closure_collarDomain_mono hU (by omega : 1 ≤ 1 + 1) hz
    have h1 := hsc1 z hz1
    have hτ1_pos : 0 < τ 1 := by linarith only [hs.tau_gt_100 le_rfl]
    have hτ2_gt100 := hs.tau_gt_100 (by omega : 1 ≤ 2)
    have hτ12 := tau_mono hs.admissible le_rfl (by omega : 1 ≤ 2)
    by_cases hk2 : k = 2
    · subst hk2
      simp only [Nat.reduceSub, Function.iterate_one, pow_one]
      have hlt : 1 / τ 2 ^ 2 < 2 * 3 / τ 1 := by
        rw [div_lt_div_iff₀ (by positivity) hτ1_pos]; nlinarith only [hτ12, hτ2_gt100]
      exact h1.trans hlt
    · have hk3 : 2 ≤ k - 1 := by omega
      have h2 := hsc2 (k - 1) hk3 le_rfl 1 le_rfl (by omega) 1 le_rfl (by omega) z hz
      have hsum := sum_Icc_inv_tau_lt hs.admissible hs.pow4 hτ1_gt2 (a := 2) (b := k - 1)
        (by omega) (by omega)
      have hτ3_gt := hs.tau_gt_100 (by omega : 1 ≤ 3)
      have hτ23 := hs.pow4 2 (by omega)
      have hsq2 : 10000 < τ 2 ^ 2 := by nlinarith only [hτ2_gt100]
      have h4_eq : τ 2 ^ 4 = τ 2 ^ 2 * τ 2 ^ 2 := by ring
      have htri := norm_add_le ((f (k - 1)) z - f 1 z) (f 1 z - (riemannMapInv U z + (τ 1 : ℂ)))
      rw [sub_add_sub_cancel] at htri
      simp only [Function.iterate_one, pow_one] at h2 ⊢
      have hlt1 : 3 * (2 / τ 3) + 1 / τ 2 ^ 2 < 2 * 3 / τ 1 := by
        have ha : 3 * (2 / τ 3) < 3 / τ 1 := by
          rw [show (3 : ℝ) * (2 / τ 3) = 6 / τ 3 by ring,
            div_lt_div_iff₀ (by linarith) hτ1_pos]
          nlinarith only [hτ12, hτ2_gt100, hτ23, hsq2, h4_eq]
        have hb : 1 / τ 2 ^ 2 < 3 / τ 1 := by
          rw [div_lt_div_iff₀ (by positivity) hτ1_pos]
          nlinarith only [hτ12, hτ2_gt100]
        linarith only [ha, hb, show (2 : ℝ) * 3 / τ 1 = 3 / τ 1 + 3 / τ 1 by ring]
      have hmul : (3 : ℝ) * ∑ r ∈ Finset.Icc 2 (k - 1), 1 / τ (r + 1) < 3 * (2 / τ 3) :=
        mul_lt_mul_of_pos_left hsum (by norm_num)
      linarith only [htri, h1, h2, hmul, hlt1]
  · have hr2 : 2 ≤ r := by omega
    have hrm1 : 1 ≤ r - 1 := by omega
    have hrm_eq : (r - 1) + 1 = r := by omega
    have hz_r : z ∈ closure (collarDomain U τ r) :=
      hs.closure_collarDomain_mono hU (by omega : r ≤ r + 1) hz
    have h3 := hsc3 (r - 1) hrm1 (by omega) z (hrm_eq.symm ▸ hz_r)
    rw [hrm_eq] at h3
    have h2 := hsc2 (k - 1) (by omega) le_rfl (r - 1) hrm1 (by omega) r hr1 (by omega) z hz
    have hsum := sum_Icc_inv_tau_lt hs.admissible hs.pow4 hτ1_gt2 (a := r) (b := k - 1)
      hr1 (by omega)
    rw [show (r - 1) + 1 = r by omega] at h2
    have hτr_gt := hs.tau_gt_100 hr1
    have hτr4 := hs.pow4 r hr1
    have hsq_r : 10000 < τ r ^ 2 := by nlinarith only [hτr_gt]
    have h4_eq : τ r ^ 4 = τ r ^ 2 * τ r ^ 2 := by ring
    have h2_lt : 2 / τ (r + 1) < 1 / τ r := by
      rw [div_lt_div_iff₀ (by linarith [hs.tau_gt_100 (by omega : 1 ≤ r + 1)]) (by linarith)]
      nlinarith only [hτr4, hsq_r, h4_eq, hτr_gt]
    have h3r_pos : (0 : ℝ) < (3 : ℝ) ^ r := by positivity
    have h2' : ‖(f (k - 1))^[r] z - (f (r - 1))^[r] z‖ < (3 : ℝ) ^ r / τ r := by
      calc ‖(f (k - 1))^[r] z - (f (r - 1))^[r] z‖
          < (3 : ℝ) ^ r * ∑ m ∈ Finset.Icc r (k - 1), 1 / τ (m + 1) := h2
        _ < (3 : ℝ) ^ r * (2 / τ (r + 1)) := mul_lt_mul_of_pos_left hsum h3r_pos
        _ < (3 : ℝ) ^ r * (1 / τ r) := mul_lt_mul_of_pos_left h2_lt h3r_pos
        _ = (3 : ℝ) ^ r / τ r := by ring
    have htri := norm_add_le ((f (k - 1))^[r] z - (f (r - 1))^[r] z)
      ((f (r - 1))^[r] z - (riemannMapInv U z + (τ r : ℂ)))
    rw [sub_add_sub_cancel] at htri
    linarith only [htri, h2', h3, show 2 * (3 : ℝ) ^ r / τ r = (3 : ℝ) ^ r / τ r +
      (3 : ℝ) ^ r / τ r by ring]

private lemma prop_4_6_base_dist {U : Set ℂ} (hU : IsNormalizedAnalyticDomain U)
    {α : ℝ} {τ : ℕ → ℝ} (hs : ScaleEnv U α τ) {k : ℕ} (hk : 2 ≤ k) {f : ℕ → ℂ → ℂ}
    (hdiff : ∀ m, 1 ≤ m → m ≤ k → Differentiable ℂ (f m))
    (hsa : ∀ m, 2 ≤ m → m ≤ k → ∀ z ∈ Metric.closedBall (0 : ℂ) (2 * τ (m - 1) + 1),
      ‖f m z - f (m - 1) z‖ < 1 / τ (m + 1))
    (hsc1 : ∀ z ∈ closure (collarDomain U τ 1),
      ‖f 1 z - (riemannMapInv U z + (τ 1 : ℂ))‖ < 1 / τ 2 ^ 2)
    {m : ℕ} (hm2 : 2 ≤ m) {w z : ℂ}
    (hw : w ∈ frontier (collarDomain U τ m)) (hz : z ∈ closure (collarDomain U τ (m + 1))) :
    ((domainLipConst U)⁻¹ - 2 / τ 2) * (domainLipConst U)⁻¹ *
        (collarRadius τ m - collarRadius τ (m + 1)) ≤
      ‖f (k - 1) z - f (k - 1) w‖ := by
  have hτ1_gt100 := hs.tau_gt_100 le_rfl
  have hτ2_gt100 := hs.tau_gt_100 (by omega : 1 ≤ 2)
  have hfk1_close : ∀ x ∈ closure (collarDomain U τ 1),
      ‖f (k - 1) x - (riemannMapInv U x + (τ 1 : ℂ))‖ < 3 / τ 2 ^ 2 := by
    intro x hx
    have hx_norm : ‖x‖ ≤ 2 * domainLipConst U := hs.norm_le_of_mem_closure_collarDomain hU 1 hx
    have hx_ball : ∀ j, 2 ≤ j → x ∈ Metric.closedBall (0 : ℂ) (2 * τ (j - 1) + 1) := by
      intro j hj
      rw [mem_closedBall_zero_iff]
      have h4C := hs.four_domainLipConst_lt_tau (by omega : 1 ≤ j - 1)
      linarith only [hx_norm, h4C, two_le_domainLipConst hU]
    have htele : ∀ n, 1 ≤ n → n ≤ k - 1 →
        ‖f n x - f 1 x‖ ≤ ∑ j ∈ Finset.Icc 2 n, 1 / τ (j + 1) := by
      intro n hn1 hnk
      induction n with
      | zero => omega
      | succ n ih =>
        by_cases hn0 : n = 0
        · subst hn0; simp
        · have hn1' : 1 ≤ n := by omega
          have hIcc : Finset.Icc 2 (n + 1) = insert (n + 1) (Finset.Icc 2 n) := by
            ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          rw [hIcc, Finset.sum_insert (by simp)]
          have hstep := (hsa (n + 1) (by omega) (by omega) x (hx_ball (n + 1) (by omega))).le
          have htri := norm_add_le (f (n + 1) x - f n x) (f n x - f 1 x)
          rw [sub_add_sub_cancel] at htri
          exact htri.trans (add_le_add hstep (ih hn1' (by omega)))
    have hdiff_f1 : ‖f (k - 1) x - f 1 x‖ ≤ 2 / τ 2 ^ 2 := by
      by_cases hk2 : k = 2
      · subst hk2; rw [show 2 - 1 = 1 by rfl, sub_self, norm_zero]; positivity
      · have ht := htele (k - 1) (by omega) le_rfl
        have hsum := sum_Icc_inv_tau_le hs.admissible hs.pow4 (by linarith) (a := 2) (b := k - 1)
          (by omega)
        have hτ24 := hs.pow4 2 (by omega)
        have hsq2 : 10000 < τ 2 ^ 2 := by nlinarith only [hτ2_gt100]
        have h4_eq : τ 2 ^ 4 = τ 2 ^ 2 * τ 2 ^ 2 := by ring
        have h23 : 2 / τ 3 ≤ 2 / τ 2 ^ 2 := by
          rw [div_le_div_iff₀ (by linarith [hs.tau_gt_100 (by omega : 1 ≤ 3)]) (by positivity)]
          nlinarith only [hτ24, hsq2, h4_eq]
        exact ht.trans (hsum.trans h23)
    have htri := norm_add_le (f (k - 1) x - f 1 x) (f 1 x - (riemannMapInv U x + (τ 1 : ℂ)))
    rw [sub_add_sub_cancel] at htri
    linarith only [htri, hdiff_f1, hsc1 x hx,
      show 3 / τ 2 ^ 2 = 2 / τ 2 ^ 2 + 1 / τ 2 ^ 2 by ring]
  let G : ℂ → ℂ := fun ξ ↦ f (k - 1) (riemannMapExt U ξ) - (ξ + (τ 1 : ℂ))
  have hG_diff : DifferentiableOn ℂ G (Metric.ball (0 : ℂ) (1 + 2 * riemannExtRadius U)) :=
    ((hdiff (k - 1) (by omega) (by omega)).comp_differentiableOn
      (differentiableOn_riemannMapExt hU)).sub
      (differentiableOn_id.add (differentiableOn_const _))
  have hG_bound : ∀ ξ ∈ Metric.closedBall (0 : ℂ) (1 + collarRadius τ 1),
      ‖G ξ‖ ≤ 3 / τ 2 ^ 2 := fun ξ hξ ↦ by
    have hξ_ball : ξ ∈ Metric.ball (0 : ℂ) (1 + 2 * riemannExtRadius U) :=
      Metric.closedBall_subset_ball (by
        linarith only [collarRadius_anti hs.admissible (Nat.zero_le 1), hs.rho_ext,
          riemannExtRadius_pos hU]) hξ
    have hmem : riemannMapExt U ξ ∈ closure (collarDomain U τ 1) := by
      rw [closure_collarDomain hU hs.admissible hs.rho_ext 1]; exact ⟨ξ, hξ, rfl⟩
    have h := hfk1_close _ hmem
    rw [riemannMapInv_leftInv hU hξ_ball] at h
    exact h.le
  have hG_deriv : ∀ ξ ∈ Metric.closedBall (0 : ℂ) (1 + collarRadius τ 2),
      ‖deriv G ξ‖ ≤ 1 / 2 := fun ξ hξ ↦ by
    have hρ1_pos := collarRadius_pos hs.admissible 1
    have hsub1 : Metric.closedBall ξ (collarRadius τ 1 / 2) ⊆
        Metric.closedBall (0 : ℂ) (1 + collarRadius τ 1) := fun ζ hζ ↦ by
      rw [mem_closedBall_zero_iff] at hξ ⊢; rw [mem_closedBall, dist_eq_norm] at hζ
      have htri := norm_add_le (ζ - ξ) ξ; rw [sub_add_cancel] at htri
      linarith only [htri, hζ, hξ, collarRadius_succ_le_half hs.admissible 1]
    have hsub_ext : Metric.closedBall ξ (collarRadius τ 1 / 2) ⊆
        Metric.ball (0 : ℂ) (1 + 2 * riemannExtRadius U) :=
      hsub1.trans (Metric.closedBall_subset_ball (by
        linarith only [collarRadius_anti hs.admissible (Nat.zero_le 1), hs.rho_ext,
          riemannExtRadius_pos hU]))
    have hc := norm_deriv_le_div_of_norm_le_sphere (half_pos hρ1_pos) (hG_diff.mono hsub_ext)
      (fun ζ hζ ↦ hG_bound ζ (hsub1 (Metric.sphere_subset_closedBall hζ)))
    have hll2_le : Real.log (Real.log (τ 2)) ≤ τ 2 :=
      ((Real.log_le_sub_one_of_pos (Real.log_pos (one_lt_tau hs.admissible (by omega)))).trans
        (sub_le_self _ zero_le_one)).trans
        ((Real.log_le_sub_one_of_pos (by linarith)).trans (sub_le_self _ zero_le_one))
    have hdiv_le : (3 / τ 2 ^ 2) / (collarRadius τ 1 / 2) ≤ 1 / 2 := by
      rw [collarRadius_apply, show (1 + 1 : ℕ) = 2 by rfl]
      have hll2_pos : 0 < Real.log (Real.log (τ 2)) :=
        lt_trans zero_lt_one (one_lt_log_log_tau hs.admissible (by omega))
      rw [show (3 / τ 2 ^ 2) / (1 / Real.log (Real.log (τ 2)) / 2) =
        6 * Real.log (Real.log (τ 2)) / τ 2 ^ 2 by field_simp; ring]
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith only [hll2_le, hτ2_gt100]
    exact hc.trans hdiv_le
  rw [closure_collarDomain hU hs.admissible hs.rho_ext (m + 1)] at hz
  rw [frontier_collarDomain hU hs.admissible hs.rho_ext m] at hw
  obtain ⟨ξz, hξz, rfl⟩ := hz
  obtain ⟨ξw, hξw, rfl⟩ := hw
  have hξz2 : ξz ∈ Metric.closedBall (0 : ℂ) (1 + collarRadius τ 2) :=
    Metric.closedBall_subset_closedBall
      (by linarith only [collarRadius_anti hs.admissible (by omega : 2 ≤ m + 1)]) hξz
  have hξw2 : ξw ∈ Metric.closedBall (0 : ℂ) (1 + collarRadius τ 2) :=
    Metric.closedBall_subset_closedBall
      (by linarith only [collarRadius_anti hs.admissible hm2]) (Metric.sphere_subset_closedBall hξw)
  have hmvt := Convex.norm_image_sub_le_of_norm_deriv_le (𝕜 := ℂ) (C := 1 / 2)
    (fun ξ hξ ↦ hG_diff.differentiableAt (Metric.isOpen_ball.mem_nhds
      (Metric.closedBall_subset_ball (by
        linarith only [collarRadius_anti hs.admissible (Nat.zero_le 2), hs.rho_ext,
          riemannExtRadius_pos hU]) hξ)))
    hG_deriv (convex_closedBall (0 : ℂ) (1 + collarRadius τ 2)) hξw2 hξz2
  have hG_sub : f (k - 1) (riemannMapExt U ξz) - f (k - 1) (riemannMapExt U ξw) =
      (ξz - ξw) + (G ξz - G ξw) := by dsimp [G]; ring
  have hnorm_ge : (1 / 2 : ℝ) * ‖ξz - ξw‖ ≤
      ‖f (k - 1) (riemannMapExt U ξz) - f (k - 1) (riemannMapExt U ξw)‖ := by
    have htri := norm_sub_norm_le (ξz - ξw) (-(G ξz - G ξw))
    rw [sub_neg_eq_add, ← hG_sub, norm_neg] at htri
    linarith only [htri, hmvt]
  have hξ_dist : collarRadius τ m - collarRadius τ (m + 1) ≤ ‖ξz - ξw‖ := by
    have htri := norm_sub_norm_le ξw ξz
    rw [mem_sphere_zero_iff_norm.mp hξw, norm_sub_rev] at htri
    linarith only [htri, mem_closedBall_zero_iff.mp hξz]
  have hρ_diff_nn : 0 ≤ collarRadius τ m - collarRadius τ (m + 1) :=
    sub_nonneg.mpr (collarRadius_anti hs.admissible (Nat.le_succ m))
  have hC2 := two_le_domainLipConst hU
  have hC_inv_le : (domainLipConst U)⁻¹ ≤ 1 / 2 := by
    rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
  have hC_inv_nn : 0 ≤ (domainLipConst U)⁻¹ := by positivity
  have hcoeff : ((domainLipConst U)⁻¹ - 2 / τ 2) * (domainLipConst U)⁻¹ ≤ 1 / 2 := by
    have h1 : (domainLipConst U)⁻¹ - 2 / τ 2 ≤ 1 / 2 := by
      have : 0 ≤ 2 / τ 2 := by positivity
      linarith only [hC_inv_le, this]
    nlinarith only [h1, hC_inv_le, hC_inv_nn]
  calc ((domainLipConst U)⁻¹ - 2 / τ 2) * (domainLipConst U)⁻¹ *
          (collarRadius τ m - collarRadius τ (m + 1))
      ≤ (1 / 2 : ℝ) * (collarRadius τ m - collarRadius τ (m + 1)) :=
        mul_le_mul_of_nonneg_right hcoeff hρ_diff_nn
    _ ≤ (1 / 2 : ℝ) * ‖ξz - ξw‖ := mul_le_mul_of_nonneg_left hξ_dist (by norm_num)
    _ ≤ ‖f (k - 1) (riemannMapExt U ξz) - f (k - 1) (riemannMapExt U ξw)‖ := hnorm_ge

private lemma prop_4_6_step_dist {U : Set ℂ} (hU : IsNormalizedAnalyticDomain U)
    {α : ℝ} {τ : ℕ → ℝ} (hs : ScaleEnv U α τ) {p k : ℕ} (hk : 2 ≤ k)
    {f : ℕ → ℂ → ℂ} (hdiff : ∀ m, 1 ≤ m → m ≤ k → Differentiable ℂ (f m))
    (hsc1 : ∀ z ∈ closure (collarDomain U τ 1),
      ‖f 1 z - (riemannMapInv U z + (τ 1 : ℂ))‖ < 1 / τ 2 ^ 2)
    (hsc2 : ∀ m, 2 ≤ m → m ≤ k - 1 → ∀ j, 1 ≤ j → j ≤ m - 1 → ∀ ν, 1 ≤ ν → ν ≤ j + 1 →
      ∀ z ∈ closure (collarDomain U τ (ν + 1)),
        ‖(f m)^[ν] z - (f j)^[ν] z‖ < (3 : ℝ) ^ ν * ∑ r ∈ Finset.Icc (j + 1) m, 1 / τ (r + 1))
    (hsc3 : ∀ m, 1 ≤ m → m ≤ k - 1 → ∀ z ∈ closure (collarDomain U τ (m + 1)),
      ‖(f m)^[m + 1] z - (riemannMapInv U z + (τ (m + 1) : ℂ))‖ < (3 : ℝ) ^ (m + 1) / τ (m + 1))
    (hsd2 : ∀ ν, 1 ≤ ν → ν ≤ k - 1 → ∀ z ∈ closure (collarDomain U τ (ν + 1)),
      ∀ w ∈ Metric.ball ((f (k - 1))^[ν] z)
        (collarRadius τ ν / 10 - ∑ ℓ ∈ Finset.Icc ν (k - 1), (3 : ℝ) ^ ℓ / τ (ℓ + 1)),
        ‖deriv (f (k - 1)) w - 1‖ <
          Real.log (τ ν) ^ p / (2 * τ ν) + ∑ ℓ ∈ Finset.Icc ν (k - 1), 1 / τ (ℓ + 1))
    {ν m : ℕ} (hν3 : 3 ≤ ν) (hνm : ν ≤ m) (hmk : m ≤ k) {w z : ℂ}
    (hw : w ∈ frontier (collarDomain U τ m)) (hz : z ∈ closure (collarDomain U τ (m + 1))) :
    (1 - 2 * Real.log (τ (ν - 2)) ^ p / τ (ν - 2)) *
        ‖(f (k - 1))^[ν - 2] z - (f (k - 1))^[ν - 2] w‖ ≤
      ‖(f (k - 1))^[ν - 1] z - (f (k - 1))^[ν - 1] w‖ := by
  set r : ℕ := ν - 2
  have hr1 : 1 ≤ r := by omega
  have hrk : r ≤ k - 1 := by omega
  have hν_eq : ν - 1 = r + 1 := by omega
  rw [hν_eq, Function.iterate_succ_apply', Function.iterate_succ_apply']
  set a : ℂ := (f (k - 1))^[r] z
  set b : ℂ := (f (k - 1))^[r] w
  have hz_r1 : z ∈ closure (collarDomain U τ (r + 1)) :=
    hs.closure_collarDomain_mono hU (by omega : r + 1 ≤ m + 1) hz
  have hw_r1 : w ∈ closure (collarDomain U τ (r + 1)) :=
    hs.closure_collarDomain_mono hU (by omega : r + 1 ≤ m) (frontier_subset_closure hw)
  have ha_app : ‖a - (riemannMapInv U z + (τ r : ℂ))‖ < 2 * (3 : ℝ) ^ r / τ r :=
    iterate_approx_riemannMapInv hU hs hk hsc1 hsc2 hsc3 hr1 hrk hz_r1
  have hb_app : ‖b - (riemannMapInv U w + (τ r : ℂ))‖ < 2 * (3 : ℝ) ^ r / τ r :=
    iterate_approx_riemannMapInv hU hs hk hsc1 hsc2 hsc3 hr1 hrk hw_r1
  have hseg_deriv : ∀ c ∈ segment ℝ b a,
      ‖deriv (fun ζ ↦ f (k - 1) ζ - ζ) c‖ ≤ 2 * Real.log (τ r) ^ p / τ r := by
    intro c hc
    rw [segment_eq_image] at hc
    obtain ⟨t, ⟨ht0, ht1⟩, rfl⟩ := hc
    set a₀ : ℂ := riemannMapInv U z + (τ r : ℂ)
    set b₀ : ℂ := riemannMapInv U w + (τ r : ℂ)
    set c₀ : ℂ := (1 - t) • b₀ + t • a₀
    have ha₀_mem : a₀ - (τ r : ℂ) ∈ Metric.closedBall (0 : ℂ) (1 + collarRadius τ (r + 1)) := by
      rw [show a₀ - (τ r : ℂ) = riemannMapInv U z by dsimp [a₀]; ring, mem_closedBall_zero_iff]
      exact hs.norm_riemannMapInv_le hU (r + 1) hz_r1
    have hb₀_mem : b₀ - (τ r : ℂ) ∈ Metric.closedBall (0 : ℂ) (1 + collarRadius τ (r + 1)) := by
      rw [show b₀ - (τ r : ℂ) = riemannMapInv U w by dsimp [b₀]; ring, mem_closedBall_zero_iff]
      exact hs.norm_riemannMapInv_le hU (r + 1) hw_r1
    have hc₀_sub : c₀ - (τ r : ℂ) ∈ Metric.closedBall (0 : ℂ) (1 + collarRadius τ (r + 1)) := by
      have heq : c₀ - (τ r : ℂ) = (1 - t) • (b₀ - (τ r : ℂ)) + t • (a₀ - (τ r : ℂ)) := by
        dsimp [c₀]; simp only [Complex.ofReal_sub, Complex.ofReal_one]; ring
      rw [heq]
      exact (convex_closedBall (0 : ℂ) (1 + collarRadius τ (r + 1))) hb₀_mem ha₀_mem
        (sub_nonneg.mpr ht1) ht0 (sub_add_cancel 1 t)
    set x : ℂ := riemannMapExt U (c₀ - (τ r : ℂ))
    have hx_mem : x ∈ closure (collarDomain U τ (r + 1)) := by
      rw [closure_collarDomain hU hs.admissible hs.rho_ext (r + 1)]
      exact ⟨c₀ - (τ r : ℂ), hc₀_sub, rfl⟩
    have hx_inv : riemannMapInv U x + (τ r : ℂ) = c₀ := by
      have hball : c₀ - (τ r : ℂ) ∈ Metric.ball (0 : ℂ) (1 + 2 * riemannExtRadius U) :=
        Metric.closedBall_subset_ball (by
          linarith only [collarRadius_anti hs.admissible (Nat.zero_le (r + 1)), hs.rho_ext,
            riemannExtRadius_pos hU]) hc₀_sub
      dsimp [x]; rw [riemannMapInv_leftInv hU hball]; ring
    have hx_app := iterate_approx_riemannMapInv hU hs hk hsc1 hsc2 hsc3 hr1 hrk hx_mem
    rw [hx_inv] at hx_app
    have hc_c0 : ‖(1 - t) • b + t • a - c₀‖ < 2 * (3 : ℝ) ^ r / τ r := by
      have heq : (1 - t) • b + t • a - c₀ = (1 - t) • (b - b₀) + t • (a - a₀) := by
        dsimp [c₀]; simp only [Complex.ofReal_sub, Complex.ofReal_one]; ring
      rw [heq]
      have htri := norm_add_le ((1 - t) • (b - b₀)) (t • (a - a₀))
      rw [norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr ht1),
        Real.norm_of_nonneg ht0] at htri
      have h1 : (1 - t) * ‖b - b₀‖ + t * ‖a - a₀‖ <
          (1 - t) * (2 * (3 : ℝ) ^ r / τ r) + t * (2 * (3 : ℝ) ^ r / τ r) := by
        by_cases ht_eq : t = 0
        · subst ht_eq; simp only [sub_zero, one_mul, zero_mul, add_zero]; exact hb_app
        · have ht_pos : 0 < t := lt_of_le_of_ne ht0 (Ne.symm ht_eq)
          have h1t : (1 - t) * ‖b - b₀‖ ≤ (1 - t) * (2 * (3 : ℝ) ^ r / τ r) :=
            mul_le_mul_of_nonneg_left hb_app.le (sub_nonneg.mpr ht1)
          have h2t : t * ‖a - a₀‖ < t * (2 * (3 : ℝ) ^ r / τ r) :=
            mul_lt_mul_of_pos_left ha_app ht_pos
          linarith only [h1t, h2t]
      linarith only [htri, h1]
    have hc_fx : ‖(1 - t) • b + t • a - (f (k - 1))^[r] x‖ < 4 * (3 : ℝ) ^ r / τ r := by
      have htri := norm_add_le ((1 - t) • b + t • a - c₀) (c₀ - (f (k - 1))^[r] x)
      rw [sub_add_sub_cancel, norm_sub_rev c₀] at htri
      linarith only [htri, hc_c0, hx_app,
        show 4 * (3 : ℝ) ^ r / τ r = 2 * (3 : ℝ) ^ r / τ r + 2 * (3 : ℝ) ^ r / τ r by ring]
    have hsum_3 := sum_Icc_three_pow_div_tau_le hs.admissible hs.pow4
      (by linarith only [hs.tau_gt_100 le_rfl]) (a := r) (b := k - 1) hr1
    have h3_lt := hs.three_pow_div_tau_lt hr1
    have hτr_le : τ r ≤ τ (r + 1) := tau_mono hs.admissible hr1 (Nat.le_succ r)
    have h3_r1 : (3 : ℝ) ^ r / τ (r + 1) ≤ (3 : ℝ) ^ r / τ r :=
      div_le_div_of_nonneg_left (by positivity) (by linarith only [hs.tau_gt_100 hr1]) hτr_le
    have hball_mem : (1 - t) • b + t • a ∈ Metric.ball ((f (k - 1))^[r] x)
        (collarRadius τ r / 10 - ∑ ℓ ∈ Finset.Icc r (k - 1), (3 : ℝ) ^ ℓ / τ (ℓ + 1)) := by
      rw [mem_ball, dist_eq_norm]
      have hρ_pos := collarRadius_pos hs.admissible r
      linarith only [hc_fx, hsum_3, h3_lt, h3_r1, hρ_pos,
        show 2 * (3 : ℝ) ^ r / τ (r + 1) = 2 * ((3 : ℝ) ^ r / τ (r + 1)) by ring,
        show 4 * (3 : ℝ) ^ r / τ r = 4 * ((3 : ℝ) ^ r / τ r) by ring]
    have hdv := hsd2 r hr1 hrk x hx_mem _ hball_mem
    have hsum_inv := hs.sum_inv_tau_lt_half_log (p := p) (k := k - 1) hr1
    have hdeq : deriv (fun ζ ↦ f (k - 1) ζ - ζ) ((1 - t) • b + t • a) =
        deriv (f (k - 1)) ((1 - t) • b + t • a) - 1 :=
      ((hdiff (k - 1) (by omega) (by omega) _).hasDerivAt.sub (hasDerivAt_id _)).deriv
    rw [hdeq]
    have hlog_nn : 0 ≤ Real.log (τ r) ^ p / (2 * τ r) := by
      have := hs.log_gt_40_k hr1; have := hs.tau_gt_100 hr1; positivity
    linarith only [hdv, hsum_inv, hlog_nn,
      show 2 * Real.log (τ r) ^ p / τ r = 4 * (Real.log (τ r) ^ p / (2 * τ r)) by ring]
  have hmvt := Convex.norm_image_sub_le_of_norm_deriv_le (𝕜 := ℂ)
    (C := 2 * Real.log (τ r) ^ p / τ r)
    (fun ζ _ ↦ ((hdiff (k - 1) (by omega) (by omega)).sub differentiable_id) ζ)
    hseg_deriv (convex_segment b a) (left_mem_segment ℝ b a) (right_mem_segment ℝ b a)
  dsimp only [Pi.sub_apply, id_eq] at hmvt
  have hsub_id : f (k - 1) a - f (k - 1) b = (a - b) + ((f (k - 1) a - a) - (f (k - 1) b - b)) := by
    ring
  have htri := norm_sub_norm_le (a - b) (-((f (k - 1) a - a) - (f (k - 1) b - b)))
  rw [sub_neg_eq_add, ← hsub_id, norm_neg] at htri
  linarith only [htri, hmvt]

private lemma prop_4_6_step_part2_km1 {U : Set ℂ} (hU : IsNormalizedAnalyticDomain U)
    {α : ℝ} {τ : ℕ → ℝ} (hs : ScaleEnv U α τ) {p k : ℕ} (hp3 : p ≤ 3) (hk : 2 ≤ k)
    {f : ℕ → ℂ → ℂ} (hdiff : ∀ m, 1 ≤ m → m ≤ k → Differentiable ℂ (f m))
    (hsa : ∀ m, 2 ≤ m → m ≤ k → ∀ z ∈ Metric.closedBall (0 : ℂ) (2 * τ (m - 1) + 1),
      ‖f m z - f (m - 1) z‖ < 1 / τ (m + 1))
    (hsc1 : ∀ z ∈ closure (collarDomain U τ 1),
      ‖f 1 z - (riemannMapInv U z + (τ 1 : ℂ))‖ < 1 / τ 2 ^ 2)
    (hsc2 : ∀ m, 2 ≤ m → m ≤ k - 1 → ∀ j, 1 ≤ j → j ≤ m - 1 → ∀ ν, 1 ≤ ν → ν ≤ j + 1 →
      ∀ z ∈ closure (collarDomain U τ (ν + 1)),
        ‖(f m)^[ν] z - (f j)^[ν] z‖ < (3 : ℝ) ^ ν * ∑ r ∈ Finset.Icc (j + 1) m, 1 / τ (r + 1))
    (hsc3 : ∀ m, 1 ≤ m → m ≤ k - 1 → ∀ z ∈ closure (collarDomain U τ (m + 1)),
      ‖(f m)^[m + 1] z - (riemannMapInv U z + (τ (m + 1) : ℂ))‖ < (3 : ℝ) ^ (m + 1) / τ (m + 1))
    (hsd2 : ∀ ν, 1 ≤ ν → ν ≤ k - 1 → ∀ z ∈ closure (collarDomain U τ (ν + 1)),
      ∀ w ∈ Metric.ball ((f (k - 1))^[ν] z)
        (collarRadius τ ν / 10 - ∑ ℓ ∈ Finset.Icc ν (k - 1), (3 : ℝ) ^ ℓ / τ (ℓ + 1)),
        ‖deriv (f (k - 1)) w - 1‖ <
          Real.log (τ ν) ^ p / (2 * τ ν) + ∑ ℓ ∈ Finset.Icc ν (k - 1), 1 / τ (ℓ + 1))
    {r : ℕ} (hr1 : 1 ≤ r) (hrk : r ≤ k - 1)
    (hprev : ∀ z ∈ closure (collarDomain U τ (r + 1)),
      ‖(f k)^[r] z - (f (k - 1))^[r] z‖ < (3 : ℝ) ^ r / τ (k + 1)) :
    ∀ z ∈ closure (collarDomain U τ (r + 2)),
      ‖(f k)^[r + 1] z - (f (k - 1))^[r + 1] z‖ < (3 : ℝ) ^ (r + 1) / τ (k + 1) := by
  intro z hz
  have hz_r1 : z ∈ closure (collarDomain U τ (r + 1)) :=
    hs.closure_collarDomain_mono hU (by omega : r + 1 ≤ r + 2) hz
  have hprev_z := hprev z hz_r1
  have hτ1_gt100 := hs.tau_gt_100 le_rfl
  have hτr_gt := hs.tau_gt_100 hr1
  have hτk1_pos : 0 < τ (k + 1) := by linarith only [hs.tau_gt_100 (by omega : 1 ≤ k + 1)]
  have h3r_lt := hs.three_pow_div_tau_lt hr1
  have hτr_le_k1 := tau_mono hs.admissible hr1 (by omega : r ≤ k + 1)
  have h3r_k1 : (3 : ℝ) ^ r / τ (k + 1) ≤ (3 : ℝ) ^ r / τ r :=
    div_le_div_of_nonneg_left (by positivity) (by linarith) hτr_le_k1
  have hfk_ball : (f k)^[r] z ∈ Metric.closedBall (0 : ℂ) (2 * τ (k - 1) + 1) := by
    rw [mem_closedBall_zero_iff]
    have hf_app := iterate_approx_riemannMapInv hU hs hk hsc1 hsc2 hsc3 hr1 hrk hz_r1
    have hinv := hs.norm_riemannMapInv_le hU (r + 1) hz_r1
    have htri1 := norm_add_le ((f k)^[r] z - (f (k - 1))^[r] z) ((f (k - 1))^[r] z)
    rw [sub_add_cancel] at htri1
    have htri2 := norm_add_le ((f (k - 1))^[r] z - (riemannMapInv U z + (τ r : ℂ)))
      (riemannMapInv U z + (τ r : ℂ))
    rw [sub_add_cancel] at htri2
    have htri3 := norm_add_le (riemannMapInv U z) (τ r : ℂ)
    have hτr_le := tau_mono hs.admissible hr1 hrk
    rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)] at htri3
    linarith only [htri1, htri2, htri3, hprev_z, hf_app, hinv, hτr_gt, hτr_le, h3r_lt, h3r_k1,
      collarRadius_lt_one hs.admissible (r + 1), collarRadius_lt_one hs.admissible r,
      show 2 * (3 : ℝ) ^ r / τ r = 2 * ((3 : ℝ) ^ r / τ r) by ring]
  have hterm1 : ‖f k ((f k)^[r] z) - f (k - 1) ((f k)^[r] z)‖ < 1 / τ (k + 1) :=
    hsa k hk le_rfl _ hfk_ball
  have hseg_d : ∀ ζ ∈ segment ℝ ((f (k - 1))^[r] z) ((f k)^[r] z),
      ‖deriv (f (k - 1)) ζ‖ ≤ 3 / 2 := by
    intro ζ hζ
    have hdist_le : dist ζ ((f (k - 1))^[r] z) ≤ dist ((f k)^[r] z) ((f (k - 1))^[r] z) := by
      rw [segment_eq_image] at hζ; obtain ⟨t, ⟨ht0, ht1⟩, rfl⟩ := hζ
      rw [dist_eq_norm, dist_eq_norm,
        show (1 - t) • (f (k - 1))^[r] z + t • (f k)^[r] z - (f (k - 1))^[r] z =
          t • ((f k)^[r] z - (f (k - 1))^[r] z) by module,
        norm_smul, Real.norm_of_nonneg ht0]
      exact mul_le_of_le_one_left (norm_nonneg _) ht1
    have hball_mem : ζ ∈ Metric.ball ((f (k - 1))^[r] z)
        (collarRadius τ r / 10 - ∑ ℓ ∈ Finset.Icc r (k - 1), (3 : ℝ) ^ ℓ / τ (ℓ + 1)) := by
      rw [mem_ball, dist_eq_norm]
      have hsum3 := sum_Icc_three_pow_div_tau_le hs.admissible hs.pow4
        (by linarith only [hτ1_gt100]) (a := r) (b := k - 1) hr1
      have hτr_le_1 := tau_mono hs.admissible hr1 (Nat.le_succ r)
      have h3_1 : (3 : ℝ) ^ r / τ (r + 1) ≤ (3 : ℝ) ^ r / τ r :=
        div_le_div_of_nonneg_left (by positivity) (by linarith) hτr_le_1
      have hρ_pos := collarRadius_pos hs.admissible r
      rw [dist_eq_norm, dist_eq_norm] at hdist_le
      linarith only [hdist_le, hprev_z, hsum3, h3r_lt, h3r_k1, h3_1, hρ_pos,
        show 2 * (3 : ℝ) ^ r / τ (r + 1) = 2 * ((3 : ℝ) ^ r / τ (r + 1)) by ring]
    have hd := hsd2 r hr1 hrk z hz_r1 ζ hball_mem
    have hsum_inv := hs.sum_inv_tau_lt_half_log (p := p) (k := k - 1) hr1
    have hlt48 := hs.log_pow_div_tau_lt hp3 hr1
    have htri := norm_sub_norm_le (deriv (f (k - 1)) ζ) 1
    rw [norm_one] at htri
    linarith only [htri, hd, hsum_inv, hlt48,
      show Real.log (τ r) ^ p / (2 * τ r) + Real.log (τ r) ^ p / (2 * τ r) =
        Real.log (τ r) ^ p / τ r by ring]
  have hmvt := Convex.norm_image_sub_le_of_norm_deriv_le (𝕜 := ℂ) (C := 3 / 2)
    (fun ζ _ ↦ hdiff (k - 1) (by omega) (by omega) ζ) hseg_d
    (convex_segment ((f (k - 1))^[r] z) ((f k)^[r] z))
    (left_mem_segment _ _ _) (right_mem_segment _ _ _)
  have hterm2 : ‖f (k - 1) ((f k)^[r] z) - f (k - 1) ((f (k - 1))^[r] z)‖ <
      (3 / 2 : ℝ) * ((3 : ℝ) ^ r / τ (k + 1)) :=
    hmvt.trans_lt (mul_lt_mul_of_pos_left hprev_z (by norm_num))
  have htri := norm_add_le (f k ((f k)^[r] z) - f (k - 1) ((f k)^[r] z))
    (f (k - 1) ((f k)^[r] z) - f (k - 1) ((f (k - 1))^[r] z))
  rw [sub_add_sub_cancel] at htri
  have h3r_ge1 : (1 : ℝ) ≤ (3 : ℝ) ^ r := one_le_pow₀ (by norm_num)
  have h1_le : 1 / τ (k + 1) ≤ (3 : ℝ) ^ r / τ (k + 1) :=
    div_le_div_of_nonneg_right h3r_ge1 hτk1_pos.le
  have h3r_pos : 0 < (3 : ℝ) ^ r / τ (k + 1) := by positivity
  rw [Function.iterate_succ_apply', Function.iterate_succ_apply', pow_succ']
  linarith only [htri, hterm1, hterm2, h1_le, h3r_pos,
    show 3 * (3 : ℝ) ^ r / τ (k + 1) = 3 * ((3 : ℝ) ^ r / τ (k + 1)) by ring]

/-- Unified `(S_d)(ii)` step for any `1 ≤ ν ≤ k` (covering `ν = 1`, `2 ≤ ν < k`, and `ν = k`). -/
theorem prop_4_6_step_part3 {U : Set ℂ} (hU : IsNormalizedAnalyticDomain U)
    {α : ℝ} {τ : ℕ → ℝ} (hs : ScaleEnv U α τ) {p k : ℕ} (hk : 2 ≤ k)
    {f : ℕ → ℂ → ℂ} {g_k : ℂ → ℂ}
    (hdiff : ∀ m, 1 ≤ m → m ≤ k → Differentiable ℂ (f m))
    (hg_diff : Differentiable ℂ g_k)
    (hsa : ∀ m, 2 ≤ m → m ≤ k → ∀ z ∈ Metric.closedBall (0 : ℂ) (2 * τ (m - 1) + 1),
      ‖f m z - f (m - 1) z‖ < 1 / τ (m + 1))
    (hsc1 : ∀ z ∈ closure (collarDomain U τ 1),
      ‖f 1 z - (riemannMapInv U z + (τ 1 : ℂ))‖ < 1 / τ 2 ^ 2)
    (hsc2 : ∀ m, 2 ≤ m → m ≤ k - 1 → ∀ j, 1 ≤ j → j ≤ m - 1 → ∀ ν, 1 ≤ ν → ν ≤ j + 1 →
      ∀ z ∈ closure (collarDomain U τ (ν + 1)),
        ‖(f m)^[ν] z - (f j)^[ν] z‖ < (3 : ℝ) ^ ν * ∑ r ∈ Finset.Icc (j + 1) m, 1 / τ (r + 1))
    (hsc3 : ∀ m, 1 ≤ m → m ≤ k - 1 → ∀ z ∈ closure (collarDomain U τ (m + 1)),
      ‖(f m)^[m + 1] z - (riemannMapInv U z + (τ (m + 1) : ℂ))‖ < (3 : ℝ) ^ (m + 1) / τ (m + 1))
    (hsd2 : ∀ ν, 1 ≤ ν → ν ≤ k - 1 → ∀ z ∈ closure (collarDomain U τ (ν + 1)),
      ∀ w ∈ Metric.ball ((f (k - 1))^[ν] z)
        (collarRadius τ ν / 10 - ∑ ℓ ∈ Finset.Icc ν (k - 1), (3 : ℝ) ^ ℓ / τ (ℓ + 1)),
        ‖deriv (f (k - 1)) w - 1‖ <
          Real.log (τ ν) ^ p / (2 * τ ν) + ∑ ℓ ∈ Finset.Icc ν (k - 1), 1 / τ (ℓ + 1))
    (hbtau2 : ∀ z ∈ Metric.ball (τ k : ℂ) 2,
      ‖f k z - (midRadius τ k : ℂ) * g_k ((z - (τ k : ℂ)) / (midRadius τ k : ℂ))‖ ≤
        Real.exp (-τ k ^ α))
    (hgiib : ∀ z ∈ closure (collarDomain U τ (k + 1)),
      ∀ w ∈ Metric.ball ((f (k - 1))^[k] z) (collarRadius τ k / 10),
        ‖deriv g_k ((w - (τ k : ℂ)) / (midRadius τ k : ℂ)) - 1‖ <
          Real.log (τ k) ^ p / (4 * τ k))
    {ν : ℕ} (hν1 : 1 ≤ ν) (hνk : ν ≤ k)
    (hiter_km1 : ∀ z ∈ closure (collarDomain U τ (ν + 1)),
      ‖(f k)^[ν] z - (f (k - 1))^[ν] z‖ < (3 : ℝ) ^ ν / τ (k + 1)) :
    ∀ z ∈ closure (collarDomain U τ (ν + 1)),
      ∀ w ∈ Metric.ball ((f k)^[ν] z)
        (collarRadius τ ν / 10 - ∑ ℓ ∈ Finset.Icc ν k, (3 : ℝ) ^ ℓ / τ (ℓ + 1)),
        ‖deriv (f k) w - 1‖ <
          Real.log (τ ν) ^ p / (2 * τ ν) + ∑ ℓ ∈ Finset.Icc ν k, 1 / τ (ℓ + 1) ∧
        Real.log (τ ν) ^ p / (2 * τ ν) + ∑ ℓ ∈ Finset.Icc ν k, 1 / τ (ℓ + 1) <
          Real.log (τ ν) ^ p / τ ν := by
  intro z hz w hw
  have hsum_upper := hs.sum_inv_tau_lt_half_log (p := p) (k := k) hν1
  refine ⟨?_, ?_⟩
  · by_cases hν_eq_k : ν = k
    · subst ν
      simp only [Finset.Icc_self, Finset.sum_singleton] at hw ⊢
      have hw_prev : w ∈ Metric.ball ((f (k - 1))^[k] z) (collarRadius τ k / 10) := by
        rw [mem_ball, dist_eq_norm] at hw ⊢
        have htri := norm_add_le (w - (f k)^[k] z) ((f k)^[k] z - (f (k - 1))^[k] z)
        rw [sub_add_sub_cancel] at htri
        linarith only [htri, hw, hiter_km1 z hz]
      have hgb := hgiib z hz w hw_prev
      have hcb_b2 : Metric.closedBall w (1 / 2) ⊆ Metric.ball (τ k : ℂ) 2 := by
        intro ζ hζ
        rw [mem_closedBall, dist_eq_norm] at hζ
        rw [mem_ball, dist_eq_norm]
        have hzk : z ∈ closure (collarDomain U τ k) :=
          hs.closure_collarDomain_mono hU (Nat.le_succ k) hz
        have hfk_prev := hsc3 (k - 1) (by omega) le_rfl z (by rwa [Nat.sub_add_cancel (by omega)])
        rw [Nat.sub_add_cancel (by omega)] at hfk_prev
        have hinv := hs.norm_riemannMapInv_le hU k hzk
        have hρk_small : collarRadius τ k < 1 / 16 :=
          (collarRadius_anti hs.admissible (Nat.zero_le k)).trans_lt hs.rho_small
        have h3_k := hs.three_pow_div_tau_lt hν1
        have htri1 := norm_add_le (ζ - w) (w - (f (k - 1))^[k] z)
        rw [sub_add_sub_cancel] at htri1
        have htri2 := norm_add_le (ζ - (f (k - 1))^[k] z)
          ((f (k - 1))^[k] z - (riemannMapInv U z + (τ k : ℂ)))
        rw [sub_add_sub_cancel] at htri2
        have htri3 := norm_add_le (ζ - (riemannMapInv U z + (τ k : ℂ))) (riemannMapInv U z)
        rw [show ζ - (riemannMapInv U z + (τ k : ℂ)) + riemannMapInv U z = ζ - (τ k : ℂ) by
          ring] at htri3
        rw [mem_ball, dist_eq_norm] at hw_prev
        linarith only [htri1, htri2, htri3, hζ, hw_prev, hfk_prev, hinv, hρk_small, h3_k]
      let rk := midRadius τ k
      have hrk_pos : 0 < rk := by
        dsimp [rk]; linarith [(midRadius_bounds hs.admissible k).1,
          collarRadius_pos hs.admissible (k + 1)]
      have hrkC : (rk : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hrk_pos.ne'
      let H : ℂ → ℂ := fun ζ ↦ (rk : ℂ) * g_k ((ζ - (τ k : ℂ)) / (rk : ℂ))
      have hH_diff : Differentiable ℂ H :=
        (hg_diff.comp ((differentiable_id.sub_const _).div_const _)).const_mul _
      have hc := norm_deriv_le_div_of_norm_le_sphere (by norm_num : (0 : ℝ) < 1 / 2)
        ((hdiff k (by omega) le_rfl).sub hH_diff).differentiableOn
        (fun ζ hζ ↦ hbtau2 ζ (hcb_b2 (Metric.sphere_subset_closedBall hζ)))
      have hdH : HasDerivAt H (deriv g_k ((w - (τ k : ℂ)) / (rk : ℂ))) w := by
        have hlin : HasDerivAt (fun ζ : ℂ ↦ (ζ - (τ k : ℂ)) / (rk : ℂ)) ((rk : ℂ)⁻¹) w := by
          simpa [div_eq_mul_inv] using
            ((hasDerivAt_id w).sub_const (τ k : ℂ)).mul_const ((rk : ℂ)⁻¹)
        have h := ((hg_diff _).hasDerivAt.comp w hlin).const_mul (rk : ℂ)
        rwa [mul_left_comm, mul_inv_cancel₀ hrkC, mul_one] at h
      have hdF : deriv (f k - H) w =
          deriv (f k) w - deriv g_k ((w - (τ k : ℂ)) / (rk : ℂ)) :=
        ((hdiff k (by omega) le_rfl w).hasDerivAt.sub hdH).deriv
      rw [hdF, show Real.exp (-τ k ^ α) / (1 / 2 : ℝ) = 2 * Real.exp (-τ k ^ α) by ring] at hc
      have hexp_lt := hs.two_exp_neg_lt k hν1
      have htri := norm_add_le (deriv (f k) w - deriv g_k ((w - (τ k : ℂ)) / (rk : ℂ)))
        (deriv g_k ((w - (τ k : ℂ)) / (rk : ℂ)) - 1)
      rw [sub_add_sub_cancel] at htri
      have hlog_pos : 0 < Real.log (τ k) ^ p / (4 * τ k) := by
        have := hs.log_gt_40_k hν1; have := hs.tau_gt_100 hν1; positivity
      linarith only [htri, hc, hexp_lt, hgb, hlog_pos,
        show Real.log (τ k) ^ p / (2 * τ k) = 2 * (Real.log (τ k) ^ p / (4 * τ k)) by ring]
    · have hν_le : ν ≤ k - 1 := by omega
      have hIcc_k : Finset.Icc ν k = insert k (Finset.Icc ν (k - 1)) := by
        ext ℓ; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hw_prev : w ∈ Metric.ball ((f (k - 1))^[ν] z)
          (collarRadius τ ν / 10 - ∑ ℓ ∈ Finset.Icc ν (k - 1), (3 : ℝ) ^ ℓ / τ (ℓ + 1)) := by
        rw [hIcc_k, Finset.sum_insert (by simp; omega), mem_ball, dist_eq_norm] at hw
        rw [mem_ball, dist_eq_norm]
        have htri := norm_add_le (w - (f k)^[ν] z) ((f k)^[ν] z - (f (k - 1))^[ν] z)
        rw [sub_add_sub_cancel] at htri
        have h3_le : (3 : ℝ) ^ ν / τ (k + 1) ≤ (3 : ℝ) ^ k / τ (k + 1) :=
          div_le_div_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hνk)
            (by linarith only [hs.tau_gt_100 (by omega : 1 ≤ k + 1)])
        linarith only [htri, hw, hiter_km1 z hz, h3_le]
      have hcb_sub : Metric.closedBall w (3 / 2) ⊆
          Metric.closedBall (0 : ℂ) (2 * τ (k - 1) + 1) := by
        intro ζ hζ
        rw [mem_closedBall, dist_eq_norm] at hζ
        rw [mem_closedBall_zero_iff]
        have hf_app := iterate_approx_riemannMapInv hU hs hk hsc1 hsc2 hsc3 hν1 hν_le hz
        have hinv := hs.norm_riemannMapInv_le hU (ν + 1) hz
        have hρ_lt := collarRadius_lt_one hs.admissible (ν + 1)
        have hρν_lt := collarRadius_lt_one hs.admissible ν
        have hτν_gt := hs.tau_gt_100 hν1
        have hτ_le := tau_mono hs.admissible hν1 hν_le
        have h3_lt := hs.three_pow_div_tau_lt hν1
        have hsum_nn : 0 ≤ ∑ ℓ ∈ Finset.Icc ν (k - 1), (3 : ℝ) ^ ℓ / τ (ℓ + 1) :=
          Finset.sum_nonneg fun ℓ hℓ ↦ by
            have := hs.tau_gt_100 (by have := (Finset.mem_Icc.mp hℓ).1; omega : 1 ≤ ℓ + 1)
            positivity
        have htri1 := norm_add_le (ζ - w) (w - (f (k - 1))^[ν] z)
        rw [sub_add_sub_cancel] at htri1
        have htri2 := norm_add_le (ζ - (f (k - 1))^[ν] z)
          ((f (k - 1))^[ν] z - (riemannMapInv U z + (τ ν : ℂ)))
        rw [sub_add_sub_cancel] at htri2
        have htri3 := norm_add_le (ζ - (riemannMapInv U z + (τ ν : ℂ)))
          (riemannMapInv U z + (τ ν : ℂ))
        rw [sub_add_cancel] at htri3
        have htri4 := norm_add_le (riemannMapInv U z) (τ ν : ℂ)
        rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)] at htri4
        rw [mem_ball, dist_eq_norm] at hw_prev
        linarith only [htri1, htri2, htri3, htri4, hζ, hw_prev, hf_app, hinv, hρ_lt, hρν_lt,
          hτν_gt, hτ_le, h3_lt, hsum_nn,
          show 2 * (3 : ℝ) ^ ν / τ ν = 2 * ((3 : ℝ) ^ ν / τ ν) by ring]
      have hc := deriv_sub_norm_lt_of_sa (hdiff k (by omega) le_rfl)
        (hdiff (k - 1) (by omega) (by omega))
        (by have := hs.tau_gt_100 (by omega : 1 ≤ k + 1); positivity) hcb_sub (hsa k hk le_rfl)
      have hprev_d := hsd2 ν hν1 hν_le z hz w hw_prev
      have htri := norm_add_le (deriv (f k) w - deriv (f (k - 1)) w) (deriv (f (k - 1)) w - 1)
      rw [sub_add_sub_cancel] at htri
      rw [hIcc_k, Finset.sum_insert (by simp; omega)]
      linarith only [htri, hc, hprev_d]
  · linarith only [hsum_upper,
      show Real.log (τ ν) ^ p / τ ν =
        Real.log (τ ν) ^ p / (2 * τ ν) + Real.log (τ ν) ^ p / (2 * τ ν) by ring]

/-- Core intertwined induction establishing Proposition 4.6 `(1)`–`(3)` under `ScaleEnv`. -/
theorem prop_4_6_core {U : Set ℂ} (hU : IsNormalizedAnalyticDomain U)
    {α : ℝ} {τ : ℕ → ℝ} (hs : ScaleEnv U α τ) {p k : ℕ} (hp3 : p ≤ 3) (hk : 2 ≤ k)
    {f : ℕ → ℂ → ℂ} {g_k : ℂ → ℂ}
    (hdiff : ∀ m, 1 ≤ m → m ≤ k → Differentiable ℂ (f m))
    (hg_diff : Differentiable ℂ g_k)
    (hsa : ∀ m, 2 ≤ m → m ≤ k → ∀ z ∈ Metric.closedBall (0 : ℂ) (2 * τ (m - 1) + 1),
      ‖f m z - f (m - 1) z‖ < 1 / τ (m + 1))
    (hsc1 : ∀ z ∈ closure (collarDomain U τ 1),
      ‖f 1 z - (riemannMapInv U z + (τ 1 : ℂ))‖ < 1 / τ 2 ^ 2)
    (hsc2 : ∀ m, 2 ≤ m → m ≤ k - 1 → ∀ j, 1 ≤ j → j ≤ m - 1 → ∀ ν, 1 ≤ ν → ν ≤ j + 1 →
      ∀ z ∈ closure (collarDomain U τ (ν + 1)),
        ‖(f m)^[ν] z - (f j)^[ν] z‖ < (3 : ℝ) ^ ν * ∑ r ∈ Finset.Icc (j + 1) m, 1 / τ (r + 1))
    (hsc3 : ∀ m, 1 ≤ m → m ≤ k - 1 → ∀ z ∈ closure (collarDomain U τ (m + 1)),
      ‖(f m)^[m + 1] z - (riemannMapInv U z + (τ (m + 1) : ℂ))‖ < (3 : ℝ) ^ (m + 1) / τ (m + 1))
    (hsd2 : ∀ ν, 1 ≤ ν → ν ≤ k - 1 → ∀ z ∈ closure (collarDomain U τ (ν + 1)),
      ∀ w ∈ Metric.ball ((f (k - 1))^[ν] z)
        (collarRadius τ ν / 10 - ∑ ℓ ∈ Finset.Icc ν (k - 1), (3 : ℝ) ^ ℓ / τ (ℓ + 1)),
        ‖deriv (f (k - 1)) w - 1‖ <
          Real.log (τ ν) ^ p / (2 * τ ν) + ∑ ℓ ∈ Finset.Icc ν (k - 1), 1 / τ (ℓ + 1))
    (hbtau2 : ∀ z ∈ Metric.ball (τ k : ℂ) 2,
      ‖f k z - (midRadius τ k : ℂ) * g_k ((z - (τ k : ℂ)) / (midRadius τ k : ℂ))‖ ≤
        Real.exp (-τ k ^ α))
    (hgiib : ∀ z ∈ closure (collarDomain U τ (k + 1)),
      ∀ w ∈ Metric.ball ((f (k - 1))^[k] z) (collarRadius τ k / 10),
        ‖deriv g_k ((w - (τ k : ℂ)) / (midRadius τ k : ℂ)) - 1‖ <
          Real.log (τ k) ^ p / (4 * τ k)) :
    ∀ ν : ℕ, 2 ≤ ν → ν ≤ k →
      (∀ m : ℕ, ν ≤ m → m ≤ k → ∀ w ∈ frontier (collarDomain U τ m),
        ∀ z ∈ closure (collarDomain U τ (m + 1)),
          (∏ ℓ ∈ Finset.Icc 1 (ν - 2), (1 - 2 * Real.log (τ ℓ) ^ p / τ ℓ)) *
            ((domainLipConst U)⁻¹ - 2 / τ 2) * (domainLipConst U)⁻¹ *
            (collarRadius τ m - collarRadius τ (m + 1)) ≤
            ‖(f (k - 1))^[ν - 1] z - (f (k - 1))^[ν - 1] w‖ ∧
          (3 : ℝ) ^ m / τ m ≤
            (∏ ℓ ∈ Finset.Icc 1 (ν - 2), (1 - 2 * Real.log (τ ℓ) ^ p / τ ℓ)) *
            ((domainLipConst U)⁻¹ - 2 / τ 2) * (domainLipConst U)⁻¹ *
            (collarRadius τ m - collarRadius τ (m + 1)) ∧
          (3 : ℝ) ^ m / τ (m + 1) < (3 : ℝ) ^ m / τ m) ∧
      (∀ j : ℕ, ν - 1 ≤ j → j ≤ k - 1 → ∀ z ∈ closure (collarDomain U τ (ν + 1)),
        ‖(f k)^[ν] z - (f j)^[ν] z‖ < (3 : ℝ) ^ ν * ∑ m ∈ Finset.Icc (j + 1) k, 1 / τ (m + 1) ∧
        (3 : ℝ) ^ ν * ∑ m ∈ Finset.Icc (j + 1) k, 1 / τ (m + 1) < 2 * (3 : ℝ) ^ ν / τ (j + 2)) ∧
      (∀ z ∈ closure (collarDomain U τ (ν + 1)),
        ∀ w ∈ Metric.ball ((f k)^[ν] z)
          (collarRadius τ ν / 10 - ∑ ℓ ∈ Finset.Icc ν k, (3 : ℝ) ^ ℓ / τ (ℓ + 1)),
          ‖deriv (f k) w - 1‖ <
            Real.log (τ ν) ^ p / (2 * τ ν) + ∑ ℓ ∈ Finset.Icc ν k, 1 / τ (ℓ + 1) ∧
          Real.log (τ ν) ^ p / (2 * τ ν) + ∑ ℓ ∈ Finset.Icc ν k, 1 / τ (ℓ + 1) <
            Real.log (τ ν) ^ p / τ ν) := by
  have hτ1_gt100 := hs.tau_gt_100 le_rfl
  have hC_ge2 := two_le_domainLipConst hU
  have hC_pos : 0 < domainLipConst U := by linarith only [hC_ge2]
  have htail_ge : ∀ n m, 2 ≤ m →
      (3 : ℝ) ^ m / τ m ≤
        (∏ ℓ ∈ Finset.Icc 1 n, (1 - 2 * Real.log (τ ℓ) ^ p / τ ℓ)) *
        ((domainLipConst U)⁻¹ - 2 / τ 2) * (domainLipConst U)⁻¹ *
        (collarRadius τ m - collarRadius τ (m + 1)) ∧
      (3 : ℝ) ^ m / τ (m + 1) < (3 : ℝ) ^ m / τ m := by
    intro n m hm2
    have hm1 : 1 ≤ m := by omega
    have hprod := hs.prod_one_sub_ge hp3 n
    have hτ2_gt4C := hs.four_domainLipConst_lt_tau (by omega : 1 ≤ 2)
    have hCinv : (2 * domainLipConst U)⁻¹ ≤ (domainLipConst U)⁻¹ - 2 / τ 2 := by
      have hτ2_pos : 0 < τ 2 := by linarith only [hs.tau_gt_100 (by omega : 1 ≤ 2)]
      have h2t : 2 / τ 2 ≤ (2 * domainLipConst U)⁻¹ := by
        rw [inv_eq_one_div, div_le_div_iff₀ hτ2_pos (by positivity)]; linarith only [hτ2_gt4C]
      have hhalf : (domainLipConst U)⁻¹ - (2 * domainLipConst U)⁻¹ = (2 * domainLipConst U)⁻¹ := by
        field_simp [hC_pos.ne']; ring
      linarith only [h2t, hhalf]
    have hpref : (3 : ℝ) / (8 * domainLipConst U ^ 2) ≤
        (∏ ℓ ∈ Finset.Icc 1 n, (1 - 2 * Real.log (τ ℓ) ^ p / τ ℓ)) *
          ((domainLipConst U)⁻¹ - 2 / τ 2) * (domainLipConst U)⁻¹ := by
      have h1 : (3 / 4 : ℝ) * (2 * domainLipConst U)⁻¹ * (domainLipConst U)⁻¹ =
          3 / (8 * domainLipConst U ^ 2) := by field_simp [hC_pos.ne']; ring
      rw [← h1]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul hprod hCinv (by positivity) (by linarith only [hprod])) (by positivity)
    have hρ_diff : collarRadius τ m / 2 ≤ collarRadius τ m - collarRadius τ (m + 1) := by
      linarith only [collarRadius_succ_le_half hs.admissible m]
    have h3m := (hs.three_log m hm1).1
    have hlogm : 4 * domainLipConst U < Real.log (τ m) :=
      hs.log_gt_4C.trans_le (Real.log_le_log (by linarith only [hτ1_gt100])
        (tau_mono hs.admissible le_rfl hm1))
    have hlogm_sq : 16 * domainLipConst U ^ 2 < Real.log (τ m) ^ 2 := by
      nlinarith only [hlogm, hC_pos]
    have h3m_pos : (0 : ℝ) < (3 : ℝ) ^ m / τ m := by
      have := hs.tau_gt_100 hm1; positivity
    have hρ_lb : 8 * domainLipConst U ^ 2 * ((3 : ℝ) ^ m / τ m) ≤
        collarRadius τ m - collarRadius τ (m + 1) := by
      have h1 : 16 * domainLipConst U ^ 2 * ((3 : ℝ) ^ m / τ m) < collarRadius τ m := by
        have := mul_lt_mul_of_pos_left hlogm_sq h3m_pos
        linarith only [this, h3m]
      linarith only [h1, hρ_diff]
    refine ⟨?_, ?_⟩
    · calc (3 : ℝ) ^ m / τ m
          ≤ 3 * ((3 : ℝ) ^ m / τ m) := by linarith only [h3m_pos]
        _ = (3 : ℝ) / (8 * domainLipConst U ^ 2) *
              (8 * domainLipConst U ^ 2 * ((3 : ℝ) ^ m / τ m)) := by field_simp [hC_pos.ne']
        _ ≤ _ := mul_le_mul hpref hρ_lb (by positivity)
            ((by positivity : (0 : ℝ) ≤ 3 / (8 * domainLipConst U ^ 2)).trans hpref)
    · have hτm_gt := hs.tau_gt_100 hm1
      have hsq : 10000 < τ m ^ 2 := by nlinarith only [hτm_gt]
      have h4_eq : τ m ^ 4 = τ m ^ 2 * τ m ^ 2 := by ring
      have hτm_lt : τ m < τ (m + 1) := by
        have := hs.pow4 m hm1; nlinarith only [this, hsq, h4_eq, hτm_gt]
      exact div_lt_div_of_pos_left (by positivity) (by linarith) hτm_lt
  have hpart2_of_km1 : ∀ ν, 2 ≤ ν → ν ≤ k →
      (∀ z ∈ closure (collarDomain U τ (ν + 1)),
        ‖(f k)^[ν] z - (f (k - 1))^[ν] z‖ < (3 : ℝ) ^ ν / τ (k + 1)) →
      ∀ j, ν - 1 ≤ j → j ≤ k - 1 → ∀ z ∈ closure (collarDomain U τ (ν + 1)),
        ‖(f k)^[ν] z - (f j)^[ν] z‖ < (3 : ℝ) ^ ν * ∑ m ∈ Finset.Icc (j + 1) k, 1 / τ (m + 1) ∧
        (3 : ℝ) ^ ν * ∑ m ∈ Finset.Icc (j + 1) k, 1 / τ (m + 1) < 2 * (3 : ℝ) ^ ν / τ (j + 2) := by
    intro ν hν2 _ hkm1 j hjν hjk z hz
    have hsum_lt := sum_Icc_inv_tau_lt hs.admissible hs.pow4 (by linarith) (a := j + 1) (b := k)
      (by omega) (by omega)
    refine ⟨?_, ?_⟩
    · by_cases hj_eq : j = k - 1
      · subst hj_eq
        rw [show k - 1 + 1 = k by omega, Finset.Icc_self, Finset.sum_singleton, mul_one_div]
        exact hkm1 z hz
      · have hprev := hsc2 (k - 1) (by omega) le_rfl j (by omega) (by omega) ν (by omega)
          (by omega) z hz
        have hIcc : Finset.Icc (j + 1) k = insert k (Finset.Icc (j + 1) (k - 1)) := by
          ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hIcc, Finset.sum_insert (by simp; omega), mul_add, mul_one_div]
        have htri := norm_add_le ((f k)^[ν] z - (f (k - 1))^[ν] z)
          ((f (k - 1))^[ν] z - (f j)^[ν] z)
        rw [sub_add_sub_cancel] at htri
        linarith only [htri, hkm1 z hz, hprev]
    · calc (3 : ℝ) ^ ν * ∑ m ∈ Finset.Icc (j + 1) k, 1 / τ (m + 1)
          < (3 : ℝ) ^ ν * (2 / τ (j + 2)) := mul_lt_mul_of_pos_left hsum_lt (by positivity)
        _ = 2 * (3 : ℝ) ^ ν / τ (j + 2) := by ring
  intro ν hν2 hνk
  induction ν with
  | zero => omega
  | succ ν ih =>
    by_cases hν_base : ν = 1
    · subst hν_base
      have hkm1_1 : ∀ z ∈ closure (collarDomain U τ 2),
          ‖(f k)^[1] z - (f (k - 1))^[1] z‖ < (3 : ℝ) ^ 1 / τ (k + 1) := by
        intro z hz
        have hz_ball : z ∈ Metric.closedBall (0 : ℂ) (2 * τ (k - 1) + 1) := by
          rw [mem_closedBall_zero_iff]
          linarith only [hs.norm_le_of_mem_closure_collarDomain hU 2 hz,
            hs.four_domainLipConst_lt_tau (by omega : 1 ≤ k - 1), hC_ge2]
        have h := hsa k hk le_rfl z hz_ball
        have hpos : 0 < 1 / τ (k + 1) := by
          have := hs.tau_gt_100 (by omega : 1 ≤ k + 1); positivity
        simp only [Function.iterate_one, pow_one]
        linarith only [h, hpos, show (3 : ℝ) / τ (k + 1) = 3 * (1 / τ (k + 1)) by ring]
      have hkm1_2 := prop_4_6_step_part2_km1 hU hs hp3 hk hdiff hsa hsc1 hsc2 hsc3 hsd2
        le_rfl (by omega) hkm1_1
      refine ⟨?_, hpart2_of_km1 2 le_rfl hνk hkm1_2,
        prop_4_6_step_part3 hU hs hk hdiff hg_diff hsa hsc1 hsc2 hsc3 hsd2 hbtau2 hgiib
          (by omega) hνk hkm1_2⟩
      intro m hm2 _ w hw z hz
      obtain ⟨ht1, ht2⟩ := htail_ge 0 m hm2
      refine ⟨?_, ht1, ht2⟩
      simp only [Finset.Icc_eq_empty (by decide : ¬ 1 ≤ 0), Finset.prod_empty, one_mul]
      exact prop_4_6_base_dist hU hs hk hdiff hsa hsc1 hm2 hw hz
    · have hν2' : 2 ≤ ν := by omega
      have hνk' : ν ≤ k := by omega
      obtain ⟨ih1, ih2, _⟩ := ih hν2' hνk'
      have hkm1_prev : ∀ z ∈ closure (collarDomain U τ (ν + 1)),
          ‖(f k)^[ν] z - (f (k - 1))^[ν] z‖ < (3 : ℝ) ^ ν / τ (k + 1) := fun z hz ↦ by
        have h := (ih2 (k - 1) (by omega) le_rfl z hz).1
        rwa [show k - 1 + 1 = k by omega, Finset.Icc_self, Finset.sum_singleton, mul_one_div] at h
      have hkm1_next := prop_4_6_step_part2_km1 hU hs hp3 hk hdiff hsa hsc1 hsc2 hsc3 hsd2
        (by omega : 1 ≤ ν) (by omega : ν ≤ k - 1) hkm1_prev
      refine ⟨?_, hpart2_of_km1 (ν + 1) hν2 hνk hkm1_next,
        prop_4_6_step_part3 hU hs hk hdiff hg_diff hsa hsc1 hsc2 hsc3 hsd2 hbtau2 hgiib
          (by omega) hνk hkm1_next⟩
      intro m hmν hmk w hw z hz
      obtain ⟨ht1, ht2⟩ := htail_ge (ν + 1 - 2) m (by omega)
      refine ⟨?_, ht1, ht2⟩
      have hstep := prop_4_6_step_dist hU hs hk hdiff hsc1 hsc2 hsc3 hsd2
        (by omega : 3 ≤ ν + 1) hmν hmk hw hz
      have hprev := (ih1 m (by omega) hmk w hw z hz).1
      have hIcc_p : Finset.Icc 1 (ν + 1 - 2) = insert (ν - 1) (Finset.Icc 1 (ν - 2)) := by
        ext ℓ; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc_p, Finset.prod_insert (by simp; omega)]
      have hfac_nn : 0 ≤ 1 - 2 * Real.log (τ (ν - 1)) ^ p / τ (ν - 1) := by
        have := hs.log_pow_div_tau_lt hp3 (by omega : 1 ≤ ν - 1)
        linarith only [this, mul_div_assoc (2 : ℝ) (Real.log (τ (ν - 1)) ^ p) (τ (ν - 1))]
      rw [show ν + 1 - 2 = ν - 1 by omega] at hstep
      have hmul := mul_le_mul_of_nonneg_left hprev hfac_nn
      calc (1 - 2 * Real.log (τ (ν - 1)) ^ p / τ (ν - 1)) *
            (∏ ℓ ∈ Finset.Icc 1 (ν - 2), (1 - 2 * Real.log (τ ℓ) ^ p / τ ℓ)) *
            ((domainLipConst U)⁻¹ - 2 / τ 2) * (domainLipConst U)⁻¹ *
            (collarRadius τ m - collarRadius τ (m + 1))
          = (1 - 2 * Real.log (τ (ν - 1)) ^ p / τ (ν - 1)) *
              ((∏ ℓ ∈ Finset.Icc 1 (ν - 2), (1 - 2 * Real.log (τ ℓ) ^ p / τ ℓ)) *
              ((domainLipConst U)⁻¹ - 2 / τ 2) * (domainLipConst U)⁻¹ *
              (collarRadius τ m - collarRadius τ (m + 1))) := by ring
        _ ≤ (1 - 2 * Real.log (τ (ν - 1)) ^ p / τ (ν - 1)) *
              ‖(f (k - 1))^[ν - 1] z - (f (k - 1))^[ν - 1] w‖ := hmul
        _ ≤ ‖(f (k - 1))^[ν + 1 - 1] z - (f (k - 1))^[ν + 1 - 1] w‖ := hstep

end

end Papers.arxiv_2511_23343
