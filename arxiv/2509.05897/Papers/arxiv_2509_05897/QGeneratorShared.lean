module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John M. Campbell, "$q$-analogues of
   $\pi$-formulas due to Ramanujan and Guillera", arXiv:2509.05897,
   https://arxiv.org/abs/2509.05897v1. Original paper copyright (c) 2025 John M. Campbell, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_05897.Defs

/-!
# Shared Analytic and $q$-Pochhammer Lemmas for $q$-Generators (Sections 1.2 & 5)

Shared nonvanishing, finite-product reversal, right-half-plane $q$-Pochhammer ratio bounds,
quadratic-exponent summability, and punctured-disk `tsum` holomorphy lemmas used in the proofs
of Theorem 5 (`QGeneratorOne.lean`) and Theorem 6 (`QGeneratorTwo.lean`) of John M. Campbell's
paper *$q$-analogues of $\pi$-formulas due to Ramanujan and Guillera* (`arXiv:2509.05897`).

## Main declarations

* `Papers.arxiv_2509_05897.qGen_odd_zpow_ne_one`,
  `Papers.arxiv_2509_05897.qGen_one_sub_pow_ne_zero`,
  `Papers.arxiv_2509_05897.qGen_one_add_pow_ne_zero`,
  `Papers.arxiv_2509_05897.qGen_qPochhammerInf_odd_zpow_ne_zero`: punctured-disk and unit-disk
  nonvanishing lemmas for $q$-powers and $q$-Pochhammer factors.
* `Papers.arxiv_2509_05897.qGen_qPochhammer_inv_mul_one_sub`: finite $q$-Pochhammer shift
  identity $(q^{-1}; q^2)_n (1 - q^{2n - 1}) = -\frac{1 - q}{q} (q; q^2)_n$.
* `Papers.arxiv_2509_05897.qGen_norm_qPochhammer_pos_k_ratio_le`,
  `Papers.arxiv_2509_05897.qGen_norm_qPochhammer_neg_ratio_le`,
  `Papers.arxiv_2509_05897.qGen_norm_qPochhammer_odd_even_cube_le`: uniform norm bounds on
  infinite and finite $q$-Pochhammer ratios on `{k : ℂ | 0 ≤ k.re}`.
* `Papers.arxiv_2509_05897.qGen_tendsto_pow_mul_rpow_sq_zero`,
  `Papers.arxiv_2509_05897.qGen_summable_pow_mul_rpow_sq`,
  `Papers.arxiv_2509_05897.qGen_differentiableOn_tsum_puncturedUnitDisk`: quadratic $q$-series
  convergence and holomorphy on `{q : ℂ | 0 < ‖q‖ ∧ ‖q‖ < 1}`.

## Source correspondence

* Section 1.2 and Section 5:
  shared analytic and algebraic infrastructure for `theorem_posquart1` and `theorem_posquart2`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2509_05897

open Filter Finset Metric Set Topology

/-! ### Nonvanishing and Finite $q$-Pochhammer Shift Lemmas -/

section NonvanishingAndShift

/-- On the punctured open unit disk `0 < ‖q‖ ∧ ‖q‖ < 1`, no odd integer power `q ^ (2 * m + 1)`
equals `1`. -/
theorem qGen_odd_zpow_ne_one {q : ℂ} (hq0 : 0 < ‖q‖) (hq1 : ‖q‖ < 1) (m : ℤ) :
    q ^ (2 * m + 1) ≠ 1 := by
  intro h
  have hnorm : ‖q ^ (2 * m + 1)‖ = 1 := by rw [h, norm_one]
  rw [norm_zpow] at hnorm
  rcases lt_trichotomy (2 * m + 1) 0 with hneg | hzero | hpos
  · have hp : 0 < -(2 * m + 1) := by omega
    have h1 : ‖q‖ ^ (2 * m + 1) = (‖q‖ ^ (-(2 * m + 1)).toNat)⁻¹ := by
      rw [← zpow_natCast, Int.toNat_of_nonneg hp.le, ← zpow_neg]; congr 1; omega
    rw [h1] at hnorm
    exact inv_ne_one.mpr (pow_lt_one₀ hq0.le hq1 (by omega)).ne hnorm
  · omega
  · have h1 : ‖q‖ ^ (2 * m + 1) = ‖q‖ ^ (2 * m + 1).toNat := by
      rw [← zpow_natCast, Int.toNat_of_nonneg hpos.le]
    rw [h1] at hnorm
    exact (pow_lt_one₀ hq0.le hq1 (by omega)).ne hnorm

/-- On the open unit disk `‖q‖ < 1`, `1 - q ^ m ≠ 0` for every positive exponent `0 < m`. -/
theorem qGen_one_sub_pow_ne_zero {q : ℂ} (hq1 : ‖q‖ < 1) {m : ℕ} (hm : 0 < m) :
    1 - q ^ m ≠ 0 :=
  sub_ne_zero.mpr fun h ↦ by
    have hnorm : ‖q ^ m‖ = 1 := by rw [← h, norm_one]
    rw [norm_pow] at hnorm
    exact (pow_lt_one₀ (norm_nonneg q) hq1 hm.ne').ne hnorm

/-- On the open unit disk `‖q‖ < 1`, `1 + q ^ m ≠ 0` for every positive exponent `0 < m`. -/
theorem qGen_one_add_pow_ne_zero {q : ℂ} (hq1 : ‖q‖ < 1) {m : ℕ} (hm : 0 < m) :
    1 + q ^ m ≠ 0 := by
  intro h
  have h1 : q ^ m = -1 := by linear_combination h
  have hnorm : ‖q ^ m‖ = 1 := by rw [h1, norm_neg, norm_one]
  rw [norm_pow] at hnorm
  exact (pow_lt_one₀ (norm_nonneg q) hq1 hm.ne').ne hnorm

/-- On the punctured open unit disk `0 < ‖q‖ ∧ ‖q‖ < 1`, `1 - q ^ (2 * m + 1) ≠ 0` for all
`m : ℤ`. -/
theorem qGen_one_sub_odd_zpow_ne_zero {q : ℂ} (hq0 : 0 < ‖q‖) (hq1 : ‖q‖ < 1) (m : ℤ) :
    1 - q ^ (2 * m + 1) ≠ 0 :=
  sub_ne_zero.mpr (qGen_odd_zpow_ne_one hq0 hq1 m).symm

/-- On the punctured open unit disk `0 < ‖q‖ ∧ ‖q‖ < 1`, the infinite $q$-Pochhammer symbol
`TauCeti.qPochhammerInf (q ^ (2 * m + 1)) (q ^ 2)` is nonzero for every `m : ℤ`. -/
theorem qGen_qPochhammerInf_odd_zpow_ne_zero {q : ℂ} (hq0 : 0 < ‖q‖) (hq1 : ‖q‖ < 1) (m : ℤ) :
    TauCeti.qPochhammerInf (q ^ (2 * m + 1)) (q ^ 2) ≠ 0 := by
  have hq_ne : q ≠ 0 := norm_pos_iff.mp hq0
  refine TauCeti.qPochhammerInf_ne_zero (norm_sq_lt_one_of_norm_lt_one hq1) fun j h ↦ ?_
  have hp : (q ^ 2) ^ j = q ^ (2 * (j : ℤ)) := by
    rw [← pow_mul, ← zpow_natCast, Nat.cast_mul]; rfl
  rw [hp, ← zpow_add₀ hq_ne] at h
  exact qGen_odd_zpow_ne_one hq0 hq1 (m + (j : ℤ)) (by convert h using 2; ring)

/-- On the open unit disk `‖q‖ < 1`, `(q^2; q^2)_n ≠ 0` for every `n : ℕ`. -/
theorem qGen_qPochhammer_even_sq_ne_zero {q : ℂ} (hq1 : ‖q‖ < 1) (n : ℕ) :
    TauCeti.qPochhammer (q ^ 2) (q ^ 2) n ≠ 0 := by
  refine TauCeti.qPochhammer_ne_zero_iff.mpr fun j _ h ↦ ?_
  have h1 : q ^ (2 * (j + 1)) = 1 := by
    rw [show 2 * (j + 1) = 2 + 2 * j by ring, pow_add, pow_mul]; exact h
  exact qGen_one_sub_pow_ne_zero hq1 (by omega : 0 < 2 * (j + 1)) (by rw [h1, sub_self])

/-- On the open unit disk `‖q‖ < 1`, `(-1; q^2)_n ≠ 0` for every `n : ℕ`. -/
theorem qGen_qPochhammer_neg_one_sq_ne_zero {q : ℂ} (hq1 : ‖q‖ < 1) (n : ℕ) :
    TauCeti.qPochhammer (-1) (q ^ 2) n ≠ 0 := by
  refine TauCeti.qPochhammer_ne_zero_iff.mpr fun j _ h ↦ ?_
  cases j with
  | zero => simp at h; norm_num at h
  | succ j =>
    have h1 : q ^ (2 * (j + 1)) = -1 := by
      rw [pow_mul]
      calc (q ^ 2) ^ (j + 1) = -(-1 * (q ^ 2) ^ (j + 1)) := by ring
        _ = -1 := congrArg Neg.neg h
    exact qGen_one_add_pow_ne_zero hq1 (by omega : 0 < 2 * (j + 1)) (by rw [h1]; ring)

/-- On the open unit disk `‖q‖ < 1`, `(-q; q^2)_n ≠ 0` for every `n : ℕ`. -/
theorem qGen_qPochhammer_neg_q_sq_ne_zero {q : ℂ} (hq1 : ‖q‖ < 1) (n : ℕ) :
    TauCeti.qPochhammer (-q) (q ^ 2) n ≠ 0 := by
  refine TauCeti.qPochhammer_ne_zero_iff.mpr fun j _ h ↦ ?_
  have h1 : q ^ (2 * j + 1) = -1 := by
    rw [pow_succ', pow_mul]
    calc q * (q ^ 2) ^ j = -(-q * (q ^ 2) ^ j) := by ring
      _ = -1 := congrArg Neg.neg h
  exact qGen_one_add_pow_ne_zero hq1 (by omega : 0 < 2 * j + 1) (by rw [h1]; ring)

/-- Finite $q$-Pochhammer shift identity
`(q⁻¹; q^2)_n * (1 - q ^ (2n - 1)) = -(1 - q) / q * (q; q^2)_n` for `q ≠ 0`. -/
theorem qGen_qPochhammer_inv_mul_one_sub {q : ℂ} (hq : q ≠ 0) (n : ℕ) :
    TauCeti.qPochhammer q⁻¹ (q ^ 2) n * (1 - q ^ (2 * (n : ℤ) - 1)) =
      -(1 - q) / q * TauCeti.qPochhammer q (q ^ 2) n := by
  induction n with
  | zero =>
    simp only [TauCeti.qPochhammer_zero, one_mul, mul_one, CharP.cast_eq_zero, mul_zero,
      zero_sub, zpow_neg_one]
    field_simp [hq]; ring
  | succ n ih =>
    have ha1 : q⁻¹ * (q ^ 2) ^ n = q ^ (2 * (n : ℤ) - 1) := by
      rw [← zpow_neg_one, ← pow_mul, ← zpow_natCast q (2 * n), ← zpow_add₀ hq]
      congr 1
    have ha2 : q * (q ^ 2) ^ n = q ^ (2 * ((n + 1 : ℕ) : ℤ) - 1) := by
      rw [← pow_mul, ← zpow_natCast q (2 * n), ← zpow_one_add₀ hq]
      congr 1; omega
    rw [TauCeti.qPochhammer_succ, ha1, TauCeti.qPochhammer_succ, ha2]
    calc
      TauCeti.qPochhammer q⁻¹ (q ^ 2) n * (1 - q ^ (2 * (n : ℤ) - 1)) *
          (1 - q ^ (2 * ((n + 1 : ℕ) : ℤ) - 1))
        = (-(1 - q) / q * TauCeti.qPochhammer q (q ^ 2) n) *
            (1 - q ^ (2 * ((n + 1 : ℕ) : ℤ) - 1)) := by rw [ih]
      _ = -(1 - q) / q *
            (TauCeti.qPochhammer q (q ^ 2) n * (1 - q ^ (2 * ((n + 1 : ℕ) : ℤ) - 1))) := by ring

end NonvanishingAndShift

/-! ### Right-Half-Plane Norm Bounds and Quadratic Convergence Helpers -/

section NormBoundsAndAnalyticity

/-- For `q ∈ (0, 1)` and `0 ≤ k.re`, `‖(q : ℂ) ^ (2 * k)‖ ≤ 1`. -/
theorem qGen_norm_qc_cpow_two_mul_le_one {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {k : ℂ}
    (hk : 0 ≤ k.re) : ‖(q : ℂ) ^ (2 * k)‖ ≤ 1 := by
  rw [Complex.norm_cpow_eq_rpow_re_of_pos hq0]
  exact Real.rpow_le_one hq0.le hq1.le (by simpa using hk)

/-- Lower bound `1 - q ≤ ‖1 - (q : ℂ) ^ e‖` for `q ∈ (0, 1)` and any nonzero integer `e ≠ 0`. -/
theorem qGen_one_sub_le_norm_one_sub_zpow {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {e : ℤ}
    (he : e ≠ 0) : 1 - q ≤ ‖1 - (q : ℂ) ^ e‖ := by
  have hq_norm : ‖(q : ℂ)‖ = q := Complex.norm_of_nonneg hq0.le
  rcases lt_trichotomy e 0 with hneg | rfl | hpos
  · have hge : q⁻¹ ≤ q ^ e := by
      rw [← zpow_neg_one]; exact zpow_le_zpow_right_of_le_one₀ hq0 hq1.le (by omega)
    have hinv : 1 - q ≤ q⁻¹ - 1 := by
      have hdiff : q⁻¹ - 1 - (1 - q) = (1 - q) ^ 2 / q := by field_simp [hq0.ne']
      have hnonneg : 0 ≤ (1 - q) ^ 2 / q := by positivity
      linarith
    have hrev := norm_sub_norm_le ((q : ℂ) ^ e) (1 : ℂ)
    rw [norm_one, norm_sub_rev, norm_zpow, hq_norm] at hrev
    linarith
  · exact absurd rfl he
  · have hle : q ^ e ≤ q := by
      conv_rhs => rw [← zpow_one q]
      exact zpow_le_zpow_right_of_le_one₀ hq0 hq1.le (by omega)
    have hrev := norm_sub_norm_le (1 : ℂ) ((q : ℂ) ^ e)
    rw [norm_one, norm_zpow, hq_norm] at hrev
    linarith

/-- Multiplicative norm expansion `‖(a; q)_m‖ = ∏ j ∈ range m, ‖1 - a * q ^ j‖`. -/
theorem qGen_norm_qPochhammer_eq_prod (a q : ℂ) (m : ℕ) :
    ‖TauCeti.qPochhammer a q m‖ = ∏ j ∈ Finset.range m, ‖1 - a * q ^ j‖ := by
  induction m with
  | zero => simp
  | succ m ih => rw [TauCeti.qPochhammer_succ, norm_mul, Finset.prod_range_succ, ih]

private lemma norm_qPochhammerInf_ge_real {a q : ℂ} {r₀ r₁ : ℝ} (hr₀_nonneg : 0 ≤ r₀)
    (hr₁_nonneg : 0 ≤ r₁) (hr₀ : r₀ < 1) (hr₁ : r₁ < 1) (ha : ‖a‖ ≤ r₀) (hq : ‖q‖ ≤ r₁) :
    TauCeti.qPochhammerInf r₀ r₁ ≤ ‖TauCeti.qPochhammerInf a q‖ := by
  have hr₁_norm : ‖r₁‖ < 1 := by rwa [Real.norm_of_nonneg hr₁_nonneg]
  refine le_of_tendsto_of_tendsto'
    (TauCeti.tendsto_qPochhammer hr₁_norm r₀)
    ((TauCeti.tendsto_qPochhammer (lt_of_le_of_lt hq hr₁) a).norm) fun m ↦ ?_
  rw [TauCeti.qPochhammer_def, qGen_norm_qPochhammer_eq_prod]
  refine Finset.prod_le_prod₀ (fun j _ ↦ ?_) (fun j _ ↦ ?_)
  · have hle : r₀ * r₁ ^ j ≤ 1 := by
      calc r₀ * r₁ ^ j ≤ 1 * 1 :=
            mul_le_mul hr₀.le (pow_le_one₀ hr₁_nonneg hr₁.le) (pow_nonneg hr₁_nonneg j) zero_le_one
        _ = 1 := mul_one 1
    linarith
  · have hmul : ‖a * q ^ j‖ ≤ r₀ * r₁ ^ j := by
      rw [norm_mul, norm_pow]
      exact mul_le_mul ha (pow_le_pow_left₀ (norm_nonneg q) hq j)
        (pow_nonneg (norm_nonneg q) j) hr₀_nonneg
    have hrev := norm_sub_norm_le (1 : ℂ) (a * q ^ j)
    rw [norm_one] at hrev; linarith

/-- Positivity of the real infinite $q$-Pochhammer symbol `(r₀; r₁)_∞ > 0` for `0 ≤ r₀, r₁ < 1`. -/
theorem qGen_qPochhammerInf_real_pos {r₀ r₁ : ℝ} (hr₀_nonneg : 0 ≤ r₀) (hr₁_nonneg : 0 ≤ r₁)
    (hr₀ : r₀ < 1) (hr₁ : r₁ < 1) : 0 < TauCeti.qPochhammerInf r₀ r₁ := by
  have hr₀_norm : ‖r₀‖ < 1 := by rwa [Real.norm_of_nonneg hr₀_nonneg]
  have hr₁_norm : ‖r₁‖ < 1 := by rwa [Real.norm_of_nonneg hr₁_nonneg]
  exact lt_of_le_of_ne
    (ge_of_tendsto' (TauCeti.tendsto_qPochhammer hr₁_norm r₀) fun m ↦
      (TauCeti.qPochhammer_pos hr₀ hr₁_nonneg hr₁.le m).le)
    (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hr₁_norm hr₀_norm).symm

private lemma norm_qPochhammerInf_le_of_le_one {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {z : ℂ}
    (hz : ‖z‖ ≤ 1) :
    ‖TauCeti.qPochhammerInf z ((q : ℂ) ^ 2)‖ ≤ 2 * Real.exp (q ^ 2 / (1 - q ^ 2)) := by
  have hq_norm : ‖(q : ℂ)‖ = q := Complex.norm_of_nonneg hq0.le
  have hq2_lt : q ^ 2 < 1 := by nlinarith
  have hqc2 : ‖(q : ℂ) ^ 2‖ < 1 := by rw [norm_pow, hq_norm]; exact hq2_lt
  have hle := TauCeti.norm_qPochhammerInf_le hqc2 z
  have h1 : ‖1 - z‖ ≤ 2 := by
    calc ‖1 - z‖ ≤ ‖(1 : ℂ)‖ + ‖z‖ := norm_sub_le _ _
      _ ≤ 1 + 1 := by rw [norm_one]; linarith
      _ = 2 := by norm_num
  have h2 : ‖(q : ℂ) ^ 2‖ * ‖z‖ / (1 - ‖(q : ℂ) ^ 2‖) ≤ q ^ 2 / (1 - q ^ 2) := by
    rw [norm_pow, hq_norm]
    exact div_le_div_of_nonneg_right (mul_le_of_le_one_right (by positivity) hz)
      (sub_pos.mpr hq2_lt).le
  exact hle.trans (mul_le_mul h1 (Real.exp_le_exp.mpr h2) (Real.exp_nonneg _) zero_le_two)

/-- Uniform upper bound on `‖(a; q^2)_∞ / (b; q^2)_∞‖` when `‖a‖ ≤ r₀` and `‖b‖ ≤ r₀` with
`0 ≤ r₀ < 1` and `q ∈ (0, 1)`. -/
theorem qGen_norm_qPochhammer_pos_k_ratio_le {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {a b : ℂ}
    {r₀ : ℝ} (hr₀_nonneg : 0 ≤ r₀) (hr₀ : r₀ < 1) (ha : ‖a‖ ≤ r₀) (hb : ‖b‖ ≤ r₀) :
    ‖TauCeti.qPochhammerInf a ((q : ℂ) ^ 2) / TauCeti.qPochhammerInf b ((q : ℂ) ^ 2)‖ ≤
      2 * Real.exp (q ^ 2 / (1 - q ^ 2)) / TauCeti.qPochhammerInf r₀ (q ^ 2) := by
  have hq_norm : ‖(q : ℂ)‖ = q := Complex.norm_of_nonneg hq0.le
  have hq2_lt : q ^ 2 < 1 := by nlinarith
  rw [norm_div]
  exact div_le_div₀ (by positivity)
    (norm_qPochhammerInf_le_of_le_one hq0 hq1 (ha.trans hr₀.le))
    (qGen_qPochhammerInf_real_pos hr₀_nonneg (by positivity) hr₀ hq2_lt)
    (norm_qPochhammerInf_ge_real hr₀_nonneg (by positivity) hr₀ hq2_lt hb
      (by rw [norm_pow, hq_norm]))

/-- Exponential-in-`n` norm bound on the negative-exponent infinite $q$-Pochhammer ratio
`(q^{1 - 2n} w; q^2)_∞ / (q^{3 - 2n}; q^2)_∞` for `q ∈ (0, 1)` and `‖w‖ ≤ 1`. -/
theorem qGen_norm_qPochhammer_neg_ratio_le {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (n : ℕ)
    {w : ℂ} (hw : ‖w‖ ≤ 1) :
    ‖TauCeti.qPochhammerInf ((q : ℂ) ^ (1 - 2 * (n : ℤ)) * w) ((q : ℂ) ^ 2) /
        TauCeti.qPochhammerInf ((q : ℂ) ^ (3 - 2 * (n : ℤ))) ((q : ℂ) ^ 2)‖ ≤
      (4 * Real.exp (q ^ 2 / (1 - q ^ 2)) / (q * TauCeti.qPochhammerInf q (q ^ 2))) *
        (max 1 (2 / ((1 - q) * q ^ 2))) ^ n := by
  let qc : ℂ := (q : ℂ)
  have hqc_ne : qc ≠ 0 := Complex.ofReal_ne_zero.mpr hq0.ne'
  have hqc_norm : ‖qc‖ = q := Complex.norm_of_nonneg hq0.le
  have hq2_lt : q ^ 2 < 1 := by nlinarith
  have hqc2 : ‖qc ^ 2‖ < 1 := by rw [norm_pow, hqc_norm]; exact hq2_lt
  have hq1_pos : 0 < TauCeti.qPochhammerInf q (q ^ 2) :=
    qGen_qPochhammerInf_real_pos hq0.le (by positivity) hq1 hq2_lt
  have hq3_pos : 0 < TauCeti.qPochhammerInf (q ^ 3) (q ^ 2) :=
    qGen_qPochhammerInf_real_pos (by positivity) (by positivity) (by nlinarith) hq2_lt
  have hq1_le_q3 : TauCeti.qPochhammerInf q (q ^ 2) ≤ TauCeti.qPochhammerInf (q ^ 3) (q ^ 2) := by
    have hq2_norm : ‖q ^ 2‖ < 1 := by rw [Real.norm_of_nonneg (by positivity)]; exact hq2_lt
    rw [TauCeti.qPochhammerInf_eq_mul_shift hq2_norm q, show q * q ^ 2 = q ^ 3 by ring]
    exact mul_le_of_le_one_left hq3_pos.le (by linarith)
  have hinf_num_q : ‖TauCeti.qPochhammerInf (qc * w) (qc ^ 2)‖ ≤
      2 * Real.exp (q ^ 2 / (1 - q ^ 2)) :=
    norm_qPochhammerInf_le_of_le_one hq0 hq1 (by
      rw [norm_mul, hqc_norm]; exact (mul_le_of_le_one_right hq0.le hw).trans hq1.le)
  cases n with
  | zero =>
    simp only [Nat.cast_zero, mul_zero, sub_zero, zpow_one, pow_zero, mul_one, norm_div]
    have hden : TauCeti.qPochhammerInf q (q ^ 2) ≤
        ‖TauCeti.qPochhammerInf (qc ^ 3) (qc ^ 2)‖ :=
      hq1_le_q3.trans (norm_qPochhammerInf_ge_real (by positivity) (by positivity) (by nlinarith)
        hq2_lt (by rw [norm_pow, hqc_norm]) (by rw [norm_pow, hqc_norm]))
    calc ‖TauCeti.qPochhammerInf (qc * w) (qc ^ 2)‖ /
            ‖TauCeti.qPochhammerInf (qc ^ 3) (qc ^ 2)‖
        ≤ (2 * Real.exp (q ^ 2 / (1 - q ^ 2))) / TauCeti.qPochhammerInf q (q ^ 2) :=
          div_le_div₀ (by positivity) hinf_num_q hq1_pos hden
      _ ≤ (4 * Real.exp (q ^ 2 / (1 - q ^ 2))) /
            (q * TauCeti.qPochhammerInf q (q ^ 2)) := by
          refine div_le_div₀ (by positivity) ?_ (by positivity)
            (mul_le_of_le_one_left hq1_pos.le hq1.le)
          linarith [Real.exp_pos (q ^ 2 / (1 - q ^ 2))]
  | succ m =>
    have hexp1 : qc ^ (1 - 2 * ((m + 1 : ℕ) : ℤ)) * (qc ^ 2) ^ (m + 1) = qc := by
      rw [← pow_mul, ← zpow_natCast qc (2 * (m + 1)), ← zpow_add₀ hqc_ne]
      have he : 1 - 2 * ((m + 1 : ℕ) : ℤ) + ((2 * (m + 1) : ℕ) : ℤ) = 1 := by push_cast; ring
      rw [he, zpow_one]
    have hexp2 : qc ^ (3 - 2 * ((m + 1 : ℕ) : ℤ)) * (qc ^ 2) ^ m = qc := by
      rw [← pow_mul, ← zpow_natCast qc (2 * m), ← zpow_add₀ hqc_ne]
      have he : 3 - 2 * ((m + 1 : ℕ) : ℤ) + ((2 * m : ℕ) : ℤ) = 1 := by push_cast; ring
      rw [he, zpow_one]
    have hsplit1 : TauCeti.qPochhammerInf (qc ^ (1 - 2 * ((m + 1 : ℕ) : ℤ)) * w) (qc ^ 2) =
        TauCeti.qPochhammer (qc ^ (1 - 2 * ((m + 1 : ℕ) : ℤ)) * w) (qc ^ 2) (m + 1) *
          TauCeti.qPochhammerInf (qc * w) (qc ^ 2) := by
      rw [TauCeti.qPochhammerInf_eq_qPochhammer_mul hqc2 _ (m + 1)]
      congr 2
      calc qc ^ (1 - 2 * ((m + 1 : ℕ) : ℤ)) * w * (qc ^ 2) ^ (m + 1)
          = (qc ^ (1 - 2 * ((m + 1 : ℕ) : ℤ)) * (qc ^ 2) ^ (m + 1)) * w := by ring
        _ = qc * w := by rw [hexp1]
    have hsplit2 : TauCeti.qPochhammerInf (qc ^ (3 - 2 * ((m + 1 : ℕ) : ℤ))) (qc ^ 2) =
        TauCeti.qPochhammer (qc ^ (3 - 2 * ((m + 1 : ℕ) : ℤ))) (qc ^ 2) m *
          TauCeti.qPochhammerInf qc (qc ^ 2) := by
      rw [TauCeti.qPochhammerInf_eq_qPochhammer_mul hqc2 _ m, hexp2]
    have hinf_den : TauCeti.qPochhammerInf q (q ^ 2) ≤
        ‖TauCeti.qPochhammerInf qc (qc ^ 2)‖ :=
      norm_qPochhammerInf_ge_real hq0.le (by positivity) hq1 hq2_lt
        (by rw [hqc_norm]) (by rw [norm_pow, hqc_norm])
    have hlast : ‖1 - qc ^ (1 - 2 * ((m + 1 : ℕ) : ℤ)) * w * (qc ^ 2) ^ m‖ ≤ 2 / q := by
      have hp : qc ^ (1 - 2 * ((m + 1 : ℕ) : ℤ)) * (qc ^ 2) ^ m = qc⁻¹ := by
        rw [← pow_mul, ← zpow_natCast qc (2 * m), ← zpow_add₀ hqc_ne, ← zpow_neg_one]
        congr 1; push_cast; ring
      have hrew_arg : qc ^ (1 - 2 * ((m + 1 : ℕ) : ℤ)) * w * (qc ^ 2) ^ m = qc⁻¹ * w := by
        rw [← hp]; ring
      rw [hrew_arg]
      calc ‖1 - qc⁻¹ * w‖ ≤ ‖(1 : ℂ)‖ + ‖qc⁻¹ * w‖ := norm_sub_le _ _
        _ ≤ 1 + q⁻¹ := by
            rw [norm_one, norm_mul, norm_inv, hqc_norm]
            linarith [mul_le_of_le_one_right (inv_nonneg.mpr hq0.le) hw]
        _ ≤ 2 / q := by
            have h1_le : 1 ≤ q⁻¹ := one_le_inv₀ hq0 |>.mpr hq1.le
            rw [div_eq_mul_inv]; linarith
    have hprod_le :
        ‖TauCeti.qPochhammer (qc ^ (1 - 2 * ((m + 1 : ℕ) : ℤ)) * w) (qc ^ 2) m‖ /
          ‖TauCeti.qPochhammer (qc ^ (3 - 2 * ((m + 1 : ℕ) : ℤ))) (qc ^ 2) m‖ ≤
        (2 / ((1 - q) * q ^ 2)) ^ m := by
      rw [qGen_norm_qPochhammer_eq_prod, qGen_norm_qPochhammer_eq_prod, ← Finset.prod_div_distrib]
      refine (Finset.prod_le_prod₀ (g := fun _ ↦ 2 / ((1 - q) * q ^ 2))
        (fun _ _ ↦ by positivity) fun j hj ↦ ?_).trans_eq (by simp [div_pow])
      have hj_lt : j < m := Finset.mem_range.mp hj
      let e : ℤ := 1 - 2 * ((m + 1 : ℕ) : ℤ) + 2 * (j : ℤ)
      have he_neg : e ≤ -1 := by dsimp only [e]; omega
      have he1 : qc ^ (1 - 2 * ((m + 1 : ℕ) : ℤ)) * (qc ^ 2) ^ j = qc ^ e := by
        rw [← pow_mul, ← zpow_natCast qc (2 * j), ← zpow_add₀ hqc_ne]
        congr 1
      have he2 : qc ^ (3 - 2 * ((m + 1 : ℕ) : ℤ)) * (qc ^ 2) ^ j = qc ^ (e + 2) := by
        rw [← pow_mul, ← zpow_natCast qc (2 * j), ← zpow_add₀ hqc_ne]
        congr 1; dsimp only [e]; omega
      have h1_le_qe : 1 ≤ q ^ e := by
        have hge := zpow_le_zpow_right_of_le_one₀ hq0 hq1.le he_neg
        rw [zpow_neg_one] at hge
        exact (one_le_inv₀ hq0 |>.mpr hq1.le).trans hge
      have hn1 : ‖1 - qc ^ e * w‖ ≤ 2 * q ^ e := by
        calc ‖1 - qc ^ e * w‖ ≤ ‖(1 : ℂ)‖ + ‖qc ^ e * w‖ := norm_sub_le _ _
          _ ≤ 1 + q ^ e := by
              rw [norm_one, norm_mul, norm_zpow, hqc_norm]
              linarith [mul_le_of_le_one_right (zpow_nonneg hq0.le e) hw]
          _ ≤ 2 * q ^ e := by linarith
      have hn2 : (1 - q) * q ^ (e + 2) ≤ ‖1 - qc ^ (e + 2)‖ := by
        have h1_le_qqe : 1 ≤ q * q ^ (e + 2) := by
          have hge := zpow_le_zpow_right_of_le_one₀ hq0 hq1.le (by omega : 1 + (e + 2) ≤ 0)
          rw [zpow_zero, zpow_one_add₀ hq0.ne'] at hge
          exact hge
        have hrev := norm_sub_norm_le (qc ^ (e + 2)) (1 : ℂ)
        rw [norm_one, norm_sub_rev, norm_zpow, hqc_norm] at hrev
        linarith
      rw [show qc ^ (1 - 2 * ((m + 1 : ℕ) : ℤ)) * w * (qc ^ 2) ^ j = qc ^ e * w by
        rw [← he1]; ring, he2]
      calc ‖1 - qc ^ e * w‖ / ‖1 - qc ^ (e + 2)‖
          ≤ (2 * q ^ e) / ((1 - q) * q ^ (e + 2)) :=
            div_le_div₀ (by positivity) hn1
              (mul_pos (sub_pos.mpr hq1) (zpow_pos hq0 (e + 2))) hn2
        _ = 2 / ((1 - q) * q ^ 2) := by
            rw [zpow_add₀ hq0.ne' e 2, zpow_two]
            field_simp [hq0.ne', (sub_pos.mpr hq1).ne', (zpow_pos hq0 e).ne']
    rw [hsplit1, hsplit2, TauCeti.qPochhammer_succ, norm_div, norm_mul, norm_mul, norm_mul]
    have hstep1 :
        (‖TauCeti.qPochhammerInf (qc * w) (qc ^ 2)‖ / ‖TauCeti.qPochhammerInf qc (qc ^ 2)‖) *
          ‖1 - qc ^ (1 - 2 * ((m + 1 : ℕ) : ℤ)) * w * (qc ^ 2) ^ m‖ ≤
        (2 * Real.exp (q ^ 2 / (1 - q ^ 2)) / TauCeti.qPochhammerInf q (q ^ 2)) *
          (2 / q) :=
      mul_le_mul (div_le_div₀ (by positivity) hinf_num_q hq1_pos hinf_den) hlast
        (norm_nonneg _) (by positivity)
    calc
      (‖TauCeti.qPochhammer (qc ^ (1 - 2 * ((m + 1 : ℕ) : ℤ)) * w) (qc ^ 2) m‖ *
          ‖1 - qc ^ (1 - 2 * ((m + 1 : ℕ) : ℤ)) * w * (qc ^ 2) ^ m‖ *
          ‖TauCeti.qPochhammerInf (qc * w) (qc ^ 2)‖) /
          (‖TauCeti.qPochhammer (qc ^ (3 - 2 * ((m + 1 : ℕ) : ℤ))) (qc ^ 2) m‖ *
            ‖TauCeti.qPochhammerInf qc (qc ^ 2)‖)
        = (‖TauCeti.qPochhammerInf (qc * w) (qc ^ 2)‖ / ‖TauCeti.qPochhammerInf qc (qc ^ 2)‖) *
            ‖1 - qc ^ (1 - 2 * ((m + 1 : ℕ) : ℤ)) * w * (qc ^ 2) ^ m‖ *
            (‖TauCeti.qPochhammer (qc ^ (1 - 2 * ((m + 1 : ℕ) : ℤ)) * w) (qc ^ 2) m‖ /
              ‖TauCeti.qPochhammer (qc ^ (3 - 2 * ((m + 1 : ℕ) : ℤ))) (qc ^ 2) m‖) := by ring
      _ ≤ ((2 * Real.exp (q ^ 2 / (1 - q ^ 2)) / TauCeti.qPochhammerInf q (q ^ 2)) *
            (2 / q)) * (2 / ((1 - q) * q ^ 2)) ^ m :=
          mul_le_mul hstep1 hprod_le (by positivity) (by positivity)
      _ ≤ (4 * Real.exp (q ^ 2 / (1 - q ^ 2)) / (q * TauCeti.qPochhammerInf q (q ^ 2))) *
            (max 1 (2 / ((1 - q) * q ^ 2))) ^ (m + 1) := by
          have hB1 : (2 / ((1 - q) * q ^ 2)) ^ m ≤
              (max 1 (2 / ((1 - q) * q ^ 2))) ^ (m + 1) := by
            calc (2 / ((1 - q) * q ^ 2)) ^ m
                ≤ (max 1 (2 / ((1 - q) * q ^ 2))) ^ m :=
                  pow_le_pow_left₀ (by positivity) (le_max_right _ _) m
              _ ≤ (max 1 (2 / ((1 - q) * q ^ 2))) ^ (m + 1) :=
                  pow_le_pow_right₀ (le_max_left _ _) (Nat.le_succ m)
          calc ((2 * Real.exp (q ^ 2 / (1 - q ^ 2)) / TauCeti.qPochhammerInf q (q ^ 2)) *
                (2 / q)) * (2 / ((1 - q) * q ^ 2)) ^ m
              = (4 * Real.exp (q ^ 2 / (1 - q ^ 2)) / (q * TauCeti.qPochhammerInf q (q ^ 2))) *
                  (2 / ((1 - q) * q ^ 2)) ^ m := by ring
            _ ≤ (4 * Real.exp (q ^ 2 / (1 - q ^ 2)) / (q * TauCeti.qPochhammerInf q (q ^ 2))) *
                  (max 1 (2 / ((1 - q) * q ^ 2))) ^ (m + 1) :=
                mul_le_mul_of_nonneg_left hB1 (by positivity)

/-- Uniform upper bound in `n : ℕ` on the finite $q$-Pochhammer cube ratio
`‖(q; q^2)_n ^ 3 / (q^2; q^2)_n ^ 3‖` for `q ∈ (0, 1)`. -/
theorem qGen_norm_qPochhammer_odd_even_cube_le {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    ∃ C > 0, ∀ n : ℕ,
      ‖TauCeti.qPochhammer (q : ℂ) ((q : ℂ) ^ 2) n ^ 3 /
        TauCeti.qPochhammer ((q : ℂ) ^ 2) ((q : ℂ) ^ 2) n ^ 3‖ ≤ C := by
  let qc : ℂ := (q : ℂ)
  have hqc_norm : ‖qc‖ = q := Complex.norm_of_nonneg hq0.le
  have hq2_lt : q ^ 2 < 1 := by nlinarith
  have hqc2 : ‖qc ^ 2‖ < 1 := by rw [norm_pow, hqc_norm]; exact hq2_lt
  have hnum : ∀ n, ‖TauCeti.qPochhammer qc (qc ^ 2) n‖ ≤ Real.exp (q / (1 - q ^ 2)) := by
    intro n; have h := QCalculus.norm_qPochhammer_le_exp qc hqc2 n
    rwa [hqc_norm, norm_pow, hqc_norm] at h
  have hden_pos : 0 < TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) :=
    qGen_qPochhammerInf_real_pos (by positivity) (by positivity) hq2_lt hq2_lt
  have hden_ge : ∀ n : ℕ, TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) ≤
      ‖TauCeti.qPochhammer (qc ^ 2) (qc ^ 2) n‖ := by
    intro n; rw [qGen_norm_qPochhammer_eq_prod]
    have hq2_norm : ‖q ^ 2‖ < 1 := by rw [Real.norm_of_nonneg (by positivity)]; exact hq2_lt
    have hinf_eq := TauCeti.qPochhammerInf_eq_qPochhammer_mul hq2_norm (q ^ 2) n
    have htail_le : TauCeti.qPochhammerInf (q ^ 2 * (q ^ 2) ^ n) (q ^ 2) ≤ 1 := by
      refine le_of_tendsto' (TauCeti.tendsto_qPochhammer hq2_norm _) fun m ↦ ?_
      rw [TauCeti.qPochhammer_def]
      refine Finset.prod_le_one₀ (fun j _ ↦ ?_) (fun j _ ↦ ?_)
      · have hle : q ^ 2 * (q ^ 2) ^ n * (q ^ 2) ^ j ≤ 1 := by
          calc q ^ 2 * (q ^ 2) ^ n * (q ^ 2) ^ j ≤ 1 * 1 * 1 :=
                mul_le_mul (mul_le_mul hq2_lt.le (pow_le_one₀ (by positivity) hq2_lt.le)
                  (by positivity) zero_le_one) (pow_le_one₀ (by positivity) hq2_lt.le)
                  (by positivity) (by positivity)
            _ = 1 := by norm_num
        linarith
      · have hpos : 0 ≤ q ^ 2 * (q ^ 2) ^ n * (q ^ 2) ^ j := by positivity
        linarith
    have hfin_nonneg : 0 ≤ TauCeti.qPochhammer (q ^ 2) (q ^ 2) n :=
      (TauCeti.qPochhammer_pos hq2_lt (by positivity) hq2_lt.le n).le
    have hfin_le : TauCeti.qPochhammer (q ^ 2) (q ^ 2) n ≤
        ∏ j ∈ Finset.range n, ‖1 - qc ^ 2 * (qc ^ 2) ^ j‖ := by
      rw [TauCeti.qPochhammer_def]
      refine Finset.prod_le_prod₀ (fun j _ ↦ ?_) (fun j _ ↦ ?_)
      · have hle : q ^ 2 * (q ^ 2) ^ j ≤ 1 := by
          calc q ^ 2 * (q ^ 2) ^ j ≤ 1 * 1 :=
                mul_le_mul hq2_lt.le (pow_le_one₀ (by positivity) hq2_lt.le)
                  (by positivity) zero_le_one
            _ = 1 := mul_one 1
        linarith
      · have hrev := norm_sub_norm_le (1 : ℂ) (qc ^ 2 * (qc ^ 2) ^ j)
        rw [norm_one, norm_mul, norm_pow, norm_pow, norm_pow, hqc_norm] at hrev; linarith
    nlinarith
  refine ⟨Real.exp (q / (1 - q ^ 2)) ^ 3 / TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) ^ 3,
    by positivity, fun n ↦ ?_⟩
  rw [norm_div, norm_pow, norm_pow]
  exact div_le_div₀ (by positivity) (pow_le_pow_left₀ (norm_nonneg _) (hnum n) 3)
    (by positivity) (pow_le_pow_left₀ hden_pos.le (hden_ge n) 3)

/-- Super-exponential decay `B ^ n * q ^ (c * n ^ 2) → 0` as `n → ∞` for `0 < c`, `q ∈ (0, 1)`,
and `0 ≤ B`. -/
theorem qGen_tendsto_pow_mul_rpow_sq_zero {c : ℕ} (hc : 0 < c) {q B : ℝ} (hq0 : 0 < q)
    (hq1 : q < 1) (hB : 0 ≤ B) :
    Tendsto (fun n : ℕ ↦ B ^ n * q ^ (c * n ^ 2)) atTop (nhds 0) := by
  let B' : ℝ := max 1 B
  have hqc_nonneg : 0 ≤ q ^ c := by positivity
  have hqc_lt : q ^ c < 1 := pow_lt_one₀ hq0.le hq1 hc.ne'
  have htend : Tendsto (fun n : ℕ ↦ B' * (q ^ c) ^ n) atTop (nhds 0) := by
    simpa using (tendsto_const_nhds (x := B')).mul
      (tendsto_pow_atTop_nhds_zero_of_lt_one hqc_nonneg hqc_lt)
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp htend (1 / 2) (by norm_num)
  have hev : ∀ n : ℕ, N₀ ≤ n → B ^ n * q ^ (c * n ^ 2) ≤ (1 / 2 : ℝ) ^ n := by
    intro n hn
    have hd := hN₀ n hn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hd
    have hexp : B' ^ n * q ^ (c * n ^ 2) = (B' * (q ^ c) ^ n) ^ n := by
      rw [mul_pow, ← pow_mul, ← pow_mul, ← sq]
    calc B ^ n * q ^ (c * n ^ 2)
        ≤ B' ^ n * q ^ (c * n ^ 2) :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hB (le_max_right 1 B) n) (by positivity)
      _ = (B' * (q ^ c) ^ n) ^ n := hexp
      _ ≤ (1 / 2 : ℝ) ^ n := pow_le_pow_left₀ (by positivity) hd.le n
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ by positivity) ?_
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1))
  filter_upwards [eventually_ge_atTop N₀] with n hn using hev n hn

/-- Summability of `n ↦ B ^ n * q ^ (c * n ^ 2)` for `0 < c`, `q ∈ (0, 1)`, and `0 ≤ B`. -/
theorem qGen_summable_pow_mul_rpow_sq {c : ℕ} (hc : 0 < c) {q B : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hB : 0 ≤ B) : Summable (fun n : ℕ ↦ B ^ n * q ^ (c * n ^ 2)) := by
  let B' : ℝ := max 1 B
  have hqc_nonneg : 0 ≤ q ^ c := by positivity
  have hqc_lt : q ^ c < 1 := pow_lt_one₀ hq0.le hq1 hc.ne'
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp (by
    simpa using (tendsto_const_nhds (x := B')).mul
      (tendsto_pow_atTop_nhds_zero_of_lt_one hqc_nonneg hqc_lt) :
    Tendsto (fun n : ℕ ↦ B' * (q ^ c) ^ n) atTop (nhds 0)) (1 / 2) (by norm_num)
  rw [← summable_nat_add_iff N₀]
  have hgeom : Summable (fun n : ℕ ↦ (1 / 2 : ℝ) ^ (n + N₀)) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).comp_injective
      (add_left_injective N₀)
  refine hgeom.of_nonneg_of_le (fun _ ↦ by positivity) fun n ↦ ?_
  have hd := hN₀ (n + N₀) (Nat.le_add_left N₀ n)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hd
  have hexp : B' ^ (n + N₀) * q ^ (c * (n + N₀) ^ 2) = (B' * (q ^ c) ^ (n + N₀)) ^ (n + N₀) := by
    rw [mul_pow, ← pow_mul, ← pow_mul, ← sq]
  calc B ^ (n + N₀) * q ^ (c * (n + N₀) ^ 2)
      ≤ B' ^ (n + N₀) * q ^ (c * (n + N₀) ^ 2) :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hB (le_max_right 1 B) _) (by positivity)
    _ = (B' * (q ^ c) ^ (n + N₀)) ^ (n + N₀) := hexp
    _ ≤ (1 / 2 : ℝ) ^ (n + N₀) := pow_le_pow_left₀ (by positivity) hd.le _

/-- Holomorphy of finite $q$-Pochhammer products `q ↦ (a q; b q)_n` on `U` when `a` and `b` are
holomorphic on `U`. -/
theorem qGen_differentiableOn_qPochhammer {U : Set ℂ} {a b : ℂ → ℂ}
    (ha : DifferentiableOn ℂ a U) (hb : DifferentiableOn ℂ b U) (n : ℕ) :
    DifferentiableOn ℂ (fun q ↦ TauCeti.qPochhammer (a q) (b q) n) U := by
  induction n with
  | zero => simp [differentiableOn_const]
  | succ n ih =>
    simp only [TauCeti.qPochhammer_succ]
    exact ih.mul ((differentiableOn_const 1).sub (ha.mul (hb.pow n)))

/-- Holomorphy and pointwise summability of `∑' n, f n q` on the punctured open unit disk
`{q : ℂ | 0 < ‖q‖ ∧ ‖q‖ < 1}` from termwise holomorphy and summable sub-annulus bounds. -/
theorem qGen_differentiableOn_tsum_puncturedUnitDisk {f : ℕ → ℂ → ℂ}
    (hf_diff : ∀ n : ℕ, DifferentiableOn ℂ (f n) {q : ℂ | 0 < ‖q‖ ∧ ‖q‖ < 1})
    (hf_bound : ∀ {r : ℝ}, 0 < r → r < 1 →
      ∃ M : ℕ → ℝ, Summable M ∧ ∀ (n : ℕ) {q : ℂ}, 0 < ‖q‖ → ‖q‖ ≤ r → ‖f n q‖ ≤ M n) :
    DifferentiableOn ℂ (fun q : ℂ ↦ ∑' n : ℕ, f n q) {q : ℂ | 0 < ‖q‖ ∧ ‖q‖ < 1} ∧
      ∀ {q : ℂ}, 0 < ‖q‖ → ‖q‖ < 1 → Summable (fun n : ℕ ↦ f n q) := by
  constructor
  · intro q₀ hq₀
    let r : ℝ := (‖q₀‖ + 1) / 2
    have hr0 : 0 < r := by dsimp only [r]; linarith [hq₀.1]
    have hr1 : r < 1 := by dsimp only [r]; linarith [hq₀.2]
    obtain ⟨M, hM, hbound⟩ := hf_bound hr0 hr1
    let Ur : Set ℂ := {q : ℂ | 0 < ‖q‖ ∧ ‖q‖ < r}
    have hUr_open : IsOpen Ur :=
      (isOpen_lt continuous_const continuous_norm).inter
        (isOpen_lt continuous_norm continuous_const)
    have hq₀_Ur : q₀ ∈ Ur := ⟨hq₀.1, by dsimp only [r]; linarith [hq₀.2]⟩
    have hUr_sub : Ur ⊆ {q : ℂ | 0 < ‖q‖ ∧ ‖q‖ < 1} := fun q hq ↦ ⟨hq.1, hq.2.trans hr1⟩
    have hdiff_Ur : DifferentiableOn ℂ (fun q : ℂ ↦ ∑' n : ℕ, f n q) Ur :=
      Complex.differentiableOn_tsum_of_summable_norm hM
        (fun n ↦ (hf_diff n).mono hUr_sub) hUr_open fun n q hq ↦ hbound n hq.1 hq.2.le
    exact (hdiff_Ur.differentiableAt (hUr_open.mem_nhds hq₀_Ur)).differentiableWithinAt
  · intro q hq0 hq1
    obtain ⟨M, hM, hbound⟩ := hf_bound hq0 hq1
    exact Summable.of_norm_bounded hM fun n ↦ hbound n hq0 le_rfl

end NormBoundsAndAnalyticity

end Papers.arxiv_2509_05897
