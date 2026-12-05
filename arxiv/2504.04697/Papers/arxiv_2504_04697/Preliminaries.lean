module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John M. Campbell, "Extensions of the
   truncated pentagonal number theorem", arXiv:2504.04697, https://arxiv.org/abs/2504.04697v1.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.QSeries.TruncatedPentagonal

import PaperLib.Analysis.QCalculus.QGauss

/-!
# Section 1: Preliminaries on Pentagonal Number Theorem Truncations

Formalization of Section 1 (`Introduction`) of John M. Campbell, *Extensions of the truncated
pentagonal number theorem*, arXiv:2504.04697, under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2504_04697.sum_euler_pentagonal_partial`: finite telescoping identity rewriting
  $\sum_{n = 0}^m (-1)^n q^{n (3 n + 1) / 2} (q^{-n} + q^{2 n + 1})$ as
  $1 + (-1)^m q^{(m + 1) (3 m + 2) / 2}$ over any field `K` with $q \ne 0$.
* `Papers.arxiv_2504_04697.hasSum_euler_pentagonal_equiv`,
  `Papers.arxiv_2504_04697.euler_pentagonal_equiv`: Euler's pentagonal number theorem in
  $\sum_{n = 0}^\infty (-1)^n q^{n (3 n + 1) / 2} (1 - q^{2 n + 1}) = (q; q)_\infty$ form.
* `Papers.arxiv_2504_04697.hasSum_euler_pentagonal_display`,
  `Papers.arxiv_2504_04697.euler_pentagonal_display`: Euler's pentagonal number theorem in
  $(q; q)_\infty = 1 + \sum_{n = 1}^\infty (-1)^n q^{n (3 n + 1) / 2} (1 + q^{-n})$ form.
* `Papers.arxiv_2504_04697.andrews_merca_identity`: the Andrews--Merca truncated pentagonal
  number theorem.
* `Papers.arxiv_2504_04697.kolitsch_identity`, `Papers.arxiv_2504_04697.yao_identity`:
  the Kolitsch and Yao $m$-parameter generalizations for positive integers $k, m \ge 1$.
* `Papers.arxiv_2504_04697.schlosser_zhou_identity`: the Schlosser--Zhou complex-parameter
  extension over $\mathbb{C}$.
* `Papers.arxiv_2504_04697.xia_yee_zhao_identity`: the $m = 2$ Xia--Yee--Zhao truncation
  identity.

## Source correspondence

Corresponds to Section 1 (`lines 58--140` of `main.tex`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2504_04697

/-! ### Helper Lemmas -/

private lemma even_mul_three_mul_add_one (n : ℕ) : 2 ∣ n * (3 * n + 1) := by
  rcases Nat.even_or_odd n with ⟨t, rfl⟩ | ⟨t, rfl⟩
  · exact ⟨t * (3 * (t + t) + 1), by ring⟩
  · exact ⟨(2 * t + 1) * (3 * t + 2), by ring⟩

private lemma pentagonal_exp_pred (n : ℕ) :
    (n + 1) * (3 * (n + 1) + 1) / 2 = (n + 1) * (3 * n + 2) / 2 + (n + 1) := by
  have hdvd : 2 ∣ (n + 1) * (3 * n + 2) := by
    rcases Nat.even_or_odd n with ⟨t, rfl⟩ | ⟨t, rfl⟩
    · exact ⟨(t + t + 1) * (3 * t + 1), by ring⟩
    · exact ⟨(t + 1) * (3 * (2 * t + 1) + 2), by ring⟩
  rcases hdvd with ⟨c, hc⟩
  have hc' : (n + 1) * (3 * (n + 1) + 1) = 2 * (c + (n + 1)) := by linarith
  rw [hc, hc', Nat.mul_div_right _ two_pos, Nat.mul_div_right _ two_pos]

private lemma pentagonal_exp_succ (n : ℕ) :
    n * (3 * n + 1) / 2 + (2 * n + 1) = (n + 1) * (3 * n + 2) / 2 := by
  rcases even_mul_three_mul_add_one n with ⟨c, hc⟩
  have hc' : (n + 1) * (3 * n + 2) = 2 * (c + (2 * n + 1)) := by linarith
  rw [hc, hc', Nat.mul_div_right _ two_pos, Nat.mul_div_right _ two_pos]

private lemma two_mul_choose_two (k : ℕ) : 2 * k.choose 2 = k * (k - 1) := by
  rw [Nat.choose_two_right]
  exact Nat.mul_div_cancel' (Nat.even_mul_pred_self k).two_dvd

private lemma three_choose_two_add_two_mul (j : ℕ) :
    3 * j.choose 2 + 2 * j = j * (3 * j + 1) / 2 := by
  have h2 : 2 * j.choose 2 = j * (j - 1) := two_mul_choose_two j
  cases j with
  | zero => simp
  | succ j =>
    rw [Nat.add_sub_cancel] at h2
    have hmul : j.succ * (3 * j.succ + 1) = 2 * (3 * j.succ.choose 2 + 2 * j.succ) := by
      change (j + 1) * (3 * (j + 1) + 1) = 2 * (3 * (j + 1).choose 2 + 2 * (j + 1))
      linarith
    rw [hmul, Nat.mul_div_right _ two_pos]

private lemma yao_exp_eq (j : ℕ) {m : ℕ} (hm : 1 ≤ m) :
    3 * j.choose 2 + j + m * j = j * (3 * j + 2 * m - 1) / 2 := by
  obtain ⟨m', rfl⟩ := Nat.exists_eq_add_of_le' hm
  have h2 : 2 * j.choose 2 = j * (j - 1) := two_mul_choose_two j
  cases j with
  | zero => simp
  | succ j =>
    rw [Nat.add_sub_cancel] at h2
    have hsub : 3 * (j + 1) + 2 * (m' + 1) - 1 = 3 * (j + 1) + 2 * m' + 1 := by omega
    have hmul : (j + 1) * (3 * (j + 1) + 2 * m' + 1) =
        2 * (3 * (j + 1).choose 2 + (j + 1) + (m' + 1) * (j + 1)) := by linarith
    rw [hsub, hmul, Nat.mul_div_right _ two_pos]

private lemma truncatedPentagonalTerm_one_self {𝕜 : Type*} [NormedField 𝕜] {q : 𝕜}
    (hq : ‖q‖ < 1) (j : ℕ) :
    QSeries.truncatedPentagonalTerm 1 q q j =
      (-1 : 𝕜) ^ j * q ^ (j * (3 * j + 1) / 2) * (1 - q ^ (2 * j + 1)) := by
  rw [QSeries.truncatedPentagonalTerm_def, QSeries.pentagonalTruncPoly_one, one_mul]
  have hq_ne : TauCeti.qPochhammer q q j ≠ 0 :=
    QCalculus.qPochhammer_self_ne_zero_of_norm_lt_one hq j
  rw [div_self hq_ne, mul_one, ← pow_succ' q (2 * j), mul_assoc ((-1 : 𝕜) ^ j),
    ← pow_add q _ j, show (2 * 1 + 1) * j.choose 2 + j + j = 3 * j.choose 2 + 2 * j by ring,
    three_choose_two_add_two_mul]

private lemma qPochhammer_div_qPochhammerInf_eq {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    {q : 𝕜} (hq : ‖q‖ < 1) {m : ℕ} (hm : 1 ≤ m) (a : ℕ) :
    TauCeti.qPochhammer (q ^ m) q a /
        (TauCeti.qPochhammer q q a * TauCeti.qPochhammerInf (q ^ m) q) =
      TauCeti.qPochhammer (q ^ (a + 1)) q (m - 1) / TauCeti.qPochhammerInf q q := by
  obtain ⟨m', rfl⟩ := Nat.exists_eq_add_of_le' hm
  rw [Nat.add_sub_cancel]
  have hinf_q : TauCeti.qPochhammerInf q q ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hq
  have hqm_norm : ‖q ^ (m' + 1)‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (Nat.succ_ne_zero m')
  have hinf_qm : TauCeti.qPochhammerInf (q ^ (m' + 1)) q ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hqm_norm
  have hqa : TauCeti.qPochhammer q q a ≠ 0 :=
    QCalculus.qPochhammer_self_ne_zero_of_norm_lt_one hq a
  have hqm' : TauCeti.qPochhammer q q m' ≠ 0 :=
    QCalculus.qPochhammer_self_ne_zero_of_norm_lt_one hq m'
  have hfac_inf : TauCeti.qPochhammerInf q q =
      TauCeti.qPochhammer q q m' * TauCeti.qPochhammerInf (q ^ (m' + 1)) q := by
    simpa only [← pow_succ'] using TauCeti.qPochhammerInf_eq_qPochhammer_mul hq q m'
  have hadd1 : TauCeti.qPochhammer q q (a + m') =
      TauCeti.qPochhammer q q a * TauCeti.qPochhammer (q ^ (a + 1)) q m' := by
    simpa only [← pow_succ'] using TauCeti.qPochhammer_add q q a m'
  have hadd2 : TauCeti.qPochhammer q q (m' + a) =
      TauCeti.qPochhammer q q m' * TauCeti.qPochhammer (q ^ (m' + 1)) q a := by
    simpa only [← pow_succ'] using TauCeti.qPochhammer_add q q m' a
  have hcomm : TauCeti.qPochhammer q q a * TauCeti.qPochhammer (q ^ (a + 1)) q m' =
      TauCeti.qPochhammer q q m' * TauCeti.qPochhammer (q ^ (m' + 1)) q a := by
    rw [← hadd1, ← hadd2, add_comm]
  calc TauCeti.qPochhammer (q ^ (m' + 1)) q a /
          (TauCeti.qPochhammer q q a * TauCeti.qPochhammerInf (q ^ (m' + 1)) q)
      = (TauCeti.qPochhammer q q m' * TauCeti.qPochhammer (q ^ (m' + 1)) q a) /
          (TauCeti.qPochhammer q q m' *
            (TauCeti.qPochhammer q q a * TauCeti.qPochhammerInf (q ^ (m' + 1)) q)) :=
        (mul_div_mul_left _ _ hqm').symm
    _ = (TauCeti.qPochhammer q q a * TauCeti.qPochhammer (q ^ (a + 1)) q m') /
          (TauCeti.qPochhammer q q a *
            (TauCeti.qPochhammer q q m' * TauCeti.qPochhammerInf (q ^ (m' + 1)) q)) := by
        rw [hcomm]; ring
    _ = TauCeti.qPochhammer (q ^ (a + 1)) q m' /
          (TauCeti.qPochhammer q q m' * TauCeti.qPochhammerInf (q ^ (m' + 1)) q) :=
        mul_div_mul_left _ _ hqa
    _ = TauCeti.qPochhammer (q ^ (a + 1)) q m' / TauCeti.qPochhammerInf q q := by
        rw [← hfac_inf]

/-! ### Euler's Pentagonal Number Theorem -/

/-- Finite telescoping identity rewriting the partial sum of
$(-1)^n q^{n (3 n + 1) / 2} (q^{-n} + q^{2 n + 1})$ over `Finset.range (m + 1)` as
$1 + (-1)^m q^{(m + 1) (3 m + 2) / 2}$ over any field `K` with $q \ne 0$. -/
theorem sum_euler_pentagonal_partial {K : Type*} [Field K] {q : K} (hq0 : q ≠ 0) (m : ℕ) :
    (∑ n ∈ Finset.range (m + 1),
        (-1 : K) ^ n * q ^ (n * (3 * n + 1) / 2) * (q ^ (-(n : ℤ)) + q ^ (2 * n + 1))) =
      1 + (-1 : K) ^ m * q ^ ((m + 1) * (3 * m + 2) / 2) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    have hpow1 : q ^ ((m + 1) * (3 * (m + 1) + 1) / 2) * q ^ (-((m + 1 : ℕ) : ℤ)) =
        q ^ ((m + 1) * (3 * m + 2) / 2) := by
      rw [pentagonal_exp_pred m, pow_add, zpow_neg, zpow_natCast, mul_assoc,
        mul_inv_cancel₀ (pow_ne_zero (m + 1) hq0), mul_one]
    have hpow2 : q ^ ((m + 1) * (3 * (m + 1) + 1) / 2) * q ^ (2 * (m + 1) + 1) =
        q ^ ((m + 1 + 1) * (3 * (m + 1) + 2) / 2) := by
      rw [← pow_add, pentagonal_exp_succ (m + 1)]
    rw [mul_add ((-1 : K) ^ (m + 1) * q ^ ((m + 1) * (3 * (m + 1) + 1) / 2)),
      mul_assoc ((-1 : K) ^ (m + 1)), mul_assoc ((-1 : K) ^ (m + 1)), hpow1, hpow2,
      pow_succ (-1 : K) m]
    ring

/-- Euler's pentagonal number theorem (`HasSum` form) in the equivalent form
$\sum_{n = 0}^\infty (-1)^n q^{n (3 n + 1) / 2} (1 - q^{2 n + 1}) = (q; q)_\infty$
over any complete normed field `𝕜` with $\lVert q \rVert < 1$. -/
theorem hasSum_euler_pentagonal_equiv {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    {q : 𝕜} (hq : ‖q‖ < 1) :
    HasSum (fun n : ℕ ↦ (-1 : 𝕜) ^ n * q ^ (n * (3 * n + 1) / 2) * (1 - q ^ (2 * n + 1)))
      (TauCeti.qPochhammerInf q q) := by
  have h := QSeries.hasSum_truncatedPentagonalTerm (r := 1) le_rfl q hq
  exact h.congr_fun fun n ↦ (truncatedPentagonalTerm_one_self hq n).symm

/-- Euler's pentagonal number theorem in the form
$(q; q)_\infty = \sum_{n = 0}^\infty (-1)^n q^{n (3 n + 1) / 2} (1 - q^{2 n + 1})$
over any complete normed field `𝕜` with $\lVert q \rVert < 1$. -/
theorem euler_pentagonal_equiv {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    {q : 𝕜} (hq : ‖q‖ < 1) :
    TauCeti.qPochhammerInf q q =
      ∑' n : ℕ, (-1 : 𝕜) ^ n * q ^ (n * (3 * n + 1) / 2) * (1 - q ^ (2 * n + 1)) :=
  (hasSum_euler_pentagonal_equiv hq).tsum_eq.symm

/-- Euler's pentagonal number theorem (`HasSum` form) in the series form
$\sum_{n = 1}^\infty (-1)^n q^{n (3 n + 1) / 2} (1 + q^{-n}) = (q; q)_\infty - 1$
over any complete normed field `𝕜` with $\lVert q \rVert < 1$. -/
theorem hasSum_euler_pentagonal_display {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    {q : 𝕜} (hq : ‖q‖ < 1) :
    HasSum
      (fun n : ℕ ↦
        (-1 : 𝕜) ^ (n + 1) * q ^ ((n + 1) * (3 * (n + 1) + 1) / 2) *
          (1 + q ^ (-((n + 1 : ℕ) : ℤ))))
      (TauCeti.qPochhammerInf q q - 1) := by
  by_cases hq0 : q = 0
  · subst hq0
    rw [TauCeti.qPochhammerInf_zero_right, sub_zero, sub_self]
    refine hasSum_zero.congr_fun fun n ↦ ?_
    have hpos : (n + 1) * (3 * (n + 1) + 1) / 2 ≠ 0 := by
      have : 4 ≤ (n + 1) * (3 * (n + 1) + 1) := by nlinarith
      omega
    rw [zero_pow hpos, mul_zero, zero_mul]
  · let f : ℕ → 𝕜 := fun n ↦
      (-1 : 𝕜) ^ (n + 1) * q ^ ((n + 1) * (3 * (n + 1) + 1) / 2) *
        (1 + q ^ (-((n + 1 : ℕ) : ℤ)))
    let g : ℕ → 𝕜 := fun n ↦
      (-1 : 𝕜) ^ n * q ^ (n * (3 * n + 1) / 2) * (1 + q ^ (-(n : ℤ)))
    let h : ℕ → 𝕜 := fun n ↦
      (-1 : 𝕜) ^ n * q ^ (n * (3 * n + 1) / 2) * (1 - q ^ (2 * n + 1))
    have hf_split : ∀ n : ℕ, f n =
        (-1 : 𝕜) ^ (n + 1) * q ^ ((n + 1) * (3 * (n + 1) + 1) / 2) +
          (-1 : 𝕜) ^ (n + 1) * q ^ ((n + 1) * (3 * n + 2) / 2) := fun n ↦ by
      have hqinv : q ^ ((n + 1) * (3 * (n + 1) + 1) / 2) * q ^ (-((n + 1 : ℕ) : ℤ)) =
          q ^ ((n + 1) * (3 * n + 2) / 2) := by
        rw [pentagonal_exp_pred n, pow_add, zpow_neg, zpow_natCast, mul_assoc,
          mul_inv_cancel₀ (pow_ne_zero (n + 1) hq0), mul_one]
      dsimp only [f]
      rw [mul_add, mul_one, mul_assoc ((-1 : 𝕜) ^ (n + 1)), hqinv]
    have hnorm : Summable fun n : ℕ ↦ ‖f n‖ := by
      refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
        ((summable_geometric_of_lt_one (norm_nonneg q) hq).mul_left 2)
      rw [hf_split n]
      have hle1 : ‖(-1 : 𝕜) ^ (n + 1) * q ^ ((n + 1) * (3 * (n + 1) + 1) / 2)‖ ≤ ‖q‖ ^ n := by
        rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_pow]
        refine pow_le_pow_of_le_one (norm_nonneg q) hq.le ?_
        have : 2 * n ≤ (n + 1) * (3 * (n + 1) + 1) := by nlinarith
        omega
      have hle2 : ‖(-1 : 𝕜) ^ (n + 1) * q ^ ((n + 1) * (3 * n + 2) / 2)‖ ≤ ‖q‖ ^ n := by
        rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_pow]
        refine pow_le_pow_of_le_one (norm_nonneg q) hq.le ?_
        have : 2 * n ≤ (n + 1) * (3 * n + 2) := by nlinarith
        omega
      linarith [norm_add_le
        ((-1 : 𝕜) ^ (n + 1) * q ^ ((n + 1) * (3 * (n + 1) + 1) / 2))
        ((-1 : 𝕜) ^ (n + 1) * q ^ ((n + 1) * (3 * n + 2) / 2))]
    rw [hasSum_iff_tendsto_nat_of_summable_norm hnorm, ← Filter.tendsto_add_atTop_iff_nat 1]
    have hsum_id : ∀ m : ℕ, (∑ n ∈ Finset.range (m + 1), f n) =
        (∑ j ∈ Finset.range (m + 2), h j) - 1 +
          (-1 : 𝕜) ^ (m + 1) * q ^ ((m + 2) * (3 * (m + 1) + 2) / 2) := fun m ↦ by
      have hg_split : ∀ j : ℕ, g j = h j +
          (-1 : 𝕜) ^ j * q ^ (j * (3 * j + 1) / 2) * (q ^ (-(j : ℤ)) + q ^ (2 * j + 1)) :=
        fun j ↦ by dsimp only [g, h]; ring
      have hsum_g : (∑ j ∈ Finset.range (m + 2), g j) =
          (∑ j ∈ Finset.range (m + 2), h j) +
            (1 + (-1 : 𝕜) ^ (m + 1) * q ^ ((m + 2) * (3 * (m + 1) + 2) / 2)) := by
        rw [Finset.sum_congr rfl fun j _ ↦ hg_split j, Finset.sum_add_distrib,
          sum_euler_pentagonal_partial hq0 (m + 1)]
      have hg_shift : (∑ j ∈ Finset.range (m + 2), g j) =
          (∑ n ∈ Finset.range (m + 1), f n) + 2 := by
        rw [Finset.sum_range_succ' g (m + 1)]
        have hg0 : g 0 = 2 := by
          dsimp only [g]
          norm_num
        rw [hg0]
      linear_combination hsum_g - hg_shift
    have hlim1 : Filter.Tendsto (fun m : ℕ ↦ (∑ j ∈ Finset.range (m + 2), h j) - 1) Filter.atTop
        (nhds (TauCeti.qPochhammerInf q q - 1)) :=
      ((hasSum_euler_pentagonal_equiv hq).tendsto_sum_nat.comp
        (Filter.tendsto_add_atTop_nat 2)).sub_const 1
    have hlim2 : Filter.Tendsto
        (fun m : ℕ ↦ (-1 : 𝕜) ^ (m + 1) * q ^ ((m + 2) * (3 * (m + 1) + 2) / 2))
        Filter.atTop (nhds 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun m ↦ ?_)
        (tendsto_pow_atTop_nhds_zero_of_norm_lt_one (x := ‖q‖)
          (by simpa only [Real.norm_eq_abs, abs_norm] using hq))
      rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_pow]
      refine pow_le_pow_of_le_one (norm_nonneg q) hq.le ?_
      have : 2 * m ≤ (m + 2) * (3 * (m + 1) + 2) := by nlinarith
      omega
    simpa only [add_zero] using (hlim1.add hlim2).congr fun m ↦ (hsum_id m).symm

/-- Euler's pentagonal number theorem in the form
$(q; q)_\infty = 1 + \sum_{n = 1}^\infty (-1)^n q^{n (3 n + 1) / 2} (1 + q^{-n})$
over any complete normed field `𝕜` with $\lVert q \rVert < 1$. -/
theorem euler_pentagonal_display {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    {q : 𝕜} (hq : ‖q‖ < 1) :
    TauCeti.qPochhammerInf q q =
      1 + ∑' n : ℕ,
        (-1 : 𝕜) ^ (n + 1) * q ^ ((n + 1) * (3 * (n + 1) + 1) / 2) *
          (1 + q ^ (-((n + 1 : ℕ) : ℤ))) :=
  eq_add_of_sub_eq' (hasSum_euler_pentagonal_display hq).tsum_eq.symm

/-! ### Truncated Pentagonal Identities from the Literature -/

/-- The Andrews--Merca truncated pentagonal number theorem: for $\lVert q \rVert < 1$ and
$1 \le k$,
$(q; q)_\infty^{-1} \sum_{j = 0}^{k - 1} (-1)^j q^{j (3 j + 1) / 2} (1 - q^{2 j + 1}) =
1 + (-1)^{k - 1} \sum_{n = 1}^\infty \frac{q^{\binom{k}{2} + (k + 1) n}}{(q; q)_n}
\binom{n - 1}{k - 1}_q$. -/
theorem andrews_merca_identity {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    {q : 𝕜} (hq : ‖q‖ < 1) {k : ℕ} (hk : 1 ≤ k) :
    (TauCeti.qPochhammerInf q q)⁻¹ *
        ∑ j ∈ Finset.range k, (-1 : 𝕜) ^ j * q ^ (j * (3 * j + 1) / 2) * (1 - q ^ (2 * j + 1)) =
      1 + (-1 : 𝕜) ^ (k - 1) * ∑' n : ℕ,
        (if n = 0 then 0
        else q ^ (k.choose 2 + (k + 1) * n) / TauCeti.qPochhammer q q n *
          QAnalogue.qBinom q (n - 1) (k - 1)) := by
  have ht : ‖q * q ^ (1 * k)‖ < 1 := by
    rw [one_mul, ← pow_succ', norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (Nat.succ_ne_zero k)
  have hinf : TauCeti.qPochhammerInf q q ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hq
  have h := QSeries.inv_qPochhammerInf_mul_sum_truncatedPentagonalTerm 1 hk hq ht hinf
  rw [Finset.sum_congr rfl fun j _ ↦ truncatedPentagonalTerm_one_self hq j] at h
  rw [h]
  congr 2
  refine tsum_congr fun n ↦ ?_
  rw [QSeries.truncatedPentagonalRhsTerm_def]
  split_ifs with h0
  · rfl
  · rw [← pow_add, show k.choose 2 + 1 * k * n + n = k.choose 2 + (k + 1) * n by ring]

/-- Kolitsch's generalization of the Andrews--Merca identity: for $\lVert q \rVert < 1$, $1 \le k$,
and $1 \le m$,
$\frac{(q^{k + 1}; q)_{m - 1}}{(q; q)_\infty} \sum_{j = 0}^{k - 1} (-1)^j
q^{(k + m) j + \binom{j}{2}} (q^{j + 1}; q)_{k - j} =
1 + (-1)^{k - 1} \sum_{n = k}^\infty \frac{q^{\binom{k}{2} + (k + m) n}}{(q; q)_n}
\binom{n - 1}{k - 1}_q$. -/
theorem kolitsch_identity {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    {q : 𝕜} (hq : ‖q‖ < 1) {k m : ℕ} (hk : 1 ≤ k) (hm : 1 ≤ m) :
    TauCeti.qPochhammer (q ^ (k + 1)) q (m - 1) / TauCeti.qPochhammerInf q q *
        ∑ j ∈ Finset.range k,
          (-1 : 𝕜) ^ j * q ^ ((k + m) * j + j.choose 2) *
            TauCeti.qPochhammer (q ^ (j + 1)) q (k - j) =
      1 + (-1 : 𝕜) ^ (k - 1) * ∑' n : ℕ,
        (if n < k then 0
        else q ^ (k.choose 2 + (k + m) * n) / TauCeti.qPochhammer q q n *
          QAnalogue.qBinom q (n - 1) (k - 1)) := by
  have ht : ‖q ^ m * q ^ (1 * k)‖ < 1 := by
    rw [one_mul, ← pow_add, norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by omega)
  have hqm : ‖q ^ m‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by omega)
  have hinf : TauCeti.qPochhammerInf (q ^ m) q ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hqm
  have h := QSeries.inv_qPochhammerInf_mul_sum_truncatedPentagonalTerm
    1 (t := q ^ m) (q := q) hk hq ht hinf
  have hkol := QSeries.qPochhammer_mul_sum_kolitsch_eq_sum_truncatedPentagonalTerm
    (q ^ m) q k fun j _ ↦ QCalculus.qPochhammer_self_ne_zero_of_norm_lt_one hq j
  rw [← hkol] at h
  have hrhs : (∑' n : ℕ, QSeries.truncatedPentagonalRhsTerm 1 (q ^ m) q k n) =
      ∑' n : ℕ, (if n < k then 0
        else q ^ (k.choose 2 + (k + m) * n) / TauCeti.qPochhammer q q n *
          QAnalogue.qBinom q (n - 1) (k - 1)) := by
    refine tsum_congr fun n ↦ ?_
    rw [QSeries.truncatedPentagonalRhsTerm_def]
    split_ifs with h0 hnk hnk
    · rfl
    · omega
    · rw [QAnalogue.qBinom_eq_zero_of_lt q (by omega), mul_zero]
    · rw [← pow_mul, ← pow_add,
        show k.choose 2 + 1 * k * n + m * n = k.choose 2 + (k + m) * n by ring]
  have hlhs : (TauCeti.qPochhammerInf (q ^ m) q)⁻¹ *
        (TauCeti.qPochhammer (q ^ m) q k *
          ∑ j ∈ Finset.range k,
            (-1 : 𝕜) ^ j * q ^ (k * j + j.choose 2) * (q ^ m) ^ j / TauCeti.qPochhammer q q j) =
      TauCeti.qPochhammer (q ^ (k + 1)) q (m - 1) / TauCeti.qPochhammerInf q q *
        ∑ j ∈ Finset.range k,
          (-1 : 𝕜) ^ j * q ^ ((k + m) * j + j.choose 2) *
            TauCeti.qPochhammer (q ^ (j + 1)) q (k - j) := by
    have hfac_k : TauCeti.qPochhammer (q ^ m) q k /
        (TauCeti.qPochhammer q q k * TauCeti.qPochhammerInf (q ^ m) q) =
        TauCeti.qPochhammer (q ^ (k + 1)) q (m - 1) / TauCeti.qPochhammerInf q q :=
      qPochhammer_div_qPochhammerInf_eq hq hm k
    have hqk : TauCeti.qPochhammer q q k ≠ 0 :=
      QCalculus.qPochhammer_self_ne_zero_of_norm_lt_one hq k
    rw [← mul_assoc, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjk : j < k := Finset.mem_range.mp hj
    have hqj : TauCeti.qPochhammer q q j ≠ 0 :=
      QCalculus.qPochhammer_self_ne_zero_of_norm_lt_one hq j
    have hadd : TauCeti.qPochhammer q q k =
        TauCeti.qPochhammer q q j * TauCeti.qPochhammer (q ^ (j + 1)) q (k - j) := by
      have hsub : j + (k - j) = k := by omega
      nth_rw 1 [← hsub]
      simpa only [← pow_succ'] using TauCeti.qPochhammer_add q q j (k - j)
    have hqkj : TauCeti.qPochhammer (q ^ (j + 1)) q (k - j) ≠ 0 :=
      right_ne_zero_of_mul (hadd ▸ hqk)
    have hterm : TauCeti.qPochhammer (q ^ (j + 1)) q (k - j) / TauCeti.qPochhammer q q k =
        (TauCeti.qPochhammer q q j)⁻¹ := by
      rw [hadd]
      field_simp [hqj, hqkj]
    have hpow : q ^ (k * j + j.choose 2) * (q ^ m) ^ j = q ^ ((k + m) * j + j.choose 2) := by
      rw [← pow_mul, ← pow_add, show k * j + j.choose 2 + m * j = (k + m) * j + j.choose 2 by ring]
    calc (TauCeti.qPochhammerInf (q ^ m) q)⁻¹ * TauCeti.qPochhammer (q ^ m) q k *
          ((-1 : 𝕜) ^ j * q ^ (k * j + j.choose 2) * (q ^ m) ^ j / TauCeti.qPochhammer q q j)
        = (TauCeti.qPochhammer (q ^ m) q k /
              (TauCeti.qPochhammer q q k * TauCeti.qPochhammerInf (q ^ m) q)) *
            ((-1 : 𝕜) ^ j * (q ^ (k * j + j.choose 2) * (q ^ m) ^ j)) *
            (TauCeti.qPochhammer q q k * (TauCeti.qPochhammer q q j)⁻¹) := by
          field_simp [hqk, hqj, hinf]
      _ = (TauCeti.qPochhammer (q ^ (k + 1)) q (m - 1) / TauCeti.qPochhammerInf q q) *
            ((-1 : 𝕜) ^ j * q ^ ((k + m) * j + j.choose 2) *
              TauCeti.qPochhammer (q ^ (j + 1)) q (k - j)) := by
          rw [hfac_k, hpow, ← hterm]
          field_simp [hqk, hqkj]
  rw [← hlhs, h, hrhs]

/-- Yao's equivalent $m$-parameter generalization of the Andrews--Merca identity: for
$\lVert q \rVert < 1$, $1 \le k$, and $1 \le m$,
$(q; q)_\infty^{-1} \sum_{j = 0}^{k - 1} (-1)^j q^{j (3 j + 2 m - 1) / 2}
(q^{j + 1}; q)_{m - 1} (1 - q^{2 j + m}) =
1 + (-1)^{k - 1} \sum_{n = k}^\infty \frac{q^{\binom{k}{2} + (k + m) n}}{(q; q)_n}
\binom{n - 1}{k - 1}_q$. -/
theorem yao_identity {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    {q : 𝕜} (hq : ‖q‖ < 1) {k m : ℕ} (hk : 1 ≤ k) (hm : 1 ≤ m) :
    (TauCeti.qPochhammerInf q q)⁻¹ *
        ∑ j ∈ Finset.range k,
          (-1 : 𝕜) ^ j * q ^ (j * (3 * j + 2 * m - 1) / 2) *
            TauCeti.qPochhammer (q ^ (j + 1)) q (m - 1) * (1 - q ^ (2 * j + m)) =
      1 + (-1 : 𝕜) ^ (k - 1) * ∑' n : ℕ,
        (if n < k then 0
        else q ^ (k.choose 2 + (k + m) * n) / TauCeti.qPochhammer q q n *
          QAnalogue.qBinom q (n - 1) (k - 1)) := by
  have ht : ‖q ^ m * q ^ (1 * k)‖ < 1 := by
    rw [one_mul, ← pow_add, norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by omega)
  have hqm : ‖q ^ m‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by omega)
  have hinf : TauCeti.qPochhammerInf (q ^ m) q ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hqm
  have h := QSeries.inv_qPochhammerInf_mul_sum_truncatedPentagonalTerm
    1 (t := q ^ m) (q := q) hk hq ht hinf
  have hrhs : (∑' n : ℕ, QSeries.truncatedPentagonalRhsTerm 1 (q ^ m) q k n) =
      ∑' n : ℕ, (if n < k then 0
        else q ^ (k.choose 2 + (k + m) * n) / TauCeti.qPochhammer q q n *
          QAnalogue.qBinom q (n - 1) (k - 1)) := by
    refine tsum_congr fun n ↦ ?_
    rw [QSeries.truncatedPentagonalRhsTerm_def]
    split_ifs with h0 hnk hnk
    · rfl
    · omega
    · rw [QAnalogue.qBinom_eq_zero_of_lt q (by omega), mul_zero]
    · rw [← pow_mul, ← pow_add,
        show k.choose 2 + 1 * k * n + m * n = k.choose 2 + (k + m) * n by ring]
  have hlhs : (TauCeti.qPochhammerInf (q ^ m) q)⁻¹ *
        ∑ j ∈ Finset.range k, QSeries.truncatedPentagonalTerm 1 (q ^ m) q j =
      (TauCeti.qPochhammerInf q q)⁻¹ *
        ∑ j ∈ Finset.range k,
          (-1 : 𝕜) ^ j * q ^ (j * (3 * j + 2 * m - 1) / 2) *
            TauCeti.qPochhammer (q ^ (j + 1)) q (m - 1) * (1 - q ^ (2 * j + m)) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [QSeries.truncatedPentagonalTerm_def, QSeries.pentagonalTruncPoly_one, one_mul]
    have hqj : TauCeti.qPochhammer q q j ≠ 0 :=
      QCalculus.qPochhammer_self_ne_zero_of_norm_lt_one hq j
    have hfac_j := qPochhammer_div_qPochhammerInf_eq hq hm j
    have hpow1 : q ^ ((2 * 1 + 1) * j.choose 2 + j) * (q ^ m) ^ j =
        q ^ (j * (3 * j + 2 * m - 1) / 2) := by
      rw [← pow_mul, ← pow_add,
        show (2 * 1 + 1) * j.choose 2 + j + m * j = 3 * j.choose 2 + j + m * j by ring,
        yao_exp_eq j hm]
    have hpow2 : q ^ m * q ^ (2 * j) = q ^ (2 * j + m) := by rw [← pow_add, add_comm]
    calc (TauCeti.qPochhammerInf (q ^ m) q)⁻¹ *
          ((-1 : 𝕜) ^ j * q ^ ((2 * 1 + 1) * j.choose 2 + j) * (q ^ m) ^ j *
            (TauCeti.qPochhammer (q ^ m) q j / TauCeti.qPochhammer q q j) *
            (1 - q ^ m * q ^ (2 * j)))
        = (TauCeti.qPochhammer (q ^ m) q j /
              (TauCeti.qPochhammer q q j * TauCeti.qPochhammerInf (q ^ m) q)) *
            ((-1 : 𝕜) ^ j * (q ^ ((2 * 1 + 1) * j.choose 2 + j) * (q ^ m) ^ j) *
              (1 - q ^ m * q ^ (2 * j))) := by
          field_simp [hqj, hinf]
      _ = (TauCeti.qPochhammerInf q q)⁻¹ *
            ((-1 : 𝕜) ^ j * q ^ (j * (3 * j + 2 * m - 1) / 2) *
              TauCeti.qPochhammer (q ^ (j + 1)) q (m - 1) * (1 - q ^ (2 * j + m))) := by
          rw [hfac_j, hpow1, hpow2]
          ring
  rw [← hlhs, h, hrhs]

/-- Schlosser--Zhou complex-parameter extension of Yao's truncated pentagonal identity over
$\mathbb{C}$: for $q \ne 0$, $\lVert q \rVert < 1$, $1 \le k$, $\lVert q^{k + m} \rVert < 1$, and
$(q^m; q)_\infty \ne 0$,
$(q; q)_\infty^{-1} \sum_{j = 0}^{k - 1} (-1)^j q^{j (3 j + 2 m - 1) / 2}
(q^{j + 1}; q)_{m - 1} (1 - q^{2 j + m}) =
1 + (-1)^{k - 1} \sum_{n = k}^\infty \frac{q^{\binom{k}{2} + (k + m) n}}{(q; q)_n}
\binom{n - 1}{k - 1}_q$. -/
theorem schlosser_zhou_identity {q : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1) {k : ℕ} (hk : 1 ≤ k)
    {m : ℂ} (hkm : ‖q ^ ((k : ℂ) + m)‖ < 1) (hinf : TauCeti.qPochhammerInf (q ^ m) q ≠ 0) :
    (TauCeti.qPochhammerInf q q)⁻¹ *
        ∑ j ∈ Finset.range k,
          (-1 : ℂ) ^ j * q ^ (((j : ℂ) * (3 * (j : ℂ) + 2 * m - 1)) / 2) *
            QCalculus.complexQPochhammer (q ^ (j + 1)) q (m - 1) * (1 - q ^ ((2 * j : ℂ) + m)) =
      1 + (-1 : ℂ) ^ (k - 1) * ∑' n : ℕ,
        (if n < k then 0
        else q ^ ((k.choose 2 : ℂ) + ((k : ℂ) + m) * (n : ℂ)) / TauCeti.qPochhammer q q n *
          QAnalogue.qBinom q (n - 1) (k - 1)) := by
  have hcpow_nat_mul : ∀ (z : ℂ) (n : ℕ), (q ^ z) ^ n = q ^ (z * (n : ℂ)) := by
    intro z n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, ih, Nat.cast_succ, mul_add, mul_one, Complex.cpow_add _ _ hq0]
  have ht : ‖q ^ m * q ^ (1 * k)‖ < 1 := by
    rwa [one_mul, ← Complex.cpow_natCast q k, ← Complex.cpow_add _ _ hq0, add_comm]
  have h := QSeries.inv_qPochhammerInf_mul_sum_truncatedPentagonalTerm
    1 (t := q ^ m) (q := q) hk hq ht hinf
  have hrhs : (∑' n : ℕ, QSeries.truncatedPentagonalRhsTerm 1 (q ^ m) q k n) =
      ∑' n : ℕ, (if n < k then 0
        else q ^ ((k.choose 2 : ℂ) + ((k : ℂ) + m) * (n : ℂ)) / TauCeti.qPochhammer q q n *
          QAnalogue.qBinom q (n - 1) (k - 1)) := by
    refine tsum_congr fun n ↦ ?_
    rw [QSeries.truncatedPentagonalRhsTerm_def]
    split_ifs with h0 hnk hnk
    · rfl
    · omega
    · rw [QAnalogue.qBinom_eq_zero_of_lt q (by omega), mul_zero]
    · rw [one_mul, hcpow_nat_mul m n, ← Complex.cpow_natCast q (k.choose 2 + k * n),
        ← Complex.cpow_add _ _ hq0]
      push_cast
      rw [show (k.choose 2 : ℂ) + (k : ℂ) * (n : ℂ) + m * (n : ℂ) =
          (k.choose 2 : ℂ) + ((k : ℂ) + m) * (n : ℂ) by ring]
  have hlhs : (TauCeti.qPochhammerInf (q ^ m) q)⁻¹ *
        ∑ j ∈ Finset.range k, QSeries.truncatedPentagonalTerm 1 (q ^ m) q j =
      (TauCeti.qPochhammerInf q q)⁻¹ *
        ∑ j ∈ Finset.range k,
          (-1 : ℂ) ^ j * q ^ (((j : ℂ) * (3 * (j : ℂ) + 2 * m - 1)) / 2) *
            QCalculus.complexQPochhammer (q ^ (j + 1)) q (m - 1) *
            (1 - q ^ ((2 * j : ℂ) + m)) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [QSeries.truncatedPentagonalTerm_def, QSeries.pentagonalTruncPoly_one, one_mul,
      QCalculus.complexQPochhammer_def]
    have hinf_q : TauCeti.qPochhammerInf q q ≠ 0 :=
      TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hq
    have hqj : TauCeti.qPochhammer q q j ≠ 0 :=
      QCalculus.qPochhammer_self_ne_zero_of_norm_lt_one hq j
    have hfac_q : TauCeti.qPochhammerInf q q =
        TauCeti.qPochhammer q q j * TauCeti.qPochhammerInf (q ^ (j + 1)) q := by
      simpa only [← pow_succ'] using TauCeti.qPochhammerInf_eq_qPochhammer_mul hq q j
    have hinf_j1 : TauCeti.qPochhammerInf (q ^ (j + 1)) q ≠ 0 :=
      right_ne_zero_of_mul (hfac_q ▸ hinf_q)
    have harg : q ^ (j + 1) * q ^ (m - 1) = q ^ m * q ^ j := by
      rw [← Complex.cpow_natCast q (j + 1), ← Complex.cpow_natCast q j,
        ← Complex.cpow_add _ _ hq0, ← Complex.cpow_add _ _ hq0]
      congr 1
      push_cast
      ring
    have hfac_m : TauCeti.qPochhammerInf (q ^ m) q =
        TauCeti.qPochhammer (q ^ m) q j * TauCeti.qPochhammerInf (q ^ m * q ^ j) q :=
      TauCeti.qPochhammerInf_eq_qPochhammer_mul hq (q ^ m) j
    have hqm_j : TauCeti.qPochhammer (q ^ m) q j ≠ 0 :=
      left_ne_zero_of_mul (hfac_m ▸ hinf)
    have hinf_mj : TauCeti.qPochhammerInf (q ^ m * q ^ j) q ≠ 0 :=
      right_ne_zero_of_mul (hfac_m ▸ hinf)
    have hpow1 : q ^ ((2 * 1 + 1) * j.choose 2 + j) * (q ^ m) ^ j =
        q ^ (((j : ℂ) * (3 * (j : ℂ) + 2 * m - 1)) / 2) := by
      rw [hcpow_nat_mul m j, ← Complex.cpow_natCast q ((2 * 1 + 1) * j.choose 2 + j),
        ← Complex.cpow_add _ _ hq0]
      congr 1
      have h2 : (2 * (j.choose 2 : ℂ)) = (j : ℂ) * ((j : ℂ) - 1) := by
        have hnat := two_mul_choose_two j
        have h1 : (j : ℂ) * ((j : ℂ) - 1) = ((j * (j - 1) : ℕ) : ℂ) := by
          cases j with
          | zero => simp
          | succ j => push_cast; ring
        rw [h1, ← hnat]
        push_cast
        ring
      push_cast
      linear_combination (3 / 2 : ℂ) * h2
    have hpow2 : q ^ m * q ^ (2 * j) = q ^ ((2 * j : ℂ) + m) := by
      rw [← Complex.cpow_natCast q (2 * j), ← Complex.cpow_add _ _ hq0]
      congr 1
      push_cast
      ring
    rw [harg, mul_assoc ((-1 : ℂ) ^ j), hpow1, hpow2]
    calc (TauCeti.qPochhammerInf (q ^ m) q)⁻¹ *
          ((-1 : ℂ) ^ j * q ^ (((j : ℂ) * (3 * (j : ℂ) + 2 * m - 1)) / 2) *
            (TauCeti.qPochhammer (q ^ m) q j / TauCeti.qPochhammer q q j) *
            (1 - q ^ ((2 * j : ℂ) + m)))
        = (TauCeti.qPochhammer (q ^ m) q j /
              (TauCeti.qPochhammer q q j * TauCeti.qPochhammerInf (q ^ m) q)) *
            ((-1 : ℂ) ^ j * q ^ (((j : ℂ) * (3 * (j : ℂ) + 2 * m - 1)) / 2) *
              (1 - q ^ ((2 * j : ℂ) + m))) := by ring
      _ = ((TauCeti.qPochhammerInf q q)⁻¹ *
              (TauCeti.qPochhammerInf (q ^ (j + 1)) q /
                TauCeti.qPochhammerInf (q ^ m * q ^ j) q)) *
            ((-1 : ℂ) ^ j * q ^ (((j : ℂ) * (3 * (j : ℂ) + 2 * m - 1)) / 2) *
              (1 - q ^ ((2 * j : ℂ) + m))) := by
          congr 1
          rw [hfac_q, hfac_m]
          field_simp [hqj, hinf_j1, hqm_j, hinf_mj]
      _ = (TauCeti.qPochhammerInf q q)⁻¹ *
            ((-1 : ℂ) ^ j * q ^ (((j : ℂ) * (3 * (j : ℂ) + 2 * m - 1)) / 2) *
              (TauCeti.qPochhammerInf (q ^ (j + 1)) q /
                TauCeti.qPochhammerInf (q ^ m * q ^ j) q) *
              (1 - q ^ ((2 * j : ℂ) + m))) := by ring
  rw [← hlhs, h, hrhs]

/-- The $m = 2$ specialization of the Kolitsch and Yao identities, proved by Xia, Yee, and Zhao:
for $\lVert q \rVert < 1$ and $1 \le k$,
$(q; q)_\infty^{-1} \sum_{j = 0}^{k - 1} (-1)^j q^{3 j (j + 1) / 2} (1 - q^{j + 1})
(1 - q^{2 j + 2}) =
1 + (-1)^{k - 1} \sum_{n = 1}^\infty \frac{q^{\binom{k}{2} + (k + 2) n}}{(q; q)_n}
\binom{n - 1}{k - 1}_q$. -/
theorem xia_yee_zhao_identity {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    {q : 𝕜} (hq : ‖q‖ < 1) {k : ℕ} (hk : 1 ≤ k) :
    (TauCeti.qPochhammerInf q q)⁻¹ *
        ∑ j ∈ Finset.range k,
          (-1 : 𝕜) ^ j * q ^ (3 * j * (j + 1) / 2) *
            (1 - q ^ (j + 1)) * (1 - q ^ (2 * j + 2)) =
      1 + (-1 : 𝕜) ^ (k - 1) * ∑' n : ℕ,
        (if n = 0 then 0
        else q ^ (k.choose 2 + (k + 2) * n) / TauCeti.qPochhammer q q n *
          QAnalogue.qBinom q (n - 1) (k - 1)) := by
  have h := yao_identity hq hk (m := 2) (by omega)
  have hlhs : (∑ j ∈ Finset.range k,
        (-1 : 𝕜) ^ j * q ^ (j * (3 * j + 2 * 2 - 1) / 2) *
          TauCeti.qPochhammer (q ^ (j + 1)) q (2 - 1) * (1 - q ^ (2 * j + 2))) =
      ∑ j ∈ Finset.range k,
        (-1 : 𝕜) ^ j * q ^ (3 * j * (j + 1) / 2) * (1 - q ^ (j + 1)) * (1 - q ^ (2 * j + 2)) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hexp : j * (3 * j + 2 * 2 - 1) = 3 * j * (j + 1) := by
      rw [show 3 * j + 2 * 2 - 1 = 3 * (j + 1) by omega]
      ring
    rw [show 2 - 1 = 1 from rfl, TauCeti.qPochhammer_one, hexp]
  have hrhs : (∑' n : ℕ, (if n < k then (0 : 𝕜)
        else q ^ (k.choose 2 + (k + 2) * n) / TauCeti.qPochhammer q q n *
          QAnalogue.qBinom q (n - 1) (k - 1))) =
      ∑' n : ℕ, (if n = 0 then 0
        else q ^ (k.choose 2 + (k + 2) * n) / TauCeti.qPochhammer q q n *
          QAnalogue.qBinom q (n - 1) (k - 1)) := by
    refine tsum_congr fun n ↦ ?_
    split_ifs with hnk h0 h0
    · rfl
    · rw [QAnalogue.qBinom_eq_zero_of_lt q (by omega), mul_zero]
    · omega
    · rfl
  rw [hlhs, hrhs] at h
  exact h

end Papers.arxiv_2504_04697
