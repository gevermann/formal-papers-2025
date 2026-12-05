module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4
formalization) from: Jean-Marcel T. Dje, Eyram A. K. Schwinger, and Benoit F.
Sehba, "Some inequalities for the beta function and its ratios", arXiv:2508.02327,
https://arxiv.org/abs/2508.02327. Original paper copyright (c) 2026 the authors,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in
Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2508_02327/README.md. -/

public import PaperLib.Analysis.SpecialFunctions.BetaDeriv

/-!
# Beta-Ratio Inequalities from Integration by Parts

This module formalizes the integration-by-parts generating lemma, the resulting pointwise
logarithmic-derivative bounds for Euler's beta function `ProbabilityTheory.beta` (expressed via
`Real.digamma`), and the two-sided beta-ratio and diagonal beta-ratio inequalities of
Dje–Schwinger–Sehba (*Some inequalities for the beta function and its ratios*, arXiv:2508.02327).

## Main declarations

* **Generating integration-by-parts identity**:
  - `Papers.arxiv_2508_02327.generating_lemma`: integration-by-parts identity relating logarithmic
    beta integrals on `[0, 1]` under the sharp convergence conditions `0 < x + k - l` and
    `-1 < y - h`.
* **Pointwise logarithmic-derivative bounds**:
  - `Papers.arxiv_2508_02327.diffquotient1_of_le_one`,
    `Papers.arxiv_2508_02327.diffquotient1_of_one_lt`: elementary bounds on
    `Real.digamma x - Real.digamma (x + y)` for `0 < y ≤ 1` and `1 < y`.
  - `Papers.arxiv_2508_02327.diffquotient2`,
    `Papers.arxiv_2508_02327.diffquotient200`: bounds on the diagonal logarithmic derivative
    `Real.digamma x - Real.digamma (x + 1 / 2) - Real.log 4` for `1 < x` and `0 < x`.
  - `Papers.arxiv_2508_02327.diffmain3_bounds`: Jensen-type bounds on
    `Real.digamma x - Real.digamma (x + y)` for `1 < y`.
  - `Papers.arxiv_2508_02327.diffmain4_of_le_one`,
    `Papers.arxiv_2508_02327.diffmain4_of_one_lt`: refined Jensen-type bounds for `0 < y ≤ 1` and
    `1 < y` via convexity of `t ↦ t * log t / (1 - t)`.
* **Beta-ratio and diagonal beta-ratio inequalities**:
  - `Papers.arxiv_2508_02327.ratio_bounds_of_le_one`,
    `Papers.arxiv_2508_02327.ratio_bounds_of_one_lt`: two-sided bounds on `beta b y / beta a y`
    for `0 < y ≤ 1` and `1 < y`.
  - `Papers.arxiv_2508_02327.diagonal_ratio_bounds`,
    `Papers.arxiv_2508_02327.diagonal_ratio_bounds_improved`: two-sided bounds on
    `beta b b / beta a a` for `1 < a < b` and `0 < a < b`.
  - `Papers.arxiv_2508_02327.ratio_bounds_one_le`: strengthened bounds on `beta b y / beta a y`
    for `1 ≤ y`.
  - `Papers.arxiv_2508_02327.ratio_upper_jensen_of_le_one`,
    `Papers.arxiv_2508_02327.ratio_lower_jensen_of_one_lt`: one-sided Jensen-type bounds on
    `beta b y / beta a y` for `0 < y ≤ 1` and `1 < y`.

## Source correspondence

* `1_Revision_2_bis_final.tex`:
  - `\label{lem:keylem}` / `\label{eq:integparts1}`: `Papers.arxiv_2508_02327.generating_lemma`.
  - `\label{eq:diffquotient1}`: `Papers.arxiv_2508_02327.diffquotient1_of_le_one`,
    `Papers.arxiv_2508_02327.diffquotient1_of_one_lt`.
  - `\label{thm:main1}` / `\label{eq:main11}`, `\label{eq:main12}`:
    `Papers.arxiv_2508_02327.ratio_bounds_of_le_one`,
    `Papers.arxiv_2508_02327.ratio_bounds_of_one_lt`.
  - `\label{eq:diffquotient2}`: `Papers.arxiv_2508_02327.diffquotient2`.
  - `\label{thm:main2}` / `\label{eq:main22}`: `Papers.arxiv_2508_02327.diagonal_ratio_bounds`.
  - `\label{eq:diffmain31}`, `\label{eq:diffmain32}`: `Papers.arxiv_2508_02327.diffmain3_bounds`.
  - `\label{thm:main3}` / `\label{eq:main3}`: `Papers.arxiv_2508_02327.ratio_bounds_one_le`.
  - `\label{eq:diffmain41}`: `Papers.arxiv_2508_02327.diffmain4_of_le_one`,
    `Papers.arxiv_2508_02327.diffmain4_of_one_lt`.
  - `\label{thm:main4}` / `\label{eq:main41}`, `\label{eq:main42}`:
    `Papers.arxiv_2508_02327.ratio_upper_jensen_of_le_one`,
    `Papers.arxiv_2508_02327.ratio_lower_jensen_of_one_lt`.
  - `\label{eq:diffquotient200}`: `Papers.arxiv_2508_02327.diffquotient200`.
  - `\label{thm:main22}` / `\label{eq:main221}`:
    `Papers.arxiv_2508_02327.diagonal_ratio_bounds_improved`.

## Formalization Notes

* `\label{lem:keylem}` in `1_Revision_2_bis_final.tex` assumes only `k ∈ ℤ_{> 0}`, `h, l ∈ ℝ`,
  and `x, y > 0`, omitting the convergence hypotheses `0 < x + k - l` and `-1 < y - h` needed for
  the improper integrals on `[0, 1]` to converge (`generating_lemma` supplies these sharp
  conditions and drops the unused `0 < k`, `0 < x`, `0 < y`).
* `\label{thm:main3}` assumes `1 ≤ y`, while its proof treats `1 < y` without writing out the
  boundary equality case `y = 1` (proved directly in `ratio_bounds_one_le` via
  `ProbabilityTheory.beta_one_right`).
-/

public section

namespace Papers.arxiv_2508_02327

open MeasureTheory Set

/-! ### 1. Integration by parts and general monotonicity / integral helpers -/

/-- Generating integration-by-parts identity for logarithmic beta integrals on `[0, 1]`, valid
under the convergence conditions `0 < x + k - l` and `-1 < y - h`. -/
theorem generating_lemma {k : ℕ} {h l x y : ℝ}
    (hkl : 0 < x + (k : ℝ) - l) (hyh : -1 < y - h) :
    (∫ t in (0 : ℝ)..1, t ^ (x + (k : ℝ) - l - 1) * (1 - t) ^ (y - h)) +
      (x + (k : ℝ) - l) *
        (∫ t in (0 : ℝ)..1, t ^ (x + (k : ℝ) - l - 1) * (1 - t) ^ (y - h) * Real.log t) =
      (y - h) *
        (∫ t in (0 : ℝ)..1, t ^ (x + (k : ℝ) - l) * (1 - t) ^ (y - h - 1) * Real.log t) :=
  MeasureTheory.integral_beta_log_ibp hkl hyh

private lemma integral_mono_on_Ioo {f g : ℝ → ℝ}
    (hf : IntervalIntegrable f volume 0 1) (hg : IntervalIntegrable g volume 0 1)
    (hfg : ∀ t ∈ Ioo (0 : ℝ) 1, f t ≤ g t) :
    ∫ t in (0 : ℝ)..1, f t ≤ ∫ t in (0 : ℝ)..1, g t := by
  rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one,
    MeasureTheory.integral_Ioc_eq_integral_Ioo, MeasureTheory.integral_Ioc_eq_integral_Ioo]
  exact MeasureTheory.integral_mono_ae
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp hf)
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp hg)
    (ae_restrict_of_forall_mem measurableSet_Ioo hfg)

private lemma sub_le_sub_of_hasDerivAt_le {a b : ℝ} (hab : a ≤ b) {f f' g g' : ℝ → ℝ}
    (hf : ∀ x ∈ Icc a b, HasDerivAt f (f' x) x) (hg : ∀ x ∈ Icc a b, HasDerivAt g (g' x) x)
    (hle : ∀ x ∈ Icc a b, f' x ≤ g' x) : f b - f a ≤ g b - g a := by
  have hdiff : ∀ x ∈ Icc a b, HasDerivAt (fun t ↦ g t - f t) (g' x - f' x) x :=
    fun x hx ↦ (hg x hx).sub (hf x hx)
  have hmono := monotoneOn_of_deriv_nonneg (convex_Icc a b)
    (fun x hx ↦ (hdiff x hx).continuousAt.continuousWithinAt)
    (fun x hx ↦ (hdiff x (interior_subset hx)).differentiableAt.differentiableWithinAt)
    (fun x hx ↦ by
      rw [(hdiff x (interior_subset hx)).deriv]; exact sub_nonneg.mpr (hle x (interior_subset hx)))
  linarith [hmono (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab) hab]

private lemma generating_lemma_zero_one {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    ProbabilityTheory.beta x y * (1 + x * (Real.digamma x - Real.digamma (x + y))) =
      (y - 1) * ∫ t in (0 : ℝ)..1, t ^ x * (1 - t) ^ (y - 2) * Real.log t := by
  have hibp := generating_lemma (k := 0) (h := 1) (l := 0) (x := x) (y := y)
    (by simpa using hx) (by linarith)
  simp only [Nat.cast_zero, add_zero, sub_zero, show y - 1 - 1 = y - 2 by ring] at hibp
  rw [TauCeti.integral_rpow_mul_one_sub_rpow hx hy,
    MeasureTheory.integral_rpow_mul_one_sub_rpow_mul_log hx hy] at hibp
  linarith

private lemma digamma_diff_le_of_mul_beta_le {x y c d : ℝ} (hx : 0 < x) (hy : 0 < y)
    (h : ProbabilityTheory.beta x y * (1 + x * d) ≤ c * ProbabilityTheory.beta x y) :
    d ≤ (c - 1) / x := by
  have h1 : 1 + x * d ≤ c :=
    (mul_le_mul_iff_right₀ (ProbabilityTheory.beta_pos hx hy)).mp (by linarith)
  rw [le_div_iff₀ hx]; linarith

private lemma le_digamma_diff_of_le_mul_beta {x y c d : ℝ} (hx : 0 < x) (hy : 0 < y)
    (h : c * ProbabilityTheory.beta x y ≤ ProbabilityTheory.beta x y * (1 + x * d)) :
    (c - 1) / x ≤ d := by
  have h1 : c ≤ 1 + x * d :=
    (mul_le_mul_iff_right₀ (ProbabilityTheory.beta_pos hx hy)).mp (by linarith)
  rw [div_le_iff₀ hx]; linarith

private lemma intervalIntegrable_beta_unit {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    IntervalIntegrable (fun t : ℝ ↦ t ^ (a - 1) * (1 - t) ^ (b - 1)) volume 0 1 :=
  TauCeti.intervalIntegrable_rpow_mul_one_sub_rpow ha hb ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩

private lemma intervalIntegrable_beta_log_sub_two {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    IntervalIntegrable (fun t : ℝ ↦ t ^ x * (1 - t) ^ (y - 2) * Real.log t) volume 0 1 := by
  simpa [show y - 1 - 1 = y - 2 by ring] using
    MeasureTheory.intervalIntegrable_rpow_mul_rpow_sub_one_mul_log hx (by linarith : -1 < y - 1)

/-! ### 2. Pointwise logarithmic-derivative bounds -/

private lemma integral_rpow_mul_one_sub_rpow_mul_log_bounds {p q : ℝ} (hp : 1 < p) (hq : -1 < q) :
    -ProbabilityTheory.beta (p - 1) (q + 1) ≤
        ∫ t in (0 : ℝ)..1, t ^ (p - 1) * (1 - t) ^ (q - 1) * Real.log t ∧
      ∫ t in (0 : ℝ)..1, t ^ (p - 1) * (1 - t) ^ (q - 1) * Real.log t ≤
        -ProbabilityTheory.beta p (q + 1) := by
  have hp1 : 0 < p - 1 := by linarith
  have hp0 : 0 < p := by linarith
  have hq1 : 0 < q + 1 := by linarith
  have hint_mid := MeasureTheory.intervalIntegrable_rpow_mul_rpow_sub_one_mul_log hp1 hq
  have hint_lo := (intervalIntegrable_beta_unit hp1 hq1).neg
  have hint_hi := (intervalIntegrable_beta_unit hp0 hq1).neg
  have hlo : ∫ t in (0 : ℝ)..1, -(t ^ ((p - 1) - 1) * (1 - t) ^ ((q + 1) - 1)) ≤
      ∫ t in (0 : ℝ)..1, t ^ (p - 1) * (1 - t) ^ (q - 1) * Real.log t := by
    refine integral_mono_on_Ioo hint_lo hint_mid fun t ht ↦ ?_
    have ht0 : 0 < t := ht.1
    have h1t : 0 < 1 - t := sub_pos.mpr ht.2
    have hnonneg := mul_nonneg (Real.rpow_nonneg ht0.le (p - 1)) (Real.rpow_nonneg h1t.le (q - 1))
    have hpow_t : t ^ (p - 1) * t⁻¹ = t ^ ((p - 1) - 1) := by
      rw [Real.rpow_sub_one ht0.ne' (p - 1), div_eq_mul_inv]
    have hpow_1t : (1 - t) ^ (q - 1) * (1 - t) = (1 - t) ^ ((q + 1) - 1) := by
      rw [add_sub_cancel_right, ← Real.rpow_add_one h1t.ne' (q - 1), sub_add_cancel]
    calc -(t ^ ((p - 1) - 1) * (1 - t) ^ ((q + 1) - 1))
        = -(t ^ (p - 1) * t⁻¹ * ((1 - t) ^ (q - 1) * (1 - t))) := by rw [hpow_t, hpow_1t]
      _ = t ^ (p - 1) * (1 - t) ^ (q - 1) * (1 - t⁻¹) := by field_simp [ht0.ne']; ring
      _ ≤ t ^ (p - 1) * (1 - t) ^ (q - 1) * Real.log t :=
        mul_le_mul_of_nonneg_left (Real.one_sub_inv_le_log_of_pos ht0) hnonneg
  have hhi : ∫ t in (0 : ℝ)..1, t ^ (p - 1) * (1 - t) ^ (q - 1) * Real.log t ≤
      ∫ t in (0 : ℝ)..1, -(t ^ (p - 1) * (1 - t) ^ ((q + 1) - 1)) := by
    refine integral_mono_on_Ioo hint_mid hint_hi fun t ht ↦ ?_
    have ht0 : 0 < t := ht.1
    have h1t : 0 < 1 - t := sub_pos.mpr ht.2
    have hnonneg := mul_nonneg (Real.rpow_nonneg ht0.le (p - 1)) (Real.rpow_nonneg h1t.le (q - 1))
    have hpow_1t : (1 - t) ^ (q - 1) * (1 - t) = (1 - t) ^ ((q + 1) - 1) := by
      rw [add_sub_cancel_right, ← Real.rpow_add_one h1t.ne' (q - 1), sub_add_cancel]
    calc t ^ (p - 1) * (1 - t) ^ (q - 1) * Real.log t
        ≤ t ^ (p - 1) * (1 - t) ^ (q - 1) * (t - 1) :=
          mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos ht0) hnonneg
      _ = -(t ^ (p - 1) * ((1 - t) ^ (q - 1) * (1 - t))) := by ring
      _ = -(t ^ (p - 1) * (1 - t) ^ ((q + 1) - 1)) := by rw [hpow_1t]
  rw [intervalIntegral.integral_neg, TauCeti.integral_rpow_mul_one_sub_rpow hp1 hq1] at hlo
  rw [intervalIntegral.integral_neg, TauCeti.integral_rpow_mul_one_sub_rpow hp0 hq1] at hhi
  exact ⟨hlo, hhi⟩

private lemma integral_rpow_mul_rpow_sub_two_mul_log_bounds {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    -ProbabilityTheory.beta x y ≤ ∫ t in (0 : ℝ)..1, t ^ x * (1 - t) ^ (y - 2) * Real.log t ∧
      ∫ t in (0 : ℝ)..1, t ^ x * (1 - t) ^ (y - 2) * Real.log t ≤
        -(x / (x + y)) * ProbabilityTheory.beta x y := by
  have h := integral_rpow_mul_one_sub_rpow_mul_log_bounds (p := x + 1) (q := y - 1)
    (by linarith) (by linarith)
  simp only [add_sub_cancel_right, sub_add_cancel] at h
  rw [show y - 1 - 1 = y - 2 by ring, ProbabilityTheory.beta_add_one_left hx.ne' (by linarith)] at h
  exact ⟨h.1, by linarith [h.2]⟩

/-- Pointwise bounds on `Real.digamma x - Real.digamma (x + y)` for `0 < x` and `0 < y ≤ 1`. -/
theorem diffquotient1_of_le_one {x y : ℝ} (hx : 0 < x) (hy0 : 0 < y) (hy1 : y ≤ 1) :
    -(y - 1) / (x + y) - 1 / x ≤ Real.digamma x - Real.digamma (x + y) ∧
      Real.digamma x - Real.digamma (x + y) ≤ -y / x := by
  have hibp := generating_lemma_zero_one hx hy0
  obtain ⟨hlo, hhi⟩ := integral_rpow_mul_rpow_sub_two_mul_log_bounds hx hy0
  have h1 : -(y - 1) * (x / (x + y)) * ProbabilityTheory.beta x y ≤
      ProbabilityTheory.beta x y * (1 + x * (Real.digamma x - Real.digamma (x + y))) := by
    have := mul_le_mul_of_nonpos_left hhi (sub_nonpos.mpr hy1); linarith
  have h2 : ProbabilityTheory.beta x y * (1 + x * (Real.digamma x - Real.digamma (x + y))) ≤
      -(y - 1) * ProbabilityTheory.beta x y := by
    have := mul_le_mul_of_nonpos_left hlo (sub_nonpos.mpr hy1); linarith
  have hleft := le_digamma_diff_of_le_mul_beta hx hy0 h1
  have hright := digamma_diff_le_of_mul_beta_le hx hy0 h2
  rw [show (-(y - 1) * (x / (x + y)) - 1) / x = -(y - 1) / (x + y) - 1 / x by
    field_simp [hx.ne', (by linarith : x + y ≠ 0)]] at hleft
  rw [show (-(y - 1) - 1) / x = -y / x by field_simp [hx.ne']; ring] at hright
  exact ⟨hleft, hright⟩

/-- Pointwise bounds on `Real.digamma x - Real.digamma (x + y)` for `0 < x` and `1 < y`. -/
theorem diffquotient1_of_one_lt {x y : ℝ} (hx : 0 < x) (hy : 1 < y) :
    -y / x ≤ Real.digamma x - Real.digamma (x + y) ∧
      Real.digamma x - Real.digamma (x + y) ≤ -(y - 1) / (x + y) - 1 / x := by
  have hy0 : 0 < y := by linarith
  have hibp := generating_lemma_zero_one hx hy0
  obtain ⟨hlo, hhi⟩ := integral_rpow_mul_rpow_sub_two_mul_log_bounds hx hy0
  have h1 : -(y - 1) * ProbabilityTheory.beta x y ≤
      ProbabilityTheory.beta x y * (1 + x * (Real.digamma x - Real.digamma (x + y))) := by
    have := mul_le_mul_of_nonneg_left hlo (by linarith : 0 ≤ y - 1); linarith
  have h2 : ProbabilityTheory.beta x y * (1 + x * (Real.digamma x - Real.digamma (x + y))) ≤
      -(y - 1) * (x / (x + y)) * ProbabilityTheory.beta x y := by
    have := mul_le_mul_of_nonneg_left hhi (by linarith : 0 ≤ y - 1); linarith
  have hleft := le_digamma_diff_of_le_mul_beta hx hy0 h1
  have hright := digamma_diff_le_of_mul_beta_le hx hy0 h2
  rw [show (-(y - 1) - 1) / x = -y / x by field_simp [hx.ne']; ring] at hleft
  rw [show (-(y - 1) * (x / (x + y)) - 1) / x = -(y - 1) / (x + y) - 1 / x by
    field_simp [hx.ne', (by linarith : x + y ≠ 0)]] at hright
  exact ⟨hleft, hright⟩

private lemma digamma_self_duplication {x : ℝ} (hx : 0 < x) :
    Real.digamma x - Real.digamma (x + 1 / 2) - Real.log 4 =
      2 * Real.digamma x - 2 * Real.digamma (2 * x) := by
  rw [Real.digamma_two_mul_of_pos hx, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow,
    Nat.cast_ofNat]
  ring

/-- Pointwise bounds on `Real.digamma x - Real.digamma (x + 1 / 2) - Real.log 4` for `1 < x`. -/
theorem diffquotient2 {x : ℝ} (hx : 1 < x) :
    -1 / (x - 1) - 2 ≤ Real.digamma x - Real.digamma (x + 1 / 2) - Real.log 4 ∧
      Real.digamma x - Real.digamma (x + 1 / 2) - Real.log 4 ≤ -1 - 1 / (2 * x) := by
  have hx0 : 0 < x := by linarith
  have hx1 : 0 < x - 1 := by linarith
  have hibp := generating_lemma_zero_one hx0 hx0
  have hdup : Real.digamma x - Real.digamma (x + 1 / 2) - Real.log 4 =
      2 * (Real.digamma x - Real.digamma (x + x)) := by
    rw [digamma_self_duplication hx0, ← two_mul]; ring
  obtain ⟨hlo1, hhi1⟩ := integral_rpow_mul_one_sub_rpow_mul_log_bounds hx (by linarith : -1 < x)
  rw [MeasureTheory.integral_rpow_mul_one_sub_rpow_mul_log hx0 hx0] at hlo1 hhi1
  have hstep1 : ProbabilityTheory.beta (x - 1) (x + 1) =
      x / (x - 1) * ProbabilityTheory.beta x x := by
    rw [ProbabilityTheory.beta_comm (x - 1) (x + 1)]
    have hd := ProbabilityTheory.beta_add_one_sub_one_div hx0 hx
    rwa [div_eq_iff (ProbabilityTheory.beta_pos hx0 hx0).ne'] at hd
  rw [hstep1] at hlo1
  rw [ProbabilityTheory.beta_add_one_self hx0.ne'] at hhi1
  obtain ⟨hlo2, hhi2⟩ := integral_rpow_mul_rpow_sub_two_mul_log_bounds hx0 hx0
  have hcomb :
      ProbabilityTheory.beta x x * (1 + x * (2 * (Real.digamma x - Real.digamma (x + x)))) =
        x * (ProbabilityTheory.beta x x * (Real.digamma x - Real.digamma (x + x))) +
          (x - 1) * ∫ t in (0 : ℝ)..1, t ^ x * (1 - t) ^ (x - 2) * Real.log t := by linarith
  have hleft_raw :
      (-x * (x / (x - 1)) - (x - 1)) * ProbabilityTheory.beta x x ≤
        ProbabilityTheory.beta x x *
          (1 + x * (Real.digamma x - Real.digamma (x + 1 / 2) - Real.log 4)) := by
    rw [hdup, hcomb]
    linarith [mul_le_mul_of_nonneg_left hlo1 hx0.le, mul_le_mul_of_nonneg_left hlo2 hx1.le]
  have hright_raw :
      ProbabilityTheory.beta x x *
          (1 + x * (Real.digamma x - Real.digamma (x + 1 / 2) - Real.log 4)) ≤
        (-x * (1 / 2) - (x - 1) * (x / (x + x))) * ProbabilityTheory.beta x x := by
    rw [hdup, hcomb]
    linarith [mul_le_mul_of_nonneg_left hhi1 hx0.le, mul_le_mul_of_nonneg_left hhi2 hx1.le]
  have hleft := le_digamma_diff_of_le_mul_beta hx0 hx0 hleft_raw
  have hright := digamma_diff_le_of_mul_beta_le hx0 hx0 hright_raw
  rw [show (-x * (x / (x - 1)) - (x - 1) - 1) / x = -1 / (x - 1) - 2 by
    field_simp [hx0.ne', hx1.ne']; ring] at hleft
  rw [show (-x * (1 / 2) - (x - 1) * (x / (x + x)) - 1) / x = -1 - 1 / (2 * x) by
    field_simp [hx0.ne']; ring] at hright
  exact ⟨hleft, hright⟩

private lemma diffmain3_lower_integral {x y : ℝ} (hx : 0 < x) (hy : 1 < y) :
    x * Real.log (x / (x + y - 1)) * ProbabilityTheory.beta x y ≤
      (y - 1) * ∫ t in (0 : ℝ)..1, t ^ x * (1 - t) ^ (y - 2) * Real.log t := by
  have hy1 : 0 < y - 1 := by linarith
  have hxy1 : 0 < x + y - 1 := by linarith
  let m : ℝ := x / (x + y - 1)
  have hm : 0 < m := div_pos hx hxy1
  have hint_mid := intervalIntegrable_beta_log_sub_two hx (by linarith : 0 < y)
  have hint1 := intervalIntegrable_beta_unit (by linarith : 0 < x + 1) hy1
  have hint2 := intervalIntegrable_beta_unit hx hy1
  have hint_tan := (hint1.const_mul (Real.log m + 1)).sub (hint2.const_mul m)
  have hmono :
      ∫ t in (0 : ℝ)..1, ((Real.log m + 1) * (t ^ ((x + 1) - 1) * (1 - t) ^ ((y - 1) - 1)) -
        m * (t ^ (x - 1) * (1 - t) ^ ((y - 1) - 1))) ≤
        ∫ t in (0 : ℝ)..1, t ^ x * (1 - t) ^ (y - 2) * Real.log t := by
    refine integral_mono_on_Ioo hint_tan hint_mid fun t ht ↦ ?_
    have ht0 : 0 < t := ht.1
    have h1t : 0 < 1 - t := sub_pos.mpr ht.2
    have hlog := Real.one_sub_inv_le_log_of_pos (div_pos ht0 hm)
    rw [inv_div, Real.log_div ht0.ne' hm.ne'] at hlog
    have htan : (Real.log m + 1) * t - m ≤ t * Real.log t := by
      have hmul := mul_le_mul_of_nonneg_left hlog ht0.le
      rw [show t * (1 - m / t) = t - m by field_simp [ht0.ne']] at hmul; linarith
    have hnonneg := mul_nonneg (Real.rpow_nonneg ht0.le (x - 1)) (Real.rpow_nonneg h1t.le (y - 2))
    have ht_eq : t * (t ^ (x - 1) * (1 - t) ^ (y - 2)) = t ^ x * (1 - t) ^ (y - 2) := by
      rw [← mul_assoc, mul_comm t, ← Real.rpow_add_one ht0.ne' (x - 1), sub_add_cancel]
    rw [add_sub_cancel_right, show y - 1 - 1 = y - 2 by ring]
    calc (Real.log m + 1) * (t ^ x * (1 - t) ^ (y - 2)) - m * (t ^ (x - 1) * (1 - t) ^ (y - 2))
        = ((Real.log m + 1) * t - m) * (t ^ (x - 1) * (1 - t) ^ (y - 2)) := by
          rw [← ht_eq]; ring
      _ ≤ (t * Real.log t) * (t ^ (x - 1) * (1 - t) ^ (y - 2)) :=
          mul_le_mul_of_nonneg_right htan hnonneg
      _ = t ^ x * (1 - t) ^ (y - 2) * Real.log t := by rw [← ht_eq]; ring
  rw [intervalIntegral.integral_sub (hint1.const_mul _) (hint2.const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    TauCeti.integral_rpow_mul_one_sub_rpow (by linarith : 0 < x + 1) hy1,
    TauCeti.integral_rpow_mul_one_sub_rpow hx hy1,
    ProbabilityTheory.beta_add_one_left hx.ne' (by linarith : x + (y - 1) ≠ 0)] at hmono
  have hval : (Real.log m + 1) * (x / (x + (y - 1)) * ProbabilityTheory.beta x (y - 1)) -
      m * ProbabilityTheory.beta x (y - 1) = m * Real.log m * ProbabilityTheory.beta x (y - 1) := by
    dsimp [m]; rw [show x + (y - 1) = x + y - 1 by ring]; ring
  rw [hval] at hmono
  have hbeta_rel :
      (y - 1) * ProbabilityTheory.beta x (y - 1) = (x + y - 1) * ProbabilityTheory.beta x y := by
    have h := ProbabilityTheory.beta_add_one_right_beta_deriv hy1.ne'
      (by linarith : x + (y - 1) ≠ 0)
    rw [sub_add_cancel, show x + (y - 1) = x + y - 1 by ring] at h
    field_simp [hxy1.ne'] at h ⊢; linarith
  have hmul3 := mul_le_mul_of_nonneg_left hmono hy1.le
  have hlhs : (y - 1) * (m * Real.log m * ProbabilityTheory.beta x (y - 1)) =
      x * Real.log (x / (x + y - 1)) * ProbabilityTheory.beta x y := by
    dsimp [m]
    calc (y - 1) * (x / (x + y - 1) * Real.log (x / (x + y - 1)) * ProbabilityTheory.beta x (y - 1))
        = x / (x + y - 1) * Real.log (x / (x + y - 1)) *
            ((y - 1) * ProbabilityTheory.beta x (y - 1)) := by ring
      _ = x / (x + y - 1) * Real.log (x / (x + y - 1)) *
            ((x + y - 1) * ProbabilityTheory.beta x y) := by rw [hbeta_rel]
      _ = x * Real.log (x / (x + y - 1)) * ProbabilityTheory.beta x y := by field_simp [hxy1.ne']
  linarith

private lemma diffmain3_upper_integral {x y : ℝ} (hx : 0 < x) (hy : 1 < y) :
    (y - 1) * ∫ t in (0 : ℝ)..1, t ^ x * (1 - t) ^ (y - 2) * Real.log t ≤
      x * Real.log ((x + 1) / (x + y)) * ProbabilityTheory.beta x y := by
  have hy0 : 0 < y := by linarith
  have hy1 : 0 < y - 1 := by linarith
  let m : ℝ := (x + 1) / (x + y)
  have hm : 0 < m := div_pos (by linarith) (by linarith)
  have hint_mid := intervalIntegrable_beta_log_sub_two hx hy0
  have hint1 := intervalIntegrable_beta_unit (by linarith : 0 < x + 1) hy1
  have hint2 := intervalIntegrable_beta_unit (by linarith : 0 < x + 2) hy1
  have hint_tan := (hint1.const_mul (Real.log m - 1)).add (hint2.const_mul m⁻¹)
  have hmono :
      ∫ t in (0 : ℝ)..1, t ^ x * (1 - t) ^ (y - 2) * Real.log t ≤
        ∫ t in (0 : ℝ)..1,
          ((Real.log m - 1) * (t ^ ((x + 1) - 1) * (1 - t) ^ ((y - 1) - 1)) +
            m⁻¹ * (t ^ ((x + 2) - 1) * (1 - t) ^ ((y - 1) - 1))) := by
    refine integral_mono_on_Ioo hint_mid hint_tan fun t ht ↦ ?_
    have ht0 : 0 < t := ht.1
    have h1t : 0 < 1 - t := sub_pos.mpr ht.2
    have hlog := Real.log_le_sub_one_of_pos (div_pos ht0 hm)
    rw [Real.log_div ht0.ne' hm.ne'] at hlog
    have htan : Real.log t ≤ (Real.log m - 1) + m⁻¹ * t := by rw [inv_mul_eq_div]; linarith
    have hnonneg := mul_nonneg (Real.rpow_nonneg ht0.le x) (Real.rpow_nonneg h1t.le (y - 2))
    have ht_eq : t ^ x * (1 - t) ^ (y - 2) * t = t ^ (x + 1) * (1 - t) ^ (y - 2) := by
      rw [mul_comm _ t, ← mul_assoc, mul_comm t (t ^ x), ← Real.rpow_add_one ht0.ne' x]
    rw [add_sub_cancel_right, show x + 2 - 1 = x + 1 by ring, show y - 1 - 1 = y - 2 by ring]
    calc
      t ^ x * (1 - t) ^ (y - 2) * Real.log t
          ≤ t ^ x * (1 - t) ^ (y - 2) * (Real.log m - 1 + m⁻¹ * t) :=
            mul_le_mul_of_nonneg_left htan hnonneg
      _ = (Real.log m - 1) * (t ^ x * (1 - t) ^ (y - 2)) +
            m⁻¹ * (t ^ (x + 1) * (1 - t) ^ (y - 2)) := by rw [← ht_eq]; ring
  rw [intervalIntegral.integral_add (hint1.const_mul _) (hint2.const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    TauCeti.integral_rpow_mul_one_sub_rpow (by linarith : 0 < x + 1) hy1,
    TauCeti.integral_rpow_mul_one_sub_rpow (by linarith : 0 < x + 2) hy1,
    show x + 2 = (x + 1) + 1 by ring,
    ProbabilityTheory.beta_add_one_left (by linarith : x + 1 ≠ 0)
      (by linarith : x + 1 + (y - 1) ≠ 0)] at hmono
  have hval :
      (Real.log m - 1) * ProbabilityTheory.beta (x + 1) (y - 1) +
        m⁻¹ * ((x + 1) / (x + 1 + (y - 1)) * ProbabilityTheory.beta (x + 1) (y - 1)) =
        Real.log m * ProbabilityTheory.beta (x + 1) (y - 1) := by
    dsimp [m]; rw [show x + 1 + (y - 1) = x + y by ring]
    field_simp [(by linarith : x + 1 ≠ 0), (by linarith : x + y ≠ 0)]; ring
  rw [hval] at hmono
  have hstep := ProbabilityTheory.beta_add_one_sub_one_div hx hy
  have hbeta_xy : (y - 1) * ProbabilityTheory.beta (x + 1) (y - 1) =
      x * ProbabilityTheory.beta x y := by
    rw [div_eq_div_iff (ProbabilityTheory.beta_pos hx hy0).ne' hy1.ne'] at hstep; linarith
  have hmul3 := mul_le_mul_of_nonneg_left hmono hy1.le
  have hrhs : (y - 1) * (Real.log m * ProbabilityTheory.beta (x + 1) (y - 1)) =
      x * Real.log ((x + 1) / (x + y)) * ProbabilityTheory.beta x y := by
    dsimp [m]; linear_combination Real.log ((x + 1) / (x + y)) * hbeta_xy
  linarith

/-- Pointwise Jensen-type bounds on `Real.digamma x - Real.digamma (x + y)` for `0 < x` and
`1 < y`. -/
theorem diffmain3_bounds {x y : ℝ} (hx : 0 < x) (hy : 1 < y) :
    Real.log (x / (x + y - 1)) - 1 / x ≤ Real.digamma x - Real.digamma (x + y) ∧
      Real.digamma x - Real.digamma (x + y) ≤ Real.log ((x + 1) / (x + y)) - 1 / x := by
  have hy0 : 0 < y := by linarith
  have hibp := generating_lemma_zero_one hx hy0
  have hlo := diffmain3_lower_integral hx hy
  have hhi := diffmain3_upper_integral hx hy
  have hleft := le_digamma_diff_of_le_mul_beta hx hy0
    (show x * Real.log (x / (x + y - 1)) * ProbabilityTheory.beta x y ≤
      ProbabilityTheory.beta x y * (1 + x * (Real.digamma x - Real.digamma (x + y))) by
        linarith)
  have hright := digamma_diff_le_of_mul_beta_le hx hy0
    (show ProbabilityTheory.beta x y * (1 + x * (Real.digamma x - Real.digamma (x + y))) ≤
      x * Real.log ((x + 1) / (x + y)) * ProbabilityTheory.beta x y by linarith)
  rw [show (x * Real.log (x / (x + y - 1)) - 1) / x = Real.log (x / (x + y - 1)) - 1 / x by
    field_simp [hx.ne']] at hleft
  rw [show (x * Real.log ((x + 1) / (x + y)) - 1) / x = Real.log ((x + 1) / (x + y)) - 1 / x by
    field_simp [hx.ne']] at hright
  exact ⟨hleft, hright⟩

private noncomputable def kernelG (t : ℝ) : ℝ := t * Real.log t / (1 - t)

private noncomputable def kernelG' (t : ℝ) : ℝ := (1 - t + Real.log t) / (1 - t) ^ 2

private lemma hasDerivAt_kernelG {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    HasDerivAt kernelG (kernelG' t) t := by
  have h1t : 1 - t ≠ 0 := (sub_pos.mpr ht1).ne'
  have hnum : HasDerivAt (fun s : ℝ ↦ s * Real.log s) (Real.log t + 1) t := by
    refine ((hasDerivAt_id' t).mul (Real.hasDerivAt_log ht0.ne')).congr_deriv ?_
    simp [mul_inv_cancel₀ ht0.ne', add_comm]
  have hden : HasDerivAt (fun s : ℝ ↦ 1 - s) (-1) t := (hasDerivAt_id' t).const_sub 1
  refine (hnum.div hden h1t).congr_deriv ?_
  dsimp [kernelG']
  field_simp [h1t]
  ring

private lemma hasDerivAt_kernelG' {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    HasDerivAt kernelG' ((1 - t ^ 2 + 2 * t * Real.log t) / (t * (1 - t) ^ 3)) t := by
  have h1t : 1 - t ≠ 0 := (sub_pos.mpr ht1).ne'
  have hnum : HasDerivAt (fun s : ℝ ↦ 1 - s + Real.log s) (-1 + t⁻¹) t :=
    ((hasDerivAt_id' t).const_sub 1).add (Real.hasDerivAt_log ht0.ne')
  have hden : HasDerivAt (fun s : ℝ ↦ (1 - s) ^ 2) (-2 * (1 - t)) t := by
    refine (((hasDerivAt_id' t).const_sub 1).pow 2).congr_deriv ?_
    ring
  refine (hnum.div hden (pow_ne_zero 2 h1t)).congr_deriv ?_
  field_simp [ht0.ne', h1t]
  ring

private lemma one_sub_sq_add_two_mul_log_nonneg {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) :
    0 ≤ 1 - t ^ 2 + 2 * t * Real.log t := by
  let h : ℝ → ℝ := fun s ↦ 1 - s ^ 2 + 2 * s * Real.log s
  have hderiv : ∀ s ∈ Icc t 1, HasDerivAt h (2 * (1 - s + Real.log s)) s := fun s hs ↦ by
    have hs0 : 0 < s := lt_of_lt_of_le ht0 hs.1
    have h1 := ((hasDerivAt_pow 2 s).const_sub 1)
    have h2 := ((hasDerivAt_id' s).const_mul 2).mul (Real.hasDerivAt_log hs0.ne')
    refine (h1.add h2).congr_deriv ?_
    field_simp [hs0.ne']
    ring
  have hle := sub_le_sub_of_hasDerivAt_le ht1 hderiv
    (fun s _ ↦ hasDerivAt_const s (0 : ℝ)) fun s hs ↦ by
      have hs0 : 0 < s := lt_of_lt_of_le ht0 hs.1
      have hlog := Real.log_le_sub_one_of_pos hs0
      linarith
  have h1 : h 1 = 0 := by simp [h]
  dsimp [h] at h1 hle
  linarith

private lemma kernelG_tangent_le {m t : ℝ} (hm0 : 0 < m) (hm1 : m < 1)
    (ht0 : 0 < t) (ht1 : t < 1) :
    kernelG m + kernelG' m * (t - m) ≤ kernelG t := by
  let F : ℝ → ℝ := fun s ↦ kernelG s - kernelG m - kernelG' m * (s - m)
  have hFm : F m = 0 := by simp [F]
  have hG'_mono : ∀ u v, 0 < u → u ≤ v → v < 1 → kernelG' u ≤ kernelG' v := by
    intro u v hu0 huv hv1
    have hle := sub_le_sub_of_hasDerivAt_le huv (fun s _ ↦ hasDerivAt_const s (0 : ℝ))
      (fun s hs ↦ hasDerivAt_kernelG' (lt_of_lt_of_le hu0 hs.1) (lt_of_le_of_lt hs.2 hv1))
      fun s hs ↦ by
        have hs0 : 0 < s := lt_of_lt_of_le hu0 hs.1
        have hs1 : s < 1 := lt_of_le_of_lt hs.2 hv1
        exact div_nonneg (one_sub_sq_add_two_mul_log_nonneg hs0 hs1.le)
          (mul_pos hs0 (pow_pos (sub_pos.mpr hs1) 3)).le
    linarith
  have hF_deriv : ∀ s, 0 < s → s < 1 → HasDerivAt F (kernelG' s - kernelG' m) s := fun s hs0 hs1 ↦
    (((hasDerivAt_kernelG hs0 hs1).sub_const (kernelG m)).sub
      (((hasDerivAt_id' s).sub_const m).const_mul (kernelG' m))).congr_deriv (by ring)
  rcases le_total t m with htm | hmt
  · have hle := sub_le_sub_of_hasDerivAt_le htm
      (fun s hs ↦ hF_deriv s (lt_of_lt_of_le ht0 hs.1) (lt_of_le_of_lt hs.2 hm1))
      (fun s _ ↦ hasDerivAt_const s (0 : ℝ))
      fun s hs ↦ by linarith [hG'_mono s m (lt_of_lt_of_le ht0 hs.1) hs.2 hm1]
    dsimp [F] at hFm hle; linarith
  · have hle := sub_le_sub_of_hasDerivAt_le hmt
      (fun s _ ↦ hasDerivAt_const s (0 : ℝ))
      (fun s hs ↦ hF_deriv s (lt_of_lt_of_le hm0 hs.1) (lt_of_le_of_lt hs.2 ht1))
      fun s hs ↦ by linarith [hG'_mono m s hm0 hs.1 (lt_of_le_of_lt hs.2 ht1)]
    dsimp [F] at hFm hle; linarith

private lemma kernelG_integral_lower {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    (x / y) * Real.log (x / (x + y)) * ProbabilityTheory.beta x y ≤
      ∫ t in (0 : ℝ)..1, t ^ x * (1 - t) ^ (y - 2) * Real.log t := by
  let m : ℝ := x / (x + y)
  have hm0 : 0 < m := div_pos hx (by linarith)
  have hm1 : m < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  have hint_mid := intervalIntegrable_beta_log_sub_two hx hy
  have hint1 := intervalIntegrable_beta_unit hx hy
  have hint2 := intervalIntegrable_beta_unit (by linarith : 0 < x + 1) hy
  have hint_tan := (hint1.const_mul (kernelG m - kernelG' m * m)).add (hint2.const_mul (kernelG' m))
  have hmono :
      ∫ t in (0 : ℝ)..1, ((kernelG m - kernelG' m * m) * (t ^ (x - 1) * (1 - t) ^ (y - 1)) +
        kernelG' m * (t ^ ((x + 1) - 1) * (1 - t) ^ (y - 1))) ≤
        ∫ t in (0 : ℝ)..1, t ^ x * (1 - t) ^ (y - 2) * Real.log t := by
    refine integral_mono_on_Ioo hint_tan hint_mid fun t ht ↦ ?_
    have ht0 : 0 < t := ht.1
    have h1t : 0 < 1 - t := sub_pos.mpr ht.2
    have htan := kernelG_tangent_le hm0 hm1 ht0 ht.2
    have hnonneg := mul_nonneg (Real.rpow_nonneg ht0.le (x - 1)) (Real.rpow_nonneg h1t.le (y - 1))
    have hmul := mul_le_mul_of_nonneg_right htan hnonneg
    have hpow_t : t * t ^ (x - 1) = t ^ x := by
      rw [mul_comm, ← Real.rpow_add_one ht0.ne' (x - 1), sub_add_cancel]
    have hpow_1t : (1 - t) ^ (y - 1) / (1 - t) = (1 - t) ^ (y - 2) := by
      rw [show y - 2 = (y - 1) - 1 by ring, Real.rpow_sub_one h1t.ne' (y - 1)]
    have hrhs : kernelG t * (t ^ (x - 1) * (1 - t) ^ (y - 1)) =
        t ^ x * (1 - t) ^ (y - 2) * Real.log t := by
      dsimp [kernelG]
      calc t * Real.log t / (1 - t) * (t ^ (x - 1) * (1 - t) ^ (y - 1))
          = (t * t ^ (x - 1)) * ((1 - t) ^ (y - 1) / (1 - t)) * Real.log t := by
            field_simp [h1t.ne']
        _ = t ^ x * (1 - t) ^ (y - 2) * Real.log t := by rw [hpow_t, hpow_1t]
    have hlhs : (kernelG m + kernelG' m * (t - m)) * (t ^ (x - 1) * (1 - t) ^ (y - 1)) =
        (kernelG m - kernelG' m * m) * (t ^ (x - 1) * (1 - t) ^ (y - 1)) +
          kernelG' m * (t ^ ((x + 1) - 1) * (1 - t) ^ (y - 1)) := by
      rw [add_sub_cancel_right, ← hpow_t]; ring
    linarith [hrhs, hlhs]
  rw [intervalIntegral.integral_add (hint1.const_mul _) (hint2.const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    TauCeti.integral_rpow_mul_one_sub_rpow hx hy,
    TauCeti.integral_rpow_mul_one_sub_rpow (by linarith : 0 < x + 1) hy,
    ProbabilityTheory.beta_add_one_left hx.ne' (by linarith)] at hmono
  have hGm : kernelG m = (x / y) * Real.log (x / (x + y)) := by
    dsimp [kernelG, m]; field_simp [(by linarith : x + y ≠ 0), hy.ne']; ring
  have hval : (kernelG m - kernelG' m * m) * ProbabilityTheory.beta x y +
      kernelG' m * (x / (x + y) * ProbabilityTheory.beta x y) =
      (x / y) * Real.log (x / (x + y)) * ProbabilityTheory.beta x y := by
    rw [hGm]; dsimp [m]; ring
  linarith

/-- Pointwise Jensen-type upper bound on `Real.digamma x - Real.digamma (x + y)` for `0 < x` and
`0 < y ≤ 1`. -/
theorem diffmain4_of_le_one {x y : ℝ} (hx : 0 < x) (hy0 : 0 < y) (hy1 : y ≤ 1) :
    Real.digamma x - Real.digamma (x + y) ≤ (1 - 1 / y) * Real.log (x / (x + y)) - 1 / x := by
  have hibp := generating_lemma_zero_one hx hy0
  have hker := kernelG_integral_lower hx hy0
  have hmul :
      ProbabilityTheory.beta x y * (1 + x * (Real.digamma x - Real.digamma (x + y))) ≤
        (y - 1) * ((x / y) * Real.log (x / (x + y))) * ProbabilityTheory.beta x y := by
    have := mul_le_mul_of_nonpos_left hker (sub_nonpos.mpr hy1); linarith
  have hright := digamma_diff_le_of_mul_beta_le hx hy0 hmul
  rw [show ((y - 1) * ((x / y) * Real.log (x / (x + y))) - 1) / x =
      (1 - 1 / y) * Real.log (x / (x + y)) - 1 / x by field_simp [hx.ne', hy0.ne']] at hright
  exact hright

/-- Pointwise Jensen-type lower bound on `Real.digamma x - Real.digamma (x + y)` for `0 < x` and
`1 < y`. -/
theorem diffmain4_of_one_lt {x y : ℝ} (hx : 0 < x) (hy : 1 < y) :
    (1 - 1 / y) * Real.log (x / (x + y)) - 1 / x ≤ Real.digamma x - Real.digamma (x + y) := by
  have hy0 : 0 < y := by linarith
  have hibp := generating_lemma_zero_one hx hy0
  have hker := kernelG_integral_lower hx hy0
  have hmul :
      (y - 1) * ((x / y) * Real.log (x / (x + y))) * ProbabilityTheory.beta x y ≤
        ProbabilityTheory.beta x y * (1 + x * (Real.digamma x - Real.digamma (x + y))) := by
    have := mul_le_mul_of_nonneg_left hker (by linarith : 0 ≤ y - 1); linarith
  have hleft := le_digamma_diff_of_le_mul_beta hx hy0 hmul
  rw [show ((y - 1) * ((x / y) * Real.log (x / (x + y))) - 1) / x =
      (1 - 1 / y) * Real.log (x / (x + y)) - 1 / x by field_simp [hx.ne', hy0.ne']] at hleft
  exact hleft

/-- Pointwise bounds on `Real.digamma x - Real.digamma (x + 1 / 2) - Real.log 4` for all `0 < x`.
-/
theorem diffquotient200 {x : ℝ} (hx : 0 < x) :
    -2 - 1 / x ≤ Real.digamma x - Real.digamma (x + 1 / 2) - Real.log 4 ∧
      Real.digamma x - Real.digamma (x + 1 / 2) - Real.log 4 ≤ -1 + 1 / (2 * x + 1) - 1 / x := by
  have hx1 : 0 < x + 1 := by linarith
  have h2x : 0 < 2 * x := by linarith
  have h2x1 : 2 * x + 1 ≠ 0 := by linarith
  have hibp := generating_lemma (k := 0) (h := 0) (l := 0) (x := x) (y := x)
    (by simpa using hx) (by linarith)
  simp only [Nat.cast_zero, add_zero, sub_zero] at hibp
  have hbeta1 :
      ∫ t in (0 : ℝ)..1, t ^ (x - 1) * (1 - t) ^ x = ProbabilityTheory.beta x (x + 1) := by
    simpa [add_sub_cancel_right] using TauCeti.integral_rpow_mul_one_sub_rpow hx hx1
  have hlog1 : ∫ t in (0 : ℝ)..1, t ^ (x - 1) * (1 - t) ^ x * Real.log t =
      ProbabilityTheory.beta x (x + 1) * (Real.digamma x - Real.digamma (x + (x + 1))) := by
    simpa [add_sub_cancel_right] using
      MeasureTheory.integral_rpow_mul_one_sub_rpow_mul_log hx hx1
  have hlog2 : ∫ t in (0 : ℝ)..1, t ^ x * (1 - t) ^ (x - 1) * Real.log t =
      ProbabilityTheory.beta x (x + 1) * (Real.digamma (x + 1) - Real.digamma (x + (x + 1))) := by
    rw [ProbabilityTheory.beta_comm x (x + 1)]
    simpa [add_sub_cancel_right, add_comm (x + 1) x] using
      MeasureTheory.integral_rpow_mul_one_sub_rpow_mul_log hx1 hx
  have hdig1 : Real.digamma (x + 1) = Real.digamma x + 1 / x :=
    Real.digamma_apply_add_one fun m h ↦ by linarith [Nat.cast_nonneg (α := ℝ) m]
  have hdig2 : Real.digamma (2 * x + 1) = Real.digamma (2 * x) + 1 / (2 * x) :=
    Real.digamma_apply_add_one fun m h ↦ by linarith [Nat.cast_nonneg (α := ℝ) m]
  have hdup : Real.digamma x - Real.digamma (x + 1 / 2) - Real.log 4 =
      (Real.digamma x - Real.digamma (x + (x + 1))) +
        (Real.digamma (x + 1) - Real.digamma (x + (x + 1))) := by
    rw [digamma_self_duplication hx, show x + (x + 1) = 2 * x + 1 by ring, hdig1, hdig2]
    field_simp [hx.ne']; ring
  have hcomb :
      ProbabilityTheory.beta x (x + 1) *
          (1 + x * (Real.digamma x - Real.digamma (x + 1 / 2) - Real.log 4)) =
        2 * x * ∫ t in (0 : ℝ)..1, t ^ x * (1 - t) ^ (x - 1) * Real.log t := by
    rw [hdup]
    have hcalc : ProbabilityTheory.beta x (x + 1) *
        (1 + x * ((Real.digamma x - Real.digamma (x + (x + 1))) +
          (Real.digamma (x + 1) - Real.digamma (x + (x + 1))))) =
        ProbabilityTheory.beta x (x + 1) +
          x * (ProbabilityTheory.beta x (x + 1) * (Real.digamma x - Real.digamma (x + (x + 1)))) +
          x * (ProbabilityTheory.beta x (x + 1) *
            (Real.digamma (x + 1) - Real.digamma (x + (x + 1)))) := by ring
    rw [hcalc, ← hlog1, ← hlog2]; linarith [hibp, hbeta1]
  obtain ⟨hlo, hhi⟩ := integral_rpow_mul_one_sub_rpow_mul_log_bounds
    (by linarith : 1 < x + 1) (by linarith : -1 < x)
  rw [add_sub_cancel_right] at hlo hhi
  have hstep : ProbabilityTheory.beta (x + 1) (x + 1) =
      x / (2 * x + 1) * ProbabilityTheory.beta x (x + 1) := by
    rw [ProbabilityTheory.beta_add_one_left hx.ne' (by linarith),
      show x + (x + 1) = 2 * x + 1 by ring]
  have hleft := le_digamma_diff_of_le_mul_beta hx hx1 (c := -2 * x) (by rw [hcomb]; nlinarith)
  have hright := digamma_diff_le_of_mul_beta_le hx hx1 (c := -2 * x * (x / (2 * x + 1)))
    (by rw [hcomb]; rw [hstep] at hhi; nlinarith)
  rw [show (-2 * x - 1) / x = -2 - 1 / x by field_simp [hx.ne']] at hleft
  rw [show (-2 * x * (x / (2 * x + 1)) - 1) / x = -1 + 1 / (2 * x + 1) - 1 / x by
    field_simp [hx.ne', h2x1]; ring] at hright
  exact ⟨hleft, hright⟩

/-! ### 3. Main beta-ratio and diagonal beta-ratio inequalities -/

private lemma beta_div_of_exp_log {a b y₁ y₂ : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hy₁ : 0 < y₁) (hy₂ : 0 < y₂) :
    Real.exp (Real.log (ProbabilityTheory.beta b y₂) - Real.log (ProbabilityTheory.beta a y₁)) =
      ProbabilityTheory.beta b y₂ / ProbabilityTheory.beta a y₁ := by
  rw [← Real.log_div (ProbabilityTheory.beta_pos hb hy₂).ne'
      (ProbabilityTheory.beta_pos ha hy₁).ne',
    Real.exp_log (div_pos (ProbabilityTheory.beta_pos hb hy₂) (ProbabilityTheory.beta_pos ha hy₁))]

private lemma le_beta_div_of_le_deriv {a b y : ℝ} (ha : 0 < a) (hab : a < b) (hy : 0 < y)
    {L L' : ℝ → ℝ} (hL : ∀ x ∈ Icc a b, HasDerivAt L (L' x) x)
    (hle : ∀ x ∈ Icc a b, L' x ≤ Real.digamma x - Real.digamma (x + y)) :
    Real.exp (L b - L a) ≤ ProbabilityTheory.beta b y / ProbabilityTheory.beta a y := by
  have h := Real.exp_le_exp.mpr (sub_le_sub_of_hasDerivAt_le hab.le hL
    (fun x hx ↦ ProbabilityTheory.hasDerivAt_log_beta_left (lt_of_lt_of_le ha hx.1) hy) hle)
  rwa [beta_div_of_exp_log ha (lt_trans ha hab) hy hy] at h

private lemma beta_div_le_of_deriv_le {a b y : ℝ} (ha : 0 < a) (hab : a < b) (hy : 0 < y)
    {U U' : ℝ → ℝ} (hU : ∀ x ∈ Icc a b, HasDerivAt U (U' x) x)
    (hle : ∀ x ∈ Icc a b, Real.digamma x - Real.digamma (x + y) ≤ U' x) :
    ProbabilityTheory.beta b y / ProbabilityTheory.beta a y ≤ Real.exp (U b - U a) := by
  have h := Real.exp_le_exp.mpr (sub_le_sub_of_hasDerivAt_le hab.le
    (fun x hx ↦ ProbabilityTheory.hasDerivAt_log_beta_left (lt_of_lt_of_le ha hx.1) hy) hU hle)
  rwa [beta_div_of_exp_log ha (lt_trans ha hab) hy hy] at h

private lemma le_beta_self_div_of_le_deriv {a b : ℝ} (ha : 0 < a) (hab : a < b) {L L' : ℝ → ℝ}
    (hL : ∀ x ∈ Icc a b, HasDerivAt L (L' x) x)
    (hle : ∀ x ∈ Icc a b, L' x ≤ Real.digamma x - Real.digamma (x + 1 / 2) - Real.log 4) :
    Real.exp (L b - L a) ≤ ProbabilityTheory.beta b b / ProbabilityTheory.beta a a := by
  have h := Real.exp_le_exp.mpr (sub_le_sub_of_hasDerivAt_le hab.le hL
    (fun x hx ↦ ProbabilityTheory.hasDerivAt_log_beta_self (lt_of_lt_of_le ha hx.1)) hle)
  rwa [beta_div_of_exp_log ha (lt_trans ha hab) ha (lt_trans ha hab)] at h

private lemma beta_self_div_le_of_deriv_le {a b : ℝ} (ha : 0 < a) (hab : a < b) {U U' : ℝ → ℝ}
    (hU : ∀ x ∈ Icc a b, HasDerivAt U (U' x) x)
    (hle : ∀ x ∈ Icc a b, Real.digamma x - Real.digamma (x + 1 / 2) - Real.log 4 ≤ U' x) :
    ProbabilityTheory.beta b b / ProbabilityTheory.beta a a ≤ Real.exp (U b - U a) := by
  have h := Real.exp_le_exp.mpr (sub_le_sub_of_hasDerivAt_le hab.le
    (fun x hx ↦ ProbabilityTheory.hasDerivAt_log_beta_self (lt_of_lt_of_le ha hx.1)) hU hle)
  rwa [beta_div_of_exp_log ha (lt_trans ha hab) ha (lt_trans ha hab)] at h

private lemma hasDerivAt_main1_lower {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    HasDerivAt (fun t : ℝ ↦ -(y - 1) * Real.log (t + y) - Real.log t)
      (-(y - 1) / (x + y) - 1 / x) x := by
  have h1 := ((hasDerivAt_id' x).add_const y).log (by linarith : x + y ≠ 0)
  refine ((h1.const_mul (-(y - 1))).sub (Real.hasDerivAt_log hx.ne')).congr_deriv
    (by field_simp [hx.ne', (by linarith : x + y ≠ 0)])

private lemma hasDerivAt_main1_upper {x y : ℝ} (hx : 0 < x) :
    HasDerivAt (fun t : ℝ ↦ -y * Real.log t) (-y / x) x :=
  ((Real.hasDerivAt_log hx.ne').const_mul (-y)).congr_deriv (by field_simp [hx.ne'])

private lemma exp_main1_lower {a b y : ℝ} (ha : 0 < a) (hb : 0 < b) (hy : 0 < y) :
    Real.exp ((-(y - 1) * Real.log (b + y) - Real.log b) -
        (-(y - 1) * Real.log (a + y) - Real.log a)) =
      ((b + y) / (a + y)) ^ (1 - y) * (a / b) := by
  have hby : 0 < b + y := by linarith
  have hay : 0 < a + y := by linarith
  rw [show (-(y - 1) * Real.log (b + y) - Real.log b) -
        (-(y - 1) * Real.log (a + y) - Real.log a) =
      Real.log ((b + y) / (a + y)) * (1 - y) + Real.log (a / b) by
      rw [Real.log_div hby.ne' hay.ne', Real.log_div ha.ne' hb.ne']; ring,
    Real.exp_add, ← Real.rpow_def_of_pos (div_pos hby hay), Real.exp_log (div_pos ha hb)]

private lemma exp_main1_upper {a b y : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Real.exp (-y * Real.log b - -y * Real.log a) = (a / b) ^ y := by
  rw [show -y * Real.log b - -y * Real.log a = Real.log (a / b) * y by
      rw [Real.log_div ha.ne' hb.ne']; ring,
    ← Real.rpow_def_of_pos (div_pos ha hb)]

/-- Two-sided beta-ratio bounds for `0 < y ≤ 1`:
`((b + y) / (a + y)) ^ (1 - y) * (a / b) ≤ beta b y / beta a y ≤ (a / b) ^ y`. -/
theorem ratio_bounds_of_le_one {a b y : ℝ} (ha : 0 < a) (hab : a < b) (hy0 : 0 < y)
    (hy1 : y ≤ 1) :
    ((b + y) / (a + y)) ^ (1 - y) * (a / b) ≤
        ProbabilityTheory.beta b y / ProbabilityTheory.beta a y ∧
      ProbabilityTheory.beta b y / ProbabilityTheory.beta a y ≤ (a / b) ^ y := by
  have hb : 0 < b := lt_trans ha hab
  refine ⟨?_, ?_⟩
  · have h := le_beta_div_of_le_deriv ha hab hy0
      (fun x hx ↦ hasDerivAt_main1_lower (lt_of_lt_of_le ha hx.1) hy0)
      (fun x hx ↦ (diffquotient1_of_le_one (lt_of_lt_of_le ha hx.1) hy0 hy1).1)
    rwa [exp_main1_lower ha hb hy0] at h
  · have h := beta_div_le_of_deriv_le ha hab hy0
      (fun x hx ↦ hasDerivAt_main1_upper (lt_of_lt_of_le ha hx.1))
      (fun x hx ↦ (diffquotient1_of_le_one (lt_of_lt_of_le ha hx.1) hy0 hy1).2)
    rwa [exp_main1_upper ha hb] at h

/-- Two-sided beta-ratio bounds for `1 < y`:
`(a / b) ^ y ≤ beta b y / beta a y ≤ ((b + y) / (a + y)) ^ (1 - y) * (a / b)`. -/
theorem ratio_bounds_of_one_lt {a b y : ℝ} (ha : 0 < a) (hab : a < b) (hy : 1 < y) :
    (a / b) ^ y ≤ ProbabilityTheory.beta b y / ProbabilityTheory.beta a y ∧
      ProbabilityTheory.beta b y / ProbabilityTheory.beta a y ≤
        ((b + y) / (a + y)) ^ (1 - y) * (a / b) := by
  have hb : 0 < b := lt_trans ha hab
  have hy0 : 0 < y := by linarith
  refine ⟨?_, ?_⟩
  · have h := le_beta_div_of_le_deriv ha hab hy0
      (fun x hx ↦ hasDerivAt_main1_upper (lt_of_lt_of_le ha hx.1))
      (fun x hx ↦ (diffquotient1_of_one_lt (lt_of_lt_of_le ha hx.1) hy).1)
    rwa [exp_main1_upper ha hb] at h
  · have h := beta_div_le_of_deriv_le ha hab hy0
      (fun x hx ↦ hasDerivAt_main1_lower (lt_of_lt_of_le ha hx.1) hy0)
      (fun x hx ↦ (diffquotient1_of_one_lt (lt_of_lt_of_le ha hx.1) hy).2)
    rwa [exp_main1_lower ha hb hy0] at h

/-- Two-sided diagonal beta-ratio bounds for `1 < a < b`:
`exp (2 * (a - b)) * ((a - 1) / (b - 1)) ≤ beta b b / beta a a ≤ exp (a - b) * (a / b) ^ (1 / 2)`.
-/
theorem diagonal_ratio_bounds {a b : ℝ} (ha : 1 < a) (hab : a < b) :
    Real.exp (2 * (a - b)) * ((a - 1) / (b - 1)) ≤
        ProbabilityTheory.beta b b / ProbabilityTheory.beta a a ∧
      ProbabilityTheory.beta b b / ProbabilityTheory.beta a a ≤
        Real.exp (a - b) * (a / b) ^ (1 / 2 : ℝ) := by
  have ha0 : 0 < a := by linarith
  have hb0 : 0 < b := by linarith
  have ha1 : 0 < a - 1 := by linarith
  have hb1 : 0 < b - 1 := by linarith
  refine ⟨?_, ?_⟩
  · have h := le_beta_self_div_of_le_deriv ha0 hab
      (L := fun t ↦ -Real.log (t - 1) - 2 * t) (L' := fun t ↦ -1 / (t - 1) - 2)
      (fun x hx ↦ by
        have hx1 : 1 < x := lt_of_lt_of_le ha hx.1
        have h1 := ((hasDerivAt_id' x).sub_const 1).log (by linarith : x - 1 ≠ 0)
        refine (h1.neg.sub ((hasDerivAt_id' x).const_mul 2)).congr_deriv
          (by field_simp [(by linarith : x - 1 ≠ 0)]))
      (fun x hx ↦ (diffquotient2 (lt_of_lt_of_le ha hx.1)).1)
    rw [show (-Real.log (b - 1) - 2 * b) - (-Real.log (a - 1) - 2 * a) =
        2 * (a - b) + Real.log ((a - 1) / (b - 1)) by rw [Real.log_div ha1.ne' hb1.ne']; ring,
      Real.exp_add, Real.exp_log (div_pos ha1 hb1)] at h
    exact h
  · have h := beta_self_div_le_of_deriv_le ha0 hab
      (U := fun t ↦ -t - (1 / 2 : ℝ) * Real.log t) (U' := fun t ↦ -1 - 1 / (2 * t))
      (fun x hx ↦ by
        have hx0 : 0 < x := lt_of_lt_of_le ha0 hx.1
        refine ((hasDerivAt_id' x).neg.sub
          ((Real.hasDerivAt_log hx0.ne').const_mul (1 / 2 : ℝ))).congr_deriv
          (by field_simp [hx0.ne']))
      (fun x hx ↦ (diffquotient2 (lt_of_lt_of_le ha hx.1)).2)
    rw [show (-b - (1 / 2 : ℝ) * Real.log b) - (-a - (1 / 2 : ℝ) * Real.log a) =
        (a - b) + Real.log (a / b) * (1 / 2 : ℝ) by rw [Real.log_div ha0.ne' hb0.ne']; ring,
      Real.exp_add, ← Real.rpow_def_of_pos (div_pos ha0 hb0)] at h
    exact h

/-- Strengthened two-sided beta-ratio bounds for `1 ≤ y`:
`b ^ (b - 1) * (a + y - 1) ^ (a + y - 1) / (a ^ (a - 1) * (b + y - 1) ^ (b + y - 1)) ≤
  beta b y / beta a y ≤ a * (b + 1) ^ (b + 1) * (a + y) ^ (a + y) /
    (b * (a + 1) ^ (a + 1) * (b + y) ^ (b + y))`. -/
theorem ratio_bounds_one_le {a b y : ℝ} (ha : 0 < a) (hab : a < b) (hy : 1 ≤ y) :
    b ^ (b - 1) * (a + y - 1) ^ (a + y - 1) / (a ^ (a - 1) * (b + y - 1) ^ (b + y - 1)) ≤
        ProbabilityTheory.beta b y / ProbabilityTheory.beta a y ∧
      ProbabilityTheory.beta b y / ProbabilityTheory.beta a y ≤
        a * (b + 1) ^ (b + 1) * (a + y) ^ (a + y) /
          (b * (a + 1) ^ (a + 1) * (b + y) ^ (b + y)) := by
  have hb : 0 < b := lt_trans ha hab
  rcases eq_or_lt_of_le hy with rfl | hy1
  · rw [ProbabilityTheory.beta_one_right hb, ProbabilityTheory.beta_one_right ha,
      add_sub_cancel_right, add_sub_cancel_right]
    have hbb : b ^ (b - 1) * b = b ^ b := (Real.rpow_sub_one hb.ne' b).symm ▸ by
      field_simp [hb.ne']
    have haa : a ^ (a - 1) * a = a ^ a := (Real.rpow_sub_one ha.ne' a).symm ▸ by
      field_simp [ha.ne']
    have ha_ne : a ^ (a - 1) ≠ 0 := (Real.rpow_pos_of_pos ha _).ne'
    have ha1_ne : (a + 1) ^ (a + 1) ≠ 0 := (Real.rpow_pos_of_pos (by linarith) _).ne'
    have hb1_ne : (b + 1) ^ (b + 1) ≠ 0 := (Real.rpow_pos_of_pos (by linarith) _).ne'
    have h0 : (1 / b) / (1 / a) = a / b := by field_simp [ha.ne', hb.ne']
    have h1 : b ^ (b - 1) * a ^ a / (a ^ (a - 1) * b ^ b) = a / b := by
      rw [← hbb, ← haa]; field_simp [ha.ne', hb.ne', ha_ne]
    have h2 : a * (b + 1) ^ (b + 1) * (a + 1) ^ (a + 1) /
        (b * (a + 1) ^ (a + 1) * (b + 1) ^ (b + 1)) = a / b := by
      field_simp [hb.ne', ha1_ne, hb1_ne]
    rw [h0, h1, h2]
    exact ⟨le_rfl, le_rfl⟩
  · have hy0 : 0 < y := by linarith
    have hay1 : 0 < a + y - 1 := by linarith
    have hby1 : 0 < b + y - 1 := by linarith
    have ha1 : 0 < a + 1 := by linarith
    have hb1 : 0 < b + 1 := by linarith
    have hay : 0 < a + y := by linarith
    have hby : 0 < b + y := by linarith
    refine ⟨?_, ?_⟩
    · have h := le_beta_div_of_le_deriv ha hab hy0
        (L := fun t ↦ (t - 1) * Real.log t - (t + (y - 1)) * Real.log (t + (y - 1)))
        (L' := fun t ↦ Real.log (t / (t + y - 1)) - 1 / t)
        (fun x hx ↦ by
          have hx0 : 0 < x := lt_of_lt_of_le ha hx.1
          have hxy1 : 0 < x + y - 1 := by linarith
          have h1 := ((hasDerivAt_id' x).sub_const 1).mul (Real.hasDerivAt_log hx0.ne')
          have h2 := ((hasDerivAt_id' x).add_const (y - 1)).mul
            (((hasDerivAt_id' x).add_const (y - 1)).log (by linarith : x + (y - 1) ≠ 0))
          refine (h1.sub h2).congr_deriv ?_
          rw [show x + (y - 1) = x + y - 1 by ring, Real.log_div hx0.ne' hxy1.ne']
          field_simp [hx0.ne', hxy1.ne']; ring)
        (fun x hx ↦ (diffmain3_bounds (lt_of_lt_of_le ha hx.1) hy1).1)
      have hpos : 0 < b ^ (b - 1) * (a + y - 1) ^ (a + y - 1) /
          (a ^ (a - 1) * (b + y - 1) ^ (b + y - 1)) := by positivity
      have heq :
          ((b - 1) * Real.log b - (b + (y - 1)) * Real.log (b + (y - 1))) -
              ((a - 1) * Real.log a - (a + (y - 1)) * Real.log (a + (y - 1))) =
            Real.log (b ^ (b - 1) * (a + y - 1) ^ (a + y - 1) /
              (a ^ (a - 1) * (b + y - 1) ^ (b + y - 1))) := by
        rw [show b + (y - 1) = b + y - 1 by ring, show a + (y - 1) = a + y - 1 by ring,
          Real.log_div (by positivity) (by positivity),
          Real.log_mul (by positivity) (by positivity),
          Real.log_mul (by positivity) (by positivity),
          Real.log_rpow hb, Real.log_rpow hay1, Real.log_rpow ha, Real.log_rpow hby1]
        ring
      rwa [heq, Real.exp_log hpos] at h
    · have h := beta_div_le_of_deriv_le ha hab hy0
        (U := fun t ↦ (t + 1) * Real.log (t + 1) - (t + y) * Real.log (t + y) - Real.log t)
        (U' := fun t ↦ Real.log ((t + 1) / (t + y)) - 1 / t)
        (fun x hx ↦ by
          have hx0 : 0 < x := lt_of_lt_of_le ha hx.1
          have hx1 : 0 < x + 1 := by linarith
          have hxy : 0 < x + y := by linarith
          have h1 := ((hasDerivAt_id' x).add_const 1).mul
            (((hasDerivAt_id' x).add_const 1).log hx1.ne')
          have h2 := ((hasDerivAt_id' x).add_const y).mul
            (((hasDerivAt_id' x).add_const y).log hxy.ne')
          refine ((h1.sub h2).sub (Real.hasDerivAt_log hx0.ne')).congr_deriv ?_
          rw [Real.log_div hx1.ne' hxy.ne']; field_simp [hx0.ne', hx1.ne', hxy.ne']; ring)
        (fun x hx ↦ (diffmain3_bounds (lt_of_lt_of_le ha hx.1) hy1).2)
      have hpos : 0 < a * (b + 1) ^ (b + 1) * (a + y) ^ (a + y) /
          (b * (a + 1) ^ (a + 1) * (b + y) ^ (b + y)) := by positivity
      have heq :
          ((b + 1) * Real.log (b + 1) - (b + y) * Real.log (b + y) - Real.log b) -
              ((a + 1) * Real.log (a + 1) - (a + y) * Real.log (a + y) - Real.log a) =
            Real.log (a * (b + 1) ^ (b + 1) * (a + y) ^ (a + y) /
              (b * (a + 1) ^ (a + 1) * (b + y) ^ (b + y))) := by
        rw [Real.log_div (by positivity) (by positivity),
          Real.log_mul (by positivity) (by positivity),
          Real.log_mul ha.ne' (by positivity), Real.log_mul (by positivity) (by positivity),
          Real.log_mul hb.ne' (by positivity),
          Real.log_rpow hb1, Real.log_rpow hay, Real.log_rpow ha1, Real.log_rpow hby]
        ring
      rwa [heq, Real.exp_log hpos] at h

private lemma hasDerivAt_main4 {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    HasDerivAt
      (fun t : ℝ ↦ (1 - 1 / y) * (t * Real.log t - (t + y) * Real.log (t + y)) - Real.log t)
      ((1 - 1 / y) * Real.log (x / (x + y)) - 1 / x) x := by
  have hxy : 0 < x + y := by linarith
  have h1 := (hasDerivAt_id' x).mul (Real.hasDerivAt_log hx.ne')
  have h2 := ((hasDerivAt_id' x).add_const y).mul (((hasDerivAt_id' x).add_const y).log hxy.ne')
  refine (((h1.sub h2).const_mul (1 - 1 / y)).sub (Real.hasDerivAt_log hx.ne')).congr_deriv ?_
  rw [Real.log_div hx.ne' hxy.ne']; field_simp [hx.ne', hxy.ne']; ring

private lemma exp_main4 {a b y : ℝ} (ha : 0 < a) (hb : 0 < b) (hy : 0 < y) :
    Real.exp (((1 - 1 / y) * (b * Real.log b - (b + y) * Real.log (b + y)) - Real.log b) -
        ((1 - 1 / y) * (a * Real.log a - (a + y) * Real.log (a + y)) - Real.log a)) =
      (a / b) * (b ^ b * (a + y) ^ (a + y) / (a ^ a * (b + y) ^ (b + y))) ^ (1 - 1 / y) := by
  have hay : 0 < a + y := by linarith
  have hby : 0 < b + y := by linarith
  have h_log :
      Real.log (b ^ b * (a + y) ^ (a + y) / (a ^ a * (b + y) ^ (b + y))) =
        b * Real.log b - a * Real.log a - (b + y) * Real.log (b + y) +
          (a + y) * Real.log (a + y) := by
    rw [Real.log_div (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),
      Real.log_rpow hb, Real.log_rpow hay, Real.log_rpow ha, Real.log_rpow hby]
    ring
  rw [show ((1 - 1 / y) * (b * Real.log b - (b + y) * Real.log (b + y)) - Real.log b) -
        ((1 - 1 / y) * (a * Real.log a - (a + y) * Real.log (a + y)) - Real.log a) =
      Real.log (a / b) +
        Real.log (b ^ b * (a + y) ^ (a + y) / (a ^ a * (b + y) ^ (b + y))) * (1 - 1 / y) by
      rw [Real.log_div ha.ne' hb.ne', h_log]; ring,
    Real.exp_add, Real.exp_log (div_pos ha hb), ← Real.rpow_def_of_pos (by positivity)]

/-- Jensen-type upper bound on `beta b y / beta a y` for `0 < a < b` and `0 < y ≤ 1`. -/
theorem ratio_upper_jensen_of_le_one {a b y : ℝ} (ha : 0 < a) (hab : a < b) (hy0 : 0 < y)
    (hy1 : y ≤ 1) :
    ProbabilityTheory.beta b y / ProbabilityTheory.beta a y ≤
      (a / b) * (b ^ b * (a + y) ^ (a + y) / (a ^ a * (b + y) ^ (b + y))) ^ (1 - 1 / y) := by
  have h := beta_div_le_of_deriv_le ha hab hy0
    (fun x hx ↦ hasDerivAt_main4 (lt_of_lt_of_le ha hx.1) hy0)
    (fun x hx ↦ diffmain4_of_le_one (lt_of_lt_of_le ha hx.1) hy0 hy1)
  rwa [exp_main4 ha (lt_trans ha hab) hy0] at h

/-- Jensen-type lower bound on `beta b y / beta a y` for `0 < a < b` and `1 < y`. -/
theorem ratio_lower_jensen_of_one_lt {a b y : ℝ} (ha : 0 < a) (hab : a < b) (hy : 1 < y) :
    (a / b) * (b ^ b * (a + y) ^ (a + y) / (a ^ a * (b + y) ^ (b + y))) ^ (1 - 1 / y) ≤
      ProbabilityTheory.beta b y / ProbabilityTheory.beta a y := by
  have hy0 : 0 < y := by linarith
  have h := le_beta_div_of_le_deriv ha hab hy0
    (fun x hx ↦ hasDerivAt_main4 (lt_of_lt_of_le ha hx.1) hy0)
    (fun x hx ↦ diffmain4_of_one_lt (lt_of_lt_of_le ha hx.1) hy)
  rwa [exp_main4 ha (lt_trans ha hab) hy0] at h

/-- Improved two-sided diagonal beta-ratio bounds for `0 < a < b`:
`exp (2 * (a - b)) * (a / b) ≤ beta b b / beta a a ≤
  exp (a - b) * (a / b) * ((2 * b + 1) / (2 * a + 1)) ^ (1 / 2)`. -/
theorem diagonal_ratio_bounds_improved {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    Real.exp (2 * (a - b)) * (a / b) ≤
        ProbabilityTheory.beta b b / ProbabilityTheory.beta a a ∧
      ProbabilityTheory.beta b b / ProbabilityTheory.beta a a ≤
        Real.exp (a - b) * (a / b) * ((2 * b + 1) / (2 * a + 1)) ^ (1 / 2 : ℝ) := by
  have hb : 0 < b := lt_trans ha hab
  have ha2 : 0 < 2 * a + 1 := by linarith
  have hb2 : 0 < 2 * b + 1 := by linarith
  refine ⟨?_, ?_⟩
  · have h := le_beta_self_div_of_le_deriv ha hab
      (L := fun t ↦ -2 * t - Real.log t) (L' := fun t ↦ -2 - 1 / t)
      (fun x hx ↦ by
        have hx0 : 0 < x := lt_of_lt_of_le ha hx.1
        refine (((hasDerivAt_id' x).const_mul (-2 : ℝ)).sub
          (Real.hasDerivAt_log hx0.ne')).congr_deriv (by field_simp [hx0.ne']))
      (fun x hx ↦ (diffquotient200 (lt_of_lt_of_le ha hx.1)).1)
    rw [show (-2 * b - Real.log b) - (-2 * a - Real.log a) =
        2 * (a - b) + Real.log (a / b) by rw [Real.log_div ha.ne' hb.ne']; ring,
      Real.exp_add, Real.exp_log (div_pos ha hb)] at h
    exact h
  · have h := beta_self_div_le_of_deriv_le ha hab
      (U := fun t ↦ -t + (1 / 2 : ℝ) * Real.log (2 * t + 1) - Real.log t)
      (U' := fun t ↦ -1 + 1 / (2 * t + 1) - 1 / t)
      (fun x hx ↦ by
        have hx0 : 0 < x := lt_of_lt_of_le ha hx.1
        have hx2 : 0 < 2 * x + 1 := by linarith
        have h2 := ((((hasDerivAt_id' x).const_mul 2).add_const 1).log hx2.ne').const_mul
          (1 / 2 : ℝ)
        refine (((hasDerivAt_id' x).neg.add h2).sub (Real.hasDerivAt_log hx0.ne')).congr_deriv
          (by field_simp [hx0.ne', hx2.ne']))
      (fun x hx ↦ (diffquotient200 (lt_of_lt_of_le ha hx.1)).2)
    rw [show (-b + (1 / 2 : ℝ) * Real.log (2 * b + 1) - Real.log b) -
          (-a + (1 / 2 : ℝ) * Real.log (2 * a + 1) - Real.log a) =
        (a - b + Real.log (a / b)) + Real.log ((2 * b + 1) / (2 * a + 1)) * (1 / 2 : ℝ) by
        rw [Real.log_div ha.ne' hb.ne', Real.log_div hb2.ne' ha2.ne']; ring,
      Real.exp_add, Real.exp_add, Real.exp_log (div_pos ha hb),
      ← Real.rpow_def_of_pos (div_pos hb2 ha2)] at h
    exact h

end Papers.arxiv_2508_02327

end
