module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaohan Zhu, Mesrob I. Ohannessian, and
   Nathan Srebro, "Tight Bounds on the Binomial CDF, and the Minimum of i.i.d Binomials, in
   terms of KL-Divergence", arXiv:2502.18611 (v1), https://arxiv.org/abs/2502.18611v1. Original
   paper copyright (c) 2025 the authors, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5,
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import PaperLib.InformationTheory.KullbackLeibler.DivergenceBounds
public import PaperLib.Statistics.Sequential.InformationBound
public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Probability.Distributions.Binomial

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Finite-Sample KL-Divergence Bounds on the Binomial Tail

This module formalizes base-2 binary Kullback–Leibler divergence `Papers.arxiv_2502_18611.klBits`,
base-2 binary Shannon entropy `Papers.arxiv_2502_18611.binEntropyBits`, the scaled binomial
distribution `Papers.arxiv_2502_18611.scaledBinomial`, binary type classes
`Papers.arxiv_2502_18611.binaryTypeClass`, finite-sample upper and lower KL bounds on the binomial
cumulative distribution function, and shared confidence-radius and empirical-minimum definitions
(`Papers.arxiv_2502_18611.klDelta`, `Papers.arxiv_2502_18611.klDeltaUpper`,
`Papers.arxiv_2502_18611.sampleMin`).

## Main declarations

- `Papers.arxiv_2502_18611.klBits`, `Papers.arxiv_2502_18611.klBits_eq_binaryKLDiv_div_log_two`,
  `Papers.arxiv_2502_18611.klBits_coe_eq_toReal_binaryKL_div_log_two`,
  `Papers.arxiv_2502_18611.strictAntiOn_klBits_Icc_left`,
  `Papers.arxiv_2502_18611.strictMonoOn_klBits_Icc_right`,
  `Papers.arxiv_2502_18611.exists_klBits_eq_of_mem_Ioc`.
- `Papers.arxiv_2502_18611.binEntropyBits`, `Papers.arxiv_2502_18611.klBits_sub_klBits`,
  `Papers.arxiv_2502_18611.binEntropyBits_sub_le`,
  `Papers.arxiv_2502_18611.binEntropyBits_one_div_lt`.
- `Papers.arxiv_2502_18611.scaledBinomial`, `Papers.arxiv_2502_18611.scaledBinomial_real_Iic`,
  `Papers.arxiv_2502_18611.hasLaw_empiricalMean_bernoulli`,
  `Papers.arxiv_2502_18611.binaryTypeClass`,
  `Papers.arxiv_2502_18611.choose_mul_pow_le_rpow_klBits`,
  `Papers.arxiv_2502_18611.one_div_add_one_mul_rpow_klBits_le_choose_mul_pow`,
  `Papers.arxiv_2502_18611.one_div_sq_add_one_mul_rpow_klBits_le_choose_mul_pow`.
- `Papers.arxiv_2502_18611.prob_scaledBinomial_le_pos`,
  `Papers.arxiv_2502_18611.logb_prob_scaledBinomial_le_upper_sanov`,
  `Papers.arxiv_2502_18611.prob_scaledBinomial_le_upper_chernoff`,
  `Papers.arxiv_2502_18611.logb_prob_scaledBinomial_le_upper_chernoff`,
  `Papers.arxiv_2502_18611.prob_scaledBinomial_ge_upper_chernoff`,
  `Papers.arxiv_2502_18611.logb_prob_scaledBinomial_le_upper_no_posPart`,
  `Papers.arxiv_2502_18611.logb_prob_scaledBinomial_le_lower_rounded`,
  `Papers.arxiv_2502_18611.logb_prob_scaledBinomial_le_lower`,
  `Papers.arxiv_2502_18611.prob_scaledBinomial_le_lower`,
  `Papers.arxiv_2502_18611.logb_prob_scaledBinomial_le_mem_Icc`.
- `Papers.arxiv_2502_18611.klDelta`, `Papers.arxiv_2502_18611.klDeltaUpper`,
  `Papers.arxiv_2502_18611.klDeltaUpper_le_klDelta`,
  `Papers.arxiv_2502_18611.one_lt_klDeltaUpper`, `Papers.arxiv_2502_18611.one_lt_klDelta`,
  `Papers.arxiv_2502_18611.pos_of_klDelta_lt_logb`, `Papers.arxiv_2502_18611.logb_log_lt_logb`,
  `Papers.arxiv_2502_18611.sampleMin`, `Papers.arxiv_2502_18611.ae_sampleMin_mem_Icc`.
- `Papers.arxiv_2502_18611.scaledBinomial_three_threeQuarters_tail_benchmark`,
  `Papers.arxiv_2502_18611.empiricalMean_bernoulli_four_half_tail_benchmark`.

## Source correspondence

From `main.tex` (`arXiv:2502.18611v1`):
- Lemma 1 (`\label{lemma}`): `Papers.arxiv_2502_18611.logb_prob_scaledBinomial_le_mem_Icc` (with
  `Papers.arxiv_2502_18611.hasLaw_empiricalMean_bernoulli`, line 55, and
  `Papers.arxiv_2502_18611.binaryTypeClass` /
  `Papers.arxiv_2502_18611.one_div_sq_add_one_mul_rpow_klBits_le_choose_mul_pow`, lines 64–74).
- `\eqref{eqn1}`: `Papers.arxiv_2502_18611.logb_prob_scaledBinomial_le_upper_sanov` (and Chernoff
  sharpening `Papers.arxiv_2502_18611.logb_prob_scaledBinomial_le_upper_chernoff`).
- `\eqref{*}`: `Papers.arxiv_2502_18611.logb_prob_scaledBinomial_le_lower_rounded`.
- `\eqref{eq:cdflower}`: `Papers.arxiv_2502_18611.logb_prob_scaledBinomial_le_lower` and
  `Papers.arxiv_2502_18611.prob_scaledBinomial_le_lower` (via
  `Papers.arxiv_2502_18611.klBits_sub_klBits`, `Papers.arxiv_2502_18611.binEntropyBits_one_div_lt`,
  and `Papers.arxiv_2502_18611.binEntropyBits_sub_le`, lines 90–95).
- Binomial-tail part of the first unlabelled remark (`lines 309–311`):
  `Papers.arxiv_2502_18611.logb_prob_scaledBinomial_le_upper_no_posPart`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology unitInterval

namespace Papers.arxiv_2502_18611

/-! ### Base-2 binary KL divergence and binary Shannon entropy -/

/-- Base-2 binary Kullback–Leibler divergence (in bits) between Bernoulli parameters `a, p : ℝ`,
defined by `a * log_2 (a / p) + (1 - a) * log_2 ((1 - a) / (1 - p))`. -/
noncomputable def klBits (a p : ℝ) : ℝ :=
  a * Real.logb 2 (a / p) + (1 - a) * Real.logb 2 ((1 - a) / (1 - p))

theorem klBits_def (a p : ℝ) :
    klBits a p = a * Real.logb 2 (a / p) + (1 - a) * Real.logb 2 ((1 - a) / (1 - p)) := by rfl

/-- Conversion from natural-logarithm `InformationTheory.binaryKLDiv` (nats) to `klBits` (bits). -/
theorem klBits_eq_binaryKLDiv_div_log_two (a p : ℝ) :
    klBits a p = InformationTheory.binaryKLDiv a p / Real.log 2 := by
  rw [klBits_def, InformationTheory.binaryKLDiv_def, ← Real.log_div_log, ← Real.log_div_log]; ring

@[simp, grind =] theorem klBits_self (p : ℝ) : klBits p p = 0 := by
  rw [klBits_eq_binaryKLDiv_div_log_two, InformationTheory.binaryKLDiv_self, zero_div]

@[simp, grind =] theorem klBits_zero_left (p : ℝ) : klBits 0 p = -Real.logb 2 (1 - p) := by
  simp [klBits_def]

@[simp, grind =] theorem klBits_one_left (p : ℝ) : klBits 1 p = -Real.logb 2 p := by
  simp [klBits_def]

/-- Reflection symmetry `klBits (1 - a) (1 - p) = klBits a p`. -/
theorem klBits_one_sub (a p : ℝ) : klBits (1 - a) (1 - p) = klBits a p := by
  rw [klBits_eq_binaryKLDiv_div_log_two, klBits_eq_binaryKLDiv_div_log_two,
    InformationTheory.binaryKLDiv_one_sub]

/-- Nonnegativity of `klBits a p` for `a ∈ [0, 1]` and `p ∈ (0, 1)`. -/
theorem klBits_nonneg {a p : ℝ} (ha : a ∈ Set.Icc 0 1) (hp : p ∈ Set.Ioo 0 1) :
    0 ≤ klBits a p := by
  rw [klBits_eq_binaryKLDiv_div_log_two]
  exact div_nonneg (InformationTheory.binaryKLDiv_nonneg ha hp) (Real.log_pos one_lt_two).le

/-- On `a ∈ [0, 1]` and `p ∈ (0, 1)`, `klBits a p = 0` if and only if `a = p`. -/
theorem klBits_eq_zero_iff {a p : ℝ} (ha : a ∈ Set.Icc 0 1) (hp : p ∈ Set.Ioo 0 1) :
    klBits a p = 0 ↔ a = p := by
  rw [klBits_eq_binaryKLDiv_div_log_two, div_eq_zero_iff,
    or_iff_left (Real.log_pos one_lt_two).ne', InformationTheory.binaryKLDiv_eq_zero_iff ha hp]

/-- On `a ∈ [0, 1]` and `p ∈ (0, 1)`, `0 < klBits a p` if and only if `a ≠ p`. -/
theorem klBits_pos_iff {a p : ℝ} (ha : a ∈ Set.Icc 0 1) (hp : p ∈ Set.Ioo 0 1) :
    0 < klBits a p ↔ a ≠ p := by
  rw [klBits_eq_binaryKLDiv_div_log_two, div_pos_iff_of_pos_right (Real.log_pos one_lt_two),
    InformationTheory.binaryKLDiv_pos_iff ha hp]

/-- Bridge between `klBits` on `unitInterval` and `InformationTheory.binaryKL` for `0 < p < 1`. -/
theorem klBits_coe_eq_toReal_binaryKL_div_log_two (a : unitInterval) {p : unitInterval}
    (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) :
    klBits a p = (InformationTheory.binaryKL a p).toReal / Real.log 2 := by
  rw [InformationTheory.binaryKL_of_pos_of_lt_one a hp0 hp1, ← InformationTheory.binaryKLDiv_def,
    ENNReal.toReal_ofReal (InformationTheory.binaryKLDiv_nonneg ⟨a.2.1, a.2.2⟩ ⟨hp0, hp1⟩),
    klBits_eq_binaryKLDiv_div_log_two]

/-- Base-2 binary Shannon entropy (in bits), defined by `Real.binEntropy a / Real.log 2`. -/
noncomputable def binEntropyBits (a : ℝ) : ℝ := Real.binEntropy a / Real.log 2

theorem binEntropyBits_def (a : ℝ) : binEntropyBits a = Real.binEntropy a / Real.log 2 := by rfl

@[simp, grind =] theorem binEntropyBits_zero : binEntropyBits 0 = 0 := by simp [binEntropyBits_def]

@[simp, grind =] theorem binEntropyBits_one : binEntropyBits 1 = 0 := by simp [binEntropyBits_def]

@[simp, grind =] theorem binEntropyBits_two_inv : binEntropyBits 2⁻¹ = 1 := by
  rw [binEntropyBits_def, Real.binEntropy_two_inv, div_self (Real.log_pos one_lt_two).ne']

/-- Symmetry of base-2 binary entropy around `1 / 2`: `binEntropyBits (1 - a) = binEntropyBits a`.
-/
theorem binEntropyBits_one_sub (a : ℝ) : binEntropyBits (1 - a) = binEntropyBits a := by
  rw [binEntropyBits_def, binEntropyBits_def, Real.binEntropy_one_sub]

/-- Base-2 binary entropy is nonnegative on `[0, 1]`. -/
theorem binEntropyBits_nonneg {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) : 0 ≤ binEntropyBits a :=
  div_nonneg (Real.binEntropy_nonneg ha0 ha1) (Real.log_pos one_lt_two).le

/-- Base-2 binary entropy is at most `1` bit for every real argument `a`. -/
theorem binEntropyBits_le_one (a : ℝ) : binEntropyBits a ≤ 1 :=
  (div_le_one (Real.log_pos one_lt_two)).mpr Real.binEntropy_le_log_two

private lemma mul_logb_div_eq_sub {x y : ℝ} (hy : y ≠ 0) :
    x * Real.logb 2 (x / y) = x * Real.logb 2 x - x * Real.logb 2 y := by
  by_cases hx : x = 0 <;> [simp [hx]; (rw [Real.logb_div hx hy]; ring)]

private lemma klBits_eq_neg_binEntropyBits_sub (a : ℝ) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    klBits a p = -binEntropyBits a - a * Real.logb 2 p - (1 - a) * Real.logb 2 (1 - p) := by
  rw [klBits_def, mul_logb_div_eq_sub hp0.ne', mul_logb_div_eq_sub (sub_pos.mpr hp1).ne',
    binEntropyBits_def, Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, Real.negMulLog,
    Real.negMulLog, ← Real.log_div_log, ← Real.log_div_log, ← Real.log_div_log, ← Real.log_div_log]
  ring

/-- Exact perturbation identity for `klBits` in its first argument when `0 < p < 1`. -/
theorem klBits_sub_klBits {a b p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    klBits b p - klBits a p =
      (a - b) * Real.logb 2 (p / (1 - p)) + (binEntropyBits a - binEntropyBits b) := by
  rw [klBits_eq_neg_binEntropyBits_sub b hp0 hp1, klBits_eq_neg_binEntropyBits_sub a hp0 hp1,
    Real.logb_div hp0.ne' (sub_pos.mpr hp1).ne']; ring

/-- Continuity of `a ↦ klBits a p` on `ℝ` for every `p ∈ (0, 1)`. -/
theorem continuous_klBits_left {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    Continuous (fun a ↦ klBits a p) := by
  have hfun : (fun a ↦ klBits a p) = fun a ↦ -(Real.binEntropy a / Real.log 2) -
      a * Real.logb 2 p - (1 - a) * Real.logb 2 (1 - p) :=
    funext fun a ↦ klBits_eq_neg_binEntropyBits_sub a hp0 hp1
  rw [hfun]; fun_prop

private lemma hasDerivAt_klBits_left {a p : ℝ} (ha0 : a ≠ 0) (ha1 : a ≠ 1)
    (hp0 : 0 < p) (hp1 : p < 1) :
    HasDerivAt (fun x ↦ klBits x p)
      (((Real.log a - Real.log p) + (Real.log (1 - p) - Real.log (1 - a))) / Real.log 2) a := by
  have hfun : (fun x ↦ klBits x p) =
      fun x ↦ (-Real.binEntropy x - x * Real.log p - (1 - x) * Real.log (1 - p)) / Real.log 2 := by
    ext x; rw [klBits_eq_neg_binEntropyBits_sub x hp0 hp1, binEntropyBits_def, ← Real.log_div_log,
      ← Real.log_div_log]; ring
  rw [hfun]
  have hnum : HasDerivAt
      (fun x ↦ -Real.binEntropy x - x * Real.log p - (1 - x) * Real.log (1 - p))
      (-(Real.log (1 - a) - Real.log a) - 1 * Real.log p - (0 - 1) * Real.log (1 - p)) a :=
    (((Real.hasDerivAt_binEntropy ha0 ha1).neg).sub
      ((hasDerivAt_id a).mul_const (Real.log p))).sub
      (((hasDerivAt_const a (1 : ℝ)).sub (hasDerivAt_id a)).mul_const (Real.log (1 - p)))
  convert hnum.div_const (Real.log 2) using 1; ring

/-- Strict antitonicity of `a ↦ klBits a p` on `[0, p]` for `p ∈ (0, 1)`. -/
theorem strictAntiOn_klBits_Icc_left {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    StrictAntiOn (fun a ↦ klBits a p) (Set.Icc 0 p) := by
  refine strictAntiOn_of_deriv_neg (convex_Icc 0 p) (continuous_klBits_left hp0 hp1).continuousOn ?_
  intro a ha; rw [interior_Icc] at ha
  rw [(hasDerivAt_klBits_left ha.1.ne' (ha.2.trans hp1).ne hp0 hp1).deriv]
  refine div_neg_of_neg_of_pos ?_ (Real.log_pos one_lt_two)
  linarith [Real.log_lt_log ha.1 ha.2,
    Real.log_lt_log (sub_pos.mpr hp1) (by linarith [ha.2] : 1 - p < 1 - a)]

/-- Strict monotonicity of `a ↦ klBits a p` on `[p, 1]` for `p ∈ (0, 1)`. -/
theorem strictMonoOn_klBits_Icc_right {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    StrictMonoOn (fun a ↦ klBits a p) (Set.Icc p 1) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc p 1) (continuous_klBits_left hp0 hp1).continuousOn ?_
  intro a ha; rw [interior_Icc] at ha
  rw [(hasDerivAt_klBits_left (hp0.trans ha.1).ne' ha.2.ne hp0 hp1).deriv]
  refine div_pos ?_ (Real.log_pos one_lt_two)
  linarith [Real.log_lt_log hp0 ha.1,
    Real.log_lt_log (sub_pos.mpr ha.2) (by linarith [ha.1] : 1 - a < 1 - p)]

/-- Intermediate-value inversion of `klBits · p` on `[0, p)` for `p ∈ (0, 1)` and
`0 < v ≤ klBits 0 p`. -/
theorem exists_klBits_eq_of_mem_Ioc {p v : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hv0 : 0 < v) (hvp : v ≤ klBits 0 p) :
    ∃ a ∈ Set.Ico 0 p, klBits a p = v := by
  have hv_mem : v ∈ Set.Icc (klBits p p) (klBits 0 p) := by rw [klBits_self]; exact ⟨hv0.le, hvp⟩
  obtain ⟨a, ha_mem, ha_eq⟩ := intermediate_value_Icc' hp0.le (f := fun a ↦ klBits a p)
    (continuous_klBits_left hp0 hp1).continuousOn hv_mem
  refine ⟨a, ⟨ha_mem.1, ha_mem.2.lt_of_ne ?_⟩, ha_eq⟩
  rintro rfl; dsimp only at ha_eq; rw [klBits_self] at ha_eq; linarith

/-- Strict upper bound `binEntropyBits (1 / n) < (2 / n) * log_2 n` for all integers `n ≥ 3`. -/
theorem binEntropyBits_one_div_lt {n : ℕ} (hn : 3 ≤ n) :
    binEntropyBits (1 / (n : ℝ)) < (2 / (n : ℝ)) * Real.logb 2 n := by
  have hx3 : (3 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
  set x : ℝ := (n : ℝ)
  have hx_pos : 0 < x := by linarith
  have hx1_pos : 0 < x - 1 := by linarith
  have hlog_gt_one : 1 < Real.log x :=
    (Real.lt_log_iff_exp_lt hx_pos).mpr (Real.exp_one_lt_three.trans_le hx3)
  have hlog_ratio : Real.log ((1 - 1 / x)⁻¹) ≤ 1 / (x - 1) := by
    rw [show (1 - 1 / x)⁻¹ = x / (x - 1) by field_simp [hx_pos.ne', hx1_pos.ne']]
    refine (Real.log_le_sub_one_of_pos (div_pos hx_pos hx1_pos)).trans_eq ?_
    field_simp [hx1_pos.ne']; ring
  have hterm2 : -(1 - 1 / x) * Real.log (1 - 1 / x) ≤ 1 / x := by
    rw [show -(1 - 1 / x) * Real.log (1 - 1 / x) = ((x - 1) / x) * Real.log ((1 - 1 / x)⁻¹) by
      rw [Real.log_inv, show 1 - 1 / x = (x - 1) / x by field_simp [hx_pos.ne']]; ring]
    exact (mul_le_mul_of_nonneg_left hlog_ratio (div_nonneg hx1_pos.le hx_pos.le)).trans_eq
      (by field_simp [hx_pos.ne', hx1_pos.ne'])
  have hent : Real.binEntropy (1 / x) < (2 / x) * Real.log x := by
    have hdef : Real.binEntropy (1 / x) =
        (1 / x) * Real.log x + (-(1 - 1 / x) * Real.log (1 - 1 / x)) := by
      rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, Real.negMulLog, Real.negMulLog,
        one_div, Real.log_inv]; ring
    have h1x : 1 / x < (1 / x) * Real.log x :=
      lt_mul_of_one_lt_right (one_div_pos.mpr hx_pos) hlog_gt_one
    linarith [show (1 / x) * Real.log x + (1 / x) * Real.log x = (2 / x) * Real.log x by ring]
  rw [binEntropyBits_def, ← Real.log_div_log, ← mul_div_assoc]
  exact div_lt_div_of_pos_right hent (Real.log_pos one_lt_two)

private lemma binEntropy_sub_le {a b : ℝ} (hb0 : 0 ≤ b) (hba : b ≤ a) (ha1 : a ≤ 1) :
    Real.binEntropy a - Real.binEntropy b ≤ Real.binEntropy (a - b) := by
  rcases (hb0.trans hba).eq_or_lt with ha0 | ha_pos
  · have hb_eq : b = 0 := le_antisymm (hba.trans ha0.symm.le) hb0
    subst hb_eq; simp [← ha0]
  · set t : ℝ := b / a; set s : ℝ := (a - b) / a
    have hts : t + s = 1 := by dsimp [t, s]; rw [← add_div, add_sub_cancel, div_self ha_pos.ne']
    have hc1 := Real.strictConcave_binEntropy.concaveOn.2 ⟨ha_pos.le, ha1⟩ ⟨le_rfl, zero_le_one⟩
      (div_nonneg hb0 ha_pos.le) (div_nonneg (sub_nonneg.mpr hba) ha_pos.le) hts
    have hc2 := Real.strictConcave_binEntropy.concaveOn.2 ⟨ha_pos.le, ha1⟩ ⟨le_rfl, zero_le_one⟩
      (div_nonneg (sub_nonneg.mpr hba) ha_pos.le) (div_nonneg hb0 ha_pos.le) (by linarith)
    simp only [smul_eq_mul, mul_zero, add_zero, Real.binEntropy_zero] at hc1 hc2
    rw [show t * a = b from div_mul_cancel₀ b ha_pos.ne'] at hc1
    rw [show s * a = a - b from div_mul_cancel₀ (a - b) ha_pos.ne'] at hc2
    linarith [show t * Real.binEntropy a + s * Real.binEntropy a = Real.binEntropy a by
      rw [← add_mul, hts, one_mul]]

/-- Concave increment bound on base-2 binary entropy: for `0 < n`, `0 ≤ b ≤ a ≤ 1`, and
`a - b ≤ 1 / n`, `binEntropyBits a - binEntropyBits b ≤ (2 / n) * log_2 (n + 1)`. -/
theorem binEntropyBits_sub_le {n : ℕ} {a b : ℝ} (hn : 0 < n)
    (hb0 : 0 ≤ b) (hba : b ≤ a) (ha1 : a ≤ 1) (hd : a - b ≤ 1 / (n : ℝ)) :
    binEntropyBits a - binEntropyBits b ≤ (2 / (n : ℝ)) * Real.logb 2 (n + 1) := by
  have hsub : binEntropyBits a - binEntropyBits b ≤ binEntropyBits (a - b) := by
    rw [binEntropyBits_def, binEntropyBits_def, binEntropyBits_def, ← sub_div]
    exact div_le_div_of_nonneg_right (binEntropy_sub_le hb0 hba ha1) (Real.log_pos one_lt_two).le
  refine hsub.trans ?_
  by_cases hn3 : 3 ≤ n
  · have hinv_le : 1 / (n : ℝ) ≤ 2⁻¹ := by
      rw [one_div]
      exact inv_anti₀ zero_lt_two (by linarith [Nat.ofNat_le_cast (α := ℝ).mpr hn3])
    have hmono : binEntropyBits (a - b) ≤ binEntropyBits (1 / (n : ℝ)) := by
      rw [binEntropyBits_def, binEntropyBits_def]
      exact div_le_div_of_nonneg_right
        (Real.binEntropy_strictMonoOn.monotoneOn ⟨sub_nonneg.mpr hba, hd.trans hinv_le⟩
          ⟨by positivity, hinv_le⟩ hd) (Real.log_pos one_lt_two).le
    have hlog_le : Real.logb 2 n ≤ Real.logb 2 (n + 1) :=
      Real.logb_le_logb_of_le one_lt_two (Nat.cast_pos.mpr hn) (by linarith)
    exact hmono.trans ((binEntropyBits_one_div_lt hn3).le.trans
      (mul_le_mul_of_nonneg_left hlog_le (by positivity)))
  · interval_cases n
    · exact (binEntropyBits_le_one (a - b)).trans (by norm_num [Real.logb_self_eq_one one_lt_two])
    · refine (binEntropyBits_le_one (a - b)).trans ?_
      have h1 : (1 : ℝ) < Real.logb 2 3 :=
        (Real.logb_self_eq_one one_lt_two).symm.trans_lt
          (Real.logb_lt_logb one_lt_two zero_lt_two (by norm_num))
      norm_num; exact h1.le

/-! ### Scaled binomial distribution and the method of types -/

/-- Scaled binomial distribution `(1 / n) Bin(n, p)` on `ℝ`, defined as the pushforward of
`ProbabilityTheory.binomial n p` along `k ↦ (k : ℝ) / n`. -/
noncomputable def scaledBinomial (n : ℕ) (p : unitInterval) : Measure ℝ :=
  (ProbabilityTheory.binomial n p).map (fun k : ℕ ↦ (k : ℝ) / n)

theorem scaledBinomial_def (n : ℕ) (p : unitInterval) :
    scaledBinomial n p = (ProbabilityTheory.binomial n p).map (fun k : ℕ ↦ (k : ℝ) / n) := by rfl

/-- `scaledBinomial n p` is a probability measure on `ℝ`. -/
instance instIsProbabilityMeasureScaledBinomial (n : ℕ) (p : unitInterval) :
    IsProbabilityMeasure (scaledBinomial n p) := by
  rw [scaledBinomial_def]; infer_instance

private lemma scaledBinomial_real_apply (n : ℕ) (p : unitInterval) {s : Set ℝ}
    (hs : MeasurableSet s) [DecidablePred (· ∈ s)] :
    (scaledBinomial n p).real s =
      ∑ k ∈ (Finset.Iic n).filter (fun k : ℕ ↦ (k : ℝ) / n ∈ s),
        (n.choose k : ℝ) * (p : ℝ) ^ k * (1 - (p : ℝ)) ^ (n - k) := by
  classical
  rw [scaledBinomial_def,
    map_measureReal_apply (Measurable.of_discrete : Measurable (fun k : ℕ ↦ (k : ℝ) / n)) hs,
    ← integral_indicator_one .of_discrete, ProbabilityTheory.integral_binomial]
  simp only [Set.indicator_apply, Set.mem_preimage, Pi.one_apply, smul_eq_mul, mul_ite, mul_one,
    mul_zero, Finset.sum_filter]

/-- Point-mass formula for `scaledBinomial n p` at `(k : ℝ) / n` when `0 < n`. -/
theorem scaledBinomial_real_singleton {n : ℕ} (hn : 0 < n) (k : ℕ) (p : unitInterval) :
    (scaledBinomial n p).real {((k : ℝ) / n)} =
      (n.choose k : ℝ) * (p : ℝ) ^ k * (1 - (p : ℝ)) ^ (n - k) := by
  classical
  rw [scaledBinomial_real_apply n p (measurableSet_singleton _)]
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  by_cases hk : k ≤ n
  · rw [show (Finset.Iic n).filter (fun m : ℕ ↦ (m : ℝ) / n ∈ ({(k : ℝ) / n} : Set ℝ)) = {k} by
      ext m; simp only [Finset.mem_filter, Finset.mem_Iic, Set.mem_singleton_iff, div_left_inj₀ hn0,
        Nat.cast_inj, Finset.mem_singleton]; exact ⟨fun h ↦ h.2, fun h ↦ ⟨h ▸ hk, h⟩⟩,
      Finset.sum_singleton]
  · rw [show (Finset.Iic n).filter (fun m : ℕ ↦ (m : ℝ) / n ∈ ({(k : ℝ) / n} : Set ℝ)) = ∅ by
      ext m; simp only [Finset.mem_filter, Finset.mem_Iic, Set.mem_singleton_iff, div_left_inj₀ hn0,
        Nat.cast_inj, Finset.notMem_empty, iff_false]; rintro ⟨hmn, rfl⟩; exact hk hmn,
      Finset.sum_empty, Nat.choose_eq_zero_of_lt (not_le.mp hk)]; simp

/-- Cumulative distribution function formula for `scaledBinomial n p` on `Set.Iic a`. -/
theorem scaledBinomial_real_Iic (n : ℕ) (p : unitInterval) (a : ℝ) :
    (scaledBinomial n p).real (Set.Iic a) =
      ∑ k ∈ (Finset.Iic n).filter (fun k : ℕ ↦ (k : ℝ) / n ≤ a),
        (n.choose k : ℝ) * (p : ℝ) ^ k * (1 - (p : ℝ)) ^ (n - k) := by
  classical
  simpa only [Set.mem_Iic] using scaledBinomial_real_apply n p measurableSet_Iic

/-- Point mass of `scaledBinomial n p` at `0` when `0 < n`. -/
theorem scaledBinomial_real_zero {n : ℕ} (hn : 0 < n) (p : unitInterval) :
    (scaledBinomial n p).real {0} = (1 - (p : ℝ)) ^ n := by
  rw [show (0 : ℝ) = ((0 : ℕ) : ℝ) / n by simp, scaledBinomial_real_singleton hn 0 p]; simp

/-- Point mass of `scaledBinomial n p` at `1` when `0 < n`. -/
theorem scaledBinomial_real_one {n : ℕ} (hn : 0 < n) (p : unitInterval) :
    (scaledBinomial n p).real {1} = (p : ℝ) ^ n := by
  rw [show (1 : ℝ) = (n : ℝ) / n from (div_self (Nat.cast_ne_zero.mpr hn.ne')).symm,
    scaledBinomial_real_singleton hn n p]; simp

/-- Strict positivity of `(scaledBinomial n p).real (Set.Iic a)` when `0 < n`, `p < 1`, and
`0 ≤ a`. -/
theorem scaledBinomial_real_Iic_pos {n : ℕ} {p : unitInterval} {a : ℝ}
    (hn : 0 < n) (hp1 : (p : ℝ) < 1) (ha0 : 0 ≤ a) :
    0 < (scaledBinomial n p).real (Set.Iic a) := by
  have hp_pos : 0 < (1 - (p : ℝ)) ^ n := pow_pos (sub_pos.mpr hp1) n
  rw [← scaledBinomial_real_zero hn p] at hp_pos
  exact hp_pos.trans_le (measureReal_mono (Set.singleton_subset_iff.mpr ha0))

/-- Binary type class of length `n` and Hamming weight `k`: the finite set of sequences
`x : Fin n → Bool` having exactly `k` coordinates equal to `true`. -/
def binaryTypeClass (n k : ℕ) : Finset (Fin n → Bool) :=
  Finset.univ.filter (fun x ↦ (Finset.univ.filter (fun i ↦ x i = true)).card = k)

theorem binaryTypeClass_def (n k : ℕ) :
    binaryTypeClass n k =
      Finset.univ.filter (fun x ↦ (Finset.univ.filter (fun i ↦ x i = true)).card = k) := by rfl

@[simp, grind =] theorem mem_binaryTypeClass {n k : ℕ} {x : Fin n → Bool} :
    x ∈ binaryTypeClass n k ↔ (Finset.univ.filter (fun i ↦ x i = true)).card = k := by
  simp [binaryTypeClass_def]

/-- Cardinality of the binary type class `binaryTypeClass n k` equals `n.choose k`. -/
@[simp, grind =]
theorem card_binaryTypeClass (n k : ℕ) : (binaryTypeClass n k).card = n.choose k := by
  have hbij : (binaryTypeClass n k).card =
      ((Finset.univ : Finset (Fin n)).powersetCard k).card := by
    refine Finset.card_bij (fun x _ ↦ Finset.univ.filter (fun i : Fin n ↦ x i = true)) ?_ ?_ ?_
    · intro x hx
      exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, mem_binaryTypeClass.mp hx⟩
    · intro x₁ _ x₂ _ h; funext i
      have hi := Finset.ext_iff.mp h i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      cases hx₁ : x₁ i <;> cases hx₂ : x₂ i <;> simp_all
    · intro s hs; rw [Finset.mem_powersetCard] at hs
      refine ⟨fun i ↦ decide (i ∈ s), mem_binaryTypeClass.mpr ?_, by ext i; simp⟩
      convert hs.2 using 2; ext i; simp
  rw [hbij, Finset.card_powersetCard, Finset.card_fin]

private lemma pi_bernoulliMeasure_real_singleton {n : ℕ} (p : unitInterval) (x : Fin n → Bool) :
    (Measure.pi fun (_ : Fin n) ↦ ProbabilityTheory.bernoulliMeasure true false p).real {x} =
      (p : ℝ) ^ (Finset.univ.filter (fun i ↦ x i = true)).card *
        (1 - (p : ℝ)) ^ (n - (Finset.univ.filter (fun i ↦ x i = true)).card) := by
  rw [measureReal_def, show ({x} : Set (Fin n → Bool)) = Set.univ.pi (fun i : Fin n ↦ {x i}) by
    ext y; simp [funext_iff], Measure.pi_pi, ENNReal.toReal_prod]
  have hterm (i : Fin n) : ((ProbabilityTheory.bernoulliMeasure true false p) {x i}).toReal =
      if x i = true then (p : ℝ) else 1 - (p : ℝ) := by
    rw [← measureReal_def]; cases x i <;> simp
  simp_rw [hterm, Finset.prod_ite, Finset.prod_const]; congr 2
  have hadd := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin n))) (fun i ↦ x i = true)
  rw [Finset.card_fin] at hadd; omega

/-- Probability of `binaryTypeClass n k` under
`Measure.pi fun (_ : Fin n) ↦ bernoulliMeasure true false p`. -/
theorem pi_bernoulliMeasure_real_binaryTypeClass (n k : ℕ) (p : unitInterval) :
    (Measure.pi fun (_ : Fin n) ↦ ProbabilityTheory.bernoulliMeasure true false p).real
        (binaryTypeClass n k : Set (Fin n → Bool)) =
      (n.choose k : ℝ) * (p : ℝ) ^ k * (1 - (p : ℝ)) ^ (n - k) := by
  set Q := Measure.pi fun (_ : Fin n) ↦ ProbabilityTheory.bernoulliMeasure true false p
  rw [show (binaryTypeClass n k : Set (Fin n → Bool)) =
      ⋃ x ∈ binaryTypeClass n k, ({x} : Set (Fin n → Bool)) by ext x; simp,
    measureReal_biUnion_finset (fun _ _ _ _ hxy ↦ Set.disjoint_singleton.mpr hxy)
      (fun _ _ ↦ measurableSet_singleton _)]
  have hcongr : ∀ x ∈ binaryTypeClass n k, Q.real {x} = (p : ℝ) ^ k * (1 - (p : ℝ)) ^ (n - k) :=
    fun x hx ↦ by rw [pi_bernoulliMeasure_real_singleton p x, mem_binaryTypeClass.mp hx]
  rw [Finset.sum_congr rfl hcongr, Finset.sum_const, card_binaryTypeClass, nsmul_eq_mul, mul_assoc]

/-- Empirical-mean representation of `scaledBinomial n p` on `(Fin n → Bool, Measure.pi ...)`. -/
theorem hasLaw_empiricalMean_bernoulli (n : ℕ) (p : unitInterval) :
    HasLaw (fun x : Fin n → Bool ↦ (∑ i : Fin n, if x i then (1 : ℝ) else 0) / n)
      (scaledBinomial n p)
      (Measure.pi fun (_ : Fin n) ↦ ProbabilityTheory.bernoulliMeasure true false p) := by
  set Q := Measure.pi fun (_ : Fin n) ↦ ProbabilityTheory.bernoulliMeasure true false p
  let W : (Fin n → Bool) → ℕ := fun x ↦ (Finset.univ.filter (fun i ↦ x i = true)).card
  have hW_law : HasLaw W (ProbabilityTheory.binomial n p) Q := by
    refine ⟨Measurable.of_discrete.aemeasurable, Measure.ext_of_singleton fun k ↦ ?_⟩
    rw [← ENNReal.ofReal_toReal (measure_ne_top (Q.map W) {k}),
      ← ENNReal.ofReal_toReal (measure_ne_top (ProbabilityTheory.binomial n p) {k}),
      ← measureReal_def, ← measureReal_def, ProbabilityTheory.binomial_real_singleton,
      map_measureReal_apply .of_discrete (measurableSet_singleton k),
      show W ⁻¹' {k} = (binaryTypeClass n k : Set (Fin n → Bool)) by ext x; simp [W],
      pi_bernoulliMeasure_real_binaryTypeClass]
  have hcomp : HasLaw ((fun k : ℕ ↦ (k : ℝ) / n) ∘ W) (scaledBinomial n p) Q := by
    rw [scaledBinomial_def]; exact (hasLaw_map Measurable.of_discrete.aemeasurable).comp hW_law
  exact hcomp.congr (ae_of_all _ fun x ↦ by simp only [Function.comp_apply, W, Finset.sum_boole])

private lemma sum_choose_mul_pow_one_sub (q : ℝ) (n : ℕ) :
    ∑ j ∈ Finset.range (n + 1), (n.choose j : ℝ) * q ^ j * (1 - q) ^ (n - j) = 1 := by
  have hbin := add_pow q (1 - q) n
  rw [add_sub_cancel, one_pow] at hbin
  exact (Finset.sum_congr rfl fun j _ ↦ by ring).trans hbin.symm

private lemma rpow_neg_mul_neg_logb {n : ℕ} {x : ℝ} (hx : 0 < x) :
    (2 : ℝ) ^ (-(n : ℝ) * -Real.logb 2 x) = x ^ n := by
  rw [show -(n : ℝ) * -Real.logb 2 x = Real.logb 2 (x ^ n) by rw [Real.logb_pow]; ring]
  exact Real.rpow_logb zero_lt_two (by norm_num) (pow_pos hx n)

private lemma rpow_neg_mul_klBits_eq {n k : ℕ} {p : unitInterval} (hn : 0 < n) (hk0 : 0 < k)
    (hkn : k < n) (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) :
    (2 : ℝ) ^ (-(n : ℝ) * klBits ((k : ℝ) / n) p) =
      ((p : ℝ) ^ k * (1 - (p : ℝ)) ^ (n - k)) /
        (((k : ℝ) / n) ^ k * (1 - (k : ℝ) / n) ^ (n - k)) := by
  set q : ℝ := (k : ℝ) / n
  have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hq0 : 0 < q := div_pos (Nat.cast_pos.mpr hk0) hn_pos
  have hq1 : q < 1 := (div_lt_one hn_pos).mpr (Nat.cast_lt.mpr hkn)
  have h1q : 0 < 1 - q := sub_pos.mpr hq1
  have h1p : 0 < 1 - (p : ℝ) := sub_pos.mpr hp1
  have hnq : (n : ℝ) * q = k := mul_div_cancel₀ _ hn_pos.ne'
  have hn1q : (n : ℝ) * (1 - q) = (n - k : ℕ) := by rw [Nat.cast_sub hkn.le]; linarith
  have hrhs_pos : 0 < ((p : ℝ) ^ k * (1 - (p : ℝ)) ^ (n - k)) / (q ^ k * (1 - q) ^ (n - k)) :=
    div_pos (mul_pos (pow_pos hp0 k) (pow_pos h1p (n - k)))
      (mul_pos (pow_pos hq0 k) (pow_pos h1q (n - k)))
  rw [← Real.logb_eq_iff_rpow_eq zero_lt_two (by norm_num) hrhs_pos, klBits_def,
    Real.logb_div (mul_pos (pow_pos hp0 k) (pow_pos h1p (n - k))).ne'
      (mul_pos (pow_pos hq0 k) (pow_pos h1q (n - k))).ne',
    Real.logb_mul (pow_pos hp0 k).ne' (pow_pos h1p (n - k)).ne',
    Real.logb_mul (pow_pos hq0 k).ne' (pow_pos h1q (n - k)).ne',
    Real.logb_pow, Real.logb_pow, Real.logb_pow, Real.logb_pow,
    Real.logb_div hq0.ne' hp0.ne', Real.logb_div h1q.ne' h1p.ne']
  linear_combination (Real.logb 2 q - Real.logb 2 p) * hnq +
    (Real.logb 2 (1 - q) - Real.logb 2 (1 - p)) * hn1q

private lemma binomial_term_le_at_empirical_mode {n k j : ℕ} (hk0 : 0 < k) (hkn : k < n)
    (hj : j ≤ n) :
    (n.choose j : ℝ) * ((k : ℝ) / n) ^ j * (1 - (k : ℝ) / n) ^ (n - j) ≤
      (n.choose k : ℝ) * ((k : ℝ) / n) ^ k * (1 - (k : ℝ) / n) ^ (n - k) := by
  have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr (hk0.trans hkn)
  let g : ℕ → ℝ := fun m ↦ (n.choose m : ℝ) * (k : ℝ) ^ m * ((n - k : ℕ) : ℝ) ^ (n - m)
  have hgf : ∀ m ≤ n,
      (n.choose m : ℝ) * ((k : ℝ) / n) ^ m * (1 - (k : ℝ) / n) ^ (n - m) = g m / (n : ℝ) ^ n := by
    intro m hm; dsimp [g]
    rw [show 1 - (k : ℝ) / n = ((n - k : ℕ) : ℝ) / n by
      rw [Nat.cast_sub hkn.le, sub_div, div_self hn_pos.ne'], div_pow, div_pow]
    field_simp [hn_pos.ne']
    rw [← show (n : ℝ) ^ m * (n : ℝ) ^ (n - m) = (n : ℝ) ^ n by
      rw [← pow_add, Nat.add_sub_of_le hm]]; ring
  rw [hgf j hj, hgf k hkn.le]; refine div_le_div_of_nonneg_right ?_ (pow_nonneg hn_pos.le n)
  have hrel : ∀ m < n,
      g (m + 1) * (((m : ℝ) + 1) * (n - k : ℕ)) = g m * (((n - m : ℕ) : ℝ) * k) := by
    intro m hm
    have hnat : n.choose (m + 1) * k ^ (m + 1) * (n - k) ^ (n - (m + 1)) * ((m + 1) * (n - k)) =
        n.choose m * k ^ m * (n - k) ^ (n - m) * ((n - m) * k) := by
      have hch := Nat.choose_succ_right_eq n m
      have hsub : n - m = n - (m + 1) + 1 := by omega
      calc n.choose (m + 1) * k ^ (m + 1) * (n - k) ^ (n - (m + 1)) * ((m + 1) * (n - k))
          = (n.choose (m + 1) * (m + 1)) * (k ^ m * k) * ((n - k) ^ (n - (m + 1)) * (n - k)) := by
              ring
        _ = (n.choose m * (n - m)) * (k ^ m * k) * ((n - k) ^ (n - (m + 1)) * (n - k)) := by
              rw [← hch]
        _ = n.choose m * k ^ m * (n - k) ^ (n - (m + 1) + 1) * ((n - m) * k) := by ring
        _ = n.choose m * k ^ m * (n - k) ^ (n - m) * ((n - m) * k) := by rw [← hsub]
    dsimp [g]; exact_mod_cast hnat
  have hg_nonneg : ∀ m, 0 ≤ g m := fun m ↦ by dsimp [g]; positivity
  have hnk_pos : 0 < ((n - k : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.sub_pos_of_lt hkn)
  have hup : ∀ m < k, g m ≤ g (m + 1) := fun m hmk ↦ by
    have hmn : m < n := hmk.trans hkn
    refine le_of_mul_le_mul_right ?_ (mul_pos (by positivity : (0 : ℝ) < (m : ℝ) + 1) hnk_pos)
    rw [hrel m hmn]; refine mul_le_mul_of_nonneg_left ?_ (hg_nonneg m)
    rw [Nat.cast_sub hkn.le, Nat.cast_sub hmn.le]
    have hm1 : (m : ℝ) + 1 ≤ k := by exact_mod_cast hmk
    nlinarith [show (0 : ℝ) < k from Nat.cast_pos.mpr hk0]
  have hdown : ∀ m, k ≤ m → m < n → g (m + 1) ≤ g m := fun m hkm hmn ↦ by
    refine le_of_mul_le_mul_right ?_ (mul_pos (by positivity : (0 : ℝ) < (m : ℝ) + 1) hnk_pos)
    rw [hrel m hmn]; refine mul_le_mul_of_nonneg_left ?_ (hg_nonneg m)
    rw [Nat.cast_sub hkn.le, Nat.cast_sub hmn.le]
    nlinarith [Nat.cast_le (α := ℝ).mpr hkm, Nat.cast_lt (α := ℝ).mpr hkn]
  rcases le_or_gt j k with hjk | hkj
  · suffices ∀ d, j + d ≤ k → g j ≤ g (j + d) by
      simpa [Nat.add_sub_of_le hjk] using this (k - j) (by omega)
    intro d; induction d with
    | zero => simp
    | succ d ih => exact fun _ ↦ (ih (by omega)).trans (hup (j + d) (by omega))
  · suffices ∀ d, k + d ≤ n → g (k + d) ≤ g k by
      simpa [Nat.add_sub_of_le hkj.le] using this (j - k) (by omega)
    intro d; induction d with
    | zero => simp
    | succ d ih => exact fun _ ↦ (hdown (k + d) (by omega) (by omega)).trans (ih (by omega))

/-- Cover–Thomas type-class probability upper bound: for `0 < n`, `k ≤ n`, and `p ∈ (0, 1)`,
`(n.choose k) * p^k * (1 - p)^(n - k) ≤ 2^(-n * klBits (k / n) p)`. -/
theorem choose_mul_pow_le_rpow_klBits {n k : ℕ} {p : unitInterval}
    (hn : 0 < n) (hk : k ≤ n) (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) :
    (n.choose k : ℝ) * (p : ℝ) ^ k * (1 - (p : ℝ)) ^ (n - k) ≤
      (2 : ℝ) ^ (-(n : ℝ) * klBits ((k : ℝ) / n) p) := by
  rcases hk.eq_or_lt with rfl | hkn
  · rw [div_self (Nat.cast_ne_zero.mpr hn.ne'), klBits_one_left, rpow_neg_mul_neg_logb hp0]; simp
  · rcases k.eq_zero_or_pos with rfl | hk0
    · rw [Nat.cast_zero, zero_div, klBits_zero_left, rpow_neg_mul_neg_logb (sub_pos.mpr hp1)]; simp
    · rw [rpow_neg_mul_klBits_eq hn hk0 hkn hp0 hp1]
      set q : ℝ := (k : ℝ) / n
      have hq0 : 0 < q := div_pos (Nat.cast_pos.mpr hk0) (Nat.cast_pos.mpr hn)
      have hq1 : q < 1 := (div_lt_one (Nat.cast_pos.mpr hn)).mpr (Nat.cast_lt.mpr hkn)
      rw [le_div_iff₀ (mul_pos (pow_pos hq0 k) (pow_pos (sub_pos.mpr hq1) (n - k)))]
      have hle_one : (n.choose k : ℝ) * q ^ k * (1 - q) ^ (n - k) ≤ 1 :=
        (Finset.single_le_sum (f := fun j ↦ (n.choose j : ℝ) * q ^ j * (1 - q) ^ (n - j))
          (fun j _ ↦ mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hq0.le j))
            (pow_nonneg (sub_pos.mpr hq1).le (n - j)))
          (Finset.mem_range.mpr (Nat.lt_succ_of_le hkn.le))).trans
          (sum_choose_mul_pow_one_sub q n).le
      nlinarith [mul_nonneg (pow_nonneg hp0.le k) (pow_nonneg (sub_pos.mpr hp1).le (n - k))]

/-- Sharp `(n + 1)⁻¹` Cover–Thomas type-class probability lower bound for `0 < n`, `k ≤ n`, and
`p ∈ (0, 1)`. -/
theorem one_div_add_one_mul_rpow_klBits_le_choose_mul_pow {n k : ℕ} {p : unitInterval}
    (hn : 0 < n) (hk : k ≤ n) (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) :
    (1 / ((n : ℝ) + 1)) * (2 : ℝ) ^ (-(n : ℝ) * klBits ((k : ℝ) / n) p) ≤
      (n.choose k : ℝ) * (p : ℝ) ^ k * (1 - (p : ℝ)) ^ (n - k) := by
  have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have h1le : 1 / ((n : ℝ) + 1) ≤ 1 :=
    div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]) hn1_pos.le
  rcases hk.eq_or_lt with rfl | hkn
  · rw [div_self (Nat.cast_ne_zero.mpr hn.ne'), klBits_one_left, rpow_neg_mul_neg_logb hp0]
    simpa using mul_le_of_le_one_left (pow_nonneg hp0.le k) h1le
  · rcases k.eq_zero_or_pos with rfl | hk0
    · rw [Nat.cast_zero, zero_div, klBits_zero_left, rpow_neg_mul_neg_logb (sub_pos.mpr hp1)]
      simpa using mul_le_of_le_one_left (pow_nonneg (sub_pos.mpr hp1).le n) h1le
    · rw [rpow_neg_mul_klBits_eq hn hk0 hkn hp0 hp1]
      set q : ℝ := (k : ℝ) / n
      have hq0 : 0 < q := div_pos (Nat.cast_pos.mpr hk0) (Nat.cast_pos.mpr hn)
      have hq1 : q < 1 := (div_lt_one (Nat.cast_pos.mpr hn)).mpr (Nat.cast_lt.mpr hkn)
      have hmode : 1 / ((n : ℝ) + 1) ≤ (n.choose k : ℝ) * q ^ k * (1 - q) ^ (n - k) := by
        rw [div_le_iff₀ hn1_pos]
        refine (sum_choose_mul_pow_one_sub q n).symm.le.trans
          ((Finset.sum_le_sum fun j hj ↦ binomial_term_le_at_empirical_mode hk0 hkn
            (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))).trans_eq ?_)
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring
      rw [← mul_div_assoc,
        div_le_iff₀ (mul_pos (pow_pos hq0 k) (pow_pos (sub_pos.mpr hq1) (n - k)))]
      nlinarith [mul_nonneg (pow_nonneg hp0.le k) (pow_nonneg (sub_pos.mpr hp1).le (n - k))]

/-- Quadratic `(n + 1)⁻²` Cover–Thomas type-class probability lower bound for `0 < n`, `k ≤ n`,
and `p ∈ (0, 1)`. -/
theorem one_div_sq_add_one_mul_rpow_klBits_le_choose_mul_pow {n k : ℕ} {p : unitInterval}
    (hn : 0 < n) (hk : k ≤ n) (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) :
    (1 / ((n : ℝ) + 1) ^ 2) * (2 : ℝ) ^ (-(n : ℝ) * klBits ((k : ℝ) / n) p) ≤
      (n.choose k : ℝ) * (p : ℝ) ^ k * (1 - (p : ℝ)) ^ (n - k) := by
  have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  refine le_trans (mul_le_mul_of_nonneg_right (one_div_le_one_div_of_le hn1_pos ?_)
    (Real.rpow_nonneg zero_le_two _))
    (one_div_add_one_mul_rpow_klBits_le_choose_mul_pow hn hk hp0 hp1)
  nlinarith [Nat.cast_nonneg (α := ℝ) n]

/-! ### Finite-sample binomial tail bounds in terms of KL divergence -/

private lemma sum_binomial_le_rpow_klBits {n : ℕ} {p : unitInterval} {a : ℝ}
    (hn : 0 < n) (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) (ha0 : 0 ≤ a) (hap : a ≤ p) :
    (scaledBinomial n p).real (Set.Iic a) ≤ (2 : ℝ) ^ (-(n : ℝ) * klBits a p) := by
  rcases ha0.eq_or_lt with rfl | ha_pos
  · rw [scaledBinomial_real_Iic, klBits_zero_left, rpow_neg_mul_neg_logb (sub_pos.mpr hp1)]
    have hfilt : (Finset.Iic n).filter (fun k : ℕ ↦ (k : ℝ) / n ≤ 0) = {0} := by
      ext k; simp only [Finset.mem_filter, Finset.mem_Iic, Finset.mem_singleton]
      refine ⟨fun ⟨_, hle⟩ ↦ Nat.eq_zero_of_le_zero ?_, fun hk ↦ ⟨hk ▸ Nat.zero_le n, by simp [hk]⟩⟩
      have hk0 : (k : ℝ) ≤ 0 := by
        linarith [(div_le_iff₀ (Nat.cast_pos (α := ℝ).mpr hn)).mp hle]
      exact Nat.cast_le (α := ℝ).mp (by simpa using hk0)
    rw [hfilt, Finset.sum_singleton]; simp
  · rcases hap.eq_or_lt with rfl | hap_lt
    · rw [klBits_self, mul_zero, Real.rpow_zero]; exact measureReal_le_one
    · rw [scaledBinomial_real_Iic]
      set r₁ : ℝ := (p : ℝ) / a; set r₂ : ℝ := (1 - (p : ℝ)) / (1 - a)
      have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
      have h1a : 0 < 1 - a := sub_pos.mpr (hap_lt.trans hp1)
      have hr₁_pos : 0 < r₁ := div_pos hp0 ha_pos
      have hr₂_pos : 0 < r₂ := div_pos (sub_pos.mpr hp1) h1a
      have hrpow_eq : r₁ ^ (a * n) * r₂ ^ ((1 - a) * n) = (2 : ℝ) ^ (-(n : ℝ) * klBits a p) := by
        have hlhs_pos : 0 < r₁ ^ (a * n) * r₂ ^ ((1 - a) * n) :=
          mul_pos (Real.rpow_pos_of_pos hr₁_pos _) (Real.rpow_pos_of_pos hr₂_pos _)
        symm
        rw [← Real.logb_eq_iff_rpow_eq zero_lt_two (by norm_num) hlhs_pos,
          Real.logb_mul (Real.rpow_pos_of_pos hr₁_pos _).ne' (Real.rpow_pos_of_pos hr₂_pos _).ne',
          Real.logb_rpow_eq_mul_logb_of_pos hr₁_pos, Real.logb_rpow_eq_mul_logb_of_pos hr₂_pos,
          klBits_def, show r₁ = (a / (p : ℝ))⁻¹ by dsimp [r₁]; rw [inv_div],
          show r₂ = ((1 - a) / (1 - (p : ℝ)))⁻¹ by dsimp [r₂]; rw [inv_div],
          Real.logb_inv, Real.logb_inv]; ring
      have hterm : ∀ k ∈ (Finset.Iic n).filter (fun k : ℕ ↦ (k : ℝ) / n ≤ a),
          (n.choose k : ℝ) * (p : ℝ) ^ k * (1 - (p : ℝ)) ^ (n - k) ≤
            ((n.choose k : ℝ) * a ^ k * (1 - a) ^ (n - k)) *
              (2 : ℝ) ^ (-(n : ℝ) * klBits a p) := by
        intro k hk; simp only [Finset.mem_filter, Finset.mem_Iic] at hk
        have hb1 : r₁ ^ k ≤ r₁ ^ (a * n) := by
          rw [← Real.rpow_natCast]
          exact Real.rpow_le_rpow_of_exponent_le ((one_le_div ha_pos).mpr hap)
            ((div_le_iff₀ hn_pos).mp hk.2)
        have hb2 : r₂ ^ (n - k) ≤ r₂ ^ ((1 - a) * n) := by
          rw [← Real.rpow_natCast]
          exact Real.rpow_le_rpow_of_exponent_ge hr₂_pos ((div_le_one h1a).mpr (by linarith))
            (by rw [Nat.cast_sub hk.1]; linarith [(div_le_iff₀ hn_pos).mp hk.2])
        have hrew : (n.choose k : ℝ) * (p : ℝ) ^ k * (1 - (p : ℝ)) ^ (n - k) =
            ((n.choose k : ℝ) * a ^ k * (1 - a) ^ (n - k)) * (r₁ ^ k * r₂ ^ (n - k)) := by
          have hp_eq : (p : ℝ) = a * r₁ := (mul_div_cancel₀ _ ha_pos.ne').symm
          have h1p_eq : 1 - (p : ℝ) = (1 - a) * r₂ := (mul_div_cancel₀ _ h1a.ne').symm
          rw [h1p_eq, hp_eq, mul_pow, mul_pow]; ring
        rw [hrew, ← hrpow_eq]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul hb1 hb2 (pow_nonneg hr₂_pos.le _) (Real.rpow_nonneg hr₁_pos.le _))
          (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg ha_pos.le k))
            (pow_nonneg h1a.le (n - k)))
      refine (Finset.sum_le_sum hterm).trans ?_
      rw [← Finset.sum_mul]
      refine (mul_le_mul_of_nonneg_right
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun k _ _ ↦
          mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg ha_pos.le k))
            (pow_nonneg h1a.le (n - k)))
        (Real.rpow_nonneg zero_le_two _)).trans_eq ?_
      rw [← Nat.range_succ_eq_Iic, sum_choose_mul_pow_one_sub a n, one_mul]

section TailBounds

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {n : ℕ} {p : unitInterval} {X : Ω → ℝ}

/-- Any random variable with law `scaledBinomial n p` almost surely takes values of the form
`(k : ℝ) / n` with `k ≤ n`. -/
theorem ae_range_of_hasLaw_scaledBinomial (hX : HasLaw X (scaledBinomial n p) P) :
    ∀ᵐ ω ∂P, ∃ k ≤ n, X ω = (k : ℝ) / n := by
  refine ae_of_ae_map (p := fun y ↦ ∃ m ≤ n, y = (m : ℝ) / n) hX.aemeasurable ?_
  rw [hX.map_eq, scaledBinomial_def]
  have hs : MeasurableSet {y : ℝ | ∃ m ≤ n, y = (m : ℝ) / n} := by
    convert ((Set.finite_Iic n).image (fun m : ℕ ↦ (m : ℝ) / n)).measurableSet using 1
    ext y; simp [eq_comm]
  rw [ae_map_iff (Measurable.of_discrete.aemeasurable) hs]
  filter_upwards [ProbabilityTheory.ae_le_of_hasLaw_binomial HasLaw.id] with k hk
  exact ⟨k, hk, rfl⟩

/-- Any random variable with law `scaledBinomial n p` (`0 < n`) almost surely lies in `[0, 1]`. -/
theorem ae_mem_Icc_of_hasLaw_scaledBinomial (hn : 0 < n) (hX : HasLaw X (scaledBinomial n p) P) :
    ∀ᵐ ω ∂P, X ω ∈ Set.Icc (0 : ℝ) 1 := by
  filter_upwards [ae_range_of_hasLaw_scaledBinomial hX] with ω ⟨k, hk, hω⟩
  rw [hω]; exact ⟨by positivity, (div_le_one (Nat.cast_pos.mpr hn)).mpr (Nat.cast_le.mpr hk)⟩

/-- Strict positivity of `P.real {ω | X ω ≤ a}` for `X` with law `scaledBinomial n p` (`0 < n`,
`p < 1`, `0 ≤ a`). -/
theorem prob_scaledBinomial_le_pos {a : ℝ} (hn : 0 < n) (hp1 : (p : ℝ) < 1) (ha0 : 0 ≤ a)
    (hX : HasLaw X (scaledBinomial n p) P) :
    0 < P.real {ω | X ω ≤ a} := by
  rw [hX.measureReal_eq measurableSet_Iic]; exact scaledBinomial_real_Iic_pos hn hp1 ha0

/-- Multiplicative Chernoff–Hoeffding upper bound on the lower tail of `scaledBinomial n p`. -/
theorem prob_scaledBinomial_le_upper_chernoff {a : ℝ}
    (hn : 0 < n) (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) (ha0 : 0 ≤ a) (hap : a ≤ p)
    (hX : HasLaw X (scaledBinomial n p) P) :
    P.real {ω | X ω ≤ a} ≤ (2 : ℝ) ^ (-(n : ℝ) * klBits a p) := by
  rw [hX.measureReal_eq measurableSet_Iic]; exact sum_binomial_le_rpow_klBits hn hp0 hp1 ha0 hap

/-- Logarithmic Chernoff–Hoeffding upper bound on the lower tail of `scaledBinomial n p`. -/
theorem logb_prob_scaledBinomial_le_upper_chernoff {a : ℝ}
    (hn : 0 < n) (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) (ha0 : 0 ≤ a) (hap : a ≤ p)
    (hX : HasLaw X (scaledBinomial n p) P) :
    Real.logb 2 (P.real {ω | X ω ≤ a}) ≤ -(n : ℝ) * klBits a p :=
  (Real.logb_le_iff_le_rpow one_lt_two (prob_scaledBinomial_le_pos hn hp1 ha0 hX)).mpr
    (prob_scaledBinomial_le_upper_chernoff hn hp0 hp1 ha0 hap hX)

/-- Multiplicative Chernoff–Hoeffding upper bound on the upper tail of `scaledBinomial n p`. -/
theorem prob_scaledBinomial_ge_upper_chernoff {b : ℝ}
    (hn : 0 < n) (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) (hpb : (p : ℝ) ≤ b) (hb1 : b ≤ 1)
    (hX : HasLaw X (scaledBinomial n p) P) :
    P.real {ω | b ≤ X ω} ≤ (2 : ℝ) ^ (-(n : ℝ) * klBits b p) := by
  classical
  rw [hX.measureReal_eq measurableSet_Ici, show {x : ℝ | b ≤ x} = Set.Ici b from rfl]
  have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  set q : unitInterval := unitInterval.symm p
  have hsymm : (scaledBinomial n p).real (Set.Ici b) =
      (scaledBinomial n q).real (Set.Iic (1 - b)) := by
    rw [scaledBinomial_real_apply n p measurableSet_Ici, scaledBinomial_real_Iic]
    refine Finset.sum_bij (fun k _ ↦ n - k) ?_ ?_ ?_ ?_
    · intro k hk; simp only [Finset.mem_filter, Finset.mem_Iic, Set.mem_Ici] at hk ⊢
      refine ⟨Nat.sub_le n k, ?_⟩; rw [Nat.cast_sub hk.1, sub_div, div_self hn_pos.ne']; linarith
    · intro k₁ hk₁ k₂ hk₂ heq; simp only [Finset.mem_filter, Finset.mem_Iic] at hk₁ hk₂; omega
    · intro j hj; simp only [Finset.mem_filter, Finset.mem_Iic] at hj
      refine ⟨n - j, Finset.mem_filter.mpr ⟨Finset.mem_Iic.mpr (Nat.sub_le n j), ?_⟩,
        Nat.sub_sub_self hj.1⟩
      rw [Set.mem_Ici, Nat.cast_sub hj.1, sub_div, div_self hn_pos.ne']; linarith
    · intro k hk; simp only [Finset.mem_filter, Finset.mem_Iic] at hk
      rw [Nat.choose_symm hk.1, Nat.sub_sub_self hk.1, unitInterval.coe_symm_eq, sub_sub_cancel]
      ring
  rw [hsymm, ← klBits_one_sub b p, ← unitInterval.coe_symm_eq]
  exact sum_binomial_le_rpow_klBits hn (by rw [unitInterval.coe_symm_eq]; linarith)
    (by rw [unitInterval.coe_symm_eq]; linarith) (sub_nonneg.mpr hb1)
    (by rw [unitInterval.coe_symm_eq]; linarith)

/-- Sanov upper bound on `log_2 (P.real {ω | X ω ≤ a})` for `0 < n`, `0 < p < 1`, and `0 ≤ a ≤ p`.
-/
theorem logb_prob_scaledBinomial_le_upper_sanov {a : ℝ}
    (hn : 0 < n) (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) (ha0 : 0 ≤ a) (hap : a ≤ p)
    (hX : HasLaw X (scaledBinomial n p) P) :
    Real.logb 2 (P.real {ω | X ω ≤ a}) ≤ -(n : ℝ) * klBits a p + 2 * Real.logb 2 (n + 1) := by
  linarith [logb_prob_scaledBinomial_le_upper_chernoff hn hp0 hp1 ha0 hap hX,
    Real.logb_nonneg one_lt_two (by linarith [Nat.cast_nonneg (α := ℝ) n] : (1 : ℝ) ≤ (n : ℝ) + 1)]

/-- Asymmetric upper bound on `log_2 (P.real {ω | X ω ≤ a})` omitting the positive-part odds term.
-/
theorem logb_prob_scaledBinomial_le_upper_no_posPart {a : ℝ}
    (hn : 0 < n) (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) (ha0 : 0 ≤ a) (hap : a ≤ p)
    (hX : HasLaw X (scaledBinomial n p) P) :
    Real.logb 2 (P.real {ω | X ω ≤ a}) ≤ -(n : ℝ) * klBits a p + 4 * Real.logb 2 (n + 1) := by
  linarith [logb_prob_scaledBinomial_le_upper_sanov hn hp0 hp1 ha0 hap hX,
    Real.logb_nonneg one_lt_two (by linarith [Nat.cast_nonneg (α := ℝ) n] : (1 : ℝ) ≤ (n : ℝ) + 1)]

/-- Rounded-type finite-sample lower bound on `log_2 (P.real {ω | X ω ≤ a})`. -/
theorem logb_prob_scaledBinomial_le_lower_rounded {a : ℝ}
    (hn : 0 < n) (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) (ha0 : 0 ≤ a) (hap : a ≤ p)
    (hX : HasLaw X (scaledBinomial n p) P) :
    -2 * Real.logb 2 (n + 1) - (n : ℝ) * klBits ((⌊a * n⌋₊ : ℝ) / n) p ≤
      Real.logb 2 (P.real {ω | X ω ≤ a}) := by
  have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  set k : ℕ := ⌊a * n⌋₊
  have hk_le_an : (k : ℝ) ≤ a * n := Nat.floor_le (mul_nonneg ha0 hn_pos.le)
  have han_le : a * (n : ℝ) ≤ (n : ℝ) := by nlinarith [hap.trans hp1.le]
  have hk_le_n : k ≤ n := Nat.cast_le (α := ℝ).mp (hk_le_an.trans han_le)
  have hsing_le : (n.choose k : ℝ) * (p : ℝ) ^ k * (1 - (p : ℝ)) ^ (n - k) ≤
      P.real {ω | X ω ≤ a} := by
    rw [hX.measureReal_eq measurableSet_Iic, show {x : ℝ | x ≤ a} = Set.Iic a from rfl,
      scaledBinomial_real_Iic]
    exact Finset.single_le_sum
      (f := fun j : ℕ ↦ (n.choose j : ℝ) * (p : ℝ) ^ j * (1 - (p : ℝ)) ^ (n - j))
      (fun j _ ↦ ProbabilityTheory.binomial_nonneg)
      ((Finset.mem_filter (p := fun j : ℕ ↦ (j : ℝ) / n ≤ a)).mpr
        ⟨Finset.mem_Iic.mpr hk_le_n, (div_le_iff₀ hn_pos).mpr hk_le_an⟩)
  have hcomb := (one_div_sq_add_one_mul_rpow_klBits_le_choose_mul_pow hn hk_le_n hp0 hp1).trans
    hsing_le
  have hlhs_pos : 0 < (1 / ((n : ℝ) + 1) ^ 2) * (2 : ℝ) ^ (-(n : ℝ) * klBits ((k : ℝ) / n) p) :=
    mul_pos (one_div_pos.mpr (pow_pos hn1_pos 2)) (Real.rpow_pos_of_pos zero_lt_two _)
  have hlog := Real.logb_le_logb_of_le one_lt_two hlhs_pos hcomb
  rw [Real.logb_mul (one_div_pos.mpr (pow_pos hn1_pos 2)).ne'
      (Real.rpow_pos_of_pos zero_lt_two _).ne',
    one_div, Real.logb_inv, Real.logb_pow, Real.logb_rpow zero_lt_two (by norm_num)] at hlog
  linarith

/-- Perturbed finite-sample lower bound on `log_2 (P.real {ω | X ω ≤ a})`. -/
theorem logb_prob_scaledBinomial_le_lower {a : ℝ}
    (hn : 0 < n) (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) (ha0 : 0 ≤ a) (hap : a ≤ p)
    (hX : HasLaw X (scaledBinomial n p) P) :
    -(n : ℝ) * klBits a p - 4 * Real.logb 2 (n + 1) -
        max (Real.logb 2 ((p : ℝ) / (1 - p))) 0 ≤
      Real.logb 2 (P.real {ω | X ω ≤ a}) := by
  have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  set b : ℝ := (⌊a * n⌋₊ : ℝ) / n
  have hba : b ≤ a := (div_le_iff₀ hn_pos).mpr (Nat.floor_le (mul_nonneg ha0 hn_pos.le))
  have hd : a - b ≤ 1 / (n : ℝ) := by
    have hdiv : a < b + 1 / (n : ℝ) := by
      dsimp [b]; rw [← add_div]; exact (lt_div_iff₀ hn_pos).mpr (Nat.lt_floor_add_one (a * n))
    linarith
  have hpert := klBits_sub_klBits (a := a) (b := b) hp0 hp1
  have hent := binEntropyBits_sub_le hn (by dsimp [b]; positivity) hba (hap.trans hp1.le) hd
  have hodds : (a - b) * Real.logb 2 ((p : ℝ) / (1 - p)) ≤
      (1 / (n : ℝ)) * max (Real.logb 2 ((p : ℝ) / (1 - p))) 0 :=
    (mul_le_mul_of_nonneg_left (le_max_left _ _) (sub_nonneg.mpr hba)).trans
      (mul_le_mul_of_nonneg_right hd (le_max_right _ _))
  have hmul := mul_le_mul_of_nonneg_left (show klBits b p - klBits a p ≤
      (1 / (n : ℝ)) * max (Real.logb 2 ((p : ℝ) / (1 - p))) 0 +
        (2 / (n : ℝ)) * Real.logb 2 (n + 1) by linarith) hn_pos.le
  have hsimp : (n : ℝ) * ((1 / (n : ℝ)) * max (Real.logb 2 ((p : ℝ) / (1 - p))) 0 +
      (2 / (n : ℝ)) * Real.logb 2 (n + 1)) =
      max (Real.logb 2 ((p : ℝ) / (1 - p))) 0 + 2 * Real.logb 2 (n + 1) := by
    field_simp [hn_pos.ne']
  linarith [logb_prob_scaledBinomial_le_lower_rounded hn hp0 hp1 ha0 hap hX]

/-- Multiplicative finite-sample lower bound on `P.real {ω | X ω ≤ a}`. -/
theorem prob_scaledBinomial_le_lower {a : ℝ}
    (hn : 0 < n) (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) (ha0 : 0 ≤ a) (hap : a ≤ p)
    (hX : HasLaw X (scaledBinomial n p) P) :
    (2 : ℝ) ^ (-(n : ℝ) * klBits a p - 4 * Real.logb 2 (n + 1) -
        max (Real.logb 2 ((p : ℝ) / (1 - p))) 0) ≤
      P.real {ω | X ω ≤ a} :=
  (Real.le_logb_iff_rpow_le one_lt_two (prob_scaledBinomial_le_pos hn hp1 ha0 hX)).mp
    (logb_prob_scaledBinomial_le_lower hn hp0 hp1 ha0 hap hX)

end TailBounds

/-- Two-sided finite-sample KL-divergence bound on the scaled binomial lower tail: for `0 < n`,
`0 < p < 1`, `0 ≤ a ≤ p`, and `X` distributed as `scaledBinomial n p`,
`log_2 (P.real {ω | X ω ≤ a})` lies within `4 * log_2 (n + 1) + max (log_2 (p / (1 - p))) 0` of
`-n * klBits a p`. -/
theorem logb_prob_scaledBinomial_le_mem_Icc {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n : ℕ} {p : unitInterval} {a : ℝ} {X : Ω → ℝ}
    (hn : 0 < n) (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1)
    (ha0 : 0 ≤ a) (hap : a ≤ p)
    (hX : HasLaw X (scaledBinomial n p) P) :
    Real.logb 2 (P.real {ω | X ω ≤ a}) ∈
      Set.Icc
        (-(n : ℝ) * klBits a p -
          (4 * Real.logb 2 (n + 1) + max (Real.logb 2 ((p : ℝ) / (1 - p))) 0))
        (-(n : ℝ) * klBits a p +
          (4 * Real.logb 2 (n + 1) + max (Real.logb 2 ((p : ℝ) / (1 - p))) 0)) :=
  ⟨by linarith [logb_prob_scaledBinomial_le_lower hn hp0 hp1 ha0 hap hX],
    by linarith [logb_prob_scaledBinomial_le_upper_no_posPart hn hp0 hp1 ha0 hap hX,
      le_max_right (Real.logb 2 ((p : ℝ) / (1 - p))) 0]⟩

/-! ### Confidence radii and empirical sample minimum -/

/-- Two-sided finite-sample confidence parameter
`Δ(δ, p, n) = log_2 (1 / (δ / 2)) + 4 * log_2 (n + 1) + max (log_2 (p / (1 - p))) 0`. -/
noncomputable def klDelta (δ : ℝ) (p : unitInterval) (n : ℕ) : ℝ :=
  Real.logb 2 (1 / (δ / 2)) + 4 * Real.logb 2 (n + 1) + max (Real.logb 2 ((p : ℝ) / (1 - p))) 0

theorem klDelta_def (δ : ℝ) (p : unitInterval) (n : ℕ) :
    klDelta δ p n = Real.logb 2 (1 / (δ / 2)) + 4 * Real.logb 2 (n + 1) +
      max (Real.logb 2 ((p : ℝ) / (1 - p))) 0 := by rfl

/-- Asymmetric upper-bound confidence parameter `log_2 (1 / (δ / 2)) + 4 * log_2 (n + 1)`. -/
noncomputable def klDeltaUpper (δ : ℝ) (n : ℕ) : ℝ :=
  Real.logb 2 (1 / (δ / 2)) + 4 * Real.logb 2 (n + 1)

theorem klDeltaUpper_def (δ : ℝ) (n : ℕ) :
    klDeltaUpper δ n = Real.logb 2 (1 / (δ / 2)) + 4 * Real.logb 2 (n + 1) := by rfl

/-- `klDeltaUpper δ n` is at most `klDelta δ p n`. -/
theorem klDeltaUpper_le_klDelta (δ : ℝ) (p : unitInterval) (n : ℕ) :
    klDeltaUpper δ n ≤ klDelta δ p n := by
  rw [klDelta_def, klDeltaUpper_def]; linarith [le_max_right (Real.logb 2 ((p : ℝ) / (1 - p))) 0]

/-- For every `δ ∈ (0, 1)` and `n : ℕ`, `1 < klDeltaUpper δ n`. -/
theorem one_lt_klDeltaUpper {δ : ℝ} {n : ℕ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    1 < klDeltaUpper δ n := by
  rw [klDeltaUpper_def]
  have h2 : (2 : ℝ) < 1 / (δ / 2) := by rw [lt_div_iff₀ (half_pos hδ0)]; linarith
  linarith [(Real.logb_self_eq_one one_lt_two).symm.trans_lt
    (Real.logb_lt_logb one_lt_two zero_lt_two h2),
    Real.logb_nonneg one_lt_two (by linarith [Nat.cast_nonneg (α := ℝ) n] : (1 : ℝ) ≤ (n : ℝ) + 1)]

/-- For every `δ ∈ (0, 1)`, `p : unitInterval`, and `n : ℕ`, `1 < klDelta δ p n`. -/
theorem one_lt_klDelta {δ : ℝ} {p : unitInterval} {n : ℕ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    1 < klDelta δ p n :=
  (one_lt_klDeltaUpper hδ0 hδ1).trans_le (klDeltaUpper_le_klDelta δ p n)

/-- Whenever `δ ∈ (0, 1)` and `klDelta δ p n < log_2 r` for `r : ℕ`, `0 < r`. -/
theorem pos_of_klDelta_lt_logb {δ : ℝ} {p : unitInterval} {n r : ℕ}
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (hΔ : klDelta δ p n < Real.logb 2 r) :
    0 < r := by
  by_contra! hr; obtain rfl := Nat.le_zero.mp hr
  simp only [Nat.cast_zero, Real.logb_zero] at hΔ
  linarith [one_lt_klDelta (p := p) (n := n) hδ0 hδ1]

/-- For every `δ ∈ (0, 1)`, `log_2 (log (1 / (δ / 2))) < log_2 (1 / (δ / 2))`. -/
theorem logb_log_lt_logb {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    Real.logb 2 (Real.log (1 / (δ / 2))) < Real.logb 2 (1 / (δ / 2)) := by
  set u : ℝ := 1 / (δ / 2)
  have hu2 : 2 < u := by dsimp [u]; rw [lt_div_iff₀ (half_pos hδ0)]; linarith
  exact Real.logb_lt_logb one_lt_two (Real.log_pos (by linarith))
    (by linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < u)])

/-- Pointwise sample minimum `⨅ i : Fin r, X i ω` of `X : Fin r → Ω → ℝ`. -/
noncomputable def sampleMin {Ω : Type*} {r : ℕ} (X : Fin r → Ω → ℝ) (ω : Ω) : ℝ :=
  ⨅ i : Fin r, X i ω

theorem sampleMin_def {Ω : Type*} {r : ℕ} (X : Fin r → Ω → ℝ) (ω : Ω) :
    sampleMin X ω = ⨅ i : Fin r, X i ω := by rfl

/-- Measurability of `sampleMin X` when each coordinate `X i` is measurable. -/
@[fun_prop] theorem measurable_sampleMin {Ω : Type*} [MeasurableSpace Ω] {r : ℕ}
    {X : Fin r → Ω → ℝ} (hX : ∀ i, Measurable (X i)) : Measurable (sampleMin X) :=
  Measurable.iInf hX

/-- Almost-everywhere measurability of `sampleMin X` when each coordinate `X i` is `P`-a.e.
measurable. -/
@[fun_prop] theorem aemeasurable_sampleMin {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {r : ℕ}
    {X : Fin r → Ω → ℝ} (hX : ∀ i, AEMeasurable (X i) P) : AEMeasurable (sampleMin X) P :=
  AEMeasurable.iInf hX

section SampleMin

variable {Ω : Type*} {r : ℕ}

/-- For `0 < r`, `sampleMin X ω` coincides with `Finset.univ.inf'` on `Fin r`. -/
theorem sampleMin_eq_inf' (hr : 0 < r) (X : Fin r → Ω → ℝ) (ω : Ω) :
    sampleMin X ω =
      Finset.univ.inf' (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hr))
        (fun i ↦ X i ω) := by
  set hne := Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hr)
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_inf' hne (fun i ↦ X i ω)
  have hbdd : BddBelow (Set.range (fun i : Fin r ↦ X i ω)) :=
    ⟨Finset.univ.inf' hne (fun i ↦ X i ω),
      by rintro _ ⟨i, rfl⟩; exact Finset.inf'_le _ (Finset.mem_univ i)⟩
  rw [sampleMin_def]
  exact le_antisymm ((ciInf_le hbdd i₀).trans_eq hi₀.symm)
    (@le_ciInf ℝ (Fin r) _ (Fin.pos_iff_nonempty.mp hr) _ _ fun i ↦
      Finset.inf'_le _ (Finset.mem_univ i))

@[grind =] theorem sampleMin_le_iff (hr : 0 < r) {X : Fin r → Ω → ℝ} {ω : Ω} {b : ℝ} :
    sampleMin X ω ≤ b ↔ ∃ i : Fin r, X i ω ≤ b := by
  rw [sampleMin_eq_inf' hr, Finset.inf'_le_iff]; simp

@[grind =] theorem le_sampleMin_iff (hr : 0 < r) {X : Fin r → Ω → ℝ} {ω : Ω} {a : ℝ} :
    a ≤ sampleMin X ω ↔ ∀ i : Fin r, a ≤ X i ω := by
  rw [sampleMin_eq_inf' hr, Finset.le_inf'_iff]; simp

@[grind =] theorem lt_sampleMin_iff (hr : 0 < r) {X : Fin r → Ω → ℝ} {ω : Ω} {b : ℝ} :
    b < sampleMin X ω ↔ ∀ i : Fin r, b < X i ω := by
  rw [sampleMin_eq_inf' hr, Finset.lt_inf'_iff]; simp

@[grind =] theorem sampleMin_lt_iff (hr : 0 < r) {X : Fin r → Ω → ℝ} {ω : Ω} {a : ℝ} :
    sampleMin X ω < a ↔ ∃ i : Fin r, X i ω < a := by
  rw [sampleMin_eq_inf' hr, Finset.inf'_lt_iff]; simp

end SampleMin

/-- If `0 < n`, `0 < r`, and each `X i` has marginal law `scaledBinomial n (q i)` under `P`, then
`sampleMin X` almost surely takes values in `[0, 1]`. -/
theorem ae_sampleMin_mem_Icc {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n r : ℕ} {q : Fin r → unitInterval} {X : Fin r → Ω → ℝ}
    (hn : 0 < n) (hr : 0 < r) (hX : ∀ i : Fin r, HasLaw (X i) (scaledBinomial n (q i)) P) :
    ∀ᵐ ω ∂P, sampleMin X ω ∈ Set.Icc (0 : ℝ) 1 := by
  filter_upwards [eventually_all.mpr fun i ↦ ae_mem_Icc_of_hasLaw_scaledBinomial hn (hX i)]
    with ω hω
  exact ⟨(le_sampleMin_iff hr).mpr fun i ↦ (hω i).1,
    (sampleMin_le_iff hr).mpr ⟨⟨0, hr⟩, (hω ⟨0, hr⟩).2⟩⟩

/-! ### Concrete intended-domain non-vacuity benchmarks -/

private lemma filter_Iic_div_le_one_div {n : ℕ} (hn : 1 ≤ n) :
    (Finset.Iic n).filter (fun k : ℕ ↦ (k : ℝ) / n ≤ 1 / (n : ℝ)) = {0, 1} := by
  have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  ext k; simp only [Finset.mem_filter, Finset.mem_Iic, Finset.mem_insert, Finset.mem_singleton]
  refine ⟨fun ⟨_, hle⟩ ↦ ?_, ?_⟩
  · have hk1 : (k : ℝ) ≤ 1 := (div_le_div_iff_of_pos_right hn_pos).mp hle
    have hkn : k ≤ 1 := by exact_mod_cast hk1
    omega
  · rintro (rfl | rfl)
    · exact ⟨Nat.zero_le n, by simp⟩
    · exact ⟨hn, by simp⟩

/-- Concrete benchmark for `logb_prob_scaledBinomial_le_mem_Icc` at `n = 3`, `p = 3 / 4`, and
`a = 1 / 3` on `(ℝ, scaledBinomial 3 (3 / 4))` with `X = id`, where `max (log_2 (p / (1 - p))) 0`
equals `log_2 3 > 0` and the exact lower-tail probability equals `5 / 32`. -/
theorem scaledBinomial_three_threeQuarters_tail_benchmark :
    let p : unitInterval := ⟨3 / 4, by constructor <;> norm_num⟩
    max (Real.logb 2 ((p : ℝ) / (1 - p))) 0 = Real.logb 2 3 ∧
      0 < Real.logb 2 3 ∧
      (scaledBinomial 3 p).real {x : ℝ | x ≤ 1 / 3} = 5 / 32 ∧
      Real.logb 2 ((scaledBinomial 3 p).real {x : ℝ | x ≤ 1 / 3}) ∈
        Set.Icc
          (-(3 : ℝ) * klBits (1 / 3) p -
            (4 * Real.logb 2 (3 + 1) + max (Real.logb 2 ((p : ℝ) / (1 - p))) 0))
          (-(3 : ℝ) * klBits (1 / 3) p +
            (4 * Real.logb 2 (3 + 1) + max (Real.logb 2 ((p : ℝ) / (1 - p))) 0)) := by
  intro p
  have hlog3_pos : 0 < Real.logb 2 3 := Real.logb_pos one_lt_two (by norm_num)
  have hmax : max (Real.logb 2 ((p : ℝ) / (1 - p))) 0 = Real.logb 2 3 := by
    rw [show ((p : ℝ) / (1 - p)) = 3 by change (3 / 4 : ℝ) / (1 - 3 / 4) = 3; norm_num,
      max_eq_left hlog3_pos.le]
  have hprob : (scaledBinomial 3 p).real {x : ℝ | x ≤ 1 / 3} = 5 / 32 := by
    rw [show ({x : ℝ | x ≤ 1 / 3} : Set ℝ) = Set.Iic (1 / ((3 : ℕ) : ℝ)) by norm_num; rfl,
      scaledBinomial_real_Iic, filter_Iic_div_le_one_div (by decide)]
    change ∑ k ∈ ({0, 1} : Finset ℕ),
      ((3 : ℕ).choose k : ℝ) * (3 / 4 : ℝ) ^ k * (1 - 3 / 4) ^ (3 - k) = 5 / 32
    norm_num
  exact ⟨hmax, hlog3_pos, hprob, logb_prob_scaledBinomial_le_mem_Icc (n := 3) (p := p) (a := 1 / 3)
    (X := id) (by decide) (by change (0 : ℝ) < 3 / 4; norm_num)
    (by change (3 / 4 : ℝ) < 1; norm_num) (by norm_num)
    (by change (1 / 3 : ℝ) ≤ 3 / 4; norm_num) HasLaw.id⟩

/-- Concrete benchmark for `hasLaw_empiricalMean_bernoulli` and
`logb_prob_scaledBinomial_le_mem_Icc` on `(Fin 4 → Bool, Ber(1 / 2)^4)` at `n = 4`, `p = 1 / 2`,
and `a = 1 / 4`, with exact lower-tail probability `5 / 16`. -/
theorem empiricalMean_bernoulli_four_half_tail_benchmark :
    let p : unitInterval := ⟨1 / 2, by constructor <;> norm_num⟩
    let P := Measure.pi fun (_ : Fin 4) ↦ ProbabilityTheory.bernoulliMeasure true false p
    let X : (Fin 4 → Bool) → ℝ := fun x ↦ (∑ i : Fin 4, if x i then (1 : ℝ) else 0) / 4
    P.real {x | X x ≤ 1 / 4} = 5 / 16 ∧
      Real.logb 2 (P.real {x | X x ≤ 1 / 4}) ∈
        Set.Icc
          (-(4 : ℝ) * klBits (1 / 4) p -
            (4 * Real.logb 2 (4 + 1) + max (Real.logb 2 ((p : ℝ) / (1 - p))) 0))
          (-(4 : ℝ) * klBits (1 / 4) p +
            (4 * Real.logb 2 (4 + 1) + max (Real.logb 2 ((p : ℝ) / (1 - p))) 0)) := by
  intro p P X
  have hlaw : HasLaw X (scaledBinomial 4 p) P := hasLaw_empiricalMean_bernoulli 4 p
  have hprob : P.real {x | X x ≤ 1 / 4} = 5 / 16 := by
    rw [hlaw.measureReal_eq measurableSet_Iic,
      show ({x : ℝ | x ≤ 1 / 4} : Set ℝ) = Set.Iic (1 / ((4 : ℕ) : ℝ)) by norm_num; rfl,
      scaledBinomial_real_Iic, filter_Iic_div_le_one_div (by decide)]
    change ∑ k ∈ ({0, 1} : Finset ℕ),
      ((4 : ℕ).choose k : ℝ) * (1 / 2 : ℝ) ^ k * (1 - 1 / 2) ^ (4 - k) = 5 / 16
    norm_num
  exact ⟨hprob, logb_prob_scaledBinomial_le_mem_Icc (n := 4) (p := p) (a := 1 / 4) (X := X)
    (by decide) (by change (0 : ℝ) < 1 / 2; norm_num) (by change (1 / 2 : ℝ) < 1; norm_num)
    (by norm_num) (by change (1 / 4 : ℝ) ≤ 1 / 2; norm_num) hlaw⟩

end Papers.arxiv_2502_18611
