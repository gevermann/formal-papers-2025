module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tan-Phuc Nguyen, Thai-Hung Nguyen,
   Tien-Khai Nguyen, Cong-Duy-Nguyen Nguyen, Trung-Hieu Huynh, "Applications of optimal error
   bounds for some generalized two-step iterative processes in Banach spaces", arXiv:2510.16403
   (v1), https://arxiv.org/abs/2510.16403. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_16403.Defs

import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Generalized Two-Step Iterative Processes: Invariance, Analysis, and Scaling Lemmas

Shared convex-invariance, fixed-point invariance, convergence-rate ratio, logarithmic,
series-equivalence, infinite-product, and Banach-space scaling witness lemmas for
`arXiv:2510.16403v1`, proved under standard Lean axioms.

## Source correspondence
- `OEB-2024-final.tex` §3 (`\label{Sec3}`, lines 151–166): Lemma 3.1 (`\label{lem1}`,
  `div_add_one_le_log_one_add`, `log_one_add_le`) and Lemma 3.2 (`\label{lem2}`,
  `summable_div_one_sub_mul_iff`).
- `OEB-2024-final.tex` §4 (`\label{Sec4}`, line 503): `log_sub_log_le_div`.
-/

public section

namespace Papers.arxiv_2510_16403

open Filter Function Set
open scoped BigOperators Topology

section InvarianceAndRatio
variable {X : Type*} [AddCommGroup X] [Module ℝ X]

/-- Convex-combination invariance for $T_1, T_2$ mapping a convex set $\Omega$ into itself. -/
theorem convex_combo_mapsTo_mem {Ω : Set X} (hΩ : Convex ℝ Ω) {T₁ T₂ : X → X}
    (hT₁ : MapsTo T₁ Ω Ω) (hT₂ : MapsTo T₂ Ω Ω) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    {ξ : X} (hξ : ξ ∈ Ω) : (1 - t) • T₁ ξ + t • T₂ ξ ∈ Ω :=
  hΩ (hT₁ hξ) (hT₂ hξ) (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)

/-- Every iterate of `(I)` remains in a convex invariant subset $\Omega$. -/
theorem ishikawaIterI_mem {Ω : Set X} (hΩ : Convex ℝ Ω) {T₁ T₂ : X → X}
    (hT₁ : MapsTo T₁ Ω Ω) (hT₂ : MapsTo T₂ Ω Ω) {a b : ℕ → ℝ}
    (ha : ∀ n, a n ∈ Icc (0 : ℝ) 1) (hb : ∀ n, b n ∈ Icc (0 : ℝ) 1)
    {x₀ : X} (hx₀ : x₀ ∈ Ω) (n : ℕ) : ishikawaIterI T₁ T₂ a b x₀ n ∈ Ω := by
  induction n with
  | zero => simpa using hx₀
  | succ n ih =>
    rw [ishikawaIterI_succ]
    have hyn : krasnoselskiiAvg (a n) T₁ (ishikawaIterI T₁ T₂ a b x₀ n) ∈ Ω :=
      mapsTo_krasnoselskiiAvg hΩ hT₁ (ha n) ih
    exact hΩ ih (hT₂ hyn) (sub_nonneg.mpr (hb n).2) (hb n).1 (sub_add_cancel 1 (b n))

/-- Every iterate of `(IM)` remains in a convex invariant subset $\Omega$. -/
theorem ishikawaIterIM_mem {Ω : Set X} (hΩ : Convex ℝ Ω) {T₁ T₂ : X → X}
    (hT₁ : MapsTo T₁ Ω Ω) (hT₂ : MapsTo T₂ Ω Ω) {a b : ℕ → ℝ}
    (ha : ∀ n, a n ∈ Icc (0 : ℝ) 1) (hb : ∀ n, b n ∈ Icc (0 : ℝ) 1)
    {x₀ : X} (hx₀ : x₀ ∈ Ω) (n : ℕ) : ishikawaIterIM T₁ T₂ a b x₀ n ∈ Ω := by
  induction n with
  | zero => simpa using hx₀
  | succ n ih =>
    rw [ishikawaIterIM_succ]
    exact mapsTo_krasnoselskiiAvg hΩ hT₂ (hb n) (mapsTo_krasnoselskiiAvg hΩ hT₁ (ha n) ih)

/-- Every iterate of `(IG)` remains in a convex invariant subset $\Omega$. -/
theorem ishikawaIterIG_mem {Ω : Set X} (hΩ : Convex ℝ Ω) {T₁ T₂ : X → X}
    (hT₁ : MapsTo T₁ Ω Ω) (hT₂ : MapsTo T₂ Ω Ω) {a b : ℕ → ℝ}
    (ha : ∀ n, a n ∈ Icc (0 : ℝ) 1) (hb : ∀ n, b n ∈ Icc (0 : ℝ) 1)
    {x₀ : X} (hx₀ : x₀ ∈ Ω) (n : ℕ) : ishikawaIterIG T₁ T₂ a b x₀ n ∈ Ω := by
  induction n with
  | zero => simpa using hx₀
  | succ n ih =>
    rw [ishikawaIterIG_succ]
    exact convex_combo_mapsTo_mem hΩ hT₁ hT₂ (hb n) (mapsTo_krasnoselskiiAvg hΩ hT₁ (ha n) ih)

/-- Every iterate of `(G)` remains in a convex invariant subset $\Omega$. -/
theorem generalizedIterG_mem {Ω : Set X} (hΩ : Convex ℝ Ω) {S₁ S₂ T₁ T₂ : X → X}
    (hS₁ : MapsTo S₁ Ω Ω) (hS₂ : MapsTo S₂ Ω Ω) (hT₁ : MapsTo T₁ Ω Ω) (hT₂ : MapsTo T₂ Ω Ω)
    {a b : ℕ → ℝ} (ha : ∀ n, a n ∈ Icc (0 : ℝ) 1) (hb : ∀ n, b n ∈ Icc (0 : ℝ) 1)
    {x₀ : X} (hx₀ : x₀ ∈ Ω) (n : ℕ) : generalizedIterG S₁ S₂ T₁ T₂ a b x₀ n ∈ Ω := by
  induction n with
  | zero => simpa using hx₀
  | succ n ih =>
    rw [generalizedIterG_succ]
    exact convex_combo_mapsTo_mem hΩ hS₂ hT₂ (hb n) (convex_combo_mapsTo_mem hΩ hS₁ hT₁ (ha n) ih)

/-- Fixed-point invariance of `ishikawaIterI`. -/
theorem ishikawaIterI_eq_of_isFixedPt {T₁ T₂ : X → X} {xStar : X}
    (hT₁ : IsFixedPt T₁ xStar) (hT₂ : IsFixedPt T₂ xStar) (a b : ℕ → ℝ) (n : ℕ) :
    ishikawaIterI T₁ T₂ a b xStar n = xStar := by
  induction n with
  | zero => exact ishikawaIterI_zero T₁ T₂ a b xStar
  | succ n ih => simp [ishikawaIterI_succ, ih, hT₁.eq, hT₂.eq, ← add_smul]

/-- Fixed-point invariance of `ishikawaIterIM`. -/
theorem ishikawaIterIM_eq_of_isFixedPt {T₁ T₂ : X → X} {xStar : X}
    (hT₁ : IsFixedPt T₁ xStar) (hT₂ : IsFixedPt T₂ xStar) (a b : ℕ → ℝ) (n : ℕ) :
    ishikawaIterIM T₁ T₂ a b xStar n = xStar := by
  induction n with
  | zero => exact ishikawaIterIM_zero T₁ T₂ a b xStar
  | succ n ih => simp [ishikawaIterIM_succ, ih, hT₁.eq, hT₂.eq, ← add_smul]

/-- Fixed-point invariance of `ishikawaIterIG`. -/
theorem ishikawaIterIG_eq_of_isFixedPt {T₁ T₂ : X → X} {xStar : X}
    (hT₁ : IsFixedPt T₁ xStar) (hT₂ : IsFixedPt T₂ xStar) (a b : ℕ → ℝ) (n : ℕ) :
    ishikawaIterIG T₁ T₂ a b xStar n = xStar := by
  induction n with
  | zero => exact ishikawaIterIG_zero T₁ T₂ a b xStar
  | succ n ih => simp [ishikawaIterIG_succ, ih, hT₁.eq, hT₂.eq, ← add_smul]

/-- Fixed-point invariance of `generalizedIterG`. -/
theorem generalizedIterG_eq_of_isFixedPt {S₁ S₂ T₁ T₂ : X → X} {xStar : X}
    (hS₁ : IsFixedPt S₁ xStar) (hS₂ : IsFixedPt S₂ xStar)
    (hT₁ : IsFixedPt T₁ xStar) (hT₂ : IsFixedPt T₂ xStar) (a b : ℕ → ℝ) (n : ℕ) :
    generalizedIterG S₁ S₂ T₁ T₂ a b xStar n = xStar := by
  induction n with
  | zero => exact generalizedIterG_zero S₁ S₂ T₁ T₂ a b xStar
  | succ n ih => simp [generalizedIterG_succ, ih, hS₁.eq, hS₂.eq, hT₁.eq, hT₂.eq, ← add_smul]

end InvarianceAndRatio

section RatioBounds
variable {X : Type*} [NormedAddCommGroup X]

/-- Upper bound on `convRateRatio (x (n + 1)) (u (n + 1)) xStar` from a uniform upper bound on
`(x n)` and a strictly positive lower bound on `(u n)` sharing initial point $x_0 = u_0$. -/
theorem convRateRatio_succ_le_div {x u : ℕ → X} {xStar : X} (hx₀ : x 0 = u 0)
    {U L : ℕ → ℝ} (hU_nn : ∀ n, 0 ≤ U n) (hU : ∀ n, ‖x (n + 1) - xStar‖ ≤ U n * ‖x 0 - xStar‖)
    (hL_pos : ∀ n, 0 < L n) (hL : ∀ n, L n * ‖u 0 - xStar‖ ≤ ‖u (n + 1) - xStar‖) (n : ℕ) :
    convRateRatio (x (n + 1)) (u (n + 1)) xStar ≤ U n / L n := by
  by_cases h0 : u 0 = xStar
  · have hxx : x (n + 1) = xStar := by
      have hle := hU n
      rw [hx₀, h0, sub_self, norm_zero, mul_zero] at hle
      exact sub_eq_zero.mp (norm_le_zero_iff.mp hle)
    by_cases hu1 : u (n + 1) = xStar
    · rw [convRateRatio_of_eq_of_eq hxx hu1]; exact div_nonneg (hU_nn n) (hL_pos n).le
    · rw [convRateRatio_of_ne hu1, hxx, sub_self, norm_zero, zero_div]
      exact div_nonneg (hU_nn n) (hL_pos n).le
  · have hnorm0 : 0 < ‖u 0 - xStar‖ := norm_pos_iff.mpr (sub_ne_zero.mpr h0)
    have hnormu : 0 < ‖u (n + 1) - xStar‖ := lt_of_lt_of_le (mul_pos (hL_pos n) hnorm0) (hL n)
    have hu_ne : u (n + 1) ≠ xStar := sub_ne_zero.mp (norm_pos_iff.mp hnormu)
    rw [convRateRatio_of_ne hu_ne, div_le_div_iff₀ hnormu (hL_pos n)]
    calc
      ‖x (n + 1) - xStar‖ * L n ≤ (U n * ‖u 0 - xStar‖) * L n := by
        rw [← hx₀]; exact mul_le_mul_of_nonneg_right (hU n) (hL_pos n).le
      _ = U n * (L n * ‖u 0 - xStar‖) := by ring
      _ ≤ U n * ‖u (n + 1) - xStar‖ := mul_le_mul_of_nonneg_left (hL n) (hU_nn n)

/-- Shift-invariance of `ConvergesFasterThan` along `n ↦ n + 1`. -/
theorem convergesFasterThan_of_tendsto_succ {x u : ℕ → X} {xStar : X}
    (h : Tendsto (fun n ↦ convRateRatio (x (n + 1)) (u (n + 1)) xStar) atTop (nhds 0)) :
    ConvergesFasterThan x u xStar := by
  rw [convergesFasterThan_iff]; exact (tendsto_add_atTop_iff_nat 1).mp h

end RatioBounds

section ElementaryAnalysis

/-- Upper logarithmic bound $\ln(1 + x) \le x$ for $x > -1$. -/
theorem log_one_add_le {x : ℝ} (hx : -1 < x) : Real.log (1 + x) ≤ x := by
  have h1 := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < 1 + x); linarith

/-- Lower logarithmic bound $\frac{x}{x + 1} \le \ln(1 + x)$ for $x > -1$. -/
theorem div_add_one_le_log_one_add {x : ℝ} (hx : -1 < x) : x / (x + 1) ≤ Real.log (1 + x) := by
  have hpos : 0 < 1 + x := by linarith
  have h1 := Real.log_le_sub_one_of_pos (inv_pos.mpr hpos)
  rw [Real.log_inv] at h1
  have hne : x + 1 ≠ 0 := by linarith
  have h2 : 1 - (1 + x)⁻¹ = x / (x + 1) := by field_simp [hpos.ne', hne]; ring
  linarith

/-- Difference of logarithms bound $\ln x - \ln y \le \frac{x - y}{y}$ for $x, y > 0$. -/
theorem log_sub_log_le_div {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    Real.log x - Real.log y ≤ (x - y) / y := by
  rw [← Real.log_div hx.ne' hy.ne']
  have h1 := Real.log_le_sub_one_of_pos (div_pos hx hy)
  have h2 : x / y - 1 = (x - y) / y := by field_simp [hy.ne']
  linarith

/-- Equivalence of convergence of $\sum_{n \in \mathbb{N}} \frac{a_n}{1 - u_n a_n}$ and
$\sum_{n \in \mathbb{N}} a_n$ for $a_n \in [0, 1]$, bounded $(u_n)$, and $1 - u_n a_n > 0$. -/
theorem summable_div_one_sub_mul_iff {a u : ℕ → ℝ} (ha : ∀ n, a n ∈ Icc (0 : ℝ) 1)
    {M : ℝ} (hu : ∀ n, |u n| ≤ M) (hpos : ∀ n, 0 < 1 - u n * a n) :
    Summable (fun n ↦ a n / (1 - u n * a n)) ↔ Summable a := by
  have hdenom_le : ∀ n, 1 - u n * a n ≤ 1 + M := fun n ↦ by
    have h1 : |u n * a n| ≤ M := by
      rw [abs_mul, abs_of_nonneg (ha n).1]
      exact (mul_le_mul_of_nonneg_left (ha n).2 (abs_nonneg _)).trans
        ((mul_one _).trans_le (hu n))
    linarith [(abs_le.mp h1).1]
  refine ⟨fun hsum ↦ ?_, fun hsum ↦ ?_⟩
  · refine Summable.of_nonneg_of_le (fun n ↦ (ha n).1) (fun n ↦ ?_) (hsum.mul_left (1 + M))
    calc
      a n = (1 - u n * a n) * (a n / (1 - u n * a n)) := (mul_div_cancel₀ _ (hpos n).ne').symm
      _ ≤ (1 + M) * (a n / (1 - u n * a n)) :=
        mul_le_mul_of_nonneg_right (hdenom_le n) (div_nonneg (ha n).1 (hpos n).le)
  · have ha_tendsto : Tendsto a atTop (nhds 0) := hsum.tendsto_atTop_zero
    have hua_tendsto : Tendsto (fun n ↦ u n * a n) atTop (nhds 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
        (by simpa using ha_tendsto.const_mul M)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (ha n).1]
      exact mul_le_mul_of_nonneg_right (hu n) (ha n).1
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hua_tendsto (1 / 2) (by norm_num)
    rw [← summable_nat_add_iff N]
    refine Summable.of_nonneg_of_le (fun k ↦ div_nonneg (ha (k + N)).1 (hpos (k + N)).le)
      (fun k ↦ ?_) (((summable_nat_add_iff N).mpr hsum).mul_left 2)
    have hN' := hN (k + N) (Nat.le_add_left N k)
    rw [Real.dist_eq, sub_zero, abs_lt] at hN'
    rw [div_le_iff₀ (hpos (k + N))]
    calc
      a (k + N) = (2 * a (k + N)) * (1 / 2) := by ring
      _ ≤ (2 * a (k + N)) * (1 - u (k + N) * a (k + N)) :=
        mul_le_mul_of_nonneg_left (by linarith) (by linarith [(ha (k + N)).1])

/-- For a nonnegative sequence, `¬ Summable f` iff partial sums over `range (n + 1)` diverge. -/
theorem not_summable_iff_tendsto_sum_range_succ {f : ℕ → ℝ} (hf : ∀ k, 0 ≤ f k) :
    ¬ Summable f ↔ Tendsto (fun n ↦ ∑ k ∈ Finset.range (n + 1), f k) atTop atTop := by
  rw [summable_iff_not_tendsto_nat_atTop_of_nonneg hf, Classical.not_not,
    (tendsto_add_atTop_iff_nat 1).symm]

/-- Positive linear combination `c₁ * f k + c₂ * g k` of nonnegative sequences is summable iff
both `f` and `g` are summable. -/
theorem summable_const_mul_add_const_mul_iff {f g : ℕ → ℝ}
    (hf : ∀ k, 0 ≤ f k) (hg : ∀ k, 0 ≤ g k) {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) :
    Summable (fun k ↦ c₁ * f k + c₂ * g k) ↔ Summable f ∧ Summable g := by
  refine ⟨fun h ↦ ⟨?_, ?_⟩, fun ⟨hf_s, hg_s⟩ ↦
    (Summable.mul_left c₁ hf_s).add (Summable.mul_left c₂ hg_s)⟩
  · refine Summable.of_nonneg_of_le hf (fun k ↦ ?_) (h.mul_left c₁⁻¹)
    have hle : c₁ * f k ≤ c₁ * f k + c₂ * g k := le_add_of_nonneg_right (mul_nonneg hc₂.le (hg k))
    calc f k = c₁⁻¹ * (c₁ * f k) := (inv_mul_cancel_left₀ hc₁.ne' _).symm
      _ ≤ c₁⁻¹ * (c₁ * f k + c₂ * g k) := mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hc₁.le)
  · refine Summable.of_nonneg_of_le hg (fun k ↦ ?_) (h.mul_left c₂⁻¹)
    have hle : c₂ * g k ≤ c₁ * f k + c₂ * g k := le_add_of_nonneg_left (mul_nonneg hc₁.le (hf k))
    calc g k = c₂⁻¹ * (c₂ * g k) := (inv_mul_cancel_left₀ hc₂.ne' _).symm
      _ ≤ c₂⁻¹ * (c₁ * f k + c₂ * g k) := mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hc₂.le)

/-- If $0 \le f_k \le 1$ and $\sum (1 - f_k) = +\infty$, then $\prod_{k=0}^n f_k \to 0$. -/
theorem tendsto_prod_range_succ_zero_of_not_summable_sub {f : ℕ → ℝ}
    (hf0 : ∀ k, 0 ≤ f k) (hf1 : ∀ k, f k ≤ 1) (hdiv : ¬ Summable (fun k ↦ 1 - f k)) :
    Tendsto (fun n ↦ ∏ k ∈ Finset.range (n + 1), f k) atTop (nhds 0) := by
  by_cases hex0 : ∃ k₀, f k₀ = 0
  · obtain ⟨k₀, hk₀⟩ := hex0
    refine tendsto_atTop_of_eventually_const (i₀ := k₀) fun n hn ↦ ?_
    exact Finset.prod_eq_zero (Finset.mem_range.mpr (Nat.lt_succ_of_le hn)) hk₀
  · push Not at hex0
    have hf_pos : ∀ k, 0 < f k := fun k ↦ lt_of_le_of_ne (hf0 k) (Ne.symm (hex0 k))
    have hsum_top : Tendsto (fun n ↦ ∑ k ∈ Finset.range (n + 1), (1 - f k)) atTop atTop :=
      (not_summable_iff_tendsto_sum_range_succ (fun k ↦ sub_nonneg.mpr (hf1 k))).mp hdiv
    have hlog_bot : Tendsto (fun n ↦ ∑ k ∈ Finset.range (n + 1), Real.log (f k)) atTop atBot := by
      refine tendsto_atBot_mono (fun n ↦ ?_) (tendsto_neg_atTop_atBot.comp hsum_top)
      simp only [Function.comp_apply, ← Finset.sum_neg_distrib]
      refine Finset.sum_le_sum fun k _ ↦ ?_
      have h1 : Real.log (f k) = Real.log (1 + (f k - 1)) := by congr 1; ring
      rw [h1]; linarith [log_one_add_le (x := f k - 1) (by linarith [hf_pos k])]
    refine (Real.tendsto_exp_atBot.comp hlog_bot).congr fun n ↦ ?_
    rw [Function.comp_apply, Real.exp_sum]
    exact Finset.prod_congr rfl fun k _ ↦ Real.exp_log (hf_pos k)

/-- If $0 < f_k \le 1$, then $\prod_{k=0}^n f_k \to 0$ iff $\sum (1 - f_k)$ diverges. -/
theorem tendsto_prod_range_succ_zero_iff_not_summable_sub {f : ℕ → ℝ}
    (hf_pos : ∀ k, 0 < f k) (hf1 : ∀ k, f k ≤ 1) :
    Tendsto (fun n ↦ ∏ k ∈ Finset.range (n + 1), f k) atTop (nhds 0) ↔
      ¬ Summable (fun k ↦ 1 - f k) := by
  refine ⟨fun hprod hsum ↦ ?_, tendsto_prod_range_succ_zero_of_not_summable_sub
    (fun k ↦ (hf_pos k).le) hf1⟩
  have hlog_sum : Summable (fun k ↦ -Real.log (f k)) := by
    have hiff := summable_div_one_sub_mul_iff (a := fun k ↦ 1 - f k) (u := fun _ ↦ 1) (M := 1)
      (fun k ↦ ⟨sub_nonneg.mpr (hf1 k), sub_le_self 1 (hf_pos k).le⟩)
      (fun _ ↦ by norm_num) (fun k ↦ by linarith [hf_pos k])
    have hdiv_sum : Summable (fun k ↦ (1 - f k) / f k) :=
      (hiff.mpr hsum).congr fun k ↦ by ring_nf
    refine Summable.of_nonneg_of_le (fun k ↦ neg_nonneg.mpr (Real.log_nonpos (hf_pos k).le (hf1 k)))
      (fun k ↦ ?_) hdiv_sum
    have h1 : Real.log (f k) = Real.log (1 + (-(1 - f k))) := by congr 1; ring
    have h2 := div_add_one_le_log_one_add (x := -(1 - f k)) (by linarith [hf_pos k])
    rw [← h1] at h2
    have h3 : -(1 - f k) / (-(1 - f k) + 1) = -((1 - f k) / f k) := by
      have hden : -(1 - f k) + 1 = f k := by ring
      rw [hden, neg_div]
    linarith
  have hlog_tendsto : Tendsto (fun n ↦ ∑ k ∈ Finset.range (n + 1), Real.log (f k))
      atTop (nhds (-∑' k, -Real.log (f k))) := by
    have h1 := (tendsto_add_atTop_iff_nat 1).mpr hlog_sum.hasSum.tendsto_sum_nat
    simpa [Finset.sum_neg_distrib] using h1.neg
  have hexp : Tendsto (fun n ↦ ∏ k ∈ Finset.range (n + 1), f k)
      atTop (nhds (Real.exp (-∑' k, -Real.log (f k)))) := by
    refine ((Real.continuous_exp.tendsto _).comp hlog_tendsto).congr fun n ↦ ?_
    rw [Function.comp_apply, Real.exp_sum]
    exact Finset.prod_congr rfl fun k _ ↦ Real.exp_log (hf_pos k)
  exact (Real.exp_pos _).ne' (tendsto_nhds_unique hexp hprod)

/-- If $0 \le f_k \le 1$, then $\prod_{k=0}^n f_k \to 0$ iff some $f_k = 0$ or
$\sum (1 - f_k)$ diverges. -/
theorem tendsto_prod_range_succ_zero_iff_exists_zero_or_not_summable_sub {f : ℕ → ℝ}
    (hf0 : ∀ k, 0 ≤ f k) (hf1 : ∀ k, f k ≤ 1) :
    Tendsto (fun n ↦ ∏ k ∈ Finset.range (n + 1), f k) atTop (nhds 0) ↔
      (∃ k, f k = 0) ∨ ¬ Summable (fun k ↦ 1 - f k) := by
  by_cases hex0 : ∃ k, f k = 0
  · refine ⟨fun _ ↦ Or.inl hex0, fun _ ↦ ?_⟩
    obtain ⟨k₀, hk₀⟩ := hex0
    refine tendsto_atTop_of_eventually_const (i₀ := k₀) fun n hn ↦ ?_
    exact Finset.prod_eq_zero (Finset.mem_range.mpr (Nat.lt_succ_of_le hn)) hk₀
  · have hf_pos : ∀ k, 0 < f k := fun k ↦
      lt_of_le_of_ne (hf0 k) (Ne.symm (by push Not at hex0; exact hex0 k))
    simpa [hex0] using tendsto_prod_range_succ_zero_iff_not_summable_sub hf_pos hf1

/-- Convergence to $0$ for $\prod_{k=0}^n \frac{u_k}{l_k}$ when $u_k \ge 0$, $l_k > 0$,
$\ln(u_k / l_k) \le -g_k$ for $u_k > 0$, and partial sums of $(g_k)$ tend to $+\infty$. -/
theorem tendsto_prod_div_range_succ_zero_of_tendsto_sum {u l g : ℕ → ℝ}
    (hu0 : ∀ k, 0 ≤ u k) (hl_pos : ∀ k, 0 < l k)
    (hdiv : Tendsto (fun n ↦ ∑ k ∈ Finset.range (n + 1), g k) atTop atTop)
    (hlog : ∀ k, 0 < u k → Real.log (u k / l k) ≤ -g k) :
    Tendsto (fun n ↦ ∏ k ∈ Finset.range (n + 1), (u k / l k)) atTop (nhds 0) := by
  by_cases hex0 : ∃ k₀, u k₀ = 0
  · obtain ⟨k₀, hk₀⟩ := hex0
    refine tendsto_atTop_of_eventually_const (i₀ := k₀) fun n hn ↦ ?_
    exact Finset.prod_eq_zero (Finset.mem_range.mpr (Nat.lt_succ_of_le hn)) (by simp [hk₀])
  · push Not at hex0
    have hu_pos : ∀ k, 0 < u k := fun k ↦ lt_of_le_of_ne (hu0 k) (Ne.symm (hex0 k))
    have hlog_bot :
        Tendsto (fun n ↦ ∑ k ∈ Finset.range (n + 1), Real.log (u k / l k)) atTop atBot := by
      refine tendsto_atBot_mono (fun n ↦ ?_) (tendsto_neg_atTop_atBot.comp hdiv)
      simp only [Function.comp_apply, ← Finset.sum_neg_distrib]
      exact Finset.sum_le_sum fun k _ ↦ hlog k (hu_pos k)
    refine (Real.tendsto_exp_atBot.comp hlog_bot).congr fun n ↦ ?_
    rw [Function.comp_apply, Real.exp_sum]
    exact Finset.prod_congr rfl fun k _ ↦ Real.exp_log (div_pos (hu_pos k) (hl_pos k))

/-- Convergence to $0$ for $\prod_{k=0}^n \frac{u_k}{l_k}$ from a nonnegative divergent series
$(g_k)$ bounding $-\ln(u_k / l_k)$. -/
theorem tendsto_prod_div_range_succ_zero_of_not_summable {u l g : ℕ → ℝ}
    (hu0 : ∀ k, 0 ≤ u k) (hl_pos : ∀ k, 0 < l k) (hg0 : ∀ k, 0 ≤ g k)
    (hdiv : ¬ Summable g) (hlog : ∀ k, 0 < u k → Real.log (u k / l k) ≤ -g k) :
    Tendsto (fun n ↦ ∏ k ∈ Finset.range (n + 1), (u k / l k)) atTop (nhds 0) :=
  tendsto_prod_div_range_succ_zero_of_tendsto_sum hu0 hl_pos
    ((not_summable_iff_tendsto_sum_range_succ hg0).mp hdiv) hlog

/-- Two-sided linear comparison $\frac{1}{2}(u + v) \le 1 - (1 - u)(1 - v) \le u + v$ on
$[0, 1]^2$. -/
theorem one_sub_mul_bounds_of_mem_Icc {u v : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (hv : v ∈ Icc (0 : ℝ) 1) :
    (1 / 2) * (u + v) ≤ 1 - (1 - u) * (1 - v) ∧ 1 - (1 - u) * (1 - v) ≤ u + v :=
  ⟨by nlinarith [hu.1, hu.2, hv.1, hv.2], by nlinarith [hu.1, hv.1]⟩

end ElementaryAnalysis

section ScalingWitnesses

/-- Scalar multiplication by $c$ with $\kappa \le |c| \le \alpha$ is $(\kappa, \alpha)$-nonexpansive
on any closed ball around $0$ in a real normed space. -/
theorem isKappaAlphaNonexpansiveOn_smul_closedBall {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] {κ α c : ℝ} {r : ℝ} (hκ : 0 ≤ κ) (hκα : κ ≤ α) (hα : α ≤ 1) (hr : 0 ≤ r)
    (hc1 : κ ≤ |c|) (hc2 : |c| ≤ α) :
    IsKappaAlphaNonexpansiveOn (Metric.closedBall (0 : X) r) κ α (fun x ↦ c • x) := by
  rw [isKappaAlphaNonexpansiveOn_iff]
  refine ⟨hκ, hκα, hα, fun x hx ↦ ?_, fun ξ _ η _ ↦ ?_⟩
  · rw [mem_closedBall_zero_iff] at hx ⊢
    calc ‖c • x‖ = |c| * ‖x‖ := by rw [norm_smul, Real.norm_eq_abs]
      _ ≤ |c| * r := mul_le_mul_of_nonneg_left hx (abs_nonneg c)
      _ ≤ 1 * r := mul_le_mul_of_nonneg_right (hc2.trans hα) hr
      _ = r := one_mul r
  · rw [← smul_sub, norm_smul, Real.norm_eq_abs]
    exact ⟨mul_le_mul_of_nonneg_right hc1 (norm_nonneg _),
      mul_le_mul_of_nonneg_right hc2 (norm_nonneg _)⟩

/-- Scalar multiplication by $c$ with $|c| \le \alpha$ is $\alpha$-nonexpansive on any closed ball
around $0$ in a real normed space. -/
theorem isAlphaNonexpansiveOn_smul_closedBall {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] {α c : ℝ} {r : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hr : 0 ≤ r) (hc : |c| ≤ α) :
    IsAlphaNonexpansiveOn (Metric.closedBall (0 : X) r) α (fun x ↦ c • x) :=
  (isKappaAlphaNonexpansiveOn_smul_closedBall le_rfl hα0 hα1 hr (abs_nonneg c)
    hc).isAlphaNonexpansiveOn

/-- Every nontrivial real normed space contains a nonzero vector on the sphere of radius $r > 0$. -/
theorem exists_mem_closedBall_norm_eq {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [Nontrivial X] {r : ℝ} (hr : 0 < r) :
    ∃ x : X, x ∈ Metric.closedBall (0 : X) r ∧ x ≠ 0 ∧ ‖x‖ = r := by
  obtain ⟨v, hv⟩ := exists_ne (0 : X)
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have hnorm : ‖(r / ‖v‖) • v‖ = r := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hr hv_pos), div_mul_cancel₀ _ hv_pos.ne']
  exact ⟨(r / ‖v‖) • v, mem_closedBall_zero_iff.mpr hnorm.le,
    smul_ne_zero (div_pos hr hv_pos).ne' hv, hnorm⟩

private theorem ishikawaIterIG_smul_aux {X : Type*} [AddCommGroup X] [Module ℝ X]
    (c₁ c₂ : ℝ) (a b : ℕ → ℝ) (x₀ : X) (m : ℕ) :
    ishikawaIterIG (fun x ↦ c₁ • x) (fun x ↦ c₂ • x) a b x₀ m =
      (∏ k ∈ Finset.range m, ((1 - (1 - c₁) * a k) * (c₁ + (c₂ - c₁) * b k))) • x₀ := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [ishikawaIterIG_succ, ih, Finset.prod_range_succ, krasnoselskiiAvg_apply]
    simp only [smul_smul, ← add_smul]; congr 1; ring

/-- Closed-form formula for the `(IG)` iteration of scalar multiplications $c_1 \cdot$ and
$c_2 \cdot$. -/
theorem ishikawaIterIG_smul {X : Type*} [AddCommGroup X] [Module ℝ X]
    (c₁ c₂ : ℝ) (a b : ℕ → ℝ) (x₀ : X) (n : ℕ) :
    ishikawaIterIG (fun x ↦ c₁ • x) (fun x ↦ c₂ • x) a b x₀ (n + 1) =
      (∏ k ∈ Finset.range (n + 1), ((1 - (1 - c₁) * a k) * (c₁ + (c₂ - c₁) * b k))) • x₀ :=
  ishikawaIterIG_smul_aux c₁ c₂ a b x₀ (n + 1)

private theorem generalizedIterG_smul_aux {X : Type*} [AddCommGroup X] [Module ℝ X]
    (c₁ c₂ d₁ d₂ : ℝ) (a b : ℕ → ℝ) (x₀ : X) (m : ℕ) :
    generalizedIterG (fun x ↦ c₁ • x) (fun x ↦ c₂ • x) (fun x ↦ d₁ • x) (fun x ↦ d₂ • x)
      a b x₀ m =
      (∏ k ∈ Finset.range m, ((c₁ + (d₁ - c₁) * a k) * (c₂ + (d₂ - c₂) * b k))) • x₀ := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [generalizedIterG_succ, ih, Finset.prod_range_succ]
    simp only [smul_smul, ← add_smul]; congr 1; ring

/-- Closed-form formula for the `(G)` iteration of scalar multiplications $c_1 \cdot$, $c_2 \cdot$,
$d_1 \cdot$, and $d_2 \cdot$. -/
theorem generalizedIterG_smul {X : Type*} [AddCommGroup X] [Module ℝ X]
    (c₁ c₂ d₁ d₂ : ℝ) (a b : ℕ → ℝ) (x₀ : X) (n : ℕ) :
    generalizedIterG (fun x ↦ c₁ • x) (fun x ↦ c₂ • x) (fun x ↦ d₁ • x) (fun x ↦ d₂ • x)
      a b x₀ (n + 1) =
      (∏ k ∈ Finset.range (n + 1), ((c₁ + (d₁ - c₁) * a k) * (c₂ + (d₂ - c₂) * b k))) • x₀ :=
  generalizedIterG_smul_aux c₁ c₂ d₁ d₂ a b x₀ (n + 1)

end ScalingWitnesses

end Papers.arxiv_2510_16403
