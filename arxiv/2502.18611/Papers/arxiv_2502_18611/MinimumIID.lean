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

public import Papers.arxiv_2502_18611.BinomialTail

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Finite-Sample KL-Divergence Bounds on the Minimum of i.i.d. Binomials

This module formalizes finite-sample high-probability upper and lower bounds in base-2 binary
Kullback–Leibler divergence `Papers.arxiv_2502_18611.klBits` for the empirical minimum
`Papers.arxiv_2502_18611.sampleMin` of independent and identically distributed scaled binomial
random
variables (`Papers.arxiv_2502_18611.scaledBinomial`).

We establish the interval-to-KL event inclusions from monotonicity of `klBits`, the union-bound
lower-tail inequality and lower-quantile existence
(`Papers.arxiv_2502_18611.prob_sampleMin_lt_le_mul_rpow`,
`Papers.arxiv_2502_18611.exists_lower_quantile_prob_sampleMin_lt_le`), the independence survival
identity (`Papers.arxiv_2502_18611.prob_sampleMin_gt_eq_pow`) and exponential bound
(`Papers.arxiv_2502_18611.prob_sampleMin_gt_le_exp_rpow`), the sharp lower KL threshold
`Papers.arxiv_2502_18611.klLowerSharp` and upper-quantile / zero-collapse analysis, the sharp
asymmetric concentration theorem (`Papers.arxiv_2502_18611.min_iid_scaledBinomial_klBits_sharp`),
the upper-bound refinement omitting the positive-part odds term
(`Papers.arxiv_2502_18611.min_iid_scaledBinomial_klBits_no_posPart_upper`), the symmetric two-sided
concentration theorem (`Papers.arxiv_2502_18611.min_iid_scaledBinomial_klBits`) with unpacked
branch corollaries, and concrete non-vacuity benchmarks for both branches on product spaces.

## Main declarations

- `Papers.arxiv_2502_18611.klBits_ge_of_le_of_lt`,
  `Papers.arxiv_2502_18611.lt_and_klBits_mem_Icc_of_mem_Icc`,
  `Papers.arxiv_2502_18611.prob_lt_and_klBits_mem_Icc_ge`.
- `Papers.arxiv_2502_18611.prob_sampleMin_le_le_mul_rpow_chernoff`,
  `Papers.arxiv_2502_18611.prob_sampleMin_lt_le_mul_rpow`,
  `Papers.arxiv_2502_18611.exists_klBits_eq_upper_and_prob_sampleMin_lt_le`,
  `Papers.arxiv_2502_18611.exists_lower_quantile_prob_sampleMin_lt_le`.
- `Papers.arxiv_2502_18611.prob_sampleMin_gt_eq_pow`,
  `Papers.arxiv_2502_18611.prob_sampleMin_gt_le_exp_rpow`,
  `Papers.arxiv_2502_18611.klLowerSharp`,
  `Papers.arxiv_2502_18611.sub_klDelta_div_lt_klLowerSharp`,
  `Papers.arxiv_2502_18611.klLowerSharp_lt_add_klDeltaUpper_div`,
  `Papers.arxiv_2502_18611.exists_upper_quantile_prob_sampleMin_gt_le`,
  `Papers.arxiv_2502_18611.prob_sampleMin_pos_le_half`,
  `Papers.arxiv_2502_18611.prob_sampleMin_eq_zero_ge_one_sub_half`.
- `Papers.arxiv_2502_18611.min_iid_scaledBinomial_klBits_sharp`,
  `Papers.arxiv_2502_18611.min_iid_scaledBinomial_klBits_no_posPart_upper`,
  `Papers.arxiv_2502_18611.min_iid_scaledBinomial_klBits`,
  `Papers.arxiv_2502_18611.min_iid_scaledBinomial_eq_zero`,
  `Papers.arxiv_2502_18611.min_iid_scaledBinomial_klBits_mem_Icc`.
- `Papers.arxiv_2502_18611.iid_scaledBinomial_main_branch_benchmark`,
  `Papers.arxiv_2502_18611.iid_scaledBinomial_zero_branch_benchmark`.

## Source correspondence

From `main.tex` (`arXiv:2502.18611v1`):
- Theorem 1 (`\label{thm1}`): `Papers.arxiv_2502_18611.min_iid_scaledBinomial_klBits` (with
  unpacked branch corollaries `Papers.arxiv_2502_18611.min_iid_scaledBinomial_eq_zero` and
  `Papers.arxiv_2502_18611.min_iid_scaledBinomial_klBits_mem_Icc`, sharp asymmetric proof form
  `Papers.arxiv_2502_18611.min_iid_scaledBinomial_klBits_sharp` on lines 300–305, and
  event-inclusion step `Papers.arxiv_2502_18611.klBits_ge_of_le_of_lt`,
  `Papers.arxiv_2502_18611.lt_and_klBits_mem_Icc_of_mem_Icc`, and
  `Papers.arxiv_2502_18611.prob_lt_and_klBits_mem_Icc_ge` on lines 225–255).
- `\eqref{eq:KLap}`: `Papers.arxiv_2502_18611.exists_klBits_eq_upper_and_prob_sampleMin_lt_le` and
  `Papers.arxiv_2502_18611.exists_lower_quantile_prob_sampleMin_lt_le` (via union bound
  `Papers.arxiv_2502_18611.prob_sampleMin_lt_le_mul_rpow`, lines 258–276).
- `\eqref{eq:indep}`: `Papers.arxiv_2502_18611.prob_sampleMin_gt_eq_pow`.
- `\eqref{eq:expbd}`: `Papers.arxiv_2502_18611.prob_sampleMin_gt_le_exp_rpow`.
- `\eqref{eq:KLbp}`: `Papers.arxiv_2502_18611.klLowerSharp` and
  `Papers.arxiv_2502_18611.exists_upper_quantile_prob_sampleMin_gt_le` (with zero-collapse case
  `Papers.arxiv_2502_18611.prob_sampleMin_pos_le_half` and
  `Papers.arxiv_2502_18611.prob_sampleMin_eq_zero_ge_one_sub_half`, lines 286–299).
- Theorem-upper-bound part of the first unlabelled remark (`lines 309–311`):
  `Papers.arxiv_2502_18611.min_iid_scaledBinomial_klBits_no_posPart_upper`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology unitInterval

namespace Papers.arxiv_2502_18611

/-! ### Interval events and KL-divergence monotonicity inclusions -/

/-- Monotonicity inclusion on `[0, b]`: for `0 ≤ z ≤ b < p < 1`,
`klBits b p ≤ klBits z p`. -/
theorem klBits_ge_of_le_of_lt {b p z : ℝ} (hz0 : 0 ≤ z) (hzb : z ≤ b) (hbp : b < p)
    (hp1 : p < 1) :
    klBits b p ≤ klBits z p :=
  (strictAntiOn_klBits_Icc_left ((hz0.trans hzb).trans_lt hbp) hp1).antitoneOn
    ⟨hz0, hzb.trans hbp.le⟩ ⟨hz0.trans hzb, hbp.le⟩ hzb

/-- Two-sided interval-to-KL inclusion: if `0 ≤ a`, `b < p < 1`, and `z ∈ [a, b]`, then `z < p`
and `klBits z p ∈ [klBits b p, klBits a p]`. -/
theorem lt_and_klBits_mem_Icc_of_mem_Icc {a b p z : ℝ} (ha0 : 0 ≤ a) (hbp : b < p)
    (hp1 : p < 1) (hz : z ∈ Set.Icc a b) :
    z < p ∧ klBits z p ∈ Set.Icc (klBits b p) (klBits a p) :=
  ⟨hz.2.trans_lt hbp,
    klBits_ge_of_le_of_lt (ha0.trans hz.1) hz.2 hbp hp1,
    (strictAntiOn_klBits_Icc_left ((ha0.trans (hz.1.trans hz.2)).trans_lt hbp) hp1).antitoneOn
      ⟨ha0, (hz.1.trans hz.2).trans hbp.le⟩ ⟨ha0.trans hz.1, hz.2.trans hbp.le⟩ hz.1⟩

/-- Measure lower bound for the KL concentration event of `sampleMin X` under any probability
measure `P`: when `0 ≤ a` and `b < p < 1`, the probability that `sampleMin X ω < p` and
`klBits (sampleMin X ω) p ∈ [klBits b p, klBits a p]` is at least
`1 - P.real {ω | sampleMin X ω < a} - P.real {ω | b < sampleMin X ω}`. -/
theorem prob_lt_and_klBits_mem_Icc_ge {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {r : ℕ} {a b p : ℝ} {X : Fin r → Ω → ℝ}
    (ha0 : 0 ≤ a) (hbp : b < p) (hp1 : p < 1) :
    1 - P.real {ω | sampleMin X ω < a} - P.real {ω | b < sampleMin X ω} ≤
      P.real {ω | sampleMin X ω < p ∧
        klBits (sampleMin X ω) p ∈ Set.Icc (klBits b p) (klBits a p)} := by
  set E : Set Ω := {ω | sampleMin X ω < p ∧
    klBits (sampleMin X ω) p ∈ Set.Icc (klBits b p) (klBits a p)}
  set Ac : Set Ω := {ω | sampleMin X ω < a}
  set Bc : Set Ω := {ω | b < sampleMin X ω}
  have hcov : (Set.univ : Set Ω) ⊆ (E ∪ Ac) ∪ Bc := by
    intro ω _
    by_cases hlt : sampleMin X ω < a
    · exact Or.inl (Or.inr hlt)
    · by_cases hgt : b < sampleMin X ω
      · exact Or.inr hgt
      · exact Or.inl (Or.inl (lt_and_klBits_mem_Icc_of_mem_Icc ha0 hbp hp1
          ⟨not_lt.mp hlt, not_lt.mp hgt⟩))
  have h1 : 1 ≤ P.real ((E ∪ Ac) ∪ Bc) := by
    simpa [probReal_univ] using measureReal_mono (μ := P) hcov
  linarith [measureReal_union_le (μ := P) (E ∪ Ac) Bc, measureReal_union_le (μ := P) E Ac]

/-! ### Lower-tail union bound and lower-quantile selection -/

/-- Chernoff union-bound upper estimate on the lower tail `P.real {ω | sampleMin X ω ≤ a}` for
`r` random variables with marginal law `scaledBinomial n p` (`0 < n`, `0 < r`, `0 < p < 1`,
`0 ≤ a ≤ p`), without requiring independence. -/
theorem prob_sampleMin_le_le_mul_rpow_chernoff {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n r : ℕ} {p : unitInterval} {a : ℝ} {X : Fin r → Ω → ℝ}
    (hn : 0 < n) (hr : 0 < r) (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1)
    (ha0 : 0 ≤ a) (hap : a ≤ p)
    (hLaw : ∀ i, HasLaw (X i) (scaledBinomial n p) P) :
    P.real {ω | sampleMin X ω ≤ a} ≤ (r : ℝ) * (2 : ℝ) ^ (-(n : ℝ) * klBits a p) := by
  have : IsProbabilityMeasure P := (hLaw ⟨0, hr⟩).isProbabilityMeasure
  have hunion : {ω | sampleMin X ω ≤ a} = ⋃ i ∈ (Finset.univ : Finset (Fin r)), {ω | X i ω ≤ a} :=
    by ext ω; simp [sampleMin_le_iff hr]
  rw [hunion]
  refine (measureReal_biUnion_finset_le Finset.univ (fun i ↦ {ω | X i ω ≤ a})).trans ?_
  refine (Finset.sum_le_sum fun i _ ↦
    prob_scaledBinomial_le_upper_chernoff hn hp0 hp1 ha0 hap (hLaw i)).trans_eq ?_
  rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]

/-- Union-bound upper estimate on `P.real {ω | sampleMin X ω < a}` with polynomial factor
`4 * log_2 (n + 1)` for `r` random variables with marginal law `scaledBinomial n p` (`0 < n`,
`0 < r`, `0 < p < 1`, `0 ≤ a ≤ p`), without requiring independence. -/
theorem prob_sampleMin_lt_le_mul_rpow {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n r : ℕ} {p : unitInterval} {a : ℝ} {X : Fin r → Ω → ℝ}
    (hn : 0 < n) (hr : 0 < r) (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1)
    (ha0 : 0 ≤ a) (hap : a ≤ p)
    (hLaw : ∀ i, HasLaw (X i) (scaledBinomial n p) P) :
    P.real {ω | sampleMin X ω < a} ≤
      (r : ℝ) * (2 : ℝ) ^ (-(n : ℝ) * klBits a p + 4 * Real.logb 2 (n + 1)) := by
  have : IsProbabilityMeasure P := (hLaw ⟨0, hr⟩).isProbabilityMeasure
  have hmono : P.real {ω | sampleMin X ω < a} ≤ P.real {ω | sampleMin X ω ≤ a} :=
    measureReal_mono fun _ (h : sampleMin X _ < a) ↦ h.le
  refine hmono.trans ((prob_sampleMin_le_le_mul_rpow_chernoff hn hr hp0 hp1 ha0 hap hLaw).trans ?_)
  refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le one_le_two ?_)
    (Nat.cast_nonneg r)
  linarith [Real.logb_nonneg one_lt_two
    (by linarith [Nat.cast_nonneg (α := ℝ) n] : (1 : ℝ) ≤ (n : ℝ) + 1)]

/-- Exact intermediate-value lower-quantile selection: when `0 < n`, `0 < r`, `0 < p < 1`,
`0 < δ < 1`, and `(log_2 r + klDeltaUpper δ n) / n ≤ klBits 0 p`, there exists `a ∈ [0, p)` such
that `klBits a p = (log_2 r + klDeltaUpper δ n) / n` and `P.real {ω | sampleMin X ω < a} ≤ δ / 2`.
-/
theorem exists_klBits_eq_upper_and_prob_sampleMin_lt_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {n r : ℕ} {p : unitInterval} {δ : ℝ} {X : Fin r → Ω → ℝ}
    (hn : 0 < n) (hr : 0 < r) (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1)
    (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hLaw : ∀ i, HasLaw (X i) (scaledBinomial n p) P)
    (hv_le : (Real.logb 2 r + klDeltaUpper δ n) / n ≤ klBits 0 p) :
    ∃ a ∈ Set.Ico (0 : ℝ) p,
      klBits a p = (Real.logb 2 r + klDeltaUpper δ n) / n ∧
        P.real {ω | sampleMin X ω < a} ≤ δ / 2 := by
  have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hr_pos : 0 < (r : ℝ) := Nat.cast_pos.mpr hr
  have hv_pos : 0 < (Real.logb 2 r + klDeltaUpper δ n) / n := by
    refine div_pos ?_ hn_pos
    have hr_log : 0 ≤ Real.logb 2 r := Real.logb_nonneg one_lt_two (by exact_mod_cast hr)
    linarith [one_lt_klDeltaUpper (n := n) hδ0 hδ1]
  obtain ⟨a, ha_mem, ha_eq⟩ := exists_klBits_eq_of_mem_Ioc hp0 hp1 hv_pos hv_le
  refine ⟨a, ha_mem, ha_eq, ?_⟩
  refine (prob_sampleMin_lt_le_mul_rpow hn hr hp0 hp1 ha_mem.1 ha_mem.2.le hLaw).trans_eq ?_
  have hexp : -(n : ℝ) * klBits a p + 4 * Real.logb 2 (n + 1) = Real.logb 2 ((δ / 2) / r) := by
    rw [ha_eq, klDeltaUpper_def, one_div, Real.logb_inv,
      Real.logb_div (half_pos hδ0).ne' hr_pos.ne']
    field_simp [hn_pos.ne']
    ring
  rw [hexp, Real.rpow_logb zero_lt_two (by norm_num) (div_pos (half_pos hδ0) hr_pos),
    mul_div_cancel₀ _ hr_pos.ne']

/-- Lower-quantile existence with `a = 0` boundary fallback: when `0 < n`, `0 < r`, `0 < p < 1`,
`0 < δ < 1`, and each `X i` has marginal law `scaledBinomial n p`, there exists `a ∈ [0, p)` with
`P.real {ω | sampleMin X ω < a} ≤ δ / 2` and `klBits a p ≤ (log_2 r + klDeltaUpper δ n) / n`. -/
theorem exists_lower_quantile_prob_sampleMin_lt_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n r : ℕ} {p : unitInterval} {δ : ℝ} {X : Fin r → Ω → ℝ}
    (hn : 0 < n) (hr : 0 < r) (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1)
    (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hLaw : ∀ i, HasLaw (X i) (scaledBinomial n p) P) :
    ∃ a ∈ Set.Ico (0 : ℝ) p,
      P.real {ω | sampleMin X ω < a} ≤ δ / 2 ∧
        klBits a p ≤ (Real.logb 2 r + klDeltaUpper δ n) / n := by
  rcases le_or_gt ((Real.logb 2 r + klDeltaUpper δ n) / n) (klBits 0 p) with hv_le | hv_gt
  · obtain ⟨a, ha_mem, ha_eq, ha_prob⟩ :=
      exists_klBits_eq_upper_and_prob_sampleMin_lt_le hn hr hp0 hp1 hδ0 hδ1 hLaw hv_le
    exact ⟨a, ha_mem, ha_prob, ha_eq.le⟩
  · refine ⟨0, ⟨le_rfl, hp0⟩, ?_, hv_gt.le⟩
    have hae := ae_sampleMin_mem_Icc hn hr (q := fun _ ↦ p) hLaw
    have hnull : P {ω | sampleMin X ω < 0} = 0 :=
      measure_mono_null (fun _ (hlt : sampleMin X _ < 0) ↦ not_le_of_gt hlt)
        (ae_iff.mp (hae.mono fun _ hω ↦ hω.1))
    rw [measureReal_def, hnull, ENNReal.toReal_zero]
    exact (half_pos hδ0).le

/-! ### Independence survival identity, exponential bound, and sharp lower threshold -/

/-- Exact survival probability of `sampleMin X` for `r > 0` independent and identically
distributed real random variables with common probability law `μ`:
`P.real {ω | b < sampleMin X ω} = (1 - μ.real (Set.Iic b)) ^ r`. -/
theorem prob_sampleMin_gt_eq_pow {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {μ : Measure ℝ} [IsProbabilityMeasure μ] {r : ℕ} {b : ℝ} {X : Fin r → Ω → ℝ}
    (hr : 0 < r) (hIndep : iIndepFun X P) (hLaw : ∀ i, HasLaw (X i) μ P) :
    P.real {ω | b < sampleMin X ω} = (1 - μ.real (Set.Iic b)) ^ r := by
  have hinter : {ω | b < sampleMin X ω} = ⋂ i : Fin r, {ω | b < X i ω} := by
    ext ω; simp [lt_sampleMin_iff hr]
  rw [measureReal_def, hinter,
    hIndep.meas_iInter (s := fun i ↦ {ω | b < X i ω})
      (fun i ↦ ⟨Set.Ioi b, measurableSet_Ioi, rfl⟩),
    ENNReal.toReal_prod]
  have hterm : ∀ i : Fin r, (P {ω | b < X i ω}).toReal = 1 - μ.real (Set.Iic b) := fun i ↦ by
    rw [← measureReal_def, (hLaw i).measureReal_eq measurableSet_Ioi,
      show {x : ℝ | b < x} = (Set.Iic b)ᶜ by ext x; simp,
      probReal_compl_eq_one_sub measurableSet_Iic]
  rw [Finset.prod_congr rfl fun i _ ↦ hterm i, Finset.prod_const, Finset.card_fin]

/-- Exponential survival upper bound on `P.real {ω | b < sampleMin X ω}` for `r > 0` independent
random variables with law `scaledBinomial n p` (`0 < n`, `0 < p < 1`, `0 ≤ b ≤ p`). -/
theorem prob_sampleMin_gt_le_exp_rpow {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n r : ℕ} {p : unitInterval} {b : ℝ} {X : Fin r → Ω → ℝ}
    (hn : 0 < n) (hr : 0 < r) (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1)
    (hb0 : 0 ≤ b) (hbp : b ≤ p)
    (hIndep : iIndepFun X P) (hLaw : ∀ i, HasLaw (X i) (scaledBinomial n p) P) :
    P.real {ω | b < sampleMin X ω} ≤
      Real.exp (-(r : ℝ) * (2 : ℝ) ^ (-(n : ℝ) * klBits b p - 4 * Real.logb 2 (n + 1) -
        max (Real.logb 2 ((p : ℝ) / (1 - p))) 0)) := by
  rw [prob_sampleMin_gt_eq_pow hr hIndep hLaw]
  set x : ℝ := (scaledBinomial n p).real (Set.Iic b)
  have h1x_le : (1 - x) ^ r ≤ Real.exp (-(r : ℝ) * x) := by
    have hbase : 1 - x ≤ Real.exp (-x) := by
      simpa [sub_eq_add_neg, add_comm] using Real.add_one_le_exp (-x)
    refine (pow_le_pow_left₀ (sub_nonneg.mpr measureReal_le_one) hbase r).trans_eq ?_
    rw [← Real.exp_nat_mul]; ring_nf
  refine h1x_le.trans (Real.exp_le_exp.mpr ?_)
  have hlow : (2 : ℝ) ^ (-(n : ℝ) * klBits b p - 4 * Real.logb 2 (n + 1) -
      max (Real.logb 2 ((p : ℝ) / (1 - p))) 0) ≤ x :=
    prob_scaledBinomial_le_lower hn hp0 hp1 hb0 hbp HasLaw.id
  exact mul_le_mul_of_nonpos_left hlow (neg_nonpos.mpr (Nat.cast_nonneg r))

/-- Sharp finite-sample lower KL threshold
`(log_2 r - log_2 (log (1 / (δ / 2))) - 4 * log_2 (n + 1) - max (log_2 (p / (1 - p))) 0) / n`. -/
noncomputable def klLowerSharp (r : ℕ) (δ : ℝ) (p : unitInterval) (n : ℕ) : ℝ :=
  (Real.logb 2 r - Real.logb 2 (Real.log (1 / (δ / 2))) - 4 * Real.logb 2 (n + 1) -
    max (Real.logb 2 ((p : ℝ) / (1 - p))) 0) / n

theorem klLowerSharp_def (r : ℕ) (δ : ℝ) (p : unitInterval) (n : ℕ) :
    klLowerSharp r δ p n =
      (Real.logb 2 r - Real.logb 2 (Real.log (1 / (δ / 2))) - 4 * Real.logb 2 (n + 1) -
        max (Real.logb 2 ((p : ℝ) / (1 - p))) 0) / n := by rfl

/-- For `0 < n` and `δ ∈ (0, 1)`, the symmetric lower endpoint `(log_2 r - klDelta δ p n) / n` is
strictly smaller than `klLowerSharp r δ p n`. -/
theorem sub_klDelta_div_lt_klLowerSharp {n r : ℕ} {p : unitInterval} {δ : ℝ}
    (hn : 0 < n) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    (Real.logb 2 r - klDelta δ p n) / n < klLowerSharp r δ p n := by
  rw [klDelta_def, klLowerSharp_def, div_lt_div_iff_of_pos_right (Nat.cast_pos.mpr hn)]
  linarith [logb_log_lt_logb hδ0 hδ1]

/-- For `0 < n` and `δ ∈ (0, 1)`, `klLowerSharp r δ p n` is strictly smaller than the asymmetric
upper endpoint `(log_2 r + klDeltaUpper δ n) / n`. -/
theorem klLowerSharp_lt_add_klDeltaUpper_div {n r : ℕ} {p : unitInterval} {δ : ℝ}
    (hn : 0 < n) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    klLowerSharp r δ p n < (Real.logb 2 r + klDeltaUpper δ n) / n := by
  rw [klLowerSharp_def, klDeltaUpper_def, div_lt_div_iff_of_pos_right (Nat.cast_pos.mpr hn)]
  set u : ℝ := 1 / (δ / 2)
  have hu2 : 2 < u := by dsimp [u]; rw [lt_div_iff₀ (half_pos hδ0)]; linarith
  have hlog2_gt : (2 : ℝ)⁻¹ < Real.log 2 := by
    have hexp4 : Real.exp 1 < (2 : ℝ) ^ (2 : ℕ) :=
      Real.exp_one_lt_three.trans (by norm_num)
    have h1 : 1 < Real.log ((2 : ℝ) ^ (2 : ℕ)) :=
      (Real.lt_log_iff_exp_lt (by norm_num)).mpr hexp4
    rw [Real.log_pow] at h1
    push_cast at h1
    linarith
  have hlog_u_gt : (2 : ℝ)⁻¹ < Real.log u :=
    hlog2_gt.trans (Real.log_lt_log zero_lt_two hu2)
  have hlogb_log : -1 < Real.logb 2 (Real.log u) := by
    have hinv : Real.logb 2 ((2 : ℝ)⁻¹) = -1 := by
      rw [Real.logb_inv, Real.logb_self_eq_one one_lt_two]
    linarith [Real.logb_lt_logb one_lt_two (by norm_num) hlog_u_gt]
  have hlogb_u : 1 < Real.logb 2 u := by
    linarith [Real.logb_self_eq_one one_lt_two,
      Real.logb_lt_logb one_lt_two zero_lt_two hu2]
  linarith [Real.logb_nonneg one_lt_two
      (by linarith [Nat.cast_nonneg (α := ℝ) n] : (1 : ℝ) ≤ (n : ℝ) + 1),
    le_max_right (Real.logb 2 ((p : ℝ) / (1 - p))) 0]

private lemma exp_neg_mul_rpow_klLowerSharp {n r : ℕ} {p : unitInterval} {δ : ℝ}
    (hn : 0 < n) (hr : 0 < r) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    Real.exp (-(r : ℝ) * (2 : ℝ) ^ (-(n : ℝ) * klLowerSharp r δ p n -
      4 * Real.logb 2 (n + 1) - max (Real.logb 2 ((p : ℝ) / (1 - p))) 0)) = δ / 2 := by
  have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hr_pos : 0 < (r : ℝ) := Nat.cast_pos.mpr hr
  have hu_gt : 1 < 1 / (δ / 2) := by rw [lt_div_iff₀ (half_pos hδ0)]; linarith
  have hlog_pos : 0 < Real.log (1 / (δ / 2)) := Real.log_pos hu_gt
  have hexp : -(n : ℝ) * klLowerSharp r δ p n - 4 * Real.logb 2 (n + 1) -
      max (Real.logb 2 ((p : ℝ) / (1 - p))) 0 =
      Real.logb 2 (Real.log (1 / (δ / 2)) / r) := by
    rw [klLowerSharp_def, Real.logb_div hlog_pos.ne' hr_pos.ne']
    field_simp [hn_pos.ne']
    ring
  rw [hexp, Real.rpow_logb zero_lt_two (by norm_num) (div_pos hlog_pos hr_pos),
    show -(r : ℝ) * (Real.log (1 / (δ / 2)) / r) = -Real.log (1 / (δ / 2)) by
      field_simp [hr_pos.ne'],
    one_div, Real.log_inv, neg_neg, Real.exp_log (half_pos hδ0)]

/-- Exact intermediate-value upper-quantile selection: when `0 < n`, `0 < p < 1`, `δ ∈ (0, 1)`,
`klDelta δ p n < log_2 r`, and `klLowerSharp r δ p n ≤ klBits 0 p`, there exists `b ∈ [0, p)` such
that `klBits b p = klLowerSharp r δ p n` and `P.real {ω | b < sampleMin X ω} ≤ δ / 2`. -/
theorem exists_upper_quantile_prob_sampleMin_gt_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n r : ℕ} {p : unitInterval} {δ : ℝ} {X : Fin r → Ω → ℝ}
    (hn : 0 < n) (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1)
    (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hIndep : iIndepFun X P) (hLaw : ∀ i, HasLaw (X i) (scaledBinomial n p) P)
    (hΔ : klDelta δ p n < Real.logb 2 r)
    (h0 : klLowerSharp r δ p n ≤ klBits 0 p) :
    ∃ b ∈ Set.Ico (0 : ℝ) p,
      klBits b p = klLowerSharp r δ p n ∧ P.real {ω | b < sampleMin X ω} ≤ δ / 2 := by
  have hr : 0 < r := pos_of_klDelta_lt_logb hδ0 hδ1 hΔ
  have hlow_pos : 0 < klLowerSharp r δ p n :=
    (div_pos (sub_pos.mpr hΔ) (Nat.cast_pos.mpr hn)).trans
      (sub_klDelta_div_lt_klLowerSharp hn hδ0 hδ1)
  obtain ⟨b, hb_mem, hb_eq⟩ := exists_klBits_eq_of_mem_Ioc hp0 hp1 hlow_pos h0
  refine ⟨b, hb_mem, hb_eq, ?_⟩
  refine (prob_sampleMin_gt_le_exp_rpow hn hr hp0 hp1 hb_mem.1 hb_mem.2.le hIndep hLaw).trans_eq ?_
  rw [hb_eq, exp_neg_mul_rpow_klLowerSharp hn hr hδ0 hδ1]

/-- Zero-collapse survival bound: when `0 < n`, `0 < r`, `0 < p < 1`, `δ ∈ (0, 1)`, and
`klBits 0 p < klLowerSharp r δ p n`, `P.real {ω | 0 < sampleMin X ω} ≤ δ / 2`. -/
theorem prob_sampleMin_pos_le_half {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n r : ℕ} {p : unitInterval} {δ : ℝ} {X : Fin r → Ω → ℝ}
    (hn : 0 < n) (hr : 0 < r) (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1)
    (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hIndep : iIndepFun X P) (hLaw : ∀ i, HasLaw (X i) (scaledBinomial n p) P)
    (h0 : klBits 0 p < klLowerSharp r δ p n) :
    P.real {ω | 0 < sampleMin X ω} ≤ δ / 2 := by
  refine (prob_sampleMin_gt_le_exp_rpow hn hr hp0 hp1 le_rfl hp0.le hIndep hLaw).trans ?_
  rw [← exp_neg_mul_rpow_klLowerSharp (p := p) hn hr hδ0 hδ1]
  refine Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left ?_ (neg_nonpos.mpr (Nat.cast_nonneg r)))
  refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
  have hmul : (n : ℝ) * klBits 0 p < (n : ℝ) * klLowerSharp r δ p n :=
    mul_lt_mul_of_pos_left h0 (Nat.cast_pos.mpr hn)
  linarith

/-- Zero-collapse concentration bound: when `0 < n`, `0 < r`, `0 < p < 1`, `δ ∈ (0, 1)`, and
`klBits 0 p < klLowerSharp r δ p n`, `1 - δ / 2 ≤ P.real {ω | sampleMin X ω = 0}`. -/
theorem prob_sampleMin_eq_zero_ge_one_sub_half {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n r : ℕ} {p : unitInterval} {δ : ℝ} {X : Fin r → Ω → ℝ}
    (hn : 0 < n) (hr : 0 < r) (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1)
    (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hIndep : iIndepFun X P) (hLaw : ∀ i, HasLaw (X i) (scaledBinomial n p) P)
    (h0 : klBits 0 p < klLowerSharp r δ p n) :
    1 - δ / 2 ≤ P.real {ω | sampleMin X ω = 0} := by
  have : IsProbabilityMeasure P := (hLaw ⟨0, hr⟩).isProbabilityMeasure
  set N : Set Ω := {ω | sampleMin X ω < 0}
  set E0 : Set Ω := {ω | sampleMin X ω = 0}
  set Ep : Set Ω := {ω | 0 < sampleMin X ω}
  have hae := ae_sampleMin_mem_Icc hn hr (q := fun _ ↦ p) hLaw
  have hN_zero : P.real N = 0 := by
    have hnull : P N = 0 :=
      measure_mono_null (fun _ (hlt : sampleMin X _ < 0) ↦ not_le_of_gt hlt)
        (ae_iff.mp (hae.mono fun _ hω ↦ hω.1))
    rw [measureReal_def, hnull, ENNReal.toReal_zero]
  have hcov : (Set.univ : Set Ω) ⊆ (N ∪ E0) ∪ Ep := fun ω _ ↦ by
    rcases lt_trichotomy (sampleMin X ω) 0 with hlt | heq | hgt
    · exact Or.inl (Or.inl hlt)
    · exact Or.inl (Or.inr heq)
    · exact Or.inr hgt
  have h1 : 1 ≤ P.real ((N ∪ E0) ∪ Ep) := by
    simpa [probReal_univ] using measureReal_mono (μ := P) hcov
  linarith [measureReal_union_le (μ := P) (N ∪ E0) Ep, measureReal_union_le (μ := P) N E0,
    prob_sampleMin_pos_le_half hn hr hp0 hp1 hδ0 hδ1 hIndep hLaw h0]

/-! ### High-probability KL-divergence bounds for the minimum of i.i.d. scaled binomials -/

/-- Sharp asymmetric finite-sample concentration of the minimum of `r` i.i.d. `scaledBinomial n p`
random variables (`0 < n`, `0 < p < 1`, `δ ∈ (0, 1)`, `klDelta δ p n < log_2 r`): if
`klBits 0 p < klLowerSharp r δ p n`, then `sampleMin X = 0` with probability at least `1 - δ / 2`;
otherwise `sampleMin X < p` and `klBits (sampleMin X) p` lies in
`[klLowerSharp r δ p n, (log_2 r + klDeltaUpper δ n) / n]` with probability at least `1 - δ`. -/
theorem min_iid_scaledBinomial_klBits_sharp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n r : ℕ} {p : unitInterval} {δ : ℝ} {X : Fin r → Ω → ℝ}
    (hn : 0 < n) (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1)
    (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hIndep : iIndepFun X P) (hLaw : ∀ i, HasLaw (X i) (scaledBinomial n p) P)
    (hΔ : klDelta δ p n < Real.logb 2 r) :
    if klBits 0 p < klLowerSharp r δ p n then
      1 - δ / 2 ≤ P.real {ω | sampleMin X ω = 0}
    else
      1 - δ ≤ P.real {ω | sampleMin X ω < p ∧
        klBits (sampleMin X ω) p ∈
          Set.Icc (klLowerSharp r δ p n) ((Real.logb 2 r + klDeltaUpper δ n) / n)} := by
  have hr : 0 < r := pos_of_klDelta_lt_logb hδ0 hδ1 hΔ
  have : IsProbabilityMeasure P := (hLaw ⟨0, hr⟩).isProbabilityMeasure
  split_ifs with h0
  · exact prob_sampleMin_eq_zero_ge_one_sub_half hn hr hp0 hp1 hδ0 hδ1 hIndep hLaw h0
  · obtain ⟨a, ha_mem, ha_prob, ha_kl⟩ :=
      exists_lower_quantile_prob_sampleMin_lt_le hn hr hp0 hp1 hδ0 hδ1 hLaw
    obtain ⟨b, hb_mem, hb_kl, hb_prob⟩ :=
      exists_upper_quantile_prob_sampleMin_gt_le hn hp0 hp1 hδ0 hδ1 hIndep hLaw hΔ (not_lt.mp h0)
    have hinc := prob_lt_and_klBits_mem_Icc_ge (P := P) (X := X) ha_mem.1 hb_mem.2 hp1
    have hlow : 1 - δ ≤ P.real {ω | sampleMin X ω < p ∧
        klBits (sampleMin X ω) p ∈ Set.Icc (klBits b p) (klBits a p)} := by linarith
    refine hlow.trans (measureReal_mono fun ω hω ↦ ⟨hω.1, ?_, hω.2.2.trans ha_kl⟩)
    rw [← hb_kl]; exact hω.2.1

/-- Finite-sample concentration of the minimum of `r` i.i.d. `scaledBinomial n p` random variables
omitting the positive-part odds term `max (log_2 (p / (1 - p))) 0` from the upper KL endpoint
(`klDeltaUpper δ n` in place of `klDelta δ p n`). -/
theorem min_iid_scaledBinomial_klBits_no_posPart_upper {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {n r : ℕ} {p : unitInterval} {δ : ℝ} {X : Fin r → Ω → ℝ}
    (hn : 0 < n) (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1)
    (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hIndep : iIndepFun X P) (hLaw : ∀ i, HasLaw (X i) (scaledBinomial n p) P)
    (hΔ : klDelta δ p n < Real.logb 2 r) :
    if klBits 0 p < (Real.logb 2 r - klDelta δ p n) / n then
      1 - δ ≤ P.real {ω | sampleMin X ω = 0}
    else
      1 - δ ≤ P.real {ω | sampleMin X ω < p ∧
        klBits (sampleMin X ω) p ∈
          Set.Icc ((Real.logb 2 r - klDelta δ p n) / n)
            ((Real.logb 2 r + klDeltaUpper δ n) / n)} := by
  have hr : 0 < r := pos_of_klDelta_lt_logb hδ0 hδ1 hΔ
  have : IsProbabilityMeasure P := (hLaw ⟨0, hr⟩).isProbabilityMeasure
  have hsharp := min_iid_scaledBinomial_klBits_sharp hn hp0 hp1 hδ0 hδ1 hIndep hLaw hΔ
  have hlt_low := sub_klDelta_div_lt_klLowerSharp (r := r) (p := p) hn hδ0 hδ1
  have hlt_up := klLowerSharp_lt_add_klDeltaUpper_div (r := r) (p := p) hn hδ0 hδ1
  split_ifs at hsharp with hmid
  · split_ifs with h0
    · linarith
    · have hsub : P.real {ω | sampleMin X ω = 0} ≤
          P.real {ω | sampleMin X ω < p ∧ klBits (sampleMin X ω) p ∈
            Set.Icc ((Real.logb 2 r - klDelta δ p n) / n)
              ((Real.logb 2 r + klDeltaUpper δ n) / n)} :=
        measureReal_mono fun ω (hω : sampleMin X ω = 0) ↦ by
          change sampleMin X ω < p ∧ klBits (sampleMin X ω) p ∈
            Set.Icc ((Real.logb 2 r - klDelta δ p n) / n)
              ((Real.logb 2 r + klDeltaUpper δ n) / n)
          rw [hω]
          exact ⟨hp0, not_lt.mp h0, (hmid.trans hlt_up).le⟩
      linarith
  · split_ifs with h0
    · exact absurd (h0.trans hlt_low) hmid
    · exact hsharp.trans (measureReal_mono fun ω hω ↦ ⟨hω.1, hlt_low.le.trans hω.2.1, hω.2.2⟩)

/-- Symmetric finite-sample KL-divergence concentration of the minimum of `r` i.i.d.
`scaledBinomial n p` random variables (`0 < n`, `0 < p < 1`, `δ ∈ (0, 1)`,
`klDelta δ p n < log_2 r`): if `klBits 0 p < (log_2 r - klDelta δ p n) / n`, then `sampleMin X = 0`
with probability at least `1 - δ`; otherwise `sampleMin X < p` and `klBits (sampleMin X) p` lies in
`[(log_2 r - klDelta δ p n) / n, (log_2 r + klDelta δ p n) / n]` with probability at least `1 - δ`.
-/
theorem min_iid_scaledBinomial_klBits {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n r : ℕ} {p : unitInterval} {δ : ℝ} {X : Fin r → Ω → ℝ}
    (hn : 0 < n) (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1)
    (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hIndep : iIndepFun X P) (hLaw : ∀ i, HasLaw (X i) (scaledBinomial n p) P)
    (hΔ : klDelta δ p n < Real.logb 2 r) :
    if klBits 0 p < (Real.logb 2 r - klDelta δ p n) / n then
      1 - δ ≤ P.real {ω | sampleMin X ω = 0}
    else
      1 - δ ≤ P.real {ω | sampleMin X ω < p ∧
        klBits (sampleMin X ω) p ∈
          Set.Icc ((Real.logb 2 r - klDelta δ p n) / n)
            ((Real.logb 2 r + klDelta δ p n) / n)} := by
  have hr : 0 < r := pos_of_klDelta_lt_logb hδ0 hδ1 hΔ
  have : IsProbabilityMeasure P := (hLaw ⟨0, hr⟩).isProbabilityMeasure
  have href := min_iid_scaledBinomial_klBits_no_posPart_upper hn hp0 hp1 hδ0 hδ1 hIndep hLaw hΔ
  split_ifs with h0 <;> split_ifs at href
  · exact href
  · have hup_le : (Real.logb 2 r + klDeltaUpper δ n) / n ≤ (Real.logb 2 r + klDelta δ p n) / n :=
      div_le_div_of_nonneg_right (add_le_add_right (klDeltaUpper_le_klDelta δ p n) _)
        (Nat.cast_nonneg n)
    exact href.trans (measureReal_mono fun ω hω ↦ ⟨hω.1, hω.2.1, hω.2.2.trans hup_le⟩)

/-- Zero-collapse branch of `min_iid_scaledBinomial_klBits`: when
`klBits 0 p < (log_2 r - klDelta δ p n) / n`, `sampleMin X = 0` holds with probability at least
`1 - δ`. -/
theorem min_iid_scaledBinomial_eq_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n r : ℕ} {p : unitInterval} {δ : ℝ} {X : Fin r → Ω → ℝ}
    (hn : 0 < n) (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1)
    (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hIndep : iIndepFun X P) (hLaw : ∀ i, HasLaw (X i) (scaledBinomial n p) P)
    (hΔ : klDelta δ p n < Real.logb 2 r)
    (h0 : klBits 0 p < (Real.logb 2 r - klDelta δ p n) / n) :
    1 - δ ≤ P.real {ω | sampleMin X ω = 0} := by
  have h := min_iid_scaledBinomial_klBits hn hp0 hp1 hδ0 hδ1 hIndep hLaw hΔ
  split_ifs at h
  exact h

/-- Interior KL-interval branch of `min_iid_scaledBinomial_klBits`: when
`(log_2 r - klDelta δ p n) / n ≤ klBits 0 p`, `sampleMin X < p` and `klBits (sampleMin X) p` lies
in `[(log_2 r - klDelta δ p n) / n, (log_2 r + klDelta δ p n) / n]` with probability at least
`1 - δ`. -/
theorem min_iid_scaledBinomial_klBits_mem_Icc {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n r : ℕ} {p : unitInterval} {δ : ℝ} {X : Fin r → Ω → ℝ}
    (hn : 0 < n) (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1)
    (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hIndep : iIndepFun X P) (hLaw : ∀ i, HasLaw (X i) (scaledBinomial n p) P)
    (hΔ : klDelta δ p n < Real.logb 2 r)
    (h0 : (Real.logb 2 r - klDelta δ p n) / n ≤ klBits 0 p) :
    1 - δ ≤ P.real {ω | sampleMin X ω < p ∧
      klBits (sampleMin X ω) p ∈
        Set.Icc ((Real.logb 2 r - klDelta δ p n) / n)
          ((Real.logb 2 r + klDelta δ p n) / n)} := by
  have h := min_iid_scaledBinomial_klBits hn hp0 hp1 hδ0 hδ1 hIndep hLaw hΔ
  split_ifs at h with hlt
  · exact absurd hlt (not_lt.mpr h0)
  · exact h

/-! ### Concrete intended-domain non-vacuity benchmarks -/

private lemma logb_two_four : Real.logb 2 4 = 2 := by
  rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.logb_pow,
    Real.logb_self_eq_one one_lt_two]; norm_num

/-- Joint intended-domain benchmark for the main interior branch of
`min_iid_scaledBinomial_klBits` on `P = Measure.pi (fun _ : Fin 4096 ↦ scaledBinomial 3 (3 / 4))`
with coordinate projections `X i ω = ω i` and confidence parameter `δ = 1 / 2`, where the
positive-part odds term equals `log_2 3 > 0`, `klDelta (1 / 2) p 3 < log_2 4096`, and
`(log_2 4096 - klDelta (1 / 2) p 3) / 3 ≤ klBits 0 p`. -/
theorem iid_scaledBinomial_main_branch_benchmark :
    let p : unitInterval := ⟨3 / 4, by constructor <;> norm_num⟩
    let P := Measure.pi (fun _ : Fin 4096 ↦ scaledBinomial 3 p)
    let X : Fin 4096 → (Fin 4096 → ℝ) → ℝ := fun i ω ↦ ω i
    iIndepFun X P ∧
      (∀ i, HasLaw (X i) (scaledBinomial 3 p) P) ∧
      0 < max (Real.logb 2 ((p : ℝ) / (1 - p))) 0 ∧
      klDelta (1 / 2) p 3 < Real.logb 2 (4096 : ℕ) ∧
      (Real.logb 2 (4096 : ℕ) - klDelta (1 / 2) p 3) / (3 : ℕ) ≤ klBits 0 p ∧
      (1 / 2 : ℝ) ≤ P.real {ω | sampleMin X ω < p ∧
        klBits (sampleMin X ω) p ∈
          Set.Icc ((Real.logb 2 (4096 : ℕ) - klDelta (1 / 2) p 3) / (3 : ℕ))
            ((Real.logb 2 (4096 : ℕ) + klDelta (1 / 2) p 3) / (3 : ℕ))} := by
  intro p P X
  have hIndep : iIndepFun X P := iIndepFun_pi (X := fun _ ↦ id) (fun _ ↦ aemeasurable_id)
  have hLaw : ∀ i, HasLaw (X i) (scaledBinomial 3 p) P :=
    fun i ↦ (measurePreserving_eval (fun _ : Fin 4096 ↦ scaledBinomial 3 p) i).hasLaw
  have hlog3_pos : 0 < Real.logb 2 3 := Real.logb_pos one_lt_two (by norm_num)
  have hlog3_lt : Real.logb 2 3 < 2 :=
    (Real.logb_lt_logb one_lt_two (by norm_num) (by norm_num : (3 : ℝ) < 4)).trans_eq logb_two_four
  have hmax : max (Real.logb 2 ((p : ℝ) / (1 - p))) 0 = Real.logb 2 3 := by
    rw [show ((p : ℝ) / (1 - p)) = 3 by change (3 / 4 : ℝ) / (1 - 3 / 4) = 3; norm_num,
      max_eq_left hlog3_pos.le]
  have hlog_r : Real.logb 2 (4096 : ℕ) = 12 := by
    rw [show ((4096 : ℕ) : ℝ) = (2 : ℝ) ^ (12 : ℕ) by norm_num, Real.logb_pow,
      Real.logb_self_eq_one one_lt_two]; norm_num
  have hΔ_eq : klDelta (1 / 2) p 3 = 10 + Real.logb 2 3 := by
    rw [klDelta_def, hmax, show (1 : ℝ) / ((1 / 2 : ℝ) / 2) = 4 by norm_num,
      show ((3 : ℕ) : ℝ) + 1 = 4 by norm_num, logb_two_four]; ring
  have hΔ : klDelta (1 / 2) p 3 < Real.logb 2 (4096 : ℕ) := by rw [hΔ_eq, hlog_r]; linarith
  have hkl0 : klBits 0 p = 2 := by
    rw [klBits_zero_left, show (1 : ℝ) - (p : ℝ) = 4⁻¹ by change 1 - (3 / 4 : ℝ) = 4⁻¹; norm_num,
      Real.logb_inv, logb_two_four, neg_neg]
  have h0 : (Real.logb 2 (4096 : ℕ) - klDelta (1 / 2) p 3) / (3 : ℕ) ≤ klBits 0 p := by
    rw [hlog_r, hΔ_eq, hkl0]; norm_num; linarith
  have hconc := min_iid_scaledBinomial_klBits_mem_Icc (n := 3) (r := 4096) (p := p) (δ := 1 / 2)
    (X := X) (by decide) (by change (0 : ℝ) < 3 / 4; norm_num)
    (by change (3 / 4 : ℝ) < 1; norm_num) (by norm_num) (by norm_num) hIndep hLaw hΔ h0
  exact ⟨hIndep, hLaw, hmax ▸ hlog3_pos, hΔ, h0, by linarith⟩

/-- Joint intended-domain benchmark for the zero-collapse branch of
`min_iid_scaledBinomial_klBits` on `P = Measure.pi (fun _ : Fin 16384 ↦ scaledBinomial 3 (1 / 2))`
with coordinate projections `X i ω = ω i` and confidence parameter `δ = 1 / 2`, where
`klDelta (1 / 2) p 3 < log_2 16384` and `klBits 0 p < (log_2 16384 - klDelta (1 / 2) p 3) / 3`. -/
theorem iid_scaledBinomial_zero_branch_benchmark :
    let p : unitInterval := ⟨1 / 2, by constructor <;> norm_num⟩
    let P := Measure.pi (fun _ : Fin 16384 ↦ scaledBinomial 3 p)
    let X : Fin 16384 → (Fin 16384 → ℝ) → ℝ := fun i ω ↦ ω i
    iIndepFun X P ∧
      (∀ i, HasLaw (X i) (scaledBinomial 3 p) P) ∧
      klDelta (1 / 2) p 3 < Real.logb 2 (16384 : ℕ) ∧
      klBits 0 p < (Real.logb 2 (16384 : ℕ) - klDelta (1 / 2) p 3) / (3 : ℕ) ∧
      (1 / 2 : ℝ) ≤ P.real {ω | sampleMin X ω = 0} := by
  intro p P X
  have hIndep : iIndepFun X P := iIndepFun_pi (X := fun _ ↦ id) (fun _ ↦ aemeasurable_id)
  have hLaw : ∀ i, HasLaw (X i) (scaledBinomial 3 p) P :=
    fun i ↦ (measurePreserving_eval (fun _ : Fin 16384 ↦ scaledBinomial 3 p) i).hasLaw
  have hmax : max (Real.logb 2 ((p : ℝ) / (1 - p))) 0 = 0 := by
    rw [show ((p : ℝ) / (1 - p)) = 1 by change (1 / 2 : ℝ) / (1 - 1 / 2) = 1; norm_num,
      Real.logb_one, max_self]
  have hlog_r : Real.logb 2 (16384 : ℕ) = 14 := by
    rw [show ((16384 : ℕ) : ℝ) = (2 : ℝ) ^ (14 : ℕ) by norm_num, Real.logb_pow,
      Real.logb_self_eq_one one_lt_two]; norm_num
  have hΔ_eq : klDelta (1 / 2) p 3 = 10 := by
    rw [klDelta_def, hmax, show (1 : ℝ) / ((1 / 2 : ℝ) / 2) = 4 by norm_num,
      show ((3 : ℕ) : ℝ) + 1 = 4 by norm_num, logb_two_four]; norm_num
  have hΔ : klDelta (1 / 2) p 3 < Real.logb 2 (16384 : ℕ) := by rw [hΔ_eq, hlog_r]; norm_num
  have hkl0 : klBits 0 p = 1 := by
    rw [klBits_zero_left, show (1 : ℝ) - (p : ℝ) = 2⁻¹ by change 1 - (1 / 2 : ℝ) = 2⁻¹; norm_num,
      Real.logb_inv, Real.logb_self_eq_one one_lt_two, neg_neg]
  have h0 : klBits 0 p < (Real.logb 2 (16384 : ℕ) - klDelta (1 / 2) p 3) / (3 : ℕ) := by
    rw [hlog_r, hΔ_eq, hkl0]; norm_num
  have hconc := min_iid_scaledBinomial_eq_zero (n := 3) (r := 16384) (p := p) (δ := 1 / 2)
    (X := X) (by decide) (by change (0 : ℝ) < 1 / 2; norm_num)
    (by change (1 / 2 : ℝ) < 1; norm_num) (by norm_num) (by norm_num) hIndep hLaw hΔ h0
  exact ⟨hIndep, hLaw, hΔ, h0, by linarith⟩

end Papers.arxiv_2502_18611
