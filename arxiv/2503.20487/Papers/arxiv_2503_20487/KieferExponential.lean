module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kateryna Akbash, Ivan Matsak, "On
   asymptotic behavior of almost surely extreme values of independent random variables",
   arXiv:2503.20487, https://arxiv.org/abs/2503.20487. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2503_20487/README.md.
-/

public import PaperLib.Probability.ExtremeValue.PartialMaxCriterion
public import Mathlib.Probability.Distributions.Exponential
public import Papers.arxiv_2503_20487.Defs

import PaperLib.Probability.BorelCantelli.FatouSet
import PaperLib.Probability.Independence.BorelCantelli
import Mathlib.Analysis.PSeries
import TauCeti.Probability.Distributions.Exponential.Basic

/-!
# Exponential Benchmark Laws: Kiefer Boundary Thresholds, LIL, and LTL

This module formalizes the continuous unit-rate exponential benchmark laws from Section 1 of
K. Akbash and I. Matsak (`arXiv:2503.20487v1`), under standard Lean axioms:

1. **Kiefer's upper zero-one boundary law (Eq. (2))**: for independent unit-rate
   exponential random variables (`expMeasure 1`),
   `μ {ω | ∃ᶠ n in atTop, log n + c * log (log n) ≤ prefixSupMax τ n ω}` equals `1` for `c ≤ 1`
   and `0` for `c > 1` (`kiefer_eq2_expMeasure`).
2. **Kiefer's lower zero-one boundary law (Eq. (3), repaired)**:
   `μ {ω | ∃ᶠ n in atTop, prefixSupMax τ n ω ≤ log n - log (log (log n)) + c}` equals `1` for
   `c ≥ 0` and `0` for `c < 0` (`kiefer_eq3_repaired_expMeasure`), with a concrete witness at
   `c = 1 / 2` (`eq3_boundary_counterexample`) showing the paper's misprinted `c < 1` threshold has
   probability `1`.
3. **Almost-sure LIL and LTL**: `limsup_{n → ∞} (prefixSupMax τ n ω - log n) / log (log n) = 1`
   a.s. (`kiefer_lil_expMeasure`) and
   `liminf_{n → ∞} (prefixSupMax τ n ω - log n) / log (log (log n)) = -1` a.s.
   (`kiefer_ltl_expMeasure`).

## Main declarations

* `Papers.arxiv_2503_20487.kiefer_eq2_expMeasure`: upper zero-one threshold at `c = 1`.
* `Papers.arxiv_2503_20487.kiefer_eq3_repaired_expMeasure`: repaired lower zero-one threshold at
  `c = 0`.
* `Papers.arxiv_2503_20487.eq3_boundary_counterexample`: concrete witness on
  `(ℕ → ℝ, (expMeasure 1)^⊗ℕ)` at `c = 1 / 2`.
* `Papers.arxiv_2503_20487.kiefer_lil_expMeasure`: law of the iterated logarithm for exponential
  partial maxima.
* `Papers.arxiv_2503_20487.kiefer_ltl_expMeasure`: law of the triple logarithm for exponential
  partial maxima.

## Source correspondence

* `main.tex` (`arXiv:2503.20487v1`):
  - Section 1, lines 116–142 (`\label{f1*}`, LIL/LTL): `kiefer_eq2_expMeasure`,
    `kiefer_eq3_repaired_expMeasure`, `eq3_boundary_counterexample`, `kiefer_lil_expMeasure`,
    `kiefer_ltl_expMeasure`.

## Formalization Notes

* Section 1, Eq. (3) (`\label{f2*}`, line 132 of `arXiv:2503.20487v1`): the zero-probability case
  is printed as `c < 1` (overlapping the `c ≥ 0` unit-probability case on `[0, 1)`); the true
  threshold is `c < 0` (`kiefer_eq3_repaired_expMeasure`, `eq3_boundary_counterexample`).
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Nat Topology

namespace Papers.arxiv_2503_20487

section AnalyticHelpers

private lemma exp_one_le_four : Real.exp 1 ≤ 4 := by
  have hhalf : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ)) := by
    linarith [Real.add_one_le_exp (-(1 / 2 : ℝ))]
  have hexp_half : Real.exp (1 / 2 : ℝ) ≤ 2 := by
    have hprod : Real.exp (-(1 / 2 : ℝ)) * Real.exp (1 / 2 : ℝ) = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    nlinarith [Real.exp_pos (1 / 2 : ℝ)]
  calc Real.exp 1 = Real.exp (1 / 2 : ℝ) * Real.exp (1 / 2 : ℝ) := by rw [← Real.exp_add]; norm_num
    _ ≤ 2 * 2 := mul_self_le_mul_self (Real.exp_nonneg _) hexp_half
    _ = 4 := by norm_num

private lemma one_lt_log_of_five_le {x : ℝ} (hx : 5 ≤ x) : 1 < Real.log x := by
  have hexp : Real.exp 1 < x := lt_of_le_of_lt exp_one_le_four (by linarith)
  rwa [← Real.log_exp 1, Real.log_lt_log_iff (Real.exp_pos 1) (by linarith)]

private lemma one_lt_log_nat {m : ℕ} (hm : 5 ≤ m) : 1 < Real.log (m : ℝ) :=
  one_lt_log_of_five_le (Nat.ofNat_le_cast.mpr hm)

private lemma log_sub_log_le_sub {x y : ℝ} (hx1 : 1 ≤ x) (hxy : x ≤ y) :
    Real.log y - Real.log x ≤ y - x := by
  have hx : 0 < x := zero_lt_one.trans_le hx1
  have hy : 0 < y := hx.trans_le hxy
  have hle := Real.log_le_sub_one_of_pos (div_pos hy hx)
  rw [Real.log_div hy.ne' hx.ne'] at hle
  have hsub : y / x - 1 = (y - x) / x := by field_simp [hx.ne']
  linarith [div_le_self (sub_nonneg.mpr hxy) hx1]

private lemma log_le_two_mul_sqrt_pos {x : ℝ} (hx : 0 < x) : Real.log x ≤ 2 * Real.sqrt x := by
  have h := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hx)
  rw [Real.log_sqrt hx.le] at h; linarith

private lemma tendsto_log_div_self_atTop : Tendsto (fun x : ℝ ↦ Real.log x / x) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    ((tendsto_const_nhds (x := (2 : ℝ))).div_atTop Real.tendsto_sqrt_atTop) ?_ ?_
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    exact div_nonneg (Real.log_nonneg hx) (by linarith)
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    have hsx : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx
    calc Real.log x / x ≤ (2 * Real.sqrt x) / (Real.sqrt x * Real.sqrt x) := by
          rw [Real.mul_self_sqrt hx.le]
          exact div_le_div_of_nonneg_right (log_le_two_mul_sqrt_pos hx) hx.le
      _ = 2 / Real.sqrt x := by field_simp [hsx.ne']

private lemma tendsto_sq_log_div_self_atTop :
    Tendsto (fun x : ℝ ↦ (Real.log x) ^ 2 / x) atTop (𝓝 0) := by
  have h := (((tendsto_log_div_self_atTop.comp Real.tendsto_sqrt_atTop).pow 2).const_mul 4)
  refine (h.congr' ?_).trans (by norm_num)
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  have hsx : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx
  have hsq : Real.sqrt x ^ 2 = x := Real.sq_sqrt hx.le
  dsimp only [Function.comp_def]
  rw [Real.log_sqrt hx.le, div_pow]
  calc 4 * ((Real.log x / 2) ^ 2 / Real.sqrt x ^ 2)
      = (Real.log x) ^ 2 / (Real.sqrt x ^ 2) := by field_simp [hsx.ne']; ring
    _ = (Real.log x) ^ 2 / x := by rw [hsq]

private lemma tendsto_log_nat_atTop : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

private lemma tendsto_log2_nat_atTop :
    Tendsto (fun n : ℕ ↦ Real.log (Real.log (n : ℝ))) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_log_nat_atTop

private lemma tendsto_log3_nat_atTop :
    Tendsto (fun n : ℕ ↦ Real.log (Real.log (Real.log (n : ℝ)))) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_log2_nat_atTop

private lemma summable_one_div_nat_mul_log_rpow_iff {β : ℝ} (hβ : 0 < β) :
    Summable (fun n : ℕ ↦ 1 / ((n : ℝ) * (Real.log (n : ℝ)) ^ β)) ↔ 1 < β := by
  let g : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) * (Real.log (n : ℝ)) ^ β)
  have hg_nn : 0 ≤ᶠ[atTop] g := by
    filter_upwards [eventually_ge_atTop 5] with n hn
    have hlog := zero_lt_one.trans (one_lt_log_nat hn)
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    dsimp only [g]; positivity
  have hg_anti : ∀ᶠ n in atTop, g (n + 1) ≤ g n := by
    filter_upwards [eventually_ge_atTop 5] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hlog_n := zero_lt_one.trans (one_lt_log_nat hn)
    have hrpow_le : (Real.log (n : ℝ)) ^ β ≤ (Real.log ((n + 1 : ℕ) : ℝ)) ^ β :=
      Real.rpow_le_rpow hlog_n.le (Real.log_le_log hn_pos (Nat.cast_le.mpr (Nat.le_succ n))) hβ.le
    exact one_div_le_one_div_of_le (mul_pos hn_pos (Real.rpow_pos_of_pos hlog_n β))
      (mul_le_mul (Nat.cast_le.mpr (Nat.le_succ n)) hrpow_le (by positivity) (by positivity))
  rw [← summable_condensed_iff_of_eventually_nonneg hg_nn hg_anti]
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hc_pos : 0 < ((Real.log 2) ^ β)⁻¹ := inv_pos.mpr (Real.rpow_pos_of_pos hlog2_pos β)
  have hcongr : (fun k : ℕ ↦ (2 : ℝ) ^ k * g (2 ^ k)) =ᶠ[atTop]
      fun k : ℕ ↦ ((Real.log 2) ^ β)⁻¹ * ((k : ℝ) ^ β)⁻¹ := by
    filter_upwards [eventually_ge_atTop 1] with k hk
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
    dsimp only [g]
    rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow, Real.mul_rpow hk_pos.le hlog2_pos.le]
    field_simp [pow_ne_zero k two_ne_zero, (Real.rpow_pos_of_pos hlog2_pos β).ne',
      (Real.rpow_pos_of_pos hk_pos β).ne']
  rw [summable_congr_atTop hcongr, summable_mul_left_iff hc_pos.ne', Real.summable_nat_rpow_inv]

private lemma measureReal_Ici_expMeasure {γ : ℝ} (hγ : 0 < γ) {x : ℝ} (hx : 0 ≤ x) :
    (expMeasure γ).real (Set.Ici x) = Real.exp (-(γ * x)) := by
  have : IsProbabilityMeasure (expMeasure γ) := isProbabilityMeasure_expMeasure hγ
  have h0 : (expMeasure γ).real {x} = 0 := by simp [measureReal_def, measure_singleton]
  have hunion : Set.Ici x = ({x} : Set ℝ) ∪ Set.Ioi x := by ext y; simp [le_iff_eq_or_lt]
  rw [hunion, measureReal_union (Set.disjoint_singleton_left.mpr (lt_irrefl x)) measurableSet_Ioi,
    h0, zero_add, TauCeti.Probability.measureReal_Ioi_expMeasure hγ x, ite_eq_left hx]

end AnalyticHelpers

section KieferExponentialLaws

private lemma exp_neg_log_add_mul_log2 {m : ℕ} (hm5 : 5 ≤ m) (c : ℝ) :
    Real.exp (-(Real.log (m : ℝ) + c * Real.log (Real.log (m : ℝ)))) =
      1 / ((m : ℝ) * (Real.log (m : ℝ)) ^ c) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlog_pos : 0 < Real.log (m : ℝ) := zero_lt_one.trans (one_lt_log_nat hm5)
  rw [show -(Real.log (m : ℝ) + c * Real.log (Real.log (m : ℝ))) =
      -Real.log (m : ℝ) + -(Real.log (Real.log (m : ℝ)) * c) by ring,
    Real.exp_add, Real.exp_neg (Real.log (m : ℝ)), Real.exp_log hm_pos,
    Real.exp_neg (Real.log (Real.log (m : ℝ)) * c), ← Real.rpow_def_of_pos hlog_pos]
  field_simp [hm_pos.ne', (Real.rpow_pos_of_pos hlog_pos c).ne']

private lemma kiefer_eq2_gt_one {Ω : Type*} [MeasurableSpace Ω]
    {τ : ℕ → Ω → ℝ} {μ : Measure Ω}
    (hτ : IsIIDSample τ (expMeasure 1) μ) {c : ℝ} (hc : 1 < c) :
    μ {ω : Ω | ∃ᶠ n : ℕ in atTop,
      Real.log (n : ℝ) + c * Real.log (Real.log (n : ℝ)) ≤ prefixSupMax τ n ω} = 0 := by
  have : IsProbabilityMeasure μ := hτ.isProbabilityMeasure_left
  let w : ℕ → ℝ := fun n ↦ Real.log (n : ℝ) + c * Real.log (Real.log (n : ℝ))
  let B : ℕ → Set Ω := fun n ↦ {ω : Ω | w n ≤ τ (n - 1) ω}
  have hw_mono : MonotoneOn w (Set.Ici 5) := fun a ha b _ hab ↦ by
    have ha5 : 5 ≤ a := ha
    have hlog_a := zero_lt_one.trans (one_lt_log_nat ha5)
    have hlog_le := Real.log_le_log (Nat.cast_pos.mpr (by omega)) (Nat.cast_le.mpr hab)
    dsimp only [w]
    linarith [mul_le_mul_of_nonneg_left (Real.log_le_log hlog_a hlog_le) (zero_le_one.trans hc.le)]
  have hw_top : Tendsto w atTop atTop :=
    tendsto_log_nat_atTop.atTop_add_atTop
      (tendsto_log2_nat_atTop.const_mul_atTop (zero_lt_one.trans hc))
  have hB_sum : Summable (fun n : ℕ ↦ μ.real (B (n + 1))) := by
    refine ((summable_nat_add_iff 1).mpr
      ((summable_one_div_nat_mul_log_rpow_iff (zero_lt_one.trans hc)).mpr hc)).congr_atTop ?_
    filter_upwards [eventually_ge_atTop 4] with n hn
    have hm5 : 5 ≤ n + 1 := Nat.succ_le_succ hn
    have hwm_nn : 0 ≤ w (n + 1) := by
      dsimp only [w]
      linarith [one_lt_log_nat hm5,
        mul_pos (zero_lt_one.trans hc) (Real.log_pos (one_lt_log_nat hm5))]
    have hprob : μ.real (B (n + 1)) = (expMeasure 1).real (Set.Ici (w (n + 1))) := by
      change μ.real (τ n ⁻¹' Set.Ici (w (n + 1))) = _
      rw [measureReal_def, ← Measure.map_apply (hτ.measurable n) measurableSet_Ici,
        hτ.map_eq n, ← measureReal_def]
    rw [hprob, measureReal_Ici_expMeasure zero_lt_one hwm_nn, one_mul]
    exact (exp_neg_log_add_mul_log2 hm5 c).symm
  refine measure_mono_null (fun ω hω ↦ ?_) (lemma1_borel_cantelli_zero hB_sum)
  rw [mem_limsup_iff_frequently_mem]; by_contra hnot
  obtain ⟨N, hN⟩ := eventually_atTop.mp (not_frequently.mp hnot)
  set N₁ : ℕ := max N 5
  obtain ⟨m, hm_freq, hm_ge, hm_gt⟩ := (hω.and_eventually
    ((eventually_ge_atTop N₁).and (hw_top.eventually_gt_atTop (prefixSupMax τ N₁ ω)))).exists
  have hm1 : 1 ≤ m := (by omega : 1 ≤ N₁).trans hm_ge
  refine hm_freq.not_gt ?_
  rw [prefixSupMax_of_one_le τ hm1 ω,
    Finset.sup'_lt_iff (Finset.nonempty_range_iff.mpr (Nat.one_le_iff_ne_zero.mp hm1))]
  intro i hi
  by_cases hiN : i < N₁
  · exact (le_prefixSupMax τ hiN ω).trans_lt hm_gt
  · have hN₁i : N₁ ≤ i := Nat.le_of_not_lt hiN
    exact (not_le.mp (hN (i + 1) ((le_max_left N 5).trans (hN₁i.trans (Nat.le_succ i))))).trans_le
      (hw_mono ((le_max_right N 5).trans (hN₁i.trans (Nat.le_succ i)))
        ((le_max_right N 5).trans hm_ge) (Nat.succ_le_of_lt (Finset.mem_range.mp hi)))

private lemma kiefer_eq2_le_one {Ω : Type*} [MeasurableSpace Ω]
    {τ : ℕ → Ω → ℝ} {μ : Measure Ω}
    (hτ : IsIIDSample τ (expMeasure 1) μ) {c : ℝ} (hc : c ≤ 1) :
    μ {ω : Ω | ∃ᶠ n : ℕ in atTop,
      Real.log (n : ℝ) + c * Real.log (Real.log (n : ℝ)) ≤ prefixSupMax τ n ω} = 1 := by
  have : IsProbabilityMeasure μ := hτ.isProbabilityMeasure_left
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  let w : ℕ → ℝ := fun n ↦ Real.log (n : ℝ) + c * Real.log (Real.log (n : ℝ))
  let E : ℕ → Set Ω := fun n ↦ τ n ⁻¹' Set.Ioi (w (n + 1))
  have hE_meas : ∀ n : ℕ, MeasurableSet (E n) := fun n ↦
    measurableSet_Ioi.preimage (hτ.measurable n)
  have hE_indep : Pairwise (fun i j ↦ IndepSet (E i) (E j) μ) := fun i j hij ↦
    (indepFun_iff_indepSet_preimage (hτ.measurable i) (hτ.measurable j)).mp
      (hτ.iIndepFun.indepFun hij) _ _ measurableSet_Ioi measurableSet_Ioi
  have hE_div : ¬ Summable (fun n : ℕ ↦ μ.real (E n)) := fun hsum ↦ by
    apply mt (summable_one_div_nat_mul_log_rpow_iff zero_lt_one).mp (lt_irrefl 1)
    rw [← summable_nat_add_iff 5]
    refine Summable.of_nonneg_of_le
      (fun k ↦ by have := zero_lt_one.trans (one_lt_log_nat (Nat.le_add_left 5 k)); positivity)
      (fun k ↦ ?_) ((summable_nat_add_iff 4).mpr hsum)
    set m : ℕ := k + 5
    have hm5 : 5 ≤ m := Nat.le_add_left 5 k
    set u₁ : ℝ := Real.log (m : ℝ) + (1 : ℝ) * Real.log (Real.log (m : ℝ))
    have hu₁_nn : 0 ≤ u₁ := by
      have h1 := one_lt_log_nat hm5
      have h2 := Real.log_pos h1
      dsimp only [u₁]; linarith
    have hu₁_prob :
        (expMeasure 1).real (Set.Ioi u₁) = 1 / ((m : ℝ) * (Real.log (m : ℝ)) ^ (1 : ℝ)) := by
      rw [TauCeti.Probability.measureReal_Ioi_expMeasure zero_lt_one u₁,
        ite_eq_left hu₁_nn, one_mul]
      exact exp_neg_log_add_mul_log2 hm5 1
    have hw_le : w m ≤ u₁ := by
      dsimp only [w, u₁]
      linarith [mul_le_mul_of_nonneg_right hc (Real.log_pos (one_lt_log_nat hm5)).le]
    have hprob : μ.real (E (k + 4)) = (expMeasure 1).real (Set.Ioi (w m)) := by
      dsimp only [E]
      rw [show k + 4 + 1 = m by omega, measureReal_def,
        ← Measure.map_apply (hτ.measurable (k + 4)) measurableSet_Ioi, hτ.map_eq (k + 4),
        ← measureReal_def]
    rw [hprob, ← hu₁_prob]
    exact measureReal_mono (Set.Ioi_subset_Ioi hw_le) (measure_ne_top _ _)
  have h1 := measure_limsup_eq_one_of_pairwise_indepSet_of_not_summable hE_meas hE_indep hE_div
  refine le_antisymm prob_le_one (h1 ▸ measure_mono fun ω hω ↦ ?_)
  rw [mem_limsup_iff_frequently_mem, Filter.frequently_atTop] at hω
  rw [Set.mem_ofPred_eq, Filter.frequently_atTop]; intro N
  obtain ⟨n, hn, hmem⟩ := hω N
  exact ⟨n + 1, by omega,
    (Set.mem_Ioi.mp hmem).le.trans (le_prefixSupMax τ (Nat.lt_succ_self n) ω)⟩

/-- Upper zero-one boundary law for partial maxima of unit-rate exponential random variables:
`μ {ω | ∃ᶠ n in atTop, log n + c * log (log n) ≤ prefixSupMax τ n ω}` equals `1` if `c ≤ 1` and
`0` if `1 < c`. -/
theorem kiefer_eq2_expMeasure {Ω : Type*} [MeasurableSpace Ω]
    {τ : ℕ → Ω → ℝ} {μ : Measure Ω}
    (hτ : IsIIDSample τ (expMeasure 1) μ) (c : ℝ) :
    μ {ω : Ω | ∃ᶠ n : ℕ in atTop,
      Real.log (n : ℝ) + c * Real.log (Real.log (n : ℝ)) ≤ prefixSupMax τ n ω} =
        if c ≤ 1 then 1 else 0 := by
  split_ifs with hc
  · exact kiefer_eq2_le_one hτ hc
  · exact kiefer_eq2_gt_one hτ (lt_of_not_ge hc)

/-- Repaired lower zero-one boundary law for partial maxima of unit-rate exponential random
variables: `μ {ω | ∃ᶠ n in atTop, prefixSupMax τ n ω ≤ log n - log (log (log n)) + c}` equals `1`
if `0 ≤ c` and `0` if `c < 0`. -/
theorem kiefer_eq3_repaired_expMeasure {Ω : Type*} [MeasurableSpace Ω]
    {τ : ℕ → Ω → ℝ} {μ : Measure Ω}
    (hτ : IsIIDSample τ (expMeasure 1) μ) (c : ℝ) :
    μ {ω : Ω | ∃ᶠ n : ℕ in atTop,
      prefixSupMax τ n ω ≤
        Real.log (n : ℝ) - Real.log (Real.log (Real.log (n : ℝ))) + c} =
          if 0 ≤ c then 1 else 0 := by
  let u : ℕ → ℝ := fun n ↦ Real.log (n : ℝ) - Real.log (Real.log (Real.log (n : ℝ))) + c
  have hu_top : Tendsto u atTop atTop := by
    have hrat : Tendsto (fun n : ℕ ↦
        Real.log (Real.log (Real.log (n : ℝ))) / Real.log (n : ℝ)) atTop (𝓝 0) := by
      refine (((tendsto_log_div_self_atTop.comp tendsto_log2_nat_atTop).mul
        (tendsto_log_div_self_atTop.comp tendsto_log_nat_atTop)).congr' ?_).trans (by simp)
      filter_upwards [tendsto_log2_nat_atTop.eventually_gt_atTop 0] with n hL2
      dsimp only [Function.comp_def]; field_simp [hL2.ne']
    have hmul := tendsto_log_nat_atTop.atTop_mul_pos zero_lt_one
      (by simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub hrat)
    refine (hmul.atTop_add (tendsto_const_nhds (x := c))).congr' ?_
    filter_upwards [tendsto_log_nat_atTop.eventually_gt_atTop 0] with n hL1
    dsimp only [u]; field_simp [hL1.ne']
  obtain ⟨N₀, hN₀⟩ := ((eventually_ge_atTop 1).and <|
    (tendsto_log_nat_atTop.eventually_ge_atTop 2).and <|
      (tendsto_log2_nat_atTop.eventually_ge_atTop 2).and <|
        (tendsto_log3_nat_atTop.eventually_ge_atTop 1).and
          (hu_top.eventually_ge_atTop 0)).exists_forall_of_atTop
  have hu_mono_N₀ : MonotoneOn u (Set.Ici N₀) := fun a ha b _ hab ↦ by
    obtain ⟨ha1, hlog_a, hlog2_a, _, _⟩ := hN₀ a ha
    have h1 := Real.log_le_log (Nat.cast_pos.mpr ha1) (Nat.cast_le.mpr hab)
    have h2 := Real.log_le_log (by linarith) h1
    dsimp only [u]
    linarith [log_sub_log_le_sub (by linarith) h1, log_sub_log_le_sub (by linarith) h2]
  let v : ℕ → ℝ := fun n ↦ u (max n N₀)
  have hv_mono : MonotoneOn v (Set.Ici 1) := fun a _ b _ hab ↦
    hu_mono_N₀ (le_max_right a N₀) (le_max_right b N₀) (max_le_max_right N₀ hab)
  have hevent_eq : {ω : Ω | ∃ᶠ n : ℕ in atTop, prefixSupMax τ n ω ≤ u n} =
      Filter.limsup (fun n : ℕ ↦ {ω : Ω | prefixSupMax τ n ω ≤ v n}) atTop := by
    ext ω; rw [Set.mem_ofPred_eq, mem_limsup_iff_frequently_mem]
    refine frequently_congr ((eventually_ge_atTop N₀).mono fun n hn ↦ ?_)
    change prefixSupMax τ n ω ≤ u n ↔ prefixSupMax τ n ω ≤ u (max n N₀)
    rw [max_eq_left hn]
  rw [hevent_eq]
  set α : ℝ := Real.exp (-c)
  have hα_pos : 0 < α := Real.exp_pos (-c)
  have htail_v : ∀ n : ℕ, N₀ ≤ n →
      (n : ℝ) * (expMeasure 1).real (Set.Ioi (v n)) = α * Real.log (Real.log (n : ℝ)) ∧
      (expMeasure 1).real (Set.Ioi (v n)) *
          Real.exp (-((n : ℝ) * (expMeasure 1).real (Set.Ioi (v n)))) =
        α * Real.log (Real.log (n : ℝ)) / ((n : ℝ) * (Real.log (n : ℝ)) ^ α) := fun n hn ↦ by
    obtain ⟨hn1, hlog_n, hlog2_n, _, hun_nn⟩ := hN₀ n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
    have hlog_pos : 0 < Real.log (n : ℝ) := by linarith
    have hp : (expMeasure 1).real (Set.Ioi (v n)) = α * Real.log (Real.log (n : ℝ)) / (n : ℝ) := by
      dsimp only [v]; rw [max_eq_left hn,
        TauCeti.Probability.measureReal_Ioi_expMeasure zero_lt_one (u n), ite_eq_left hun_nn,
        one_mul]
      dsimp only [u, α]
      rw [show -(Real.log (n : ℝ) - Real.log (Real.log (Real.log (n : ℝ))) + c) =
          -c + Real.log (Real.log (Real.log (n : ℝ))) + -Real.log (n : ℝ) by ring,
        Real.exp_add, Real.exp_add, Real.exp_log (by linarith), Real.exp_neg (Real.log (n : ℝ)),
        Real.exp_log hn_pos, ← div_eq_mul_inv]
    have hnp : (n : ℝ) * (expMeasure 1).real (Set.Ioi (v n)) = α * Real.log (Real.log (n : ℝ)) := by
      rw [hp]; field_simp [hn_pos.ne']
    refine ⟨hnp, ?_⟩
    rw [hnp, hp, show -(α * Real.log (Real.log (n : ℝ))) = -(Real.log (Real.log (n : ℝ)) * α) by
      ring, Real.exp_neg (Real.log (Real.log (n : ℝ)) * α), ← Real.rpow_def_of_pos hlog_pos]
    field_simp [hn_pos.ne', (Real.rpow_pos_of_pos hlog_pos α).ne']
  have hnp_top :
      Tendsto (fun n : ℕ ↦ (n : ℝ) * (expMeasure 1).real (Set.Ioi (v n))) atTop atTop :=
    (tendsto_log2_nat_atTop.const_mul_atTop hα_pos).congr'
      ((eventually_ge_atTop N₀).mono fun n hn ↦ (htail_v n hn).1.symm)
  have hterm_shift : ∀ k : ℕ,
      (expMeasure 1).real (Set.Ioi (v (k + N₀ + 1))) *
        Real.exp (-((((k + N₀ : ℕ) : ℝ) + 1) * (expMeasure 1).real (Set.Ioi (v (k + N₀ + 1))))) =
      α * Real.log (Real.log ((k + (N₀ + 1) : ℕ) : ℝ)) /
        (((k + (N₀ + 1) : ℕ) : ℝ) * (Real.log ((k + (N₀ + 1) : ℕ) : ℝ)) ^ α) := fun k ↦ by
    rw [show k + N₀ + 1 = k + (N₀ + 1) by omega,
      show ((k + N₀ : ℕ) : ℝ) + 1 = ((k + (N₀ + 1) : ℕ) : ℝ) by push_cast; ring]
    exact (htail_v (k + (N₀ + 1)) (by omega)).2
  split_ifs with hc0
  · refine measure_limsup_prefixSupMax_le_eq_one_of_not_summable hτ hv_mono fun hsum ↦ ?_
    apply mt (summable_one_div_nat_mul_log_rpow_iff zero_lt_one).mp (lt_irrefl 1)
    rw [← summable_nat_add_iff (N₀ + 1)]
    refine Summable.of_nonneg_of_le (fun k ↦ by
        obtain ⟨hk1, hlog_k, _, _, _⟩ := hN₀ (k + (N₀ + 1)) (by omega)
        have hk_pos : (0 : ℝ) < ((k + (N₀ + 1) : ℕ) : ℝ) := Nat.cast_pos.mpr hk1
        have hlog_pos : 0 < Real.log ((k + (N₀ + 1) : ℕ) : ℝ) := by linarith
        positivity)
      (fun k ↦ ?_) (((summable_nat_add_iff N₀).mpr hsum).mul_left α⁻¹)
    set m : ℕ := k + (N₀ + 1)
    obtain ⟨hm1, hlog_m, hlog2_m, _, _⟩ := hN₀ m (by omega)
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm1
    have hlog_pos : 0 < Real.log (m : ℝ) := by linarith
    have hrpow_le : (Real.log (m : ℝ)) ^ α ≤ (Real.log (m : ℝ)) ^ (1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hc0))
    rw [hterm_shift k]
    calc 1 / ((m : ℝ) * (Real.log (m : ℝ)) ^ (1 : ℝ))
        ≤ 1 / ((m : ℝ) * (Real.log (m : ℝ)) ^ α) :=
          one_div_le_one_div_of_le (mul_pos hm_pos (Real.rpow_pos_of_pos hlog_pos α))
            (mul_le_mul_of_nonneg_left hrpow_le hm_pos.le)
      _ ≤ Real.log (Real.log (m : ℝ)) / ((m : ℝ) * (Real.log (m : ℝ)) ^ α) :=
          div_le_div_of_nonneg_right (by linarith)
            (mul_pos hm_pos (Real.rpow_pos_of_pos hlog_pos α)).le
      _ = α⁻¹ * (α * Real.log (Real.log (m : ℝ)) / ((m : ℝ) * (Real.log (m : ℝ)) ^ α)) := by
          field_simp [hα_pos.ne']
  · have hα_gt1 : 1 < α := Real.one_lt_exp_iff.mpr (neg_pos.mpr (lt_of_not_ge hc0))
    set β : ℝ := (1 + α) / 2
    set δ : ℝ := α - β
    have hβ_gt1 : 1 < β := by dsimp only [β]; linarith
    have hδ_pos : 0 < δ := by dsimp only [δ, β]; linarith
    refine measure_limsup_prefixSupMax_le_eq_zero_of_summable hτ hv_mono hnp_top ?_
    rw [← summable_nat_add_iff N₀]
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ ?_)
      (((summable_nat_add_iff (N₀ + 1)).mpr
        ((summable_one_div_nat_mul_log_rpow_iff (zero_lt_one.trans hβ_gt1)).mpr hβ_gt1)).mul_left
          (α / δ))
    set m : ℕ := k + (N₀ + 1)
    obtain ⟨hm1, hlog_m, _, _, _⟩ := hN₀ m (by omega)
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm1
    have hlog_pos : 0 < Real.log (m : ℝ) := by linarith
    have hlog2_le : Real.log (Real.log (m : ℝ)) ≤ (1 / δ) * (Real.log (m : ℝ)) ^ δ := by
      have hle := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hlog_pos δ)
      rw [Real.log_rpow hlog_pos] at hle
      rw [one_div, inv_mul_eq_div, le_div_iff₀' hδ_pos]; linarith
    rw [hterm_shift k, show (Real.log (m : ℝ)) ^ α =
        (Real.log (m : ℝ)) ^ δ * (Real.log (m : ℝ)) ^ β by
      rw [← Real.rpow_add hlog_pos]; exact congrArg (Real.rpow _) (by dsimp only [δ]; ring)]
    calc α * Real.log (Real.log (m : ℝ)) /
            ((m : ℝ) * ((Real.log (m : ℝ)) ^ δ * (Real.log (m : ℝ)) ^ β))
        ≤ α * ((1 / δ) * (Real.log (m : ℝ)) ^ δ) /
            ((m : ℝ) * ((Real.log (m : ℝ)) ^ δ * (Real.log (m : ℝ)) ^ β)) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hlog2_le hα_pos.le) (by positivity)
      _ = (α / δ) * (1 / ((m : ℝ) * (Real.log (m : ℝ)) ^ β)) := by
          field_simp [hδ_pos.ne', hm_pos.ne', (Real.rpow_pos_of_pos hlog_pos δ).ne',
            (Real.rpow_pos_of_pos hlog_pos β).ne']

/-- Concrete counterexample on `(ℕ → ℝ, (expMeasure 1)^⊗ℕ)` at `c = 1 / 2`: although `1 / 2 < 1`,
`0 ≤ 1 / 2` forces `{ω | ∃ᶠ n in atTop, prefixSupMax τ n ω ≤ log n - log (log (log n)) + 1 / 2}`
to have probability `1 ≠ 0`, confirming that the zero-probability threshold is `c < 0` rather than
`c < 1`. -/
theorem eq3_boundary_counterexample :
    let μ : Measure (ℕ → ℝ) := Measure.infinitePi (Function.const ℕ (expMeasure 1))
    let τ : ℕ → (ℕ → ℝ) → ℝ := fun i ω ↦ ω i
    IsProbabilityMeasure μ ∧ IsIIDSample τ (expMeasure 1) μ ∧
      (1 / 2 : ℝ) < 1 ∧ (0 : ℝ) ≤ 1 / 2 ∧
      μ {ω : ℕ → ℝ | ∃ᶠ n : ℕ in atTop,
        prefixSupMax τ n ω ≤
          Real.log (n : ℝ) - Real.log (Real.log (Real.log (n : ℝ))) + 1 / 2} = 1 ∧
      μ {ω : ℕ → ℝ | ∃ᶠ n : ℕ in atTop,
        prefixSupMax τ n ω ≤
          Real.log (n : ℝ) - Real.log (Real.log (Real.log (n : ℝ))) + 1 / 2} ≠ 0 := by
  intro μ τ
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  have hiid : IsIIDSample τ (expMeasure 1) μ := isIIDSample_eval_infinitePi (expMeasure 1)
  have hprob : μ {ω : ℕ → ℝ | ∃ᶠ n : ℕ in atTop, prefixSupMax τ n ω ≤
      Real.log (n : ℝ) - Real.log (Real.log (Real.log (n : ℝ))) + 1 / 2} = 1 := by
    rw [kiefer_eq3_repaired_expMeasure hiid (1 / 2), ite_eq_left (by norm_num)]
  exact ⟨hiid.isProbabilityMeasure_left, hiid, by norm_num, by norm_num, hprob, hprob ▸ one_ne_zero⟩

private lemma ae_frequently_prefixSupMax_of_prob_one {Ω : Type*} [MeasurableSpace Ω]
    {τ : ℕ → Ω → ℝ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hτ : ∀ i : ℕ, Measurable (τ i)) {S : ℕ → Set ℝ} (hS : ∀ n : ℕ, MeasurableSet (S n))
    (h1 : μ {ω : Ω | ∃ᶠ n : ℕ in atTop, prefixSupMax τ n ω ∈ S n} = 1) :
    ∀ᵐ ω ∂μ, ∃ᶠ n : ℕ in atTop, prefixSupMax τ n ω ∈ S n := by
  have hmeas : MeasurableSet {ω : Ω | ∃ᶠ n : ℕ in atTop, prefixSupMax τ n ω ∈ S n} := by
    have hset : {ω : Ω | ∃ᶠ n : ℕ in atTop, prefixSupMax τ n ω ∈ S n} =
        Filter.limsup (fun n : ℕ ↦ prefixSupMax τ n ⁻¹' S n) atTop := by
      ext ω; change (∃ᶠ n in atTop, ω ∈ prefixSupMax τ n ⁻¹' S n) ↔ _
      exact mem_limsup_iff_frequently_mem.symm
    rw [hset, limsup_eq_iInf_iSup_of_nat]
    exact .iInter fun _ ↦ .iUnion fun n ↦ .iUnion fun _ ↦
      (hS n).preimage (measurable_prefixSupMax hτ n)
  rw [ae_iff]; change μ {ω | ∃ᶠ n in atTop, prefixSupMax τ n ω ∈ S n}ᶜ = 0
  rw [prob_compl_eq_one_sub hmeas, h1, tsub_self]

/-- Almost-sure law of the iterated logarithm (LIL) for partial maxima of unit-rate exponential
random variables: `limsup_{n → ∞} (prefixSupMax τ n ω - log n) / log (log n) = 1` a.s. -/
theorem kiefer_lil_expMeasure {Ω : Type*} [MeasurableSpace Ω]
    {τ : ℕ → Ω → ℝ} {μ : Measure Ω} (hτ : IsIIDSample τ (expMeasure 1) μ) :
    ∀ᵐ ω ∂μ, Filter.limsup (fun n : ℕ ↦
      (((prefixSupMax τ n ω - Real.log (n : ℝ)) /
        Real.log (Real.log (n : ℝ)) : ℝ) : EReal)) atTop = 1 := by
  have : IsProbabilityMeasure μ := hτ.isProbabilityMeasure_left
  have hae_lo := ae_frequently_prefixSupMax_of_prob_one hτ.measurable
    (S := fun n ↦ Set.Ici (Real.log (n : ℝ) + 1 * Real.log (Real.log (n : ℝ))))
    (fun _ ↦ measurableSet_Ici) (by
      change μ {ω | ∃ᶠ n : ℕ in atTop, Real.log (n : ℝ) + 1 * Real.log (Real.log (n : ℝ)) ≤
        prefixSupMax τ n ω} = 1
      rw [kiefer_eq2_expMeasure hτ 1, ite_eq_left le_rfl])
  have hae_hi : ∀ᵐ ω ∂μ, ∀ k : ℕ, ∀ᶠ n : ℕ in atTop,
      prefixSupMax τ n ω <
        Real.log (n : ℝ) + (1 + 1 / ((k : ℝ) + 1)) * Real.log (Real.log (n : ℝ)) := by
    rw [ae_all_iff]; intro k; rw [ae_iff]
    have hcomp :
        {ω : Ω | ¬ ∀ᶠ n : ℕ in atTop, prefixSupMax τ n ω <
          Real.log (n : ℝ) + (1 + 1 / ((k : ℝ) + 1)) * Real.log (Real.log (n : ℝ))} =
        {ω : Ω | ∃ᶠ n : ℕ in atTop,
          Real.log (n : ℝ) + (1 + 1 / ((k : ℝ) + 1)) * Real.log (Real.log (n : ℝ)) ≤
            prefixSupMax τ n ω} := by
      ext ω; simp only [Set.mem_ofPred_eq, not_eventually, not_lt]
    rw [hcomp]
    exact kiefer_eq2_gt_one hτ (lt_add_of_pos_right 1 (by positivity))
  have hlim : Tendsto (fun k : ℕ ↦ ((1 + 1 / ((k : ℝ) + 1) : ℝ) : EReal)) atTop (𝓝 1) :=
    continuous_coe_real_ereal.continuousAt.tendsto.comp
      (by simpa only [add_zero] using (tendsto_const_nhds.add
        (tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)) :
        Tendsto (fun k : ℕ ↦ (1 : ℝ) + 1 / ((k : ℝ) + 1)) atTop (𝓝 (1 + 0))))
  filter_upwards [hae_lo, hae_hi] with ω hlo hhi
  refine le_antisymm (ge_of_tendsto hlim (Eventually.of_forall fun k ↦ ?_)) ?_
  · refine Filter.limsup_le_of_le (h := ?_)
    filter_upwards [hhi k, tendsto_log2_nat_atTop.eventually_gt_atTop 0] with n hlt hpos
    rw [EReal.coe_le_coe_iff, div_le_iff₀ hpos]; linarith
  · refine Filter.le_limsup_of_frequently_le
      ((hlo.and_eventually (tendsto_log2_nat_atTop.eventually_gt_atTop 0)).mono ?_)
    rintro n ⟨hge, hpos⟩
    change ((1 : ℝ) : EReal) ≤ _
    rw [EReal.coe_le_coe_iff, le_div_iff₀ hpos]; linarith [Set.mem_Ici.mp hge]

/-- Almost-sure law of the triple logarithm (LTL) for partial maxima of unit-rate exponential
random variables: `liminf_{n → ∞} (prefixSupMax τ n ω - log n) / log (log (log n)) = -1` a.s. -/
theorem kiefer_ltl_expMeasure {Ω : Type*} [MeasurableSpace Ω]
    {τ : ℕ → Ω → ℝ} {μ : Measure Ω} (hτ : IsIIDSample τ (expMeasure 1) μ) :
    ∀ᵐ ω ∂μ, Filter.liminf (fun n : ℕ ↦
      (((prefixSupMax τ n ω - Real.log (n : ℝ)) /
        Real.log (Real.log (Real.log (n : ℝ))) : ℝ) : EReal)) atTop = -1 := by
  have : IsProbabilityMeasure μ := hτ.isProbabilityMeasure_left
  have hae_hi := ae_frequently_prefixSupMax_of_prob_one hτ.measurable
    (S := fun n ↦ Set.Iic (Real.log (n : ℝ) - Real.log (Real.log (Real.log (n : ℝ))) + 0))
    (fun _ ↦ measurableSet_Iic) (by
      change μ {ω | ∃ᶠ n : ℕ in atTop, prefixSupMax τ n ω ≤
        Real.log (n : ℝ) - Real.log (Real.log (Real.log (n : ℝ))) + 0} = 1
      rw [kiefer_eq3_repaired_expMeasure hτ 0, ite_eq_left le_rfl])
  have hae_lo : ∀ᵐ ω ∂μ, ∀ᶠ n : ℕ in atTop,
      Real.log (n : ℝ) - Real.log (Real.log (Real.log (n : ℝ))) + (-1) < prefixSupMax τ n ω := by
    rw [ae_iff]
    have hcomp :
        {ω : Ω | ¬ ∀ᶠ n : ℕ in atTop,
          Real.log (n : ℝ) - Real.log (Real.log (Real.log (n : ℝ))) + (-1) <
            prefixSupMax τ n ω} =
        {ω : Ω | ∃ᶠ n : ℕ in atTop, prefixSupMax τ n ω ≤
          Real.log (n : ℝ) - Real.log (Real.log (Real.log (n : ℝ))) + (-1)} := by
      ext ω; simp only [Set.mem_ofPred_eq, not_eventually, not_lt]
    rw [hcomp, kiefer_eq3_repaired_expMeasure hτ (-1), ite_eq_right (by norm_num)]
  have hlim : Tendsto (fun k : ℕ ↦ ((-1 - 1 / ((k : ℝ) + 1) : ℝ) : EReal)) atTop (𝓝 (-1)) :=
    continuous_coe_real_ereal.continuousAt.tendsto.comp
      (by simpa only [sub_zero] using (tendsto_const_nhds.sub
        (tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)) :
        Tendsto (fun k : ℕ ↦ (-1 : ℝ) - 1 / ((k : ℝ) + 1)) atTop (𝓝 (-1 - 0))))
  filter_upwards [hae_hi, hae_lo] with ω hhi hlo
  refine le_antisymm ?_ (le_of_tendsto hlim (Eventually.of_forall fun k ↦ ?_))
  · refine Filter.liminf_le_of_frequently_le
      ((hhi.and_eventually (tendsto_log3_nat_atTop.eventually_gt_atTop 0)).mono ?_)
    rintro n ⟨hle, hpos⟩
    change _ ≤ ((-1 : ℝ) : EReal); rw [EReal.coe_le_coe_iff, div_le_iff₀ hpos]
    linarith [Set.mem_Iic.mp hle]
  · refine Filter.le_liminf_of_le (h := ?_)
    filter_upwards [hlo, tendsto_log3_nat_atTop.eventually_ge_atTop ((k : ℝ) + 1)] with n hgt hge
    have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hpos : 0 < Real.log (Real.log (Real.log (n : ℝ))) := hk_pos.trans_le hge
    rw [EReal.coe_le_coe_iff, le_div_iff₀ hpos]
    have hmul := mul_le_mul_of_nonneg_left hge (one_div_pos.mpr hk_pos).le
    rw [one_div_mul_cancel hk_pos.ne'] at hmul; linarith

end KieferExponentialLaws

end Papers.arxiv_2503_20487
