module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Savar D. Sinha, Yu Tong, "Improved
   Hamiltonian learning and sparsity testing through Bell sampling", arXiv:2509.07937,
   https://arxiv.org/abs/2509.07937. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Probability.BinaryKL
public import CslibFrontier.Probability.PMF.Coin
public import CslibFrontier.Probability.Product
public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.Topology.UnitInterval
import CslibFrontier.Probability.Divergence
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.ToReal
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Probability.Moments.Basic
import Mathlib.Probability.ProbabilityMassFunction.Integrals
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Bernoulli KL Divergence Lower Bound and Chernoff-Hoeffding Bounds

This module formalizes Appendix A (`Lemma` / `lem:kl`, `main.tex:690-727`) of S. D. Sinha and
Y. Tong, *Improved Hamiltonian learning and sparsity testing through Bell sampling*
(`arXiv:2509.07937`), together with the Bernoulli Chernoff-Hoeffding KL tail bounds used in
Section 3 (`thm:tol_empt`) and Section 5 (`thm:intol_sparse`).

## Main results

* `Papers.arxiv_2509_07937.lem_kl_real`: for `x ∈ [0, 1]` and `y ∈ (0, 1)`,
  `binaryKL x y ≥ (x - y)² / (2 y)` when `x ≤ y` and `≥ (x - y)² / (2 x)` when `x ≥ y`.
* `Papers.arxiv_2509_07937.lem_kl`: full `ℝ≥0∞`-valued Lemma A.1 (`lem:kl`) on
  `InformationTheory.klDiv` of Bernoulli measures, covering all edge cases `x, y ∈ [0, 1]`.
* `Papers.arxiv_2509_07937.pi_indicator_ge_le_exp_binaryKL`,
  `Papers.arxiv_2509_07937.pi_indicator_le_le_exp_binaryKL`: exact Chernoff-Hoeffding KL upper
  and lower tail bounds for i.i.d. Bernoulli indicators.
* `Papers.arxiv_2509_07937.bernoulli_threshold_test_upper_err`,
  `Papers.arxiv_2509_07937.bernoulli_threshold_test_lower_err`: error bound
  `≤ exp(-N (p₂ - p₁)² / (8 p₂))` for distinguishing `p ≤ p₁` from `p ≥ p₂` via the midpoint
  threshold `(p₁ + p₂) / 2`.
-/

public section

namespace Papers.arxiv_2509_07937

open Cslib.Probability InformationTheory MeasureTheory ProbabilityTheory Set Real

/-! ### Appendix A: Kullback-Leibler Divergence Lower Bound (`lem:kl`) -/

/-- Symmetry of `binaryKL`: `D(1 - x ‖ 1 - y) = D(x ‖ y)`. -/
theorem binaryKL_one_sub (x y : ℝ) : binaryKL (1 - x) (1 - y) = binaryKL x y := by
  rw [binaryKL_def, binaryKL_def]
  have h1 : 1 - (1 - y) = y := by ring
  have h2 : 1 - (1 - x) = x := by ring
  rw [h1, h2, add_comm]

/-- Derivative of `t ↦ binaryKL x t` on `(0, 1)`. -/
private theorem hasDerivAt_binaryKL_snd {x t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    HasDerivAt (fun u ↦ binaryKL x u) ((t - x) / (t * (1 - t))) t := by
  have hlog_div (a b : ℝ) (hb : b ≠ 0) : a * Real.log (a / b) = a * (Real.log a - Real.log b) := by
    rcases eq_or_ne a 0 with rfl | ha
    · simp
    · rw [Real.log_div ha hb]
  have heq : (fun u ↦ binaryKL x u) =ᶠ[nhds t]
      fun u ↦ x * (Real.log x - Real.log u) +
        (1 - x) * (Real.log (1 - x) - Real.log (1 - u)) := by
    filter_upwards [Ioo_mem_nhds ht0 ht1] with u hu
    rw [binaryKL_eq_mul_log hu.1 hu.2, hlog_div x u hu.1.ne',
      hlog_div (1 - x) (1 - u) (sub_pos.mpr hu.2).ne']
  have h1t : 1 - t ≠ 0 := (sub_pos.mpr ht1).ne'
  have hd1 := ((Real.hasDerivAt_log ht0.ne').const_sub (Real.log x)).const_mul x
  have hd2 :=
    ((((hasDerivAt_id t).const_sub 1).log h1t).const_sub (Real.log (1 - x))).const_mul (1 - x)
  refine HasDerivAt.congr_of_eventuallyEq ?_ heq
  convert hd1.add hd2 using 1
  · rfl
  · simp only [id_eq]
    field_simp [ht0.ne', h1t]
    ring

/-- The `x ≤ y` case of Lemma `lem:kl` (directly from `CslibFrontier.Probability.BinaryKL`). -/
theorem lem_kl_le_real {x y : ℝ} (hx0 : 0 ≤ x) (hxy : x ≤ y) (hy0 : 0 < y) (hy1 : y < 1) :
    (x - y) ^ 2 / (2 * y) ≤ binaryKL x y := by
  have hsq : (x - y) ^ 2 = (y - x) ^ 2 := by ring
  rw [hsq]
  exact sub_sq_div_two_mul_le_binaryKL hx0 hxy hy0 hy1

/-- The `x ≥ y` case of Lemma `lem:kl`: for `0 < y ≤ x ≤ 1`,
`(x - y)² / (2 x) ≤ binaryKL x y`. -/
theorem lem_kl_ge_real {x y : ℝ} (hy0 : 0 < y) (hyx : y ≤ x) (hx1 : x ≤ 1) :
    (x - y) ^ 2 / (2 * x) ≤ binaryKL x y := by
  rcases eq_or_lt_of_le hyx with rfl | hyltx
  · simp [binaryKL_self]
  have hx0 : 0 < x := hy0.trans hyltx
  have hy1 : y < 1 := lt_of_lt_of_le hyltx hx1
  rcases eq_or_lt_of_le hx1 with rfl | hxlt
  · rw [binaryKL_eq_mul_log hy0 hy1]
    simp only [one_mul, sub_self, zero_mul, add_zero, one_div, Real.log_inv]
    have hlog : Real.log y ≤ y - 1 := Real.log_le_sub_one_of_pos hy0
    have h1y : 0 ≤ 1 - y := sub_nonneg.mpr hy1.le
    have hsq : (1 - y) ^ 2 ≤ 1 - y := by nlinarith
    linarith
  · let g : ℝ → ℝ := fun t ↦ binaryKL x t - (x - t) ^ 2 / (2 * x)
    have hderiv : ∀ t ∈ Ioo y x,
        HasDerivAt g ((x - t) * (t * (1 - t) - x) / (x * t * (1 - t))) t := by
      intro t ht
      have ht0 : 0 < t := hy0.trans ht.1
      have ht1 : t < 1 := ht.2.trans hxlt
      have hd1 := hasDerivAt_binaryKL_snd (x := x) ht0 ht1
      have hd2 : HasDerivAt (fun u ↦ (x - u) ^ 2 / (2 * x)) (-(x - t) / x) t := by
        have hsub : HasDerivAt (fun u ↦ x - u) (-1) t := by
          simpa using (hasDerivAt_id t).const_sub x
        have hpow := hsub.pow 2
        convert hpow.div_const (2 * x) using 1
        field_simp [hx0.ne']
        ring
      refine (hd1.sub hd2).congr_deriv ?_
      have h1t : 0 < 1 - t := sub_pos.mpr ht1
      field_simp [hx0.ne', ht0.ne', h1t.ne']
      ring
    have hanti : AntitoneOn g (Icc y x) := by
      refine antitoneOn_of_hasDerivWithinAt_nonpos
        (f' := fun t ↦ (x - t) * (t * (1 - t) - x) / (x * t * (1 - t))) (convex_Icc y x) ?_ ?_ ?_
      · intro t ht
        have ht0 : 0 < t := hy0.trans_le ht.1
        have ht1 : t < 1 := ht.2.trans_lt hxlt
        have hc1 : ContinuousAt (fun u ↦ binaryKL x u) t :=
          (hasDerivAt_binaryKL_snd ht0 ht1).continuousAt
        have hc2 : ContinuousAt (fun u ↦ (x - u) ^ 2 / (2 * x)) t := by
          fun_prop
        exact (hc1.sub hc2).continuousWithinAt
      · intro t ht
        rw [interior_Icc] at ht
        exact (hderiv t ht).hasDerivWithinAt
      · intro t ht
        rw [interior_Icc] at ht
        have ht0 : 0 < t := hy0.trans ht.1
        have ht1 : t < 1 := ht.2.trans hxlt
        have hnum : (x - t) * (t * (1 - t) - x) ≤ 0 := by
          refine mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr ht.2.le) ?_
          nlinarith [ht.1, ht.2, ht0]
        have hden : 0 < x * t * (1 - t) := by
          have : 0 < 1 - t := sub_pos.mpr ht1
          positivity
        exact div_nonpos_of_nonpos_of_nonneg hnum hden.le
    have hle : g x ≤ g y := hanti ⟨le_rfl, hyx⟩ ⟨hyx, le_rfl⟩ hyx
    simp only [g, binaryKL_self, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, zero_div] at hle
    linarith

/-- **Lemma A.1 (real form)** (`lem:kl`, `main.tex:690-696`): for `x ∈ [0, 1]` and `y ∈ (0, 1)`,
`D(x ‖ y) ≥ (x - y)² / (2 y)` if `x ≤ y` and `D(x ‖ y) ≥ (x - y)² / (2 x)` if `x ≥ y`. -/
theorem lem_kl_real {x y : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (hy0 : 0 < y) (hy1 : y < 1) :
    (if x ≤ y then (x - y) ^ 2 / (2 * y) else (x - y) ^ 2 / (2 * x)) ≤ binaryKL x y := by
  split_ifs with hxy
  · exact lem_kl_le_real hx.1 hxy hy0 hy1
  · exact lem_kl_ge_real hy0 (le_of_not_ge hxy) hx.2

/-- **Lemma A.1 (extended-real `klDiv` form)** (`lem:kl`, `main.tex:690-696`): for any two
Bernoulli distributions with parameters `x, y ∈ [0, 1]` (including all boundary cases
`x, y ∈ {0, 1}`), the Kullback-Leibler divergence satisfies
`D(x ‖ y) ≥ (x - y)² / (2 y)` for `x ≤ y` and `D(x ‖ y) ≥ (x - y)² / (2 x)` for `x ≥ y`. -/
theorem lem_kl (x y : unitInterval) :
    ENNReal.ofReal
      (if (x : ℝ) ≤ (y : ℝ) then ((x : ℝ) - y) ^ 2 / (2 * y)
       else ((x : ℝ) - y) ^ 2 / (2 * x)) ≤
      klDiv (Cslib.Probability.PMF.coin x).toMeasure
        (Cslib.Probability.PMF.coin y).toMeasure := by
  by_cases hsupp : (Cslib.Probability.PMF.coin x).support ⊆
      (Cslib.Probability.PMF.coin y).support
  · rw [Cslib.Probability.PMF.klDiv_toMeasure_eq_ofReal hsupp]
    apply ENNReal.ofReal_le_ofReal
    by_cases hy0 : (y : ℝ) = 0
    · have hnt : true ∉ (Cslib.Probability.PMF.coin y).support := by
        simp [_root_.PMF.mem_support_iff, Cslib.Probability.PMF.coin_apply, hy0]
      have hx0 : (x : ℝ) = 0 := by
        by_contra hxne
        have hxt : true ∈ (Cslib.Probability.PMF.coin x).support := by
          have hxpos : 0 < (x : ℝ) := lt_of_le_of_ne x.2.1 (Ne.symm hxne)
          simp [_root_.PMF.mem_support_iff, Cslib.Probability.PMF.coin_apply, hxpos]
        exact hnt (hsupp hxt)
      have hxy : x = y := Subtype.ext (hx0.trans hy0.symm)
      subst hxy
      simp [hx0, Cslib.Probability.PMF.coin_apply_toReal]
    · by_cases hy1 : (y : ℝ) = 1
      · have hnf : false ∉ (Cslib.Probability.PMF.coin y).support := by
          simp [_root_.PMF.mem_support_iff, Cslib.Probability.PMF.coin_apply, hy1]
        have hx1 : (x : ℝ) = 1 := by
          by_contra hxne
          have hxf : false ∈ (Cslib.Probability.PMF.coin x).support := by
            have hxlt : (x : ℝ) < 1 := lt_of_le_of_ne x.2.2 hxne
            rw [_root_.PMF.mem_support_iff, Cslib.Probability.PMF.coin_apply]
            simp only [Bool.false_eq_true, ↓reduceIte, ne_eq, ENNReal.ofReal_eq_zero, not_le]
            linarith
          exact hnf (hsupp hxf)
        have hxy : x = y := Subtype.ext (hx1.trans hy1.symm)
        subst hxy
        simp [hx1, Cslib.Probability.PMF.coin_apply_toReal]
      · have hypos : 0 < (y : ℝ) := lt_of_le_of_ne y.2.1 (Ne.symm hy0)
        have hylt : (y : ℝ) < 1 := lt_of_le_of_ne y.2.2 hy1
        have hsum :
            ∑ a : Bool,
              (Cslib.Probability.PMF.coin x a).toReal *
                Real.log ((Cslib.Probability.PMF.coin x a).toReal /
                  (Cslib.Probability.PMF.coin y a).toReal) =
              binaryKL (x : ℝ) (y : ℝ) := by
          rw [Fintype.sum_bool, binaryKL_eq_mul_log hypos hylt]
          simp [Cslib.Probability.PMF.coin_apply_toReal]
        rw [hsum]
        exact lem_kl_real x.2 hypos hylt
  · have htop :
        klDiv (Cslib.Probability.PMF.coin x).toMeasure
          (Cslib.Probability.PMF.coin y).toMeasure = ⊤ := by
      by_contra hne
      exact hsupp (Cslib.Probability.PMF.klDiv_toMeasure_ne_top_iff.mp hne)
    rw [htop]
    exact le_top

/-! ### Chernoff-Hoeffding KL Tail Bounds for I.I.D. Bernoulli Indicators -/

/-- Exact MGF formula for a sum of `N` i.i.d. `{0, 1}`-valued indicators. -/
private theorem mgf_pi_indicator_eq {α : Type*} [Fintype α]
    [MeasurableSpace α] [MeasurableSingletonClass α]
    (N : ℕ) (μ : PMF α) (f : α → Bool) (t : ℝ) :
    mgf (fun ω : Fin N → α ↦ ∑ i : Fin N, if f (ω i) then (1 : ℝ) else 0)
      (Cslib.Probability.PMF.pi (fun _ : Fin N ↦ μ)).toMeasure t =
      (1 + (∑ a : α, (μ a).toReal * (if f a then (1 : ℝ) else 0)) * (Real.exp t - 1)) ^ N := by
  let ν := (Cslib.Probability.PMF.pi (fun _ : Fin N ↦ μ)).toMeasure
  let X (i : Fin N) (ω : Fin N → α) : ℝ := if f (ω i) then 1 else 0
  have hindep : iIndepFun X ν :=
    (Cslib.Probability.PMF.iIndepFun_pi (fun _ : Fin N ↦ μ)).comp
      (fun _ a ↦ if f a then (1 : ℝ) else 0) (fun _ ↦ measurable_of_countable _)
  have hsum : (fun ω : Fin N → α ↦ ∑ i : Fin N, if f (ω i) then (1 : ℝ) else 0) = ∑ i, X i := by
    funext ω; simp [X]
  have hcoord (i : Fin N) :
      mgf (X i) ν t =
        1 + (∑ a : α, (μ a).toReal * (if f a then (1 : ℝ) else 0)) * (Real.exp t - 1) := by
    have hmap := integral_map (μ := ν) (measurable_pi_apply i).aemeasurable
      (f := fun a : α ↦ Real.exp (t * if f a then (1 : ℝ) else 0))
      (measurable_of_countable _).aestronglyMeasurable
    change ∫ ω, (fun a : α ↦ Real.exp (t * if f a then (1 : ℝ) else 0)) (ω i) ∂ν = _
    rw [← hmap]
    simp only [ν, _root_.PMF.toMeasure_map _ _ (measurable_pi_apply i),
      Cslib.Probability.PMF.pi_map_eval, _root_.PMF.integral_eq_sum, smul_eq_mul]
    have hpt (a : α) :
        (μ a).toReal * Real.exp (t * if f a then (1 : ℝ) else 0) =
          (μ a).toReal + (μ a).toReal * (if f a then (1 : ℝ) else 0) * (Real.exp t - 1) := by
      cases hfa : f a
      · simp
      · simp; ring
    simp_rw [hpt, Finset.sum_add_distrib, Cslib.Probability.PMF.sum_toReal, Finset.sum_mul]
  rw [hsum, hindep.mgf_sum (fun _ ↦ measurable_of_countable _)]
  simp [hcoord]

/-- When an indicator has mean `≤ 0`, any positive threshold event has outer measure `0`. -/
private theorem pi_indicator_ge_eq_zero_of_mean_le_zero {α : Type*} [Fintype α]
    {N : ℕ} (hN : 0 < N) (μ : PMF α) (f : α → Bool) {q : ℝ} (hq : 0 < q)
    (hmean : ∑ a : α, (μ a).toReal * (if f a then (1 : ℝ) else 0) ≤ 0) :
    (Cslib.Probability.PMF.pi (fun _ : Fin N ↦ μ)).toOuterMeasure
      {ω : Fin N → α | (N : ℝ) * q ≤ ∑ i : Fin N, if f (ω i) then (1 : ℝ) else 0} = 0 := by
  have hzero : ∀ a ∈ μ.support, f a = false := by
    intro a ha
    by_contra hne
    have hft : f a = true := by cases h : f a <;> simp_all
    have hpos : 0 < (μ a).toReal :=
      ENNReal.toReal_pos ((_root_.PMF.mem_support_iff μ a).mp ha) (μ.apply_ne_top a)
    have hle : (μ a).toReal ≤ ∑ b : α, (μ b).toReal * (if f b then (1 : ℝ) else 0) := by
      simpa [hft] using Finset.single_le_sum
        (f := fun b ↦ (μ b).toReal * (if f b then (1 : ℝ) else 0))
        (fun b _ ↦ mul_nonneg ENNReal.toReal_nonneg (by split_ifs <;> norm_num))
        (Finset.mem_univ a)
    linarith
  rw [_root_.PMF.toOuterMeasure_apply_fintype]
  refine Finset.sum_eq_zero fun ω _ ↦ ?_
  by_cases hmem : ω ∈ {ω : Fin N → α |
      (N : ℝ) * q ≤ ∑ i : Fin N, if f (ω i) then (1 : ℝ) else 0}
  · rw [Set.indicator_of_mem hmem]
    have hNq : 0 < (N : ℝ) * q := mul_pos (Nat.cast_pos.mpr hN) hq
    have hex : ∃ i : Fin N, f (ω i) = true := by
      by_contra hall
      push Not at hall
      have hsum0 : ∑ i : Fin N, (if f (ω i) then (1 : ℝ) else 0) = 0 :=
        Finset.sum_eq_zero fun i _ ↦ by
          have hfi : f (ω i) = false := Bool.eq_false_iff.mpr (hall i)
          simp [hfi]
      linarith [Set.mem_ofPred_eq.mp hmem]
    obtain ⟨i, hi⟩ := hex
    have hns : ω i ∉ μ.support := fun hs ↦ by
      have := hzero (ω i) hs; simp [hi] at this
    rw [Cslib.Probability.PMF.pi_apply]
    exact Finset.prod_eq_zero (Finset.mem_univ i)
      ((_root_.PMF.apply_eq_zero_iff μ (ω i)).mpr hns)
  · exact Set.indicator_of_notMem hmem _

/-- **Chernoff-Hoeffding KL upper tail bound** (`main.tex:374`): for `N` i.i.d. draws from `μ`
and a Boolean indicator `f` with `Pr[f] ≤ p₁ < q < 1`,
`Pr[(1/N) ∑ f(ω_i) ≥ q] ≤ exp(-N · binaryKL q p₁)`. -/
theorem pi_indicator_ge_le_exp_binaryKL {α : Type*} [Fintype α]
    (N : ℕ) (μ : PMF α) (f : α → Bool) {p₁ q : ℝ}
    (hp₁0 : 0 ≤ p₁) (hp₁q : p₁ < q) (hq1 : q < 1)
    (hmean : ∑ a : α, (μ a).toReal * (if f a then (1 : ℝ) else 0) ≤ p₁) :
    ((Cslib.Probability.PMF.pi (fun _ : Fin N ↦ μ)).toOuterMeasure
      {ω : Fin N → α | (N : ℝ) * q ≤ ∑ i : Fin N, if f (ω i) then (1 : ℝ) else 0}).toReal ≤
      Real.exp (-(N : ℝ) * binaryKL q p₁) := by
  let _ : MeasurableSpace α := ⊤
  have _ : MeasurableSingletonClass α := ⟨fun _ ↦ trivial⟩
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp only [Nat.cast_zero, zero_mul, neg_zero, Real.exp_zero]
    exact Cslib.Probability.PMF.toOuterMeasure_toReal_le_one _ _
  rcases eq_or_lt_of_le hp₁0 with rfl | hp₁pos
  · rw [pi_indicator_ge_eq_zero_of_mean_le_zero hN μ f hp₁q hmean, ENNReal.toReal_zero]
    exact (Real.exp_pos _).le
  · have hp₁1 : p₁ < 1 := hp₁q.trans hq1
    have hq0 : 0 < q := hp₁pos.trans hp₁q
    have h1p : 0 < 1 - p₁ := sub_pos.mpr hp₁1
    have h1q : 0 < 1 - q := sub_pos.mpr hq1
    have hratio_gt : 1 < q * (1 - p₁) / (p₁ * (1 - q)) := by
      rw [one_lt_div (mul_pos hp₁pos h1q)]
      nlinarith
    set t : ℝ := Real.log (q * (1 - p₁) / (p₁ * (1 - q))) with ht_def
    have ht0 : 0 ≤ t := Real.log_nonneg hratio_gt.le
    have hexpt : Real.exp t = q * (1 - p₁) / (p₁ * (1 - q)) :=
      Real.exp_log (zero_lt_one.trans hratio_gt)
    have hmarkov :=
      measure_ge_le_exp_mul_mgf (μ := (Cslib.Probability.PMF.pi (fun _ : Fin N ↦ μ)).toMeasure)
        (X := fun ω : Fin N → α ↦ ∑ i : Fin N, if f (ω i) then (1 : ℝ) else 0)
        ((N : ℝ) * q) ht0 Integrable.of_finite
    rw [measureReal_def, _root_.PMF.toMeasure_apply_eq_toOuterMeasure_apply _
      ((Set.to_countable _).measurableSet), mgf_pi_indicator_eq] at hmarkov
    have hbase_le :
        1 + (∑ a : α, (μ a).toReal * (if f a then (1 : ℝ) else 0)) * (Real.exp t - 1) ≤
          (1 - p₁) / (1 - q) := by
      have hexp_sub : 0 ≤ Real.exp t - 1 := sub_nonneg.mpr (Real.one_le_exp ht0)
      have h1 : 1 + (∑ a : α, (μ a).toReal * (if f a then (1 : ℝ) else 0)) * (Real.exp t - 1) ≤
          1 + p₁ * (Real.exp t - 1) := by gcongr
      have h2 : 1 + p₁ * (Real.exp t - 1) = (1 - p₁) / (1 - q) := by
        rw [hexpt]
        field_simp [hp₁pos.ne', h1q.ne']
        ring
      linarith
    have hbase_nn :
        0 ≤ 1 + (∑ a : α, (μ a).toReal * (if f a then (1 : ℝ) else 0)) * (Real.exp t - 1) := by
      have hsum_nn : 0 ≤ ∑ a : α, (μ a).toReal * (if f a then (1 : ℝ) else 0) :=
        Finset.sum_nonneg fun a _ ↦
          mul_nonneg ENNReal.toReal_nonneg (by split_ifs <;> norm_num)
      have hexp_sub : 0 ≤ Real.exp t - 1 := sub_nonneg.mpr (Real.one_le_exp ht0)
      linarith [mul_nonneg hsum_nn hexp_sub]
    calc ((Cslib.Probability.PMF.pi (fun _ : Fin N ↦ μ)).toOuterMeasure
            {ω : Fin N → α | (N : ℝ) * q ≤ ∑ i : Fin N, if f (ω i) then (1 : ℝ) else 0}).toReal
        ≤ Real.exp (-t * ((N : ℝ) * q)) * ((1 - p₁) / (1 - q)) ^ N :=
          hmarkov.trans (mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ hbase_nn hbase_le N) (Real.exp_pos _).le)
      _ = Real.exp (-(N : ℝ) * binaryKL q p₁) := by
          have hpow : ((1 - p₁) / (1 - q)) ^ N =
              Real.exp ((N : ℝ) * Real.log ((1 - p₁) / (1 - q))) := by
            rw [← Real.exp_log (pow_pos (div_pos h1p h1q) N), Real.log_pow]
          rw [hpow, ← Real.exp_add]
          congr 1
          rw [binaryKL_eq_mul_log hp₁pos hp₁1, ht_def,
            Real.log_div (mul_pos hq0 h1p).ne' (mul_pos hp₁pos h1q).ne',
            Real.log_mul hq0.ne' h1p.ne', Real.log_mul hp₁pos.ne' h1q.ne',
            Real.log_div hq0.ne' hp₁pos.ne', Real.log_div h1q.ne' h1p.ne',
            Real.log_div h1p.ne' h1q.ne']
          ring

/-- **Chernoff-Hoeffding KL lower tail bound** (`main.tex:374`): for `N` i.i.d. draws from `μ`
and a Boolean indicator `f` with `0 < q < p₂ ≤ 1` and `p₂ ≤ Pr[f]`,
`Pr[(1/N) ∑ f(ω_i) ≤ q] ≤ exp(-N · binaryKL q p₂)`. -/
theorem pi_indicator_le_le_exp_binaryKL {α : Type*} [Fintype α]
    (N : ℕ) (μ : PMF α) (f : α → Bool) {q p₂ : ℝ}
    (hq0 : 0 < q) (hqp₂ : q < p₂) (hp₂1 : p₂ ≤ 1)
    (hmean : p₂ ≤ ∑ a : α, (μ a).toReal * (if f a then (1 : ℝ) else 0)) :
    ((Cslib.Probability.PMF.pi (fun _ : Fin N ↦ μ)).toOuterMeasure
      {ω : Fin N → α | ∑ i : Fin N, (if f (ω i) then (1 : ℝ) else 0) ≤ (N : ℝ) * q}).toReal ≤
      Real.exp (-(N : ℝ) * binaryKL q p₂) := by
  have hmean' :
      ∑ a : α, (μ a).toReal * (if !f a then (1 : ℝ) else 0) ≤ 1 - p₂ := by
    have hsplit : ∀ a : α,
        (μ a).toReal * (if !f a then (1 : ℝ) else 0) =
          (μ a).toReal - (μ a).toReal * (if f a then (1 : ℝ) else 0) := by
      intro a; cases f a <;> simp
    simp_rw [hsplit, Finset.sum_sub_distrib, Cslib.Probability.PMF.sum_toReal]
    linarith
  have hset :
      {ω : Fin N → α | ∑ i : Fin N, (if f (ω i) then (1 : ℝ) else 0) ≤ (N : ℝ) * q} =
        {ω : Fin N → α | (N : ℝ) * (1 - q) ≤
          ∑ i : Fin N, (if !f (ω i) then (1 : ℝ) else 0)} := by
    ext ω
    simp only [Set.mem_ofPred_eq]
    have hsum :
        ∑ i : Fin N, (if !f (ω i) then (1 : ℝ) else 0) =
          (N : ℝ) - ∑ i : Fin N, (if f (ω i) then (1 : ℝ) else 0) := by
      have hpt : ∀ i : Fin N,
          (if !f (ω i) then (1 : ℝ) else 0) = 1 - (if f (ω i) then (1 : ℝ) else 0) := by
        intro i; cases f (ω i) <;> simp
      simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_one]
    rw [hsum]
    constructor <;> intro h <;> linarith
  rw [hset, ← binaryKL_one_sub q p₂]
  exact pi_indicator_ge_le_exp_binaryKL N μ (fun a ↦ !f a)
    (sub_nonneg.mpr hp₂1) (by linarith) (by linarith) hmean'

/-- Distinguishing a Bernoulli distribution with `p ≤ p₁` from one with `p ≥ p₂`
(`0 ≤ p₁ < p₂ < 1`) via the midpoint threshold `p₁₂ = (p₁ + p₂) / 2` has upper-tail error
probability at most `exp(-N (p₂ - p₁)² / (8 p₂))` (`main.tex:374-378`). -/
theorem bernoulli_threshold_test_upper_err {α : Type*} [Fintype α]
    (N : ℕ) (μ : PMF α) (f : α → Bool) {p₁ p₂ : ℝ}
    (hp₁0 : 0 ≤ p₁) (hp₁₂ : p₁ < p₂) (hp₂1 : p₂ < 1)
    (hmean : ∑ a : α, (μ a).toReal * (if f a then (1 : ℝ) else 0) ≤ p₁) :
    ((Cslib.Probability.PMF.pi (fun _ : Fin N ↦ μ)).toOuterMeasure
      {ω : Fin N → α | (N : ℝ) * ((p₁ + p₂) / 2) ≤
        ∑ i : Fin N, if f (ω i) then (1 : ℝ) else 0}).toReal ≤
      Real.exp (-(N : ℝ) * ((p₂ - p₁) ^ 2 / (8 * p₂))) := by
  set q := (p₁ + p₂) / 2 with hq_def
  have hp₁q : p₁ < q := by linarith
  have hqp₂ : q < p₂ := by linarith
  have hq1 : q < 1 := hqp₂.trans hp₂1
  have hq0 : 0 < q := lt_of_le_of_lt hp₁0 hp₁q
  have hp₂0 : 0 < p₂ := hq0.trans hqp₂
  rcases eq_or_lt_of_le hp₁0 with rfl | hp₁pos
  · rcases Nat.eq_zero_or_pos N with rfl | hN
    · simp only [Nat.cast_zero, zero_mul, neg_zero, Real.exp_zero]
      exact Cslib.Probability.PMF.toOuterMeasure_toReal_le_one _ _
    · rw [pi_indicator_ge_eq_zero_of_mean_le_zero hN μ f hq0 hmean, ENNReal.toReal_zero]
      exact (Real.exp_pos _).le
  · refine (pi_indicator_ge_le_exp_binaryKL N μ f hp₁0 hp₁q hq1 hmean).trans ?_
    apply Real.exp_le_exp.mpr
    have hkl : (p₂ - p₁) ^ 2 / (8 * p₂) ≤ binaryKL q p₁ := by
      have h1 : (q - p₁) ^ 2 / (2 * q) ≤ binaryKL q p₁ :=
        lem_kl_ge_real hp₁pos hp₁q.le hq1.le
      have h2 : (p₂ - p₁) ^ 2 / (8 * p₂) ≤ (q - p₁) ^ 2 / (2 * q) := by
        have hnum : (q - p₁) ^ 2 = (p₂ - p₁) ^ 2 / 4 := by rw [hq_def]; ring
        rw [hnum, div_div]
        have hden : 0 < 4 * (2 * q) := by positivity
        have hden2 : 4 * (2 * q) ≤ 8 * p₂ := by linarith
        exact div_le_div_of_nonneg_left (sq_nonneg _) hden hden2
      exact h2.trans h1
    nlinarith [Nat.cast_nonneg (α := ℝ) N]

/-- Lower-tail counterpart of `bernoulli_threshold_test_upper_err`: when `Pr[f] ≥ p₂`,
the probability of observing fewer than `N (p₁ + p₂) / 2` successes is at most
`exp(-N (p₂ - p₁)² / (8 p₂))`. -/
theorem bernoulli_threshold_test_lower_err {α : Type*} [Fintype α]
    (N : ℕ) (μ : PMF α) (f : α → Bool) {p₁ p₂ : ℝ}
    (hp₁0 : 0 ≤ p₁) (hp₁₂ : p₁ < p₂) (hp₂1 : p₂ < 1)
    (hmean : p₂ ≤ ∑ a : α, (μ a).toReal * (if f a then (1 : ℝ) else 0)) :
    ((Cslib.Probability.PMF.pi (fun _ : Fin N ↦ μ)).toOuterMeasure
      {ω : Fin N → α | ∑ i : Fin N, (if f (ω i) then (1 : ℝ) else 0) <
        (N : ℝ) * ((p₁ + p₂) / 2)}).toReal ≤
      Real.exp (-(N : ℝ) * ((p₂ - p₁) ^ 2 / (8 * p₂))) := by
  set q := (p₁ + p₂) / 2 with hq_def
  have hq0 : 0 < q := by linarith
  have hqp₂ : q < p₂ := by linarith
  have hp₂0 : 0 < p₂ := hq0.trans hqp₂
  have hsub :
      ((Cslib.Probability.PMF.pi (fun _ : Fin N ↦ μ)).toOuterMeasure
        {ω : Fin N → α | ∑ i : Fin N, (if f (ω i) then (1 : ℝ) else 0) < (N : ℝ) * q}).toReal ≤
        ((Cslib.Probability.PMF.pi (fun _ : Fin N ↦ μ)).toOuterMeasure
          {ω : Fin N → α |
            ∑ i : Fin N, (if f (ω i) then (1 : ℝ) else 0) ≤ (N : ℝ) * q}).toReal := by
    exact ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
      (OuterMeasure.mono _ fun ω hω ↦
        Set.mem_ofPred_eq.mpr (le_of_lt (Set.mem_ofPred_eq.mp hω)))
  refine hsub.trans ?_
  refine (pi_indicator_le_le_exp_binaryKL N μ f hq0 hqp₂ hp₂1.le hmean).trans ?_
  apply Real.exp_le_exp.mpr
  have hkl : (p₂ - p₁) ^ 2 / (8 * p₂) ≤ binaryKL q p₂ := by
    have h1 := lem_kl_le_real hq0.le hqp₂.le hp₂0 hp₂1
    have hnum : (q - p₂) ^ 2 / (2 * p₂) = (p₂ - p₁) ^ 2 / (8 * p₂) := by
      rw [hq_def]; ring
    linarith
  nlinarith [Nat.cast_nonneg (α := ℝ) N]

end Papers.arxiv_2509_07937
