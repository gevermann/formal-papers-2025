module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Ahlberg, Maria Deijfen, Tiffany Y.
   Y. Lo, "Gaussian and non-Gaussian fluctuations in mean field stable matchings",
   arXiv:2510.22701v2, https://arxiv.org/abs/2510.22701. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_22701.Defs
public import Papers.arxiv_2510_22701.QuantileCoupling

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Papers.arxiv_2510_22701.ExpConcentration
import Papers.arxiv_2510_22701.ExpTailBounds
import Papers.arxiv_2510_22701.IncompleteBeta
import Papers.arxiv_2510_22701.StableMatching

/-!
# Concentration Event $\mathcal{A}_n$ and Max-Edge Moment Bounds

Concentration event $\mathcal{A}_n$ (`\label{AA}`–`\label{yyd}`) and tail max-edge moment bound,
proved under standard Lean axioms (`arXiv:2510.22701v2`).

## Main declarations

* `kappaCoupling`, `tendsto_kappaCoupling_atTop`, `couplingConcEvent`,
  `measurableSet_couplingConcEvent`, `measureReal_compl_couplingConcEvent_le`,
  `weibullCoupledSortedCost_le_on_couplingConcEvent`,
  `coupling_bounds_on_couplingConcEvent_of_tendsto_cdfRatioErr`,
  `coupling_bounds_on_couplingConcEvent`, `coupling_rpow_bounds_on_couplingConcEvent`: event
  $\mathcal{A}_n$ and pointwise bulk bounds.
* `integral_densityCoupledSortedCost_rpow_le_explicit`, `integrable_densityCoupledSortedCost_rpow`,
  `integral_densityCoupledSortedCost_rpow_le`, `integrable_densityCoupledTotalCost`,
  `memLp_two_densityCoupledTotalCost`: max-edge moment bound and $L^q$/$L^2$ bounds.

## Source correspondence

Corresponds to `matching_rev_11092026.tex` (`arXiv:2510.22701v2`),
Section 6 (`\label{Sgen}`, lines 1097–1124: `\label{AA}`–`\label{yyd}`) and
Section 7 (`\label{Spf}`, lines 1554–1584: `\label{Tn}` and $p$-th power pointwise bound).
Lemma 6.1 expectation bounds live in
`Papers.arxiv_2510_22701.CouplingMomentBounds`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2510_22701
open scoped Papers.arxiv_2510_22701

/-! ### Section 1: Concentration Event $\mathcal{A}_n$ (`\label{AA}`–`\label{yyd}`) -/

/-- Coupling tail cutoff $\kappa_n = \lceil \log^7 n \rceil$ from Section 6. -/
noncomputable def kappaCoupling (n : ℕ) : ℕ := Nat.ceil ((Real.log (n : ℝ)) ^ 7)

theorem kappaCoupling_def (n : ℕ) : kappaCoupling n = Nat.ceil ((Real.log (n : ℝ)) ^ 7) := by rfl

private lemma tendsto_log_nat_atTop : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

/-- Divergence of $\kappa_n = \lceil \log^7 n \rceil \to \infty$ as $n \to \infty$. -/
theorem tendsto_kappaCoupling_atTop : Tendsto kappaCoupling atTop atTop := by
  have hlog := (tendsto_pow_atTop (by norm_num : 7 ≠ 0)).comp tendsto_log_nat_atTop
  rw [Filter.tendsto_atTop_atTop] at hlog ⊢
  exact fun b ↦ let ⟨N, hN⟩ := hlog (b : ℝ)
    ⟨N, fun n hn ↦ Nat.cast_le (α := ℝ).mp ((hN n hn).trans (Nat.le_ceil _))⟩

private lemma tendsto_kappaCoupling_rpow_neg {d : ℝ} (hd : 0 < d) (c : ℝ) :
    Tendsto (fun n : ℕ ↦ c * (kappaCoupling n : ℝ) ^ (-(1 / d))) atTop (𝓝 0) := by
  simpa using ((tendsto_rpow_neg_atTop (one_div_pos.mpr hd)).comp
    (tendsto_natCast_atTop_atTop.comp tendsto_kappaCoupling_atTop)).const_mul c

/-- High-probability concentration event $\mathcal{A}_n$: for all
$1 \le k \le n - \kappa_n$,
$\widetilde{Y}_k \le (\mathbb{E} Y_k + (n - k + 1)^{-3/2} \log n)^{1/d}$. -/
def couplingConcEvent (d : ℝ) (n : ℕ) : Set (Fin n × Fin n → ℝ) :=
  {u | ∀ k ∈ Finset.Icc 1 (bulkCutoff n (kappaCoupling n)),
    weibullCoupledSortedCost d k u ≤
      (expMean n k + ((n - k + 1 : ℕ) : ℝ) ^ (-(3 : ℝ) / 2) * Real.log (n : ℝ)) ^ (1 / d)}

theorem couplingConcEvent_def (d : ℝ) (n : ℕ) :
    couplingConcEvent d n =
      {u | ∀ k ∈ Finset.Icc 1 (bulkCutoff n (kappaCoupling n)),
        weibullCoupledSortedCost d k u ≤
          (expMean n k + ((n - k + 1 : ℕ) : ℝ) ^ (-(3 : ℝ) / 2) * Real.log (n : ℝ)) ^ (1 / d)} := by
  rfl

@[simp]
theorem mem_couplingConcEvent_iff {d : ℝ} {n : ℕ} {u : Fin n × Fin n → ℝ} :
    u ∈ couplingConcEvent d n ↔
      ∀ k ∈ Finset.Icc 1 (bulkCutoff n (kappaCoupling n)),
        weibullCoupledSortedCost d k u ≤
          (expMean n k + ((n - k + 1 : ℕ) : ℝ) ^ (-(3 : ℝ) / 2) * Real.log (n : ℝ)) ^ (1 / d) := by
  rfl

/-- Measurability of the concentration event $\mathcal{A}_n$. -/
theorem measurableSet_couplingConcEvent (d : ℝ) (n : ℕ) :
    MeasurableSet (couplingConcEvent d n) := by
  rw [couplingConcEvent_def, show {u : Fin n × Fin n → ℝ |
      ∀ k ∈ Finset.Icc 1 (bulkCutoff n (kappaCoupling n)),
        weibullCoupledSortedCost d k u ≤
          (expMean n k + ((n - k + 1 : ℕ) : ℝ) ^ (-(3 : ℝ) / 2) * Real.log (n : ℝ)) ^ (1 / d)} =
      ⋂ k ∈ Finset.Icc 1 (bulkCutoff n (kappaCoupling n)),
        {u | weibullCoupledSortedCost d k u ≤
          (expMean n k + ((n - k + 1 : ℕ) : ℝ) ^ (-(3 : ℝ) / 2) * Real.log (n : ℝ)) ^ (1 / d)} from
      by ext u; simp]
  exact Finset.measurableSet_biInter _ fun k _ ↦
    measurableSet_le (measurable_weibullCoupledSortedCost d k) measurable_const

private lemma log_sq_sub_le_conc_param {n m : ℕ} (hn3 : 3 ≤ n) (hm : (Real.log (n : ℝ)) ^ 7 ≤ m) :
    let M : ℝ := ((m + 1 : ℕ) : ℝ); let b : ℝ := (m : ℝ) + 1 / 2
    let a : ℝ := (b / M) ^ ((3 : ℝ) / 2) * Real.log (n : ℝ)
    0 ≤ a ∧ a ≤ M ^ ((1 : ℝ) / 6) ∧
      a * b ^ (-(3 / 2 : ℝ)) = M ^ (-(3 : ℝ) / 2) * Real.log (n : ℝ) ∧
      (Real.log (n : ℝ)) ^ 2 - 3 / 2 ≤ a ^ 2 := by
  intro M b a
  have hlog1 : 1 < Real.log (n : ℝ) := (Real.log_exp 1).symm.trans_lt
    (Real.log_lt_log (Real.exp_pos 1) (Real.exp_one_lt_three.trans_le (by exact_mod_cast hn3)))
  have hM_eq : M = (m : ℝ) + 1 := by simp [M]
  have hM_pos : 0 < M := Nat.cast_pos.mpr (by omega)
  have hb_pos : 0 < b := by positivity
  have hlog7_M : (Real.log (n : ℝ)) ^ 7 ≤ M := hm.trans (by rw [hM_eq]; linarith)
  have ha_M6 : a ≤ M ^ ((1 : ℝ) / 6) := by
    have ha_le : a ≤ Real.log (n : ℝ) := mul_le_of_le_one_left (by linarith)
      (Real.rpow_le_one (by positivity)
        ((div_le_one hM_pos).mpr (by rw [hM_eq]; dsimp [b]; linarith)) (by norm_num))
    have h6 : (Real.log (n : ℝ)) ^ 6 ≤ M := le_trans
      (by rw [pow_succ]; nlinarith [pow_nonneg (zero_le_one.trans hlog1.le) 6]) hlog7_M
    have hr := Real.rpow_le_rpow (by positivity) h6 (by norm_num : (0 : ℝ) ≤ 1 / 6)
    rw [← Real.rpow_natCast (Real.log (n : ℝ)) 6, ← Real.rpow_mul (by linarith),
      show ((6 : ℕ) : ℝ) * (1 / 6 : ℝ) = 1 by norm_num, Real.rpow_one] at hr
    exact ha_le.trans hr
  have hrad : a * b ^ (-(3 / 2 : ℝ)) = M ^ (-(3 : ℝ) / 2) * Real.log (n : ℝ) := by
    dsimp [a]; rw [Real.div_rpow hb_pos.le hM_pos.le]
    have hbm : b ^ ((3 : ℝ) / 2) * b ^ (-(3 / 2 : ℝ)) = 1 := by
      rw [← Real.rpow_add hb_pos]; norm_num
    calc b ^ ((3 : ℝ) / 2) / M ^ ((3 : ℝ) / 2) * Real.log (n : ℝ) * b ^ (-(3 / 2 : ℝ))
        = (b ^ ((3 : ℝ) / 2) * b ^ (-(3 / 2 : ℝ))) * (M ^ ((3 : ℝ) / 2))⁻¹ *
            Real.log (n : ℝ) := by ring
      _ = M ^ (-(3 : ℝ) / 2) * Real.log (n : ℝ) := by
          rw [hbm, one_mul, ← Real.rpow_neg hM_pos.le]; congr 2; norm_num
  have hsq : (Real.log (n : ℝ)) ^ 2 - 3 / 2 ≤ a ^ 2 := by
    have hcube : ((b / M) ^ ((3 : ℝ) / 2)) ^ 2 = (1 - 1 / (2 * M)) ^ 3 := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity),
        show ((3 : ℝ) / 2) * (2 : ℕ) = (3 : ℕ) by norm_num, Real.rpow_natCast]
      congr 1; dsimp [b]; rw [hM_eq]; field_simp [hM_pos.ne']; ring
    have hM1 : (1 : ℝ) ≤ M := by rw [hM_eq]; exact le_add_of_nonneg_left (Nat.cast_nonneg m)
    have hbern : 1 - 3 / (2 * M) ≤ (1 - 1 / (2 * M)) ^ 3 := by
      have : 1 / (2 * M) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
      nlinarith [sq_nonneg (1 / (2 * M)), show (1 - 1 / (2 * M)) ^ 3 =
        1 - 3 / (2 * M) + 3 * (1 / (2 * M)) ^ 2 - (1 / (2 * M)) ^ 3 by ring]
    have hlog2 : (Real.log (n : ℝ)) ^ 2 ≤ M :=
      (pow_le_pow_right₀ hlog1.le (by omega)).trans hlog7_M
    have hfr : 3 / (2 * M) * (Real.log (n : ℝ)) ^ 2 ≤ 3 / 2 := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; linarith
    dsimp [a]; rw [mul_pow, hcube]; nlinarith [sq_nonneg (Real.log (n : ℝ))]
  exact ⟨by positivity, ha_M6, hrad, hsq⟩

/-- High-probability bound: there exists $C > 0$ such that for all $n \ge 1$,
$\mathbb{P}(\mathcal{A}_n^c) \le C n \exp(-\frac{3}{2} \log^2 n)$. -/
theorem measureReal_compl_couplingConcEvent_le {d : ℝ} (hd : 0 < d) :
    ∃ C > 0, ∀ n : ℕ, 1 ≤ n →
      (quantileCouplingMeasure n).real (couplingConcEvent d n)ᶜ ≤
        C * (n : ℝ) * Real.exp (-(3 / 2 : ℝ) * (Real.log (n : ℝ)) ^ 2) := by
  obtain ⟨C₀, hC₀, htail⟩ := measureReal_expMatchedCost_sub_ge_le
  refine ⟨max (C₀ * Real.exp (9 / 4)) (Real.exp (3 / 2)), by positivity, fun n hn ↦ ?_⟩
  by_cases hn3 : n < 3
  · have hn2 : (n : ℝ) ≤ 2 := by exact_mod_cast (by omega : n ≤ 2)
    have hlog_le : Real.log (n : ℝ) ≤ 1 := by
      rw [← Real.log_exp 1]
      exact Real.log_le_log (Nat.cast_pos.mpr (by omega))
        (hn2.trans (by linarith [Real.add_one_le_exp (1 : ℝ)]))
    have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn)
    have h1_le : (1 : ℝ) ≤ Real.exp (3 / 2) * Real.exp (-(3 / 2 : ℝ) * (Real.log (n : ℝ)) ^ 2) :=
      by rw [← Real.exp_add, Real.one_le_exp_iff]; nlinarith
    have hC_ge : Real.exp (3 / 2) ≤ max (C₀ * Real.exp (9 / 4)) (Real.exp (3 / 2)) * (n : ℝ) :=
      calc Real.exp (3 / 2) ≤ max (C₀ * Real.exp (9 / 4)) (Real.exp (3 / 2)) * 1 := by
            rw [mul_one]; exact le_max_right _ _
        _ ≤ max (C₀ * Real.exp (9 / 4)) (Real.exp (3 / 2)) * (n : ℝ) :=
            mul_le_mul_of_nonneg_left (by exact_mod_cast hn) (by positivity)
    have hprob := instIsProbabilityMeasureQuantileCoupling n
    exact (measureReal_mono (subset_univ _) (measure_ne_top _ _)).trans
      ((probReal_univ (μ := quantileCouplingMeasure n)).symm ▸
        h1_le.trans (mul_le_mul_of_nonneg_right hC_ge (Real.exp_nonneg _)))
  · set S := Finset.Icc 1 (bulkCutoff n (kappaCoupling n))
    let bad : ℕ → Set (Fin n × Fin n → ℝ) := fun k ↦
      {u | (expMean n k + ((n - k + 1 : ℕ) : ℝ) ^ (-(3 : ℝ) / 2) * Real.log (n : ℝ)) ^ (1 / d) <
        weibullCoupledSortedCost d k u}
    have hsub : (couplingConcEvent d n)ᶜ ⊆ ⋃ k ∈ S, bad k := fun u hu ↦ by
      rw [mem_compl_iff, mem_couplingConcEvent_iff] at hu; push Not at hu
      rcases hu with ⟨k, hk, hlt⟩; exact mem_biUnion hk hlt
    have hterm : ∀ k ∈ S, (quantileCouplingMeasure n).real (bad k) ≤
        C₀ * Real.exp (9 / 4) * Real.exp (-(3 / 2 : ℝ) * (Real.log (n : ℝ)) ^ 2) := fun k hk ↦ by
      rcases Finset.mem_Icc.mp hk with ⟨hk1, hk_bulk⟩
      rw [bulkCutoff_def] at hk_bulk
      have hkn : k ≤ n := hk_bulk.trans (Nat.sub_le _ _)
      have hκ_le : (kappaCoupling n : ℝ) ≤ ((n - k : ℕ) : ℝ) := Nat.cast_le.mpr (by omega)
      have hlog7_le : (Real.log (n : ℝ)) ^ 7 ≤ ((n - k : ℕ) : ℝ) :=
        (Nat.le_ceil _ : _ ≤ (kappaCoupling n : ℝ)).trans hκ_le
      obtain ⟨ha_nn, ha_M6, hrad, ha_sq⟩ := log_sq_sub_le_conc_param (not_lt.mp hn3) hlog7_le
      let M : ℝ := ((n - k + 1 : ℕ) : ℝ); let b : ℝ := ((n - k : ℕ) : ℝ) + 1 / 2
      let a : ℝ := (b / M) ^ ((3 : ℝ) / 2) * Real.log (n : ℝ)
      let thr : ℝ := expMean n k + M ^ (-(3 : ℝ) / 2) * Real.log (n : ℝ)
      have hthr_nn : 0 ≤ thr := add_nonneg (expMean_nonneg n k) (by positivity)
      have hmeas_bad : (quantileCouplingMeasure n).real (bad k) =
          (expResampleMeasure n).real {ω | thr ^ (1 / d) < weibullMatchedCost d k ω} := by
        change (quantileCouplingMeasure n).real
            (weibullCoupledSortedCost d k ⁻¹' Ioi (thr ^ (1 / d))) =
          (expResampleMeasure n).real (weibullMatchedCost d k ⁻¹' Ioi (thr ^ (1 / d)))
        rw [← map_measureReal_apply (measurable_weibullCoupledSortedCost d k) measurableSet_Ioi,
          ← map_measureReal_apply (measurable_weibullMatchedCost d k) measurableSet_Ioi,
          (identDistrib_weibullCoupledSortedCost_expResample hd hk1 hkn).map_eq]
      have hae_sub : ({ω | thr ^ (1 / d) < weibullMatchedCost d k ω} : Set (ExpResampleSample n))
          ≤ᵐ[expResampleMeasure n]
            {ω | expMean n k + a * b ^ (-(3 / 2 : ℝ)) ≤ expMatchedCost k ω} := by
        filter_upwards [ae_nonneg_expMatchedCost (n := n) k] with ω hω hlt
        rw [hrad, ← show thr = expMean n k + M ^ (-(3 : ℝ) / 2) * Real.log (n : ℝ) from rfl]
        rw [weibullMatchedCost_def] at hlt
        have hpow := Real.rpow_le_rpow (Real.rpow_nonneg hthr_nn _) hlt.le hd.le
        rwa [← Real.rpow_mul hthr_nn, one_div_mul_cancel hd.ne', Real.rpow_one,
          ← Real.rpow_mul hω, one_div_mul_cancel hd.ne', Real.rpow_one] at hpow
      calc (quantileCouplingMeasure n).real (bad k)
          = (expResampleMeasure n).real {ω | thr ^ (1 / d) < weibullMatchedCost d k ω} := hmeas_bad
        _ ≤ (expResampleMeasure n).real
              {ω | expMean n k + a * b ^ (-(3 / 2 : ℝ)) ≤ expMatchedCost k ω} :=
            ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hae_sub)
        _ ≤ C₀ * Real.exp (-(3 / 2 : ℝ) * a ^ 2) := htail n k a hk1 hkn ha_nn ha_M6
        _ ≤ C₀ * Real.exp (-(3 / 2 : ℝ) * ((Real.log (n : ℝ)) ^ 2 - 3 / 2)) :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) hC₀.le
        _ = C₀ * Real.exp (9 / 4) * Real.exp (-(3 / 2 : ℝ) * (Real.log (n : ℝ)) ^ 2) := by
            rw [mul_assoc, ← Real.exp_add]; congr 2; ring
    have hcard : (S.card : ℝ) ≤ (n : ℝ) := by
      have : S.card ≤ n := by
        rw [show S = Finset.Icc 1 (bulkCutoff n (kappaCoupling n)) from rfl, Nat.card_Icc,
          bulkCutoff_def]; omega
      exact_mod_cast this
    calc (quantileCouplingMeasure n).real (couplingConcEvent d n)ᶜ
        ≤ (quantileCouplingMeasure n).real (⋃ k ∈ S, bad k) :=
          measureReal_mono hsub (measure_ne_top _ _)
      _ ≤ ∑ k ∈ S, (quantileCouplingMeasure n).real (bad k) := measureReal_biUnion_finset_le _ _
      _ ≤ ∑ _k ∈ S, (C₀ * Real.exp (9 / 4) *
            Real.exp (-(3 / 2 : ℝ) * (Real.log (n : ℝ)) ^ 2)) := Finset.sum_le_sum hterm
      _ ≤ (n : ℝ) * (max (C₀ * Real.exp (9 / 4)) (Real.exp (3 / 2)) *
            Real.exp (-(3 / 2 : ℝ) * (Real.log (n : ℝ)) ^ 2)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
          exact mul_le_mul hcard (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_nonneg _))
            (by positivity) (Nat.cast_nonneg n)
      _ = max (C₀ * Real.exp (9 / 4)) (Real.exp (3 / 2)) * (n : ℝ) *
            Real.exp (-(3 / 2 : ℝ) * (Real.log (n : ℝ)) ^ 2) := by ring

/-- Pointwise bulk upper bound on $\mathcal{A}_n$: eventually as $n \to \infty$,
on `couplingConcEvent d n`, for every $1 \le k \le m_n$,
$\widetilde{Y}_k \le 2 (n - k)^{-1/d}$. -/
theorem weibullCoupledSortedCost_le_on_couplingConcEvent {d : ℝ} (hd : 0 < d) :
    ∀ᶠ n : ℕ in atTop, ∀ u ∈ couplingConcEvent d n,
      ∀ k ∈ Finset.Icc 1 (bulkCutoff n (kappaCoupling n)),
        weibullCoupledSortedCost d k u ≤ 2 * ((n - k : ℕ) : ℝ) ^ (-(1 / d)) := by
  have h2d : 0 < (2 : ℝ) ^ d - 1 := sub_pos.mpr (Real.one_lt_rpow (by norm_num) hd)
  have hlog_ge : ∀ᶠ n : ℕ in atTop, (1 : ℝ) ≤ Real.log (n : ℝ) :=
    tendsto_log_nat_atTop.eventually_ge_atTop 1
  have h3 : ∀ᶠ n : ℕ in atTop, ((2 : ℝ) ^ d - 1)⁻¹ ≤ (Real.log (n : ℝ)) ^ (5 / 2 : ℝ) :=
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 5 / 2)).comp
      tendsto_log_nat_atTop).eventually_ge_atTop _
  filter_upwards [hlog_ge, h3, tendsto_kappaCoupling_atTop.eventually_ge_atTop 1]
    with n hlog1 hinv hκ1 u hu k hk
  rcases Finset.mem_Icc.mp hk with ⟨hk1, hk_bulk⟩
  rw [bulkCutoff_def] at hk_bulk
  have hkn : k < n := by omega
  have hnk_pos : (0 : ℝ) < ((n - k : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hκ_le : kappaCoupling n ≤ n - k := by omega
  have hlog7_le : (Real.log (n : ℝ)) ^ 7 ≤ ((n - k : ℕ) : ℝ) :=
    (Nat.le_ceil _ : _ ≤ (kappaCoupling n : ℝ)).trans (Nat.cast_le.mpr hκ_le)
  have hmean_le : expMean n k ≤ 1 / ((n - k : ℕ) : ℝ) :=
    (expMean_upper_bound hk1 hkn).trans (sub_le_self _ (by positivity))
  have hdev_le : ((n - k + 1 : ℕ) : ℝ) ^ (-(3 : ℝ) / 2) * Real.log (n : ℝ) ≤
      ((2 : ℝ) ^ d - 1) / ((n - k : ℕ) : ℝ) := by
    have hle1 : ((n - k + 1 : ℕ) : ℝ) ^ (-(3 : ℝ) / 2) ≤ ((n - k : ℕ) : ℝ) ^ (-(3 : ℝ) / 2) :=
      Real.rpow_le_rpow_of_nonpos hnk_pos (Nat.cast_le.mpr (by omega)) (by norm_num)
    have hhalf : (Real.log (n : ℝ)) ^ ((7 : ℝ) / 2) ≤ ((n - k : ℕ) : ℝ) ^ ((1 : ℝ) / 2) := by
      have := Real.rpow_le_rpow (by positivity) hlog7_le (by norm_num : (0 : ℝ) ≤ 1 / 2)
      rwa [← Real.rpow_natCast (Real.log (n : ℝ)) 7, ← Real.rpow_mul (by linarith),
        show ((7 : ℕ) : ℝ) * (1 / 2 : ℝ) = (7 : ℝ) / 2 by norm_num] at this
    have hmul : Real.log (n : ℝ) * (Real.log (n : ℝ)) ^ (5 / 2 : ℝ) =
        (Real.log (n : ℝ)) ^ ((7 : ℝ) / 2) := by
      rw [← Real.rpow_one_add' (by linarith) (by norm_num)]; congr 1; norm_num
    have hlog_le : Real.log (n : ℝ) ≤ ((2 : ℝ) ^ d - 1) * ((n - k : ℕ) : ℝ) ^ ((1 : ℝ) / 2) :=
      calc Real.log (n : ℝ)
          ≤ Real.log (n : ℝ) * (((2 : ℝ) ^ d - 1) * (Real.log (n : ℝ)) ^ (5 / 2 : ℝ)) :=
            le_mul_of_one_le_right (by linarith) ((inv_le_iff_one_le_mul₀' h2d).mp hinv)
        _ = ((2 : ℝ) ^ d - 1) * (Real.log (n : ℝ) * (Real.log (n : ℝ)) ^ (5 / 2 : ℝ)) := by ring
        _ ≤ ((2 : ℝ) ^ d - 1) * ((n - k : ℕ) : ℝ) ^ ((1 : ℝ) / 2) := by
            rw [hmul]; exact mul_le_mul_of_nonneg_left hhalf h2d.le
    calc ((n - k + 1 : ℕ) : ℝ) ^ (-(3 : ℝ) / 2) * Real.log (n : ℝ)
        ≤ ((n - k : ℕ) : ℝ) ^ (-(3 : ℝ) / 2) *
            (((2 : ℝ) ^ d - 1) * ((n - k : ℕ) : ℝ) ^ ((1 : ℝ) / 2)) :=
          mul_le_mul hle1 hlog_le (by linarith) (by positivity)
      _ = ((2 : ℝ) ^ d - 1) * (((n - k : ℕ) : ℝ) ^ (-(3 : ℝ) / 2) *
            ((n - k : ℕ) : ℝ) ^ ((1 : ℝ) / 2)) := by ring
      _ = ((2 : ℝ) ^ d - 1) / ((n - k : ℕ) : ℝ) := by
          rw [← Real.rpow_add hnk_pos, show -(3 : ℝ) / 2 + 1 / 2 = -1 by norm_num,
            Real.rpow_neg_one, div_eq_mul_inv]
  have hsum_le : expMean n k + ((n - k + 1 : ℕ) : ℝ) ^ (-(3 : ℝ) / 2) * Real.log (n : ℝ) ≤
      (2 : ℝ) ^ d * ((n - k : ℕ) : ℝ)⁻¹ := by
    rw [← div_eq_mul_inv]
    calc expMean n k + ((n - k + 1 : ℕ) : ℝ) ^ (-(3 : ℝ) / 2) * Real.log (n : ℝ)
        ≤ 1 / ((n - k : ℕ) : ℝ) + ((2 : ℝ) ^ d - 1) / ((n - k : ℕ) : ℝ) :=
          add_le_add hmean_le hdev_le
      _ = (2 : ℝ) ^ d / ((n - k : ℕ) : ℝ) := by rw [← add_div]; ring
  calc weibullCoupledSortedCost d k u
      ≤ (expMean n k + ((n - k + 1 : ℕ) : ℝ) ^ (-(3 : ℝ) / 2) * Real.log (n : ℝ)) ^ (1 / d) :=
        (mem_couplingConcEvent_iff.mp hu) k hk
    _ ≤ ((2 : ℝ) ^ d * ((n - k : ℕ) : ℝ)⁻¹) ^ (1 / d) :=
        Real.rpow_le_rpow (add_nonneg (expMean_nonneg n k) (by positivity)) hsum_le (by positivity)
    _ = ((2 : ℝ) ^ d) ^ (1 / d) * (((n - k : ℕ) : ℝ)⁻¹) ^ (1 / d) :=
        Real.mul_rpow (by positivity) (by positivity)
    _ = 2 * ((n - k : ℕ) : ℝ) ^ (-(1 / d)) := by
        rw [← Real.rpow_mul (by norm_num), mul_one_div_cancel hd.ne', Real.rpow_one,
          Real.inv_rpow hnk_pos.le, ← Real.rpow_neg hnk_pos.le]

/-- Pointwise coupling bounds on $\mathcal{A}_n$ for bulk indices
$1 \le k \le m_n$ under `IsNonnegProbDensity ρ`, `0 < d`, and `cdfRatioErr ρ d v → 0` as
$v \to 0^+$. -/
theorem coupling_bounds_on_couplingConcEvent_of_tendsto_cdfRatioErr
    {ρ : ℝ → ℝ} (hρ : IsNonnegProbDensity ρ) {d : ℝ} (hd : 0 < d)
    (htend : Tendsto (cdfRatioErr ρ d) (𝓝[>] 0) (𝓝 0)) :
    ∃ C > 0, ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧ (∀ n, 0 ≤ ε n) ∧
      ∀ᶠ n : ℕ in atTop, ∀ u ∈ couplingConcEvent d n,
        (∀ e : Fin n × Fin n, u e ∈ Ioo (0 : ℝ) 1) →
          ∀ k ∈ Finset.Icc 1 (bulkCutoff n (kappaCoupling n)),
            0 < weibullCoupledSortedCost d k u ∧
            0 < densityCoupledSortedCost ρ k u ∧
            (1 / 2 : ℝ) * weibullCoupledSortedCost d k u ≤ densityCoupledSortedCost ρ k u ∧
            densityCoupledSortedCost ρ k u ≤ 2 * weibullCoupledSortedCost d k u ∧
            |weibullCoupledSortedCost d k u - densityCoupledSortedCost ρ k u| ≤
              C * weibullCoupledSortedCost d k u *
                ((weibullCoupledSortedCost d k u) ^ d +
                  cdfRatioErr ρ d (densityCoupledSortedCost ρ k u)) ∧
            |weibullCoupledSortedCost d k u - densityCoupledSortedCost ρ k u| ≤
              C * weibullCoupledSortedCost d k u *
                ((2 : ℝ) ^ d * (kappaCoupling n : ℝ)⁻¹ + ε n) ∧
            |weibullCoupledSortedCost d k u - densityCoupledSortedCost ρ k u| ≤
              2 * C * ((n - k : ℕ) : ℝ) ^ (-(1 / d)) *
                ((2 : ℝ) ^ d * (kappaCoupling n : ℝ)⁻¹ + ε n) := by
  obtain ⟨u₀, hu₀, C, hC, hq⟩ :=
    quantile_costMeasure_eventually_bounds_of_tendsto_cdfRatioErr hρ hd htend
  let rad : ℕ → ℝ := fun n ↦ 4 * (kappaCoupling n : ℝ) ^ (-(1 / d))
  have hrad_tend : Tendsto rad atTop (𝓝 0) := tendsto_kappaCoupling_rpow_neg hd 4
  let ε : ℕ → ℝ := fun n ↦ sSup (cdfRatioErr ρ d '' Ioc (0 : ℝ) (rad n))
  have hε_nn : ∀ n, 0 ≤ ε n := fun n ↦ by
    by_cases hne : (Ioc (0 : ℝ) (rad n)).Nonempty
    · exact Real.sSup_nonneg fun _ ⟨x, _, h⟩ ↦ h ▸ cdfRatioErr_nonneg ρ d x
    · simp [ε, Set.not_nonempty_iff_eq_empty.mp hne]
  have hε_tend : Tendsto ε atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]; intro η hη
    have herr := (Metric.tendsto_nhds.mp htend) (η / 2) (half_pos hη)
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at herr
    obtain ⟨δ, hδ, hball⟩ := herr
    filter_upwards [hrad_tend.eventually (Iio_mem_nhds hδ)] with n hn
    have hle : ε n ≤ η / 2 := Real.sSup_le (fun _ ⟨x, hx, h⟩ ↦ by
      have hlt := hball
        (by rw [Real.dist_eq, sub_zero, abs_of_pos hx.1]; exact lt_of_le_of_lt hx.2 hn) hx.1
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (cdfRatioErr_nonneg ρ d x)] at hlt
      exact h ▸ hlt.le) (half_pos hη).le
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hε_nn n)]; linarith
  have hrad_le_u₀ : ∀ᶠ n in atTop, 2 * (kappaCoupling n : ℝ) ^ (-(1 / d)) ≤ u₀ ∧
      1 ≤ kappaCoupling n ∧ BddAbove (cdfRatioErr ρ d '' Ioc (0 : ℝ) (rad n)) := by
    have herr := (Metric.tendsto_nhds.mp htend) 1 one_pos
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at herr
    obtain ⟨δ, hδ, hball⟩ := herr
    filter_upwards [(tendsto_kappaCoupling_rpow_neg hd 2).eventually (Iic_mem_nhds hu₀),
      tendsto_kappaCoupling_atTop.eventually_ge_atTop 1,
      hrad_tend.eventually (Iio_mem_nhds hδ)] with n hn1 hn2 hn3
    refine ⟨hn1, hn2, ⟨1, fun _ ⟨x, hx, h⟩ ↦ ?_⟩⟩
    have hlt := hball
      (by rw [Real.dist_eq, sub_zero, abs_of_pos hx.1]; exact lt_of_le_of_lt hx.2 hn3) hx.1
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (cdfRatioErr_nonneg ρ d x)] at hlt
    exact h ▸ hlt.le
  refine ⟨C, hC, ε, hε_tend, hε_nn, ?_⟩
  filter_upwards [weibullCoupledSortedCost_le_on_couplingConcEvent hd, hrad_le_u₀]
    with n hY ⟨hκ_u₀, hκ1, hbdd⟩ u hu hu_ioo k hk
  rcases Finset.mem_Icc.mp hk with ⟨hk1, hk_bulk⟩
  rw [bulkCutoff_def] at hk_bulk
  have hkn : k ≤ n := hk_bulk.trans (Nat.sub_le _ _)
  have hκ_pos : (0 : ℝ) < (kappaCoupling n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hY_le : weibullCoupledSortedCost d k u ≤ 2 * ((n - k : ℕ) : ℝ) ^ (-(1 / d)) := hY u hu k hk
  have hY_le_κ : weibullCoupledSortedCost d k u ≤ 2 * (kappaCoupling n : ℝ) ^ (-(1 / d)) :=
    hY_le.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hκ_pos
      (Nat.cast_le.mpr (by omega)) (neg_nonpos.mpr (one_div_pos.mpr hd).le)) (by norm_num))
  obtain ⟨ht, hwu, hdu⟩ := coupledSortedCost_eq_quantile hρ hd hk1 hkn hu_ioo
  obtain ⟨hw_pos, hd_pos, hlo, hhi, hdiff⟩ := hq _ ht (hwu ▸ le_trans hY_le_κ hκ_u₀)
  rw [← hdu] at hd_pos hlo hhi hdiff; rw [← hwu] at hw_pos hlo hhi hdiff
  have hYd_le : (weibullCoupledSortedCost d k u) ^ d ≤ (2 : ℝ) ^ d * (kappaCoupling n : ℝ)⁻¹ :=
    calc (weibullCoupledSortedCost d k u) ^ d
        ≤ (2 * (kappaCoupling n : ℝ) ^ (-(1 / d))) ^ d :=
          Real.rpow_le_rpow hw_pos.le hY_le_κ hd.le
      _ = (2 : ℝ) ^ d * (kappaCoupling n : ℝ)⁻¹ := by
          rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul hκ_pos.le, neg_mul,
            one_div_mul_cancel hd.ne', Real.rpow_neg_one]
  have herr_le : cdfRatioErr ρ d (densityCoupledSortedCost ρ k u) ≤ ε n :=
    le_csSup hbdd ⟨densityCoupledSortedCost ρ k u, ⟨hd_pos, by dsimp [rad]; linarith⟩, rfl⟩
  have hbd2 := hdiff.trans (mul_le_mul_of_nonneg_left (add_le_add hYd_le herr_le) (by positivity))
  have hbd3 : |weibullCoupledSortedCost d k u - densityCoupledSortedCost ρ k u| ≤
      2 * C * ((n - k : ℕ) : ℝ) ^ (-(1 / d)) * ((2 : ℝ) ^ d * (kappaCoupling n : ℝ)⁻¹ + ε n) :=
    hbd2.trans (by
      calc C * weibullCoupledSortedCost d k u * ((2 : ℝ) ^ d * (kappaCoupling n : ℝ)⁻¹ + ε n)
          ≤ C * (2 * ((n - k : ℕ) : ℝ) ^ (-(1 / d))) *
              ((2 : ℝ) ^ d * (kappaCoupling n : ℝ)⁻¹ + ε n) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hY_le hC.le)
              (add_nonneg (by positivity) (hε_nn n))
        _ = _ := by ring)
  exact ⟨hw_pos, hd_pos, hlo, hhi, hdiff, hbd2, hbd3⟩

/-- Pointwise coupling bounds on $\mathcal{A}_n$ for bulk indices
$1 \le k \le m_n$, including both the `cdfRatioErr` form and the vanishing sequence $\varepsilon_n$.
-/
theorem coupling_bounds_on_couplingConcEvent {ρ : ℝ → ℝ} (hρ : IsNonnegProbDensity ρ) {d : ℝ}
    (hpd : HasPseudoDim ρ d) :
    ∃ C > 0, ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧ (∀ n, 0 ≤ ε n) ∧
      ∀ᶠ n : ℕ in atTop, ∀ u ∈ couplingConcEvent d n,
        (∀ e : Fin n × Fin n, u e ∈ Ioo (0 : ℝ) 1) →
          ∀ k ∈ Finset.Icc 1 (bulkCutoff n (kappaCoupling n)),
            0 < weibullCoupledSortedCost d k u ∧
            0 < densityCoupledSortedCost ρ k u ∧
            (1 / 2 : ℝ) * weibullCoupledSortedCost d k u ≤ densityCoupledSortedCost ρ k u ∧
            densityCoupledSortedCost ρ k u ≤ 2 * weibullCoupledSortedCost d k u ∧
            |weibullCoupledSortedCost d k u - densityCoupledSortedCost ρ k u| ≤
              C * weibullCoupledSortedCost d k u *
                ((weibullCoupledSortedCost d k u) ^ d +
                  cdfRatioErr ρ d (densityCoupledSortedCost ρ k u)) ∧
            |weibullCoupledSortedCost d k u - densityCoupledSortedCost ρ k u| ≤
              C * weibullCoupledSortedCost d k u *
                ((2 : ℝ) ^ d * (kappaCoupling n : ℝ)⁻¹ + ε n) ∧
            |weibullCoupledSortedCost d k u - densityCoupledSortedCost ρ k u| ≤
              2 * C * ((n - k : ℕ) : ℝ) ^ (-(1 / d)) *
                ((2 : ℝ) ^ d * (kappaCoupling n : ℝ)⁻¹ + ε n) :=
  coupling_bounds_on_couplingConcEvent_of_tendsto_cdfRatioErr hρ (hasPseudoDim_iff.mp hpd).1
    (tendsto_cdfRatioErr_of_hasPseudoDim hρ hpd)

/-- Pointwise $p$-th power coupling bound on $\mathcal{A}_n$ (lines 1581–1583): for every $p > 0$,
on `couplingConcEvent d n` for bulk indices $1 \le k \le m_n$,
$|\widetilde{Y}_k^p - \widehat{Y}_k^p| \le C_p (n - k)^{-p/d} (2^d \kappa_n^{-1} + \varepsilon_n)$.
-/
theorem coupling_rpow_bounds_on_couplingConcEvent {ρ : ℝ → ℝ} (hρ : IsNonnegProbDensity ρ)
    {d p : ℝ} (hpd : HasPseudoDim ρ d) (hp : 0 < p) :
    ∃ C > 0, ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧ (∀ n, 0 ≤ ε n) ∧
      ∀ᶠ n : ℕ in atTop, ∀ u ∈ couplingConcEvent d n,
        (∀ e : Fin n × Fin n, u e ∈ Ioo (0 : ℝ) 1) →
          ∀ k ∈ Finset.Icc 1 (bulkCutoff n (kappaCoupling n)),
            |(weibullCoupledSortedCost d k u) ^ p - (densityCoupledSortedCost ρ k u) ^ p| ≤
              C * ((n - k : ℕ) : ℝ) ^ (-(p / d)) *
                ((2 : ℝ) ^ d * (kappaCoupling n : ℝ)⁻¹ + ε n) := by
  have hd : 0 < d := (hasPseudoDim_iff.mp hpd).1
  obtain ⟨C₀, hC₀, ε, hε_tend, hε_nn, hbulk⟩ := coupling_bounds_on_couplingConcEvent hρ hpd
  let M_p : ℝ := p * max ((1 / 2 : ℝ) ^ (p - 1)) ((2 : ℝ) ^ (p - 1))
  have hM_p_pos : 0 < M_p :=
    mul_pos hp (lt_of_lt_of_le (Real.rpow_pos_of_pos (by norm_num) _) (le_max_left _ _))
  refine ⟨(2 : ℝ) ^ p * M_p * C₀, by positivity, ε, hε_tend, hε_nn, ?_⟩
  filter_upwards [weibullCoupledSortedCost_le_on_couplingConcEvent hd, hbulk]
    with n hY hb u hu hu_ioo k hk
  obtain ⟨hw_pos, _, hlo, hhi, _, hbd2, _⟩ := hb u hu hu_ioo k hk
  have hu_mul : (weibullCoupledSortedCost d k u) ^ (p - 1) * weibullCoupledSortedCost d k u =
      (weibullCoupledSortedCost d k u) ^ p := by
    rw [← Real.rpow_add_one hw_pos.ne', sub_add_cancel]
  have hYp_le : (weibullCoupledSortedCost d k u) ^ p ≤
      (2 : ℝ) ^ p * ((n - k : ℕ) : ℝ) ^ (-(p / d)) := by
    calc (weibullCoupledSortedCost d k u) ^ p
        ≤ (2 * ((n - k : ℕ) : ℝ) ^ (-(1 / d))) ^ p :=
          Real.rpow_le_rpow hw_pos.le (hY u hu k hk) hp.le
      _ = (2 : ℝ) ^ p * ((n - k : ℕ) : ℝ) ^ (-(p / d)) := by
          rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul (Nat.cast_nonneg _)]
          congr 2; ring
  have hfac_nn : 0 ≤ (2 : ℝ) ^ d * (kappaCoupling n : ℝ)⁻¹ + ε n :=
    add_nonneg (by positivity) (hε_nn n)
  calc |(weibullCoupledSortedCost d k u) ^ p - (densityCoupledSortedCost ρ k u) ^ p|
      ≤ M_p * (weibullCoupledSortedCost d k u) ^ (p - 1) *
          |weibullCoupledSortedCost d k u - densityCoupledSortedCost ρ k u| :=
        (mvt_rpow_bounds hp hw_pos hlo hhi).2
    _ ≤ M_p * (weibullCoupledSortedCost d k u) ^ (p - 1) *
          (C₀ * weibullCoupledSortedCost d k u * ((2 : ℝ) ^ d * (kappaCoupling n : ℝ)⁻¹ + ε n)) :=
        mul_le_mul_of_nonneg_left hbd2 (by positivity)
    _ = M_p * C₀ * (weibullCoupledSortedCost d k u) ^ p *
          ((2 : ℝ) ^ d * (kappaCoupling n : ℝ)⁻¹ + ε n) := by rw [← hu_mul]; ring
    _ ≤ M_p * C₀ * ((2 : ℝ) ^ p * ((n - k : ℕ) : ℝ) ^ (-(p / d))) *
          ((2 : ℝ) ^ d * (kappaCoupling n : ℝ)⁻¹ + ε n) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hYp_le (by positivity)) hfac_nn
    _ = (2 : ℝ) ^ p * M_p * C₀ * ((n - k : ℕ) : ℝ) ^ (-(p / d)) *
          ((2 : ℝ) ^ d * (kappaCoupling n : ℝ)⁻¹ + ε n) := by ring

/-! ### Section 2: Tail Max-Edge Moment Bound -/

private lemma measureReal_maxEdge_ge_le {ρ : ℝ → ℝ} (hρ : IsNonnegProbDensity ρ) {r : ℝ}
    (hr : 0 < r) (hmom : Integrable (fun x : ℝ ↦ |x| ^ r) (costMeasure ρ)) (n : ℕ) {t : ℝ}
    (ht : 0 < t) :
    (quantileCouplingMeasure n).real {u | t ≤ ⨆ e : Fin n × Fin n, densityCoupledWeights ρ u e} ≤
      min 1 ((n : ℝ) ^ 2 * (∫ x, |x| ^ r ∂costMeasure ρ) * t ^ (-r)) := by
  have : IsProbabilityMeasure (costMeasure ρ) := isProbabilityMeasure_costMeasure hρ
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hemp : {u : Fin 0 × Fin 0 → ℝ |
        t ≤ ⨆ e : Fin 0 × Fin 0, densityCoupledWeights ρ u e} = ∅ := by
      ext u; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_le]; simpa using ht
    rw [hemp, measureReal_empty]; exact le_min zero_le_one (by simp)
  · have hprob := instIsProbabilityMeasureQuantileCoupling n
    have : Nonempty (Fin n × Fin n) := ⟨(⟨0, hn⟩, ⟨0, hn⟩)⟩
    refine le_min measureReal_le_one ?_
    set M_r : ℝ := ∫ x, |x| ^ r ∂costMeasure ρ
    have hsub : {u : Fin n × Fin n → ℝ | t ≤ ⨆ e : Fin n × Fin n, densityCoupledWeights ρ u e} ⊆
        ⋃ e : Fin n × Fin n, {u | t ≤ densityCoupledWeights ρ u e} := fun u hu ↦ by
      obtain ⟨e₀, he₀⟩ := Finite.exists_max (fun e : Fin n × Fin n ↦ densityCoupledWeights ρ u e)
      rw [mem_ofPred_eq, le_antisymm (ciSup_le he₀) (le_ciSup (Finite.bddAbove_range _) e₀)] at hu
      exact mem_iUnion.mpr ⟨e₀, hu⟩
    have hcoord : ∀ e : Fin n × Fin n,
        (quantileCouplingMeasure n).real {u | t ≤ densityCoupledWeights ρ u e} ≤
          M_r * t ^ (-r) := fun e ↦ by
      have hmp1 : MeasurePreserving (densityCoupledWeights ρ (n := n))
          (quantileCouplingMeasure n) (bipartiteCostMeasure (costMeasure ρ) n) :=
        ⟨measurable_densityCoupledWeights ρ n, (hasLaw_densityCoupledWeights hρ n).map_eq⟩
      have hmp2 : MeasurePreserving (Function.eval e)
          (bipartiteCostMeasure (costMeasure ρ) n) (costMeasure ρ) := by
        rw [bipartiteCostMeasure_def]; exact measurePreserving_eval _ e
      have hmp := hmp2.comp hmp1
      rw [show {u : Fin n × Fin n → ℝ | t ≤ densityCoupledWeights ρ u e} =
          ((Function.eval e) ∘ densityCoupledWeights ρ (n := n)) ⁻¹' Ici t from rfl,
        ← map_measureReal_apply hmp.measurable measurableSet_Ici, hmp.map_eq]
      have hmark := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun _ ↦ Real.rpow_nonneg
        (abs_nonneg _) _) hmom (t ^ r)
      have hmarkov : (costMeasure ρ).real (Ici t) ≤ M_r / t ^ r :=
        (measureReal_mono (fun x (hx : x ∈ Ici t) ↦ Real.rpow_le_rpow ht.le
          (le_trans hx (le_abs_self x)) hr.le) (measure_ne_top _ _)).trans
          ((le_div_iff₀ (Real.rpow_pos_of_pos ht r)).mpr (by simpa [mul_comm] using hmark))
      rwa [div_eq_mul_inv, ← Real.rpow_neg ht.le] at hmarkov
    calc (quantileCouplingMeasure n).real
          {u | t ≤ ⨆ e : Fin n × Fin n, densityCoupledWeights ρ u e}
        ≤ (quantileCouplingMeasure n).real
            (⋃ e : Fin n × Fin n, {u | t ≤ densityCoupledWeights ρ u e}) :=
          measureReal_mono hsub (measure_ne_top _ _)
      _ ≤ ∑ e : Fin n × Fin n,
            (quantileCouplingMeasure n).real {u | t ≤ densityCoupledWeights ρ u e} :=
          measureReal_iUnion_fintype_le _
      _ ≤ ∑ _e : Fin n × Fin n, (M_r * t ^ (-r)) := Finset.sum_le_sum fun e _ ↦ hcoord e
      _ = (n : ℝ) ^ 2 * M_r * t ^ (-r) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
            nsmul_eq_mul, Nat.cast_mul, ← sq]; ring

/-- Moment bound for every order statistic $\widehat{Y}_k^q$ ($0 < q < r$) for all
$n, k \in \mathbb{N}$ and $z > 0$:
$\mathbb{E}[\widehat{Y}_k^q] \le z^q + \frac{q}{r - q} n^2 M_r z^{q - r}$. -/
theorem integral_densityCoupledSortedCost_rpow_le_explicit {ρ : ℝ → ℝ}
    (hρ : IsNonnegProbDensity ρ) {r q : ℝ} (hr : 0 < r) (hq : 0 < q) (hqr : q < r)
    (hmom : Integrable (fun x : ℝ ↦ |x| ^ r) (costMeasure ρ)) (n k : ℕ) {z : ℝ} (hz : 0 < z) :
    Integrable (fun u ↦ (densityCoupledSortedCost ρ k u) ^ q) (quantileCouplingMeasure n) ∧
      ∫ u, (densityCoupledSortedCost ρ k u) ^ q ∂quantileCouplingMeasure n ≤
        z ^ q + (q / (r - q)) * (n : ℝ) ^ 2 * (∫ x, |x| ^ r ∂costMeasure ρ) * z ^ (q - r) := by
  have hm_f := measurable_densityCoupledSortedCost ρ (n := n) k
  have hae_nn := ae_nonneg_densityCoupledSortedCost hρ (n := n) k
  set M_r : ℝ := ∫ x, |x| ^ r ∂costMeasure ρ
  have hM_nn : 0 ≤ M_r := integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _
  have htail_bd : ∀ t : ℝ, 0 < t →
      (quantileCouplingMeasure n).real {u | t ≤ densityCoupledSortedCost ρ k u} ≤
        min 1 ((n : ℝ) ^ 2 * M_r * t ^ (-r)) := fun t ht ↦ by
    by_cases hk : 1 ≤ k ∧ k ≤ n
    · have hsub : {u | t ≤ densityCoupledSortedCost ρ k u} ⊆
          {u | t ≤ ⨆ e : Fin n × Fin n, densityCoupledWeights ρ u e} := fun u hu ↦ by
        change t ≤ densityCoupledSortedCost ρ k u at hu
        refine hu.trans ?_
        rw [densityCoupledSortedCost_def, sortedMatchedCost_def,
          ite_eq_left_iff.mpr fun h ↦ False.elim (h hk),
          List.getElem?_eq_getElem (by rw [length_greedyEdgeList]; omega)]
        exact le_ciSup
          (Finite.bddAbove_range (fun e : Fin n × Fin n ↦ densityCoupledWeights ρ u e)) _
      exact (measureReal_mono hsub (measure_ne_top _ _)).trans
        (measureReal_maxEdge_ge_le hρ hr hmom n ht)
    · have hemp : {u : Fin n × Fin n → ℝ | t ≤ densityCoupledSortedCost ρ k u} = ∅ := by
        ext u; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_le]
        rwa [densityCoupledSortedCost_def, sortedMatchedCost_def,
          ite_eq_right_iff.mpr fun h ↦ False.elim (hk h)]
      rw [hemp, measureReal_empty]; positivity
  let g : ℝ → ℝ := fun t ↦ min 1 ((n : ℝ) ^ 2 * M_r * t ^ (-r)) * t ^ (q - 1)
  have hg_nn : ∀ t ∈ Ioi (0 : ℝ), 0 ≤ g t := fun t ht ↦
    mul_nonneg (le_min zero_le_one (by positivity [ht.le])) (Real.rpow_pos_of_pos ht _).le
  have hg_le1 : ∀ t ∈ Ioc (0 : ℝ) z, g t ≤ t ^ (q - 1) := fun t ht ↦
    mul_le_of_le_one_left (Real.rpow_pos_of_pos ht.1 _).le (min_le_left _ _)
  have hg_le2 : ∀ t ∈ Ioi z, g t ≤ (n : ℝ) ^ 2 * M_r * t ^ (q - r - 1) := fun t ht ↦ by
    have ht_pos : 0 < t := lt_trans hz ht
    calc g t ≤ ((n : ℝ) ^ 2 * M_r * t ^ (-r)) * t ^ (q - 1) :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) (Real.rpow_pos_of_pos ht_pos _).le
      _ = (n : ℝ) ^ 2 * M_r * t ^ (q - r - 1) := by
          rw [mul_assoc, ← Real.rpow_add ht_pos]; congr 2; ring
  have hint_Ioc : IntegrableOn (fun t : ℝ ↦ t ^ (q - 1)) (Ioc 0 z) volume :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hz.le).mp
      (intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < q - 1))
  have hint_Ioi : IntegrableOn (fun t : ℝ ↦ (n : ℝ) ^ 2 * M_r * t ^ (q - r - 1)) (Ioi z) volume :=
    (integrableOn_Ioi_rpow_of_lt (by linarith : q - r - 1 < -1) hz).const_mul _
  have hm_g : Measurable g :=
    (measurable_const.min (measurable_const.mul (measurable_id.pow_const (-r)))).mul
      (measurable_id.pow_const (q - 1))
  have hg_int1 : IntegrableOn g (Ioc 0 z) volume := hint_Ioc.mono' hm_g.aestronglyMeasurable
    ((ae_restrict_mem measurableSet_Ioc).mono fun t ht ↦ by
      rw [Real.norm_of_nonneg (hg_nn t ht.1)]; exact hg_le1 t ht)
  have hg_int2 : IntegrableOn g (Ioi z) volume := hint_Ioi.mono' hm_g.aestronglyMeasurable
    ((ae_restrict_mem measurableSet_Ioi).mono fun t ht ↦ by
      rw [Real.norm_of_nonneg (hg_nn t (lt_trans hz ht))]; exact hg_le2 t ht)
  have hg_int : IntegrableOn g (Ioi 0) volume :=
    (Ioc_union_Ioi_eq_Ioi hz.le) ▸ hg_int1.union hg_int2
  have hg_bound : ∫ t in Ioi (0 : ℝ), g t ≤
      z ^ q / q + (1 / (r - q)) * (n : ℝ) ^ 2 * M_r * z ^ (q - r) := by
    rw [← Ioc_union_Ioi_eq_Ioi hz.le,
      setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi hg_int1 hg_int2]
    have hval1 : ∫ t in Ioc (0 : ℝ) z, t ^ (q - 1) = z ^ q / q := by
      rw [← intervalIntegral.integral_of_le hz.le,
        integral_rpow (Or.inl (by linarith : -1 < q - 1)),
        sub_add_cancel, Real.zero_rpow hq.ne', sub_zero]
    have h1 := (setIntegral_mono_on hg_int1 hint_Ioc measurableSet_Ioc hg_le1).trans_eq hval1
    have h2 := setIntegral_mono_on hg_int2 hint_Ioi measurableSet_Ioi hg_le2
    rw [integral_const_mul, integral_Ioi_rpow_of_lt (by linarith : q - r - 1 < -1) hz,
      show q - r - 1 + 1 = q - r by ring, show -z ^ (q - r) / (q - r) =
        (1 / (r - q)) * z ^ (q - r) by
        have hne : r - q ≠ 0 := by linarith
        have hne' : q - r ≠ 0 := by linarith
        rw [one_div_mul_eq_div, div_eq_div_iff hne' hne]; ring] at h2
    linarith
  have hlint_le : ∫⁻ u, ENNReal.ofReal ((densityCoupledSortedCost ρ k u) ^ q)
      ∂quantileCouplingMeasure n ≤
      ENNReal.ofReal (q * (z ^ q / q + (1 / (r - q)) * (n : ℝ) ^ 2 * M_r * z ^ (q - r))) := by
    rw [lintegral_rpow_eq_lintegral_meas_le_mul _ hae_nn hm_f.aemeasurable hq]
    have hmono_meas : ∫⁻ t in Ioi (0 : ℝ),
        (quantileCouplingMeasure n) {u | t ≤ densityCoupledSortedCost ρ k u} *
          ENNReal.ofReal (t ^ (q - 1)) ≤
        ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (g t) := by
      refine setLIntegral_mono_ae (ENNReal.measurable_ofReal.comp hm_g).aemeasurable
        (Filter.Eventually.of_forall fun t (ht : 0 < t) ↦ ?_)
      rw [← ENNReal.ofReal_toReal (measure_ne_top (quantileCouplingMeasure n) _),
        ← ENNReal.ofReal_mul ENNReal.toReal_nonneg]
      exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (htail_bd t ht)
        (Real.rpow_pos_of_pos ht _).le)
    calc ENNReal.ofReal q * ∫⁻ t in Ioi (0 : ℝ),
            (quantileCouplingMeasure n) {u | t ≤ densityCoupledSortedCost ρ k u} *
              ENNReal.ofReal (t ^ (q - 1))
        ≤ ENNReal.ofReal q * ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (g t) :=
          mul_le_mul_of_nonneg_left hmono_meas zero_le
      _ = ENNReal.ofReal (q * ∫ t in Ioi (0 : ℝ), g t) := by
          rw [← ofReal_integral_eq_lintegral_ofReal hg_int
            ((ae_restrict_mem measurableSet_Ioi).mono fun t ht ↦ hg_nn t ht),
            ENNReal.ofReal_mul hq.le]
      _ ≤ ENNReal.ofReal (q * (z ^ q / q + (1 / (r - q)) * (n : ℝ) ^ 2 * M_r * z ^ (q - r))) :=
          ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hg_bound hq.le)
  have hint_top : ∫⁻ u, ‖(densityCoupledSortedCost ρ k u) ^ q‖ₑ ∂quantileCouplingMeasure n < ⊤ := by
    have hcongr : (fun u ↦ ‖(densityCoupledSortedCost ρ k u) ^ q‖ₑ) =ᵐ[quantileCouplingMeasure n]
        fun u ↦ ENNReal.ofReal ((densityCoupledSortedCost ρ k u) ^ q) :=
      hae_nn.mono fun u hu ↦ by
        dsimp only; rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (Real.rpow_nonneg hu q)]
    exact (lintegral_congr_ae hcongr).trans_lt (lt_of_le_of_lt hlint_le ENNReal.ofReal_lt_top)
  have hint_q : Integrable (fun u ↦ (densityCoupledSortedCost ρ k u) ^ q)
      (quantileCouplingMeasure n) := ⟨(hm_f.pow_const q).aestronglyMeasurable, hint_top⟩
  refine ⟨hint_q, ?_⟩
  have hofReal :
      ENNReal.ofReal (∫ u, (densityCoupledSortedCost ρ k u) ^ q ∂quantileCouplingMeasure n) ≤
      ENNReal.ofReal (z ^ q + (q / (r - q)) * (n : ℝ) ^ 2 * M_r * z ^ (q - r)) := by
    rw [ofReal_integral_eq_lintegral_ofReal hint_q (hae_nn.mono fun _ h ↦ Real.rpow_nonneg h q),
      ← show q * (z ^ q / q + (1 / (r - q)) * (n : ℝ) ^ 2 * M_r * z ^ (q - r)) =
          z ^ q + (q / (r - q)) * (n : ℝ) ^ 2 * M_r * z ^ (q - r) by field_simp [hq.ne']]
    exact hlint_le
  have : 0 < r - q := sub_pos.mpr hqr
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hofReal

/-- Every moment of order $0 < q < r$ of `densityCoupledSortedCost ρ k` is integrable for all
$n, k \in \mathbb{N}$. -/
theorem integrable_densityCoupledSortedCost_rpow {ρ : ℝ → ℝ} (hρ : IsNonnegProbDensity ρ)
    {r q : ℝ} (hr : 0 < r) (hq : 0 < q) (hqr : q < r)
    (hmom : Integrable (fun x : ℝ ↦ |x| ^ r) (costMeasure ρ)) (n k : ℕ) :
    Integrable (fun u ↦ (densityCoupledSortedCost ρ k u) ^ q) (quantileCouplingMeasure n) :=
  (integral_densityCoupledSortedCost_rpow_le_explicit hρ hr hq hqr hmom n k one_pos).1

/-- Asymptotic max-edge moment bound: if $\int |x|^r\,\mathrm{d}\mu_\rho < \infty$,
$0 < q < r$, and $z_n > 0$ satisfies $n^{2/r} / z_n \to 0$, then eventually
$\mathbb{E}[\widehat{Y}_k^q] \le C z_n^q$ uniformly over $1 \le k \le n$. -/
theorem integral_densityCoupledSortedCost_rpow_le {ρ : ℝ → ℝ} (hρ : IsNonnegProbDensity ρ)
    {r q : ℝ} (hr : 0 < r) (hq : 0 < q) (hqr : q < r)
    (hmom : Integrable (fun x : ℝ ↦ |x| ^ r) (costMeasure ρ)) {z : ℕ → ℝ} (hz_pos : ∀ n, 0 < z n)
    (hz_omega : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ ((2 : ℝ) / r) / z n) atTop (𝓝 0)) :
    ∃ C > 0, ∀ᶠ n : ℕ in atTop, ∀ k ∈ Finset.Icc 1 n,
      Integrable (fun u ↦ (densityCoupledSortedCost ρ k u) ^ q) (quantileCouplingMeasure n) ∧
        ∫ u, (densityCoupledSortedCost ρ k u) ^ q ∂quantileCouplingMeasure n ≤ C * (z n) ^ q := by
  set M_r : ℝ := ∫ x, |x| ^ r ∂costMeasure ρ
  have hM_nn : 0 ≤ M_r := integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _
  let C : ℝ := 1 + (q / (r - q)) * M_r
  have hC : 0 < C := by have : 0 < r - q := sub_pos.mpr hqr; positivity
  have hratio_r : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ 2 / (z n) ^ r) atTop (𝓝 0) := by
    have hrpow := hz_omega.rpow_const (Or.inr hr.le)
    rw [Real.zero_rpow hr.ne'] at hrpow
    refine hrpow.congr' ((eventually_ge_atTop 0).mono fun n _ ↦ ?_)
    rw [Real.div_rpow (Real.rpow_nonneg (Nat.cast_nonneg n) _) (hz_pos n).le,
      ← Real.rpow_mul (Nat.cast_nonneg n), div_mul_cancel₀ _ hr.ne', Real.rpow_two]
  refine ⟨C, hC, ?_⟩
  filter_upwards [hratio_r.eventually (Iic_mem_nhds one_pos)] with n hn _ _
  obtain ⟨hint, hle⟩ :=
    integral_densityCoupledSortedCost_rpow_le_explicit hρ hr hq hqr hmom n _ (hz_pos n)
  refine ⟨hint, hle.trans ?_⟩
  have hpow_split : (z n) ^ (q - r) = (z n) ^ q / (z n) ^ r := by
    rw [sub_eq_add_neg, Real.rpow_add (hz_pos n), Real.rpow_neg (hz_pos n).le, div_eq_mul_inv]
  have hznq_nn : 0 ≤ (z n) ^ q := (Real.rpow_pos_of_pos (hz_pos n) q).le
  have hfac_nn : 0 ≤ q / (r - q) * M_r := mul_nonneg (div_nonneg hq.le (sub_pos.mpr hqr).le) hM_nn
  calc (z n) ^ q + (q / (r - q)) * (n : ℝ) ^ 2 * M_r * (z n) ^ (q - r)
      = (z n) ^ q + (q / (r - q)) * M_r * ((n : ℝ) ^ 2 / (z n) ^ r) * (z n) ^ q := by
        rw [hpow_split]; ring
    _ ≤ (z n) ^ q + (q / (r - q)) * M_r * 1 * (z n) ^ q := by gcongr
    _ = C * (z n) ^ q := by dsimp [C]; ring

/-- Integrability of the total coupled cost `densityCoupledTotalCost ρ` under $r > 1$ moment. -/
theorem integrable_densityCoupledTotalCost {ρ : ℝ → ℝ} (hρ : IsNonnegProbDensity ρ) {r : ℝ}
    (hr : 1 < r) (hmom : Integrable (fun x : ℝ ↦ |x| ^ r) (costMeasure ρ)) (n : ℕ) :
    Integrable (densityCoupledTotalCost ρ (n := n)) (quantileCouplingMeasure n) := by
  rw [show densityCoupledTotalCost ρ (n := n) =
      fun u ↦ ∑ k ∈ Finset.Icc 1 n, densityCoupledSortedCost ρ k u from funext fun u ↦ by
    rw [densityCoupledTotalCost_def, totalMatchingCost_def]
    exact Finset.sum_congr rfl fun k _ ↦ (densityCoupledSortedCost_def ρ k u).symm]
  exact integrable_finsetSum _ fun k _ ↦
    (integrable_densityCoupledSortedCost_rpow hρ (zero_lt_one.trans hr) one_pos hr hmom n k).congr
      ((ae_nonneg_densityCoupledSortedCost hρ k).mono fun _ _ ↦ Real.rpow_one _)

/-- Square-integrability (`MemLp · 2`) of `densityCoupledTotalCost ρ` under $r > 2$ moment. -/
theorem memLp_two_densityCoupledTotalCost {ρ : ℝ → ℝ} (hρ : IsNonnegProbDensity ρ) {r : ℝ}
    (hr : 2 < r) (hmom : Integrable (fun x : ℝ ↦ |x| ^ r) (costMeasure ρ)) (n : ℕ) :
    MemLp (densityCoupledTotalCost ρ (n := n)) 2 (quantileCouplingMeasure n) := by
  have hm : AEStronglyMeasurable (densityCoupledTotalCost ρ (n := n)) (quantileCouplingMeasure n) :=
    (measurable_densityCoupledTotalCost ρ n).aestronglyMeasurable
  rw [memLp_two_iff_integrable_sq hm]
  have hsq_bound : Integrable (fun u ↦
      (n : ℝ) * ∑ k ∈ Finset.Icc 1 n, (densityCoupledSortedCost ρ k u) ^ (2 : ℝ))
      (quantileCouplingMeasure n) :=
    Integrable.const_mul (integrable_finsetSum _ fun k _ ↦
      integrable_densityCoupledSortedCost_rpow hρ (by linarith) (by norm_num) hr hmom n k) _
  refine hsq_bound.mono' (hm.pow 2) (Filter.Eventually.of_forall fun u ↦ ?_)
  rw [densityCoupledTotalCost_def, totalMatchingCost_def, Real.norm_of_nonneg (sq_nonneg _),
    show ∑ k ∈ Finset.Icc 1 n, sortedMatchedCost (densityCoupledWeights ρ u) k =
      ∑ k ∈ Finset.Icc 1 n, densityCoupledSortedCost ρ k u from
      Finset.sum_congr rfl fun k _ ↦ (densityCoupledSortedCost_def ρ k u).symm]
  have hcs := sq_sum_le_card_mul_sum_sq (s := Finset.Icc 1 n)
    (f := fun k ↦ densityCoupledSortedCost ρ k u)
  rw [show ((Finset.Icc 1 n).card : ℝ) = (n : ℝ) by simp [Nat.card_Icc]] at hcs
  exact hcs.trans_eq (by congr 1; exact Finset.sum_congr rfl fun k _ ↦ (Real.rpow_two _).symm)

end Papers.arxiv_2510_22701
