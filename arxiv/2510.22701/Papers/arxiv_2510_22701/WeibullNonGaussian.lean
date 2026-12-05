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

public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Moments.Variance
public import Papers.arxiv_2510_22701.Defs
public import Papers.arxiv_2510_22701.InfExpSpace
public import TauCeti.Probability.Distributions.Weibull.Basic

import PaperLib.Probability.FunctionalLimit.L2Approx
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Probability.Moments.Basic
import Papers.arxiv_2510_22701.WeibullExpensiveVariance
import Papers.arxiv_2510_22701.WeibullTailVariance
import Papers.arxiv_2510_22701.WeibullVariance
import TauCeti.Probability.Distributions.Exponential.Basic

/-!
# Non-Gaussian Fluctuations in the Sub-Critical Weibull Regime

Formalization of the limiting random variable $\xi_d$, $L^2$ convergence of the
centered Weibull$(d)$ matching cost (Proposition 4.8), convergence of variances
(Proposition 4.1(i), `\label{LvarC}`(i)), stretched-exponential upper-tail lower bound
(Proposition 5.4), and non-Gaussian, non-stable distributional convergence
(Theorem 1.4) for $1 < d < 2$ under standard Lean axioms (`arXiv:2510.22701v2`).

## Main definitions

* `Papers.arxiv_2510_22701.xiLimit`: limiting random variable
  $\xi_d = \sum_{r=1}^\infty (T_r^{1/d} - \mathbb{E}[T_r^{1/d}])$ on `ExpInfSample`.
* `Papers.arxiv_2510_22701.tildeXi`: tail series
  $\tilde{\xi}_d = \sum_{r=2}^\infty (T_r^{1/d} - \mathbb{E}[T_r^{1/d}])$ independent of $E_1$.

## Main results

* `Papers.arxiv_2510_22701.variance_infTailSum_rpow_le`:
  $\mathrm{Var}(T_r^{1/d}) \le C r^{-1-2/d}$ for $d > 1$.
* `Papers.arxiv_2510_22701.tendsto_integral_sq_sub_infTotalWeibullCost_xiLimit`:
  Proposition 4.8, $L^2$ convergence of
  $C_{n,n}^{\mathrm{Wei}} - \mathbb{E}[C_{n,n}^{\mathrm{Wei}}]$ to $\xi_d$ for $1 < d < 2$.
* `Papers.arxiv_2510_22701.tendsto_variance_infTotalWeibullCost_lt_two`,
  `Papers.arxiv_2510_22701.tendsto_variance_totalMatchingCost_weibull_lt_two`:
  Proposition 4.1(i) (`\label{LvarC}`(i)).
* `Papers.arxiv_2510_22701.tail_lower_bound_xiLimit`: Proposition 5.4.
* `Papers.arxiv_2510_22701.not_isGaussian_xiLimit`,
  `Papers.arxiv_2510_22701.not_hasStableDistribution_xiLimit`,
  `Papers.arxiv_2510_22701.tendstoInDistribution_infTotalWeibullCost_sub_mean`,
  `Papers.arxiv_2510_22701.tendstoInDistribution_totalMatchingCost_sub_mean_weibull`,
  `Papers.arxiv_2510_22701.totalMatchingCost_nonGaussian_fluctuations_weibull`:
  Theorem 1.4.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2510_22701
open scoped Papers.arxiv_2510_22701

/-! ### Section 1: Limiting Series $\xi_d$ and $L^2$ Tail Convergence -/

private noncomputable def xiTerm (d : ℝ) (r : ℕ) (ω : ExpInfSample) : ℝ :=
  (infTailSum r ω) ^ (1 / d) - ∫ ω', (infTailSum r ω') ^ (1 / d) ∂expInfMeasure

private lemma measurable_xiTerm (d : ℝ) (r : ℕ) : Measurable (xiTerm d r) :=
  ((measurable_infTailSum r).pow_const (1 / d)).sub measurable_const

private lemma memLp_two_xiTerm {d : ℝ} (hd : 1 < d) (r : ℕ) :
    MemLp (xiTerm d r) 2 expInfMeasure :=
  (memLp_two_infTailSum_rpow hd r).sub (memLp_const _)

private lemma enorm_sq_eq_ofReal_sq (x : ℝ) : ‖x‖ₑ ^ (2 : ℝ) = ENNReal.ofReal (x ^ 2) := by
  rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by positivity),
    show (2 : ℝ) = (2 : ℕ) by norm_num, Real.rpow_natCast, sq_abs]

private lemma integral_xiTerm_sq (d : ℝ) (r : ℕ) :
    ∫ ω, (xiTerm d r ω) ^ 2 ∂expInfMeasure =
      Var[fun ω ↦ (infTailSum r ω) ^ (1 / d); expInfMeasure] := by
  have hm : AEMeasurable (fun ω ↦ (infTailSum r ω) ^ (1 / d)) expInfMeasure :=
    ((measurable_infTailSum r).pow_const (1 / d)).aemeasurable
  rw [variance_eq_integral hm]
  rfl

private lemma measurable_tsum_of_measurable {α : Type*} [MeasurableSpace α]
    {f : ℕ → α → ℝ} (hf : ∀ i, Measurable (f i)) :
    Measurable (fun x ↦ ∑' i : ℕ, f i x) := by
  let P : ℕ → α → ℝ := fun N x ↦ ∑ i ∈ Finset.range N, f i x
  let A : Set α := {x | Summable fun i ↦ f i x}
  have hA_m : MeasurableSet A := by
    rw [show A = ⋃ M : ℕ, ⋂ N : ℕ, {x | ∑ i ∈ Finset.range N, ‖f i x‖ ≤ (M : ℝ)} from by
      ext x; simp only [A, mem_ofPred_eq, mem_iUnion, mem_iInter]; rw [← summable_norm_iff]
      refine ⟨fun h ↦ ?_, fun ⟨M, hM⟩ ↦ summable_of_sum_range_le (fun _ ↦ norm_nonneg _) hM⟩
      obtain ⟨M, hM⟩ := exists_nat_ge (∑' i, ‖f i x‖)
      exact ⟨M, fun N ↦ (h.sum_le_tsum (Finset.range N) fun _ _ ↦ norm_nonneg _).trans hM⟩]
    exact MeasurableSet.iUnion fun M ↦ MeasurableSet.iInter fun N ↦ measurableSet_le
      (Finset.measurable_sum (Finset.range N) fun i _ ↦ (hf i).norm) measurable_const
  refine measurable_of_tendsto_metrizable (f := fun N ↦ A.indicator (P N))
    (fun N ↦ (Finset.measurable_sum (Finset.range N) fun i _ ↦ hf i).indicator hA_m)
    (tendsto_pi_nhds.mpr fun x ↦ ?_)
  by_cases hx : x ∈ A
  · exact (hx.hasSum.tendsto_sum_nat : Tendsto (fun N ↦ P N x) atTop (𝓝 (∑' i, f i x))).congr
      fun N ↦ (Set.indicator_of_mem hx (P N)).symm
  · rw [tsum_eq_zero_of_not_summable hx]
    exact tendsto_const_nhds.congr fun N ↦ (Set.indicator_of_notMem hx (P N)).symm

/-- Limiting centered tail series $\xi_d = \sum_{r=1}^\infty (T_r^{1/d} - \mathbb{E}[T_r^{1/d}])$
on `ExpInfSample`. -/
noncomputable def xiLimit (d : ℝ) (ω : ExpInfSample) : ℝ :=
  ∑' r : ℕ, ((infTailSum (r + 1) ω) ^ (1 / d) -
    ∫ ω', (infTailSum (r + 1) ω') ^ (1 / d) ∂expInfMeasure)

theorem xiLimit_def (d : ℝ) :
    xiLimit d = fun ω ↦ ∑' r : ℕ, ((infTailSum (r + 1) ω) ^ (1 / d) -
      ∫ ω', (infTailSum (r + 1) ω') ^ (1 / d) ∂expInfMeasure) := by rfl

private lemma xiLimit_eq_tsum_xiTerm (d : ℝ) (ω : ExpInfSample) :
    xiLimit d ω = ∑' r : ℕ, xiTerm d (r + 1) ω := rfl

/-- Measurability of `xiLimit d`. -/
theorem measurable_xiLimit (d : ℝ) : Measurable (xiLimit d) :=
  measurable_tsum_of_measurable fun r ↦ measurable_xiTerm d (r + 1)

/-- Almost-everywhere measurability of `xiLimit d`. -/
theorem aemeasurable_xiLimit (d : ℝ) : AEMeasurable (xiLimit d) expInfMeasure :=
  (measurable_xiLimit d).aemeasurable

/-- Variance decay $\mathrm{Var}(T_r^{1/d}) \le C r^{-1 - 2/d}$ for $d > 1$ and $r \ge 1$. -/
theorem variance_infTailSum_rpow_le {d : ℝ} (hd1 : 1 < d) :
    ∃ C > 0, ∀ r : ℕ, 1 ≤ r →
      Var[fun ω ↦ (infTailSum r ω) ^ (1 / d); expInfMeasure] ≤ C * (r : ℝ) ^ (-1 - 2 / d) := by
  obtain ⟨C, hC_pos, hC⟩ := variance_weibullMatchedCost_le hd1
  refine ⟨C, hC_pos, fun r hr1 ↦ ?_⟩
  refine le_of_tendsto (tendsto_variance_infPartialTailSum_rpow hd1 r) ?_
  filter_upwards [eventually_ge_atTop (3 * r)] with n hn
  rw [(identDistrib_infPartialTailSum_rpow_weibullMatchedCost hr1 (by omega : r ≤ n) d).variance_eq]
  exact hC n r hr1 hn

private lemma rpow_sub_one_le_mvt_neg {q : ℝ} (hq_neg : q < 0) {j : ℕ} (hj : 1 ≤ j) :
    ((j + 1 : ℕ) : ℝ) ^ (q - 1) ≤
      -(1 / q) * (j : ℝ) ^ q - (-(1 / q) * ((j + 1 : ℕ) : ℝ) ^ q) := by
  have hj_pos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr hj
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun u : ℝ ↦ u ^ q) _
    (by exact_mod_cast Nat.lt_succ_self j : (j : ℝ) < ((j + 1 : ℕ) : ℝ))
    (fun x hx ↦ (Real.continuousAt_rpow_const x q
      (Or.inl (lt_of_lt_of_le hj_pos hx.1).ne')).continuousWithinAt)
    (fun x hx ↦ Real.hasDerivAt_rpow_const (Or.inl (lt_trans hj_pos hx.1).ne'))
  rw [show ((j + 1 : ℕ) : ℝ) - (j : ℝ) = 1 by push_cast; ring, div_one] at hslope
  calc ((j + 1 : ℕ) : ℝ) ^ (q - 1) ≤ c ^ (q - 1) :=
        Real.rpow_le_rpow_of_nonpos (lt_trans hj_pos hc.1) hc.2.le (by linarith)
    _ = (1 / q) * (q * c ^ (q - 1)) := by field_simp [hq_neg.ne]
    _ = -(1 / q) * (j : ℝ) ^ q - (-(1 / q) * ((j + 1 : ℕ) : ℝ) ^ q) := by rw [hslope]; ring

private lemma sum_Ico_succ_rpow_le {d : ℝ} (hd1 : 1 < d) (hd2 : d < 2) {a : ℕ} (ha : 1 ≤ a)
    (b : ℕ) :
    ∑ j ∈ Finset.Ico a b, ((j + 1 : ℕ) : ℝ) ^ (-1 / 2 - 1 / d) ≤
      (1 / (1 / d - 1 / 2)) * (a : ℝ) ^ (1 / 2 - 1 / d) := by
  have hd0 : 0 < d := by linarith
  let q : ℝ := 1 / 2 - 1 / d
  have hq_neg : q < 0 := by dsimp [q]; linarith [one_div_lt_one_div_of_lt hd0 hd2]
  have hneg : -(1 / q) = 1 / (1 / d - 1 / 2) := by
    have hne : 1 / d - 1 / 2 ≠ 0 := sub_ne_zero.mpr (one_div_lt_one_div_of_lt hd0 hd2).ne'
    have hd_sub : d - 2 ≠ 0 := by linarith
    dsimp [q]; field_simp [hne, hd0.ne', hd_sub]; ring
  rcases le_or_gt b a with hba | hab
  · rw [Finset.Ico_eq_empty_of_le hba, Finset.sum_empty, ← hneg]
    exact mul_nonneg (neg_nonneg.mpr (div_nonpos_of_nonneg_of_nonpos zero_le_one hq_neg.le))
      (Real.rpow_nonneg (Nat.cast_nonneg a) _)
  · have hsum_le : ∑ j ∈ Finset.Ico a b, ((j + 1 : ℕ) : ℝ) ^ (q - 1) ≤
        ∑ j ∈ Finset.Ico a b, (-(1 / q) * (j : ℝ) ^ q - (-(1 / q) * ((j + 1 : ℕ) : ℝ) ^ q)) :=
      Finset.sum_le_sum fun j hj ↦
        rpow_sub_one_le_mvt_neg hq_neg (ha.trans (Finset.mem_Ico.mp hj).1)
    have htele : ∑ j ∈ Finset.Ico a b,
        (-(1 / q) * (j : ℝ) ^ q - (-(1 / q) * ((j + 1 : ℕ) : ℝ) ^ q)) =
        -(1 / q) * (a : ℝ) ^ q - (-(1 / q) * (b : ℝ) ^ q) := by
      have hind : ∀ k : ℕ, a ≤ k →
          ∑ j ∈ Finset.Ico a k,
            (-(1 / q) * (j : ℝ) ^ q - (-(1 / q) * ((j + 1 : ℕ) : ℝ) ^ q)) =
            -(1 / q) * (a : ℝ) ^ q - (-(1 / q) * (k : ℝ) ^ q) := by
        intro k hk
        induction k, hk using Nat.le_induction with
        | base => simp
        | succ k hk ih => rw [Finset.sum_Ico_succ_top hk, ih]; ring
      exact hind b hab.le
    rw [show (-1 / 2 - 1 / d : ℝ) = q - 1 by dsimp [q]; ring]
    refine hsum_le.trans (htele.le.trans ?_)
    have hnn : 0 ≤ -(1 / q) * (b : ℝ) ^ q := mul_nonneg
      (neg_nonneg.mpr (div_nonpos_of_nonneg_of_nonpos zero_le_one hq_neg.le))
      (Real.rpow_nonneg (Nat.cast_nonneg b) _)
    rw [← hneg]; linarith

private lemma eLpNorm_xiTerm_le {d : ℝ} (hd : 1 < d) {C : ℝ} (hC : 0 < C)
    (hvar : ∀ r : ℕ, 1 ≤ r →
      Var[fun ω ↦ (infTailSum r ω) ^ (1 / d); expInfMeasure] ≤ C * (r : ℝ) ^ (-1 - 2 / d))
    {r : ℕ} (hr : 1 ≤ r) :
    eLpNorm (xiTerm d r) 2 expInfMeasure ≤
      ENNReal.ofReal (Real.sqrt C * (r : ℝ) ^ (-1 / 2 - 1 / d)) := by
  have hm : MemLp (xiTerm d r) 2 expInfMeasure := memLp_two_xiTerm hd r
  have hlint : ∫⁻ ω, ‖xiTerm d r ω‖ₑ ^ (2 : ℝ) ∂expInfMeasure =
      ENNReal.ofReal (Var[fun ω ↦ (infTailSum r ω) ^ (1 / d); expInfMeasure]) := by
    rw [← integral_xiTerm_sq d r, ofReal_integral_eq_lintegral_ofReal hm.integrable_sq
      (ae_of_all _ fun _ ↦ sq_nonneg _)]
    refine lintegral_congr_ae (ae_of_all _ fun ω ↦ enorm_sq_eq_ofReal_sq (xiTerm d r ω))
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
    hm.aestronglyMeasurable]
  simp only [ENNReal.toReal_ofNat]
  rw [hlint]
  calc (ENNReal.ofReal Var[fun ω ↦ (infTailSum r ω) ^ (1 / d); expInfMeasure]) ^ (1 / 2 : ℝ)
      ≤ (ENNReal.ofReal (C * (r : ℝ) ^ (-1 - 2 / d))) ^ (1 / 2 : ℝ) :=
        ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal (hvar r hr)) (by positivity)
    _ = ENNReal.ofReal ((C * (r : ℝ) ^ (-1 - 2 / d)) ^ (1 / 2 : ℝ)) :=
        ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity)
    _ = ENNReal.ofReal (Real.sqrt C * (r : ℝ) ^ (-1 / 2 - 1 / d)) := by
        congr 1
        rw [Real.mul_rpow hC.le (Real.rpow_nonneg (Nat.cast_nonneg r) _), ← Real.sqrt_eq_rpow,
          ← Real.rpow_mul (Nat.cast_nonneg r)]
        congr 2; ring

private lemma integral_abs_le_sqrt_integral_sq {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {f : Ω → ℝ} (hf : MemLp f 2 P) :
    ∫ ω, |f ω| ∂P ≤ Real.sqrt (∫ ω, (f ω) ^ 2 ∂P) := by
  have hf1 : Integrable (fun ω ↦ |f ω|) P := (hf.integrable one_le_two).norm
  have hf2 : Integrable (fun ω ↦ (f ω) ^ 2) P := hf.integrable_sq
  have hsq_nn : 0 ≤ ∫ ω, (f ω) ^ 2 ∂P := integral_nonneg fun _ ↦ sq_nonneg _
  rcases eq_or_lt_of_le hsq_nn with h0 | hpos
  · have hae : ∀ᵐ ω ∂P, (f ω) ^ 2 = 0 :=
      (integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) hf2).mp h0.symm
    have h1 : ∫ ω, |f ω| ∂P = 0 :=
      integral_eq_zero_of_ae (hae.mono fun ω hω ↦ by simp [sq_eq_zero_iff.mp hω])
    rw [h1, ← h0, Real.sqrt_zero]
  · let s : ℝ := Real.sqrt (∫ ω, (f ω) ^ 2 ∂P)
    have hs : 0 < s := Real.sqrt_pos.mpr hpos
    have hle : ∫ ω, 2 * s * |f ω| ∂P ≤ ∫ ω, ((f ω) ^ 2 + s ^ 2) ∂P :=
      integral_mono (hf1.const_mul (2 * s)) (hf2.add (integrable_const _)) fun ω ↦ by
        nlinarith [sq_nonneg (|f ω| - s), sq_abs (f ω)]
    rw [integral_const_mul, integral_add hf2 (integrable_const _), integral_const, probReal_univ,
      smul_eq_mul, one_mul, show s ^ 2 = ∫ ω, (f ω) ^ 2 ∂P from Real.sq_sqrt hsq_nn] at hle
    have hle2 : 2 * s * ∫ ω, |f ω| ∂P ≤ 2 * s * s := by
      have hs2 : s ^ 2 = ∫ ω, (f ω) ^ 2 ∂P := Real.sq_sqrt hsq_nn
      linarith
    exact le_of_mul_le_mul_left hle2 (by positivity)

private lemma summable_integral_abs_xiTerm {d : ℝ} (hd1 : 1 < d) (hd2 : d < 2) :
    Summable (fun r : ℕ ↦ ∫ ω, |xiTerm d (r + 1) ω| ∂expInfMeasure) := by
  have hd0 : 0 < d := by linarith
  obtain ⟨C, hC_pos, hvar⟩ := variance_infTailSum_rpow_le hd1
  have hp_lt : -1 / 2 - 1 / d < -1 := by linarith [one_div_lt_one_div_of_lt hd0 hd2]
  have hsum_nat : Summable (fun r : ℕ ↦ (r : ℝ) ^ (-1 / 2 - 1 / d)) :=
    Real.summable_nat_rpow.mpr hp_lt
  have hsum_dom : Summable (fun r : ℕ ↦ Real.sqrt C * ((r + 1 : ℕ) : ℝ) ^ (-1 / 2 - 1 / d)) :=
    ((summable_nat_add_iff 1).mpr hsum_nat).mul_left (Real.sqrt C)
  refine hsum_dom.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ abs_nonneg _) fun r ↦ ?_
  calc ∫ ω, |xiTerm d (r + 1) ω| ∂expInfMeasure
      ≤ Real.sqrt (∫ ω, (xiTerm d (r + 1) ω) ^ 2 ∂expInfMeasure) :=
        integral_abs_le_sqrt_integral_sq (memLp_two_xiTerm hd1 (r + 1))
    _ = Real.sqrt (Var[fun ω ↦ (infTailSum (r + 1) ω) ^ (1 / d); expInfMeasure]) := by
        rw [integral_xiTerm_sq d (r + 1)]
    _ ≤ Real.sqrt (C * ((r + 1 : ℕ) : ℝ) ^ (-1 - 2 / d)) :=
      Real.sqrt_le_sqrt (hvar (r + 1) (by omega))
    _ = Real.sqrt C * ((r + 1 : ℕ) : ℝ) ^ (-1 / 2 - 1 / d) := by
        rw [Real.sqrt_mul hC_pos.le, Real.sqrt_eq_rpow (((r + 1 : ℕ) : ℝ) ^ (-1 - 2 / d)),
          ← Real.rpow_mul (Nat.cast_nonneg _)]
        congr 2; ring

/-- Almost-sure summability of the series defining `xiLimit d` when $1 < d < 2$. -/
theorem ae_summable_xiLimit_terms {d : ℝ} (hd1 : 1 < d) (hd2 : d < 2) :
    ∀ᵐ ω ∂expInfMeasure, Summable (fun r : ℕ ↦
      (infTailSum (r + 1) ω) ^ (1 / d) -
        ∫ ω', (infTailSum (r + 1) ω') ^ (1 / d) ∂expInfMeasure) := by
  have hsum_int := summable_integral_abs_xiTerm hd1 hd2
  have hm (r : ℕ) : Measurable (fun ω ↦ ‖xiTerm d (r + 1) ω‖ₑ) :=
    (measurable_xiTerm d (r + 1)).eNorm
  have hsum_m : Measurable (fun ω ↦ ∑' r : ℕ, ‖xiTerm d (r + 1) ω‖ₑ) := by
    simp_rw [ENNReal.tsum_eq_iSup_nat]
    exact Measurable.iSup fun k ↦ Finset.measurable_sum _ fun r _ ↦ hm r
  have hlint : ∫⁻ ω, ∑' r : ℕ, ‖xiTerm d (r + 1) ω‖ₑ ∂expInfMeasure < ∞ := by
    rw [lintegral_tsum fun r ↦ (hm r).aemeasurable]
    have heq : (fun r : ℕ ↦ ∫⁻ ω, ‖xiTerm d (r + 1) ω‖ₑ ∂expInfMeasure) =
        fun r : ℕ ↦ ENNReal.ofReal (∫ ω, |xiTerm d (r + 1) ω| ∂expInfMeasure) := by
      funext r
      rw [show (fun ω ↦ ‖xiTerm d (r + 1) ω‖ₑ) = fun ω ↦ ENNReal.ofReal ‖xiTerm d (r + 1) ω‖ from
          funext fun _ ↦ Real.eNorm_eq_ofReal_abs _,
        ← ofReal_integral_eq_lintegral_ofReal
          ((memLp_two_xiTerm hd1 (r + 1)).integrable one_le_two).norm
          (ae_of_all _ fun _ ↦ norm_nonneg _)]
      simp only [Real.norm_eq_abs]
    rw [heq, ← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ integral_nonneg fun _ ↦ abs_nonneg _)
      hsum_int]
    exact ENNReal.ofReal_lt_top
  filter_upwards [ae_lt_top hsum_m hlint.ne] with ω hlt
  change Summable fun r : ℕ ↦ xiTerm d (r + 1) ω
  rw [← summable_norm_iff]
  let a : ℕ → ℝ≥0 := fun r ↦ ⟨|xiTerm d (r + 1) ω|, abs_nonneg _⟩
  have ha_eq : (fun r : ℕ ↦ (a r : ℝ≥0∞)) = fun r ↦ ‖xiTerm d (r + 1) ω‖ₑ := funext fun r ↦ by
    rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_eq_coe_nnreal (abs_nonneg _)]
    rfl
  have hsum_a : Summable a := ENNReal.tsum_coe_ne_top_iff_summable.mp (ha_eq ▸ hlt.ne)
  exact (NNReal.summable_coe.mpr hsum_a).congr fun r ↦ by rw [Real.norm_eq_abs]; rfl

private lemma lintegral_tailPartialSum_sq_le (d : ℝ) (n₀ M : ℕ) {B : ℝ} (hB_nn : 0 ≤ B)
    (hB : ∑ j ∈ Finset.Ico n₀ M, eLpNorm (xiTerm d (j + 1)) 2 expInfMeasure ≤ ENNReal.ofReal B) :
    ∫⁻ ω, ‖∑ j ∈ Finset.Ico n₀ M, xiTerm d (j + 1) ω‖ₑ ^ (2 : ℝ) ∂expInfMeasure ≤
      ENNReal.ofReal (B ^ 2) := by
  let G : ExpInfSample → ℝ := fun ω ↦ ∑ j ∈ Finset.Ico n₀ M, xiTerm d (j + 1) ω
  have hG_m : Measurable G := Finset.measurable_sum _ fun j _ ↦ measurable_xiTerm d (j + 1)
  have hG_eq : G = ∑ j ∈ Finset.Ico n₀ M, xiTerm d (j + 1) := by funext ω; simp [G]
  have hnorm : eLpNorm G 2 expInfMeasure ≤ ENNReal.ofReal B :=
    (hG_eq ▸ eLpNorm_sum_le (μ := expInfMeasure) (f := fun j ↦ xiTerm d (j + 1))
      (s := Finset.Ico n₀ M) (p := 2) (by norm_num)).trans hB
  rw [show (fun ω ↦ ‖∑ j ∈ Finset.Ico n₀ M, xiTerm d (j + 1) ω‖ₑ ^ (2 : ℝ)) =
      fun ω ↦ ‖G ω‖ₑ ^ (2 : ℝ) from rfl,
    lintegral_rpow_eNorm_eq_rpow_eLpNorm' two_pos,
    show eLpNorm' G 2 expInfMeasure = eLpNorm G 2 expInfMeasure by
      simpa using (eLpNorm_eq_eLpNorm' two_ne_zero ENNReal.ofNat_ne_top
        hG_m.aestronglyMeasurable).symm]
  calc (eLpNorm G 2 expInfMeasure) ^ (2 : ℝ)
      ≤ (ENNReal.ofReal B) ^ (2 : ℝ) := ENNReal.rpow_le_rpow hnorm (by positivity)
    _ = ENNReal.ofReal (B ^ 2) := by
        rw [ENNReal.ofReal_rpow_of_nonneg hB_nn (by positivity),
          show (2 : ℝ) = (2 : ℕ) by norm_num, Real.rpow_natCast]

private lemma xiLimit_sub_sum_memLp_and_sq_le {d : ℝ} (hd1 : 1 < d) (hd2 : d < 2) :
    ∃ C₃ > 0, ∀ n₀ : ℕ, 1 ≤ n₀ →
      MemLp (fun ω ↦ xiLimit d ω - ∑ r ∈ Finset.Icc 1 n₀, xiTerm d r ω) 2 expInfMeasure ∧
        ∫ ω, (xiLimit d ω - ∑ r ∈ Finset.Icc 1 n₀, xiTerm d r ω) ^ 2 ∂expInfMeasure ≤
          C₃ * (n₀ : ℝ) ^ (1 - 2 / d) := by
  have hd0 : 0 < d := by linarith
  obtain ⟨C, hC_pos, hvar⟩ := variance_infTailSum_rpow_le hd1
  let K : ℝ := Real.sqrt C * (1 / (1 / d - 1 / 2))
  have hK_pos : 0 < K := mul_pos (Real.sqrt_pos.mpr hC_pos)
    (one_div_pos.mpr (by linarith [one_div_lt_one_div_of_lt hd0 hd2]))
  refine ⟨K ^ 2, by positivity, fun n₀ hn₀ ↦ ?_⟩
  let B : ℝ := K * (n₀ : ℝ) ^ (1 / 2 - 1 / d)
  have hB_nn : 0 ≤ B := mul_nonneg hK_pos.le (Real.rpow_nonneg (Nat.cast_nonneg n₀) _)
  let H : ExpInfSample → ℝ := fun ω ↦ xiLimit d ω - ∑ r ∈ Finset.Icc 1 n₀, xiTerm d r ω
  have hH_m : Measurable H :=
    (measurable_xiLimit d).sub (Finset.measurable_sum _ fun r _ ↦ measurable_xiTerm d r)
  have hfatou : ∫⁻ ω, ‖H ω‖ₑ ^ (2 : ℝ) ∂expInfMeasure ≤ ENNReal.ofReal (B ^ 2) := by
    have hpt : ∀ᵐ ω ∂expInfMeasure,
        Tendsto (fun M : ℕ ↦ ‖∑ j ∈ Finset.Ico n₀ M, xiTerm d (j + 1) ω‖ₑ ^ (2 : ℝ))
          atTop (𝓝 (‖H ω‖ₑ ^ (2 : ℝ))) := by
      filter_upwards [ae_summable_xiLimit_terms hd1 hd2] with ω hsum
      refine (ENNReal.continuous_rpow_const.tendsto _).comp
        (continuous_eNorm.continuousAt.tendsto.comp ?_)
      have hIcc : ∑ r ∈ Finset.Icc 1 n₀, xiTerm d r ω =
          ∑ j ∈ Finset.range n₀, xiTerm d (j + 1) ω := by
        refine Finset.sum_bij (fun r _ ↦ r - 1)
          (fun r hr ↦ Finset.mem_range.mpr (by rw [Finset.mem_Icc] at hr; omega))
          (fun r₁ h₁ r₂ h₂ h ↦ by rw [Finset.mem_Icc] at h₁ h₂; omega)
          (fun j hj ↦ ⟨j + 1, Finset.mem_Icc.mpr ⟨by omega, Finset.mem_range.mp hj⟩, by omega⟩)
          fun r hr ↦ by rw [Finset.mem_Icc] at hr; congr 1; omega
      have hsub : Tendsto (fun M : ℕ ↦
          (∑ j ∈ Finset.range M, xiTerm d (j + 1) ω) -
            ∑ j ∈ Finset.range n₀, xiTerm d (j + 1) ω) atTop (𝓝 (H ω)) := by
        rw [show H ω = (∑' r : ℕ, xiTerm d (r + 1) ω) -
            ∑ j ∈ Finset.range n₀, xiTerm d (j + 1) ω from by
          simp only [H, xiLimit_eq_tsum_xiTerm, hIcc]]
        exact hsum.hasSum.tendsto_sum_nat.sub tendsto_const_nhds
      refine hsub.congr' ?_
      filter_upwards [eventually_ge_atTop n₀] with M hM
      rw [← Finset.sum_range_add_sum_Ico _ hM, add_sub_cancel_left]
    have hM_bound (M : ℕ) :
        ∫⁻ ω, ‖∑ j ∈ Finset.Ico n₀ M, xiTerm d (j + 1) ω‖ₑ ^ (2 : ℝ) ∂expInfMeasure ≤
          ENNReal.ofReal (B ^ 2) := by
      refine lintegral_tailPartialSum_sq_le d n₀ M hB_nn ?_
      have hterm : ∀ j ∈ Finset.Ico n₀ M, eLpNorm (xiTerm d (j + 1)) 2 expInfMeasure ≤
          ENNReal.ofReal (Real.sqrt C * ((j + 1 : ℕ) : ℝ) ^ (-1 / 2 - 1 / d)) :=
        fun j _ ↦ eLpNorm_xiTerm_le hd1 hC_pos hvar (by omega)
      refine (Finset.sum_le_sum hterm).trans ?_
      rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ by positivity, ← Finset.mul_sum]
      exact ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_left
        (sum_Ico_succ_rpow_le hd1 hd2 hn₀ M) (Real.sqrt_nonneg C)).trans_eq (by dsimp [B, K]; ring))
    exact (lintegral_congr_ae (hpt.mono fun _ h ↦ h.liminf_eq.symm)).trans_le
      ((lintegral_liminf_le fun M ↦ (Finset.measurable_sum _ fun j _ ↦
        measurable_xiTerm d (j + 1)).eNorm.pow_const _).trans
        (Filter.liminf_le_of_frequently_le (Filter.Frequently.of_forall hM_bound)))
  have hH_mem : MemLp H 2 expInfMeasure := by
    rw [memLp_iff, eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top two_ne_zero ENNReal.ofNat_ne_top
      hH_m.aestronglyMeasurable]
    simpa only [ENNReal.toReal_ofNat] using hfatou.trans_lt ENNReal.ofReal_lt_top
  have hB_sq : B ^ 2 = K ^ 2 * (n₀ : ℝ) ^ (1 - 2 / d) := by
    dsimp [B]; rw [mul_pow, ← Real.rpow_natCast ((n₀ : ℝ) ^ (1 / 2 - 1 / d)) 2,
      ← Real.rpow_mul (Nat.cast_nonneg n₀)]
    congr 2; ring
  have hreal : ENNReal.ofReal (∫ ω, (H ω) ^ 2 ∂expInfMeasure) ≤ ENNReal.ofReal (B ^ 2) := by
    rw [ofReal_integral_eq_lintegral_ofReal hH_mem.integrable_sq (ae_of_all _ fun _ ↦ sq_nonneg _)]
    exact (lintegral_congr_ae (ae_of_all _ fun ω ↦ enorm_sq_eq_ofReal_sq (H ω))).symm.trans_le
      hfatou
  rw [hB_sq] at hreal
  exact ⟨hH_mem, (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hreal⟩

/-- Tail $L^2$ error bound (`eq:Q3`): for $1 < d < 2$, there exists $C_3 > 0$ such that for all
$n_0 \ge 1$,
$\mathbb{E}[(\xi_d - \sum_{r=1}^{n_0}(T_r^{1/d} - \mathbb{E}[T_r^{1/d}]))^2] \le C_3 n_0^{1 -
  2/d}$. -/
theorem integral_sq_xiLimit_sub_sum_le {d : ℝ} (hd1 : 1 < d) (hd2 : d < 2) :
    ∃ C₃ > 0, ∀ n₀ : ℕ, 1 ≤ n₀ →
      ∫ ω, (xiLimit d ω - ∑ r ∈ Finset.Icc 1 n₀,
          ((infTailSum r ω) ^ (1 / d) -
            ∫ ω', (infTailSum r ω') ^ (1 / d) ∂expInfMeasure)) ^ 2 ∂expInfMeasure ≤
        C₃ * (n₀ : ℝ) ^ (1 - 2 / d) :=
  let ⟨C₃, hC₃, h⟩ := xiLimit_sub_sum_memLp_and_sq_le hd1 hd2
  ⟨C₃, hC₃, fun n₀ hn₀ ↦ (h n₀ hn₀).2⟩

/-- Square-integrability $\mathbb{E}[\xi_d^2] < \infty$ when $1 < d < 2$. -/
theorem memLp_two_xiLimit {d : ℝ} (hd1 : 1 < d) (hd2 : d < 2) :
    MemLp (xiLimit d) 2 expInfMeasure := by
  obtain ⟨_, _, h⟩ := xiLimit_sub_sum_memLp_and_sq_le hd1 hd2
  have h1 := (h 1 le_rfl).1
  have hsum : (fun ω ↦ xiLimit d ω - ∑ r ∈ Finset.Icc 1 1, xiTerm d r ω) + xiTerm d 1 =
      xiLimit d := by
    funext ω; simp
  rw [← hsum]
  exact h1.add (memLp_two_xiTerm hd1 1)

/-- Zero expectation $\mathbb{E}[\xi_d] = 0$ when $1 < d < 2$. -/
theorem integral_xiLimit_eq_zero {d : ℝ} (hd1 : 1 < d) (hd2 : d < 2) :
    ∫ ω, xiLimit d ω ∂expInfMeasure = 0 := by
  have hsum_int := summable_integral_abs_xiTerm hd1 hd2
  have hint : ∀ r : ℕ, Integrable (xiTerm d (r + 1)) expInfMeasure :=
    fun r ↦ (memLp_two_xiTerm hd1 (r + 1)).integrable one_le_two
  have hsum_norm : Summable (fun r : ℕ ↦ ∫ ω, ‖xiTerm d (r + 1) ω‖ ∂expInfMeasure) := by
    simpa only [Real.norm_eq_abs] using hsum_int
  simp_rw [xiLimit_eq_tsum_xiTerm]
  rw [← integral_tsum_of_summable_integral_norm hint hsum_norm]
  have hterm0 : ∀ r : ℕ, ∫ ω, xiTerm d (r + 1) ω ∂expInfMeasure = 0 := fun r ↦ by
    have hint_rpow : Integrable (fun ω ↦ (infTailSum (r + 1) ω) ^ (1 / d)) expInfMeasure :=
      (memLp_two_infTailSum_rpow hd1 (r + 1)).integrable one_le_two
    dsimp only [xiTerm]
    rw [integral_sub hint_rpow (integrable_const _), integral_const, probReal_univ,
      smul_eq_mul, one_mul, sub_self]
  simp_rw [hterm0, tsum_zero]

/-! ### Section 2: $L^2$ Convergence and Variance Limit (`\label{LvarC}`(i)) -/

private lemma memLp_two_infPartialTailSum_rpow {d : ℝ} (hd : 1 < d) (n r : ℕ) :
    MemLp (fun ω ↦ (infPartialTailSum n r ω) ^ (1 / d)) 2 expInfMeasure := by
  refine (memLp_two_infTailSum_rpow hd r).mono'
    ((measurable_infPartialTailSum n r).pow_const _).aestronglyMeasurable ?_
  filter_upwards [ae_nonneg_infPartialTailSum n r, ae_infPartialTailSum_le_infTailSum n r]
    with ω hS0 hST
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hS0 _)]
  exact Real.rpow_le_rpow hS0 hST (by positivity)

private lemma memLp_two_infTotalWeibullCost {d : ℝ} (hd : 1 < d) (n : ℕ) :
    MemLp (infTotalWeibullCost d n) 2 expInfMeasure := by
  rw [infTotalWeibullCost_def]
  exact memLp_finsetSum _ fun r _ ↦ memLp_two_infPartialTailSum_rpow hd n r

private lemma tendsto_finset_sum_zero_local {ι : Type*} (s : Finset ι)
    {f : ι → ℕ → ℝ} (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ ↦ ∑ i ∈ s, f i n) atTop (𝓝 0) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    simpa only [add_zero] using (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma variance_fun_sum_le_sq_sum_sqrt_prob {Ω ι : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (s : Finset ι) {Z : ι → Ω → ℝ}
    (hZ : ∀ i ∈ s, MemLp (Z i) 2 μ) :
    Var[fun ω ↦ ∑ i ∈ s, Z i ω; μ] ≤ (∑ i ∈ s, Real.sqrt (Var[Z i; μ])) ^ 2 := by
  let Zc : ι → Ω → ℝ := fun i ω ↦ Z i ω - ∫ ω', Z i ω' ∂μ
  have hsum_mem : MemLp (fun ω ↦ ∑ i ∈ s, Z i ω) 2 μ := memLp_finsetSum s hZ
  have hZc_sum : (∑ i ∈ s, Zc i) = fun ω ↦ (∑ i ∈ s, Z i ω) - ∫ ω', (∑ i ∈ s, Z i ω') ∂μ := by
    funext ω
    simp only [Finset.sum_apply, Zc]
    rw [integral_finsetSum s fun i hi ↦ (hZ i hi).integrable one_le_two, Finset.sum_sub_distrib]
  have heLp_eq : ∀ {f : Ω → ℝ}, MemLp f 2 μ →
      (eLpNorm (fun ω ↦ f ω - ∫ ω', f ω' ∂μ) 2 μ) ^ (2 : ℝ) = ENNReal.ofReal (Var[f; μ]) := by
    intro f hf
    have hfc : MemLp (fun ω ↦ f ω - ∫ ω', f ω' ∂μ) 2 μ := hf.sub (memLp_const _)
    rw [variance_eq_integral hf.aemeasurable,
      show eLpNorm (fun ω ↦ f ω - ∫ ω', f ω' ∂μ) 2 μ =
        eLpNorm' (fun ω ↦ f ω - ∫ ω', f ω' ∂μ) 2 μ by
        simpa using eLpNorm_eq_eLpNorm' two_ne_zero ENNReal.ofNat_ne_top hfc.aestronglyMeasurable,
      ← lintegral_rpow_eNorm_eq_rpow_eLpNorm' two_pos,
      ofReal_integral_eq_lintegral_ofReal hfc.integrable_sq (ae_of_all _ fun _ ↦ sq_nonneg _)]
    exact lintegral_congr_ae (ae_of_all _ fun ω ↦ enorm_sq_eq_ofReal_sq (f ω - ∫ ω', f ω' ∂μ))
  have hnorm_le : eLpNorm (∑ i ∈ s, Zc i) 2 μ ≤
      ∑ i ∈ s, ENNReal.ofReal (Real.sqrt (Var[Z i; μ])) := by
    refine (eLpNorm_sum_le (μ := μ) (f := Zc) (s := s) (p := 2) (by norm_num)).trans
      (Finset.sum_le_sum fun i hi ↦ ?_)
    have h_eLp : eLpNorm (Zc i) 2 μ = ENNReal.ofReal (Real.sqrt (Var[Z i; μ])) := by
      have hr : ((eLpNorm (Zc i) 2 μ) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) = eLpNorm (Zc i) 2 μ := by
        rw [← ENNReal.rpow_mul]; norm_num
      rw [← hr, heLp_eq (hZ i hi), ENNReal.ofReal_rpow_of_nonneg (variance_nonneg _ _)
        (by positivity), ← Real.sqrt_eq_rpow]
    exact h_eLp.le
  rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ Real.sqrt_nonneg _] at hnorm_le
  have hsq : ENNReal.ofReal (Var[fun ω ↦ ∑ i ∈ s, Z i ω; μ]) ≤
      ENNReal.ofReal ((∑ i ∈ s, Real.sqrt (Var[Z i; μ])) ^ 2) := by
    rw [← heLp_eq hsum_mem, ← hZc_sum,
      ← Real.rpow_natCast (∑ i ∈ s, Real.sqrt (Var[Z i; μ])) 2,
      ← ENNReal.ofReal_rpow_of_nonneg (Finset.sum_nonneg fun _ _ ↦ Real.sqrt_nonneg _)
        (by positivity)]
    exact ENNReal.rpow_le_rpow hnorm_le (by positivity)
  exact (ENNReal.ofReal_le_ofReal_iff (sq_nonneg _)).mp hsq

private lemma tendsto_integral_sq_Q1 {d : ℝ} (hd1 : 1 < d) (n₀ : ℕ) :
    Tendsto (fun n : ℕ ↦
      ∫ ω, (∑ r ∈ Finset.Icc 1 n₀,
        (((infPartialTailSum n r ω) ^ (1 / d) - (infTailSum r ω) ^ (1 / d)) -
          ∫ ω', ((infPartialTailSum n r ω') ^ (1 / d) -
            (infTailSum r ω') ^ (1 / d)) ∂expInfMeasure)) ^ 2 ∂expInfMeasure)
      atTop (𝓝 0) := by
  let D : ℕ → ℕ → ExpInfSample → ℝ := fun n r ω ↦
    (infPartialTailSum n r ω) ^ (1 / d) - (infTailSum r ω) ^ (1 / d)
  have hD_mem (n r : ℕ) : MemLp (D n r) 2 expInfMeasure :=
    (memLp_two_infPartialTailSum_rpow hd1 n r).sub (memLp_two_infTailSum_rpow hd1 r)
  have hlim : Tendsto (fun n : ℕ ↦
      (n₀ : ℝ) * ∑ r ∈ Finset.Icc 1 n₀, ∫ ω, (D n r ω) ^ 2 ∂expInfMeasure) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_finset_sum_zero_local (Finset.Icc 1 n₀) fun r _ ↦
      tendsto_integral_sq_sub_infTailSum_rpow hd1 r).const_mul (n₀ : ℝ)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Filter.Eventually.of_forall fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
    (Filter.Eventually.of_forall fun n ↦ ?_)
  let S : ExpInfSample → ℝ := fun ω ↦ ∑ r ∈ Finset.Icc 1 n₀, D n r ω
  have hS_mem : MemLp S 2 expInfMeasure := memLp_finsetSum _ fun r _ ↦ hD_mem n r
  have hQ1_eq : (fun ω ↦ ∑ r ∈ Finset.Icc 1 n₀,
      (D n r ω - ∫ ω', D n r ω' ∂expInfMeasure)) = fun ω ↦ S ω - ∫ ω', S ω' ∂expInfMeasure := by
    funext ω; dsimp only [S]
    rw [integral_finsetSum _ fun r _ ↦ (hD_mem n r).integrable one_le_two, Finset.sum_sub_distrib]
  have hsq_le : ∫ ω, (S ω) ^ 2 ∂expInfMeasure ≤
      (n₀ : ℝ) * ∑ r ∈ Finset.Icc 1 n₀, ∫ ω, (D n r ω) ^ 2 ∂expInfMeasure := by
    have hpt : ∀ ω, (S ω) ^ 2 ≤
        (n₀ : ℝ) * ∑ r ∈ Finset.Icc 1 n₀, (D n r ω) ^ 2 := fun ω ↦ by
      have hcs := sq_sum_le_card_mul_sum_sq (s := Finset.Icc 1 n₀) (f := fun r ↦ D n r ω)
      simpa [Nat.card_Icc] using hcs
    have hint_rhs : Integrable (fun ω ↦ (n₀ : ℝ) * ∑ r ∈ Finset.Icc 1 n₀, (D n r ω) ^ 2)
        expInfMeasure :=
      (integrable_finsetSum _ fun r _ ↦ (hD_mem n r).integrable_sq).const_mul _
    calc ∫ ω, (S ω) ^ 2 ∂expInfMeasure
        ≤ ∫ ω, (n₀ : ℝ) * ∑ r ∈ Finset.Icc 1 n₀, (D n r ω) ^ 2 ∂expInfMeasure :=
          integral_mono hS_mem.integrable_sq hint_rhs hpt
      _ = (n₀ : ℝ) * ∑ r ∈ Finset.Icc 1 n₀, ∫ ω, (D n r ω) ^ 2 ∂expInfMeasure := by
          rw [integral_const_mul, integral_finsetSum _ fun r _ ↦ (hD_mem n r).integrable_sq]
  have hQ1_sq : (fun ω ↦ (∑ r ∈ Finset.Icc 1 n₀,
      (D n r ω - ∫ ω', D n r ω' ∂expInfMeasure)) ^ 2) =
      fun ω ↦ (S ω - ∫ ω', S ω' ∂expInfMeasure) ^ 2 :=
    funext fun ω ↦ congrArg (· ^ 2) (congrFun hQ1_eq ω)
  calc ∫ ω, (∑ r ∈ Finset.Icc 1 n₀,
          (D n r ω - ∫ ω', D n r ω' ∂expInfMeasure)) ^ 2 ∂expInfMeasure
      = Var[S; expInfMeasure] := by
        rw [hQ1_sq, ← variance_eq_integral hS_mem.aemeasurable]
    _ ≤ ∫ ω, (S ω) ^ 2 ∂expInfMeasure := variance_le_expectation_sq hS_mem.aestronglyMeasurable
    _ ≤ (n₀ : ℝ) * ∑ r ∈ Finset.Icc 1 n₀, ∫ ω, (D n r ω) ^ 2 ∂expInfMeasure := hsq_le

private lemma integral_sq_tail_mid_le {d : ℝ} (hd1 : 1 < d) (hd2 : d < 2) :
    ∃ C_A > 0, ∀ (n n₀ κ : ℕ), 1 ≤ n₀ → n₀ < κ → 3 * κ ≤ n →
      ∫ ω, (∑ r ∈ Finset.Icc (n₀ + 1) κ,
        ((infPartialTailSum n r ω) ^ (1 / d) -
          ∫ ω', (infPartialTailSum n r ω') ^ (1 / d) ∂expInfMeasure)) ^ 2 ∂expInfMeasure ≤
        C_A * (n₀ : ℝ) ^ (1 - 2 / d) := by
  have hd0 : 0 < d := by linarith
  obtain ⟨C, hC_pos, hvar⟩ := variance_weibullMatchedCost_le hd1
  let K : ℝ := Real.sqrt C * (1 / (1 / d - 1 / 2))
  have hK_pos : 0 < K := mul_pos (Real.sqrt_pos.mpr hC_pos)
    (one_div_pos.mpr (by linarith [one_div_lt_one_div_of_lt hd0 hd2]))
  refine ⟨K ^ 2, by positivity, fun n n₀ κ hn₀ hlt h3κ ↦ ?_⟩
  let f : ℕ → ExpInfSample → ℝ := fun r ω ↦ (infPartialTailSum n r ω) ^ (1 / d)
  have hf_mem (r : ℕ) : MemLp (f r) 2 expInfMeasure := memLp_two_infPartialTailSum_rpow hd1 n r
  have hvar_eq : ∫ ω, (∑ r ∈ Finset.Icc (n₀ + 1) κ,
      (f r ω - ∫ ω', f r ω' ∂expInfMeasure)) ^ 2 ∂expInfMeasure =
      Var[fun ω ↦ ∑ r ∈ Finset.Icc (n₀ + 1) κ, f r ω; expInfMeasure] := by
    have hsum_mem : MemLp (fun ω ↦ ∑ r ∈ Finset.Icc (n₀ + 1) κ, f r ω) 2 expInfMeasure :=
      memLp_finsetSum _ fun r _ ↦ hf_mem r
    rw [variance_eq_integral hsum_mem.aemeasurable]
    congr 1; funext ω
    rw [integral_finsetSum _ fun r _ ↦ (hf_mem r).integrable one_le_two, Finset.sum_sub_distrib]
  have hmink := variance_fun_sum_le_sq_sum_sqrt_prob (Finset.Icc (n₀ + 1) κ)
    fun r _ ↦ hf_mem r
  have hterm : ∀ r ∈ Finset.Icc (n₀ + 1) κ,
      Real.sqrt (Var[f r; expInfMeasure]) ≤ Real.sqrt C * (r : ℝ) ^ (-1 / 2 - 1 / d) := by
    intro r hr
    have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1.trans' (by omega)
    have h3r : 3 * r ≤ n := by have := (Finset.mem_Icc.mp hr).2; omega
    have hrn : r ≤ n := by omega
    rw [(identDistrib_infPartialTailSum_rpow_weibullMatchedCost hr1 hrn d).variance_eq]
    calc Real.sqrt (Var[weibullMatchedCost (n := n) d (n - r + 1); expResampleMeasure n])
        ≤ Real.sqrt (C * (r : ℝ) ^ (-1 - 2 / d)) := Real.sqrt_le_sqrt (hvar n r hr1 h3r)
      _ = Real.sqrt C * (r : ℝ) ^ (-1 / 2 - 1 / d) := by
          rw [Real.sqrt_mul hC_pos.le, Real.sqrt_eq_rpow ((r : ℝ) ^ (-1 - 2 / d)),
            ← Real.rpow_mul (Nat.cast_nonneg r)]
          congr 2; ring
  have hreidx : ∑ r ∈ Finset.Icc (n₀ + 1) κ, (r : ℝ) ^ (-1 / 2 - 1 / d) =
      ∑ j ∈ Finset.Ico n₀ κ, ((j + 1 : ℕ) : ℝ) ^ (-1 / 2 - 1 / d) := by
    refine Finset.sum_bij (fun r _ ↦ r - 1)
      (fun r hr ↦ Finset.mem_Ico.mpr (by rw [Finset.mem_Icc] at hr; omega))
      (fun _ h₁ _ h₂ _ ↦ by rw [Finset.mem_Icc] at h₁ h₂; omega)
      (fun j hj ↦ ⟨j + 1, Finset.mem_Icc.mpr (by rw [Finset.mem_Ico] at hj; omega), by simp⟩)
      fun r hr ↦ by rw [Finset.mem_Icc] at hr; congr 1; congr 1; omega
  have hsum_le : ∑ r ∈ Finset.Icc (n₀ + 1) κ, Real.sqrt (Var[f r; expInfMeasure]) ≤
      K * (n₀ : ℝ) ^ (1 / 2 - 1 / d) := by
    calc ∑ r ∈ Finset.Icc (n₀ + 1) κ, Real.sqrt (Var[f r; expInfMeasure])
        ≤ ∑ r ∈ Finset.Icc (n₀ + 1) κ, Real.sqrt C * (r : ℝ) ^ (-1 / 2 - 1 / d) :=
          Finset.sum_le_sum hterm
      _ = Real.sqrt C * ∑ j ∈ Finset.Ico n₀ κ, ((j + 1 : ℕ) : ℝ) ^ (-1 / 2 - 1 / d) := by
          rw [← Finset.mul_sum, hreidx]
      _ ≤ Real.sqrt C * ((1 / (1 / d - 1 / 2)) * (n₀ : ℝ) ^ (1 / 2 - 1 / d)) :=
          mul_le_mul_of_nonneg_left (sum_Ico_succ_rpow_le hd1 hd2 hn₀ κ) (Real.sqrt_nonneg C)
      _ = K * (n₀ : ℝ) ^ (1 / 2 - 1 / d) := by dsimp [K]; ring
  have hsq := pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ Real.sqrt_nonneg _) hsum_le 2
  have hpow2 : (K * (n₀ : ℝ) ^ (1 / 2 - 1 / d)) ^ 2 = K ^ 2 * (n₀ : ℝ) ^ (1 - 2 / d) := by
    rw [mul_pow, ← Real.rpow_natCast ((n₀ : ℝ) ^ (1 / 2 - 1 / d)) 2,
      ← Real.rpow_mul (Nat.cast_nonneg n₀)]
    congr 2; ring
  exact hvar_eq.trans_le (hmink.trans (hsq.trans_eq hpow2))

private lemma tendsto_integral_sq_tail_cheap_bulk {d : ℝ} (hd1 : 1 < d) (hd2 : d < 2) :
    Tendsto (fun n : ℕ ↦
      ∫ ω, (∑ r ∈ Finset.Icc (Nat.ceil ((Real.log (n : ℝ)) ^ 4) + 1) n,
        ((infPartialTailSum n r ω) ^ (1 / d) -
          ∫ ω', (infPartialTailSum n r ω') ^ (1 / d) ∂expInfMeasure)) ^ 2 ∂expInfMeasure)
      atTop (𝓝 0) := by
  have hd0 : 0 < d := by linarith
  let α : ℝ := 1 / (4 * (d + 1))
  obtain ⟨hα0, hα_cheap, hα_half⟩ := alpha_mem_intervals hd1
  let κ : ℕ → ℕ := fun n ↦ Nat.ceil ((Real.log (n : ℝ)) ^ 4)
  have hcheap := tendsto_variance_cheapCost_zero hd1 hd2.le hα0 hα_cheap
  have hbulk := tendsto_variance_bulkCost_zero hd1 hd2 hα0 hα_half kappaLog4_tendsto_atTop
    (Filter.Eventually.of_forall fun n ↦ Nat.le_ceil _)
  have hsum_tend : Tendsto (fun n : ℕ ↦
      2 * Var[cheapCost (n := n) d α; expResampleMeasure n] +
        2 * Var[bulkCost (n := n) d α (κ n); expResampleMeasure n]) atTop (𝓝 0) := by
    simpa only [mul_zero, add_zero] using (hcheap.const_mul 2).add (hbulk.const_mul 2)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum_tend
    (Filter.Eventually.of_forall fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) ?_
  filter_upwards [eventually_ge_atTop 1, kappaLog4_tendsto_atTop.eventually_ge_atTop 1,
    kappaLog4_div_tendsto_zero.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 3)),
    eventually_cutoff_bounds_var hα_half kappaLog4_div_tendsto_zero] with
    n hn1 hκ1 hκ_div ⟨_, hlam1, hlam_b, _, _⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  have h3κn : 3 * κ n ≤ n := by
    have hlt : 3 * (κ n : ℝ) < (n : ℝ) := by linarith [(div_lt_iff₀ hn_pos).mp hκ_div]
    exact_mod_cast hlt.le
  have hκ1' : 1 ≤ κ n := Nat.one_le_cast.mp hκ1
  have hκn : κ n + 1 ≤ n := by omega
  change 1 ≤ lambdaCutoff α n at hlam1
  change lambdaCutoff α n ≤ bulkCutoff n (κ n) at hlam_b
  let f : ℕ → ExpInfSample → ℝ := fun r ω ↦ (infPartialTailSum n r ω) ^ (1 / d)
  have hf_mem (r : ℕ) : MemLp (f r) 2 expInfMeasure := memLp_two_infPartialTailSum_rpow hd1 n r
  have hsum_mem : MemLp (fun ω ↦ ∑ r ∈ Finset.Icc (κ n + 1) n, f r ω) 2 expInfMeasure :=
    memLp_finsetSum _ fun r _ ↦ hf_mem r
  have hvar_eq : ∫ ω, (∑ r ∈ Finset.Icc (κ n + 1) n,
      (f r ω - ∫ ω', f r ω' ∂expInfMeasure)) ^ 2 ∂expInfMeasure =
      Var[fun ω ↦ ∑ r ∈ Finset.Icc (κ n + 1) n, f r ω; expInfMeasure] := by
    rw [variance_eq_integral hsum_mem.aemeasurable]
    congr 1; funext ω
    rw [integral_finsetSum _ fun r _ ↦ (hf_mem r).integrable one_le_two, Finset.sum_sub_distrib]
  have hid := identDistrib_infPartialTailSum_rpow_sum_Icc (n := n) (a := κ n + 1) (b := n)
    (by omega) hκn le_rfl d
  rw [show n - n + 1 = 1 by omega, show n - (κ n + 1) + 1 = bulkCutoff n (κ n) by
      rw [bulkCutoff_def]; omega] at hid
  have hsplit : (fun ω' : ExpResampleSample n ↦
      ∑ k ∈ Finset.Icc 1 (bulkCutoff n (κ n)), weibullMatchedCost d k ω') =
      fun ω' ↦ cheapCost d α ω' + bulkCost d α (κ n) ω' := by
    funext ω'
    have hdisj : Disjoint (Finset.Icc 1 (lambdaCutoff α n - 1))
        (Finset.Icc (lambdaCutoff α n) (bulkCutoff n (κ n))) := by
      rw [Finset.disjoint_left]; intro k hk1 hk2; rw [Finset.mem_Icc] at hk1 hk2; omega
    have hunion : Finset.Icc 1 (bulkCutoff n (κ n)) =
        Finset.Icc 1 (lambdaCutoff α n - 1) ∪
          Finset.Icc (lambdaCutoff α n) (bulkCutoff n (κ n)) := by
      ext k; simp only [Finset.mem_union, Finset.mem_Icc]; omega
    rw [cheapCost_def, bulkCost_def, hunion, Finset.sum_union hdisj]
  have h1 := memLp_cheapCost hd0 α n 2 (by simp)
  have h2 := memLp_bulkCost_p hd0 α n (κ n) 2 (by simp)
  have hvar_add : Var[fun ω' ↦ cheapCost d α ω' + bulkCost d α (κ n) ω'; expResampleMeasure n] ≤
      2 * Var[cheapCost (n := n) d α; expResampleMeasure n] +
        2 * Var[bulkCost (n := n) d α (κ n); expResampleMeasure n] := by
    have h12 : MemLp (fun ω' ↦ cheapCost d α ω' + bulkCost d α (κ n) ω') 2 (expResampleMeasure n) :=
      h1.add h2
    rw [variance_eq_integral h12.aemeasurable, variance_eq_integral h1.aemeasurable,
      variance_eq_integral h2.aemeasurable]
    have hexp : (fun ω' : ExpResampleSample n ↦ (cheapCost d α ω' + bulkCost d α (κ n) ω' -
        ∫ ω'', (cheapCost d α ω'' + bulkCost d α (κ n) ω'') ∂expResampleMeasure n) ^ 2) =
        fun ω' : ExpResampleSample n ↦
          ((cheapCost d α ω' - ∫ ω'', cheapCost d α ω'' ∂expResampleMeasure n) +
            (bulkCost d α (κ n) ω' -
              ∫ ω'', bulkCost d α (κ n) ω'' ∂expResampleMeasure n)) ^ 2 := by
      funext ω'
      rw [integral_add (h1.integrable one_le_two) (h2.integrable one_le_two)]
      congr 1; ring
    rw [hexp]
    let u : ExpResampleSample n → ℝ := fun ω' ↦
      cheapCost d α ω' - ∫ ω'', cheapCost d α ω'' ∂expResampleMeasure n
    let v : ExpResampleSample n → ℝ := fun ω' ↦
      bulkCost d α (κ n) ω' - ∫ ω'', bulkCost d α (κ n) ω'' ∂expResampleMeasure n
    have hu : Integrable (fun ω' ↦ (u ω') ^ 2) (expResampleMeasure n) :=
      (h1.sub (memLp_const _)).integrable_sq
    have hv : Integrable (fun ω' ↦ (v ω') ^ 2) (expResampleMeasure n) :=
      (h2.sub (memLp_const _)).integrable_sq
    calc ∫ ω', (u ω' + v ω') ^ 2 ∂expResampleMeasure n
        ≤ ∫ ω', (2 * (u ω') ^ 2 + 2 * (v ω') ^ 2) ∂expResampleMeasure n :=
          integral_mono ((h1.sub (memLp_const _)).add (h2.sub (memLp_const _))).integrable_sq
            ((hu.const_mul 2).add (hv.const_mul 2)) fun ω' ↦ by nlinarith [sq_nonneg (u ω' - v ω')]
      _ = 2 * ∫ ω', (u ω') ^ 2 ∂expResampleMeasure n +
            2 * ∫ ω', (v ω') ^ 2 ∂expResampleMeasure n := by
          rw [integral_add (hu.const_mul 2) (hv.const_mul 2), integral_const_mul,
            integral_const_mul]
  rw [hvar_eq, hid.variance_eq, hsplit]
  exact hvar_add

/-- Proposition 4.8: for $1 < d < 2$,
$\mathbb{E}[((C_{n,n}^{\mathrm{Wei}} - \mathbb{E}[C_{n,n}^{\mathrm{Wei}}]) - \xi_d)^2] \to 0$. -/
theorem tendsto_integral_sq_sub_infTotalWeibullCost_xiLimit {d : ℝ}
    (hd1 : 1 < d) (hd2 : d < 2) :
    Tendsto (fun n : ℕ ↦
      ∫ ω, ((infTotalWeibullCost d n ω - ∫ ω', infTotalWeibullCost d n ω' ∂expInfMeasure) -
        xiLimit d ω) ^ 2 ∂expInfMeasure) atTop (𝓝 0) := by
  have hd0 : 0 < d := by linarith
  have hexp_pos : 0 < 2 / d - 1 := by linarith [(one_lt_div hd0).mpr hd2]
  obtain ⟨C₃, hC₃_pos, hQ3⟩ := integral_sq_xiLimit_sub_sum_le hd1 hd2
  obtain ⟨C_A, hCA_pos, hA⟩ := integral_sq_tail_mid_le hd1 hd2
  let κ : ℕ → ℕ := fun n ↦ Nat.ceil ((Real.log (n : ℝ)) ^ 4)
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hrpow_zero : Tendsto (fun m : ℕ ↦ (m : ℝ) ^ (1 - 2 / d)) atTop (𝓝 0) :=
    ((tendsto_rpow_neg_atTop hexp_pos).comp tendsto_natCast_atTop_atTop).congr
      fun m ↦ by dsimp only [Function.comp_apply]; congr 1; ring
  have htail_tend : Tendsto (fun m : ℕ ↦
      3 * (C₃ * (m : ℝ) ^ (1 - 2 / d) + 2 * (C_A * (m : ℝ) ^ (1 - 2 / d)))) atTop (𝓝 0) := by
    simpa only [mul_zero, add_zero] using
      ((hrpow_zero.const_mul C₃).add ((hrpow_zero.const_mul C_A).const_mul 2)).const_mul 3
  obtain ⟨n₀, hn₀1, hn₀_lt⟩ := ((eventually_ge_atTop 1).and
    (htail_tend.eventually (gt_mem_nhds (by positivity : 0 < ε / 2)))).exists
  have hQ1_tend := tendsto_integral_sq_Q1 hd1 n₀
  have hB_tend := tendsto_integral_sq_tail_cheap_bulk hd1 hd2
  filter_upwards [eventually_ge_atTop 1, kappaLog4_tendsto_atTop.eventually_gt_atTop (n₀ : ℝ),
    kappaLog4_div_tendsto_zero.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 3)),
    hQ1_tend.eventually (gt_mem_nhds (by positivity : 0 < ε / 12)),
    hB_tend.eventually (gt_mem_nhds (by positivity : 0 < ε / 24))] with
    n hn1 hκ_gt hκ_div hQ1_lt hB_lt
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  have h3κn : 3 * κ n ≤ n := by
    have hlt : 3 * (κ n : ℝ) < (n : ℝ) := by linarith [(div_lt_iff₀ hn_pos).mp hκ_div]
    exact_mod_cast hlt.le
  have hn₀_lt_κ : n₀ < κ n := Nat.lt_of_not_ge fun hle ↦ by
    have : ((κ n : ℕ) : ℝ) ≤ (n₀ : ℝ) := Nat.cast_le.mpr hle
    linarith
  have hκn : κ n ≤ n := by omega
  have hn₀n : n₀ ≤ n := by omega
  let S : ℕ → ExpInfSample → ℝ := fun r ω ↦ (infPartialTailSum n r ω) ^ (1 / d)
  let Q1 : ExpInfSample → ℝ := fun ω ↦ ∑ r ∈ Finset.Icc 1 n₀,
    ((S r ω - (infTailSum r ω) ^ (1 / d)) -
      ∫ ω', (S r ω' - (infTailSum r ω') ^ (1 / d)) ∂expInfMeasure)
  let A : ExpInfSample → ℝ := fun ω ↦ ∑ r ∈ Finset.Icc (n₀ + 1) (κ n),
    (S r ω - ∫ ω', S r ω' ∂expInfMeasure)
  let B : ExpInfSample → ℝ := fun ω ↦ ∑ r ∈ Finset.Icc (κ n + 1) n,
    (S r ω - ∫ ω', S r ω' ∂expInfMeasure)
  let Q3 : ExpInfSample → ℝ := fun ω ↦ xiLimit d ω - ∑ r ∈ Finset.Icc 1 n₀, xiTerm d r ω
  have hS_int (r : ℕ) : Integrable (S r) expInfMeasure :=
    (memLp_two_infPartialTailSum_rpow hd1 n r).integrable one_le_two
  have hT_int (r : ℕ) : Integrable (fun ω ↦ (infTailSum r ω) ^ (1 / d)) expInfMeasure :=
    (memLp_two_infTailSum_rpow hd1 r).integrable one_le_two
  have hQ1_mem : MemLp Q1 2 expInfMeasure := memLp_finsetSum _ fun r _ ↦
    (((memLp_two_infPartialTailSum_rpow hd1 n r).sub (memLp_two_infTailSum_rpow hd1 r)).sub
      (memLp_const _))
  have hA_mem : MemLp A 2 expInfMeasure := memLp_finsetSum _ fun r _ ↦
    (memLp_two_infPartialTailSum_rpow hd1 n r).sub (memLp_const _)
  have hB_mem : MemLp B 2 expInfMeasure := memLp_finsetSum _ fun r _ ↦
    (memLp_two_infPartialTailSum_rpow hd1 n r).sub (memLp_const _)
  have hQ3_mem : MemLp Q3 2 expInfMeasure :=
    (memLp_two_xiLimit hd1 hd2).sub (memLp_finsetSum _ fun r _ ↦ memLp_two_xiTerm hd1 r)
  have hsplit_fn : (fun ω ↦
      (infTotalWeibullCost d n ω - ∫ ω', infTotalWeibullCost d n ω' ∂expInfMeasure) -
        xiLimit d ω) = fun ω ↦ Q1 ω + (A ω + B ω) - Q3 ω := by
    funext ω
    have hD1 : Disjoint (Finset.Icc 1 n₀) (Finset.Icc (n₀ + 1) n) := by
      rw [Finset.disjoint_left]; intro r h1 h2; rw [Finset.mem_Icc] at h1 h2; omega
    have hU1 : Finset.Icc 1 n = Finset.Icc 1 n₀ ∪ Finset.Icc (n₀ + 1) n := by
      ext r; simp only [Finset.mem_union, Finset.mem_Icc]; omega
    have hD2 : Disjoint (Finset.Icc (n₀ + 1) (κ n)) (Finset.Icc (κ n + 1) n) := by
      rw [Finset.disjoint_left]; intro r h1 h2; rw [Finset.mem_Icc] at h1 h2; omega
    have hU2 : Finset.Icc (n₀ + 1) n = Finset.Icc (n₀ + 1) (κ n) ∪ Finset.Icc (κ n + 1) n := by
      ext r; simp only [Finset.mem_union, Finset.mem_Icc]; omega
    have htot_eq : infTotalWeibullCost d n ω - ∫ ω', infTotalWeibullCost d n ω' ∂expInfMeasure =
        ∑ r ∈ Finset.Icc 1 n, (S r ω - ∫ ω', S r ω' ∂expInfMeasure) := by
      rw [infTotalWeibullCost_def,
        integral_finsetSum _ fun r _ ↦ hS_int r, Finset.sum_sub_distrib]
    have hQ1_rw : Q1 ω = (∑ r ∈ Finset.Icc 1 n₀, (S r ω - ∫ ω', S r ω' ∂expInfMeasure)) -
        ∑ r ∈ Finset.Icc 1 n₀, xiTerm d r ω := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [integral_sub (hS_int r) (hT_int r), xiTerm]
      ring
    rw [htot_eq, hU1, Finset.sum_union hD1, hU2, Finset.sum_union hD2]
    dsimp only [A, B, Q3]
    rw [hQ1_rw]; ring
  have hpt : ∀ ω, (Q1 ω + (A ω + B ω) - Q3 ω) ^ 2 ≤
      3 * ((Q1 ω) ^ 2 + (2 * (A ω) ^ 2 + 2 * (B ω) ^ 2) + (Q3 ω) ^ 2) := fun ω ↦ by
    nlinarith [sq_nonneg (Q1 ω - (A ω + B ω)), sq_nonneg (Q1 ω + Q3 ω),
      sq_nonneg ((A ω + B ω) + Q3 ω), sq_nonneg (A ω - B ω)]
  have hint_lhs : Integrable (fun ω ↦ (Q1 ω + (A ω + B ω) - Q3 ω) ^ 2) expInfMeasure :=
    ((hQ1_mem.add (hA_mem.add hB_mem)).sub hQ3_mem).integrable_sq
  have hint_rhs : Integrable (fun ω ↦
      3 * ((Q1 ω) ^ 2 + (2 * (A ω) ^ 2 + 2 * (B ω) ^ 2) + (Q3 ω) ^ 2)) expInfMeasure :=
    ((hQ1_mem.integrable_sq.add
      ((hA_mem.integrable_sq.const_mul 2).add (hB_mem.integrable_sq.const_mul 2))).add
      hQ3_mem.integrable_sq).const_mul 3
  have hle_int : ∫ ω, (Q1 ω + (A ω + B ω) - Q3 ω) ^ 2 ∂expInfMeasure ≤
      3 * (∫ ω, (Q1 ω) ^ 2 ∂expInfMeasure +
        (2 * ∫ ω, (A ω) ^ 2 ∂expInfMeasure + 2 * ∫ ω, (B ω) ^ 2 ∂expInfMeasure) +
        ∫ ω, (Q3 ω) ^ 2 ∂expInfMeasure) := by
    have hi1 : Integrable (fun ω ↦ (Q1 ω) ^ 2) expInfMeasure := hQ1_mem.integrable_sq
    have hiA : Integrable (fun ω ↦ 2 * (A ω) ^ 2) expInfMeasure := hA_mem.integrable_sq.const_mul 2
    have hiB : Integrable (fun ω ↦ 2 * (B ω) ^ 2) expInfMeasure := hB_mem.integrable_sq.const_mul 2
    have hiAB : Integrable (fun ω ↦ 2 * (A ω) ^ 2 + 2 * (B ω) ^ 2) expInfMeasure := hiA.add hiB
    have hi1AB : Integrable (fun ω ↦ (Q1 ω) ^ 2 + (2 * (A ω) ^ 2 + 2 * (B ω) ^ 2)) expInfMeasure :=
      hi1.add hiAB
    have hi3 : Integrable (fun ω ↦ (Q3 ω) ^ 2) expInfMeasure := hQ3_mem.integrable_sq
    have hrhs_eq : ∫ ω, 3 * ((Q1 ω) ^ 2 + (2 * (A ω) ^ 2 + 2 * (B ω) ^ 2) +
          (Q3 ω) ^ 2) ∂expInfMeasure =
        3 * (∫ ω, (Q1 ω) ^ 2 ∂expInfMeasure +
          (2 * ∫ ω, (A ω) ^ 2 ∂expInfMeasure + 2 * ∫ ω, (B ω) ^ 2 ∂expInfMeasure) +
          ∫ ω, (Q3 ω) ^ 2 ∂expInfMeasure) := by
      rw [integral_const_mul, integral_add hi1AB hi3, integral_add hi1 hiAB, integral_add hiA hiB,
        integral_const_mul, integral_const_mul]
    exact (integral_mono hint_lhs hint_rhs hpt).trans_eq hrhs_eq
  have hQ1_nn : 0 ≤ ∫ ω, (Q1 ω) ^ 2 ∂expInfMeasure := integral_nonneg fun _ ↦ sq_nonneg _
  have hB_nn : 0 ≤ ∫ ω, (B ω) ^ 2 ∂expInfMeasure := integral_nonneg fun _ ↦ sq_nonneg _
  have hA_le := hA n n₀ (κ n) hn₀1 hn₀_lt_κ h3κn
  have hQ3_le := hQ3 n₀ hn₀1
  change ∫ ω, (A ω) ^ 2 ∂expInfMeasure ≤ C_A * (n₀ : ℝ) ^ (1 - 2 / d) at hA_le
  change ∫ ω, (Q3 ω) ^ 2 ∂expInfMeasure ≤ C₃ * (n₀ : ℝ) ^ (1 - 2 / d) at hQ3_le
  have hQ1_bd : ∫ ω, (Q1 ω) ^ 2 ∂expInfMeasure < ε / 12 := by
    simpa only [Real.dist_eq, sub_zero, abs_of_nonneg hQ1_nn] using hQ1_lt
  have hB_bd : ∫ ω, (B ω) ^ 2 ∂expInfMeasure < ε / 24 := by
    simpa only [Real.dist_eq, sub_zero, abs_of_nonneg hB_nn] using hB_lt
  have hsplit_sq : (fun ω ↦
      ((infTotalWeibullCost d n ω - ∫ ω', infTotalWeibullCost d n ω' ∂expInfMeasure) -
        xiLimit d ω) ^ 2) = fun ω ↦ (Q1 ω + (A ω + B ω) - Q3 ω) ^ 2 :=
    funext fun ω ↦ congrArg (· ^ 2) (congrFun hsplit_fn ω)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _), hsplit_sq]
  linarith

/-- Proposition 4.1(i) (`\label{LvarC}`(i)) on `ExpInfSample`: for $1 < d < 2$,
$\mathrm{Var}(\sum_{r=1}^n S_{n,r}^{1/d}) \to \mathrm{Var}(\xi_d)$. -/
theorem tendsto_variance_infTotalWeibullCost_lt_two {d : ℝ} (hd1 : 1 < d) (hd2 : d < 2) :
    Tendsto (fun n : ℕ ↦ Var[infTotalWeibullCost d n; expInfMeasure]) atTop
      (𝓝 Var[xiLimit d; expInfMeasure]) := by
  have hL2 := tendsto_integral_sq_sub_infTotalWeibullCost_xiLimit hd1 hd2
  have hξ_mem := memLp_two_xiLimit hd1 hd2
  have hξ_int : ∫ ω, (xiLimit d ω) ^ 2 ∂expInfMeasure = Var[xiLimit d; expInfMeasure] :=
    (variance_of_integral_eq_zero (aemeasurable_xiLimit d)
      (integral_xiLimit_eq_zero hd1 hd2)).symm
  rw [Metric.tendsto_nhds]
  intro η hη
  let V : ℝ := ∫ ω, (xiLimit d ω) ^ 2 ∂expInfMeasure
  have hV_nn : 0 ≤ V := integral_nonneg fun _ ↦ sq_nonneg _
  let t : ℝ := η / (2 * (V + 1))
  have ht_pos : 0 < t := by positivity
  have htV : t * V < η / 2 := by
    dsimp [t]
    rw [div_mul_eq_mul_div, div_lt_div_iff₀ (by positivity) two_pos]
    nlinarith
  have hε_lt := hL2.eventually (gt_mem_nhds (by positivity : 0 < η / (2 * (1 + t⁻¹))))
  filter_upwards [hε_lt] with n hε
  let Y : ExpInfSample → ℝ := fun ω ↦
    infTotalWeibullCost d n ω - ∫ ω', infTotalWeibullCost d n ω' ∂expInfMeasure
  have hY_mem : MemLp Y 2 expInfMeasure :=
    (memLp_two_infTotalWeibullCost hd1 n).sub (memLp_const _)
  have hY_var : Var[infTotalWeibullCost d n; expInfMeasure] = ∫ ω, (Y ω) ^ 2 ∂expInfMeasure :=
    variance_eq_integral (measurable_infTotalWeibullCost d n).aemeasurable
  have hdiff_mem : MemLp (fun ω ↦ Y ω - xiLimit d ω) 2 expInfMeasure := hY_mem.sub hξ_mem
  have hpt : ∀ ω, |(Y ω) ^ 2 - (xiLimit d ω) ^ 2| ≤
      (1 + t⁻¹) * (Y ω - xiLimit d ω) ^ 2 + t * (xiLimit d ω) ^ 2 := fun ω ↦ by
    have hmul : 2 * |xiLimit d ω * (Y ω - xiLimit d ω)| ≤
        t * (xiLimit d ω) ^ 2 + t⁻¹ * (Y ω - xiLimit d ω) ^ 2 := by
      have h0 : 0 ≤ (t * |xiLimit d ω| - |Y ω - xiLimit d ω|) ^ 2 := sq_nonneg _
      have h1 : 2 * t * |xiLimit d ω * (Y ω - xiLimit d ω)| ≤
          t ^ 2 * (xiLimit d ω) ^ 2 + (Y ω - xiLimit d ω) ^ 2 := by
        rw [abs_mul]; nlinarith [sq_abs (xiLimit d ω), sq_abs (Y ω - xiLimit d ω)]
      calc 2 * |xiLimit d ω * (Y ω - xiLimit d ω)|
          = t⁻¹ * (2 * t * |xiLimit d ω * (Y ω - xiLimit d ω)|) := by
            field_simp [ht_pos.ne']
        _ ≤ t⁻¹ * (t ^ 2 * (xiLimit d ω) ^ 2 + (Y ω - xiLimit d ω) ^ 2) :=
            mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr ht_pos.le)
        _ = t * (xiLimit d ω) ^ 2 + t⁻¹ * (Y ω - xiLimit d ω) ^ 2 := by
            field_simp [ht_pos.ne']
    have heq : (Y ω) ^ 2 - (xiLimit d ω) ^ 2 =
        (Y ω - xiLimit d ω) ^ 2 + 2 * (xiLimit d ω * (Y ω - xiLimit d ω)) := by ring
    calc |(Y ω) ^ 2 - (xiLimit d ω) ^ 2|
        ≤ |(Y ω - xiLimit d ω) ^ 2| + |2 * (xiLimit d ω * (Y ω - xiLimit d ω))| :=
          heq ▸ abs_add_le _ _
      _ = (Y ω - xiLimit d ω) ^ 2 + 2 * |xiLimit d ω * (Y ω - xiLimit d ω)| := by
          rw [abs_of_nonneg (sq_nonneg _), abs_mul, abs_of_pos two_pos]
      _ ≤ (1 + t⁻¹) * (Y ω - xiLimit d ω) ^ 2 + t * (xiLimit d ω) ^ 2 := by linarith
  have hint_sub : Integrable (fun ω ↦ (Y ω) ^ 2 - (xiLimit d ω) ^ 2) expInfMeasure :=
    hY_mem.integrable_sq.sub hξ_mem.integrable_sq
  have hint_rhs : Integrable (fun ω ↦
      (1 + t⁻¹) * (Y ω - xiLimit d ω) ^ 2 + t * (xiLimit d ω) ^ 2) expInfMeasure :=
    (hdiff_mem.integrable_sq.const_mul _).add (hξ_mem.integrable_sq.const_mul _)
  have hnorm_le : |∫ ω, (Y ω) ^ 2 ∂expInfMeasure - V| ≤
      (1 + t⁻¹) * ∫ ω, (Y ω - xiLimit d ω) ^ 2 ∂expInfMeasure + t * V := by
    calc |∫ ω, (Y ω) ^ 2 ∂expInfMeasure - V|
        = ‖∫ ω, ((Y ω) ^ 2 - (xiLimit d ω) ^ 2) ∂expInfMeasure‖ := by
          rw [Real.norm_eq_abs, integral_sub hY_mem.integrable_sq hξ_mem.integrable_sq]
      _ ≤ ∫ ω, |(Y ω) ^ 2 - (xiLimit d ω) ^ 2| ∂expInfMeasure := by
          have hnorm := norm_integral_le_integral_norm (μ := expInfMeasure)
            (fun ω ↦ (Y ω) ^ 2 - (xiLimit d ω) ^ 2)
          simpa only [Real.norm_eq_abs] using hnorm
      _ ≤ ∫ ω, ((1 + t⁻¹) * (Y ω - xiLimit d ω) ^ 2 + t * (xiLimit d ω) ^ 2) ∂expInfMeasure :=
          integral_mono hint_sub.norm hint_rhs hpt
      _ = (1 + t⁻¹) * ∫ ω, (Y ω - xiLimit d ω) ^ 2 ∂expInfMeasure + t * V := by
          rw [integral_add (hdiff_mem.integrable_sq.const_mul _) (hξ_mem.integrable_sq.const_mul _),
            integral_const_mul, integral_const_mul]
  have hε_nn : 0 ≤ ∫ ω, (Y ω - xiLimit d ω) ^ 2 ∂expInfMeasure :=
    integral_nonneg fun _ ↦ sq_nonneg _
  have hε' : ∫ ω, (Y ω - xiLimit d ω) ^ 2 ∂expInfMeasure < η / (2 * (1 + t⁻¹)) := by
    simpa only [Real.dist_eq, sub_zero, abs_of_nonneg hε_nn] using hε
  have hmul_lt : (1 + t⁻¹) * ∫ ω, (Y ω - xiLimit d ω) ^ 2 ∂expInfMeasure < η / 2 := by
    calc (1 + t⁻¹) * ∫ ω, (Y ω - xiLimit d ω) ^ 2 ∂expInfMeasure
        < (1 + t⁻¹) * (η / (2 * (1 + t⁻¹))) := mul_lt_mul_of_pos_left hε' (by positivity)
      _ = η / 2 := by field_simp [show (1 + t⁻¹ : ℝ) ≠ 0 by positivity]
  rw [Real.dist_eq, hY_var, ← hξ_int]
  exact hnorm_le.trans_lt (by linarith)

/-- Proposition 4.1(i) (`\label{LvarC}`(i)) on `bipartiteCostMeasure (weibullMeasure d 1) n`:
for $1 < d < 2$, $\mathrm{Var}(C_{n,n}^{\mathrm{Wei}}) \to \mathrm{Var}(\xi_d)$. -/
theorem tendsto_variance_totalMatchingCost_weibull_lt_two {d : ℝ} (hd1 : 1 < d) (hd2 : d < 2) :
    Tendsto (fun n : ℕ ↦
      Var[totalMatchingCost; bipartiteCostMeasure (TauCeti.Probability.weibullMeasure d 1) n])
      atTop (𝓝 Var[xiLimit d; expInfMeasure]) := by
  refine (tendsto_variance_infTotalWeibullCost_lt_two hd1 hd2).congr fun n ↦ ?_
  exact (identDistrib_infTotalWeibullCost_totalMatchingCost (by linarith : 0 < d) n).variance_eq

/-! ### Section 3: Tail Lower Bound, Non-Gaussianity,
  and Theorem 1.4 -/

private noncomputable def domTailSum (r : ℕ) (η : {i : ℕ | 2 ≤ i} → ℝ) : ℝ :=
  ∑' i : ℕ, if hi : r + 2 ≤ i then η ⟨i, show 2 ≤ i by omega⟩ / (i : ℝ) ^ 2 else 0

private lemma measurable_domTailSum (r : ℕ) : Measurable (domTailSum r) := by
  refine measurable_tsum_of_measurable fun i ↦ ?_
  by_cases hi : r + 2 ≤ i
  · simp only [hi, ↓reduceDIte]
    exact (measurable_pi_apply (⟨i, show 2 ≤ i by omega⟩ : {i : ℕ | 2 ≤ i})).div_const _
  · simp only [hi, ↓reduceDIte]
    exact measurable_const

private noncomputable def domTildeXi (d : ℝ) (η : {i : ℕ | 2 ≤ i} → ℝ) : ℝ :=
  ∑' r : ℕ, ((domTailSum r η) ^ (1 / d) -
    ∫ ω', (infTailSum (r + 2) ω') ^ (1 / d) ∂expInfMeasure)

private lemma measurable_domTildeXi (d : ℝ) : Measurable (domTildeXi d) :=
  measurable_tsum_of_measurable fun r ↦
    ((measurable_domTailSum r).pow_const (1 / d)).sub measurable_const

private lemma infTailSum_add_two_eq_domTailSum (r : ℕ) (ω : ExpInfSample) :
    infTailSum (r + 2) ω = domTailSum r (Set.domRestrict {i : ℕ | 2 ≤ i} ω) := by
  rw [infTailSum_def, domTailSum]
  refine tsum_congr fun i ↦ ?_
  by_cases hi : r + 2 ≤ i
  · have hi1 : 1 ≤ i := by omega
    simp [hi, hi1, expInfVar_apply]
  · simp [hi]

/-- Tail series $\tilde{\xi}_d = \sum_{r=2}^\infty (T_r^{1/d} - \mathbb{E}[T_r^{1/d}])$ on
`ExpInfSample`, independent of $E_1$. -/
noncomputable def tildeXi (d : ℝ) (ω : ExpInfSample) : ℝ :=
  ∑' r : ℕ, ((infTailSum (r + 2) ω) ^ (1 / d) -
    ∫ ω', (infTailSum (r + 2) ω') ^ (1 / d) ∂expInfMeasure)

theorem tildeXi_def (d : ℝ) :
    tildeXi d = fun ω ↦ ∑' r : ℕ, ((infTailSum (r + 2) ω) ^ (1 / d) -
      ∫ ω', (infTailSum (r + 2) ω') ^ (1 / d) ∂expInfMeasure) := by rfl

private lemma tildeXi_eq_tsum_xiTerm (d : ℝ) (ω : ExpInfSample) :
    tildeXi d ω = ∑' r : ℕ, xiTerm d (r + 2) ω := rfl

private lemma tildeXi_eq_comp_domRestrict (d : ℝ) :
    tildeXi d = domTildeXi d ∘ fun ω : ExpInfSample ↦ Set.domRestrict {i : ℕ | 2 ≤ i} ω := by
  funext ω
  simp only [Function.comp_apply, tildeXi, domTildeXi]
  refine tsum_congr fun r ↦ ?_
  rw [infTailSum_add_two_eq_domTailSum r ω]

/-- Measurability of `tildeXi d`. -/
theorem measurable_tildeXi (d : ℝ) : Measurable (tildeXi d) :=
  measurable_tsum_of_measurable fun r ↦ measurable_xiTerm d (r + 2)

/-- Splitting identity $\xi_d = (T_1^{1/d} - \mathbb{E}[T_1^{1/d}]) + \tilde{\xi}_d$ almost
everywhere under `expInfMeasure`. -/
theorem ae_eq_xiLimit_add_tildeXi {d : ℝ} (hd1 : 1 < d) (hd2 : d < 2) :
    ∀ᵐ ω ∂expInfMeasure,
      xiLimit d ω =
        ((infTailSum 1 ω) ^ (1 / d) - ∫ ω', (infTailSum 1 ω') ^ (1 / d) ∂expInfMeasure) +
          tildeXi d ω := by
  filter_upwards [ae_summable_xiLimit_terms hd1 hd2] with ω hsum
  rw [xiLimit_eq_tsum_xiTerm, tildeXi_eq_tsum_xiTerm]
  exact hsum.tsum_eq_zero_add

/-- Zero expectation $\mathbb{E}[\tilde{\xi}_d] = 0$ when $1 < d < 2$. -/
theorem integral_tildeXi_eq_zero {d : ℝ} (hd1 : 1 < d) (hd2 : d < 2) :
    ∫ ω, tildeXi d ω ∂expInfMeasure = 0 := by
  have hsum_int : Summable (fun r : ℕ ↦ ∫ ω, |xiTerm d (r + 2) ω| ∂expInfMeasure) :=
    (summable_nat_add_iff 1).mpr (summable_integral_abs_xiTerm hd1 hd2)
  have hint : ∀ r : ℕ, Integrable (xiTerm d (r + 2)) expInfMeasure :=
    fun r ↦ (memLp_two_xiTerm hd1 (r + 2)).integrable one_le_two
  have hsum_norm : Summable (fun r : ℕ ↦ ∫ ω, ‖xiTerm d (r + 2) ω‖ ∂expInfMeasure) := by
    simpa only [Real.norm_eq_abs] using hsum_int
  simp_rw [tildeXi_eq_tsum_xiTerm]
  rw [← integral_tsum_of_summable_integral_norm hint hsum_norm]
  have hterm0 : ∀ r : ℕ, ∫ ω, xiTerm d (r + 2) ω ∂expInfMeasure = 0 := fun r ↦ by
    have hint_rpow : Integrable (fun ω ↦ (infTailSum (r + 2) ω) ^ (1 / d)) expInfMeasure :=
      (memLp_two_infTailSum_rpow hd1 (r + 2)).integrable one_le_two
    dsimp only [xiTerm]
    rw [integral_sub hint_rpow (integrable_const _), integral_const, probReal_univ,
      smul_eq_mul, one_mul, sub_self]
  simp_rw [hterm0, tsum_zero]

/-- Independence of $E_1$ (`expInfVar 1`) and $\tilde{\xi}_d$ (`tildeXi d`) under `expInfMeasure`.
-/
theorem indepFun_expInfVar_one_tildeXi (d : ℝ) :
    IndepFun (expInfVar 1) (tildeXi d) expInfMeasure := by
  rw [tildeXi_eq_comp_domRestrict d]
  exact indepFun_expInfVar_one_domRestrict_ge_two.comp measurable_id (measurable_domTildeXi d)

private lemma pos_measureReal_tildeXi_nonneg {d : ℝ} (hd1 : 1 < d) (hd2 : d < 2) :
    0 < expInfMeasure.real {ω | 0 ≤ tildeXi d ω} := by
  by_contra! hle
  have hzero : expInfMeasure.real {ω | 0 ≤ tildeXi d ω} = 0 :=
    le_antisymm hle measureReal_nonneg
  have hmeas0 : expInfMeasure {ω | 0 ≤ tildeXi d ω} = 0 :=
    (measureReal_eq_zero_iff (measure_ne_top _ _)).mp hzero
  have hae_neg : ∀ᵐ ω ∂expInfMeasure, tildeXi d ω < 0 := by
    rw [ae_iff]
    convert hmeas0 using 2
    ext ω; simp
  have hint_t : Integrable (tildeXi d) expInfMeasure := by
    have h1 := (memLp_two_xiLimit hd1 hd2).integrable one_le_two
    have h2 := (memLp_two_xiTerm hd1 1).integrable one_le_two
    exact (h1.sub h2).congr ((ae_eq_xiLimit_add_tildeXi hd1 hd2).mono fun ω hω ↦ by
      simp only [Pi.sub_apply]; rw [hω, xiTerm]; ring)
  have h0_eq : ∫ ω, -(tildeXi d ω) ∂expInfMeasure = 0 := by
    rw [integral_neg, integral_tildeXi_eq_zero hd1 hd2, neg_zero]
  have hae_zero : ∀ᵐ ω ∂expInfMeasure, tildeXi d ω = 0 := by
    have hnn : 0 ≤ᵐ[expInfMeasure] (-tildeXi d) :=
      hae_neg.mono fun ω hω ↦ by simp only [Pi.zero_apply, Pi.neg_apply]; linarith
    have h := (integral_eq_zero_iff_of_nonneg_ae hnn hint_t.neg).mp h0_eq
    exact h.mono fun ω hω ↦ by simp only [Pi.neg_apply, Pi.zero_apply] at hω; linarith
  obtain ⟨ω, hlt, heq⟩ := (hae_neg.and hae_zero).exists
  linarith

/-- Proposition 5.4: for $1 < d < 2$, there exist $C > 0$ and $x_0 \in \mathbb{R}$
such that $\mathbb{P}(\xi_d \ge x) \ge \exp(-C x^d)$ for all $x \ge x_0$. -/
theorem tail_lower_bound_xiLimit {d : ℝ} (hd1 : 1 < d) (hd2 : d < 2) :
    ∃ C > 0, ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x →
      Real.exp (-C * x ^ d) ≤ expInfMeasure.real {ω | x ≤ xiLimit d ω} := by
  have hd0 : 0 < d := by linarith
  let μ₁ : ℝ := ∫ ω', (infTailSum 1 ω') ^ (1 / d) ∂expInfMeasure
  have hμ1_nn : 0 ≤ μ₁ := integral_nonneg_of_ae <|
    (ae_nonneg_infTailSum 1).mono fun _ h ↦ Real.rpow_nonneg h _
  let p : ℝ := expInfMeasure.real {ω | 0 ≤ tildeXi d ω}
  have hp_pos : 0 < p := pos_measureReal_tildeXi_nonneg hd1 hd2
  have hp_le : p ≤ 1 := measureReal_le_one
  have hlog_nn : 0 ≤ -Real.log p := neg_nonneg.mpr (Real.log_nonpos hp_pos.le hp_le)
  let C : ℝ := 2 ^ d + (-Real.log p) + 1
  have hC_pos : 0 < C := by positivity
  refine ⟨C, hC_pos, max 1 μ₁, fun x hx ↦ ?_⟩
  have hx1 : 1 ≤ x := (le_max_left 1 μ₁).trans hx
  have hxμ : μ₁ ≤ x := (le_max_right 1 μ₁).trans hx
  have hx0 : 0 ≤ x := by linarith
  let A : Set ExpInfSample := {ω | 0 ≤ tildeXi d ω}
  let B : Set ExpInfSample := {ω | (x + μ₁) ^ d ≤ expInfVar 1 ω}
  have hae_sub : ∀ᵐ ω ∂expInfMeasure, ω ∈ A ∩ B → x ≤ xiLimit d ω := by
    filter_upwards [ae_eq_xiLimit_add_tildeXi hd1 hd2, ae_expInfVar_one_le_infTailSum_one] with
      ω hsplit hE1 ⟨hA, hB⟩
    have hxμ_nn : 0 ≤ x + μ₁ := add_nonneg hx0 hμ1_nn
    have hpow_le : x + μ₁ ≤ (infTailSum 1 ω) ^ (1 / d) := by
      calc x + μ₁ = ((x + μ₁) ^ d) ^ (1 / d) := by
            rw [← Real.rpow_mul hxμ_nn, mul_one_div_cancel hd0.ne', Real.rpow_one]
        _ ≤ (infTailSum 1 ω) ^ (1 / d) :=
            Real.rpow_le_rpow (Real.rpow_nonneg hxμ_nn d) (hB.trans hE1) (by positivity)
    rw [hsplit]; linarith [show 0 ≤ tildeXi d ω from hA]
  have hmono : expInfMeasure.real (A ∩ B) ≤ expInfMeasure.real {ω | x ≤ xiLimit d ω} :=
    ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hae_sub)
  have hinter : expInfMeasure.real (A ∩ B) = p * expInfMeasure.real B := by
    have hA_eq : A = (tildeXi d) ⁻¹' Set.Ici 0 := rfl
    have hB_eq : B = (expInfVar 1) ⁻¹' Set.Ici ((x + μ₁) ^ d) := rfl
    have hind := indepFun_iff_measure_inter_preimage_eq_mul.mp
      (indepFun_expInfVar_one_tildeXi d).symm (Set.Ici 0) (Set.Ici ((x + μ₁) ^ d))
      measurableSet_Ici measurableSet_Ici
    have hind_real := congrArg ENNReal.toReal hind
    rw [ENNReal.toReal_mul] at hind_real
    simpa only [← hA_eq, ← hB_eq, Measure.real, p] using hind_real
  have hE1_tail : Real.exp (-((x + μ₁) ^ d)) ≤ expInfMeasure.real B := by
    have hB_law : expInfMeasure.real B = (expMeasure 1).real (Set.Ici ((x + μ₁) ^ d)) := by
      rw [show B = (expInfVar 1) ⁻¹' Set.Ici ((x + μ₁) ^ d) from rfl,
        ← map_measureReal_apply (measurable_expInfVar 1) measurableSet_Ici,
        (hasLaw_expInfVar 1).map_eq]
    rw [hB_law]
    have hIoi : (expMeasure 1).real (Set.Ioi ((x + μ₁) ^ d)) = Real.exp (-((x + μ₁) ^ d)) := by
      rw [TauCeti.Probability.measureReal_Ioi_expMeasure one_pos,
        ite_eq_left (Real.rpow_nonneg (add_nonneg hx0 hμ1_nn) d), one_mul]
    rw [← hIoi]
    have := isProbabilityMeasure_expMeasure one_pos
    exact measureReal_mono Set.Ioi_subset_Ici_self
  have hxd1 : 1 ≤ x ^ d := Real.one_le_rpow hx1 hd0.le
  have hsum_d : (x + μ₁) ^ d ≤ 2 ^ d * x ^ d := by
    calc (x + μ₁) ^ d ≤ (2 * x) ^ d :=
      Real.rpow_le_rpow (add_nonneg hx0 hμ1_nn) (by linarith) hd0.le
      _ = 2 ^ d * x ^ d := Real.mul_rpow zero_le_two hx0
  have hexp_bound : Real.exp (-C * x ^ d) ≤ p * Real.exp (-((x + μ₁) ^ d)) := by
    calc Real.exp (-C * x ^ d)
        ≤ Real.exp (Real.log p + -((x + μ₁) ^ d)) := by
          refine Real.exp_le_exp.mpr ?_
          have h1 : (-Real.log p) * 1 ≤ (-Real.log p) * x ^ d :=
            mul_le_mul_of_nonneg_left hxd1 hlog_nn
          dsimp [C]; linarith
      _ = p * Real.exp (-((x + μ₁) ^ d)) := by rw [Real.exp_add, Real.exp_log hp_pos]
  exact hexp_bound.trans ((mul_le_mul_of_nonneg_left hE1_tail hp_pos.le).trans (hinter ▸ hmono))

/-- Non-Gaussianity of $\xi_d$ for $1 < d < 2$. -/
theorem not_isGaussian_xiLimit {d : ℝ} (hd1 : 1 < d) (hd2 : d < 2) :
    ¬ IsGaussian (expInfMeasure.map (xiLimit d)) := by
  intro hG
  let μ : Measure ℝ := expInfMeasure.map (xiLimit d)
  let m : ℝ := μ[id]
  let v : ℝ≥0 := Var[id; μ].toNNReal
  have hμ_eq : μ = gaussianReal m v := IsGaussian.eq_gaussianReal μ hG
  obtain ⟨C, hC_pos, x₀, htail⟩ := tail_lower_bound_xiLimit hd1 hd2
  have hμ_real (x : ℝ) : μ.real (Set.Ici x) = expInfMeasure.real {ω | x ≤ xiLimit d ω} := by
    rw [map_measureReal_apply (measurable_xiLimit d) measurableSet_Ici]
    rfl
  by_cases hv : v = 0
  · let x : ℝ := max x₀ (m + 1)
    have h0 : 0 < Real.exp (-C * x ^ d) := Real.exp_pos _
    have hle := (htail x (le_max_left _ _)).trans_eq (hμ_real x).symm
    have hnot : m ∉ Set.Ici x := by simp [x]
    rw [hμ_eq, hv, gaussianReal_zero_var, Measure.real, Measure.dirac_apply' m measurableSet_Ici,
      Set.indicator_of_notMem hnot, ENNReal.toReal_zero] at hle
    linarith
  · have hv_pos : (0 : ℝ) < (v : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
    have hbound : ∀ x : ℝ, max 1 (max x₀ (max (m + 1) (2 * |m| + 1))) ≤ x →
        x ^ (2 - d) ≤ 8 * (v : ℝ) * C := by
      intro x hx
      have hx1 : 1 ≤ x := (le_max_left _ _).trans hx
      have hxx0 : x₀ ≤ x := (le_max_left _ _ |>.trans (le_max_right _ _)).trans hx
      have hxm : m + 1 ≤ x :=
        (le_max_left _ _ |>.trans (le_max_right _ _ |>.trans (le_max_right _ _))).trans hx
      have hxabs : 2 * |m| + 1 ≤ x :=
        (le_max_right _ _ |>.trans (le_max_right _ _ |>.trans (le_max_right _ _))).trans hx
      have hx_pos : 0 < x := by linarith
      let t : ℝ := (x - m) / (v : ℝ)
      have ht_pos : 0 < t := div_pos (by linarith) hv_pos
      have hint_exp : Integrable (fun y : ℝ ↦ Real.exp (t * (id y))) μ := by
        rw [hμ_eq]
        exact integrable_exp_mul_gaussianReal t
      have hchernoff := measure_ge_le_exp_mul_mgf x ht_pos.le hint_exp
      have hmgf : mgf id μ t = Real.exp (m * t + (v : ℝ) * t ^ 2 / 2) := by
        rw [hμ_eq]
        exact mgf_gaussianReal (HasLaw.id (μ := gaussianReal m v)) t
      rw [hmgf, ← Real.exp_add] at hchernoff
      have hexp_eq : -t * x + (m * t + (v : ℝ) * t ^ 2 / 2) = -((x - m) ^ 2 / (2 * (v : ℝ))) := by
        dsimp [t]; field_simp [hv_pos.ne']; ring
      rw [hexp_eq] at hchernoff
      have hcmp : -C * x ^ d ≤ -((x - m) ^ 2 / (2 * (v : ℝ))) :=
        Real.exp_le_exp.mp ((htail x hxx0).trans ((hμ_real x).symm.trans_le hchernoff))
      have hxm_half : x / 2 ≤ x - m := by
        have h1 : m ≤ |m| := le_abs_self m
        linarith
      have hx_sq : x ^ 2 / (8 * (v : ℝ)) ≤ (x - m) ^ 2 / (2 * (v : ℝ)) := by
        have hsq : (x / 2) ^ 2 ≤ (x - m) ^ 2 := pow_le_pow_left₀ (by linarith) hxm_half 2
        calc x ^ 2 / (8 * (v : ℝ)) = (x / 2) ^ 2 / (2 * (v : ℝ)) := by ring
          _ ≤ (x - m) ^ 2 / (2 * (v : ℝ)) := div_le_div_of_nonneg_right hsq (by positivity)
      have hxd_pos : 0 < x ^ d := Real.rpow_pos_of_pos hx_pos d
      have hdiv : x ^ 2 / x ^ d ≤ 8 * (v : ℝ) * C := by
        rw [div_le_iff₀ hxd_pos]
        have hle1 : x ^ 2 / (8 * (v : ℝ)) ≤ C * x ^ d := by linarith
        calc x ^ 2 = 8 * (v : ℝ) * (x ^ 2 / (8 * (v : ℝ))) := by field_simp [hv_pos.ne']
          _ ≤ 8 * (v : ℝ) * (C * x ^ d) := mul_le_mul_of_nonneg_left hle1 (by positivity)
          _ = 8 * (v : ℝ) * C * x ^ d := by ring
      rwa [← Real.rpow_natCast x 2, ← Real.rpow_sub hx_pos, Nat.cast_ofNat] at hdiv
    obtain ⟨x, hx1, hx2⟩ :=
      ((eventually_ge_atTop (max 1 (max x₀ (max (m + 1) (2 * |m| + 1))))).and
        ((tendsto_rpow_atTop (by linarith : 0 < 2 - d)).eventually_gt_atTop
          (8 * (v : ℝ) * C))).exists
    linarith [hbound x hx1]

/-- Non-stability of $\xi_d$ for $1 < d < 2$. -/
theorem not_hasStableDistribution_xiLimit {d : ℝ} (hd1 : 1 < d) (hd2 : d < 2) :
    ¬ HasStableDistribution (xiLimit d) expInfMeasure := fun hstab ↦
  not_isGaussian_xiLimit hd1 hd2
    (isGaussian_of_memLp_of_hasStableDistribution (memLp_two_xiLimit hd1 hd2) hstab)

/-- Distributional convergence of the centered coupled cost
$C_{n,n}^{\mathrm{Wei}} - \mathbb{E}[C_{n,n}^{\mathrm{Wei}}]$ to $\xi_d$ on `ExpInfSample` for
$1 < d < 2$. -/
theorem tendstoInDistribution_infTotalWeibullCost_sub_mean {d : ℝ} (hd1 : 1 < d) (hd2 : d < 2) :
    TendstoInDistribution
      (fun n ω ↦ infTotalWeibullCost d n ω - ∫ ω', infTotalWeibullCost d n ω' ∂expInfMeasure)
      atTop (xiLimit d) (fun _ ↦ expInfMeasure) expInfMeasure := by
  let Y : ℕ → ExpInfSample → ℝ := fun n ω ↦
    infTotalWeibullCost d n ω - ∫ ω', infTotalWeibullCost d n ω' ∂expInfMeasure
  have hY_m (n : ℕ) : Measurable (Y n) :=
    (measurable_infTotalWeibullCost d n).sub measurable_const
  have hY_mem (n : ℕ) : MemLp (Y n) 2 expInfMeasure :=
    (memLp_two_infTotalWeibullCost hd1 n).sub (memLp_const _)
  have h_eLp_eq (n : ℕ) : eLpNorm (Y n - xiLimit d) 2 expInfMeasure =
      ENNReal.ofReal (Real.sqrt (∫ ω, (Y n ω - xiLimit d ω) ^ 2 ∂expInfMeasure)) := by
    have hm : MemLp (Y n - xiLimit d) 2 expInfMeasure := (hY_mem n).sub (memLp_two_xiLimit hd1 hd2)
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
      hm.aestronglyMeasurable]
    simp only [ENNReal.toReal_ofNat]
    have hlint : ∫⁻ ω, ‖(Y n - xiLimit d) ω‖ₑ ^ (2 : ℝ) ∂expInfMeasure =
        ENNReal.ofReal (∫ ω, (Y n ω - xiLimit d ω) ^ 2 ∂expInfMeasure) := by
      have hsq_eq : (fun ω ↦ (Y n - xiLimit d) ω ^ 2) = fun ω ↦ (Y n ω - xiLimit d ω) ^ 2 := rfl
      rw [← hsq_eq, ofReal_integral_eq_lintegral_ofReal hm.integrable_sq
        (ae_of_all _ fun _ ↦ sq_nonneg _)]
      exact lintegral_congr_ae (ae_of_all _ fun ω ↦ enorm_sq_eq_ofReal_sq ((Y n - xiLimit d) ω))
    rw [hlint, ENNReal.ofReal_rpow_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _) (by positivity),
      ← Real.sqrt_eq_rpow]
  have h_cont : Tendsto (fun x : ℝ ↦ ENNReal.ofReal (Real.sqrt x)) (𝓝 0) (𝓝 0) := by
    have ht := (ENNReal.continuous_ofReal.comp Real.continuous_sqrt).continuousAt.tendsto (x := 0)
    simpa only [Function.comp_def, Real.sqrt_zero, ENNReal.ofReal_zero] using ht
  have h_eLp : Tendsto (fun n : ℕ ↦ eLpNorm (Y n - xiLimit d) 2 expInfMeasure) atTop (𝓝 0) :=
    (h_cont.comp (tendsto_integral_sq_sub_infTotalWeibullCost_xiLimit hd1 hd2)).congr
      fun n ↦ (h_eLp_eq n).symm
  exact tendstoInDistribution_of_tendstoInMeasure_properSpace (fun n ↦ (hY_m n).aemeasurable)
    (aemeasurable_xiLimit d) (tendstoInMeasure_of_tendsto_eLpNorm two_ne_zero h_eLp)

/-- Distributional convergence of $C_{n,n}^{\mathrm{Wei}} - \mathbb{E}[C_{n,n}^{\mathrm{Wei}}]$ to
$\xi_d$ under `bipartiteCostMeasure (weibullMeasure d 1) n` for $1 < d < 2$. -/
theorem tendstoInDistribution_totalMatchingCost_sub_mean_weibull {d : ℝ} (hd1 : 1 < d)
    (hd2 : d < 2) :
    have : ∀ n, IsProbabilityMeasure
        (bipartiteCostMeasure (TauCeti.Probability.weibullMeasure d 1) n) := fun n ↦ by
      have := TauCeti.Probability.isProbabilityMeasure_weibullMeasure (by linarith : 0 < d) one_pos
      rw [bipartiteCostMeasure_def]; infer_instance
    TendstoInDistribution
      (fun n ω ↦
        totalMatchingCost ω -
          ∫ ω', totalMatchingCost ω'
            ∂bipartiteCostMeasure (TauCeti.Probability.weibullMeasure d 1) n)
      atTop (xiLimit d)
      (fun n ↦ bipartiteCostMeasure (TauCeti.Probability.weibullMeasure d 1) n)
      expInfMeasure := by
  intro _
  have hd0 : 0 < d := by linarith
  have hinf := tendstoInDistribution_infTotalWeibullCost_sub_mean hd1 hd2
  have hid (n : ℕ) : IdentDistrib
      (fun ω ↦
        totalMatchingCost ω -
          ∫ ω', totalMatchingCost ω'
            ∂bipartiteCostMeasure (TauCeti.Probability.weibullMeasure d 1) n)
      (fun ω' ↦ infTotalWeibullCost d n ω' - ∫ ω'', infTotalWeibullCost d n ω'' ∂expInfMeasure)
      (bipartiteCostMeasure (TauCeti.Probability.weibullMeasure d 1) n) expInfMeasure := by
    have hid0 := (identDistrib_infTotalWeibullCost_totalMatchingCost hd0 n).symm
    rw [hid0.integral_eq]
    exact hid0.comp (measurable_id.sub measurable_const)
  refine ⟨fun n ↦ (hid n).aemeasurable_fst, aemeasurable_xiLimit d, ?_⟩
  exact hinf.tendsto.congr fun n ↦ Subtype.ext ((hid n).map_eq.symm)

/-- Theorem 1.4: for Weibull$(d)$ edge costs with $1 < d < 2$, there exists a
square-integrable, non-Gaussian, non-stable random variable $\xi$ such that
$C_{n,n}^{\mathrm{Wei}} - \mathbb{E}[C_{n,n}^{\mathrm{Wei}}] \stackrel{d}{\to} \xi$ and
$\mathrm{Var}(C_{n,n}^{\mathrm{Wei}}) \to \mathrm{Var}(\xi)$. -/
theorem totalMatchingCost_nonGaussian_fluctuations_weibull {d : ℝ} (hd1 : 1 < d) (hd2 : d < 2) :
    have : ∀ n, IsProbabilityMeasure
        (bipartiteCostMeasure (TauCeti.Probability.weibullMeasure d 1) n) := fun n ↦ by
      have := TauCeti.Probability.isProbabilityMeasure_weibullMeasure (by linarith : 0 < d) one_pos
      rw [bipartiteCostMeasure_def]; infer_instance
    ∃ (Ω' : Type) (_ : MeasurableSpace Ω') (P' : Measure Ω') (_ : IsProbabilityMeasure P')
      (ξ : Ω' → ℝ), MemLp ξ 2 P' ∧ ¬ IsGaussian (P'.map ξ) ∧ ¬ HasStableDistribution ξ P' ∧
      TendstoInDistribution
        (fun n ω ↦
          totalMatchingCost ω -
            ∫ ω', totalMatchingCost ω'
              ∂bipartiteCostMeasure (TauCeti.Probability.weibullMeasure d 1) n)
        atTop ξ (fun n ↦ bipartiteCostMeasure (TauCeti.Probability.weibullMeasure d 1) n) P' ∧
      Tendsto (fun n : ℕ ↦
        Var[totalMatchingCost;
          bipartiteCostMeasure (TauCeti.Probability.weibullMeasure d 1) n])
        atTop (𝓝 Var[ξ; P']) := by
  intro _
  exact ⟨ExpInfSample, inferInstance, expInfMeasure, inferInstance, xiLimit d,
    memLp_two_xiLimit hd1 hd2, not_isGaussian_xiLimit hd1 hd2,
    not_hasStableDistribution_xiLimit hd1 hd2,
    tendstoInDistribution_totalMatchingCost_sub_mean_weibull hd1 hd2,
    tendsto_variance_totalMatchingCost_weibull_lt_two hd1 hd2⟩

end Papers.arxiv_2510_22701
