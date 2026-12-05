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
public import Papers.arxiv_2510_22701.IncompleteBeta
public import Papers.arxiv_2510_22701.WeibullGreedyLaw
public import Papers.arxiv_2510_22701.WeibullTypicalDist

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.Prod
import Papers.arxiv_2510_22701.ExpConcentration
import Papers.arxiv_2510_22701.StableMatching
import TauCeti.Probability.Distributions.Weibull.Basic

/-!
# Typical Matching Cost Moments, $L^p$ Convergence, and Mean Total Cost

Unconditional formalization of the uniform fractional moment bounds (equations (2.3)–(2.4)), the
$L^p$ and moment convergence assertions of Theorem 2.1 for $0 < p < d$, and Corollary 2.2
(`\label{LmeanC}`, asymptotic
mean of the total matching cost for $d > 1$) under standard Lean axioms (`arXiv:2510.22701v2`).

## Main declarations

* `Papers.arxiv_2510_22701.integral_rpow_weibull_matchingCost_le`: uniform $L^p$ moment bound
  $\mathbb{E}[((n + 1)^{1/d} c(v))^p] \le (\pi^2 / 6)^{p/d} + (1 - p/d)^{-1}$ for $0 < p < d$.
* `Papers.arxiv_2510_22701.tendsto_Lp_weibull_coupled`,
  `Papers.arxiv_2510_22701.tendsto_rpow_weibull_matchingCost`: coupled $L^p$ convergence and
  Theorem 2.1 moment convergence $\mathbb{E}[((n + 1)^{1/d} c(v_n))^p] \to
  \frac{p \pi}{d \sin(p \pi / d)}$ for $0 < p < d$.
* `Papers.arxiv_2510_22701.tendsto_integral_totalMatchingCost_weibull`,
  `Papers.arxiv_2510_22701.tendsto_integral_sum_weibullMatchedCost`: Corollary 2.2 for $d > 1$.

## Source correspondence

Corresponds to `matching_rev_11092026.tex` (`arXiv:2510.22701v2`),
Section 2: Theorem 2.1, Corollary 2.2, and
equations `\label{EnYU}`, `\label{momf}`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2510_22701
open scoped Papers.arxiv_2510_22701

/-! ### Uniform Moment Bounds, $L^p$ Convergence, and Corollary 2.2 -/

private lemma integrable_and_integral_rpow_coupled {d p : ℝ} (hd : 0 < d) (hp : 0 < p) (n : ℕ) :
    Integrable (fun z ↦ (((n + 1 : ℕ) : ℝ) ^ (1 / d) * coupledTypicalWeibull d n z) ^ p)
      (uniformIooMeasure.prod (expResampleMeasure (n + 1))) ∧
    ∫ z, (((n + 1 : ℕ) : ℝ) ^ (1 / d) * coupledTypicalWeibull d n z) ^ p
        ∂(uniformIooMeasure.prod (expResampleMeasure (n + 1))) =
      ((n + 1 : ℕ) : ℝ) ^ (p / d - 1) *
        ∑ k ∈ Finset.Icc 1 (n + 1),
          ∫ ω', (expMatchedCost k ω') ^ (p / d) ∂expResampleMeasure (n + 1) := by
  let m : ℝ := ((n + 1 : ℕ) : ℝ)
  let F : ℕ → ExpResampleSample (n + 1) → ℝ :=
    fun k ω' ↦ (m ^ (1 / d) * weibullMatchedCost d k ω') ^ p
  have hF_eq : ∀ k, (F k) =ᵐ[expResampleMeasure (n + 1)]
      fun ω' ↦ m ^ (p / d) * (expMatchedCost k ω') ^ (p / d) := fun k ↦ by
    filter_upwards [ae_nonneg_expMatchedCost (n := n + 1) k] with ω' hω'
    dsimp [F]
    rw [Real.mul_rpow (by positivity) (by rw [weibullMatchedCost_def]; positivity),
      ← Real.rpow_mul (by positivity), one_div_mul_eq_div, weibullMatchedCost_def,
      ← Real.rpow_mul hω', one_div_mul_eq_div]
  have hF_int : ∀ k ∈ Finset.Icc 1 (n + 1), Integrable (F k) (expResampleMeasure (n + 1)) :=
    fun k _ ↦ ((integrable_expMatchedCost_rpow (div_pos hp hd) k).const_mul _).congr
      (hF_eq k).symm
  obtain ⟨hint, heq⟩ := integrable_and_integral_floor_prod hF_int
  have hrew_coupled :
      (fun z ↦ (((n + 1 : ℕ) : ℝ) ^ (1 / d) * coupledTypicalWeibull d n z) ^ p) =
        fun z ↦ F (Nat.floor (((n + 1 : ℕ) : ℝ) * z.1) + 1) z.2 := by
    funext z; dsimp [F, m]; rw [coupledTypicalWeibull_apply]
  refine ⟨hrew_coupled ▸ hint, ?_⟩
  rw [hrew_coupled, heq, Finset.sum_congr rfl fun k _ ↦ (integral_congr_ae (hF_eq k)).trans
    (integral_const_mul _ _), ← Finset.mul_sum, ← mul_assoc, one_div]
  congr 1
  dsimp [m]
  rw [← Real.rpow_neg_one ((n + 1 : ℕ) : ℝ), ← Real.rpow_add (by positivity)]; ring_nf

private lemma integral_expMatchedCost_rpow_le_rpow {m k : ℕ} {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    ∫ ω', (expMatchedCost k ω') ^ r ∂expResampleMeasure m ≤ (expMean m k) ^ r := by
  let P := expResampleMeasure m
  set μ : ℝ := expMean m k
  have hμ_nn : 0 ≤ μ := expMean_nonneg m k
  have hint_y : Integrable (expMatchedCost (n := m) k) P := integrable_expMatchedCost m k
  have hint_yr : Integrable (fun ω' ↦ (expMatchedCost (n := m) k ω') ^ r) P :=
    integrable_expMatchedCost_rpow hr0 k
  rcases eq_or_lt_of_le hμ_nn with hμ0 | hμ_pos
  · have hμ_zero : μ = 0 := hμ0.symm
    have hae0 : expMatchedCost (n := m) k =ᵐ[P] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae (ae_nonneg_expMatchedCost k) hint_y).mp
        (by rw [integral_expMatchedCost]; exact hμ_zero)
    have hae_r0 : (fun ω' ↦ (expMatchedCost (n := m) k ω') ^ r) =ᵐ[P] fun _ ↦ (0 : ℝ) :=
      hae0.mono fun _ h ↦ by simp [h, Real.zero_rpow hr0.ne']
    rw [integral_congr_ae hae_r0, integral_zero, hμ_zero, Real.zero_rpow hr0.ne']
  · have hlin : ∀ {y : ℝ}, 0 ≤ y → y ^ r ≤ r * μ ^ (r - 1) * y + (1 - r) * μ ^ r :=
      fun {y} hy ↦ by
        have hgm := Real.geom_mean_le_arith_mean2_weighted hr0.le (by linarith) hy hμ_pos.le
          (by ring : r + (1 - r) = 1)
        have hmul : y ^ r * μ ^ (1 - r) ≤ r * y + (1 - r) * μ := hgm
        have hμ_pos_r : 0 < μ ^ (1 - r) := Real.rpow_pos_of_pos hμ_pos _
        rw [← le_div_iff₀ hμ_pos_r, add_div] at hmul
        refine hmul.trans_eq ?_
        rw [show r * y / μ ^ (1 - r) = r * μ ^ (r - 1) * y by
          rw [div_eq_mul_inv, ← Real.rpow_neg hμ_pos.le, neg_sub]; ring]
        congr 1
        rw [div_eq_mul_inv, mul_assoc, ← Real.rpow_neg hμ_pos.le, mul_comm μ _,
          ← Real.rpow_add_one hμ_pos.ne' (-(1 - r))]; ring_nf
    calc ∫ ω', (expMatchedCost k ω') ^ r ∂P
        ≤ ∫ ω', (r * μ ^ (r - 1) * expMatchedCost k ω' + (1 - r) * μ ^ r) ∂P :=
          integral_mono_ae hint_yr ((hint_y.const_mul _).add (integrable_const _))
            ((ae_nonneg_expMatchedCost k).mono fun _ h ↦ hlin h)
      _ = r * μ ^ (r - 1) * μ + (1 - r) * μ ^ r := by
          rw [integral_add (hint_y.const_mul _) (integrable_const _), integral_const_mul,
            integral_const, probReal_univ, one_smul, integral_expMatchedCost]
      _ = μ ^ r := by
          have hpow : μ ^ (r - 1) * μ = μ ^ r := by
            rw [← Real.rpow_add_one hμ_pos.ne' (r - 1)]; ring_nf
          calc r * μ ^ (r - 1) * μ + (1 - r) * μ ^ r
              = r * (μ ^ (r - 1) * μ) + (1 - r) * μ ^ r := by ring
            _ = r * μ ^ r + (1 - r) * μ ^ r := by rw [hpow]
            _ = μ ^ r := by ring

private lemma integral_rpow_coupled_le {d p : ℝ} (hp : 0 < p) (hpd : p < d) (n : ℕ) :
    ∫ z, (((n + 1 : ℕ) : ℝ) ^ (1 / d) * coupledTypicalWeibull d n z) ^ p
        ∂(uniformIooMeasure.prod (expResampleMeasure (n + 1))) ≤
      (Real.pi ^ 2 / 6) ^ (p / d) + 1 / (1 - p / d) := by
  have hd : 0 < d := hp.trans hpd
  let r : ℝ := p / d
  have hr0 : 0 < r := div_pos hp hd
  have hr1 : r < 1 := (div_lt_one hd).mpr hpd
  rw [(integrable_and_integral_rpow_coupled hd hp n).2]
  let m : ℕ := n + 1
  have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.succ_pos n
  have hm_r1 : (m : ℝ) ^ (r - 1) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hm_ge1 (by linarith)
  have hsum_split : ∑ k ∈ Finset.Icc 1 m, ∫ ω', (expMatchedCost k ω') ^ r ∂expResampleMeasure m =
      (∫ ω', (expMatchedCost m ω') ^ r ∂expResampleMeasure m) +
        ∑ k ∈ Finset.Ico 1 m, ∫ ω', (expMatchedCost k ω') ^ r ∂expResampleMeasure m := by
    rw [show Finset.Icc 1 m = insert m (Finset.Ico 1 m) by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ico]; omega,
      Finset.sum_insert (by simp)]
  have hterm_last : ∫ ω', (expMatchedCost m ω') ^ r ∂expResampleMeasure m ≤
      (Real.pi ^ 2 / 6) ^ r :=
    (integral_expMatchedCost_rpow_le_rpow hr0 hr1).trans
      (Real.rpow_le_rpow (expMean_nonneg m m) (expMean_le_pi_sq_div_six m m) hr0.le)
  have hj_bound : ∀ j : ℕ, 1 ≤ j →
      ((j : ℝ) ^ (-r)) ≤ (((j : ℝ) ^ (1 - r) - ((j - 1 : ℕ) : ℝ) ^ (1 - r)) / (1 - r)) := by
    intro j hj
    have hj_pos : (0 : ℝ) < (j : ℝ) := by positivity
    have ht_nn : 0 ≤ ((j - 1 : ℕ) : ℝ) / (j : ℝ) := by positivity
    have hgm := Real.geom_mean_le_arith_mean2_weighted (by linarith) hr0.le ht_nn zero_le_one
      (by ring : (1 - r) + r = 1)
    rw [Real.one_rpow, mul_one, mul_one,
      Real.div_rpow (by positivity) hj_pos.le] at hgm
    have hj_sub : (j : ℝ) - ((j - 1 : ℕ) : ℝ) = 1 := by
      rw [Nat.cast_sub hj, Nat.cast_one]; ring
    have hstep : (1 - r) * (j : ℝ)⁻¹ ≤ 1 - ((j - 1 : ℕ) : ℝ) ^ (1 - r) / (j : ℝ) ^ (1 - r) := by
      have hid : (1 - r) * (((j - 1 : ℕ) : ℝ) / (j : ℝ)) + r = 1 - (1 - r) * (j : ℝ)⁻¹ := by
        rw [show ((j - 1 : ℕ) : ℝ) = (j : ℝ) - 1 by linarith [hj_sub]]
        field_simp [hj_pos.ne']; ring
      linarith
    have hj_1r : 0 < (j : ℝ) ^ (1 - r) := Real.rpow_pos_of_pos hj_pos _
    have hmul := mul_le_mul_of_nonneg_right hstep hj_1r.le
    have hmul' : (1 - r) * (j : ℝ) ^ (-r) ≤ (j : ℝ) ^ (1 - r) - ((j - 1 : ℕ) : ℝ) ^ (1 - r) := by
      calc (1 - r) * (j : ℝ) ^ (-r)
          = (1 - r) * ((j : ℝ) ^ (-1 : ℝ) * (j : ℝ) ^ (1 - r)) := by
            rw [← Real.rpow_add hj_pos]; ring_nf
        _ = (1 - r) * (j : ℝ)⁻¹ * (j : ℝ) ^ (1 - r) := by
            rw [Real.rpow_neg_one (j : ℝ), mul_assoc]
        _ ≤ (1 - ((j - 1 : ℕ) : ℝ) ^ (1 - r) / (j : ℝ) ^ (1 - r)) * (j : ℝ) ^ (1 - r) := hmul
        _ = (j : ℝ) ^ (1 - r) - ((j - 1 : ℕ) : ℝ) ^ (1 - r) := by
            rw [sub_mul, one_mul, div_mul_cancel₀ _ hj_1r.ne']
    exact (le_div_iff₀' (by linarith)).mpr hmul'
  have hsum_Ico : ∑ k ∈ Finset.Ico 1 m, ∫ ω', (expMatchedCost k ω') ^ r ∂expResampleMeasure m ≤
      (m : ℝ) ^ (1 - r) / (1 - r) := by
    calc ∑ k ∈ Finset.Ico 1 m, ∫ ω', (expMatchedCost k ω') ^ r ∂expResampleMeasure m
        ≤ ∑ k ∈ Finset.Ico 1 m, (expMean m k) ^ r :=
          Finset.sum_le_sum fun _ _ ↦ integral_expMatchedCost_rpow_le_rpow hr0 hr1
      _ ≤ ∑ k ∈ Finset.Ico 1 m, (((m - k : ℕ) : ℝ)) ^ (-r) := Finset.sum_le_sum fun k hk ↦ by
          rw [Finset.mem_Ico] at hk
          have hup := (expMean_upper_bound hk.1 hk.2).trans (sub_le_self _ (by positivity))
          have hrp := Real.rpow_le_rpow (expMean_nonneg m k) hup hr0.le
          rwa [one_div, Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity)] at hrp
      _ = ∑ j ∈ Finset.Ico 1 m, (j : ℝ) ^ (-r) :=
          Finset.sum_bij (fun k _ ↦ m - k) (fun k hk ↦ by rw [Finset.mem_Ico] at hk ⊢; omega)
            (fun _ h1 _ h2 h ↦ by rw [Finset.mem_Ico] at h1 h2; omega)
            (fun j hj ↦ ⟨m - j, Finset.mem_Ico.mpr ⟨by rw [Finset.mem_Ico] at hj; omega,
              by rw [Finset.mem_Ico] at hj; omega⟩, by rw [Finset.mem_Ico] at hj; omega⟩)
            (fun _ _ ↦ rfl)
      _ ≤ ∑ j ∈ Finset.Ico 1 m, (((j : ℝ) ^ (1 - r) - ((j - 1 : ℕ) : ℝ) ^ (1 - r)) / (1 - r)) :=
          Finset.sum_le_sum fun j hj ↦ hj_bound j (Finset.mem_Ico.mp hj).1
      _ = (∑ j ∈ Finset.range n, (((j + 1 : ℕ) : ℝ) ^ (1 - r) - (j : ℝ) ^ (1 - r))) / (1 - r) := by
          rw [← Finset.sum_div]; congr 1
          exact Finset.sum_bij (fun j _ ↦ j - 1)
            (fun j hj ↦ Finset.mem_range.mpr (by rw [Finset.mem_Ico] at hj; omega))
            (fun _ h1 _ h2 h ↦ by rw [Finset.mem_Ico] at h1 h2; omega)
            (fun j hj ↦ ⟨j + 1, Finset.mem_Ico.mpr ⟨by omega,
              by rw [Finset.mem_range] at hj; omega⟩, Nat.add_sub_cancel j 1⟩)
            (fun j hj ↦ by rw [Finset.mem_Ico] at hj; rw [Nat.sub_add_cancel hj.1])
      _ ≤ (m : ℝ) ^ (1 - r) / (1 - r) := by
          rw [Finset.sum_range_sub (fun j : ℕ ↦ (j : ℝ) ^ (1 - r)), Nat.cast_zero,
            Real.zero_rpow (by linarith), sub_zero]
          refine div_le_div_of_nonneg_right ?_ (by linarith)
          have hle : (n : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr (Nat.le_succ n)
          exact Real.rpow_le_rpow (by positivity) hle (by linarith)
  have hm_mul : (m : ℝ) ^ (r - 1) * ((m : ℝ) ^ (1 - r) / (1 - r)) = 1 / (1 - r) := by
    rw [mul_div_assoc', ← Real.rpow_add (by positivity : (0 : ℝ) < m),
      show r - 1 + (1 - r) = 0 by ring, Real.rpow_zero, one_div]
  calc (m : ℝ) ^ (r - 1) *
        ∑ k ∈ Finset.Icc 1 m, ∫ ω', (expMatchedCost k ω') ^ r ∂expResampleMeasure m
      ≤ (m : ℝ) ^ (r - 1) * ((Real.pi ^ 2 / 6) ^ r + (m : ℝ) ^ (1 - r) / (1 - r)) :=
        mul_le_mul_of_nonneg_left (hsum_split ▸ add_le_add hterm_last hsum_Ico) (by positivity)
    _ ≤ 1 * (Real.pi ^ 2 / 6) ^ r + (m : ℝ) ^ (r - 1) * ((m : ℝ) ^ (1 - r) / (1 - r)) := by
        rw [mul_add]; gcongr
    _ = (Real.pi ^ 2 / 6) ^ r + 1 / (1 - r) := by rw [one_mul, hm_mul]

/-- Uniform moment bound of **Theorem 2.1** (equations (2.3)–(2.4)):
for $0 < p < d$, every $n \in \mathbb{N}$ and vertex $v \in V_{n+1}$,
$\mathbb{E}[((n + 1)^{1/d} c(v))^p] \le (\pi^2 / 6)^{p/d} + (1 - p/d)^{-1}$. -/
theorem integral_rpow_weibull_matchingCost_le {d p : ℝ} (hp : 0 < p) (hpd : p < d)
    {n : ℕ} (v : Fin (n + 1)) :
    ∫ ω, (((n + 1 : ℕ) : ℝ) ^ (1 / d) * matchingCost ω v) ^ p
        ∂bipartiteCostMeasure (TauCeti.Probability.weibullMeasure d 1) (n + 1) ≤
      (Real.pi ^ 2 / 6) ^ (p / d) + 1 / (1 - p / d) := by
  have hd : 0 < d := hp.trans hpd
  have hid := (identDistrib_matchingCost_coupledTypicalWeibull hd v).comp
    (show Measurable fun y : ℝ ↦ (((n + 1 : ℕ) : ℝ) ^ (1 / d) * y) ^ p from
      (measurable_const.mul measurable_id).pow_const p)
  rw [show (fun ω ↦ (((n + 1 : ℕ) : ℝ) ^ (1 / d) * matchingCost ω v) ^ p) =
    (fun y : ℝ ↦ (((n + 1 : ℕ) : ℝ) ^ (1 / d) * y) ^ p) ∘ (fun ω ↦ matchingCost ω v) from rfl,
    hid.integral_eq]
  exact integral_rpow_coupled_le hp hpd n

private lemma integrable_and_integral_limitTypicalVar_rpow {d p : ℝ} (hp : 0 < p) (hpd : p < d)
    (n : ℕ) :
    Integrable (fun z : ℝ × ExpResampleSample (n + 1) ↦ (limitTypicalVar d z.1) ^ p)
      (uniformIooMeasure.prod (expResampleMeasure (n + 1))) ∧
    ∫ z : ℝ × ExpResampleSample (n + 1), (limitTypicalVar d z.1) ^ p
        ∂(uniformIooMeasure.prod (expResampleMeasure (n + 1))) =
      p * Real.pi / (d * Real.sin (p * Real.pi / d)) := by
  have hcongr : (fun u : ℝ ↦ (limitTypicalVar d u) ^ p) =ᵐ[uniformIooMeasure]
      fun u ↦ (limitTypicalVar 1 u) ^ (p / d) := by
    rw [uniformIooMeasure_def]
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    have hnn : 0 ≤ u / (1 - u) := div_nonneg hu.1.le (sub_nonneg.mpr hu.2.le)
    rw [limitTypicalVar_apply, limitTypicalVar_apply, div_one, Real.rpow_one,
      ← Real.rpow_mul hnn, one_div_mul_eq_div]
  have hint_u : Integrable (fun u : ℝ ↦ (limitTypicalVar d u) ^ p) uniformIooMeasure :=
    (hasTypicalLimitLaw_limitTypicalVar.integrable_rpow hp hpd).congr hcongr.symm
  have heq_u : ∫ u : ℝ, (limitTypicalVar d u) ^ p ∂uniformIooMeasure =
      p * Real.pi / (d * Real.sin (p * Real.pi / d)) :=
    (integral_congr_ae hcongr).trans (hasTypicalLimitLaw_limitTypicalVar.integral_rpow hp hpd)
  have hmp := measurePreserving_fst (μ := uniformIooMeasure) (ν := expResampleMeasure (n + 1))
  have hint_prod : Integrable (fun z : ℝ × ExpResampleSample (n + 1) ↦ (limitTypicalVar d z.1) ^ p)
      (uniformIooMeasure.prod (expResampleMeasure (n + 1))) :=
    hmp.integrable_comp_of_integrable hint_u
  refine ⟨hint_prod, ?_⟩
  rw [integral_prod _ hint_prod]
  simp_rw [integral_const, probReal_univ, one_smul]
  exact heq_u

private lemma rpow_sub_le_two_rpow {r : ℝ} (hr : 0 < r) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    |a - b| ^ r ≤ (2 : ℝ) ^ r * (a ^ r + b ^ r) := by
  have hab : |a - b| ≤ 2 * max a b := by
    rw [abs_sub_le_iff]; constructor <;> linarith [le_max_left a b, le_max_right a b]
  have hrpow := Real.rpow_le_rpow (abs_nonneg _) hab hr.le
  rw [Real.mul_rpow zero_le_two (le_max_iff.mpr (Or.inl ha))] at hrpow
  refine hrpow.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  rcases le_total a b with h | h
  · rw [max_eq_right h]; linarith [Real.rpow_nonneg ha r]
  · rw [max_eq_left h]; linarith [Real.rpow_nonneg hb r]

private lemma ae_nonneg_coupledTypicalWeibull (d : ℝ) (n : ℕ) :
    ∀ᵐ z ∂(uniformIooMeasure.prod (expResampleMeasure (n + 1))),
      0 ≤ coupledTypicalWeibull d n z := by
  have hprob : IsProbabilityMeasure (expResampleMeasure (n + 1)) :=
    instIsProbabilityMeasureExpResample (n + 1)
  have hfin : IsFiniteMeasure (expResampleMeasure (n + 1)) :=
    ⟨by simp [hprob.measure_univ]⟩
  have hsf : SFinite (expResampleMeasure (n + 1)) :=
    @instSFiniteOfSigmaFinite _ _ _ (@IsFiniteMeasure.toSigmaFinite _ _ _ hfin)
  have hmp : MeasurePreserving Prod.snd
      (uniformIooMeasure.prod (expResampleMeasure (n + 1))) (expResampleMeasure (n + 1)) :=
    @measurePreserving_snd _ _ _ _ uniformIooMeasure
      (expResampleMeasure (n + 1)) hsf inferInstance
  have hae : ∀ᵐ ω' ∂expResampleMeasure (n + 1), ∀ k : ℕ, 0 ≤ expMatchedCost k ω' :=
    ae_all_iff.mpr fun k ↦ ae_nonneg_expMatchedCost k
  filter_upwards [hmp.quasiMeasurePreserving.ae hae] with z hz
  rw [coupledTypicalWeibull_apply, weibullMatchedCost_def]
  exact Real.rpow_nonneg (hz _) _

private lemma ae_nonneg_limitTypicalVar (d : ℝ) (n : ℕ) :
    ∀ᵐ z ∂(uniformIooMeasure.prod (expResampleMeasure (n + 1))),
      0 ≤ limitTypicalVar d z.1 := by
  have hB_u : ∀ᵐ u ∂uniformIooMeasure, 0 ≤ limitTypicalVar d u := by
    rw [uniformIooMeasure_def]
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    rw [limitTypicalVar_apply]
    exact Real.rpow_nonneg (div_nonneg hu.1.le (sub_nonneg.mpr hu.2.le)) _
  exact (measurePreserving_fst (μ := uniformIooMeasure)
    (ν := expResampleMeasure (n + 1))).quasiMeasurePreserving.ae hB_u

/-- Coupled $L^p$ convergence in **Theorem 2.1**: for $0 < p < d$,
$(n + 1)^{1/d} \widetilde{Y}_{\lfloor (n + 1) U \rfloor + 1} \to W^{1/d}$ in $L^p$. -/
theorem tendsto_Lp_weibull_coupled {d p : ℝ} (hp : 0 < p) (hpd : p < d) :
    Tendsto (fun n : ℕ ↦
        ∫ z, |((n + 1 : ℕ) : ℝ) ^ (1 / d) * coupledTypicalWeibull d n z - limitTypicalVar d z.1| ^ p
          ∂(uniformIooMeasure.prod (expResampleMeasure (n + 1))))
      atTop (𝓝 0) := by
  have hd : 0 < d := hp.trans hpd
  let r : ℝ := (p + d) / 2
  have hpr : p < r := by dsimp [r]; linarith
  have hrd : r < d := by dsimp [r]; linarith
  have hr0 : 0 < r := hp.trans hpr
  let M : ℝ := (2 : ℝ) ^ r *
    (((Real.pi ^ 2 / 6) ^ (r / d) + 1 / (1 - r / d)) +
      r * Real.pi / (d * Real.sin (r * Real.pi / d)))
  have hM_nn : 0 ≤ M := by
    have hnn : 0 ≤ ∫ u, (limitTypicalVar 1 u) ^ (r / d) ∂uniformIooMeasure := by
      rw [uniformIooMeasure_def]
      refine setIntegral_nonneg measurableSet_Ioo fun u hu ↦ Real.rpow_nonneg ?_ _
      rw [limitTypicalVar_apply, div_one, Real.rpow_one]
      exact div_nonneg hu.1.le (sub_nonneg.mpr hu.2.le)
    rw [hasTypicalLimitLaw_limitTypicalVar.integral_rpow hr0 hrd] at hnn
    have : 0 ≤ (Real.pi ^ 2 / 6) ^ (r / d) + 1 / (1 - r / d) :=
      add_nonneg (by positivity) (div_nonneg zero_le_one (sub_pos.mpr ((div_lt_one hd).mpr hrd)).le)
    positivity
  rw [Metric.tendsto_atTop]
  intro ε hε
  let η : ℝ := min 1 ((ε / 3) ^ (1 / p))
  have hη_pos : 0 < η := lt_min zero_lt_one (Real.rpow_pos_of_pos (by positivity) _)
  have hηp : η ^ p ≤ ε / 3 := by
    calc η ^ p ≤ ((ε / 3) ^ (1 / p)) ^ p := Real.rpow_le_rpow hη_pos.le (min_le_right _ _) hp.le
      _ = ε / 3 := by rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hp.ne', Real.rpow_one]
  let K : ℝ := max 1 ((3 * (M + 1) / ε) ^ (1 / (r - p)))
  have hK_pos : 0 < K := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hKrM : K ^ (p - r) * M ≤ ε / 3 := by
    have hKrp : K ^ (r - p) ≥ 3 * (M + 1) / ε := by
      calc 3 * (M + 1) / ε
          = ((3 * (M + 1) / ε) ^ (1 / (r - p))) ^ (r - p) := by
            rw [← Real.rpow_mul (by positivity), one_div_mul_cancel (sub_pos.mpr hpr).ne',
              Real.rpow_one]
        _ ≤ K ^ (r - p) := Real.rpow_le_rpow (by positivity) (le_max_right _ _) (by linarith)
    calc K ^ (p - r) * M = M / K ^ (r - p) := by
          rw [show p - r = -(r - p) by ring, Real.rpow_neg hK_pos.le, mul_comm, div_eq_mul_inv]
      _ ≤ M / (3 * (M + 1) / ε) := div_le_div_of_nonneg_left hM_nn (by positivity) hKrp
      _ = (M / (M + 1)) * (ε / 3) := by field_simp [hε.ne']
      _ ≤ 1 * (ε / 3) := mul_le_mul_of_nonneg_right ((div_le_one (by linarith)).mpr (by linarith))
          (by positivity)
      _ = ε / 3 := one_mul _
  have hKp_pos : 0 < K ^ p := Real.rpow_pos_of_pos hK_pos p
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (tendsto_measureReal_coupledTypicalWeibull_sub d hη_pos)
    (ε / (3 * K ^ p)) (by positivity)
  refine ⟨N, fun n hn ↦ ?_⟩
  let P := uniformIooMeasure.prod (expResampleMeasure (n + 1))
  let A : ℝ × ExpResampleSample (n + 1) → ℝ :=
    fun z ↦ ((n + 1 : ℕ) : ℝ) ^ (1 / d) * coupledTypicalWeibull d n z
  let B : ℝ × ExpResampleSample (n + 1) → ℝ := fun z ↦ limitTypicalVar d z.1
  have hA_int_r : Integrable (fun z ↦ (A z) ^ r) P :=
    (integrable_and_integral_rpow_coupled hd hr0 n).1
  obtain ⟨hB_int_r, hB_eq⟩ := integrable_and_integral_limitTypicalVar_rpow hr0 hrd n
  have hA_nn : ∀ᵐ z ∂P, 0 ≤ A z :=
    (ae_nonneg_coupledTypicalWeibull d n).mono fun _ hz ↦ mul_nonneg (by positivity) hz
  have hB_nn : ∀ᵐ z ∂P, 0 ≤ B z := ae_nonneg_limitTypicalVar d n
  have hAB_r_int : Integrable (fun z ↦ |A z - B z| ^ r) P :=
    ((hA_int_r.add hB_int_r).const_mul ((2 : ℝ) ^ r)).mono'
      ((((measurable_const.mul (measurable_coupledTypicalWeibull d n)).sub
        ((measurable_limitTypicalVar d).comp measurable_fst)).norm).pow_const
          r).aestronglyMeasurable
      (by filter_upwards [hA_nn, hB_nn] with z ha hb
          rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
          exact rpow_sub_le_two_rpow hr0 ha hb)
  have hAB_r_le : ∫ z, |A z - B z| ^ r ∂P ≤ M := by
    calc ∫ z, |A z - B z| ^ r ∂P
        ≤ ∫ z, (2 : ℝ) ^ r * ((A z) ^ r + (B z) ^ r) ∂P :=
          integral_mono_ae hAB_r_int ((hA_int_r.add hB_int_r).const_mul _)
            (by filter_upwards [hA_nn, hB_nn] with z ha hb; exact rpow_sub_le_two_rpow hr0 ha hb)
      _ = (2 : ℝ) ^ r * (∫ z, (A z) ^ r ∂P + ∫ z, (B z) ^ r ∂P) := by
          rw [integral_const_mul, integral_add hA_int_r hB_int_r]
      _ ≤ M := mul_le_mul_of_nonneg_left
          (add_le_add (integral_rpow_coupled_le hr0 hrd n) hB_eq.le) (by positivity)
  let S : Set (ℝ × ExpResampleSample (n + 1)) := {z | η ≤ |A z - B z|}
  have hS_meas : MeasurableSet S := measurableSet_le measurable_const
    (((measurable_const.mul (measurable_coupledTypicalWeibull d n)).sub
      ((measurable_limitTypicalVar d).comp measurable_fst)).norm)
  let G : ℝ × ExpResampleSample (n + 1) → ℝ :=
    fun z ↦ η ^ p + K ^ p * S.indicator (fun _ ↦ 1) z + K ^ (p - r) * |A z - B z| ^ r
  have hG_int : Integrable G P :=
    ((integrable_const _).add (((integrable_const (1 : ℝ)).indicator hS_meas).const_mul _)).add
      (hAB_r_int.const_mul _)
  have hpt_le : ∀ z, |A z - B z| ^ p ≤ G z := fun z ↦ by
    dsimp [G]; set t := |A z - B z|
    by_cases htη : η ≤ t
    · rcases le_or_gt t K with htK | hKt
      · have : t ^ p ≤ K ^ p := Real.rpow_le_rpow (abs_nonneg _) htK hp.le
        rw [Set.indicator_of_mem htη, mul_one]
        linarith [Real.rpow_nonneg hη_pos.le p, mul_nonneg (Real.rpow_nonneg hK_pos.le (p - r))
          (Real.rpow_nonneg (abs_nonneg (A z - B z)) r)]
      · have hpow : t ^ p ≤ K ^ (p - r) * t ^ r := by
          have ht_pos : 0 < t := hK_pos.trans hKt
          calc t ^ p = t ^ (p - r) * t ^ r := by rw [← Real.rpow_add ht_pos]; ring_nf
            _ ≤ K ^ (p - r) * t ^ r := mul_le_mul_of_nonneg_right
                ((Real.rpow_le_rpow_iff_of_neg ht_pos hK_pos (by linarith)).mpr hKt.le)
                (Real.rpow_nonneg ht_pos.le r)
        linarith [Real.rpow_nonneg hη_pos.le p, mul_nonneg hKp_pos.le
          (Set.indicator_nonneg (s := S) (fun _ _ ↦ zero_le_one) z)]
    · push Not at htη
      have hpow : t ^ p ≤ η ^ p := Real.rpow_le_rpow (abs_nonneg _) htη.le hp.le
      linarith [mul_nonneg hKp_pos.le (Set.indicator_nonneg (s := S) (fun _ _ ↦ zero_le_one) z),
        mul_nonneg (Real.rpow_nonneg hK_pos.le (p - r))
          (Real.rpow_nonneg (abs_nonneg (A z - B z)) r)]
  have hAB_p_int : Integrable (fun z ↦ |A z - B z| ^ p) P :=
    hG_int.mono' ((((measurable_const.mul (measurable_coupledTypicalWeibull d n)).sub
      ((measurable_limitTypicalVar d).comp measurable_fst)).norm).pow_const p).aestronglyMeasurable
      (Filter.Eventually.of_forall fun z ↦ by
        rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]; exact hpt_le z)
  have hS_meas_lt : P.real S < ε / (3 * K ^ p) := by
    have := hN n hn; rwa [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg] at this
  have hint_nonneg : 0 ≤ ∫ z, |A z - B z| ^ p ∂P :=
    integral_nonneg fun z ↦ Real.rpow_nonneg (abs_nonneg _) _
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hint_nonneg]
  calc ∫ z, |A z - B z| ^ p ∂P
      ≤ ∫ z, G z ∂P := integral_mono hAB_p_int hG_int hpt_le
    _ = η ^ p + K ^ p * P.real S + K ^ (p - r) * ∫ z, |A z - B z| ^ r ∂P := by
        have hint1 : Integrable (fun z ↦ η ^ p + K ^ p * S.indicator (fun _ ↦ (1 : ℝ)) z) P :=
          (integrable_const _).add (((integrable_const (1 : ℝ)).indicator hS_meas).const_mul _)
        dsimp [G]
        rw [integral_add hint1 (hAB_r_int.const_mul _),
          integral_add (integrable_const _)
            (((integrable_const (1 : ℝ)).indicator hS_meas).const_mul _),
          integral_const, probReal_univ, one_smul, integral_const_mul,
          show (fun a ↦ S.indicator (fun _ ↦ (1 : ℝ)) a) = S.indicator 1 from rfl,
          integral_indicator_one hS_meas, integral_const_mul]
    _ < ε / 3 + K ^ p * (ε / (3 * K ^ p)) + K ^ (p - r) * M := by
        have h1 : η ^ p + K ^ p * P.real S < ε / 3 + K ^ p * (ε / (3 * K ^ p)) :=
          add_lt_add_of_le_of_lt hηp (mul_lt_mul_of_pos_left hS_meas_lt hKp_pos)
        linarith [mul_le_mul_of_nonneg_left hAB_r_le (Real.rpow_nonneg hK_pos.le (p - r))]
    _ ≤ ε := by
        have hKp_cancel : K ^ p * (ε / (3 * K ^ p)) = ε / 3 := by field_simp [hKp_pos.ne']
        linarith

private lemma abs_rpow_sub_rpow_le {p δ a b : ℝ} (hp : 0 < p) (hδ : 0 < δ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) :
    |a ^ p - b ^ p| ≤ max 1 (δ ^ (1 - p)) * |a - b| ^ p +
      max 0 (p - 1) * δ * (2 ^ p * (a ^ p + b ^ p)) := by
  by_cases hp1 : p ≤ 1
  · have h1 : |a ^ p - b ^ p| ≤ |a - b| ^ p := by
      wlog hab : b ≤ a generalizing a b
      · rw [abs_sub_comm, abs_sub_comm a b]; exact this hb ha (le_of_not_ge hab)
      have hsub : a ^ p - b ^ p ≤ (a - b) ^ p := by
        have h := Real.rpow_add_le_add_rpow (sub_nonneg.mpr hab) hb hp.le hp1
        rw [sub_add_cancel] at h
        linarith
      rw [abs_of_nonneg (sub_nonneg.mpr (Real.rpow_le_rpow hb hab hp.le)),
        abs_of_nonneg (sub_nonneg.mpr hab)]
      exact hsub
    refine h1.trans (le_add_of_le_of_nonneg
      (le_mul_of_one_le_left (Real.rpow_nonneg (abs_nonneg _) _) (le_max_left _ _))
      (by positivity))
  · push Not at hp1
    have hmean : |a ^ p - b ^ p| ≤ p * (a + b) ^ (p - 1) * |a - b| := by
      wlog hab : b ≤ a generalizing a b
      · rw [abs_sub_comm, add_comm a b, abs_sub_comm a b]; exact this hb ha (le_of_not_ge hab)
      rcases eq_or_lt_of_le hab with rfl | hlt
      · simp
      · have hcont : ContinuousOn (fun t : ℝ ↦ t ^ p) (Icc b a) := fun t _ ↦
          (Real.continuousAt_rpow_const t p (Or.inr hp.le)).continuousWithinAt
        have hderiv : ∀ t ∈ Ioo b a, HasDerivAt (fun x : ℝ ↦ x ^ p) (p * t ^ (p - 1)) t :=
          fun t ht ↦ Real.hasDerivAt_rpow_const (Or.inl (hb.trans_lt ht.1).ne')
        obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ ↦ t ^ p) _ hlt hcont hderiv
        have hc_nn : 0 ≤ c := hb.trans hc.1.le
        have hcp : c ^ (p - 1) ≤ (a + b) ^ (p - 1) :=
          Real.rpow_le_rpow hc_nn (by linarith [hc.2]) (by linarith)
        rw [abs_of_nonneg (sub_nonneg.mpr (Real.rpow_le_rpow hb hab hp.le)),
          abs_of_nonneg (sub_nonneg.mpr hab)]
        have heq := (div_eq_iff (sub_pos.mpr hlt).ne').mp hslope.symm
        calc a ^ p - b ^ p = p * c ^ (p - 1) * (a - b) := heq
          _ ≤ p * (a + b) ^ (p - 1) * (a - b) := by gcongr
    have hgm := Real.geom_mean_le_arith_mean2_weighted (by positivity : 0 ≤ 1 / p)
      (by linarith [inv_lt_one_of_one_lt₀ hp1, show 1 / p = p⁻¹ from one_div p] : 0 ≤ 1 - 1 / p)
      (by positivity : 0 ≤ (δ ^ (1 - p) * |a - b| ^ p))
      (by positivity : 0 ≤ δ * (a + b) ^ p) (by ring)
    have hprod : (δ ^ (1 - p) * |a - b| ^ p) ^ (1 / p) * (δ * (a + b) ^ p) ^ (1 - 1 / p) =
        |a - b| * (a + b) ^ (p - 1) := by
      rw [Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow hδ.le (by positivity),
        ← Real.rpow_mul hδ.le, ← Real.rpow_mul (abs_nonneg _), mul_one_div_cancel hp.ne',
        Real.rpow_one, ← Real.rpow_mul (by positivity),
        show p * (1 - 1 / p) = p - 1 by field_simp [hp.ne'],
        show |a - b| * (a + b) ^ (p - 1) = (δ ^ ((1 - p) * (1 / p)) * δ ^ (1 - 1 / p)) *
          (|a - b| * (a + b) ^ (p - 1)) by
          rw [← Real.rpow_add hδ, show (1 - p) * (1 / p) + (1 - 1 / p) = 0 by
            field_simp [hp.ne']; ring, Real.rpow_zero, one_mul]]
      ring
    rw [hprod] at hgm
    have hpow_sum : (a + b) ^ p ≤ 2 ^ p * (a ^ p + b ^ p) := by
      have hab' : a + b ≤ 2 * max a b := by linarith [le_max_left a b, le_max_right a b]
      calc (a + b) ^ p ≤ (2 * max a b) ^ p := Real.rpow_le_rpow (by positivity) hab' hp.le
        _ = 2 ^ p * (max a b) ^ p := Real.mul_rpow zero_le_two (le_max_iff.mpr (Or.inl ha))
        _ ≤ 2 ^ p * (a ^ p + b ^ p) := mul_le_mul_of_nonneg_left
            (by rcases le_total a b with h | h
                · rw [max_eq_right h]; linarith [Real.rpow_nonneg ha p]
                · rw [max_eq_left h]; linarith [Real.rpow_nonneg hb p]) (by positivity)
    have hscale : p * (|a - b| * (a + b) ^ (p - 1)) ≤
        δ ^ (1 - p) * |a - b| ^ p + max 0 (p - 1) * δ * (2 ^ p * (a ^ p + b ^ p)) := by
      have hm := mul_le_mul_of_nonneg_left hgm hp.le
      rw [mul_add] at hm
      have hc1 : p * (1 / p * (δ ^ (1 - p) * |a - b| ^ p)) = δ ^ (1 - p) * |a - b| ^ p := by
        field_simp [hp.ne']
      have hc2 : p * ((1 - 1 / p) * (δ * (a + b) ^ p)) =
          max 0 (p - 1) * δ * (a + b) ^ p := by
        rw [max_eq_right (sub_pos.mpr hp1).le]; field_simp [hp.ne']
      rw [hc1, hc2] at hm
      calc p * (|a - b| * (a + b) ^ (p - 1))
          ≤ δ ^ (1 - p) * |a - b| ^ p + max 0 (p - 1) * δ * (a + b) ^ p := hm
        _ ≤ δ ^ (1 - p) * |a - b| ^ p + max 0 (p - 1) * δ * (2 ^ p * (a ^ p + b ^ p)) := by
            gcongr
    calc |a ^ p - b ^ p| ≤ p * (a + b) ^ (p - 1) * |a - b| := hmean
      _ = p * (|a - b| * (a + b) ^ (p - 1)) := by ring
      _ ≤ δ ^ (1 - p) * |a - b| ^ p + max 0 (p - 1) * δ * (2 ^ p * (a ^ p + b ^ p)) := hscale
      _ ≤ max 1 (δ ^ (1 - p)) * |a - b| ^ p +
          max 0 (p - 1) * δ * (2 ^ p * (a ^ p + b ^ p)) := by
          gcongr; exact le_max_right _ _

/-- **Theorem 2.1 ($L^p$ moment convergence)**: for $0 < p < d$
and any vertex sequence $v_n \in V_{n+1}$,
$\mathbb{E}[((n + 1)^{1/d} c(v_n))^p] \to \frac{p \pi}{d \sin(p \pi / d)}$. -/
theorem tendsto_rpow_weibull_matchingCost {d p : ℝ} (hp : 0 < p) (hpd : p < d)
    (v : ∀ n : ℕ, Fin (n + 1)) :
    Tendsto (fun n : ℕ ↦
        ∫ ω, (((n + 1 : ℕ) : ℝ) ^ (1 / d) * matchingCost ω (v n)) ^ p
          ∂bipartiteCostMeasure (TauCeti.Probability.weibullMeasure d 1) (n + 1))
      atTop (𝓝 (p * Real.pi / (d * Real.sin (p * Real.pi / d)))) := by
  have hd : 0 < d := hp.trans hpd
  let L : ℝ := p * Real.pi / (d * Real.sin (p * Real.pi / d))
  let M : ℝ := (2 : ℝ) ^ p * (((Real.pi ^ 2 / 6) ^ (p / d) + 1 / (1 - p / d)) + L)
  have hM_nn : 0 ≤ M := by
    have hnn : 0 ≤ ∫ u, (limitTypicalVar 1 u) ^ (p / d) ∂uniformIooMeasure := by
      rw [uniformIooMeasure_def]
      refine setIntegral_nonneg measurableSet_Ioo fun u hu ↦ Real.rpow_nonneg ?_ _
      rw [limitTypicalVar_apply, div_one, Real.rpow_one]
      exact div_nonneg hu.1.le (sub_nonneg.mpr hu.2.le)
    rw [hasTypicalLimitLaw_limitTypicalVar.integral_rpow hp hpd] at hnn
    have : 0 ≤ (Real.pi ^ 2 / 6) ^ (p / d) + 1 / (1 - p / d) :=
      add_nonneg (by positivity) (div_nonneg zero_le_one (sub_pos.mpr ((div_lt_one hd).mpr hpd)).le)
    positivity
  have hrew : ∀ n : ℕ, ∫ ω, (((n + 1 : ℕ) : ℝ) ^ (1 / d) * matchingCost ω (v n)) ^ p
        ∂bipartiteCostMeasure (TauCeti.Probability.weibullMeasure d 1) (n + 1) =
      ∫ z, (((n + 1 : ℕ) : ℝ) ^ (1 / d) * coupledTypicalWeibull d n z) ^ p
        ∂(uniformIooMeasure.prod (expResampleMeasure (n + 1))) := fun n ↦
    ((identDistrib_matchingCost_coupledTypicalWeibull hd (v n)).comp
      (show Measurable fun y : ℝ ↦ (((n + 1 : ℕ) : ℝ) ^ (1 / d) * y) ^ p from
        (measurable_const.mul measurable_id).pow_const p)).integral_eq
  simp_rw [hrew]
  rw [Metric.tendsto_atTop]
  intro ε hε
  let δ : ℝ := ε / (2 * (max 0 (p - 1) * (M + 1) + 1))
  have hδ_pos : 0 < δ := by positivity
  let C : ℝ := max 1 (δ ^ (1 - p))
  have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (tendsto_Lp_weibull_coupled hp hpd)
    (ε / (2 * C)) (by positivity)
  refine ⟨N, fun n hn ↦ ?_⟩
  let P := uniformIooMeasure.prod (expResampleMeasure (n + 1))
  let A : ℝ × ExpResampleSample (n + 1) → ℝ :=
    fun z ↦ ((n + 1 : ℕ) : ℝ) ^ (1 / d) * coupledTypicalWeibull d n z
  let B : ℝ × ExpResampleSample (n + 1) → ℝ := fun z ↦ limitTypicalVar d z.1
  have hA_int : Integrable (fun z ↦ (A z) ^ p) P := (integrable_and_integral_rpow_coupled hd hp n).1
  obtain ⟨hB_int, hB_eq⟩ := integrable_and_integral_limitTypicalVar_rpow hp hpd n
  have hA_nn : ∀ᵐ z ∂P, 0 ≤ A z :=
    (ae_nonneg_coupledTypicalWeibull d n).mono fun _ hz ↦ mul_nonneg (by positivity) hz
  have hB_nn : ∀ᵐ z ∂P, 0 ≤ B z := ae_nonneg_limitTypicalVar d n
  have hAB_p_int : Integrable (fun z ↦ |A z - B z| ^ p) P :=
    ((hA_int.add hB_int).const_mul ((2 : ℝ) ^ p)).mono'
      ((((measurable_const.mul (measurable_coupledTypicalWeibull d n)).sub
        ((measurable_limitTypicalVar d).comp measurable_fst)).norm).pow_const
          p).aestronglyMeasurable
      (by filter_upwards [hA_nn, hB_nn] with z ha hb
          rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
          exact rpow_sub_le_two_rpow hp ha hb)
  have hdiff_int : Integrable (fun z ↦ C * |A z - B z| ^ p +
      max 0 (p - 1) * δ * (2 ^ p * ((A z) ^ p + (B z) ^ p))) P :=
    (hAB_p_int.const_mul C).add (((hA_int.add hB_int).const_mul _).const_mul _)
  have hnorm_le : ‖∫ z, ((A z) ^ p - (B z) ^ p) ∂P‖ ≤
      ∫ z, (C * |A z - B z| ^ p + max 0 (p - 1) * δ * (2 ^ p * ((A z) ^ p + (B z) ^ p))) ∂P := by
    refine (norm_integral_le_integral_norm _).trans (integral_mono_ae
      ((hA_int.sub hB_int).norm) hdiff_int ?_)
    filter_upwards [hA_nn, hB_nn] with z ha hb
    simpa only [Real.norm_eq_abs] using abs_rpow_sub_rpow_le hp hδ_pos ha hb
  have hLp_lt : ∫ z, |A z - B z| ^ p ∂P < ε / (2 * C) := by
    have := hN n hn
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun z ↦
      Real.rpow_nonneg (abs_nonneg _) _)] at this
  have hsum_le : (2 : ℝ) ^ p * (∫ z, (A z) ^ p ∂P + ∫ z, (B z) ^ p ∂P) ≤ M :=
    mul_le_mul_of_nonneg_left (add_le_add (integral_rpow_coupled_le hp hpd n) hB_eq.le)
      (by positivity)
  change |∫ z, (A z) ^ p ∂P - L| < ε
  change ∫ z, (B z) ^ p ∂P = L at hB_eq
  rw [← hB_eq, ← integral_sub hA_int hB_int, ← Real.norm_eq_abs]
  calc ‖∫ z, ((A z) ^ p - (B z) ^ p) ∂P‖
      ≤ ∫ z, (C * |A z - B z| ^ p + max 0 (p - 1) * δ * (2 ^ p * ((A z) ^ p + (B z) ^ p))) ∂P :=
        hnorm_le
    _ = C * ∫ z, |A z - B z| ^ p ∂P +
          max 0 (p - 1) * δ * ((2 : ℝ) ^ p * (∫ z, (A z) ^ p ∂P + ∫ z, (B z) ^ p ∂P)) := by
        have hint_sum : Integrable (fun z ↦ (2 : ℝ) ^ p * ((A z) ^ p + (B z) ^ p)) P :=
          (hA_int.add hB_int).const_mul _
        have hint_tail : Integrable
            (fun z ↦ max 0 (p - 1) * δ * ((2 : ℝ) ^ p * ((A z) ^ p + (B z) ^ p))) P :=
          hint_sum.const_mul _
        rw [integral_add (hAB_p_int.const_mul C) hint_tail, integral_const_mul,
          integral_const_mul, integral_const_mul, integral_add hA_int hB_int]
    _ < C * (ε / (2 * C)) + max 0 (p - 1) * δ * M := by
        have h1 : C * ∫ z, |A z - B z| ^ p ∂P < C * (ε / (2 * C)) :=
          mul_lt_mul_of_pos_left hLp_lt hC_pos
        linarith [mul_le_mul_of_nonneg_left hsum_le (by positivity : 0 ≤ max 0 (p - 1) * δ)]
    _ ≤ ε := by
        have hC_cancel : C * (ε / (2 * C)) = ε / 2 := by field_simp [hC_pos.ne']
        have hδ_le : max 0 (p - 1) * δ * M ≤ ε / 2 := by
          have hden : 0 < max 0 (p - 1) * (M + 1) + 1 := by positivity
          dsimp [δ]
          rw [show max 0 (p - 1) * (ε / (2 * (max 0 (p - 1) * (M + 1) + 1))) * M =
            (max 0 (p - 1) * M / (max 0 (p - 1) * (M + 1) + 1)) * (ε / 2) by
              field_simp [hden.ne']]
          refine mul_le_of_le_one_left (by positivity) ((div_le_one hden).mpr ?_)
          nlinarith [le_max_left (0 : ℝ) (p - 1)]
        linarith

/-- **Corollary 2.2**: for $d > 1$,
$\frac{\mathbb{E}[C_{n,n}^{\mathrm{Wei}}]}{n^{1 - 1/d}} \to \frac{\pi}{d \sin(\pi / d)}$. -/
theorem tendsto_integral_totalMatchingCost_weibull {d : ℝ} (hd : 1 < d) :
    Tendsto (fun n : ℕ ↦
        (∫ ω, totalMatchingCost ω
          ∂bipartiteCostMeasure (TauCeti.Probability.weibullMeasure d 1) n) /
          (n : ℝ) ^ (1 - 1 / d))
      atTop (𝓝 (Real.pi / (d * Real.sin (Real.pi / d)))) := by
  have hd0 : 0 < d := zero_lt_one.trans hd
  have hwei : IsProbabilityMeasure (TauCeti.Probability.weibullMeasure d 1) :=
    TauCeti.Probability.isProbabilityMeasure_weibullMeasure hd0 one_pos
  have hns : NullSingletonClass (TauCeti.Probability.weibullMeasure d 1) :=
    nullSingletonClass_weibullMeasure d 1
  rw [← Filter.tendsto_add_atTop_iff_nat 1]
  have hbase : Tendsto (fun n : ℕ ↦
      ∫ ω, (((n + 1 : ℕ) : ℝ) ^ (1 / d) * matchingCost ω (0 : Fin (n + 1))) ^ (1 : ℝ)
        ∂bipartiteCostMeasure (TauCeti.Probability.weibullMeasure d 1) (n + 1))
      atTop (𝓝 (Real.pi / (d * Real.sin (Real.pi / d)))) := by
    simpa only [one_mul] using tendsto_rpow_weibull_matchingCost zero_lt_one hd (fun _ ↦ 0)
  refine hbase.congr' ?_
  filter_upwards with n
  have hint_m : Integrable (fun ω ↦ matchingCost ω (0 : Fin (n + 1)))
      (bipartiteCostMeasure (TauCeti.Probability.weibullMeasure d 1) (n + 1)) := by
    have hid := (identDistrib_matchingCost_coupledTypicalWeibull hd0 (0 : Fin (n + 1))).comp
      (show Measurable fun y : ℝ ↦ ((n + 1 : ℕ) : ℝ) ^ (1 / d) * y from
        measurable_const.mul measurable_id)
    have hint_sc :
        Integrable (fun ω ↦ ((n + 1 : ℕ) : ℝ) ^ (1 / d) * matchingCost ω (0 : Fin (n + 1)))
          (bipartiteCostMeasure (TauCeti.Probability.weibullMeasure d 1) (n + 1)) :=
      (hid.integrable_iff.mpr ((integrable_and_integral_rpow_coupled hd0 zero_lt_one n).1.congr
        (Filter.Eventually.of_forall fun _ ↦ Real.rpow_one _)))
    have hrew_m : (fun ω ↦ matchingCost ω (0 : Fin (n + 1))) =
        fun ω ↦ (((n + 1 : ℕ) : ℝ) ^ (1 / d))⁻¹ *
          (((n + 1 : ℕ) : ℝ) ^ (1 / d) * matchingCost ω (0 : Fin (n + 1))) :=
      funext fun ω ↦ (inv_mul_cancel_left₀
        (Real.rpow_pos_of_pos (by positivity : (0 : ℝ) < (n + 1 : ℕ)) _).ne' _).symm
    rw [hrew_m]
    exact hint_sc.const_mul _
  have htot := mul_integral_matchingCost_eq_integral_totalMatchingCost
    (TauCeti.Probability.weibullMeasure d 1) (0 : Fin (n + 1)) hint_m
  simp only [Real.rpow_one]
  rw [integral_const_mul, ← htot]
  have hm_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  rw [eq_div_iff (Real.rpow_pos_of_pos hm_pos _).ne']
  calc (((n + 1 : ℕ) : ℝ) ^ (1 / d) * ∫ ω, matchingCost ω (0 : Fin (n + 1))
          ∂bipartiteCostMeasure (TauCeti.Probability.weibullMeasure d 1) (n + 1)) *
        ((n + 1 : ℕ) : ℝ) ^ (1 - 1 / d)
      = (((n + 1 : ℕ) : ℝ) ^ (1 / d) * ((n + 1 : ℕ) : ℝ) ^ (1 - 1 / d)) *
          ∫ ω, matchingCost ω (0 : Fin (n + 1))
            ∂bipartiteCostMeasure (TauCeti.Probability.weibullMeasure d 1) (n + 1) := by ring
    _ = ((n + 1 : ℕ) : ℝ) * ∫ ω, matchingCost ω (0 : Fin (n + 1))
          ∂bipartiteCostMeasure (TauCeti.Probability.weibullMeasure d 1) (n + 1) := by
        rw [← Real.rpow_add hm_pos, show (1 / d) + (1 - 1 / d) = 1 by ring, Real.rpow_one]

/-- Resampled-process form of **Corollary 2.2**: for $d > 1$,
$\frac{\mathbb{E}[\sum_{k=1}^n \widetilde{Y}_k]}{n^{1 - 1/d}} \to \frac{\pi}{d \sin(\pi / d)}$. -/
theorem tendsto_integral_sum_weibullMatchedCost {d : ℝ} (hd : 1 < d) :
    Tendsto (fun n : ℕ ↦
        (∫ ω, (∑ k ∈ Finset.Icc 1 n, weibullMatchedCost d k ω) ∂expResampleMeasure n) /
          (n : ℝ) ^ (1 - 1 / d))
      atTop (𝓝 (Real.pi / (d * Real.sin (Real.pi / d)))) :=
  (tendsto_integral_totalMatchingCost_weibull hd).congr fun n ↦ by
    rw [(identDistrib_totalMatchingCost_weibullMeasure (zero_lt_one.trans hd) n).integral_eq]

end Papers.arxiv_2510_22701
