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

public import Papers.arxiv_2510_22701.CouplingConcentration
public import Papers.arxiv_2510_22701.Defs
public import Papers.arxiv_2510_22701.QuantileCoupling

import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Papers.arxiv_2510_22701.ExpConcentration
import Papers.arxiv_2510_22701.IncompleteBeta

/-!
# Lemma 6.1 Coupling Moment Bounds

Proof of Lemma 6.1 (`\label{Lmb}`, equations `\label{y1}`–`\label{y3}` and $p$-th power
analogues) from Section 6 and Section 7 of `arXiv:2510.22701v2`, under standard Lean axioms.

## Main declarations

* `integrable_weibullCoupledSortedCost_rpow`, `integral_weibullCoupledSortedCost_rpow_le_poly`:
  integrability and polynomial moment bound for $\widetilde{Y}_k^q$.
* `integrable_sub_coupledSortedCost_rpow`, `integrable_sub_rpow_coupledSortedCost`:
  integrability of $|\widetilde{Y}_k - \widehat{Y}_k|^p$ and
  $|\widetilde{Y}_k^p - \widehat{Y}_k^p|$ for $0 < p < r$.
* `integral_weibullCoupledSortedCost_rpow_le_basel`: uniform Basel moment bound
  $\mathbb{E}[\widetilde{Y}_k^p] \le (\pi^2 / 6)^{p / d}$ for $0 < p < d$.
* `integral_sub_coupledSortedCost_rpow_bulk_le`,
  `integral_sub_coupledSortedCost_rpow_tail_le`,
  `integral_sub_coupledSortedCost_rpow_bulk_rate_le_of_hasCdfRate`,
  `integral_sub_coupledSortedCost_rpow_bulk_rate_le`: Lemma 6.1.

## Source correspondence

Corresponds to `matching_rev_11092026.tex` (`arXiv:2510.22701v2`),
Section 6 (`\label{Sgen}`, lines 1082–1095: Lemma 6.1, `\label{y1}`–`\label{y3}`) and
Section 7 (`\label{Spf}`, lines 1543–1597: `\label{y4}`–`\label{yy2}`).
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2510_22701
open scoped Papers.arxiv_2510_22701

private lemma tendsto_log_nat_atTop' : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

private lemma tendsto_kappaCoupling_rpow_neg' {d : ℝ} (hd : 0 < d) (c : ℝ) :
    Tendsto (fun n : ℕ ↦ c * (kappaCoupling n : ℝ) ^ (-(1 / d))) atTop (𝓝 0) := by
  simpa using ((tendsto_rpow_neg_atTop (one_div_pos.mpr hd)).comp
    (tendsto_natCast_atTop_atTop.comp tendsto_kappaCoupling_atTop)).const_mul c

private lemma abs_sub_rpow_le_two_rpow {a b p : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hp : 0 < p) :
    |a - b| ^ p ≤ max (2 ^ (p - 1)) 1 * (a ^ p + b ^ p) := by
  have hab : |a - b| ≤ a + b := by
    rcases abs_cases (a - b) with ⟨_, _⟩ | ⟨_, _⟩ <;> linarith
  refine (Real.rpow_le_rpow (abs_nonneg _) hab hp.le).trans ?_
  by_cases hp1 : p ≤ 1
  · exact (Real.rpow_add_le_add_rpow ha hb hp.le hp1).trans
      (le_mul_of_one_le_left (add_nonneg (Real.rpow_nonneg ha p) (Real.rpow_nonneg hb p))
        (le_max_right _ _))
  · lift a to NNReal using ha; lift b to NNReal using hb
    have hreal : ((a : ℝ) + (b : ℝ)) ^ p ≤ (2 : ℝ) ^ (p - 1) * ((a : ℝ) ^ p + (b : ℝ) ^ p) := by
      exact_mod_cast NNReal.rpow_add_le_mul_rpow_add_rpow a b (le_of_not_ge hp1)
    exact hreal.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))

private lemma abs_rpow_sub_rpow_le_sum {a b p : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    |a ^ p - b ^ p| ≤ a ^ p + b ^ p :=
  abs_le.mpr ⟨by linarith [Real.rpow_nonneg ha p, Real.rpow_nonneg hb p],
    by linarith [Real.rpow_nonneg ha p, Real.rpow_nonneg hb p]⟩

/-- Integrability of $\widetilde{Y}_k^q$ under `quantileCouplingMeasure n` for all $q > 0$,
$d > 0$, and $n, k \in \mathbb{N}$. -/
theorem integrable_weibullCoupledSortedCost_rpow {d q : ℝ} (hd : 0 < d) (hq : 0 < q) (n k : ℕ) :
    Integrable (fun u ↦ (weibullCoupledSortedCost d k u) ^ q) (quantileCouplingMeasure n) := by
  by_cases hk : 1 ≤ k ∧ k ≤ n
  · exact ((identDistrib_weibullCoupledSortedCost_expResample hd hk.1 hk.2).comp
      (Measurable.pow_const measurable_id q)).integrable_iff.mpr
      (integrable_weibullMatchedCost_rpow hq hd k)
  · have hzero :
        (fun u : Fin n × Fin n → ℝ ↦ (weibullCoupledSortedCost d k u) ^ q) = fun _ ↦ 0 := by
      funext u; rw [weibullCoupledSortedCost_def, sortedMatchedCost_def,
        ite_eq_right_iff.mpr fun h ↦ False.elim (hk h), Real.zero_rpow hq.ne']
    rw [hzero]; exact integrable_zero _ _ _

/-- Polynomial moment bound for $\widetilde{Y}_k^q$ under `quantileCouplingMeasure n` for
$n \ge 1$ and $k \le n$. -/
theorem integral_weibullCoupledSortedCost_rpow_le_poly {d q : ℝ} (hd : 0 < d) (hq : 0 < q) :
    ∃ C > 0, ∀ n : ℕ, 1 ≤ n → ∀ k ≤ n,
      ∫ u, (weibullCoupledSortedCost d k u) ^ q ∂quantileCouplingMeasure n ≤
        C * (n : ℝ) ^ (q / d) := by
  obtain ⟨C, hC, hbd⟩ := integral_weibullMatchedCost_rpow_le_poly hq hd
  refine ⟨C, hC, fun n hn k hkn ↦ ?_⟩
  rcases Nat.eq_zero_or_pos k with rfl | hk1
  · have hzero :
        (fun u : Fin n × Fin n → ℝ ↦ (weibullCoupledSortedCost d 0 u) ^ q) = fun _ ↦ 0 := by
      funext u; rw [weibullCoupledSortedCost_def, sortedMatchedCost_zero, Real.zero_rpow hq.ne']
    rw [hzero, integral_zero]; positivity
  · have hid := (identDistrib_weibullCoupledSortedCost_expResample hd hk1 hkn).comp
      (Measurable.pow_const measurable_id q)
    simpa [Function.comp_def] using hid.integral_eq.trans_le (hbd n hn k hkn)

/-- Integrability of $|\widetilde{Y}_k - \widehat{Y}_k|^p$ for $0 < p < r$ and
$n, k \in \mathbb{N}$. -/
theorem integrable_sub_coupledSortedCost_rpow {ρ : ℝ → ℝ} (hρ : IsNonnegProbDensity ρ) {d r p : ℝ}
    (hd : 0 < d) (hp : 0 < p) (hpr : p < r)
    (hmom : Integrable (fun x : ℝ ↦ |x| ^ r) (costMeasure ρ)) (n k : ℕ) :
    Integrable (fun u ↦ |weibullCoupledSortedCost d k u - densityCoupledSortedCost ρ k u| ^ p)
      (quantileCouplingMeasure n) := by
  have hm : Measurable (fun u : Fin n × Fin n → ℝ ↦
      |weibullCoupledSortedCost d k u - densityCoupledSortedCost ρ k u| ^ p) :=
    (continuous_abs.measurable.comp ((measurable_weibullCoupledSortedCost d k).sub
      (measurable_densityCoupledSortedCost ρ k))).pow_const p
  have hdom := ((integrable_weibullCoupledSortedCost_rpow hd hp n k).add
    (integrable_densityCoupledSortedCost_rpow hρ (hp.trans hpr) hp hpr hmom n k)).const_mul
    (max (2 ^ (p - 1)) 1)
  refine hdom.mono' hm.aestronglyMeasurable ?_
  filter_upwards [ae_nonneg_weibullCoupledSortedCost hd k,
    ae_nonneg_densityCoupledSortedCost hρ k] with u hw hρu
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) p)]
  exact abs_sub_rpow_le_two_rpow hw hρu hp

/-- Integrability of $|\widetilde{Y}_k^p - \widehat{Y}_k^p|$ for $0 < p < r$ and
$n, k \in \mathbb{N}$. -/
theorem integrable_sub_rpow_coupledSortedCost {ρ : ℝ → ℝ} (hρ : IsNonnegProbDensity ρ) {d r p : ℝ}
    (hd : 0 < d) (hp : 0 < p) (hpr : p < r)
    (hmom : Integrable (fun x : ℝ ↦ |x| ^ r) (costMeasure ρ)) (n k : ℕ) :
    Integrable
      (fun u ↦ |(weibullCoupledSortedCost d k u) ^ p - (densityCoupledSortedCost ρ k u) ^ p|)
      (quantileCouplingMeasure n) := by
  have hm : Measurable (fun u : Fin n × Fin n → ℝ ↦
      |(weibullCoupledSortedCost d k u) ^ p - (densityCoupledSortedCost ρ k u) ^ p|) :=
    continuous_abs.measurable.comp (((measurable_weibullCoupledSortedCost d k).pow_const p).sub
      ((measurable_densityCoupledSortedCost ρ k).pow_const p))
  have hdom := (integrable_weibullCoupledSortedCost_rpow hd hp n k).add
    (integrable_densityCoupledSortedCost_rpow hρ (hp.trans hpr) hp hpr hmom n k)
  refine hdom.mono' hm.aestronglyMeasurable ?_
  filter_upwards [ae_nonneg_weibullCoupledSortedCost hd k,
    ae_nonneg_densityCoupledSortedCost hρ k] with u hw hρu
  rw [Real.norm_of_nonneg (abs_nonneg _)]
  exact abs_rpow_sub_rpow_le_sum hw hρu

/-- Uniform Basel moment bound $\mathbb{E}[\widetilde{Y}_k^p] \le (\pi^2 / 6)^{p / d}$ for
$0 < p < d$ and $1 \le k \le n$ (line 1591). -/
theorem integral_weibullCoupledSortedCost_rpow_le_basel {d p : ℝ} (hp : 0 < p) (hpd : p < d)
    {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    ∫ u, (weibullCoupledSortedCost d k u) ^ p ∂quantileCouplingMeasure n ≤
      (Real.pi ^ 2 / 6) ^ (p / d) := by
  have hd : 0 < d := hp.trans hpd
  have hq0 : 0 < p / d := div_pos hp hd
  have hid := (identDistrib_weibullCoupledSortedCost_expResample hd hk1 hkn).comp
    (Measurable.pow_const measurable_id p)
  rw [show ∫ u, (weibullCoupledSortedCost d k u) ^ p ∂quantileCouplingMeasure n =
      ∫ ω, (weibullMatchedCost (n := n) d k ω) ^ p ∂expResampleMeasure n from
    by simpa [Function.comp_def] using hid.integral_eq]
  have hrew : (fun ω ↦ (weibullMatchedCost (n := n) d k ω) ^ p) =ᵐ[expResampleMeasure n]
      fun ω ↦ (expMatchedCost k ω) ^ (p / d) :=
    (ae_nonneg_expMatchedCost (n := n) k).mono fun ω hω ↦ by
      dsimp only; rw [weibullMatchedCost_def, ← Real.rpow_mul hω, one_div_mul_eq_div]
  rw [integral_congr_ae hrew]
  set μ : ℝ := expMean n k
  have hμ_nn : 0 ≤ μ := expMean_nonneg n k
  have hint_y := integrable_expMatchedCost n k
  have hle_mu : ∫ ω, (expMatchedCost k ω) ^ (p / d) ∂expResampleMeasure n ≤ μ ^ (p / d) := by
    rcases eq_or_lt_of_le hμ_nn with hμ0 | hμ_pos
    · have hae0 : expMatchedCost (n := n) k =ᵐ[expResampleMeasure n] fun _ ↦ 0 :=
        (integral_eq_zero_iff_of_nonneg_ae (ae_nonneg_expMatchedCost k) hint_y).mp
          (by rw [integral_expMatchedCost]; exact hμ0.symm)
      have hae_r0 : (fun ω ↦ (expMatchedCost (n := n) k ω) ^ (p / d)) =ᵐ[expResampleMeasure n]
          fun _ ↦ 0 :=
        hae0.mono fun ω h ↦ by dsimp only at h ⊢; rw [h, Real.zero_rpow hq0.ne']
      rw [integral_congr_ae hae_r0, integral_zero, ← hμ0, Real.zero_rpow hq0.ne']
    · have hlin : ∀ {y : ℝ}, 0 ≤ y →
          y ^ (p / d) ≤ (p / d) * μ ^ (p / d - 1) * y + (1 - p / d) * μ ^ (p / d) := fun {y} hy ↦ by
        have hq1 : p / d < 1 := (div_lt_one hd).mpr hpd
        have hgm := Real.geom_mean_le_arith_mean2_weighted hq0.le (by linarith) hy hμ_pos.le
          (by ring : p / d + (1 - p / d) = 1)
        refine ((le_div_iff₀ (Real.rpow_pos_of_pos hμ_pos _)).mpr hgm).trans_eq ?_
        rw [add_div, show (p / d) * y / μ ^ (1 - p / d) = (p / d) * μ ^ (p / d - 1) * y by
          rw [div_eq_mul_inv, ← Real.rpow_neg hμ_pos.le, neg_sub]; ring]
        congr 1; rw [div_eq_mul_inv, mul_assoc, ← Real.rpow_neg hμ_pos.le, mul_comm μ _,
          ← Real.rpow_add_one hμ_pos.ne' (-(1 - p / d))]
        congr 1; ring
      calc ∫ ω, (expMatchedCost k ω) ^ (p / d) ∂expResampleMeasure n
          ≤ ∫ ω, ((p / d) * μ ^ (p / d - 1) * expMatchedCost k ω +
              (1 - p / d) * μ ^ (p / d)) ∂expResampleMeasure n :=
            integral_mono_ae (integrable_expMatchedCost_rpow hq0 k)
              ((hint_y.const_mul _).add (integrable_const _))
              ((ae_nonneg_expMatchedCost k).mono fun _ h ↦ hlin h)
        _ = (p / d) * μ ^ (p / d - 1) * μ + (1 - p / d) * μ ^ (p / d) := by
            rw [integral_add (hint_y.const_mul _) (integrable_const _), integral_const_mul,
              integral_const, probReal_univ, one_smul, integral_expMatchedCost]
        _ = μ ^ (p / d) := by
            rw [mul_assoc, ← Real.rpow_add_one hμ_pos.ne' (p / d - 1), sub_add_cancel]; ring
  exact hle_mu.trans (Real.rpow_le_rpow hμ_nn (expMean_le_pi_sq_div_six n k) hq0.le)

private lemma off_conc_cauchy_schwarz {ρ : ℝ → ℝ} (hρ : IsNonnegProbDensity ρ) {d r p : ℝ}
    (hd : 0 < d) (hp : 0 < p) (hpr : p < r / 2)
    (hmom : Integrable (fun x : ℝ ↦ |x| ^ r) (costMeasure ρ)) (B : ℝ) :
    ∀ᶠ n : ℕ in atTop, ∀ k ∈ Finset.Icc 1 n,
      (∫ u, (couplingConcEvent d n)ᶜ.indicator
          (fun u ↦ |weibullCoupledSortedCost d k u - densityCoupledSortedCost ρ k u| ^ p) u
          ∂quantileCouplingMeasure n ≤ (n : ℝ) ^ (-B)) ∧
      (∫ u, (couplingConcEvent d n)ᶜ.indicator
          (fun u ↦ |(weibullCoupledSortedCost d k u) ^ p - (densityCoupledSortedCost ρ k u) ^ p|) u
          ∂quantileCouplingMeasure n ≤ (n : ℝ) ^ (-B)) := by
  have hr : 0 < r := by linarith
  have h2p : 0 < 2 * p := by linarith
  have h2pr : 2 * p < r := by linarith
  obtain ⟨Cw, hCw, hweib⟩ := integral_weibullCoupledSortedCost_rpow_le_poly hd h2p
  let z : ℕ → ℝ := fun n ↦ ((n : ℝ) + 1) ^ (2 / r + 1)
  have hz_pos : ∀ n, 0 < z n := fun n ↦ by positivity
  have hz_omega : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (2 / r) / z n) atTop (𝓝 0) := by
    have hinv : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hinv
      (Filter.Eventually.of_forall fun _ ↦ by positivity)
      ((eventually_ge_atTop 1).mono fun n _ ↦ ?_)
    have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    calc (n : ℝ) ^ (2 / r) / z n
        ≤ ((n : ℝ) + 1) ^ (2 / r) / ((n : ℝ) + 1) ^ (2 / r + 1) := by gcongr; linarith
      _ = ((n : ℝ) + 1)⁻¹ := by
          rw [Real.rpow_add hn1_pos, Real.rpow_one,
            div_mul_cancel_left₀ (Real.rpow_pos_of_pos hn1_pos _).ne']
  obtain ⟨Cd, hCd, hdens⟩ :=
    integral_densityCoupledSortedCost_rpow_le hρ hr h2p h2pr hmom hz_pos hz_omega
  obtain ⟨Ca, hCa, hconc⟩ := measureReal_compl_couplingConcEvent_le hd
  let K : ℝ := max (2 ^ (2 * p - 1)) 2
  let e1 : ℝ := max (2 * p / d) (2 * p * (2 / r + 1) + 1) + 1
  let A₀ : ℝ := max 1 (K * (Cw + Cd) * Ca)
  have hpoly_ev : ∀ᶠ n : ℕ in atTop,
      ((n : ℝ) + 1) ^ (2 * p * (2 / r + 1)) ≤ (n : ℝ) ^ (2 * p * (2 / r + 1) + 1) ∧
      (∀ k ∈ Finset.Icc 1 n,
        ∫ u, (densityCoupledSortedCost ρ k u) ^ (2 * p) ∂quantileCouplingMeasure n ≤
          Cd * (z n) ^ (2 * p)) := by
    have h2 : ∀ᶠ n : ℕ in atTop, ((n : ℝ) + 1) / (n : ℝ) ≤ (2 : ℝ) := by
      have hlim : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) / (n : ℝ)) atTop (𝓝 (1 + 0)) :=
        ((tendsto_const_nhds.add tendsto_inv_atTop_zero).comp
          tendsto_natCast_atTop_atTop).congr' ((eventually_ge_atTop 1).mono fun n hn ↦ by
            have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
            simp [add_div, div_self hn0])
      rw [add_zero] at hlim; exact hlim.eventually (Iic_mem_nhds (by norm_num))
    filter_upwards [eventually_ge_atTop 1, h2,
      tendsto_natCast_atTop_atTop.eventually_ge_atTop ((2 : ℝ) ^ (2 * p * (2 / r + 1))), hdens]
      with n hn hdiv h2le hd_bd
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    refine ⟨?_, fun k hk ↦ (hd_bd k hk).2⟩
    calc ((n : ℝ) + 1) ^ (2 * p * (2 / r + 1))
        ≤ (2 * (n : ℝ)) ^ (2 * p * (2 / r + 1)) :=
          Real.rpow_le_rpow (by positivity) ((div_le_iff₀ hn_pos).mp hdiv) (by positivity)
      _ = (2 : ℝ) ^ (2 * p * (2 / r + 1)) * (n : ℝ) ^ (2 * p * (2 / r + 1)) :=
          Real.mul_rpow (by norm_num) hn_pos.le
      _ ≤ (n : ℝ) * (n : ℝ) ^ (2 * p * (2 / r + 1)) := by gcongr
      _ = (n : ℝ) ^ (2 * p * (2 / r + 1) + 1) := by
          rw [mul_comm, ← Real.rpow_add_one hn_pos.ne']
  have hlog_ev : ∀ᶠ n : ℕ in atTop,
      A₀ * (n : ℝ) ^ e1 * Real.exp (-(3 / 2 : ℝ) * (Real.log (n : ℝ)) ^ 2) ≤
        (n : ℝ) ^ (-(2 * B)) := by
    let L₀ : ℝ := max 2 (2 / 3 * (Real.log A₀ + e1 + max 0 (2 * B) + 1))
    filter_upwards [eventually_ge_atTop 1, tendsto_log_nat_atTop'.eventually_ge_atTop L₀]
      with n hn hlog
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hlog2 : 2 ≤ Real.log (n : ℝ) := le_trans (le_max_left _ _) hlog
    have hlogr : 2 / 3 * (Real.log A₀ + e1 + max 0 (2 * B) + 1) ≤ Real.log (n : ℝ) :=
      le_trans (le_max_right _ _) hlog
    have hA_le : Real.log A₀ ≤ Real.log A₀ * Real.log (n : ℝ) :=
      le_mul_of_one_le_right (Real.log_nonneg (le_max_left _ _)) (by linarith)
    have h2B : -(max 0 (2 * B)) * Real.log (n : ℝ) ≤ -(2 * B) * Real.log (n : ℝ) :=
      mul_le_mul_of_nonneg_right (neg_le_neg (le_max_right _ _)) (by linarith)
    rw [← Real.exp_log (by positivity : 0 < A₀), Real.rpow_def_of_pos hn_pos,
      Real.rpow_def_of_pos hn_pos, ← Real.exp_add, ← Real.exp_add]
    exact Real.exp_le_exp.mpr (by nlinarith [sq_nonneg (Real.log (n : ℝ))])
  filter_upwards [eventually_ge_atTop 1, hpoly_ev, hlog_ev] with n hn ⟨hzn_bd, hd_bd⟩ hdecay k hk
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hkn : k ≤ n := (Finset.mem_Icc.mp hk).2
  have hm_compl : MeasurableSet (couplingConcEvent d n)ᶜ :=
    (measurableSet_couplingConcEvent d n).compl
  let g : (Fin n × Fin n → ℝ) → ℝ := (couplingConcEvent d n)ᶜ.indicator fun _ ↦ 1
  have hg_mem : MemLp g (ENNReal.ofReal 2) (quantileCouplingMeasure n) := by
    rw [show ENNReal.ofReal 2 = 2 by norm_num]
    exact (memLp_const 1).indicator hm_compl.nullMeasurableSet
  have hg_int : ∫ u, (g u) ^ (2 : ℝ) ∂quantileCouplingMeasure n =
      (quantileCouplingMeasure n).real (couplingConcEvent d n)ᶜ := by
    rw [show (fun u ↦ (g u) ^ (2 : ℝ)) = g from funext fun u ↦ by
      by_cases hu : u ∈ (couplingConcEvent d n)ᶜ <;> simp [g, hu]]
    exact integral_indicator_one hm_compl
  have hcs_aux : ∀ f : (Fin n × Fin n → ℝ) → ℝ, Measurable f → (∀ u, 0 ≤ f u) →
      Integrable (fun u ↦ (f u) ^ (2 : ℝ)) (quantileCouplingMeasure n) →
      ∫ u, (f u) ^ (2 : ℝ) ∂quantileCouplingMeasure n ≤ K * (Cw + Cd) * (n : ℝ) ^ (e1 - 1) →
      ∫ u, (couplingConcEvent d n)ᶜ.indicator f u ∂quantileCouplingMeasure n ≤ (n : ℝ) ^ (-B) := by
    intro f hf_m hf_nn hf_int2 hf_bd
    rw [show (fun u ↦ (couplingConcEvent d n)ᶜ.indicator f u) = fun u ↦ f u * g u from
      funext fun u ↦ by by_cases hu : u ∈ (couplingConcEvent d n)ᶜ <;> simp [g, hu]]
    have hf_mem : MemLp f (ENNReal.ofReal 2) (quantileCouplingMeasure n) := by
      rw [show ENNReal.ofReal 2 = 2 by norm_num,
        memLp_two_iff_integrable_sq hf_m.aestronglyMeasurable]
      simpa only [Real.rpow_two] using hf_int2
    have hholder := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
      (Filter.Eventually.of_forall hf_nn)
      (Filter.Eventually.of_forall fun u ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) u)
      hf_mem hg_mem
    have hsq_le : (∫ u, (f u) ^ (2 : ℝ) ∂quantileCouplingMeasure n) *
        (quantileCouplingMeasure n).real (couplingConcEvent d n)ᶜ ≤ (n : ℝ) ^ (-(2 * B)) :=
      calc (∫ u, (f u) ^ (2 : ℝ) ∂quantileCouplingMeasure n) *
            (quantileCouplingMeasure n).real (couplingConcEvent d n)ᶜ
          ≤ (K * (Cw + Cd) * (n : ℝ) ^ (e1 - 1)) *
              (Ca * (n : ℝ) * Real.exp (-(3 / 2 : ℝ) * (Real.log (n : ℝ)) ^ 2)) :=
            mul_le_mul hf_bd (hconc n hn) measureReal_nonneg (by positivity)
        _ = (K * (Cw + Cd) * Ca) * ((n : ℝ) ^ (e1 - 1) * (n : ℝ)) *
              Real.exp (-(3 / 2 : ℝ) * (Real.log (n : ℝ)) ^ 2) := by ring
        _ ≤ A₀ * (n : ℝ) ^ e1 * Real.exp (-(3 / 2 : ℝ) * (Real.log (n : ℝ)) ^ 2) := by
            rw [← Real.rpow_add_one hn_pos.ne', sub_add_cancel]
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)) (Real.exp_nonneg _)
        _ ≤ (n : ℝ) ^ (-(2 * B)) := hdecay
    have hpow := Real.rpow_le_rpow
      (mul_nonneg (integral_nonneg fun u ↦ Real.rpow_nonneg (hf_nn u) _) measureReal_nonneg)
      hsq_le (by norm_num : (0 : ℝ) ≤ 1 / 2)
    rw [Real.mul_rpow (integral_nonneg fun u ↦ Real.rpow_nonneg (hf_nn u) _) measureReal_nonneg,
      ← Real.rpow_mul hn_pos.le, show -(2 * B) * (1 / 2 : ℝ) = -B by ring] at hpow
    exact hholder.trans (hg_int ▸ hpow)
  have he1_sub : e1 - 1 = max (2 * p / d) (2 * p * (2 / r + 1) + 1) := by dsimp [e1]; ring
  have hcw_le : ∫ u, (weibullCoupledSortedCost d k u) ^ (2 * p) ∂quantileCouplingMeasure n ≤
      Cw * (n : ℝ) ^ (e1 - 1) :=
    (hweib n hn k hkn).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hn1 (he1_sub ▸ le_max_left _ _)) hCw.le)
  have hcd_le : ∫ u, (densityCoupledSortedCost ρ k u) ^ (2 * p) ∂quantileCouplingMeasure n ≤
      Cd * (n : ℝ) ^ (e1 - 1) := by
    refine (hd_bd k hk).trans (mul_le_mul_of_nonneg_left ?_ hCd.le)
    rw [show (z n) ^ (2 * p) = ((n : ℝ) + 1) ^ (2 * p * (2 / r + 1)) by
      dsimp [z]; rw [← Real.rpow_mul (by positivity), mul_comm (2 / r + 1)]]
    exact hzn_bd.trans (Real.rpow_le_rpow_of_exponent_le hn1 (he1_sub ▸ le_max_right _ _))
  have hint_w2 := integrable_weibullCoupledSortedCost_rpow hd h2p n k
  have hint_d2 := integrable_densityCoupledSortedCost_rpow hρ hr h2p h2pr hmom n k
  have hsum_bd : ∫ u, K * ((weibullCoupledSortedCost d k u) ^ (2 * p) +
      (densityCoupledSortedCost ρ k u) ^ (2 * p)) ∂quantileCouplingMeasure n ≤
      K * (Cw + Cd) * (n : ℝ) ^ (e1 - 1) := by
    rw [integral_const_mul, integral_add hint_w2 hint_d2]
    calc K * (∫ u, (weibullCoupledSortedCost d k u) ^ (2 * p) ∂quantileCouplingMeasure n +
          ∫ u, (densityCoupledSortedCost ρ k u) ^ (2 * p) ∂quantileCouplingMeasure n)
        ≤ K * (Cw * (n : ℝ) ^ (e1 - 1) + Cd * (n : ℝ) ^ (e1 - 1)) := by gcongr
      _ = K * (Cw + Cd) * (n : ℝ) ^ (e1 - 1) := by ring
  let f1 : (Fin n × Fin n → ℝ) → ℝ := fun u ↦
    |weibullCoupledSortedCost d k u - densityCoupledSortedCost ρ k u| ^ p
  let f2 : (Fin n × Fin n → ℝ) → ℝ := fun u ↦
    |(weibullCoupledSortedCost d k u) ^ p - (densityCoupledSortedCost ρ k u) ^ p|
  have hdom : Integrable (fun u ↦ K * ((weibullCoupledSortedCost d k u) ^ (2 * p) +
      (densityCoupledSortedCost ρ k u) ^ (2 * p))) (quantileCouplingMeasure n) :=
    (hint_w2.add hint_d2).const_mul K
  have hae_f1 : ∀ᵐ u ∂quantileCouplingMeasure n, (f1 u) ^ (2 : ℝ) ≤
      K * ((weibullCoupledSortedCost d k u) ^ (2 * p) +
        (densityCoupledSortedCost ρ k u) ^ (2 * p)) := by
    filter_upwards [ae_nonneg_weibullCoupledSortedCost hd k,
      ae_nonneg_densityCoupledSortedCost hρ k] with u hw hρu
    rw [show (f1 u) ^ (2 : ℝ) =
        |weibullCoupledSortedCost d k u - densityCoupledSortedCost ρ k u| ^ (2 * p) by
      dsimp [f1]; rw [← Real.rpow_mul (abs_nonneg _), mul_comm p 2]]
    exact (abs_sub_rpow_le_two_rpow hw hρu h2p).trans
      (mul_le_mul_of_nonneg_right (max_le_max le_rfl (by norm_num)) (by positivity))
  have hae_f2 : ∀ᵐ u ∂quantileCouplingMeasure n, (f2 u) ^ (2 : ℝ) ≤
      K * ((weibullCoupledSortedCost d k u) ^ (2 * p) +
        (densityCoupledSortedCost ρ k u) ^ (2 * p)) := by
    filter_upwards [ae_nonneg_weibullCoupledSortedCost hd k,
      ae_nonneg_densityCoupledSortedCost hρ k] with u hw hρu
    have hbd : |weibullCoupledSortedCost d k u ^ p - densityCoupledSortedCost ρ k u ^ p| ≤
        weibullCoupledSortedCost d k u ^ p + densityCoupledSortedCost ρ k u ^ p :=
      abs_rpow_sub_rpow_le_sum hw hρu
    have hsq : (f2 u) ^ (2 : ℝ) ≤
        ((weibullCoupledSortedCost d k u) ^ p + (densityCoupledSortedCost ρ k u) ^ p) ^ (2 : ℝ) :=
      Real.rpow_le_rpow (abs_nonneg _) hbd (by norm_num)
    have hsq1 : ((weibullCoupledSortedCost d k u) ^ p) ^ 2 =
        (weibullCoupledSortedCost d k u) ^ (2 * p) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hw, mul_comm p]; norm_cast
    have hsq2 : ((densityCoupledSortedCost ρ k u) ^ p) ^ 2 =
        (densityCoupledSortedCost ρ k u) ^ (2 * p) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hρu, mul_comm p]; norm_cast
    have h2ab : ((weibullCoupledSortedCost d k u) ^ p +
          (densityCoupledSortedCost ρ k u) ^ p) ^ (2 : ℝ) ≤
        2 * ((weibullCoupledSortedCost d k u) ^ (2 * p) +
          (densityCoupledSortedCost ρ k u) ^ (2 * p)) := by
      rw [Real.rpow_two, ← hsq1, ← hsq2]
      nlinarith [sq_nonneg
        ((weibullCoupledSortedCost d k u) ^ p - (densityCoupledSortedCost ρ k u) ^ p)]
    exact hsq.trans (h2ab.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)))
  have hm_f1 : Measurable f1 :=
    (continuous_abs.measurable.comp ((measurable_weibullCoupledSortedCost d k).sub
      (measurable_densityCoupledSortedCost ρ k))).pow_const p
  have hm_f2 : Measurable f2 :=
    continuous_abs.measurable.comp (((measurable_weibullCoupledSortedCost d k).pow_const p).sub
      ((measurable_densityCoupledSortedCost ρ k).pow_const p))
  have hf1_int2 : Integrable (fun u ↦ (f1 u) ^ (2 : ℝ)) (quantileCouplingMeasure n) :=
    hdom.mono' (hm_f1.pow_const 2).aestronglyMeasurable
      (hae_f1.mono fun u hu ↦ by
        rwa [Real.norm_of_nonneg (Real.rpow_nonneg (Real.rpow_nonneg (abs_nonneg _) p) 2)])
  have hf2_int2 : Integrable (fun u ↦ (f2 u) ^ (2 : ℝ)) (quantileCouplingMeasure n) :=
    hdom.mono' (hm_f2.pow_const 2).aestronglyMeasurable
      (hae_f2.mono fun u hu ↦ by rwa [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) 2)])
  exact ⟨hcs_aux f1 hm_f1 (fun u ↦ Real.rpow_nonneg (abs_nonneg _) p) hf1_int2
      ((integral_mono_ae hf1_int2 hdom hae_f1).trans hsum_bd),
    hcs_aux f2 hm_f2 (fun u ↦ abs_nonneg _) hf2_int2
      ((integral_mono_ae hf2_int2 hdom hae_f2).trans hsum_bd)⟩

private lemma bulk_split_integral {d : ℝ} {n : ℕ} {f : (Fin n × Fin n → ℝ) → ℝ}
    (hf_int : Integrable f (quantileCouplingMeasure n)) {c : ℝ} (hc_nn : 0 ≤ c)
    (hc_ae : ∀ᵐ u ∂quantileCouplingMeasure n, u ∈ couplingConcEvent d n → f u ≤ c) :
    ∫ u, f u ∂quantileCouplingMeasure n ≤
      c + ∫ u, (couplingConcEvent d n)ᶜ.indicator f u ∂quantileCouplingMeasure n := by
  have hms := measurableSet_couplingConcEvent d n
  have h1 := hf_int.indicator hms
  have h2 := hf_int.indicator hms.compl
  have hle_c : ∫ u, (couplingConcEvent d n).indicator f u ∂quantileCouplingMeasure n ≤ c := by
    calc ∫ u, (couplingConcEvent d n).indicator f u ∂quantileCouplingMeasure n
        ≤ ∫ _u, c ∂quantileCouplingMeasure n := by
          refine integral_mono_ae h1 (integrable_const c) (hc_ae.mono fun u hu ↦ ?_)
          by_cases h : u ∈ couplingConcEvent d n
          · simpa [h] using hu h
          · simp [h, hc_nn]
      _ = c := by simp [integral_const, probReal_univ]
  have hsplit : f = fun u ↦
      (couplingConcEvent d n).indicator f u + (couplingConcEvent d n)ᶜ.indicator f u := by
    funext u; exact (congrFun (Set.indicator_self_add_compl (couplingConcEvent d n) f) u).symm
  calc ∫ u, f u ∂quantileCouplingMeasure n
      = ∫ u, ((couplingConcEvent d n).indicator f u +
          (couplingConcEvent d n)ᶜ.indicator f u) ∂quantileCouplingMeasure n := by
        conv_lhs => rw [hsplit]
    _ = ∫ u, (couplingConcEvent d n).indicator f u ∂quantileCouplingMeasure n +
          ∫ u, (couplingConcEvent d n)ᶜ.indicator f u ∂quantileCouplingMeasure n :=
        integral_add h1 h2
    _ ≤ c + ∫ u, (couplingConcEvent d n)ᶜ.indicator f u ∂quantileCouplingMeasure n :=
        add_le_add_left hle_c _

/-- Lemma 6.1, equation `\label{y1}`: for $0 < p < r/2$, there exists
$\varepsilon_n \to 0$ such that eventually for all $1 \le k \le n - \kappa_n$,
$\mathbb{E}[|\widetilde{Y}_k - \widehat{Y}_k|^p] \le \varepsilon_n / (n - k)^{p/d}$ and
$\mathbb{E}[|\widetilde{Y}_k^p - \widehat{Y}_k^p|] \le \varepsilon_n / (n - k)^{p/d}$. -/
theorem integral_sub_coupledSortedCost_rpow_bulk_le {ρ : ℝ → ℝ} (hρ : IsNonnegProbDensity ρ)
    {d r p : ℝ} (hpd : HasPseudoDim ρ d) (hp : 0 < p) (hpr : p < r / 2)
    (hmom : Integrable (fun x : ℝ ↦ |x| ^ r) (costMeasure ρ)) :
    ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧ ∀ᶠ n : ℕ in atTop,
      ∀ k ∈ Finset.Icc 1 (bulkCutoff n (kappaCoupling n)),
        (∫ u, |weibullCoupledSortedCost d k u - densityCoupledSortedCost ρ k u| ^ p
            ∂quantileCouplingMeasure n ≤ ε n / ((n - k : ℕ) : ℝ) ^ (p / d)) ∧
        (∫ u, |(weibullCoupledSortedCost d k u) ^ p - (densityCoupledSortedCost ρ k u) ^ p|
            ∂quantileCouplingMeasure n ≤ ε n / ((n - k : ℕ) : ℝ) ^ (p / d)) := by
  have hd : 0 < d := (hasPseudoDim_iff.mp hpd).1
  obtain ⟨C₁, hC₁, ε₀, hε₀_tend, hε₀_nn, hbulk₁⟩ := coupling_bounds_on_couplingConcEvent hρ hpd
  obtain ⟨C₂, hC₂, ε₁, hε₁_tend, hε₁_nn, hbulk₂⟩ :=
    coupling_rpow_bounds_on_couplingConcEvent hρ hpd hp
  let δ₀ : ℕ → ℝ := fun n ↦ (2 * C₁ * ((2 : ℝ) ^ d * (kappaCoupling n : ℝ)⁻¹ + ε₀ n)) ^ p
  let δ₁ : ℕ → ℝ := fun n ↦ C₂ * ((2 : ℝ) ^ d * (kappaCoupling n : ℝ)⁻¹ + ε₁ n)
  let ε : ℕ → ℝ := fun n ↦ max (δ₀ n) (δ₁ n) + (n : ℝ) ^ (-(1 : ℝ))
  have hκ_inv : Tendsto (fun n : ℕ ↦ (kappaCoupling n : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp tendsto_kappaCoupling_atTop)
  have hδ₀_tend : Tendsto δ₀ atTop (𝓝 0) := by
    have hbase : Tendsto (fun n ↦ 2 * C₁ * ((2 : ℝ) ^ d * (kappaCoupling n : ℝ)⁻¹ + ε₀ n))
        atTop (𝓝 0) := by
      simpa using (((hκ_inv.const_mul ((2 : ℝ) ^ d)).add hε₀_tend).const_mul (2 * C₁))
    simpa [δ₀, Real.zero_rpow hp.ne'] using hbase.rpow_const (Or.inr hp.le)
  have hδ₁_tend : Tendsto δ₁ atTop (𝓝 0) := by
    simpa [δ₁] using (((hκ_inv.const_mul ((2 : ℝ) ^ d)).add hε₁_tend).const_mul C₂)
  have hn_inv : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (-(1 : ℝ))) atTop (𝓝 0) := by
    simpa [Function.comp_def] using
      (tendsto_rpow_neg_atTop one_pos).comp tendsto_natCast_atTop_atTop
  refine ⟨ε, by simpa using (hδ₀_tend.max hδ₁_tend).add hn_inv, ?_⟩
  have hcs := off_conc_cauchy_schwarz hρ hd hp hpr hmom (p / d + 1)
  filter_upwards [eventually_ge_atTop 1, tendsto_kappaCoupling_atTop.eventually_ge_atTop 1,
    hbulk₁, hbulk₂, hcs] with n hn hκ1 hb₁ hb₂ hcs_n k hk
  rcases Finset.mem_Icc.mp hk with ⟨hk1, hk_bulk⟩
  rw [bulkCutoff_def] at hk_bulk
  have hk_n : k ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨hk1, hk_bulk.trans (Nat.sub_le _ _)⟩
  have hnk_pos : (0 : ℝ) < ((n - k : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hnk_le_n : ((n - k : ℕ) : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr (Nat.sub_le _ _)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hnk_pow_pos : 0 < ((n - k : ℕ) : ℝ) ^ (p / d) := Real.rpow_pos_of_pos hnk_pos _
  have hoff_div : (n : ℝ) ^ (-(p / d + 1)) ≤
      (n : ℝ) ^ (-(1 : ℝ)) / ((n - k : ℕ) : ℝ) ^ (p / d) := by
    rw [le_div_iff₀ hnk_pow_pos]
    calc (n : ℝ) ^ (-(p / d + 1)) * ((n - k : ℕ) : ℝ) ^ (p / d)
        ≤ (n : ℝ) ^ (-(p / d + 1)) * (n : ℝ) ^ (p / d) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hnk_pos.le hnk_le_n (div_pos hp hd).le)
            (Real.rpow_nonneg hn_pos.le _)
      _ = (n : ℝ) ^ (-(1 : ℝ)) := by rw [← Real.rpow_add hn_pos]; congr 1; ring
  have hfac_nn : 0 ≤ 2 * C₁ * ((2 : ℝ) ^ d * (kappaCoupling n : ℝ)⁻¹ + ε₀ n) :=
    mul_nonneg (by positivity) (add_nonneg (by positivity) (hε₀_nn n))
  have h1 := bulk_split_integral
    (integrable_sub_coupledSortedCost_rpow hρ hd hp (by linarith) hmom n k)
    (c := δ₀ n / ((n - k : ℕ) : ℝ) ^ (p / d))
    (div_nonneg (Real.rpow_nonneg hfac_nn p) hnk_pow_pos.le) (by
      filter_upwards [ae_mem_Ioo_quantileCouplingMeasure n] with u hu huA
      have hpow := Real.rpow_le_rpow (abs_nonneg _) ((hb₁ u huA hu k hk).2.2.2.2.2.2) hp.le
      rw [show 2 * C₁ * ((n - k : ℕ) : ℝ) ^ (-(1 / d)) *
            ((2 : ℝ) ^ d * (kappaCoupling n : ℝ)⁻¹ + ε₀ n) =
            (2 * C₁ * ((2 : ℝ) ^ d * (kappaCoupling n : ℝ)⁻¹ + ε₀ n)) *
              ((n - k : ℕ) : ℝ) ^ (-(1 / d)) by ring,
        Real.mul_rpow hfac_nn (Real.rpow_nonneg hnk_pos.le _), ← Real.rpow_mul hnk_pos.le,
        show -(1 / d) * p = -(p / d) by ring, Real.rpow_neg hnk_pos.le, ← div_eq_mul_inv] at hpow
      exact hpow)
  have h2 := bulk_split_integral
    (integrable_sub_rpow_coupledSortedCost hρ hd hp (by linarith) hmom n k)
    (c := δ₁ n / ((n - k : ℕ) : ℝ) ^ (p / d))
    (div_nonneg (mul_nonneg hC₂.le (add_nonneg (by positivity) (hε₁_nn n))) hnk_pow_pos.le) (by
      filter_upwards [ae_mem_Ioo_quantileCouplingMeasure n] with u hu huA
      have hbd := hb₂ u huA hu k hk
      rwa [mul_assoc, mul_comm (((n - k : ℕ) : ℝ) ^ (-(p / d))), ← mul_assoc,
        Real.rpow_neg hnk_pos.le, ← div_eq_mul_inv] at hbd)
  refine ⟨(h1.trans (add_le_add_right (hcs_n k hk_n).1 _)).trans ?_,
    (h2.trans (add_le_add_right (hcs_n k hk_n).2 _)).trans ?_⟩
  · calc δ₀ n / ((n - k : ℕ) : ℝ) ^ (p / d) + (n : ℝ) ^ (-(p / d + 1))
        ≤ max (δ₀ n) (δ₁ n) / ((n - k : ℕ) : ℝ) ^ (p / d) +
            (n : ℝ) ^ (-(1 : ℝ)) / ((n - k : ℕ) : ℝ) ^ (p / d) :=
          add_le_add (div_le_div_of_nonneg_right (le_max_left _ _) hnk_pow_pos.le) hoff_div
      _ = ε n / ((n - k : ℕ) : ℝ) ^ (p / d) := (add_div _ _ _).symm
  · calc δ₁ n / ((n - k : ℕ) : ℝ) ^ (p / d) + (n : ℝ) ^ (-(p / d + 1))
        ≤ max (δ₀ n) (δ₁ n) / ((n - k : ℕ) : ℝ) ^ (p / d) +
            (n : ℝ) ^ (-(1 : ℝ)) / ((n - k : ℕ) : ℝ) ^ (p / d) :=
          add_le_add (div_le_div_of_nonneg_right (le_max_right _ _) hnk_pow_pos.le) hoff_div
      _ = ε n / ((n - k : ℕ) : ℝ) ^ (p / d) := (add_div _ _ _).symm

/-- Lemma 6.1, equation `\label{y2}`: for $0 < p < \min\{d, r\}$ and any $z_n > 0$ with
$n^{2/r} / z_n \to 0$, there exists $C > 0$ such that eventually for all $m_n + 1 \le k \le n$,
$\mathbb{E}[|\widetilde{Y}_k - \widehat{Y}_k|^p] \le C z_n^p$ and
$\mathbb{E}[|\widetilde{Y}_k^p - \widehat{Y}_k^p|] \le C z_n^p$. -/
theorem integral_sub_coupledSortedCost_rpow_tail_le {ρ : ℝ → ℝ} (hρ : IsNonnegProbDensity ρ)
    {d r p : ℝ} (hp : 0 < p) (hpd : p < d) (hpr : p < r)
    (hmom : Integrable (fun x : ℝ ↦ |x| ^ r) (costMeasure ρ)) {z : ℕ → ℝ} (hz_pos : ∀ n, 0 < z n)
    (hz_omega : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ ((2 : ℝ) / r) / z n) atTop (𝓝 0)) :
    ∃ C > 0, ∀ᶠ n : ℕ in atTop,
      ∀ k ∈ Finset.Icc (bulkCutoff n (kappaCoupling n) + 1) n,
        (∫ u, |weibullCoupledSortedCost d k u - densityCoupledSortedCost ρ k u| ^ p
            ∂quantileCouplingMeasure n ≤ C * (z n) ^ p) ∧
        (∫ u, |(weibullCoupledSortedCost d k u) ^ p - (densityCoupledSortedCost ρ k u) ^ p|
            ∂quantileCouplingMeasure n ≤ C * (z n) ^ p) := by
  have hd : 0 < d := hp.trans hpd
  have hr : 0 < r := hp.trans hpr
  obtain ⟨Cd, hCd, hdens⟩ :=
    integral_densityCoupledSortedCost_rpow_le hρ hr hp hpr hmom hz_pos hz_omega
  let K : ℝ := max (2 ^ (p - 1)) 1
  let B : ℝ := (Real.pi ^ 2 / 6) ^ (p / d)
  let C : ℝ := K * (B + Cd)
  have hB_nn : 0 ≤ B := Real.rpow_nonneg (div_nonneg (sq_nonneg Real.pi) (by norm_num)) _
  have h1_le_zn : ∀ᶠ n : ℕ in atTop, 1 ≤ z n := by
    have hinv : Tendsto (fun n : ℕ ↦ (z n)⁻¹) atTop (𝓝 0) := by
      have hn2r : ∀ᶠ n : ℕ in atTop, 1 ≤ (n : ℝ) ^ ((2 : ℝ) / r) :=
        (eventually_ge_atTop 1).mono fun n hn ↦
          Real.one_le_rpow (by exact_mod_cast hn) (by positivity)
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hz_omega
        (Filter.Eventually.of_forall fun _ ↦ inv_nonneg.mpr (hz_pos _).le)
        (hn2r.mono fun n hn ↦ ?_)
      simpa [div_eq_mul_inv] using mul_le_mul_of_nonneg_right hn (inv_nonneg.mpr (hz_pos n).le)
    filter_upwards [hinv.eventually (Iic_mem_nhds one_pos)] with n hn
    exact (inv_le_one₀ (hz_pos n)).mp hn
  refine ⟨C, by positivity, ?_⟩
  filter_upwards [hdens, h1_le_zn] with n hd_bd hzn1 k hk
  rcases Finset.mem_Icc.mp hk with ⟨hk_lo, hkn⟩
  have hk1 : 1 ≤ k := Nat.le_trans (Nat.le_add_left 1 _) hk_lo
  have hkn_Icc : k ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨hk1, hkn⟩
  have hw_le :
      ∫ u, (weibullCoupledSortedCost d k u) ^ p ∂quantileCouplingMeasure n ≤ B * (z n) ^ p :=
    (integral_weibullCoupledSortedCost_rpow_le_basel hp hpd hk1 hkn).trans
      (le_mul_of_one_le_right hB_nn (Real.one_le_rpow hzn1 hp.le))
  have hd_le := (hd_bd k hkn_Icc).2
  have hint_w := integrable_weibullCoupledSortedCost_rpow hd hp n k
  have hint_d := (hd_bd k hkn_Icc).1
  have hsum : ∫ u, K * ((weibullCoupledSortedCost d k u) ^ p +
      (densityCoupledSortedCost ρ k u) ^ p) ∂quantileCouplingMeasure n ≤ C * (z n) ^ p := by
    rw [integral_const_mul, integral_add hint_w hint_d]
    calc K * (∫ u, (weibullCoupledSortedCost d k u) ^ p ∂quantileCouplingMeasure n +
          ∫ u, (densityCoupledSortedCost ρ k u) ^ p ∂quantileCouplingMeasure n)
        ≤ K * (B * (z n) ^ p + Cd * (z n) ^ p) := by gcongr
      _ = C * (z n) ^ p := by dsimp [C]; ring
  have h1 := (integral_mono_ae (integrable_sub_coupledSortedCost_rpow hρ hd hp hpr hmom n k)
    ((hint_w.add hint_d).const_mul K) (by
      filter_upwards [ae_nonneg_weibullCoupledSortedCost hd k,
        ae_nonneg_densityCoupledSortedCost hρ k] with u hw hρu
      exact abs_sub_rpow_le_two_rpow hw hρu hp)).trans hsum
  have h2 := (integral_mono_ae (integrable_sub_rpow_coupledSortedCost hρ hd hp hpr hmom n k)
    ((hint_w.add hint_d).const_mul K) (by
      filter_upwards [ae_nonneg_weibullCoupledSortedCost hd k,
        ae_nonneg_densityCoupledSortedCost hρ k] with u hw hρu
      exact (abs_rpow_sub_rpow_le_sum hw hρu).trans
        (le_mul_of_one_le_left (by positivity) (le_max_right _ _)))).trans hsum
  exact ⟨h1, h2⟩

/-- Lemma 6.1, equation `\label{y3}` without `HasPseudoDim`: under `IsNonnegProbDensity ρ`,
`0 < d`, `0 < ζ`, `HasCdfRate ρ d ζ`, and $0 < p < r/2$, eventually for all
$1 \le k \le n - \kappa_n$,
$\mathbb{E}[|\widetilde{Y}_k - \widehat{Y}_k|^p] \le C / (n - k)^{p(1/d + \min\{1, \zeta/d\})}$. -/
theorem integral_sub_coupledSortedCost_rpow_bulk_rate_le_of_hasCdfRate
    {ρ : ℝ → ℝ} (hρ : IsNonnegProbDensity ρ) {d ζ r p : ℝ} (hd : 0 < d) (hζ : 0 < ζ)
    (hcdf : HasCdfRate ρ d ζ) (hp : 0 < p) (hpr : p < r / 2)
    (hmom : Integrable (fun x : ℝ ↦ |x| ^ r) (costMeasure ρ)) :
    ∃ C > 0, ∀ᶠ n : ℕ in atTop,
      ∀ k ∈ Finset.Icc 1 (bulkCutoff n (kappaCoupling n)),
        ∫ u, |weibullCoupledSortedCost d k u - densityCoupledSortedCost ρ k u| ^ p
            ∂quantileCouplingMeasure n ≤
          C / ((n - k : ℕ) : ℝ) ^ (p * (1 / d + min 1 (ζ / d))) := by
  obtain ⟨C₁, hC₁, _, _, _, hbulk₁⟩ := coupling_bounds_on_couplingConcEvent_of_tendsto_cdfRatioErr
    hρ hd (tendsto_cdfRatioErr_of_hasCdfRate hζ hcdf)
  obtain ⟨Cζ, hCζ, hcdf_ev⟩ := cdfRatioErr_le_of_hasCdfRate hcdf
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hcdf_ev
  obtain ⟨δζ, hδζ, hballζ⟩ := hcdf_ev
  let α : ℝ := min 1 (ζ / d)
  let K : ℝ := 2 * C₁ * ((2 : ℝ) ^ d + Cζ * (4 : ℝ) ^ ζ)
  let E : ℝ := p * (1 / d + α)
  refine ⟨K ^ p + 1, by positivity, ?_⟩
  have hcs := off_conc_cauchy_schwarz hρ hd hp hpr hmom E
  filter_upwards [eventually_ge_atTop 1, tendsto_kappaCoupling_atTop.eventually_ge_atTop 1,
    weibullCoupledSortedCost_le_on_couplingConcEvent hd, hbulk₁,
    (tendsto_kappaCoupling_rpow_neg' hd 4).eventually (Iio_mem_nhds hδζ), hcs]
    with n hn hκ1 hY hb₁ hrad hcs_n k hk
  rcases Finset.mem_Icc.mp hk with ⟨hk1, hk_bulk⟩
  rw [bulkCutoff_def] at hk_bulk
  have hk_n : k ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨hk1, hk_bulk.trans (Nat.sub_le _ _)⟩
  have hnk_ge1 : (1 : ℝ) ≤ ((n - k : ℕ) : ℝ) := Nat.one_le_cast.mpr (by omega)
  have hnk_pos : (0 : ℝ) < ((n - k : ℕ) : ℝ) := by linarith
  have hnk_le_n : ((n - k : ℕ) : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr (Nat.sub_le _ _)
  have hE_pos : 0 < E := mul_pos hp (add_pos (one_div_pos.mpr hd) (lt_min one_pos (div_pos hζ hd)))
  have hbulk_bd := bulk_split_integral
    (integrable_sub_coupledSortedCost_rpow hρ hd hp (by linarith) hmom n k)
    (c := K ^ p / ((n - k : ℕ) : ℝ) ^ E) (by positivity) (by
      filter_upwards [ae_mem_Ioo_quantileCouplingMeasure n] with u hu huA
      have hY_le := hY u huA k hk
      obtain ⟨hw_pos, hd_pos, _, hhi, hdiff, _, _⟩ := hb₁ u huA hu k hk
      have hκ_le_nk : (kappaCoupling n : ℝ) ≤ ((n - k : ℕ) : ℝ) := Nat.cast_le.mpr (by omega)
      have hκ_pos : (0 : ℝ) < (kappaCoupling n : ℝ) := Nat.cast_pos.mpr (by omega)
      have hd_le_nk : densityCoupledSortedCost ρ k u ≤ 4 * ((n - k : ℕ) : ℝ) ^ (-(1 / d)) := by
        linarith
      have hd_lt_δ : densityCoupledSortedCost ρ k u < δζ := hd_le_nk.trans_lt
        (lt_of_le_of_lt (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hκ_pos hκ_le_nk
          (neg_nonpos.mpr (one_div_pos.mpr hd).le)) (by norm_num)) hrad)
      have herr_le : cdfRatioErr ρ d (densityCoupledSortedCost ρ k u) ≤
          Cζ * (4 : ℝ) ^ ζ * ((n - k : ℕ) : ℝ) ^ (-(ζ / d)) := by
        have hball := hballζ
          (by rw [Real.dist_eq, sub_zero, abs_of_pos hd_pos]; exact hd_lt_δ) hd_pos
        refine hball.trans ?_
        calc Cζ * (densityCoupledSortedCost ρ k u) ^ ζ
            ≤ Cζ * (4 * ((n - k : ℕ) : ℝ) ^ (-(1 / d))) ^ ζ :=
              mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hd_pos.le hd_le_nk hζ.le) hCζ.le
          _ = Cζ * (4 : ℝ) ^ ζ * ((n - k : ℕ) : ℝ) ^ (-(ζ / d)) := by
              rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul hnk_pos.le,
                mul_assoc]; congr 2; ring
      have hYd_le : (weibullCoupledSortedCost d k u) ^ d ≤
          (2 : ℝ) ^ d * ((n - k : ℕ) : ℝ) ^ (-(1 : ℝ)) := by
        calc (weibullCoupledSortedCost d k u) ^ d
            ≤ (2 * ((n - k : ℕ) : ℝ) ^ (-(1 / d))) ^ d :=
              Real.rpow_le_rpow hw_pos.le hY_le hd.le
          _ = (2 : ℝ) ^ d * ((n - k : ℕ) : ℝ) ^ (-(1 : ℝ)) := by
              rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul hnk_pos.le]
              congr 2; field_simp [hd.ne']
      have hα_1 : ((n - k : ℕ) : ℝ) ^ (-(1 : ℝ)) ≤ ((n - k : ℕ) : ℝ) ^ (-α) :=
        Real.rpow_le_rpow_of_exponent_le hnk_ge1 (neg_le_neg (min_le_left 1 (ζ / d)))
      have hα_ζ : ((n - k : ℕ) : ℝ) ^ (-(ζ / d)) ≤ ((n - k : ℕ) : ℝ) ^ (-α) :=
        Real.rpow_le_rpow_of_exponent_le hnk_ge1 (neg_le_neg (min_le_right 1 (ζ / d)))
      have hsum_bd : (weibullCoupledSortedCost d k u) ^ d +
          cdfRatioErr ρ d (densityCoupledSortedCost ρ k u) ≤
          ((2 : ℝ) ^ d + Cζ * (4 : ℝ) ^ ζ) * ((n - k : ℕ) : ℝ) ^ (-α) := by
        have h1 : (weibullCoupledSortedCost d k u) ^ d ≤ (2 : ℝ) ^ d * ((n - k : ℕ) : ℝ) ^ (-α) :=
          hYd_le.trans (mul_le_mul_of_nonneg_left hα_1 (by positivity))
        have h2 : cdfRatioErr ρ d (densityCoupledSortedCost ρ k u) ≤
            Cζ * (4 : ℝ) ^ ζ * ((n - k : ℕ) : ℝ) ^ (-α) :=
          herr_le.trans (mul_le_mul_of_nonneg_left hα_ζ (by positivity))
        linarith
      have hsum_nn : 0 ≤ (weibullCoupledSortedCost d k u) ^ d +
          cdfRatioErr ρ d (densityCoupledSortedCost ρ k u) :=
        add_nonneg (Real.rpow_nonneg hw_pos.le d) (cdfRatioErr_nonneg _ _ _)
      have hlin : |weibullCoupledSortedCost d k u - densityCoupledSortedCost ρ k u| ≤
          K * ((n - k : ℕ) : ℝ) ^ (-(1 / d + α)) :=
        calc |weibullCoupledSortedCost d k u - densityCoupledSortedCost ρ k u|
            ≤ C₁ * weibullCoupledSortedCost d k u *
                ((weibullCoupledSortedCost d k u) ^ d +
                  cdfRatioErr ρ d (densityCoupledSortedCost ρ k u)) := hdiff
          _ ≤ C₁ * (2 * ((n - k : ℕ) : ℝ) ^ (-(1 / d))) *
                (((2 : ℝ) ^ d + Cζ * (4 : ℝ) ^ ζ) * ((n - k : ℕ) : ℝ) ^ (-α)) := by gcongr
          _ = K * (((n - k : ℕ) : ℝ) ^ (-(1 / d)) * ((n - k : ℕ) : ℝ) ^ (-α)) := by
              dsimp [K]; ring
          _ = K * ((n - k : ℕ) : ℝ) ^ (-(1 / d + α)) := by
              rw [← Real.rpow_add hnk_pos]; congr 2; ring
      have hpow := Real.rpow_le_rpow (abs_nonneg _) hlin hp.le
      rwa [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hnk_pos.le,
        show -(1 / d + α) * p = -E by dsimp [E]; ring, Real.rpow_neg hnk_pos.le,
        ← div_eq_mul_inv] at hpow)
  have hoff_bd : (n : ℝ) ^ (-E) ≤ 1 / ((n - k : ℕ) : ℝ) ^ E := by
    rw [one_div, ← Real.rpow_neg hnk_pos.le]
    exact Real.rpow_le_rpow_of_nonpos hnk_pos hnk_le_n (neg_nonpos.mpr hE_pos.le)
  calc ∫ u, |weibullCoupledSortedCost d k u - densityCoupledSortedCost ρ k u| ^ p
        ∂quantileCouplingMeasure n
      ≤ K ^ p / ((n - k : ℕ) : ℝ) ^ E +
          ∫ u, (couplingConcEvent d n)ᶜ.indicator
            (fun u ↦ |weibullCoupledSortedCost d k u - densityCoupledSortedCost ρ k u| ^ p) u
            ∂quantileCouplingMeasure n := hbulk_bd
    _ ≤ K ^ p / ((n - k : ℕ) : ℝ) ^ E + (n : ℝ) ^ (-E) := add_le_add_right (hcs_n k hk_n).1 _
    _ ≤ K ^ p / ((n - k : ℕ) : ℝ) ^ E + 1 / ((n - k : ℕ) : ℝ) ^ E := add_le_add_right hoff_bd _
    _ = (K ^ p + 1) / ((n - k : ℕ) : ℝ) ^ (p * (1 / d + min 1 (ζ / d))) := (add_div _ _ _).symm

/-- Lemma 6.1, equation `\label{y3}`: if additionally `HasCdfRate ρ d ζ` ($\zeta > 0$) and
$0 < p < r/2$, then eventually for all $1 \le k \le n - \kappa_n$,
$\mathbb{E}[|\widetilde{Y}_k - \widehat{Y}_k|^p] \le C / (n - k)^{p(1/d + \min\{1, \zeta/d\})}$. -/
theorem integral_sub_coupledSortedCost_rpow_bulk_rate_le {ρ : ℝ → ℝ} (hρ : IsNonnegProbDensity ρ)
    {d ζ r p : ℝ} (hpd : HasPseudoDim ρ d) (hζ : 0 < ζ) (hcdf : HasCdfRate ρ d ζ)
    (hp : 0 < p) (hpr : p < r / 2)
    (hmom : Integrable (fun x : ℝ ↦ |x| ^ r) (costMeasure ρ)) :
    ∃ C > 0, ∀ᶠ n : ℕ in atTop,
      ∀ k ∈ Finset.Icc 1 (bulkCutoff n (kappaCoupling n)),
        ∫ u, |weibullCoupledSortedCost d k u - densityCoupledSortedCost ρ k u| ^ p
            ∂quantileCouplingMeasure n ≤
          C / ((n - k : ℕ) : ℝ) ^ (p * (1 / d + min 1 (ζ / d))) :=
  integral_sub_coupledSortedCost_rpow_bulk_rate_le_of_hasCdfRate hρ (hasPseudoDim_iff.mp hpd).1
    hζ hcdf hp hpr hmom

end Papers.arxiv_2510_22701
