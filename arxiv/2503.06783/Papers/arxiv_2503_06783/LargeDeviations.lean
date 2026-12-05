module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bernard Bercu, Stefano Favaro, "A new look
   on large deviations and concentration inequalities for the Ewens-Pitman model",
   arXiv:2503.06783, https://arxiv.org/abs/2503.06783. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2503_06783.SharpExpansion

import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Feng–Hoppe Large Deviation Principle for the Ewens–Pitman Model

Formalizes Section 2 and Theorem `\label{T-LDP}` of
*A new look on large deviations and concentration inequalities for the Ewens-Pitman model*
(`arXiv:2503.06783`):

1. Asymptotic growth $\lim_{n \to \infty} n^{-\alpha} \mathbb{E}_{\alpha,0}[K_n] =
   (\alpha \Gamma(\alpha))^{-1}$ and Jensen's inequality (`\eqref{JENSENKN}`) yielding
   $\lim_{n \to \infty} n^{-1} \log m_n(t) = 0$ for $t \le 0$ (`\eqref{CVGNEGLAPLACE}`) when
   $\theta = 0$.
2. Logarithmic asymptotics $\lim_{n \to \infty} n^{-1} \log m_n(t) = -\log d(t) = L_\alpha(t)$
   for $t > 0$ (`\eqref{CVGLAPLACE0}`) deduced from the two-sided sharp Mittag-Leffler MGF bounds
   (`\eqref{ULBMNT}`).
3. Gamma-ratio bounds and change-of-measure MGF comparisons (`\eqref{PRMGFN0}` and
   `\eqref{PRMGFN00}`) extending the scaled log-MGF limit
   $\lim_{n \to \infty} n^{-1} \log \mathbb{E}_{\alpha,\theta}[\exp(t K_n)] = L_\alpha(t)$
   (`\eqref{CVGLAPLACEN0}`, `\eqref{loglap}`) to all $\theta > -\alpha$ and $t \in \mathbb{R}$.
4. The Feng–Hoppe large deviation principle (Theorem `\label{T-LDP}`) for the sequence of laws
   of $K_n / n$ under $\mathbb{P}_{\alpha,\theta}$ with good rate function $I_\alpha$.

## Main declarations

- `tendsto_expected_numBlocks_theta_zero_div_rpow`:
  $\lim_{n \to \infty} n^{-\alpha} \mathbb{E}_{\alpha,0}[K_n] = (\alpha \Gamma(\alpha))^{-1}$.
- `jensen_log_epMGF_le`: Jensen's inequality $t \mathbb{E}_{\alpha,\theta}[K_n] \le
  \log \mathbb{E}_{\alpha,\theta}[\exp(t K_n)] \le t$ for $t \le 0$ (`\eqref{JENSENKN}`).
- `tendsto_scaled_log_epMGF_theta_zero_of_nonpos`, `tendsto_scaled_log_epMGF_theta_zero_of_pos`,
  `tendsto_scaled_log_epMGF_theta_zero`: scaled log-MGF limit at $\theta = 0$
  (`\eqref{CVGNEGLAPLACE}`, `\eqref{CVGLAPLACE0}`).
- `gamma_ratio_le_of_pos`, `gamma_ratio_ge_min_one_of_pos`, `epMGF_bounds_of_theta_pos`:
  Gamma-ratio and MGF comparison bounds for $\theta > 0$ (`\eqref{PRMGFN0}`).
- `gamma_ratio_gt_rpow_of_neg`, `gamma_ratio_le_gamma_one_add_of_neg`, `epMGF_bounds_of_theta_neg`:
  Gamma-ratio and MGF comparison bounds for $-\alpha < \theta < 0$ (`\eqref{PRMGFN00}`).
- `tendsto_scaled_log_epCn`, `tendsto_scaled_log_epMGF`: convergence
  $\lim_{n \to \infty} n^{-1} \log c_n(\alpha, \theta) = 0$ and
  $\lim_{n \to \infty} n^{-1} \log m_n(t) = L_\alpha(t)$ for all $\theta > -\alpha$ and
  $t \in \mathbb{R}$ (`\eqref{CVGLAPLACEN0}`, `\eqref{loglap}`).
- `epBlockRatioLaw`, `epBlockRatioLaw_def`, `isProbabilityMeasure_epBlockRatioLaw`,
  `epBlockRatioLaw_compl_Icc_eq_zero`, `cgf_id_epBlockRatioLaw_eq`, `feng_hoppe_ldp`:
  law of $K_n / n$ and Theorem `\label{T-LDP}`.

## Source correspondence

Corresponds to `main.tex` (arXiv:2503.06783):
- Section 1 (lines 288–309, Theorem `\label{T-LDP}`, `\eqref{loglap}`): `feng_hoppe_ldp`,
  `tendsto_scaled_log_epMGF`.
- Section 2 (lines 602–693, `\eqref{JENSENKN}`, `\eqref{CVGNEGLAPLACE}`, `\eqref{CVGLAPLACE0}`,
  `\eqref{PRMGFN0}`, `\eqref{CVGLAPLACEN0}`, `\eqref{PRMGFN00}`): all declarations in this module.

## Formalization Notes

- In Section 2 (`\eqref{PRMGFN0}`, line 667), the paper restricts to $K_n \ge 2$ to assert
  $\Gamma(\theta_\alpha + K_n) > \Gamma(K_n)$ for $\theta > 0$, and in `\eqref{PRMGFN00}` (line 682)
  restricts to $K_n \ge 3$ to assert $\Gamma(K_n) > \Gamma(\theta_\alpha + K_n)$ for
  $-\alpha < \theta < 0$. Because $\mathbb{P}_{\alpha,\theta}(K_n = 1) > 0$ for all $n \ge 1$ and
  $\Gamma(s + 1) < 1$ for $0 < s < 1$ while $\Gamma(s + 1) > 1$ for $-1 < s < 0$, the uniform
  pointwise bounds valid for all $K_n \ge 1$ replace $1$ by $\min(1, \Gamma(\theta_\alpha + 1))$
  in the lower bound of `\eqref{PRMGFN0}` (`epMGF_bounds_of_theta_pos`) and by
  $\Gamma(\theta_\alpha + 1)$ in the upper bound of `\eqref{PRMGFN00}`
  (`epMGF_bounds_of_theta_neg`).
-/

public section

namespace Papers.arxiv_2503_06783

open Filter MeasureTheory Set Topology
open scoped ENNReal Nat Real

/-! ### Elementary Measurability and Expectation Helpers -/

private lemma measurable_numBlocks_nat (n : ℕ) : Measurable (numBlocks n) := by
  cases n with
  | zero =>
    have h0 : numBlocks 0 = fun _ ↦ 0 := by ext ω; simp [numBlocks_def]
    rw [h0]
    exact measurable_const
  | succ m =>
    have hm : numBlocks (m + 1) =
        (fun Q : PartitionN m ↦ Q.parts.card) ∘ (fun ω : EPΩ ↦ ω m) := by
      ext ω; simp [numBlocks_def]
    rw [hm]
    exact Measurable.of_discrete.comp (measurable_pi_apply m)

private lemma measurable_numBlocks (n : ℕ) :
    Measurable (fun ω : EPΩ ↦ (numBlocks n ω : ℝ)) :=
  (Measurable.of_discrete (f := fun k : ℕ ↦ (k : ℝ))).comp (measurable_numBlocks_nat n)

private lemma integrable_numBlocks (α θ : ℝ) (n : ℕ) :
    Integrable (fun ω : EPΩ ↦ (numBlocks n ω : ℝ)) (epMeasure α θ) := by
  refine Integrable.of_bound (measurable_numBlocks n).aestronglyMeasurable (n : ℝ)
    (ae_of_all _ fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
  exact_mod_cast numBlocks_le n ω

private lemma epMGF_pos (α θ : ℝ) (n : ℕ) (t : ℝ) : 0 < epMGF α θ n t := by
  rw [epMGF_def, ProbabilityTheory.mgf]
  have hconst : (0 : ℝ) < ∫ _ : EPΩ, Real.exp (-|t| * (n : ℝ)) ∂epMeasure α θ := by
    rw [integral_const]
    simp only [Measure.real, measure_univ, ENNReal.toReal_one, one_smul]
    exact Real.exp_pos _
  refine hconst.trans_le (integral_mono (integrable_const _)
    (integrable_exp_mul_numBlocks α θ n t) fun ω ↦ Real.exp_le_exp.mpr ?_)
  have hk_nonneg : (0 : ℝ) ≤ (numBlocks n ω : ℝ) := Nat.cast_nonneg _
  have hk_le : (numBlocks n ω : ℝ) ≤ (n : ℝ) := by exact_mod_cast numBlocks_le n ω
  calc -|t| * (n : ℝ)
      ≤ -|t| * (numBlocks n ω : ℝ) :=
        mul_le_mul_of_nonpos_left hk_le (neg_nonpos.mpr (abs_nonneg t))
    _ ≤ t * (numBlocks n ω : ℝ) :=
        mul_le_mul_of_nonneg_right (neg_abs_le t) hk_nonneg

/-! ### Asymptotics at $\theta = 0$
(`\eqref{JENSENKN}`, `\eqref{CVGNEGLAPLACE}`, `\eqref{CVGLAPLACE0}`) -/

private lemma gamma_add_div_rpow_mul_gamma_bounds {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {n : ℕ} (hn : 1 ≤ n) :
    ((n : ℝ) / ((n : ℝ) + α)) ^ (1 - α) ≤
        Real.Gamma ((n : ℝ) + α) / ((n : ℝ) ^ α * Real.Gamma (n : ℝ)) ∧
      Real.Gamma ((n : ℝ) + α) / ((n : ℝ) ^ α * Real.Gamma (n : ℝ)) ≤ 1 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hnα_pos : 0 < (n : ℝ) + α := by linarith
  have hGn_pos : 0 < Real.Gamma (n : ℝ) := Real.Gamma_pos_of_pos hn_pos
  have hden_pos : 0 < (n : ℝ) ^ α * Real.Gamma (n : ℝ) :=
    mul_pos (Real.rpow_pos_of_pos hn_pos α) hGn_pos
  refine ⟨?_, ?_⟩
  · have hw := gamma_add_le_rpow_mul_gamma hnα_pos (by linarith : 0 ≤ 1 - α)
      (by linarith : 1 - α ≤ 1)
    have hrec : Real.Gamma (((n : ℝ) + α) + (1 - α)) = (n : ℝ) * Real.Gamma (n : ℝ) := by
      rw [show ((n : ℝ) + α) + (1 - α) = (n : ℝ) + 1 by ring, Real.Gamma_add_one hn_pos.ne']
    rw [hrec] at hw
    rw [Real.div_rpow hn_pos.le hnα_pos.le,
      div_le_div_iff₀ (Real.rpow_pos_of_pos hnα_pos (1 - α)) hden_pos]
    have hpow_eq : (n : ℝ) ^ (1 - α) * ((n : ℝ) ^ α * Real.Gamma (n : ℝ)) =
        (n : ℝ) * Real.Gamma (n : ℝ) := by
      calc (n : ℝ) ^ (1 - α) * ((n : ℝ) ^ α * Real.Gamma (n : ℝ))
          = ((n : ℝ) ^ (1 - α) * (n : ℝ) ^ α) * Real.Gamma (n : ℝ) := by ring
        _ = (n : ℝ) ^ ((1 - α) + α) * Real.Gamma (n : ℝ) := by
            rw [← Real.rpow_add hn_pos]
        _ = (n : ℝ) * Real.Gamma (n : ℝ) := by simp
    rw [hpow_eq, mul_comm (Real.Gamma ((n : ℝ) + α))]
    exact hw
  · rw [div_le_one hden_pos]
    exact gamma_add_le_rpow_mul_gamma hn_pos hα0.le hα1.le

/-- Asymptotic growth of the expected number of blocks under $\mathbb{P}_{\alpha,0}$:
$$\lim_{n \to \infty} \frac{1}{n^\alpha} \mathbb{E}_{\alpha,0}[K_n] =
  \frac{1}{\alpha\Gamma(\alpha)}.$$ -/
theorem tendsto_expected_numBlocks_theta_zero_div_rpow {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    Filter.Tendsto (fun n : ℕ ↦ (1 / (n : ℝ) ^ α) * ∫ ω, (numBlocks n ω : ℝ) ∂epMeasure α 0)
      Filter.atTop (nhds (1 / (α * Real.Gamma α))) := by
  have hGα_ne : α * Real.Gamma α ≠ 0 := (mul_pos hα0 (Real.Gamma_pos_of_pos hα0)).ne'
  have hratio : Filter.Tendsto
      (fun n : ℕ ↦ Real.Gamma ((n : ℝ) + α) / ((n : ℝ) ^ α * Real.Gamma (n : ℝ)))
      Filter.atTop (nhds 1) := by
    have hbase : Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) / ((n : ℝ) + α)) Filter.atTop (nhds 1) := by
      have hdiv : Filter.Tendsto (fun n : ℕ ↦ 1 / (1 + α / (n : ℝ))) Filter.atTop (nhds 1) := by
        have hαn : Filter.Tendsto (fun n : ℕ ↦ α / (n : ℝ)) Filter.atTop (nhds 0) :=
          (tendsto_const_nhds (x := α)).div_atTop (tendsto_natCast_atTop_atTop (R := ℝ))
        have h1 : Filter.Tendsto (fun n : ℕ ↦ 1 + α / (n : ℝ)) Filter.atTop (nhds 1) := by
          simpa using (tendsto_const_nhds (x := (1 : ℝ))).add hαn
        simpa using h1.inv₀ one_ne_zero
      refine hdiv.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop 1] with n hn
      have hn_ne : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
      have hnα_ne : (n : ℝ) + α ≠ 0 := by
        have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        linarith
      field_simp [hn_ne, hnα_ne]
    have hlow : Filter.Tendsto (fun n : ℕ ↦ ((n : ℝ) / ((n : ℝ) + α)) ^ (1 - α))
        Filter.atTop (nhds 1) := by
      simpa using hbase.rpow_const (Or.inr (by linarith : 0 ≤ 1 - α))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
    · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
      exact (gamma_add_div_rpow_mul_gamma_bounds hα0 hα1 hn).1
    · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
      exact (gamma_add_div_rpow_mul_gamma_bounds hα0 hα1 hn).2
  have hmul := hratio.const_mul (1 / (α * Real.Gamma α))
  rw [mul_one] at hmul
  refine hmul.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  rw [integral_numBlocks_theta_zero hα0 hα1 hn]
  ring

/-- Jensen's inequality (`\eqref{JENSENKN}`) for $t \le 0$ and $n \ge 1$:
$$t \mathbb{E}_{\alpha,\theta}[K_n] \le \log \mathbb{E}_{\alpha,\theta}[\exp(t K_n)] \le t.$$ -/
theorem jensen_log_epMGF_le (α θ : ℝ) {n : ℕ} (hn : 1 ≤ n) {t : ℝ} (ht : t ≤ 0) :
    t * (∫ ω, (numBlocks n ω : ℝ) ∂epMeasure α θ) ≤ Real.log (epMGF α θ n t) ∧
      Real.log (epMGF α θ n t) ≤ t := by
  have hm_pos : 0 < epMGF α θ n t := epMGF_pos α θ n t
  refine ⟨?_, ?_⟩
  · set μ : ℝ := ∫ ω, (numBlocks n ω : ℝ) ∂epMeasure α θ
    have hlin : ∫ ω, (1 + t * ((numBlocks n ω : ℝ) - μ)) ∂epMeasure α θ = 1 := by
      have hint : Integrable (fun ω : EPΩ ↦ t * ((numBlocks n ω : ℝ) - μ)) (epMeasure α θ) :=
        ((integrable_numBlocks α θ n).sub (integrable_const μ)).const_mul t
      rw [integral_add (integrable_const 1) hint, integral_const_mul,
        integral_sub (integrable_numBlocks α θ n) (integrable_const μ)]
      simp [Measure.real, μ]
    have hexp_int : ∫ ω, Real.exp (t * ((numBlocks n ω : ℝ) - μ)) ∂epMeasure α θ =
        Real.exp (-t * μ) * epMGF α θ n t := by
      have hrew : (fun ω : EPΩ ↦ Real.exp (t * ((numBlocks n ω : ℝ) - μ))) =
          fun ω ↦ Real.exp (-t * μ) * Real.exp (t * (numBlocks n ω : ℝ)) := by
        ext ω
        rw [← Real.exp_add]
        congr 1
        ring
      rw [hrew, integral_const_mul, epMGF_def, ProbabilityTheory.mgf]
    have h1_le : 1 ≤ Real.exp (-t * μ) * epMGF α θ n t := by
      rw [← hlin, ← hexp_int]
      refine integral_mono ((integrable_const 1).add
        (((integrable_numBlocks α θ n).sub (integrable_const μ)).const_mul t))
        ((integrable_exp_mul_numBlocks α θ n t).const_mul (Real.exp (-t * μ)) |>.congr
          (ae_of_all _ fun ω ↦ by dsimp only; rw [← Real.exp_add]; congr 1; ring))
        fun ω ↦ by linarith [Real.add_one_le_exp (t * ((numBlocks n ω : ℝ) - μ))]
    have hexp_le : Real.exp (t * μ) ≤ epMGF α θ n t := by
      have hmul := mul_le_mul_of_nonneg_left h1_le (Real.exp_pos (t * μ)).le
      rw [mul_one, ← mul_assoc, ← Real.exp_add, show t * μ + -t * μ = 0 by ring,
        Real.exp_zero, one_mul] at hmul
      exact hmul
    simpa using Real.log_le_log (Real.exp_pos (t * μ)) hexp_le
  · have hm_le : epMGF α θ n t ≤ Real.exp t := by
      have h1 : epMGF α θ n t ≤ ∫ _ : EPΩ, Real.exp t ∂epMeasure α θ := by
        rw [epMGF_def, ProbabilityTheory.mgf]
        refine integral_mono (integrable_exp_mul_numBlocks α θ n t) (integrable_const _) fun ω ↦
          Real.exp_le_exp.mpr ?_
        have hk1 : (1 : ℝ) ≤ (numBlocks n ω : ℝ) := by exact_mod_cast one_le_numBlocks hn ω
        simpa using mul_le_mul_of_nonpos_left hk1 ht
      simpa [Measure.real] using h1
    simpa using Real.log_le_log hm_pos hm_le

/-- Scaled log-MGF limit for $t \le 0$ when $\theta = 0$ (`\eqref{CVGNEGLAPLACE}`):
$$\lim_{n \to \infty} \frac{1}{n} \log m_n(t) = 0.$$ -/
theorem tendsto_scaled_log_epMGF_theta_zero_of_nonpos {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {t : ℝ} (ht : t ≤ 0) :
    Filter.Tendsto (fun n : ℕ ↦ (1 / (n : ℝ)) * Real.log (epMGF α 0 n t))
      Filter.atTop (nhds 0) := by
  have h_rpow : Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (α - 1)) Filter.atTop (nhds 0) :=
    (tendsto_rpow_neg_atTop (by linarith : 0 < -(α - 1))).comp tendsto_natCast_atTop_atTop |>.congr
      fun n ↦ by simp
  have h_mean_div_n : Filter.Tendsto
      (fun n : ℕ ↦ (1 / (n : ℝ)) * ∫ ω, (numBlocks n ω : ℝ) ∂epMeasure α 0)
      Filter.atTop (nhds 0) := by
    have hprod := h_rpow.mul (tendsto_expected_numBlocks_theta_zero_div_rpow hα0 hα1)
    rw [zero_mul] at hprod
    refine hprod.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    calc (n : ℝ) ^ (α - 1) * ((1 / (n : ℝ) ^ α) * ∫ ω, (numBlocks n ω : ℝ) ∂epMeasure α 0)
        = ((n : ℝ) ^ (α - 1) / (n : ℝ) ^ α) * ∫ ω, (numBlocks n ω : ℝ) ∂epMeasure α 0 := by ring
      _ = (n : ℝ) ^ ((α - 1) - α) * ∫ ω, (numBlocks n ω : ℝ) ∂epMeasure α 0 := by
          rw [← Real.rpow_sub hn_pos]
      _ = (1 / (n : ℝ)) * ∫ ω, (numBlocks n ω : ℝ) ∂epMeasure α 0 := by
          rw [show (α - 1) - α = (-1 : ℝ) by ring, Real.rpow_neg_one, one_div]
  have h_low : Filter.Tendsto
      (fun n : ℕ ↦ t * ((1 / (n : ℝ)) * ∫ ω, (numBlocks n ω : ℝ) ∂epMeasure α 0))
      Filter.atTop (nhds 0) := by
    simpa using h_mean_div_n.const_mul t
  have h_high : Filter.Tendsto (fun n : ℕ ↦ (1 / (n : ℝ)) * t) Filter.atTop (nhds 0) := by
    have hinv : Filter.Tendsto (fun n : ℕ ↦ 1 / (n : ℝ)) Filter.atTop (nhds 0) :=
      (tendsto_const_nhds (x := (1 : ℝ))).div_atTop (tendsto_natCast_atTop_atTop (R := ℝ))
    simpa using hinv.mul_const t
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h_low h_high ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hn_nonneg : (0 : ℝ) ≤ 1 / (n : ℝ) := by positivity
    have h_rew : t * ((1 / (n : ℝ)) * ∫ ω, (numBlocks n ω : ℝ) ∂epMeasure α 0) =
        (1 / (n : ℝ)) * (t * ∫ ω, (numBlocks n ω : ℝ) ∂epMeasure α 0) := by ring
    rw [h_rew]
    exact mul_le_mul_of_nonneg_left (jensen_log_epMGF_le α 0 hn ht).1 hn_nonneg
  · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hn_nonneg : (0 : ℝ) ≤ 1 / (n : ℝ) := by positivity
    exact mul_le_mul_of_nonneg_left (jensen_log_epMGF_le α 0 hn ht).2 hn_nonneg

/-- Scaled log-MGF limit for $t > 0$ when $\theta = 0$ (`\eqref{CVGLAPLACE0}`):
$$\lim_{n \to \infty} \frac{1}{n} \log m_n(t) = -\log d(t) = L_\alpha(t).$$ -/
theorem tendsto_scaled_log_epMGF_theta_zero_of_pos {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {t : ℝ} (ht : 0 < t) :
    Filter.Tendsto (fun n : ℕ ↦ (1 / (n : ℝ)) * Real.log (epMGF α 0 n t))
      Filter.atTop (nhds (cumulantLimit α t)) := by
  set d : ℝ := contractionFactor α t
  have hd_pos : 0 < d := contractionFactor_pos hα0 ht
  have hd_lt : d < 1 := contractionFactor_lt_one hα0 ht
  have hL : cumulantLimit α t = -Real.log d := cumulantLimit_eq_neg_log_contractionFactor α ht
  rw [hL]
  let err : ℕ → ℝ := fun n ↦
    (n : ℝ) ^ (1 - α) * Real.Gamma (1 + α) * d ^ n /
      (((n : ℝ) - α) * Real.pi * Real.sin (Real.pi * α) * (1 - Real.exp (-t)))
  have herr_tendsto : Filter.Tendsto err Filter.atTop (nhds 0) := by
    have h_sin : 0 < Real.sin (Real.pi * α) :=
      Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hα0)
        (mul_lt_of_lt_one_right Real.pi_pos hα1)
    have h_et : 0 < 1 - Real.exp (-t) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ht))
    set C : ℝ := Real.Gamma (1 + α) / (Real.pi * Real.sin (Real.pi * α) * (1 - Real.exp (-t)))
    have hC_nonneg : 0 ≤ C := by
      have : 0 < Real.Gamma (1 + α) := Real.Gamma_pos_of_pos (by linarith)
      positivity
    have h_ndn : Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) * d ^ n) Filter.atTop (nhds 0) := by
      have hb : 0 < -Real.log d := neg_pos.mpr (Real.log_neg hd_pos hd_lt)
      have hreal := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 (-Real.log d) hb).comp
        (tendsto_natCast_atTop_atTop (R := ℝ))
      refine hreal.congr fun n ↦ ?_
      dsimp only [Function.comp_apply]
      rw [Real.rpow_one, neg_neg, mul_comm (Real.log d), Real.exp_nat_mul, Real.exp_log hd_pos]
    have h_dom : Filter.Tendsto (fun n : ℕ ↦ 2 * C * ((n : ℝ) * d ^ n)) Filter.atTop (nhds 0) := by
      simpa using h_ndn.const_mul (2 * C)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h_dom ?_ ?_
    · filter_upwards [Filter.eventually_ge_atTop 2] with n hn
      have hnα : 0 < (n : ℝ) - α := by
        have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        linarith
      dsimp only [err]
      positivity
    · filter_upwards [Filter.eventually_ge_atTop 2] with n hn
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
      have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have hnα : 0 < (n : ℝ) - α := by linarith
      have hrpow_le : (n : ℝ) ^ (1 - α) ≤ (n : ℝ) := by
        simpa using Real.rpow_le_rpow_of_exponent_le hn1 (by linarith : 1 - α ≤ 1)
      have hfrac_le : (n : ℝ) ^ (1 - α) / ((n : ℝ) - α) ≤ 2 * (n : ℝ) := by
        rw [div_le_iff₀ hnα]
        nlinarith
      have hrew : err n = C * (((n : ℝ) ^ (1 - α) / ((n : ℝ) - α)) * d ^ n) := by
        dsimp only [err, C]
        simp only [div_eq_mul_inv, mul_inv]
        ring
      rw [hrew]
      calc C * (((n : ℝ) ^ (1 - α) / ((n : ℝ) - α)) * d ^ n)
          ≤ C * ((2 * (n : ℝ)) * d ^ n) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right hfrac_le (pow_nonneg hd_pos.le n)) hC_nonneg
        _ = 2 * C * ((n : ℝ) * d ^ n) := by ring
  have hinv : Filter.Tendsto (fun n : ℕ ↦ 1 / (n : ℝ)) Filter.atTop (nhds 0) :=
    (tendsto_const_nhds (x := (1 : ℝ))).div_atTop (tendsto_natCast_atTop_atTop (R := ℝ))
  have h_low : Filter.Tendsto
      (fun n : ℕ ↦ (1 / (n : ℝ)) * Real.log ((1 / α) * (1 / 2)) + (-Real.log d))
      Filter.atTop (nhds (-Real.log d)) := by
    have h0 : Filter.Tendsto
        (fun n : ℕ ↦ (1 / (n : ℝ)) * Real.log ((1 / α) * (1 / 2))) Filter.atTop (nhds 0) := by
      simpa using hinv.mul_const (Real.log ((1 / α) * (1 / 2)))
    simpa using h0.add tendsto_const_nhds
  have h_high : Filter.Tendsto
      (fun n : ℕ ↦ (1 / (n : ℝ)) * Real.log (1 / α) + (-Real.log d))
      Filter.atTop (nhds (-Real.log d)) := by
    have h0 : Filter.Tendsto (fun n : ℕ ↦ (1 / (n : ℝ)) * Real.log (1 / α))
        Filter.atTop (nhds 0) := by
      simpa using hinv.mul_const (Real.log (1 / α))
    simpa using h0.add tendsto_const_nhds
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h_low h_high ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop 2,
      (tendsto_order.mp herr_tendsto).2 (1 / 2) (by norm_num)] with n hn herr_lt
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hdn_pos : 0 < d ^ n := pow_pos hd_pos n
    have h_prod_pos : 0 < (1 / α) * (1 / 2) * (d ^ n)⁻¹ := by positivity
    have h_mgf_ge : (1 / α) * (1 / 2) * (d ^ n)⁻¹ ≤ epMGF α 0 n t := by
      calc (1 / α) * (1 / 2) * (d ^ n)⁻¹
          = (1 / α) * (d ^ n)⁻¹ * (1 / 2) := by ring
        _ ≤ (1 / α) * (d ^ n)⁻¹ * (1 - err n) :=
            mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ ≤ epMGF α 0 n t := (epMGF_theta_zero_gt_lower hα0 hα1 hn ht).le
    have hlog := Real.log_le_log h_prod_pos h_mgf_ge
    rw [Real.log_mul (by positivity) (inv_ne_zero hdn_pos.ne'), Real.log_inv,
      Real.log_pow] at hlog
    have hscale := mul_le_mul_of_nonneg_left hlog (by positivity : (0 : ℝ) ≤ 1 / (n : ℝ))
    have hrew : (1 / (n : ℝ)) * (Real.log ((1 / α) * (1 / 2)) + -((n : ℝ) * Real.log d)) =
        (1 / (n : ℝ)) * Real.log ((1 / α) * (1 / 2)) + (-Real.log d) := by
      field_simp [hn_pos.ne']
    rwa [hrew] at hscale
  · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hdn_pos : 0 < d ^ n := pow_pos hd_pos n
    have hlog := Real.log_le_log (epMGF_pos α 0 n t) (epMGF_theta_zero_lt_upper hα0 hα1 hn ht).le
    rw [Real.log_mul (by positivity) (inv_ne_zero hdn_pos.ne'), Real.log_inv,
      Real.log_pow] at hlog
    have hscale := mul_le_mul_of_nonneg_left hlog (by positivity : (0 : ℝ) ≤ 1 / (n : ℝ))
    have hrew : (1 / (n : ℝ)) * (Real.log (1 / α) + -((n : ℝ) * Real.log d)) =
        (1 / (n : ℝ)) * Real.log (1 / α) + (-Real.log d) := by
      field_simp [hn_pos.ne']
    rwa [hrew] at hscale

/-- Scaled log-MGF limit at $\theta = 0$ for all $t \in \mathbb{R}$. -/
theorem tendsto_scaled_log_epMGF_theta_zero {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (t : ℝ) :
    Filter.Tendsto (fun n : ℕ ↦ (1 / (n : ℝ)) * Real.log (epMGF α 0 n t))
      Filter.atTop (nhds (cumulantLimit α t)) := by
  rcases le_or_gt t 0 with ht | ht
  · rw [cumulantLimit_of_nonpos α ht]
    exact tendsto_scaled_log_epMGF_theta_zero_of_nonpos hα0 hα1 ht
  · exact tendsto_scaled_log_epMGF_theta_zero_of_pos hα0 hα1 ht

/-! ### Gamma-Ratio Bounds and MGF Comparisons for $\theta \neq 0$
(`\eqref{PRMGFN0}`, `\eqref{PRMGFN00}`) -/

private lemma gamma_nat_add_le_pow_mul_gamma (m : ℕ) {x : ℝ} (hx : 0 < x) :
    Real.Gamma ((m : ℝ) + x) ≤ ((m : ℝ) + x) ^ m * Real.Gamma x := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hmx_pos : 0 < (m : ℝ) + x := by positivity
    have hrew : ((m + 1 : ℕ) : ℝ) + x = ((m : ℝ) + x) + 1 := by push_cast; ring
    rw [hrew, Real.Gamma_add_one hmx_pos.ne']
    have hstep : ((m : ℝ) + x) ^ m * Real.Gamma x ≤ (((m + 1 : ℕ) : ℝ) + x) ^ m * Real.Gamma x :=
      mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ hmx_pos.le (by push_cast; linarith) m)
        (Real.Gamma_pos_of_pos hx).le
    calc ((m : ℝ) + x) * Real.Gamma ((m : ℝ) + x)
        ≤ ((m : ℝ) + x) * (((m : ℝ) + x) ^ m * Real.Gamma x) :=
          mul_le_mul_of_nonneg_left ih hmx_pos.le
      _ ≤ (((m + 1 : ℕ) : ℝ) + x) * ((((m + 1 : ℕ) : ℝ) + x) ^ m * Real.Gamma x) :=
          mul_le_mul (by push_cast; linarith) hstep (by positivity) (by positivity)
      _ = (((m : ℝ) + x) + 1) ^ (m + 1) * Real.Gamma x := by
          push_cast
          rw [pow_succ']
          ring

private lemma gamma_le_gamma_add_of_two_le {x s : ℝ} (hx : 2 ≤ x) (hs : 0 ≤ s) :
    Real.Gamma x ≤ Real.Gamma (x + s) := by
  rcases eq_or_lt_of_le hs with rfl | hs_pos
  · simp
  have hconv := Real.convexOn_Gamma
  have h1_mem : (1 : ℝ) ∈ Ioi (0 : ℝ) := Set.mem_Ioi.mpr zero_lt_one
  have hx_mem : x ∈ Ioi (0 : ℝ) := Set.mem_Ioi.mpr (by linarith)
  have hxs_mem : x + s ∈ Ioi (0 : ℝ) := Set.mem_Ioi.mpr (by linarith)
  have hG2 : Real.Gamma 2 = 1 := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.Gamma_add_one one_ne_zero, Real.Gamma_one, mul_one]
  rcases eq_or_lt_of_le hx with rfl | hx_gt2
  · have hslope := hconv.secant_mono_aux2 h1_mem hxs_mem (by norm_num : (1 : ℝ) < 2)
      (by linarith : (2 : ℝ) < 2 + s)
    rw [Real.Gamma_one, hG2, sub_self, zero_div, le_div_iff₀ (by linarith : (0 : ℝ) < 2 + s - 1),
      zero_mul, sub_nonneg] at hslope
    linarith
  · have hslope1 := hconv.secant_mono_aux2 h1_mem hx_mem (by norm_num : (1 : ℝ) < 2) hx_gt2
    have hslope2 := hconv.secant_mono_aux2 h1_mem hxs_mem (by linarith : (1 : ℝ) < x)
      (by linarith : x < x + s)
    rw [Real.Gamma_one, hG2, sub_self, zero_div] at hslope1
    rw [Real.Gamma_one] at hslope2
    have hmul2 := (le_div_iff₀ (by linarith : (0 : ℝ) < x + s - 1)).mp hslope2
    have hmul1 : Real.Gamma x - 1 ≤ ((Real.Gamma x - 1) / (x - 1)) * (x + s - 1) := by
      calc Real.Gamma x - 1
          = ((Real.Gamma x - 1) / (x - 1)) * (x - 1) :=
            (div_mul_cancel₀ _ (by linarith : x - 1 ≠ 0)).symm
        _ ≤ ((Real.Gamma x - 1) / (x - 1)) * (x + s - 1) :=
            mul_le_mul_of_nonneg_left (by linarith) hslope1
    linarith

/-- Upper bound on the Gamma ratio $\Gamma(s + k) / \Gamma(k)$ for $s > 0$ and $1 \le k \le n$
(`\eqref{PRMGFN0}`). -/
theorem gamma_ratio_le_of_pos {s : ℝ} (hs : 0 < s) {k n : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    Real.Gamma (s + (k : ℝ)) / Real.Gamma (k : ℝ) ≤ ((Nat.floor s : ℝ) + (n : ℝ)) ^ s := by
  set m : ℕ := Nat.floor s
  have hm_le : (m : ℝ) ≤ s := Nat.floor_le hs.le
  have hs_lt : s < (m : ℝ) + 1 := Nat.lt_floor_add_one s
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hmk_pos : 0 < (m : ℝ) + (k : ℝ) := by positivity
  have hw := gamma_add_le_rpow_mul_gamma hmk_pos (by linarith : 0 ≤ s - (m : ℝ))
    (by linarith : s - (m : ℝ) ≤ 1)
  have harg : ((m : ℝ) + (k : ℝ)) + (s - (m : ℝ)) = s + (k : ℝ) := by ring
  rw [harg] at hw
  have hnat := gamma_nat_add_le_pow_mul_gamma m hk_pos
  have hGk_pos : 0 < Real.Gamma (k : ℝ) := Real.Gamma_pos_of_pos hk_pos
  rw [div_le_iff₀ hGk_pos]
  calc Real.Gamma (s + (k : ℝ))
      ≤ ((m : ℝ) + (k : ℝ)) ^ (s - (m : ℝ)) * Real.Gamma ((m : ℝ) + (k : ℝ)) := hw
    _ ≤ ((m : ℝ) + (k : ℝ)) ^ (s - (m : ℝ)) * (((m : ℝ) + (k : ℝ)) ^ m * Real.Gamma (k : ℝ)) :=
        mul_le_mul_of_nonneg_left hnat (Real.rpow_nonneg hmk_pos.le _)
    _ = (((m : ℝ) + (k : ℝ)) ^ (s - (m : ℝ)) * ((m : ℝ) + (k : ℝ)) ^ (m : ℝ)) *
          Real.Gamma (k : ℝ) := by
        rw [Real.rpow_natCast]; ring
    _ = ((m : ℝ) + (k : ℝ)) ^ s * Real.Gamma (k : ℝ) := by
        rw [← Real.rpow_add hmk_pos, sub_add_cancel]
    _ ≤ ((m : ℝ) + (n : ℝ)) ^ s * Real.Gamma (k : ℝ) := by
        have hknR : (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hkn
        exact mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow hmk_pos.le (by linarith) hs.le) hGk_pos.le

/-- Lower bound on the Gamma ratio $\Gamma(s + k) / \Gamma(k)$ for $s > 0$ and $1 \le k$
(uniformly valid for $k = 1$ as well as $k \ge 2$). -/
theorem gamma_ratio_ge_min_one_of_pos {s : ℝ} (hs : 0 < s) {k : ℕ} (hk : 1 ≤ k) :
    min 1 (Real.Gamma (s + 1)) ≤ Real.Gamma (s + (k : ℝ)) / Real.Gamma (k : ℝ) := by
  rcases eq_or_lt_of_le hk with rfl | hk2
  · simp [Real.Gamma_one]
  · have hkR : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 2 ≤ k)
    have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
    have hGk_pos : 0 < Real.Gamma (k : ℝ) := Real.Gamma_pos_of_pos hk_pos
    have h1_le : 1 ≤ Real.Gamma (s + (k : ℝ)) / Real.Gamma (k : ℝ) := by
      rw [one_le_div hGk_pos, add_comm]
      exact gamma_le_gamma_add_of_two_le hkR hs.le
    exact (min_le_left _ _).trans h1_le

/-- Two-sided MGF comparison bounds for $\theta > 0$ (`\eqref{PRMGFN0}`, with repaired lower bound
accounting for $K_n = 1$). -/
theorem epMGF_bounds_of_theta_pos {α θ : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hθ : 0 < θ)
    {n : ℕ} (hn : 1 ≤ n) (t : ℝ) :
    epCn α θ n * min 1 (Real.Gamma (θ / α + 1)) * epMGF α 0 n t ≤ epMGF α θ n t ∧
      epMGF α θ n t ≤
        epCn α θ n * ((Nat.floor (θ / α) : ℝ) + (n : ℝ)) ^ (θ / α) * epMGF α 0 n t := by
  have hθ_gt : -α < θ := by linarith
  have hs : 0 < θ / α := div_pos hθ hα0
  have hcn_pos : 0 < epCn α θ n := epCn_pos hα0 hα1 hθ_gt hn
  rw [epMGF_eq_epCn_mul_integral hα0 hα1 hθ_gt hn t]
  set L : ℝ := min 1 (Real.Gamma (θ / α + 1))
  set U : ℝ := ((Nat.floor (θ / α) : ℝ) + (n : ℝ)) ^ (θ / α)
  have hU_nonneg : 0 ≤ U := by
    have : 0 ≤ (Nat.floor (θ / α) : ℝ) + (n : ℝ) := by positivity
    exact Real.rpow_nonneg this _
  have hint_mid : Integrable
      (fun ω : EPΩ ↦ Real.exp (t * (numBlocks n ω : ℝ)) *
        (Real.Gamma (θ / α + (numBlocks n ω : ℝ)) / Real.Gamma (numBlocks n ω : ℝ)))
      (epMeasure α 0) := by
    have hmeas : Measurable (fun ω : EPΩ ↦
        Real.exp (t * (numBlocks n ω : ℝ)) *
          (Real.Gamma (θ / α + (numBlocks n ω : ℝ)) / Real.Gamma (numBlocks n ω : ℝ))) :=
      (Real.measurable_exp.comp (measurable_const.mul (measurable_numBlocks n))).mul
        ((Measurable.of_discrete (f := fun k : ℕ ↦
            Real.Gamma (θ / α + (k : ℝ)) / Real.Gamma (k : ℝ))).comp
          (measurable_numBlocks_nat n))
    refine ((integrable_exp_mul_numBlocks α 0 n t).const_mul U).mono'
      hmeas.aestronglyMeasurable (ae_of_all _ fun ω ↦ ?_)
    have hk1 := one_le_numBlocks hn ω
    have hkn := numBlocks_le n ω
    have hrat_nn : 0 ≤ Real.Gamma (θ / α + (numBlocks n ω : ℝ)) / Real.Gamma (numBlocks n ω : ℝ) :=
      div_nonneg (Real.Gamma_pos_of_pos (by positivity)).le
        (Real.Gamma_pos_of_pos (by exact_mod_cast (by omega : 0 < numBlocks n ω))).le
    rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le hrat_nn), mul_comm U]
    exact mul_le_mul_of_nonneg_left (gamma_ratio_le_of_pos hs hk1 hkn) (Real.exp_pos _).le
  refine ⟨?_, ?_⟩
  · rw [mul_assoc, epMGF_def, ProbabilityTheory.mgf, ← integral_const_mul]
    refine mul_le_mul_of_nonneg_left
      (integral_mono ((integrable_exp_mul_numBlocks α 0 n t).const_mul L) hint_mid fun ω ↦ ?_)
      hcn_pos.le
    rw [mul_comm L]
    exact mul_le_mul_of_nonneg_left
      (gamma_ratio_ge_min_one_of_pos hs (one_le_numBlocks hn ω)) (Real.exp_pos _).le
  · rw [mul_assoc, epMGF_def, ProbabilityTheory.mgf]
    refine mul_le_mul_of_nonneg_left ?_ hcn_pos.le
    rw [← integral_const_mul]
    refine integral_mono hint_mid ((integrable_exp_mul_numBlocks α 0 n t).const_mul U) fun ω ↦ ?_
    rw [mul_comm U]
    exact mul_le_mul_of_nonneg_left
      (gamma_ratio_le_of_pos hs (one_le_numBlocks hn ω) (numBlocks_le n ω)) (Real.exp_pos _).le

/-- Gautschi's strict lower bound $k^s < \Gamma(s + k) / \Gamma(k)$ for $-1 < s < 0$ and
$1 \le k$. -/
theorem gamma_ratio_gt_rpow_of_neg {s : ℝ} (hs0 : -1 < s) (hs1 : s < 0) {k : ℕ} (hk : 1 ≤ k) :
    (k : ℝ) ^ s < Real.Gamma (s + (k : ℝ)) / Real.Gamma (k : ℝ) := by
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
  have hsk_pos : 0 < s + (k : ℝ) := by linarith
  have hconv := Real.Gamma_mul_add_mul_le_rpow_Gamma_mul_rpow_Gamma
    hsk_pos (by linarith : 0 < s + (k : ℝ) + 1) (by linarith : 0 < 1 + s)
    (by linarith : 0 < -s) (by ring)
  have harg : (1 + s) * (s + (k : ℝ)) + (-s) * (s + (k : ℝ) + 1) = (k : ℝ) := by ring
  rw [harg, Real.Gamma_add_one hsk_pos.ne',
    Real.mul_rpow hsk_pos.le (Real.Gamma_pos_of_pos hsk_pos).le] at hconv
  have hGk_le : Real.Gamma (k : ℝ) ≤ (s + (k : ℝ)) ^ (-s) * Real.Gamma (s + (k : ℝ)) := by
    calc Real.Gamma (k : ℝ)
        ≤ Real.Gamma (s + (k : ℝ)) ^ (1 + s) *
            ((s + (k : ℝ)) ^ (-s) * Real.Gamma (s + (k : ℝ)) ^ (-s)) := hconv
      _ = (s + (k : ℝ)) ^ (-s) *
            (Real.Gamma (s + (k : ℝ)) ^ (1 + s) * Real.Gamma (s + (k : ℝ)) ^ (-s)) := by ring
      _ = (s + (k : ℝ)) ^ (-s) * Real.Gamma (s + (k : ℝ)) ^ ((1 + s) + (-s)) := by
          rw [← Real.rpow_add (Real.Gamma_pos_of_pos hsk_pos)]
      _ = (s + (k : ℝ)) ^ (-s) * Real.Gamma (s + (k : ℝ)) := by simp
  have hrpow_lt : (s + (k : ℝ)) ^ (-s) < (k : ℝ) ^ (-s) :=
    Real.rpow_lt_rpow hsk_pos.le (by linarith) (by linarith : 0 < -s)
  have hGk_lt : Real.Gamma (k : ℝ) < (k : ℝ) ^ (-s) * Real.Gamma (s + (k : ℝ)) :=
    hGk_le.trans_lt (mul_lt_mul_of_pos_right hrpow_lt (Real.Gamma_pos_of_pos hsk_pos))
  rw [lt_div_iff₀ (Real.Gamma_pos_of_pos hk_pos), show (k : ℝ) ^ s = (k : ℝ) ^ (-(-s)) by simp,
    Real.rpow_neg hk_pos.le]
  have hks_pos : 0 < (k : ℝ) ^ (-s) := Real.rpow_pos_of_pos hk_pos (-s)
  calc ((k : ℝ) ^ (-s))⁻¹ * Real.Gamma (k : ℝ)
      < ((k : ℝ) ^ (-s))⁻¹ * ((k : ℝ) ^ (-s) * Real.Gamma (s + (k : ℝ))) :=
        mul_lt_mul_of_pos_left hGk_lt (inv_pos.mpr hks_pos)
    _ = Real.Gamma (s + (k : ℝ)) := by field_simp [hks_pos.ne']

/-- Uniform upper bound $\Gamma(s + k) / \Gamma(k) \le \Gamma(s + 1)$ for $-1 < s < 0$ and
$1 \le k$. -/
theorem gamma_ratio_le_gamma_one_add_of_neg {s : ℝ} (hs0 : -1 < s) (hs1 : s < 0)
    {k : ℕ} (hk : 1 ≤ k) :
    Real.Gamma (s + (k : ℝ)) / Real.Gamma (k : ℝ) ≤ Real.Gamma (s + 1) := by
  induction k, hk using Nat.le_induction with
  | base => simp [Real.Gamma_one]
  | succ k hk ih =>
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
    have hsk_pos : 0 < s + (k : ℝ) := by
      have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      linarith
    have hGk_pos : 0 < Real.Gamma (k : ℝ) := Real.Gamma_pos_of_pos hk_pos
    have hGsk_pos : 0 < Real.Gamma (s + (k : ℝ)) := Real.Gamma_pos_of_pos hsk_pos
    have hrew : Real.Gamma (s + ((k + 1 : ℕ) : ℝ)) / Real.Gamma ((k + 1 : ℕ) : ℝ) =
        ((s + (k : ℝ)) / (k : ℝ)) * (Real.Gamma (s + (k : ℝ)) / Real.Gamma (k : ℝ)) := by
      push_cast
      rw [show s + ((k : ℝ) + 1) = (s + (k : ℝ)) + 1 by ring,
        Real.Gamma_add_one hsk_pos.ne', Real.Gamma_add_one hk_pos.ne']
      field_simp [hk_pos.ne', hGk_pos.ne']
    rw [hrew]
    have hstep : ((s + (k : ℝ)) / (k : ℝ)) ≤ 1 := (div_le_one hk_pos).mpr (by linarith)
    calc ((s + (k : ℝ)) / (k : ℝ)) * (Real.Gamma (s + (k : ℝ)) / Real.Gamma (k : ℝ))
        ≤ 1 * (Real.Gamma (s + (k : ℝ)) / Real.Gamma (k : ℝ)) :=
          mul_le_mul_of_nonneg_right hstep (div_nonneg hGsk_pos.le hGk_pos.le)
      _ ≤ Real.Gamma (s + 1) := by simpa using ih

/-- Two-sided MGF comparison bounds for $-\alpha < \theta < 0$ (`\eqref{PRMGFN00}`, with repaired
upper bound accounting for $K_n = 1$ and $K_n = 2$). -/
theorem epMGF_bounds_of_theta_neg {α θ : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hθ0 : -α < θ)
    (hθ1 : θ < 0) {n : ℕ} (hn : 1 ≤ n) (t : ℝ) :
    epCn α θ n * (n : ℝ) ^ (θ / α) * epMGF α 0 n t ≤ epMGF α θ n t ∧
      epMGF α θ n t ≤ epCn α θ n * Real.Gamma (θ / α + 1) * epMGF α 0 n t := by
  have hs0 : -1 < θ / α := (lt_div_iff₀ hα0).mpr (by linarith)
  have hs1 : θ / α < 0 := div_neg_of_neg_of_pos hθ1 hα0
  have hcn_pos : 0 < epCn α θ n := epCn_pos hα0 hα1 hθ0 hn
  rw [epMGF_eq_epCn_mul_integral hα0 hα1 hθ0 hn t]
  set L : ℝ := (n : ℝ) ^ (θ / α)
  set U : ℝ := Real.Gamma (θ / α + 1)
  have hU_nonneg : 0 ≤ U := (Real.Gamma_pos_of_pos (by linarith)).le
  have hint_mid : Integrable
      (fun ω : EPΩ ↦ Real.exp (t * (numBlocks n ω : ℝ)) *
        (Real.Gamma (θ / α + (numBlocks n ω : ℝ)) / Real.Gamma (numBlocks n ω : ℝ)))
      (epMeasure α 0) := by
    have hmeas : Measurable (fun ω : EPΩ ↦
        Real.exp (t * (numBlocks n ω : ℝ)) *
          (Real.Gamma (θ / α + (numBlocks n ω : ℝ)) / Real.Gamma (numBlocks n ω : ℝ))) :=
      (Real.measurable_exp.comp (measurable_const.mul (measurable_numBlocks n))).mul
        ((Measurable.of_discrete (f := fun k : ℕ ↦
            Real.Gamma (θ / α + (k : ℝ)) / Real.Gamma (k : ℝ))).comp
          (measurable_numBlocks_nat n))
    refine ((integrable_exp_mul_numBlocks α 0 n t).const_mul U).mono'
      hmeas.aestronglyMeasurable (ae_of_all _ fun ω ↦ ?_)
    have hk1 := one_le_numBlocks hn ω
    have hrat_nn : 0 ≤ Real.Gamma (θ / α + (numBlocks n ω : ℝ)) / Real.Gamma (numBlocks n ω : ℝ) :=
      div_nonneg (Real.Gamma_pos_of_pos (by
        have : (1 : ℝ) ≤ (numBlocks n ω : ℝ) := by exact_mod_cast hk1
        linarith)).le
        (Real.Gamma_pos_of_pos (by exact_mod_cast (by omega : 0 < numBlocks n ω))).le
    rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le hrat_nn), mul_comm U]
    exact mul_le_mul_of_nonneg_left (gamma_ratio_le_gamma_one_add_of_neg hs0 hs1 hk1)
      (Real.exp_pos _).le
  refine ⟨?_, ?_⟩
  · rw [mul_assoc, epMGF_def, ProbabilityTheory.mgf, ← integral_const_mul]
    refine mul_le_mul_of_nonneg_left
      (integral_mono ((integrable_exp_mul_numBlocks α 0 n t).const_mul L) hint_mid fun ω ↦ ?_)
      hcn_pos.le
    rw [mul_comm L]
    have hk1 := one_le_numBlocks hn ω
    have hkn := numBlocks_le n ω
    have hk_pos : (0 : ℝ) < (numBlocks n ω : ℝ) := by exact_mod_cast (by omega : 0 < numBlocks n ω)
    have hknR : (numBlocks n ω : ℝ) ≤ (n : ℝ) := by exact_mod_cast hkn
    have hL_le : L ≤ Real.Gamma (θ / α + (numBlocks n ω : ℝ)) / Real.Gamma (numBlocks n ω : ℝ) :=
      (Real.rpow_le_rpow_of_nonpos hk_pos hknR hs1.le).trans
        (gamma_ratio_gt_rpow_of_neg hs0 hs1 hk1).le
    exact mul_le_mul_of_nonneg_left hL_le (Real.exp_pos _).le
  · rw [mul_assoc, epMGF_def, ProbabilityTheory.mgf]
    refine mul_le_mul_of_nonneg_left ?_ hcn_pos.le
    rw [← integral_const_mul]
    refine integral_mono hint_mid ((integrable_exp_mul_numBlocks α 0 n t).const_mul U) fun ω ↦ ?_
    rw [mul_comm U]
    exact mul_le_mul_of_nonneg_left
      (gamma_ratio_le_gamma_one_add_of_neg hs0 hs1 (one_le_numBlocks hn ω)) (Real.exp_pos _).le

/-! ### General Scaled Log-MGF Limit and Theorem `T-LDP`
(`\eqref{CVGLAPLACEN0}`, `\eqref{loglap}`) -/

private lemma tendsto_log_add_const_div_nat (c : ℝ) :
    Filter.Tendsto (fun n : ℕ ↦ Real.log (c + (n : ℝ)) / (n : ℝ)) Filter.atTop (nhds 0) := by
  have hlog_div : Filter.Tendsto (fun x : ℝ ↦ Real.log x / x) Filter.atTop (nhds 0) := by
    simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  have hshift : Filter.Tendsto (fun n : ℕ ↦ c + (n : ℝ)) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_add_const_left Filter.atTop c tendsto_natCast_atTop_atTop
  have h1 : Filter.Tendsto (fun n : ℕ ↦ Real.log (c + (n : ℝ)) / (c + (n : ℝ)))
      Filter.atTop (nhds 0) := hlog_div.comp hshift
  have h2 : Filter.Tendsto (fun n : ℕ ↦ (c + (n : ℝ)) / (n : ℝ)) Filter.atTop (nhds 1) := by
    have hcn : Filter.Tendsto (fun n : ℕ ↦ c / (n : ℝ)) Filter.atTop (nhds 0) :=
      (tendsto_const_nhds (x := c)).div_atTop (tendsto_natCast_atTop_atTop (R := ℝ))
    have hdiv : Filter.Tendsto (fun n : ℕ ↦ c / (n : ℝ) + 1) Filter.atTop (nhds 1) := by
      simpa using hcn.add (tendsto_const_nhds (x := (1 : ℝ)))
    refine hdiv.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hn_ne : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
    field_simp [hn_ne]
  have hprod := h1.mul h2
  rw [zero_mul] at hprod
  refine hprod.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1,
    (tendsto_atTop.mp hshift) 1] with n hn hc
  have hn_ne : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have hcn_ne : c + (n : ℝ) ≠ 0 := by linarith
  field_simp [hn_ne, hcn_ne]

/-- Subexponential decay of the normalizing constant $c_n(\alpha, \theta)$:
$$\lim_{n \to \infty} \frac{1}{n} \log c_n(\alpha, \theta) = 0.$$ -/
theorem tendsto_scaled_log_epCn {α θ : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hθ : -α < θ) :
    Filter.Tendsto (fun n : ℕ ↦ (1 / (n : ℝ)) * Real.log (epCn α θ n)) Filter.atTop (nhds 0) := by
  have hθ1_pos : 0 < θ + 1 := by linarith
  have hθα1_pos : 0 < θ / α + 1 := by
    have : -1 < θ / α := (lt_div_iff₀ hα0).mpr (by linarith)
    linarith
  set K : ℝ := Real.Gamma (θ + 1) / Real.Gamma (θ / α + 1)
  have hK_pos : 0 < K := div_pos (Real.Gamma_pos_of_pos hθ1_pos) (Real.Gamma_pos_of_pos hθα1_pos)
  have hinv : Filter.Tendsto (fun n : ℕ ↦ 1 / (n : ℝ)) Filter.atTop (nhds 0) :=
    (tendsto_const_nhds (x := (1 : ℝ))).div_atTop (tendsto_natCast_atTop_atTop (R := ℝ))
  rcases lt_trichotomy θ 0 with hθ_neg | rfl | hθ_pos
  · have h_low : Filter.Tendsto (fun n : ℕ ↦ (1 / (n : ℝ)) * Real.log K) Filter.atTop (nhds 0) := by
      simpa using hinv.mul_const (Real.log K)
    have h_high : Filter.Tendsto
        (fun n : ℕ ↦ (1 / (n : ℝ)) * Real.log K + (-θ) * (Real.log (n : ℝ) / (n : ℝ)))
        Filter.atTop (nhds 0) := by
      have hlogn : Filter.Tendsto (fun n : ℕ ↦ Real.log (n : ℝ) / (n : ℝ))
          Filter.atTop (nhds 0) := by
        simpa using tendsto_log_add_const_div_nat 0
      simpa using h_low.add (hlogn.const_mul (-θ))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h_low h_high ?_ ?_
    · filter_upwards [Filter.eventually_ge_atTop 2] with n hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
      have hnθ_pos : 0 < (n : ℝ) + θ := by
        have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        linarith
      have hGn_pos : 0 < Real.Gamma (n : ℝ) := Real.Gamma_pos_of_pos hn_pos
      have hGnθ_pos : 0 < Real.Gamma ((n : ℝ) + θ) := Real.Gamma_pos_of_pos hnθ_pos
      have hGnθ_le : Real.Gamma ((n : ℝ) + θ) ≤ Real.Gamma (n : ℝ) := by
        obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
        have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
        have hw := gamma_add_le_rpow_mul_gamma hm_pos (by linarith : 0 ≤ 1 + θ)
          (by linarith : 1 + θ ≤ 1)
        have harg : (m : ℝ) + (1 + θ) = ((m + 1 : ℕ) : ℝ) + θ := by push_cast; ring
        rw [harg] at hw
        have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 1 ≤ m)
        have hrpow_le : (m : ℝ) ^ (1 + θ) ≤ (m : ℝ) := by
          simpa using Real.rpow_le_rpow_of_exponent_le hm1 (by linarith : 1 + θ ≤ 1)
        calc Real.Gamma (((m + 1 : ℕ) : ℝ) + θ)
            ≤ (m : ℝ) ^ (1 + θ) * Real.Gamma (m : ℝ) := hw
          _ ≤ (m : ℝ) * Real.Gamma (m : ℝ) :=
              mul_le_mul_of_nonneg_right hrpow_le (Real.Gamma_pos_of_pos hm_pos).le
          _ = Real.Gamma ((m + 1 : ℕ) : ℝ) := by
              push_cast; rw [Real.Gamma_add_one hm_pos.ne']
      have hcn_ge : K ≤ epCn α θ n := by
        have hrew : epCn α θ n = K * (Real.Gamma (n : ℝ) / Real.Gamma ((n : ℝ) + θ)) := by
          rw [epCn_def]; simp only [K]; ring
        rw [hrew]
        exact le_mul_of_one_le_right hK_pos.le ((one_le_div hGnθ_pos).mpr hGnθ_le)
      exact mul_le_mul_of_nonneg_left (Real.log_le_log hK_pos hcn_ge) (by positivity)
    · filter_upwards [Filter.eventually_ge_atTop 2] with n hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
      have hnθ_pos : 0 < (n : ℝ) + θ := by
        have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        linarith
      have hGn_pos : 0 < Real.Gamma (n : ℝ) := Real.Gamma_pos_of_pos hn_pos
      have hGnθ_pos : 0 < Real.Gamma ((n : ℝ) + θ) := Real.Gamma_pos_of_pos hnθ_pos
      have hw := gamma_add_le_rpow_mul_gamma hnθ_pos (by linarith : 0 ≤ -θ) (by linarith : -θ ≤ 1)
      have harg : ((n : ℝ) + θ) + (-θ) = (n : ℝ) := by ring
      rw [harg] at hw
      have hrat_le : Real.Gamma (n : ℝ) / Real.Gamma ((n : ℝ) + θ) ≤ (n : ℝ) ^ (-θ) := by
        rw [div_le_iff₀ hGnθ_pos]
        exact hw.trans (mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow hnθ_pos.le (by linarith) (by linarith : 0 ≤ -θ)) hGnθ_pos.le)
      have hcn_le : epCn α θ n ≤ K * (n : ℝ) ^ (-θ) := by
        have hrew : epCn α θ n = K * (Real.Gamma (n : ℝ) / Real.Gamma ((n : ℝ) + θ)) := by
          rw [epCn_def]; simp only [K]; ring
        rw [hrew]
        exact mul_le_mul_of_nonneg_left hrat_le hK_pos.le
      have hlog := Real.log_le_log (epCn_pos hα0 hα1 hθ (by omega : 1 ≤ n)) hcn_le
      rw [Real.log_mul hK_pos.ne' (Real.rpow_pos_of_pos hn_pos (-θ)).ne',
        Real.log_rpow hn_pos] at hlog
      have hscale := mul_le_mul_of_nonneg_left hlog (by positivity : (0 : ℝ) ≤ 1 / (n : ℝ))
      have hrew : (1 / (n : ℝ)) * (Real.log K + (-θ) * Real.log (n : ℝ)) =
          (1 / (n : ℝ)) * Real.log K + (-θ) * (Real.log (n : ℝ) / (n : ℝ)) := by ring
      rwa [hrew] at hscale
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    rw [epCn_zero_right α hn, Real.log_one, mul_zero]
  · set m : ℕ := Nat.floor θ + 1
    have hθ_le_m : θ ≤ (m : ℝ) := by
      have hlt : θ < (Nat.floor θ : ℝ) + 1 := Nat.lt_floor_add_one θ
      have hm_cast : (m : ℝ) = (Nat.floor θ : ℝ) + 1 := by simp [m]
      linarith
    have h_low : Filter.Tendsto
        (fun n : ℕ ↦ (1 / (n : ℝ)) * Real.log K -
          (m : ℝ) * (Real.log ((m : ℝ) + (n : ℝ)) / (n : ℝ)))
        Filter.atTop (nhds 0) := by
      have h1 : Filter.Tendsto (fun n : ℕ ↦ (1 / (n : ℝ)) * Real.log K) Filter.atTop (nhds 0) := by
        simpa using hinv.mul_const (Real.log K)
      have h2 : Filter.Tendsto
          (fun n : ℕ ↦ (m : ℝ) * (Real.log ((m : ℝ) + (n : ℝ)) / (n : ℝ)))
          Filter.atTop (nhds 0) := by
        simpa using (tendsto_log_add_const_div_nat (m : ℝ)).const_mul (m : ℝ)
      simpa using h1.sub h2
    have h_high : Filter.Tendsto (fun n : ℕ ↦ (1 / (n : ℝ)) * Real.log K)
        Filter.atTop (nhds 0) := by
      simpa using hinv.mul_const (Real.log K)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h_low h_high ?_ ?_
    · filter_upwards [Filter.eventually_ge_atTop 2] with n hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
      have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have hGn_pos : 0 < Real.Gamma (n : ℝ) := Real.Gamma_pos_of_pos hn_pos
      have hGnθ_pos : 0 < Real.Gamma ((n : ℝ) + θ) := Real.Gamma_pos_of_pos (by linarith)
      have hGnθ_le : Real.Gamma ((n : ℝ) + θ) ≤ ((m : ℝ) + (n : ℝ)) ^ m * Real.Gamma (n : ℝ) := by
        calc Real.Gamma ((n : ℝ) + θ)
            ≤ Real.Gamma (((n : ℝ) + θ) + ((m : ℝ) - θ)) :=
              gamma_le_gamma_add_of_two_le (by linarith) (by linarith)
          _ = Real.Gamma ((m : ℝ) + (n : ℝ)) := by congr 1; ring
          _ ≤ ((m : ℝ) + (n : ℝ)) ^ m * Real.Gamma (n : ℝ) :=
              gamma_nat_add_le_pow_mul_gamma m hn_pos
      have hmn_pos : 0 < (m : ℝ) + (n : ℝ) := by positivity
      have hcn_ge : K * (((m : ℝ) + (n : ℝ)) ^ m)⁻¹ ≤ epCn α θ n := by
        have hrew : epCn α θ n = K * (Real.Gamma (n : ℝ) / Real.Gamma ((n : ℝ) + θ)) := by
          rw [epCn_def]; simp only [K]; ring
        rw [hrew]
        refine mul_le_mul_of_nonneg_left ?_ hK_pos.le
        rw [inv_le_iff_one_le_mul₀ (pow_pos hmn_pos m), mul_comm, mul_div_assoc',
          one_le_div hGnθ_pos]
        exact hGnθ_le
      have hlog := Real.log_le_log (mul_pos hK_pos (inv_pos.mpr (pow_pos hmn_pos m))) hcn_ge
      rw [Real.log_mul hK_pos.ne' (inv_ne_zero (pow_pos hmn_pos m).ne'), Real.log_inv,
        Real.log_pow] at hlog
      have hscale := mul_le_mul_of_nonneg_left hlog (by positivity : (0 : ℝ) ≤ 1 / (n : ℝ))
      have hrew : (1 / (n : ℝ)) * (Real.log K + -((m : ℝ) * Real.log ((m : ℝ) + (n : ℝ)))) =
          (1 / (n : ℝ)) * Real.log K - (m : ℝ) * (Real.log ((m : ℝ) + (n : ℝ)) / (n : ℝ)) := by
        ring
      rwa [hrew] at hscale
    · filter_upwards [Filter.eventually_ge_atTop 2] with n hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
      have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have hGn_pos : 0 < Real.Gamma (n : ℝ) := Real.Gamma_pos_of_pos hn_pos
      have hGnθ_pos : 0 < Real.Gamma ((n : ℝ) + θ) := Real.Gamma_pos_of_pos (by linarith)
      have hcn_le : epCn α θ n ≤ K := by
        have hrew : epCn α θ n = K * (Real.Gamma (n : ℝ) / Real.Gamma ((n : ℝ) + θ)) := by
          rw [epCn_def]; simp only [K]; ring
        rw [hrew]
        exact mul_le_of_le_one_right hK_pos.le
          ((div_le_one hGnθ_pos).mpr (gamma_le_gamma_add_of_two_le hn2 hθ_pos.le))
      exact mul_le_mul_of_nonneg_left (Real.log_le_log (epCn_pos hα0 hα1 hθ (by omega : 1 ≤ n))
        hcn_le) (by positivity)

/-- Scaled log-MGF limit (`\eqref{CVGLAPLACEN0}`, `\eqref{loglap}`) for all $\alpha \in (0, 1)$,
$\theta > -\alpha$, and $t \in \mathbb{R}$:
$$\lim_{n \to \infty} \frac{1}{n} \log \mathbb{E}_{\alpha,\theta}[\exp(t K_n)] = L_\alpha(t).$$ -/
theorem tendsto_scaled_log_epMGF {α θ : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hθ : -α < θ) (t : ℝ) :
    Filter.Tendsto (fun n : ℕ ↦ (1 / (n : ℝ)) * Real.log (epMGF α θ n t))
      Filter.atTop (nhds (cumulantLimit α t)) := by
  have hcn := tendsto_scaled_log_epCn hα0 hα1 hθ
  have hm0 := tendsto_scaled_log_epMGF_theta_zero hα0 hα1 t
  have hinv : Filter.Tendsto (fun n : ℕ ↦ 1 / (n : ℝ)) Filter.atTop (nhds 0) :=
    (tendsto_const_nhds (x := (1 : ℝ))).div_atTop (tendsto_natCast_atTop_atTop (R := ℝ))
  rcases lt_trichotomy θ 0 with hθ_neg | rfl | hθ_pos
  · have h_low : Filter.Tendsto
        (fun n : ℕ ↦ (1 / (n : ℝ)) * Real.log (epCn α θ n) +
          (θ / α) * (Real.log (n : ℝ) / (n : ℝ)) +
          (1 / (n : ℝ)) * Real.log (epMGF α 0 n t))
        Filter.atTop (nhds (cumulantLimit α t)) := by
      have hlogn : Filter.Tendsto (fun n : ℕ ↦ Real.log (n : ℝ) / (n : ℝ))
          Filter.atTop (nhds 0) := by
        simpa using tendsto_log_add_const_div_nat 0
      have hsum := (hcn.add (hlogn.const_mul (θ / α))).add hm0
      simpa using hsum
    have h_high : Filter.Tendsto
        (fun n : ℕ ↦ (1 / (n : ℝ)) * Real.log (epCn α θ n) +
          (1 / (n : ℝ)) * Real.log (Real.Gamma (θ / α + 1)) +
          (1 / (n : ℝ)) * Real.log (epMGF α 0 n t))
        Filter.atTop (nhds (cumulantLimit α t)) := by
      have hconst : Filter.Tendsto
          (fun n : ℕ ↦ (1 / (n : ℝ)) * Real.log (Real.Gamma (θ / α + 1)))
          Filter.atTop (nhds 0) := by
        simpa using hinv.mul_const (Real.log (Real.Gamma (θ / α + 1)))
      have hsum := (hcn.add hconst).add hm0
      simpa using hsum
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h_low h_high ?_ ?_
    · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
      have hcn_pos := epCn_pos hα0 hα1 hθ hn
      have hnr_pos : 0 < (n : ℝ) ^ (θ / α) := Real.rpow_pos_of_pos hn_pos (θ / α)
      have hm0_pos := epMGF_pos α 0 n t
      have hlog := Real.log_le_log (mul_pos (mul_pos hcn_pos hnr_pos) hm0_pos)
        (epMGF_bounds_of_theta_neg hα0 hα1 hθ hθ_neg hn t).1
      rw [Real.log_mul (mul_pos hcn_pos hnr_pos).ne' hm0_pos.ne',
        Real.log_mul hcn_pos.ne' hnr_pos.ne', Real.log_rpow hn_pos] at hlog
      have hscale := mul_le_mul_of_nonneg_left hlog (by positivity : (0 : ℝ) ≤ 1 / (n : ℝ))
      have hrew : (1 / (n : ℝ)) *
          (Real.log (epCn α θ n) + (θ / α) * Real.log (n : ℝ) + Real.log (epMGF α 0 n t)) =
          (1 / (n : ℝ)) * Real.log (epCn α θ n) + (θ / α) * (Real.log (n : ℝ) / (n : ℝ)) +
            (1 / (n : ℝ)) * Real.log (epMGF α 0 n t) := by ring
      rwa [hrew] at hscale
    · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
      have hcn_pos := epCn_pos hα0 hα1 hθ hn
      have hG_pos : 0 < Real.Gamma (θ / α + 1) := by
        have : -1 < θ / α := (lt_div_iff₀ hα0).mpr (by linarith)
        exact Real.Gamma_pos_of_pos (by linarith)
      have hm0_pos := epMGF_pos α 0 n t
      have hlog := Real.log_le_log (epMGF_pos α θ n t)
        (epMGF_bounds_of_theta_neg hα0 hα1 hθ hθ_neg hn t).2
      rw [Real.log_mul (mul_pos hcn_pos hG_pos).ne' hm0_pos.ne',
        Real.log_mul hcn_pos.ne' hG_pos.ne'] at hlog
      have hscale := mul_le_mul_of_nonneg_left hlog (by positivity : (0 : ℝ) ≤ 1 / (n : ℝ))
      have hrew : (1 / (n : ℝ)) *
          (Real.log (epCn α θ n) + Real.log (Real.Gamma (θ / α + 1)) +
            Real.log (epMGF α 0 n t)) =
          (1 / (n : ℝ)) * Real.log (epCn α θ n) +
            (1 / (n : ℝ)) * Real.log (Real.Gamma (θ / α + 1)) +
            (1 / (n : ℝ)) * Real.log (epMGF α 0 n t) := by ring
      rwa [hrew] at hscale
  · exact hm0
  · set L : ℝ := min 1 (Real.Gamma (θ / α + 1))
    have hL_pos : 0 < L := lt_min zero_lt_one (Real.Gamma_pos_of_pos (by positivity))
    have h_low : Filter.Tendsto
        (fun n : ℕ ↦ (1 / (n : ℝ)) * Real.log (epCn α θ n) + (1 / (n : ℝ)) * Real.log L +
          (1 / (n : ℝ)) * Real.log (epMGF α 0 n t))
        Filter.atTop (nhds (cumulantLimit α t)) := by
      have hconst : Filter.Tendsto (fun n : ℕ ↦ (1 / (n : ℝ)) * Real.log L)
          Filter.atTop (nhds 0) := by
        simpa using hinv.mul_const (Real.log L)
      have hsum := (hcn.add hconst).add hm0
      simpa using hsum
    have h_high : Filter.Tendsto
        (fun n : ℕ ↦ (1 / (n : ℝ)) * Real.log (epCn α θ n) +
          (θ / α) * (Real.log ((Nat.floor (θ / α) : ℝ) + (n : ℝ)) / (n : ℝ)) +
          (1 / (n : ℝ)) * Real.log (epMGF α 0 n t))
        Filter.atTop (nhds (cumulantLimit α t)) := by
      have hlog := tendsto_log_add_const_div_nat (Nat.floor (θ / α) : ℝ)
      have hsum := (hcn.add (hlog.const_mul (θ / α))).add hm0
      simpa using hsum
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h_low h_high ?_ ?_
    · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
      have hcn_pos := epCn_pos hα0 hα1 hθ hn
      have hm0_pos := epMGF_pos α 0 n t
      have hlog := Real.log_le_log (mul_pos (mul_pos hcn_pos hL_pos) hm0_pos)
        (epMGF_bounds_of_theta_pos hα0 hα1 hθ_pos hn t).1
      rw [Real.log_mul (mul_pos hcn_pos hL_pos).ne' hm0_pos.ne',
        Real.log_mul hcn_pos.ne' hL_pos.ne'] at hlog
      have hscale := mul_le_mul_of_nonneg_left hlog (by positivity : (0 : ℝ) ≤ 1 / (n : ℝ))
      have hrew : (1 / (n : ℝ)) *
          (Real.log (epCn α θ n) + Real.log L + Real.log (epMGF α 0 n t)) =
          (1 / (n : ℝ)) * Real.log (epCn α θ n) + (1 / (n : ℝ)) * Real.log L +
            (1 / (n : ℝ)) * Real.log (epMGF α 0 n t) := by ring
      rwa [hrew] at hscale
    · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
      have hcn_pos := epCn_pos hα0 hα1 hθ hn
      have hbase_pos : 0 < (Nat.floor (θ / α) : ℝ) + (n : ℝ) := by positivity
      have hpow_pos : 0 < ((Nat.floor (θ / α) : ℝ) + (n : ℝ)) ^ (θ / α) :=
        Real.rpow_pos_of_pos hbase_pos (θ / α)
      have hm0_pos := epMGF_pos α 0 n t
      have hlog := Real.log_le_log (epMGF_pos α θ n t)
        (epMGF_bounds_of_theta_pos hα0 hα1 hθ_pos hn t).2
      rw [Real.log_mul (mul_pos hcn_pos hpow_pos).ne' hm0_pos.ne',
        Real.log_mul hcn_pos.ne' hpow_pos.ne', Real.log_rpow hbase_pos] at hlog
      have hscale := mul_le_mul_of_nonneg_left hlog (by positivity : (0 : ℝ) ≤ 1 / (n : ℝ))
      have hrew : (1 / (n : ℝ)) *
          (Real.log (epCn α θ n) + (θ / α) * Real.log ((Nat.floor (θ / α) : ℝ) + (n : ℝ)) +
            Real.log (epMGF α 0 n t)) =
          (1 / (n : ℝ)) * Real.log (epCn α θ n) +
            (θ / α) * (Real.log ((Nat.floor (θ / α) : ℝ) + (n : ℝ)) / (n : ℝ)) +
            (1 / (n : ℝ)) * Real.log (epMGF α 0 n t) := by ring
      rwa [hrew] at hscale

/-- Law of the normalized block count $K_n / n$ on $\mathbb{R}$ under $\mathbb{P}_{\alpha,\theta}$.
-/
noncomputable def epBlockRatioLaw (α θ : ℝ) (n : ℕ) : MeasureTheory.Measure ℝ :=
  (epMeasure α θ).map (fun ω ↦ (numBlocks n ω : ℝ) / (n : ℝ))

/-- Definitional unfolding of `epBlockRatioLaw`. -/
theorem epBlockRatioLaw_def (α θ : ℝ) (n : ℕ) :
    epBlockRatioLaw α θ n = (epMeasure α θ).map (fun ω ↦ (numBlocks n ω : ℝ) / (n : ℝ)) := by
  unfold epBlockRatioLaw
  rfl

/-- `epBlockRatioLaw α θ n` is a probability measure on $\mathbb{R}$. -/
theorem isProbabilityMeasure_epBlockRatioLaw (α θ : ℝ) (n : ℕ) :
    MeasureTheory.IsProbabilityMeasure (epBlockRatioLaw α θ n) := by
  rw [epBlockRatioLaw_def,
    Measure.isProbabilityMeasure_map_iff ((measurable_numBlocks n).div_const _).aemeasurable]
  infer_instance

/-- `epBlockRatioLaw α θ n` assigns zero measure to the complement of $[0, 1]$. -/
theorem epBlockRatioLaw_compl_Icc_eq_zero (α θ : ℝ) (n : ℕ) :
    epBlockRatioLaw α θ n (Set.Icc (0 : ℝ) 1)ᶜ = 0 := by
  rw [epBlockRatioLaw_def, Measure.map_apply ((measurable_numBlocks n).div_const _)
    measurableSet_Icc.compl]
  have hemp : (fun ω : EPΩ ↦ (numBlocks n ω : ℝ) / (n : ℝ)) ⁻¹' (Set.Icc (0 : ℝ) 1)ᶜ = ∅ := by
    ext ω
    simp only [mem_preimage, mem_compl_iff, mem_Icc, not_and_or, not_le, mem_empty_iff_false,
      iff_false, not_or, not_lt]
    refine ⟨by positivity, ?_⟩
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · exact (div_le_one (by exact_mod_cast hn)).mpr (by exact_mod_cast numBlocks_le n ω)
  rw [hemp, measure_empty]

/-- Cumulant-generating function identity for `epBlockRatioLaw`:
$\log \mathbb{E}_{\alpha,\theta}[\exp(n t (K_n / n))] = \log m_n(t)$ for $n \ge 1$. -/
theorem cgf_id_epBlockRatioLaw_eq (α θ : ℝ) {n : ℕ} (hn : 1 ≤ n) (t : ℝ) :
    ProbabilityTheory.cgf id (epBlockRatioLaw α θ n) ((n : ℝ) * t) = Real.log (epMGF α θ n t) := by
  have hn_ne : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  rw [ProbabilityTheory.cgf, ProbabilityTheory.mgf, epBlockRatioLaw_def]
  dsimp only [id]
  rw [integral_map ((measurable_numBlocks n).div_const _).aemeasurable
      (Continuous.aestronglyMeasurable
        (by fun_prop : Continuous fun x : ℝ ↦ Real.exp ((n : ℝ) * t * x))),
    epMGF_def, ProbabilityTheory.mgf]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
  field_simp [hn_ne]

/-- **Theorem `T-LDP` (Feng–Hoppe large deviation principle)**: under the Ewens–Pitman model with
$\alpha \in (0, 1)$ and $\theta > -\alpha$, the sequence of laws of $K_n / n$ satisfies a large
deviation principle on $\mathbb{R}$ at speed $n$ with good rate function $I_\alpha$. -/
theorem feng_hoppe_ldp {α θ : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hθ : -α < θ) :
    TauCeti.Probability.HasLDP Filter.atTop (TauCeti.Probability.invSpeed Nat.cast)
      (epBlockRatioLaw α θ) (ennrealRateFn α) := by
  refine hasLDP_of_cgf_tendsto_cumulantLimit hα0 hα1 ?_ ?_
  · exact Filter.Eventually.of_forall fun n ↦
      ⟨isProbabilityMeasure_epBlockRatioLaw α θ n, epBlockRatioLaw_compl_Icc_eq_zero α θ n⟩
  · intro t
    refine (tendsto_scaled_log_epMGF hα0 hα1 hθ t).congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    rw [one_div, cgf_id_epBlockRatioLaw_eq α θ hn t]

end Papers.arxiv_2503_06783
